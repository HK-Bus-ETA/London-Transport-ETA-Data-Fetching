"""Derive dated first and last public rail departures from TfL and National Rail timetables."""

import csv
from collections import defaultdict
from datetime import date, timedelta
from functools import lru_cache
import io
import re
import xml.etree.ElementTree as ET
import zipfile

from london_replacement_buses import PUBLIC_HOLIDAYS, WEEKDAYS, calendar_days, journey_stop_calls, seconds


NATIONAL_RAIL_GTFS = (
    "https://github.com/planarnetwork/gb-transit/releases/latest/download/gtfs-national-rail-only.zip"
)
NATIONAL_RAIL_LINES = {"XR": "elizabeth", "LIB": "liberty", "LIO": "lioness", "MIL": "mildmay",
                       "SUF": "suffragette", "WEA": "weaver", "WIN": "windrush"}
# GTFS uses a common parent for the surface and Elizabeth line platforms at
# Paddington and Liverpool Street. The platform NaPTAN IDs distinguish them.
ELIZABETH_PLATFORM_STATIONS = {"9100PADTLL": "910GPADTLL", "9100LIVSTLL": "910GLIVSTLL"}
NATIONAL_RAIL_STATION_ALIASES = {
    "elizabeth": {"910GABWD": "910GABWDXR", "910GFRNDNLT": "910GFRNDXR", "910GWCHAPEL": "910GWCHAPXR"},
    "lioness": {"910GBUSHEY": "910GBUSHYDC", "910GWATFDJ": "910GWATFJDC"},
    "windrush": {"910GNWCROSS": "910GNWCRELL"},
}
EQUIVALENT_STATIONS = {"910GCLPHMJ1": "910GCLPHMJC"}
TIMETABLE_DAYS = 14
NIGHT_TUBE_LINES = {"central", "jubilee", "northern", "piccadilly", "victoria", "windrush"}
NIGHT_FIRST = 1
NIGHT_LAST = 2


def service_days(today):
    return tuple(today + timedelta(days=i) for i in range(TIMETABLE_DAYS))


def rail_archive(payload):
    with zipfile.ZipFile(io.BytesIO(payload)) as archive:
        name = next((file for file in archive.namelist() if file.upper().startswith("LULDLRTRAM")), None)
        if name is None:
            raise ValueError("TfL archive has no Tube, DLR and tram timetables")
        return archive.read(name)


def add_departures(first_last, journeys, night_tube=None):
    # Keep one row per observed terminus and direction at each boarding station.
    destinations = defaultdict(set)
    for line, direction, calls, _ in journeys:
        destination, _, can_alight = calls[-1]
        if can_alight:
            for stop, minute, _ in calls[:-1]:
                if minute is not None and stop != destination:
                    destinations[line, direction, stop].add(destination)

    overnight = defaultdict(lambda: defaultdict(int))
    for line, direction, calls, days in journeys:
        downstream = set()
        check_night = night_tube is not None and line in NIGHT_TUBE_LINES
        for stop, minute, can_alight in reversed(calls):
            # Include through trains only if they actually let passengers off later in the journey.
            if minute is not None and (termini := destinations.get((line, direction, stop))):
                for destination in downstream & termini:
                    if stop == destination:
                        continue
                    key = stop, line, direction, destination
                    by_day = first_last[key]
                    for day in days:
                        earliest, latest = by_day.get(day, (minute, minute))
                        by_day[day] = min(earliest, minute), max(latest, minute)
                    if check_night:
                        # Check 02:00–04:30 on either side of the timetable day. Ordinary
                        # trains after midnight and one-off late departures can still have a last train.
                        if 120 <= minute < 270:
                            slot = (minute - 120) // 30
                        elif 1560 <= minute < 1710:
                            slot = 5 + (minute - 1560) // 30
                        else:
                            continue
                        for day in days:
                            overnight[key][day] |= 1 << slot
            if can_alight:
                downstream.add(stop)

    if night_tube is None:
        return
    for key, by_day in overnight.items():
        flags = {}
        for day, mask in by_day.items():
            first = (mask & 31).bit_count() >= 2
            last = (mask >> 5).bit_count() >= 2
            if first or last:
                flags[day] = (NIGHT_FIRST if first else 0) | (NIGHT_LAST if last else 0)
        # The source can split continuous overnight service between two timetable dates.
        for day, flag in tuple(flags.items()):
            if not flag & NIGHT_FIRST:
                continue
            previous = day - timedelta(days=1)
            limits = first_last[key]
            if previous in limits and 0 <= limits[day][0] + 1440 - limits[previous][1] <= 45:
                flags[previous] = flags.get(previous, 0) | NIGHT_LAST
        # Keep it specific to branches and directions that normally have Night Tube.
        # A special overnight extension to a different branch still has a first and last train.
        normally_runs = any(
            (day.weekday() in (5, 6) and flag & NIGHT_FIRST)
            or (day.weekday() in (4, 5) and flag & NIGHT_LAST)
            for day, flag in flags.items()
        )
        if normally_runs:
            night_tube[key] = flags


def parse_tfl_rail(payload, stations_by_line, days, holiday_events, first_last, night_tube=None):
    holidays = {
        date.fromisoformat(event["date"]): {
            "AllBankHolidays", PUBLIC_HOLIDAYS.get(event["title"].replace("'", "’"), "")
        }
        for event in holiday_events
    }

    @lru_cache(maxsize=None)
    def station_id(line, raw):
        # TfL's timetable uses 9400 platform IDs and the catalogue uses 940G station IDs.
        value = raw[:3] + "G" + raw[4:] if raw.startswith("9400") else raw
        known = stations_by_line[line]
        return next((value[:length] for length in range(len(value), 9, -1) if value[:length] in known), None)

    scheduled_journeys = []
    with zipfile.ZipFile(io.BytesIO(payload)) as archive:
        for filename in archive.namelist():
            if not re.match(r"tfl_(?:1|25|63)-", filename):
                continue
            root = ET.fromstring(archive.read(filename))
            for element in root.iter():
                element.tag = element.tag.rsplit("}", 1)[-1]
            sections = {s.get("id"): s.findall("JourneyPatternTimingLink")
                        for s in root.findall("JourneyPatternSections/JourneyPatternSection")}
            journeys = defaultdict(list)
            for journey in root.findall("VehicleJourneys/VehicleJourney"):
                journeys[journey.findtext("ServiceRef")].append(journey)

            for service in root.findall("Services/Service"):
                label = service.findtext("Lines/Line/LineName", "")
                line = re.sub(r"\s*&\s*|\s+", "-", label.lower())
                if line not in stations_by_line:
                    continue
                first = max(days[0], date.fromisoformat(service.findtext("OperatingPeriod/StartDate")))
                last = min(days[-1], date.fromisoformat(service.findtext("OperatingPeriod/EndDate")))
                if last < first:
                    continue
                patterns = {p.get("id"): p for p in service.findall("StandardService/JourneyPattern")}
                default_profile = service.find("OperatingProfile")
                dates_by_profile = {}
                for journey in journeys[service.findtext("ServiceCode")]:
                    pattern = patterns[journey.findtext("JourneyPatternRef")]
                    direction = pattern.findtext("Direction")
                    if direction not in ("inbound", "outbound"):
                        continue
                    profile = journey.find("OperatingProfile")
                    if profile is None:
                        profile = default_profile
                    if profile is None:
                        profile = ET.Element("OperatingProfile")
                    key = ET.tostring(profile)
                    if key not in dates_by_profile:
                        dates_by_profile[key] = tuple(calendar_days(profile, first, last, holidays))
                    dates = dates_by_profile[key]
                    if not dates:
                        continue
                    day_shift = int(journey.findtext("DepartureDayShift", "0")) * 1440
                    calls = [(station_id(line, raw), None if minute is None else minute + day_shift, can_alight)
                             for raw, minute, can_alight in journey_stop_calls(pattern, sections, journey)]
                    if calls and calls[-1][0] is not None:
                        scheduled_journeys.append((line, direction, [call for call in calls if call[0]], dates))
    add_departures(first_last, scheduled_journeys, night_tube)


def parse_national_rail(payload, routes, days, first_last, night_tube=None):
    directions = defaultdict(list)
    stations_by_line = defaultdict(set)
    for route in routes.values():
        line = route["operator"]
        if line in NATIONAL_RAIL_LINES.values():
            directions[line].append((route["direction"].split(":", 1)[0], route["stops"]))
            stations_by_line[line].update(EQUIVALENT_STATIONS.get(stop, stop) for stop in route["stops"])

    @lru_cache(maxsize=None)
    def match_pattern(line, stops):
        matching = set()
        for direction, pattern in directions[line]:
            ordered = iter(pattern)
            matched = []
            for stop in stops:
                match = next((candidate for candidate in ordered
                              if EQUIVALENT_STATIONS.get(candidate, candidate) == stop), None)
                if match is None:
                    break
                matched.append(match)
            else:
                matching.add((direction, tuple(matched)))
        return next(iter(matching)) if len(matching) == 1 else None

    with zipfile.ZipFile(io.BytesIO(payload)) as archive:
        def rows(name):
            with archive.open(f"{name}.txt") as stream:
                yield from csv.DictReader(io.TextIOWrapper(stream, encoding="utf-8-sig"))

        formatted_days = {day.strftime("%Y%m%d"): day for day in days}
        dates_by_service = defaultdict(set)
        for row in rows("calendar"):
            dates_by_service[row["service_id"]].update(
                day for key, day in formatted_days.items()
                if row["start_date"] <= key <= row["end_date"]
                and row[WEEKDAYS[day.weekday()].lower()] == "1"
            )
        for row in rows("calendar_dates"):
            day = formatted_days.get(row["date"])
            if day is not None:
                dates = dates_by_service[row["service_id"]]
                if row["exception_type"] == "1":
                    dates.add(day)
                elif row["exception_type"] == "2":
                    dates.discard(day)
        trips = {row["trip_id"]: (NATIONAL_RAIL_LINES[row["route_id"]], dates_by_service[row["service_id"]])
                 for row in rows("trips") if row["route_id"] in NATIONAL_RAIL_LINES and dates_by_service[row["service_id"]]}
        parents = {r["stop_id"]: r["parent_station"] or r["stop_id"] for r in rows("stops")}
        calls_by_trip = defaultdict(list)
        # Read the large stop-times file once and retain only TfL services in the date window.
        for row in rows("stop_times"):
            if row["trip_id"] not in trips:
                continue
            stop_id = row["stop_id"]
            line, _ = trips[row["trip_id"]]
            parent = parents.get(stop_id)
            station = NATIONAL_RAIL_STATION_ALIASES.get(line, {}).get(parent, parent)
            if line == "elizabeth":
                station = ELIZABETH_PLATFORM_STATIONS.get(stop_id[:-1], station)
            station = EQUIVALENT_STATIONS.get(station, station)
            time = row["departure_time"]
            minute = seconds(time) // 60 if time and row["pickup_type"] in ("", "0") else None
            can_alight = row["drop_off_type"] in ("", "0")
            calls_by_trip[row["trip_id"]].append((int(row["stop_sequence"]), station, minute, can_alight))

        scheduled_journeys = []
        for trip, raw_calls in calls_by_trip.items():
            line, dates = trips[trip]
            calls = [(stop, minute, can_alight) for _, stop, minute, can_alight in sorted(raw_calls)]
            if not calls or calls[-1][0] not in stations_by_line[line]:
                continue
            known_calls = [call for call in calls if call[0] in stations_by_line[line]]
            match = match_pattern(line, tuple(stop for stop, _, _ in known_calls))
            if match is not None:
                direction, stop_ids = match
                remapped_calls = [(stop, minute, can_alight)
                                  for stop, (_, minute, can_alight) in zip(stop_ids, known_calls)]
                scheduled_journeys.append((line, direction, remapped_calls, dates))
        add_departures(first_last, scheduled_journeys, night_tube)


def first_last_catalogue(first_last, night_tube=None):
    stations = defaultdict(lambda: defaultdict(list))
    for (stop, line, direction, destination), times in sorted(first_last.items()):
        row = {
            "direction": direction,
            "destinationId": destination,
            "times": {day.isoformat(): limits for day, limits in sorted(times.items())},
        }
        if night_tube and (flags := night_tube.get((stop, line, direction, destination))):
            row["nightTube"] = {day.isoformat(): flag for day, flag in sorted(flags.items())}
        stations[stop][line].append(row)
    return stations
