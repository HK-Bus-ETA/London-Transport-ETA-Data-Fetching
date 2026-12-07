"""Read dated TfL rail replacement bus services from TransXChange."""

from collections import defaultdict
from datetime import date, timedelta
from functools import lru_cache
import hashlib
import io
import re
import xml.etree.ElementTree as ET
import zipfile


OPERATOR = "rail_replacement_bus"
TIMETABLE_URLS = (
    "https://tfl.gov.uk/tfl/syndication/feeds/journey-planner-timetables.zip",
    "https://tops.tfl.gov.uk/tfl/syndication/feeds/journey-planner-timetables.zip",
)
WEEKDAYS = ("Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday", "Sunday")
PUBLIC_HOLIDAYS = {
    "New Year’s Day": "NewYearsDay", "Good Friday": "GoodFriday", "Easter Monday": "EasterMonday",
    "Early May bank holiday": "MayDay", "Spring bank holiday": "SpringBank",
    "Summer bank holiday": "LateSummerBankHolidayNotScotland", "Christmas Day": "ChristmasDay",
    "Boxing Day": "BoxingDay",
}
DURATION = re.compile(r"PT(?:(\d+)H)?(?:(\d+)M)?(?:(\d+)S)?")


def seconds(value):
    if ":" in value:
        hours, minutes, secs = map(int, value.split(":"))
    else:
        hours, minutes, secs = (int(part or "0") for part in DURATION.fullmatch(value).groups())
    return hours * 3600 + minutes * 60 + secs


def calendar_days(profile, first, last, holidays):
    regular = profile.find("RegularDayType/DaysOfWeek")
    weekdays = set(range(7)) if regular is None else set()
    if regular is not None:
        for item in regular:
            if item.tag == "Weekend":
                weekdays.update((5, 6))
            else:
                start, _, end = item.tag.partition("To")
                weekdays.update(range(WEEKDAYS.index(start), WEEKDAYS.index(end or start) + 1))

    def dates_for(path):
        return {
            (date.fromisoformat(item.findtext("StartDate")), date.fromisoformat(item.findtext("EndDate")))
            for item in profile.findall(path + "/DateRange")
        }

    included = dates_for("SpecialDaysOperation/DaysOfOperation")
    excluded = dates_for("SpecialDaysOperation/DaysOfNonOperation")
    holiday_in = {item.tag for item in profile.findall("BankHolidayOperation/DaysOfOperation/*")}
    holiday_out = {item.tag for item in profile.findall("BankHolidayOperation/DaysOfNonOperation/*")}
    for offset in range((last - first).days + 1):
        day = first + timedelta(days=offset)
        holiday = holidays.get(day)
        if any(start <= day <= end for start, end in excluded):
            continue
        if any(start <= day <= end for start, end in included):
            yield day
        elif holiday_in.intersection(holiday or ()) or (
            day.weekday() in weekdays and not holiday_out.intersection(holiday or ())
        ):
            yield day


@lru_cache(maxsize=1)
def grid_transformer():
    from pyproj import Transformer
    return Transformer.from_crs("EPSG:27700", "EPSG:4326", always_xy=True)


def stop_data(point):
    name = point.findtext("Descriptor/CommonName")
    location = point.find("Place/Location")
    if name is None or location is None:
        return None
    lon, lat = location.findtext("Longitude"), location.findtext("Latitude")
    if lon is not None and lat is not None:
        lng, lat = float(lon), float(lat)
    else:
        east, north = location.findtext("Easting"), location.findtext("Northing")
        if east is None or north is None:
            return None
        lng, lat = grid_transformer().transform(float(east), float(north))
    stop = {"name": name, "lat": round(lat, 6), "lng": round(lng, 6)}
    indicator = point.findtext("Descriptor/Indicator", "").strip()
    if re.fullmatch(r"(?i)stop [a-z0-9]+", indicator):
        stop["remark"] = f"({indicator})"
    return stop


def calls_for_journey(pattern, sections, journey):
    return [(stop, minute) for stop, minute, _ in journey_stop_calls(pattern, sections, journey)]


def journey_stop_calls(pattern, sections, journey):
    links = [link for ref in pattern.findtext("JourneyPatternSectionRefs").split() for link in sections[ref]]
    overrides = {link.findtext("JourneyPatternTimingLinkRef"): link for link in journey.findall("VehicleJourneyTimingLink")}
    elapsed = seconds(journey.findtext("DepartureTime"))
    calls = []
    for link in links:
        override = overrides.get(link.get("id"))
        origin = link.find("From")
        activity = origin.findtext("Activity", "pickUpAndSetDown")
        if override is not None:
            activity = override.findtext("From/Activity", activity)
        if activity != "pass":
            minute = elapsed // 60 if activity in ("pickUp", "pickUpAndSetDown") else None
            calls.append((origin.findtext("StopPointRef"), minute, activity in ("setDown", "pickUpAndSetDown")))
        run = link.findtext("RunTime", "PT0M")
        wait = link.findtext("To/WaitTime", "PT0M")
        if override is not None:
            run = override.findtext("RunTime", run)
            wait = override.findtext("To/WaitTime", wait)
        elapsed += seconds(run) + seconds(wait)
    if links:
        link = links[-1]
        last = link.find("To")
        activity = last.findtext("Activity", "setDown")
        if (override := overrides.get(link.get("id"))) is not None:
            activity = override.findtext("To/Activity", activity)
        calls.append((last.findtext("StopPointRef"), None, activity in ("setDown", "pickUpAndSetDown")))
    return calls


def replacement_bus_archive(payload):
    with zipfile.ZipFile(io.BytesIO(payload)) as outer:
        name = next((name for name in outer.namelist() if name.upper().startswith("REPLACEMENT BUSES")), None)
        if name is None:
            raise ValueError("TfL Journey Planner ZIP has no replacement bus archive")
        return outer.read(name)


def replacement_buses(payload, known_stops, today, holiday_events, live_lines=()):
    schedules = defaultdict(lambda: defaultdict(lambda: defaultdict(set)))
    stops = {}
    holidays = {
        date.fromisoformat(event["date"]): {"AllBankHolidays", PUBLIC_HOLIDAYS.get(event["title"].replace("'", "’"), "")}
        for event in holiday_events
    }
    live_ids = defaultdict(set)
    for line in live_lines:
        if line.get("modeName") == "replacement-bus":
            for label in (line["id"], line.get("name", "")):
                live_ids[re.sub(r"[^A-Z0-9]", "", label.upper())].add(line["id"])
    with zipfile.ZipFile(io.BytesIO(payload)) as archive:
        xml_names = sorted(name for name in archive.namelist() if name.lower().endswith(".xml"))
        if not xml_names:
            raise ValueError("TfL replacement bus archive has no timetable XML")
        for name in xml_names:
            root = ET.fromstring(archive.read(name))
            for element in root.iter():
                element.tag = element.tag.rsplit("}", 1)[-1]
            for point in root.findall("StopPoints/StopPoint"):
                stop_id = point.findtext("AtcoCode")
                if stop_id not in known_stops and stop_id not in stops:
                    stop = stop_data(point)
                    if stop is not None:
                        stops[stop_id] = stop
            sections = {
                section.get("id"): section.findall("JourneyPatternTimingLink")
                for section in root.findall("JourneyPatternSections/JourneyPatternSection")
            }
            journeys = defaultdict(list)
            for journey in root.findall("VehicleJourneys/VehicleJourney"):
                journeys[journey.findtext("ServiceRef")].append(journey)
            for service in root.findall("Services/Service"):
                service_code = service.findtext("ServiceCode")
                family = service_code.rsplit("-", 1)[0]
                lines = {
                    line.get("id"): re.sub(r"[^A-Z0-9]", "", line.findtext("LineName").upper())
                    for line in service.findall("Lines/Line")
                }
                first = max(today - timedelta(days=1), date.fromisoformat(service.findtext("OperatingPeriod/StartDate")))
                last = date.fromisoformat(service.findtext("OperatingPeriod/EndDate"))
                if first > last:
                    continue
                patterns = {
                    pattern.get("id"): pattern for pattern in service.findall("StandardService/JourneyPattern")
                }
                service_profile = service.find("OperatingProfile")
                if service_profile is None:
                    service_profile = ET.Element("OperatingProfile")
                dates_by_profile = {}
                for journey in journeys[service_code]:
                    profile = journey.find("OperatingProfile")
                    if profile is None:
                        profile = service_profile
                    profile_key = ET.tostring(profile)
                    if profile_key not in dates_by_profile:
                        dates_by_profile[profile_key] = list(calendar_days(profile, first, last, holidays))
                    dates = dates_by_profile[profile_key]
                    if not dates:
                        continue
                    pattern = patterns[journey.findtext("JourneyPatternRef")]
                    calls = calls_for_journey(pattern, sections, journey)
                    stop_ids = tuple(stop_id for stop_id, _ in calls)
                    if len(stop_ids) < 2 or any(s not in known_stops and s not in stops for s in stop_ids):
                        continue
                    number = lines[journey.findtext("LineRef")]
                    direction = pattern.findtext("Direction")
                    if not number or not direction:
                        continue
                    schedule = schedules[number, family, direction][stop_ids]
                    for day in dates:
                        if day < today and not any(minute is not None and minute >= 1440 for _, minute in calls):
                            continue
                        for index, (_, minute) in enumerate(calls):
                            if minute is not None:
                                schedule[day, index].add(minute)

    families = defaultdict(set)
    for number, family, _ in schedules:
        families[number].add(family)
    routes = {}
    used_stops = set()
    for (number, family, direction), patterns in sorted(schedules.items()):
        ordered = sorted(patterns.items(), key=lambda item: (-len(item[1]), -len(item[0]), item[0]))
        for variant, (stop_ids, schedule) in enumerate(ordered, 1):
            dates = sorted({day for day, _ in schedule})
            if not dates:
                continue
            key = hashlib.sha256("|".join(stop_ids).encode()).hexdigest()[:12]
            dates_with_departures = {
                day.isoformat(): [sorted(schedule.get((day, index), ())) for index in range(len(stop_ids))]
                for day in dates
            }
            first_stop = [sorted(schedule.get((dates[0] + timedelta(days=offset), 0), ()))
                          for offset in range((dates[-1] - dates[0]).days + 1)]
            route = {
                "number": number, "operator": OPERATOR, "direction": f"{direction}:{family}",
                "variant": variant, "stops": stop_ids,
                "origin": (known_stops.get(stop_ids[0]) or stops[stop_ids[0]])["name"],
                "destination": (known_stops.get(stop_ids[-1]) or stops[stop_ids[-1]])["name"],
                "firstStopTimetable": {"firstDate": dates[0].isoformat(), "departures": first_stop},
                "replacementTimetable": dates_with_departures,
            }
            if len(live_ids[number]) == 1 and len(families[number]) == 1:
                route["replacementLiveLine"] = next(iter(live_ids[number]))
            routes[f"rrb_{number}_{family}_{direction}_{key}"] = route
            used_stops.update(stop_ids)
    return routes, {key: value for key, value in stops.items() if key in used_stops}
