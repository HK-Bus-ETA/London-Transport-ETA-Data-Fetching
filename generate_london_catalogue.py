#!/usr/bin/env python3
"""Build the static London bus catalogue from the TfL Unified API."""

import argparse
import concurrent.futures
from collections import defaultdict
from datetime import date, datetime, timedelta
from functools import lru_cache, partial
import heapq
import hashlib
import io
import json
import math
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
import zipfile
from zoneinfo import ZoneInfo

from generate_national_rail_geo_map import (
    annotate_pay_as_you_go, generate_geo_map, load_geo_tracks, match_geo_tracks, refresh_geo_station_metadata,
)
from generate_national_rail_map_stations import generate as generate_national_rail_map, refresh_station_metadata
from london_osi import OSI_URL, out_of_station_interchanges
from london_rail_first_last import (
    NATIONAL_RAIL_GTFS,
    NATIONAL_RAIL_LINES,
    first_last_catalogue,
    parse_national_rail,
    parse_tfl_rail,
    rail_archive,
    service_days,
)
from london_replacement_buses import (
    OPERATOR as REPLACEMENT_BUS,
    TIMETABLE_URLS,
    replacement_bus_archive,
    replacement_buses,
)
from london_station_info import TOPOLOGY_PATH, build_station_info, read_stations
from london_rail_access import build_map_access


API = "https://api.tfl.gov.uk"
IBUS = "https://ibus.data.tfl.gov.uk"
BANK_HOLIDAYS = "https://www.gov.uk/bank-holidays.json"
SPLASH_MANIFEST = "https://splash.londontransporteta.co.uk/splash.json"
OPERATOR = "buses"
BUS_FLAT_FARE = "£1.85"
# Physical platform faces on the same track, keyed by TfL stop ID.
RAIL_SAME_TRACK_PLATFORMS = {
    "940GZZLUASG": [["2", "3"]],  # Arnos Grove Piccadilly
    "940GZZLUBKG": [["1A", "2"]],  # Barking District
    "940GZZDLCAN": [["1", "2"], ["3", "4"], ["5", "6"]],  # Canary Wharf DLR
    "940GZZLUCKS": [["2", "3"]],  # Cockfosters Piccadilly
    "940GZZLUGGN": [["1", "2"], ["3", "4"]],  # Golders Green Northern
    "940GZZLULGN": [["2", "3"]],  # Loughton Central
    "940GZZLUMDN": [["1", "2"], ["3", "4"]],  # Morden Northern
    "910GNORWDJ": [["1", "2"]],  # Norwood Junction Windrush
    "940GZZLUSTD": [["3", "3A"]],  # Stratford Central
    "940GZZDLTWG": [["1", "2"]],  # Tower Gateway DLR
    "940GZZLUUXB": [["2", "3"]],  # Uxbridge Metropolitan and Piccadilly
    "940GZZLUWCY": [["2", "3"]],  # White City Central
}
STOP_DIRECTIONS = {
    "N": "Northbound", "NE": "North-eastbound", "E": "Eastbound", "SE": "South-eastbound",
    "S": "Southbound", "SW": "South-westbound", "W": "Westbound", "NW": "North-westbound",
}
RAIL_MODES = ("tube", "dlr", "overground", "elizabeth-line", "tram")
USER_AGENT = "LondonTransportETA/1.0"
RAIL_STATION_DATA = "rail-station-data.json"
RAIL_MAP_ACCESS = "rail-map-access-v1.json"
NATIONAL_RAIL_STATIONS = "national-rail-stations.json"
TRAFFIC_CAMERAS = "traffic-cameras.json"
NATIONAL_RAIL_MAP_STOP_IDS = Path(__file__).with_name("national-rail-map-stop-ids.json")
# TfL lists these destinations on its bus blinds and live bus pages.
# Key by terminal ID so the override cannot rename a short turn.
HEADSIGNS = {
    ("129", "490009963Q"): "Lewisham Shopping Centre",
    ("129", "490002391MB"): "Gallions Reach, Great Eastern Quay",
}


class TflClient:
    def __init__(self, app_key, requests_per_minute):
        self.app_key = app_key
        self.interval = 60 / requests_per_minute
        self.lock = threading.Lock()
        self.next_request = 0.0

    def get(self, path, *, allow_missing=False, **params):
        if self.app_key:
            params["app_key"] = self.app_key
        url = f"{API}/{path}"
        if params:
            url += "?" + urllib.parse.urlencode(params)
        request = urllib.request.Request(url, headers={
            "Accept": "application/json",
            "User-Agent": USER_AGENT,
        })
        for attempt in range(4):
            with self.lock:
                wait = max(0, self.next_request - time.monotonic())
                time.sleep(wait)
                self.next_request = time.monotonic() + self.interval
            try:
                with urllib.request.urlopen(request, timeout=30) as response:
                    return json.load(response)
            except urllib.error.HTTPError as error:
                if allow_missing and error.code == 404:
                    if attempt == 3:
                        return None
                    time.sleep(2 ** attempt)
                    continue
                if error.code not in (429, 500, 502, 503, 504) or attempt == 3:
                    raise RuntimeError(f"TfL HTTP {error.code} for {path}") from None
                if error.code == 429:
                    retry_after = error.headers.get("Retry-After", "")
                    delay = int(retry_after) if retry_after.isdecimal() else 60
                    with self.lock:
                        self.next_request = max(self.next_request, time.monotonic() + delay)
                else:
                    time.sleep(2 ** attempt)
            except (urllib.error.URLError, TimeoutError, json.JSONDecodeError):
                if attempt == 3:
                    raise RuntimeError(f"Could not read TfL data for {path}") from None
                time.sleep(2 ** attempt)

    def route(self, line_id, *, allow_missing=False):
        return self.get(f"Line/{urllib.parse.quote(line_id, safe='')}/Route/Sequence/all",
                        allow_missing=allow_missing,
                        serviceTypes="Regular,Night", excludeCrowding="true")


def download(url):
    request = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    for attempt in range(3):
        try:
            with urllib.request.urlopen(request, timeout=45) as response:
                return response.read()
        except urllib.error.HTTPError as error:
            if error.code == 404 or attempt == 2:
                raise
        except (urllib.error.URLError, TimeoutError):
            if attempt == 2:
                raise
        time.sleep(2 ** attempt)


@lru_cache(maxsize=1)
def download_journey_planner(url):
    return download(url)


def ibus_archive(version, name):
    path = f"Base_Version_{version}/{urllib.parse.quote(name)}_{version}.zip"
    with zipfile.ZipFile(io.BytesIO(download(f"{IBUS}/{path}"))) as archive:
        return [ET.fromstring(archive.read(entry)) for entry in archive.namelist() if entry.endswith(".xml")]


def load_ibus_patterns(catalogue, version):
    stop_codes = {
        row.get("aStop_Point_Idx"): row.findtext("NaPTAN_Code")
        for root in ibus_archive(version, "Stop_Point") for row in root.findall("Stop_Point")
    }
    destinations = {
        row.get("aDestination_Idx"): row.findtext("Long_Destination_Name")
        for root in ibus_archive(version, "Destination") for row in root.findall("Destination")
    }
    routes = catalogue["routes"]
    by_endpoints = defaultdict(list)
    for key, route in routes.items():
        by_endpoints[route["number"].lower(), route["direction"], route["stops"][0], route["stops"][-1]].append(key)

    lines = {route["number"].lower() for route in routes.values()}
    contracts = {
        row.get("aContract_Line_No"): row.findtext("Service_Line_No", "").strip().lower()
        for root in ibus_archive(version, "Line") for row in root.findall("Line")
    }
    contracts = {contract: line for contract, line in contracts.items() if contract and line in lines}

    def match_patterns(contract):
        try:
            roots = ibus_archive(version, f"Pattern_data_{contract}")
        except (OSError, ET.ParseError, zipfile.BadZipFile):
            return None
        directions = {"1": "outbound", "2": "inbound"}
        productive = {
            row.get("aPattern_Idx"): directions[row.findtext("Direction")]
            for root in roots for row in root.findall("Pattern")
            if row.findtext("Type") == "1" and row.findtext("Direction") in directions
        }
        ordered_stops = defaultdict(list)
        for root in roots:
            for row in root.findall("Stop_In_Pattern"):
                pattern = row.get("aPattern_Idx")
                stop = stop_codes.get(row.get("aStop_Point_Idx"))
                if pattern in productive and stop:
                    destination = destinations.get(row.get("aDestination_Idx"))
                    ordered_stops[pattern].append((int(row.findtext("Sequence_No")), stop, destination, row.get("aStop_In_Pattern_Idx").encode()))
        line = contracts[contract]
        matches, timing_stops, labels = {}, {}, set()
        for pattern, points in ordered_stops.items():
            points.sort(key=lambda point: point[0])
            stop_ids = [point[1] for point in points]
            terminal = stop_ids[-1]
            name = points[-1][2]
            if name and name.strip():
                labels.add(((line, terminal), name.strip()))
            candidates = by_endpoints[line, productive[pattern], stop_ids[0], terminal]
            exact = [key for key in candidates if list(routes[key]["stops"]) == stop_ids]
            if len(exact) == 1:
                matches[pattern] = exact[0]
                timing_stops[pattern] = tuple(point[3] for point in points)
            elif len(candidates) == 1:
                matches[pattern] = candidates[0]
        return matches, timing_stops, labels

    patterns, timing_stops, names, missing = {}, {}, defaultdict(set), 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
        for result in pool.map(match_patterns, contracts):
            if result is None:
                missing += 1
                continue
            matches, journey_stops, labels = result
            patterns.update(matches)
            timing_stops.update(journey_stops)
            for key, name in labels:
                names[key].add(name)
    if missing:
        print(f"iBus pattern files unavailable for {missing} contracts", file=sys.stderr)
    return patterns, timing_stops, {key: next(iter(values)) for key, values in names.items() if len(values) == 1}


IBUS_DRIVES = re.compile(
    rb'<Journey_Drive_Time aJourney_Idx="(\d+)" aStop_In_Pattern_From_Idx="(\d+)" '
    rb'aStop_In_Pattern_To_Idx="(\d+)">\s*<Drive_Time>(\d+)</Drive_Time>'
)
IBUS_WAITS = re.compile(
    rb'<Journey_Wait_Time aJourney_Idx="(\d+)" aStop_In_Pattern_Idx="(\d+)">\s*'
    rb'<Wait_Time>(\d+)</Wait_Time>'
)


def add_journey_times(archive, journeys):
    drives, waits = defaultdict(dict), defaultdict(dict)
    for name in archive.namelist():
        if name.startswith("Journey_Drive_Time_"):
            for row in IBUS_DRIVES.finditer(archive.read(name)):
                if row[1] in journeys:
                    drives[row[1]][row[2]] = (row[3], int(row[4]))
        elif name.startswith("Journey_Wait_Time_"):
            for row in IBUS_WAITS.finditer(archive.read(name)):
                if row[1] in journeys:
                    waits[row[1]][row[2]] = int(row[3])

    stats = {}
    stop_departures = {}
    incomplete = set()
    for trip, (key, stops, time, days) in journeys.items():
        links = drives.get(trip)
        if not links:
            incomplete.add(key)
            continue
        dwell = waits.get(trip, {})
        dates = stop_departures.setdefault(key, {})
        trip_departures = [time // 60]
        weight = len(days)
        segments = stats.get(key)
        if segments is None:
            segments = stats[key] = [[0] * 50 for _ in stops[1:]]
        for segment, first, last in zip(segments, stops, stops[1:]):
            onward, duration = first, 0
            for _ in range(len(links)):
                if onward == last or onward not in links:
                    break
                onward, seconds = links[onward]
                duration += seconds + dwell.get(onward, 0)
            if onward != last:
                break
            hour = (time // 3600 % 24 + 1) * 2
            segment[0] += duration * weight
            segment[1] += weight
            segment[hour] += duration * weight
            segment[hour + 1] += weight
            time += duration
            trip_departures.append(time // 60)
        if len(trip_departures) != len(stops):
            incomplete.add(key)
            continue
        for day in days:
            if day not in dates:
                dates[day] = [set() for _ in stops[:-1]]
            for row, minute in zip(dates[day], trip_departures):
                row.add(minute)
    return stats, stop_departures, incomplete


def load_ibus_departures(version, pattern_keys, timing_stops, days):
    prefix = f"Base_Version_{version}/"
    query = urllib.parse.urlencode({"list-type": "2", "delimiter": "/", "prefix": prefix})
    listing = ET.fromstring(download(f"https://s3-eu-west-1.amazonaws.com/ibus.data.tfl.gov.uk/?{query}"))
    agencies = [node.text.rstrip("/").rsplit("/", 1)[-1] for node in listing.findall(".//{*}CommonPrefixes/{*}Prefix")]
    if not agencies:
        raise RuntimeError("TfL did not list any iBus schedules")

    def read_agency(agency):
        path = f"{prefix}{agency}/schedule_{agency}_{version}.zip"
        by_route = defaultdict(lambda: [set() for _ in days])
        journeys = {}
        incomplete = set()
        with zipfile.ZipFile(io.BytesIO(download(f"{IBUS}/{path}"))) as archive:
            block_days = defaultdict(set)
            for name in archive.namelist():
                if not name.startswith("Block_CalendarDay_"):
                    continue
                with archive.open(name) as stream:
                    for _, row in ET.iterparse(stream, events=("end",)):
                        if row.tag == "Block_CalendarDay":
                            on_day = days.get(row.get("aCalendar_Day"))
                            if on_day is not None and row.findtext("Block_Runs_On_Day") == "1":
                                block_days[row.get("aBlock_Idx")].add(on_day)
                            row.clear()
            for name in archive.namelist():
                if not name.startswith(f"Journey_{agency}_"):
                    continue
                with archive.open(name) as stream:
                    for _, row in ET.iterparse(stream, events=("end",)):
                        if row.tag != "Journey":
                            continue
                        pattern = row.get("aPattern_Idx")
                        key = pattern_keys.get(pattern)
                        block = block_days.get(row.get("aBlock_Idx"))
                        if key and block and row.findtext("Type") == "1":
                            start_time = int(row.findtext("Start_Time"))
                            for on_day in block:
                                by_route[key][on_day].add(start_time // 60)
                            if pattern in timing_stops:
                                journeys[row.get("aJourney_Idx").encode()] = key, timing_stops[pattern], start_time, block
                            else:
                                incomplete.add(key)
                        row.clear()
            stats, stop_departures, missing_timings = add_journey_times(archive, journeys) if journeys else ({}, {}, set())
        return by_route, stats, stop_departures, incomplete | missing_timings

    scheduled = defaultdict(lambda: [set() for _ in days])
    travel_times = {}
    dated = {}
    incomplete = set()
    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        for records, stats, stop_departures, missing_timings in pool.map(read_agency, agencies):
            incomplete.update(missing_timings)
            for key, dates in stop_departures.items():
                route_dates = dated.setdefault(key, {})
                for day, rows in dates.items():
                    if day not in route_dates:
                        route_dates[day] = rows
                    else:
                        for target, minutes in zip(route_dates[day], rows):
                            target.update(minutes)
            for key, departures in records.items():
                for target, minutes in zip(scheduled[key], departures):
                    target.update(minutes)
            for key, segments in stats.items():
                if key not in travel_times:
                    travel_times[key] = segments
                else:
                    for target, values in zip(travel_times[key], segments):
                        for i, value in enumerate(values):
                            target[i] += value
    return scheduled, travel_times, {key: dates for key, dates in dated.items() if key not in incomplete}


def bus_stop_calendar(stop_ids, first_date, days_count, dates):
    # Most dates reuse a weekly profile. Store each set of stop times once.
    profiles, profile_indices, day_profiles = [], {}, []
    empty = [()] * (len(stop_ids) - 1)
    for day in range(days_count):
        profile = tuple(tuple(sorted(times)) for times in dates.get(day, empty))
        index = profile_indices.get(profile)
        if index is None:
            index = len(profiles)
            profile_indices[profile] = index
            profiles.append(profile)
        day_profiles.append(index)
    return {"stopIds": stop_ids, "firstDate": first_date, "dayProfiles": day_profiles, "profiles": profiles}


def apply_ibus_metadata(catalogue, output):
    print("Matching iBus route patterns and scheduled destinations", flush=True)
    base = ET.fromstring(download(f"{IBUS}/Base_Version.xml"))
    version = base.findtext("Base_Version", "")
    if not re.fullmatch(r"[0-9]{8}", version):
        raise ValueError("Unexpected iBus base version")
    patterns, timing_stops, headsigns = load_ibus_patterns(catalogue, version)
    count = apply_headsigns(catalogue, headsigns)
    print(f"Matched scheduled destinations for {count}/{len(catalogue['routes'])} patterns", flush=True)

    today = datetime.now(ZoneInfo("Europe/London")).date()
    first = max(today - timedelta(days=2), date.fromisoformat(base.findtext("Valid_From")[:10]))
    end = min(today + timedelta(days=7), date.fromisoformat(base.findtext("Valid_To")[:10]))
    days = {(first + timedelta(days=i)).isoformat(): i for i in range((end - first).days)}
    if not days or not patterns:
        raise RuntimeError("TfL iBus data does not cover the current timetable")
    print("Fetching first-stop departures and journey times from iBus schedules", flush=True)
    schedules, travel_times, dated = load_ibus_departures(version, patterns, timing_stops, days)
    if not schedules:
        raise RuntimeError("TfL returned no first-stop departures")
    for route in catalogue["routes"].values():
        route.pop("firstStopTimetable", None)
    for key, departures in schedules.items():
        catalogue["routes"][key]["firstStopTimetable"] = {
            "firstDate": first.isoformat(),
            "departures": [sorted(minutes) for minutes in departures],
        }
    print(f"Matched first-stop schedules for {len(schedules)}/{len(catalogue['routes'])} patterns", flush=True)

    times_dir = output / "bus-journey-times"
    times_dir.mkdir(parents=True, exist_ok=True)
    for key, route in catalogue["routes"].items():
        segments = travel_times.get(key)
        averages = [[round(total / count) if count else None for total, count in zip(stats[::2], stats[1::2])]
                    for stats in segments] if segments else []
        write_atomic(times_dir / f"{key}.json", encode({
            "stopIds": route["stops"], "seconds": averages,
        }))
    print(f"Matched journey times for {len(travel_times)}/{len(catalogue['routes'])} patterns", flush=True)

    timetable_dir = output / "bus-stop-timetables"
    timetable_dir.mkdir(parents=True, exist_ok=True)
    for key, route in catalogue["routes"].items():
        path = timetable_dir / f"{key}.json"
        if key in dated:
            calendar = bus_stop_calendar(route["stops"], first.isoformat(), len(days), dated[key])
            write_atomic(path, encode(calendar))
        else:
            path.unlink(missing_ok=True)
    print(f"Matched dated stop timetables for {len(dated)}/{len(catalogue['routes'])} patterns", flush=True)


def apply_headsigns(catalogue, headsigns):
    count = 0
    for route in catalogue["routes"].values():
        key = route["number"].lower(), route["stops"][-1]
        name = headsigns.get(key) or HEADSIGNS.get(key)
        if name:
            route["destination"] = name
            count += 1
    return count


def complete_bus_patterns(data):
    # stopPointSequences can contain links in a branch graph. orderedLineRoutes
    # describes the actual passenger journeys through those links.
    by_direction = defaultdict(list)
    points = {}
    for section in data.get("stopPointSequences", []):
        direction = section.get("direction")
        route_points = section.get("stopPoint", [])
        if direction in ("inbound", "outbound") and len(route_points) >= 2:
            ids = tuple(point["id"] for point in route_points)
            by_direction[direction].append((ids, section))
            points.update((point["id"], point) for point in route_points)

    edges = {
        direction: {edge for ids, _ in sections for edge in zip(ids, ids[1:])}
        for direction, sections in by_direction.items()
    }
    ordered = defaultdict(dict)
    for journey in data.get("orderedLineRoutes", []):
        ids = tuple(journey.get("naptanIds", []))
        if len(ids) < 2:
            continue
        pairs = set(zip(ids, ids[1:]))
        directions = [direction for direction, links in edges.items() if pairs <= links]
        if len(directions) == 1:
            ordered[directions[0]][ids] = pairs

    for direction, sections in by_direction.items():
        journeys = ordered[direction]
        covered = set().union(*journeys.values())
        if len(sections) <= 1 or not journeys or covered != edges[direction]:
            yield from (section for _, section in sections)
            continue
        # The longest journey is the primary variant. Reuse its original
        # starting section key where possible so existing favourites still resolve.
        candidates = sorted(journeys, key=lambda ids: -len(ids))
        for ids in candidates:
            sources = [(stops, section) for stops, section in sections if ids[:len(stops)] == stops]
            source = max(sources, key=lambda pair: len(pair[0]))[1] if sources else sections[0][1]
            yield {
                "direction": direction,
                "branchId": source["branchId"],
                "stopPoint": [points[stop_id] for stop_id in ids],
            }


def refresh_bus_branches(catalogue, client):
    by_direction = defaultdict(list)
    for key, route in catalogue["routes"].items():
        if route["operator"] == OPERATOR:
            by_direction[route["number"].lower(), route["direction"]].append(key)
    lines = sorted({line for (line, _), keys in by_direction.items() if len(keys) > 1})
    print(f"Refreshing complete bus journeys for {len(lines)} lines with multiple patterns", flush=True)
    replacements, new_stops = {}, {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
        for line, data in zip(lines, pool.map(client.route, lines)):
            if not add_line(replacements, new_stops, line, data):
                raise RuntimeError(f"No bus routes returned for {line}")
    targeted = set(lines)
    catalogue["routes"] = {
        **{key: route for key, route in catalogue["routes"].items()
           if not (route["operator"] == OPERATOR and route["number"].lower() in targeted)},
        **replacements,
    }
    for key, value in new_stops.items():
        catalogue["stops"].setdefault(key, value)



def add_line(routes, stops, line_id, data):
    count = 0
    seen_patterns = set()
    for pattern in complete_bus_patterns(data):
        direction = pattern["direction"]
        points = pattern["stopPoint"]
        if direction not in ("inbound", "outbound") or len(points) < 2:
            continue
        stop_ids = tuple(point["id"] for point in points)
        identity = direction, stop_ids
        if identity in seen_patterns:
            continue
        seen_patterns.add(identity)
        for point in points:
            stop = {
                "name": point["name"],
                "lat": point["lat"],
                "lng": point["lon"],
            }
            if point.get("stopLetter"):
                stop["letter"] = point["stopLetter"]
            stops.setdefault(point["id"], stop)
        origin, terminal = points[0], points[-1]
        key = f"{line_id}_{direction}_{pattern['branchId']}"
        if key in routes:
            key += "_" + hashlib.sha256("|".join(stop_ids).encode()).hexdigest()[:12]
        routes[key] = {
            "number": line_id.upper(),
            "operator": OPERATOR,
            "direction": direction,
            "variant": count + 1,
            "origin": origin["name"],
            "destination": terminal["name"],
            "stops": stop_ids,
        }
        count += 1
    return count


RAIL_STATION_SUFFIX = re.compile(
    r" (?:London Overground Station|Elizabeth line Station|Underground Station|Overground Station|DLR Station|Railway Station|Rail Station|Train Station|Tramlink Stop|Tram Stop|Tram Station|Station)$",
    re.IGNORECASE,
)


def rail_station_name(name):
    label = name.strip()
    if label.casefold() == "battersea power station":
        return label
    return RAIL_STATION_SUFFIX.sub("", label)



def add_rail_line(routes, stops, line_id, data):
    points = {point["id"]: point for point in data.get("stations", [])}
    directions = defaultdict(set)
    for sequence in data.get("stopPointSequences", []):
        direction = sequence.get("direction")
        if direction not in ("inbound", "outbound"):
            continue
        route_points = sequence["stopPoint"]
        points.update((point["id"], point) for point in route_points)
        for first, second in zip(route_points, route_points[1:]):
            directions[first["id"], second["id"]].add(direction)

    seen = set()
    for pattern in data.get("orderedLineRoutes", []):
        stop_ids = tuple(pattern["naptanIds"])
        if len(stop_ids) < 2 or stop_ids in seen or any(stop not in points for stop in stop_ids):
            continue
        votes = [match for pair in zip(stop_ids, stop_ids[1:]) for match in directions[pair]]
        inbound, outbound = votes.count("inbound"), votes.count("outbound")
        if inbound == outbound:
            continue
        direction = "inbound" if inbound > outbound else "outbound"
        seen.add(stop_ids)
        digest = hashlib.sha256("|".join(stop_ids).encode()).hexdigest()[:12]
        origin, destination = stop_ids[0], stop_ids[-1]
        names = [name.strip() for name in pattern.get("name", "").split("&harr;", 1)]
        if len(names) != 2 or not all(names):
            names = [points[origin]["name"], points[destination]["name"]]
        for stop_id in stop_ids:
            point = points[stop_id]
            stops.setdefault(stop_id, {"name": rail_station_name(point["name"]), "lat": point["lat"], "lng": point["lon"]})
        routes[f"{line_id}_{direction}_{digest}"] = {
            "number": line_id.upper(),
            "operator": line_id,
            "direction": f"{direction}:{digest}",
            "variant": 1,
            "origin": rail_station_name(names[0]),
            "destination": rail_station_name(names[1]),
            "stops": stop_ids,
        }
    return len(seen)


def refresh_rail(catalogue, client):
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
        line_groups = pool.map(lambda mode: client.get(f"Line/Mode/{mode}"), RAIL_MODES)
        line_ids = sorted({line["id"] for lines in line_groups for line in lines})
        rail_routes, rail_stops, sequences = {}, {}, {}
        for line, data in zip(line_ids, pool.map(client.route, line_ids)):
            sequences[line] = data
            if not add_rail_line(rail_routes, rail_stops, line, data):
                raise RuntimeError(f"No complete TfL rail paths for {line}")
    if not rail_routes:
        raise RuntimeError("TfL returned no rail routes")
    buses = {key: route for key, route in catalogue["routes"].items() if route["operator"] in (OPERATOR, REPLACEMENT_BUS)}
    bus_stops = {stop for route in buses.values() for stop in route["stops"]}
    catalogue["routes"] = {**buses, **rail_routes}
    catalogue["stops"] = {**{key: value for key, value in catalogue["stops"].items() if key in bus_stops}, **rail_stops}
    print(f"Matched {len(line_ids)} TfL rail lines, {len(rail_routes)} patterns and {len(rail_stops)} station IDs", flush=True)
    return sequences


GLA_TRACKS = "https://gis.london.gov.uk/arcgis/rest/services/apps/cultural_infrastructure_map_context_layers/MapServer"
RAIL_TRACK_NAMES = {
    "bakerloo": "Bakerloo Line", "central": "Central Line", "circle": "Circle Line",
    "district": "District Line", "hammersmith-city": "Hammersmith and City Line", "jubilee": "Jubilee Line",
    "metropolitan": "Metropolitan Line", "northern": "Northern Line", "piccadilly": "Piccadilly Line",
    "victoria": "Victoria Line", "waterloo-city": "Waterloo and City Line",
    "dlr": "Docklands Light Railway", "tram": "Tram",
}


def read_track_layer(layer, field):
    paths = defaultdict(list)
    offset = 0
    while True:
        params = urllib.parse.urlencode({
            "where": "1=1", "f": "geojson", "outSR": 4326, "outFields": field or "objectid",
            "orderByFields": "objectid", "resultOffset": offset, "resultRecordCount": 2000,
        })
        data = json.loads(download(f"{GLA_TRACKS}/{layer}/query?{params}"))
        if "features" not in data:
            raise RuntimeError(f"London Datastore geometry unavailable for layer {layer}")
        features = data["features"]
        for feature in features:
            geometry = feature.get("geometry") or {}
            kind = geometry.get("type")
            coordinates = geometry.get("coordinates", [])
            key = feature["properties"].get(field) if field else None
            if kind == "LineString":
                paths[key].append(coordinates)
            elif kind == "MultiLineString":
                paths[key].extend(coordinates)
        if len(features) < 2000:
            return paths
        offset += len(features)


def track_distance(a, b):
    # Project locally for distance comparisons around London, in approximate kilometres.
    return 111.2 * math.hypot((a[0] - b[0]) * 0.62, a[1] - b[1])


class TrackGraph:
    def __init__(self, paths, connect_gaps=True):
        self.edges = set()
        endpoints = set()
        self.neighbours = defaultdict(dict)
        for path in paths:
            points = [tuple(round(float(v), 6) for v in item[:2]) for item in path]
            if points:
                endpoints.update((points[0], points[-1]))
            for a, b in zip(points, points[1:]):
                if a != b:
                    self.edges.add(tuple(sorted((a, b))))
        self.snap_edges = defaultdict(list)
        for a, b in sorted(self.edges):
            west, east = sorted((a[0], b[0]))
            south, north = sorted((a[1], b[1]))
            for x in range(math.floor(west * 100), math.floor(east * 100) + 1):
                for y in range(math.floor(south * 100), math.floor(north * 100) + 1):
                    self.snap_edges[x, y].append((a, b))
            distance = track_distance(a, b)
            self.neighbours[a][b] = distance
            self.neighbours[b][a] = distance

        # Separate parts of the published track can meet within a few metres.
        # Only bridge loose ends, and penalise crossings over those gaps.
        if not connect_gaps:
            return
        nearby = defaultdict(list)
        for point in sorted(p for p in endpoints if len(self.neighbours[p]) == 1):
            x, y = (math.floor(v * 2000) for v in point)
            for dx in (-1, 0, 1):
                for dy in (-1, 0, 1):
                    for other in nearby[x + dx, y + dy]:
                        distance = track_distance(point, other)
                        if distance <= 0.04 and other not in self.neighbours[point]:
                            self.neighbours[point][other] = distance * 3 + 0.025
                            self.neighbours[other][point] = distance * 3 + 0.025
            nearby[x, y].append(point)

    def snaps(self, stop, limit=1, tolerance=0.22):
        lng, lat = stop
        matches = []
        nearby = {edge
                  for x in range(math.floor((lng - 0.006) * 100), math.floor((lng + 0.006) * 100) + 1)
                  for y in range(math.floor((lat - 0.004) * 100), math.floor((lat + 0.004) * 100) + 1)
                  for edge in self.snap_edges.get((x, y), ())}
        for a, b in nearby:
            if not min(a[0], b[0]) - 0.006 <= lng <= max(a[0], b[0]) + 0.006:
                continue
            if not min(a[1], b[1]) - 0.004 <= lat <= max(a[1], b[1]) + 0.004:
                continue
            x, y = (b[0] - a[0]) * 0.62, b[1] - a[1]
            along = (((lng - a[0]) * 0.62) * x + (lat - a[1]) * y) / (x*x + y*y)
            along = max(0, min(1, along))
            point = (a[0] + along * (b[0] - a[0]), a[1] + along * (b[1] - a[1]))
            distance = track_distance(stop, point)
            if distance < tolerance:
                matches.append((distance, (a, b), point))
        results = []
        for distance, edge, point in sorted(matches):
            if not any(point == previous and set(edge).intersection(previous_edge) for _, previous_edge, previous in results):
                results.append((distance, edge, point))
                if len(results) >= limit:
                    break
        return results

    def match(self, first, last, direct_distance):
        if not first or not last:
            return None
        limit = 3 * direct_distance + 0.3
        path = self.path(first[0][1:], last[0][1:], limit)
        length = sum(track_distance(a, b) for a, b in zip(path, path[1:])) if path else limit
        if path and length <= 1.8 * direct_distance + 0.10:
            return path
        # Try nearby parallel tracks when the nearest edges are disconnected
        # or would send the route on a detour.
        best, result = limit, path
        for first_offset, *source in first:
            for last_offset, *target in last:
                penalty = 3 * (first_offset + last_offset)
                if penalty >= best:
                    continue
                candidate = self.path(source, target, best - penalty)
                if candidate and candidate[0] != candidate[-1]:
                    cost = sum(track_distance(a, b) for a, b in zip(candidate, candidate[1:])) + penalty
                    if cost < best:
                        best, result = cost, candidate
        return result

    def path(self, source, target, max_length):
        edge, start = source
        end_edge, end = target
        if edge == end_edge:
            return [start, end] if start != end else None
        distances = {point: track_distance(start, point) for point in edge}
        parents = {}
        queue = [(distance, point) for point, distance in distances.items()]
        heapq.heapify(queue)
        best_distance, last = max_length, None
        while queue:
            distance, point = heapq.heappop(queue)
            if distance >= best_distance:
                break
            if distance != distances[point]:
                continue
            if point in end_edge:
                total = distance + track_distance(point, end)
                if total < best_distance:
                    best_distance, last = total, point
            for neighbor, cost in self.neighbours[point].items():
                new_distance = distance + cost
                if new_distance < min(distances.get(neighbor, math.inf), best_distance):
                    distances[neighbor], parents[neighbor] = new_distance, point
                    heapq.heappush(queue, (new_distance, neighbor))
        if last is None:
            return None
        path = [end, last]
        while last in parents:
            last = parents[last]
            path.append(last)
        path.append(start)
        return list(reversed(path))


    def forward_match(self, first, last, max_cost):
        # Route from every plausible outgoing track in one search. At a large
        # station the closest projections can all be on the wrong platforms.
        arrivals = defaultdict(list)
        for offset, edge, end in last:
            for point in edge:
                arrivals[point].append((3 * offset + track_distance(point, end), end))
        queue, distances, parents = [], {}, {}
        for offset, edge, start in first:
            for point in edge:
                state = point, start
                cost = 3 * offset + track_distance(start, point)
                if cost < distances.get(state, math.inf):
                    distances[state] = cost
                    heapq.heappush(queue, (cost, state))
        best, result = max_cost, None
        while queue:
            cost, state = heapq.heappop(queue)
            if cost >= best:
                break
            if cost != distances[state]:
                continue
            point, previous = state
            for remainder, end in arrivals.get(point, ()):
                if cost + remainder < best and self.forward_turn(previous, point, end):
                    best, result = cost + remainder, (state, end)
            for neighbor, length in self.neighbours[point].items():
                next_state = neighbor, point
                next_cost = cost + length
                if next_cost < min(distances.get(next_state, math.inf), best) and self.forward_turn(previous, point, neighbor):
                    distances[next_state], parents[next_state] = next_cost, state
                    heapq.heappush(queue, (next_cost, next_state))
        if result is None:
            return None
        state, end = result
        path = [end, state[0]]
        while state in parents:
            state = parents[state]
            path.append(state[0])
        path.append(state[1])
        return list(reversed(path))

    @staticmethod
    def forward_turn(previous, point, following):
        if point == previous or point == following:
            return True
        dx, dy = (point[0] - previous[0]) * 0.62, point[1] - previous[1]
        ex, ey = (following[0] - point[0]) * 0.62, following[1] - point[1]
        dot = dx * ex + dy * ey
        return dot >= 0 or dot * dot <= 0.0676 * (dx * dx + dy * dy) * (ex * ex + ey * ey)


OSM_API = "https://api.openstreetmap.org/api/0.6"
OSM_RAIL_NETWORKS = {
    7225135: "tube", 7225139: "overground", 7225140: "dlr", 9680851: "tram", 9789693: "elizabeth",
}
OSM_TRACK_TAGS = {"rail", "subway", "light_rail", "tram", "narrow_gauge"}


def osm_members(relation):
    return [member["ref"] for member in relation.get("members", []) if member["type"] == "relation"]


def osm_relations(ids):
    ids = sorted(set(ids))
    records = {}
    for first in range(0, len(ids), 35):
        joined = ",".join(map(str, ids[first:first+35]))
        data = json.loads(download(f"{OSM_API}/relations.json?relations={joined}"))
        records.update((item["id"], item) for item in data["elements"])
    return records


def osm_line_id(network, tags):
    if network not in ("tube", "overground"):
        return network
    name = tags.get("ref", "") if network == "tube" else tags.get("name", "")
    name = re.sub(r"\s+line.*$", "", name.lower().replace("&", "and"))
    key = re.sub(r"[^a-z0-9]+", "-", name).strip("-")
    return {"hammersmith-and-city": "hammersmith-city", "waterloo-and-city": "waterloo-city"}.get(key, key)


def osm_relation_tracks(data):
    nodes = {item["id"]: (item["lon"], item["lat"]) for item in data if item["type"] == "node"}
    relations = [item for item in data if item["type"] == "relation" and item.get("tags", {}).get("type") == "route"]
    ways = {member["ref"] for relation in relations for member in relation["members"]
            if member["type"] == "way" and not member["role"].startswith(("platform", "stop"))}
    return [
        [nodes[node] for node in item["nodes"] if node in nodes]
        for item in data
        if item["type"] == "way" and item["id"] in ways and item.get("tags", {}).get("railway") in OSM_TRACK_TAGS
    ]


def read_osm_tracks():
    roots = osm_relations(OSM_RAIL_NETWORKS)
    masters = osm_relations(member for relation in roots.values() for member in osm_members(relation))
    route_lines = defaultdict(list)
    for identifier, root in roots.items():
        network = OSM_RAIL_NETWORKS[identifier]
        for master_id in osm_members(root):
            master = masters[master_id]
            line = osm_line_id(network, master.get("tags", {}))
            route_lines[line].extend(osm_members(master))
    routes = osm_relations(identifier for ids in route_lines.values() for identifier in ids)
    selected_routes = []
    for line, ids in route_lines.items():
        directions = {}
        for identifier in ids:
            tags = routes[identifier].get("tags", {})
            terminals = tuple(sorted((tags.get("from", ""), tags.get("to", ""))))
            key = (terminals, tags.get("via", "")) if all(terminals) else identifier
            directions.setdefault(key, identifier)
        selected_routes.extend((line, route) for route in directions.values())

    def full_tracks(pair):
        line, identifier = pair
        data = json.loads(download(f"{OSM_API}/relation/{identifier}/full.json"))
        return line, osm_relation_tracks(data["elements"])

    tracks = defaultdict(list)
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        for line, paths in pool.map(full_tracks, selected_routes):
            tracks[line].extend(paths)
    return {line: list(dict.fromkeys(tuple(path) for path in paths if len(path) >= 2))
            for line, paths in tracks.items()}


def publish_osm_rail_waypoints(catalogue, output):
    override_file = Path(__file__).with_name("rail-waypoint-overrides.json")
    overrides = {}
    if override_file.is_file():
        overrides = {
            (link["line"], link["from"], link["to"]): link["path"]
            for link in json.loads(override_file.read_bytes())["links"]
        }
    source = output / "rail-track-sources" / "openstreetmap.json"
    cached = json.loads(source.read_bytes()) if source.is_file() else {}
    tracks = cached.get("lines", {})
    if not tracks or time.time() - cached.get("updated", 0) > 30 * 86400:
        try:
            tracks = read_osm_tracks()
        except (OSError, ValueError, KeyError) as error:
            print(f"OpenStreetMap track refresh failed: {error}", file=sys.stderr)
        else:
            source.parent.mkdir(parents=True, exist_ok=True)
            write_atomic(source, encode({
                "updated": int(time.time()), "lines": tracks,
                "attribution": "© OpenStreetMap contributors",
                "license": "https://www.openstreetmap.org/copyright",
            }))

    graphs, snapped, pairs = {}, {}, {}
    covered = total = 0
    for route in catalogue["routes"].values():
        line = route["operator"]
        if line in (OPERATOR, REPLACEMENT_BUS):
            continue
        links = list(zip(route["stops"], route["stops"][1:]))
        if line not in tracks and not any((line, first, last) in overrides for first, last in links):
            continue
        if line not in graphs:
            graphs[line] = TrackGraph(tracks.get(line, []), connect_gaps=False)
        graph = graphs[line]
        segments = []
        for first, last in links:
            # Use the directed track for verified links that the shortest-path
            # graph cannot model, such as the one-way Terminal 4 loop.
            override = overrides.get((line, first, last))
            if override is not None:
                total += 1
                covered += 1
                segments.append(override)
                continue
            a, b = sorted((first, last))
            key = line, a, b
            if key not in pairs:
                coordinates = [(catalogue["stops"][stop]["lng"], catalogue["stops"][stop]["lat"]) for stop in (a, b)]
                for stop, position in zip((a, b), coordinates):
                    if (line, stop) not in snapped:
                        snapped[line, stop] = graph.snaps(position, limit=8, tolerance=0.25)
                direct = track_distance(*coordinates)
                path = graph.match(snapped[line, a], snapped[line, b], direct)
                if path is None:
                    # A station entrance may be farther from the platform, or
                    # nearer to the platforms for another branch at an interchange.
                    first_candidates, last_candidates = (graph.snaps(point, limit=32, tolerance=0.35) for point in coordinates)
                    path = graph.match(first_candidates, last_candidates, direct)
                if path:
                    length = sum(track_distance(p, q) for p, q in zip(path, path[1:]))
                    if length < direct * 0.6 or length > max(2.2 * direct, direct + 0.5):
                        path = None
                pairs[key] = path
            path = pairs[key]
            total += 1
            covered += path is not None
            segments.append(path[::-1] if path is not None and first != a else path)
        pattern = route["direction"].split(":", 1)[1]
        destination = output / "rail-waypoints-osm" / line / f"{pattern}.json"
        destination.parent.mkdir(parents=True, exist_ok=True)
        write_atomic(destination, encode(segments))
    print(f"Matched OpenStreetMap track geometry for {covered}/{total} rail links", flush=True)


def publish_rail_waypoints(catalogue, output, client, rail_sequences=None):
    print("Matching rail paths to London Datastore and TfL route geometry", flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        pending = {
            layer: pool.submit(read_track_layer, layer, field)
            for layer, field in ((9, "line"), (12, "title"), (18, None), (19, None))
        }
        layers = {}
        for layer, future in pending.items():
            try:
                layers[layer] = future.result()
            except (OSError, RuntimeError, ValueError) as error:
                print(f"Skipping London Datastore track layer {layer}: {error}", file=sys.stderr)
                layers[layer] = {}
    tube = layers[9]
    national = layers[18].get(None, []) + layers[19].get(None, [])
    regional = national + tube.get("London Overground", [])
    graphs = {
        key: TrackGraph(tube.get(name, []))
        for key, name in RAIL_TRACK_NAMES.items()
    }
    graphs["elizabeth"] = TrackGraph(layers[12].get("Crossrail", []) + national)
    graphs["overground"] = TrackGraph(regional)

    rail_lines = sorted({route["operator"] for route in catalogue["routes"].values()} - {OPERATOR, REPLACEMENT_BUS})
    if rail_sequences is None:
        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
            rail_sequences = dict(zip(rail_lines, pool.map(client.route, rail_lines)))
    fallback_graphs = {
        line: TrackGraph(path for shape in rail_sequences[line].get("lineStrings", []) for path in json.loads(shape))
        for line in rail_lines
    }
    pair_paths, snapped, fallback_snaps = {}, {}, {}
    routes_written = curved_pairs = total_pairs = missing_pairs = fallback_pairs = 0
    for route in catalogue["routes"].values():
        operator = route["operator"]
        if operator in (OPERATOR, REPLACEMENT_BUS):
            continue
        line = operator if operator in graphs else "overground"
        graph = graphs[line]
        ids = route["stops"]
        segments, matched = [], 0
        for a, b in zip(ids, ids[1:]):
            cache_key = operator, min(a, b), max(a, b)
            a_id, b_id = cache_key[1:]
            if cache_key not in pair_paths:
                stops = catalogue["stops"]
                coordinates = [(stops[stop]["lng"], stops[stop]["lat"]) for stop in (a_id, b_id)]
                for stop, point in zip((a_id, b_id), coordinates):
                    if (line, stop) not in snapped:
                        snapped[line, stop] = graph.snaps(point, limit=8, tolerance=0.30)
                path = graph.match(snapped[line, a_id], snapped[line, b_id], track_distance(*coordinates))
                used_fallback = path is None
                if used_fallback:
                    fallback = fallback_graphs[operator]
                    for stop, point in zip((a_id, b_id), coordinates):
                        if (operator, stop) not in fallback_snaps:
                            fallback_snaps[operator, stop] = fallback.snaps(point, limit=4, tolerance=0.12)
                    path = fallback.match(fallback_snaps[operator, a_id], fallback_snaps[operator, b_id], track_distance(*coordinates))
                pair_paths[cache_key] = path, used_fallback
            path, used_fallback = pair_paths[cache_key]
            total_pairs += 1
            missing_pairs += path is None
            fallback_pairs += path is not None and used_fallback
            if path is not None:
                if a != a_id:
                    path = path[::-1]
                matched += 1
                curved_pairs += len(path) > 2
                if segments and segments[-1] and segments[-1][-1] != path[0]:
                    path = [segments[-1][-1], *path]
            segments.append(path)
        if matched:
            pattern = route["direction"].split(":", 1)[1]
            destination = output / "rail-waypoints" / operator / f"{pattern}.json"
            destination.parent.mkdir(parents=True, exist_ok=True)
            write_atomic(destination, encode(segments))
            routes_written += 1
    print(f"Wrote {routes_written} rail waypoint files: {curved_pairs}/{total_pairs} detailed links, "
          f"{fallback_pairs} filled using TfL routes, {missing_pairs} without a matched shape", flush=True)
    publish_osm_rail_waypoints(catalogue, output)



def encode(value):
    return json.dumps(value, ensure_ascii=False, allow_nan=False, separators=(",", ":"), sort_keys=True).encode()


def write_atomic(path, content):
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as stream:
        temp_path = Path(stream.name)
        try:
            stream.write(content)
            stream.close()
            temp_path.chmod(0o644)
            os.replace(temp_path, path)
        finally:
            temp_path.unlink(missing_ok=True)


def restore_bus_routes(catalogue, line_ids, previous_dir, output_dir):
    if previous_dir is None:
        raise RuntimeError(f"No previous catalogue for TfL bus routes: {', '.join(line_ids)}")
    version = json.loads((previous_dir / "manifest.json").read_bytes())["version"]
    if not re.fullmatch(r"[a-f0-9]{64}", version):
        raise RuntimeError("Invalid previous catalogue version")
    content = (previous_dir / f"data-{version}.json").read_bytes()
    if hashlib.sha256(content).hexdigest() != version:
        raise RuntimeError("Previous catalogue hash does not match its manifest")
    previous = json.loads(content)
    routes = {
        key: route for key, route in previous["routes"].items()
        if route["operator"] == OPERATOR and route["number"].lower() in line_ids
    }
    missing = set(line_ids) - {route["number"].lower() for route in routes.values()}
    if missing:
        raise RuntimeError(f"No previous route data for TfL bus routes: {', '.join(sorted(missing))}")
    for key, route in routes.items():
        for stop in route["stops"]:
            catalogue["stops"].setdefault(stop, previous["stops"][stop])
        catalogue["routes"][key] = route
        for directory in ("bus-journey-times", "bus-stop-timetables"):
            source = previous_dir / directory / f"{key}.json"
            if source.is_file():
                destination = output_dir / directory / source.name
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source, destination)


def refresh_traffic_cameras(client, output_dir, previous_dir):
    destination = output_dir / TRAFFIC_CAMERAS
    try:
        cameras = {}
        for item in client.get("Place/Type/JamCam"):
            name = item.get("commonName")
            camera_id = item.get("id", "").removeprefix("JamCams_")
            lat, lng = item.get("lat"), item.get("lon")
            if not name or not re.fullmatch(r"\d+\.\d+", camera_id):
                continue
            if not (isinstance(lat, (int, float)) and 0 < lat <= 90
                    and isinstance(lng, (int, float)) and -180 <= lng <= 180):
                continue
            properties = {entry.get("key"): entry.get("value") for entry in item.get("additionalProperties", [])}
            video = properties.get("videoUrl")
            image = properties.get("imageUrl")
            if not (isinstance(video, str) and video.startswith("https://")
                    and isinstance(image, str) and image.startswith("https://")):
                continue
            cameras[camera_id] = {"id": camera_id, "name": name, "lat": lat, "lng": lng,
                                  "videoUrl": video, "imageUrl": image}
        if not cameras:
            raise RuntimeError("TfL returned no usable JamCams")
    except (RuntimeError, TypeError, AttributeError) as error:
        print(f"Could not refresh TfL traffic cameras: {error}", file=sys.stderr)
        previous = (previous_dir or output_dir) / TRAFFIC_CAMERAS
        if previous.is_file():
            write_atomic(destination, previous.read_bytes())
            return "cached"
        return "unavailable"
    write_atomic(destination, encode([cameras[key] for key in sorted(cameras)]))
    print(f"Wrote {len(cameras)} TfL traffic camera locations")
    return "fresh"


def generate(args):
    app_key = os.environ.get("TFL_APP_KEY")
    client = TflClient(app_key, args.requests_per_minute or (450 if app_key else 45))
    line_ids = sorted({line.strip().lower() for line in args.routes.split(",")}) if args.routes else sorted({
        line["id"] for line in client.get("Line/Mode/bus")
    })
    if not line_ids or any(not re.fullmatch(r"[a-z0-9-]+", line_id) for line_id in line_ids):
        raise RuntimeError("No valid TfL bus line IDs")
    routes, stops = {}, {}
    unavailable = []
    stale_bus_lines = []
    fetch_route = client.route if args.routes else partial(client.route, allow_missing=True)
    print(f"Fetching {len(line_ids)} TfL lines", flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
        for i, (line_id, data) in enumerate(zip(line_ids, pool.map(fetch_route, line_ids)), 1):
            if data is None:
                stale_bus_lines.append(line_id)
            else:
                mode = data.get("mode")
                add = add_line if mode == "bus" else add_rail_line
                if mode not in ("bus", *RAIL_MODES) or not add(routes, stops, line_id, data):
                    unavailable.append(line_id)
            if i % 50 == 0:
                print(f"Fetched {i}/{len(line_ids)} lines", flush=True)
    if unavailable:
        print(f"TfL returned no usable stop sequences for: {', '.join(unavailable)}", file=sys.stderr)
    if not routes:
        raise RuntimeError("TfL returned no bus route patterns")
    catalogue = {"routes": routes, "stops": stops}
    bus_routes = {key: route for key, route in routes.items() if route["operator"] == OPERATOR}
    if bus_routes:
        apply_ibus_metadata({"routes": bus_routes, "stops": stops}, args.output_dir)
    if stale_bus_lines:
        restore_bus_routes(catalogue, stale_bus_lines, args.previous_catalogue_dir, args.output_dir)
    rail_sequences = refresh_rail(catalogue, client) if not args.routes else None
    if any(route["operator"] not in (OPERATOR, REPLACEMENT_BUS) for route in catalogue["routes"].values()):
        publish_rail_waypoints(catalogue, args.output_dir, client, rail_sequences)
        update_rail_station_info(catalogue, client, args.output_dir if not args.routes else None)
    if not args.routes:
        traffic_camera_status = refresh_traffic_cameras(client, args.output_dir, args.previous_catalogue_dir)
        replacement_status = refresh_replacement_buses(catalogue, client, args.output_dir)
        publish_replacement_bus_waypoints(catalogue, args.output_dir, client)
        if actions_output := os.environ.get("GITHUB_OUTPUT"):
            with open(actions_output, "a", encoding="utf-8") as stream:
                print(f"replacement_status={replacement_status}", file=stream)
                print(f"traffic_camera_status={traffic_camera_status}", file=stream)
    station_data = fetch_rail_station_data(catalogue, args.output_dir if not args.routes else None)
    output = publish(catalogue, args.output_dir, station_data)
    print(f"Wrote {len(catalogue['routes'])} patterns and {len(catalogue['stops'])} stop IDs to {output}")
    if stale_bus_lines:
        lines = ", ".join(stale_bus_lines)
        print(f"Retained previous data for TfL bus routes after repeated HTTP 404: {lines}", file=sys.stderr)
        if actions_output := os.environ.get("GITHUB_OUTPUT"):
            with open(actions_output, "a", encoding="utf-8") as stream:
                print(f"stale_bus_lines={lines}", file=stream)
        else:
            raise RuntimeError(f"Catalogue includes stale TfL bus route data: {lines}")


def replacement_stop_name(name):
    words = re.findall(r"[a-z0-9]+", name.lower())
    abbreviations = {"stn": "station", "hosp": "hospital", "jct": "junction", "rd": "road", "st": "street"}
    return tuple(abbreviations.get(word, word) for word in words)


def replacement_bus_segments(path, stop_points, stops):
    locations = [(stop["lng"], stop["lat"]) for stop in stops]
    tolerance = 0.15
    if track_distance(path[0], locations[0]) > tolerance or track_distance(path[-1], locations[-1]) > tolerance:
        return None

    anchors = [0]
    previous = 0
    for stop in locations[1:-1]:
        closest = None
        best = tolerance
        for index in range(previous + 1, len(path) - 1):
            distance = track_distance(path[index], stop)
            if distance <= best:
                closest = index
                best = distance
            elif closest is not None and distance > tolerance:
                # Use the first visit to this stop. A loop may pass it again later.
                break
        anchors.append(closest)
        if closest is not None:
            previous = closest
    anchors.append(len(path) - 1)

    # A planner polyline can skip part of a journey it still lists in its stops.
    # Keep its other sections only when the planner confirms each missing stop.
    for index, anchor in enumerate(anchors[1:-1], 1):
        if anchor is None and (
            len(stop_points) not in (len(stops) - 2, len(stops) - 1)
            or replacement_stop_name(stop_points[index - 1].get("name") or "") != replacement_stop_name(stops[index]["name"])
        ):
            return None
    return [
        path[first:last + 1] if first is not None and last is not None else None
        for first, last in zip(anchors, anchors[1:])
    ]


def replacement_bus_waypoints(route, stops, today, client):
    stop_ids = route["stops"]
    route_stops = [stops[stop] for stop in stop_ids]
    number = route["number"]
    departures = [
        datetime.fromisoformat(day) + timedelta(minutes=minute)
        for day, timetable in route["replacementTimetable"].items()
        for minute in timetable[0]
    ]
    departures = sorted(
        {departure for departure in departures if departure.date() >= today},
        key=lambda departure: (departure.date(), abs(departure.hour * 60 + departure.minute - 720), departure),
    )
    if not departures:
        return None

    another_day = next((item for item in departures if item.date() != departures[0].date()), None)
    samples = [departures[0], another_day or (departures[1] if len(departures) > 1 else None)]
    origin = urllib.parse.quote(stop_ids[0], safe="")
    destination = urllib.parse.quote(stop_ids[-1], safe="")
    best_segments = None
    best_count = 0
    for departure in filter(None, samples):
        start = departure - timedelta(minutes=2)
        try:
            plan = client.get(
                f"Journey/JourneyResults/{origin}/to/{destination}",
                date=start.strftime("%Y%m%d"), time=start.strftime("%H%M"),
                timeIs="departing", mode="replacement-bus",
            )
        except RuntimeError:
            continue
        for journey in (plan.get("journeys") or []):
            for leg in (journey.get("legs") or []):
                if (leg.get("mode") or {}).get("id") != "replacement-bus":
                    continue
                names = {
                    re.sub(r"[^A-Z0-9]", "", (option.get("name") or "").upper())
                    for option in (leg.get("routeOptions") or [])
                }
                if not names.intersection((number, f"REPLACEMENTBUS{number}", f"RAILREPLACEMENTBUS{number}")):
                    continue
                try:
                    raw = json.loads(leg["path"]["lineString"])
                    path = [(round(lng, 6), round(lat, 6)) for lat, lng in raw]
                except (KeyError, TypeError, ValueError):
                    continue
                if len(path) < 2 or any(not (-180 <= lng <= 180 and -90 <= lat <= 90) for lng, lat in path):
                    continue
                segments = replacement_bus_segments(path, leg["path"].get("stopPoints") or [], route_stops)
                if segments is None:
                    continue
                matched = sum(segment is not None for segment in segments)
                if matched == len(segments):
                    return segments
                if matched > best_count:
                    best_segments = segments
                    best_count = matched
    return best_segments


def publish_replacement_bus_waypoints(catalogue, output_dir, client):
    routes = {key: route for key, route in catalogue["routes"].items() if route["operator"] == REPLACEMENT_BUS}
    if not routes:
        return
    today = datetime.now(ZoneInfo("Europe/London")).date()

    def load(route):
        return replacement_bus_waypoints(route, catalogue["stops"], today, client)

    destination = output_dir / "replacement-bus-waypoints"
    written = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        for key, segments in zip(routes, pool.map(load, routes.values())):
            if segments:
                destination.mkdir(parents=True, exist_ok=True)
                write_atomic(destination / f"{key}.json", encode(segments))
                written += 1
    print(f"Matched TfL waypoints for {written}/{len(routes)} rail replacement bus patterns", flush=True)


def refresh_replacement_buses(catalogue, client, output_dir):
    try:
        live_lines = client.get("Line/Mode/replacement-bus")
    except RuntimeError as error:
        print(f"TfL replacement bus live route list unavailable: {error}", file=sys.stderr)
        live_lines = []
    try:
        holidays = json.loads(download(BANK_HOLIDAYS))["england-and-wales"]["events"]
    except (OSError, ValueError, KeyError) as error:
        print(f"GOV.UK bank holidays unavailable for replacement buses: {error}", file=sys.stderr)
        holidays = []
    today = datetime.now(ZoneInfo("Europe/London")).date()
    regular_routes = {key: route for key, route in catalogue["routes"].items() if route["operator"] != REPLACEMENT_BUS}
    regular_stop_ids = {stop for route in regular_routes.values() for stop in route["stops"]}
    regular_stops = {key: stop for key, stop in catalogue["stops"].items() if key in regular_stop_ids}
    cache = output_dir / "replacement-timetables" / "replacement-buses.zip"
    sources = (*TIMETABLE_URLS, cache) if cache.is_file() else TIMETABLE_URLS
    warning = "::warning title=Rail replacement timetable download::" if os.environ.get("GITHUB_ACTIONS") else ""
    for source in sources:
        try:
            archive = cache.read_bytes() if source == cache else replacement_bus_archive(download_journey_planner(source))
            routes, stops = replacement_buses(archive, regular_stops, today, holidays, live_lines)
        except (OSError, ValueError, KeyError, ET.ParseError, zipfile.BadZipFile) as error:
            print(f"{warning}Rail replacement timetable unavailable from {source}: {error}", flush=True)
            continue
        if source == cache:
            print("Using cached TfL rail replacement timetables", flush=True)
        else:
            cache.parent.mkdir(parents=True, exist_ok=True)
            write_atomic(cache, archive)
            print(f"Downloaded rail replacement timetables from {source}", flush=True)
        break
    else:
        print("No usable rail replacement timetables. Publishing regular bus and rail data.", flush=True)
        return "unavailable"
    catalogue["routes"] = {**regular_routes, **routes}
    catalogue["stops"] = {**regular_stops, **stops}
    print(f"Matched {len(routes)} dated rail replacement bus patterns", flush=True)
    return "cached" if source == cache else "fresh"


def update_rail_station_info(catalogue, client, output_dir=None):
    try:
        points = read_stations(client, RAIL_MODES)
        topology = download(f"{API}/{TOPOLOGY_PATH}")
        info = build_station_info(catalogue, points, topology)
        if info:
            catalogue["railStationInfo"] = info
        print(f"Matched station facilities, access and fare zones for {len(info)} station IDs", flush=True)
    except (RuntimeError, OSError, KeyError, ValueError, zipfile.BadZipFile) as error:
        print(f"TfL station metadata unavailable: {error}", file=sys.stderr)
        if output_dir is not None:
            warn_map_access_unavailable(error)
        return
    if output_dir is not None:
        try:
            output = output_dir / RAIL_MAP_ACCESS
            previous = json.loads(output.read_bytes()) if output.is_file() else None
            access = build_map_access(info, topology, previous)
            output.parent.mkdir(parents=True, exist_ok=True)
            write_atomic(output, encode(access))
            print(f"Wrote access and lift layout for {len(access['topology'])} rail stations", flush=True)
        except (OSError, ValueError, KeyError, TypeError, zipfile.BadZipFile) as error:
            warn_map_access_unavailable(error)


def warn_map_access_unavailable(error):
    warning = "::warning title=Rail map accessibility::" if os.environ.get("GITHUB_ACTIONS") else ""
    print(f"{warning}Could not refresh the Tube map accessibility snapshot: {error}", file=sys.stderr)
    if actions_output := os.environ.get("GITHUB_OUTPUT"):
        with open(actions_output, "a", encoding="utf-8") as stream:
            print("rail_map_access_stale=true", file=stream)


def refresh_national_rail_stations(catalogue, output_dir, archive, service_date):
    output = output_dir / NATIONAL_RAIL_STATIONS
    previous = json.loads(output.read_bytes()) if output.is_file() else {"boards": {}, "stops": {}}
    current = previous
    routing_fresh = False
    warning = "::warning title=National Rail station data::" if os.environ.get("GITHUB_ACTIONS") else ""
    if archive is not None:
        try:
            stop_ids = json.loads(NATIONAL_RAIL_MAP_STOP_IDS.read_bytes())
            generated = generate_national_rail_map(archive, catalogue, stop_ids, service_date)
            if not generated["boards"] or not generated["stops"]:
                raise ValueError("No National Rail boards matched the map")
            current = generated
            routing_fresh = True
        except (OSError, ValueError, KeyError, TypeError, zipfile.BadZipFile) as error:
            print(f"{warning}National Rail direction data unavailable: {error}", flush=True)
    if current["boards"]:
        incomplete = refresh_station_metadata(current, previous["boards"])
        annotate_pay_as_you_go(current["boards"].values())
        if incomplete:
            print(f"{warning}National Rail station details could not be refreshed for {', '.join(incomplete)}", flush=True)
        output_dir.mkdir(parents=True, exist_ok=True)
        write_atomic(output, encode(current))
        print(f"Wrote {len(current['boards'])} National Rail boards to {output}", flush=True)
        status = "fresh" if routing_fresh and len(incomplete) < len(current["boards"]) else "cached"
    else:
        print(f"{warning}No National Rail station snapshot is available", flush=True)
        status = "unavailable"
    if archive is not None:
        try:
            topology = download(f"{API}/{TOPOLOGY_PATH}")
            geographic = generate_geo_map(archive, topology, service_date, current["boards"])
            output_dir.mkdir(parents=True, exist_ok=True)
            geographic_output = output_dir / "national-rail-geo-map.json"
            previous_geo = json.loads(geographic_output.read_bytes()) if geographic_output.is_file() else {}
            incomplete = refresh_geo_station_metadata(geographic, previous_geo.get("stations", ()), current["boards"])
            if incomplete:
                print(f"{warning}National Rail geographic station details unavailable for {len(incomplete)} stations", flush=True)
            try:
                tracks = load_geo_tracks(output_dir / "rail-track-sources" / "national-rail-osm.json", geographic["segments"])
                match_geo_tracks(geographic, tracks, TrackGraph, track_distance, previous_geo.get("segments", ()))
            except (OSError, RuntimeError, ValueError, KeyError) as error:
                print(f"{warning}National Rail track geometry unavailable: {error}", flush=True)
                match_geo_tracks(geographic, (), TrackGraph, track_distance, previous_geo.get("segments", ()))
            write_atomic(geographic_output, encode(geographic))
            print(f"Wrote geographic National Rail map with {len(geographic['stations'])} stations", flush=True)
        except (OSError, ValueError, KeyError, TypeError, zipfile.BadZipFile) as error:
            print(f"{warning}Geographic National Rail map unavailable: {error}", flush=True)
    if actions_output := os.environ.get("GITHUB_OUTPUT"):
        with open(actions_output, "a", encoding="utf-8") as stream:
            print(f"national_rail_stations_status={status}", file=stream)


def fetch_rail_station_data(catalogue, output_dir=None):
    routes = catalogue["routes"]
    stations_by_line = defaultdict(set)
    for route in routes.values():
        if route["operator"] not in (OPERATOR, REPLACEMENT_BUS):
            stations_by_line[route["operator"]].update(route["stops"])
    if not stations_by_line:
        return {}

    station_data = {}
    source_errors = (OSError, ValueError, KeyError, TypeError, ET.ParseError, zipfile.BadZipFile)
    warning = "::warning title=Station timetable data::" if os.environ.get("GITHUB_ACTIONS") else ""
    days = service_days(datetime.now(ZoneInfo("Europe/London")).date())
    first_last = {}
    night_tube = {}
    sources = []
    national_lines = set(NATIONAL_RAIL_LINES.values())
    if stations_by_line.keys() - national_lines:
        try:
            holidays = json.loads(download(BANK_HOLIDAYS))["england-and-wales"]["events"]
        except source_errors as error:
            print(f"{warning}GOV.UK holidays unavailable for first and last trains: {error}", flush=True)
            holidays = []
        for url in TIMETABLE_URLS:
            try:
                departures = defaultdict(dict)
                overnight = {}
                parse_tfl_rail(rail_archive(download_journey_planner(url)), stations_by_line, days, holidays,
                               departures, overnight)
                if not departures:
                    raise ValueError("No matching departure times")
            except source_errors as error:
                print(f"{warning}TfL rail timetable unavailable from {url}: {error}", flush=True)
                continue
            first_last.update(departures)
            night_tube.update(overnight)
            sources.append("https://tfl.gov.uk/info-for/open-data-users/our-open-data")
            break
    national_rail_archive = None
    if stations_by_line.keys() & national_lines or output_dir is not None:
        try:
            national_rail_archive = download(NATIONAL_RAIL_GTFS)
        except source_errors as error:
            print(f"{warning}National Rail timetable unavailable: {error}", flush=True)
    if national_rail_archive is not None and stations_by_line.keys() & national_lines:
        try:
            departures = defaultdict(dict)
            overnight = {}
            parse_national_rail(national_rail_archive, routes, days, departures, overnight)
            if not departures:
                raise ValueError("No matching departure times")
        except source_errors as error:
            print(f"{warning}National Rail timetable unavailable: {error}", flush=True)
        else:
            first_last.update(departures)
            night_tube.update(overnight)
            sources.append("https://planarnetwork.github.io/gb-transit/feeds/using-this-data/")
    if first_last:
        stations = first_last_catalogue(first_last, night_tube)
        station_data["railFirstLast"] = {
            "stations": stations, "fromDate": days[0].isoformat(), "throughDate": days[-1].isoformat(),
            "sources": sources,
        }
        covered_lines = {line for by_line in stations.values() for line in by_line}
        print(f"Matched first and last trains for {len(stations)} station IDs on {len(covered_lines)} lines", flush=True)
        if missing := stations_by_line.keys() - covered_lines:
            print(f"{warning}No first and last trains for {', '.join(sorted(missing))}", flush=True)

    try:
        interchanges = out_of_station_interchanges(download(OSI_URL), catalogue)
    except source_errors as error:
        print(f"{warning}TfL out-of-station interchanges unavailable: {error}", flush=True)
    else:
        station_data["outOfStationInterchanges"] = interchanges
        print(f"Read {len(interchanges['interchanges'])} TfL out-of-station interchange records", flush=True)
    if output_dir is not None:
        refresh_national_rail_stations(catalogue, output_dir, national_rail_archive, days[0])
    return station_data


def refresh_bank_holidays(catalogue):
    try:
        events = json.loads(download(BANK_HOLIDAYS))["england-and-wales"]["events"]
        holidays = sorted({date.fromisoformat(event["date"]).isoformat() for event in events})
        if not holidays:
            raise ValueError("The England and Wales holiday list is empty")
    except (OSError, KeyError, TypeError, ValueError) as error:
        print(f"GOV.UK bank holidays unavailable: {error}", file=sys.stderr)
        return
    catalogue["holidays"] = holidays


def refresh_splash_entries(catalogue):
    try:
        entries = json.loads(download(SPLASH_MANIFEST))["splashEntries"]
        if not isinstance(entries, list):
            raise ValueError("splashEntries must be a list")
        splash_entries = []
        for entry in entries:
            name = entry["imageName"]
            description = entry["description"]["en"]
            orientation = entry.get("orientation", "any")
            if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_. -]*\.(?:jpe?g|png|webp)", name, re.IGNORECASE):
                raise ValueError(f"Invalid splash image filename: {name!r}")
            if not isinstance(description, str) or not description.strip():
                raise ValueError(f"Missing English caption for {name}")
            if orientation not in ("any", "portrait", "landscape"):
                raise ValueError(f"Invalid splash image orientation for {name}")
            splash_entry = {
                "imageName": name,
                "description": {"en": description},
                "orientation": orientation,
            }
            credit = entry.get("credit")
            if credit is not None:
                if not isinstance(credit, str) or not credit.strip():
                    raise ValueError(f"Invalid splash image credit for {name}")
                splash_entry["credit"] = credit.strip()
            splash_entries.append(splash_entry)
    except (OSError, KeyError, TypeError, ValueError) as error:
        print(f"Splash screens unavailable: {error}", file=sys.stderr)
        return
    catalogue["splashEntries"] = splash_entries


def publish(catalogue, output_dir, station_data=None):
    refresh_bank_holidays(catalogue)
    refresh_splash_entries(catalogue)
    catalogue["busFlatFare"] = BUS_FLAT_FARE
    catalogue["railSameTrackPlatforms"] = {
        stop_id: tracks for stop_id, tracks in RAIL_SAME_TRACK_PLATFORMS.items()
        if stop_id in catalogue["stops"]
    }
    for stop in catalogue["stops"].values():
        letter = stop.get("letter", "").strip()
        if letter.startswith(("->", "→")):
            stop.pop("letter")
            direction = STOP_DIRECTIONS.get(letter.removeprefix("->").removeprefix("→").strip().upper())
            if direction:
                stop["remark"] = f"({direction})"
            else:
                stop.pop("remark", None)
        elif letter:
            stop["remark"] = f"(Stop {letter})"
    content = encode(catalogue)
    version = hashlib.sha256(content).hexdigest()
    filename = f"data-{version}.json"
    output_dir.mkdir(parents=True, exist_ok=True)
    write_atomic(output_dir / filename, content)
    if station_data:
        write_atomic(output_dir / RAIL_STATION_DATA, encode(station_data))
    manifest = {"version": version, "updatedTime": time.time_ns() // 1_000_000, "size": len(content)}
    write_atomic(output_dir / "manifest.json", encode(manifest))
    return output_dir / filename


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output_dir", type=Path, help="Directory to publish as static files")
    parser.add_argument("--routes", help="Comma-separated route IDs for a small test run")
    parser.add_argument("--previous-catalogue-dir", type=Path, help="Previous published catalogue and journey times for bus route fallback")
    parser.add_argument("--requests-per-minute", type=int, help="Override the TfL request rate")
    refresh = parser.add_mutually_exclusive_group()
    refresh.add_argument("--refresh-timetables", action="store_true", help="Refresh bus first-stop schedules and journey times in the existing catalogue")
    refresh.add_argument("--refresh-rail", action="store_true", help="Add or refresh rail lines in the existing catalogue")
    refresh.add_argument("--refresh-bus-branches", action="store_true", help="Rebuild multi-branch bus routes and refresh their schedules")
    refresh.add_argument("--refresh-rail-station-data", action="store_true", help="Refresh first and last trains, station interchanges, and National Rail boards in the existing catalogue")
    args = parser.parse_args()
    if args.requests_per_minute is not None and args.requests_per_minute < 1:
        parser.error("--requests-per-minute must be positive")
    try:
        if args.refresh_timetables or args.refresh_rail or args.refresh_bus_branches or args.refresh_rail_station_data:
            version = json.loads((args.output_dir / "manifest.json").read_bytes())["version"]
            catalogue = json.loads((args.output_dir / f"data-{version}.json").read_bytes())
            if args.refresh_rail_station_data:
                station_data = fetch_rail_station_data(catalogue, args.output_dir)
                if not station_data:
                    raise RuntimeError("No rail station timetable or interchange data was available")
                output = args.output_dir / RAIL_STATION_DATA
                write_atomic(output, encode(station_data))
                print(f"Wrote {output}")
                return
            station_data = None
            if args.refresh_rail:
                app_key = os.environ.get("TFL_APP_KEY")
                client = TflClient(app_key, args.requests_per_minute or (450 if app_key else 45))
                rail_sequences = refresh_rail(catalogue, client)
                publish_rail_waypoints(catalogue, args.output_dir, client, rail_sequences)
                update_rail_station_info(catalogue, client, args.output_dir)
                station_data = fetch_rail_station_data(catalogue, args.output_dir)
            else:
                if args.refresh_bus_branches:
                    app_key = os.environ.get("TFL_APP_KEY")
                    client = TflClient(app_key, args.requests_per_minute or (450 if app_key else 45))
                    refresh_bus_branches(catalogue, client)
                buses = {key: route for key, route in catalogue["routes"].items() if route["operator"] == OPERATOR}
                apply_ibus_metadata({"routes": buses, "stops": catalogue["stops"]}, args.output_dir)
            print(f"Wrote {publish(catalogue, args.output_dir, station_data)}")
        else:
            generate(args)
    except (RuntimeError, OSError, KeyError, ValueError, ET.ParseError, zipfile.BadZipFile) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
