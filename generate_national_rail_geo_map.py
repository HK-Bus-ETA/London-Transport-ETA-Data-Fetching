"""Build the geographic National Rail overlay from the UK timetable feed."""
import argparse
import concurrent.futures
import csv
import io
import json
import math
from collections import defaultdict
from datetime import date
from pathlib import Path
import tempfile
import time
from urllib.parse import urlencode
from urllib.request import Request, urlopen
import zipfile

from generate_national_rail_map_stations import (
    TFL_LINES, generate, name_key, read_gtfs, refresh_station_metadata,
)

# Supplement TfL fare zones and the contactless list with Oyster and airport extensions.
OYSTER_AND_AIRPORT_EXTENSIONS = set("""
    AMR CLW RIC CFO WFJ BSH HRW EPS
    SNF CHW GPK WIH ENC CWH CUF BAY HFN CHN BXB RYH SMT WAR HFE
    DDK RNM PFL OCK CFH GRY RDT RDH ELD SAF HOR GTW
    SAC HPD LTN LUT LEB RYN HWN HWM SAW BIS SST SSD MHM
""".split())


def station_codes(filename):
    return {code for line in Path(__file__).with_name(filename).read_text().splitlines()
            for code in line.partition("#")[0].split()}


def annotate_pay_as_you_go(boards):
    oyster = station_codes("national-rail-oyster-payg-stations.txt")
    contactless = station_codes("national-rail-contactless-stations.txt")
    for board in boards:
        code = board["crs"]
        if code not in oyster and code not in contactless:
            continue
        info = board.setdefault("stationInfo", {})
        if not info.get("fareZones"):
            info["fareZones"] = ["Outside"]
        if "Outside" in info["fareZones"]:
            board["oysterPayAsYouGo"] = code in oyster
            board["contactlessPayAsYouGo"] = True


def generate_geo_map(archive, topology, service_date, station_boards=None):
    stations, calls = read_gtfs(archive, service_date)
    station_ids_by_code = {station["stop_code"]: stop_id for stop_id, station in stations.items()}
    station_ids_by_name = defaultdict(list)
    for stop_id, station in stations.items():
        station_ids_by_name[name_key(station["stop_name"])].append(stop_id)
    contactless = station_codes("national-rail-contactless-stations.txt")
    coverage = contactless | station_codes("national-rail-oyster-corridors.txt") | OYSTER_AND_AIRPORT_EXTENSIONS
    included = {station_ids_by_code[code] for code in coverage if code in station_ids_by_code}
    zones_by_station = defaultdict(set)
    with zipfile.ZipFile(io.BytesIO(topology) if isinstance(topology, bytes) else topology) as tfl:
        with tfl.open("Stations.csv") as stream:
            for station in csv.DictReader(io.TextIOWrapper(stream, encoding="utf-8-sig")):
                station_id = station["UniqueId"]
                station_name = name_key(station["Name"])
                if station_id not in stations:
                    candidate = station_ids_by_code.get(station_id[3:]) if station_id.startswith("HUB") else None
                    station_id = candidate if candidate and name_key(stations[candidate]["stop_name"]) == station_name else None
                if station_id is None:
                    matches = station_ids_by_name[station_name]
                    station_id = matches[0] if len(matches) == 1 else None
                if station_id is not None:
                    zones = set(station["FareZones"].split("|")) & set("123456789")
                    zones_by_station[station_id].update(zones)
                    if zones:
                        included.add(station_id)

    with zipfile.ZipFile(io.BytesIO(archive) if isinstance(archive, bytes) else archive) as feed:
        def rows(name):
            with feed.open(f"{name}.txt") as stream:
                yield from csv.DictReader(io.TextIOWrapper(stream, encoding="utf-8-sig"))

        areas = {row["area_id"]: row["area_name"] for row in rows("areas")
                 if row["area_name"].startswith("LONDON ZONE")}
        for row in rows("stop_areas"):
            if area := areas.get(row["area_id"]):
                included.add(row["stop_id"])
                zone = area.removeprefix("LONDON ZONE ").rstrip("*")
                if zone in "123456789" and len(zone) == 1:
                    zones_by_station[row["stop_id"]].add(zone)

        agencies = {row["agency_id"]: row["agency_name"] for row in rows("agency")}
        operators = {
            row["route_id"]: {"name": row["route_long_name"] or agencies[row["agency_id"]],
                              "color": row["route_color"] or "42566B"}
            for row in rows("routes") if row["route_type"] == "2" and row["route_id"] not in TFL_LINES
        }
        shape_operators = defaultdict(set)
        station_operators = defaultdict(set)
        for row in rows("trips"):
            operator = row["route_id"]
            if operator not in operators or not (trip_calls := calls.get(row["trip_id"])):
                continue
            if row["shape_id"]:
                shape_operators[row["shape_id"]].add(operator)
            for _, code, pickup, dropoff in trip_calls:
                if pickup or dropoff:
                    station_operators[code].add(operator)

        def coordinates(lat, lon):
            return round(float(lat), 5), round(float(lon), 5)

        point_by_station = {stop_id: coordinates(station["stop_lat"], station["stop_lon"])
                            for stop_id, station in stations.items()}
        allowed = {point_by_station[stop_id] for stop_id in included if stop_id in point_by_station}
        shape_points = defaultdict(list)
        for row in rows("shapes"):
            if row["shape_id"] in shape_operators:
                point = coordinates(row["shape_pt_lat"], row["shape_pt_lon"])
                shape_points[row["shape_id"]].append((int(row["shape_pt_sequence"]), point))

    station_points = set(point_by_station.values())
    # The two GTFS tables round coordinates independently. Match the neighbouring
    # cells before deciding whether a point is a station or a passing point.
    known_points = {}
    def station_point(point):
        if point not in known_points:
            lat, lon = point
            neighbours = {coordinates(lat + dy / 100000, lon + dx / 100000)
                          for dy in (-1, 0, 1) for dx in (-1, 0, 1)}
            known_points[point] = min(
                neighbours & station_points,
                key=lambda candidate: ((candidate[0] - lat) ** 2 + (candidate[1] - lon) ** 2, candidate),
                default=None,
            )
        return known_points[point]

    edges = defaultdict(set)
    for shape, points in shape_points.items():
        between_stations = []
        for _, point in sorted(points):
            station = station_point(point)
            if station is None:
                if between_stations:
                    between_stations.append(point)
            elif station in allowed:
                if between_stations:
                    for first, second in zip(between_stations, (*between_stations[1:], station)):
                        if first != second:
                            edges[tuple(sorted((first, second)))].update(shape_operators[shape])
                between_stations = [station]
            else:
                between_stations.clear()

    covered = {point for edge in edges for point in edge}
    rail_stop_ids = sorted(stop_id for stop_id in included & stations.keys() if point_by_station[stop_id] in covered)
    boards = generate(archive, {"stops": {}}, rail_stop_ids, service_date)["boards"]
    for code, board in (station_boards or {}).items():
        if code in boards:
            boards[code] = {**boards[code], **board, "stationInfo": dict(board.get("stationInfo") or {})}
    drawn_operators = set().union(*edges.values())
    markers = []
    for stop_id in rail_stop_ids:
        code = stations[stop_id]["stop_code"]
        serving = station_operators[code] & drawn_operators
        if code not in boards or not serving:
            continue
        board = boards[code]
        zones = sorted(zones_by_station[stop_id])
        if zones or code in contactless:
            info = board.setdefault("stationInfo", {})
            if not info.get("fareZones"):
                info["fareZones"] = zones or ["Outside"]
        lat, lon = point_by_station[stop_id]
        markers.append({"lat": lat, "lng": lon, "board": board, "operators": sorted(serving)})
    if not edges or not markers:
        raise ValueError("No geographic National Rail routes or stations matched")

    return {
        "operators": {code: operators[code] for code in sorted(drawn_operators)},
        "segments": [{"operators": sorted(codes), "points": [list(point) for point in edge]}
                     for edge, codes in sorted(edges.items())],
        "stations": markers,
    }


def refresh_geo_station_metadata(data, previous_stations=(), current_boards=None, fetch=True):
    boards = {station["board"]["crs"]: station["board"] for station in data["stations"]}
    previous = {station["board"]["crs"]: station["board"] for station in previous_stations}
    pending = {}
    for code, board in boards.items():
        if code not in (current_boards or {}) or not (
                board.get("stepFreeCategory") and board.get("stationInfo", {}).get("facilities")):
            pending[code] = board
    fallback_zones = {code: board.get("stationInfo", {}).get("fareZones", []) for code, board in boards.items()}
    if fetch and pending:
        print(f"Refreshing details for {len(pending)} geographic National Rail stations", flush=True)
    refresh_station_metadata({"boards": pending}, previous, fetch=fetch)
    for code, board in boards.items():
        if fallback_zones[code] and not board.get("stationInfo", {}).get("fareZones"):
            board.setdefault("stationInfo", {})["fareZones"] = fallback_zones[code]
    annotate_pay_as_you_go(boards.values())
    return [code for code, board in boards.items() if not board.get("stepFreeCategory")
            and not board.get("stationInfo", {}).get("facilities")]


def load_geo_tracks(cache, segments):
    """Cache OSM railway ways over the Oyster area and airport corridors."""
    cached = json.loads(cache.read_bytes()) if cache.is_file() else {}
    points = {tuple(point) for segment in segments for point in segment["points"]}
    tiles = {(math.floor((lat + dy) * 5), math.floor((lon + dx) * 4))
             for lat, lon in points for dy in (-0.02, 0.02) for dx in (-0.02, 0.02)}
    boxes = [(row / 5, column / 4, (row + 1) / 5, (column + 1) / 4)
             for row, column in sorted(tiles)]
    if (cached.get("paths") and cached.get("boxes") == [list(box) for box in boxes]
            and time.time() - cached["updated"] < 30 * 86400):
        return cached["paths"]

    def tile(bounds):
        bbox = ",".join(map(str, bounds))
        query = (
            f'[out:json][timeout:45];way["railway"="rail"]'
            f'["service"!~"^(yard|siding)$"]({bbox});out geom;'
        )
        for base in ("https://maps.mail.ru/osm/tools/overpass/api/interpreter",
                     "https://overpass-api.de/api/interpreter"):
            request = Request(f"{base}?{urlencode({'data': query})}",
                              headers={"User-Agent": "LondonTransportETA/1.0", "Accept": "application/json"})
            try:
                with urlopen(request, timeout=55) as response:
                    result = json.load(response)
                if not result.get("remark"):
                    return {way["id"]: [(p["lon"], p["lat"]) for p in way["geometry"]]
                            for way in result["elements"] if way.get("geometry")}
            except (OSError, ValueError, KeyError):
                continue
        print(f"Could not fetch OpenStreetMap railway tracks in {bbox}", flush=True)
        return None

    paths = {}
    missing = False
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        for ways in pool.map(tile, boxes):
            if ways is None:
                missing = True
            else:
                paths.update(ways)
    if missing:
        combined = {tuple(map(tuple, path)) for path in (*cached.get("paths", ()), *paths.values())}
        if not combined:
            raise ValueError("No OpenStreetMap railway ways were returned")
        return sorted(combined)
    cache.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=cache.parent, delete=False) as output:
        temp = Path(output.name)
        try:
            output.write(json.dumps({"updated": int(time.time()), "paths": list(paths.values()), "boxes": boxes},
                                    separators=(",", ":")).encode())
            output.close()
            temp.replace(cache)
        finally:
            temp.unlink(missing_ok=True)
    return list(paths.values())


def match_geo_tracks(data, tracks, graph_type, distance, previous_segments=()):
    supplemental = Path(__file__).with_name("national-rail-track-infill.json")
    extra_paths = json.loads(supplemental.read_bytes())["paths"] if supplemental.is_file() else []
    graph = graph_type((*tracks, *extra_paths))
    cached_paths = {tuple(map(tuple, segment["endpoints"])): segment["points"]
                    for segment in previous_segments if segment.get("endpoints")}
    snaps = {}
    expanded_snaps = {}
    matched = 0

    def forward(path):
        return all(graph.forward_turn(a, b, c) for a, b, c in zip(path, path[1:], path[2:]))

    for segment in data["segments"]:
        endpoints = segment["points"]
        first, last = [(lng, lat) for lat, lng in endpoints]
        for point in (first, last):
            if point not in snaps:
                snaps[point] = graph.snaps(point, limit=4, tolerance=0.24)
        length = distance(first, last)
        max_length = 2.1 * length + 0.15
        path = graph.match(snaps[first], snaps[last], length)
        if not path or not forward(path) or sum(distance(a, b) for a, b in zip(path, path[1:])) > max_length:
            for point in (first, last):
                if point not in expanded_snaps:
                    expanded_snaps[point] = graph.snaps(point, limit=48, tolerance=0.33)
            path = graph.forward_match(expanded_snaps[first], expanded_snaps[last], max_length + 0.7)

        if path and forward(path) and sum(distance(a, b) for a, b in zip(path, path[1:])) <= max_length:
            segment["points"] = [[round(lat, 6), round(lng, 6)] for lng, lat in path]
        else:
            cached = cached_paths.get(tuple(map(tuple, endpoints)))
            if not cached or not forward([(lng, lat) for lat, lng in cached]):
                continue
            segment["points"] = cached
        segment["endpoints"] = endpoints
        matched += 1
    if matched:
        align_station_markers(data, distance)
        data["trackSource"] = "OpenStreetMap"
        data["matchedTrackSegments"] = matched
        data["trackGeometryVersion"] = 2
    print(f"Matched {matched}/{len(data['segments'])} National Rail segments to OpenStreetMap tracks", flush=True)
    return data


def align_station_markers(data, distance):
    track_points = defaultdict(set)
    for segment in data["segments"]:
        if endpoints := segment.get("endpoints"):
            for original, aligned in zip(endpoints, (segment["points"][0], segment["points"][-1])):
                track_points[tuple(original)].add(tuple(reversed(aligned)))
    for station in data["stations"]:
        original = station["lat"], station["lng"]
        if candidates := track_points.get(original):
            lng, lat = min(candidates, key=lambda point: (
                sum(distance(point, other) for other in candidates),
                distance(point, original[::-1]), point,
            ))
            station["lat"], station["lng"] = lat, lng
            station["board"].setdefault("location", {"lat": original[0], "lng": original[1]})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("gtfs", type=Path)
    parser.add_argument("topology", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--date", type=date.fromisoformat, default=date.today())
    parser.add_argument("--track-cache", type=Path)
    parser.add_argument("--schematic-stations", type=Path)
    parser.add_argument("--fetch-station-details", action="store_true")
    args = parser.parse_args()
    current = json.loads(args.schematic_stations.read_bytes())["boards"] if args.schematic_stations else {}
    previous = json.loads(args.output.read_bytes())["stations"] if args.output.is_file() else []
    data = generate_geo_map(args.gtfs, args.topology, args.date, current)
    refresh_geo_station_metadata(data, previous, current, fetch=args.fetch_station_details)
    if args.track_cache is not None:
        from generate_london_catalogue import TrackGraph, track_distance
        match_geo_tracks(data, load_geo_tracks(args.track_cache, data["segments"]), TrackGraph, track_distance)
    args.output.write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":")) + "\n")
    print(f"{len(data['stations'])} stations and {len(data['segments'])} track segments")
