#!/usr/bin/env python3
"""Publish permanent access and topology for the Tube map."""
from collections import defaultdict
import csv
import io
from itertools import combinations, product
import json
from pathlib import Path
from zipfile import ZipFile


def build_topology(archive):
    def rows(name):
        return list(csv.DictReader(io.StringIO(archive.read(f"{name}.csv").decode("utf-8-sig"))))

    graph = defaultdict(list)
    neighbours = defaultdict(set)

    def connect(a, b, lift=None):
        graph[a].append((b, lift))
        neighbours[a].add(b)
        neighbours[b].add(a)

    for path in rows("SameLevelPaths") + rows("RampRoutes"):
        connect(path["From"], path["To"])
    lift_stations = set()
    for lift in rows("Lifts"):
        lift_stations.add(lift["StationUniqueId"])
        ends = [lift[key].split("|") for key in ("FromAreas", "IntermediateAreas", "IntermediateAreas2", "ToAreas")]
        for first, last in combinations(ends, 2):
            for a, b in product(filter(None, first), filter(None, last)):
                connect(a, b, lift["LiftUniqueId"])
                connect(b, a, lift["LiftUniqueId"])

    services = defaultdict(set)
    for service in rows("PlatformServices"):
        if service["StopAreaNaptanCode"] and service["Line"] not in ("tram", "national-rail"):
            services[service["PlatformUniqueId"]].add((service["StopAreaNaptanCode"], service["Line"]))
    platforms = defaultdict(list)
    for platform in rows("Platforms"):
        if platform["IsCustomerFacing"].lower() != "true" or platform["HasStepFreeRouteInformation"].lower() != "true":
            continue
        platform_id = platform["UniqueId"]
        for stop, line in sorted(services[platform_id]):
            platforms[platform["StationUniqueId"]].append((platform_id, stop, line))

    result = {}
    for station in rows("Stations"):
        station_id = station["UniqueId"]
        if station_id not in lift_stations or not platforms[station_id]:
            continue
        outside = station["OutsideStationUniqueId"]
        # Keep every reachable alternative, including parallel lifts.
        points = {outside: 0}
        pending = [outside]
        while pending:
            for area in sorted(neighbours[pending.pop()]):
                if area not in points:
                    points[area] = len(points)
                    pending.append(area)
        result[station_id] = {
            "edges": [{"from": points[a], "to": points[b], **({"lift": lift} if lift else {})}
                      for a in points for b, lift in graph[a]],
            "platforms": [{"node": points[node], "stop": stop, "line": line}
                          for node, stop, line in platforms[station_id] if node in points],
        }
    return result


def observed_levels(station_info):
    result = {}
    for stop, info in station_info.items():
        lines = {}
        for line, platforms in info.get("platforms", {}).items():
            known = [platform for platform in platforms if "fromStreet" in platform and "toStreet" in platform]
            if not known:
                continue
            if any(p["fromStreet"] and p["toStreet"] and p.get("boarding") in ("level", "step-free")
                   for p in known):
                lines[line] = "train"
            elif any(p["fromStreet"] or p["toStreet"] for p in known):
                lines[line] = "platform"
            elif len(known) == len(platforms):
                lines[line] = "no"
        if lines:
            result[stop] = lines
    return result


REFERENCE = Path(__file__).with_name("rail-map-access-reference.json")


def build_map_access(station_info, topology, previous=None):
    reference = json.loads(REFERENCE.read_bytes())
    observed = observed_levels(station_info)
    levels = {stop: dict(lines) for stop, lines in reference["stops"].items()}
    if previous:
        for stop, lines in previous.get("badgeLevels", {}).items():
            levels.setdefault(stop, {}).update(lines)
    for stop, lines in observed.items():
        reviewed = reference["stops"].get(stop, {})
        original = reference["topologyBaseline"].get(stop, {})
        for line, level in lines.items():
            # Retain the TfL guide's reviewed classification until the
            # machine-readable platform evidence actually changes.
            value = reviewed[line] if line in reviewed and original.get(line) == level else level
            levels.setdefault(stop, {})[line] = value
    with ZipFile(io.BytesIO(topology)) as archive:
        layout = build_topology(archive)
    if len(layout) < 100 or len(observed) < 300:
        raise ValueError("Incomplete TfL rail accessibility snapshot")
    return {"schemaVersion": 1, "badgeLevels": levels, "topology": layout}
