"""Prepare TfL station facilities, fare zones and step-free platform access."""

import csv
import io
from collections import defaultdict
import re
import zipfile


TOPOLOGY_PATH = "stationdata/tfl-stationdata-detailed.zip"

# TfL publishes level boarding on DLR and London Trams independently of designated points.
# https://content.tfl.gov.uk/dlr-route-map.pdf
# https://content.tfl.gov.uk/getting-around-london-large-print.pdf#page=49
STEP_FREE_BOARDING_LINES = {"dlr", "tram"}

# These Elizabeth line stations have level boarding in TfL's travel policy but lack a flag in the feed.
# https://content.tfl.gov.uk/elizabeth-line-accessible-travel-policy.pdf#page=8
ELIZABETH_LEVEL_BOARDING_STOPS = {"910GCUSTMHS", "910GWOLWXR"}  # Custom House, Woolwich

FACILITIES = {
    "lifts": "Lifts",
    "escalators": "Escalators",
    "ticket halls": "Ticket Halls",
    "ticket machines": "Ticket Machines",
    "ticket office": "Ticket Office",
    "wifi": "Wi-Fi",
    "cash machines": "Cash Machines",
    "payphones": "Payphones",
    "help points": "Help Points",
    "waiting room": "Waiting Room",
    "toilets": "Toilets",
    "car park": "Car Park",
    "left luggage": "Left Luggage",
}


def read_stations(client, modes):
    points = {}
    page = 1
    received = 0
    while True:
        result = client.get(f"StopPoint/Mode/{','.join(modes)}", page=page)
        stops = result["stopPoints"]
        points.update((stop["id"], stop) for stop in stops)
        received += len(stops)
        if not stops or received >= result["total"]:
            return points
        page += 1


def present(value):
    if " on platforms" in value:
        return any(int(count) > 0 for count in re.findall(r"\b\d+\b", value))
    return value.casefold() in {"yes", "true"} or (value.isdecimal() and int(value) > 0)


def fare_zones(value):
    value = re.sub(r"\bN\s*/\s*A\b", "NA", value, flags=re.I)
    return [zone for part in re.split(r"[|+/]", value)
            if (zone := part.strip()) and zone.casefold() != "na"]


def reachable(graph, start):
    visited = {start}
    pending = [start]
    while pending:
        for point in graph.get(pending.pop(), ()):
            if point not in visited:
                visited.add(point)
                pending.append(point)
    return visited


def build_station_info(catalogue, stop_points, topology):
    def rows(filename):
        return list(csv.DictReader(io.StringIO(archive.read(f"{filename}.csv").decode("utf-8-sig"))))

    with zipfile.ZipFile(io.BytesIO(topology)) as archive:
        stations = {row["UniqueId"]: row for row in rows("Stations")}
        platforms = {row["UniqueId"]: row for row in rows("Platforms")}
        services = rows("PlatformServices")
        lifts = rows("Lifts")
        toilets = rows("Toilets")
        paths = rows("SameLevelPaths") + rows("RampRoutes")

    # The CSV paths are directional. Lifts connect their stops in both directions.
    forward = defaultdict(set)
    backward = defaultdict(set)
    for path in paths:
        forward[path["From"]].add(path["To"])
        backward[path["To"]].add(path["From"])
    for lift in lifts:
        areas = [lift[key].split("|") for key in ("FromAreas", "IntermediateAreas", "IntermediateAreas2", "ToAreas")]
        for index, group in enumerate(areas):
            for source in filter(None, group):
                for target in (point for later in areas[index + 1:] for point in later if point):
                    forward[source].add(target)
                    forward[target].add(source)
                    backward[source].add(target)
                    backward[target].add(source)
    street_routes = {
        key: (reachable(forward, row["OutsideStationUniqueId"]), reachable(backward, row["OutsideStationUniqueId"]))
        for key, row in stations.items()
    }

    by_stop = defaultdict(list)
    by_station_line = defaultdict(list)
    for service in services:
        platform = platforms[service["PlatformUniqueId"]]
        if not present(platform["IsCustomerFacing"]):
            continue
        by_stop[service["StopAreaNaptanCode"], service["Line"]].append(service)
        by_station_line[platform["StationUniqueId"], service["Line"]].append(service)
    toilets_by_station = defaultdict(list)
    for toilet in toilets:
        toilets_by_station[toilet["StationUniqueId"]].append(toilet)
    stations_with_lifts = {row["StationUniqueId"] for row in lifts}

    lines_by_stop = defaultdict(set)
    for route in catalogue["routes"].values():
        if route["operator"] not in ("buses", "rail_replacement_bus"):
            for stop in route["stops"]:
                lines_by_stop[stop].add(route["operator"])

    result = {}
    for stop, lines in sorted(lines_by_stop.items()):
        point = stop_points.get(stop, {})
        hub = point.get("hubNaptanCode")
        properties = {
            (item["category"], item["key"].casefold()): item["value"].strip()
            for item in point.get("additionalProperties", [])
        }
        access_by_line = {}
        station_ids = {stop, hub} & stations.keys()
        for line in sorted(lines):
            records = by_stop.get((stop, line)) or by_station_line.get((hub, line), ())
            details = []
            for service in records:
                platform_id = service["PlatformUniqueId"]
                platform = platforms[platform_id]
                station_id = platform["StationUniqueId"]
                station_ids.add(station_id)
                detail = {"platform": platform["FriendlyName"].strip() or platform["CardinalDirection"].strip() or "Platform"}
                if service["DirectionTowards"].strip():
                    detail["towards"] = service["DirectionTowards"].strip()
                if present(platform["HasStepFreeRouteInformation"]) and station_id in street_routes:
                    from_street, to_street = street_routes[station_id]
                    detail["fromStreet"] = platform_id in from_street
                    detail["toStreet"] = platform_id in to_street
                if present(service["LevelAccessByManualRamp"]):
                    detail["boarding"] = "ramp"
                elif present(service["DesignatedLevelAccessPoint"]):
                    detail["boarding"] = "level"
                elif line in STEP_FREE_BOARDING_LINES or (
                    line == "elizabeth" and service["StopAreaNaptanCode"] in ELIZABETH_LEVEL_BOARDING_STOPS
                ):
                    detail["boarding"] = "step-free"
                if service["LocationOfLevelAccess"].strip():
                    detail["boardingLocation"] = service["LocationOfLevelAccess"].strip()
                if platform["AccessibleEntranceName"].strip():
                    detail["entrance"] = platform["AccessibleEntranceName"].strip()
                if detail not in details:
                    details.append(detail)
            if details:
                access_by_line[line] = details

        facilities = {
            label for key, label in FACILITIES.items()
            if present(properties.get(("Facility", key), ""))
        }
        toilet_details = []
        for station_id in sorted(station_ids):
            station = stations[station_id]
            for key, label in (("Wifi", "Wi-Fi"), ("TaxiRanksOutsideStation", "Taxi Rank"),
                               ("BlueBadgeCarParking", "Blue Badge Parking")):
                if present(station[key]):
                    facilities.add(label)
            if station_id in stations_with_lifts:
                facilities.add("Lifts")
            for toilet in toilets_by_station[station_id]:
                facilities.add("Toilets")
                detail = {
                    "type": toilet["Type"].strip(),
                    "location": toilet["Location"].strip(),
                    "accessible": present(toilet["IsAccessible"]),
                    "babyChanging": present(toilet["HasBabyChanging"]),
                }
                gates = toilet["IsInsideGateLine"].strip().casefold()
                if gates in {"true", "false"}:
                    detail["insideGates"] = gates == "true"
                if detail not in toilet_details:
                    toilet_details.append(detail)
                if present(toilet["IsAccessible"]):
                    facilities.add("Accessible Toilets")
                if present(toilet["HasBabyChanging"]):
                    facilities.add("Baby Changing")

        zones = fare_zones(properties.get(("Geo", "zone"), "")) or next(
            (candidate for key in sorted(station_ids) if (candidate := fare_zones(stations[key]["FareZones"]))), []
        )
        info = {}
        if zones:
            info["fareZones"] = zones
        if facilities:
            info["facilities"] = sorted(facilities)
        if access_by_line:
            info["platforms"] = access_by_line
        if info:
            info["toilets"] = toilet_details
            result[stop] = info
    return result
