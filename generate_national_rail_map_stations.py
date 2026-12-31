#!/usr/bin/env python3
"""Build the Tube map's National Rail station lookup from the GB Transit timetable."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from datetime import date, datetime, timedelta
import csv
from html.parser import HTMLParser
import io
import json
import math
from pathlib import Path
import re
import unicodedata
from urllib.parse import urljoin, urlsplit
from urllib.request import Request, urlopen
import zipfile
from zoneinfo import ZoneInfo

from london_rail_first_last import EQUIVALENT_STATIONS

TFL_LINES = {"XR", "LIB", "LIO", "MIL", "SUF", "WEA", "WIN"}
CENTRAL = set("BFR CST CHX CTK EUS FST KGX LBG LST MYB MOG PAD STP VIC WAE WAT ZFD".split())

# Match interchange entrances and distinct mainline boards whose names differ from the map.
INTERCHANGES = {
    "940GZZLUKSX": ("KGX", "STP"),
    "940GZZLUWLO": ("WAT", "WAE"),
    "940GZZLUTWH": ("FST",),
    "940GZZLUSPU": ("CTK",),
    "940GZZLUEAC": ("EPH",),
    "940GZZLUWHP": ("WHP",),
    "910GCLPHMJ1": ("CLJ",),
    "910GFRNDXR": ("ZFD",),
    "910GNWCRELL": ("NWX",),
    "910GPADTLL": ("PAD",),
    "910GLIVSTLL": ("LST",),
    "910GWATFJDC": ("WFJ",),
    "910GBUSHYDC": ("BSH",),
}

SOUTH_WEST_DIRECTIONS = {
    **dict.fromkeys(("EAD", "WIM", "SUR", "WOK", "BSK"), "Via Wimbledon or Surbiton"),
    **dict.fromkeys(("WNT", "PUT", "BNS", "RMD", "TWI", "HOU", "SNS"), "Via Putney"),
}


KENT_DIRECTIONS = {
    **dict.fromkeys("DEP GNW MZH WCB CTN WWA PLU ERH".split(), "Via Greenwich and Woolwich"),
    **dict.fromkeys("GRP ESD CIT PET ORP SEV TON TBW".split(), "Via Hither Green towards Orpington or Tonbridge"),
    **dict.fromkeys("LEE MTG NEH SID AYP BXY GRV".split(), "Via Sidcup"),
    **dict.fromkeys("BKH KDB ELW FCN WLI".split(), "Via Blackheath and Bexleyheath"),
    **dict.fromkeys("LAD CFB LSY NBC CLK ELE HYS".split(), "Via Catford Bridge towards Hayes"),
    **dict.fromkeys("RTR CTM GLM RAI SAY OTF BRG WMA MDE".split(), "Towards the Medway Towns or Maidstone"),
    "DFD": "Towards Dartford",
}

ESSEX_DIRECTIONS = {
    **dict.fromkeys("DDK RNM PFL GRY".split(), "Via Rainham towards Grays"),
    **dict.fromkeys("OCK CFH".split(), "Via Ockendon"),
    **dict.fromkeys("WHR LAI BSO PSE BEF LES SRY".split(), "Via Basildon towards Southend"),
}

GREAT_NORTHERN_DIRECTIONS = {
    **dict.fromkeys("BOP PAL WIH GPK ENC CWH CUF BAY HFN".split(), "Via Hertford North"),
    **dict.fromkeys("NSG PBR HAT WGC WLW KBW".split(), "Via Welwyn Garden City"),
    **dict.fromkeys("BDK AWM RYS CMS CBG CMB ELY KLN".split(), "Towards Cambridge and King’s Lynn"),
    **dict.fromkeys("ARL BIW SDY SNO HUN PBO".split(), "Towards Huntingdon and Peterborough"),
}

THAMESLINK_DIRECTIONS = {
    **dict.fromkeys("WHP CRI BCZ HEN MIL ELS SAC HPD LTN LUT LEA BDM".split(), "Towards St Albans, Luton or Bedford"),
    **dict.fromkeys("LBG ECR GTW TBD HHE BTN".split(), "Via London Bridge"),
    **dict.fromkeys("EPH LGJ HNH TUH STE MTC MIJ SUO".split(), "Via Elephant & Castle"),
}

CORRIDOR_DIRECTIONS = {
    "CLJ": {
        "WAT": "Towards Waterloo",
        "VIC": "Towards Victoria",
        "LBG": "Towards London Bridge",
        **SOUTH_WEST_DIRECTIONS,
        **dict.fromkeys(("WSW", "BAL", "ECR", "RDH", "GTW"), "Towards Balham, Croydon or Gatwick"),
        **dict.fromkeys(("IMW", "WBP", "KPA", "SPB", "WFJ"), "Via Imperial Wharf towards Watford"),
    },
    "WAT": SOUTH_WEST_DIRECTIONS,
    "BFR": {**dict.fromkeys(("CTK", "ZFD", "STP"), "Towards Farringdon and St Pancras"), **THAMESLINK_DIRECTIONS},
    "CST": KENT_DIRECTIONS,
    "CHX": KENT_DIRECTIONS,
    "CTK": {"BFR": "Towards Blackfriars", "STP": "Towards St Pancras", **THAMESLINK_DIRECTIONS, **GREAT_NORTHERN_DIRECTIONS},
    "EUS": {
        **dict.fromkeys("HRW BSH WFJ KGL APS HML BKM TRI LBZ BLY MKC".split(), "Via Watford or Milton Keynes"),
        **dict.fromkeys("NUN ATH COV BHI BHM WVH".split(), "Towards Coventry and Birmingham"),
        **dict.fromkeys("STA CRE WML SPT MAN MAC SOT RUN LPY LIV PRE LAN OXN CAR GLC STG PTH INV".split(), "Towards the North West or Scotland"),
    },
    "FST": ESSEX_DIRECTIONS,
    "KGX": {
        **GREAT_NORTHERN_DIRECTIONS,
        **dict.fromkeys("GRA DON YRK NTR DAR DHM NCL LDS EDB".split(), "Towards Yorkshire, the North East or Scotland"),
    },
    "LBG": {
        "BFR": "Towards Blackfriars",
        "CST": "Towards Cannon Street",
        **dict.fromkeys(("WAE", "CHX"), "Towards Waterloo East and Charing Cross"),
        **KENT_DIRECTIONS,
        **dict.fromkeys("NWD ECR WCY SCY PUR GTW".split(), "Towards Croydon or Gatwick"),
        **dict.fromkeys("NXG BCY HPA FOH SYD CYP".split(), "Via Forest Hill and Sydenham"),
        **dict.fromkeys("SBM QRP PMR EDW NDL TUH".split(), "Via Peckham Rye and Tulse Hill"),
    },
    "LST": {
        **dict.fromkeys("TOM PON BMD ENL WLC CHN BXB HWN BIS CMB HFE SSD".split(), "Via Tottenham Hale"),
        **dict.fromkeys("SNF BIC WIC RLG HOC SOV INT CHM WTM COL MNG IPS NRW".split(), "Towards Shenfield, Southend Victoria or East Anglia"),
        **ESSEX_DIRECTIONS,
    },
    "MOG": GREAT_NORTHERN_DIRECTIONS,
    "MYB": {
        **dict.fromkeys("HOH RIC CLW CFO AMR GMN WND".split(), "Via Amersham"),
        **dict.fromkeys("WCX NLT SRU WRU DNM DGC GER BCF HWY".split(), "Via High Wycombe"),
    },
    "OLD": {"MOG": "Towards Moorgate", **GREAT_NORTHERN_DIRECTIONS},
    "PAD": {
        **dict.fromkeys(("HXX", "HWV"), "Heathrow Airport"),
        **dict.fromkeys("SLO MAI TWY RDG DID OXF SWI BRI CDF NBY PLY".split(), "Towards Reading and beyond"),
    },
    "STP": {
        **dict.fromkeys(("ZFD", "CTK", "BFR"), "Towards Farringdon and Blackfriars"),
        **dict.fromkeys("SFA EBD AFK".split(), "Towards Stratford International and Kent"),
        **THAMESLINK_DIRECTIONS,
        **GREAT_NORTHERN_DIRECTIONS,
        **dict.fromkeys("WEL KET COR MHR LEI NOT DBY SHF".split(), "Towards the East Midlands"),
    },
    "VIC": {
        **dict.fromkeys("BAK CLJ WSW BAL ECR GTW".split(), "Towards Clapham Junction, Croydon or Gatwick"),
        **dict.fromkeys("BRX HNH WDU SYH PNE KTH BKJ ORP SEV".split(), "Via Herne Hill towards Bromley South or Orpington"),
        **dict.fromkeys("DMK PMR NHD LEW".split(), "Via Denmark Hill and Peckham Rye"),
        **dict.fromkeys("BMS RTR CTM GLM RAI SIT SAY OTF BRG WMA MDE".split(), "Towards the Medway Towns or Maidstone"),
    },
    "VXH": {"WAT": "Towards Waterloo", **SOUTH_WEST_DIRECTIONS},
    "WAE": {"CHX": "Towards Charing Cross", **KENT_DIRECTIONS},
    "FPK": {
        **dict.fromkeys(("KGX", "STP", "OLD", "MOG"), "Towards central London"),
        **GREAT_NORTHERN_DIRECTIONS,
    },
    "WHP": {
        **dict.fromkeys(("KTN", "STP", "ZFD"), "Towards St Pancras and central London"),
        **THAMESLINK_DIRECTIONS,
    },
    "SRA": {
        "LST": "Towards Liverpool Street",
        **dict.fromkeys("LEB TOM NUM CHN MRW BIS".split(), "Via Tottenham Hale"),
        **dict.fromkeys("SNF BIC WIC RLG HOC SOV INT CHM WTM COL MNG IPS NRW".split(), "Towards Shenfield, Southend Victoria or East Anglia"),
        **ESSEX_DIRECTIONS,
    },
    **dict.fromkeys(("LHS", "WEH", "BKG"), {
        **dict.fromkeys(("FST", "LST"), "Towards central London"),
        **ESSEX_DIRECTIONS,
    }),
    "TOM": {
        **dict.fromkeys(("LST", "SRA"), "Towards Liverpool Street or Stratford"),
        **dict.fromkeys("NUM CHN HFE BIS SSD CMB".split(), "Towards Hertford East, Stansted or Cambridge"),
    },
    "WIM": {
        **dict.fromkeys(("CLJ", "WAT"), "Towards Clapham Junction or Waterloo"),
        **dict.fromkeys(("BFR", "EPH", "LGJ"), "Towards central London via Thameslink"),
        **dict.fromkeys("WSU SUC SUO CSB WLT WDO".split(), "Towards Sutton"),
        **dict.fromkeys("RAY NEM TOL SUR KNG WOK EPS".split(), "Towards Surbiton, Kingston or Epsom"),
    },
}

NAMED_DIRECTIONS = {
    "LBG": {"BFR": "Towards Blackfriars", "CST": "Towards Cannon Street", "WAE": "Towards Waterloo East and Charing Cross",
            "CHX": "Towards Waterloo East and Charing Cross"},
    "ZFD": {"STP": "Towards St Pancras", "CTK": "Towards Blackfriars"},
    "CTK": {"ZFD": "Towards Farringdon and St Pancras", "BFR": "Towards Blackfriars"},
    "BFR": {"CTK": "Towards Farringdon and St Pancras", "ZFD": "Towards Farringdon and St Pancras",
            "LBG": "Towards London Bridge or Elephant & Castle", "EPH": "Towards London Bridge or Elephant & Castle"},
    "STP": {"ZFD": "Towards Farringdon and Blackfriars", "KTN": "Towards West Hampstead and St Albans",
            "WHP": "Towards West Hampstead and St Albans", "SFA": "Towards Stratford International and Kent",
            "EBF": "Towards Stratford International and Kent", "LUT": "Towards Luton and the Midlands",
            "LEI": "Towards Luton and the Midlands", "KET": "Towards Luton and the Midlands"},
    "EPH": {"BFR": "Towards Blackfriars", "DMK": "Towards Denmark Hill", "LTL": "Towards Loughborough Junction"},
}


def name_key(name):
    value = unicodedata.normalize("NFKD", name.casefold()).replace("&", "and")
    value = re.sub(r"\s*\([^)]*\)\s*$|^(?:london )", "", value)
    value = re.sub(r" (?:underground|overground|national rail|railway|rail|tram)?\s*(?:station|stop)$", "", value)
    return re.sub(r"[^a-z0-9]", "", value)


def nearby(stop, rail):
    lat, lon = float(rail["stop_lat"]), float(rail["stop_lon"])
    return math.hypot(lat - stop["lat"], (lon - stop["lng"]) * math.cos(math.radians(lat))) < 0.004


def read_gtfs(path, from_date):
    stations, parents = {}, {}
    calls = defaultdict(list)
    with zipfile.ZipFile(io.BytesIO(path) if isinstance(path, bytes) else path) as archive:
        def rows(name):
            with archive.open(f"{name}.txt") as stream:
                yield from csv.DictReader(io.TextIOWrapper(stream, encoding="utf-8-sig"))

        for stop in rows("stops"):
            parents[stop["stop_id"]] = stop["parent_station"] or stop["stop_id"]
            if stop["location_type"] == "1" and re.fullmatch("[A-Z]{3}", stop["stop_code"]):
                stations[stop["stop_id"]] = stop
        dates = [from_date + timedelta(days=offset) for offset in range(14)]
        weekdays = ("monday", "tuesday", "wednesday", "thursday", "friday", "saturday", "sunday")
        days = {day.strftime("%Y%m%d"): weekdays[day.weekday()] for day in dates}
        service_dates = defaultdict(set)
        for entry in rows("calendar"):
            service_dates[entry["service_id"]].update(day for day, weekday in days.items()
                if entry["start_date"] <= day <= entry["end_date"] and entry[weekday] == "1")
        for entry in rows("calendar_dates"):
            day = entry["date"]
            if day in days:
                service_days = service_dates[entry["service_id"]]
                if entry["exception_type"] == "1":
                    service_days.add(day)
                elif entry["exception_type"] == "2":
                    service_days.discard(day)
        trips = {t["trip_id"] for t in rows("trips")
                 if t["route_id"] not in TFL_LINES and service_dates[t["service_id"]]}
        for point in rows("stop_times"):
            trip = point["trip_id"]
            if trip in trips and (stop := stations.get(parents.get(point["stop_id"]))):
                calls[trip].append((int(point["stop_sequence"]), stop["stop_code"],
                                    point["pickup_type"] in ("", "0"), point["drop_off_type"] in ("", "0")))
    return stations, calls


def corridor_direction_order(directions):
    stops_by_label = defaultdict(set)
    for stop, label in directions.items():
        stops_by_label[label].add(stop)

    def sort_key(label):
        name = label.casefold()
        towards_central = "central london" in name or stops_by_label[label] <= CENTRAL
        return not towards_central, name

    return sorted(stops_by_label, key=sort_key)


def radial_direction_labels(patterns, outbound_loops):
    approaches = {}
    for pattern in patterns - outbound_loops:
        for index, stop in enumerate(pattern):
            if stop in CENTRAL:
                approaches[pattern] = pattern[:index]
                break

    def is_short_turn(pattern, approach):
        remaining = iter(approach)
        return all(stop in remaining for stop in pattern)

    labels = {}
    for pattern in patterns:
        towards_central = pattern not in outbound_loops and (
            pattern in approaches or any(is_short_turn(pattern, approach) for approach in approaches.values())
        )
        labels[pattern] = "Towards Central London" if towards_central else "Away from Central London"
    return labels


def generate(gtfs, catalogue, map_stop_ids, from_date):
    stations, calls = read_gtfs(gtfs, from_date)
    crs = {stop["stop_code"]: stop for stop in stations.values()}
    names = defaultdict(list)
    for station in stations.values():
        names[name_key(station["stop_name"])].append(station)

    by_stop = {}
    candidates = set()
    for stop_id in sorted(set(map_stop_ids)):
        if stop_id == "940GZZLUPAH":
            # The map deliberately opens the Hammersmith & City entrance separately.
            continue
        if stop_id in INTERCHANGES:
            codes = INTERCHANGES[stop_id]
        elif stop_id in stations:
            codes = (stations[stop_id]["stop_code"],)
        else:
            stop = catalogue["stops"].get(stop_id)
            matches = [s["stop_code"] for s in names[name_key(stop["name"])] if nearby(stop, s)] if stop else []
            codes = matches if len(matches) == 1 else ()
        if codes:
            by_stop[stop_id] = list(codes)
            candidates.update(codes)

    following = defaultdict(Counter)
    through = set()
    towards_london = set()
    calling_patterns = defaultdict(set)
    outbound_loops = defaultdict(set)
    for trip in calls.values():
        ordered = sorted(trip)
        central_dropoffs = [i for i, (_, stop, _, dropoff) in enumerate(ordered) if dropoff and stop in CENTRAL]
        boarded = False
        last_central = None
        for index, (_, station, pickup, _) in enumerate(ordered):
            if pickup and station in CENTRAL:
                last_central = index
            if pickup and station in candidates:
                if boarded:
                    through.add(station)
                onward = tuple(code for _, code, _, dropoff in ordered[index + 1:] if dropoff and code != station)
                if onward:
                    following[station][onward[0]] += 1
                    calling_patterns[station].add(onward)
                    if CENTRAL.intersection(onward):
                        next_central = next(i for i in central_dropoffs if i > index)
                        # A loop may start out of London and head back later in the same trip.
                        if last_central is not None and index - last_central < next_central - index:
                            outbound_loops[station].add(onward)
                        else:
                            towards_london.add(station)
            boarded = boarded or pickup

    boards = {}
    for code, departures in sorted(following.items()):
        station = crs[code]
        corridor_grouping = code in CORRIDOR_DIRECTIONS
        directions = {**NAMED_DIRECTIONS.get(code, {}), **CORRIDOR_DIRECTIONS.get(code, {})}
        terminal = code not in through or (len(departures) == 1 and not directions and code not in towards_london)
        radial = not corridor_grouping and code in towards_london and code not in CENTRAL
        group_departures = not terminal or corridor_grouping
        if not directions and not radial and not terminal:
            directions = {next_code: f"Towards {crs[next_code]['stop_name']}"
                          for next_code, _ in departures.most_common(2)}
        patterns = calling_patterns[code]
        radial_labels = radial_direction_labels(patterns, outbound_loops[code]) if radial and group_departures else {}
        pattern_labels = {
            pattern: next((directions[stop] for stop in pattern if stop in directions), radial_labels.get(pattern))
            for pattern in patterns
        }
        # A train can skip a direction landmark or terminate early. Publish later calling points
        # only when the timetable associates them with a single direction.
        labels_by_stop = defaultdict(set)
        first_stop_labels = defaultdict(set)
        if group_departures:
            for pattern, label in pattern_labels.items():
                if label:
                    for stop in pattern:
                        labels_by_stop[stop].add(label)
                    if radial:
                        first_stop_labels[pattern[0]].add(label)
        fallback_directions = {stop: next(iter(labels)) for stop, labels in labels_by_stop.items()
                               if stop not in directions and len(labels) == 1}
        # Keep the legacy heading for clients that still flatten terminus boards.
        if terminal:
            direction_labels = ["Departures"]
        else:
            labels = set()
            for pattern, named in pattern_labels.items():
                if not named:
                    matches = {fallback_directions[stop] for stop in pattern if stop in fallback_directions}
                    named = next(iter(matches)) if len(matches) == 1 else None
                if named:
                    labels.add(named)
                else:
                    labels.add("Other departures")
            direction_labels = sorted(labels)
        boards[code] = {"crs": code, "name": station["stop_name"], "url": station["stop_url"],
                        "fareStopId": EQUIVALENT_STATIONS.get(station["stop_id"], station["stop_id"]),
                        "terminal": terminal, "towardsLondon": radial, "directions": directions,
                        "directionLabels": direction_labels}
        if corridor_grouping:
            boards[code]["corridorGrouping"] = True
            boards[code]["directionOrder"] = corridor_direction_order(directions)
        first_stop_directions = {stop: next(iter(labels)) for stop, labels in first_stop_labels.items()
                                 if len(labels) == 1}
        if first_stop_directions:
            boards[code]["firstStopDirections"] = first_stop_directions
        if fallback_directions:
            boards[code]["fallbackDirections"] = fallback_directions
    return {
        "stops": {stop: serving for stop, codes in by_stop.items() if (serving := [code for code in codes if code in boards])},
        "boards": boards,
    }


class StationLinks(HTMLParser):
    def __init__(self):
        super().__init__()
        self.links = []
        self.current = None

    def handle_starttag(self, tag, attrs):
        if tag == "a":
            attributes = dict(attrs)
            if attributes.get("href"):
                self.current = [attributes["href"], attributes.get("aria-label", "")]

    def handle_data(self, data):
        if self.current:
            self.current[1] += " " + data

    def handle_endtag(self, tag):
        if tag == "a" and self.current:
            self.links.append(self.current)
            self.current = None


def station_layout_url(url, page):
    parser = StationLinks()
    parser.feed(page)
    candidates = [(href, label) for href, label in parser.links
                  if re.search(r"station (?:map|plan|layout)|download printable map", label, re.I)]
    if match := re.search(r'"stationMaps":\s*(?=\[)', page):
        try:
            station_maps, _ = json.JSONDecoder().raw_decode(page[match.end():])
        except ValueError:
            station_maps = []
        candidates.extend((entry["url"], entry.get("name") or "")
                          for entry in station_maps if isinstance(entry, dict) and entry.get("url"))
    for href, label in candidates:
        if re.search(r"(?:onward|walking|area) map", label, re.I):
            continue
        if "onward travel" in label.lower():
            continue
        link = urljoin(url, href)
        parsed = urlsplit(link)
        if parsed.scheme == "https" and parsed.hostname in {
            "assets.nationalrail.co.uk", "images.nationalrail.co.uk", "www.networkrail.co.uk"
        } and parsed.path.lower().endswith((".pdf", ".jpg", ".jpeg", ".png", ".webp", ".svg")):
            return link
    return None


def rich_text(node):
    if not isinstance(node, dict):
        return ""
    if node.get("nodeType") == "text":
        return node.get("value") or ""
    return " ".join(rich_text(child) for child in (node.get("content") or ()))


def station_details(board, page):
    match = re.search(r'<script\b[^>]*\bid="__NEXT_DATA__"[^>]*>(.*?)</script>', page, re.S)
    if not match:
        return {}
    station = json.loads(match[1]).get("props", {}).get("pageProps", {}).get("station") or {}
    if station.get("crsCode") != board["crs"]:
        return {}

    details = {}
    location = station.get("location") or {}
    lat, lng = location.get("lat"), location.get("lon")
    if isinstance(lat, (int, float)) and isinstance(lng, (int, float)) and 49 <= lat <= 61 and -9 <= lng <= 3:
        details["location"] = {"lat": lat, "lng": lng}
    accessibility = station.get("stationAccessibility") or {}
    step_free = accessibility.get("stepFreeCategory") or {}
    access = step_free.get("value") or rich_text(step_free.get("notes"))
    if category := re.search(r"\bcategory\s+(B[123]?|A|C)\b", access, re.I):
        details["stepFreeCategory"] = category[1].upper()

    ticketing = station.get("ticketBuying") or {}
    zone = ticketing.get("londonFareZone") or ""
    zones = re.findall(r"\d+", zone) if re.fullmatch(r"zones?\s+[\d\s,/&–-]+", zone, re.I) else []
    facilities = []
    for section, fields in (
        ("toiletsAndChanging", {"toiletsAvailable": "Toilets", "accessibleToiletsAvailable": "Accessible Toilets",
                                "changingPlacesToiletsAvailable": "Changing Places Toilet", "babyChangingAvailable": "Baby Changing"}),
        ("lifts", {"available": "Lifts"}),
        ("ticketBuying", {"ticketOffice": "Ticket Office", "ticketMachinesAvailable": "Ticket Machines"}),
        ("loungesAndWaiting", {"shelteredWaitingAvailable": "Sheltered Waiting Area"}),
        ("stationFacilities", {"wifi": "Wi-Fi", "atm": "Cash Machines", "refreshments": "Refreshments",
                               "shops": "Shops", "luggageStorage": "Left Luggage"}),
        ("helpAndSupport", {"helpPoints": "Help Points", "staffHelp": "Staff Assistance", "inductionLoops": "Induction Loops"}),
        ("transportLinks", {"taxi": "Taxi Rank"}),
    ):
        values = station.get(section) or {}
        for key, label in fields.items():
            value = values.get(key)
            if value is True or (isinstance(value, dict) and value.get("available") is True):
                facilities.append(label)
    if zones or facilities:
        details["stationInfo"] = {"fareZones": zones, "facilities": facilities}
    return details


def fetch_station_metadata(board):
    url = board["url"]
    if urlsplit(url).hostname != "www.nationalrail.co.uk":
        return {}
    try:
        with urlopen(Request(url, headers={"User-Agent": "LondonTransportETA/1.0"}), timeout=15) as response:
            page = response.read(10 * 1024 * 1024).decode()
    except (OSError, UnicodeError) as error:
        print(f"{board['crs']}: National Rail station lookup failed: {error}")
        return {}
    results = {}
    if layout := station_layout_url(url, page):
        results["layoutUrl"] = layout
    try:
        results.update(station_details(board, page))
    except (TypeError, ValueError, AttributeError) as error:
        print(f"{board['crs']}: National Rail station details could not be read: {error}")
    return results


def refresh_station_metadata(data, previous, fetch=True):
    boards = data["boards"]
    for code, board in boards.items():
        stored = previous.get(code, {})
        if stored.get("url") == board["url"]:
            for key in ("layoutUrl", "location", "stepFreeCategory", "stationInfo"):
                if key in stored:
                    board[key] = stored[key]
    incomplete = []
    if fetch:
        with ThreadPoolExecutor(max_workers=4) as pool:
            for board, metadata in zip(boards.values(), pool.map(fetch_station_metadata, boards.values())):
                board.update(metadata)
                if "stationInfo" not in metadata:
                    incomplete.append(board["crs"])
    return incomplete


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("gtfs", "catalogue", "map_index", "output"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--from-date", type=date.fromisoformat,
                        default=datetime.now(ZoneInfo("Europe/London")).date())
    parser.add_argument("--fetch-layouts", action="store_true", help="Refresh station layouts and details from National Rail")
    args = parser.parse_args()
    index = json.loads(args.map_index.read_bytes())
    map_stop_ids = [stop for station in index["stations"] for stop in station["ids"]]
    data = generate(args.gtfs, json.loads(args.catalogue.read_bytes()), map_stop_ids, args.from_date)
    existing = json.loads(args.output.read_bytes())["boards"] if args.output.is_file() else {}
    refresh_station_metadata(data, existing, fetch=args.fetch_layouts)
    args.output.write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":"), sort_keys=True) + "\n")
    print(f"Mapped {len(data['boards'])} National Rail boards to {len(data['stops'])} map stop IDs")


if __name__ == "__main__":
    main()
