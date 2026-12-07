"""Read directional out-of-station interchange allowances from TfL's workbook."""

from collections import defaultdict
import io
import re
import xml.etree.ElementTree as ET
import zipfile


OSI_URL = "https://content.tfl.gov.uk/out-of-station-interchanges.xlsx"
OSI_ATTRIBUTION = "https://tfl.gov.uk/corporate/publications-and-reports/out-of-station-interchanges"
RAIL_MODES = {"LU", "DLR", "EL", "NR", "LO"}

# TfL's workbook uses NLCs and abbreviated names. Use explicit NaPTAN IDs where
# two gate groups with the same name would otherwise be indistinguishable.
STOP_IDS_BY_NLC = {
    "0569": ("940GZZLUERC",),      # Edgware Road, Circle/Hammersmith & City/District
    "0774": ("940GZZLUERB",),      # Edgware Road, Bakerloo
    "0593": ("940GZZLUHSD",),      # Hammersmith, District/Piccadilly
    "0773": ("940GZZLUHSC",),      # Hammersmith, Circle/Hammersmith & City
    "0670": ("940GZZLUPAC", "940GZZLUPAH"),
    "6552": ("910GPADTLL",),
    "3087": ("910GPADTON",),
    "6093": ("910GPADTON",),       # Contactless fare entry for the same mainline station
    "6965": ("910GLIVST",),
}
NAME_BY_NLC = {
    "0570": "Elephant & Castle", "5246": "Elephant & Castle",
    "0573": "Woolwich Arsenal", "5152": "Woolwich Arsenal",
    "0580": "Finsbury Park", "6119": "Finsbury Park",
    "0600": "King's Cross St Pancras", "0625": "King's Cross St Pancras",
    "0772": "King's Cross St Pancras", "0603": "Highbury & Islington",
    "1445": "Finchley Road & Frognal", "1449": "Kentish Town West",
    "0729": "Tottenham Hale", "6951": "Tottenham Hale",
    "0720": "Sudbury Hill", "1484": "Sudbury Hill Harrow",
    "0722": "Victoria", "0741": "Victoria",
    "0742": "Walthamstow Central", "6953": "Walthamstow Central",
    "7407": "Walthamstow Queen's Road",
    "0758": "West Hampstead", "1421": "West Hampstead", "1525": "West Hampstead Thameslink",
    "0832": "Battersea Power Station", "0866": "West India Quay",
    "1429": "Dalston Kingsland", "5158": "Waterloo East",
    "7401": "Harringay Green Lanes", "7403": "Leytonstone High Road",
    "0700": "Shepherd's Bush", "9587": "Shepherd's Bush",
}


def normalise_station(name):
    name = re.sub(r"\s*\([^)]*\)| Rail(?:way)? Station$| Underground Station$", "", name, flags=re.I)
    aliases = {"st": "street", "rd": "road", "ct": "court", "x": "cross", "pk": "park",
               "hil": "hill", "circ": "circus", "gatewy": "gateway", "and": ""}
    return "".join(aliases.get(word, word) for word in re.findall(r"[a-z0-9]+", name.lower().replace("'", "")))


def worksheet_rows(payload):
    with zipfile.ZipFile(io.BytesIO(payload)) as archive:
        strings = ["".join(t.text or "" for t in item.findall(".//{*}t"))
                   for item in ET.fromstring(archive.read("xl/sharedStrings.xml"))]
        sheet = ET.fromstring(archive.read("xl/worksheets/sheet1.xml"))
    for row in sheet.findall(".//{*}row"):
        cells = {}
        for cell in row:
            column = re.match(r"[A-Z]+", cell.get("r", ""))
            value = cell.findtext("{*}v")
            if column and value is not None:
                cells[column[0]] = strings[int(value)] if cell.get("t") == "s" else value
        yield cells


def out_of_station_interchanges(payload, catalogue):
    modes = defaultdict(set)
    for route in catalogue["routes"].values():
        line = route["operator"]
        for stop in route["stops"]:
            if line == "elizabeth":
                modes[stop].add("EL" if stop not in ("910GLIVST", "910GPADTON") else "NR")
            elif line == "dlr":
                modes[stop].add("DLR")
            elif stop.startswith("940G") and line != "tram":
                modes[stop].add("LU")
            elif stop.startswith("910G") and line not in ("buses", "rail_replacement_bus"):
                modes[stop].update(("LO", "NR"))
    by_name = defaultdict(set)
    for stop in modes:
        name = normalise_station(catalogue["stops"][stop]["name"])
        by_name[name].add(stop)
        if name.startswith("london"):
            by_name[name.removeprefix("london")].add(stop)

    def station(nlc, label):
        mode = label.rsplit(maxsplit=1)[-1].upper()
        base = label.rsplit(maxsplit=1)[0] if mode in RAIL_MODES else label
        if nlc in STOP_IDS_BY_NLC:
            ids = sorted(set(STOP_IDS_BY_NLC[nlc]) & modes.keys())
        else:
            ids = sorted(stop for stop in by_name[normalise_station(NAME_BY_NLC.get(nlc, base))]
                         if mode not in RAIL_MODES or mode in modes[stop])
        return {"nlc": nlc, "name": label, "stopIds": ids}

    rows = iter(worksheet_rows(payload))
    title = next(rows, {})
    headers = next((row for row in rows if row), {})
    if [headers.get(c) for c in "ABCDEF"] != [
        "Station_A", "Station_A_Name", "Station_B", "Station_B_Name", "InterchangeTimeAB", "InterchangeTimeBA"
    ]:
        raise ValueError("Unexpected TfL OSI workbook columns")

    interchanges = []
    for row in rows:
        if not all(row.get(c, "").isdigit() for c in "ACEF") or not all(row.get(c) for c in "BD"):
            continue
        a = station(row["A"].zfill(4), row["B"])
        same_station = row["C"] == "0"
        b = a if same_station else station(row["C"].zfill(4), row["D"])
        exchange = {"a": a, "b": b, "minutesAB": int(row["E"]), "minutesBA": int(row["F"]),
                    "sameStation": same_station, "ticketType": row.get("H", "")}
        if row.get("G", "").isdigit() and int(row["G"]) > 0:
            exchange["magneticMinutes"] = int(row["G"])
        if note := row.get("I", "").strip():
            exchange["note"] = note
        interchanges.append(exchange)
    if not interchanges or not any(x["a"]["stopIds"] or x["b"]["stopIds"] for x in interchanges):
        raise ValueError("TfL OSI workbook yielded no mapped station interchanges")
    return {"source": OSI_ATTRIBUTION, "publishedThrough": title.get("C", "").removeprefix("Data up to "),
            "interchanges": interchanges}
