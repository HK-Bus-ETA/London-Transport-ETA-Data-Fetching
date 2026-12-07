from collections import defaultdict
from datetime import date
import unittest

from london_rail_first_last import add_departures


class FirstLastDeparturesTest(unittest.TestCase):
    def test_through_train_counts_for_a_short_turn_destination(self):
        weekday = date(2026, 12, 7)
        weekend = date(2026, 12, 12)
        departures = defaultdict(dict)
        journeys = [
            ("dlr", "inbound", [("origin", 1473, False), ("short_turn", None, True)], (weekday,)),
            ("dlr", "inbound", [("origin", 334, False), ("short_turn", 342, True), ("terminus", None, True)],
             (weekday, weekend)),
            ("dlr", "inbound", [("origin", 1488, False), ("short_turn", 1496, True), ("terminus", None, True)],
             (weekday,)),
        ]

        add_departures(departures, journeys)

        self.assertEqual(departures["origin", "dlr", "inbound", "short_turn"], {
            weekday: (334, 1488), weekend: (334, 334)
        })
        self.assertEqual(departures["origin", "dlr", "inbound", "terminus"][weekday], (334, 1488))

    def test_calls_must_allow_drop_off_after_boarding_in_the_same_direction(self):
        day = date(2026, 12, 7)
        departures = defaultdict(dict)
        journeys = [
            ("rail", "inbound", [("origin", 600, False), ("short_turn", None, True)], (day,)),
            ("rail", "inbound", [("origin", 300, False), ("terminus", None, True)], (day,)),
            ("rail", "inbound", [("origin", 350, False), ("short_turn", 355, False), ("terminus", None, True)],
             (day,)),
            ("rail", "inbound", [("short_turn", 395, True), ("origin", 400, True), ("terminus", None, True)],
             (day,)),
            ("rail", "outbound", [("origin", 420, False), ("short_turn", 450, True), ("terminus", None, True)],
             (day,)),
        ]

        add_departures(departures, journeys)

        self.assertEqual(departures["origin", "rail", "inbound", "short_turn"][day], (600, 600))
        self.assertNotIn(("origin", "rail", "outbound", "short_turn"), departures)
