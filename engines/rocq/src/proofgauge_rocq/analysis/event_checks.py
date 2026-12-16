from collections import Counter, defaultdict


def precheck_passes(expected: int, failed: int, passed: int) -> bool:
    return expected >= 2 and failed > 0 and failed + passed == expected


def precheck_summary(events, variants, records):
    by_task = defaultdict(set)
    for variant in variants:
        by_task[variant["task_id"]].add(variant["variant_id"])
    expected = {event["event_id"]: event["task_id"] for event in events}
    observed = defaultdict(dict)
    invalid = set()
    for row in records:
        event_id, variant_id = row["event_id"], row["variant_id"]
        if (event_id not in expected or row["task_id"] != expected[event_id]
                or variant_id in observed[event_id]):
            invalid.add(event_id)
        observed[event_id][variant_id] = row["success"]

    counts = Counter()
    for event_id, task in expected.items():
        sides = observed[event_id]
        failed = sum(value is False for value in sides.values())
        passed = sum(value is True for value in sides.values())
        if set(sides) != by_task[task] or not precheck_passes(len(by_task[task]), failed, passed):
            invalid.add(event_id)
        elif event_id not in invalid:
            counts["some_survive" if passed else "all_fail"] += 1
    return {
        "passed": bool(expected) and len(expected) == len(events) and not invalid,
        "all_fail": counts["all_fail"],
        "some_survive": counts["some_survive"],
        "invalid_event_ids": sorted(invalid),
    }
