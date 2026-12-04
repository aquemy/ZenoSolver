"""Deterministic candidate layouts for translated modulo-three masks.

The selector minimizes explicit list size only among a constant candidate set,
including the ordinary dense layout. It does not predict time or claim global
optimality. The sparse kernel separately checks all collision assumptions.
"""
from collections import Counter
from itertools import product
from math import isqrt

from factoring_global_batching import validate_union
from factoring_line_peeling import integer, require


def normalize_masks(n, layers, work=None, mask="discriminant"):
    require(mask in ("discriminant", "hyperbola"), "unknown mask policy")
    validate_union(n, layers, 4, 2)
    work = Counter() if work is None else work
    normalized = []
    pairs = []
    if mask == "hyperbola":
        for x in range(3):
            for y in range(3):
                work["modular_pair_trials"] += 1
                if (x*y-n) % 3 == 0:
                    pairs.append((x, y))
    for a, b, c0, count in layers:
        if not count:
            continue
        allowed = []
        for r in range(3):
            work["mask_trials"] += 1
            if mask == "discriminant":
                admitted = ((c0 + 4*r)**2 - 4*a*b*n) % 3 in (0, 1)
            else:
                admitted = False
                for x, y in pairs:
                    work["modular_line_tests"] += 1
                    admitted = ((a*x+b*y-c0-4*r) % 3 == 0) or admitted
            if admitted:
                allowed.append(r)
        card = len(allowed)
        target = {1} if card == 1 else {1, 2} if card == 2 else {0, 1, 2}
        require(card in (1, 2, 3), "unexpected quadratic mask")
        shift = next(c for c in range(3) if {(r+c) % 3 for r in allowed} == target)
        normalized.append((a, b, c0, count, card, shift))
    return normalized


def threshold_candidates(totals):
    """At most 32 rounded candidates from the four contiguous poolings.

    For a block of c classes with total S, its continuous equal-threshold
    objective is c*t/3 + S/t. Round sqrt(3*S/c) to adjacent positive multiples
    of three. Enumerate rather than assuming a discrete isotonic theorem.
    """
    require(type(totals) in (tuple, list) and len(totals) == 3
            and all(integer(s) and s >= 0 for s in totals))
    candidates = set()
    for cuts in ((), (1,), (2,), (1, 2)):
        ends = (0,) + cuts + (3,)
        choices, blocks = [], []
        for lo, hi in zip(ends, ends[1:]):
            total, count = sum(totals[lo:hi]), hi-lo
            m = isqrt(total // (3*count))
            choices.append(sorted({3*max(1, m), 3*max(1, m+1)}))
            blocks.append(count)
        for values in product(*choices):
            thresholds = tuple(t for t, count in zip(values, blocks) for _ in range(count))
            if thresholds[0] <= thresholds[1] <= thresholds[2]:
                candidates.add(thresholds)
    return sorted(candidates)


def choose_layout(n, layers, mask="discriminant"):
    """Charge preparation, select a list proxy, then materialize one layout.

    Output rows follow the generic kernel's (A,B,C0,K,t,shift) contract.
    Dense fallback uses the unfiltered original rows and original baby length.
    """
    work = Counter()
    normalized = normalize_masks(n, layers, work, mask)
    total = sum(row[3] for row in normalized)
    if not total:
        return dict(kind="dense", mask=mask, thresholds=None, exponents=[], rows=[],
                    baby_count=0, giant_count=0, list_size=0,
                    dense_list_size=0, class_levels=[0, 0, 0], work=dict(work))
    size = isqrt(total-1)+1
    dense_giants = sum((row[3]+size-1)//size for row in normalized)
    best_key = (size+dense_giants, 0, ())
    best = None
    dense_size, best_dense_giants = size, dense_giants
    totals = [sum(row[3] for row in normalized if row[4] == card) for card in (3, 2, 1)]
    for thresholds in threshold_candidates(totals):
        work["candidate_layouts"] += 1
        if len(set(thresholds)) == 1:
            t = thresholds[0]
            candidate_giants = sum((row[3]+t-1)//t for row in normalized)
            work["candidate_row_visits"] += len(normalized)
            key = (t+candidate_giants, 0, (t,))
            if key < best_key:
                best_key, best = key, None
                dense_size, best_dense_giants = t, candidate_giants
        giants = 0
        for a, b, c0, count, card, shift in normalized:
            work["candidate_row_visits"] += 1
            t = thresholds[3-card]
            giants += (count+shift+t-1)//t
        babies = sum(thresholds)//3
        key = (babies+giants, 1, thresholds)
        if key < best_key:
            best_key, best = key, (thresholds, babies, giants)
    if best is None:
        exponents = list(range(dense_size))
        rows = [(a, b, c0, count, dense_size, 0) for a, b, c0, count, card, shift in normalized]
        kind, thresholds, babies, giants = "dense", None, dense_size, best_dense_giants
    else:
        thresholds, babies, giants = best
        dense, pair, single = thresholds
        exponents = [e for e in range(single)
                     if e < dense or (e < pair and e % 3 != 0) or e % 3 == 1]
        rows = [(a, b, c0, count, thresholds[3-card], shift)
                for a, b, c0, count, card, shift in normalized]
        kind = "sparse"
    work["exponent_scan_steps"] = (dense_size if best is None else thresholds[2])
    work["materialized_babies"] = len(exponents)
    work["materialized_rows"] = len(rows)
    require(len(exponents) == babies, "wrong union size")
    return dict(kind=kind, mask=mask, thresholds=thresholds, exponents=exponents, rows=rows,
                baby_count=babies, giant_count=giants, list_size=babies+giants,
                dense_list_size=size+dense_giants, class_levels=totals, work=dict(work))
