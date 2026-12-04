"""Complete shared batching over progressively prepared dyadic panel chunks.

The fixed policy prepares 1, 2, 4, ... consecutive intervals per batch. It can
stop before constructing later panels, while sharing the existing arithmetic
within each chunk. Singleton intervals count toward the chunk size and are
checked directly. This is a cost-aware comparator, not a new factoring bound.

For C chunks, total layer count S and P panels, the existing conditional batch
bound sums to O((sum sqrt(S_i) + P) polylog(N)), hence at most
O((sqrt(C*S) + P) polylog(N)), with fast integer multiplication. Here
C=ceil(log2(P+1)) and P=O(log N). Python packed multiplication retains the
limitations of the existing kernel. A failed order test restarts width52.
"""
from fractions import Fraction
from math import isqrt

from factoring_global_batching import (batch_layer_union, prepare_panel,
                                      verify_layer_union_exclusion)
from factoring_line_peeling import integer, require
from factoring_peeling_search import factor as width_factor, verify_result as verify_width_result
from factoring_symbolic import Panel, lattice_for_residue
from factoring_width_closure import primitive

POLICY = "doubling_dyadic_panels"


def _accumulate(destination, source):
    for key, value in source.items():
        require(integer(value) and value >= 0, "invalid work counter")
        destination[key] = (max(destination.get(key, 0), value) if "max" in key
                            else destination.get(key, 0) + value)


def factor(n):
    """Find a proper factor or retain a checked complete negative cover.

    Input is N alone. No later panel is constructed before the current chunk's
    batch has completed. Per-chunk baby lengths and giant bounds are planned
    sizes; the kernel records work actually performed before any early return.
    """
    require(integer(n) and n >= 2, "N must be an integer at least two")
    chunks = []
    work = dict(prepared_panels=0, singleton_checks=0, chunks_prepared=0,
                batches_attempted=0, chunks_excluded=0, used_width_fallback=False,
                layer_total=0, baby_length_total=0, giant_bound_total=0,
                maximum_chunk_panels=0, maximum_chunk_layers=0,
                geometry={"width_gauss_steps": 0, "width_direction_tests": 0},
                kernel={}, chunk_work=[])

    def done(divisor, reason, fallback=None):
        require(divisor is None or integer(divisor) and 1 < divisor < n and n % divisor == 0,
                "invalid recovered factor")
        return dict(schema_version=1, n=n, policy=POLICY, factor=divisor,
                    cofactor=None if divisor is None else n // divisor,
                    reason=reason, chunks=chunks, fallback=fallback, work=work)

    if n % 2 == 0:
        return done(2 if n > 2 else None, "even")
    limit = isqrt(n)
    if limit * limit == n:
        return done(limit, "square")
    lattice = lattice_for_residue(n, 2, 1)
    left, budget = 2, 1
    while left <= limit:
        rows, layers = [], []
        chunks.append(dict(panel_budget=budget, panels=rows))
        detail = dict(panel_budget=budget, intervals=0, prepared_panels=0, singleton_checks=0,
                      layer_total=0, baby_length=0, giant_bound=0, status="preparing", kernel={})
        work["chunk_work"].append(detail)
        work["chunks_prepared"] += 1
        for unused in range(budget):
            if left > limit:
                break
            right = min(2 * left - 1, limit)
            detail["intervals"] += 1
            if left == right:
                rows.append(dict(left=left, right=right, kind="singleton"))
                detail["singleton_checks"] += 1
                work["singleton_checks"] += 1
                if n % left == 0:
                    detail["status"] = "singleton_factor"
                    return done(left, "singleton")
            else:
                row, layer = prepare_panel(Panel(n, left, right, lattice), "width", work["geometry"])
                rows.append(row)
                layers.append(layer)
                detail["prepared_panels"] += 1
                work["prepared_panels"] += 1
            left *= 2
        total = sum(row[3] for row in layers)
        size = isqrt(total - 1) + 1 if total else 0
        giant_bound = sum((row[3] + size - 1) // size for row in layers) if size else 0
        detail.update(layer_total=total, baby_length=size, giant_bound=giant_bound)
        work["layer_total"] += total
        work["baby_length_total"] += size
        work["giant_bound_total"] += giant_bound
        work["maximum_chunk_panels"] = max(work["maximum_chunk_panels"], len(rows))
        work["maximum_chunk_layers"] = max(work["maximum_chunk_layers"], total)
        work["batches_attempted"] += 1
        outcome = batch_layer_union(n, layers, step=4, alpha=2)
        detail.update(status=outcome["status"], kernel=outcome["work"])
        _accumulate(work["kernel"], outcome["work"])
        if outcome["status"] == "factor":
            return done(outcome["factor"], "progressive_" + (outcome["reason"] or "order_gcd"))
        if outcome["status"] == "unresolved":
            work["used_width_fallback"] = True
            fallback = width_factor(n, closure="width_52", selector="rank")
            return done(fallback["factor"], "width_fallback", fallback)
        require(outcome["status"] == "no_prime_factor", "unknown batch outcome")
        work["chunks_excluded"] += 1
        budget *= 2
    return done(None, "complete_prime_exclusion")


def _checked_layer(n, lattice, row, left, right):
    """Rebuild a projection directly in physical coordinates, without width selection."""
    require(type(row) is dict and integer(row["left"]) and integer(row["right"]))
    require((row["left"], row["right"]) == (left, right))
    if left == right:
        require(set(row) == {"left", "right", "kind"} and row["kind"] == "singleton")
        require(n % left != 0)
        return None
    require(set(row) == {"left", "right", "kind", "normal", "lower", "upper"})
    require(row["kind"] == "prime_exclusion" and type(row["normal"]) is list)
    require(len(row["normal"]) == 2 and all(integer(value) for value in row["normal"]))
    a, b = row["normal"]
    require((a, b) == primitive((a, b)))
    require(integer(row["lower"]) and integer(row["upper"]))
    physical_a = 2 * a - b * lattice.slope
    constant = physical_a + b * lattice.ybase
    vertices = ((Fraction(left), Fraction(n, left)), (Fraction(right), Fraction(n, right)),
                (Fraction(2 * left * right, left + right), Fraction(2 * n, left + right)))
    values = [(physical_a * x + b * y - constant) / 4 for x, y in vertices]
    low, high = min(values), max(values)
    lower, upper = -((-low.numerator) // low.denominator), high.numerator // high.denominator
    require((row["lower"], row["upper"]) == (lower, upper))
    return physical_a, b, 4 * lower + constant, max(0, upper - lower + 1)


def verify_result(n, result):
    """Check a factor, complete chunk exclusions, or a full width-fallback proof.

    Reconstruct all dyadic intervals and chunk boundaries independently. Each
    chunk gets its own union exclusion check, with its own required order bound.
    Diagnostics and minimum-width optimality are not trusted. On fallback, the
    independent width proof covers all N; attempted chunks are only diagnostics.
    """
    try:
        require(integer(n) and n >= 2 and type(result) is dict)
        require(integer(result["schema_version"]) and result["schema_version"] == 1)
        require(integer(result["n"]) and result["n"] == n and result["policy"] == POLICY)
        divisor = result["factor"]
        if divisor is not None:
            return (integer(divisor) and 1 < divisor < n and n % divisor == 0
                    and integer(result["cofactor"]) and result["cofactor"] == n // divisor)
        require(result["cofactor"] is None and type(result["chunks"]) is list)
        if result["reason"] == "width_fallback":
            fallback = result["fallback"]
            require(type(fallback) is dict and fallback.get("factor") is None
                    and fallback.get("closure") == "width_52")
            return verify_width_result(n, fallback)
        require(result["fallback"] is None)
        if n == 2:
            return result["reason"] == "even" and result["chunks"] == []
        require(n % 2 == 1 and isqrt(n) ** 2 != n and result["reason"] == "complete_prime_exclusion")
        expected, start, limit = [], 2, isqrt(n)
        while start <= limit:
            expected.append((start, min(2 * start - 1, limit)))
            start *= 2
        lattice = lattice_for_residue(n, 2, 1)
        position, budget = 0, 1
        for chunk in result["chunks"]:
            require(type(chunk) is dict and set(chunk) == {"panel_budget", "panels"})
            require(integer(chunk["panel_budget"]) and chunk["panel_budget"] == budget)
            require(type(chunk["panels"]) is list)
            count = min(budget, len(expected) - position)
            require(count > 0 and len(chunk["panels"]) == count)
            layers = []
            for row, (left, right) in zip(chunk["panels"], expected[position:position + count]):
                layer = _checked_layer(n, lattice, row, left, right)
                if layer is not None:
                    layers.append(layer)
            require(verify_layer_union_exclusion(n, layers, step=4, alpha=2), "invalid chunk exclusion")
            position += count
            budget *= 2
        return position == len(expected)
    except (ArithmeticError, AttributeError, KeyError, IndexError, TypeError, ValueError, RecursionError):
        return False
