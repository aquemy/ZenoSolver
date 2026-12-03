"""Complete fixed-interval factoring search with count-only degree-two closure.

The certificate contains a full cover for a negative result. A separate checker
reconstructs the dyadic roots, interval partition, suffix lattice and line
coverage. Positive results are checked by multiplication and divisibility.
The matched rank-plus-four mode changes only the panel closure. Neither mode
uses prime labels, factor-pair oracles or adaptive refinement policies.
"""
from dataclasses import asdict
from math import isqrt

from factoring_adaptive import make_cell, children, cell_panel
from factoring_line_peeling import (Remaining, Work, close_panel, identity,
                                    integer, normalize_line, recover_factors,
                                    require, SELECTORS, select_prefix)
from factoring_moments import panel_moments
from factoring_symbolic import Panel, ceil_cuberoot, lattice_for_residue


CLOSURES = ("peel_two", "lazy_rank_four", "count_first_rank_four", "width_52")


def rank_four_cover(panel, selector="rank"):
    """Moment rank closure, plus enumeration when at most four points remain."""
    moments, work = panel_moments(panel), Work()
    extra_work = {}
    count, lat = moments["count"], panel.lattice
    lines, points = [], []
    if count == 0:
        pass
    elif count == 1:
        u = (moments["Sx"] - lat.a0) // lat.modulus
        v = (moments["Sy"] - lat.ybase - lat.modulus * lat.slope * u) // lat.modulus ** 2
        points = [(u, v)]
    elif moments["rank"] == 1:
        a, b, c = moments["line"]
        lines = [normalize_line(lat.modulus * (a + b * lat.slope),
                                b * lat.modulus ** 2,
                                c - a * lat.a0 - b * lat.ybase)]
    elif count <= 4:
        remaining = Remaining(panel, work=work)
        points = list(select_prefix(remaining, count, selector, extra_work))
    else:
        return None, asdict(work)
    certificate = dict(schema_version=1, panel=identity(panel), degree_budget=2,
                       lines=[list(line) for line in lines],
                       exception_points=[list(point) for point in points],
                       candidate_count=count)
    return certificate, dict(asdict(work), **extra_work)


def count_first_rank_four_cover(panel, selector="rank"):
    """The same rank-plus-four condition with counting before moment work."""
    work, extra_work = Work(), {}
    remaining = Remaining(panel, work=work)
    count = remaining.count()
    if count <= 4:
        points = list(select_prefix(remaining, count, selector, extra_work))
        certificate = dict(schema_version=1, panel=identity(panel), degree_budget=2,
                           lines=[], exception_points=[list(point) for point in points],
                           candidate_count=count)
        return certificate, dict(asdict(work), **extra_work), 0
    certificate, extra_work = rank_four_cover(panel, selector)
    combined = asdict(work)
    for key, value in extra_work.items():
        combined[key] = combined.get(key, 0) + value
    return certificate, combined, 1


def factor(n, closure="peel_two", selector="rank"):
    """Find a proper divisor or produce a checked complete negative cover.

    Uses a lazy, left-first stack. The returned proof is always retained, while
    statistics are diagnostic and are not trusted by the independent checker.
    No wall-clock values enter this deterministic result.
    """
    require(integer(n) and n >= 2, "n must be an integer at least two")
    require(closure in CLOSURES, "unknown closure")
    require(selector in SELECTORS, "unknown selector")
    stats = dict(n=n, nodes=0, analyses=0, panels=0, moment_calls=0,
                 interval_splits=0, covers=0, abscissas=0, max_depth=0,
                 line_leaves=0, exception_leaves=0, empty_leaves=0,
                 depth_bound=(ceil_cuberoot(n) - 1).bit_length(),
                 work=asdict(Work()))
    roots = []

    def done(divisor, reason):
        require(divisor is None or 1 < divisor < n and n % divisor == 0)
        return dict(schema_version=1, n=n, closure=closure, factor=divisor,
                    cofactor=n // divisor if divisor is not None else None,
                    reason=reason, stats=stats, roots=roots,
                    **({"selector": selector} if selector != "rank" else {}))

    if n % 2 == 0:
        return done(2 if n > 2 else None, "even")
    limit = isqrt(n)
    if limit * limit == n:
        return done(limit, "square")
    left = 2
    while left <= limit:
        root = dict(cell=make_cell(left, min(2 * left - 1, limit)))
        roots.append(root)
        pending = [root]
        while pending:
            node = pending.pop()
            cell = node["cell"]
            depth = cell["splits"]
            stats["nodes"] += 1
            stats["analyses"] += 1
            stats["max_depth"] = max(stats["max_depth"], depth)
            require(depth <= stats["depth_bound"], "interval depth bound exceeded")
            a, b = cell["left"], cell["right"]
            if a == b:
                node["kind"] = "abscissa"
                stats["abscissas"] += 1
                if a % 2 and n % a == 0:
                    return done(a, "certified_cover_cell")
                continue
            panel = cell_panel(n, cell)
            stats["panels"] += 1
            if closure == "peel_two":
                generated = close_panel(panel, 2, selector)
                certificate, work = generated["certificate"], generated["work"]
            elif closure == "width_52":
                from factoring_width_closure import close_panel_width
                generated = close_panel_width(panel, max_layers=52)
                certificate, work = generated["certificate"], generated["work"]
            elif closure == "lazy_rank_four":
                certificate, work = rank_four_cover(panel, selector)
                stats["moment_calls"] += 1
            else:
                certificate, work, moment_calls = count_first_rank_four_cover(panel, selector)
                stats["moment_calls"] += moment_calls
            for key, value in work.items():
                stats["work"][key] = (max(stats["work"].get(key, 0), value)
                                      if key.endswith("_max_depth")
                                      else stats["work"].get(key, 0) + value)
            if certificate is not None:
                # Recovery invokes the independent rational-edge cover checker.
                if closure == "width_52":
                    from factoring_width_closure import recover_width_factors
                    divisors = recover_width_factors(panel, certificate)
                else:
                    divisors = recover_factors(panel, certificate)
                node.update(kind="cover", certificate=certificate)
                stats["covers"] += 1
                stats["line_leaves"] += bool(certificate["lines"])
                stats["exception_leaves"] += bool(certificate["exception_points"])
                stats["empty_leaves"] += certificate["candidate_count"] == 0
                if divisors:
                    return done(divisors[0], "certified_cover_cell")
                continue
            require(depth < stats["depth_bound"], "unresolved panel at depth bound")
            offspring = [dict(cell=child) for child in children(cell, "interval")]
            node.update(kind="branch", children=offspring)
            stats["interval_splits"] += 1
            pending.extend(reversed(offspring))
        left *= 2
    return done(None, "exhausted_complete_cover")


def verify_result(n, result):
    """Check a factor, or every leaf and every interval of a negative cover.

    Does not call factor, its closure generator, or the generator's child/cell
    constructors. Polynomial moments are never needed by this checker. The
    floor-count primitive and quadratic root routine are shared dependencies.
    """
    try:
        require(integer(n) and n >= 2 and type(result) is dict)
        require(integer(result["schema_version"]) and result["schema_version"] == 1)
        require(integer(result["n"]) and result["n"] == n)
        require(result["closure"] in CLOSURES)
        require(result.get("selector", "rank") in SELECTORS)
        divisor = result["factor"]
        if divisor is not None:
            return (integer(divisor) and 1 < divisor < n and n % divisor == 0
                    and integer(result["cofactor"]) and result["cofactor"] == n // divisor)
        require(result["cofactor"] is None)
        require(type(result["roots"]) is list)
        if n == 2:
            return result["reason"] == "even" and result["roots"] == []
        require(n % 2 == 1 and isqrt(n) ** 2 != n)
        require(result["reason"] == "exhausted_complete_cover")
        expected_roots, left, limit = [], 2, isqrt(n)
        while left <= limit:
            expected_roots.append((left, min(2 * left - 1, limit), 0))
            left *= 2
        require(len(result["roots"]) == len(expected_roots))
        pending = list(zip(result["roots"], expected_roots))
        seen = set()
        bound = (ceil_cuberoot(n) - 1).bit_length()
        lattice = lattice_for_residue(n, 2, 1)
        while pending:
            node, (a, b, depth) = pending.pop()
            require(type(node) is dict and id(node) not in seen)
            seen.add(id(node))
            cell = node["cell"]
            expected = dict(left=a, right=b, modulus=2, residue=1, splits=depth, lifts=0)
            require(type(cell) is dict and set(cell) == set(expected))
            require(all(integer(value) for value in cell.values()) and cell == expected)
            require(depth <= bound)
            if node["kind"] == "branch":
                require(set(node) == {"cell", "kind", "children"})
                require(a < b and depth < bound)
                require(type(node["children"]) is list and len(node["children"]) == 2)
                middle = (a + b) // 2
                pending.extend(zip(node["children"], ((a, middle, depth + 1),
                                                       (middle + 1, b, depth + 1))))
            elif node["kind"] == "abscissa":
                require(set(node) == {"cell", "kind"} and a == b)
                require(a % 2 == 0 or n % a != 0)
            elif node["kind"] == "cover":
                require(set(node) == {"cell", "kind", "certificate"} and a < b)
                require(type(node["certificate"]) is dict
                        and integer(node["certificate"]["degree_budget"])
                        and node["certificate"]["degree_budget"]
                        == (52 if result["closure"] == "width_52" else 2))
                panel = Panel(n, a, b, lattice)
                if result["closure"] == "width_52":
                    from factoring_width_closure import recover_width_factors
                    require(not recover_width_factors(panel, node["certificate"]))
                else:
                    require(not recover_factors(panel, node["certificate"]))
            else:
                return False
        return True
    except (AssertionError, AttributeError, KeyError, IndexError, TypeError,
            ValueError, ZeroDivisionError, RecursionError):
        return False
