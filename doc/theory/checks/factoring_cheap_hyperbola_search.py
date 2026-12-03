"""Complete width-first search with a fixed-cost curve candidate screen.

This is a separate fixed-policy comparator; the earlier measured method is unchanged. It supplies no factor neighborhood,
suffix beyond odd parity, or oracle labels. The checker reconstructs every
negative interval and invokes the relevant independent local cover checker.
"""
from math import isqrt

from factoring_line_peeling import integer, require
from factoring_symbolic import Panel, ceil_cuberoot, lattice_for_residue
from factoring_width_closure import close_panel_width, recover_width_factors
from factoring_hyperbola_closure import recover_hyperbola_factors
from factoring_cheap_hyperbola import close_panel_cheap_hyperbola


def factor(n):
    require(integer(n) and n >= 2, "N must be an integer at least two")
    roots = []
    work = dict(nodes=0, width_attempts=0, hyperbola_attempts=0,
                width_closures=0, hyperbola_closures=0, interval_splits=0,
                singleton_checks=0, maximum_depth=0, width={}, hyperbola={})

    def accumulate(destination, source):
        for key, value in source.items():
            require(integer(value) and value >= 0, "invalid work counter")
            destination[key] = (max(destination.get(key, 0), value)
                                if key.startswith("maximum_") or key.endswith("_max_depth")
                                else destination.get(key, 0) + value)

    def done(divisor, reason):
        require(divisor is None or 1 < divisor < n and n % divisor == 0)
        return dict(schema_version=1, n=n, policy="width_then_cheap_hyperbola_52",
                    factor=divisor, cofactor=n // divisor if divisor is not None else None,
                    reason=reason, roots=roots, work=work)

    if n % 2 == 0:
        return done(2 if n > 2 else None, "even")
    limit = isqrt(n)
    if limit * limit == n:
        return done(limit, "square")
    lattice = lattice_for_residue(n, 2, 1)
    bound = (ceil_cuberoot(n) - 1).bit_length()
    left = 2
    while left <= limit:
        root = dict(left=left, right=min(2 * left - 1, limit))
        roots.append(root)
        pending = [(root, 0)]
        while pending:
            node, depth = pending.pop()
            a, b = node["left"], node["right"]
            work["nodes"] += 1
            work["maximum_depth"] = max(work["maximum_depth"], depth)
            require(depth <= bound, "interval depth bound exceeded")
            if a == b:
                node["kind"] = "singleton"
                work["singleton_checks"] += 1
                if a % 2 and n % a == 0:
                    return done(a, "singleton")
                continue
            panel = Panel(n, a, b, lattice)
            work["width_attempts"] += 1
            outcome = close_panel_width(panel, max_layers=52)
            accumulate(work["width"], outcome["work"])
            if outcome["certificate"] is not None:
                divisors = recover_width_factors(panel, outcome["certificate"])
                node.update(kind="width", certificate=outcome["certificate"])
                work["width_closures"] += 1
                if divisors:
                    return done(divisors[0], "width")
                continue
            work["hyperbola_attempts"] += 1
            outcome = close_panel_cheap_hyperbola(panel, cap=52)
            accumulate(work["hyperbola"], outcome["work"])
            if outcome["certificate"] is not None:
                require(outcome["status"] == "closed", "inconsistent local status")
                divisors = recover_hyperbola_factors(panel, outcome["certificate"])
                node.update(kind="hyperbola", certificate=outcome["certificate"])
                work["hyperbola_closures"] += 1
                if divisors:
                    return done(divisors[0], "hyperbola")
                continue
            require(outcome["status"] == "unresolved", "unknown curve outcome")
            require(depth < bound, "unresolved width panel at depth bound")
            middle = (a + b) // 2
            offspring = [dict(left=a, right=middle), dict(left=middle + 1, right=b)]
            node.update(kind="branch", children=offspring)
            work["interval_splits"] += 1
            pending.extend((child, depth + 1) for child in reversed(offspring))
        left *= 2
    return done(None, "complete_cover")


def verify_result(n, result):
    """Verify a proper factor or the complete explicit negative interval tree."""
    try:
        require(integer(n) and n >= 2 and type(result) is dict)
        require(integer(result["schema_version"]) and result["schema_version"] == 1)
        require(integer(result["n"]) and result["n"] == n)
        require(result["policy"] == "width_then_cheap_hyperbola_52")
        divisor = result["factor"]
        if divisor is not None:
            return (integer(divisor) and 1 < divisor < n and n % divisor == 0
                    and integer(result["cofactor"]) and result["cofactor"] == n // divisor)
        require(result["cofactor"] is None and type(result["roots"]) is list)
        if n == 2:
            return result["reason"] == "even" and not result["roots"]
        require(n % 2 and isqrt(n) ** 2 != n and result["reason"] == "complete_cover")
        expected, left, limit = [], 2, isqrt(n)
        while left <= limit:
            expected.append((left, min(2 * left - 1, limit), 0))
            left *= 2
        require(len(result["roots"]) == len(expected))
        lattice = lattice_for_residue(n, 2, 1)
        bound = (ceil_cuberoot(n) - 1).bit_length()
        pending, seen = list(zip(result["roots"], expected)), set()
        while pending:
            node, (a, b, depth) = pending.pop()
            require(type(node) is dict and id(node) not in seen)
            seen.add(id(node))
            require(integer(node["left"]) and integer(node["right"]))
            require((node["left"], node["right"]) == (a, b) and depth <= bound)
            if node["kind"] == "singleton":
                require(set(node) == {"left", "right", "kind"} and a == b)
                require(a % 2 == 0 or n % a != 0)
            elif node["kind"] == "branch":
                require(set(node) == {"left", "right", "kind", "children"})
                require(a < b and depth < bound)
                require(type(node["children"]) is list and len(node["children"]) == 2)
                middle = (a + b) // 2
                pending.extend(zip(node["children"], ((a, middle, depth + 1),
                                                       (middle + 1, b, depth + 1))))
            else:
                require(set(node) == {"left", "right", "kind", "certificate"} and a < b)
                panel, certificate = Panel(n, a, b, lattice), node["certificate"]
                require(type(certificate) is dict)
                if node["kind"] == "width":
                    require(integer(certificate["degree_budget"]) and certificate["degree_budget"] == 52)
                    require(not recover_width_factors(panel, certificate))
                else:
                    require(node["kind"] == "hyperbola")
                    require(integer(certificate["level_budget"]) and certificate["level_budget"] == 52)
                    require(not recover_hyperbola_factors(panel, certificate))
        return True
    except (ArithmeticError, AttributeError, KeyError, IndexError, TypeError,
            ValueError, RecursionError):
        return False
