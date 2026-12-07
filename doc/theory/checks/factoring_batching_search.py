"""Complete prime-divisor search using checked geometric-layer batching.

A panel exclusion rules out prime divisors, not all represented divisors.
The first unresolved base/order case restarts the unchanged complete width
search. All work before that fallback is retained in the diagnostics.
"""
from math import isqrt

from factoring_line_peeling import integer, require
from factoring_symbolic import Panel, lattice_for_residue
from factoring_layer_bsgs import close_panel_bsgs, verify_panel_exclusion
from factoring_peeling_search import factor as width_factor, verify_result as verify_width_result


def factor(n):
    require(integer(n) and n >= 2, "N must be an integer at least two")
    panels, work = [], dict(panels=0, singleton_checks=0, used_width_fallback=False,
                           kernel={})

    def done(divisor, reason, fallback=None):
        require(divisor is None or integer(divisor) and 1 < divisor < n and n % divisor == 0,
                "invalid recovered divisor")
        return dict(schema_version=1, n=n, factor=divisor,
                    cofactor=n // divisor if divisor is not None else None,
                    reason=reason, panels=panels, fallback=fallback, work=work)

    if n % 2 == 0:
        return done(2 if n > 2 else None, "even")
    limit = isqrt(n)
    if limit * limit == n:
        return done(limit, "square")
    lattice = lattice_for_residue(n, 2, 1)
    left = 2
    while left <= limit:
        right = min(2 * left - 1, limit)
        if left == right:
            work["singleton_checks"] += 1
            panels.append(dict(left=left, right=right, kind="singleton"))
            if n % left == 0:
                return done(left, "singleton")
        else:
            outcome = close_panel_bsgs(Panel(n, left, right, lattice), alpha=2)
            work["panels"] += 1
            for key, value in outcome["work"].items():
                require(integer(value) and value >= 0, "invalid kernel counter")
                # A maximum-size counter is not an additive work count.
                work["kernel"][key] = (max(work["kernel"].get(key, 0), value)
                                       if "max" in key else work["kernel"].get(key, 0) + value)
            if outcome["status"] == "factor":
                panels.append(dict(left=left, right=right, kind="factor"))
                return done(outcome["factor"], "batch_factor")
            if outcome["status"] == "no_prime_factor":
                panels.append(dict(left=left, right=right, kind="prime_exclusion",
                                   certificate=outcome["certificate"]))
            else:
                require(outcome["status"] == "unresolved", "unknown kernel status")
                panels.append(dict(left=left, right=right, kind="unresolved"))
                work["used_width_fallback"] = True
                fallback = width_factor(n, closure="width_52", selector="rank")
                return done(fallback["factor"], "width_fallback", fallback)
        left *= 2
    return done(None, "complete_prime_exclusion")


def verify_result(n, result):
    """Check a proper factor or complete prime-divisor coverage independently.

    Negative verification does not trust the generator's interval construction,
    width optimizer or diagnostic counters. Arithmetic kernel dependencies and
    the existing width checker remain shared trusted code.
    """
    try:
        require(integer(n) and n >= 2 and type(result) is dict)
        require(integer(result["schema_version"]) and result["schema_version"] == 1)
        require(integer(result["n"]) and result["n"] == n)
        divisor = result["factor"]
        if divisor is not None:
            return (integer(divisor) and 1 < divisor < n and n % divisor == 0
                    and integer(result["cofactor"]) and result["cofactor"] == n // divisor)
        require(result["cofactor"] is None)
        require(type(result["panels"]) is list)
        if result["reason"] == "width_fallback":
            fallback = result["fallback"]
            require(type(fallback) is dict and fallback.get("factor") is None)
            require(fallback.get("closure") == "width_52")
            return verify_width_result(n, fallback)
        require(result["fallback"] is None)
        if n == 2:
            return result["reason"] == "even" and result["panels"] == []
        require(n % 2 == 1 and isqrt(n) ** 2 != n)
        require(result["reason"] == "complete_prime_exclusion")
        expected, left, limit = [], 2, isqrt(n)
        while left <= limit:
            expected.append((left, min(2 * left - 1, limit)))
            left *= 2
        require(len(result["panels"]) == len(expected))
        lattice = lattice_for_residue(n, 2, 1)
        for row, (left, right) in zip(result["panels"], expected):
            require(type(row) is dict and integer(row["left"]) and integer(row["right"]))
            require((row["left"], row["right"]) == (left, right))
            if left == right:
                require(set(row) == {"left", "right", "kind"})
                require(row["kind"] == "singleton" and n % left != 0)
            else:
                require(set(row) == {"left", "right", "kind", "certificate"})
                require(row["kind"] == "prime_exclusion")
                require(verify_panel_exclusion(Panel(n, left, right, lattice), row["certificate"]))
        return True
    except (KeyError, IndexError, TypeError, ValueError, AttributeError,
            ZeroDivisionError, OverflowError, RecursionError):
        return False
