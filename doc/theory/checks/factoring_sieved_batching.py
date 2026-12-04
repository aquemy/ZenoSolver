"""Complete dyadic-width batching with a fixed small discriminant sieve.

Q=1,3,15 are separate fixed policies. Every policy prechecks 3 and 5, then
splits each signed layer into allowed residue progressions of step 4Q. An
unsuccessful base-order condition restarts the unchanged complete width52
search. This is a known-sieve integration comparator, not a new exponent.
"""
from math import gcd, isqrt

from factoring_global_batching import (batch_layer_union, partition_intervals,
                                      prepare_panel, verify_layer_union_exclusion)
from factoring_line_peeling import integer, require
from factoring_peeling_search import factor as width_factor, verify_result as verify_width_result
from factoring_progressive_batching import _checked_layer
from factoring_symbolic import Panel, lattice_for_residue

POLICY = "sieved_dyadic_width"
MODULI = (1, 3, 15)
_SQUARES = {3: frozenset((0, 1)), 5: frozenset((0, 1, 4))}


def _sieved_layers(n, layers, q, work):
    """Enumerate all Q mask trials, including residues beyond a short row.

    Prime tests do not short-circuit. 'admitted_residues' counts every passing
    mask; 'sieved_groups' counts the nonempty progressions actually built.
    """
    primes = () if q == 1 else (3,) if q == 3 else (3, 5)
    output = []
    for a, b, c0, count in layers:
        work["original_layer_groups"] += 1
        work["original_layer_total"] += count
        for residue in range(q):
            work["mask_residue_trials"] += 1
            discriminant = (c0 + 4 * residue) ** 2 - 4 * a * b * n
            allowed = True
            for prime in primes:
                work["mask_prime_tests"] += 1
                allowed = (discriminant % prime in _SQUARES[prime]) and allowed
            if allowed:
                work["admitted_residues"] += 1
                if residue < count:
                    output.append((a, b, c0 + 4 * residue, (count - residue + q - 1) // q))
                    work["sieved_groups"] += 1
    return output


def factor(n, q=1):
    """Return a proper factor or a complete independently checkable exclusion."""
    require(integer(n) and n >= 2, "N must be an integer at least two")
    require(integer(q) and q in MODULI, "unknown fixed sieve modulus")
    panels, layers = [], []
    work = dict(small_prime_checks=0, prepared_panels=0, singleton_checks=0,
                original_layer_groups=0, original_layer_total=0,
                mask_residue_trials=0, mask_prime_tests=0, admitted_residues=0,
                sieved_groups=0, layer_total=0, baby_length=0, giant_bound=0,
                used_width_fallback=False,
                geometry={"width_gauss_steps": 0, "width_direction_tests": 0}, kernel={})

    def done(divisor, reason, fallback=None):
        require(divisor is None or integer(divisor) and 1 < divisor < n and n % divisor == 0)
        return dict(schema_version=1, n=n, policy=POLICY, q=q, factor=divisor,
                    cofactor=None if divisor is None else n // divisor,
                    reason=reason, panels=panels, fallback=fallback, work=work)

    if n % 2 == 0:
        return done(2 if n > 2 else None, "even")
    for prime in (3, 5):
        work["small_prime_checks"] += 1
        divisor = gcd(n, prime)
        if divisor > 1:
            return done(None if divisor == n else divisor, "small_prime")
    limit = isqrt(n)
    if limit * limit == n:
        return done(limit, "square")
    lattice = lattice_for_residue(n, 2, 1)
    for left, right in partition_intervals(n, "dyadic"):
        if left == right:
            panels.append(dict(left=left, right=right, kind="singleton"))
            work["singleton_checks"] += 1
            if n % left == 0:
                return done(left, "singleton")
        else:
            row, layer = prepare_panel(Panel(n, left, right, lattice), "width", work["geometry"])
            panels.append(row)
            layers.append(layer)
            work["prepared_panels"] += 1
    selected = _sieved_layers(n, layers, q, work)
    total = sum(row[3] for row in selected)
    size = isqrt(total - 1) + 1 if total else 0
    work["layer_total"], work["baby_length"] = total, size
    work["giant_bound"] = sum((row[3] + size - 1) // size for row in selected) if size else 0
    outcome = batch_layer_union(n, selected, step=4 * q, alpha=2)
    work["kernel"] = outcome["work"]
    if outcome["status"] == "factor":
        return done(outcome["factor"], "sieved_" + (outcome["reason"] or "order_gcd"))
    if outcome["status"] == "no_prime_factor":
        return done(None, "complete_prime_exclusion")
    require(outcome["status"] == "unresolved", "unknown sieve kernel status")
    work["used_width_fallback"] = True
    fallback = width_factor(n, closure="width_52", selector="rank")
    return done(fallback["factor"], "width_fallback", fallback)


def verify_result(n, result):
    """Reconstruct physical coverage and every allowed subrow independently.

    No generated mask, sieve helper, partition iterator, or width optimizer is
    trusted. Quadratic residues are recomputed by literal square enumeration.
    The existing union checker and width fallback checker share exact arithmetic
    primitives with their generators. Diagnostic counters are not proof data.
    """
    try:
        require(integer(n) and n >= 2 and type(result) is dict)
        require(integer(result["schema_version"]) and result["schema_version"] == 1)
        require(integer(result["n"]) and result["n"] == n and result["policy"] == POLICY)
        q = result["q"]
        require(integer(q) and q in MODULI)
        divisor = result["factor"]
        if divisor is not None:
            return (integer(divisor) and 1 < divisor < n and n % divisor == 0
                    and integer(result["cofactor"]) and result["cofactor"] == n // divisor)
        require(result["cofactor"] is None and type(result["panels"]) is list)
        if result["reason"] == "width_fallback":
            fallback = result["fallback"]
            require(type(fallback) is dict and fallback.get("factor") is None
                    and fallback.get("closure") == "width_52")
            return verify_width_result(n, fallback)
        require(result["fallback"] is None)
        if n in (2, 3, 5):
            return (result["reason"] == ("even" if n == 2 else "small_prime")
                    and result["panels"] == [])
        require(n % 2 and n % 3 and n % 5 and isqrt(n) ** 2 != n)
        require(result["reason"] == "complete_prime_exclusion")
        expected, left, limit = [], 2, isqrt(n)
        while left <= limit:
            expected.append((left, min(2 * left - 1, limit)))
            left *= 2
        require(len(result["panels"]) == len(expected))
        lattice = lattice_for_residue(n, 2, 1)
        primes = [prime for prime in (3, 5) if q % prime == 0]
        residues = {prime: {value * value % prime for value in range(prime)} for prime in primes}
        selected = []
        for row, (left, right) in zip(result["panels"], expected):
            layer = _checked_layer(n, lattice, row, left, right)
            if layer is None:
                continue
            a, b, c0, count = layer
            for residue in range(q):
                if residue >= count:
                    continue
                value = c0 + 4 * residue
                if all((value * value - 4 * a * b * n) % prime in residues[prime] for prime in primes):
                    length = 1 + (count - 1 - residue) // q
                    selected.append((a, b, value, length))
        return verify_layer_union_exclusion(n, selected, step=4 * q, alpha=2)
    except (ArithmeticError, AttributeError, KeyError, IndexError, TypeError, ValueError, RecursionError):
        return False
