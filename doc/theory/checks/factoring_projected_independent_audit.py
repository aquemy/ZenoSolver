"""Independent seeded physical-oracle audit of projected cover checking.

Certificates are constructed directly from literal rational extrema, without
calling either projected-cover generator or projection-range implementation.
The oracle enumerates original physical triangle inequalities and congruences.
This checks bounded cases; it is not a proof or a performance experiment.
"""
import argparse
from hashlib import sha256
import json
from random import Random

from factoring_line_peeling import identity
from factoring_projected_cover import (_checked_range, verify_projected_cover,
                                      recover_projected_factors)
from factoring_projection_support_controls import physical_points, curve_value
from factoring_symbolic import Panel, lattice_for_residue


SEED = 202612034


def run_audit():
    rng, rows = Random(SEED), []
    for j in range(256):
        n = 2*rng.randrange(2, 501)+1
        m = (4, 16)[j % 2]
        r = 2*rng.randrange(m//2)+1
        left = rng.randrange(1, 9)
        right = left+rng.randrange(1, 17)
        lat = lattice_for_residue(n, m, r)
        panel = Panel(n, left, right, lat)
        constant = (r*lat.ybase-n)//(m*m)
        linear = (r*lat.slope+lat.ybase)//m
        inverse = pow(r, -1, m)
        for _ in range(4):
            d = rng.randrange(-3, 4)
            coefficients = [d*inverse*z % m+m*rng.randrange(-2, 3)
                            for z in (constant, linear, lat.slope)]+[d]
            if not any(coefficients[1:]):
                coefficients[1] += m
            for kind in ("affine", "quadratic"):
                points = physical_points(panel, kind == "quadratic")
                support = sorted({u for u, _, _ in points})
                values = [curve_value(panel, coefficients, u) for u in support]
                expected = (min(values), max(values)) if values else None
                actual = _checked_range(panel, coefficients, kind)
                if actual != expected:
                    raise ValueError(("range mismatch", n, m, r, left, right,
                                      coefficients, kind, expected, actual))
                if expected is None:
                    levels = []
                else:
                    lo = -((-expected[0].numerator)//expected[0].denominator)
                    hi = expected[1].numerator//expected[1].denominator
                    levels = list(range(lo, hi+1))
                certificate = dict(schema_version=1, kind="projected-hyperbola",
                                   support_kind=kind, panel=identity(panel),
                                   level_budget=max(1, len(levels)),
                                   coefficients=coefficients, levels=levels)
                if not verify_projected_cover(panel, certificate):
                    raise ValueError("literal certificate rejected")
                found = recover_projected_factors(panel, certificate)
                expected_factors = sorted({x for _, x, y in points if 1 < x < n and x*y == n})
                if found != expected_factors:
                    raise ValueError(("recovery mismatch", n, m, r, left, right,
                                      coefficients, kind, found, expected_factors))
                rows.append([n, m, r, left, right, coefficients, kind, levels, found])
    encoded = json.dumps(rows, sort_keys=True, separators=(",", ":")).encode()
    return dict(schema_version=1, status="passed", seed=SEED, physical_panels=256,
                range_checker_queries=len(rows), literal_certificate_checks=len(rows),
                factor_recoveries_checked=len(rows), evidence_sha256=sha256(encoded).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output")
    args = parser.parse_args()
    encoded = json.dumps(run_audit(), indent=2, sort_keys=True)+"\n"
    if args.output:
        with open(args.output, "w") as stream:
            stream.write(encoded)
    else:
        print(encoded, end="")
