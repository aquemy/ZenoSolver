"""Literal and arithmetic adversaries for direct Euclidean prefix selection.

No timing comparison is performed. Large equality strips use independently
solved congruences; large skew polygons use known unimodular images of a small
literal lattice set. Full panel scans occur only in this control module.
"""
import argparse
from hashlib import sha256
from itertools import combinations, product
import json
from math import gcd, isqrt
from random import Random

from factoring_direct_select import DirectWork, polygon_first, select_first, strip_first
from factoring_line_peeling import Remaining, normalize_line, through
from factoring_line_peeling_controls import literal
from factoring_symbolic import Panel, lattice_for_residue


def ensure(condition, message):
    if not condition:
        raise RuntimeError(message)


def brute_strip(lo, hi, lower, upper):
    a, b, m = lower
    c, d, n = upper
    for x in range(lo, hi + 1):
        y = -((-a * x - b) // m)
        if y <= (c * x + d) // n:
            return x, y
    return None


def fib_pair(index):
    a, b = 0, 1
    for _ in range(index):
        a, b = b, a + b
    return a, b


def strip_controls():
    counts = dict(exhaustive=0, translated=0, large_congruence=0,
                  large_unimodular_polygons=0, maximum_euclidean_depth=0)
    for m, n, a, b, c, d in product(range(1, 4), range(1, 4),
                                   range(-3, 4), range(-3, 4),
                                   range(-3, 4), range(-3, 4)):
        for lo, hi in ((-4, 4), (0, 7), (3, 3)):
            expected = brute_strip(lo, hi, (a, b, m), (c, d, n))
            work = DirectWork()
            actual = strip_first(lo, hi, (a, b, m), (c, d, n), work)
            ensure(actual == expected, f"strip mismatch {(lo, hi, (a,b,m), (c,d,n))}")
            counts["exhaustive"] += 1
            counts["maximum_euclidean_depth"] = max(counts["maximum_euclidean_depth"],
                                                     work.direct_max_depth)
    rng = Random(20261207)
    for bits in (64, 256, 1024, 4096):
        translation = 2 ** bits + 137
        for _ in range(40):
            lo, hi = sorted((rng.randrange(-8, 8), rng.randrange(-8, 8)))
            lower = (rng.randrange(-9, 10), rng.randrange(-9, 10), rng.randrange(1, 10))
            upper = (rng.randrange(-9, 10), rng.randrange(-9, 10), rng.randrange(1, 10))
            expected = brute_strip(lo, hi, lower, upper)
            xx, yy, shear = -translation, translation ** 2, translation + 17
            def transform(line):
                a, b, m = line
                return a + shear * m, b - (a + shear * m) * xx + yy * m, m
            got = strip_first(lo + xx, hi + xx, transform(lower), transform(upper))
            wanted = None if expected is None else (expected[0] + xx,
                                                     expected[1] + yy + shear * expected[0])
            ensure(got == wanted, "large affine translation mismatch")
            counts["translated"] += 1

    large_records = []
    for index in (16, 64, 256, 1024, 4096):
        numerator, denominator = fib_pair(index)
        for sign, width in product((-1, 1), (0, 1, 2)):
            a, m = sign * numerator, denominator
            b = -(m // 2) * a
            lo = -(1 << (m.bit_length() + 3)) + 11
            inverse = pow(a, -1, m)
            residues = [0] + list(range(m - width, m))
            solutions = []
            for residue in residues:
                x_residue = (residue - b) * inverse % m
                x = lo + (x_residue - lo) % m
                y = -((-a * x - b) // m)
                solutions.append((x, y))
            expected = min(solutions)
            for hi in (expected[0] - 1, lo + 3 * m):
                work = DirectWork()
                got = strip_first(lo, hi, (a, b, m), (a, b + width, m), work)
                wanted = expected if expected[0] <= hi else None
                ensure(got == wanted, "large congruence stripe mismatch")
                # Independent finite bound, not a claimed tight complexity fit.
                ensure(work.direct_max_depth <= 2 * m.bit_length() + 2,
                       "Euclidean depth exceeds standard denominator bound")
                counts["large_congruence"] += 1
                counts["maximum_euclidean_depth"] = max(counts["maximum_euclidean_depth"],
                                                         work.direct_max_depth)
                large_records.append(dict(index=index, coefficient_bits=m.bit_length(),
                                          sign=sign, width=width, empty=wanted is None,
                                          euclidean_steps=work.direct_euclidean_steps,
                                          depth=work.direct_max_depth))

        # Transform a small known integer set by a huge integral unimodular map.
        f, g = numerator, denominator
        matrix = (g, f, f, g - f)
        aa, bb, cc, dd = matrix
        determinant = aa * dd - bb * cc
        ensure(abs(determinant) == 1, "Fibonacci map is not unimodular")
        base = [(1,0,3), (-1,0,3), (0,1,3), (0,-1,3)]
        for extra in ([], [(1,1,-1)], [(1,-1,0),(-1,1,0)],
                      [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],
                      [(1,0,-4)]):
            original = base + extra
            source = [(x,y) for x in range(-3,4) for y in range(-3,4)
                      if all(a*x+b*y+c>=0 for a,b,c in original)]
            points = sorted((aa*x+bb*y,cc*x+dd*y) for x,y in source)
            transformed = [(determinant*(a*dd-b*cc),
                            determinant*(-a*bb+b*aa), c) for a,b,c in original]
            span = 3*(abs(aa)+abs(bb))
            actual = polygon_first(transformed, -span, span, DirectWork())
            ensure(actual == (points[0] if points else None), "large skew polygon mismatch")
            counts["large_unimodular_polygons"] += 1
    return counts, large_records


def forbid_count(*args, **kwargs):
    raise RuntimeError("direct selector called a count/rank oracle")


def check_panel(panel, line_sets, counts, records, old_compare=False):
    points = literal(panel)
    for lines in line_sets:
        expected = [point for point in points
                    if all(a*point[0]+b*point[1] != c for a,b,c in lines)]
        for limit in (0, 1, 3, 5):
            # The selector must remain valid if count and old select are disabled.
            old_count, old_select = panel.count, panel.select
            panel.count = panel.select = forbid_count
            try:
                got, work = select_first(panel, lines, limit)
            finally:
                panel.count, panel.select = old_count, old_select
            ensure(got == expected[:limit], "panel prefix differs from physical oracle")
            ensure(work["direct_points"] <= 4*limit, "enumerated more than sign-cell prefixes")
            counts["prefixes"] += 1
            records.append((panel.n,panel.left,panel.right,panel.lattice.modulus,
                            panel.lattice.a0,lines,limit,got,work))
        if old_compare:
            remaining = Remaining(panel, lines)
            wanted = [remaining.select(rank) for rank in range(1,min(5,remaining.count())+1)]
            got, _ = select_first(panel, lines, 5)
            ensure(got == wanted, "old rank/select mismatch")
            counts["old_rank_comparisons"] += 1
    counts["panels"] += 1
    counts["literal_points"] += len(points)


def panel_controls():
    counts = dict(panels=0, literal_points=0, prefixes=0, old_rank_comparisons=0,
                  arbitrary_line_sets=0, large_panel_comparisons=0, invalid_inputs=0)
    records = []
    for n in range(5,100,2):
        for a in range(1,5):
            for b in range(a+1,a+4):
                for m,r in ((1,0),(2,1),(4,1),(4,3)):
                    panel = Panel(n,a,b,lattice_for_residue(n,m,r))
                    points = literal(panel)
                    u,v = points[0] if points else (panel.lo,0)
                    line_sets = [(), ((1,0,u),), ((0,1,v),),
                                 ((1,0,u),(1,0,u+1)), ((1,0,u),(0,1,v))]
                    if len(points)>=2:
                        oblique=through(points[0],points[-1])
                        if oblique not in ((1,0,u),(0,1,v)):
                            line_sets.append((oblique,(0,1,v)))
                    check_panel(panel,line_sets,counts,records,old_compare=(n%17==0))
    # Exhaustive zero/one/two-line combinations in a finite independent set.
    lines = sorted({normalize_line(a,b,c) for a,b,c in product(range(-1,2),repeat=3)
                    if a or b})
    all_sets = [()] + [(line,) for line in lines] + list(combinations(lines,2))
    for n in (11,35,53,97):
        for a,b,m,r in ((1,5,1,0),(2,7,2,1),(3,8,4,3)):
            check_panel(Panel(n,a,b,lattice_for_residue(n,m,r)),all_sets,
                        counts,records,old_compare=False)
            counts["arbitrary_line_sets"] += len(all_sets)

    for bits in (64,128,256):
        n=(1<<bits)+137
        a=isqrt(n)//3
        for m,r in ((2,1),(16,3),(1<<(bits//4),7)):
            panel=Panel(n,a,2*a-1,lattice_for_residue(n,m,r))
            initial=[panel.select(rank) for rank in range(1, min(2,panel.count())+1)]
            def coordinates(point):
                x,y=point; lat=panel.lattice
                u=(x-lat.a0)//lat.modulus
                return u,(y-lat.ybase-lat.modulus*lat.slope*u)//lat.modulus**2
            first=[coordinates(point) for point in initial]
            sets=[()]
            if first:
                u,v=first[0]
                sets += [((1,0,u),),((1,0,u),(0,1,v))]
            if len(first)==2:
                line=through(*first)
                sets += [(line,)]
            for removed in sets:
                remaining=Remaining(panel,removed)
                expected=[remaining.select(rank) for rank in range(1,min(5,remaining.count())+1)]
                old_count,old_select=panel.count,panel.select
                panel.count=panel.select=forbid_count
                try:
                    actual,_=select_first(panel,removed,5)
                finally:
                    panel.count,panel.select=old_count,old_select
                ensure(actual==expected,"large panel count-oracle mismatch")
                counts["large_panel_comparisons"]+=1

    panel=Panel(97,2,8,lattice_for_residue(97,2,1))
    invalid=[((),True),((),-1),((),1.5),((),"5"),
             (((0,0,0),),5),(((True,0,1),),5),(((1,0),),5),
             (((1,0,0),(1,0,0)),5),(((1,0,0),(0,1,0),(1,1,0)),5),
             (((2,0,1),),5),(None,5)]
    for removed,limit in invalid:
        try:
            select_first(panel,removed,limit)
        except ValueError:
            counts["invalid_inputs"]+=1
        else:
            raise RuntimeError("invalid selector argument accepted")
    canonical=json.dumps(records,sort_keys=True,separators=(",",":"))
    return counts,sha256(canonical.encode()).hexdigest()


def run():
    strips,large_records=strip_controls()
    panels,digest=panel_controls()
    return dict(schema_version=1,scope="exact direct selection correctness; no timing claim",
                strip_controls=strips,panel_controls=panels,
                panel_records_sha256=digest,large_strip_records=large_records)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--output")
    args=parser.parse_args()
    result=json.dumps(run(),indent=2,sort_keys=True)+"\n"
    if args.output:
        with open(args.output,"w") as stream:
            stream.write(result)
    else:
        print(result,end="")
