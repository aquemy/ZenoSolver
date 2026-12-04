"""Independent bounded controls for compressed quadratic roots and layers."""
import argparse
import json
from pathlib import Path
from math import gcd, isqrt
from random import Random

from factoring_quadratic_layers import (LayerWork, QuadraticLayerContext,
    count_support_layers, progression_count, progression_first,
    quadratic_root_progressions)
from factoring_quadratic_support import QuadraticSupport, verify_witness
from factoring_line_peeling import triangle_vertices
from factoring_width_closure import minimum_width


def require(condition, message="quadratic-layer control failed"):
    if not condition:
        raise ValueError(message)


def reject(function, *arguments):
    try:
        function(*arguments)
    except (ValueError, TypeError):
        return
    raise ValueError("malformed input was accepted")


def literal_roots(a, b, c, exponent):
    modulus = 1 << exponent
    return [x for x in range(modulus) if (a*x*x+b*x+c) % modulus == 0]


def expanded(classes, modulus):
    return sorted(x for residue, period in classes for x in range(residue, modulus, period))


def literal_panel(n, left, right, modulus, residue):
    """Physical rectangle oracle: no support polynomial, clipping, or floor sum."""
    answer = []
    for x in range(left, right+1):
        if x % modulus != residue:
            continue
        for y in range(-((-n)//right), n//left+1):
            if ((x*y-n) % modulus**3 == 0
                    and left*right*y <= n*(left+right-x)
                    and left*left*y >= n*(2*left-x)
                    and right*right*y >= n*(2*right-x)):
                answer.append((x, y))
    return answer


def controls():
    rng = Random(20261203)
    result = dict(schema_version=1, exhaustive_polynomials=0, sampled_polynomials=0,
                  signed_intervals=0, large_singular_controls=0,
                  panel_direction_queries=0, layer_queries=0, physical_witnesses=0,
                  minimum_width_queries=0, projection_images=0, rejected_inputs=0,
                  maximum_control_modulus_bits=4096)
    for exponent in range(6):
        modulus = 1 << exponent
        for a in range(modulus):
            for b in range(modulus):
                for c in range(modulus):
                    classes = quadratic_root_progressions(a, b, c, exponent)
                    wanted = literal_roots(a, b, c, exponent)
                    require(len(classes) <= 2 and expanded(classes, modulus) == wanted)
                    require(progression_count(classes, 0, modulus-1) == len(wanted))
                    result["exhaustive_polynomials"] += 1
    for exponent in range(1, 14):
        modulus = 1 << exponent
        for _ in range(300):
            a, b, c = (rng.randrange(-3*modulus, 3*modulus) for _ in range(3))
            classes = quadratic_root_progressions(a, b, c, exponent)
            require(expanded(classes, modulus) == literal_roots(a, b, c, exponent))
            result["sampled_polynomials"] += 1
            lower = rng.randrange(-3*modulus, 3*modulus)
            upper = lower+rng.randrange(100)
            wanted = [x for x in range(lower, upper+1) if (a*x*x+b*x+c) % modulus == 0]
            require(progression_count(classes, lower, upper) == len(wanted))
            require(progression_first(classes, lower, upper) == (wanted[0] if wanted else None))
            require(progression_count(classes, upper+1, lower-1) == 0)
            require(progression_first(classes, upper+1, lower-1) is None)
            result["signed_intervals"] += 1
    for exponent in (64, 128, 512, 1024, 4096):
        for shift in (0, 1, exponent//4, exponent//2):
            a = rng.randrange(1, 1 << min(32, exponent)) | 1
            half_b = rng.randrange(-1000, 1000)
            square = (1 << shift)*((rng.randrange(1, 1000) << 1)+1)
            modulus = 1 << exponent
            c = (half_b*half_b-square*square)*pow(a, -1, modulus) % modulus
            work = LayerWork()
            classes = quadratic_root_progressions(a, 2*half_b, c, exponent, work)
            require(classes and len(classes) <= 2)
            require(work.simple_lift_steps+work.square_lift_steps <= 2*exponent)
            for residue, period in classes:
                for j in (-2, -1, 0, 1, 2):
                    x = residue+j*period
                    require((a*x*x+2*half_b*x+c) % modulus == 0)
            result["large_singular_controls"] += 1
    for n in range(3, 200, 2):
        limit = isqrt(n)
        if limit <= 2:
            continue
        for modulus in (4, 16, 64):
            for residue in (1, modulus-1):
                support = QuadraticSupport(n, modulus, residue)
                panel = support.panel(2, limit)
                vertices = triangle_vertices(panel)
                direction, _, _ = minimum_width(vertices)
                literal = literal_panel(n, 2, limit, modulus, residue)
                integer_points = {}
                for x, y in literal:
                    u = (x-residue)//modulus
                    v, remainder = divmod(y-support.base.ybase-modulus*support.base.slope*u,
                                          modulus*modulus)
                    require(remainder == 0)
                    integer_points[(x, y)] = (u, v)
                for direction in (direction, (1, 0), (0, 1), (2, -3), (-5, 2)):
                    projections = [direction[0]*u+direction[1]*v for u, v in vertices]
                    low, high = min(projections), max(projections)
                    context = QuadraticLayerContext(support, panel, direction)
                    total = 0
                    for level in range(-((-low.numerator)//low.denominator),
                                       high.numerator//high.denominator+1):
                        layer = context.count_layer(level)
                        wanted = [point for point, (u, v) in integer_points.items()
                                  if direction[0]*u+direction[1]*v == level]
                        require(layer["count"] == len(wanted))
                        require((layer["witness"] is None) == (not wanted))
                        if layer["witness"] is not None:
                            require(layer["witness"] in wanted)
                            require(verify_witness(n, 2, limit, modulus, residue, layer["witness"]))
                            result["physical_witnesses"] += 1
                        total += layer["count"]
                        result["layer_queries"] += 1
                    require(total == len(literal))
                    counted = count_support_layers(support, panel, direction)
                    require(counted["count"] == len(literal))
                    result["panel_direction_queries"] += 1
                counted = count_support_layers(support, panel)
                require(counted["count"] == len(literal))
                result["minimum_width_queries"] += 1
    for exponent in range(2, 10):
        modulus = 1 << exponent
        for _ in range(100):
            q2, q1, q0 = rng.randrange(modulus) | 1, rng.randrange(modulus), rng.randrange(modulus)
            while True:
                a, b = rng.randrange(-100, 101), rng.randrange(-100, 101)
                if gcd(a, b) == 1:
                    break
            image = {(a*u+b*(q2*u*u+q1*u+q0)) % modulus for u in range(modulus)}
            require(6*len(image) >= modulus)
            step = min(modulus, 8)
            require(any(all(x in image for x in range(residue, modulus, step))
                        for residue in range(step)))
            result["projection_images"] += 1
    bad_polynomials = ((1, 2, 3, -1), (True, 2, 3, 4), (1, 2.0, 3, 4),
                       (1, 2, "3", 4), (1, 2, 3, True), (1, 2, 3, 4.0))
    for arguments in bad_polynomials:
        reject(quadratic_root_progressions, *arguments)
        result["rejected_inputs"] += 1
    bad_classes = (((0, 0),), ((0, -1),), ((0, 3),), ((-1, 4),), ((4, 4),),
                   ((0, 2), (0, 4)), ((True, 2),), ((0, 1), (1, 2), (3, 4)),
                   "bad", ((0,),))
    for classes in bad_classes:
        for function in (progression_count, progression_first):
            reject(function, classes, -10, 10)
            result["rejected_inputs"] += 1
    support = QuadraticSupport(77, 16, 1)
    panel = support.panel(2, 8)
    for direction in ((0, 0), (2, 4), (True, 0), (1, 0.0), (1,), "bad"):
        reject(QuadraticLayerContext, support, panel, direction)
        reject(count_support_layers, support, panel, direction)
        result["rejected_inputs"] += 2
    reject(QuadraticLayerContext, QuadraticSupport(79, 16, 1), panel, (1, 0))
    reject(QuadraticLayerContext, support, object(), (1, 0))
    reject(QuadraticLayerContext(support, panel, (1, 0)).count_layer, True)
    result["rejected_inputs"] += 3
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    options = parser.parse_args()
    record = json.dumps(controls(), sort_keys=True, indent=2) + "\n"
    if options.output:
        options.output.write_text(record)
    else:
        print(record, end="")
