#!/usr/bin/env python3
"""Direct rolling-DP comparator for rounded multiple-choice CRT envelopes.

This deliberately uses the same relaxation as the certificate generator, but
stores only the current and next layers and does not produce or verify a proof.
Counts describe high-level transitions, not machine timings or bit operations.
There is no import from either certificate or CRT construction implementation.
"""
from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class Result:
    excludes: bool
    scale: int
    transitions: int
    target_tests: int
    final_envelopes: tuple[tuple[int, int, int], ...]
    peak_buckets: int


def _integer(value: object, name: str, minimum: int | None = None) -> int:
    if type(value) is not int or (minimum is not None and value < minimum):
        raise ValueError(f"{name}: invalid integer")
    return value


def solve(groups, modulus: int, lower: int, upper: int,
          *, max_ticks: int = 256) -> Result:
    """Decide exclusion by the identical rounded relaxation, without a certificate.

    One nonnegative integer must be selected per group. The target is any sum
    congruent modulo ``modulus`` to an integer in the inclusive query interval.
    An exclusion is sound; a surviving envelope is not a witness of feasibility.
    At most max_ticks+1 distinct quotient totals occur in either rolling layer.
    """
    if type(groups) not in (tuple, list):
        raise ValueError("groups must be a tuple or list")
    checked_groups = []
    for group in groups:
        if type(group) not in (tuple, list):
            raise ValueError("each group must be a tuple or list")
        checked_groups.append(tuple(_integer(a, "choice", 0) for a in group))
    groups = tuple(checked_groups)
    _integer(modulus, "modulus", 1)
    _integer(lower, "lower")
    _integer(upper, "upper")
    _integer(max_ticks, "max_ticks", 0)
    if lower > upper:
        raise ValueError("lower must not exceed upper")

    scale = sum(max(group, default=0) for group in groups) // (max_ticks + 1) + 1
    current = {0: (0, 0)}
    transitions = 0
    peak_buckets = 1
    for group in groups:
        next_layer = {}
        for choice in group:
            quotient, residual = divmod(choice, scale)
            for previous_bucket, previous_range in current.items():
                transitions += 1
                bucket = previous_bucket + quotient
                low = previous_range[0] + residual
                high = previous_range[1] + residual
                if bucket in next_layer:
                    old_low, old_high = next_layer[bucket]
                    if old_low < low:
                        low = old_low
                    if old_high > high:
                        high = old_high
                next_layer[bucket] = (low, high)
        current = next_layer
        peak_buckets = max(peak_buckets, len(current))

    envelopes = tuple((bucket, *current[bucket]) for bucket in sorted(current))
    excludes = True
    for bucket, low, high in envelopes:
        low += scale * bucket
        high += scale * bucket
        # [low,high] intersects some [lower+z*M,upper+z*M] exactly when
        # the smallest possible integer z is at most the largest one.
        first_wrap = (low - upper + modulus - 1) // modulus
        last_wrap = (high - lower) // modulus
        if first_wrap <= last_wrap:
            excludes = False
    return Result(excludes, scale, transitions, len(envelopes), envelopes, peak_buckets)
