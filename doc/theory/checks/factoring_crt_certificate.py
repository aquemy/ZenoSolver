#!/usr/bin/env python3
"""Budgeted, group-aware envelopes for modular multiple-choice sums.

This is an arithmetic research certificate, not an MZT price certificate.
The generator is a rounded multiple-choice dynamic program.  The verifier
checks local transition containment and does not trust claimed exclusions.
"""
from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class Envelope:
    bucket: int
    lower: int
    upper: int


@dataclass(frozen=True)
class Certificate:
    scale: int
    max_ticks: int
    layers: tuple[tuple[Envelope, ...], ...]
    generation_transitions: int


@dataclass(frozen=True)
class Verification:
    excludes: bool
    transition_tests: int
    target_tests: int
    possible_target_buckets: tuple[int, ...]
    stored_envelopes: int


def _integer(value: object, name: str, minimum: int | None = None) -> int:
    if type(value) is not int:
        raise ValueError(f"{name} must be an integer, not a bool or coercible value")
    if minimum is not None and value < minimum:
        raise ValueError(f"{name} must be at least {minimum}")
    return value


def _problem(groups, modulus: int, lower: int, upper: int):
    if type(groups) not in (tuple, list):
        raise ValueError("groups must be a tuple or list")
    checked = []
    for i, group in enumerate(groups):
        if type(group) not in (tuple, list):
            raise ValueError(f"group {i} must be a tuple or list")
        checked.append(tuple(_integer(a, f"group {i} choice", 0) for a in group))
    _integer(modulus, "modulus", 1)
    _integer(lower, "lower")
    _integer(upper, "upper")
    if lower > upper:
        raise ValueError("lower must not exceed upper")
    return tuple(checked)


def _intersects_modular_interval(lo: int, hi: int, modulus: int,
                                 lower: int, upper: int) -> bool:
    # There is an integer t with [lo,hi] meeting [lower+t*M,upper+t*M]
    # iff ceil((lo-upper)/M) <= floor((hi-lower)/M).
    return -((upper - lo) // modulus) <= (hi - lower) // modulus


def generate(groups, modulus: int, lower: int, upper: int,
             *, max_ticks: int = 256) -> Certificate:
    """Generate a sound over-approximation with at most max_ticks+1 buckets.

    Choose one nonnegative integer from each group.  The question is whether
    their sum is congruent modulo ``modulus`` to an integer in [lower,upper].
    Failure to exclude leaves this question unresolved.
    """
    groups = _problem(groups, modulus, lower, upper)
    _integer(max_ticks, "max_ticks", 0)
    total_max = sum(max(group, default=0) for group in groups)
    # Strictly greater than total_max/(max_ticks+1), unless total_max is zero.
    scale = total_max // (max_ticks + 1) + 1
    current = {0: (0, 0)}
    layers = [(Envelope(0, 0, 0),)]
    transitions = 0
    for group in groups:
        choices = tuple(divmod(a, scale) for a in group)
        following: dict[int, tuple[int, int]] = {}
        for bucket, (lo, hi) in current.items():
            for quotient, remainder in choices:
                transitions += 1
                target = bucket + quotient
                candidate_lo, candidate_hi = lo + remainder, hi + remainder
                if target in following:
                    old_lo, old_hi = following[target]
                    following[target] = (min(old_lo, candidate_lo),
                                         max(old_hi, candidate_hi))
                else:
                    following[target] = (candidate_lo, candidate_hi)
        current = following
        layers.append(tuple(Envelope(h, *current[h])
                            for h in range(max(current, default=-1) + 1)
                            if h in current))
    return Certificate(scale, max_ticks, tuple(layers), transitions)


def verify(groups, modulus: int, lower: int, upper: int,
           certificate: Certificate) -> Verification:
    """Independently check every local transition and derive exclusion.

    Envelopes may be wider than the generator's extrema.  Every possible
    predecessor/choice transition must be retained and enclosed.  Additional
    buckets are rejected to keep the finite representation canonical.  No
    claimed exclusion flag or generator DP result is accepted as evidence.
    """
    groups = _problem(groups, modulus, lower, upper)
    if type(certificate) is not Certificate:
        raise ValueError("certificate must have the exact Certificate type")
    scale = _integer(certificate.scale, "scale", 1)
    max_ticks = _integer(certificate.max_ticks, "max_ticks", 0)
    _integer(certificate.generation_transitions, "generation_transitions", 0)
    if type(certificate.layers) is not tuple:
        raise ValueError("layers must be a tuple")
    if len(certificate.layers) != len(groups) + 1:
        raise ValueError("one initial layer and one layer per group are required")
    if sum(max((a // scale for a in group), default=0)
           for group in groups) > max_ticks:
        raise ValueError("scale does not respect the declared bucket budget")

    checked_layers: list[dict[int, Envelope]] = []
    stored = 0
    for i, layer in enumerate(certificate.layers):
        if type(layer) is not tuple:
            raise ValueError("each layer must be a tuple")
        previous_bucket = -1
        rows = {}
        for row in layer:
            if type(row) is not Envelope:
                raise ValueError("each row must have the exact Envelope type")
            h = _integer(row.bucket, "bucket", 0)
            lo = _integer(row.lower, "residual lower", 0)
            hi = _integer(row.upper, "residual upper", 0)
            if h <= previous_bucket or h > max_ticks:
                raise ValueError("bucket keys must be increasing and within budget")
            if lo > hi or hi > i * (scale - 1):
                raise ValueError("invalid residual envelope")
            previous_bucket = h
            rows[h] = row
        checked_layers.append(rows)
        stored += len(rows)
    if certificate.layers[0] != (Envelope(0, 0, 0),):
        raise ValueError("initial layer must contain exactly sum zero")

    transitions = 0
    for i, group in enumerate(groups):
        previous, following = checked_layers[i], checked_layers[i + 1]
        expected_keys = set()
        choices = tuple(divmod(a, scale) for a in group)
        for row in previous.values():
            for quotient, remainder in choices:
                transitions += 1
                target = row.bucket + quotient
                expected_keys.add(target)
                if target not in following:
                    raise ValueError("a reachable transition was dropped")
                next_row = following[target]
                if next_row.lower > row.lower + remainder:
                    raise ValueError("successor lower bound omits a predecessor")
                if next_row.upper < row.upper + remainder:
                    raise ValueError("successor upper bound omits a predecessor")
        if set(following) != expected_keys:
            raise ValueError("successor layer contains an extraneous bucket")
    # This field is reporting metadata only, but validate it to avoid false
    # cost reports in deterministic experiment records.
    if certificate.generation_transitions != transitions:
        raise ValueError("reported transition count disagrees with certificate")

    possible = tuple(row.bucket for row in certificate.layers[-1]
                     if _intersects_modular_interval(
                         scale * row.bucket + row.lower,
                         scale * row.bucket + row.upper,
                         modulus, lower, upper))
    return Verification(not possible, transitions, len(certificate.layers[-1]),
                        possible, stored)
