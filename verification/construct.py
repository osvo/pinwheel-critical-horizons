#!/usr/bin/env python3
"""Construct the distinct periods and the exact first impossible length.

Use "python -B construct.py 64 --width 29" for the paper's example.
For the six-agent variant use "python -B construct.py 64 --six --width 25".
All mathematical computations use integers. No interval of the target
length is ever materialized. See Sections 2 through 5 of the paper.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
import json


@dataclass(frozen=True)
class Digit:
    scale: int
    width: int
    previous_range: int


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def main_width(k, *, six=False):
    """Use the displayed k-only bound for the chosen seed."""
    if not six:
        if k < 12:
            raise ValueError("the automatic choice needs at least 12 labels")
        return (k - (k.bit_length() - 1) - 1) // 2
    if k < 18:
        raise ValueError("the automatic choice requires at least 18 labels")
    return (k - (k.bit_length() - 1) - 4) // 2 - 2


def increments(a, *, six=False):
    w = 3 if six else 4
    if a < w:
        raise ValueError(f"width must be at least {w}")
    while w < a:
        d = min(a - w, w - 1)
        yield d
        w += d


def power_step(digits, j):
    """Return e with separation number 2**j, using Lemma 5.1."""
    if j < 1:
        raise ValueError("positive exponent required")
    for block in reversed(digits):
        if j <= block.width:
            return block.scale << (block.width - j)
        j -= block.width
    raise ValueError("requested power is not carried")


def three_step(digit):
    """The last high digit supplies three phases by Lemma 5.2."""
    if digit.width == 2:
        return digit.scale + digit.previous_range
    if digit.width > 2:
        return digit.scale * (((1 << digit.width) + 2) // 3)
    raise ValueError("the last digit is too short for this rule")


def construct(k, a=None, *, six=False):
    if a is None:
        a = main_width(k, six=six)
    ds = list(increments(a, six=six))
    cost = 8 if six else 4
    h = k - a - cost - len(ds)
    if h < 0:
        raise ValueError(f"width {a} needs at least {k-h} labels")
    if six:
        periods = [3, 5, 6, 7, 8, 12, 53, 52, 703, 702, 351]
        digits = [Digit(25, 1, 6), Digit(175, 2, 31)]
        L, R = 4375, 556
        width = 3
    else:
        periods = [3, 4, 6, 8, 13, 16, 18, 56]
        digits = [Digit(1, 4, 0)]
        L, R = 825, 15
        width = 4
    for d in ds:
        D = 1 << d
        check(1 <= d < width, "invalid width step")
        critical = three_step(digits[-1])
        check(1 <= critical <= L - R, "critical spacing")
        periods.append(L * D + critical)
        for j in range(1, d + 1):
            b = 1 << j
            cap_index = d + 2 - j
            check(1 << cap_index == 4 * (D // b), "noncritical cap")
            e = power_step(digits, cap_index)
            check(1 <= e <= L - R, "noncritical spacing")
            periods.append(L * b + e)
        digits.append(Digit(L, d, R))
        L, R = L * (3 * D + 1), R + (D - 1) * L
        check(2 * R < L and max(periods) <= L, "range after block")
        width += d
    check(width == a and len(periods) == a + cost + len(ds), "label count")
    pre = L
    multiplier = ((7 if six else 1) << a) + 1
    for _ in range(h):
        periods.append(L + 1)
        L *= multiplier
    check(len(set(periods)) == len(periods) == k, "distinct periods")
    check(L == pre * pow(multiplier, h), "amplification identity")
    estimate = 4375 << (a - 3) if six else (825 << (a - 4)) * 3**len(ds)
    check(pre >= estimate, "length estimate")
    return dict(k=k, width=a, increments=ds, periods=periods,
                pre_length=pre, multiplier=multiplier, amplifications=h,
                final_range=R, lifetime=L + R - 1, first_impossible=L + R,
                floor_log2_first_impossible=(L + R).bit_length() - 1)


def printable(value):
    # For very large examples preserve integers exactly without changing
    # the interpreter's decimal conversion limit. Strings starting with
    # 0x denote hexadecimal integers.
    if isinstance(value, int) and value.bit_length() > 1900:
        return hex(value)
    if isinstance(value, list):
        return [printable(item) for item in value]
    return value


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, help="number of labels")
    parser.add_argument("--width", type=int, help="manual choice of a")
    parser.add_argument("--six", action="store_true", help="start from the six-agent variant")
    args = parser.parse_args()
    try:
        result = construct(args.k, args.width, six=args.six)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps({key: printable(v) for key, v in result.items()}, indent=2))
