#!/usr/bin/env python3
"""Offline checks for the finite certificate and the construction."""

from bisect import bisect_left
from dataclasses import dataclass
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import construct
import make_seed
import seed
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent if HERE.name == "verification" else HERE
SOURCES = ROOT / "lean" / "Growth" / "Seed"


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def certificate():
    data = seed.proof()
    generated = json.dumps(data, separators=(",", ":"))
    saved = (HERE / "seed.json").read_text(encoding="utf-8")
    check(generated == saved, "finite certificate mismatch")
    check(len(data["progress"]) == 13195, "reachable set")
    check(data["words"][0][6] == "102301402503102401302501402301.", "corner")
    with TemporaryDirectory() as name:
        temp = Path(name)
        make_seed.certificate(json.loads(saved), temp)
        sources = sorted(temp.glob("*.lean"))
        check(len(sources) == 27, "number of generated files")
        for f in sources:
            expected = (SOURCES / f.name).read_text(encoding="utf-8-sig")
            check(f.read_text(encoding="utf-8") == expected, f.name)
    print("Certificate reproduced. All 27 generated Lean files agree.")
    return data["words"]


def separated(phases, step):
    # Taking the least available integer minimizes every order statistic
    # among separated subsets, by induction on the index.
    values = []
    pos = 0
    while pos < len(phases):
        values.append(phases[pos])
        pos = bisect_left(phases, phases[pos] + step, pos + 1)
    return values


@dataclass
class System:
    periods: list
    length: int
    phases: list
    realize: object


def first_system(words):
    def realize(path):
        for p, q in zip(path, path[1:]):
            for ch in words[p][q]:
                yield None if ch == "." else int(ch)
    return System([3, 5, 6, 7, 8, 12], 25, list(range(7)), realize)


def adjoin(old, D, m, new_periods):
    """Realize consecutive cut phases, retaining a trailing hole per edge.

    For small examples recover the compressed spacings from the supplied
    periods and use explicit alphabets and greedy separated subsets.
    """
    L = old.length
    group = []
    for offset, physical in enumerate(new_periods):
        b, step = divmod(physical - 1, L)
        step += 1
        check(1 <= step <= L - old.phases[-1], "step out of range")
        digits = separated(old.phases, step)
        if offset == 0:
            check(b == D and len(digits) == m, "critical capacity")
        else:
            check(D % b == 0 and 2 <= b <= D, "spacing")
            c = D // b
            check((m+1)*c <= len(digits) < (2*m-1)*c, "noncritical capacity")
        group.append((b, digits))
    check(sorted(b for b, _ in group[1:]) ==
          [2**i for i in range(1, D.bit_length())], "dyadic list")

    def realize(path):
        lows = [path[0] % L]
        painting = []
        for x, y in zip(path, path[1:]):
            count = [0]*len(group)
            for t in range(x // L + 1, m*D + y // L + 1):
                if t % D == 0:
                    j = 0
                else:
                    b = 2 * (t & -t)
                    j = next(i for i in range(1, len(group)) if group[i][0] == b)
                lows.append(group[j][1][count[j]])
                count[j] += 1
                painting.append(len(old.periods) + j)
            lows.append(y % L)
            painting.append(None)
        idx = 0
        for label in old.realize(lows):
            if label is None:
                yield painting[idx]
                idx += 1
            else:
                yield label
        check(idx == len(painting), "painting length")

    phases = [L*i + v for i in range(D) for v in old.phases]
    return System(old.periods + new_periods, L*(m*D+1), phases, realize)


def inspect_word(system, path):
    last = {}
    holes = []
    n = 0
    for n, label in enumerate(system.realize(path), 1):
        if label is None:
            holes.append(n)
        else:
            check(0 <= label < len(system.periods), "label")
            if label in last:
                check(n - last[label] >= system.periods[label], ("bad gap", n, label))
            last[label] = n
    expected = [j*system.length + path[j] - path[0] for j in range(1, len(path))]
    check(holes == expected and n == expected[-1], "hole set")
    return n - len(holes)


def direct(words):
    periods = construct.construct(12, 3, six=True)["periods"]
    s6 = first_system(words)
    s8 = adjoin(s6, 2, 3, periods[6:8])
    s11 = adjoin(s8, 4, 6, periods[8:11])
    s12 = adjoin(s11, 1, 56, periods[11:])
    for system, expected in [(s6, 30), (s8, 205), (s11, 4930), (s12, 249930)]:
        n = inspect_word(system, [0, system.phases[-1]])
        check(n == expected, "example length")
        print("Directly checked", len(system.periods), "labels,", n, "occupied slots.")
    path = s11.phases[:]
    # Alternate low and high cuts, testing both positive and negative jumps.
    path[1::2] = path[1::2][::-1]
    n = inspect_word(s11, path)
    print("Directly checked a chain through all 56 phases,", n, "visits.")


def capacity_tests():
    # Check shortened as well as full steps. No long word is made here.
    upto = 16
    for a in range(3, upto+1):
        k = a + 8 + len(list(construct.increments(a, six=True)))
        periods = construct.construct(k, a, six=True)["periods"]
        s = first_system([])
        s = adjoin(s, 2, 3, periods[6:8])
        s = adjoin(s, 4, 6, periods[8:11])
        i = 11
        for d in construct.increments(a, six=True):
            s = adjoin(s, 1 << d, 3, periods[i:i+d+1])
            i += d + 1
        check(i == k and len(s.phases) == 7 << a, "alphabet size")
        check(s.length+s.phases[-1] == construct.construct(k, a, six=True)["first_impossible"],
              "length from explicit alphabet")
    print("Explicit alphabet and separation checks for widths 3 through", upto)


def examples():
    for k in range(18, 257):
        info = construct.construct(k, six=True)
        ell = k.bit_length() - 1
        a = info["width"]
        check(a <= 2**ell+1 and k >= a+7+ell, "parameter domain")
        lower = (4375 << (a-3))*pow((7 << a)+1, k-a-7-ell)
        exponent = (k-ell-4)**2 // 4 + 7
        check(info["first_impossible"] >= lower >= 1 << exponent, "quadratic bound")
    ex = construct.construct(64, 25, six=True)
    check(ex["increments"] == [2, 4, 8, 8], "64-agent increments")
    exact = 1648049186875 * 234881025**27 + 547203773056
    check(ex["first_impossible"] == exact and 2**791 < exact < 2**792, "64 agents")
    print("Distinct constructions for k = 18 through 256 and the exact 64-agent example.")


def second_certificate():
    with TemporaryDirectory() as name:
        temp = Path(name)
        subprocess.run([sys.executable, "-B", str(ROOT / "strong" / "verify.py"),
                        "--emit", name], check=True)
        src = SOURCES.parent / "Strong"
        files = sorted(temp.glob("*.lean"))
        check(len(files) == 25, ("source count", len(files)))
        for f in files:
            chk = (src / f.name).read_text(encoding="utf-8-sig")
            check(f.read_text(encoding="utf-8") == chk, f.name)
    print("Eight-agent certificate reproduced. All 25 generated Lean files agree.")


def second_system():
    left = {}
    right = {}
    for row in (ROOT / "strong" / "lower.txt").read_text(encoding="ascii").splitlines():
        fields = row.split()
        if fields[0] == "middle":
            body = fields[1]
        else:
            side, _, p, word = fields
            (left if side == "left" else right)[int(p)] = word

    def realize(path):
        for p, q in zip(path, path[1:]):
            for c in left[p] + body + right[q]:
                yield ord(c) - ord("A")
            yield None
    return System([3, 4, 6, 8, 13, 16, 18, 56], 825, list(range(16)), realize)


def second_examples():
    start = second_system()
    for a in range(4, 17):
        k = a + 4 + len(list(construct.increments(a)))
        spec = construct.construct(k, a)
        system = start
        i = 8
        for d in spec["increments"]:
            system = adjoin(system, 1 << d, 3, spec["periods"][i:i+d+1])
            i += d+1
        check(len(system.phases) == 1 << a and i == k, "number of phases")
        check(system.length + system.phases[-1] == spec["first_impossible"], "scale")
        if a <= 7:
            n = inspect_word(system, [0, system.phases[-1]])
            check(n == spec["lifetime"], "constructed block")
    system = start
    for k in range(8, 11):
        spec = construct.construct(k, 4)
        if k > 8:
            system = adjoin(system, 1, 16, spec["periods"][-1:])
        n = inspect_word(system, [0, 15])
        check(n == 825*17**(k-8)+14 == spec["lifetime"], "amplification")
        print("Directly checked", k, "labels,", n, "occupied slots.")
    for k in range(12, 257):
        spec = construct.construct(k)
        a = spec["width"]
        ell = k.bit_length()-1
        s = ell-1
        check(4 <= a <= 3*(1 << s)+1 and k >= a+4+s, "domain")
        lower = (825 << (a-4))*3**s*((1 << a)+1)**(k-a-4-s)
        exponent = (k-ell-2)**2 // 4 + (3*ell+8)//2
        check(spec["first_impossible"]-spec["final_range"] >= lower >= 1 << exponent,
              "simplified exponent")
    spec = construct.construct(64, 29)
    exact = 2396977130625 * 536870913**27 + 750070473915
    check(spec["increments"] == [3,6,12,4], "64-agent blocks")
    check(spec["first_impossible"] == exact and 2**824 < exact < 2**825,
          "strong 64-agent example")
    print("Eight-agent construction through k=256, explicit widths 4 to 16, k=64 example.")


if __name__ == "__main__":
    direct(certificate())
    capacity_tests()
    examples()
    second_certificate()
    second_examples()
    print("All checks passed.")
