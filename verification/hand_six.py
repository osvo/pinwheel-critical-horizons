#!/usr/bin/env python3
"""Audit the hand tables for six agents. No input files or third-party packages."""
from collections import Counter
from itertools import combinations_with_replacement, permutations
import sys

if "--worksheet" in sys.argv:
    print("First positions are counted away from the separator.")
    print("A mate y certifies that reverse(y) F face is legal.")
    print("A source x + c means append c to x, then drop its first letter.")
    print("Compare words up to global permutations within each period class.")
    print("Row 5 is treated separately in the text.")

if not __debug__:
    sys.exit("Run without -O so that the checks are enabled.")

# Table 1, periods only. The exceptional fifth row is treated in the proof.
BAD = """3 4 4 5 14 27
3 4 4 6 10 19
3 4 4 10 10 14
3 4 5 5 11 21
3 4 5 6 7 35
3 4 5 6 8 29
3 4 5 6 9 23
3 4 5 6 10 15
3 4 5 6 14 14
3 4 5 7 7 24
3 4 5 7 8 19
3 4 5 7 10 13
3 4 5 7 12 12
3 4 5 8 8 14
3 4 5 8 9 13
3 4 5 8 10 12
3 4 5 10 11 11
3 4 6 6 7 20
3 4 6 6 9 14
3 4 6 7 7 16
3 4 6 7 8 14
3 4 6 7 9 10
3 4 7 7 7 11
3 4 7 7 8 10
3 5 5 5 8 15
3 5 5 6 7 27
3 5 5 6 8 14
3 5 5 7 7 17
3 5 5 7 8 11
3 5 6 6 7 19
3 5 6 6 8 13
3 5 6 7 7 13
3 5 6 7 8 10
3 5 7 7 8 8
3 6 6 6 7 13
3 6 6 7 7 10
3 6 7 7 7 8
4 4 5 5 7 18
4 4 5 5 8 13
4 4 5 6 7 13
4 4 5 7 8 9
4 4 6 7 7 10
4 4 7 7 7 9
4 5 5 5 6 17
4 5 5 5 7 11
4 5 5 6 6 13
4 5 5 6 7 9
4 5 6 6 6 9
4 5 6 7 7 7
5 5 5 6 6 8
5 5 6 6 6 7"""
# Table 2. An unused last agent is printed here as period 0.
GOOD = """3 4 4 5 13 0 EABCDABCADBAC
3 4 4 5 26 26 FABCDABCADBACEABCDABCADBAC
3 4 4 9 9 0 EABCADBAC
3 4 4 9 18 18 FABCADBACEABCADBAC
3 4 4 13 13 13 AFBACDABCAEBACFABCADBACEABC
3 4 5 5 10 0 EDABCADBAC
3 4 5 5 20 20 FDABCADBACEDABCADBAC
3 4 5 6 7 34 FBACDAEBACDABECABDACEABDACBAEDABCA
3 4 5 6 8 28 FBACDAEBCADBACEABDACBAEDABCA
3 4 5 6 9 22 DABECABDACBAEDABCAFBAC
3 4 5 6 13 14 AEDABCAFBACDABECABDACFABDACB
3 4 5 7 7 23 FABDCAEBACDABECABDACBAE
3 4 5 7 9 18 FEABCADBACEABDACBA
3 4 5 7 11 12 FACDABEACBADFABCAEBADCAB
3 4 5 9 9 12 FADCABEACBADFABCAEBACDABFAECABDACBAEFABCADBACEAB
3 4 5 9 11 11 BEACBAFDABCAEBACDABFACBAEDABCAFBACDA
3 4 5 10 10 11 FACBADEABCAFBACDABECAB
3 4 6 6 8 19 FBCADEABCADBAECABDA
3 4 6 6 13 13 AFBACDABEACBADFABCADBAECABD
3 4 6 7 7 15 FEABCADBAECABDA
3 4 6 8 8 13 FDABCAEBADCABFEABCADBAECAB
3 4 9 9 9 9 FABCADBAE
3 5 5 5 7 0 EBACDABECADBACEDABCAD
3 5 5 5 14 14 FCADBACEDABCADFBACDABECADBACFDABCADEBACDAB
3 5 5 6 7 26 BAECABDACEBADCABEACDABFACD
3 5 5 6 13 13 DABECADBACFABDACEBADCABFAC
3 5 5 7 7 16 DBAECABDACEABFAC
3 5 5 10 10 10 FCABDACEBA
3 5 6 6 7 18 AEBACDABEACDABFACD
3 5 6 7 7 12 ACEABDACFAEBACDABEACFADB
3 5 7 7 7 10 FCBADEABCAFDBAECABDAFEBACDABEA
3 6 6 6 6 0 EABCAD
3 6 6 6 12 12 FABCADEABCAD
3 6 6 9 9 9 FACDABEACFABDACEAB
3 7 7 7 7 7 AFBACDAEFABCADE
4 4 5 5 7 17 FABCDEABCDABECABD
4 4 5 7 7 12 FABCEABDCABEFABCDABECABD
4 4 6 6 6 0 EBCADBEACBDA
4 4 6 6 12 12 FACBDAEBCADB
4 4 6 7 7 9 FACBDAEBCAFDBACEBADFBCAEBDACBFEABCDABE
4 4 8 8 8 8 FABCDABE
4 5 5 5 6 16 FBACDEABCDAEBCAD
4 5 5 6 6 12 FEABCDAEBCAD
4 5 5 8 8 8 FACDBAECFABDCAEB
4 6 6 6 8 8 FBACEDABFCADEBACFDABECAD
5 5 5 5 10 10 FABCDEABCD
5 5 5 7 7 7 BFCDABECFABDCEA"""
# Table 3. An entry i* means the last period has no upper limit.
CUTS = """344 5 1* 2/1 1
344 6-9 3* 4/2 2
344 10-13 5/3 3
344 14+ 3
345 5 6* 7/4 4
345 6 32* 8/5 9/6 10/7 11/8 9
345 7 12/10 13/11 14/12 13
345 8 21/14 15/15 16/16 13
345 9 15/15 16/16 13
345 10 17/16 17
345 11+ 17
346 6 32* 18/18 19/19 9
346 7 20/20 21/21 22/22 22
346 8 21/14 22/22 22
346 9 22/22 22
347 7 31/23 22/24 22
347-9 8-9 22/24 22
34c 10+ 22
355 5 23* 24/25 25
355 6 32* 25/26 26/27 9
355 7 27/28 28/29 29
355 8-10 28/29 29
355 11+ 29
356 6 32* 29/30 33/31 31
356 7 30/32 34/33 22
356 8-9 34/33 22
356 10+ 22
357 7 31/23 34
366 6 32* 33/35 31
366 7-9 34/36 22
366 10+ 22
367,377 7 35/37 34
3bc 8+ 34
445 5 38* 36/38 39/39 39
445,446 6 38* 39/40 39
445 7 37/40 41/41 41
446 7 40/42 41/41 41
447 7 41/43 41
445-8 8 41/41 41
44c 9+ 41
455 5 42/44 46/45 45
455 6 43/46 44/47 47
455 7-8 44/47 47
455 9+ 47
456,466 6 45/48 47
4bc 7+ 49
555 6-7 47/50 50
555 8+ 50
5bc 6+ 51"""

bad = [tuple(map(int, line.split())) for line in BAD.splitlines()]
good = []
for line in GOOD.splitlines():
    *columns, word = line.split()
    team = tuple(int(x) or float("inf") for x in columns)
    assert len(team) == 6 and word and set(word) <= set("ABCDEF")
    for letter, period in zip("ABCDEF", team):
        ids = [i for i, ch in enumerate(word) if ch == letter]
        if ids:
            for x, y in zip(ids, ids[1:] + [len(word) + ids[0]]):
                assert y - x >= period
    good.append(team)
assert len(good) == 47 and len(bad) == 51
assert all(len(a) == 6 and all(x <= y for x, y in zip(a, a[1:]))
           for a in bad + good)


def below(x, y):
    return len(x) == len(y) and all(u <= v for u, v in zip(x, y))


def matches(code, a, b, c):
    if code == "34c":
        return a == 3 and b == 4 and c >= 6
    if code == "3bc":
        return a == 3 and b >= 5 and c >= 7
    if code == "44c":
        return a == b == 4 and c >= 5
    if code == "4bc":
        return a == 4 and b >= 5 and c >= 6
    if code == "5bc":
        return a == 5 and c >= 6
    if "-" in code:
        lo, hi = code.split("-")
        return (a, b) == tuple(map(int, lo[:2])) and int(lo[2]) <= c <= int(hi)
    return (a, b, c) in [tuple(map(int, s)) for s in code.split(",")]


def fourth(code, d):
    if code.endswith("+"):
        return d >= int(code[:-1])
    if "-" in code:
        lo, hi = map(int, code.split("-"))
        return lo <= d <= hi
    return d == int(code)


def check_cuts():
    rows = [line.split() for line in CUTS.splitlines()]
    seen = set()
    # All first-four bounds and breakpoints are below 36. Increasing
    # coordinates beyond 36 cannot change a comparison with a finite entry.
    for a, b, c, d in combinations_with_replacement(range(3, 37), 4):
        if a >= 6 or b < 4 or d < 5 or a == c == 4 or a == d == 5:
            continue
        hits = [i for i, (x, y, *_) in enumerate(rows)
                if matches(x, a, b, c) and fourth(y, d)]
        assert len(hits) == 1, (a, b, c, d)
        seen.add(hits[0])
        _, _, *pairs, final = rows[hits[0]]
        e = max(6, d)
        for entry in pairs:
            if entry.endswith("*"):
                team = good[int(entry[:-1]) - 1]
                assert team[-1] == float("inf")
            else:
                i, j = map(int, entry.split("/"))
                team = good[i - 1]
                assert team[-1] < float("inf")
                assert below(bad[j - 1], (a, b, c, d, e, max(7, e, team[-1] + 1)))
            assert below((a, b, c, d, e, max(e, 7)), team)
            # The enlarged e stays at most team[4] throughout this interval.
            e = team[4] + 1
        assert below(bad[int(final) - 1], (a, b, c, d, e, max(e, 7)))
    assert len(seen) == len(rows) == 49


def legal(word, team):
    for i, ch in enumerate(word):
        if ch != "F" and ch in word[i + 1:i + team[ord(ch) - 65]]:
            return False
    return True


def grow(team, n, prefix=""):
    if n == len(prefix):
        yield prefix
        return
    for i, gap in enumerate(team):
        ch = chr(65 + i)
        if ch not in prefix[1 - gap:]:
            yield from grow(team, n, prefix + ch)


def relabellings(team):
    for z in permutations("ABCDE"):
        if all(p == team[ord(c) - 65] for c, p in zip(z, team)):
            yield str.maketrans("ABCDE", "".join(z))


def audit_faces(idx, row):
    team, q = row[:-1], row[-1]
    # Enumerate directly, independently of the four-letter dictionary.
    w = set(grow(team, q - 1))
    u = {x for x in w if any(legal(y[::-1] + "F" + x, team) for y in w)}
    v = set(u)
    todo = sorted(u)
    pred = {}
    while todo:
        x = todo.pop()
        for c in "ABCDE":
            z = x + c
            if legal(z, team) and z[1:] not in v:
                assert z[1:] in w
                v.add(z[1:])
                pred[z[1:]] = x
                todo.append(z[1:])
    t = {x for x in u if x[::-1] in v}
    assert not any(legal(y[::-1] + "F" + x, team) for x in t for y in t)
    if t:
        if idx == 9:
            assert all("C" in x[:2] for x in t)
        elif idx in (16, 22, 33, 41):
            assert all("D" in x[:3] for x in t)
        elif idx in (34, 37):
            assert all(x[0] == "B" for x in t)
        else:
            assert idx == 49
            assert all(x[0] in "BC" and "C" in x[:4] for x in t)
    if u:
        assert (t and (q <= 12 or idx == 9)) or (not t and q <= 15)
    if idx != 5:
        assert team != (3, 4, 5, 6, 7)
    if idx in (1, 2, 4, 25):
        assert not w
    if idx == 3:
        assert {min(x.translate(r) for r in relabellings(team)) for x in w} == {"ABCADBACEABCA"}
    if idx not in (1, 2, 3, 4, 5, 25):
        assert all("E" in x for x in w)
        assert all(piece in DICT for x in w for piece in x.split("E"))
    maps = list(relabellings(team))
    # A checkable witness for every positive mark. Representatives use
    # alphabetical order of first appearance within each period class.
    def canonical(x):
        return min(x.translate(r) for r in maps)

    if "--worksheet" in sys.argv:
        print(f"\nRow {idx}  {row}")
        print("face | meeting partner | source of V | T")
        for x in sorted({canonical(z) for z in w}):
            mate = next((y for y in sorted(w) if legal(y[::-1] + "F" + x, team)), "-")
            src = "-"
            if x in u:
                src = "U"
            elif x in v:
                src = f"{pred[x]} + {x[-1]}"
            target = "yes" if x in t else "-"
            print(f"{x} | {mate} | {src} | {target}")
    return [len({min(x.translate(r) for r in maps) for x in s}) for s in (w, u, v, t)]


WORDS = "ACBAD ACBDA ABCDAB ABDCAB BACDAB ABCADBAC".split()
DICT = {z[i:j] for w in WORDS for z in (w, w[::-1])
        for i in range(len(z) + 1) for j in range(i, len(z) + 1)}
assert DICT == {x for k in range(10) for x in grow((3, 4, 5, 6), k)}
assert [Counter(map(len, DICT))[k] for k in range(9)] == [1, 4, 12, 24, 30, 24, 12, 4, 2]
check_cuts()
EXPECTED = """0 0 0 0
0 0 0 0
1 0 0 0
0 0 0 0
-
8 0 0 0
4 0 0 0
32 6 6 0
72 35 35 6
0 0 0 0
4 0 0 0
56 6 10 0
92 10 16 0
0 0 0 0
16 8 8 0
34 18 18 6
56 7 8 0
4 0 0 0
4 0 0 0
0 0 0 0
6 3 3 0
82 45 46 12
1 0 0 0
15 7 7 0
0 0 0 0
0 0 0 0
1 0 0 0
0 0 0 0
14 5 5 0
4 0 0 0
4 0 0 0
0 0 0 0
32 12 13 4
45 14 14 2
0 0 0 0
3 0 0 0
7 5 5 3
0 0 0 0
0 0 0 0
4 0 0 0
36 7 11 2
1 0 0 0
1 0 0 0
0 0 0 0
4 1 1 0
0 0 0 0
18 7 8 0
2 1 1 0
48 16 19 3
3 0 0 0
4 2 2 0"""
for i, (row, line) in enumerate(zip(bad, EXPECTED.splitlines(), strict=True), 1):
    if i == 5:
        assert row == (3, 4, 5, 6, 7, 35) and line == "-"
        continue
    assert audit_faces(i, row) == list(map(int, line.split())), (i, row)
print("Verified 47 circular words, 49 cuts, and 50 face rows. Row 5 uses the text proof.")

