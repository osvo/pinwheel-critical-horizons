"""Check the order certificates, periodic words and numerical summaries.

Python 3.10+, standard library. Run finite.cpp separately to recompute
the last column of each fail-*.txt and next-*.txt file.
"""
from collections import deque
from pathlib import Path
import argparse

DATA = Path(__file__).resolve().parent / "data"
# k, minimal failures, maximal successes, full maximal successes, f(k), s(k).
COUNTS = [
    None,
    (1, 1, 1, 1, 2, 1),
    (2, 1, 2, 1, 4, 2),
    (3, 2, 4, 2, 8, 4),
    (4, 4, 8, 4, 16, 8),
    (5, 14, 22, 14, 35, 21),
    (6, 72, 84, 62, 103, 48),
    (7, 486, 485, 401, 307, 144),
    (8, 4575, 4074, 3589, 1606, 318),
    (9, 63256, 52915, 48841, 14040, 1600),
]
# A full maximal success for which the displayed s(k) is necessary.
HARD = {
    5: (3, 5, 5, 5, 7),
    6: (3, 4, 5, 9, 9, 12),
    7: (5, 5, 5, 7, 9, 9, 11),
    8: (5, 6, 6, 6, 10, 11, 11, 13),
}
# Claimed immediate levels. Each line specifies h and all sorted achievers.
LEVELS = {
    5: [(35, [(3, 4, 5, 6, 7)])],
    6: [(103, [(3, 4, 5, 6, 7, 35)]), (85, [(3, 4, 5, 6, 8, 29)])],
    7: [(307, [(3, 4, 5, 6, 7, 35, 103)]),
        (253, [(3, 4, 5, 6, 8, 29, 85)])],
    8: [(1606, [(3, 5, 6, 7, 8, 12, 26, 201)]),
        (1006, [(3, 5, 6, 7, 8, 12, 26, 202), (3, 5, 6, 7, 8, 12, 27, 126)])],
    9: [(14040, [(3, 4, 6, 8, 13, 16, 18, 56, 826)]),
        (12806, [(3, 5, 6, 7, 8, 12, 26, 201, 1601)])],
}


def require(test, *context):
    if not test:
        raise ValueError(context)


def read(k, kind):
    table = {}
    path = DATA / f"{kind}-{k}.txt"
    for line in path.read_text(encoding="ascii").splitlines():
        row = line.split()
        require(len(row) == k + 1, path, line)
        p = tuple(map(int, row[:-1]))
        require(p not in table and min(p) >= int(kind != "live"), line)
        table[p] = row[-1] if kind == "live" else int(row[-1])
    require(table, path)
    return table


def increasing(p):
    """All sorted one-coordinate increases, with duplicates removed."""
    for i, x in enumerate(p):
        if i + 1 == len(p) or p[i + 1] > x:
            yield p[:i] + (x + 1,) + p[i + 1:]


def levels(k, failures):
    # After removing a level, every remaining failure dominates some
    # untouched row or an immediate increase of a removed row.
    initial = dict(failures)
    adjacent = read(k, "next")
    used = set()
    for h, winners in LEVELS[k]:
        require(h == max(initial.values()), k, h)
        require(sorted(p for p, v in initial.items() if v == h) == winners, k, h)
        for p in winners:
            del initial[p]
            for q in increasing(p):
                v = adjacent[q]
                require(0 < v < h and initial.get(q, v) == v, q)
                initial[q] = v
                used.add(q)
    require(set(adjacent) == used, k, "unused row")


def check_word(p, word, top):
    """Return distances include the gap across the join of two copies."""
    last = [None] * len(p)
    mins = [top] * len(p)
    for t, ch in enumerate(word + word):
        i = ord(ch) - ord("A")
        require(0 <= i < len(p) and p[i] != top, p, word)
        if last[i] is not None:
            gap = t - last[i]
            require(gap >= p[i], p, word, t)
            mins[i] = min(mins[i], gap)
        last[i] = t
    require(tuple(mins) == p, p, word, mins)


def masks(rows, k, top, lower):
    # Each bit denotes one boundary row. At coordinate j and value x,
    # retain entries at most x for failures, at least x for successes.
    result = []
    for j in range(k):
        grouped = {}
        for i, p in enumerate(rows):
            grouped[p[j]] = grouped.get(p[j], 0) | (1 << i)
        bits = 0
        m = [0] * (top + 1)
        for x in (range(1, top + 1) if lower else range(top, 0, -1)):
            bits |= grouped.get(x, 0)
            m[x] = bits
        result.append(m)
    return result


def matches(mask, p, bits):
    for j, x in enumerate(p):
        bits &= mask[j][x]
        if not bits:
            break
    return bits


def partition(k, bad_rows, good_rows, top):
    bad = masks(bad_rows, k, top, True)
    good = masks(good_rows, k, top, False)
    all_b = (1 << len(bad_rows)) - 1
    all_g = (1 << len(good_rows)) - 1
    for i, p in enumerate(bad_rows):
        require(matches(bad, p, all_b) == 1 << i, "comparable failures", p)
        require(not matches(good, p, all_g), "overlap", p)
    for i, p in enumerate(good_rows):
        require(matches(good, p, all_g) == 1 << i, "comparable successes", p)

    stops = [sorted({p[j] + 1 for p in good_rows if p[j] < top}) for j in range(k)]
    nodes = 0

    def sweep(j, lo, b, g):
        # Remaining entries are >= lo. Mask b (respectively g) records
        # the failures (successes) compatible with the prefix.
        nonlocal nodes
        nodes += 1
        if b & bad[-1][lo] or g & good[j][top]:
            return
        if j == k - 1:
            # Find the first value covered by some remaining failure.
            # The sentinel top+1 means that no such value exists.
            left, right = lo + 1, top + 1
            while left < right:
                m = (left + right) // 2
                if b & bad[-1][m]:
                    right = m
                else:
                    left = m + 1
            require(g & good[-1][left - 1], "gap", j, lo, left)
            return
        require(g, "uncovered flat tail", j, lo)
        sweep(j + 1, lo, b & bad[j][lo], g & good[j][lo])
        # Between successive losses of a compatible success, larger x
        # can only add failures and restrict the set of possible suffixes.
        for x in stops[j]:
            if x <= lo:
                continue
            if b & bad[-1][x]:
                break
            if (g & good[j][x - 1]) != (g & good[j][x]):
                sweep(j + 1, x, b & bad[j][x], g & good[j][x])

    sweep(0, 1, all_b, all_g)
    return nodes


def shortest_period(p):
    """Directed girth of the reachable cooldown graph. No symmetry reduction."""
    states = [(0,) * len(p)]
    ids = {states[0]: 0}
    out = []
    for s in states:  # Newly appended states are visited too.
        z = tuple(max(0, x - 1) for x in s)
        row = []
        for i, rest in enumerate(s):
            if rest:
                continue
            q = z[:i] + (p[i] - 1,) + z[i + 1:]
            if q not in ids:
                ids[q] = len(states)
                states.append(q)
            row.append(ids[q])
        out.append(row)
    n = len(out)
    del states, ids
    # A vertex with no remaining incoming or outgoing edge lies on no cycle.
    rev = [[] for _ in out]
    for i, row in enumerate(out):
        for j in row:
            rev[j].append(i)
    active = set(range(n))
    for graph, transpose in [(out, rev), (rev, out)]:
        deg = [sum(j in active for j in row) for row in graph]
        queue = [i for i in active if not deg[i]]
        for i in queue:
            active.remove(i)
            for j in transpose[i]:
                if j in active:
                    deg[j] -= 1
                    if not deg[j]:
                        queue.append(j)
    edges = {i: [j for j in out[i] if j in active] for i in active}
    best = n + 1
    for root in active:
        distance = {root: 0}
        queue = deque([root])
        while queue:
            i = queue.popleft()
            d = distance[i] + 1
            if d >= best:
                break
            for j in edges[i]:
                if j == root:
                    best = d
                    break
                if j not in distance:
                    distance[j] = d
                    queue.append(j)
    require(best <= n, p)
    return best, n, len(active)


def verify(k):
    bad = read(k, "fail")
    live = read(k, "live")
    # The single extra value represents all larger finite periods or infinity.
    top = 1 + max(max(p) for p in (*bad, *live))
    good = {tuple(x or top for x in p): w for p, w in live.items()}
    for table in (bad, good):
        require(list(table) == sorted(table), k, "order")
        require(all(tuple(sorted(p)) == p for p in table), k, "unsorted vector")
    for p, w in good.items():
        check_word(p, w, top)
    nodes = partition(k, bad, good, top)
    h = max(bad.values())
    s = max(map(len, good.values()))
    full = sum(top not in p for p in good)
    require((k, len(bad), len(good), full, h, s) == COUNTS[k], k)
    if k in LEVELS:
        levels(k, bad)
    if k in HARD:
        p = HARD[k]
        require(p in good and 0 not in p, p)
        d, n, core = shortest_period(p)
        require(s == d, p, d)
        detail = f", girth {d} on {core} retained vertices of {n}"
    else:
        require(s == max(max(p) for p in good if top not in p), k)
        detail = ""
    print(f"k={k}  failures {len(bad)}, successes {len(good)}, full {full}, "
          f"sweep nodes {nodes}, h {h}, period {s}{detail}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=len(COUNTS)-1,
                        choices=range(1, len(COUNTS)))
    opts = parser.parse_args()
    for size in range(1, opts.through + 1):
        verify(size)
    print("Order, cyclic words and level deductions passed. "
          "Use finite.cpp for the negative lifetimes.")

