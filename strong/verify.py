"""Check the stronger seed with integer arithmetic and generate Lean data.

The two input files contain the complete certificate. No search or package
outside the Python standard library is needed for this check.
"""
from argparse import ArgumentParser
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
PERIODS = (3, 4, 6, 8, 13, 16, 18, 56)
SCALE, RANGE, SIZE = 825, 15, 10542
SPAN = 16
STEP = 96
BATCH = 5


def require(ok, *detail):
    if not ok:
        raise ValueError(detail)


def after(z, c):
    require(0 <= c <= 8, c)
    require(c == 8 or not z[c], "unavailable", z, c)
    return tuple(p - 1 if i == c else max(t - 1, 0)
                 for i, (p, t) in enumerate(zip(PERIODS, z)))


def packed(items, width):
    result = 0
    for x in reversed(items):
        require(0 <= x < 1 << width, x, width)
        result = (result << width) + x
    return result


def upper():
    records = []
    for line in (ROOT / "upper.txt").read_text(encoding="ascii").splitlines():
        data = tuple(map(int, line.split()))
        require(len(data) == 18, data)
        score, z, out = data[0], data[1:9], data[9:]
        require(0 <= score < SCALE + RANGE, score)
        require(all(0 <= x < p for x, p in zip(z, PERIODS)), z)
        records.append((score, z, out))
    require(len(records) == SIZE and records[0][:2] == (0, (0,) * 8), "initial")
    edges = 0
    encoded = []
    for i, (score, z, out) in enumerate(records):
        for c, j in enumerate(out):
            if c < 8 and z[c]:
                require(j == -1, i, c)
                continue
            require(0 <= j < SIZE, i, c, j)
            t, w, _ = records[j]
            require(all(a <= b for a, b in zip(w, after(z, c))), i, c, j)
            if c == 8:
                require(0 <= t <= RANGE and score <= t + SCALE - 1, i, t)
            else:
                require(score < t, i, c, j)
            edges += 1
        links = packed(tuple(max(0, j) for j in out), 14)
        encoded.append(packed(z, 6) + (score << 48) + (links << 58))
    print(f"Upper: {len(records)} rows and {edges} checked transitions.")
    return encoded


def representative(code, phase):
    z = []
    for p in PERIODS[:-1]:
        code, t = divmod(code, p)
        z.append(t)
    require(not code and 0 <= phase <= 15)
    return tuple(z + [15 - phase])


def walk(z, word):
    moves = []
    for ch in word:
        c = ord(ch) - 65 if ch != "." else 8
        z = after(z, c)
        moves.append(c + 16 * packed(z, 6))
    return z, moves


def lower():
    first, last, incoming = {}, {}, {}
    body = None
    for row in (ROOT / "lower.txt").read_text(encoding="ascii").splitlines():
        cells = row.split()
        if cells[0] == "middle":
            require(body is None and len(cells) == 2)
            body = cells[1]
            continue
        side, code, p, word = cells
        p = int(p)
        require(side in ("left", "right") and 0 <= p <= RANGE)
        table = first if side == "left" else last
        require(p not in table)
        table[p] = word
        z = representative(int(code), p)
        require(incoming.setdefault(p, z) == z)
    require(body and len(first) == len(last) == 16)
    require(len(body) == 730 and body.endswith("H") and body.count("H") == 13)
    A, C = [], []
    for p in range(16):
        require(len(first[p]) == 55 - p and first[p].endswith("H"))
        require(len(last[p]) == 39 + p)
        if p == 0:
            portal, _ = walk(incoming[p], first[p])
        z, steps = walk(incoming[p], first[p])
        require(z == portal)
        A.append(steps)
    z = portal
    B = []
    for part in body[:-1].split("H"):
        y, steps = walk(z, part + "H")
        B.append((z, y, steps))
        z = y
    for p in range(16):
        y, steps = walk(z, last[p])
        require(after(y, 8) == incoming[p])
        C.append((y, steps))
    lengths = []
    for p in range(16):
        for q in range(16):
            term = first[p] + body + last[q]
            require(len(term) == 824 + q - p and set(term) <= set("ABCDEFGH"))
            goal, _ = walk(incoming[p], term + ".")
            require(goal == incoming[q])
            lengths.append(len(term))
    print(f"Lower: {len(lengths)} ordered pairs, {sum(lengths)} occupied slots, "
          f"{len(A)+len(B)+len(C)} shared pieces.")
    return incoming, portal, A, B, C


def tree(values, lo=0, hi=None, pad=2):
    if hi is None:
        hi = len(values)
    if hi - lo == 1:
        return str(values[lo])
    mid = (lo + hi) // 2
    left = tree(values, lo, mid, pad + 2)
    right = tree(values, mid, hi, pad + 2)
    return f"if n < {mid} then\n{' '*(pad+2)}{left}\n{' '*pad}else\n{' '*(pad+2)}{right}"


def write(folder, name, imports, lines):
    text = [f"import Growth.Strong.{x}" for x in imports] + [
        "", "namespace Growth.Strong", "", "open Growth.Seed (check checked)", ""]
    text += lines + ["", "end Growth.Strong"]
    (folder / (name + ".lean")).write_text("\n".join(text) + "\n",
                                           encoding="utf-8", newline="\n")


def make_upper(folder, encoded):
    blocks = [packed(encoded[j:j+SPAN], 184) for j in range(0, SIZE, SPAN)]
    write(folder, "Rows", ["Core"], [
        "/-- Sixteen rows in each full block, 184 bits per row. -/",
        "private def blockAt (n : ℕ) : ℕ :=", "  " + tree(blocks), "",
        f"def value (s : ℕ) : ℕ := (blockAt (s/{SPAN}) >>> (184*(s%{SPAN}))) % (2^184)", "",
        "theorem start_score : score (value 0) = 0 := by decide +kernel",
        "theorem start_free : ∀ i < 8, rest (value 0) i = 0 := by",
        "  intro i hi", "  interval_cases i <;> decide +kernel"])
    starts = list(range(0, SIZE, STEP))
    names = []
    for batch in range(0, len(starts), BATCH):
        name = f"Verify{batch//BATCH:02}"
        names.append(name)
        lines = ["set_option maxHeartbeats 3000000", ""]
        for j in starts[batch:batch+BATCH]:
            lines += [f"theorem verified{j} : check (rowOK value) {j} "
                      f"{min(STEP, SIZE-j)} = true := by", "  decide +kernel", ""]
        write(folder, name, ["Rows"], lines)
    head = ["set_option maxHeartbeats 3000000", "",
            "theorem certificate : Chart value := by",
            "  refine ⟨start_score,start_free,?_⟩", "  intro s hs",
            "  unfold limit at hs",
            f"  have h : s/{STEP} < {len(starts)} := by omega",
            f"  generalize e : s/{STEP} = i at h", "  interval_cases i"]
    for j in starts:
        head.append(f"  · exact checked verified{j} s (by omega) (by omega)")
    write(folder, "Verified", names, head)


def make_lower(folder, data):
    reps, portal, A, B, C = data

    def wait(z):
        return packed(z, 6)

    def case_table(name, values):
        return ["def " + name + " (n : ℕ) : ℕ :=", "  " + tree(values), ""]

    lines = ["set_option maxHeartbeats 1500000", ""]
    lines += case_table("entry", [wait(reps[i]) for i in range(16)])
    lines += case_table("exitState", [wait(y) for y, _ in C])
    lines += [f"private theorem prefixes (p : ℕ) (hp : p < 16) :",
              f"    Segment (55-p) (entry p) {wait(portal)} := by",
              "  interval_cases p"]
    for steps in A:
        lines += [f"  · apply segment_of_OK (code := {packed(steps,52)})",
                  "    decide +kernel"]
    lines.append("")
    for i, (x, y, moves) in enumerate(B):
        lines += [f"private theorem middle{i} : Segment {len(moves)} {wait(x)} {wait(y)} := by",
                  f"  apply segment_of_OK (code := {packed(moves,52)})",
                  "  decide +kernel", ""]
    joint = "middle0"
    for i in range(1, len(B)):
        joint = f"({joint}.append middle{i})"
    lines += [f"private theorem common : Segment 730 {wait(portal)} {wait(B[-1][1])} :=",
              "  " + joint, "", "private theorem suffixes (q : ℕ) (hq : q < 16) :",
              f"    Segment (39+q) {wait(B[-1][1])} (exitState q) := by",
              "  interval_cases q"]
    for _, steps in C:
        lines += [f"  · apply segment_of_OK (code := {packed(steps,52)})",
                  "    decide +kernel"]
    lines += ["", "private theorem endings (q : ℕ) (hq : q < 16) :",
              "    legalEdge (exitState q) 8 (entry q) := by",
              "  interval_cases q <;> apply legal_of_OK <;> decide +kernel", "",
              "theorem realized : Templates entry :=",
              "  templates_of_parts prefixes common suffixes endings"]
    write(folder, "Words", ["Lower"], lines)


def generate(folder):
    folder.mkdir(parents=True, exist_ok=True)
    make_upper(folder, upper())
    make_lower(folder, lower())


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--emit", type=Path, help="regenerate Lean data in this directory")
    args = parser.parse_args()
    if args.emit:
        generate(args.emit)
    else:
        upper()
        lower()
