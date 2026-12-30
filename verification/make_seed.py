#!/usr/bin/env python3
"""Generate the finite Lean certificates for the six-period construction."""

from pathlib import Path
from argparse import ArgumentParser
import json

SIZE = 60480
CHUNK = 630
BATCH = 4
NCHUNKS = SIZE // CHUNK


def decision_tree(values, lo, hi, indent=2):
    if hi-lo == 1:
        return str(values[lo])
    mid=(lo+hi)//2
    left=decision_tree(values,lo,mid,indent+2)
    right=decision_tree(values,mid,hi,indent+2)
    return f"if n < {mid} then\n{' '*(indent+2)}{left}\n{' '*indent}else\n{' '*(indent+2)}{right}"


def certificate(data, folder):
    weights = [0]*SIZE
    for state, v in data['progress']:
        if not 0 <= v < 31 or weights[state] != 0:
            raise ValueError((state,v))
        weights[state] = v+1
    chunks = [sum(v << (5*j) for j,v in enumerate(weights[i:i+CHUNK]))
              for i in range(0,SIZE,CHUNK)]
    def write(name,rows):
        (folder/(name+'.lean')).write_text('\n'.join(rows)+'\n',encoding='utf-8',newline='\n')
    head = ["namespace Growth.Seed", ""]
    tail = ["", "end Growth.Seed"]
    write("Data",["import Growth.Seed.State",""]+head+[
        "/-- Packed positive progress weights, five bits per state. -/",
        "private def row (n : ℕ) : ℕ :=",
        "  "+decision_tree(chunks,0,len(chunks)),"",
        f"def value (s : ℕ) : ℕ := (row (s/{CHUNK}) >>> (5*(s%{CHUNK}))) % 32",
        "","theorem root_val : value 0 = 1 := by decide +kernel"]+tail)
    batches=[]
    for first in range(0,NCHUNKS,BATCH):
        name=f"Check{first//BATCH:02}"
        rows=["import Growth.Seed.Data",""]+head
        batches.append(name)
        for b in range(first,min(first+BATCH,NCHUNKS)):
            rows += [f"theorem run{b} : check (test value) {b*CHUNK} {CHUNK} = true := by",
                     "  decide +kernel",""]
        write(name,rows+tail)
    rows=[f"import Growth.Seed.{n}" for n in batches]+[""]+head
    rows += ["theorem certified : Chart value := by",
             "  refine chart_of_test root_val ?_",
             "  intro s hs",f"  have h : s/{CHUNK} < {NCHUNKS} := by omega",
             f"  generalize e : s/{CHUNK} = i at h","  interval_cases i"]
    for b in range(NCHUNKS):
        rows.append(f"  · exact checked run{b} s (by omega) (by omega)")
    write("Chart",rows+tail)

    def packword(w):
        return sum((6 if ch=='.' else int(ch)) << (3*i) for i,ch in enumerate(w))
    def code(state):
        n=0
        for r,w in reversed(list(zip(data['periods'],state))):
            n=n*r+w
        return n
    reps=[code(s) for s in data["representatives"]]
    moves=[packword(w) for row in data["words"] for w in row]
    rows=["import Growth.Seed.Traces",""]+head
    rows+=["def representative (n : ℕ) : ℕ :=","  "+decision_tree(reps,0,7),"",
           "def digits (n : ℕ) : ℕ :=","  "+decision_tree(moves,0,49),"",
           "def transitions (p q : ℕ) := digits (7*p+q)","",
           "theorem verified_paths : Templates representative transitions := by",
           "  intro p q hp hq","  interval_cases p <;> interval_cases q <;> decide +kernel"]
    write("Words",rows+tail)

if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("seed",type=Path)
    parser.add_argument("output",type=Path)
    opt=parser.parse_args()
    opt.output.mkdir(exist_ok=True,parents=True)
    certificate(json.loads(opt.seed.read_text(encoding="utf-8")),opt.output)

