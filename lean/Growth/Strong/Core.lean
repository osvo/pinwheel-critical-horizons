import Growth.Seed.State
import Growth.Distinct

/-!
# A finite domination certificate

A vertex stores eight waiting times (six bits each), a score (ten bits),
and nine successor indices (fourteen bits each). The ninth action is a hole.
The proof checks the inequalities after decoding. No correctness assumption
on the encoder or on the search generating the vertices is needed.
-/

namespace Growth.Strong

noncomputable section

open Growth.Seed (check checked)

def period : ℕ → ℕ
  | 0 => 3
  | 1 => 4
  | 2 => 6
  | 3 => 8
  | 4 => 13
  | 5 => 16
  | 6 => 18
  | _ => 56

def agents : Team := ⟨8, period, by
  intro i hi
  interval_cases i <;> decide⟩

def phases : Phases where
  L := 825
  R := 15
  mem p := p < 16
  zero := by decide
  last := by decide
  bound := by intro p hp; omega
  room := by decide

def rest (s i : ℕ) := (s >>> (6*i)) % 64
def score (s : ℕ) := (s >>> 48) % 1024
def child (s c : ℕ) := (s >>> (58+14*c)) % 16384
def after (s c i : ℕ) := if i = c then period i - 1 else rest s i - 1
def Ready (s c : ℕ) : Prop := c = 8 ∨ (c < 8 ∧ rest s c = 0)

instance (s c : ℕ) : Decidable (Ready s c) := by unfold Ready; infer_instance

def legalEdge (s c t : ℕ) : Prop :=
  Ready s c ∧ ∀ i < 8, after s c i ≤ rest t i

def edgeOK (s c t : ℕ) : Bool :=
  decide (Ready s c) && check (fun i => decide (after s c i ≤ rest t i)) 0 8

theorem legal_of_OK {s c t : ℕ} (h : edgeOK s c t) : legalEdge s c t := by
  rw [edgeOK, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1,fun i hi => ?_⟩
  exact of_decide_eq_true (checked h.2 i (by omega) hi)

def limit : ℕ := 10542

def branch (raw : ℕ → ℕ) (s c : ℕ) : Bool :=
  let row := raw s
  let j := child row c
  let dest := raw j
  if Ready row c then
    decide (j < limit) &&
    check (fun i => decide (rest dest i ≤ after row c i)) 0 8 &&
    (if c = 8 then decide (score dest < 16 ∧ score row ≤ score dest + 824)
     else decide (score row < score dest))
  else true

def rowOK (raw : ℕ → ℕ) (s : ℕ) := check (branch raw s) 0 9

structure Chart (raw : ℕ → ℕ) : Prop where
  initial : score (raw 0) = 0
  free : ∀ i < 8, rest (raw 0) i = 0
  passes : ∀ s < limit, rowOK raw s = true

variable {raw : ℕ → ℕ}

theorem Chart.step (C : Chart raw) {s c : ℕ} (b : s < limit)
    (ok : Ready (raw s) c) :
    let j := child (raw s) c
    j < limit ∧ (∀ i < 8, rest (raw j) i ≤ after (raw s) c i) ∧
    (c = 8 → score (raw j) < 16 ∧ score (raw s) ≤ score (raw j)+824) ∧
    (c ≠ 8 → score (raw s) < score (raw j)) := by
  have small : c < 9 := by unfold Ready at ok; omega
  have h := checked (C.passes s b) c (by omega) small
  simp only [branch,if_pos ok,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,?_,?_,?_⟩
  · intro i hi
    exact of_decide_eq_true (checked h.1.2 i (by omega) hi)
  · intro e
    have q := h.2
    rw [if_pos e,decide_eq_true_eq] at q
    exact q
  · intro e
    have q := h.2
    rw [if_neg e,decide_eq_true_eq] at q
    exact q

end
end Growth.Strong
