import Growth.Caps
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Lattice.Fold

namespace Growth

open Finset
noncomputable section

/-- A full-utilization block. Agent 0 is critical. -/
structure Profile where
  base : Team
  D : ℕ
  q : ℕ → ℕ
  pos : 0 < D
  head : 0 < base.size
  weight : q 0 = 1
  cap : ∀ i < base.size, base.p i * q i = D
  sum : (∑ i ∈ range base.size, q i) = D

namespace Profile

variable (V : Profile)

theorem period : V.base.p 0 = V.D := by
  simpa [V.weight] using V.cap 0 V.head

theorem qpos {i : ℕ} (hi : i < V.base.size) : 0 < V.q i := by
  by_contra! bad
  have e := V.cap i hi
  rw [show V.q i = 0 by omega,Nat.mul_zero] at e
  exact V.pos.ne e

theorem leD {i : ℕ} (hi : i < V.base.size) : V.base.p i ≤ V.D := by
  have a := Nat.mul_le_mul_left (V.base.p i) (V.qpos hi)
  rwa [V.cap i hi,Nat.mul_one] at a

/-- Bounds on the number of tightly spaced occurrences of each label. -/
structure Bounds (m : ℕ) (r : ℕ → ℕ) : Prop where
  large : 3 ≤ m
  crit : r 0 = m
  min : ∀ i < V.base.size, i ≠ 0 → (m+1)*V.q i ≤ r i
  max : ∀ i < V.base.size, i ≠ 0 → r i < (2*m-1)*V.q i

/-- A periodic allocation with the distinguished class at multiples of D. -/
structure Tile where
  w : ℕ → ℕ
  label : ∀ t, w t < V.base.size
  apart : ∀ s t, s < t → w s = w t → s+V.base.p (w s) ≤ t
  atZero : ∀ t, w t = 0 → V.D ∣ t

def interval (m : ℕ) (hm : 3 ≤ m) : Phases where
  L := m*V.D+1
  R := V.D-1
  mem p := p < V.D
  zero := V.pos
  last := by have := V.pos; omega
  bound _ h := by omega
  room := by have := Nat.mul_le_mul_right V.D hm; omega

theorem span {m : ℕ} (hm : 3 ≤ m) : 2*V.D ≤ (m-1)*V.D :=
  Nat.mul_le_mul_right _ (by omega)

end Profile

/-- One copy of each period 2,4,...,2^d and a further copy of 2^d.
At depth zero there is just the critical label of period 1. -/
def blockP (d : ℕ) : ℕ → ℕ
  | 0 => 2^d
  | j+1 => 2^(d-j)

def blockQ : ℕ → ℕ
  | 0 => 1
  | j+1 => 2^j

def block (d : ℕ) : Profile where
  base := ⟨d+1,blockP d,by intro i _; cases i <;> simp [blockP]⟩
  D := 2^d
  q := blockQ
  pos := by positivity
  head := Nat.succ_pos _
  weight := rfl
  cap := by
    intro i hi
    change i < d+1 at hi
    change blockP d i * blockQ i = _
    cases i with
    | zero => simp [blockP,blockQ]
    | succ j =>
      simp only [blockP, blockQ, ← pow_add, Nat.sub_add_cancel (by omega : j ≤ d)]
  sum := by
    change (∑ i ∈ range (d+1), blockQ i) = 2^d
    induction d with
    | zero => simp [blockQ]
    | succ d ih =>
      rw [sum_range_succ,ih,blockQ,pow_succ]
      omega

def paint : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, t => if t % 2 = 1 then d+1 else paint d (t/2)

theorem paint_bound (d t : ℕ) : paint d t < d+1 := by
  induction d generalizing t with
  | zero => simp [paint]
  | succ d ih =>
    rw [paint]
    have := ih (t/2)
    split <;> omega

theorem paint_multiple (d t : ℕ) (h : paint d t = 0) : 2^d ∣ t := by
  induction d generalizing t with
  | zero => simp
  | succ d ih =>
    rw [paint] at h
    split at h
    · omega
    obtain ⟨k,hk⟩ := ih (t/2) h
    refine ⟨k,?_⟩
    rw [pow_succ',Nat.mul_assoc]
    omega

theorem blockP_next (d i : ℕ) (hi : i < d+1) :
    blockP (d+1) i = 2*blockP d i := by
  cases i with
  | zero => simp [blockP,pow_succ']
  | succ j =>
    rw [blockP,blockP,show d+1-j=d-j+1 by omega,pow_succ']

theorem paint_apart (d s t : ℕ) (st : s < t) (eq : paint d s = paint d t) :
    s + blockP d (paint d s) ≤ t := by
  induction d generalizing s t with
  | zero => simpa [paint,blockP] using st
  | succ d ih =>
    rw [paint,paint] at eq
    rw [paint]
    have p := paint_bound d (s/2)
    have q := paint_bound d (t/2)
    split_ifs at eq ⊢
    · rw [blockP,show d+1-d = 1 by omega,pow_one]
      omega
    · omega
    · omega
    have u := ih (s/2) (t/2) (by omega) eq
    rw [blockP_next d _ p]
    omega

def tiling (d : ℕ) : (block d).Tile where
  w := paint d
  label := paint_bound d
  apart := paint_apart d
  atZero := paint_multiple d

end
end Growth

