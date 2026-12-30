import Mathlib.Data.Nat.Nth
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.GCongr

/-!
# Finite partial schedules and sequences of holes

The slots strictly between two specified holes must all be covered.
Indices of holes start at zero. Only the prefix up to the specified
final hole is used. A strictly increasing tail simplifies enumeration.
-/

namespace Growth

open Finset
noncomputable section

structure Team where
  size : ℕ
  p : ℕ → ℕ
  pos : ∀ i < size, 0 < p i

structure Grid where
  atSlot : ℕ → ℕ
  zero : atSlot 0 = 0
  inc : StrictMono atSlot

instance : CoeFun Grid (fun _ => ℕ → ℕ) := ⟨Grid.atSlot⟩

@[simp] theorem Grid.origin (x : Grid) : x 0 = 0 := x.zero

def Grid.hole (x : Grid) (t : ℕ) : Prop := ∃ j, x j = t

def Grid.busy (x : Grid) (h t : ℕ) : Prop := t < x h ∧ ¬x.hole t

theorem Grid.here (x : Grid) (i : ℕ) : x.hole (x i) := ⟨i,rfl⟩

theorem Grid.middle {x : Grid} {h i t : ℕ} (hi : i < h)
    (a : x i < t) (b : t < x (i+1)) : x.busy h t := by
  refine ⟨b.trans_le (x.inc.monotone hi),?_⟩
  rintro ⟨j,rfl⟩
  have := x.inc.lt_iff_lt.mp a
  have := x.inc.lt_iff_lt.mp b
  omega

theorem Grid.locate {x : Grid} {h t : ℕ} (b : x.busy h t) :
    ∃ i < h, x i < t ∧ t < x (i+1) := by
  have hb := b.1
  induction h with
  | zero => simp at hb
  | succ h ih =>
    rcases lt_trichotomy t (x h) with lt|e|gt
    · obtain ⟨i,hi,lo,up⟩ := ih ⟨lt,b.2⟩ lt
      exact ⟨i,by omega,lo,up⟩
    · exact (b.2 ⟨h,e.symm⟩).elim
    exact ⟨h,by omega,gt,hb⟩

structure Fit (A : Team) (x : Grid) (h : ℕ) (w : ℕ → ℕ) : Prop where
  label : ∀ t, x.busy h t → w t < A.size
  apart : ∀ s t, x.busy h s → x.busy h t → s < t → w s = w t → s + A.p (w s) ≤ t

def Covers (A : Team) (n : ℕ) : Prop :=
  ∃ w : ℕ → ℕ, (∀ i < n, w i < A.size) ∧
    ∀ i j, i < j → j < n → w i = w j → i + A.p (w i) ≤ j

def Lifetime (A : Team) (n : ℕ) : Prop := Covers A n ∧ ¬Covers A (n+1)

def oneGap (n : ℕ) : Grid where
  atSlot i := if i = 0 then 0 else n+i
  zero := by simp
  inc := by
    intro i j h
    dsimp only
    split_ifs <;> omega

theorem Fit.covers {A : Team} {x : Grid} {w : ℕ → ℕ} {n : ℕ}
    (f : Fit A x 1 w) (e : x 1 = n+1) : Covers A n := by
  have b (i : ℕ) (hi : i < n) : x.busy 1 (i+1) :=
    Grid.middle (i:=0) (by decide) (by simp) (by simpa [e] using hi)
  exact ⟨fun i => w (i+1),fun i hi => f.label _ (b i hi),
    fun i j ij hj same => by
      have h := f.apart _ _ (b i (by omega)) (b j hj) (by omega) same
      change i + A.p (w (i+1)) ≤ j
      omega⟩

theorem Covers.fits {A : Team} {n : ℕ} (hc : Covers A n) :
    ∃ w, Fit A (oneGap n) 1 w := by
  obtain ⟨v,bound,sep⟩ := hc
  have bounds {i : ℕ} (hi : (oneGap n).busy 1 i) : 0 < i ∧ i-1 < n := by
    have endp := hi.1
    change i < n+1 at endp
    have ne : i ≠ 0 := by rintro rfl; exact hi.2 ⟨0,rfl⟩
    omega
  refine ⟨fun i => v (i-1),fun i hi => bound _ (bounds hi).2,?_⟩
  intro s t hs ht lt eq
  have a := bounds hs
  have b := bounds ht
  have u := sep (s-1) (t-1) (by omega) b.2 eq
  change s + A.p (v (s-1)) ≤ t
  omega

/-- The alphabet is specified by membership, not by an array encoding. -/
structure Phases where
  L : ℕ
  R : ℕ
  mem : ℕ → Prop
  zero : mem 0
  last : mem R
  bound : ∀ p, mem p → p ≤ R
  room : 2*R+1 ≤ L

def Phases.all (P : Phases) (f : ℕ → ℕ) : Prop := ∀ i, P.mem (f i)

def Upper (P : Phases) (x : Grid) (h : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i j, i ≤ j → j ≤ h → x j + f i ≤ x i + P.L*(j-i) + f j

def Exact (P : Phases) (x : Grid) (f : ℕ → ℕ) : Prop :=
  ∀ i, x i + f 0 = P.L*i + f i

structure System (A : Team) (P : Phases) : Prop where
  upper : ∀ {x h w}, Fit A x h w → ∃ f, P.all f ∧ Upper P x h f
  lower : ∀ f, P.all f → ∀ h, ∃ x w, Exact P x f ∧ Fit A x h w

theorem System.life {A : Team} {P : Phases} (sys : System A P) :
    Lifetime A (P.L+P.R-1) := by
  have room := P.room
  constructor
  · let f : ℕ → ℕ := fun i => if i=0 then 0 else P.R
    have ok : P.all f := by
      intro i
      unfold f
      split
      · exact P.zero
      exact P.last
    obtain ⟨x,w,e,h⟩ := sys.lower f ok 1
    have v := e 1
    simp [f] at v
    exact h.covers (by omega)
  intro c
  obtain ⟨w,h⟩ := c.fits
  obtain ⟨g,hg,b⟩ := sys.upper h
  have a := b 0 1 (by decide) le_rfl
  have t := P.bound _ (hg 1)
  simp [oneGap] at a
  omega

theorem Phases.grid {P : Phases} {f} (hf : P.all f) : ∃ x, Exact P x f := by
  let x : Grid := {
    atSlot := fun i => P.L*i+f i-f 0
    zero := by simp
    inc := by
      apply strictMono_nat_of_lt_succ
      intro i
      have a := P.bound _ (hf i)
      have b := P.bound _ (hf 0)
      have c := P.room
      rw [Nat.mul_succ]
      omega }
  refine ⟨x,fun i => ?_⟩
  change P.L*i+f i-f 0+f 0 = _
  apply Nat.sub_add_cancel
  by_cases iz : i=0
  · subst i; simp
  have a := P.bound _ (hf 0)
  have b := P.room
  have c : P.L*1 ≤ P.L*i := Nat.mul_le_mul_left _ (by omega)
  omega

theorem Exact.diff {P : Phases} {x : Grid} {f}
    (e : Exact P x f) (i j : ℕ) (ij : i ≤ j) :
    x j + f i = x i + P.L*(j-i) + f j := by
  have a := e i
  have b := e j
  have c : P.L*(j-i) + P.L*i = P.L*j := by rw [←Nat.mul_add,Nat.sub_add_cancel ij]
  omega

end
end Growth

