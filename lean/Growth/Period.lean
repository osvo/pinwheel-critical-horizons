import Growth.Reduction
import Growth.Eightfold
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi

/-!
# Periods forced by a long finite team

A repeating cover of the natural numbers extends by repetition to all
integer slots. The period in this file need not be the least period.
-/

namespace Growth
noncomputable section

def Repeats (A : Team) (d : ℕ) : Prop :=
  0 < d ∧ ∃ w : ℕ → ℕ, (∀ i, w i < A.size) ∧
    (∀ i j, i < j → w i = w j → i + A.p (w i) ≤ j) ∧
    ∀ i, w (i+d) = w i

/-- Two identical disjoint windows, each at least as long as every
period, let us repeat the intervening word, including its left window. -/
theorem periodic_of_cover {A : Team} {H : ℕ} (pos : 0 < H)
    (bound : ∀ i < A.size, A.p i ≤ H) (all : ∀ n, Covers A n) :
    ∃ d, Repeats A d := by
  let C := Fintype.card (Fin H → Fin A.size)
  obtain ⟨w,lab,ok⟩ := all (H*(C+1))
  have stop (i : Fin (C+1)) : H*i.val + H ≤ H*(C+1) := by
    rw [←Nat.mul_succ]
    exact Nat.mul_le_mul_left _ i.isLt
  let block : Fin (C+1) → Fin H → Fin A.size :=
    fun i j => ⟨w (H*i.val+j.val),lab _ (by have := stop i; omega)⟩
  obtain ⟨a,b,lt,eq⟩ : ∃ a b : Fin (C+1), a < b ∧ block a = block b := by
    obtain ⟨u,v,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt block (by
      rw [Fintype.card_fin]
      exact Nat.lt_succ_self C)
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨u,v,h,e⟩
    · exact ⟨v,u,h,e.symm⟩
  let u := H*a.val
  let d := H*b.val-u
  have sep : u+H ≤ H*b.val := by
    unfold u
    rw [←Nat.mul_succ]
    exact Nat.mul_le_mul_left H lt
  have hd : H ≤ d := by unfold d; omega
  have dp : 0 < d := pos.trans_le hd
  have ends : u+d+H ≤ H*(C+1) := by have := stop b; unfold d; omega
  have seam (j : ℕ) (hj : j < H) : w (u+j) = w (u+d+j) := by
    have e := congrArg Fin.val (congrFun eq (⟨j,hj⟩ : Fin H))
    change w (u+j) = w (H*b.val+j) at e
    rw [show u+d = H*b.val by unfold d; omega]
    exact e
  let v := fun i : ℕ => w (u+i%d)
  have label (i : ℕ) : v i < A.size :=
    lab _ (by have := Nat.mod_lt i dp; omega)
  refine ⟨d,dp,v,label,?_,?_⟩
  · intro i j lt same
    by_contra! short
    let z := i%d+(j-i)
    have im := Nat.mod_lt i dp
    have small := bound _ (label i)
    have zh : z < d+H := by unfold z; omega
    have mod : j%d = z%d := by
      unfold z
      rw [Nat.mod_add_mod,Nat.add_sub_of_le lt.le]
    have e : v j = w (u+z) := by
      change w (u+j%d) = _
      rw [mod]
      by_cases l : z < d
      · rw [Nat.mod_eq_of_lt l]
      have t : z-d < H := by omega
      rw [Nat.mod_eq_sub_mod (by omega : d ≤ z),Nat.mod_eq_of_lt (by omega : z-d < d),
        seam _ t,show u+d+(z-d)=u+z by omega]
    have ready := ok (u+i%d) (u+z) (by unfold z;omega) (by omega) (same.trans e)
    change u+i%d+A.p (v i) ≤ u+z at ready
    unfold z at ready
    omega
  · intro i
    simp [v]

def atScale (A : Team) (P : Phases) : Team :=
  A.join (singletonTeam (P.L-1))

theorem Distinct.period {A : Team} {P : Phases} (v : Distinct A P) :
    (∃ d, Repeats (atScale A P) d) ∧ ∀ d, Repeats (atScale A P) d → P.L ≤ d := by
  have pos : 0 < P.L := by have := P.room; omega
  let B := singletonTeam (P.L-1)
  have per (i : ℕ) : B.p i = P.L := by
    change P.L-1+1 = _
    omega
  have cut (i : ℕ) (hi : A.size ≤ i) : (atScale A P).p i = P.L := by
    change (if i < A.size then A.p i else B.p (i-A.size)) = P.L
    rw [if_neg (not_lt.mpr hi),per]
  constructor
  · apply periodic_of_cover pos
    · intro i _
      by_cases h : i < A.size
      · change (A.join B).p i ≤ P.L
        rw [Team.join_left _ _ h]
        exact v.small i h
      exact (cut i (by omega)).le
    change ∀ n, Covers (A.join B) n
    apply v.toSystem.compressed_unbounded.mpr
    intro n
    refine ⟨fun _ => 0,fun _ => 0,?_,?_⟩
    · intro i hi
      exact ⟨by change 0 < 1; decide,Nat.succ_pos _⟩
    intro i j ij _ _
    have base : P.base (B.p 0) = 0 := by
      rw [per]
      exact Nat.div_eq_of_lt (by omega : P.L-1 < P.L)
    rw [base]
    omega
  rintro d ⟨hd,w,labels,dist,recur⟩
  have used : ∃ i, A.size ≤ w i := by
    by_contra! old
    apply v.toSystem.life.2
    refine ⟨w,fun i _ => old i,?_⟩
    intro i j lt _ same
    have t := dist i j lt same
    change i + (A.join B).p (w i) ≤ j at t
    rwa [Team.join_left _ _ (old i)] at t
  obtain ⟨i,hi⟩ := used
  have t := dist i (i+d) (by omega) (recur i).symm
  rw [cut _ hi] at t
  omega

/-- Existence of a repeating schedule and a lower bound on every possible
repetition length for the same team. -/
theorem long_period (k : ℕ) (hk : 19 ≤ k) :
    ∃ A : Team, A.size = k ∧ (∃ d, Repeats A d) ∧
      ∀ d, Repeats A d → 2^((k-5-Nat.log 2 (k-1))^2/4+7) ≤ d := by
  obtain ⟨A,P,sz,v,lb⟩ := start_verified.quadratic_scale (k-1) (by omega)
  refine ⟨atScale A P,?_,v.period.1,?_⟩
  · change A.size+1 = k
    omega
  intro d cover
  have h := lb.trans (v.period.2 d cover)
  unfold exponent at h
  rw [show k-5-Nat.log 2 (k-1) = k-1-Nat.log 2 (k-1)-4 by omega]
  exact h

#print axioms Growth.periodic_of_cover
#print axioms Growth.long_period

end
end Growth
