import Growth.Seed.State
import Growth.Bootstrap

namespace Growth

noncomputable section


namespace Seed

def symbol (word n : ℕ) := (word >>> (3*n))%8

def trace (start word : ℕ) : ℕ → ℕ
  | 0 => start
  | n+1 => tick (trace start word n) (symbol word n)

def legalAt (start word len i : ℕ) : Bool :=
  decide (Legal (trace start word i) (symbol word i)) &&
    (if i+1=len then symbol word i == 6 else decide (symbol word i < 6))

def passes (start goal word len : ℕ) : Bool :=
  check (legalAt start word len) 0 len && trace start word len == goal

def Templates (rep : ℕ → ℕ) (terms : ℕ → ℕ → ℕ) : Prop :=
  ∀ p q : ℕ, p < 7 → q < 7 → passes (rep p) (rep q) (terms p q) (25+q-p) = true

variable {x : Grid} {h : ℕ} {s w : ℕ → ℕ}
  {rep : ℕ → ℕ} {terms : ℕ → ℕ → ℕ}

structure Walk (x : Grid) (h : ℕ) (s w : ℕ → ℕ) : Prop where
  ok : ∀ t, t < x h → Legal (s t) (w (t+1))
  update : ∀ t, t < x h → s (t+1) = tick (s t) (w (t+1))
  label : ∀ t, x.busy h t → w t < 6

theorem Walk.fits (v : Walk x h s w) : Fit agents x h w := by
  refine ⟨v.label,?_⟩
  intro i j bi bj ij eq
  have pos : 0 < i := by
    by_contra! bad
    have f : x 0 = i := by rw [x.origin]; omega
    exact bi.2 ⟨0,f⟩
  have hi := v.label i bi
  have a := bi.1
  have b := bj.1
  have keep (t : ℕ) (lo : i ≤ t) (up : t < x h) :
      i+period (w i) ≤ t+1+rest (s t) (w i) := by
    induction t,lo using Nat.le_induction with
    | base =>
      have d := v.update (i-1) (by omega)
      rw [show i-1+1=i by omega] at d
      rw [d,rest_tick _ _ hi,Growth.Seed.update,if_pos rfl]
      omega
    | succ t _ ih =>
      have d := ih (by omega)
      rw [v.update t (by omega),rest_tick _ _ hi,Growth.Seed.update]
      split
      · omega
      omega
  have target := v.ok (j-1) (by omega)
  rw [show j-1+1=j by omega,←eq] at target
  have zero := (target.resolve_left (by omega)).2
  have done := keep (j-1) (by omega) (by omega)
  change i + period (w i) ≤ j
  omega

theorem Templates.words (T : Templates rep terms) {f : ℕ → ℕ}
    (hf : seedP.all f) (ex : Exact seedP x f) (h : ℕ) :
    ∃ s w, Walk x h s w ∧ s (x h) = rep (f h) := by
  induction h with
  | zero =>
    refine ⟨fun _ => rep (f 0),fun _ => 0,
      ⟨fun t ht => ?_,fun t ht => ?_,fun _ _ => by decide⟩,rfl⟩ <;> simp at ht
  | succ h ih =>
    obtain ⟨s,w,v,last⟩ := ih
    let word := terms (f h) (f (h+1))
    let len := x (h+1)-x h
    let new := trace (rep (f h)) word
    let S := fun t => if t ≤ x h then s t else new (t-x h)
    let W := fun t => if t ≤ x h then w t else symbol word (t-x h-1)
    have rise : x h < x (h+1) := x.inc (by omega)
    have p : f h < 7 := hf h
    have q : f (h+1) < 7 := hf (h+1)
    have lenEq : 25+f (h+1)-f h = len := by
      have d := ex.diff h (h+1) (by omega)
      change x (h+1)+f h = x h + 25*(h+1-h)+f (h+1) at d
      unfold len
      omega
    have cert := T _ _ p q
    rw [lenEq,passes,Bool.and_eq_true,beq_iff_eq] at cert
    have localStep (t) (lo : x h ≤ t) (hi : t < x (h+1)) :
        Legal (S t) (W (t+1)) ∧ S (t+1) = tick (S t) (W (t+1)) ∧
        (t+1 < x (h+1) → W (t+1) < 6) := by
      have c := checked cert.1 (t-x h) (by omega) (by unfold len; omega)
      change legalAt (rep (f h)) word len (t-x h) = true at c
      rw [legalAt,Bool.and_eq_true,decide_eq_true_eq] at c
      have d : S t = new (t-x h) := by
        unfold S
        split
        · have eq : t = x h := by omega
          rw [eq,Nat.sub_self,last]
          rfl
        rfl
      rw [d]
      unfold W S
      simp only [if_neg (by omega : ¬t+1 ≤ x h),
        show t+1-x h = t-x h+1 by omega, Nat.add_sub_cancel]
      refine ⟨c.1,rfl,?_⟩
      intro strict
      have k := c.2
      rw [if_neg (by unfold len; omega : t-x h+1 ≠ len),decide_eq_true_eq] at k
      exact k
    refine ⟨S,W,⟨?_,?_,?_⟩,?_⟩
    · intro t ht
      by_cases old : t < x h
      · unfold S W
        simp only [if_pos old.le,if_pos (show t+1 ≤ x h from old)]
        exact v.ok _ old
      exact (localStep _ (by omega) ht).1
    · intro t ht
      by_cases old : t < x h
      · unfold S W
        simp only [if_pos old.le,if_pos (show t+1 ≤ x h from old)]
        exact v.update _ old
      exact (localStep _ (by omega) ht).2.1
    · intro t bt
      by_cases old : t ≤ x h
      · have ne : t ≠ x h := by rintro rfl; exact bt.2 (x.here h)
        unfold W
        rw [if_pos old]
        exact v.label _ ⟨by omega,bt.2⟩
      have b := bt.1
      have more := (localStep (t-1) (by omega) (by omega)).2.2 (by omega)
      rwa [show t-1+1=t by omega] at more
    unfold S
    rw [if_neg (by omega : ¬ x (h+1) ≤ x h)]
    exact cert.2

theorem Templates.lower (T : Templates rep terms) (f : ℕ → ℕ) (hf : seedP.all f)
    (h : ℕ) : ∃ x w, Exact seedP x f ∧ Fit agents x h w := by
  obtain ⟨x,e⟩ := Phases.grid hf
  obtain ⟨s,w,v,_⟩ := T.words hf e h
  exact ⟨x,w,e,v.fits⟩

end Seed

end
end Growth

