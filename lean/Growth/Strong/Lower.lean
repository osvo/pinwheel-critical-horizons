import Growth.Strong.Core

/-! # Concatenating common paths for sixteen phases -/

namespace Growth.Strong
noncomputable section
open Growth.Seed (check checked)

def Segment (n a b : ℕ) : Prop :=
  ∃ s w : ℕ → ℕ, s 0 = a ∧ s n = b ∧
    ∀ i < n, w i < 8 ∧ legalEdge (s i) (w i) (s (i+1))

theorem Segment.append {m n a b c : ℕ} (x : Segment m a b) (y : Segment n b c) :
    Segment (m+n) a c := by
  obtain ⟨s,w,start,glue,P⟩ := x
  obtain ⟨t,v,g,finish,Q⟩ := y
  let f i := if i < m then s i else t (i-m)
  let u i := if i < m then w i else v (i-m)
  have left (i : ℕ) (h : i ≤ m) : f i = s i := by
    unfold f
    by_cases h' : i < m
    · rw [if_pos h']
    rw [if_neg h',show i=m by omega,Nat.sub_self,g,glue]
  have right (i : ℕ) (h : m ≤ i) : f i = t (i-m) := if_neg (not_lt.mpr h)
  refine ⟨f,u,(left 0 (by omega)).trans start,?_,?_⟩
  · rw [right _ (by omega),show m+n-m=n by omega,finish]
  intro i hi
  by_cases h : i < m
  · unfold u
    rw [if_pos h,left _ h.le,left _ h]
    exact P i h
  · unfold u
    rw [if_neg h,right _ (by omega),right _ (by omega),show i+1-m=i-m+1 by omega]
    exact Q _ (by omega)

def datum (code i : ℕ) := (code >>> (52*i)) % (2^52)
def vertex (a code : ℕ) : ℕ → ℕ
  | 0 => a
  | i+1 => datum code i / 16

def pieceOK (n a b code : ℕ) : Bool :=
  vertex a code n == b &&
  check (fun i =>
    let c := datum code i % 16
    decide (c < 8) && edgeOK (vertex a code i) c (vertex a code (i+1))) 0 n

theorem segment_of_OK {n a b code : ℕ} (pass : pieceOK n a b code = true) :
    Segment n a b := by
  rw [pieceOK,Bool.and_eq_true,beq_iff_eq] at pass
  refine ⟨vertex a code,fun i => datum code i % 16,rfl,pass.1,?_⟩
  intro i hi
  have test := checked pass.2 i (by omega) (by omega)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at test
  exact ⟨test.1,legal_of_OK test.2⟩

def Templates (rep : ℕ → ℕ) : Prop :=
  ∀ p q, p < 16 → q < 16 → ∃ t, Segment (824+q-p) (rep p) t ∧ legalEdge t 8 (rep q)

theorem templates_of_parts {rep last : ℕ → ℕ} {a b : ℕ}
    (left : ∀ p < 16, Segment (55-p) (rep p) a)
    (common : Segment 730 a b)
    (right : ∀ q < 16, Segment (39+q) b (last q))
    (finish : ∀ q < 16, legalEdge (last q) 8 (rep q)) :
    Templates rep := by
  intro p q hp hq
  refine ⟨last q,?_,finish q hq⟩
  rw [show 824+q-p = (55-p)+730+(39+q) by omega]
  exact ((left p hp).append common).append (right q hq)

structure Walk (x : Grid) (h : ℕ) (s w : ℕ → ℕ) : Prop where
  step : ∀ t, t < x h → legalEdge (s t) (w (t+1)) (s (t+1))
  label : ∀ t, x.busy h t → w t < 8

variable {x : Grid} {h : ℕ} {s w rep : ℕ → ℕ}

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
      have d := (v.step (i-1) (by omega)).2 _ hi
      rw [show i-1+1=i by omega,after,if_pos rfl] at d
      omega
    | succ t _ ih =>
      have d := (v.step t (by omega)).2 _ hi
      have z := ih (by omega)
      rw [after] at d
      split at d <;> omega
  have target := (v.step (j-1) (by omega)).1
  rw [show j-1+1=j by omega,←eq] at target
  have zero := (target.resolve_left (by omega)).2
  have done := keep (j-1) (by omega) (by omega)
  change i + period (w i) ≤ j
  omega

theorem Templates.words (T : Templates rep) {f : ℕ → ℕ}
    (hf : phases.all f) (ex : Exact phases x f) (h : ℕ) :
    ∃ s w, Walk x h s w ∧ s (x h) = rep (f h) := by
  induction h with
  | zero =>
    refine ⟨fun _ => rep (f 0),fun _ => 0,
      ⟨fun t ht => ?_,fun _ _ => by decide⟩,rfl⟩
    simp at ht
  | succ h ih =>
    obtain ⟨s,w,v,last⟩ := ih
    have p : f h < 16 := hf h
    have q : f (h+1) < 16 := hf (h+1)
    have len : x (h+1) = x h + (824+f (h+1)-f h) + 1 := by
      have d := ex.diff h (h+1) (by omega)
      change x (h+1)+f h = x h + 825*(h+1-h)+f (h+1) at d
      omega
    obtain ⟨b,⟨z,u,start,stop,part⟩,skip⟩ := T _ _ p q
    let S t := if t ≤ x h then s t else
      if t < x (h+1) then z (t-x h) else rep (f (h+1))
    let W t := if t ≤ x h then w t else
      if t < x (h+1) then u (t-x h-1) else 8
    have same (t) (lo : x h ≤ t) (up : t < x (h+1)) : S t = z (t-x h) := by
      unfold S
      split
      · rw [show t=x h by omega,Nat.sub_self,start,last]
      · rfl
    refine ⟨S,W,⟨?_,?_⟩,?_⟩
    · intro t ht
      by_cases old : t < x h
      · unfold S W
        simp only [if_pos old.le,if_pos (show t+1 ≤ x h from old)]
        exact v.step _ old
      rw [same t (by omega) ht]
      unfold W
      rw [if_neg (show ¬t+1≤x h by omega)]
      by_cases before : t+1 < x (h+1)
      · rw [if_pos before,same _ (by omega) before,
            show t+1-x h=t-x h+1 by omega,Nat.add_sub_cancel]
        exact (part _ (by omega)).2
      · unfold S
        rw [if_neg before,if_neg (show ¬t+1≤x h by omega),if_neg before,
          show t-x h=824+f (h+1)-f h by omega,stop]
        exact skip
    · intro t bt
      by_cases old : t ≤ x h
      · have ne : t ≠ x h := by rintro rfl; exact bt.2 (x.here h)
        unfold W
        rw [if_pos old]
        exact v.label _ ⟨by omega,bt.2⟩
      unfold W
      rw [if_neg old,if_pos bt.1]
      have b' := bt.1
      exact (part _ (by omega)).1
    unfold S
    rw [if_neg (show ¬ x (h+1) ≤ x h by omega),if_neg (lt_irrefl _)]

theorem Templates.lower (T : Templates rep) (f : ℕ → ℕ) (hf : phases.all f)
    (h : ℕ) : ∃ x w, Exact phases x f ∧ Fit agents x h w := by
  obtain ⟨x,e⟩ := Phases.grid hf
  obtain ⟨s,w,v,_⟩ := T.words hf e h
  exact ⟨x,w,e,v.fits⟩

end
end Growth.Strong
