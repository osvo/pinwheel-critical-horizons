import Growth.Strong.Core

/-!
# Soundness of the dominating-state upper certificate

At every time we keep a row whose waiting times are bounded above by
the actual waiting times. Thus each visit made in the schedule is also
permitted at our row. We never require equality of the two states.
-/

namespace Growth.Strong
noncomputable section

open Classical

def mark (x : Grid) (h : ℕ) (w : ℕ → ℕ) (t : ℕ) : ℕ :=
  if x.busy h t then w t else 8

def record (raw : ℕ → ℕ) (x : Grid) (h : ℕ) (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => child (raw (record raw x h w t)) (mark x h w (t+1))

variable {x : Grid} {h : ℕ} {w raw : ℕ → ℕ}

structure Inv (raw : ℕ → ℕ) (x : Grid) (h : ℕ) (w : ℕ → ℕ) (t : ℕ) : Prop where
  idx : record raw x h w t < limit
  small : ¬x.busy h t → score (raw (record raw x h w t)) < 16
  source : ∀ i < 8, 0 < rest (raw (record raw x h w t)) i →
    ∃ s, s ≤ t ∧ x.busy h s ∧ w s = i ∧
      t+1+rest (raw (record raw x h w t)) i ≤ s+period i

theorem Inv.available {t : ℕ} (V : Inv raw x h w t) (F : Fit agents x h w) :
    Ready (raw (record raw x h w t)) (mark x h w (t+1)) := by
  unfold mark Ready
  split
  · rename_i busy
    have hi : w (t+1) < 8 := F.label _ busy
    refine Or.inr ⟨hi,?_⟩
    by_contra! nz
    obtain ⟨s,ts,bs,eq,far⟩ := V.source _ hi (by omega)
    have gap := F.apart s (t+1) bs busy (by omega) eq
    rw [eq] at gap
    change s+period (w (t+1)) ≤ t+1 at gap
    omega
  exact Or.inl rfl

theorem Chart.track (C : Chart raw) (F : Fit agents x h w) (t : ℕ) :
    Inv raw x h w t := by
  induction t with
  | zero =>
    refine ⟨by change 0 < 10542; decide,?_,?_⟩
    · intro _
      rw [record,C.initial]
      decide
    · intro i hi a
      rw [record,C.free i hi] at a
      omega
  | succ t ih =>
    have trans := C.step ih.idx (ih.available F)
    refine ⟨trans.1,?_,?_⟩
    · intro h0
      rw [record]
      exact (trans.2.2.1 (by rw [mark,if_neg h0])).1
    intro i hi a
    rw [record] at a ⊢
    have lower := trans.2.1 i hi
    rw [after] at lower
    split at lower
    · rename_i e
      have b : x.busy h (t+1) := by
        by_contra n
        rw [mark,if_neg n] at e
        omega
      refine ⟨t+1,le_rfl,b,?_,?_⟩
      · rwa [mark,if_pos b,eq_comm] at e
      · omega
    · obtain ⟨s,ts,bs,eq,old⟩ := ih.source i hi (by omega)
      exact ⟨s,by omega,bs,eq,by omega⟩

theorem Chart.upper (C : Chart raw) (F : Fit agents x h w) :
    ∃ f, phases.all f ∧ Upper phases x h f := by
  let b := fun t => score (raw (record raw x h w t))
  let f := fun i => b (x i)
  have visit (i : ℕ) : ¬x.busy h (x i) := fun bt => bt.2 (x.here i)
  have hb (i : ℕ) : b (x i) < 16 := (C.track F _).small (visit i)
  have use (s : ℕ) (bs : x.busy h (s+1)) : b s < b (s+1) := by
    have ht := C.track F s
    have tr := C.step ht.idx (ht.available F)
    have sz : w (s+1) < 8 := F.label _ bs
    unfold b
    rw [record]
    exact tr.2.2.2 (by rw [mark,if_pos bs]; omega)
  have skip (s : ℕ) (hs : ¬x.busy h (s+1)) : b s ≤ b (s+1)+824 := by
    have ht := C.track F s
    have tr := C.step ht.idx (ht.available F)
    unfold b
    rw [record]
    exact (tr.2.2.1 (by rw [mark,if_neg hs])).2
  have step (i) (hi : i < h) : x (i+1)+f i ≤ x i+825+f (i+1) := by
    have rise (t : ℕ) (lo : x i ≤ t) (up : t < x (i+1)) :
        t + b (x i) ≤ x i+b t := by
      induction t,lo using Nat.le_induction with
      | base => omega
      | succ t a ih =>
        have u := use t (Grid.middle hi (by omega) up)
        have := ih (by omega)
        omega
    have xlt : x i < x (i+1) := x.inc (by omega)
    have a := rise (x (i+1)-1) (by omega) (by omega)
    have e : x (i+1)-1+1=x (i+1) := by omega
    have q := skip (x (i+1)-1) (by rw [e]; exact visit _)
    rw [e] at q
    unfold f
    omega
  refine ⟨f,hb,?_⟩
  intro i j ij jh
  change x j+f i ≤ x i+825*(j-i)+f j
  induction j,ij using Nat.le_induction with
  | base => simp
  | succ j ij ih =>
    have a := ih (by omega)
    have q := step j jh
    omega

end
end Growth.Strong
