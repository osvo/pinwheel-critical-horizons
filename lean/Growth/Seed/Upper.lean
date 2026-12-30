import Growth.Seed.State
import Growth.Bootstrap

namespace Growth

noncomputable section


namespace Seed

open Classical

variable {x : Grid} {h : ℕ} {w : ℕ → ℕ} {v : ℕ → ℕ}

def mark (x : Grid) (h : ℕ) (w : ℕ → ℕ) (t : ℕ) : ℕ :=
  if x.busy h t then w t else 6

def record (x : Grid) (h : ℕ) (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => tick (record x h w t) (mark x h w (t+1))

theorem source {i : ℕ} (hi : i < 6) (t : ℕ) (pos : 0 < rest (record x h w t) i) :
    ∃ s, s ≤ t ∧ x.busy h s ∧ w s = i ∧ t+1+rest (record x h w t) i ≤ s+period i := by
  induction t with
  | zero =>
    have nil : rest 0 i = 0 := by interval_cases i <;> decide
    simp [record,nil] at pos
  | succ t ih =>
    rw [record,rest_tick _ _ hi,update] at pos ⊢
    by_cases b : mark x h w (t+1) = i
    · rw [if_pos b]
      have pp := wait_lt 0 hi
      unfold mark at b
      split at b
      · exact ⟨t+1,le_rfl,by assumption,b,by omega⟩
      omega
    rw [if_neg b] at pos ⊢
    obtain ⟨s,st,bs,ws,e⟩ := ih (by omega)
    exact ⟨s,by omega,bs,ws,by omega⟩

theorem available (F : Fit agents x h w) (t : ℕ) (bt : x.busy h (t+1)) :
    rest (record x h w t) (w (t+1)) = 0 := by
  have hi : w (t+1)<6 := F.label _ bt
  by_contra! bad
  obtain ⟨s,st,bs,ws,e⟩ := source hi t (x:=x) (h:=h) (w:=w) (by omega)
  have f := F.apart s _ bs bt (by omega) ws
  rw [ws] at f
  change s+period (w (t+1)) ≤ t+1 at f
  omega

theorem Chart.dynamics (C : Chart v) (F : Fit agents x h w) (t : ℕ) :
    0 < v (record x h w t) ∧
      (¬x.busy h t → v (record x h w t) ≤ 7) := by
  induction t with
  | zero => simp [record,C.initial]
  | succ t ih =>
    have s : record x h w t < 60480 := by
      cases t
      · change 0 < 60480; decide
      exact tick_bound _ _
    rw [record,mark]
    split
    · rename_i b
      have a := C.use _ s ih.1 _ (F.label _ b) (available F _ b)
      exact ⟨lt_trans ih.1 a,fun n => (n b).elim⟩
    have a := C.empty _ s ih.1
    exact ⟨a.1,fun _ => a.2.1⟩

theorem Chart.upper (C : Chart v) (F : Fit agents x h w) :
    ∃ f, seedP.all f ∧ Upper seedP x h f := by
  let b := fun t => v (record x h w t)
  let f := fun i => b (x i)-1
  have range (t : ℕ) : record x h w t < 60480 := by
    cases t
    · change 0 < 60480; decide
    exact tick_bound _ _
  have visit (i : ℕ) : ¬x.busy h (x i) := fun bt => bt.2 (x.here i)
  have hb (i : ℕ) : 0 < b (x i) ∧ b (x i) ≤ 7 :=
    ⟨(C.dynamics F _).1,(C.dynamics F _).2 (visit i)⟩
  have use (s : ℕ) (bs : x.busy h (s+1)) : b s < b (s+1) := by
    unfold b
    rw [record,mark,if_pos bs]
    exact C.use _ (range s) (C.dynamics F s).1 _ (F.label _ bs) (available F s bs)
  have skip (s : ℕ) (hs : ¬x.busy h (s+1)) : b s ≤ b (s+1)+24 := by
    unfold b
    rw [record,mark,if_neg hs]
    exact (C.empty _ (range s) (C.dynamics F s).1).2.2
  have step (i) (hi : i < h) : x (i+1)+f i ≤ x i+25+f (i+1) := by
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
    have := hb i
    have := hb (i+1)
    unfold f
    omega
  refine ⟨f,?_,?_⟩
  · intro i
    change b (x i)-1 < 7
    have := hb i
    omega
  intro i j ij jh
  change x j+f i ≤ x i+25*(j-i)+f j
  induction j,ij using Nat.le_induction with
  | base => simp
  | succ j ij ih =>
    have a := ih (by omega)
    have b := step j jh
    omega

end Seed

end
end Growth

