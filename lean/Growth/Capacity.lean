import Growth.Caps

/-!
# Computing the cap of an arbitrary added period

The separation number is specified as the maximum length of a strictly
ordered sequence of alphabet elements with every gap at least e.
Its dual certificate ranks each phase by the longest such sequence below it.
-/

namespace Growth.Phases
noncomputable section

variable (P : Phases)

structure Sequence (e x n : ℕ) (u : ℕ → ℕ) : Prop where
  elem : ∀ i ≤ n, P.mem (u i)
  le : ∀ i ≤ n, u i ≤ x
  sep : ∀ i j, i < j → j ≤ n → u i + e ≤ u j

def hasSeq (e x n : ℕ) : Prop := ∃ u, P.Sequence e x n u

def height (e x : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (P.hasSeq e x) P.R

/-- Number of points, while height counts the gaps. -/
def capacity (e : ℕ) := P.height e P.R + 1

theorem hseq (e x : ℕ) : P.hasSeq e x (P.height e x) := by
  classical
  have z : P.hasSeq e x 0 := by
    refine ⟨fun _ => 0,fun _ _ => P.zero,fun _ _ => Nat.zero_le _,?_⟩
    intro i j ij h
    omega
  exact Nat.findGreatest_spec (Nat.zero_le _) z

theorem seq_bound {e x n : ℕ} (he : 0 < e) (s : P.hasSeq e x n) : n ≤ P.R := by
  obtain ⟨u,h⟩ := s
  have b (i : ℕ) (hi : i ≤ n) : i ≤ u i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have := h.sep i (i+1) (by omega) hi
      have := ih (by omega)
      omega
  have := b n le_rfl
  have := P.bound _ (h.elem n le_rfl)
  omega

theorem max_height {e x n : ℕ} (he : 0 < e) (s : P.hasSeq e x n) :
    n ≤ P.height e x := by
  classical
  exact Nat.le_findGreatest (P.seq_bound he s) s

theorem capacity_spec {e n : ℕ} (he : 0 < e) :
    P.hasSeq e P.R n ↔ n < P.capacity e := by
  constructor
  · intro s
    exact Nat.lt_succ_of_le (P.max_height he s)
  intro h
  obtain ⟨u,H⟩ := P.hseq e P.R
  have a : n ≤ P.height e P.R := Nat.le_of_lt_succ h
  exact ⟨u,fun _ x => H.elem _ (x.trans a),fun _ x => H.le _ (x.trans a),
    fun i j ij x => H.sep i j ij (x.trans a)⟩

theorem height_lt {e : ℕ} (he : 0 < e) (x : ℕ) :
    P.height e x < P.capacity e := by
  obtain ⟨u,H⟩ := P.hseq e x
  exact (P.capacity_spec he).mp
    ⟨u,H.elem,fun i a => P.bound _ (H.elem i a),H.sep⟩

theorem height_up {e x y : ℕ} (he : 0 < e) (hy : P.mem y) (h : x+e ≤ y) :
    P.height e x < P.height e y := by
  obtain ⟨u,H⟩ := P.hseq e x
  let n := P.height e x
  have s : P.hasSeq e y (n+1) := by
    refine ⟨fun i => if i ≤ n then u i else y,?_,?_,?_⟩
    · intro i _
      split
      · exact H.elem _ (by assumption)
      exact hy
    · intro i _
      split
      · exact (H.le _ (by assumption)).trans (by omega)
      exact le_rfl
    intro i j ij hj
    have ix : i ≤ n := by omega
    rw [if_pos ix]
    split
    · exact H.sep i j ij (by assumption)
    exact le_trans (Nat.add_le_add_right (H.le i ix) e) h
  exact P.max_height he s

theorem single {e : ℕ} (h : P.R < e) : P.capacity e = 1 := by
  obtain ⟨u,H⟩ := P.hseq e P.R
  unfold capacity
  by_contra! bad
  have a := H.sep 0 1 (by decide) (by omega)
  have b := H.le 1 (by omega)
  omega

/-- For a singleton code, use zero to accommodate even an offset of L. -/
def select (e i : ℕ) := if e ≤ P.R then (P.hseq e P.R).choose i else 0

theorem select_mem {e i : ℕ} (hi : i < P.capacity e) : P.mem (P.select e i) := by
  unfold select
  split
  · exact (P.hseq e P.R).choose_spec.elem i (Nat.le_of_lt_succ hi)
  exact P.zero

theorem select_room {e i : ℕ} (hel : e ≤ P.L) (hi : i < P.capacity e) :
    P.select e i + e ≤ P.L := by
  have := P.bound _ (P.select_mem hi)
  have := P.room
  unfold select at *
  split <;> split_ifs at * <;> omega

theorem select_gap {e i j : ℕ} (ij : i < j) (hj : j < P.capacity e) :
    P.select e i + e ≤ P.select e j := by
  by_cases he : e ≤ P.R
  · simp only [select, if_pos he]
    exact (P.hseq e P.R).choose_spec.sep i j ij (Nat.le_of_lt_succ hj)
  have := P.single (by omega : P.R < e)
  omega

#print axioms Growth.Phases.capacity_spec

end
end Growth.Phases

