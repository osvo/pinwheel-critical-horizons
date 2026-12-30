import Growth.Digits

namespace Growth

noncomputable section


/-- Distinct original periods, all at most the current length parameter. -/
structure Distinct (A : Team) (P : Phases) : Prop extends System A P where
  disjoint : ∀ i j, i < A.size → j < A.size → A.p i = A.p j → i = j
  small : ∀ i < A.size, A.p i ≤ P.L

theorem Steps.capacity {P : Phases} {m n : ℕ} (s : Steps P m) (t : Steps P n)
    (gap : t.e ≤ s.e) : m ≤ n := by
  have grow (i : ℕ) (hi : i < m) : i ≤ t.rank (s.code i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      have less := s.down i (i+1) (by omega) hi
      have h := t.up _ _ (s.encode i (by omega)) (s.encode _ hi) (by omega)
      have := ih (by omega)
      omega
  by_contra! bad
  exact (Nat.not_lt_of_ge (grow n bad)) (t.small _ (s.encode _ bad))

theorem Steps.same {P : Phases} {m n : ℕ} (s : Steps P m) (t : Steps P n)
    (gap : s.e = t.e) : m = n :=
  le_antisymm (s.capacity t gap.ge) (t.capacity s gap.le)

theorem block_unique (d m : ℕ) {r : ℕ → ℕ} (H : (block d).Bounds m r)
    (i j : ℕ) (hi : i < (block d).base.size) (hj : j < (block d).base.size)
    (eb : (block d).base.p i = (block d).base.p j) (er : r i = r j) : i=j := by
  have eq : (block d).q i = (block d).q j := by
    apply Nat.eq_of_mul_eq_mul_left ((block d).base.pos _ hi)
    rw [(block d).cap _ hi,eb,(block d).cap _ hj]
  have more (k : ℕ) (hk : k < (block d).base.size) (ne : k ≠ 0) : m < r k := by
    have a := H.min k hk ne
    have b := Nat.mul_le_mul_left (m+1) ((block d).qpos hk)
    rw [Nat.mul_one] at b
    omega
  have head := H.crit
  by_cases iz : i=0
  · subst i
    by_contra! ne
    have := more _ hj (Ne.symm ne)
    omega
  by_cases jz : j=0
  · subst j
    have := more _ hi iz
    omega
  cases i with
  | zero => contradiction
  | succ i =>
    cases j with
    | zero => contradiction
    | succ j =>
      change (2:ℕ)^i = 2^j at eq
      rcases lt_trichotomy i j with lt|e|gt
      · have := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) lt
        omega
      · rw [e]
      have := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) gt
      omega

theorem Distinct.more {P : Phases} {A : Team} {d m : ℕ} {r : ℕ → ℕ}
    (S : Distinct A P) (H : (block d).Bounds m r) (t : ∀ i, Steps P (r i)) :
    Distinct (A.join (translate P (block d).base t)) (P.mul ((block d).interval m H.large)) := by
  let B := (block d).base
  let C := translate P B t
  have above (i : ℕ) (hi : i < B.size) : P.L < C.p i := by
    have a := Nat.mul_le_mul_left P.L (B.pos _ hi)
    rw [Nat.mul_one] at a
    have b := (t i).pos
    change P.L < P.L*B.p i+(t i).e
    omega
  have bounds (i : ℕ) (hi : i < B.size) : C.p i ≤ P.L*(m*(block d).D+1) := by
    have d₁ : B.p i ≤ (block d).D := (block d).leD hi
    have d₂ := Nat.mul_le_mul_right (block d).D (show 1 ≤ m by have := H.large; omega)
    rw [Nat.one_mul] at d₂
    have gap := Nat.mul_le_mul_left P.L (d₁.trans d₂)
    have top := (t i).room
    change P.L*B.p i+(t i).e ≤ _
    rw [Nat.mul_succ]
    omega
  have sep (i j : ℕ) (lt : B.p i < B.p j) : C.p i < C.p j := by
    have a := Nat.mul_le_mul_left P.L lt
    rw [Nat.mul_succ] at a
    change P.L*B.p i+(t i).e < P.L*B.p j+(t j).e
    have := (t i).room
    have := (t j).pos
    omega
  have inj (i j : ℕ) (hi : i < B.size) (hj : j < B.size) (eq : C.p i = C.p j) :
      i = j := by
    rcases lt_trichotomy (B.p i) (B.p j) with lt|e|gt
    · exact ((sep i j lt).ne eq).elim
    · change P.L*B.p i+(t i).e = P.L*B.p j+(t j).e at eq
      rw [e] at eq
      exact block_unique _ _ H _ _ hi hj e ((t i).same (t j) (by omega))
    exact ((sep j i gt).ne eq.symm).elim
  refine ⟨S.toSystem.addCaps (block_system H) t,?_,?_⟩
  · intro i j hi hj eq
    change i < A.size+B.size at hi
    change j < A.size+B.size at hj
    change (if i < A.size then A.p i else C.p (i-A.size)) =
      (if j < A.size then A.p j else C.p (j-A.size)) at eq
    split at eq <;> split at eq
    · exact S.disjoint _ _ (by omega) (by omega) eq
    · have := S.small i (by omega)
      have := above (j-A.size) (by omega)
      omega
    · have := S.small j (by omega)
      have := above (i-A.size) (by omega)
      omega
    have := inj (i-A.size) (j-A.size) (by omega) (by omega) eq
    omega
  intro i hi
  change i < A.size+B.size at hi
  change (if i < A.size then A.p i else C.p (i-A.size)) ≤ P.L*(m*(block d).D+1)
  split
  · have := S.small i (by omega)
    rw [Nat.mul_succ]
    omega
  exact bounds _ (by omega)

#print axioms Growth.Distinct.more

end
end Growth

