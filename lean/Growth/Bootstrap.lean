import Growth.Expand

namespace Growth

noncomputable section


def seedP : Phases where
  L := 25
  R := 6
  mem n := n < 7
  zero := by decide
  last := by decide
  bound _ h := Nat.le_of_lt_succ h
  room := by decide

theorem seedMem : ∀ i, seedP.mem i ↔ i < 7 := fun _ => Iff.rfl

theorem sevenSteps {d r : ℕ} (hd : 0 < d) (h : 2 ≤ r)
    (x : (r-1)*d < 7) (y : 7 ≤ r*d) : Available seedP r :=
  ⟨intervalSteps seedP seedMem d r hd h x y⟩


def Start : Prop :=
  ∃ (B : Team) (Q : Phases), B.size = 11 ∧ Distinct B Q ∧ Ready Q 3 ∧
    Q.L = 4375

theorem bootstrap {A : Team} (h : A.size = 6) (S : Distinct A seedP) : Start := by
  have c3 : Available seedP 3 := sevenSteps (d:=3) (by decide) (by decide) (by decide) (by decide)
  have c4 : Available seedP 4 := sevenSteps (d:=2) (by decide) (by decide) (by decide) (by decide)
  have c7 : Available seedP 7 := sevenSteps (d:=1) (by decide) (by decide) (by decide) (by decide)
  have first (i : ℕ) (hi : i < 1) :
      ∃ c, Available seedP c ∧ (3+1)*2^i ≤ c ∧ c < (2*3-1)*2^i := by
    interval_cases i
    exact ⟨4,c4,by decide,by decide⟩
  let T := (block 1).interval 3 (by decide)
  let P := seedP.mul T
  have memT : ∀ x, T.mem x ↔ x < 2 := fun _ => Iff.rfl
  have c6 : Available P 6 := c3.times T memT
  have c8 : Available P 8 := c4.times T memT
  have c14 : Available P 14 := c7.times T memT
  obtain ⟨B,sz,b⟩ := expand S 1 3 (by decide) c3 first
  have second (i : ℕ) (hi : i < 2) :
      ∃ c, Available P c ∧ (6+1)*2^i ≤ c ∧ c < (2*6-1)*2^i := by
    interval_cases i
    · exact ⟨8,c8,by decide,by decide⟩
    exact ⟨14,c14,by decide,by decide⟩
  obtain ⟨C,sc,u⟩ := expand b 2 6 (by decide) c6 second
  let Q := (block 2).interval 6 (by decide)
  have memQ : ∀ x, Q.mem x ↔ x < 2^2 := fun _ => Iff.rfl
  refine ⟨C,P.mul Q,by omega,u,⟨?_,?_,c14.times Q memQ⟩,rfl⟩
  · exact four_three (c6.positive_range (by decide)) memQ
  intro j hj jd
  have a2 : Available P 2 :=
    (avail_binary (d:=1) (j:=1) memT le_rfl le_rfl).high seedP (by decide)
  by_cases j2 : j ≤ 2
  · have two : 2 ≤ (2:ℕ)^j := by simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj
    exact (avail_binary memQ hj j2).high P two
  have e : j = 3 := by omega
  subst j
  exact a2.times Q memQ

#print axioms Growth.bootstrap

end
end Growth

