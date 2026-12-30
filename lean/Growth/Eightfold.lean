import Growth.Main

/-! # The explicit family based on the six-label certificate -/

namespace Growth
noncomputable section

def singletonTeam (n : ℕ) : Team :=
  ⟨1,fun _ => n+1, by intro i _; exact Nat.succ_pos _⟩

def eightfold : ℕ → Team
  | 0 => Seed.agents
  | t+1 => (eightfold t).join (singletonTeam (25*8^t))

theorem team_by_data {A B : Team} (s : A.size = B.size)
    (p : ∀ i, A.p i = B.p i) : A = B := by
  have := funext p
  cases A
  cases B
  simp only at s this
  subst_vars
  rfl

theorem eightfold_info (t : ℕ) :
    ∃ P, Distinct (eightfold t) P ∧ P.L = 25*8^t ∧ P.R = 6 ∧
      ∀ x, P.mem x ↔ x < 7 := by
  induction t with
  | zero => exact ⟨seedP,seed_distinct,rfl,rfl,seedMem⟩
  | succ t ih =>
    obtain ⟨P,S,len,ran,mem⟩ := ih
    let step := intervalSteps P mem 1 7 (by decide) (by decide) (by decide) (by decide)
    have bd : (block 0).Bounds 7 (fun _ => 7) := by
      refine ⟨by decide,rfl,?_,?_⟩ <;>
          intro i hi ne <;> change i < 1 at hi <;> omega
    have g := S.more bd (fun _ => step)
    have b : translate P (block 0).base (r:=fun _ => 7) (fun _ => step) =
        singletonTeam (25*8^t) := by
      apply team_by_data
      · rfl
      intro i
      change P.L * blockP 0 i + 1 = _
      have h : blockP 0 i = 1 := by cases i <;> simp [blockP]
      rw [h, Nat.mul_one, len]
      rfl
    rw [b] at g
    refine ⟨P.mul ((block 0).interval 7 bd.large),g,?_,?_,?_⟩
    · change P.L*8 = 25*8^(t+1)
      rw [len,pow_succ,Nat.mul_assoc]
    · change P.R+P.L*0 = 6
      simp [ran]
    intro x
    change (∃ a b, P.mem a ∧ b < 1 ∧ x = a+P.L*b) ↔ x < 7
    constructor
    · rintro ⟨a,b,ha,hb,rfl⟩
      rw [show b = 0 by omega]
      simpa using (mem a).mp ha
    intro h
    exact ⟨x,0,(mem x).mpr h,by decide,by simp⟩

theorem eightfold_life (t : ℕ) : Lifetime (eightfold t) (25*8^t+5) := by
  obtain ⟨_,s,l,r,_⟩ := eightfold_info t
  have a := s.toSystem.life
  rwa [l,r,show 25*8^t+6-1=25*8^t+5 by omega] at a

def periods (A : Team) : List ℕ := (List.range A.size).map A.p

theorem eight_periods :
    periods (eightfold 2) = [3,5,6,7,8,12,26,201] ∧ Lifetime (eightfold 2) 1605 :=
  ⟨by decide +kernel,eightfold_life 2⟩

theorem nine_periods :
    periods (eightfold 3) = [3,5,6,7,8,12,26,201,1601] ∧ Lifetime (eightfold 3) 12805 :=
  ⟨by decide +kernel,eightfold_life 3⟩

#print axioms Growth.eightfold_life
#print axioms Growth.eight_periods
#print axioms Growth.nine_periods

end
end Growth

