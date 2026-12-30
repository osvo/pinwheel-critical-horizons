import Growth.Strong.Verified
import Growth.Strong.Upper
import Growth.Strong.Words
import Growth.Eightfold

/-! # An eight-agent system and a seventeenfold iteration -/

namespace Growth.Strong
noncomputable section

theorem base_system : System agents phases :=
  ⟨fun f => certificate.upper f,realized.lower⟩

theorem base_distinct : Distinct agents phases := by
  refine ⟨base_system,?_,?_⟩
  · intro i j hi hj
    change i < 8 at hi
    change j < 8 at hj
    interval_cases i <;> interval_cases j <;> decide
  intro i hi
  change i < 8 at hi
  interval_cases i <;> decide

def seventeenfold : ℕ → Team
  | 0 => agents
  | t+1 => (seventeenfold t).join (singletonTeam (825*17^t))

theorem seventeenfold_info (t : ℕ) :
    ∃ P, Distinct (seventeenfold t) P ∧ P.L = 825*17^t ∧ P.R = 15 ∧
      ∀ x, P.mem x ↔ x < 16 := by
  induction t with
  | zero => exact ⟨phases,base_distinct,rfl,rfl,(fun _ => Iff.rfl)⟩
  | succ t ih =>
    obtain ⟨P,S,len,ran,mem⟩ := ih
    let step := intervalSteps P mem 1 16 (by decide) (by decide) (by decide) (by decide)
    have bd : (block 0).Bounds 16 (fun _ => 16) := by
      refine ⟨by decide,rfl,?_,?_⟩ <;>
          intro i hi ne <;> change i < 1 at hi <;> omega
    have g := S.more bd (fun _ => step)
    have b : translate P (block 0).base (r:=fun _ => 16) (fun _ => step) =
        singletonTeam (825*17^t) := by
      apply team_by_data
      · rfl
      intro i
      change P.L * blockP 0 i + 1 = _
      have h : blockP 0 i = 1 := by cases i <;> simp [blockP]
      rw [h, Nat.mul_one, len]
      rfl
    rw [b] at g
    refine ⟨P.mul ((block 0).interval 16 bd.large),g,?_,?_,?_⟩
    · change P.L*17 = 825*17^(t+1)
      rw [len,pow_succ,Nat.mul_assoc]
    · change P.R+P.L*0 = 15
      simp [ran]
    intro x
    change (∃ a b, P.mem a ∧ b < 1 ∧ x = a+P.L*b) ↔ x < 16
    constructor
    · rintro ⟨a,b,ha,hb,rfl⟩
      rw [show b = 0 by omega]
      simpa using (mem a).mp ha
    intro h
    exact ⟨x,0,(mem x).mpr h,by decide,by simp⟩

theorem seventeenfold_life (t : ℕ) : Lifetime (seventeenfold t) (825*17^t+14) := by
  obtain ⟨_,s,l,r,_⟩ := seventeenfold_info t
  have a := s.toSystem.life
  rwa [l,r,show 825*17^t+15-1=825*17^t+14 by omega] at a

theorem nine_list :
    periods (seventeenfold 1) = [3,4,6,8,13,16,18,56,826] ∧
      Lifetime (seventeenfold 1) 14039 :=
  ⟨by decide +kernel,seventeenfold_life 1⟩

#print axioms Growth.Strong.base_system
#print axioms Growth.Strong.seventeenfold_life
#print axioms Growth.Strong.nine_list

end
end Growth.Strong
