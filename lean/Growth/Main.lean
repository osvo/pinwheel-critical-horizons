import Growth.Quadratic
import Growth.Seed.Upper
import Growth.Seed.Words
import Growth.Seed.Chart

namespace Growth

noncomputable section


/-- Explicitly checked finite phase system for periods 3, 5, 6, 7, 8, 12. -/
theorem seed_system : System Seed.agents seedP :=
  ⟨fun f => Seed.certified.upper f,Seed.verified_paths.lower⟩

theorem seed_lifetime : Lifetime Seed.agents 30 := seed_system.life

theorem seed_distinct : Distinct Seed.agents seedP := by
  refine ⟨seed_system,?_,?_⟩
  · intro i j hi hj
    change i < 6 at hi
    change j < 6 at hj
    interval_cases i <;> interval_cases j <;> decide
  intro i hi
  change i < 6 at hi
  interval_cases i <;> decide

theorem start_verified : Start := bootstrap rfl seed_distinct

/-- The parametric version. -/
theorem parametric_bound (s a k : ℕ) (ha : 3 ≤ a) (hs : a ≤ 2*2^s+1)
    (hk : a+8+s ≤ k) :
    ∃ (A : Team) (t : ℕ), A.size = k ∧
      (∀ i j, i < k → j < k → A.p i = A.p j → i=j) ∧ Lifetime A t ∧
      4375*2^(a-3)*(7*2^a+1)^(k-(a+8+s)) ≤ t+1 :=
  start_verified.witness s a k ha hs hk

/-- For every k ≥ 18 there is a k-agent team with distinct periods whose longest covered
window is finite and whose first impossible horizon is at least
two to the power ⌊(k − ⌊log₂ k⌋ − 4)²/4⌋ + 7. -/
theorem quadratic_bound (k : ℕ) (hk : 18 ≤ k) :
    ∃ (A : Team) (t : ℕ), A.size = k ∧
      (∀ i j, i < k → j < k → A.p i = A.p j → i=j) ∧ Lifetime A t ∧
      2^((k - Nat.log 2 k - 4)^2 / 4 + 7) ≤ t+1 :=
  start_verified.quadratic k hk

#print axioms Growth.seed_system
#print axioms Growth.seed_lifetime
#print axioms Growth.parametric_bound
#print axioms Growth.quadratic_bound

end
end Growth

