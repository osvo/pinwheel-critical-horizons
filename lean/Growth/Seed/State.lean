import Growth.Basic

namespace Growth

noncomputable section


namespace Seed

/-- A mixed-radix code records the six cooldowns just after a slot.
Label 6 denotes an unoccupied slot. -/
def period : ℕ → ℕ
  | 0 => 3
  | 1 => 5
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | _ => 12

def agents : Team := ⟨6,period,by
  intro i hi
  interval_cases i <;> decide⟩

def rest (s : ℕ) : ℕ → ℕ
  | 0 => s%3
  | 1 => s/3%5
  | 2 => s/15%6
  | 3 => s/90%7
  | 4 => s/630%8
  | _ => s/5040%12

def pack (a b c d e f : ℕ) : ℕ := a+3*(b+5*(c+6*(d+7*(e+8*f))))

def update (s label i : ℕ) : ℕ :=
  if label=i then period i-1 else rest s i-1

def tick (s label : ℕ) : ℕ :=
  pack (update s label 0) (update s label 1) (update s label 2)
    (update s label 3) (update s label 4) (update s label 5)

def Legal (s c : ℕ) : Prop := c=6 ∨ (c<6 ∧ rest s c = 0)

instance (s c : ℕ) : Decidable (Legal s c) := by unfold Legal; infer_instance

theorem wait_lt (s : ℕ) {i : ℕ} (hi : i < 6) : rest s i < period i := by
  interval_cases i <;> simp only [rest, period] <;> omega

theorem update_lt (s label : ℕ) {i : ℕ} (hi : i < 6) :
    update s label i < period i := by
  have := wait_lt s hi
  unfold update
  split <;> omega

theorem rest_tick (s label : ℕ) {i : ℕ} (hi : i < 6) :
    rest (tick s label) i = update s label i := by
  have a : update s label 0 < 3 := update_lt _ _ (by decide)
  have b : update s label 1 < 5 := update_lt _ _ (by decide)
  have c : update s label 2 < 6 := update_lt _ _ (by decide)
  have d : update s label 3 < 7 := update_lt _ _ (by decide)
  have e : update s label 4 < 8 := update_lt _ _ (by decide)
  have f : update s label 5 < 12 := update_lt _ _ (by decide)
  interval_cases i <;> simp only [rest, tick, pack] <;> omega

theorem tick_bound (s label : ℕ) : tick s label < 60480 := by
  have a : update s label 0 < 3 := update_lt _ _ (by decide)
  have b : update s label 1 < 5 := update_lt _ _ (by decide)
  have c : update s label 2 < 6 := update_lt _ _ (by decide)
  have d : update s label 3 < 7 := update_lt _ _ (by decide)
  have e : update s label 4 < 8 := update_lt _ _ (by decide)
  have f : update s label 5 < 12 := update_lt _ _ (by decide)
  unfold tick pack
  omega

/-- Positive entries are one plus the potential. Entry zero omits a state. -/
structure Chart (v : ℕ → ℕ) : Prop where
  initial : v 0 = 1
  empty : ∀ s < 60480, 0 < v s →
    0 < v (tick s 6) ∧ v (tick s 6) ≤ 7 ∧ v s ≤ v (tick s 6)+24
  use : ∀ s < 60480, 0 < v s → ∀ i < 6, rest s i = 0 → v s < v (tick s i)

def test (v : ℕ → ℕ) (s : ℕ) : Bool :=
  v s == 0 ||
  (0 < v (tick s 6) && v (tick s 6) ≤ 7 && v s ≤ v (tick s 6)+24 &&
    (rest s 0 != 0 || v s < v (tick s 0)) &&
    (rest s 1 != 0 || v s < v (tick s 1)) &&
    (rest s 2 != 0 || v s < v (tick s 2)) &&
    (rest s 3 != 0 || v s < v (tick s 3)) &&
    (rest s 4 != 0 || v s < v (tick s 4)) &&
    (rest s 5 != 0 || v s < v (tick s 5)))

def check (p : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p (start+n) && check p start n

theorem checked {p : ℕ → Bool} {s n : ℕ} (h : check p s n = true)
    (i : ℕ) (lo : s ≤ i) (hi : i < s+n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check,Bool.and_eq_true] at h
    by_cases e : i = s+n
    · exact e.symm ▸ h.1
    exact ih h.2 (by omega)

theorem chart_of_test {v : ℕ → ℕ} (start : v 0 = 1)
    (pass : ∀ s < 60480, test v s = true) : Chart v := by
  have good (s) (hs : s < 60480) (p : 0 < v s) := by
    have c := pass s hs
    simp only [test, Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
      bne_iff_ne] at c
    exact c.resolve_left (by omega)
  refine ⟨start,?_,?_⟩
  · intro s hs p
    have a := (good s hs p).1.1.1.1.1.1
    exact ⟨a.1.1,a.1.2,a.2⟩
  intro s hs p i hi eq
  have a := good s hs p
  interval_cases i
  · exact a.1.1.1.1.1.2.resolve_left (by simp [eq])
  · exact a.1.1.1.1.2.resolve_left (by simp [eq])
  · exact a.1.1.1.2.resolve_left (by simp [eq])
  · exact a.1.1.2.resolve_left (by simp [eq])
  · exact a.1.2.resolve_left (by simp [eq])
  · exact a.2.resolve_left (by simp [eq])

end Seed

end
end Growth

