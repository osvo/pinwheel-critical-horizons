import Growth.Strong.Iteration
import Growth.Period

namespace Growth.Strong
noncomputable section

/-- Integer logarithm estimate, keeping the factor contributed by every block. -/
theorem constant_bits (s : ℕ) : 2^(9+(3*s+1)/2) ≤ 825*3^s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    match s with
    | 0 => decide
    | 1 => decide
    | s+2 =>
      have low := ih s (by omega)
      rw [show 9+(3*(s+2)+1)/2 = 9+(3*s+1)/2+3 by omega,pow_add,
        pow_add 3 s 2,←Nat.mul_assoc]
      exact Nat.mul_le_mul low (by decide)

theorem prepared_bits (s a : ℕ) (ha : 4 ≤ a) :
    2^(a+5+(3*s+1)/2) ≤ prepared a s := by
  rw [show a+5+(3*s+1)/2 = 9+(3*s+1)/2+(a-4) by omega,pow_add]
  unfold prepared
  rw [Nat.mul_right_comm 825]
  exact Nat.mul_le_mul_right _ (constant_bits s)

def cost (k s : ℕ) := (k-s-3)^2/4+5+(3*s+1)/2

/-- Balanced choice of width for any admissible number s of stages. -/
theorem balanced (k s : ℕ) (lo : s+10 ≤ k) (hi : k ≤ 6*2^s+s+5) :
    ∃ (A : Team) (P : Phases), A.size = k ∧ Distinct A P ∧ 2^cost k s ≤ P.L := by
  let n := k-s-3
  let a := n-n/2
  have big : 7 ≤ n := by unfold n; omega
  have ha : 4 ≤ a := by unfold a; omega
  have upper : a ≤ width s := by unfold width a n; omega
  have fits : a+4+s ≤ k := by unfold a n; omega
  have val : cost k s = a+5+(3*s+1)/2 + a*(k-(a+4+s)) := by
    change n^2/4+5+(3*s+1)/2 = _
    have e : n/2 = k-(a+4+s)+1 := by unfold a n; omega
    have formula : n^2/4 = a*(n/2) := by
      rw [←split_square,Nat.mul_comm]
    rw [formula,e,Nat.mul_succ]
    omega
  have bits : 2^cost k s ≤ bound s a k := by
    rw [val,pow_add,pow_mul]
    exact Nat.mul_le_mul (prepared_bits s a ha)
      (Nat.pow_le_pow_left (Nat.le_succ _) _)
  obtain ⟨A,P,sz,v,lb⟩ := scale s a k ha upper fits
  exact ⟨A,P,sz,v,bits.trans lb⟩

theorem gap {k : ℕ} (hk : 12 ≤ k) : Nat.log 2 k + 9 ≤ k := by
  have le := Nat.pow_log_le_self 2 (x:=k) (by omega)
  have low (t : ℕ) (big : 4 ≤ t) : t+9 ≤ 2^t := by
    induction t,big using Nat.le_induction with
    | base => decide
    | succ t _ ih =>
      rw [pow_succ]
      omega
  by_cases large : 4 ≤ Nat.log 2 k
  · exact (low _ large).trans le
  omega

def exponent (k : ℕ) := (k-Nat.log 2 k-2)^2/4+(3*Nat.log 2 k+8)/2

theorem strong_scale (k : ℕ) (hk : 12 ≤ k) :
    ∃ (A : Team) (P : Phases), A.size = k ∧ Distinct A P ∧ 2^exponent k ≤ P.L := by
  let s := Nat.log 2 k - 1
  have lo : 2 ≤ Nat.log 2 k :=
    Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have sm : s+10 ≤ k := by have := gap hk; unfold s; omega
  have hi : k ≤ 6*2^s+s+5 := by
    have e := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) k
    rw [show (Nat.log 2 k).succ = s+2 by unfold s; omega,pow_add] at e
    norm_num at e
    omega
  have form : exponent k = cost k s := by
    unfold exponent cost
    rw [show k-Nat.log 2 k-2 = k-s-3 by unfold s; omega]
    unfold s
    omega
  rw [form]
  exact balanced k s sm hi


/-- The explicit exponent, with no auxiliary parameters. -/
theorem quadratic_bound (k : ℕ) (hk : 12 ≤ k) :
    ∃ (A : Team) (t : ℕ), A.size = k ∧
      (∀ i j, i < j → j < A.size → A.p i ≠ A.p j) ∧ Lifetime A t ∧
      2^((k-Nat.log 2 k-2)^2/4+(3*Nat.log 2 k+8)/2) ≤ t+1 := by
  obtain ⟨A,P,sz,v,lb⟩ := strong_scale k hk
  refine ⟨A,_,sz,fun i j hi hj eq => (Nat.ne_of_lt hi) (v.disjoint i j (hi.trans hj) hj eq),v.toSystem.life,?_⟩
  unfold exponent at lb
  omega

theorem long_period (k : ℕ) (hk : 13 ≤ k) :
    ∃ A : Team, A.size = k ∧ (∃ d, Repeats A d) ∧
      ∀ d, Repeats A d →
        2^((k-1-Nat.log 2 (k-1)-2)^2/4+(3*Nat.log 2 (k-1)+8)/2) ≤ d := by
  obtain ⟨A,P,sz,v,lb⟩ := strong_scale (k-1) (by omega)
  refine ⟨atScale A P,?_,v.period.1,?_⟩
  · change A.size+1 = k
    omega
  intro d cover
  exact lb.trans (v.period.2 d cover)

#print axioms Growth.Strong.balanced
#print axioms Growth.Strong.quadratic_bound
#print axioms Growth.Strong.long_period

end
end Growth.Strong

