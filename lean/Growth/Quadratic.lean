import Growth.Iteration
import Mathlib.Data.Nat.Log

namespace Growth

noncomputable section

theorem length_bits (a : ℕ) (ha : 3 ≤ a) :
    2^(a+9) ≤ initialLength a := by
  have bound : (2:ℕ)^12 ≤ 4375 := by decide
  unfold initialLength
  rw [show a+9 = 12+(a-3) by omega,pow_add]
  exact Nat.mul_le_mul_right _ bound

theorem mass_bits (a : ℕ) : 2^(a+2) ≤ mass a+1 := by
  unfold mass
  rw [pow_add,Nat.mul_comm]
  have : (2:ℕ)^2 ≤ 7 := by decide
  exact (Nat.mul_le_mul_right _ this).trans (Nat.le_succ _)

theorem gap_log {k : ℕ} (hk : 18 ≤ k) : Nat.log 2 k + 14 ≤ k := by
  have le := Nat.pow_log_le_self 2 (x:=k) (by omega)
  have low (t : ℕ) (big : 5 ≤ t) : t+14 ≤ 2^t := by
    induction t,big using Nat.le_induction with
    | base => decide
    | succ t _ ih =>
      rw [pow_succ]
      omega
  by_cases six : 5 ≤ Nat.log 2 k
  · exact (low _ six).trans le
  omega

theorem split_square (n : ℕ) : n/2 * (n-n/2) = n^2/4 := by
  have e : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  rcases e with h|h
  · have x : n-n/2 = n/2 := by omega
    have v : n^2 = 4*(n/2*(n/2)) :=
      calc
        n^2 = (2*(n/2))^2 := congrArg (· ^ 2) h
        _ = _ := by ring
    rw [x,v]
    omega
  have x : n-n/2 = n/2+1 := by omega
  have v : n^2 = 4*(n/2*(n/2+1))+1 :=
    calc
      n^2 = (2*(n/2)+1)^2 := congrArg (· ^ 2) h
      _ = _ := by ring
  rw [x,v]
  omega

def exponent (k : ℕ) : ℕ := (k-Nat.log 2 k-4)^2/4+7

theorem Start.quadratic_scale (h : Start) (k : ℕ) (hk : 18 ≤ k) :
    ∃ (A : Team) (P : Phases), A.size = k ∧ Distinct A P ∧ 2^exponent k ≤ P.L := by
  let n := k-Nat.log 2 k-4
  let a := n/2-2
  let s := Nat.log 2 k-1
  have gap := gap_log hk
  have big : 10 ≤ n := by unfold n; omega
  have lo : 2 ≤ Nat.log 2 k :=
    Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have count : a+8+s ≤ k := by unfold a s n; omega
  have hi : a ≤ width s := by
    have e := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) k
    rw [show (Nat.log 2 k).succ = s+2 by unfold s; omega,pow_add] at e
    unfold width a n
    norm_num at e
    omega
  have ha : 3 ≤ a := by unfold a; omega
  have val : exponent k = (a+9)+(a+2)*(k-(a+8+s)) := by
    change n^2/4+7 = _
    have x : n/2 = a+2 := by unfold a; omega
    have sub : n-n/2 = (k-(a+8+s))+1 := by unfold s a n; omega
    rw [←split_square,sub,x,Nat.mul_succ]
    omega
  have enough : 2^exponent k ≤ lowerBound s a k := by
    rw [val,pow_add,pow_mul]
    exact Nat.mul_le_mul (length_bits a ha)
      (Nat.pow_le_pow_left (mass_bits a) _)
  obtain ⟨A,P,sz,v,lb⟩ := h.scale s a k ha hi count
  exact ⟨A,P,sz,v,enough.trans lb⟩

theorem Start.quadratic (h : Start) (k : ℕ) (hk : 18 ≤ k) :
    Witness k (2^exponent k) := by
  obtain ⟨A,P,sz,v,lb⟩ := h.quadratic_scale k hk
  exact ⟨A,_,sz,fun i j hi hj => v.disjoint i j (by omega) (by omega),v.toSystem.life,by omega⟩

#print axioms Growth.Start.quadratic

end
end Growth
