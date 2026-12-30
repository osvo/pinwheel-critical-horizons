import Growth.Deficit

namespace Growth

noncomputable section

open Finset

/-- Maximum excess over a preceding string of hole intervals. -/
theorem potential {z : Grid} {h K D : ℕ}
    (bound : ∀ i j, i ≤ j → j ≤ h → z j < z i + K*(j-i) + D)
    (pos : 0 < D) : ∃ f : ℕ → ℕ, (∀ i, f i < D) ∧
      ∀ i j, i ≤ j → j ≤ h → z j+f i ≤ z i+K*(j-i)+f j := by
  let excess := fun i k => z i - (z k+K*(i-k))
  let f := fun i => if i ≤ h then (range (i+1)).sup (excess i) else 0
  have maxed (i : ℕ) (hi : i ≤ h) : ∃ k ≤ i, f i = excess i k := by
    have ne : (range (i+1)).Nonempty := ⟨i,mem_range.mpr (by omega)⟩
    obtain ⟨k,hk,v⟩ := exists_mem_eq_sup _ ne (excess i)
    refine ⟨k,Nat.le_of_lt_succ (mem_range.mp hk),?_⟩
    unfold f
    rwa [if_pos hi]
  have top (k i : ℕ) (ki : k ≤ i) (hi : i ≤ h) : z i ≤ z k+K*(i-k)+f i := by
    have u : excess i k ≤ f i := by
      unfold f
      rw [if_pos hi]
      exact Finset.le_sup (f:=excess i) (mem_range.mpr (by omega))
    unfold excess at u
    omega
  refine ⟨f,?_,?_⟩
  · intro i
    by_cases hi : i ≤ h
    · obtain ⟨k,hk,v⟩ := maxed i hi
      have := bound _ _ hk hi
      unfold excess at v
      omega
    simp [f,hi,pos]
  intro i j ij jh
  by_cases zero : f i = 0
  · rw [zero,Nat.add_zero]
    exact top i j ij jh
  obtain ⟨k,hk,e⟩ := maxed i (ij.trans jh)
  have a := top k j (hk.trans ij) jh
  have ksum : K*(j-k) = K*(i-k) + K*(j-i) := by
    rw [← Nat.mul_add,show i-k+(j-i)=j-k by omega]
  rw [ksum] at a
  unfold excess at e
  omega

namespace Profile

variable {V : Profile} {m : ℕ} {r : ℕ → ℕ} {z : Grid} {h : ℕ}
  {w u : ℕ → ℕ}

theorem excess_bound (H : V.Bounds m r) (F : CFit V.base r z h w u)
    (a b : ℕ) (ab : a ≤ b) (bh : b ≤ h) :
    z b < z a + (m*V.D+1)*(b-a) + V.D := by
  generalize hw : b-a = n
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    have pos := V.pos
    by_contra! bad
    have c : V.Chain m z h a b := by
      refine ⟨H.large,bh,?_,?_⟩
      · intro l al lb
        have left := ih (l-a) (by omega) a l al (by omega) rfl
        have right := ih (b-(l+1)) (by omega) (l+1) b lb bh rfl
        have eq : (m*V.D+1)*(l-a) + (m*V.D+1)*(b-(l+1)) + (m*V.D+1) =
            (m*V.D+1)*n := by
          rw [←Nat.mul_add,←Nat.mul_succ,show (l-a+(b-(l+1))).succ = n by omega]
        have de : (m-1)*V.D + V.D = m*V.D := by
          rw [← Nat.succ_mul,show (m-1).succ = m by have := H.large; omega]
        omega
      · intro l al lb
        have left := ih (l-a) (by omega) a l al (by omega) rfl
        have right := ih (b-(l+1+1)) (by omega) (l+1+1) b lb bh rfl
        have eq : (m*V.D+1)*(l-a) + (m*V.D+1)*(b-(l+1+1)) + (m*V.D+1)*2 =
            (m*V.D+1)*n := by
          rw [←Nat.mul_add,←Nat.mul_add,show l-a+(b-(l+1+1))+2 = n by omega]
        have de : (2*m-1)*V.D + V.D = 2*(m*V.D) := by
          rw [← Nat.succ_mul,show (2*m-1).succ = 2*m by have := H.large; omega,
            Nat.mul_assoc]
        omega
    have d := c.deficit H F ab
    rw [hw] at d
    have de : z a+n+(n*m+1)*V.D = z a+(m*V.D+1)*n+V.D := by ring
    omega

theorem assembly (tile : V.Tile) (H : V.Bounds m r) :
    CSystem V.base r (V.interval m H.large) := by
  refine ⟨?_,lower tile H⟩
  intro z h w u F
  exact potential (excess_bound H F) V.pos

end Profile

theorem block_system {d m : ℕ} {r : ℕ → ℕ} (H : (block d).Bounds m r) :
    CSystem (block d).base r ((block d).interval m H.large) :=
  Profile.assembly (tiling d) H

#print axioms Growth.block_system

end
end Growth

