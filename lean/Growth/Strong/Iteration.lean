import Growth.Strong.Base

/-! # Iterating the sixteen-phase system -/

namespace Growth.Strong
noncomputable section

structure Rich (P : Phases) (a : ℕ) : Prop where
  three : Available P 3
  powers : ∀ j : ℕ, 1 ≤ j → j ≤ a → Available P (2^j)

/-- At capacity a we can insert d new binary digits, 0 ≤ d ≤ a−1. -/
theorem Rich.batch {A : Team} {P : Phases} {a : ℕ}
    (r : Rich P a) (S : Distinct A P) (d : ℕ) (h : d+1 ≤ a) :
    ∃ (B : Team) (Q : Phases), B.size = A.size+d+1 ∧ Distinct B Q ∧
      Q.L = P.L*(3*2^d+1) ∧ (∀ j, 1 ≤ j → j ≤ a+d → Available Q (2^j)) ∧
      (2 ≤ d → Rich Q (a+d)) := by
  have others (i : ℕ) (hi : i < d) : ∃ c, Available P c ∧
      (3+1)*2^i ≤ c ∧ c < (2*3-1)*2^i := by
    have able := r.powers (2+i) (by omega) (by omega)
    rw [pow_add] at able
    have pos : 0 < (2:ℕ)^i := by positivity
    exact ⟨_,able,by norm_num,by norm_num⟩
  obtain ⟨B,sz,s⟩ := expand S d 3 (by decide) r.three others
  let Q := (block d).interval 3 (by decide)
  have mem : ∀ x, Q.mem x ↔ x < 2^d := fun _ => Iff.rfl
  have powers : ∀ j, 1 ≤ j → j ≤ a+d → Available (P.mul Q) (2^j) := by
    intro j one le
    by_cases jd : j ≤ d
    · have two : 2 ≤ (2:ℕ)^j := by simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) one
      exact (avail_binary mem one jd).high P two
    have e := (r.powers (j-d) (by omega) (by omega)).times Q mem
    rwa [←pow_add,Nat.sub_add_cancel (by omega : d ≤ j)] at e
  refine ⟨B,P.mul Q,sz,s,rfl,powers,fun hd => ⟨?_,powers⟩⟩
  exact avail_three (r.three.positive_range (by decide)) mem hd

theorem initial_rich : Rich phases 4 := by
  have mem : ∀ x, phases.mem x ↔ x < 2^4 := fun _ => Iff.rfl
  refine ⟨?_,fun j lo hi => avail_binary mem lo hi⟩
  exact ⟨intervalSteps phases mem 6 3 (by decide) (by decide) (by decide) (by decide)⟩

def width (s : ℕ) := 3*2^s+1
def prepared (a t : ℕ) := 825*2^(a-4)*3^t

theorem width_base (s : ℕ) : 4 ≤ width s := by
  have pos : 0 < (2:ℕ)^s := by positivity
  unfold width
  omega

theorem width_next (s : ℕ) : width (s+1) = width s + (width s-1) := by
  simp only [width,pow_succ]
  omega

theorem extend_scale {a d v t : ℕ} (ha : 4 ≤ a) (hv : prepared a t ≤ v) :
    prepared (a+d) (t+1) ≤ v*(3*2^d+1) := by
  have e : prepared (a+d) (t+1) = prepared a t*(3*2^d) := by
    unfold prepared
    rw [show a+d-4 = a-4+d by omega,pow_add,pow_succ]
    ring
  rw [e]
  exact Nat.mul_le_mul hv (Nat.le_succ _)

theorem full (s : ℕ) :
    ∃ (A : Team) (P : Phases), A.size = width s+4+s ∧
      Distinct A P ∧ Rich P (width s) ∧ prepared (width s) s ≤ P.L := by
  induction s with
  | zero => exact ⟨agents,phases,rfl,base_distinct,initial_rich,by decide⟩
  | succ s ih =>
    obtain ⟨A,P,sz,u,r,l⟩ := ih
    have w := width_base s
    obtain ⟨B,Q,sz',u',l',_,r'⟩ := r.batch u (width s-1) (by omega)
    rw [width_next]
    refine ⟨B,Q,by omega,u',r' (by omega),?_⟩
    rw [l']
    exact extend_scale w l

theorem stage (s a : ℕ) (ha : 4 ≤ a) (hs : a ≤ width s) :
    ∃ (A : Team) (P : Phases) (t : ℕ), t ≤ s ∧ A.size = a+4+t ∧
      Distinct A P ∧ Available P (2^a) ∧ prepared a t ≤ P.L := by
  induction s with
  | zero =>
    have w : width 0 = 4 := rfl
    have k : a = width 0 := by omega
    subst a
    obtain ⟨A,P,sz,u,r,l⟩ := full 0
    exact ⟨A,P,0,le_rfl,sz,u,r.powers _ (by omega) le_rfl,l⟩
  | succ s ih =>
    by_cases old : a ≤ width s
    · obtain ⟨A,P,t,b,sz,u,r,l⟩ := ih old
      exact ⟨A,P,t,by omega,sz,u,r,l⟩
    rw [width_next] at hs
    have w := width_base s
    obtain ⟨A,P,sz,u,r,l⟩ := full s
    obtain ⟨B,Q,sz',u',l',v,_⟩ := r.batch u (a-width s) (by omega)
    have eq : width s+(a-width s) = a := by omega
    have lb := extend_scale (d:=a-width s) w l
    rw [eq] at lb v
    exact ⟨B,Q,s+1,le_rfl,by omega,u',v _ (by omega) le_rfl,by rw [l']; exact lb⟩

def bound (s a k : ℕ) : ℕ :=
  prepared a s * (2^a+1)^(k-(a+4+s))

theorem scale (s a k : ℕ) (ha : 4 ≤ a) (hs : a ≤ width s) (hk : a+4+s ≤ k) :
    ∃ (A : Team) (P : Phases), A.size = k ∧ Distinct A P ∧ bound s a k ≤ P.L := by
  obtain ⟨A,P,t,b,sz,u,r,l⟩ := stage s a ha hs
  have big : 3 ≤ (2:ℕ)^a := by
    have p := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ha
    norm_num at p
    omega
  obtain ⟨B,Q,sz',l',v,_⟩ := amplify u r big (k-A.size)
  have part : prepared a s = prepared a t * 3^(s-t) := by
    unfold prepared
    rw [Nat.mul_assoc _ (3^t),←pow_add,Nat.add_sub_of_le b]
  have lb : bound s a k ≤ Q.L := by
    rw [l',show k-A.size = (s-t)+(k-(a+4+s)) by omega,pow_add,←Nat.mul_assoc]
    unfold bound
    rw [part]
    exact Nat.mul_le_mul (Nat.mul_le_mul l
      (Nat.pow_le_pow_left (by omega : 3 ≤ (2:ℕ)^a+1) _)) le_rfl
  exact ⟨B,Q,by omega,v,lb⟩

theorem parametric_bound (s a k : ℕ) (ha : 4 ≤ a) (hs : a ≤ 3*2^s+1)
    (hk : a+4+s ≤ k) :
    ∃ (A : Team) (t : ℕ), A.size = k ∧
      (∀ i j, i < k → j < k → A.p i = A.p j → i=j) ∧ Lifetime A t ∧
      825*2^(a-4)*3^s*(2^a+1)^(k-(a+4+s)) ≤ t+1 := by
  obtain ⟨B,Q,sz,v,lb⟩ := scale s a k ha hs hk
  unfold bound prepared at lb
  exact ⟨B,_,sz,fun i j hi hj => v.disjoint i j (by omega) (by omega),v.toSystem.life,by omega⟩

#print axioms Growth.Strong.parametric_bound

end
end Growth.Strong
