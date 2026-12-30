import Growth.Bootstrap

namespace Growth

noncomputable section


def width (s : ℕ) : ℕ := 2*2^s+1

def initialLength (a : ℕ) : ℕ := 4375*2^(a-3)

theorem width_base (s : ℕ) : 3 ≤ width s := by
  have pos : 0 < (2:ℕ)^s := by positivity
  unfold width
  omega

theorem width_next (s : ℕ) : width (s+1) = width s + (width s - 1) := by
  simp only [width,pow_succ]
  omega

theorem length_grow {a d v : ℕ} (ha : 3 ≤ a) (hv : initialLength a ≤ v) :
    initialLength (a+d) ≤ v*(3*2^d+1) := by
  have e : initialLength (a+d) = initialLength a*2^d := by
    unfold initialLength
    rw [show a+d-3 = a-3+d by omega,pow_add]
    simp only [Nat.mul_assoc]
  rw [e]
  exact Nat.mul_le_mul hv (by omega)

theorem Start.full (h : Start) (s : ℕ) :
    ∃ (A : Team) (P : Phases), A.size = width s+8+s ∧
      Distinct A P ∧ Ready P (width s) ∧ initialLength (width s) ≤ P.L := by
  induction s with
  | zero =>
    obtain ⟨A,P,sz,u,r,l⟩ := h
    exact ⟨A,P,sz,u,r,l.ge⟩
  | succ s ih =>
    obtain ⟨A,P,sz,u,r,l⟩ := ih
    have w := width_base s
    obtain ⟨B,Q,sz',u',l',_,r'⟩ := r.batch u (width s-1) (by omega)
    rw [width_next]
    refine ⟨B,Q,by omega,u',r' (by omega),?_⟩
    rw [l']
    exact length_grow w l

theorem Start.stage (h : Start) (s a : ℕ) (ha : 3 ≤ a) (hs : a ≤ width s) :
    ∃ (A : Team) (P : Phases), A.size ≤ a+8+s ∧
      Distinct A P ∧ Available P (mass a) ∧ initialLength a ≤ P.L := by
  induction s with
  | zero =>
    have w : width 0 = 3 := rfl
    have k : a = width 0 := by omega
    subst a
    obtain ⟨A,P,sz,u,r,l⟩ := h.full 0
    exact ⟨A,P,sz.le,u,r.all,l⟩
  | succ s ih =>
    by_cases old : a ≤ width s
    · obtain ⟨A,P,sz,u,r,l⟩ := ih old
      exact ⟨A,P,by omega,u,r,l⟩
    rw [width_next] at hs
    have w := width_base s
    obtain ⟨A,P,sz,u,r,l⟩ := h.full s
    obtain ⟨B,Q,sz',u',l',v,_⟩ := r.batch u (a-width s) (by omega)
    have eq : width s+(a-width s) = a := by omega
    have lb := length_grow (d:=a-width s) w l
    rw [eq] at lb v
    exact ⟨B,Q,by omega,u',v,by rw [l']; exact lb⟩

/-- An explicit lower bound for the first impossible horizon of an
unschedulable k-agent instance. The upper and lower halves of the
exact lifetime of the very same instance are both part of the result. -/
def lowerBound (s a k : ℕ) : ℕ :=
  initialLength a * (mass a+1)^(k-(a+8+s))

def Witness (k n : ℕ) : Prop :=
  ∃ (A : Team) (t : ℕ), A.size = k ∧ (∀ i j, i < k → j < k → A.p i = A.p j → i=j) ∧
    Lifetime A t ∧ n ≤ t+1

theorem Start.scale (h : Start) (s a k : ℕ) (ha : 3 ≤ a) (hs : a ≤ width s)
    (hk : a+8+s ≤ k) :
    ∃ (A : Team) (P : Phases), A.size = k ∧ Distinct A P ∧ lowerBound s a k ≤ P.L := by
  obtain ⟨A,P,sz,u,r,l⟩ := h.stage s a ha hs
  have big : 3 ≤ mass a := by
    have pp : 0 < (2:ℕ)^a := by positivity
    unfold mass
    omega
  obtain ⟨B,Q,sz',l',v,_⟩ := amplify u r big (k-A.size)
  have power : (mass a+1)^(k-(a+8+s)) ≤ (mass a+1)^(k-A.size) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have lb : lowerBound s a k ≤ Q.L := by
    rw [l']
    exact Nat.mul_le_mul l power
  exact ⟨B,Q,by omega,v,lb⟩

theorem Start.witness (h : Start) (s a k : ℕ) (ha : 3 ≤ a) (hs : a ≤ width s)
    (hk : a+8+s ≤ k) : Witness k (lowerBound s a k) := by
  obtain ⟨B,Q,sz,v,lb⟩ := h.scale s a k ha hs hk
  exact ⟨B,_,sz,fun i j hi hj => v.disjoint i j (by omega) (by omega),v.toSystem.life,by omega⟩

#print axioms Growth.Start.witness

end
end Growth
