import Growth.Composition

namespace Growth

noncomputable section


/-- The phase alphabet furnishes r successive uses with increment e
and admits a rank proof excluding r+1 such uses. -/
structure Steps (P : Phases) (r : ℕ) where
  e : ℕ
  pos : 0 < e
  room : e + P.R ≤ P.L
  rank : ℕ → ℕ
  code : ℕ → ℕ
  small : ∀ x, P.mem x → rank x < r
  encode : ∀ j < r, P.mem (code j)
  up : ∀ x y, P.mem x → P.mem y → x+e ≤ y → rank x < rank y
  down : ∀ i j, i < j → j < r → code i+e ≤ code j

/-- Ranks must increase on tight adjacencies. They need not be consecutive. -/
structure CFit (A : Team) (r : ℕ → ℕ) (x : Grid) (h : ℕ) (w u : ℕ → ℕ) : Prop
    extends Fit A x h w where
  count : ∀ i, x.busy h i → u i < r (w i)
  tight : ∀ i j, x.busy h i → x.busy h j → w i = w j →
    i+A.p (w i) = j → u i < u j

structure CSystem (A : Team) (r : ℕ → ℕ) (Q : Phases) : Prop where
  upper : ∀ {z h g u}, CFit A r z h g u → ∃ f, Q.all f ∧ Upper Q z h f
  lower : ∀ f, Q.all f → ∀ h, ∃ z g u, Exact Q z f ∧ CFit A r z h g u

def translate (P : Phases) (A : Team) {r : ℕ → ℕ}
    (t : ∀ i, Steps P (r i)) : Team where
  size := A.size
  p i := P.L*A.p i + (t i).e
  pos i _ := by have := (t i).pos; omega

theorem CSystem.model {A : Team} {r : ℕ → ℕ} {P Q : Phases}
    (S : CSystem A r Q) (t : ∀ i, Steps P (r i)) : Model P (translate P A t) Q := by
  constructor
  · intro z h g a l
    have level (i j) (hi : z.busy h i) (hj : z.busy h j)
        (ij : i < j) (same : g i = g j) :
        P.L*A.p (g i) + (t (g i)).e + a i ≤ P.L*(j-i)+a j :=
      l.apart _ _ hi hj ij same
    apply S.upper (g:=g) (u:=fun i => (t (g i)).rank (a i))
    refine ⟨⟨l.label,?_⟩,fun i _ => (t (g i)).small _ (l.phases i),?_⟩
    · intro i j hi hj ij same
      have c := level i j hi hj ij same
      by_contra! bad
      have k := Nat.mul_le_mul_left P.L (show (j-i)+1 ≤ A.p (g i) by omega)
      rw [Nat.mul_succ] at k
      have b := P.bound _ (l.phases j)
      have d := P.room
      omega
    intro i j hi hj same de
    have p := A.pos _ (show g i < A.size from l.label _ hi)
    have c := level i j hi hj (by omega) same
    rw [show j-i = A.p (g i) by omega] at c
    rw [←same]
    exact (t (g i)).up _ _ (l.phases i) (l.phases j) (by omega)
  intro f hf h
  obtain ⟨z,g,u,e,l⟩ := S.lower f hf h
  classical
  let a := fun i => if z.busy h i then (t (g i)).code (u i) else 0
  have ha : P.all a := by
    intro i
    unfold a
    split
    · exact (t _).encode _ (l.count _ (by assumption))
    exact P.zero
  refine ⟨z,g,a,e,ha,l.label,?_⟩
  intro i j hi hj ij same
  have p := l.apart i j hi hj ij same
  change P.L*A.p (g i) + (t (g i)).e + a i ≤ _
  rcases eq_or_lt_of_le p with he|hl
  · have less := l.tight _ _ hi hj same he
    have last := l.count _ hj
    rw [←same] at last
    have b := (t (g i)).down _ _ less last
    unfold a
    rw [if_pos hi,if_pos hj,←same,show j-i = A.p (g i) by omega]
    omega
  have c := Nat.mul_le_mul_left P.L (show A.p (g i)+1 ≤ j-i by omega)
  rw [Nat.mul_succ] at c
  have b := (t (g i)).room
  have v := P.bound _ (ha i)
  omega

theorem System.addCaps {A B : Team} {r : ℕ → ℕ} {P Q : Phases}
    (S : System A P) (V : CSystem B r Q) (t : ∀ i, Steps P (r i)) :
    System (A.join (translate P B t)) (P.mul Q) :=
  S.mix (V.model t)

end
end Growth

