import Growth.Basic

namespace Growth

noncomputable section

def Phases.mul (P Q : Phases) : Phases where
  L := P.L * Q.L
  R := P.R + P.L*Q.R
  mem t := ∃ a b, P.mem a ∧ Q.mem b ∧ t = a + P.L*b
  zero := ⟨0,0,P.zero,Q.zero,by simp⟩
  last := ⟨P.R,Q.R,P.last,Q.last,rfl⟩
  bound _ h := by
    obtain ⟨a,b,ha,hb,rfl⟩ := h
    exact Nat.add_le_add (P.bound _ ha) (Nat.mul_le_mul_left P.L (Q.bound _ hb))
  room := by
    have a := P.room
    have b := Nat.mul_le_mul_left P.L Q.room
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm P.L] at b
    omega

def Team.join (A B : Team) : Team where
  size := A.size+B.size
  p i := if i < A.size then A.p i else B.p (i-A.size)
  pos := by
    intro i hi
    split
    · exact A.pos i (by omega)
    exact B.pos _ (by omega)

@[simp] theorem Team.join_left (A B : Team) {i} (hi : i < A.size) :
    (A.join B).p i = A.p i := if_pos hi

@[simp] theorem Team.join_right (A B : Team) (i) :
    (A.join B).p (A.size+i) = B.p i := by
  simp [Team.join]

/-- At a compressed distance j−i, the two endpoint phases control
the available physical separation. The second team already has its
physical periods in this definition. -/
structure Link (P : Phases) (B : Team) (z : Grid) (h : ℕ) (g a : ℕ → ℕ) : Prop where
  phases : P.all a
  label : ∀ i, z.busy h i → g i < B.size
  apart : ∀ i j, z.busy h i → z.busy h j → i < j → g i = g j →
    B.p (g i) + a i ≤ P.L*(j-i) + a j

structure Model (P : Phases) (B : Team) (Q : Phases) : Prop where
  upper : ∀ {z h g a}, Link P B z h g a → ∃ f, Q.all f ∧ Upper Q z h f
  lower : ∀ f, Q.all f → ∀ h, ∃ z g a, Exact Q z f ∧ Link P B z h g a

def Grid.comp (y z : Grid) : Grid where
  atSlot i := y (z i)
  zero := by simp
  inc := y.inc.comp z.inc

theorem Grid.spread (x : Grid) (E : ℕ → Prop) (s : ∀ i, E (x i)) :
    ∃ y z : Grid, (∀ i, x i = y (z i)) ∧ ∀ t, y.hole t ↔ E t := by
  have inf : (Set.ofPred E).Infinite := by
    apply (Set.infinite_range_of_injective x.inc.injective).mono
    rintro _ ⟨i,rfl⟩
    exact s i
  let y : Grid := ⟨Nat.nth E, Nat.nth_zero_of_zero (by simpa using s 0),
                      Nat.nth_strictMono inf⟩
  have range : ∀ t, y.hole t ↔ E t := by
    intro t
    change t ∈ Set.range (Nat.nth E) ↔ t ∈ Set.ofPred E
    rw [Nat.range_nth_of_infinite inf]
  choose z hz using fun i => (range _).mpr (s i)
  have zero : z 0 = 0 := y.inc.injective (by rw [hz]; simp)
  have inc : StrictMono z := by
    intro i j ij
    apply y.inc.lt_iff_lt.mp
    rw [hz,hz]
    exact x.inc ij
  exact ⟨y,⟨z,zero,inc⟩,fun i => (hz i).symm,range⟩

theorem project {A B : Team} {P : Phases} (S : System A P)
    {x : Grid} {h : ℕ} {w : ℕ → ℕ} (u : Fit (A.join B) x h w) :
    ∃ y z : Grid, ∃ f g, (∀ i, x i = y (z i)) ∧ Upper P y (z h) f ∧
      Link P B z h g f := by
  let E := fun t => x.hole t ∨ A.size ≤ w t
  obtain ⟨y,z,eq,range⟩ := x.spread E (fun i => .inl (x.here i))
  have low (t) (ht : y.busy (z h) t) : x.busy h t ∧ w t < A.size := by
    have no := mt (range t).mpr ht.2
    unfold E at no
    exact ⟨⟨by rw [eq]; exact ht.1,fun b => no (.inl b)⟩,
      Nat.lt_of_not_le (fun b => no (.inr b))⟩
  have orig : Fit A y (z h) w := by
    refine ⟨fun t ht => (low t ht).2,?_⟩
    intro i j hi hj ij e
    have v := u.apart _ _ (low i hi).1 (low j hj).1 ij e
    rwa [Team.join_left A B (low i hi).2] at v
  obtain ⟨f,hf,up⟩ := S.upper orig
  have high (i) (hi : z.busy h i) : x.busy h (y i) ∧ A.size ≤ w (y i) := by
    have no : ¬x.hole (y i) := by
      rintro ⟨j,hj⟩
      rw [eq] at hj
      exact hi.2 ⟨j,y.inc.injective hj⟩
    have b : y i < x h := by rw [eq]; exact y.inc hi.1
    exact ⟨⟨b,no⟩,((range _).mp (y.here i)).resolve_left no⟩
  let g := fun i => w (y i)-A.size
  have de (i) (hi : z.busy h i) : w (y i) = A.size + g i :=
    (Nat.add_sub_of_le (high i hi).2).symm
  refine ⟨y,z,f,g,eq,up,hf,?_,?_⟩
  · intro i hi
    have a := u.label _ (high i hi).1
    change w (y i) < A.size + B.size at a
    rw [de i hi] at a
    omega
  intro i j hi hj ij e
  have b := u.apart _ _ (high i hi).1 (high j hj).1 (y.inc ij)
    (by rw [de i hi,de j hj,e])
  rw [de i hi,Team.join_right] at b
  have c := up i j ij.le hj.1.le
  omega

theorem Grid.fill {z : Grid} {P : Phases} {a p : ℕ → ℕ}
    (ha : P.all a) (hp : P.all p) :
    ∃ f, P.all f ∧ (∀ i, f (z i) = p i) ∧ ∀ t, ¬z.hole t → f t = a t := by
  classical
  let f := fun t => if b : z.hole t then p b.choose else a t
  refine ⟨f,?_,?_,?_⟩
  · intro i
    unfold f
    split
    · exact hp _
    exact ha _
  · intro i
    dsimp [f]
    rw [dif_pos (z.here i)]
    exact congrArg p (z.inc.injective (z.here i).choose_spec)
  intro t ht
  exact dif_neg ht

theorem combine {A B : Team} {P : Phases}
    {y z : Grid} {h : ℕ} {f w g a : ℕ → ℕ}
    (e : Exact P y f) (wa : Fit A y (z h) w) (vb : Link P B z h g a)
    (low : ∀ t, ¬z.hole t → f t = a t) :
    ∃ v, Fit (A.join B) (y.comp z) h v := by
  classical
  let v := fun t => if b : y.hole t then A.size+g b.choose else w t
  have part (t) (ht : (y.comp z).busy h t) :
      (y.busy (z h) t ∧ v t = w t ∧ w t < A.size) ∨
      ∃ i, z.busy h i ∧ y i = t ∧ v t = A.size + g i := by
    have u : t < y (z h) := ht.1
    by_cases b : y.hole t
    · right
      obtain ⟨i,rfl⟩ := b
      refine ⟨i,⟨y.inc.lt_iff_lt.mp u,?_⟩,rfl,?_⟩
      · rintro ⟨j,hj⟩
        exact ht.2 ⟨j,congrArg y.atSlot hj⟩
      unfold v
      rw [dif_pos (y.here i),y.inc.injective (y.here i).choose_spec]
    exact .inl ⟨⟨u,b⟩,dif_neg b,wa.label _ ⟨u,b⟩⟩
  refine ⟨v,?_,?_⟩
  · intro t ht
    change v t < A.size+B.size
    rcases part t ht with ⟨_,eq,b⟩|⟨i,hi,_,eq⟩
    · omega
    have := vb.label i hi
    omega
  intro s t hs ht st same
  rcases part s hs with ⟨bs,vs,ws⟩|⟨i,hi,rfl,vi⟩ <;>
    rcases part t ht with ⟨bt,vt,wt⟩|⟨j,hj,rfl,vj⟩
  · rw [vs,Team.join_left _ _ ws]
    exact wa.apart _ _ bs bt st (by omega)
  · omega
  · omega
  have ij := y.inc.lt_iff_lt.mp st
  have u := vb.apart i j hi hj ij (by omega)
  have d := e.diff i j ij.le
  rw [low i hi.2,low j hj.2] at d
  rw [vi,Team.join_right]
  omega

theorem System.mix {A B : Team} {P Q : Phases} (S : System A P)
    (V : Model P B Q) : System (A.join B) (P.mul Q) := by
  constructor
  · intro x h w hw
    obtain ⟨y,z,f,g,eq,uy,l⟩ := project S hw
    obtain ⟨q,hq,uz⟩ := V.upper l
    refine ⟨fun i => f (z i)+P.L*q i,fun i => ⟨_,_,l.phases _,hq i,rfl⟩,?_⟩
    intro i j ij jh
    have w₁ := uy (z i) (z j) (z.inc.monotone ij) (z.inc.monotone jh)
    have w₂ := Nat.mul_le_mul_left P.L (uz i j ij jh)
    have e : P.L*(z j-z i) + P.L*z i = P.L*z j := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (z.inc.monotone ij)]
    simp only [Nat.mul_add] at w₂
    change x j + (f (z i)+P.L*q i) ≤ x i + P.L*Q.L*(j-i) + (f (z j)+P.L*q j)
    rw [eq,eq, Nat.mul_assoc P.L Q.L]
    omega
  intro f hf h
  change ∀ i, ∃ a b, P.mem a ∧ Q.mem b ∧ f i = a + P.L*b at hf
  choose p q hp hq eq using hf
  obtain ⟨z,g,a,ez,v⟩ := V.lower q hq h
  obtain ⟨u,hu,up,lo⟩ := Grid.fill (z:=z) v.phases hp
  obtain ⟨y,w,ey,wa⟩ := S.lower u hu (z h)
  obtain ⟨b,hb⟩ := combine ey wa v lo
  refine ⟨y.comp z,b,?_,hb⟩
  intro i
  have e := ey (z i)
  have a₀ : u 0 = p 0 := by simpa using up 0
  rw [a₀,up] at e
  have d := congrArg (P.L * ·) (ez i)
  simp only [Nat.mul_add] at d
  change y (z i)+f 0 = P.L*Q.L*i+f i
  rw [eq,eq,Nat.mul_assoc P.L Q.L]
  omega

/-- The unrestricted tensor case. Distances greater than or equal to
the target minimum suffice, independently of both endpoint phases. -/
def adjust (P : Phases) (A : Team) : Team where
  size := A.size
  p i := P.L*(A.p i - 1) + P.R + 1
  pos _ _ := Nat.succ_pos _

theorem System.tensorModel {A : Team} {Q : Phases} (S : System A Q)
    (P : Phases) : Model P (adjust P A) Q := by
  constructor
  · intro z h g a l
    apply S.upper (w:=g)
    refine ⟨l.label,?_⟩
    intro i j hi hj ij same
    have d := l.apart i j hi hj ij same
    change P.L*(A.p (g i) - 1) + P.R + 1 + a i ≤ _ at d
    have u := P.bound _ (l.phases j)
    by_contra! bad
    have := Nat.mul_le_mul_left P.L (show j-i ≤ A.p (g i)-1 by omega)
    omega
  intro f hf h
  obtain ⟨z,g,e,a⟩ := S.lower f hf h
  refine ⟨z,g,fun _ => 0,e,fun _ => P.zero,a.label,?_⟩
  intro i j hi hj ij same
  have d := a.apart _ _ hi hj ij same
  have c := A.pos _ (a.label i hi)
  have le := Nat.mul_le_mul_left P.L (show (A.p (g i)-1)+1 ≤ j-i by omega)
  rw [Nat.mul_succ] at le
  change P.L*(A.p (g i) - 1) + P.R + 1 + 0 ≤ _
  have r := P.room
  omega

theorem System.tensor {A B : Team} {P Q : Phases} (S : System A P)
    (T : System B Q) : System (A.join (adjust P B)) (P.mul Q) :=
  S.mix (T.tensorModel P)

end
end Growth

