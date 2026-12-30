import Growth.Assembly

namespace Growth

noncomputable section


theorem Phases.small {P : Phases} {x : ℕ} (h : P.mem x) : x < P.L := by
  have := P.bound _ h
  have := P.room
  omega

theorem Phases.positive (P : Phases) : 0 < P.L := P.small P.zero

theorem split_cap {P Q : Phases} {x : ℕ} (h : (P.mul Q).mem x) :
    P.mem (x % P.L) ∧ Q.mem (x / P.L) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (P.small ha),
    Nat.add_mul_div_left _ _ P.positive,Nat.div_eq_of_lt (P.small ha),zero_add]
  exact ⟨ha,hb⟩

/-- A realizable separation in the high digit remains realizable
after adjoining all choices in the low digit. -/
def Steps.high {Q : Phases} {r : ℕ} (P : Phases) (s : Steps Q r)
    (two : 2 ≤ r) : Steps (P.mul Q) r where
  e := P.L*s.e
  pos := Nat.mul_pos P.positive s.pos
  room := by
    have a := s.down 0 1 (by decide) two
    have b := Q.bound _ (s.encode 1 two)
    have d : s.e+Q.R+1 ≤ Q.L := by have := Q.room; omega
    have u := Nat.mul_le_mul_left P.L d
    rw [Nat.mul_succ,Nat.mul_add] at u
    change P.L*s.e + (P.R+P.L*Q.R) ≤ P.L*Q.L
    have := P.room
    omega
  rank n := s.rank (n/P.L)
  code j := P.L*s.code j
  small x hx := s.small _ (split_cap hx).2
  encode j hj := ⟨0,_,P.zero,s.encode j hj,by simp⟩
  up := by
    intro x y hx hy h
    apply s.up _ _ (split_cap hx).2 (split_cap hy).2
    have a := Nat.div_le_div_right (c:=P.L) h
    rwa [Nat.add_mul_div_left _ _ P.positive] at a
  down := by
    intro i j ij jr
    rw [←Nat.mul_add]
    exact Nat.mul_le_mul_left _ (s.down i j ij jr)

/-- A contiguous high digit multiplies a capacity in the lower digits. -/
def Steps.times {P : Phases} {r M : ℕ} (s : Steps P r) (Q : Phases)
    (interval : ∀ x, Q.mem x ↔ x < M) : Steps (P.mul Q) (r*M) where
  e := s.e
  pos := s.pos
  room := by
    have le : Q.R+1 ≤ Q.L := by have := Q.room; omega
    have a := Nat.mul_le_mul_left P.L le
    rw [Nat.mul_succ] at a
    change s.e + (P.R+P.L*Q.R) ≤ P.L*Q.L
    have := s.room
    omega
  rank x := (x/P.L)*r+s.rank (x%P.L)
  code j := s.code (j%r) + P.L*(j/r)
  small := by
    intro x hx
    obtain ⟨low,high⟩ := split_cap hx
    have a := s.small _ low
    have b := Nat.mul_le_mul_right r ((interval _).mp high)
    rw [Nat.succ_mul,Nat.mul_comm M] at b
    omega
  encode := by
    intro j hj
    have pos : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (s.small _ P.zero)
    have b : j / r < M := by
      rw [Nat.div_lt_iff_lt_mul pos,Nat.mul_comm]
      exact hj
    exact ⟨_,_,s.encode _ (Nat.mod_lt _ pos),(interval _).mpr b,rfl⟩
  up := by
    intro x y hx hy h
    obtain ⟨ax,bx⟩ := split_cap hx
    obtain ⟨ay,by'⟩ := split_cap hy
    have comp := Nat.div_le_div_right (c:=P.L) (show x ≤ y by omega)
    rcases eq_or_lt_of_le comp with eq|lt
    · have d := Nat.mod_add_div x P.L
      have c := Nat.mod_add_div y P.L
      rw [eq] at d ⊢
      have a := s.up _ _ ax ay (by omega)
      omega
    have a := s.small _ ax
    have b := Nat.mul_le_mul_right r lt
    rw [Nat.succ_mul] at b
    omega
  down := by
    intro i j ij _
    have comp := Nat.div_le_div_right (c:=r) ij.le
    have p : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (s.small _ P.zero)
    rcases eq_or_lt_of_le comp with eq|lt
    · have d := Nat.mod_add_div i r
      have c := Nat.mod_add_div j r
      rw [eq] at d ⊢
      have a := s.down (i%r) (j%r) (by omega) (Nat.mod_lt _ p)
      omega
    have k := Nat.mul_le_mul_left P.L lt
    rw [Nat.mul_succ] at k
    have low := P.bound _ (s.encode _ (Nat.mod_lt i p))
    have l := s.room
    omega

/-- On the interval of M consecutive phases a step of size e has
capacity r exactly when (r−1)e < M ≤ r e. -/
def intervalSteps (P : Phases) {M : ℕ} (mem : ∀ x, P.mem x ↔ x < M)
    (e r : ℕ) (pos : 0 < e) (two : 2 ≤ r)
    (lo : (r-1)*e < M) (hi : M ≤ r*e) : Steps P r where
  e := e
  pos := pos
  room := by
    have k := Nat.mul_le_mul_right e (show 1 ≤ r-1 by omega)
    rw [Nat.one_mul] at k
    have b := P.bound e ((mem e).mpr (by omega))
    have := P.room
    omega
  rank x := x/e
  code i := i*e
  small x hx := (Nat.div_lt_iff_lt_mul pos).mpr (((mem x).mp hx).trans_le hi)
  encode i iLt := (mem _).mpr (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) lo)
  up _ _ _ _ gap := div_step pos gap
  down := by
    intro i j lt _
    have a := Nat.mul_le_mul_right e lt
    rwa [Nat.succ_mul] at a

def Available (P : Phases) (r : ℕ) : Prop := Nonempty (Steps P r)

theorem Available.high {Q : Phases} {r : ℕ} (P : Phases) (sr : Available Q r)
    (two : 2 ≤ r) : Available (P.mul Q) r := by
  obtain ⟨s⟩ := sr
  exact ⟨s.high P two⟩

theorem Available.times {P : Phases} {r M : ℕ} (sr : Available P r) (Q : Phases)
    (interval : ∀ x, Q.mem x ↔ x < M) : Available (P.mul Q) (r*M) := by
  obtain ⟨s⟩ := sr
  exact ⟨s.times Q interval⟩

theorem Available.nonzero {P : Phases} {r : ℕ} (s : Available P r) : 0 < r := by
  obtain ⟨t⟩ := s
  exact lt_of_le_of_lt (Nat.zero_le _) (t.small _ P.zero)

theorem avail_binary {Q : Phases} {d j : ℕ}
    (mem : ∀ x, Q.mem x ↔ x < 2^d) (hj : 1 ≤ j) (jd : j ≤ d) :
    Available Q (2^j) := by
  have b : 2 ≤ (2:ℕ)^j := by simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj
  have val : 2^j * 2^(d-j) = (2:ℕ)^d := by
    rw [←pow_add,Nat.add_sub_of_le jd]
  refine ⟨intervalSteps Q mem (2^(d-j)) _ (by positivity) b ?_ val.ge⟩
  have l := Nat.mul_lt_mul_of_pos_right (show (2:ℕ)^j-1 < 2^j by omega)
    (show 0 < (2:ℕ)^(d-j) by positivity)
  exact l.trans_eq val

theorem Available.positive_range {P : Phases} {r : ℕ}
    (s : Available P r) (two : 2 ≤ r) : 0 < P.R := by
  obtain ⟨t⟩ := s
  have x := t.down 0 1 (by decide) two
  have y := P.bound _ (t.encode 1 two)
  have := t.pos
  omega

/-- Even a top digit of size four provides capacity three. -/
theorem four_three {P Q : Phases} (rpos : 0 < P.R)
    (mem : ∀ x, Q.mem x ↔ x < 4) : Available (P.mul Q) 3 := by
  let c := fun j : ℕ => if j=0 then 0 else if j=1 then P.L+P.R else 3*P.L
  have top : Q.R = 3 := by
    have := (mem _).mp Q.last
    have := Q.bound 3 ((mem 3).mpr (by decide))
    omega
  let e := P.L+P.R
  have pos : 0 < e := by unfold e; omega
  have small : (P.mul Q).R < 3*e := by
    change P.R+P.L*Q.R < 3*(P.L+P.R)
    rw [top]
    omega
  refine ⟨⟨e,pos,?_,fun x => x/e,c,?_,?_,fun _ _ _ _ h => div_step pos h,?_⟩⟩
  · have r := (P.mul Q).room
    have ub : e ≤ (P.mul Q).R := by
      change P.L+P.R ≤ P.R+P.L*Q.R
      rw [top]
      omega
    omega
  · intro x hx
    exact (Nat.div_lt_iff_lt_mul pos).mpr (lt_of_le_of_lt ((P.mul Q).bound _ hx) small)
  · intro i hi
    interval_cases i
    · exact (P.mul Q).zero
    · exact ⟨P.R,1,P.last,(mem 1).mpr (by decide),by simp [c,Nat.add_comm]⟩
    · exact ⟨0,3,P.zero,(mem 3).mpr (by decide),by simp [c,Nat.mul_comm]⟩
  intro i j lt hj
  have r := P.room
  have hi : i < 2 := by omega
  interval_cases i <;> interval_cases j <;> simp [c,e] <;> omega

theorem avail_three {P Q : Phases} {d : ℕ} (rpos : 0 < P.R)
    (mem : ∀ x, Q.mem x ↔ x < 2^d) (hd : 2 ≤ d) :
    Available (P.mul Q) 3 := by
  by_cases b : d = 2
  · subst d
    exact four_three rpos mem
  have big : 8 ≤ (2:ℕ)^d :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 3 ≤ d by omega)
  have a : Available Q 3 :=
    ⟨intervalSteps Q mem ((2^d+2)/3) 3 (by omega) (by decide) (by omega) (by omega)⟩
  exact a.high P (by decide)

end
end Growth

