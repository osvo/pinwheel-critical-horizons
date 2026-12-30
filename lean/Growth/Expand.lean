import Growth.Distinct

namespace Growth

noncomputable section


/-- An ordinary expansion starting with a phase alphabet. Only
capacities on the d+1 actual labels require witnesses. -/
theorem expand {A : Team} {P : Phases} (S : Distinct A P) (d m : ℕ)
    (hm : 3 ≤ m) (critical : Available P m)
    (others : ∀ i < d, ∃ c, Available P c ∧
      (m+1)*2^i ≤ c ∧ c < (2*m-1)*2^i) :
    ∃ B : Team, B.size = A.size+d+1 ∧
      Distinct B (P.mul ((block d).interval m hm)) := by
  have sel (i : ℕ) : ∃ c, Available P c ∧
      (i<d → (m+1)*2^i ≤ c ∧ c < (2*m-1)*2^i) := by
    by_cases h : i < d
    · obtain ⟨c,x,y⟩ := others i h
      exact ⟨c,x,fun _ => y⟩
    exact ⟨m,critical,fun e => (h e).elim⟩
  choose c hc hs using sel
  let r : ℕ → ℕ := fun i => if i=0 then m else c (i-1)
  have hr (i : ℕ) : Nonempty (Steps P (r i)) := by
    unfold r
    split
    · exact critical
    exact hc _
  have H : (block d).Bounds m r := by
    refine ⟨hm,rfl,?_,?_⟩ <;> intro i hi ne <;> change i < d+1 at hi
    · cases i with
      | zero => contradiction
      | succ i => exact (hs i (by omega)).1
    cases i with
    | zero => contradiction
    | succ i => exact (hs i (by omega)).2
  let t := fun i => Classical.choice (hr i)
  exact ⟨_,Nat.add_assoc A.size d 1 |>.symm,S.more H t⟩

def mass (a : ℕ) : ℕ := 7*2^a

theorem mass_add (a d : ℕ) : mass (a+d) = mass a*2^d := by
  unfold mass
  rw [pow_add,Nat.mul_assoc]

structure Ready (P : Phases) (a : ℕ) : Prop where
  three : Available P 3
  powers : ∀ j : ℕ, 1 ≤ j → j ≤ a → Available P (2^j)
  all : Available P (mass a)

/-- At capacity a we can insert d new binary digits, 0 ≤ d ≤ a−1. -/
theorem Ready.batch {A : Team} {P : Phases} {a : ℕ}
    (r : Ready P a) (S : Distinct A P) (d : ℕ) (h : d+1 ≤ a) :
    ∃ (B : Team) (Q : Phases), B.size = A.size+d+1 ∧ Distinct B Q ∧
      Q.L = P.L*(3*2^d+1) ∧ Available Q (mass (a+d)) ∧
      (2 ≤ d → Ready Q (a+d)) := by
  have others (i : ℕ) (hi : i < d) : ∃ c, Available P c ∧
      (3+1)*2^i ≤ c ∧ c < (2*3-1)*2^i := by
    have able := r.powers (2+i) (by omega) (by omega)
    rw [pow_add] at able
    have pos : 0 < (2:ℕ)^i := by positivity
    exact ⟨_,able,by norm_num,by norm_num⟩
  obtain ⟨B,sz,s⟩ := expand S d 3 (by decide) r.three others
  let Q := (block d).interval 3 (by decide)
  have mem : ∀ x, Q.mem x ↔ x < 2^d := fun _ => Iff.rfl
  have all : Available (P.mul Q) (mass (a+d)) := by
    rw [mass_add]
    exact r.all.times Q mem
  refine ⟨B,P.mul Q,sz,s,rfl,all,fun hd => ⟨avail_three (r.three.positive_range (by decide)) mem hd,?_,all⟩⟩
  intro j one le
  by_cases jd : j ≤ d
  · have two : 2 ≤ (2:ℕ)^j := by simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) one
    exact (avail_binary mem one jd).high P two
  have e := (r.powers (j-d) (by omega) (by omega)).times Q mem
  rwa [←pow_add,Nat.sub_add_cancel (by omega : d ≤ j)] at e

/-- At depth zero the only new label has compressed period one.
The phase alphabet survives intact. -/
theorem amplify {A : Team} {P : Phases} {c : ℕ} (S : Distinct A P)
    (cap : Available P c) (hc : 3 ≤ c) (s : ℕ) :
    ∃ (B : Team) (Q : Phases), B.size = A.size+s ∧ Q.L = P.L*(c+1)^s ∧ Distinct B Q ∧ Available Q c := by
  induction s with
  | zero => exact ⟨A,P,rfl,by simp,S,cap⟩
  | succ s ih =>
    obtain ⟨B,Q,sb,l,t,v⟩ := ih
    obtain ⟨C,sz,g⟩ := expand t 0 c hc v (fun i hi => (Nat.not_lt_zero _ hi).elim)
    let W := (block 0).interval c hc
    refine ⟨C,Q.mul W,by omega,?_,g,?_⟩
    · change Q.L*(c*1+1) = _
      rw [l,pow_succ,Nat.mul_one,Nat.mul_assoc]
    have a : Available (Q.mul W) (c*1) := v.times W (M:=1) (fun _ => Iff.rfl)
    simpa using a

end
end Growth

