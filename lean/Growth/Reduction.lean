import Growth.Capacity

/-!
# Arbitrary additional labels

An ordinary period p is written L*b+e with 1 ≤ e ≤ L. In indices of
vacant slots it has spacing b and the cap is the separation number at e.
A spacing of zero permits every positive gap. A cap of one is exactly
the ordinary spacing b+1. These conventions avoid exceptional periods.
-/

namespace Growth
noncomputable section

namespace Phases

def base (P : Phases) (p : ℕ) := (p-1) / P.L

def offset (P : Phases) (p : ℕ) := (p-1) % P.L + 1

theorem identity (P : Phases) {p : ℕ} (hp : 0 < p) :
    P.L * P.base p + P.offset p = p := by
  have := Nat.div_add_mod (p-1) P.L
  unfold base offset
  omega

theorem offset_pos (P : Phases) (p : ℕ) : 0 < P.offset p := Nat.succ_pos _

theorem offset_le (P : Phases) (p : ℕ) : P.offset p ≤ P.L :=
  Nat.mod_lt _ (by have := P.room; omega)

theorem from_step (P : Phases) {p a c d : ℕ} (hp : 0 < p)
    (hc : P.mem c) (h : p + a ≤ P.L*d + c) :
    P.base p ≤ d ∧
      (P.base p = d → P.height (P.offset p) a < P.height (P.offset p) c) := by
  have u := P.identity hp
  have v := P.offset_pos p
  constructor
  · by_contra! hn
    have b := Nat.mul_le_mul_left P.L (show d+1 ≤ P.base p by omega)
    rw [Nat.mul_succ] at b
    have := P.bound _ hc
    have := P.room
    omega
  intro he
  rw [← he] at h
  exact P.height_up v hc (by omega)

theorem to_step (P : Phases) {p u v d : ℕ} (hp : 0 < p)
    (hu : u < P.capacity (P.offset p)) (hv : v < P.capacity (P.offset p))
    (h : P.base p ≤ d) (f : P.base p = d → u < v) :
    p + P.select (P.offset p) u ≤ P.L*d + P.select (P.offset p) v := by
  have a := P.identity hp
  rcases h.eq_or_lt with eq|lt
  · have := P.select_gap (f eq) hv
    rw [←eq]
    omega
  have b := Nat.mul_le_mul_left P.L (show P.base p+1 ≤ d by omega)
  rw [Nat.mul_succ] at b
  have := P.select_room (P.offset_le p) hu
  omega

end Phases

/-- A compressed cover uses slots 0,...,n-1. The rank u only has
to increase across tight gaps. -/
def Compressed (P : Phases) (B : Team) (n : ℕ) : Prop :=
  ∃ g u : ℕ → ℕ, (∀ i < n, g i < B.size ∧
                       u i < P.capacity (P.offset (B.p (g i)))) ∧
    ∀ i j, i < j → j < n → g i = g j →
       P.base (B.p (g i)) ≤ j-i ∧ (P.base (B.p (g i)) = j-i → u i < u j)

theorem Grid.busyOne (x : Grid) (i : ℕ) : x.busy 1 i ↔ 0 < i ∧ i < x 1 := by
  constructor
  · intro hi
    refine ⟨?_,hi.1⟩
    by_contra! ne
    exact hi.2 ⟨0,by rw [x.zero];omega⟩
  intro h
  exact Grid.middle (i:=0) (by decide) (by rw [x.zero];exact h.1) h.2

variable {A B : Team} {P : Phases} {n m : ℕ}

theorem Compressed.short (u : Compressed P B n) (mn : m ≤ n) : Compressed P B m := by
  obtain ⟨g,u,b,d⟩ := u
  exact ⟨g,u,fun i h => b i (h.trans_le mn),fun i j ij h => d i j ij (h.trans_le mn)⟩

theorem Covers.short (u : Covers A n) (mn : m ≤ n) : Covers A m := by
  obtain ⟨g,b,d⟩ := u
  exact ⟨g,fun i h => b i (h.trans_le mn),fun i j ij h => d i j ij (h.trans_le mn)⟩

theorem Link.compressed {z : Grid} {g a} (t : Link P B z 1 g a) :
    Compressed P B (z 1 - 1) := by
  have ok (i) (hi : i < z 1-1) : z.busy 1 (i+1) := (z.busyOne _).mpr (by omega)
  refine ⟨fun i => g (i+1),
    fun i => P.height (P.offset (B.p (g (i+1)))) (a (i+1)),?_,?_⟩
  · intro i hi
    exact ⟨t.label _ (ok i hi),P.height_lt (P.offset_pos _) _⟩
  intro i j ij hj same
  have left := ok i (ij.trans hj)
  have v := t.apart _ _ left (ok j hj) (by omega) same
  rw [show j+1-(i+1) = j-i by omega] at v
  change g (i+1) = g (j+1) at same
  dsimp only
  rw [←same]
  exact P.from_step (B.pos _ (t.label _ left)) (t.phases _) v

theorem Compressed.link (t : Compressed P B n) :
    ∃ g a, Link P B (oneGap n) 1 g a := by
  classical
  obtain ⟨f,u,bound,sep⟩ := t
  let z := oneGap n
  let g := fun i => f (i-1)
  let a := fun i => if z.busy 1 i then P.select (P.offset (B.p (g i))) (u (i-1)) else 0
  have ok (i) (hi : z.busy 1 i) : 0 < i ∧ i-1 < n := by
    obtain ⟨l,r⟩ := (z.busyOne i).mp hi
    change i < n+1 at r
    omega
  refine ⟨g,a,?_,fun i hi => (bound _ (ok i hi).2).1,?_⟩
  · intro i
    unfold a
    split
    · exact P.select_mem (bound _ (ok i (by assumption)).2).2
    exact P.zero
  intro i j hi hj ij same
  have l := ok i hi
  have r := ok j hj
  have d := sep (i-1) (j-1) (by omega) r.2 same
  have e := (bound _ l.2).2
  have w := (bound _ r.2).2
  change g i = g j at same
  change u (j-1) < P.capacity (P.offset (B.p (g j))) at w
  rw [← same] at w
  rw [show j-1-(i-1) = j-i by omega] at d
  unfold a
  rw [if_pos hi,if_pos hj,←same]
  exact P.to_step (B.pos _ (bound _ l.2).1) e w d.1 d.2

theorem System.lower_compressed (S : System A P) (t : Compressed P B m) :
    Covers (A.join B) (P.L*(m+1)+P.R-1) := by
  obtain ⟨g,a,v⟩ := t.link
  let z := oneGap m
  let p := fun i : ℕ => if i=0 then 0 else P.R
  have hp : P.all p := by
    intro i
    unfold p
    split
    · exact P.zero
    exact P.last
  obtain ⟨f,hf,high,lo⟩ := Grid.fill (z:=z) v.phases hp
  obtain ⟨y,w,e,b⟩ := S.lower f hf (z 1)
  obtain ⟨v,u⟩ := combine e b v lo
  apply u.covers
  have h := e (z 1)
  have he : f 0 = 0 := by simpa [p] using high 0
  rw [he,high] at h
  change y (m+1)+0 = P.L*(m+1)+P.R at h
  change y (m+1) = _
  have hy := y.inc (show 0 < m+1 by omega)
  rw [y.zero] at hy
  omega

/-- Exact finite-horizon equivalence for arbitrary additional labels. -/
theorem System.compression (S : System A P) :
    Covers (A.join B) n ↔ ∃ m, Compressed P B m ∧ n+1 ≤ P.L*(m+1)+P.R := by
  constructor
  · intro c
    obtain ⟨w,b⟩ := c.fits
    obtain ⟨y,z,f,g,eq,up,l⟩ := project S b
    refine ⟨z 1-1,l.compressed,?_⟩
    have h := up 0 (z 1) (Nat.zero_le _) le_rfl
    have pos := z.inc (show 0 < 1 by decide)
    have e := eq 1
    change n+1 = y (z 1) at e
    rw [z.zero] at pos
    rw [y.zero,Nat.sub_zero] at h
    rw [Nat.sub_add_cancel pos]
    have := P.bound _ (l.phases (z 1))
    omega
  rintro ⟨m,t,h⟩
  exact (S.lower_compressed t).short (by omega)

theorem System.compressed_life (S : System A P)
    (yes : Compressed P B m) (no : ¬ Compressed P B (m+1)) :
    Lifetime (A.join B) (P.L*(m+1)+P.R-1) := by
  refine ⟨S.lower_compressed yes,?_⟩
  intro c
  obtain ⟨i,t,h⟩ := S.compression.mp c
  have a : i ≤ m := le_of_not_gt fun w => no (t.short w)
  have b : P.L*(i+1) ≤ P.L*(m+1) := Nat.mul_le_mul_left P.L (Nat.succ_le_succ a)
  omega

theorem System.compressed_unbounded (S : System A P) :
    (∀ n, Covers (A.join B) n) ↔ ∀ m, Compressed P B m := by
  constructor
  · intro u m
    obtain ⟨i,t,h⟩ := S.compression.mp (u (P.L*m+P.R))
    apply t.short
    by_contra! lt
    have := Nat.mul_le_mul_left P.L (show i+1 ≤ m by omega)
    omega
  intro u n
  apply S.compression.mpr
  refine ⟨n,u n,?_⟩
  have a : 1 ≤ P.L := by have := P.room; omega
  have b := Nat.mul_le_mul_right (n+1) a
  rw [one_mul] at b
  omega

#print axioms Growth.System.compression
#print axioms Growth.System.compressed_life
#print axioms Growth.System.compressed_unbounded

end
end Growth

