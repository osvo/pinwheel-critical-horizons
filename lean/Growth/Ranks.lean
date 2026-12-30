import Growth.Saturation

namespace Growth

noncomputable section


namespace Profile

variable {V : Profile} {z : Grid} {h : ℕ} {w u r : ℕ → ℕ} {m : ℕ}

structure Strip (V : Profile) (z : Grid) (h l : ℕ) : Prop where
  used : l < h
  length : z l+1+2*V.D ≤ z (l+1)

namespace Strip

variable (F : CFit V.base r z h w u) {l : ℕ} (G : V.Strip z h l)

include G in
theorem busy {t : ℕ} (a : z l < t) (b : t < z (l+1)) : z.busy h t :=
  Grid.middle G.used a b

include F G

theorem prev {i t : ℕ} (eq : w t = i) (pre : z l+V.base.p i < t)
    (up : t < z (l+1)) :
    w (t-V.base.p i) = i ∧ u (t-V.base.p i) < u t := by
  have bt := G.busy (t:=t) (by omega) up
  have hi : i < V.base.size := eq ▸ F.label _ bt
  obtain ⟨s,lo,b,es⟩ := V.one_cell F.toFit G.length
    (fun _ a v => G.busy a v) (a:=t-V.base.p i) hi (by omega) (by omega)
  have bs := G.busy (t:=s) (by omega) (by omega)
  have e := F.apart _ _ bs bt (by omega) (es.trans eq.symm)
  rw [es] at e
  have p : s = t-V.base.p i := by omega
  rw [←p]
  exact ⟨es,F.tight _ _ bs bt (es.trans eq.symm) (by rw [es]; omega)⟩

theorem next {i s : ℕ} (eq : w s = i) (lo : z l < s)
    (post : s+V.base.p i < z (l+1)) :
    w (s+V.base.p i) = i ∧ u s < u (s+V.base.p i) := by
  have bs := G.busy (t:=s) lo (by omega)
  have hi : i < V.base.size := eq ▸ F.label _ bs
  obtain ⟨t,a,b,et⟩ := V.one_cell F.toFit G.length
    (fun _ a v => G.busy a v) (a:=s+1) hi (by omega) (by omega)
  have bt := G.busy (t:=t) (by omega) (by omega)
  have e := F.apart _ _ bs bt (by omega) (eq.trans et.symm)
  rw [eq] at e
  have p : t = s+V.base.p i := by omega
  rw [←p]
  exact ⟨et,F.tight _ _ bs bt (eq.trans et.symm) (by rw [eq]; omega)⟩

theorem monotone {s t : ℕ} (lo : z l < s) (up : t < z (l+1))
    (lt : s < t) (same : w s = w t) : u s < u t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have bs := G.busy (t:=s) lo (by omega)
    have bt := G.busy (t:=t) (by omega) up
    have gap := F.apart s t bs bt lt same
    have pos := V.base.pos _ (F.label _ bs)
    obtain ⟨eq,le⟩ := G.prev F same.symm (by omega) up
    by_cases e : s = t-V.base.p (w s)
    · exact e.symm ▸ le
    exact lt_trans (ih _ (by omega) (by omega) (by omega) eq.symm) le

theorem before {i t : ℕ} (n : ℕ) (eq : w t = i)
    (lo : z l+n*V.base.p i < t) (up : t < z (l+1)) :
    n ≤ u t := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    rw [Nat.succ_mul] at lo
    obtain ⟨a,b⟩ := G.prev F eq (by omega) up
    have := ih a (by omega) (by omega)
    omega

theorem after {i s : ℕ} (n : ℕ) (eq : w s = i) (lo : z l < s)
    (up : s+n*V.base.p i < z (l+1)) : u s+n < r i := by
  induction n generalizing s with
  | zero =>
    have a := F.count s (G.busy lo (by omega))
    simpa [eq] using a
  | succ n ih =>
    rw [Nat.succ_mul] at up
    obtain ⟨a,b⟩ := G.next F eq lo (by omega)
    have := ih a (by omega) (by omega)
    omega

end Strip

/-- Every run in the indicated chain has at least (m−1)D+2 busy positions. -/
structure Chain (V : Profile) (m : ℕ) (z : Grid) (h a b : ℕ) : Prop where
  size : 3 ≤ m
  within : b ≤ h
  length : ∀ l, a ≤ l → l < b → z l + (m-1)*V.D + 3 ≤ z (l+1)
  pair : ∀ l, a ≤ l → l+1 < b → z l + (2*m-1)*V.D + 4 ≤ z (l+1+1)

namespace Chain

variable {a b : ℕ} (C : V.Chain m z h a b)
variable (H : V.Bounds m r) (F : CFit V.base r z h w u)

include C in
theorem strip {l : ℕ} (la : a ≤ l) (lb : l < b) : V.Strip z h l := by
  have := C.length _ la lb
  have := V.span C.size
  exact ⟨lt_of_lt_of_le lb C.within,by omega⟩

include C H F

theorem reset {l s t : ℕ} (la : a ≤ l) (lb : l+1 < b)
    (lo : z l < s) (pre : s < z (l+1)) (post : z (l+1) < t)
    (up : t < z (l+1+1)) (same : w s = w t) (nc : w s ≠ 0) :
    s+V.base.p (w s) < t := by
  have left := C.strip la (by omega)
  have right := C.strip (l:=l+1) (by omega) lb
  have bs := left.busy lo pre
  have bt := right.busy post up
  have hi := F.label s bs
  have e := F.apart s t bs bt (by omega) same
  by_contra! bad
  have p := V.base.pos _ hi
  let w₀ := V.base.p (w s)
  have lbound : s ≤ z l+(u s+1)*w₀ := by
    by_contra! no
    have a := left.before F (u s+1) (i:=w s) (t:=s) rfl no pre
    omega
  have rbound : z (l+1+1) ≤ t+(r (w s)-u t)*w₀ := by
    by_contra! no
    have a := right.after F (r (w s)-u t) same.symm post no
    omega
  have rise := F.tight s t bs bt same (by omega)
  have last := F.count _ bt
  rw [←same] at last
  have max := H.max _ hi nc
  have lim := Nat.mul_le_mul_right w₀
    (show u s+1+1+(r (w s)-u t) ≤ (2*m-1)*V.q (w s) by omega)
  have cap : V.q (w s)*w₀ = V.D := by rw [Nat.mul_comm]; exact V.cap _ hi
  rw [Nat.mul_assoc,cap,Nat.add_mul,Nat.add_mul (u s+1),Nat.one_mul] at lim
  have eq : s+w₀=t := by unfold w₀; omega
  have long := C.pair l la lb
  omega

theorem separated {l j s t : ℕ} (la : a ≤ l) (lj : l ≤ j) (jb : j < b)
    (lo : z l < s) (pre : s < z (l+1)) (post : z j < t)
    (up : t < z (j+1)) (lt : s < t) (same : w s = w t) (nc : w s ≠ 0) :
    s+V.base.p (w s)+j ≤ t+l := by
  have bs := (C.strip la (by omega)).busy lo pre
  have bt := (C.strip (by omega) jb).busy post up
  by_cases e : l = j
  · have := F.apart s t bs bt lt same
    omega
  by_cases ej : j = l+1
  · subst j
    have := C.reset H F la jb lo pre post up same nc
    omega
  have long := (C.strip (l:=l+1) (by omega) (by omega)).length
  have next := z.spacer (show l+1+1 ≤ j by omega)
  have p := V.leD (F.label s bs)
  omega

end Chain

end Profile

end
end Growth

