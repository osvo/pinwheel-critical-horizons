import Growth.Profile

namespace Growth

noncomputable section

theorem Grid.spacer (z : Grid) {i j : ℕ} (ij : i ≤ j) : z i + j ≤ z j + i := by
  induction j,ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have : z j < z (j+1) := z.inc (Nat.lt_succ_self j)
    omega

theorem Grid.locator (z : Grid) (h : ℕ) :
    ∃ ix : ℕ → ℕ, ∀ t, z.busy h t → ix t < h ∧ z (ix t) < t ∧ t < z (ix t+1) := by
  classical
  let ix := fun t => if b : z.busy h t then (Grid.locate b).choose else 0
  refine ⟨ix,fun t b => ?_⟩
  unfold ix
  rw [dif_pos b]
  exact (Grid.locate b).choose_spec

theorem div_step {a b p : ℕ} (pos : 0 < p) (gap : a+p ≤ b) :
    a/p < b/p := by
  have u := Nat.div_le_div_right (c:=p) gap
  rwa [Nat.add_div_right a pos] at u

namespace Profile

variable {V : Profile} {m : ℕ} {r : ℕ → ℕ}

/-- Remove the holes, paint one uninterrupted periodic word, then
reinsert them. The extra slot at each seam breaks all tight strings. -/
theorem lower (tile : V.Tile) (H : V.Bounds m r)
    (f : ℕ → ℕ) (hf : (V.interval m H.large).all f) (h : ℕ) :
    ∃ z g u, Exact (V.interval m H.large) z f ∧ CFit V.base r z h g u := by
  obtain ⟨z,e⟩ := Phases.grid hf
  obtain ⟨ix,index⟩ := z.locator h
  let v := fun t => t+f 0-ix t
  let g := fun t => tile.w (v t)
  let offset := fun t => v t - m*V.D*ix t - 1
  let u := fun t => offset t / V.base.p (g t)
  have cut (i : ℕ) : z i+f 0 = m*V.D*i+i+f i := by
    have a := e i
    change z i+f 0 = (m*V.D+1)*i+f i at a
    simpa [Nat.add_mul] using a
  have loc (t) (bt : z.busy h t) :
      v t + ix t = t+f 0 ∧ m*V.D*ix t < v t ∧
      v t ≤ m*V.D*(ix t+1)+f (ix t+1) := by
    have a := index t bt
    have b := cut (ix t)
    have c := cut (ix t+1)
    unfold v
    omega
  have mono (s t) (bs : z.busy h s) (bt : z.busy h t) (st : s < t) :
      ix s ≤ ix t ∧ v s < v t := by
    have b := index s bs
    have c := index t bt
    have w := loc s bs
    have x := loc t bt
    rcases lt_trichotomy (ix s) (ix t) with lt|eq|gt
    · have := z.spacer (i:=ix s+1) (j:=ix t) lt
      omega
    · omega
    have := z.inc.monotone (show ix t+1 ≤ ix s from gt)
    omega
  have sep (s t) (bs : z.busy h s) (bt : z.busy h t) (st : s < t)
      (same : g s = g t) : s+V.base.p (g s)+ix t ≤ t+ix s := by
    have b := mono s t bs bt st
    have d : v s + V.base.p (g s) ≤ v t := tile.apart _ _ b.2 same
    have := loc s bs
    have := loc t bt
    omega
  refine ⟨z,g,u,e,⟨fun i _ => tile.label _,?_⟩,?_,?_⟩
  · intro s t bs bt st same
    have := (mono s t bs bt st).1
    have := sep s t bs bt st same
    omega
  · intro t bt
    have c := loc t bt
    have b : f (ix t+1) < V.D := hf _
    have pos : 0 < V.base.p (g t) := V.base.pos _ (tile.label _)
    unfold u
    apply (Nat.div_lt_iff_lt_mul pos).2
    by_cases i0 : g t = 0
    · have dav : V.D ∣ v t := tile.atZero _ i0
      obtain ⟨n,hn⟩ := dav
      have less : v t ≤ m*V.D*(ix t+1) := by
        by_contra! bad
        have de : m*V.D*(ix t+1) = V.D*(m*(ix t+1)) := by ring
        have lt : m*(ix t+1) < n :=
          (Nat.lt_of_mul_lt_mul_left (by rw [← de,← hn]; exact bad))
        have lift := Nat.mul_le_mul_left V.D lt
        rw [Nat.mul_succ,←de,←hn] at lift
        omega
      rw [i0,H.crit,V.period]
      unfold offset
      rw [Nat.mul_succ] at less
      omega
    have a := Nat.mul_le_mul_right (V.base.p (g t)) (H.min (g t) (tile.label _) i0)
    have de : (m+1)*V.q (g t)*V.base.p (g t) = m*V.D+V.D := by
      rw [Nat.mul_assoc,Nat.mul_comm (V.q _),V.cap _ (tile.label _),Nat.succ_mul]
    rw [de] at a
    have bnd := c.2.2
    rw [Nat.mul_succ] at bnd
    unfold offset
    omega
  intro s t bs bt same eq
  have p : 0 < V.base.p (g s) := V.base.pos _ (tile.label _)
  have st : s < t := by omega
  have d := mono s t bs bt st
  have w := sep s t bs bt st same
  have a := loc s bs
  have b := loc t bt
  have eqix : ix s = ix t := by omega
  unfold u
  rw [←same]
  apply div_step p
  unfold offset
  have aa := a.2.1
  rw [eqix] at aa ⊢
  have dd : v s+V.base.p (g s) = v t := by omega
  omega

end Profile

end
end Growth

