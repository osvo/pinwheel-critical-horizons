import Growth.Tiles

namespace Growth

noncomputable section


open Finset

/-- Put one ball in each slot indexed by a label and its local quotient. -/
def slots (n : ℕ) (cap : ℕ → ℕ) : Finset (Σ _i : ℕ, ℕ) :=
  (range n).sigma (fun i => range (cap i))

@[simp] theorem slots_size (n : ℕ) (cap : ℕ → ℕ) :
    (slots n cap).card = ∑ i ∈ range n, cap i := by
  simp [slots, card_sigma]

@[simp] theorem in_slots {n : ℕ} {cap : ℕ → ℕ} {i y : ℕ} :
    Sigma.mk (β:=fun _ : ℕ => ℕ) i y ∈ slots n cap ↔ i < n ∧ y < cap i := by
  simp [slots]

theorem same_bin {s t c b : ℕ} (hs : s/b = c) (ht : t/b = c)
    (pos : 0 < b) (gap : s+b ≤ t) : False := by
  have := div_step pos gap
  omega

namespace Profile
variable {V : Profile} {z : Grid} {h : ℕ} {w u r : ℕ → ℕ}

/-- Every aligned b-slot cell in a full D-slot block contains the
corresponding label. -/
theorem saturation (V : Profile) (F : Fit V.base z h w) {a : ℕ}
    (all : ∀ t < V.D, z.busy h (a+t)) {i y : ℕ} (hi : i < V.base.size)
    (hy : y < V.q i) : ∃ t < V.D, w (a+t) = i ∧ t / V.base.p i = y := by
  let pair : ℕ → (Σ _ : ℕ, ℕ) := fun t => ⟨w (a+t),t/V.base.p (w (a+t))⟩
  have sub : (range V.D).image pair ⊆ slots V.base.size V.q := by
    intro b hb
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    have lt := mem_range.mp ht
    have k := F.label _ (all t lt)
    change Sigma.mk (β:=fun _ : ℕ => ℕ) _ _ ∈ _
    refine in_slots.mpr ⟨k,?_⟩
    apply (Nat.div_lt_iff_lt_mul (V.base.pos _ k)).2
    rwa [Nat.mul_comm,V.cap _ k]
  have no (s t) (hs : s < V.D) (ht : t < V.D) (st : s < t)
      (eq : pair s = pair t) : False := by
    have same : w (a+s) = w (a+t) := congrArg Sigma.fst eq
    have e : s/V.base.p (w (a+s)) = t/V.base.p (w (a+t)) :=
      congrArg (fun x => x.2) eq
    rw [← same] at e
    have gap := F.apart _ _ (all s hs) (all t ht) (by omega) same
    exact same_bin e rfl (V.base.pos _ (F.label _ (all s hs))) (by omega)
  have inj : Set.InjOn pair (range V.D) := by
    intro s hs t ht eq
    rcases lt_trichotomy s t with lt|e|gt
    · exact (no _ _ (mem_range.mp hs) (mem_range.mp ht) lt eq).elim
    · exact e
    exact (no _ _ (mem_range.mp ht) (mem_range.mp hs) gt eq.symm).elim
  have full := eq_of_subset_of_card_le sub
    (by rw [card_image_of_injOn inj,card_range,slots_size,V.sum])
  have mem : Sigma.mk (β:=fun _ : ℕ => ℕ) i y ∈ (range V.D).image pair := by
    rw [full]
    exact in_slots.mpr ⟨hi,hy⟩
  obtain ⟨t,ht,et⟩ := mem_image.mp mem
  have e : w (a+t) = i := congrArg Sigma.fst et
  have a₀ : t/V.base.p (w (a+t)) = y := congrArg (fun x => x.2) et
  rw [e] at a₀
  exact ⟨_,mem_range.mp ht,e,a₀⟩

/-- A long busy interval supplies a visit of every label in every
complete interval of its own period, including both boundary cells. -/
theorem one_cell (V : Profile) (F : Fit V.base z h w) {left right : ℕ}
    (long : left + 2*V.D ≤ right)
    (busy : ∀ t, left ≤ t → t < right → z.busy h t)
    {a i : ℕ} (hi : i < V.base.size) (lo : left ≤ a)
    (up : a + V.base.p i ≤ right) :
    ∃ t, a ≤ t ∧ t < a+V.base.p i ∧ w t = i := by
  have p := V.base.pos i hi
  by_cases beginAt : a+V.D ≤ right
  · obtain ⟨t,_,e,b⟩ := V.saturation F (a:=a)
      (fun t ht => busy _ (by omega) (by omega)) hi (V.qpos hi)
    have l := (Nat.div_lt_iff_lt_mul p).mp (show t / V.base.p i < 1 by omega)
    rw [Nat.one_mul] at l
    exact ⟨a+t,by omega,by omega,e⟩
  let c := a+V.base.p i-V.D
  have size := V.leD hi
  have q := V.qpos hi
  obtain ⟨t,ht,e,b⟩ := V.saturation F (a:=c)
    (fun t ht => busy _ (by unfold c; omega) (by unfold c; omega))
    hi (show V.q i-1 < V.q i by omega)
  have atStart := (Nat.le_div_iff_mul_le p).mp b.ge
  have k : (V.q i-1)*V.base.p i + V.base.p i = V.D := by
    rw [← Nat.succ_mul, show (V.q i-1).succ = V.q i by omega, Nat.mul_comm,V.cap _ hi]
  exact ⟨c+t,by unfold c; omega,by unfold c; omega,e⟩

end Profile

end
end Growth

