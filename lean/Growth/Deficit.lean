import Mathlib.Algebra.BigOperators.Ring.Finset
import Growth.Ranks

namespace Growth

noncomputable section


open Finset

theorem Grid.pick {z : Grid} {a b t : ℕ} (ab : a ≤ b)
    (stop : z a+(b-a)+t < z b) :
    ∃ i, a ≤ i ∧ i < b ∧ z i ≤ z a+(i-a)+t ∧ z a+(i-a)+t+1 < z (i+1) := by
  induction b,ab using Nat.le_induction with
  | base => omega
  | succ b ab ih =>
    by_cases earlier : z a+(b-a)+t < z b
    · obtain ⟨i,ai,ib,x,y⟩ := ih earlier
      exact ⟨i,ai,by omega,x,y⟩
    exact ⟨b,ab,by omega,by omega,by omega⟩

namespace Profile

variable {V : Profile} {z : Grid} {h : ℕ} {w u r : ℕ → ℕ} {m a b : ℕ}

def quotas (V : Profile) (n i : ℕ) : ℕ :=
  if i = 0 then n else (n+1)*V.q i

theorem quota_sum (V : Profile) (n : ℕ) :
    (∑ i ∈ range V.base.size, V.quotas n i)+1 = (n+1)*V.D := by
  have e (i : ℕ) :
      V.quotas n i + (if i=0 then 1 else 0) = (n+1)*V.q i := by
    by_cases h : i=0
    · simp [h,quotas,V.weight]
    simp [h,quotas]
  have eq := sum_congr (s₁:=range V.base.size) rfl (fun i _ => e i)
  rw [sum_add_distrib,← mul_sum,V.sum] at eq
  simpa [mem_range,V.head] using eq

namespace Chain

/-- A chain with enough busy positions for one extra complete block
would require injecting (n+1)D slots into (n+1)D−1 available places. -/
theorem deficit (C : V.Chain m z h a b) (H : V.Bounds m r)
    (F : CFit V.base r z h w u) (ab : a ≤ b) :
    z b < z a + (b-a) + ((b-a)*m+1)*V.D := by
  classical
  let n := (b-a)*m
  let T := (n+1)*V.D
  by_contra! bad
  have enough : z a+(b-a)+T ≤ z b := bad
  have loc (k : ℕ) : ∃ i, k < T → a ≤ i ∧ i < b ∧
      z i ≤ z a+(i-a)+k ∧ z a+(i-a)+k+1 < z (i+1) := by
    by_cases small : k < T
    · obtain ⟨i,p⟩ := Grid.pick ab (z:=z) (t:=k) (by omega)
      exact ⟨i,fun _ => p⟩
    exact ⟨0,fun e => (small e).elim⟩
  choose run hrun using loc
  let time := fun k => z a+(run k-a)+k+1
  let label := fun k => w (time k)
  have atTime {k} (hk : k < T) :
      a ≤ run k ∧ run k < b ∧ z (run k) < time k ∧ time k < z (run k+1) := by
    obtain ⟨x,y,l,t⟩ := hrun k hk
    exact ⟨x,y,by unfold time; omega,t⟩
  have busy {k} (hk : k < T) : z.busy h (time k) := by
    obtain ⟨x,y,l,t⟩ := atTime hk
    exact (C.strip x y).busy l t
  have bounds {k} (hk : k < T) : label k < V.base.size := F.label _ (busy hk)
  have ord {k} (hk : k < T) (e : label k = 0) : u (time k) < m := by
    have d : u (time k) < r (label k) := F.count _ (busy hk)
    rwa [e,H.crit] at d
  let pair := fun k => Sigma.mk (β:=fun _ : ℕ => ℕ) (label k)
    (if label k=0 then (run k-a)*m+u (time k) else k/V.base.p (label k))
  have takes : Set.MapsTo pair (range T) (slots V.base.size (V.quotas n)) := by
    intro k hk'
    have hk := mem_range.mp hk'
    have hi := bounds hk
    apply in_slots.mpr
    refine ⟨hi,?_⟩
    unfold quotas
    by_cases e : label k = 0
    · rw [if_pos e,if_pos e]
      have extra := ord hk e
      have p := atTime hk
      have mul := Nat.mul_le_mul_right m (show run k-a+1 ≤ b-a by omega)
      rw [Nat.succ_mul] at mul
      unfold n
      omega
    rw [if_neg e,if_neg e]
    apply (Nat.div_lt_iff_lt_mul (V.base.pos _ hi)).2
    rw [Nat.mul_assoc, Nat.mul_comm (V.q _), V.cap _ hi]
    exact hk
  have clash (s t : ℕ) (hs : s < T) (ht : t < T) (lt : s < t)
      (eq : pair s = pair t) : False := by
    obtain ⟨as',sb,los,his⟩ := atTime hs
    obtain ⟨at',tb,lot,hit⟩ := atTime ht
    have cmp : run s ≤ run t := by
      by_contra! rev
      have := z.spacer (show run t+1 ≤ run s from rev)
      unfold time at los hit
      omega
    have st : time s < time t := by unfold time; omega
    have same : label s = label t := congrArg Sigma.fst eq
    have de := congrArg (fun x : Σ _i : ℕ, ℕ => x.2) eq
    dsimp only [pair] at de
    rw [←same] at de
    by_cases crit : label s = 0
    · rw [if_pos crit,if_pos crit] at de
      have first := ord hs crit
      by_cases e : run s = run t
      · rw [e] at de los
        have d := (C.strip at' tb).monotone F los hit st same
        omega
      have mul := Nat.mul_le_mul_right m (show run s-a+1 ≤ run t-a by omega)
      rw [Nat.succ_mul] at mul
      omega
    rw [if_neg crit,if_neg crit] at de
    have gap : time s+V.base.p (label s)+run t ≤ time t+run s :=
      C.separated H F as' cmp tb los his lot hit st same crit
    have deh : time s = z a+(run s-a)+s+1 := rfl
    have det : time t = z a+(run t-a)+t+1 := rfl
    exact same_bin de rfl (V.base.pos _ (bounds hs)) (by omega)
  have inj : Set.InjOn pair (range T) := by
    intro s hs t ht eq
    rcases lt_trichotomy s t with lt|e|gt
    · exact (clash _ _ (mem_range.mp hs) (mem_range.mp ht) lt eq).elim
    · exact e
    exact (clash _ _ (mem_range.mp ht) (mem_range.mp hs) gt eq.symm).elim
  have imp := card_le_card_of_injOn pair takes inj
  rw [card_range,slots_size] at imp
  have one : (∑ i ∈ range V.base.size,V.quotas n i)+1 = T := V.quota_sum n
  omega

end Chain

end Profile

end
end Growth

