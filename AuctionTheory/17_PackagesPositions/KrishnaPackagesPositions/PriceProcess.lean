/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPackagesPositions.IndirectUtility
import KrishnaNonidenticalObjects.Packages

/-!
# Prices that nearly support an efficient allocation

Preparation for Lemma 17.1 of Krishna, *Auction Theory*, p. 242.

If all buyers satisfy the gross substitutes condition and one of them has no use for the objects,
then for every `ε > 0` there are nonnegative item prices and an allocation in which the package of
each buyer is optimal for him up to `ε` times the number of objects (`exists_near_equilibrium`).
This is the ascending process of Kelso and Crawford. All objects are assigned to the buyer without
use for them at price `0`. A buyer can keep his objects at their prices `p_a`, and has to pay
`p_a + ε` for the others. By the gross substitutes condition some package demanded at these prices
contains what he already has, so nobody ever returns an object. When a buyer takes over objects,
their prices rise by `ε`. Prices are bounded by the marginal values, so the process stops.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects

variable {ι K : Type*} [DecidableEq ι]

/-- The prices that buyer `i` faces if `σ` assigns the objects: those he has cost `p_a`, the others
`p_a + ε`. -/
def facedPrice (ε : ℝ) (p : K → ℝ) (σ : K → ι) (i : ι) (a : K) : ℝ :=
  if σ a = i then p a else p a + ε

/-- The state of the ascending process: every buyer demands some package that contains all the
objects assigned to him, at the prices he faces. -/
structure IsProcessState (x : ι → PackageValue K) (ε : ℝ) (p : K → ℝ) (σ : K → ι) : Prop where
  nonneg : ∀ a, 0 ≤ p a
  keep : ∀ i, ∃ T, IsDemand (x i) (facedPrice ε p σ i) T ∧ ∀ a, σ a = i → a ∈ T

/-- The process can start at zero prices, with all objects assigned to a buyer who has no use for
them. -/
theorem processState_start [Finite K] {x : ι → PackageValue K} {i₀ : ι} (h : x i₀ = 0) (ε : ℝ) :
    IsProcessState x ε 0 fun _ => i₀ := by
  have := Fintype.ofFinite K
  refine ⟨fun a => le_rfl, fun i => ?_⟩
  by_cases hi : i₀ = i
  · subst hi
    refine ⟨Finset.univ, fun T => ?_, fun a _ => Finset.mem_univ a⟩
    simp [netProfit, h, facedPrice]
  · obtain ⟨T, hT⟩ := exists_isDemand (x i) (facedPrice ε 0 (fun _ : K => i₀) i)
    exact ⟨T, hT, fun a ha => absurd ha hi⟩

/-- One step of the process: if the package of some buyer is not optimal for him, he takes over
objects from others, and the sum of the prices rises by at least `ε`. -/
theorem processState_step [Fintype K] {x : ι → PackageValue K}
    (hx : ∀ i, GrossSubstitutes (x i)) {ε : ℝ} (hε : 0 < ε) {p : K → ℝ} {σ : K → ι}
    (h : IsProcessState x ε p σ) {i : ι}
    (hi : ¬ IsDemand (x i) (facedPrice ε p σ i) (Finset.univ.filter fun a => σ a = i)) :
    ∃ p' σ', IsProcessState x ε p' σ' ∧ ∑ a, p a + ε ≤ ∑ a, p' a := by
  classical
  obtain ⟨T, hT, hsub⟩ := h.keep i
  have hne : ∃ b ∈ T, σ b ≠ i := by
    by_contra hc
    refine hi ?_
    have : (Finset.univ.filter fun a => σ a = i) = T := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hsub a, fun ha => ?_⟩
      by_contra hn
      exact hc ⟨a, ha, hn⟩
    rw [this]; exact hT
  let σ' : K → ι := fun a => if a ∈ T then i else σ a
  let p' : K → ℝ := fun a => if a ∈ T ∧ σ a ≠ i then p a + ε else p a
  have hp' : ∀ a, p a ≤ p' a := fun a => by
    simp only [p']; split_ifs <;> linarith
  refine ⟨p', σ', ⟨fun a => (h.nonneg a).trans (hp' a), fun j => ?_⟩, ?_⟩
  · by_cases hj : j = i
    · subst hj
      have he : facedPrice ε p' σ' j = facedPrice ε p σ j := by
        funext a
        simp only [facedPrice, p', σ']
        by_cases ha : a ∈ T
        · by_cases hs : σ a = j <;> simp [ha, hs]
        · have hs : σ a ≠ j := fun hs => ha (hsub a hs)
          simp [ha, hs]
      rw [he]
      refine ⟨T, hT, fun a ha => ?_⟩
      by_contra hn
      simp only [σ', hn, ↓reduceIte] at ha
      exact hn (hsub a ha)
    · obtain ⟨U, hU, hUs⟩ := h.keep j
      obtain ⟨U', hU', hs⟩ := hx j (facedPrice ε p σ j) (facedPrice ε p' σ' j)
        (fun a => by
          have := h.nonneg a
          simp only [facedPrice]; split_ifs <;> linarith)
        (fun a => by
          have := hp' a
          simp only [facedPrice]
          split_ifs with h1 h2
          · exact this
          · linarith
          · rename_i h2
            simp only [σ'] at h2
            by_cases ha : a ∈ T
            · simp only [ha, ↓reduceIte] at h2
              exact absurd h2.symm hj
            · simp only [ha, ↓reduceIte] at h2
              exact absurd h2 h1
          · linarith) U hU
      refine ⟨U', hU', fun a ha => ?_⟩
      have haT : a ∉ T := fun hc => by
        simp only [σ', hc, ↓reduceIte] at ha
        exact hj ha.symm
      have ha' : σ a = j := by simpa only [σ', haT, ↓reduceIte] using ha
      exact hs a (hUs a ha') (by simp [facedPrice, ha', ha, p', haT])
  · obtain ⟨b, hb, hbi⟩ := hne
    rw [← Finset.add_sum_erase _ p (Finset.mem_univ b),
      ← Finset.add_sum_erase _ p' (Finset.mem_univ b)]
    have h1 : p' b = p b + ε := by simp [p', hb, hbi]
    have h2 : ∑ a ∈ Finset.univ.erase b, p a ≤ ∑ a ∈ Finset.univ.erase b, p' a :=
      Finset.sum_le_sum fun a _ => hp' a
    linarith

variable [Fintype ι]

omit [DecidableEq ι] in
/-- **Approximate competitive equilibrium.** If all buyers satisfy the gross substitutes condition
and buyer `i₀` has no use for the objects, then for every `ε > 0` there are nonnegative item prices
and an allocation such that the package of every buyer is optimal for him up to `ε` times the number
of objects. -/
theorem exists_near_equilibrium [Fintype K] [DecidableEq K] {x : ι → PackageValue K}
    (hx : ∀ i, GrossSubstitutes (x i)) {i₀ : ι} (h0 : x i₀ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : K → ℝ, (∀ a, 0 ≤ p a) ∧ ∃ A : Allocation ι K,
      ∀ i, indirectUtility (x i) p ≤ netProfit (x i) p (A.1 i) + ε * Fintype.card K := by
  classical
  choose M hM using fun i => exists_bound (x i)
  have hM0 : ∀ i, 0 < M i := fun i => by simpa using hM i ∅ ∅
  have hbd : ∀ p σ, IsProcessState x ε p σ → ∑ a, p a ≤ Fintype.card K * ∑ i, M i := by
    intro p σ h
    have : ∀ a, p a ≤ ∑ i, M i := fun a => by
      obtain ⟨T, hT, hsub⟩ := h.keep (σ a)
      have h1 : p a ≤ M (σ a) := by
        by_contra hc
        refine hT.notMem_of_lt (a := a) ?_ (hsub a rfl)
        have he : facedPrice ε p σ (σ a) a = p a := by simp [facedPrice]
        rw [he]
        exact (hM _ _ _).trans (not_le.1 hc)
      exact h1.trans (Finset.single_le_sum (fun i _ => (hM0 i).le) (Finset.mem_univ _))
    calc ∑ a, p a ≤ ∑ _a : K, ∑ i, M i := Finset.sum_le_sum fun a _ => this a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hstep : ∀ n : ℕ, ∃ p σ, IsProcessState x ε p σ ∧
      ((∀ i, IsDemand (x i) (facedPrice ε p σ i) (Finset.univ.filter fun a => σ a = i)) ∨
        n * ε ≤ ∑ a, p a) := by
    intro n
    induction n with
    | zero => exact ⟨0, _, processState_start h0 ε, Or.inr (by simp)⟩
    | succ n ih =>
      obtain ⟨p, σ, h, hor⟩ := ih
      by_cases hf : ∀ i, IsDemand (x i) (facedPrice ε p σ i) (Finset.univ.filter fun a => σ a = i)
      · exact ⟨p, σ, h, Or.inl hf⟩
      · obtain ⟨i, hi⟩ := not_forall.1 hf
        obtain ⟨p', σ', h', hs⟩ := processState_step hx hε h hi
        refine ⟨p', σ', h', Or.inr ?_⟩
        have := hor.resolve_left hf
        push_cast
        linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((Fintype.card K * ∑ i, M i) / ε)
  obtain ⟨p, σ, h, hor⟩ := hstep n
  have hfin := hor.resolve_right fun hc => by
    rw [div_lt_iff₀ hε] at hn
    linarith [hbd p σ h]
  refine ⟨p, h.nonneg, ofAssign σ, fun i => indirectUtility_le fun T => ?_⟩
  have h1 := hfin i T
  have h2 : netProfit (x i) (facedPrice ε p σ i) (Finset.univ.filter fun a => σ a = i) =
      netProfit (x i) p ((ofAssign σ).1 i) := by
    simp only [netProfit, ofAssign]
    congr 1
    exact Finset.sum_congr rfl fun a ha => by simp [facedPrice, (Finset.mem_filter.1 ha).2]
  have h3 : netProfit (x i) p T - ε * Fintype.card K ≤ netProfit (x i) (facedPrice ε p σ i) T := by
    have h4 : ∑ a ∈ T, facedPrice ε p σ i a ≤ ∑ a ∈ T, p a + T.card * ε := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      simp only [facedPrice]; split_ifs <;> linarith
    have h5 : (T.card : ℝ) * ε ≤ Fintype.card K * ε :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ T) hε.le
    rw [netProfit, netProfit]
    linarith
  linarith

end Krishna.PackagesPositions
