/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.CoreSeparation

/-!
# Nonconvex core convergence

Kreps I, Proposition 15.12 and Problem 15.10, pp. 377, 385. Separation is derived from
membership in every replica core. Neither convex preferences nor positive individual or
aggregate endowments are assumed. Continuity is used only for the final strict exclusion
at consumers with strictly positive assigned consumption, as in Assumption 15.1.

The elementary sign argument in `negative_orthant_bound` adapts part of MWG Chapter 18
`DebreuScarf.lean`, commit `1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice
open scoped BigOperators

variable {H : Type*} [Fintype H] {k : ℕ}

/-- The strict negative orthant is convex. -/
theorem convex_strictNegative : Convex ℝ {n : Fin k → ℝ | ∀ i, n i < 0} := by
  intro a ha b hb s t hs ht hst i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases hs.lt_or_eq with hs' | hs'
  · nlinarith [mul_neg_of_pos_of_neg hs' (ha i), mul_nonpos_of_nonneg_of_nonpos ht (hb i).le]
  · subst hs'
    have ht1 : t = 1 := by linarith
    subst ht1
    simpa using hb i

/-- A finite upper bound on the value of every strictly negative bundle forces nonnegative
prices and a nonnegative bound. -/
theorem negative_orthant_bound {p : Fin k → ℝ} {s : ℝ}
    (hs : ∀ n : Fin k → ℝ, (∀ i, n i < 0) → p ⬝ᵥ n ≤ s) : 0 ≤ p ∧ 0 ≤ s := by
  have hp : 0 ≤ p := by
    intro i
    by_contra hn
    have hneg : p i < 0 := lt_of_not_ge hn
    let t := max 0 ((s + ∑ j, p j) / -p i) + 1
    have ht1 : 1 ≤ t := by dsimp [t]; linarith [le_max_left 0 ((s + ∑ j, p j) / -p i)]
    have ht2 : (s + ∑ j, p j) / -p i ≤ t - 1 := by
      dsimp [t]; linarith [le_max_right 0 ((s + ∑ j, p j) / -p i)]
    have hmem : ∀ j, (-(Pi.single i t) - fun _ => (1 : ℝ) : Fin k → ℝ) j < 0 := by
      intro j
      by_cases hj : j = i
      · subst j; simp; linarith
      · simp [hj]
    have hv := hs _ hmem
    have hone : p ⬝ᵥ (fun _ => (1 : ℝ)) = ∑ j, p j := by simp [dotProduct]
    rw [dotProduct_sub, dotProduct_neg, hone, dotProduct_single] at hv
    rw [div_le_iff₀ (by linarith : 0 < -p i)] at ht2
    nlinarith
  refine ⟨hp, ?_⟩
  by_contra hn
  have hsneg : s < 0 := lt_of_not_ge hn
  have hsum : 0 ≤ ∑ j, p j := Finset.sum_nonneg fun j _ => hp j
  let ε := -s / (∑ j, p j + 1)
  have hε : 0 < ε := div_pos (by linarith) (by linarith)
  have hv := hs (fun _ => -ε) (fun _ => by linarith)
  have hdot : p ⬝ᵥ (fun _ => -ε) = -ε * ∑ j, p j := by
    simp [dotProduct, Finset.sum_mul, mul_comm]
  rw [hdot] at hv
  have heq : ε * (∑ j, p j + 1) = -s := div_mul_cancel₀ _ (by linarith)
  nlinarith

/-- The nonconvex Debreu–Scarf conclusion before the individual strict-exclusion clause.
Prices and supporting inequalities are obtained from all replica cores, not assumed. -/
theorem all_replica_cores_quasi [Nonempty H] {E : Economy H Empty k}
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    {x : H → Fin k → ℝ} (hxf : SociallyFeasible E x)
    (hx : ∀ N, 1 ≤ N → ExchangeCore (replica E N) (typeAllocation x N)) :
    ∃ p : Fin k → ℝ, 0 ≤ p ∧ QuasiEquilibrium E p x Empty.elim := by
  classical
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst k
      let h : H := Classical.arbitrary H
      obtain ⟨y, _, _, hb⟩ := hu h (x h) (hxf.1 h) 1 zero_lt_one
      have heq : y = x h := funext fun i => i.elim0
      exact (lt_irrefl _ (heq ▸ hb)).elim
    · exact hk
  have hne : (ImprovingHull E x).Nonempty := by
    let h : H := Classical.arbitrary H
    obtain ⟨y, hy, _, hb⟩ := hu h (x h) (hxf.1 h) 1 zero_lt_one
    refine ⟨y - E.endowment h, subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨h, ?_⟩)⟩
    exact ⟨by simpa using hy, by simpa using hb⟩
  obtain ⟨p, hpne, s, hsp, hsn⟩ := SeparationSupport.theorem_M_G_2_ii hk
    (convex_convexHull ℝ _) convex_strictNegative hne
    ⟨fun _ => -1, fun _ => by norm_num⟩ (replica_core_disjoint hx)
  obtain ⟨hp, hs⟩ := negative_orthant_bound hsn
  have hsupport : ∀ h y, y ∈ E.consumption h → E.utility h (x h) < E.utility h y →
      wealth E p Empty.elim h ≤ p ⬝ᵥ y := by
    intro h y hy hb
    have hmem : y - E.endowment h ∈ ImprovingHull E x :=
      subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨h,
        ⟨by simpa using hy, by simpa using hb⟩⟩)
    have hv := hsp _ hmem
    rw [dotProduct_sub] at hv
    simp only [wealth, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    linarith
  have hclear : ∀ i, ∑ h, x h i ≤ (∑ h, E.endowment h i) +
      ∑ f : Empty, (Empty.elim f : Fin k → ℝ) i := by
    obtain ⟨z, _, hc⟩ := hxf.2
    simpa using hc
  exact ⟨p, hp, hpne, hxf.1, (fun f => nomatch f), (fun f => nomatch f),
    proposition_15_5b hxf.1 hu hsupport hp hclear, hsupport, hclear⟩

/-- A strictly positive bundle has positive value at any nonnegative nonzero price. -/
theorem positive_bundle_value {p y : Fin k → ℝ} (hp : 0 ≤ p) (hne : p ≠ 0)
    (hy : ∀ i, 0 < y i) : 0 < p ⬝ᵥ y := by
  have hex : ∃ i, 0 < p i := by
    by_contra hn
    push Not at hn
    exact hne (funext fun i => le_antisymm (hn i) (hp i))
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j) (hy j).le)
    ⟨i, Finset.mem_univ _, mul_pos hi (hy i)⟩

/-- **Proposition 15.12 / Problem 15.10:** all replica cores imply a nonnegative-price
quasi-equilibrium, with strict budget exclusion for every consumer assigned an interior bundle.
The orthant and continuity assumptions are those of Assumption 15.1. -/
theorem proposition_15_12 [Nonempty H] {E : Economy H Empty k}
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hc : ∀ h, ContinuousOn (E.utility h) (E.consumption h))
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    {x : H → Fin k → ℝ} (hxf : SociallyFeasible E x)
    (hx : ∀ N, 1 ≤ N → ExchangeCore (replica E N) (typeAllocation x N)) :
    ∃ p : Fin k → ℝ, 0 ≤ p ∧ QuasiEquilibrium E p x Empty.elim ∧
      ∀ h, (∀ i, 0 < x h i) → ∀ y ∈ E.consumption h,
        E.utility h (x h) < E.utility h y → p ⬝ᵥ E.endowment h < p ⬝ᵥ y := by
  obtain ⟨p, hp, he⟩ := all_replica_cores_quasi hu hxf hx
  refine ⟨p, hp, he, fun h hpos y hy hb => ?_⟩
  have hw : 0 < wealth E p Empty.elim h :=
    (positive_bundle_value hp he.price_ne_zero hpos).trans_le (he.budget h)
  simpa [wealth] using proposition_15_4_individual he (hX h) (hc h) hw hy hb

end Kreps.EfficiencyAndCore
