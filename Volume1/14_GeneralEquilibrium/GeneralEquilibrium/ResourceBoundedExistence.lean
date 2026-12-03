/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.BoundedEquilibriumExistence
import GeneralEquilibrium.InteriorExcessDemand

/-!
# Existence with bounded aggregate resources

Kreps I, Proposition 14.10, pp. 345–346. Closedness of consumption sets is explicit:
it is needed for compactness of the bounded auxiliary economy and is absent from
the literal printed statement. The corrected theorem truncates consumers and firms,
uses Proposition 14.9, and extends optimality using semi-strict preferences.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology
open scoped BigOperators

/-- The strict-improvement clause of semi-strict quasi-concavity, in ambient coordinates.
Together with `QuasiconcaveOn`, this is the Chapter 2 definition after restricting to the domain. -/
def SemiStrictImprovement {k : ℕ} (X : Set (Fin k → ℝ)) (u : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, u x < u y → ∀ t : ℝ, 0 < t → t < 1 →
    u x < u ((1 - t) • x + t • y)

/-- Mixtures with sufficiently small positive weight remain inside a ball around the origin. -/
theorem exists_small_mixture {k : ℕ} (x y : Fin k → ℝ) {R : ℝ} (hx : ‖x‖ < R) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ‖(1 - t) • x + t • y‖ < R := by
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : Tendsto (fun n => (1 - t n) • x + t n • y) atTop (𝓝 x) := by
    have h1 : Tendsto (fun n => (1 : ℝ) - t n) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
    simpa only [one_smul, zero_smul, add_zero] using
      (h1.smul (tendsto_const_nhds (x := x))).add (ht.smul (tendsto_const_nhds (x := y)))
  have hn := ((continuous_norm.tendsto x).comp hm).eventually (gt_mem_nhds hx)
  have hsmall := ht.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨n, hn, hsmall⟩ := (hn.and hsmall).exists
  exact ⟨t n, by dsimp [t]; positivity, hsmall, hn⟩

/-- A maximizer strictly inside the artificial bound is a global maximizer under
semi-strict preferences. This is the nonbinding-truncation step of Proposition 14.10. -/
theorem maximizer_untruncate {k : ℕ} {X : Set (Fin k → ℝ)} {u : (Fin k → ℝ) → ℝ}
    (hX : Convex ℝ X) (hu : SemiStrictImprovement X u) {x : Fin k → ℝ} {R : ℝ}
    (hx : x ∈ X) (hxR : ‖x‖ < R)
    (hmax : ∀ y ∈ X, ‖y‖ ≤ R → u y ≤ u x) : ∀ y ∈ X, u y ≤ u x := by
  intro y hy
  by_contra hn
  have hbetter := lt_of_not_ge hn
  obtain ⟨t, ht0, ht1, hmix⟩ := exists_small_mixture x y hxR
  have hmem := hX hx hy (sub_nonneg.mpr ht1.le) ht0.le (by ring)
  exact not_lt_of_ge (hmax _ hmem hmix.le) (hu x hx y hy hbetter t ht0 ht1)

/-- Linear profit has the strict-improvement property on every production set. -/
theorem linearPayoff_semistrict {k : ℕ} (X : Set (Fin k → ℝ)) (p : Fin k → ℝ) :
    SemiStrictImprovement X (fun z => p ⬝ᵥ z) := by
  intro x _ y _ hxy t ht _
  change p ⬝ᵥ x < p ⬝ᵥ ((1 - t) • x + t • y)
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
  change p ⬝ᵥ x < (1 - t) * (p ⬝ᵥ x) + t * (p ⬝ᵥ y)
  nlinarith [mul_pos ht (sub_pos.mpr hxy)]

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- Primitive assumptions of Proposition 14.10, with the necessary closed-consumption
qualification. The resource bound is the source's bound on each feasible production plan. -/
structure ResourceBoundedEconomyHyp (E : Economy H F k) : Prop where
  /-- Closedness makes the truncated consumption spaces compact. -/
  consumption_closed : ∀ h, IsClosed (E.consumption h)
  /-- Consumption spaces are convex. -/
  consumption_convex : ∀ h, Convex ℝ (E.consumption h)
  /-- Only nonnegative commodity bundles are consumed. -/
  consumption_nonneg : ∀ h, E.consumption h ⊆ Set.Ici 0
  /-- Endowments are interior. -/
  endowment_interior : ∀ h, E.endowment h ∈ interior (E.consumption h)
  /-- Preferences have continuous utility representations. -/
  utility_continuous : ∀ h, ContinuousOn (E.utility h) (E.consumption h)
  /-- The weak part of semi-strictly convex preferences. -/
  utility_quasiconcave : ∀ h, QuasiconcaveOn ℝ (E.consumption h) (E.utility h)
  /-- The strict-improvement part of semi-strictly convex preferences. -/
  utility_semistrict : ∀ h, SemiStrictImprovement (E.consumption h) (E.utility h)
  /-- Technologies retain the standing closedness assumption. -/
  production_closed : ∀ f, IsClosed (E.production f)
  /-- Technologies are convex. -/
  production_convex : ∀ f, Convex ℝ (E.production f)
  /-- Zero production is feasible. -/
  production_zero : ∀ f, (0 : Fin k → ℝ) ∈ E.production f
  /-- Source condition (c), using explicit Euclidean length. -/
  resource_bound : ∃ B : ℝ, ∀ z : F → Fin k → ℝ,
    (∀ f, z f ∈ E.production f) → (∀ i, 0 ≤ (∑ h, E.endowment h i) + ∑ f, z f i) →
    ∀ f, euclideanBundleNorm (z f) ≤ B

/-- The coordinate norm is bounded by the Euclidean norm used in the resource hypothesis. -/
theorem coordinateNorm_le_euclideanBundleNorm {k : ℕ} (x : Fin k → ℝ) :
    ‖x‖ ≤ euclideanBundleNorm x := by
  have hnon : 0 ≤ euclideanBundleNorm x := norm_nonneg _
  exact (pi_norm_le_iff_of_nonneg hnon).mpr fun i => coordinate_abs_le_euclideanBundleNorm x i

/-- A nonnegative household bundle is bounded in norm by the aggregate resource vector
whenever the aggregate of household bundles is componentwise below that vector. -/
theorem household_norm_le_resources (x : H → Fin k → ℝ) (r : Fin k → ℝ)
    (hx : ∀ h i, 0 ≤ x h i) (hclear : ∀ i, ∑ h, x h i ≤ r i) (h : H) :
    ‖x h‖ ≤ ‖r‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg r)).mpr
  intro i
  have hi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hx j i)
    (Finset.mem_univ h)
  rw [Real.norm_of_nonneg (hx h i)]
  exact (hi.trans (hclear i)).trans ((le_abs_self _).trans (norm_le_pi_norm r i))

/-- Truncate the original consumption and production sets by a common closed ball.
Endowments, utilities and ownership are unchanged. -/
noncomputable def truncatedEconomy (E : Economy H F k) (R : ℝ) (hR : 0 ≤ R)
    (he : ∀ h, ‖E.endowment h‖ ≤ R) (hz : ∀ f, (0 : Fin k → ℝ) ∈ E.production f) :
    Economy H F k where
  consumption := fun h => E.consumption h ∩ Metric.closedBall 0 R
  utility := E.utility
  endowment := E.endowment
  endowment_mem := fun h => ⟨E.endowment_mem h, mem_closedBall_zero_iff.mpr (he h)⟩
  production := fun f => E.production f ∩ Metric.closedBall 0 R
  production_nonempty := fun f => ⟨0, hz f, Metric.mem_closedBall_self hR⟩
  share := E.share
  share_nonneg := E.share_nonneg
  share_sum := E.share_sum

/-- The closed truncated economy satisfies every primitive hypothesis of Proposition 14.9. -/
theorem truncatedEconomy_bounded {E : Economy H F k} (hE : ResourceBoundedEconomyHyp E)
    {R : ℝ} (hR : 0 < R) (he : ∀ h, ‖E.endowment h‖ < R) :
    BoundedEconomyHyp (truncatedEconomy E R hR.le (fun h => (he h).le) hE.production_zero) := by
  constructor
  · intro h
    exact (isCompact_closedBall (0 : Fin k → ℝ) R).of_isClosed_subset
      ((hE.consumption_closed h).inter Metric.isClosed_closedBall) Set.inter_subset_right
  · intro h
    exact (hE.consumption_convex h).inter (convex_closedBall _ _)
  · intro h
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.inter_mem (mem_interior_iff_mem_nhds.mp (hE.endowment_interior h))
      (Metric.closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr (he h)))
  · intro h
    exact (hE.utility_continuous h).mono Set.inter_subset_left
  · intro h
    rw [quasiconcaveOn_iff_min_le]
    have hqc := quasiconcaveOn_iff_min_le.mp (hE.utility_quasiconcave h)
    refine ⟨(hE.consumption_convex h).inter (convex_closedBall _ _), ?_⟩
    intro x hx y hy a b ha hb hab
    exact hqc.2 hx.1 hy.1 ha hb hab
  · intro f
    exact (isCompact_closedBall (0 : Fin k → ℝ) R).of_isClosed_subset
      ((hE.production_closed f).inter Metric.isClosed_closedBall) Set.inter_subset_right
  · intro f
    exact (hE.production_convex f).inter (convex_closedBall _ _)
  · intro f
    exact ⟨hE.production_zero f, Metric.mem_closedBall_self hR.le⟩

/-- Corrected Proposition 14.10: bounded aggregate resources give equilibrium from
economic primitives when the consumption sets are closed. The resource bound is used
to prove that every artificial truncation is slack at the bounded-economy equilibrium. -/
theorem proposition_14_10_closed_consumption {E : Economy H F k}
    (hE : ResourceBoundedEconomyHyp E) (hk : 0 < k) :
    ∃ p ∈ priceSimplex k, ∃ x z, WalrasianEquilibrium E p x z := by
  obtain ⟨B₀, hB₀⟩ := hE.resource_bound
  let B : ℝ := max B₀ 0
  let A : ℝ := ‖∑ h, E.endowment h‖
  let R : ℝ := A + (Fintype.card F + 1) * B + 1
  have hB : 0 ≤ B := le_max_right _ _
  have hA : 0 ≤ A := norm_nonneg _
  have hF : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  have hR : 0 < R := by dsimp [R]; positivity
  have hAR : A < R := by
    have hprod := mul_nonneg (show (0 : ℝ) ≤ Fintype.card F + 1 by positivity) hB
    dsimp [R]
    linarith
  have hBR : B < R := by
    have hFB := mul_nonneg hF hB
    dsimp [R]
    nlinarith
  have htotalR : A + Fintype.card F * B < R := by dsimp [R]; linarith
  have hend : ∀ h i, 0 ≤ E.endowment h i :=
    fun h => hE.consumption_nonneg h (E.endowment_mem h)
  have heA : ∀ h, ‖E.endowment h‖ ≤ A := fun h =>
    household_norm_le_resources E.endowment (∑ h, E.endowment h) hend
      (fun i => by simp only [Finset.sum_apply, le_refl]) h
  have heR : ∀ h, ‖E.endowment h‖ < R := fun h => (heA h).trans_lt hAR
  let E' := truncatedEconomy E R hR.le (fun h => (heR h).le) hE.production_zero
  have hE' : BoundedEconomyHyp E' := truncatedEconomy_bounded hE hR heR
  obtain ⟨p, hp, x, z, hW⟩ := proposition_14_9 hE' hk
  have hxm : ∀ h, x h ∈ E.consumption h := fun h => (hW.consumption_mem h).1
  have hzm : ∀ f, z f ∈ E.production f := fun f => (hW.production_mem f).1
  have hxnonneg : ∀ h i, 0 ≤ x h i := fun h => hE.consumption_nonneg h (hxm h)
  have hresource_nonneg : ∀ i, 0 ≤ (∑ h, E.endowment h i) + ∑ f, z f i := by
    intro i
    exact (Finset.sum_nonneg fun h (_ : h ∈ Finset.univ) => hxnonneg h i).trans (hW.clearing i)
  have hzB : ∀ f, ‖z f‖ ≤ B := fun f =>
    (coordinateNorm_le_euclideanBundleNorm (z f)).trans
      ((hB₀ z hzm hresource_nonneg f).trans (le_max_left _ _))
  have hresource : ‖(∑ h, E.endowment h) + ∑ f, z f‖ ≤ A + Fintype.card F * B := by
    calc ‖(∑ h, E.endowment h) + ∑ f, z f‖ ≤ A + ‖∑ f, z f‖ := norm_add_le _ _
      _ ≤ A + ∑ f, ‖z f‖ := add_le_add le_rfl (norm_sum_le _ _)
      _ ≤ A + Fintype.card F * B := by
        apply add_le_add le_rfl
        simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
          Finset.sum_le_sum (fun f (_ : f ∈ Finset.univ) => hzB f)
  have hxR : ∀ h, ‖x h‖ < R := by
    intro h
    apply (household_norm_le_resources x ((∑ h, E.endowment h) + ∑ f, z f)
      hxnonneg (fun i => ?_) h).trans_lt (hresource.trans_lt htotalR)
    simpa only [Pi.add_apply, Finset.sum_apply, E', truncatedEconomy] using hW.clearing i
  refine ⟨p, hp, x, z, hxm, hW.budget, ?_, hzm, ?_, hW.clearing⟩
  · intro h y hy hb
    let C := linearBudget (E.consumption h) (fun _ => wealth E p z h) p
    have hCv : Convex ℝ C := linearBudget_convex (hE.consumption_convex h) _ _
    have hCs : SemiStrictImprovement C (E.utility h) :=
      fun a ha b hb hab t ht0 ht1 => hE.utility_semistrict h a ha.1 b hb.1 hab t ht0 ht1
    have hmax : ∀ a ∈ C, ‖a‖ ≤ R → E.utility h a ≤ E.utility h (x h) := by
      intro a ha haR
      exact hW.consumer_optimal h a ⟨ha.1, mem_closedBall_zero_iff.mpr haR⟩ ha.2
    exact maximizer_untruncate hCv hCs ⟨hxm h, hW.budget h⟩ (hxR h) hmax y ⟨hy, hb⟩
  · intro f y hy
    exact maximizer_untruncate (hE.production_convex f) (linearPayoff_semistrict _ p)
      (hzm f) ((hzB f).trans_lt hBR)
      (fun a ha haR => hW.firm_optimal f a ⟨ha, mem_closedBall_zero_iff.mpr haR⟩) y hy

/-- Pure exchange automatically satisfies the production-resource condition. -/
theorem pureExchange_resource_bound (E : Economy H Empty k) :
    ∃ B : ℝ, ∀ z : Empty → Fin k → ℝ, (∀ f, z f ∈ E.production f) →
      (∀ i, 0 ≤ (∑ h, E.endowment h i) + ∑ f, z f i) →
      ∀ f, euclideanBundleNorm (z f) ≤ B :=
  ⟨0, fun _ _ _ f => nomatch f⟩

/-- The source's pure-exchange specialization, with closed consumption spaces explicit. -/
theorem proposition_14_10_pure_exchange (E : Economy H Empty k) (hk : 0 < k)
    (hXc : ∀ h, IsClosed (E.consumption h)) (hXv : ∀ h, Convex ℝ (E.consumption h))
    (hXn : ∀ h, E.consumption h ⊆ Set.Ici 0)
    (hei : ∀ h, E.endowment h ∈ interior (E.consumption h))
    (huc : ∀ h, ContinuousOn (E.utility h) (E.consumption h))
    (huq : ∀ h, QuasiconcaveOn ℝ (E.consumption h) (E.utility h))
    (hus : ∀ h, SemiStrictImprovement (E.consumption h) (E.utility h)) :
    ∃ p ∈ priceSimplex k, ∃ x z, WalrasianEquilibrium E p x z :=
  proposition_14_10_closed_consumption
    ⟨hXc, hXv, hXn, hei, huc, huq, hus, (fun f => nomatch f),
      (fun f => nomatch f), (fun f => nomatch f), pureExchange_resource_bound E⟩ hk

end Kreps.GeneralEquilibrium
