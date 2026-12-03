/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.ProfitContinuity

/-!
# Uniqueness and Hotelling's lemma

Kreps, Propositions 9.21–9.22, pp. 218–219. Uniqueness is needed only at the
price being differentiated. The production set need not be convex.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice Consumer Filter Topology
open scoped Pointwise

variable {k : ℕ}

/-- Upper hemicontinuity gives continuity of any local selection at a singleton fiber. -/
theorem continuousAt_selection_of_singleton {P X : Type*}
    [TopologicalSpace P] [TopologicalSpace X] {A : P → Set X} {s : P → X} {p : P}
    (hu : UpperHemicontinuousAt A p) (hs : ∀ᶠ q in 𝓝 p, s q ∈ A q)
    (hone : A p = {s p}) : ContinuousAt s p := by
  rw [continuousAt_def]
  intro U hU
  obtain ⟨V, hVU, hVo, hpV⟩ := mem_nhds_iff.mp hU
  have hv := hu.forall_isOpen V hVo (by simpa only [hone, Set.singleton_subset_iff] using hpV)
  filter_upwards [hv, hs] with q hq hsq
  exact hVU (hq hsq)

/-- Closed technologies have a sequentially closed supply graph on the entire price space. -/
theorem supply_sequentialUpper {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z) :
    SequentialUpper (supply Z) := by
  apply parametricMaxima_sequentialUpper (A := fun _ : Fin k → ℝ => Z)
    (F := fun p z => p ⬝ᵥ z)
  · intro p z p₀ zlim _ hz hm
    exact hcl.mem_of_tendsto hz (Eventually.of_forall hm)
  · intro p p₀ _ z hz
    exact ⟨fun _ => z, Eventually.of_forall fun _ => hz, tendsto_const_nhds⟩
  · fun_prop

/-- The locally bounded profit upper sections yield upper hemicontinuity of supply. -/
theorem supply_upperHemicontinuousAt {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hne : Z.Nonempty) {p : Fin k → ℝ}
    (hfin : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) :
    UpperHemicontinuousAt (supply Z) p := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨R, hR⟩ := locally_bounded_profit_upper_sections_of_locally_finite hz₀ hfin
  apply sequentialUpper_upperHemicontinuousAt (supply_sequentialUpper hcl)
    (isCompact_closedBall (0 : Fin k → ℝ) R).isSeqCompact
  filter_upwards [hR] with q hq
  intro z hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using hq z ⟨hz.1, hz.2 z₀ hz₀⟩

/-- Proposition 9.22: a singleton at one positive price implies differentiability there. -/
theorem proposition_9_22 {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    {p z : Fin k → ℝ}
    (hfin : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z))
    (hone : supply Z p = {z}) : HasFDerivAt (profit Z) (dualityDotCLM z) p := by
  classical
  have hz : z ∈ supply Z p := hone ▸ Set.mem_singleton z
  have hne : Z.Nonempty := ⟨z, hz.1⟩
  let s : (Fin k → ℝ) → (Fin k → ℝ) := fun q =>
    if h : (supply Z q).Nonempty then h.choose else z
  have hs : ∀ᶠ q in 𝓝 p, s q ∈ supply Z q := by
    filter_upwards [eventually_eventually_nhds.mpr hfin] with q hq
    have h := supply_nonempty_of_locally_finite hcl hne hq
    simpa only [s, dite_eq_left h] using h.choose_spec
  have hsp : s p = z := by simpa only [hone, Set.mem_singleton_iff] using hs.self_of_nhds
  have hc := continuousAt_selection_of_singleton
    (supply_upperHemicontinuousAt hcl hne hfin)
    hs (hone.trans (by rw [hsp]))
  simpa only [hsp] using hotelling_of_continuousAt hs hc

/-- Corollary 9.21: local finite differentiability determines the sole optimal netput. -/
theorem proposition_9_21 {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hne : Z.Nonempty) {p : Fin k → ℝ}
    (hfin : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z))
    (hd : DifferentiableAt ℝ (profit Z) p) :
    ∃ z, supply Z p = {z} ∧ fderiv ℝ (profit Z) p = dualityDotCLM z := by
  have hsupport : supportFn (-Z) = -profit Z := by
    funext q
    rw [Pi.neg_apply, profit_eq_neg_supportFn, neg_neg]
  have hb : ∀ᶠ q in 𝓝 p, BddBelow ((fun x => q ⬝ᵥ x) '' (-Z)) :=
    hfin.mono fun q hq => (bddAbove_iff_bddBelow_neg Z q).mp hq
  have hd' : DifferentiableAt ℝ (supportFn (-Z)) p := by rw [hsupport]; exact hd.neg
  obtain ⟨x, hx, hu, hg⟩ := duality_unique_of_differentiable hcl.neg hne.neg ⟨hb, hd'⟩
  have harg : supportArgmin (-Z) p = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hx, hu⟩
  refine ⟨-x, by rw [supply_eq_neg_supportArgmin, harg, Set.neg_singleton], ?_⟩
  have hpderiv : HasFDerivAt (profit Z) (-dualityDotCLM x) p := by
    have h := (hg ▸ hd'.hasFDerivAt).neg
    simpa only [hsupport, neg_neg] using h
  rw [hpderiv.fderiv]
  ext q
  simp [dualityDotCLM_apply]

/-- Proposition 9.22 in equivalence form, with the printed local-finiteness proviso. -/
theorem proposition_9_22_iff {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hne : Z.Nonempty) {p : Fin k → ℝ}
    (hfin : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) :
    DifferentiableAt ℝ (profit Z) p ↔ ∃ z, supply Z p = {z} := by
  constructor
  · intro hd
    obtain ⟨z, hz, _⟩ := proposition_9_21 hcl hne hfin hd
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    exact (proposition_9_22 hcl hfin hz).differentiableAt

/-- Problem 9.3: Berge's conclusions hold throughout a neighborhood of local finite profit. -/
theorem problem_9_3 {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z) (hne : Z.Nonempty)
    {p : Fin k → ℝ} (hfin : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) :
    ∀ᶠ q in 𝓝 p, (supply Z q).Nonempty ∧ UpperHemicontinuousAt (supply Z) q ∧
      ContinuousAt (profit Z) q := by
  filter_upwards [eventually_eventually_nhds.mpr hfin] with q hq
  exact ⟨supply_nonempty_of_locally_finite hcl hne hq,
    supply_upperHemicontinuousAt hcl hne hq, profit_continuousAt_of_locally_finite hne hq⟩

/-- Proposition 9.9's continuous supply function conclusion. -/
theorem proposition_9_9_singleton {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hrec : RecessionProperty Z) {s : posPrices k → Fin k → ℝ}
    (hs : ∀ p, supply Z p.val = {s p}) : Continuous s := by
  have hne : Z.Nonempty := by
    let p : posPrices k := ⟨1, fun _ => one_pos⟩
    exact ⟨s p, (show s p ∈ supply Z p.val from hs p ▸ Set.mem_singleton _).1⟩
  obtain ⟨_, hu, hb, _⟩ := proposition_9_9 hcl hne hrec
  have heq : (fun p : posPrices k => supply Z p.val) = fun p => {s p} := funext hs
  rw [heq] at hu hb
  exact continuous_of_singleton_correspondence hu hb

end Kreps.CompetitiveFirms
