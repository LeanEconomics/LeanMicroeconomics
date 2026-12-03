/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ProducerConsumerSurplus.NoIncomeEffects

/-!
# Continuity of a uniquely determined quantity

Kreps I, Proposition 12.10(c), p. 298. Only the quantity of the varying-price good
must be unique. Other coordinates may have many optimizers. Compact local bounds
and closed graphs supply upper hemicontinuity, and a continuous coordinate map
then gives continuity of any selected quantity at the reference price.

The compact-bound and closed-graph arguments follow the existing Chapter 10
`DemandContinuity` development at commit `1ebcd70`, specialized here to an arbitrary
weakly attainable fixed target. No extra chapter package is required.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice MeasureTheory Filter Topology

variable {k : ℕ}

/-- Upper hemicontinuity and a unique projected value imply continuity of every local
projected selection. The complete optimizer need not be unique. -/
theorem projected_selection_continuousAt {P X : Type*} [TopologicalSpace P]
    [TopologicalSpace X] {A : P → Set X} {p : P} (hA : UpperHemicontinuousAt A p)
    (g : X → ℝ) (hg : Continuous g) (q : P → ℝ)
    (hs : g '' A p = {q p}) (hq : ∀ᶠ t in 𝓝 p, q t ∈ g '' A t) :
    ContinuousAt q p := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ho : IsOpen (g ⁻¹' Metric.ball (q p) ε) := Metric.isOpen_ball.preimage hg
  have hb : A p ⊆ g ⁻¹' Metric.ball (q p) ε := by
    intro x hx
    have he : g x = q p := Set.mem_singleton_iff.mp (hs ▸ ⟨x, hx, rfl⟩)
    simpa [he] using hε
  filter_upwards [hA.forall_isOpen _ ho hb, hq] with t ht hqt
  obtain ⟨x, hx, heq⟩ := hqt
  rw [← heq]
  exact ht hx

/-- The fixed-target Hicksian correspondence has a closed graph along an own-price line. -/
theorem hicksian_priceLine_sequentialUpper {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (p : Fin k → ℝ) (i : Fin k) (v : ℝ) :
    ConsumerDemand.SequentialUpper (fun t => hicksianDemand u (PriceLine p i t) v) := by
  intro t x t₀ x₀ ht hx hm
  have hclosed := isClosed_empConstraintSet hu v
  have hx₀ : x₀ ∈ empConstraintSet u v :=
    hclosed.mem_of_tendsto hx (Eventually.of_forall fun n => (hm n).1)
  refine ⟨hx₀, ?_⟩
  intro z hz
  have hc : Continuous (fun q : ℝ × (Fin k → ℝ) => PriceLine p i q.1 ⬝ᵥ q.2) := by
    unfold PriceLine dotProduct
    fun_prop
  exact le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp (ht.prodMk_nhds hx))
    (hc.continuousAt.tendsto.comp (ht.prodMk_nhds tendsto_const_nhds))
    (Eventually.of_forall fun n => (hm n).2 z hz)

/-- Positive prices and a feasible target give a compact container for all nearby Hicksian
minimizers, without convex preferences or uniqueness of any coordinate. -/
theorem hicksian_priceLine_local_bound (u : (Fin k → ℝ) → ℝ) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) (i : Fin k) (v : ℝ)
    (hv : ∃ z ∈ nonnegOrthant k, v ≤ u z) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ K : Set (Fin k → ℝ), IsCompact K ∧
      ∀ᶠ t in 𝓝 t₀, hicksianDemand u (PriceLine p i t) v ⊆ K := by
  obtain ⟨z, hz, hvz⟩ := hv
  let r := PriceLine p i t₀
  have hr := priceLine_positive hp i ht₀
  refine ⟨budgetSet r (4 * (r ⬝ᵥ z)), isCompact_budgetSet hr _, ?_⟩
  have hprices : ∀ᶠ t in 𝓝 t₀, ∀ j,
      r j / 2 ≤ PriceLine p i t j ∧ PriceLine p i t j ≤ 2 * r j := by
    rw [eventually_all]
    intro j
    have hc : Continuous (fun t => PriceLine p i t j) := by unfold PriceLine; fun_prop
    have hlo := hc.continuousAt.eventually
      (eventually_gt_nhds (show r j / 2 < PriceLine p i t₀ j by dsimp [r]; linarith [hr j]))
    have hhi := hc.continuousAt.eventually
      (eventually_lt_nhds (show PriceLine p i t₀ j < 2 * r j by dsimp [r]; linarith [hr j]))
    filter_upwards [hlo, hhi] with t htlo hthi
    exact ⟨htlo.le, hthi.le⟩
  filter_upwards [hprices] with t ht
  intro x hx
  have hmin := hx.2 z ⟨hz, hvz⟩
  have hlo : r ⬝ᵥ x ≤ 2 * (PriceLine p i t ⬝ᵥ x) := by
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    nlinarith [(ht j).1, hx.1.1 j]
  have hhi : PriceLine p i t ⬝ᵥ z ≤ 2 * (r ⬝ᵥ z) := by
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    nlinarith [(ht j).2, hz j]
  exact ⟨hx.1.1, by linarith⟩

/-- The primitive fixed-target consumer problem is upper hemicontinuous in own-price. -/
theorem hicksian_priceLine_upperHemicontinuousAt {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    (i : Fin k) (v : ℝ) (hv : ∃ z ∈ nonnegOrthant k, v ≤ u z)
    {t : ℝ} (ht : 0 < t) :
    UpperHemicontinuousAt (fun s => hicksianDemand u (PriceLine p i s) v) t := by
  obtain ⟨K, hK, hb⟩ := hicksian_priceLine_local_bound u hp i v hv ht
  exact ConsumerDemand.sequentialUpper_upperHemicontinuousAt
    (hicksian_priceLine_sequentialUpper hu p i v) hK.isSeqCompact hb

/-- **Proposition 12.10(c):** a singleton quantity of one good differentiates expenditure
in that good's price, even when the remaining coordinates are not uniquely determined. -/
theorem proposition_12_10c {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    (i : Fin k) (v : ℝ) {t q : ℝ} (ht : 0 < t)
    (hs : HicksianGood u p i v t = {q}) :
    HasDerivAt (fun s => expenditure u (PriceLine p i s) v) q t := by
  have hq : q ∈ HicksianGood u p i v t := by rw [hs]; rfl
  obtain ⟨x, hx, _⟩ := hq
  have hv : ∃ z ∈ nonnegOrthant k, v ≤ u z := ⟨x, hx.1⟩
  obtain ⟨h, hh, _⟩ := proposition_12_10d hu hp i v hv
  have he : h t = q := Set.mem_singleton_iff.mp (hs ▸ hh t ht)
  have hc : ContinuousAt h t := by
    apply projected_selection_continuousAt
      (hicksian_priceLine_upperHemicontinuousAt hu hp i v hv ht) (fun x => x i)
      (continuous_apply i) h
    · change HicksianGood u p i v t = {h t}
      rw [he, hs]
    · filter_upwards [Ioi_mem_nhds ht] with s hst
      exact hh s hst
  rw [← he]
  apply hasDerivAt_of_continuous_support (Ioi_mem_nhds ht) hc
  intro s hs' r hr
  exact hicksian_quantity_support u hp i v hr (hh s hs')

/-- The ambient-vector and nonnegative-subtype consumer problems have identical maximizers. -/
theorem walrasian_subtype_mem_iff (u : (Fin k → ℝ) → ℝ) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) {y : ℝ} (hy : 0 ≤ y)
    (x : ConsumerDemand.NonnegativeOrthant k) :
    x ∈ ConsumerDemand.MarshallianDemand (fun z => u z.val) ⟨p, hp⟩ ⟨y, hy⟩ ↔
      x.val ∈ walrasianDemand u p y := by
  constructor
  · intro hx
    refine ⟨⟨x.property, hx.1⟩, ?_⟩
    intro z hz
    exact hx.2 ⟨z, hz.1⟩ hz.2
  · intro hx
    refine ⟨hx.1.2, ?_⟩
    intro z hz
    exact hx.2 z.val ⟨z.property, hz⟩

/-- Projected quantities are unchanged by the ambient/subtype bridge. -/
theorem marshallianGood_eq_subtype_image (u : (Fin k → ℝ) → ℝ) (i : Fin k)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) {y : ℝ} (hy : 0 ≤ y) :
    MarshallianGood u i p y = (fun x : ConsumerDemand.NonnegativeOrthant k => x.val i) ''
      ConsumerDemand.MarshallianDemand (fun z => u z.val) ⟨p, hp⟩ ⟨y, hy⟩ := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.1.1⟩, (walrasian_subtype_mem_iff u hp hy _).mpr hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val, (walrasian_subtype_mem_iff u hp hy x).mp hx, rfl⟩

/-- Singleton demand for the relevant good is continuous on the price interval, including
zero income. No uniqueness of the other consumption coordinates is needed. -/
theorem marshallian_quantity_continuousOn {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    (i : Fin k) {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 ≤ y)
    (d : ℝ → ℝ) (hs : ∀ t ∈ Set.uIcc a b,
      MarshallianGood u i (PriceLine p i t) y = {d t}) : ContinuousOn d (Set.uIcc a b) := by
  have hu' : Continuous (fun x : ConsumerDemand.NonnegativeOrthant k => u x.val) := by
    exact (continuousOn_iff_continuous_domRestrict.mp hu).comp
      (continuous_subtype_val.subtype_mk fun x => x.property)
  let θ : Set.uIcc a b → ConsumerDemand.PriceIncome k := fun t =>
    (⟨PriceLine p i t.val, priceLine_positive hp i ((lt_min ha hb).trans_le t.property.1)⟩,
      ⟨y, hy⟩)
  have hθ : Continuous θ := by
    unfold θ PriceLine
    fun_prop
  let A := fun t : Set.uIcc a b =>
    ConsumerDemand.MarshallianDemand (fun x => u x.val) (θ t).1 (θ t).2
  have hA : ∀ t, UpperHemicontinuousAt A t := fun t =>
    (ConsumerDemand.marshallianDemand_upperHemicontinuous hu' (θ t)).comp hθ.continuousAt
  have hsingle : ∀ t : Set.uIcc a b,
      (fun x : ConsumerDemand.NonnegativeOrthant k => x.val i) '' A t = {d t.val} := by
    intro t
    rw [← marshallianGood_eq_subtype_image u i (θ t).1.property hy]
    exact hs t.val t.property
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro t
  apply projected_selection_continuousAt (hA t)
    (fun x : ConsumerDemand.NonnegativeOrthant k => x.val i)
    ((continuous_apply i).comp continuous_subtype_val)
    (fun s : Set.uIcc a b => d s.val) (hsingle t)
  exact Eventually.of_forall fun s => by rw [hsingle s]; rfl

end Kreps.ProducerConsumerSurplus
