/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TopkisDynamicStochastic.StochasticOrderBasics

/-!
# Increasing functions on the support, images and products (Topkis, Subsection 3.9.1)

The value functions of Subsection 3.9.2 are defined and increasing on the set `D` of possible states
only, while the stochastic properties of p. 159 are stated with increasing subsets of all of `ℝⁿ`.
The book applies Corollary 3.9.1 across this gap without comment. The step is correct:

* `exists_measurable_upperSet_extension`: a Borel set that is increasing within a Borel set `D` is
  the trace on `D` of a Borel increasing set of the whole space. The proof uses Lusin's separation
  theorem for analytic sets, and works in every Polish space with a closed order.
* `corollary_3_9_1_a_support` and its companions: the forward directions of Corollary 3.9.1 for
  functions that are increasing and measurable on `D`, for distributions concentrated on `D`.

The module also contains images under increasing maps, and the remark of p. 162 on random vectors
with independent components (`claim_3_9_product_increasing`).
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.SupermodularFunctions

/-! ### Extension of increasing sets -/

/-- One separation step: a Borel set `B` disjoint from an analytic decreasing set `L` has a Borel
superset that contains all points above points of `B` and is still disjoint from `L`. -/
theorem stoch_separation_step {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E]
    [BorelSpace E] [Preorder E] [OrderClosedTopology E] {B L : Set E} (hB : MeasurableSet B)
    (hL : AnalyticSet L) (hlow : IsLowerSet L) (hBL : Disjoint B L) :
    ∃ B' : Set E, MeasurableSet B' ∧ (∀ b ∈ B, ∀ x, b ≤ x → x ∈ B') ∧ Disjoint B' L := by
  have hU : AnalyticSet (Prod.snd '' ({p : E × E | p.1 ≤ p.2} ∩ Prod.fst ⁻¹' B)) :=
    ((isClosed_le continuous_fst continuous_snd).measurableSet.inter
      (measurable_fst hB)).analyticSet_image measurable_snd
  have hdis : Disjoint (Prod.snd '' ({p : E × E | p.1 ≤ p.2} ∩ Prod.fst ⁻¹' B)) L := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨b, x⟩, ⟨hbx, hb⟩, rfl⟩ hx
    exact Set.disjoint_left.1 hBL hb (hlow hbx hx)
  obtain ⟨u, hu, hdu, hum⟩ := hU.measurablySeparable hL hdis
  exact ⟨u, hum, fun b hb x hbx => hu ⟨(b, x), ⟨hbx, hb⟩, rfl⟩, hdu.symm⟩

/-- **Borel increasing sets extend.** Let `D` be a Borel subset of a Polish space with a closed
order, and let `A ⊆ D` be a Borel set that is increasing within `D`. Then `A = S ∩ D` for a Borel
increasing set `S` of the whole space. -/
theorem exists_measurable_upperSet_extension {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] [Preorder E] [OrderClosedTopology E] {D A : Set E}
    (hD : MeasurableSet D) (hA : MeasurableSet A) (hAD : A ⊆ D)
    (hup : ∀ a ∈ A, ∀ b ∈ D, a ≤ b → b ∈ A) :
    ∃ S : Set E, IsUpperSet S ∧ MeasurableSet S ∧ S ∩ D = A := by
  set L : Set E := Prod.fst '' ({p : E × E | p.1 ≤ p.2} ∩ Prod.snd ⁻¹' (D \ A)) with hLdef
  have hL : AnalyticSet L :=
    ((isClosed_le continuous_fst continuous_snd).measurableSet.inter
      (measurable_snd (hD.diff hA))).analyticSet_image measurable_fst
  have hlow : IsLowerSet L := by
    rintro x y hyx ⟨⟨a, c⟩, ⟨hac, hc⟩, rfl⟩
    exact ⟨(y, c), ⟨le_trans hyx hac, hc⟩, rfl⟩
  have hAL : Disjoint A L := by
    rw [Set.disjoint_left]
    rintro _ ha ⟨⟨a, c⟩, ⟨hac, hc⟩, rfl⟩
    exact hc.2 (hup a ha c hc.1 hac)
  choose! next h1 h2 h3 using fun (B : Set E) (hB : MeasurableSet B ∧ Disjoint B L) =>
    stoch_separation_step hB.1 hL hlow hB.2
  let F : ℕ → Set E := fun n => Nat.rec A (fun _ B => next B) n
  have hF : ∀ n, MeasurableSet (F n) ∧ Disjoint (F n) L := by
    intro n
    induction n with
    | zero => exact ⟨hA, hAL⟩
    | succ n ih => exact ⟨h1 _ ih, h3 _ ih⟩
  refine ⟨⋃ n, F n, ?_, MeasurableSet.iUnion fun n => (hF n).1, ?_⟩
  · intro x y hxy hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨n + 1, h2 _ (hF n) x hn y hxy⟩
  · refine Set.Subset.antisymm ?_ fun a ha => ⟨Set.mem_iUnion.2 ⟨0, ha⟩, hAD ha⟩
    rintro x ⟨hx, hxD⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    by_contra hxA
    exact Set.disjoint_left.1 (hF n).2 hn ⟨(x, x), ⟨le_refl x, hxD, hxA⟩, rfl⟩

/-! ### Distributions concentrated on a set -/

/-- The expectation on the support is the expectation over the subtype. -/
theorem stoch_integral_comap {E : Type*} [MeasurableSpace E] {μ : Measure E} {D : Set E}
    (hD : MeasurableSet D) (hμ : μ Dᶜ = 0) (h : E → ℝ) :
    ∫ x : D, h x ∂(μ.comap Subtype.val) = ∫ w, h w ∂μ := by
  rw [integral_subtype_comap hD h, Measure.restrict_eq_self_of_ae_mem]
  exact mem_ae_iff.2 hμ

/-- A probability measure concentrated on `D` is a probability measure on the subtype `D`. -/
theorem stoch_comap_probability {E : Type*} [MeasurableSpace E] {μ : Measure E} {D : Set E}
    (hD : MeasurableSet D) (hμ : μ Dᶜ = 0) (hp : IsProbabilityMeasure μ) :
    IsProbabilityMeasure (μ.comap (Subtype.val : D → E)) := by
  refine ⟨?_⟩
  rw [(MeasurableEmbedding.subtype_coe hD).comap_apply, Set.image_univ, Subtype.range_coe]
  exact (prob_compl_eq_zero_iff hD).1 hμ

/-- **Properties given by linear inequalities**, for functions on the support: the step from
probabilities of increasing sets to expectations in Corollary 3.9.1, for distributions concentrated
on a Borel set `D` and functions that are increasing and measurable on `D` only. -/
theorem stoch_linear_support {τ E J : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] [Preorder E] [OrderClosedTopology E] {μ : τ → Measure E}
    {T : Set τ} (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) {D : Set E} (hD : MeasurableSet D)
    (hμD : ∀ t ∈ T, μ t Dᶜ = 0) (L : J → (T → ℝ) →L[ℝ] ℝ) (hL : ∀ j, L j (fun _ => 1) = 0)
    (hS : ∀ S : Set E, IsUpperSet S → MeasurableSet S → ∀ j, 0 ≤ L j fun t => (μ t).real S)
    {h : E → ℝ} (hmono : MonotoneOn h D) (hm : Measurable fun x : D => h x)
    (hint : ∀ t ∈ T, Integrable h (μ t)) (j : J) : 0 ≤ L j fun t => ∫ w, h w ∂μ t := by
  have hν : ∀ t ∈ T, IsProbabilityMeasure ((μ t).comap (Subtype.val : D → E)) := fun t ht =>
    stoch_comap_probability hD (hμD t ht) (hμ t ht)
  have he := MeasurableEmbedding.subtype_coe hD
  have key := (stoch_linear_iff hν L hL).1 (fun S' hS' hS'm j => ?_) (fun x : D => h x)
    (fun x y hxy => hmono x.2 y.2 hxy) hm (fun t ht => ?_) j
  · convert key using 3 with t
    exact (stoch_integral_comap hD (hμD t t.2) h).symm
  · obtain ⟨S, hSu, hSm, hSD⟩ := exists_measurable_upperSet_extension hD
      (he.measurableSet_image.2 hS'm) (Subtype.coe_image_subset D S') (by
        rintro _ ⟨a, ha, rfl⟩ b hb hab
        exact ⟨⟨b, hb⟩, hS' (show a ≤ ⟨b, hb⟩ from hab) ha, rfl⟩)
    convert hS S hSu hSm j using 3 with t
    rw [measureReal_def, measureReal_def, he.comap_apply, ← hSD]
    congr 1
    refine measure_congr ?_
    filter_upwards [mem_ae_iff.2 (hμD t t.2)] with x hx
    exact propext ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  · have h1 : IntegrableOn h D (μ t) := (hint t ht).integrableOn
    exact (integrableOn_iff_comap_subtypeVal hD).1 h1

/-- **Corollary 3.9.1(a)** (Topkis, p. 161) for functions on the support: if the distributions are
stochastically increasing on `T` and concentrated on the Borel set `D`, the expectation of each
function that is increasing on `D` is increasing in `t`. -/
theorem corollary_3_9_1_a_support {τ E : Type*} [Preorder τ] [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] [Preorder E] [OrderClosedTopology E] {μ : τ → Measure E}
    {T : Set τ} (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) {D : Set E} (hD : MeasurableSet D)
    (hμD : ∀ t ∈ T, μ t Dᶜ = 0) (hS : StochIncreasingOn μ T)
    {h : E → ℝ} (hmono : MonotoneOn h D) (hm : Measurable fun x : D => h x)
    (hint : ∀ t ∈ T, Integrable h (μ t)) : MonotoneOn (fun t => ∫ w, h w ∂μ t) T := by
  simp only [StochIncreasingOn, stoch_monotoneOn_iff] at hS ⊢
  exact stoch_linear_support hμ hD hμD
    (fun j : {p : T × T // p.1 ≤ p.2} => stochDiff j.1.1 j.1.2) (fun j => sub_self _) hS hmono hm
    hint

/-- **Corollary 3.9.1(a)** (Topkis, p. 161), decreasing version, for functions on the support. -/
theorem corollary_3_9_1_a_decreasing_support {τ E : Type*} [Preorder τ] [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E] [Preorder E] [OrderClosedTopology E]
    {μ : τ → Measure E} {T : Set τ} (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) {D : Set E}
    (hD : MeasurableSet D) (hμD : ∀ t ∈ T, μ t Dᶜ = 0) (hS : StochDecreasingOn μ T)
    {h : E → ℝ} (hmono : MonotoneOn h D) (hm : Measurable fun x : D => h x)
    (hint : ∀ t ∈ T, Integrable h (μ t)) : AntitoneOn (fun t => ∫ w, h w ∂μ t) T := by
  simp only [StochDecreasingOn, stoch_antitoneOn_iff] at hS ⊢
  exact stoch_linear_support hμ hD hμD
    (fun j : {p : T × T // p.1 ≤ p.2} => stochDiff j.1.2 j.1.1) (fun j => sub_self _) hS hmono hm
    hint

/-- **Corollary 3.9.1(b)** (Topkis, p. 161) for functions on the support: if the distributions are
stochastically supermodular on the sublattice `T` and concentrated on the Borel set `D`, the
expectation of each function that is increasing on `D` is supermodular in `t`. -/
theorem corollary_3_9_1_b_support {τ E : Type*} [Lattice τ] [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] [Preorder E] [OrderClosedTopology E] {μ : τ → Measure E}
    {T : Set τ} (hT : IsSublattice T) (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) {D : Set E}
    (hD : MeasurableSet D) (hμD : ∀ t ∈ T, μ t Dᶜ = 0) (hS : StochSupermodularOn μ T)
    {h : E → ℝ} (hmono : MonotoneOn h D) (hm : Measurable fun x : D => h x)
    (hint : ∀ t ∈ T, Integrable h (μ t)) : SupermodularOn (fun t => ∫ w, h w ∂μ t) T := by
  simp only [StochSupermodularOn, stoch_supermodularOn_iff hT] at hS ⊢
  exact stoch_linear_support hμ hD hμD (fun j : T × T => stochSquare j.1 j.2
    ⟨j.1 ⊔ j.2, hT.supClosed j.1.2 j.2.2⟩ ⟨j.1 ⊓ j.2, hT.infClosed j.1.2 j.2.2⟩)
    (fun j => by rw [stochSquare_apply, sub_self]) hS hmono hm hint

/-- **Corollary 3.9.1(b)** (Topkis, p. 161), submodular version, for functions on the support. -/
theorem corollary_3_9_1_b_submodular_support {τ E : Type*} [Lattice τ] [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E] [Preorder E] [OrderClosedTopology E]
    {μ : τ → Measure E} {T : Set τ} (hT : IsSublattice T)
    (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) {D : Set E} (hD : MeasurableSet D)
    (hμD : ∀ t ∈ T, μ t Dᶜ = 0) (hS : StochSubmodularOn μ T)
    {h : E → ℝ} (hmono : MonotoneOn h D) (hm : Measurable fun x : D => h x)
    (hint : ∀ t ∈ T, Integrable h (μ t)) : SubmodularOn (fun t => ∫ w, h w ∂μ t) T := by
  simp only [StochSubmodularOn, stoch_submodularOn_iff hT] at hS ⊢
  exact stoch_linear_support hμ hD hμD (fun j : T × T => stochSquare
    ⟨j.1 ⊔ j.2, hT.supClosed j.1.2 j.2.2⟩ ⟨j.1 ⊓ j.2, hT.infClosed j.1.2 j.2.2⟩ j.1 j.2)
    (fun j => by rw [stochSquare_apply, sub_self]) hS hmono hm hint

/-! ### Images under increasing maps -/

/-- The image of a stochastically increasing family under an increasing map. -/
theorem StochIncreasingOn.map {τ E F : Type*} [Preorder τ] [Preorder E] [MeasurableSpace E]
    [Preorder F] [MeasurableSpace F] {μ : τ → Measure E} {T : Set τ} (h : StochIncreasingOn μ T)
    {φ : E → F} (hφ : Monotone φ) (hm : Measurable φ) :
    StochIncreasingOn (fun t => (μ t).map φ) T := fun S hS hSm => by
  simp only [map_measureReal_apply hm hSm]
  exact h (hS.preimage hφ) (hm hSm)

/-- The image of a stochastically decreasing family under an increasing map. -/
theorem StochDecreasingOn.map {τ E F : Type*} [Preorder τ] [Preorder E] [MeasurableSpace E]
    [Preorder F] [MeasurableSpace F] {μ : τ → Measure E} {T : Set τ} (h : StochDecreasingOn μ T)
    {φ : E → F} (hφ : Monotone φ) (hm : Measurable φ) :
    StochDecreasingOn (fun t => (μ t).map φ) T := fun S hS hSm => by
  simp only [map_measureReal_apply hm hSm]
  exact h (hS.preimage hφ) (hm hSm)

/-- The image of a stochastically supermodular family under an increasing map. -/
theorem StochSupermodularOn.map {τ E F : Type*} [Lattice τ] [Preorder E] [MeasurableSpace E]
    [Preorder F] [MeasurableSpace F] {μ : τ → Measure E} {T : Set τ}
    (h : StochSupermodularOn μ T) {φ : E → F} (hφ : Monotone φ) (hm : Measurable φ) :
    StochSupermodularOn (fun t => (μ t).map φ) T := fun S hS hSm => by
  simp only [map_measureReal_apply hm hSm]
  exact h (hS.preimage hφ) (hm hSm)

/-- The image of a stochastically convex family under an increasing map. -/
theorem StochConvexOn.map {τ E F : Type*} [AddCommMonoid τ] [Module ℝ τ] [Preorder E]
    [MeasurableSpace E] [Preorder F] [MeasurableSpace F] {μ : τ → Measure E} {T : Set τ}
    (h : StochConvexOn μ T) {φ : E → F} (hφ : Monotone φ) (hm : Measurable φ) :
    StochConvexOn (fun t => (μ t).map φ) T := fun S hS hSm => by
  simp only [map_measureReal_apply hm hSm]
  exact h (hS.preimage hφ) (hm hSm)

/-! ### Independent components -/

/-- The probability of a set for a product measure is the expectation of the probability of its
sections. -/
theorem stoch_prod_real {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] (μ : Measure E)
    (ν : Measure F) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {S : Set (E × F)}
    (hS : MeasurableSet S) : (μ.prod ν).real S = ∫ x, ν.real (Prod.mk x ⁻¹' S) ∂μ := by
  simp only [measureReal_def]
  rw [Measure.prod_apply hS, integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
    (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)]

/-- **Independent stochastically increasing vectors** (Shaked and Shanthikumar; Topkis, p. 162): a
random vector composed of two independent stochastically increasing random vectors is stochastically
increasing. The analogous statement for stochastic convexity is false: `example_3_9_2_vector`. -/
theorem claim_3_9_product_increasing {τ E F : Type*} [Preorder τ] [Preorder E] [MeasurableSpace E]
    [Preorder F] [MeasurableSpace F] {μ : τ → Measure E} {ν : τ → Measure F} {T : Set τ}
    (hμp : ∀ t ∈ T, IsProbabilityMeasure (μ t)) (hνp : ∀ t ∈ T, IsProbabilityMeasure (ν t))
    (hμ : StochIncreasingOn μ T) (hν : StochIncreasingOn ν T) :
    StochIncreasingOn (fun t => (μ t).prod (ν t)) T := by
  intro S hS hSm s hs t ht hst
  have := hμp s hs
  have := hμp t ht
  have := hνp s hs
  have := hνp t ht
  dsimp only
  rw [stoch_prod_real _ _ hSm, stoch_prod_real _ _ hSm]
  have hmeas : ∀ r ∈ T, Measurable fun x => (ν r).real (Prod.mk x ⁻¹' S) := fun r hr => by
    have := hνp r hr
    exact (measurable_measure_prodMk_left hSm).ennreal_toReal
  have hint : ∀ r ∈ T, ∀ r' ∈ T, Integrable (fun x => (ν r).real (Prod.mk x ⁻¹' S)) (μ r') :=
    fun r hr r' hr' => by
      have := hνp r hr
      have := hμp r' hr'
      refine Integrable.of_bound (hmeas r hr).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  have h1 : ∫ x, (ν s).real (Prod.mk x ⁻¹' S) ∂μ s ≤ ∫ x, (ν t).real (Prod.mk x ⁻¹' S) ∂μ s := by
    refine integral_mono (hint s hs s hs) (hint t ht s hs) fun x => ?_
    exact hν (S := Prod.mk x ⁻¹' S) (hS.preimage fun a b hab => ⟨le_rfl, hab⟩)
      (measurable_prodMk_left hSm) hs ht hst
  have hup : Monotone fun x => (ν t).real (Prod.mk x ⁻¹' S) := fun a b hab => by
    refine measureReal_mono fun y hy => ?_
    exact hS (show (a, y) ≤ (b, y) from ⟨hab, le_rfl⟩) hy
  exact h1.trans ((corollary_3_9_1_a hμp).1 hμ _ hup (hmeas t ht) (fun r hr => hint t ht r hr)
    hs ht hst)

end Topkis.DynamicStochastic
