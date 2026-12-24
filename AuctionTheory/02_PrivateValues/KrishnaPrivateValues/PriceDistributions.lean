/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.SecondOrderDominance
import KrishnaPrivateValues.RevenueComparison

/-!
# The distributions of equilibrium prices

Krishna, *Auction Theory*, §2.4 (pp. 19-21).

* `firstPriceLaw`, `secondPriceLaw`: the distributions `L^I`, `L^II` of the revenue (the price) in
  the equilibria of the two auctions without a reserve price.
* `equation_2_8`: `E[R^II | R^I = p] = p`, for the regular conditional distribution of `R^II`.
* `proposition_2_4`: `L^II` is a mean-preserving spread of `L^I`. No finite mean is needed.
* `proposition_2_4_dominance`, `claim_2_w`: `L^I` second-order stochastically dominates `L^II`, so
  a risk-averse seller prefers the first-price auction.
* `claim_2_x`: the ranges of the two prices. `figure_2_4`: uniform values and two bidders.
-/

namespace Krishna.PrivateValues

open MeasureTheory Filter Topology ProbabilityTheory Krishna.Foundations
  Krishna.Foundations.ValueDist

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] ValueDist.isProbabilityMeasure_law

/-! ### The laws of the prices -/

variable (ι) in
/-- The distribution `L^I` of the revenue `R^I` in the equilibrium of the first-price auction
(Krishna, p. 19). -/
noncomputable def firstPriceLaw (D : ValueDist) : Measure ℝ :=
  (Measure.pi fun _ : ι => D.law).map fun y =>
    (firstPrice ι 0).revenueAt fun j => firstPriceBid D (Fintype.card ι) (y j)

variable (ι) in
/-- The distribution `L^II` of the revenue `R^II` in the equilibrium of the second-price auction
(Krishna, p. 19). -/
noncomputable def secondPriceLaw (D : ValueDist) : Measure ℝ :=
  (Measure.pi fun _ : ι => D.law).map fun y => (secondPrice ι 0).revenueAt y

omit [DecidableEq ι] in
theorem measurable_firstRevenue [Nontrivial ι] (D : ValueDist) :
    Measurable fun y : ι → ℝ =>
      (firstPrice ι 0).revenueAt fun j => firstPriceBid D (Fintype.card ι) (y j) :=
  (firstPrice_isMeasurable 0).revenueAt.comp (Measurable.of_eval fun j =>
    (firstPriceBid_continuous D (N := Fintype.card ι) Fintype.one_lt_card).measurable.comp
      (measurable_pi_apply j))

theorem measurable_secondRevenue : Measurable fun y : ι → ℝ => (secondPrice ι 0).revenueAt y :=
  (secondPrice_isMeasurable 0).revenueAt

/-- The two prices are the equilibrium bid of the highest value, and the second-highest value. -/
theorem revenue_ae [Nontrivial ι] (D : ValueDist) :
    ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law),
      (firstPrice ι 0).revenueAt (fun j => firstPriceBid D (Fintype.card ι) (y j)) =
          firstPriceBid D (Fintype.card ι) (orderStat 1 y) ∧
        (secondPrice ι 0).revenueAt y = orderStat 2 y :=
  (ae_values_mem D).mono fun _ hy => revenue_at_values D hy

omit [DecidableEq ι] in
/-- `L^I` is the law of `β^I(Y₁)`. -/
theorem firstPriceLaw_eq [Nontrivial ι] (D : ValueDist) :
    firstPriceLaw ι D =
      (orderStatLaw D.law (Fintype.card ι) 1).map (firstPriceBid D (Fintype.card ι)) := by
  classical
  have := D.isProbabilityMeasure_law
  rw [firstPriceLaw, Measure.map_congr ((revenue_ae D).mono fun _ h => h.1),
    ← map_orderStat_pi (ι := ι) D.law rfl 1, Measure.map_map
      (firstPriceBid_continuous D Fintype.one_lt_card).measurable (measurable_orderStat 1)]
  rfl

/-- `L^II` is the law of the second-highest of the `N` values. -/
theorem secondPriceLaw_eq [Nontrivial ι] (D : ValueDist) :
    secondPriceLaw ι D = orderStatLaw D.law (Fintype.card ι) 2 := by
  have := D.isProbabilityMeasure_law
  rw [secondPriceLaw, Measure.map_congr ((revenue_ae D).mono fun _ h => h.2),
    ← map_orderStat_pi (ι := ι) D.law rfl 2]

theorem isProbabilityMeasure_priceLaws [Nontrivial ι] (D : ValueDist) :
    IsProbabilityMeasure (firstPriceLaw ι D) ∧ IsProbabilityMeasure (secondPriceLaw ι D) := by
  have := D.isProbabilityMeasure_law
  exact ⟨by rw [firstPriceLaw]; infer_instance, by rw [secondPriceLaw]; infer_instance⟩

/-! ### The conditional law of `R^II` given the highest value -/

/-- For `x > 0` the law of the highest of `N - 1` values, conditional on being below `x`, is a
probability measure on `(0, x)`, with mean `β^I(x)`. -/
theorem condBelow_facts (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 < x) :
    IsProbabilityMeasure (Krishna.Foundations.condBelow (orderStatLaw D.law (N - 1) 1) x) ∧
      (∀ᵐ z ∂(Krishna.Foundations.condBelow (orderStatLaw D.law (N - 1) 1) x),
        z ∈ Set.Ioo 0 x ∧ z ∈ openSupport D.ω) ∧
      Integrable (fun z => z) (Krishna.Foundations.condBelow (orderStatLaw D.law (N - 1) 1) x) ∧
      ∫ z, z ∂(Krishna.Foundations.condBelow (orderStatLaw D.law (N - 1) 1) x) =
        firstPriceBid D N x := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hm : 1 ≤ N - 1 := by omega
  have := isProbabilityMeasure_orderStatLaw D.law (N - 1) 1
  have h0 : orderStatLaw D.law (N - 1) 1 (Set.Iio x) ≠ 0 := by
    rw [orderStatLaw_one_Iio D.law hm, orderStat_law_Iic]
    exact pow_ne_zero _ (ENNReal.ofReal_pos.2 (D.F_pos hx)).ne'
  have hP : IsProbabilityMeasure
      (Krishna.Foundations.condBelow (orderStatLaw D.law (N - 1) 1) x) := by
    rw [condBelow_apply]
    exact cond_isProbabilityMeasure h0
  have hae : ∀ᵐ z ∂(Krishna.Foundations.condBelow (orderStatLaw D.law (N - 1) 1) x),
      z ∈ Set.Ioo 0 x ∧ z ∈ openSupport D.ω := by
    rw [condBelow_apply]
    have h1 : ∀ᵐ z ∂(cond (orderStatLaw D.law (N - 1) 1) (Set.Iio x)), z ∈ Set.Iio x :=
      ae_cond_mem measurableSet_Iio
    have h2 : ∀ᵐ z ∂(cond (orderStatLaw D.law (N - 1) 1) (Set.Iio x)), z ∈ openSupport D.ω := by
      refine cond_absolutelyContinuous.ae_le ?_
      rw [← highestDist_law D hm]
      exact (highestDist D (N - 1) hm).ae_mem_openSupport
    filter_upwards [h1, h2] with z h3 h4
    exact ⟨⟨h4.1, h3⟩, h4⟩
  refine ⟨hP, hae, ?_, rfl⟩
  refine Integrable.of_bound measurable_id.aestronglyMeasurable x (hae.mono fun z hz => ?_)
  rw [Real.norm_eq_abs, abs_of_pos hz.1.1]
  exact hz.1.2.le

/-- A measurable inverse of the equilibrium strategy. -/
theorem exists_measurable_inverse (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) :
    ∃ γ : ℝ → ℝ, Measurable γ ∧ ∀ x ∈ openSupport D.ω, γ (firstPriceBid D N x) = x := by
  have hs : MeasurableSet (openSupport D.ω) := (isOpen_openSupport D.ω).measurableSet
  have hemb := ContinuousOn.measurableEmbedding hs (firstPriceBid_continuous D hN).continuousOn
    ((firstPriceBid_strictMonoOn D hN).injOn.mono (openSupport_subset_closedSupport _))
  obtain ⟨γ, h1, h2⟩ := hemb.exists_measurable_extend measurable_subtype_coe fun _ => ⟨0⟩
  exact ⟨γ, h1, fun x hx => congrFun h2 ⟨x, hx⟩⟩

omit [DecidableEq ι] in
theorem highestLaw_ae_mem [Nontrivial ι] (D : ValueDist) :
    ∀ᵐ x ∂(orderStatLaw D.law (Fintype.card ι) 1), x ∈ openSupport D.ω := by
  rw [← highestDist_law D (show 1 ≤ Fintype.card ι from Fintype.card_pos)]
  exact (highestDist D _ _).ae_mem_openSupport

/-- The joint law of the two prices, given a measurable inverse `γ` of the strategy: given
`R^I = p`, the price `R^II` has the law of the highest of `N - 1` values conditional on being below
`(β^I)⁻¹(p)`. -/
theorem map_prices_eq_compProd [Nontrivial ι] (D : ValueDist) {γ : ℝ → ℝ} (hγ : Measurable γ)
    (hinv : ∀ x ∈ openSupport D.ω, γ (firstPriceBid D (Fintype.card ι) x) = x) :
    (Measure.pi fun _ : ι => D.law).map (fun y =>
        ((firstPrice ι 0).revenueAt fun j => firstPriceBid D (Fintype.card ι) (y j),
          (secondPrice ι 0).revenueAt y)) =
      firstPriceLaw ι D ⊗ₘ ((Krishna.Foundations.condBelow
        (orderStatLaw D.law (Fintype.card ι - 1) 1)).comap γ hγ) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have := isFiniteKernel_condBelow (orderStatLaw D.law (Fintype.card ι - 1) 1)
  have := isProbabilityMeasure_orderStatLaw D.law (Fintype.card ι) 1
  have hβ := (firstPriceBid_continuous D hN).measurable
  have hm : Measurable fun p : ℝ × ℝ => (firstPriceBid D (Fintype.card ι) p.1, p.2) :=
    (hβ.comp measurable_fst).prodMk measurable_snd
  have h1 : (Measure.pi fun _ : ι => D.law).map (fun y =>
      ((firstPrice ι 0).revenueAt fun j => firstPriceBid D (Fintype.card ι) (y j),
        (secondPrice ι 0).revenueAt y)) =
      ((Measure.pi fun _ : ι => D.law).map fun y => (orderStat 1 y, orderStat 2 y)).map
        fun p => (firstPriceBid D (Fintype.card ι) p.1, p.2) := by
    rw [Measure.map_map hm ((measurable_orderStat 1).prodMk (measurable_orderStat 2))]
    exact Measure.map_congr ((revenue_ae D).mono fun y h => Prod.ext h.1 h.2)
  rw [h1, map_orderStat_one_two_eq_compProd D.law rfl hN, map_orderStat_pi D.law rfl 1,
    firstPriceLaw_eq]
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hβ]
  refine lintegral_congr_ae ((highestLaw_ae_mem D).mono fun x hx => ?_)
  simp only [Kernel.comap_apply, hinv x hx]
  rfl

/-- **(2.8)** (Krishna, p. 20): `E[R^II | R^I = p] = p`. For almost every price `p` in the
first-price auction, the conditional law of the price in the second-price auction is that of the
highest of `N - 1` values given that it is below `(β^I)⁻¹(p)`; its mean is
`β^I((β^I)⁻¹(p)) = p`. -/
theorem equation_2_8 [Nontrivial ι] (D : ValueDist) :
    ∀ᵐ p ∂(firstPriceLaw ι D),
      (∃ x ∈ openSupport D.ω, firstPriceBid D (Fintype.card ι) x = p ∧
        condDistrib (fun y : ι → ℝ => (secondPrice ι 0).revenueAt y)
            (fun y => (firstPrice ι 0).revenueAt
              fun j => firstPriceBid D (Fintype.card ι) (y j))
            (Measure.pi fun _ : ι => D.law) p =
          cond (orderStatLaw D.law (Fintype.card ι - 1) 1) (Set.Iio x)) ∧
      ∫ z, z ∂(condDistrib (fun y : ι → ℝ => (secondPrice ι 0).revenueAt y)
          (fun y => (firstPrice ι 0).revenueAt fun j => firstPriceBid D (Fintype.card ι) (y j))
          (Measure.pi fun _ : ι => D.law) p) = p := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have : IsProbabilityMeasure (Measure.pi fun _ : ι => D.law) := inferInstance
  have := isFiniteKernel_condBelow (orderStatLaw D.law (Fintype.card ι - 1) 1)
  obtain ⟨γ, hγ, hinv⟩ := exists_measurable_inverse D hN
  have h1 := condDistrib_ae_eq_of_measure_eq_compProd (μ := Measure.pi fun _ : ι => D.law)
    (measurable_firstRevenue D).aemeasurable
    (measurable_secondRevenue (ι := ι)).aemeasurable (map_prices_eq_compProd D hγ hinv)
  change ∀ᵐ p ∂(firstPriceLaw ι D), _ = _ at h1
  have h2 : ∀ᵐ p ∂(firstPriceLaw ι D),
      ∃ x ∈ openSupport D.ω, firstPriceBid D (Fintype.card ι) x = p := by
    refine (ae_map_iff (measurable_firstRevenue D).aemeasurable ?_).2 ?_
    · exact (isOpen_openSupport D.ω).measurableSet.image_of_continuousOn_injOn
        (firstPriceBid_continuous D hN).continuousOn
        ((firstPriceBid_strictMonoOn D hN).injOn.mono (openSupport_subset_closedSupport _))
    · filter_upwards [revenue_ae (ι := ι) D, ae_values_mem (ι := ι) D] with y hy hy'
      obtain ⟨j, hj⟩ := exists_orderStat_eq le_rfl Fintype.card_pos y
      exact ⟨orderStat 1 y, hj ▸ hy' j, hy.1.symm⟩
  filter_upwards [h1, h2] with p h3 ⟨x, hx, hxp⟩
  have h4 : condDistrib (fun y : ι → ℝ => (secondPrice ι 0).revenueAt y)
      (fun y => (firstPrice ι 0).revenueAt fun j => firstPriceBid D (Fintype.card ι) (y j))
      (Measure.pi fun _ : ι => D.law) p =
      cond (orderStatLaw D.law (Fintype.card ι - 1) 1) (Set.Iio x) := by
    rw [h3, Kernel.comap_apply, ← hxp, hinv x hx, condBelow_apply]
  refine ⟨⟨x, hx, hxp, h4⟩, ?_⟩
  rw [h4]
  exact hxp

/-! ### Proposition 2.4 -/

/-- **Proposition 2.4** (Krishna, p. 20). With independent and identically distributed values the
distribution of equilibrium prices in the second-price auction is a mean-preserving spread of the
distribution of equilibrium prices in the first-price auction. The values need not have a finite
mean: the added noise has conditional mean zero in any case. -/
theorem proposition_2_4 [Nontrivial ι] (D : ValueDist) :
    MWG.ChoiceUnderUncertainty.IsMeanPreservingSpread (firstPriceLaw ι D) (secondPriceLaw ι D) := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have := isFiniteKernel_condBelow (orderStatLaw D.law (Fintype.card ι - 1) 1)
  have := (isProbabilityMeasure_priceLaws (ι := ι) D).1
  have := isProbabilityMeasure_orderStatLaw D.law (Fintype.card ι) 1
  obtain ⟨γ, hγ, hinv⟩ := exists_measurable_inverse D hN
  have hβ := (firstPriceBid_continuous D hN).measurable
  set K := (Krishna.Foundations.condBelow (orderStatLaw D.law (Fintype.card ι - 1) 1)).comap γ hγ
    with hK
  -- the prices at which the inverse is correct
  set G : Set ℝ := {p | γ p ∈ openSupport D.ω ∧ firstPriceBid D (Fintype.card ι) (γ p) = p}
    with hG
  have hGm : MeasurableSet G :=
    (hγ (isOpen_openSupport D.ω).measurableSet).inter (measurableSet_eq_fun (hβ.comp hγ)
      measurable_id)
  have hsub : Measurable fun q : ℝ × ℝ => q.2 - q.1 := measurable_snd.sub measurable_fst
  classical
  set κ : Kernel ℝ ℝ := Kernel.piecewise hGm ((Kernel.id ×ₖ K).map fun q => q.2 - q.1)
    (Kernel.const ℝ (Measure.dirac 0)) with hκ
  have hκG : ∀ p ∈ G, κ p = (K p).map fun z => z - p := by
    intro p hp
    rw [hκ, Kernel.piecewise_apply, ite_eq_left hp, Kernel.map_apply _ hsub, Kernel.prod_apply,
      Kernel.id_apply, Measure.dirac_prod, Measure.map_map hsub measurable_prodMk_left]
    rfl
  have hκG' : ∀ p ∉ G, κ p = Measure.dirac 0 := fun p hp => by
    rw [hκ, Kernel.piecewise_apply, ite_eq_right hp, Kernel.const_apply]
  have hKG : ∀ p, K p =
      Krishna.Foundations.condBelow (orderStatLaw D.law (Fintype.card ι - 1) 1) (γ p) :=
    fun p => Kernel.comap_apply _ hγ p
  refine ⟨κ, ⟨fun p => ?_⟩, fun p => ?_, ?_⟩
  · by_cases hp : p ∈ G
    · have := (condBelow_facts D hN hp.1.1).1
      rw [hκG p hp, hKG]
      infer_instance
    · rw [hκG' p hp]; infer_instance
  · by_cases hp : p ∈ G
    · obtain ⟨h1, -, h3, h4⟩ := condBelow_facts D hN hp.1.1
      rw [hκG p hp, hKG]
      constructor
      · rw [integrable_map_measure (g := fun z => z) (f := fun z => z - p)
          measurable_id.aestronglyMeasurable (by fun_prop)]
        exact h3.sub (integrable_const p)
      · rw [integral_map (f := fun z => z) (by fun_prop) measurable_id.aestronglyMeasurable,
          integral_sub h3 (integrable_const p), h4, hp.2]
        simp
    · rw [hκG' p hp]
      exact ⟨integrable_dirac (by simp), by simp⟩
  · have hadd : Measurable fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
    have hκM : IsMarkovKernel κ := ⟨fun p => by
      by_cases hp : p ∈ G
      · have := (condBelow_facts D hN hp.1.1).1
        rw [hκG p hp, hKG]
        infer_instance
      · rw [hκG' p hp]; infer_instance⟩
    have h1 : secondPriceLaw ι D = ((Measure.pi fun _ : ι => D.law).map (fun y =>
        ((firstPrice ι 0).revenueAt fun j => firstPriceBid D (Fintype.card ι) (y j),
          (secondPrice ι 0).revenueAt y))).map Prod.snd := by
      rw [Measure.map_map measurable_snd
        ((measurable_firstRevenue D).prodMk measurable_secondRevenue)]
      rfl
    rw [h1, map_prices_eq_compProd D hγ hinv]
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply measurable_snd hs, Measure.map_apply hadd hs,
      Measure.compProd_apply (measurable_snd hs), Measure.compProd_apply (hadd hs),
      firstPriceLaw_eq,
      lintegral_map (Kernel.measurable_kernel_prodMk_left (measurable_snd hs)) hβ,
      lintegral_map (Kernel.measurable_kernel_prodMk_left (hadd hs)) hβ]
    refine lintegral_congr_ae ((highestLaw_ae_mem D).mono fun x hx => ?_)
    have hxG : firstPriceBid D (Fintype.card ι) x ∈ G := by
      rw [hG, Set.mem_ofPred_eq, hinv x hx]; exact ⟨hx, rfl⟩
    beta_reduce
    rw [hκG _ hxG, Measure.map_apply (by fun_prop) (measurable_prodMk_left (hadd hs))]
    congr 1
    ext z
    simp

/-! ### Second-order stochastic dominance -/

/-- **p. 21** (Krishna): the first-price distribution of prices second-order stochastically
dominates the second-price distribution: `E[U(R^I)] ≥ E[U(R^II)]` for every concave `U` on the
support of the values. The expected second-highest value is assumed to be finite. (The two prices
have different ranges, so the dominance is stated for concave functions on the larger one.) -/
theorem proposition_2_4_dominance [Nontrivial ι] {D : ValueDist}
    (hD : HasFiniteRevenue D (Fintype.card ι)) {U : ℝ → ℝ} (hU : ConcaveOn ℝ (closedSupport D.ω) U)
    (hi : Integrable U (secondPriceLaw ι D)) :
    Integrable U (firstPriceLaw ι D) ∧
      ∫ p, U p ∂(secondPriceLaw ι D) ≤ ∫ p, U p ∂(firstPriceLaw ι D) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have h1N : 1 ≤ Fintype.card ι := by omega
  set ν := orderStatLaw D.law (Fintype.card ι - 1) 1 with hν
  set K := Krishna.Foundations.condBelow ν with hK
  set μ := orderStatLaw D.law (Fintype.card ι) 1 with hμ
  have : IsFiniteKernel K := isFiniteKernel_condBelow ν
  have : IsProbabilityMeasure μ := isProbabilityMeasure_orderStatLaw D.law (Fintype.card ι) 1
  have hβc := firstPriceBid_continuous D hN
  have hS := highestLaw_ae_mem (ι := ι) D
  have hII : secondPriceLaw ι D = (μ ⊗ₘ K).map Prod.snd := by
    rw [secondPriceLaw_eq, ← map_orderStat_pi (ι := ι) D.law rfl 2, hμ, hK, hν,
      ← map_orderStat_pi (ι := ι) D.law rfl 1, ← map_orderStat_one_two_eq_compProd D.law rfl hN,
      Measure.map_map measurable_snd ((measurable_orderStat 1).prodMk (measurable_orderStat 2))]
    rfl
  have hUo : ContinuousOn U (openSupport D.ω) :=
    (hU.subset (openSupport_subset_closedSupport _) (openSupport_convex _)).continuousOn
      (isOpen_openSupport _)
  have hβS : ∀ x ∈ openSupport D.ω, firstPriceBid D (Fintype.card ι) x ∈ openSupport D.ω :=
    fun x hx => ⟨(firstPriceBid_mem_Ioo D hN hx.1).1,
      (EReal.coe_lt_coe_iff.2 (firstPriceBid_mem_Ioo D hN hx.1).2).trans hx.2⟩
  have aesm : ∀ {ρ : Measure ℝ} {g : ℝ → ℝ}, (∀ᵐ x ∂ρ, x ∈ openSupport D.ω) →
      ContinuousOn g (openSupport D.ω) → AEStronglyMeasurable g ρ := by
    intro ρ g h1 h2
    have h3 := h2.aestronglyMeasurable (μ := ρ) (isOpen_openSupport D.ω).measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem h1] at h3
  have hSII : ∀ᵐ x ∂((μ ⊗ₘ K).map Prod.snd), x ∈ openSupport D.ω := by
    rw [← hII, secondPriceLaw]
    refine (ae_map_iff measurable_secondRevenue.aemeasurable
      (isOpen_openSupport D.ω).measurableSet).2 ?_
    filter_upwards [revenue_ae (ι := ι) D, ae_values_mem (ι := ι) D] with y hy hy'
    obtain ⟨j, hj⟩ := exists_orderStat_eq (by norm_num) hN y
    rw [hy.2, hj]
    exact hy' j
  have hUII := aesm hSII hUo
  have hUI : AEStronglyMeasurable (fun x => U (firstPriceBid D (Fintype.card ι) x)) μ :=
    aesm hS (hUo.comp hβc.continuousOn hβS)
  rw [hII] at hi ⊢
  have i2 : Integrable (fun p : ℝ × ℝ => U p.2) (μ ⊗ₘ K) :=
    (integrable_map_measure hUII measurable_snd.aemeasurable).1 hi
  have i3 : ∀ᵐ x ∂μ, Integrable U (K x) :=
    ((Measure.integrable_compProd_iff i2.aestronglyMeasurable).1 i2).1
  have i4 : Integrable (fun x => ∫ z, U z ∂(K x)) μ := by
    have h1 := i2
    rw [Measure.compProd] at h1
    exact h1.integral_compProd
  have i5 : Integrable (firstPriceBid D (Fintype.card ι)) μ := by
    have h1 := (hasFiniteRevenue_iff D hN).1 hD
    rw [← secondPriceLaw_eq, hII] at h1
    have h2 : Integrable (fun p : ℝ × ℝ => p.2) (μ ⊗ₘ K) :=
      (integrable_map_measure (g := fun z => z) measurable_id.aestronglyMeasurable
        measurable_snd.aemeasurable).1 h1
    rw [Measure.compProd] at h2
    exact h2.integral_compProd
  -- Jensen's inequality for almost every `x`
  have hJ : ∀ᵐ x ∂μ, ∫ z, U z ∂(K x) ≤ U (firstPriceBid D (Fintype.card ι) x) := by
    filter_upwards [hS, i3] with x hx h2
    obtain ⟨h3, h4, h5, h6⟩ := condBelow_facts D hN hx.1
    obtain ⟨s, hs⟩ := exists_supergradient hU (hβS x hx)
    have h7 : ∫ z, U z ∂(K x) ≤ ∫ z, (U (firstPriceBid D (Fintype.card ι) x) +
        s * (z - firstPriceBid D (Fintype.card ι) x)) ∂(K x) := by
      refine integral_mono_ae h2 ((integrable_const _).add
        ((h5.sub (integrable_const _)).const_mul s)) ?_
      filter_upwards [h4] with z hz
      exact hs _ (openSupport_subset_closedSupport _ hz.2)
    refine h7.trans_eq ?_
    have h8 : Integrable (fun z => s * (z - firstPriceBid D (Fintype.card ι) x)) (K x) :=
      (h5.sub (integrable_const _)).const_mul s
    have h9 : IsProbabilityMeasure (K x) := h3
    have h10 : ∫ z, z ∂(K x) = firstPriceBid D (Fintype.card ι) x := h6
    have h11 : Integrable (fun z : ℝ => z) (K x) := h5
    rw [integral_add (integrable_const _) h8, integral_const_mul,
      integral_sub h11 (integrable_const _), h10]
    simp
  obtain ⟨c, hc⟩ := openSupport_nonempty D.ω_pos
  obtain ⟨s, hs⟩ := exists_supergradient hU hc
  have i6 : Integrable (fun x => U c + s * (firstPriceBid D (Fintype.card ι) x - c)) μ :=
    (integrable_const _).add ((i5.sub (integrable_const c)).const_mul s)
  have i7 : Integrable (fun x => U (firstPriceBid D (Fintype.card ι) x)) μ := by
    refine Integrable.mono' (i4.abs.add i6.abs) hUI ?_
    filter_upwards [hJ, hS] with x h1 h2
    have h3 := hs _ (openSupport_subset_closedSupport _ (hβS x h2))
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (∫ z, U z ∂(K x)),
        abs_nonneg (U c + s * (firstPriceBid D (Fintype.card ι) x - c))]
    · linarith [le_abs_self (U c + s * (firstPriceBid D (Fintype.card ι) x - c)),
        abs_nonneg (∫ z, U z ∂(K x))]
  have hSI : ∀ᵐ x ∂(μ.map (firstPriceBid D (Fintype.card ι))), x ∈ openSupport D.ω :=
    (ae_map_iff hβc.measurable.aemeasurable (isOpen_openSupport D.ω).measurableSet).2
      (hS.mono hβS)
  have hUI' := aesm hSI hUo
  rw [firstPriceLaw_eq]
  refine ⟨(integrable_map_measure hUI' hβc.measurable.aemeasurable).2 i7, ?_⟩
  rw [integral_map measurable_snd.aemeasurable hUII, Measure.integral_compProd i2,
    integral_map hβc.measurable.aemeasurable hUI']
  exact integral_mono_ae i4 i7 hJ

/-- **p. 21** (Krishna): a risk-averse seller prefers the first-price auction. If his utility `U` is
concave on the range of prices, his expected utility from the revenue is at least as high in the
equilibrium of the first-price auction as in that of the second-price auction. -/
theorem claim_2_w [Nontrivial ι] {D : ValueDist} (hD : HasFiniteRevenue D (Fintype.card ι))
    {U : ℝ → ℝ} (hU : ConcaveOn ℝ (closedSupport D.ω) U)
    (hi : Integrable (fun y : ι → ℝ => U ((secondPrice ι 0).revenueAt y))
      (Measure.pi fun _ : ι => D.law)) :
    ∫ y, U ((secondPrice ι 0).revenueAt y) ∂(Measure.pi fun _ : ι => D.law) ≤
      ∫ y, U ((firstPrice ι 0).revenueAt fun j => firstPriceBid D (Fintype.card ι) (y j))
        ∂(Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hUo : ContinuousOn U (openSupport D.ω) :=
    (hU.subset (openSupport_subset_closedSupport _) (openSupport_convex _)).continuousOn
      (isOpen_openSupport _)
  have aesm : ∀ {ρ : Measure ℝ}, (∀ᵐ x ∂ρ, x ∈ openSupport D.ω) → AEStronglyMeasurable U ρ := by
    intro ρ h1
    have h3 := hUo.aestronglyMeasurable (μ := ρ) (isOpen_openSupport D.ω).measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem h1] at h3
  have hm : MeasurableSet {x | x ∈ openSupport D.ω} := (isOpen_openSupport D.ω).measurableSet
  have h1 : AEStronglyMeasurable U (secondPriceLaw ι D) := by
    refine aesm ((ae_map_iff measurable_secondRevenue.aemeasurable hm).2 ?_)
    filter_upwards [revenue_ae (ι := ι) D, ae_values_mem (ι := ι) D] with y hy hy'
    obtain ⟨j, hj⟩ := exists_orderStat_eq (by norm_num) hN y
    rw [hy.2, hj]
    exact hy' j
  have h2 : AEStronglyMeasurable U (firstPriceLaw ι D) := by
    refine aesm ((ae_map_iff (measurable_firstRevenue D).aemeasurable hm).2 ?_)
    filter_upwards [revenue_ae (ι := ι) D, ae_values_mem (ι := ι) D] with y hy hy'
    obtain ⟨j, hj⟩ := exists_orderStat_eq le_rfl Fintype.card_pos y
    have h3 := hy' j
    have h4 := firstPriceBid_mem_Ioo D hN h3.1
    rw [hy.1, hj]
    exact ⟨h4.1, (EReal.coe_lt_coe_iff.2 h4.2).trans h3.2⟩
  have h3 := (proposition_2_4_dominance (ι := ι) hD hU
    ((integrable_map_measure h1 measurable_secondRevenue.aemeasurable).2 hi)).2
  rw [secondPriceLaw] at h1 h3
  rw [firstPriceLaw] at h2 h3
  rwa [integral_map measurable_secondRevenue.aemeasurable h1,
    integral_map (measurable_firstRevenue D).aemeasurable h2] at h3

/-! ### The ranges of the prices -/

/-- **p. 19** (Krishna): in the second-price auction the revenue ranges between `0` and `ω`, in the
first-price auction only between `0` and `E[Y₁]`: the prices are almost surely in these intervals,
and with positive probability arbitrarily close to the upper ends. -/
theorem claim_2_x [Nontrivial ι] {D : ValueDist} (hD : Integrable (fun x => x) D.law) :
    (∀ᵐ p ∂(firstPriceLaw ι D),
        p ∈ Set.Ioo 0 (∫ y, y ∂(orderStatLaw D.law (Fintype.card ι - 1) 1))) ∧
      (∀ p < ∫ y, y ∂(orderStatLaw D.law (Fintype.card ι - 1) 1),
        0 < firstPriceLaw ι D (Set.Ioi p)) ∧
      (∀ᵐ p ∂(secondPriceLaw ι D), p ∈ openSupport D.ω) ∧
      ∀ p : ℝ, (p : EReal) < D.ω → 0 < secondPriceLaw ι D (Set.Ioi p) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hm : MeasurableSet {x | x ∈ openSupport D.ω} := (isOpen_openSupport D.ω).measurableSet
  have hhigh : ∀ w ∈ openSupport D.ω, 0 < (Measure.pi fun _ : ι => D.law)
      {y | (∀ j, y j ∈ openSupport D.ω) ∧ ∀ j, w < y j} := by
    intro w hw
    obtain ⟨w', h1, h2⟩ := exists_real_between hw.2
    refine (pi_Ioo_pos (ι := ι) D (a := fun _ => w) (b := fun _ => w') (fun _ => hw.1.le)
      (fun _ => h1) fun _ => h2.le).trans_le (measure_mono fun y hy => ⟨fun j => ?_, fun j => ?_⟩)
    · exact ⟨hw.1.trans (hy j).1, (EReal.coe_lt_coe_iff.2 (hy j).2).trans h2⟩
    · exact (hy j).1
  refine ⟨?_, fun p hp => ?_, ?_, fun p hp => ?_⟩
  · refine (ae_map_iff (measurable_firstRevenue D).aemeasurable measurableSet_Ioo).2 ?_
    filter_upwards [revenue_ae (ι := ι) D, ae_values_mem (ι := ι) D] with y hy hy'
    obtain ⟨j, hj⟩ := exists_orderStat_eq le_rfl Fintype.card_pos y
    rw [hy.1, hj]
    exact ⟨(firstPriceBid_mem_Ioo D hN (hy' j).1).1, (claim_2_i D hD hN _).2 (hy' j).2⟩
  · obtain ⟨w, hw, hpw⟩ : ∃ w ∈ openSupport D.ω, p < firstPriceBid D (Fintype.card ι) w := by
      by_contra hno
      push Not at hno
      -- then `β ≤ p` everywhere, by continuity and since `β` is constant beyond `ω`
      have hle : ∀ᵐ x ∂(highestDist D (Fintype.card ι) (by omega)).law,
          firstPriceBid D (Fintype.card ι) x ≤ p :=
        (highestDist D (Fintype.card ι) (by omega)).ae_mem_openSupport.mono hno
      have hcl : ∀ x ∈ closedSupport D.ω, firstPriceBid D (Fintype.card ι) x ≤ p := by
        intro x hx
        by_contra h
        push Not at h
        have hx0 : 0 < x := by
          by_contra h'
          obtain ⟨w, hw⟩ := openSupport_nonempty D.ω_pos
          have h3 := hno w hw
          have h4 := firstPriceBid_monotone D hN ((not_lt.1 h').trans hw.1.le)
          linarith
        have h1 := ((firstPriceBid_continuous D hN).tendsto x).eventually (lt_mem_nhds h)
        have h2 : ∀ᶠ y in 𝓝[<] x, p < firstPriceBid D (Fintype.card ι) y ∧ y ∈ Set.Ioo 0 x :=
          (h1.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hx0)
        obtain ⟨y, hy1, hy2⟩ := h2.exists
        exact absurd (hno y ⟨hy2.1, (EReal.coe_lt_coe_iff.2 hy2.2).trans_le hx.2⟩)
          (not_le.2 hy1)
      have hall : ∀ x, firstPriceBid D (Fintype.card ι) x ≤ p := by
        intro x
        rcases le_or_gt (x : EReal) D.ω with h | h
        · rcases le_or_gt 0 x with h0 | h0
          · exact hcl x ⟨h0, h⟩
          · exact (firstPriceBid_monotone D hN h0.le).trans (hcl 0 ⟨le_rfl, D.ω_pos.le⟩)
        · obtain ⟨w, hw⟩ : ∃ w : ℝ, D.ω = w :=
            ⟨D.ω.toReal, (EReal.coe_toReal (ne_top_of_lt h) (ne_bot_of_gt D.ω_pos)).symm⟩
          have hwx : w < x := by rw [hw] at h; exact_mod_cast h
          have hw0 : 0 < w := by have := D.ω_pos; rw [hw] at this; exact_mod_cast this
          have h1 := hcl w ⟨hw0.le, hw.ge⟩
          have h2 : firstPriceBid D (Fintype.card ι) x = firstPriceBid D (Fintype.card ι) w := by
            have hm1 : 1 ≤ Fintype.card ι - 1 := by omega
            have e1 : (highestDist D _ hm1).F x = 1 := (highestDist D _ hm1).F_eq_one h.le
            have e2 : (highestDist D _ hm1).F w = 1 := (highestDist D _ hm1).F_eq_one hw.le
            have e3 := (highestDist D _ hm1).setIntegral_law_Iio (fun t => t) hw0.le
            have e4 := (highestDist D _ hm1).setIntegral_law_Iio (fun t => t) (hw0.trans hwx).le
            have e5 := condMean_mul_eq_setIntegral (highestDist D _ hm1) hw0
            have e6 := condMean_mul_eq_setIntegral (highestDist D _ hm1) (hw0.trans hwx)
            rw [e2, one_mul] at e5
            rw [e1, one_mul] at e6
            rw [firstPriceBid_eq_condMean D hm1, firstPriceBid_eq_condMean D hm1, e5, e6]
            have := (highestDist D _ hm1).isProbabilityMeasure_law
            refine setIntegral_congr_set ?_
            filter_upwards [(highestDist D _ hm1).ae_mem_openSupport] with t ht
            have ht' : t < w := by
              have := ht.2
              change (t : EReal) < D.ω at this
              rw [hw] at this; exact_mod_cast this
            exact propext ⟨fun _ => ht', fun _ => ht'.trans hwx⟩
          rw [h2]; exact h1
      exact absurd (le_of_tendsto' (firstPriceBid_tendsto D hD hN) hall) (not_le.2 hp)
    rw [firstPriceLaw, Measure.map_apply (measurable_firstRevenue D) measurableSet_Ioi]
    refine (hhigh w hw).trans_le (measure_mono fun y hy => ?_)
    obtain ⟨j, hj⟩ := exists_orderStat_eq le_rfl Fintype.card_pos y
    change p < (firstPrice ι 0).revenueAt _
    rw [(revenue_at_values D hy.1).1, hj]
    exact hpw.trans_le (firstPriceBid_monotone D hN (hy.2 j).le)
  · refine (ae_map_iff measurable_secondRevenue.aemeasurable hm).2 ?_
    filter_upwards [revenue_ae (ι := ι) D, ae_values_mem (ι := ι) D] with y hy hy'
    obtain ⟨j, hj⟩ := exists_orderStat_eq (by norm_num) hN y
    rw [hy.2, hj]
    exact hy' j
  · obtain ⟨w, hw, hpw⟩ : ∃ w ∈ openSupport D.ω, p < w := by
      obtain ⟨w, h1, h2⟩ := exists_real_between (max_lt hp D.ω_pos)
      obtain ⟨h3, h4⟩ := max_lt_iff.1 h1
      exact ⟨w, ⟨by exact_mod_cast h4, h2⟩, by exact_mod_cast h3⟩
    rw [secondPriceLaw, Measure.map_apply measurable_secondRevenue measurableSet_Ioi]
    refine (hhigh w hw).trans_le (measure_mono fun y hy => ?_)
    obtain ⟨j, hj⟩ := exists_orderStat_eq (by norm_num) hN y
    change p < (secondPrice ι 0).revenueAt y
    rw [(revenue_at_values D hy.1).2, hj]
    exact hpw.trans (hy.2 j)

/-! ### Figure 2.4 -/

/-- The distribution functions of the two prices: `L^I(β^I(x)) = F(x)^N` and
`L^II(p) = F(p)^N + N F(p)^{N-1} (1 - F(p))`. -/
theorem priceLaw_cdf [Nontrivial ι] (D : ValueDist) :
    (∀ x ∈ openSupport D.ω, (firstPriceLaw ι D).real
        (Set.Iic (firstPriceBid D (Fintype.card ι) x)) = D.F x ^ Fintype.card ι) ∧
      ∀ p, (secondPriceLaw ι D).real (Set.Iic p) = D.F p ^ Fintype.card ι +
        Fintype.card ι * D.F p ^ (Fintype.card ι - 1) * (1 - D.F p) := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  constructor
  · intro x hx
    rw [firstPriceLaw_eq, ← highestDist_law D (show 1 ≤ Fintype.card ι by omega),
      map_measureReal_apply (firstPriceBid_continuous D hN).measurable measurableSet_Iic,
      ← highestDist_F D (show 1 ≤ Fintype.card ι by omega), F_eq_measureReal]
    refine measureReal_congr ?_
    filter_upwards [(highestDist D (Fintype.card ι) (by omega)).ae_mem_openSupport] with t ht
    exact propext ((firstPriceBid_strictMonoOn D hN).le_iff_le
      (openSupport_subset_closedSupport _ ht) (openSupport_subset_closedSupport _ hx))
  · intro p
    rw [secondPriceLaw_eq]
    change orderStatCDF D.law (Fintype.card ι) 2 p = _
    rw [(equation_C_2 D hN p).1]

/-- **Figure 2.4** (Krishna, p. 21): the distributions of prices for uniform values on `[0, 1]` and
two bidders: `L^I(p) = 4p²` on `[0, 1/2]` and `1` above, `L^II(p) = 2p - p²` on `[0, 1]`. They
cross once, at `p = 2/5`. The two shaded areas between them are equal (to `4/75`), so the means are
the same. -/
theorem figure_2_4 (h2 : Fintype.card ι = 2) :
    (∀ p ∈ Set.Ioo (0 : ℝ) (1 / 2),
        (firstPriceLaw ι (uniformDist 1 one_pos)).real (Set.Iic p) = 4 * p ^ 2) ∧
      (∀ p, 1 / 2 ≤ p → (firstPriceLaw ι (uniformDist 1 one_pos)).real (Set.Iic p) = 1) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 1,
        (secondPriceLaw ι (uniformDist 1 one_pos)).real (Set.Iic p) = 2 * p - p ^ 2) ∧
      (∀ p ∈ Set.Ioo (0 : ℝ) (2 / 5), 4 * p ^ 2 < 2 * p - p ^ 2) ∧
      (∀ p ∈ Set.Ioc (2 / 5 : ℝ) (1 / 2), 2 * p - p ^ 2 < 4 * p ^ 2) ∧
      (∀ p ∈ Set.Ico (1 / 2 : ℝ) 1, 2 * p - p ^ 2 < 1) ∧
      ∫ p in (0 : ℝ)..(2 / 5), ((2 * p - p ^ 2) - 4 * p ^ 2) = 4 / 75 ∧
      (∫ p in (2 / 5 : ℝ)..(1 / 2), (4 * p ^ 2 - (2 * p - p ^ 2))) +
        ∫ p in (1 / 2 : ℝ)..1, (1 - (2 * p - p ^ 2)) = 4 / 75 := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hN : 2 ≤ Fintype.card ι := h2.ge
  obtain ⟨h3, h4⟩ := priceLaw_cdf (ι := ι) (uniformDist 1 one_pos)
  have hβ : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      firstPriceBid (uniformDist 1 one_pos) (Fintype.card ι) x = x / 2 := by
    intro x hx
    rw [h2, firstPriceBid_eq_condMean _ (N := 2) le_rfl]
    have hF : (highestDist (uniformDist 1 one_pos) (2 - 1) le_rfl).condMeanBelow x =
        (uniformDist 1 one_pos).condMeanBelow x := by
      rw [condMeanBelow_eq _ hx.1, condMeanBelow_eq _ hx.1]
      simp only [highestDist_F, show 2 - 1 = 1 from rfl, pow_one]
    rw [hF, uniformDist_condMeanBelow one_pos hx]
  have hPr := (isProbabilityMeasure_priceLaws (ι := ι) (uniformDist 1 one_pos)).1
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_, ?_, ?_⟩
  · have hx : 2 * p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have h5 := h3 (2 * p) (by
      change _ ∈ openSupport ((1 : ℝ) : EReal)
      rw [openSupport_coe]; exact hx)
    rw [hβ _ ⟨hx.1, hx.2.le⟩, uniformDist_F one_pos ⟨hx.1.le, hx.2.le⟩, h2] at h5
    rw [show 2 * p / 2 = p by ring] at h5
    rw [h5]; ring
  · have h5 : ∀ᵐ q ∂(firstPriceLaw ι (uniformDist 1 one_pos)), q ∈ Set.Iic p := by
      rw [firstPriceLaw_eq]
      refine (ae_map_iff (firstPriceBid_continuous _ hN).measurable.aemeasurable
        measurableSet_Iic).2 ?_
      filter_upwards [highestLaw_ae_mem (ι := ι) (uniformDist 1 one_pos)] with x hx
      have hx' : x ∈ openSupport ((1 : ℝ) : EReal) := hx
      rw [openSupport_coe] at hx'
      rw [hβ x ⟨hx'.1, hx'.2.le⟩]
      exact (show x / 2 ≤ p by linarith [hx'.2])
    rw [measureReal_def, (prob_compl_eq_zero_iff measurableSet_Iic).1 (ae_iff.1 h5),
      ENNReal.toReal_one]
  · rw [h4, uniformDist_F one_pos hp, h2]
    norm_num
    ring
  · nlinarith [hp.1, hp.2, mul_pos hp.1 (sub_pos.2 hp.2)]
  · nlinarith [hp.1, hp.2]
  · nlinarith [hp.1, hp.2, mul_pos (sub_pos.2 hp.2) (sub_pos.2 hp.2)]
  · have : ∀ p : ℝ, HasDerivAt (fun p => p ^ 2 - 5 / 3 * p ^ 3) ((2 * p - p ^ 2) - 4 * p ^ 2) p :=
      fun p => (((hasDerivAt_id p).fun_pow 2).fun_sub
        (((hasDerivAt_id p).fun_pow 3).const_mul (5 / 3))).congr_deriv (by simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => this p)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  · have h5 : ∀ p : ℝ, HasDerivAt (fun p => 5 / 3 * p ^ 3 - p ^ 2)
        (4 * p ^ 2 - (2 * p - p ^ 2)) p :=
      fun p => ((((hasDerivAt_id p).fun_pow 3).const_mul (5 / 3)).fun_sub
        ((hasDerivAt_id p).fun_pow 2)).congr_deriv (by simp; ring)
    have h6 : ∀ p : ℝ, HasDerivAt (fun p => p - p ^ 2 + p ^ 3 / 3) (1 - (2 * p - p ^ 2)) p :=
      fun p => (((hasDerivAt_id p).fun_sub ((hasDerivAt_id p).fun_pow 2)).fun_add
        (((hasDerivAt_id p).fun_pow 3).div_const 3)).congr_deriv (by simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => h5 p)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => h6 p)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num

end Krishna.PrivateValues
