/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.HazardRates
import KrishnaPrivateValues.RevenueComparison

/-!
# The optimal reserve price

Krishna, *Auction Theory*, §2.5 (pp. 22-24). The seller values the object at `x₀ ∈ [0, ω)`.

* `Format.sellerPayoff`: the seller's expected payoff in an auction, the expected revenue plus `x₀`
  if the object is not sold. `sellerPayoff_reserve`: in the equilibria of both auctions with
  reserve price `r` it is `sellerProfit D N x₀ r = N E[m^A(X, r)] + F(r)^N x₀`.
* `equation_2_11`: the derivative of the seller's payoff.
* `claim_2_q`, `claim_2_r`, `claim_2_s`: the exclusion principle. The reserve price should exceed
  `x₀`. If `x₀ = 0` this holds without the assumption that the hazard rate is bounded.
* `equation_2_12`: the first-order condition is necessary; `equation_2_12_sufficient`: it is
  sufficient, and determines the optimal reserve price, if the hazard rate is nondecreasing;
  `claim_2_t`: then the optimal reserve price does not depend on the number of bidders.
* `exists_optimal_reserve`: an optimal reserve price exists if the values have a finite mean, and
  `optimal_reserve_needs_mean`: it need not exist otherwise.
* `figure_2_5`: uniform values. `claim_2_v`: a positive reserve price is inefficient.
-/

namespace Krishna.PrivateValues

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The seller's payoff -/

omit [DecidableEq ι] in
/-- **p. 22** (Krishna): the seller's expected payoff if the object is worth `x₀` to him when it is
not sold: the expectation of the revenue plus `x₀` times the probability that nobody gets the
object. -/
noncomputable def Format.sellerPayoff (A : Format ι) (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ)
    (x₀ : ℝ) : ℝ :=
  ∫ y, (A.revenueAt (fun j => β j (y j)) +
    (1 - ∑ i, winProb A.reserve (fun j => β j (y j)) i) * x₀) ∂(Measure.pi μ)

/-- **p. 22** (Krishna): `Π₀ = N E[m^A(X, r)] + F(r)^N x₀`. -/
noncomputable def sellerProfit (D : ValueDist) (N : ℕ) (x₀ r : ℝ) : ℝ :=
  N * exAntePayment D N r + D.F r ^ N * x₀

omit [DecidableEq ι] in
/-- The probability that all values are below `r` is `F(r)^N`. -/
theorem prob_all_lt (D : ValueDist) (r : ℝ) :
    (Measure.pi fun _ : ι => D.law).real {y | ∀ j, y j < r} = D.F r ^ Fintype.card ι := by
  have := D.isProbabilityMeasure_law
  have h : {y : ι → ℝ | ∀ j, y j < r} = Set.univ.pi fun _ => Set.Iio r := by ext y; simp
  rw [h, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ,
    ← measureReal_def, D.law_real_Iio]

omit [DecidableEq ι] in
theorem integrable_revenue_of_lintegral {A : Format ι} (hA : A.IsMeasurable) {D : ValueDist}
    {β : ℝ → ℝ} (hβ : AEMeasurable β D.law) (h0 : ∀ y : ι → ℝ, 0 ≤ A.revenueAt fun j => β (y j))
    (hfin : ∫⁻ y, ENNReal.ofReal (A.revenueAt fun j => β (y j))
      ∂(Measure.pi fun _ : ι => D.law) ≠ ⊤) :
    Integrable (fun y => A.revenueAt fun j => β (y j)) (Measure.pi fun _ : ι => D.law) := by
  refine ⟨(hA.revenueAt.comp_aemeasurable (aemeasurable_strategy hβ)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)]
  exact lt_top_iff_ne_top.2 hfin

omit [DecidableEq ι] in
/-- If the bidders with values of at least `r` are those who reach the reserve price, the object
remains unsold with probability `F(r)^N`. -/
theorem sellerPayoff_eq {A : Format ι} [Nonempty ι] {D : ValueDist} {β : ℝ → ℝ} {r : ℝ}
    (hβ : ∀ x ∈ openSupport D.ω, A.reserve ≤ β x ↔ r ≤ x)
    (hint : Integrable (fun y => A.revenueAt fun j => β (y j)) (Measure.pi fun _ : ι => D.law))
    (x₀ : ℝ) :
    A.sellerPayoff (fun _ => D.law) (fun _ => β) x₀ =
      A.expRevenue (fun _ => D.law) (fun _ => β) + D.F r ^ Fintype.card ι * x₀ := by
  have := D.isProbabilityMeasure_law
  have hm : MeasurableSet {y : ι → ℝ | ∀ j, y j < r} := by
    have : {y : ι → ℝ | ∀ j, y j < r} = ⋂ j, (fun y : ι → ℝ => y j) ⁻¹' Set.Iio r := by
      ext y; simp
    rw [this]
    exact MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Iio
  have h1 : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law),
      (1 - ∑ i, winProb A.reserve (fun j => β (y j)) i) * x₀ =
        {y : ι → ℝ | ∀ j, y j < r}.indicator (fun _ => x₀) y := by
    filter_upwards [ae_values_mem D] with y hy
    by_cases h : ∀ j, y j < r
    · rw [Set.indicator_of_mem (show y ∈ {y : ι → ℝ | ∀ j, y j < r} from h)]
      have h2 : ∀ j, β (y j) < A.reserve := fun j =>
        not_le.1 fun h' => absurd ((hβ _ (hy j)).1 h') (not_le.2 (h j))
      simp only [winProb_eq_zero_of_forall_lt h2, Finset.sum_const_zero, sub_zero, one_mul]
    · rw [Set.indicator_of_notMem (show y ∉ {y : ι → ℝ | ∀ j, y j < r} from h)]
      push Not at h
      obtain ⟨j, hj⟩ := h
      rw [sum_winProb ⟨j, (hβ _ (hy j)).2 hj⟩, sub_self, zero_mul]
  have h2 : Integrable ({y : ι → ℝ | ∀ j, y j < r}.indicator fun _ => x₀)
      (Measure.pi fun _ : ι => D.law) := (integrable_const x₀).indicator hm
  unfold Format.sellerPayoff Format.expRevenue
  rw [integral_add hint (h2.congr (h1.mono fun _ h => h.symm)), integral_congr_ae h1,
    integral_indicator hm, setIntegral_const, prob_all_lt, smul_eq_mul]

/-- **p. 22** (Krishna): in the equilibria of the first-price and of the second-price auction with
reserve price `r ≥ 0`, the seller's expected payoff is `Π₀ = N E[m^A(X, r)] + F(r)^N x₀`. -/
theorem sellerPayoff_reserve [Nontrivial ι] {D : ValueDist}
    (hD : HasFiniteRevenue D (Fintype.card ι)) (x₀ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (firstPrice ι r).sellerPayoff (fun _ => D.law) (fun _ => reserveBid D (Fintype.card ι) r) x₀ =
        sellerProfit D (Fintype.card ι) x₀ r ∧
      (secondPrice ι r).sellerPayoff (fun _ => D.law) (fun _ y => y) x₀ =
        sellerProfit D (Fintype.card ι) x₀ r := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  obtain ⟨h1, h2⟩ := lintegral_revenue_reserve (ι := ι) D hr
  obtain ⟨h3, h4⟩ := proposition_2_3_reserve (ι := ι) D hr
  have hfin : (Fintype.card ι : ENNReal) * exAntePaymentENN D (Fintype.card ι) r ≠ ⊤ := by
    rw [exAntePaymentENN_eq_ofReal hN hD hr]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  constructor
  · rw [sellerPayoff_eq (r := r) (fun x hx => ?_) (integrable_revenue_of_lintegral
      (firstPrice_isMeasurable r) (aemeasurable_of_monotoneOn
        (reserveBid_strictMonoOn D hN hr).monotoneOn) (fun y => ?_) (h1 ▸ hfin)) x₀, h3, h4 hD]
    · rfl
    · change r ≤ _ ↔ _
      rcases le_or_gt r x with h | h
      · exact ⟨fun _ => h, fun _ => (reserveBid_mem D hN hr h).1⟩
      · rw [reserveBid_of_le D _ h.le]
    · rw [firstPrice_revenueAt_reserve]
      split_ifs with h
      · exact hr.trans h
      · exact le_rfl
  · rw [sellerPayoff_eq (r := r) (β := fun y => y) (fun x hx => Iff.rfl)
      (integrable_revenue_of_lintegral (β := fun y => y) (secondPrice_isMeasurable r)
        aemeasurable_id (fun y => ?_) (h2 ▸ hfin)) x₀, h4 hD]
    · rfl
    · rw [secondPrice_revenueAt_reserve]
      split_ifs
      · exact hr.trans (le_max_left _ _)
      · exact le_rfl

/-! ### The derivative -/

theorem exAntePayment_eq_sub {D : ValueDist} {N : ℕ} (hD : HasFiniteRevenue D N) {r : ℝ}
    (hr : 0 ≤ r) :
    exAntePayment D N r = r * (1 - D.F r) * D.F r ^ (N - 1) +
      (exAntePayment D N 0 - ∫ y in (0 : ℝ)..r, y * (1 - D.F y) * highestPDF D (N - 1) y) := by
  rw [← intervalIntegral.integral_Ioi_sub_Ioi hD.integrableOn hr]
  simp only [exAntePayment, zero_mul, zero_add]
  ring

theorem exAntePayment_continuousOn {D : ValueDist} {N : ℕ} (hD : HasFiniteRevenue D N) :
    ContinuousOn (exAntePayment D N) (Set.Ici 0) := by
  have h1 : Continuous fun r => ∫ y in (0 : ℝ)..r, y * (1 - D.F y) * highestPDF D (N - 1) y :=
    intervalIntegral.continuous_primitive (fun a b => hD.intervalIntegrable) 0
  have h2 : Continuous fun r => r * (1 - D.F r) * D.F r ^ (N - 1) :=
    (continuous_id.mul (continuous_const.sub D.F_continuous)).mul (D.F_continuous.pow _)
  exact (h2.add (continuous_const.sub h1)).continuousOn.congr fun r hr =>
    exAntePayment_eq_sub hD hr

theorem sellerProfit_continuousOn {D : ValueDist} {N : ℕ} (hD : HasFiniteRevenue D N) (x₀ : ℝ) :
    ContinuousOn (sellerProfit D N x₀) (Set.Ici 0) :=
  (continuousOn_const.mul (exAntePayment_continuousOn hD)).add
    ((D.F_continuous.pow _).mul continuous_const).continuousOn

/-- **(2.11)** (Krishna, p. 22): at `0 < r < ω` the derivative of the seller's payoff is
`N [1 - F(r) - r f(r)] G(r) + N G(r) f(r) x₀ = N [1 - (r - x₀) λ(r)] (1 - F(r)) G(r)`, where
`λ = f/(1 - F)` is the hazard rate. -/
theorem equation_2_11 {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N) (x₀ : ℝ)
    {r : ℝ} (hr : r ∈ openSupport D.ω) :
    HasDerivAt (sellerProfit D N x₀)
        (N * (1 - D.F r - r * D.f r) * D.F r ^ (N - 1) + N * D.F r ^ (N - 1) * D.f r * x₀) r ∧
      N * (1 - D.F r - r * D.f r) * D.F r ^ (N - 1) + N * D.F r ^ (N - 1) * D.f r * x₀ =
        N * (1 - (r - x₀) * D.hazardRate r) * (1 - D.F r) * D.F r ^ (N - 1) := by
  constructor
  · have hc : ContinuousAt (fun y => y * (1 - D.F y) * highestPDF D (N - 1) y) r := by
      have hf : ContinuousAt D.f r := D.f_continuousOn.continuousAt
        ((isOpen_openSupport D.ω).mem_nhds hr)
      have hF := D.F_continuous.continuousAt (x := r)
      exact (continuousAt_id.mul (continuousAt_const.sub hF)).mul
        ((continuousAt_const.mul (hF.pow _)).mul hf)
    have h1 := intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable (a := 0) (b := r))
      (hD.aestronglyMeasurable.stronglyMeasurableAtFilter) hc
    have h2 := ((hasDerivAt_id r).mul ((D.hasDerivAt_F hr).const_sub 1)).mul
      (hasDerivAt_F_pow D (N - 1) hr)
    have h3 := ((h2.add (h1.const_sub (exAntePayment D N 0))).const_mul (N : ℝ)).add
      ((hasDerivAt_F_pow D N hr).mul_const x₀)
    refine (h3.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [(isOpen_openSupport D.ω).mem_nhds hr] with y hy
      rw [sellerProfit, exAntePayment_eq_sub hD hy.1.le]
      rfl
    · simp only [highestPDF, id_eq, Pi.mul_apply]
      ring
  · have h := D.one_sub_F_pos hr.2
    rw [hazardRate]
    field_simp
    ring

/-- **p. 23** (Krishna): "a marginal change in the reserve price affects revenues in the same way as
if there were a single bidder". The derivative (2.11) is `N G(r)` times the derivative of
`r (1 - F(r)) + F(r) x₀`, the seller's payoff from offering the object to a single bidder at the
price `r`. -/
theorem claim_2_o (D : ValueDist) (N : ℕ) (x₀ : ℝ) {r : ℝ} (hr : r ∈ openSupport D.ω) :
    HasDerivAt (fun r => r * (1 - D.F r) + D.F r * x₀)
        ((1 - (r - x₀) * D.hazardRate r) * (1 - D.F r)) r ∧
      N * (1 - (r - x₀) * D.hazardRate r) * (1 - D.F r) * D.F r ^ (N - 1) =
        N * D.F r ^ (N - 1) * ((1 - (r - x₀) * D.hazardRate r) * (1 - D.F r)) := by
  refine ⟨?_, by ring⟩
  have h1 := ((hasDerivAt_id r).mul ((D.hasDerivAt_F hr).const_sub 1)).add
    ((D.hasDerivAt_F hr).mul_const x₀)
  refine h1.congr_deriv ?_
  have h := D.one_sub_F_pos hr.2
  rw [hazardRate, id_eq]
  field_simp
  ring

/-- The sign of the derivative (2.11) is that of `1 - (r - x₀) λ(r)`. -/
theorem deriv_sellerProfit {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N)
    (x₀ : ℝ) {r : ℝ} (hr : r ∈ openSupport D.ω) :
    (0 < deriv (sellerProfit D N x₀) r ↔ (r - x₀) * D.hazardRate r < 1) ∧
      (deriv (sellerProfit D N x₀) r < 0 ↔ 1 < (r - x₀) * D.hazardRate r) ∧
      (deriv (sellerProfit D N x₀) r = 0 ↔ (r - x₀) * D.hazardRate r = 1) := by
  obtain ⟨h1, h2⟩ := equation_2_11 hN hD x₀ hr
  have hc : 0 < N * (1 - D.F r) * D.F r ^ (N - 1) := by
    have h3 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    exact mul_pos (mul_pos h3 (D.one_sub_F_pos hr.2)) (pow_pos (D.F_pos hr.1) _)
  have h4 : deriv (sellerProfit D N x₀) r =
      N * (1 - D.F r) * D.F r ^ (N - 1) * (1 - (r - x₀) * D.hazardRate r) := by
    rw [h1.deriv, h2]; ring
  rw [h4]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_pos_iff_of_pos_left hc, sub_pos]
  · exact ⟨fun h => by
      have := neg_of_mul_neg_right h hc.le
      linarith, fun h => mul_neg_of_pos_of_neg hc (by linarith)⟩
  · rw [mul_eq_zero, or_iff_right hc.ne', sub_eq_zero, eq_comm]

/-! ### The exclusion principle -/

/-- **p. 22** (Krishna): the seller would not set a reserve price below his value `x₀`: his payoff
is strictly increasing in the reserve price on `[0, x₀]`. -/
theorem claim_2_p {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N) {x₀ : ℝ}
    (hx : (x₀ : EReal) < D.ω) : StrictMonoOn (sellerProfit D N x₀) (Set.Icc 0 x₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 x₀)
    ((sellerProfit_continuousOn hD x₀).mono fun r hr => hr.1) fun r hr => ?_
  rw [interior_Icc] at hr
  have hrS : r ∈ openSupport D.ω := ⟨hr.1, (EReal.coe_lt_coe_iff.2 hr.2).trans hx⟩
  refine (deriv_sellerProfit hN hD x₀ hrS).1.2 ?_
  have := D.hazardRate_pos hrS
  nlinarith [hr.2]

/-- **The exclusion principle** (Krishna, pp. 22-23) for `x₀ > 0`: the derivative of the seller's
payoff at `r = x₀` is positive, so some reserve price `r > x₀`, arbitrarily close to `x₀`, is better
than `x₀`. -/
theorem claim_2_q {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N) {x₀ : ℝ}
    (hx : x₀ ∈ openSupport D.ω) :
    0 < deriv (sellerProfit D N x₀) x₀ ∧
      ∀ᶠ r in 𝓝[>] x₀, sellerProfit D N x₀ x₀ < sellerProfit D N x₀ r := by
  have h1 : 0 < deriv (sellerProfit D N x₀) x₀ :=
    (deriv_sellerProfit hN hD x₀ hx).1.2 (by rw [sub_self, zero_mul]; exact one_pos)
  refine ⟨h1, ?_⟩
  have h2 := (equation_2_11 hN hD x₀ hx).1.differentiableAt.hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at h2
  have h3 := h2.eventually (lt_mem_nhds h1)
  have h4 : 𝓝[>] x₀ ≤ 𝓝[≠] x₀ := nhdsWithin_mono _ fun y hy => ne_of_gt hy
  filter_upwards [h4 h3, self_mem_nhdsWithin] with r hr hr'
  rw [slope_def_field] at hr
  have h5 : 0 < r - x₀ := sub_pos.2 hr'
  have := (div_pos_iff_of_pos_right h5).1 hr
  linarith

/-- The change of the seller's payoff from a reserve price if `x₀ = 0`. -/
theorem sellerProfit_zero_sub {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N)
    {r : ℝ} (hr : 0 ≤ r) :
    sellerProfit D N 0 r - sellerProfit D N 0 0 = N * (r * (1 - D.F r) * D.F r ^ (N - 1) -
        ∫ y in (0 : ℝ)..r, y * (1 - D.F y) * highestPDF D (N - 1) y) ∧
      0 ≤ ∫ y in (0 : ℝ)..r, y * (1 - D.F y) * highestPDF D (N - 1) y ∧
      ∫ y in (0 : ℝ)..r, y * (1 - D.F y) * highestPDF D (N - 1) y ≤
        r * D.F r ^ (N - 1) - ∫ y in (0 : ℝ)..r, D.F y ^ (N - 1) := by
  refine ⟨?_, intervalIntegral.integral_nonneg hr fun y hy => revenueIntegrand_nonneg D N hy.1, ?_⟩
  · simp only [sellerProfit, mul_zero, add_zero]
    rw [exAntePayment_eq_sub hD hr]
    ring
  · have h1 := (highestDist D (N - 1) (by omega)).integral_id_mul_f hr
    simp only [highestDist_F] at h1
    rw [← h1]
    refine intervalIntegral.integral_mono_on hr hD.intervalIntegrable
      (intervalIntegrable_id_mul_highestPDF D hN 0 r) fun y hy => ?_
    change _ ≤ y * highestPDF D (N - 1) y
    refine mul_le_mul_of_nonneg_right ?_ (highestPDF_nonneg D _ y)
    exact mul_le_of_le_one_right hy.1 (by linarith [D.F_nonneg y])

/-- **p. 22** (Krishna): if `x₀ = 0` the (right) derivative of the seller's payoff at `r = 0` is
`0`. -/
theorem claim_2_r_deriv {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N) :
    HasDerivWithinAt (sellerProfit D N 0) 0 (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun r => N * D.F r ^ (N - 1)) (𝓝[Set.Ici 0 \ {0}] 0) (𝓝 0) := by
    have h : Continuous fun r => (N : ℝ) * D.F r ^ (N - 1) :=
      continuous_const.mul (D.F_continuous.pow _)
    have h2 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ici 0 \ {0}))
    rwa [D.F_zero, zero_pow (by omega), mul_zero] at h2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr.2)
  obtain ⟨h1, h2, h3⟩ := sellerProfit_zero_sub hN hD hr0.le
  have hG : 0 ≤ D.F r ^ (N - 1) := pow_nonneg (D.F_nonneg r) _
  have h4 : 0 ≤ ∫ y in (0 : ℝ)..r, D.F y ^ (N - 1) :=
    intervalIntegral.integral_nonneg hr0.le fun y _ => pow_nonneg (D.F_nonneg y) _
  have h5 : 0 ≤ r * (1 - D.F r) * D.F r ^ (N - 1) :=
    mul_nonneg (mul_nonneg hr0.le (sub_nonneg.2 (D.F_le_one r))) hG
  have h6 : r * (1 - D.F r) * D.F r ^ (N - 1) ≤ r * D.F r ^ (N - 1) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr0.le (by linarith [D.F_nonneg r])) hG
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [slope_def_field, sub_zero, h1, Real.norm_eq_abs, abs_div, abs_of_pos hr0,
    div_le_iff₀ hr0, abs_mul, abs_of_nonneg hN0]
  have h7 : |r * (1 - D.F r) * D.F r ^ (N - 1) -
      ∫ y in (0 : ℝ)..r, y * (1 - D.F y) * highestPDF D (N - 1) y| ≤ r * D.F r ^ (N - 1) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  calc (N : ℝ) * _ ≤ N * (r * D.F r ^ (N - 1)) := mul_le_mul_of_nonneg_left h7 hN0
    _ = _ := by ring

/-- **p. 22** (Krishna): if `x₀ = 0` and the hazard rate is bounded near `0`, the seller's payoff
has a strict local minimum at `r = 0`: it is strictly increasing in the reserve price near `0`. -/
theorem claim_2_r {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N) {C δ : ℝ}
    (hδ : 0 < δ) (hC : ∀ r ∈ openSupport D.ω, r < δ → D.hazardRate r ≤ C) :
    ∃ ε > 0, StrictMonoOn (sellerProfit D N 0) (Set.Icc 0 ε) := by
  obtain ⟨w, hw⟩ := openSupport_nonempty D.ω_pos
  set ε := min (min w (δ / 2)) (1 / (|C| + 1)) with hε
  have hCpos : 0 < |C| + 1 := by positivity
  have hε0 : 0 < ε := lt_min (lt_min hw.1 (by linarith)) (by positivity)
  refine ⟨ε, hε0, strictMonoOn_of_deriv_pos (convex_Icc 0 ε)
    ((sellerProfit_continuousOn hD 0).mono fun r hr => hr.1) fun r hr => ?_⟩
  rw [interior_Icc] at hr
  have h1 : r < w := hr.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : r < δ / 2 := hr.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : r < 1 / (|C| + 1) := hr.2.trans_le (min_le_right _ _)
  have hrS : r ∈ openSupport D.ω := ⟨hr.1, (EReal.coe_lt_coe_iff.2 h1).trans hw.2⟩
  refine (deriv_sellerProfit hN hD 0 hrS).1.2 ?_
  rw [sub_zero]
  have h4 := hC r hrS (by linarith)
  rw [lt_div_iff₀ hCpos] at h3
  have h5 : r * D.hazardRate r ≤ r * |C| :=
    mul_le_mul_of_nonneg_left (h4.trans (le_abs_self C)) hr.1.le
  nlinarith [hr.1]

/-- For every distribution there are arbitrarily small `r > 0` with `∫₀ʳ G > r F(r) G(r)`. -/
theorem exists_small_reserve (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ∈ Set.Ioo 0 δ, r * D.F r ^ N < ∫ y in (0 : ℝ)..r, D.F y ^ (N - 1) := by
  by_contra hno
  push Not at hno
  -- work on `(0, δ')`, where `F ≤ 1/2`
  obtain ⟨δ', hδ'0, hδ'δ, hδ'F⟩ : ∃ δ' > 0, δ' < δ ∧ D.F δ' ≤ 1 / 2 := by
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), D.F x < 1 / 2 :=
      D.F_tendsto_zero.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨x, hx1, hx2⟩ := (h1.and (Ioo_mem_nhdsGT hδ)).exists
    exact ⟨x, hx2.1, hx2.2, hx1.le⟩
  set I : ℝ → ℝ := fun r => ∫ y in (0 : ℝ)..r, D.F y ^ (N - 1) with hI
  have hcont : Continuous fun y => D.F y ^ (N - 1) := D.F_continuous.pow _
  have hIpos : ∀ r, 0 < r → 0 < I r := fun r hr =>
    intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable 0 r)
      (fun y hy => pow_pos (D.F_pos hy.1) _) hr
  have hId : ∀ r, HasDerivAt I (D.F r ^ (N - 1)) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 r)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set p : ℝ := 1 / N with hp
  have hp0 : 0 < p := by positivity
  set c : ℝ := p / 2 with hc
  have hc0 : 0 < c := by positivity
  -- `h(r) = (I(r)/r)^{1/N}` grows at least like `c log r`
  set H : ℝ → ℝ := fun r => (I r / r) ^ p - c * Real.log r with hH
  have hAle : ∀ r ∈ Set.Ioc 0 δ', I r / r ≤ D.F r ^ N := fun r hr => by
    rw [div_le_iff₀ hr.1, mul_comm]
    exact hno r ⟨hr.1, hr.2.trans_lt hδ'δ⟩
  have hd : ∀ r ∈ Set.Ioc 0 δ', ∃ d, 0 ≤ d ∧ HasDerivAt H d r := by
    intro r hr
    have hApos : 0 < I r / r := div_pos (hIpos r hr.1) hr.1
    have h1 : HasDerivAt (fun r => I r / r) ((D.F r ^ (N - 1) * r - I r * 1) / r ^ 2) r :=
      (hId r).div (hasDerivAt_id r) hr.1.ne'
    have h2 := (h1.rpow_const (p := p) (Or.inl hApos.ne')).sub
      ((Real.hasDerivAt_log hr.1.ne').const_mul c)
    refine ⟨_, ?_, h2⟩
    -- `A' r = F^{N-1} - A ≥ F^{N-1}/2` and `A^{1/N - 1} F^{N-1} ≥ 1`
    set A := I r / r with hA
    have hF0 := D.F_pos hr.1
    have hFh : D.F r ≤ 1 / 2 := (D.F_mono hr.2).trans hδ'F
    have hAF := hAle r hr
    have hsplit : D.F r ^ N = D.F r ^ (N - 1) * D.F r := by
      rw [← pow_succ]; congr 1; omega
    have hGpos : 0 < D.F r ^ (N - 1) := pow_pos hF0 _
    have h3 : (D.F r ^ (N - 1) * r - I r * 1) / r ^ 2 = (D.F r ^ (N - 1) - A) / r := by
      have := hr.1.ne'
      rw [hA]; field_simp
    have h4 : D.F r ^ (N - 1) / 2 ≤ D.F r ^ (N - 1) - A := by nlinarith
    have h5 : (D.F r ^ (N - 1))⁻¹ ≤ A ^ (p - 1) := by
      have h6 : (D.F r ^ N) ^ (p - 1) ≤ A ^ (p - 1) :=
        Real.rpow_le_rpow_of_nonpos hApos hAF (by
          have : p ≤ 1 := by
            rw [hp, div_le_one hN0]; exact_mod_cast (by omega : 1 ≤ N)
          linarith)
      have h7 : (D.F r ^ N) ^ (p - 1) = (D.F r ^ (N - 1))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hF0.le, ← Real.rpow_natCast,
          ← Real.rpow_neg hF0.le]
        congr 1
        rw [hp, Nat.cast_sub (by omega), Nat.cast_one]
        field_simp
        ring
      rwa [h7] at h6
    have h8 : 1 / 2 ≤ (D.F r ^ (N - 1) - A) * A ^ (p - 1) := by
      calc (1 : ℝ) / 2 = D.F r ^ (N - 1) / 2 * (D.F r ^ (N - 1))⁻¹ := by field_simp
        _ ≤ (D.F r ^ (N - 1) - A) * A ^ (p - 1) :=
          mul_le_mul h4 h5 (inv_nonneg.2 hGpos.le) (by linarith)
    rw [h3]
    have h9 : (D.F r ^ (N - 1) - A) / r * p * A ^ (p - 1) - c * r⁻¹ =
        p / r * ((D.F r ^ (N - 1) - A) * A ^ (p - 1) - 1 / 2) := by
      rw [hc]; field_simp
    rw [h9]
    exact mul_nonneg (div_nonneg hp0.le hr.1.le) (by linarith)
  have hmono : MonotoneOn H (Set.Ioc 0 δ') := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 δ') (fun r hr => ?_) (fun r hr => ?_)
      fun r hr => ?_
    · obtain ⟨d, -, h⟩ := hd r hr
      exact h.continuousAt.continuousWithinAt
    · obtain ⟨d, -, h⟩ := hd r (interior_subset hr)
      exact h.differentiableAt.differentiableWithinAt
    · obtain ⟨d, h0, h⟩ := hd r (interior_subset hr)
      rwa [h.deriv]
  -- but `-c log r` is unbounded near `0`
  have hlim : Tendsto (fun r => -(c * Real.log r)) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.const_mul_atBot hc0)
  obtain ⟨r, hr1, hr2⟩ :=
    ((hlim.eventually_gt_atTop (H δ')).and (Ioo_mem_nhdsGT hδ'0)).exists
  have h1 := hmono ⟨hr2.1, hr2.2.le⟩ ⟨hδ'0, le_rfl⟩ hr2.2.le
  have h2 : 0 ≤ (I r / r) ^ p := Real.rpow_nonneg (div_pos (hIpos r hr2.1) hr2.1).le _
  simp only [hH] at h1 hr1
  linarith

/-- **The exclusion principle** (Krishna, pp. 22-23) for `x₀ = 0`: some arbitrarily small reserve
price `r > 0` is better than none. The hazard rate need not be bounded near `0`. -/
theorem claim_2_s {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N) {δ : ℝ}
    (hδ : 0 < δ) : ∃ r ∈ Set.Ioo 0 δ, sellerProfit D N 0 0 < sellerProfit D N 0 r := by
  obtain ⟨r, hr, h⟩ := exists_small_reserve D hN hδ
  obtain ⟨h1, -, h3⟩ := sellerProfit_zero_sub hN hD hr.1.le
  refine ⟨r, hr, ?_⟩
  have hsplit : D.F r ^ N = D.F r * D.F r ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h4 : 0 < r * (1 - D.F r) * D.F r ^ (N - 1) -
      ∫ y in (0 : ℝ)..r, y * (1 - D.F y) * highestPDF D (N - 1) y := by
    rw [hsplit] at h
    nlinarith
  have := mul_pos hN0 h4
  linarith

/-! ### Optimal reserve prices -/

/-- `r` is an optimal reserve price: it maximizes the seller's payoff over all `r ≥ 0`. -/
def IsOptimalReserve (D : ValueDist) (N : ℕ) (x₀ r : ℝ) : Prop :=
  0 ≤ r ∧ IsMaxOn (sellerProfit D N x₀) (Set.Ici 0) r

/-- With a reserve price of `ω` or more the object is almost surely not sold. -/
theorem sellerProfit_of_ge (D : ValueDist) (N : ℕ) (x₀ : ℝ) {r : ℝ} (hr : D.ω ≤ r) :
    sellerProfit D N x₀ r = x₀ := by
  have h1 : ∫ y in Set.Ioi r, y * (1 - D.F y) * highestPDF D (N - 1) y = 0 := by
    refine (setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_).trans
        (integral_zero ℝ ℝ)
    have hy' : D.ω ≤ y := hr.trans (EReal.coe_le_coe_iff.2 (le_of_lt hy))
    simp [D.F_eq_one hy']
  rw [sellerProfit, exAntePayment, h1, D.F_eq_one hr]
  simp

/-- If the object is sold it is sold at a price of at least `r`: `Π₀(r) ≥ r + F(r)^N (x₀ - r)`. -/
theorem sellerProfit_ge {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N) (x₀ : ℝ)
    {r : ℝ} (hr : 0 ≤ r) : r * (1 - D.F r ^ N) + D.F r ^ N * x₀ ≤ sellerProfit D N x₀ r := by
  have := D.isProbabilityMeasure_law
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hT : IntegrableOn (thresholdPayment D N r) (Set.Ici r) D.law := by
    refine ⟨(measurable_thresholdPayment D hN r).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ici).mono fun y hy =>
      (mul_nonneg hr (pow_nonneg (D.F_nonneg y) _)).trans (threshold_le_payment D hN hr hy))]
    change exAntePaymentENN D N r < ⊤
    rw [exAntePaymentENN_eq_ofReal hN hD hr]
    exact ENNReal.ofReal_lt_top
  have hG : IntegrableOn (fun y => r * D.F y ^ (N - 1)) (Set.Ici r) D.law := by
    refine (Integrable.of_bound ((continuous_const.mul
      (D.F_continuous.pow _)).aestronglyMeasurable) |r| (Eventually.of_forall fun y => ?_))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (D.F_nonneg y) _)]
    exact mul_le_of_le_one_right (abs_nonneg r) (pow_le_one₀ (D.F_nonneg y) (D.F_le_one y))
  have h1 := setIntegral_mono_on hG hT measurableSet_Ici
    fun y hy => threshold_le_payment D hN hr hy
  rw [integral_thresholdPayment hN hD hr, integral_const_mul] at h1
  have h2 : N * ∫ y in Set.Ici r, D.F y ^ (N - 1) ∂D.law = 1 - D.F r ^ N := by
    have h3 := (highestDist D N (by omega)).law_real_Ici r
    rw [law_real_apply _ measurableSet_Ici, highestDist_F] at h3
    rw [← h3, D.setIntegral_law _ measurableSet_Ici, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change (N : ℝ) * (D.F y ^ (N - 1) * D.f y) = N * D.F y ^ (N - 1) * D.f y
    ring
  have h4 := mul_le_mul_of_nonneg_left h1 hN0.le
  have h5 : (N : ℝ) * (r * ∫ y in Set.Ici r, D.F y ^ (N - 1) ∂D.law) = r * (1 - D.F r ^ N) := by
    rw [← h2]; ring
  rw [sellerProfit]
  linarith

/-- Some reserve price in `(x₀, ω)` yields the seller more than keeping the object. -/
theorem exists_sellerProfit_gt {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N)
    {x₀ : ℝ} (h0 : 0 ≤ x₀) (hx : (x₀ : EReal) < D.ω) :
    ∃ r ∈ openSupport D.ω, x₀ < r ∧ x₀ < sellerProfit D N x₀ r := by
  obtain ⟨r, hr1, hr2⟩ := exists_real_between hx
  have hrS : r ∈ openSupport D.ω := ⟨h0.trans_lt hr1, hr2⟩
  refine ⟨r, hrS, hr1, lt_of_lt_of_le ?_ (sellerProfit_ge hN hD x₀ hrS.1.le)⟩
  have h1 : D.F r ^ N < 1 := pow_lt_one₀ (D.F_nonneg r) (D.F_lt_one hr2) (by omega)
  nlinarith

/-- **(2.12)** (Krishna, p. 23), necessity, and the exclusion principle in full: an optimal reserve
price `r*` satisfies `x₀ < r* < ω` and `(r* - x₀) λ(r*) = 1`, or equivalently
`r* - 1/λ(r*) = x₀`. -/
theorem equation_2_12 {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N) {x₀ r : ℝ}
    (h0 : 0 ≤ x₀) (hx : (x₀ : EReal) < D.ω) (hr : IsOptimalReserve D N x₀ r) :
    x₀ < r ∧ (r : EReal) < D.ω ∧ (r - x₀) * D.hazardRate r = 1 ∧ r - 1 / D.hazardRate r = x₀ := by
  obtain ⟨hr0, hmax⟩ := hr
  have hrω : (r : EReal) < D.ω := by
    by_contra h
    obtain ⟨s, hs, -, h1⟩ := exists_sellerProfit_gt hN hD h0 hx
    have h2 : sellerProfit D N x₀ s ≤ sellerProfit D N x₀ r := hmax hs.1.le
    rw [sellerProfit_of_ge D N x₀ (not_lt.1 h)] at h2
    linarith
  have hrx : x₀ < r := by
    by_contra h
    push Not at h
    have h1 : sellerProfit D N x₀ r ≤ sellerProfit D N x₀ x₀ :=
      (claim_2_p hN hD hx).monotoneOn ⟨hr0, h⟩ ⟨h0, le_rfl⟩ h
    have h2 : ∃ s, 0 ≤ s ∧ sellerProfit D N x₀ x₀ < sellerProfit D N x₀ s := by
      rcases h0.eq_or_lt with h3 | h3
      · subst h3
        obtain ⟨s, hs, h4⟩ := claim_2_s hN hD one_pos
        exact ⟨s, hs.1.le, h4⟩
      · obtain ⟨s, h4, h5⟩ := ((claim_2_q hN hD ⟨h3, hx⟩).2.and self_mem_nhdsWithin).exists
        exact ⟨s, h0.trans (le_of_lt h5), h4⟩
    obtain ⟨s, hs, h3⟩ := h2
    have h4 : sellerProfit D N x₀ s ≤ sellerProfit D N x₀ r := hmax hs
    linarith
  have hrS : r ∈ openSupport D.ω := ⟨h0.trans_lt hrx, hrω⟩
  have hloc : IsLocalMax (sellerProfit D N x₀) r := hmax.isLocalMax (Ici_mem_nhds hrS.1)
  have h1 := (deriv_sellerProfit hN hD x₀ hrS).2.2.1 hloc.deriv_eq_zero
  refine ⟨hrx, hrω, h1, ?_⟩
  have h2 := D.hazardRate_pos hrS
  rw [← h1]
  field_simp
  linarith

/-- **(2.12)** (Krishna, p. 23), sufficiency. If the hazard rate is nondecreasing, a reserve price
`r* ∈ (0, ω)` with `(r* - x₀) λ(r*) = 1` maximizes the seller's payoff over all reserve prices, and
it is the only optimal one: the payoff is strictly increasing on `[0, r*]` and strictly decreasing
between `r*` and `ω`. -/
theorem equation_2_12_sufficient {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N)
    (hinc : MonotoneOn D.hazardRate (openSupport D.ω)) {x₀ r : ℝ} (hr : r ∈ openSupport D.ω)
    (hfoc : (r - x₀) * D.hazardRate r = 1) :
    IsOptimalReserve D N x₀ r ∧ (∀ s, IsOptimalReserve D N x₀ s → s = r) ∧
      StrictMonoOn (sellerProfit D N x₀) (Set.Icc 0 r) ∧
      StrictAntiOn (sellerProfit D N x₀) (Set.Ici r ∩ closedSupport D.ω) := by
  have hlam := D.hazardRate_pos hr
  have hrx : x₀ < r := by
    by_contra h
    push Not at h
    nlinarith
  have hup : StrictMonoOn (sellerProfit D N x₀) (Set.Icc 0 r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 r)
      ((sellerProfit_continuousOn hD x₀).mono fun s hs => hs.1) fun s hs => ?_
    rw [interior_Icc] at hs
    have hsS : s ∈ openSupport D.ω := ⟨hs.1, (EReal.coe_lt_coe_iff.2 hs.2).trans hr.2⟩
    refine (deriv_sellerProfit hN hD x₀ hsS).1.2 ?_
    have h1 := D.hazardRate_pos hsS
    have h2 := hinc hsS hr hs.2.le
    rcases le_or_gt s x₀ with h | h
    · nlinarith
    · nlinarith [hs.2]
  have hdown : StrictAntiOn (sellerProfit D N x₀) (Set.Ici r ∩ closedSupport D.ω) := by
    refine strictAntiOn_of_deriv_neg ((convex_Ici r).inter (closedSupport_convex _))
      ((sellerProfit_continuousOn hD x₀).mono fun s hs => hs.2.1) fun s hs => ?_
    rw [interior_inter, interior_Ici] at hs
    have hsS : s ∈ openSupport D.ω := by
      refine ⟨hr.1.trans hs.1, ?_⟩
      obtain ⟨u, hu1, hu2⟩ := ((mem_nhdsWithin_of_mem_nhds
        (mem_interior_iff_mem_nhds.1 hs.2) : closedSupport D.ω ∈ 𝓝[>] s) |>
          fun h => (Filter.inter_mem h self_mem_nhdsWithin : _ ∈ 𝓝[>] s) |>
            Filter.nonempty_of_mem)
      exact (EReal.coe_lt_coe_iff.2 hu2).trans_le hu1.2
    refine (deriv_sellerProfit hN hD x₀ hsS).2.1.2 ?_
    have h2 := hinc hr hsS (le_of_lt hs.1)
    have h3 : r < s := hs.1
    nlinarith
  -- strict comparison with every other reserve price
  have hstrict : ∀ s, 0 ≤ s → s ≠ r → sellerProfit D N x₀ s < sellerProfit D N x₀ r := by
    intro s hs hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hup ⟨hs, h.le⟩ ⟨hr.1.le, le_rfl⟩ h
    · have hrm : r ∈ Set.Ici r ∩ closedSupport D.ω :=
        ⟨Set.mem_Ici.2 le_rfl, openSupport_subset_closedSupport _ hr⟩
      rcases le_or_gt (s : EReal) D.ω with h' | h'
      · exact hdown hrm ⟨le_of_lt h, hs, h'⟩ h
      · -- `s > ω`: compare with `ω`
        have hωtop : D.ω ≠ ⊤ := ne_top_of_lt h'
        have hωbot : D.ω ≠ ⊥ := ne_bot_of_gt D.ω_pos
        obtain ⟨w, hw⟩ : ∃ w : ℝ, D.ω = w := ⟨D.ω.toReal, (EReal.coe_toReal hωtop hωbot).symm⟩
        have hrw : r < w := by have := hr.2; rw [hw] at this; exact_mod_cast this
        have h1 := hdown hrm ⟨le_of_lt hrw, hr.1.le.trans hrw.le, hw.ge⟩ hrw
        rw [sellerProfit_of_ge D N x₀ hw.le] at h1
        rwa [sellerProfit_of_ge D N x₀ h'.le]
  refine ⟨⟨hr.1.le, fun s hs => ?_⟩, fun s hs => ?_, hup, hdown⟩
  · by_cases h : s = r
    · subst h; exact le_refl (sellerProfit D N x₀ s)
    · exact (hstrict s hs h).le
  · by_contra h
    have h1 : sellerProfit D N x₀ r ≤ sellerProfit D N x₀ s := hs.2 hr.1.le
    exact absurd (hstrict s hs.1 h) (not_lt.2 h1)

/-- **p. 23** (Krishna): if the hazard rate is nondecreasing, the optimal reserve price does not
depend on the number of bidders. -/
theorem claim_2_t {D : ValueDist} {N N' : ℕ} (hN : 2 ≤ N) (hN' : 2 ≤ N')
    (hD : HasFiniteRevenue D N) (hD' : HasFiniteRevenue D N')
    (hinc : MonotoneOn D.hazardRate (openSupport D.ω)) {x₀ r : ℝ} (h0 : 0 ≤ x₀)
    (hx : (x₀ : EReal) < D.ω) : IsOptimalReserve D N x₀ r ↔ IsOptimalReserve D N' x₀ r := by
  have key : ∀ {M M' : ℕ}, 2 ≤ M → 2 ≤ M' → HasFiniteRevenue D M → HasFiniteRevenue D M' →
      IsOptimalReserve D M x₀ r → IsOptimalReserve D M' x₀ r := by
    intro M M' hM hM' h1 h2 h
    obtain ⟨h3, h4, h5, -⟩ := equation_2_12 hM h1 h0 hx h
    exact (equation_2_12_sufficient hM' h2 hinc ⟨h0.trans_lt h3, h4⟩ h5).1
  exact ⟨key hN hN' hD hD', key hN' hN hD' hD⟩

/-- As the reserve price grows, the seller's payoff tends to `x₀` if the mean is finite. -/
theorem sellerProfit_tendsto {D : ValueDist} (hD : Integrable (fun x => x) D.law) {N : ℕ}
    (hN : 2 ≤ N) (x₀ : ℝ) : Tendsto (sellerProfit D N x₀) atTop (𝓝 x₀) := by
  have := D.isProbabilityMeasure_law
  have hR := hasFiniteRevenue_of_mean hD hN
  have tail : ∀ {μ : Measure ℝ} {h : ℝ → ℝ}, Integrable h μ →
      Tendsto (fun r : ℝ => ∫ y in Set.Ioi r, h y ∂μ) atTop (𝓝 0) := by
    intro μ h hh
    have h1 : Tendsto (fun r : ℝ => ∫ y in Set.Iic r, h y ∂μ) atTop (𝓝 (∫ y, h y ∂μ)) :=
      (aecover_Iic tendsto_id).integral_tendsto_of_countably_generated hh
    have h2 : (fun r : ℝ => ∫ y in Set.Ioi r, h y ∂μ) =
        fun r => (∫ y, h y ∂μ) - ∫ y in Set.Iic r, h y ∂μ := by
      funext r
      rw [← integral_add_compl measurableSet_Iic hh, Set.compl_Iic]
      ring
    rw [h2]
    simpa using h1.const_sub (∫ y, h y ∂μ)
  have h1 : Tendsto (fun r => r * (1 - D.F r)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tail hD) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with r hr
      exact mul_nonneg hr (sub_nonneg.2 (D.F_le_one r))
    · refine Eventually.of_forall fun r => ?_
      have h2 : ∫ _ in Set.Ioi r, r ∂D.law ≤ ∫ t in Set.Ioi r, t ∂D.law :=
        setIntegral_mono_on (integrable_const r).integrableOn hD.integrableOn
          measurableSet_Ioi fun t ht => le_of_lt ht
      rwa [setIntegral_const, law_real_Ioi, smul_eq_mul, mul_comm] at h2
  have hF := D.F_tendsto_atTop
  have h3 := (((h1.mul (hF.pow (N - 1))).add (tail (μ := volume) hR)).const_mul (N : ℝ)).add
    ((hF.pow N).mul_const x₀)
  have h4 : (N : ℝ) * (0 * 1 ^ (N - 1) + 0) + 1 ^ N * x₀ = x₀ := by simp
  rw [h4] at h3
  exact h3

/-- An optimal reserve price exists if the values have a finite mean, as assumed in §2.1. -/
theorem exists_optimal_reserve {D : ValueDist} (hD : Integrable (fun x => x) D.law) {N : ℕ}
    (hN : 2 ≤ N) {x₀ : ℝ} (h0 : 0 ≤ x₀) (hx : (x₀ : EReal) < D.ω) :
    ∃ r, IsOptimalReserve D N x₀ r := by
  have hR := hasFiniteRevenue_of_mean hD hN
  obtain ⟨s, hs, -, h1⟩ := exists_sellerProfit_gt hN hR h0 hx
  obtain ⟨R, hR1⟩ := eventually_atTop.1
    ((sellerProfit_tendsto hD hN x₀).eventually (gt_mem_nhds h1))
  have hsR : s < R := by
    by_contra h
    exact lt_irrefl _ (hR1 s (not_lt.1 h))
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 (hs.1.le.trans hsR.le))
    ((sellerProfit_continuousOn hR x₀).mono fun t ht => ht.1)
  refine ⟨r, hr.1, fun t ht => ?_⟩
  rcases le_or_gt t R with h | h
  · exact hmax ⟨ht, h⟩
  · exact (hR1 t h.le).le.trans (hmax ⟨hs.1.le, hsR.le⟩)

/-- The distribution function `F(x) = 1 - 1/(1 + x)` on `[0, ∞)`, which has an infinite mean. -/
theorem heavyTail_exists : ∃ D : ValueDist, D.ω = ⊤ ∧
    (∀ x : ℝ, 0 < x → D.F x = 1 - 1 / (1 + x)) ∧ ∀ x : ℝ, 0 < x → D.f x = 1 / (1 + x) ^ 2 := by
  have hd : ∀ x ∈ openSupport ⊤, HasDerivAt (fun x : ℝ => 1 - 1 / (1 + x)) (1 / (1 + x) ^ 2) x := by
    intro x hx
    have h0 : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
    have h1 := ((hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id x).const_add 1) h0).const_sub 1
    refine h1.congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have hlim0 : Tendsto (fun x : ℝ => 1 - 1 / (1 + x)) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun x : ℝ => 1 - 1 / (1 + x)) 0 :=
      continuousAt_const.sub (continuousAt_const.div (by fun_prop) (by norm_num))
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto (fun x : ℝ => 1 - 1 / (1 + x)) (upperEnd ⊤) (𝓝 1) := by
    rw [upperEnd_top]
    have h : Tendsto (fun x : ℝ => 1 / (1 + x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
    simpa using h.const_sub 1
  have hpos : ∀ x ∈ openSupport ⊤, 0 < 1 / (1 + x) ^ 2 := fun x hx => by
    have := hx.1; positivity
  have hcont : ContinuousOn (fun x : ℝ => 1 / (1 + x) ^ 2) (openSupport ⊤) :=
    continuousOn_const.div (by fun_prop) fun x hx => by
      have := hx.1; positivity
  refine ⟨ofCDF ⊤ (by simp) _ _ hd hpos hcont hlim0 hlim1, rfl, fun x hx => ?_, fun x hx => ?_⟩
  · exact ofCDF_F hd hpos hcont hlim0 hlim1 ⟨hx, EReal.coe_lt_top x⟩
  · exact ofCDF_f hd hpos hcont hlim0 hlim1 ⟨hx, EReal.coe_lt_top x⟩

/-- With an infinite mean there may be no optimal reserve price, even though the expected revenue is
finite: with two bidders, `F(x) = 1 - 1/(1 + x)` and `x₀ = 0`, the seller's payoff is strictly
increasing in the reserve price on `[0, ∞)`. -/
theorem optimal_reserve_needs_mean : ∃ D : ValueDist, HasFiniteRevenue D 2 ∧
    StrictMonoOn (sellerProfit D 2 0) (Set.Ici 0) ∧ ¬ ∃ r, IsOptimalReserve D 2 0 r := by
  obtain ⟨D, hω, hF, hf⟩ := heavyTail_exists
  have hR : HasFiniteRevenue D 2 := by
    refine D.f_int.mono' (((measurable_id.mul (measurable_const.sub
      D.F_continuous.measurable)).mul (measurable_highestPDF D _)).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    have h1 : highestPDF D (2 - 1) y = D.f y := by simp [highestPDF]
    change ‖y * (1 - D.F y) * highestPDF D (2 - 1) y‖ ≤ D.f y
    rw [h1, norm_mul, Real.norm_eq_abs (D.f y), abs_of_nonneg (D.f_nonneg y)]
    rcases lt_trichotomy y 0 with h | h | h
    · rw [D.f_zero y (Or.inl h), mul_zero]
    · rw [h, zero_mul, norm_zero, zero_mul]; exact D.f_nonneg 0
    · refine mul_le_of_le_one_left (D.f_nonneg y) ?_
      have h2 : y * (1 - D.F y) = y / (1 + y) := by rw [hF y h]; ring
      rw [h2, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by linarith)]
      linarith
  have hmono : StrictMonoOn (sellerProfit D 2 0) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (sellerProfit_continuousOn hR 0)
      fun r hr => ?_
    rw [interior_Ici] at hr
    have hr0 : 0 < r := hr
    have hrS : r ∈ openSupport D.ω := ⟨hr0, by rw [hω]; exact EReal.coe_lt_top r⟩
    refine (deriv_sellerProfit le_rfl hR 0 hrS).1.2 ?_
    have h1 : (r - 0) * D.hazardRate r = r / (1 + r) := by
      rw [hazardRate, hF r hr0, hf r hr0]
      field_simp
      ring
    rw [h1, div_lt_one (by linarith)]
    linarith
  refine ⟨D, hR, hmono, ?_⟩
  rintro ⟨r, hr0, hmax⟩
  have hr1 : (0 : ℝ) ≤ r + 1 := by linarith
  have h1 : sellerProfit D 2 0 (r + 1) ≤ sellerProfit D 2 0 r := hmax hr1
  exact absurd (hmono hr0 hr1 (by linarith : r < r + 1)) (not_lt.2 h1)

/-! ### The gain and the loss from a small reserve price -/

/-- **p. 23** (Krishna): the effect of a reserve price `r > 0` on the revenue of the second-price
auction at given values. If the highest value is below `r` the revenue `Y₂` is lost. If `Y₂ < r ≤
Y₁` the object is sold at `r` instead of `Y₂`. In all other cases there is no effect. -/
theorem claim_2_u [Nontrivial ι] {r : ℝ} {y : ι → ℝ} (hy : ∀ j, 0 ≤ y j) :
    (orderStat 1 y < r → (secondPrice ι r).revenueAt y - (secondPrice ι 0).revenueAt y =
        -orderStat 2 y ∧ orderStat 2 y ≤ r) ∧
      (orderStat 2 y < r → r ≤ orderStat 1 y → (secondPrice ι r).revenueAt y -
        (secondPrice ι 0).revenueAt y = r - orderStat 2 y) ∧
      (r ≤ orderStat 2 y → (secondPrice ι r).revenueAt y = (secondPrice ι 0).revenueAt y) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have h12 : orderStat 2 y ≤ orderStat 1 y := orderStat_anti le_rfl (by norm_num) hN y
  rw [secondPrice_revenueAt y hy, secondPrice_revenueAt_reserve]
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · simp only [not_le.2 h, ↓reduceIte, zero_sub, true_and]
    exact h12.trans h.le
  · simp only [h', ↓reduceIte, max_eq_left h.le]
  · simp only [h.trans h12, ↓reduceIte, max_eq_right h]

omit [DecidableEq ι] in
/-- **p. 23** (Krishna): with two bidders the highest value is below `r` with probability `F(r)²`,
and only the second-highest is below `r` with probability `2 F(r) (1 - F(r))`. -/
theorem claim_2_u_prob (h2 : Fintype.card ι = 2) (D : ValueDist) (r : ℝ) :
    (Measure.pi fun _ : ι => D.law).real {y | orderStat 1 y ≤ r} = D.F r ^ 2 ∧
      (Measure.pi fun _ : ι => D.law).real {y | orderStat 2 y ≤ r ∧ r < orderStat 1 y} =
        2 * D.F r * (1 - D.F r) := by
  have := D.isProbabilityMeasure_law
  have h1 : (Measure.pi fun _ : ι => D.law).real {y | orderStat 1 y ≤ r} = D.F r ^ 2 := by
    rw [← orderStatCDF_eq D.law h2, equation_C_1 D (by norm_num)]
  have h3 : (Measure.pi fun _ : ι => D.law).real {y | orderStat 2 y ≤ r} =
      D.F r ^ 2 + 2 * D.F r * (1 - D.F r) := by
    rw [← orderStatCDF_eq D.law h2, (equation_C_2 D le_rfl r).1]
    norm_num
  refine ⟨h1, ?_⟩
  have hsub : {y : ι → ℝ | orderStat 1 y ≤ r} ⊆ {y | orderStat 2 y ≤ r} := fun y hy =>
    (orderStat_anti le_rfl (by norm_num) h2.ge y).trans hy
  have hset : {y : ι → ℝ | orderStat 2 y ≤ r ∧ r < orderStat 1 y} =
      {y | orderStat 2 y ≤ r} \ {y | orderStat 1 y ≤ r} := by
    ext y; simp
  rw [hset, measureReal_sdiff hsub (measurable_orderStat 1 measurableSet_Iic), h1, h3]
  ring

/-! ### Figure 2.5 -/

theorem uniformDist_hazardRate {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (uniformDist 1 one_pos).hazardRate r = 1 / (1 - r) := by
  rw [hazardRate, uniformDist_f one_pos hr, uniformDist_F one_pos ⟨hr.1.le, hr.2.le⟩]
  norm_num

theorem uniformDist_openSupport : openSupport (uniformDist 1 one_pos).ω = Set.Ioo 0 1 :=
  openSupport_coe 1

theorem uniformDist_hasFiniteRevenue {N : ℕ} (hN : 2 ≤ N) :
    HasFiniteRevenue (uniformDist 1 one_pos) N :=
  hasFiniteRevenue_of_mean (integrable_id_of_finite _ (EReal.coe_lt_top 1)) hN

/-- **p. 23** (Krishna): with uniform values on `[0, 1]` and `x₀ = 0` the optimal reserve price is
`1/2`, for every number of bidders `N ≥ 2`, and it is the only one. -/
theorem uniform_optimal_reserve {N : ℕ} (hN : 2 ≤ N) (r : ℝ) :
    IsOptimalReserve (uniformDist 1 one_pos) N 0 r ↔ r = 1 / 2 := by
  have hinc : MonotoneOn (uniformDist 1 one_pos).hazardRate
      (openSupport (uniformDist 1 one_pos).ω) := by
    rw [uniformDist_openSupport]
    intro a ha b hb hab
    rw [uniformDist_hazardRate ha, uniformDist_hazardRate hb]
    exact one_div_le_one_div_of_le (by linarith [hb.2]) (by linarith)
  have hm : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨h1, h2, -⟩ := equation_2_12_sufficient hN (uniformDist_hasFiniteRevenue hN) hinc
    (x₀ := 0) (r := 1 / 2) (by rw [uniformDist_openSupport]; exact hm)
    (by rw [uniformDist_hazardRate hm]; norm_num)
  exact ⟨h2 r, fun h => h ▸ h1⟩

/-- **Figure 2.5** (Krishna, pp. 23-24): with uniform values on `[0, 1]`, two bidders and `x₀ = 0`,
the expected revenue with the reserve price `r ∈ [0, 1]` is `1/3 + r² - (4/3) r³`. It is `1/3`
without a reserve price, `5/12` at the optimal reserve price `1/2`, and `0` at `r = 1`. -/
theorem figure_2_5 :
    (∀ r ∈ Set.Icc (0 : ℝ) 1,
      sellerProfit (uniformDist 1 one_pos) 2 0 r = 1 / 3 + r ^ 2 - 4 / 3 * r ^ 3) ∧
    sellerProfit (uniformDist 1 one_pos) 2 0 0 = 1 / 3 ∧
    sellerProfit (uniformDist 1 one_pos) 2 0 (1 / 2) = 5 / 12 ∧
    sellerProfit (uniformDist 1 one_pos) 2 0 1 = 0 ∧
    IsOptimalReserve (uniformDist 1 one_pos) 2 0 (1 / 2) := by
  have key : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      sellerProfit (uniformDist 1 one_pos) 2 0 r = 1 / 3 + r ^ 2 - 4 / 3 * r ^ 3 := by
    intro r hr
    have hsplit := intervalIntegral.integral_Ioi_sub_Ioi
      (uniformDist_hasFiniteRevenue le_rfl).integrableOn (a := r) (b := 1) hr.2
    have h1 : ∫ y in Set.Ioi (1 : ℝ), y * (1 - (uniformDist 1 one_pos).F y) *
        highestPDF (uniformDist 1 one_pos) (2 - 1) y = 0 := by
      refine (setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_).trans
        (integral_zero ℝ ℝ)
      have hy' : (uniformDist 1 one_pos).ω ≤ y := EReal.coe_le_coe_iff.2 (le_of_lt hy)
      simp [ValueDist.F_eq_one _ hy']
    have h2 : ∫ y in r..1, y * (1 - (uniformDist 1 one_pos).F y) *
        highestPDF (uniformDist 1 one_pos) (2 - 1) y = ∫ y in r..1, (y - y ^ 2) := by
      refine intervalIntegral.integral_congr_Ioo_of_le hr.2 fun y hy => ?_
      have hy' : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1.trans_lt hy.1, hy.2⟩
      simp only [highestPDF, uniformDist_F one_pos ⟨hy'.1.le, hy'.2.le⟩,
        uniformDist_f one_pos hy']
      norm_num
      ring
    have h3 : ∫ y in r..1, (y - y ^ 2) = 1 / 6 - r ^ 2 / 2 + r ^ 3 / 3 := by
      rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
        (intervalIntegral.intervalIntegrable_pow 2), integral_id, integral_pow]
      norm_num
      ring
    rw [h1, h2, h3, sub_zero] at hsplit
    rw [sellerProfit, exAntePayment, hsplit, uniformDist_F one_pos hr]
    norm_num
    ring
  refine ⟨key, ?_, ?_, ?_, (uniform_optimal_reserve le_rfl _).2 rfl⟩
  · rw [key 0 (by norm_num)]; norm_num
  · rw [key _ (by norm_num)]; norm_num
  · rw [key 1 (by norm_num)]; norm_num

/-- Figure 2.5 as a statement about the two auctions: with two bidders with uniform values and the
reserve price `1/2`, the expected revenue in both equilibria is `5/12`. -/
theorem figure_2_5_revenue (h2 : Fintype.card ι = 2) :
    (firstPrice ι (1 / 2)).expRevenue (fun _ => (uniformDist 1 one_pos).law)
        (fun _ => reserveBid (uniformDist 1 one_pos) (Fintype.card ι) (1 / 2)) = 5 / 12 ∧
      (secondPrice ι (1 / 2)).expRevenue (fun _ => (uniformDist 1 one_pos).law) (fun _ y => y) =
        5 / 12 := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨h1, h3⟩ := proposition_2_3_reserve (ι := ι) (uniformDist 1 one_pos)
    (r := 1 / 2) (by norm_num)
  have h4 := h3 (uniformDist_hasFiniteRevenue h2.ge)
  have h5 := figure_2_5.2.2.1
  rw [sellerProfit, mul_zero, add_zero] at h5
  rw [h1, h4, h2]
  exact ⟨h5, h5⟩

/-! ### Efficiency versus revenue -/

/-- **p. 24** (Krishna): with a reserve price `0 < r` the object remains unsold with the positive
probability `F(r)^N`, in both equilibria, and neither auction is efficient. Without a reserve price
both are (`firstPrice_isEfficient`, `secondPrice_isEfficient`). -/
theorem claim_2_v [Nontrivial ι] (D : ValueDist) {r : ℝ} (hr : 0 < r) :
    0 < D.F r ^ Fintype.card ι ∧
      (Measure.pi fun _ : ι => D.law).real {y | ∀ i, winProb r y i = 0} =
        D.F r ^ Fintype.card ι ∧
      (Measure.pi fun _ : ι => D.law).real {y | ∀ i,
        winProb r (fun j => reserveBid D (Fintype.card ι) r (y j)) i = 0} =
        D.F r ^ Fintype.card ι ∧
      ¬ (secondPrice ι r).IsEfficient (fun _ => D.law) (fun _ y => y) ∧
      ¬ (firstPrice ι r).IsEfficient (fun _ => D.law)
        fun _ => reserveBid D (Fintype.card ι) r := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hpos : 0 < D.F r ^ Fintype.card ι := pow_pos (D.F_pos hr) _
  have hiff : ∀ b : ι → ℝ, (∀ i, winProb r b i = 0) ↔ ∀ i, b i < r := by
    refine fun b => ⟨fun h i => ?_, fun h i => winProb_eq_zero_of_forall_lt h i⟩
    by_contra hi
    have := sum_winProb ⟨i, not_lt.1 hi⟩
    simp only [h, Finset.sum_const_zero] at this
    exact zero_ne_one this
  have hbid : ∀ x, reserveBid D (Fintype.card ι) r x < r ↔ x < r := by
    intro x
    rcases lt_or_ge x r with h | h
    · rw [reserveBid_of_le D _ h.le]
    · exact ⟨fun h' => absurd (reserveBid_mem D hN hr.le h).1 (not_le.2 h'),
        fun h' => absurd h (not_le.2 h')⟩
  have hprob := prob_all_lt (ι := ι) D r
  have hne : ∀ β : ℝ → ℝ, (∀ x, β x < r ↔ x < r) →
      ¬ ∀ᵐ x ∂(Measure.pi fun _ : ι => D.law), IsEfficientAt r (fun j => β (x j)) x := by
    intro β hβ h
    have h0 : (Measure.pi fun _ : ι => D.law) {y | ∀ j, y j < r} = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 h)
      intro y hy h'
      obtain ⟨⟨i, hi⟩, -⟩ := h'
      exact absurd ((hβ _).2 (hy i)) (not_lt.2 hi)
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hprob
    exact hpos.ne hprob
  refine ⟨hpos, ?_, ?_, hne (fun y => y) fun _ => Iff.rfl, hne _ hbid⟩
  · simp only [hiff]; exact hprob
  · simp only [hiff, hbid]; exact hprob

omit [DecidableEq ι] in
/-- **pp. 23-24** (Krishna): with an optimal reserve price `r` some bidders with values above the
seller's value `x₀` are excluded. With the positive probability `F(r)^N - F(x₀)^N` the object
remains with the seller although a bidder values it more. -/
theorem claim_2_v_excluded [Nonempty ι] (D : ValueDist) {x₀ r : ℝ} (h0 : 0 ≤ x₀) (hr : x₀ < r)
    (hω : (r : EReal) ≤ D.ω) :
    (Measure.pi fun _ : ι => D.law).real
        {y | (∀ i, winProb r y i = 0) ∧ ∃ i, x₀ ≤ y i} =
        D.F r ^ Fintype.card ι - D.F x₀ ^ Fintype.card ι ∧
      0 < D.F r ^ Fintype.card ι - D.F x₀ ^ Fintype.card ι := by
  have := D.isProbabilityMeasure_law
  have hiff : ∀ b : ι → ℝ, (∀ i, winProb r b i = 0) ↔ ∀ i, b i < r := by
    refine fun b => ⟨fun h i => ?_, fun h i => winProb_eq_zero_of_forall_lt h i⟩
    by_contra hi
    have := sum_winProb ⟨i, not_lt.1 hi⟩
    simp only [h, Finset.sum_const_zero] at this
    exact zero_ne_one this
  constructor
  · have hset : {y : ι → ℝ | (∀ i, winProb r y i = 0) ∧ ∃ i, x₀ ≤ y i} =
        {y | ∀ i, y i < r} \ {y | ∀ i, y i < x₀} := by
      ext y
      simp [hiff]
    have hm : MeasurableSet {y : ι → ℝ | ∀ j, y j < x₀} := by
      have : {y : ι → ℝ | ∀ j, y j < x₀} = ⋂ j, (fun y : ι → ℝ => y j) ⁻¹' Set.Iio x₀ := by
        ext y; simp
      rw [this]
      exact MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Iio
    have hsub : {y : ι → ℝ | ∀ i, y i < x₀} ⊆ {y | ∀ i, y i < r} :=
      fun y hy i => (hy i).trans hr
    rw [hset, measureReal_sdiff hsub hm, prob_all_lt, prob_all_lt]
  · refine sub_pos.2 (pow_lt_pow_left₀ (D.F_strictMonoOn ⟨h0, ?_⟩ ⟨h0.trans hr.le, hω⟩ hr)
      (D.F_nonneg x₀) Fintype.card_ne_zero)
    exact (EReal.coe_le_coe_iff.2 hr.le).trans hω

end Krishna.PrivateValues
