/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPrivateValues.ReservePrices
import KrishnaFoundations.DistributionExamples

/-!
# Comparing expected revenues

Krishna, *Auction Theory*, §2.4 (pp. 17-19) and the corresponding results with a reserve price in
§2.5 (p. 22).

* `firstPrice_revenueAt_reserve`, `secondPrice_revenueAt_reserve`: the revenue at given bids.
* `equation_2_5`: the expected payments in the two auctions; `figure_2_3`: payments and profits.
* `lintegral_revenue_reserve`: with any reserve price `r ≥ 0` the expected revenue of both
  auctions, in `[0, ∞]`, is `N` times the ex ante expected payment of a bidder.
* `equation_2_6`, `equation_2_7`, `proposition_2_3` and `proposition_2_3_reserve`: the expected
  revenues in the equilibria of the two auctions are equal; without a reserve price they are the
  expectation of the second-highest value. A finite mean of the values is not needed:
  `proposition_2_3_lintegral` is the statement in `[0, ∞]`.
* `claim_2_n_first`, `claim_2_n_second`: each auction yields the higher revenue with positive
  probability, for every distribution and number of bidders.
-/

namespace Krishna.PrivateValues

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Revenue at given bids -/

omit [DecidableEq ι] in
/-- With a reserve price `r` the revenue of the first-price auction is the highest bid, if that is
at least `r`. -/
theorem firstPrice_revenueAt_reserve [Nonempty ι] (r : ℝ) (b : ι → ℝ) :
    (firstPrice ι r).revenueAt b = if r ≤ orderStat 1 b then orderStat 1 b else 0 := by
  simp only [Format.revenueAt, firstPrice_payment]
  split_ifs with h
  · obtain ⟨j, hj⟩ := exists_orderStat_eq le_rfl Fintype.card_pos b
    have h1 : ∀ i, winProb r b i * b i = winProb r b i * orderStat 1 b := fun i => by
      by_cases hi : i ∈ winners r b
      · rw [orderStat_one_eq_of_forall_le (mem_winners.1 hi).2]
      · rw [winProb_of_notMem hi, zero_mul, zero_mul]
    simp only [h1]
    rw [← Finset.sum_mul, sum_winProb ⟨j, hj ▸ h⟩, one_mul]
  · have h1 : ∀ i, b i < r := fun i => (le_orderStat_one b i).trans_lt (not_le.1 h)
    simp only [winProb_eq_zero_of_forall_lt h1, zero_mul, Finset.sum_const_zero]

/-- With a reserve price `r` the revenue of the second-price auction is the second-highest bid, or
`r` if that is larger, provided that the highest bid is at least `r`. -/
theorem secondPrice_revenueAt_reserve [Nontrivial ι] (r : ℝ) (b : ι → ℝ) :
    (secondPrice ι r).revenueAt b =
      if r ≤ orderStat 1 b then max r (orderStat 2 b) else 0 := by
  simp only [Format.revenueAt, secondPrice_payment]
  split_ifs with h
  · obtain ⟨j, hj⟩ := exists_orderStat_eq le_rfl Fintype.card_pos b
    have h1 : ∀ i, winProb r b i * max r (highestRival b i) =
        winProb r b i * max r (orderStat 2 b) := fun i => by
      by_cases hi : i ∈ winners r b
      · rw [highestRival_eq_orderStat_two (mem_winners.1 hi).2]
      · rw [winProb_of_notMem hi, zero_mul, zero_mul]
    simp only [h1]
    rw [← Finset.sum_mul, sum_winProb ⟨j, hj ▸ h⟩, one_mul]
  · have h1 : ∀ i, b i < r := fun i => (le_orderStat_one b i).trans_lt (not_le.1 h)
    simp only [winProb_eq_zero_of_forall_lt h1, zero_mul, Finset.sum_const_zero]

omit [DecidableEq ι] in
/-- The highest bid is the bid of the highest value. -/
theorem orderStat_one_comp [Nonempty ι] {β : ℝ → ℝ} {S : Set ℝ} (hβ : MonotoneOn β S) {y : ι → ℝ}
    (hy : ∀ j, y j ∈ S) : orderStat 1 (fun j => β (y j)) = β (orderStat 1 y) := by
  obtain ⟨j, hj⟩ := exists_orderStat_eq le_rfl Fintype.card_pos y
  rw [hj]
  exact orderStat_one_eq_of_forall_le fun k => hβ (hy k) (hy j) (hj ▸ le_orderStat_one y k)

omit [DecidableEq ι] in
/-- The payment functions of a standard auction with measurable payments give a measurable
revenue. -/
theorem Format.IsMeasurable.revenueAt {A : Format ι} (hA : A.IsMeasurable) :
    Measurable A.revenueAt :=
  Finset.measurable_sum _ fun i _ => hA.payment i

omit [DecidableEq ι] in
theorem aemeasurable_strategy {D : ValueDist} {β : ℝ → ℝ} (hβ : AEMeasurable β D.law) :
    AEMeasurable (fun (y : ι → ℝ) j => β (y j)) (Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  exact aemeasurable_pi_iff.2 fun j => hβ.comp_quasiMeasurePreserving
    (measurePreserving_eval (fun _ : ι => D.law) j).quasiMeasurePreserving

/-! ### Payments and profits in the two auctions -/

/-- **(2.5)** (Krishna, p. 18): in the equilibrium of the first-price auction the expected payment
is `m^I(x) = Prob[Win] × β^I(x) = G(x) E[Y₁ | Y₁ < x]`, the same as in the second-price auction. -/
theorem equation_2_5 [Nontrivial ι] (D : ValueDist) (i : ι) {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    (firstPrice ι 0).interimPayment (fun _ => D.law)
        (fun _ => firstPriceBid D (Fintype.card ι)) i (firstPriceBid D (Fintype.card ι) x) =
        D.F x ^ (Fintype.card ι - 1) * firstPriceBid D (Fintype.card ι) x ∧
      (firstPrice ι 0).interimPayment (fun _ => D.law)
          (fun _ => firstPriceBid D (Fintype.card ι)) i (firstPriceBid D (Fintype.card ι) x) =
        (secondPrice ι 0).interimPayment (fun _ => D.law) (fun _ y => y) i x := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  rw [equation_2_1_bid D i hx.1, firstPrice_interimPayment,
    winChance_symmetric (firstPriceBid_strictMonoOn D hN) i hx (firstPriceBid_nonneg D hN x)]
  exact ⟨rfl, rfl⟩

/-- **Figure 2.3** (Krishna, p. 18): in either auction the expected payment of a bidder with value
`x` is the area `x G(x) - ∫₀ˣ G = ∫₀ˣ y g(y) dy` to the left of the graph of `G`, and his expected
profit is the area `∫₀ˣ G` below the graph. Together they are `x G(x)`. -/
theorem figure_2_3 [Nontrivial ι] (D : ValueDist) (i : ι) {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    ((firstPrice ι 0).interimPayment (fun _ => D.law)
          (fun _ => firstPriceBid D (Fintype.card ι)) i (firstPriceBid D (Fintype.card ι) x) =
        x * D.F x ^ (Fintype.card ι - 1) - ∫ y in (0 : ℝ)..x, D.F y ^ (Fintype.card ι - 1) ∧
      (secondPrice ι 0).interimPayment (fun _ => D.law) (fun _ y => y) i x =
        x * D.F x ^ (Fintype.card ι - 1) - ∫ y in (0 : ℝ)..x, D.F y ^ (Fintype.card ι - 1)) ∧
    ((firstPrice ι 0).interimPayoff (fun _ => D.law)
          (fun _ => firstPriceBid D (Fintype.card ι)) i x (firstPriceBid D (Fintype.card ι) x) =
        ∫ y in (0 : ℝ)..x, D.F y ^ (Fintype.card ι - 1) ∧
      (secondPrice ι 0).interimPayoff (fun _ => D.law) (fun _ y => y) i x x =
        ∫ y in (0 : ℝ)..x, D.F y ^ (Fintype.card ι - 1)) := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have h2 := equation_2_1_bid D i hx.1
  rw [firstPriceBid_F_mul D hN hx.1] at h2
  refine ⟨⟨?_, h2⟩, proposition_2_2_profit D i hx, ?_⟩
  · rw [(equation_2_5 D i hx).2, h2]
  · rw [Format.interimPayoff_eq (β := fun _ y => y) (fun _ => aemeasurable_id)
      (Format.integrable_payment (β := fun _ y => y) (secondPrice_isMeasurable 0)
        (fun _ => aemeasurable_id) i x (C := |x|) fun a ha => ?_), h2]
    · have := equation_2_1_winChance D i hx
      change winChance 0 (fun _ => D.law) (fun _ y => y) i x * x - _ = _
      rw [this]; ring
    · rw [secondPrice_payment]
      by_cases h : i ∈ winners 0 a
      · have h1 := highestRival_le_of_mem_winners h
        have h3 := reserve_le_of_mem_winners h
        rw [ha] at h1 h3
        rw [abs_of_nonneg (mul_nonneg (winProb_nonneg _ _ _) (le_max_left _ _)), abs_of_nonneg h3]
        exact (mul_le_of_le_one_left (le_max_left _ _) (winProb_le_one _ _ _)).trans (max_le h3 h1)
      · rw [winProb_of_notMem h, zero_mul, abs_zero]; exact abs_nonneg x

/-! ### Expected revenue as an integral over the value of one bidder -/

/-- The integral of `max{r, z}` over `z < y` against the law of the highest of `N - 1` draws. -/
theorem lintegral_max_Iio (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r y : ℝ} (hr : 0 ≤ r)
    (hy : r ≤ y) :
    ∫⁻ z in Set.Iio y, ENNReal.ofReal (max z r) ∂(orderStatLaw D.law (N - 1) 1) =
      ENNReal.ofReal (thresholdPayment D N r y) := by
  have hm : 1 ≤ N - 1 := by omega
  rw [← highestDist_law D hm]
  have := (highestDist D (N - 1) hm).isProbabilityMeasure_law
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [setIntegral_law_Iio _ (fun z => max z r) (hr.trans hy)]
    exact congrArg _ (integral_max_highestPDF D hN hr hy)
  · refine Integrable.of_bound ((measurable_id.max measurable_const).aestronglyMeasurable) y ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hr.trans (le_max_right _ _))]
    exact max_le (le_of_lt hz) hy
  · exact Eventually.of_forall fun z => hr.trans (le_max_right _ _)

/-- The ex ante expected payment of a bidder in an auction in which those with values above `r`
take part, as an element of `[0, ∞]`. -/
noncomputable def exAntePaymentENN (D : ValueDist) (N : ℕ) (r : ℝ) : ENNReal :=
  ∫⁻ y in Set.Ici r, ENNReal.ofReal (thresholdPayment D N r y) ∂D.law

theorem measurable_thresholdPayment (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) (r : ℝ) :
    Measurable (thresholdPayment D N r) := by
  have := intervalIntegral.continuous_primitive (intervalIntegrable_id_mul_highestPDF D hN) r
  exact (continuous_const.add this).measurable

/-- **pp. 18, 22** (Krishna): in the equilibria of the first-price and of the second-price auction
with reserve price `r ≥ 0`, the expected revenue is `N` times the ex ante expected payment of a
bidder. Expectations are taken in `[0, ∞]`; no assumption on the mean of the values is needed. -/
theorem lintegral_revenue_reserve [Nontrivial ι] (D : ValueDist) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ y, ENNReal.ofReal ((firstPrice ι r).revenueAt
        fun j => reserveBid D (Fintype.card ι) r (y j)) ∂(Measure.pi fun _ : ι => D.law) =
        Fintype.card ι * exAntePaymentENN D (Fintype.card ι) r ∧
      ∫⁻ y, ENNReal.ofReal ((secondPrice ι r).revenueAt y) ∂(Measure.pi fun _ : ι => D.law) =
        Fintype.card ι * exAntePaymentENN D (Fintype.card ι) r := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hβ := reserveBid_strictMonoOn D hN hr
  have hT := measurable_thresholdPayment D hN r
  constructor
  · set g : ℝ → ENNReal := (Set.Ici r).indicator fun y =>
      ENNReal.ofReal (thresholdPayment D (Fintype.card ι) r y / D.F y ^ (Fintype.card ι - 1))
    have hg : Measurable g :=
      (hT.div (D.F_continuous.measurable.pow_const _)).ennreal_ofReal.indicator measurableSet_Ici
    have h1 : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), ENNReal.ofReal ((firstPrice ι r).revenueAt
        fun j => reserveBid D (Fintype.card ι) r (y j)) = g (orderStat 1 y) := by
      filter_upwards [ae_values_mem D] with y hy
      have hy' := fun j => openSupport_subset_closedSupport _ (hy j)
      obtain ⟨j, hj⟩ := exists_orderStat_eq le_rfl Fintype.card_pos y
      have hpos : 0 < orderStat 1 y := hj ▸ (hy j).1
      rw [firstPrice_revenueAt_reserve, orderStat_one_comp hβ.monotoneOn hy']
      by_cases h : r ≤ orderStat 1 y
      · have h2 := reserveBid_F_mul D hN hr h
        have h3 : 0 < D.F (orderStat 1 y) ^ (Fintype.card ι - 1) := pow_pos (D.F_pos hpos) _
        simp only [(reserveBid_mem D hN hr h).1, ↓reduceIte, g]
        rw [Set.indicator_of_mem (Set.mem_Ici.2 h), ← h2, mul_div_cancel_left₀ _ h3.ne']
      · have h2 : ¬ r ≤ reserveBid D (Fintype.card ι) r (orderStat 1 y) := by
          rwa [reserveBid_of_le D _ (not_le.1 h).le]
        simp only [h2, ↓reduceIte, g, ENNReal.ofReal_zero]
        rw [Set.indicator_of_notMem (by simpa using h)]
    rw [lintegral_congr_ae h1, lintegral_orderStat_one D.law rfl (by omega) hg, exAntePaymentENN,
      ← lintegral_const_mul _ hT.ennreal_ofReal, ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr_ae ?_
    filter_upwards [D.ae_mem_openSupport] with y hy
    by_cases h : y ∈ Set.Ici r
    · have h3 : 0 < D.F y ^ (Fintype.card ι - 1) := pow_pos (D.F_pos hy.1) _
      simp only [g, Set.indicator_of_mem h]
      rw [orderStat_law_Iic, ← ENNReal.ofReal_pow (D.F_nonneg y), mul_assoc,
        ← ENNReal.ofReal_mul h3.le, mul_div_cancel₀ _ h3.ne']
    · simp only [g, Set.indicator_of_notMem h, mul_zero]
  · set g : ℝ × ℝ → ENNReal := fun p => (Set.Ici r).indicator (fun _ => (1 : ENNReal)) p.1 *
      ENNReal.ofReal (max p.2 r)
    have hg : Measurable g :=
      ((measurable_const.indicator measurableSet_Ici).comp measurable_fst).mul
        (measurable_snd.max measurable_const).ennreal_ofReal
    have h1 : ∀ y : ι → ℝ, ENNReal.ofReal ((secondPrice ι r).revenueAt y) =
        g (orderStat 1 y, orderStat 2 y) := by
      intro y
      rw [secondPrice_revenueAt_reserve]
      by_cases h : r ≤ orderStat 1 y
      · simp only [h, ↓reduceIte, g, Set.indicator_of_mem (Set.mem_Ici.2 h), one_mul, max_comm]
      · simp only [h, ↓reduceIte, g, ENNReal.ofReal_zero]
        rw [Set.indicator_of_notMem (by simpa using h), zero_mul]
    simp only [h1]
    rw [lintegral_orderStat_one_two D.law rfl hN hg, exAntePaymentENN,
      ← lintegral_indicator measurableSet_Ici]
    congr 1
    refine lintegral_congr fun y => ?_
    by_cases h : y ∈ Set.Ici r
    · simp only [g, Set.indicator_of_mem h, one_mul]
      exact lintegral_max_Iio D hN hr h
    · simp only [g, Set.indicator_of_notMem h, zero_mul, lintegral_zero]

/-! ### The ex ante expected payment -/

/-- The integrand `y (1 - F(y)) g(y)` in (2.6) is integrable. This is equivalent to a finite
expected second-highest value (`hasFiniteRevenue_iff`), and holds if the values have a finite
mean. -/
def HasFiniteRevenue (D : ValueDist) (N : ℕ) : Prop :=
  Integrable fun y => y * (1 - D.F y) * highestPDF D (N - 1) y

theorem hasFiniteRevenue_of_mean {D : ValueDist} (hD : Integrable (fun x => x) D.law) {N : ℕ}
    (hN : 2 ≤ N) : HasFiniteRevenue D N := by
  have h1 := highestDist_integrable D hD (show 1 ≤ N - 1 by omega)
  rw [integrable_law_iff] at h1
  refine h1.mono' (((measurable_id.mul (measurable_const.sub D.F_continuous.measurable)).mul
    (measurable_highestPDF D _)).aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  change ‖y * (1 - D.F y) * highestPDF D (N - 1) y‖ ≤ y * highestPDF D (N - 1) y
  have h2 := highestPDF_nonneg D (N - 1) y
  rcases le_or_gt y 0 with h | h
  · have : y * (1 - D.F y) * highestPDF D (N - 1) y = 0 ∧ y * highestPDF D (N - 1) y = 0 := by
      rcases h.lt_or_eq with h | h
      · rw [highestPDF, D.f_zero y (Or.inl h)]; simp
      · simp [h]
    rw [this.1, this.2, norm_zero]
  · have h3 := D.F_le_one y
    have h4 := D.F_nonneg y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg h.le (by linarith)) h2)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h.le (by linarith)) h2

/-- The expected second-highest of the `N` values is finite iff `y (1 - F(y)) g(y)` is
integrable. -/
theorem hasFiniteRevenue_iff (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) :
    HasFiniteRevenue D N ↔ Integrable (fun y => y) (orderStatLaw D.law N 2) := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [equation_C_3 D hN, integrable_withDensity_iff (measurable_secondPDF D N).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), HasFiniteRevenue,
    ← integrable_const_mul_iff (IsUnit.mk0 _ hN0)]
  refine integrable_congr (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [ENNReal.toReal_ofReal (secondPDF_nonneg D (show 1 ≤ N by omega) y), equation_C_5 D hN]
  ring

theorem revenueIntegrand_nonneg (D : ValueDist) (N : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ y * (1 - D.F y) * highestPDF D (N - 1) y :=
  mul_nonneg (mul_nonneg hy (sub_nonneg.2 (D.F_le_one y))) (highestPDF_nonneg D _ y)

/-- **p. 18** (Krishna), "interchanging the order of integration", with a reserve price: the ex ante
expected payment is `r (1 - F(r)) G(r) + ∫_r^ω y (1 - F(y)) g(y) dy`, in `[0, ∞]`. -/
theorem exAntePaymentENN_eq (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    exAntePaymentENN D N r = ENNReal.ofReal (r * (1 - D.F r) * D.F r ^ (N - 1)) +
      ∫⁻ y in Set.Ioi r, ENNReal.ofReal (y * (1 - D.F y) * highestPDF D (N - 1) y) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  set h : ℝ → ENNReal := fun y => ENNReal.ofReal (y * highestPDF D (N - 1) y) with hh
  have hhm : Measurable h := (measurable_id.mul (measurable_highestPDF D _)).ennreal_ofReal
  have hG : 0 ≤ r * D.F r ^ (N - 1) := mul_nonneg hr (pow_nonneg (D.F_nonneg r) _)
  -- the payment as an integral over the region `r < y < x`
  have h1 : ∀ x ∈ Set.Ioi r, ENNReal.ofReal (thresholdPayment D N r x) =
      ENNReal.ofReal (r * D.F r ^ (N - 1)) +
        ∫⁻ y in Set.Ioi r, (Set.Ici y).indicator (fun _ => h y) x := by
    intro x hx
    have hx' : r ≤ x := le_of_lt hx
    have hnn : 0 ≤ ∫ y in r..x, y * highestPDF D (N - 1) y :=
      intervalIntegral.integral_nonneg hx' fun y hy =>
        mul_nonneg (hr.trans hy.1) (highestPDF_nonneg D _ y)
    rw [thresholdPayment, ENNReal.ofReal_add hG hnn]
    congr 1
    rw [intervalIntegral.integral_of_le hx', ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_id_mul_highestPDF D hN r x).1)
      ((ae_restrict_mem measurableSet_Ioc).mono fun y hy =>
        mul_nonneg (hr.trans hy.1.le) (highestPDF_nonneg D _ y))]
    have h2 : ∀ y, (Set.Ici y).indicator (fun _ => h y) x = (Set.Iic x).indicator h y := by
      intro y
      by_cases hxy : y ≤ x
      · rw [Set.indicator_of_mem (Set.mem_Ici.2 hxy), Set.indicator_of_mem (Set.mem_Iic.2 hxy)]
      · rw [Set.indicator_of_notMem (by simpa using hxy),
          Set.indicator_of_notMem (by simpa using hxy)]
    simp only [h2]
    rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Set.inter_comm, Set.Ioi_inter_Iic]
  have hsm : Measurable (Function.uncurry fun x y : ℝ =>
      (Set.Ici y).indicator (fun _ => h y) x) := by
    have : (Function.uncurry fun x y : ℝ => (Set.Ici y).indicator (fun _ => h y) x) =
        {p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p => h p.2 := by
      funext p
      by_cases hp : p.2 ≤ p.1
      · rw [Set.indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.2 ≤ p.1} from hp)]
        exact Set.indicator_of_mem (f := fun _ => h p.2) (show p.1 ∈ Set.Ici p.2 from hp)
      · rw [Set.indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.2 ≤ p.1} from hp)]
        exact Set.indicator_of_notMem (f := fun _ => h p.2) (show p.1 ∉ Set.Ici p.2 from hp)
    rw [this]
    exact (hhm.comp measurable_snd).indicator (measurableSet_le measurable_snd measurable_fst)
  rw [exAntePaymentENN, ← setLIntegral_congr (Ioi_ae_eq_Ici (μ := D.law) (a := r)),
    setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_add_left measurable_const,
    setLIntegral_const, law_Ioi, ← ENNReal.ofReal_mul hG,
    lintegral_lintegral_swap hsm.aemeasurable]
  congr 1
  · congr 1; ring
  · refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : 0 ≤ y := hr.trans (le_of_lt hy)
    change ∫⁻ x in Set.Ioi r, (Set.Ici y).indicator (fun _ => h y) x ∂D.law = _
    have hsub : Set.Ici y ∩ Set.Ioi r = Set.Ici y :=
      Set.inter_eq_left.2 fun t ht => (lt_of_lt_of_le hy ht : r < t)
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, hsub,
      setLIntegral_const, ← setLIntegral_one, ← setLIntegral_congr (Ioi_ae_eq_Ici (μ := D.law)),
      setLIntegral_one, law_Ioi, hh, ← ENNReal.ofReal_mul
        (mul_nonneg hy0 (highestPDF_nonneg D _ y))]
    congr 1; ring

/-- `r (1 - F(r)) G(r) + ∫_r^ω y (1 - F(y)) g(y) dy`, the ex ante expected payment of a bidder
(Krishna, p. 22). For `r = 0` it is (2.6). -/
noncomputable def exAntePayment (D : ValueDist) (N : ℕ) (r : ℝ) : ℝ :=
  r * (1 - D.F r) * D.F r ^ (N - 1) +
    ∫ y in Set.Ioi r, y * (1 - D.F y) * highestPDF D (N - 1) y

theorem exAntePayment_nonneg (D : ValueDist) (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ exAntePayment D N r := by
  refine add_nonneg (mul_nonneg (mul_nonneg hr (sub_nonneg.2 (D.F_le_one r)))
    (pow_nonneg (D.F_nonneg r) _)) (setIntegral_nonneg measurableSet_Ioi fun y hy => ?_)
  exact revenueIntegrand_nonneg D N (hr.trans (le_of_lt hy))

theorem exAntePaymentENN_eq_ofReal {D : ValueDist} {N : ℕ} (hN : 2 ≤ N)
    (hD : HasFiniteRevenue D N) {r : ℝ} (hr : 0 ≤ r) :
    exAntePaymentENN D N r = ENNReal.ofReal (exAntePayment D N r) := by
  have h1 : 0 ≤ r * (1 - D.F r) * D.F r ^ (N - 1) :=
    mul_nonneg (mul_nonneg hr (sub_nonneg.2 (D.F_le_one r))) (pow_nonneg (D.F_nonneg r) _)
  have h2 : ∀ᵐ y ∂(volume.restrict (Set.Ioi r)), 0 ≤ y * (1 - D.F y) * highestPDF D (N - 1) y :=
    (ae_restrict_mem measurableSet_Ioi).mono fun y hy =>
      revenueIntegrand_nonneg D N (hr.trans (le_of_lt hy))
  rw [exAntePaymentENN_eq D hN hr, exAntePayment,
    ENNReal.ofReal_add h1 (integral_nonneg_of_ae h2),
    ofReal_integral_eq_lintegral_ofReal hD.integrableOn h2]

/-- **p. 22** (Krishna): `E[m^A(X, r)] = ∫_r^ω m^A(x, r) f(x) dx =
r (1 - F(r)) G(r) + ∫_r^ω y (1 - F(y)) g(y) dy`, where `m^A(x, r)` is the expected payment (2.9),
(2.10). -/
theorem integral_thresholdPayment {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N)
    {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in Set.Ici r, thresholdPayment D N r x ∂D.law = exAntePayment D N r := by
  have h2 : ∀ᵐ y ∂(D.law.restrict (Set.Ici r)), 0 ≤ thresholdPayment D N r y :=
    (ae_restrict_mem measurableSet_Ici).mono fun y hy =>
      (mul_nonneg hr (pow_nonneg (D.F_nonneg y) _)).trans (threshold_le_payment D hN hr hy)
  rw [integral_eq_lintegral_of_nonneg_ae h2
    (measurable_thresholdPayment D hN r).aestronglyMeasurable]
  change (exAntePaymentENN D N r).toReal = _
  rw [exAntePaymentENN_eq_ofReal hN hD hr, ENNReal.toReal_ofReal (exAntePayment_nonneg D N hr)]

/-! ### Proposition 2.3 -/

omit [DecidableEq ι] in
/-- The expected revenue of an auction with nonnegative revenue, as a real number. -/
theorem expRevenue_eq_toReal {A : Format ι} (hA : A.IsMeasurable) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : AEMeasurable β D.law) (h0 : ∀ y : ι → ℝ, 0 ≤ A.revenueAt fun j => β (y j)) :
    A.expRevenue (fun _ => D.law) (fun _ => β) =
      (∫⁻ y, ENNReal.ofReal (A.revenueAt fun j => β (y j))
        ∂(Measure.pi fun _ : ι => D.law)).toReal :=
  integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0)
    (hA.revenueAt.comp_aemeasurable (aemeasurable_strategy hβ)).aestronglyMeasurable

/-- **p. 22** (Krishna): "Proposition 2.3 generalizes so as to accommodate reserve prices". In the
equilibria of the two auctions with reserve price `r ≥ 0` the expected revenues are equal. They are
`N E[m^A(X, r)]`, if the latter is finite. -/
theorem proposition_2_3_reserve [Nontrivial ι] (D : ValueDist) {r : ℝ} (hr : 0 ≤ r) :
    (firstPrice ι r).expRevenue (fun _ => D.law) (fun _ => reserveBid D (Fintype.card ι) r) =
        (secondPrice ι r).expRevenue (fun _ => D.law) (fun _ y => y) ∧
      (HasFiniteRevenue D (Fintype.card ι) →
        (secondPrice ι r).expRevenue (fun _ => D.law) (fun _ y => y) =
          Fintype.card ι * exAntePayment D (Fintype.card ι) r) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  obtain ⟨h1, h2⟩ := lintegral_revenue_reserve (ι := ι) D hr
  have e1 := expRevenue_eq_toReal (firstPrice_isMeasurable (ι := ι) r)
    (aemeasurable_of_monotoneOn (reserveBid_strictMonoOn D hN hr).monotoneOn) fun y => by
      rw [firstPrice_revenueAt_reserve]
      split_ifs with h
      · exact hr.trans h
      · exact le_rfl
  have e2 := expRevenue_eq_toReal (D := D) (β := fun y => y) (secondPrice_isMeasurable (ι := ι) r)
    aemeasurable_id fun y => by
      rw [secondPrice_revenueAt_reserve]
      split_ifs
      · exact hr.trans (le_max_left _ _)
      · exact le_rfl
  rw [e1, e2, h1, h2]
  refine ⟨rfl, fun hD => ?_⟩
  rw [exAntePaymentENN_eq_ofReal hN hD hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (exAntePayment_nonneg D _ hr), ENNReal.toReal_natCast]

omit [DecidableEq ι] in
/-- The expected revenue without a reserve price in terms of the strategy (2.4). -/
theorem firstPrice_expRevenue_zero [Nontrivial ι] (D : ValueDist) :
    (firstPrice ι 0).expRevenue (fun _ => D.law) (fun _ => reserveBid D (Fintype.card ι) 0) =
      (firstPrice ι 0).expRevenue (fun _ => D.law) fun _ => firstPriceBid D (Fintype.card ι) := by
  refine integral_congr_ae ?_
  filter_upwards [ae_values_mem (ι := ι) D] with y hy
  simp only [fun j => reserveBid_zero D (N := Fintype.card ι) Fintype.one_lt_card (hy j).1.le]

/-- **(2.6)** (Krishna, p. 18): for `A = I, II` the ex ante expected payment of a bidder is
`E[m^A(X)] = ∫₀^ω y (1 - F(y)) g(y) dy`. The expected second-highest value is assumed to be finite,
for which a finite mean of the values is enough (`hasFiniteRevenue_of_mean`). -/
theorem equation_2_6 [Nontrivial ι] {D : ValueDist} (hD : HasFiniteRevenue D (Fintype.card ι))
    (i : ι) :
    ∫ x, (firstPrice ι 0).interimPayment (fun _ => D.law)
        (fun _ => firstPriceBid D (Fintype.card ι)) i (firstPriceBid D (Fintype.card ι) x) ∂D.law =
        ∫ y in Set.Ioi (0 : ℝ), y * (1 - D.F y) * highestPDF D (Fintype.card ι - 1) y ∧
      ∫ x, (secondPrice ι 0).interimPayment (fun _ => D.law) (fun _ y => y) i x ∂D.law =
        ∫ y in Set.Ioi (0 : ℝ), y * (1 - D.F y) * highestPDF D (Fintype.card ι - 1) y := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have h1 := integral_thresholdPayment hN hD le_rfl
  have h2 : ∫ x, (secondPrice ι 0).interimPayment (fun _ => D.law) (fun _ y => y) i x ∂D.law =
      ∫ x in Set.Ici 0, thresholdPayment D (Fintype.card ι) 0 x ∂D.law := by
    have hres : D.law.restrict (Set.Ici 0) = D.law :=
      Measure.restrict_eq_self_of_ae_mem (D.ae_mem_openSupport.mono fun x hx => hx.1.le)
    rw [hres]
    refine integral_congr_ae (D.ae_mem_openSupport.mono fun x hx => ?_)
    exact (equation_2_9 D i le_rfl (openSupport_subset_closedSupport _ hx)).1 hx.1.le
  have h3 : exAntePayment D (Fintype.card ι) 0 =
      ∫ y in Set.Ioi (0 : ℝ), y * (1 - D.F y) * highestPDF D (Fintype.card ι - 1) y := by
    simp [exAntePayment]
  refine ⟨?_, h2.trans (h1.trans h3)⟩
  rw [← h3, ← h1, ← h2]
  exact integral_congr_ae (D.ae_mem_openSupport.mono fun x hx =>
    (equation_2_5 D i (openSupport_subset_closedSupport _ hx)).2)

/-- **p. 22** (Krishna): the ex ante expected payment with a reserve price `r ≥ 0`, for `A = I, II`:
`E[m^A(X, r)] = r (1 - F(r)) G(r) + ∫_r^ω y (1 - F(y)) g(y) dy`. -/
theorem equation_2_6_reserve [Nontrivial ι] {D : ValueDist}
    (hD : HasFiniteRevenue D (Fintype.card ι)) (i : ι) {r : ℝ} (hr : 0 ≤ r) :
    ∫ x, (firstPrice ι r).interimPayment (fun _ => D.law)
        (fun _ => reserveBid D (Fintype.card ι) r) i (reserveBid D (Fintype.card ι) r x) ∂D.law =
        exAntePayment D (Fintype.card ι) r ∧
      ∫ x, (secondPrice ι r).interimPayment (fun _ => D.law) (fun _ y => y) i x ∂D.law =
        exAntePayment D (Fintype.card ι) r := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have h0 : ∀ {m : ℝ → ℝ}, (∀ x ∈ closedSupport D.ω,
      (r ≤ x → m x = thresholdPayment D (Fintype.card ι) r x) ∧ (x < r → m x = 0)) →
      ∫ x, m x ∂D.law = exAntePayment D (Fintype.card ι) r := by
    intro m hm
    rw [← integral_thresholdPayment hN hD hr, ← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (D.ae_mem_openSupport.mono fun x hx => ?_)
    have h := hm x (openSupport_subset_closedSupport _ hx)
    by_cases hx : x ∈ Set.Ici r
    · simp only [Set.indicator_of_mem hx]; exact h.1 hx
    · simp only [Set.indicator_of_notMem hx]; exact h.2 (not_le.1 hx)
  exact ⟨h0 fun x hx => ⟨fun h => ((equation_2_10 D i hr hx).1 h).2, (equation_2_10 D i hr hx).2⟩,
    h0 fun x hx => equation_2_9 D i hr hx⟩

/-- **(2.7)** (Krishna, p. 19), in `[0, ∞]`: in both equilibria the expected revenue is the
expectation of the second-highest of the `N` values, whether or not it is finite. -/
theorem proposition_2_3_lintegral [Nontrivial ι] (D : ValueDist) :
    ∫⁻ y, ENNReal.ofReal ((firstPrice ι 0).revenueAt
        fun j => firstPriceBid D (Fintype.card ι) (y j)) ∂(Measure.pi fun _ : ι => D.law) =
        ∫⁻ y, ENNReal.ofReal y ∂(orderStatLaw D.law (Fintype.card ι) 2) ∧
      ∫⁻ y, ENNReal.ofReal ((secondPrice ι 0).revenueAt y) ∂(Measure.pi fun _ : ι => D.law) =
        ∫⁻ y, ENNReal.ofReal y ∂(orderStatLaw D.law (Fintype.card ι) 2) := by
  have := D.isProbabilityMeasure_law
  obtain ⟨h1, h2⟩ := lintegral_revenue_reserve (ι := ι) D le_rfl
  have h3 : ∫⁻ y, ENNReal.ofReal ((secondPrice ι 0).revenueAt y)
      ∂(Measure.pi fun _ : ι => D.law) =
        ∫⁻ y, ENNReal.ofReal y ∂(orderStatLaw D.law (Fintype.card ι) 2) := by
    rw [← map_orderStat_pi (ι := ι) D.law rfl 2,
      lintegral_map ENNReal.measurable_ofReal (measurable_orderStat 2)]
    refine lintegral_congr_ae ((ae_values_mem D).mono fun y hy => ?_)
    simp only [secondPrice_revenueAt y fun j => (hy j).1.le]
  refine ⟨?_, h3⟩
  rw [← h3, h2, ← h1]
  refine lintegral_congr_ae ((ae_values_mem D).mono fun y hy => ?_)
  simp only [fun j => reserveBid_zero D (N := Fintype.card ι) Fintype.one_lt_card (hy j).1.le]

/-- **(2.7)** (Krishna, p. 19): for `A = I, II` the expected revenue is
`N ∫₀^ω y (1 - F(y)) g(y) dy = ∫₀^ω y f₂(y) dy = E[Y₂]`, where `Y₂` is the second-highest of the `N`
values and `f₂` its density. -/
theorem equation_2_7 [Nontrivial ι] {D : ValueDist} (hD : HasFiniteRevenue D (Fintype.card ι)) :
    (firstPrice ι 0).expRevenue (fun _ => D.law) (fun _ => firstPriceBid D (Fintype.card ι)) =
        ∫ y, y ∂(orderStatLaw D.law (Fintype.card ι) 2) ∧
      (secondPrice ι 0).expRevenue (fun _ => D.law) (fun _ y => y) =
        ∫ y, y ∂(orderStatLaw D.law (Fintype.card ι) 2) ∧
      ∫ y, y ∂(orderStatLaw D.law (Fintype.card ι) 2) = Fintype.card ι *
        ∫ y in Set.Ioi (0 : ℝ), y * (1 - D.F y) * highestPDF D (Fintype.card ι - 1) y ∧
      ∫ y, y ∂(orderStatLaw D.law (Fintype.card ι) 2) =
        ∫ y in Set.Ioi (0 : ℝ), y * secondPDF D (Fintype.card ι) y := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  obtain ⟨h1, h2⟩ := proposition_2_3_reserve (ι := ι) D le_rfl
  have h3 : (secondPrice ι 0).expRevenue (fun _ => D.law) (fun _ y => y) =
      ∫ y, y ∂(orderStatLaw D.law (Fintype.card ι) 2) := by
    rw [← map_orderStat_pi (ι := ι) D.law rfl 2, integral_map (f := fun y => y)
      (measurable_orderStat 2).aemeasurable measurable_id.aestronglyMeasurable]
    exact integral_congr_ae ((ae_values_mem D).mono fun y hy =>
      secondPrice_revenueAt y fun j => (hy j).1.le)
  have h4 := h2 hD
  rw [h3, exAntePayment, zero_mul, zero_mul, zero_add] at h4
  refine ⟨?_, h3, h4, h4.trans ?_⟩
  · rw [← firstPrice_expRevenue_zero, h1, h3]
  · rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [equation_C_5 D hN]
    ring

/-- **Proposition 2.3** (Krishna, p. 19). If the values are independent draws from the same
distribution, the expected revenue in the symmetric equilibrium of the first-price auction is the
same as in that of the second-price auction. It is the expectation of the second-highest value.

No assumption on the mean is made. If the expected second-highest value is infinite, so is the
expected revenue of both auctions (`proposition_2_3_lintegral`); the real-valued integrals below are
then all `0` by convention. -/
theorem proposition_2_3 [Nontrivial ι] (D : ValueDist) :
    (firstPrice ι 0).expRevenue (fun _ => D.law) (fun _ => firstPriceBid D (Fintype.card ι)) =
        (secondPrice ι 0).expRevenue (fun _ => D.law) (fun _ y => y) ∧
      (secondPrice ι 0).expRevenue (fun _ => D.law) (fun _ y => y) =
        ∫ y, y ∂(orderStatLaw D.law (Fintype.card ι) 2) := by
  have := D.isProbabilityMeasure_law
  refine ⟨?_, ?_⟩
  · rw [← firstPrice_expRevenue_zero, (proposition_2_3_reserve (ι := ι) D le_rfl).1]
  · rw [← map_orderStat_pi (ι := ι) D.law rfl 2, integral_map (f := fun y => y)
      (measurable_orderStat 2).aemeasurable measurable_id.aestronglyMeasurable]
    exact integral_congr_ae ((ae_values_mem D).mono fun y hy =>
      secondPrice_revenueAt y fun j => (hy j).1.le)

/-! ### Comparing revenues at given values -/

/-- The revenues at the values `y`, if all of them are positive and below `ω`: `R^I = β(Y₁)` and
`R^II = Y₂`, where `Y₁` and `Y₂` are the highest and the second-highest value. -/
theorem revenue_at_values [Nontrivial ι] (D : ValueDist) {y : ι → ℝ}
    (hy : ∀ j, y j ∈ openSupport D.ω) :
    (firstPrice ι 0).revenueAt (fun j => firstPriceBid D (Fintype.card ι) (y j)) =
        firstPriceBid D (Fintype.card ι) (orderStat 1 y) ∧
      (secondPrice ι 0).revenueAt y = orderStat 2 y := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  rw [firstPrice_revenueAt _ fun j => firstPriceBid_nonneg D hN _,
    secondPrice_revenueAt _ fun j => (hy j).1.le,
    orderStat_one_comp (firstPriceBid_strictMonoOn D hN).monotoneOn
      fun j => openSupport_subset_closedSupport _ (hy j)]
  exact ⟨rfl, rfl⟩

/-- An interval in the support has positive probability. -/
theorem law_Ioo_pos (D : ValueDist) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : (b : EReal) ≤ D.ω) :
    0 < D.law (Set.Ioo a b) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have h1 : D.law.real (Set.Ioc a b) = D.F b - D.F a := D.law_real_Ioc hab.le
  have h2 := D.F_strictMonoOn ⟨ha, (EReal.coe_le_coe_iff.2 hab.le).trans hb⟩
    ⟨ha.trans hab.le, hb⟩ hab
  rw [measure_congr Ioo_ae_eq_Ioc]
  exact (ENNReal.toReal_pos_iff.1 (by rw [← measureReal_def, h1]; linarith)).1

omit [DecidableEq ι] in
/-- The probability that the values lie in given intervals is positive. -/
theorem pi_Ioo_pos (D : ValueDist) {a b : ι → ℝ} (ha : ∀ j, 0 ≤ a j) (hab : ∀ j, a j < b j)
    (hb : ∀ j, (b j : EReal) ≤ D.ω) :
    0 < (Measure.pi fun _ : ι => D.law) {y | ∀ j, y j ∈ Set.Ioo (a j) (b j)} := by
  have := D.isProbabilityMeasure_law
  have h : {y : ι → ℝ | ∀ j, y j ∈ Set.Ioo (a j) (b j)} =
      Set.univ.pi fun j => Set.Ioo (a j) (b j) := by ext y; simp
  rw [h, Measure.pi_pi]
  exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ =>
    (law_Ioo_pos D (ha j) (hab j) (hb j)).ne')

/-- **p. 19** (Krishna): with positive probability the revenue `R^I` of the first-price auction
exceeds the revenue `R^II` of the second-price auction. -/
theorem claim_2_n_first [Nontrivial ι] (D : ValueDist) :
    0 < (Measure.pi fun _ : ι => D.law) {y | (secondPrice ι 0).revenueAt y <
      (firstPrice ι 0).revenueAt fun j => firstPriceBid D (Fintype.card ι) (y j)} := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  obtain ⟨w, hw⟩ := openSupport_nonempty D.ω_pos
  obtain ⟨w', hw1, hw2⟩ := exists_real_between hw.2
  have hβw := firstPriceBid_mem_Ioo D hN hw.1
  refine (pi_Ioo_pos (ι := ι) D (a := fun j => if j = i then w else 0)
    (b := fun j => if j = i then w' else firstPriceBid D (Fintype.card ι) w) (fun j => ?_)
    (fun j => ?_) fun j => ?_).trans_le (measure_mono fun y hy => ?_)
  · by_cases h : j = i <;> simp [h, hw.1.le]
  · by_cases h : j = i <;> simp [h, hw1, hβw.1]
  · by_cases h : j = i
    · simp [h, hw2.le]
    · simp only [h, ↓reduceIte]
      exact (EReal.coe_le_coe_iff.2 hβw.2.le).trans hw.2.le
  · have hyi : y i ∈ Set.Ioo w w' := by simpa using hy i
    have hyj : ∀ j, j ≠ i → y j ∈ Set.Ioo 0 (firstPriceBid D (Fintype.card ι) w) := fun j hj => by
      simpa [hj] using hy j
    have hyS : ∀ j, y j ∈ openSupport D.ω := fun j => by
      by_cases hj : j = i
      · rw [hj]; exact ⟨hw.1.trans hyi.1, (EReal.coe_lt_coe_iff.2 hyi.2).trans hw2⟩
      · exact ⟨(hyj j hj).1,
          (EReal.coe_lt_coe_iff.2 ((hyj j hj).2.trans hβw.2)).trans hw.2⟩
    obtain ⟨h1, h2⟩ := revenue_at_values D hyS
    have hmax : ∀ j, y j ≤ y i := fun j => by
      by_cases hj : j = i
      · rw [hj]
      · exact ((hyj j hj).2.trans (hβw.2.trans hyi.1)).le
    change (secondPrice ι 0).revenueAt y < _
    rw [h1, h2, orderStat_one_eq_of_forall_le hmax, ← highestRival_eq_orderStat_two hmax]
    refine ((highestRival_lt_iff y i _).2 fun j hj => (hyj j hj).2).trans ?_
    exact firstPriceBid_strictMonoOn D hN (openSupport_subset_closedSupport _ hw)
      (openSupport_subset_closedSupport _ (hyS i)) hyi.1

/-- **p. 19** (Krishna): with positive probability the revenue `R^II` of the second-price auction
exceeds the revenue `R^I` of the first-price auction. -/
theorem claim_2_n_second [Nontrivial ι] (D : ValueDist) :
    0 < (Measure.pi fun _ : ι => D.law) {y |
      ((firstPrice ι 0).revenueAt fun j => firstPriceBid D (Fintype.card ι) (y j)) <
        (secondPrice ι 0).revenueAt y} := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  obtain ⟨w, hw⟩ := openSupport_nonempty D.ω_pos
  have hβw := firstPriceBid_mem_Ioo D hN hw.1
  refine (pi_Ioo_pos (ι := ι) D (a := fun _ => firstPriceBid D (Fintype.card ι) w)
    (b := fun _ => w) (fun _ => hβw.1.le) (fun _ => hβw.2) fun _ => hw.2.le).trans_le
    (measure_mono fun y hy => ?_)
  have hyS : ∀ j, y j ∈ openSupport D.ω := fun j =>
    ⟨hβw.1.trans (hy j).1, (EReal.coe_lt_coe_iff.2 (hy j).2).trans hw.2⟩
  obtain ⟨h1, h2⟩ := revenue_at_values D hyS
  change _ < (secondPrice ι 0).revenueAt y
  rw [h1, h2]
  obtain ⟨j, hj⟩ := exists_orderStat_eq le_rfl Fintype.card_pos y
  obtain ⟨k, hk⟩ := exists_orderStat_eq (by norm_num) hN y
  rw [hj, hk]
  exact (firstPriceBid_monotone D hN (hy j).2.le).trans_lt (hy k).1

/-- **p. 19** (Krishna): with uniformly distributed values and two bidders with values
`x₁ > x₂`, the first-price auction yields the higher revenue if `x₁/2 > x₂`, and the second-price
auction does if `x₁/2 < x₂ < x₁`. -/
theorem claim_2_m (h2 : Fintype.card ι = 2) {i j : ι} (hij : i ≠ j) {x : ι → ℝ}
    (hx : ∀ k, x k ∈ Set.Ioo (0 : ℝ) 1) (hlt : x j < x i) :
    (x j < x i / 2 → (secondPrice ι 0).revenueAt x < (firstPrice ι 0).revenueAt
        fun k => firstPriceBid (uniformDist 1 one_pos) (Fintype.card ι) (x k)) ∧
      (x i / 2 < x j → ((firstPrice ι 0).revenueAt
        fun k => firstPriceBid (uniformDist 1 one_pos) (Fintype.card ι) (x k)) <
          (secondPrice ι 0).revenueAt x) := by
  have : Nontrivial ι := ⟨i, j, hij⟩
  have hall : ∀ k, k = i ∨ k = j := by
    intro k
    by_contra h
    push Not at h
    have h3 : ({k, i, j} : Finset ι).card = 3 := Finset.card_eq_three.2
      ⟨k, i, j, h.1, h.2, hij, rfl⟩
    have := Finset.card_le_univ ({k, i, j} : Finset ι)
    omega
  have hS : ∀ k, x k ∈ openSupport (uniformDist 1 one_pos).ω := fun k => by
    change x k ∈ openSupport ((1 : ℝ) : EReal)
    rw [openSupport_coe]; exact hx k
  obtain ⟨h3, h4⟩ := revenue_at_values (uniformDist 1 one_pos) hS
  have hmax : ∀ k, x k ≤ x i := fun k => by
    rcases hall k with h | h <;> rw [h]
    exact hlt.le
  have h5 : orderStat 2 x = x j := by
    rw [← highestRival_eq_orderStat_two hmax]
    refine le_antisymm ((highestRival_le_iff x i _).2 fun k hk => ?_) (le_highestRival x hij.symm)
    rw [(hall k).resolve_left hk]
  have h6 : firstPriceBid (uniformDist 1 one_pos) (Fintype.card ι) (x i) = x i / 2 := by
    have hN : 2 ≤ 2 := le_rfl
    rw [h2, firstPriceBid_eq_condMean _ (N := 2) le_rfl]
    have hF : (highestDist (uniformDist 1 one_pos) (2 - 1) le_rfl).condMeanBelow (x i) =
        (uniformDist 1 one_pos).condMeanBelow (x i) := by
      rw [condMeanBelow_eq _ (hx i).1, condMeanBelow_eq _ (hx i).1]
      simp only [highestDist_F, show 2 - 1 = 1 from rfl, pow_one]
    rw [hF, uniformDist_condMeanBelow one_pos ⟨(hx i).1, (hx i).2.le⟩]
  rw [h3, h4, h5, orderStat_one_eq_of_forall_le hmax, h6]
  exact ⟨fun h => h, fun h => h⟩

end Krishna.PrivateValues
