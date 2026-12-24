/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPrivateValues.FirstPriceExamples
import KrishnaPrivateValues.SecondPrice
import KrishnaRevenueEquivalence.StandardAuctions

/-!
# The revenue equivalence principle

Krishna, *Auction Theory*, §3.1 (pp. 27-29).

* `equation_3_2`: in an increasing equilibrium of any standard auction in which a bidder with value
  `0` expects to pay nothing, `m(x) = ∫₀ˣ y g(y) dy = G(x) E[Y₁ | Y₁ < x]` for `x ∈ [0, ω)`. The
  proof does not differentiate `m`; `equation_3_1` is the derivative as a consequence.
* `proposition_3_1`: all these equilibria give the same expected revenue, `N E[m(X)]`.
* `proposition_3_1_finite_mean`: if nobody pays more than his bid and nobody is paid, and values
  have a finite mean, the existence of the expectations and `m(0) = 0` need not be assumed.
* `firstPrice_isIncreasingEq`, `secondPrice_isIncreasingEq`: the hypotheses can be met.
* `example_3_1`: uniform values.
* `proposition_3_1_reserve_false`, `proposition_3_1_weakly_false`: the conclusion fails if the
  object may remain unsold, or if the strategy is only nondecreasing.
-/

namespace Krishna.RevenueEquivalence

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist
  Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The equilibrium payments -/

/-- `∫₀ˣ y g(y) dy = x G(x) - ∫₀ˣ G(y) dy`, where `G = F^m` and `g` is its density. -/
theorem envPay_F_pow (D : ValueDist) {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    envPay (fun y => D.F y ^ m) x = ∫ y in (0 : ℝ)..x, y * highestPDF D m y := by
  have h := (highestDist D m hm).integral_id_mul_f hx
  simp only [highestDist_F] at h
  exact h.symm

/-- `x G(x) - ∫₀ˣ G(y) dy = G(x) E[Y₁ | Y₁ < x]`, where `Y₁` is the highest of `N - 1` values. -/
theorem envPay_eq_bid (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    envPay (fun y => D.F y ^ (N - 1)) x = D.F x ^ (N - 1) * firstPriceBid D N x :=
  (firstPriceBid_F_mul D hN hx).symm

variable {A B : Format ι} {D : ValueDist} {β β' : ℝ → ℝ}

/-- The equilibrium condition for the bids in the range of `β`:
`G(z) x - m(z) ≤ G(x) x - m(x)`. -/
theorem increasingEq_condition (hA : A.IsMeasurable) (h : IsIncreasingEq A D β) (i : ι) {x z : ℝ}
    (hx : x ∈ halfSupport D.ω) (hz : z ∈ halfSupport D.ω) :
    D.F z ^ (Fintype.card ι - 1) * x - A.interimPayment (fun _ => D.law) (fun _ => β) i (β z) ≤
      D.F x ^ (Fintype.card ι - 1) * x -
        A.interimPayment (fun _ => D.law) (fun _ => β) i (β x) := by
  have h1 := (isSymmetricEqBelow_iff hA (half_aemeasurable h.strictMono.monotoneOn)).1 h.isEq i x
    hx (β z)
  rwa [claim_3_b h i x hz, claim_3_b h i x hx] at h1

/-- Expected payments in an increasing equilibrium of a standard auction, whatever the payment of a
bidder with value `0`: `m(x) = m(0) + x G(x) - ∫₀ˣ G`. -/
theorem increasingEq_payment (hA : A.IsMeasurable) (h : IsIncreasingEq A D β) (i : ι) {x : ℝ}
    (hx : x ∈ halfSupport D.ω) :
    A.interimPayment (fun _ => D.law) (fun _ => β) i (β x) =
      A.interimPayment (fun _ => D.law) (fun _ => β) i (β 0) +
        envPay (fun y => D.F y ^ (Fintype.card ι - 1)) x :=
  envelope_payment (P := fun y => D.F y ^ (Fintype.card ι - 1))
    (m := fun z => A.interimPayment (fun _ => D.law) (fun _ => β) i (β z))
    (fun _ hx _ hz => increasingEq_condition hA h i hx hz) hx

/-- **(3.2)** (Krishna, p. 28). In an increasing equilibrium of a standard auction in which a bidder
with value `0` expects to pay `0`, the expected payment of a bidder with value `x ∈ [0, ω)` is

`m(x) = ∫₀ˣ y g(y) dy = G(x) E[Y₁ | Y₁ < x]`,

where `g` is the density of `Y₁`, the highest of the other `N - 1` values. The right-hand side is
written with the strategy (2.4), `β^I(x) = E[Y₁ | Y₁ < x]`. -/
theorem equation_3_2 [Nontrivial ι] (hA : A.IsMeasurable) (h : IsIncreasingEq A D β) (i : ι)
    (h0 : A.interimPayment (fun _ => D.law) (fun _ => β) i (β 0) = 0) {x : ℝ}
    (hx : x ∈ halfSupport D.ω) :
    A.interimPayment (fun _ => D.law) (fun _ => β) i (β x) =
        ∫ y in (0 : ℝ)..x, y * highestPDF D (Fintype.card ι - 1) y ∧
      A.interimPayment (fun _ => D.law) (fun _ => β) i (β x) =
        D.F x ^ (Fintype.card ι - 1) * firstPriceBid D (Fintype.card ι) x := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have h1 := increasingEq_payment hA h i hx
  rw [h0, zero_add] at h1
  exact ⟨h1.trans (envPay_F_pow D (by omega) hx.1), h1.trans (envPay_eq_bid D hN hx.1)⟩

/-- **(3.1)** (Krishna, p. 28): `m'(y) = g(y) y` at every `y ∈ (0, ω)`. The differentiability of
`m`, which the book assumes, is part of the conclusion, and `m(0) = 0` is not needed. -/
theorem equation_3_1 [Nontrivial ι] (hA : A.IsMeasurable) (h : IsIncreasingEq A D β) (i : ι)
    {y : ℝ} (hy : y ∈ openSupport D.ω) :
    HasDerivAt (fun x => A.interimPayment (fun _ => D.law) (fun _ => β) i (β x))
      (highestPDF D (Fintype.card ι - 1) y * y) y := by
  have hc : Continuous fun y => D.F y ^ (Fintype.card ι - 1) := D.F_continuous.pow _
  have h1 : HasDerivAt (fun x => A.interimPayment (fun _ => D.law) (fun _ => β) i (β 0) +
      envPay (fun y => D.F y ^ (Fintype.card ι - 1)) x)
      (highestPDF D (Fintype.card ι - 1) y * y) y := by
    have h2 := ((hasDerivAt_id y).mul (hasDerivAt_F_pow D (Fintype.card ι - 1) hy)).sub
      (hc.integral_hasStrictDerivAt 0 y).hasDerivAt
    exact (h2.congr_deriv (by simp only [id_eq]; ring)).const_add _
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_openSupport D.ω).mem_nhds hy] with x hx
  exact increasingEq_payment hA h i (openSupport_subset_half _ hx)

/-! ### Expected revenue -/

/-- `x G(x) - ∫₀ˣ G ≤ x` for `x ≥ 0`: nobody expects to pay more than his value. -/
theorem envPay_F_pow_mem (D : ValueDist) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    envPay (fun y => D.F y ^ m) x ∈ Set.Icc 0 x := by
  refine ⟨envPay_nonneg ((F_pow_mono D m).monotoneOn Set.univ) (Set.subset_univ _) hx, ?_⟩
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..x, D.F t ^ m :=
    intervalIntegral.integral_nonneg hx fun t _ => pow_nonneg (D.F_nonneg t) _
  have h2 := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := m) (D.F_nonneg x) (D.F_le_one x)) hx
  unfold envPay
  linarith

/-- The payments of a bidder are integrable ex ante if they are nonnegative and his interim expected
payments are bounded by an integrable function of his value. -/
theorem integrable_exAnte (hA : A.IsMeasurable) (hβ : AEMeasurable β D.law) (i : ι)
    (hnn : ∀ b, 0 ≤ A.payment b i) {γ : ℝ → ℝ} (hγ : Integrable γ D.law)
    (hint : ∀ᵐ x ∂D.law, Integrable
      (fun y : ι → ℝ => A.payment (Function.update (fun j => β (y j)) i (β x)) i)
      (Measure.pi fun _ => D.law))
    (hle : ∀ᵐ x ∂D.law, A.interimPayment (fun _ => D.law) (fun _ => β) i (β x) ≤ γ x) :
    Integrable (fun y : ι → ℝ => A.payment (fun j => β (y j)) i)
      (Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  set β' : ℝ → ℝ := hβ.mk β
  have hm' : Measurable β' := hβ.measurable_mk
  have hae : ∀ᵐ t ∂D.law, β t = β' t := hβ.ae_eq_mk
  have hall : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), ∀ j, β (y j) = β' (y j) :=
    ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => D.law) hae
  have hh : Measurable fun y : ι → ℝ => A.payment (fun j => β' (y j)) i :=
    (hA.payment i).comp (measurable_pi_iff.2 fun j => hm'.comp (measurable_pi_apply j))
  have h1 : (fun y : ι → ℝ => A.payment (fun j => β' (y j)) i) =ᵐ[Measure.pi fun _ : ι => D.law]
      fun y => A.payment (fun j => β (y j)) i := by
    filter_upwards [hall] with y hy
    simp only [hy]
  refine Integrable.congr ⟨hh.aestronglyMeasurable, ?_⟩ h1
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => hnn _)]
  have h2 := (isPosterior_indepPost (fun _ : ι => D.law) i).average
  rw [(measurePreserving_eval (fun _ : ι => D.law) i).map_eq] at h2
  have h3 : ∫⁻ y : ι → ℝ, ENNReal.ofReal (A.payment (fun j => β' (y j)) i)
      ∂(Measure.pi fun _ => D.law) ≤ ∫⁻ x, ENNReal.ofReal (γ x) ∂D.law := by
    conv_lhs => rw [← h2]
    rw [Measure.lintegral_bind (indepPost _ i).aemeasurable hh.ennreal_ofReal.aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [hae, hint, hle] with t ht hi hl
    rw [indepPost_apply, lintegral_map hh.ennreal_ofReal measurable_update_left]
    have h4 : (fun y : ι → ℝ => A.payment (Function.update (fun j => β (y j)) i (β t)) i)
        =ᵐ[Measure.pi fun _ : ι => D.law]
          fun y => A.payment (fun j => β' (Function.update y i t j)) i := by
      filter_upwards [hall] with y hy
      have : (fun j => β' (Function.update y i t j)) =
          Function.update (fun j => β (y j)) i (β t) := by
        funext j
        by_cases h : j = i
        · subst h; simp [ht]
        · rw [Function.update_of_ne h, Function.update_of_ne h, hy j]
      rw [this]
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.congr h4) (Eventually.of_forall fun y => hnn _),
      ← integral_congr_ae h4]
    exact ENNReal.ofReal_le_ofReal hl
  exact h3.trans_lt hγ.lintegral_lt_top

/-- **Proposition 3.1**, the common value of the revenue: `E[R] = N E[m(X)]` with
`m(x) = x G(x) - ∫₀ˣ G`. -/
theorem proposition_3_1_revenue (hA : A.IsMeasurable) (h : IsIncreasingEq A D β)
    (h0 : ∀ i, A.interimPayment (fun _ => D.law) (fun _ => β) i (β 0) = 0)
    (hint : ∀ i, Integrable (fun y : ι → ℝ => A.payment (fun j => β (y j)) i)
      (Measure.pi fun _ => D.law)) :
    A.expRevenue (fun _ => D.law) (fun _ => β) =
      Fintype.card ι * ∫ x, envPay (fun y => D.F y ^ (Fintype.card ι - 1)) x ∂D.law := by
  have := D.isProbabilityMeasure_law
  rw [Format.expRevenue_eq_sum hA (fun _ => half_aemeasurable h.strictMono.monotoneOn) hint]
  have h1 : ∀ i, ∫ x, A.interimPayment (fun _ => D.law) (fun _ => β) i (β x) ∂D.law =
      ∫ x, envPay (fun y => D.F y ^ (Fintype.card ι - 1)) x ∂D.law := fun i => by
    refine integral_congr_ae ?_
    filter_upwards [D.ae_mem_openSupport] with x hx
    rw [increasingEq_payment hA h i (openSupport_subset_half _ hx), h0 i, zero_add]
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Proposition 3.1** (Krishna, p. 28), the revenue equivalence principle. The values are
independent draws from one distribution and the bidders are risk neutral. Let `β` and `β'` be
symmetric equilibria of two standard auctions `A` and `B` which are strictly increasing, in which
the object is always sold, and in which a bidder with value `0` expects to pay `0`. Then the
expected revenues are the same.

The expected payments are assumed to exist, for every value (part of `IsIncreasingEq`) and ex ante.
Nothing is assumed about their differentiability, or that of the strategies. The auctions need not
be anonymous, payments may be negative, and `ω` may be infinite. -/
theorem proposition_3_1 (hA : A.IsMeasurable) (hB : B.IsMeasurable)
    (h : IsIncreasingEq A D β) (h' : IsIncreasingEq B D β')
    (h0 : ∀ i, A.interimPayment (fun _ => D.law) (fun _ => β) i (β 0) = 0)
    (h0' : ∀ i, B.interimPayment (fun _ => D.law) (fun _ => β') i (β' 0) = 0)
    (hint : ∀ i, Integrable (fun y : ι → ℝ => A.payment (fun j => β (y j)) i)
      (Measure.pi fun _ => D.law))
    (hint' : ∀ i, Integrable (fun y : ι → ℝ => B.payment (fun j => β' (y j)) i)
      (Measure.pi fun _ => D.law)) :
    A.expRevenue (fun _ => D.law) (fun _ => β) = B.expRevenue (fun _ => D.law) fun _ => β' := by
  rw [proposition_3_1_revenue hA h h0 hint, proposition_3_1_revenue hB h' h0' hint']

/-- If nobody pays more than his bid, nobody is paid, and the values have a finite mean, then the
payments in an increasing equilibrium are integrable ex ante. -/
theorem PaysAtMostBid.integrable_exAnte (hp : PaysAtMostBid A) (hA : A.IsMeasurable)
    (h : IsIncreasingEq A D β) (hD : Integrable (fun x => x) D.law) (i : ι) :
    Integrable (fun y : ι → ℝ => A.payment (fun j => β (y j)) i)
      (Measure.pi fun _ => D.law) := by
  have hm := half_aemeasurable h.strictMono.monotoneOn
  refine Krishna.RevenueEquivalence.integrable_exAnte hA hm i (fun b => (hp.payment b i).1) hD
    (Eventually.of_forall fun x => hp.integrable hA hm i _) ?_
  filter_upwards [D.ae_mem_openSupport] with x hx
  rw [increasingEq_payment hA h i (openSupport_subset_half _ hx), hp.payment_zero hA h i, zero_add]
  exact (envPay_F_pow_mem D _ hx.1.le).2

/-- **Proposition 3.1** when nobody pays more than his bid and nobody is paid, as in all auctions of
this chapter, and the values have a finite mean (the assumption of §2.1): any two strictly
increasing symmetric equilibria in which the object is always sold give the same expected revenue.
The expectations exist and `m(0) = 0` holds automatically. -/
theorem proposition_3_1_finite_mean (hD : Integrable (fun x => x) D.law) (hA : A.IsMeasurable)
    (hB : B.IsMeasurable) (hp : PaysAtMostBid A) (hp' : PaysAtMostBid B)
    (h : IsIncreasingEq A D β) (h' : IsIncreasingEq B D β') :
    A.expRevenue (fun _ => D.law) (fun _ => β) = B.expRevenue (fun _ => D.law) fun _ => β' :=
  proposition_3_1 hA hB h h' (hp.payment_zero hA h) (hp'.payment_zero hB h')
    (hp.integrable_exAnte hA h hD) (hp'.integrable_exAnte hB h' hD)

/-! ### First-price and second-price auctions -/

omit [DecidableEq ι] in
theorem firstPrice_paysAtMostBid : PaysAtMostBid (firstPrice ι 0) where
  win _ _ hi := ⟨(mem_winners.1 hi).1, le_max_left _ _⟩
  lose _ _ := ⟨le_rfl, le_max_right _ _⟩

theorem secondPrice_paysAtMostBid [Nontrivial ι] : PaysAtMostBid (secondPrice ι 0) where
  win _ _ hi := ⟨le_max_left _ _, max_le (le_max_right _ _)
    ((highestRival_le_of_mem_winners hi).trans (le_max_left _ _))⟩
  lose _ _ := ⟨le_rfl, le_max_right _ _⟩

/-- The equilibrium of the first-price auction satisfies the hypotheses of Proposition 3.1. -/
theorem firstPrice_isIncreasingEq [Nontrivial ι] (D : ValueDist) :
    IsIncreasingEq (firstPrice ι 0) D (firstPriceBid D (Fintype.card ι)) :=
  firstPrice_paysAtMostBid.isIncreasingEq (firstPrice_isMeasurable 0)
    (symmetricEq_below (proposition_2_2 D))
    ((firstPriceBid_strictMonoOn D Fintype.one_lt_card).mono (halfSupport_subset_closed _))
    fun x _ => firstPriceBid_nonneg D Fintype.one_lt_card x

/-- The equilibrium of the second-price auction satisfies the hypotheses of Proposition 3.1. -/
theorem secondPrice_isIncreasingEq [Nontrivial ι] (D : ValueDist) :
    IsIncreasingEq (secondPrice ι 0) D fun x => x :=
  secondPrice_paysAtMostBid.isIncreasingEq (secondPrice_isMeasurable 0)
    (symmetricEq_below (proposition_2_1_symmetricEq 0 D)) (fun _ _ _ _ h => h) fun _ hx => hx.1

/-- The equality of the revenues of the first-price and the second-price auction (Proposition 2.3),
as a case of revenue equivalence. -/
theorem claim_3_first_second [Nontrivial ι] (hD : Integrable (fun x => x) D.law) :
    (firstPrice ι 0).expRevenue (fun _ => D.law) (fun _ => firstPriceBid D (Fintype.card ι)) =
      (secondPrice ι 0).expRevenue (fun _ => D.law) fun _ x => x :=
  proposition_3_1_finite_mean hD (firstPrice_isMeasurable 0) (secondPrice_isMeasurable 0)
    firstPrice_paysAtMostBid secondPrice_paysAtMostBid (firstPrice_isIncreasingEq D)
    (secondPrice_isIncreasingEq D)

/-! ### Example 3.1 -/

/-- `x G(x) - ∫₀ˣ G = (N-1)/N x^N` for uniform values on `[0, 1]`. -/
theorem envPay_uniform {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    envPay (fun y => (uniformDist 1 one_pos).F y ^ (N - 1)) x = ((N : ℝ) - 1) / N * x ^ N := by
  rw [envPay_eq_bid _ hN hx.1, example_2_1_bid hN hx, (example_2_1_F hx N).2]
  have h3 : x ^ N = x ^ (N - 1) * x := by rw [← pow_succ]; congr 1; omega
  rw [h3]; ring

/-- `E[(N-1)/N X^N] = (N-1) / (N (N+1))` for uniform `X`. -/
theorem integral_envPay_uniform {N : ℕ} (hN : 2 ≤ N) :
    ∫ x, envPay (fun y => (uniformDist 1 one_pos).F y ^ (N - 1)) x ∂(uniformDist 1 one_pos).law =
      ((N : ℝ) - 1) / (N * (N + 1)) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [ValueDist.integral_law_openSupport, uniformDist_ω, openSupport_coe,
    setIntegral_congr_fun measurableSet_Ioo (g := fun x => ((N : ℝ) - 1) / N * x ^ N)
      (fun x hx => by
        simp only [ValueDist.uniformDist_f one_pos hx, envPay_uniform hN ⟨hx.1.le, hx.2.le⟩]
        ring),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, sub_zero]
  field_simp

/-- **Example 3.1** (Krishna, p. 29). Values are uniformly distributed on `[0, 1]`. In every
increasing equilibrium of a standard auction with `m(0) = 0`,

`m(x) = (N-1)/N x^N`, `E[m(X)] = (N-1) / (N (N+1))` and `E[R] = (N-1)/(N+1)`. -/
theorem example_3_1 [Nontrivial ι] (hA : A.IsMeasurable)
    (h : IsIncreasingEq A (uniformDist 1 one_pos) β)
    (h0 : ∀ i, A.interimPayment (fun _ => (uniformDist 1 one_pos).law) (fun _ => β) i (β 0) = 0)
    (hint : ∀ i, Integrable (fun y : ι → ℝ => A.payment (fun j => β (y j)) i)
      (Measure.pi fun _ => (uniformDist 1 one_pos).law)) :
    (∀ i, ∀ x ∈ Set.Ico (0 : ℝ) 1,
        A.interimPayment (fun _ => (uniformDist 1 one_pos).law) (fun _ => β) i (β x) =
          ((Fintype.card ι : ℝ) - 1) / Fintype.card ι * x ^ Fintype.card ι) ∧
      (∀ i, ∫ x, A.interimPayment (fun _ => (uniformDist 1 one_pos).law) (fun _ => β) i (β x)
          ∂(uniformDist 1 one_pos).law =
        ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι * (Fintype.card ι + 1))) ∧
      A.expRevenue (fun _ => (uniformDist 1 one_pos).law) (fun _ => β) =
        ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι + 1) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hN0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card ι ≠ 0)
  have hN1 : (Fintype.card ι : ℝ) + 1 ≠ 0 := by positivity
  refine ⟨fun i x hx => ?_, fun i => ?_, ?_⟩
  · have hx' : x ∈ halfSupport (uniformDist 1 one_pos).ω := by
      rw [uniformDist_ω, halfSupport_coe]; exact hx
    rw [increasingEq_payment hA h i hx', h0 i, zero_add, envPay_uniform hN ⟨hx.1, hx.2.le⟩]
  · rw [← integral_envPay_uniform hN]
    refine integral_congr_ae ?_
    filter_upwards [(uniformDist 1 one_pos).ae_mem_openSupport] with x hx
    rw [increasingEq_payment hA h i (openSupport_subset_half _ hx), h0 i, zero_add]
  · rw [proposition_3_1_revenue hA h h0 hint, integral_envPay_uniform hN]
    field_simp

/-- Example 3.1 for the second-price auction, which satisfies all the hypotheses:
`E[R] = (N-1)/(N+1)`. -/
theorem example_3_1_secondPrice [Nontrivial ι] :
    (secondPrice ι 0).expRevenue (fun _ => (uniformDist 1 one_pos).law) (fun _ x => x) =
      ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι + 1) := by
  have hD : Integrable (fun x => x) (uniformDist 1 one_pos).law :=
    integrable_id_of_finite _ (by rw [uniformDist_ω]; exact EReal.coe_lt_top 1)
  have h := secondPrice_isIncreasingEq (ι := ι) (uniformDist 1 one_pos)
  have hm := secondPrice_isMeasurable (ι := ι) 0
  have hp := secondPrice_paysAtMostBid (ι := ι)
  have h0 := hp.payment_zero hm h
  have hi := hp.integrable_exAnte hm h hD
  have h1 := (example_3_1 hm h h0 hi).2.2
  exact h1

/-! ### The hypotheses that the book leaves implicit -/

/-- **The object must be sold.** In the second-price auction with reserve price `2` and uniform
values on `[0, 1]`, bidding one's value is a symmetric, strictly increasing equilibrium, and a
bidder with value `0` pays nothing, but the revenue is `0` and not `(N-1)/(N+1)`. So
Proposition 3.1 fails for auctions with a reserve price, although the highest bidder is the only one
who can get the object. -/
theorem proposition_3_1_reserve_false [Nontrivial ι] :
    IsSymmetricEqBelow (secondPrice ι 2) (uniformDist 1 one_pos) (fun x => x) ∧
      StrictMonoOn (fun x : ℝ => x) (halfSupport (uniformDist 1 one_pos).ω) ∧
      (∀ i, (secondPrice ι 2).interimPayment (fun _ => (uniformDist 1 one_pos).law)
        (fun _ x => x) i 0 = 0) ∧
      (secondPrice ι 2).expRevenue (fun _ => (uniformDist 1 one_pos).law) (fun _ x => x) ≠
        (secondPrice ι 0).expRevenue (fun _ => (uniformDist 1 one_pos).law) (fun _ x => x) := by
  have := (uniformDist 1 one_pos).isProbabilityMeasure_law
  refine ⟨symmetricEq_below (proposition_2_1_symmetricEq 2 _), fun _ _ _ _ h => h, fun i => ?_,
    ?_⟩
  · refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    simp only [secondPrice_payment]
    rw [winProb_of_lt_reserve (by rw [Function.update_self]; norm_num), zero_mul]
    rfl
  · have h0 : (secondPrice ι 2).expRevenue (fun _ => (uniformDist 1 one_pos).law)
        (fun _ x => x) = 0 := by
      refine integral_eq_zero_of_ae ?_
      have hall : ∀ᵐ y ∂(Measure.pi fun _ : ι => (uniformDist 1 one_pos).law), ∀ j, y j < 1 :=
        ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => (uniformDist 1 one_pos).law)
          ((uniformDist 1 one_pos).ae_mem_openSupport.mono fun x hx => by
            rw [uniformDist_ω, openSupport_coe] at hx; exact hx.2)
      filter_upwards [hall] with y hy
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [secondPrice_payment, winProb_of_lt_reserve (by linarith [hy i]), zero_mul]
    rw [h0, example_3_1_secondPrice]
    have hN : (2 : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card ι)
    exact (div_pos (by linarith) (by linarith)).ne

omit [Fintype ι] [DecidableEq ι] in
variable (ι) in
/-- A standard auction with a prohibitive price for positive bids: a bidder who bids `0` or less
pays nothing, and a bidder who bids a positive amount pays `1`, win or lose. -/
noncomputable def entryFeeFormat : Format ι where
  reserve := 0
  payWin b i := if b i ≤ 0 then 0 else 1
  payLose b i := if b i ≤ 0 then 0 else 1

/-- **"Increasing" must be read as strictly increasing.** In the standard auction `entryFeeFormat`
with uniform values on `[0, 1]`, the constant strategy `β = 0` is a nondecreasing symmetric
equilibrium in which nobody pays anything and the object is always sold, by a random tie-break. The
revenue is `0` and not `(N-1)/(N+1)`. -/
theorem proposition_3_1_weakly_false [Nontrivial ι] :
    IsSymmetricEqBelow (entryFeeFormat ι) (uniformDist 1 one_pos) (fun _ => 0) ∧
      Monotone (fun _ : ℝ => (0 : ℝ)) ∧
      (∀ i, (entryFeeFormat ι).interimPayment (fun _ => (uniformDist 1 one_pos).law)
        (fun _ _ => 0) i 0 = 0) ∧
      (entryFeeFormat ι).expRevenue (fun _ => (uniformDist 1 one_pos).law) (fun _ _ => 0) ≠
        (secondPrice ι 0).expRevenue (fun _ => (uniformDist 1 one_pos).law) (fun _ x => x) := by
  have := (uniformDist 1 one_pos).isProbabilityMeasure_law
  have hm : (entryFeeFormat ι).IsMeasurable := by
    have h1 : ∀ i : ι, Measurable fun b : ι → ℝ => if b i ≤ 0 then (0 : ℝ) else 1 := fun i =>
      Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
        measurable_const measurable_const
    exact ⟨h1, h1⟩
  have hpay : ∀ (b : ι → ℝ) i, (entryFeeFormat ι).payment b i = if b i ≤ 0 then 0 else 1 :=
    fun b i => by simp only [Format.payment, entryFeeFormat]; ring
  refine ⟨(isSymmetricEqBelow_iff hm measurable_const.aemeasurable).2 fun i x hx b => ?_,
    monotone_const, fun i => ?_, ?_⟩
  · rw [uniformDist_ω, halfSupport_coe] at hx
    have hint : ∀ b, Integrable (fun y : ι → ℝ => (entryFeeFormat ι).payment
        (Function.update (fun _ => (0 : ℝ)) i b) i)
        (Measure.pi fun _ => (uniformDist 1 one_pos).law) := fun b => integrable_const _
    have hW : ∀ b, (entryFeeFormat ι).interimPayment (fun _ => (uniformDist 1 one_pos).law)
        (fun _ _ => 0) i b = if b ≤ 0 then 0 else 1 := fun b => by
      simp only [Format.interimPayment, hpay, Function.update_self, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    rw [Format.interimPayoff_eq (fun _ => measurable_const.aemeasurable) (hint b),
      Format.interimPayoff_eq (fun _ => measurable_const.aemeasurable) (hint 0), hW, hW]
    have h0 := winChance_nonneg' (entryFeeFormat ι).reserve
      (fun _ : ι => (uniformDist 1 one_pos).law) (fun _ _ => 0) i 0
    have h1 := winChance_le_one' (entryFeeFormat ι).reserve (uniformDist 1 one_pos)
      (fun _ => 0) i b
    have h2 := mul_nonneg h0 hx.1
    have h3 := mul_le_mul_of_nonneg_right h1 hx.1
    simp only [le_refl, ↓reduceIte, sub_zero]
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [winChance_of_lt_reserve _ _ i (show b < (entryFeeFormat ι).reserve from hb)]
      simp only [hb.le, ↓reduceIte, zero_mul, sub_zero]
      exact h2
    · simp
    · simp only [not_le.2 hb, ↓reduceIte]
      linarith [hx.2]
  · simp only [Format.interimPayment, hpay, Function.update_self, le_refl, ↓reduceIte,
      integral_zero]
  · have h0 : (entryFeeFormat ι).expRevenue (fun _ => (uniformDist 1 one_pos).law)
        (fun _ _ => 0) = 0 := by
      simp only [Format.expRevenue, Format.revenueAt, hpay, le_refl, ↓reduceIte,
        Finset.sum_const_zero, integral_zero]
    rw [h0, example_3_1_secondPrice]
    have hN : (2 : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card ι)
    exact (div_pos (by linarith) (by linarith)).ne

end Krishna.RevenueEquivalence
