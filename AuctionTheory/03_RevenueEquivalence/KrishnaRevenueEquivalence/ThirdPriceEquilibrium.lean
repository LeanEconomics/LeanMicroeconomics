/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaRevenueEquivalence.ThirdPrice

/-!
# Equilibrium of third-price auctions

Krishna, *Auction Theory*, §3.2.1 (pp. 31-32), `N ≥ 3` bidders.

* `thirdPriceBid`: the strategy (3.5), `β^III(x) = x + F(x) / ((N-2) f(x))`.
* `logConcave_iff`: `ln F` is concave on `(0, ω)` iff `F/f` is nondecreasing there.
* `proposition_3_2`: if `F` is log-concave, `β^III` is a symmetric equilibrium: the bid is optimal
  against every bid at every value `x ∈ [0, ω)`. `proposition_3_2_closed` adds the value `ω` when
  `ω` is finite and the density is continuous and positive there.
* `thirdPrice_necessary`, `proposition_3_2_unique`, `proposition_3_2_iff`: the derivation of (3.5),
  without differentiating `β`: a strictly increasing equilibrium with nonnegative bids exists iff
  `x + F(x) / ((N-2) f(x))` is strictly increasing on `(0, ω)`, and then it is unique.
* `claim_3_ranking`: `β^I(x) < β^II(x) = x < β^III(x)` for `x ∈ (0, ω)`.
* `example_thirdPrice_uniform`, `example_thirdPrice_exponential`: two instances.

All expected payments exist, also when `ω = ∞` or when the density vanishes at `ω` and the bids are
unbounded, because the winner never pays more than his bid.
-/

namespace Krishna.RevenueEquivalence

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist
  Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Log-concavity -/

/-- Krishna, p. 32: `F` is log-concave, that is, `ln F` is concave on the interior of the
support. -/
def LogConcaveCDF (D : ValueDist) : Prop :=
  ConcaveOn ℝ (openSupport D.ω) fun x => Real.log (D.F x)

/-- **p. 32** (Krishna): `ln F` is concave iff the ratio `F/f` is (weakly) increasing. The density
need not be differentiable. -/
theorem logConcave_iff (D : ValueDist) :
    LogConcaveCDF D ↔ MonotoneOn (fun x => D.F x / D.f x) (openSupport D.ω) := by
  have hd : ∀ x ∈ openSupport D.ω, HasDerivAt (fun x => Real.log (D.F x)) (D.f x / D.F x) x :=
    fun x hx => (D.hasDerivAt_F hx).log (D.F_pos hx.1).ne'
  have hiff : MonotoneOn (fun x => D.F x / D.f x) (openSupport D.ω) ↔
      AntitoneOn (deriv fun x => Real.log (D.F x)) (openSupport D.ω) := by
    refine forall₂_congr fun x hx => forall₂_congr fun y hy => forall_congr' fun _ => ?_
    rw [(hd x hx).deriv, (hd y hy).deriv,
      div_le_div_iff₀ (D.f_pos_of_mem hx) (D.f_pos_of_mem hy),
      div_le_div_iff₀ (D.F_pos hy.1) (D.F_pos hx.1), mul_comm (D.F x), mul_comm (D.F y)]
  rw [hiff]
  constructor
  · exact fun h => h.antitoneOn_deriv fun x hx => (hd x hx).differentiableAt
  · intro h
    refine AntitoneOn.concaveOn_of_deriv (openSupport_convex _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (h.mono interior_subset)

/-! ### The strategy (3.5) -/

/-- **(3.5)** (Krishna, p. 32): `β^III(x) = x + F(x) / ((N-2) f(x))`. -/
noncomputable def thirdPriceBid (D : ValueDist) (N : ℕ) (x : ℝ) : ℝ :=
  x + D.F x / (((N - 2 : ℕ) : ℝ) * D.f x)

theorem thirdPriceBid_zero (D : ValueDist) (N : ℕ) : thirdPriceBid D N 0 = 0 := by
  simp [thirdPriceBid, D.F_zero]

/-- **p. 32** (Krishna): "the equilibrium bid exceeds the value", at every value in `(0, ω)`. -/
theorem thirdPriceBid_gt (D : ValueDist) {N : ℕ} (hN : 3 ≤ N) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    x < thirdPriceBid D N x := by
  have : (0 : ℝ) < ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 2)
  exact lt_add_of_pos_right x (div_pos (D.F_pos hx.1) (mul_pos this (D.f_pos_of_mem hx)))

/-- `β^III = x + F₁^{(N-2)} / f₁^{(N-2)}`, the form of (3.5) on p. 31. -/
theorem thirdPriceBid_eq (D : ValueDist) {N : ℕ} (hN : 3 ≤ N) {x : ℝ}
    (hx : x ∈ openSupport D.ω) :
    thirdPriceBid D N x = x + D.F x ^ (N - 2) / highestPDF D (N - 2) x := by
  have hF := D.F_pos hx.1
  have hf := D.f_pos_of_mem hx
  have h2 : (0 : ℝ) < ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 2)
  have h3 : D.F x ^ (N - 2) = D.F x ^ (N - 2 - 1) * D.F x := by
    rw [← pow_succ]; congr 1; omega
  rw [thirdPriceBid, highestPDF, h3]
  field_simp

theorem thirdPriceBid_continuousOn (D : ValueDist) {N : ℕ} (hN : 3 ≤ N) :
    ContinuousOn (thirdPriceBid D N) (openSupport D.ω) := by
  have : (0 : ℝ) < ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 2)
  exact continuousOn_id.add (D.F_continuous.continuousOn.div
    (continuousOn_const.mul D.f_continuousOn) fun x hx => (mul_pos this (D.f_pos_of_mem hx)).ne')

/-- If `β^III` is strictly increasing on `(0, ω)`, it is on `[0, ω)`. -/
theorem thirdPriceBid_strictMono_half (D : ValueDist) {N : ℕ} (hN : 3 ≤ N)
    (h : StrictMonoOn (thirdPriceBid D N) (openSupport D.ω)) :
    StrictMonoOn (thirdPriceBid D N) (halfSupport D.ω) := by
  intro x hx y hy hxy
  have hy' := open_of_half hy (hx.1.trans_lt hxy)
  rcases hx.1.eq_or_lt with h0 | h0
  · rw [← h0, thirdPriceBid_zero]
    exact hy'.1.trans (thirdPriceBid_gt D hN hy')
  · exact h (open_of_half hx h0) hy' hxy

/-- **p. 32** (Krishna): if `F` is log-concave, `β^III` is increasing. It is strictly increasing
even if `F/f` is only nondecreasing, because of the term `x`. -/
theorem thirdPriceBid_strictMonoOn (D : ValueDist) {N : ℕ} (hN : 3 ≤ N) (h : LogConcaveCDF D) :
    StrictMonoOn (thirdPriceBid D N) (halfSupport D.ω) := by
  refine thirdPriceBid_strictMono_half D hN fun x hx y hy hxy => ?_
  have h2 : (0 : ℝ) < ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 2)
  have h1 := div_le_div_of_nonneg_right ((logConcave_iff D).1 h hx hy hxy.le) h2.le
  simp only [div_div] at h1
  simp only [thirdPriceBid, mul_comm ((N - 2 : ℕ) : ℝ)]
  exact add_lt_add_of_lt_of_le hxy h1

/-! ### The expected payment -/

/-- The integration behind Proposition 3.2: for `z ≥ 0` with `z ≤ ω`,

`∫₀ᶻ β^III(y) (N-1) (F(z) - F(y)) f₁^{(N-2)}(y) dy = ∫₀ᶻ y g(y) dy`. -/
theorem thirdPriceBid_integral (D : ValueDist) {N : ℕ} (hN : 3 ≤ N) {z : ℝ}
    (hz : z ∈ closedSupport D.ω) :
    ∫ y in (0 : ℝ)..z, thirdPriceBid D N y * secondBelowPDF D (N - 1) z y =
      envPay (fun y => D.F y ^ (N - 1)) z := by
  have hc : ∀ m : ℕ, Continuous fun y => D.F y ^ m := fun m => D.F_continuous.pow _
  have hN1 : N - 1 - 1 = N - 2 := by omega
  have hopen : ∀ y ∈ Set.Ioo 0 z, y ∈ openSupport D.ω := fun y hy =>
    ⟨hy.1, (EReal.coe_lt_coe_iff.2 hy.2).trans_le hz.2⟩
  set Φ : ℝ → ℝ := fun y => ((N - 1 : ℕ) : ℝ) * (D.F z - D.F y) * (y * D.F y ^ (N - 2)) +
    envPay (fun y => D.F y ^ (N - 1)) y with hΦ
  have hΦc : Continuous Φ :=
    ((continuous_const.mul (continuous_const.sub D.F_continuous)).mul
      (continuous_id.mul (hc _))).add ((continuous_id.mul (hc _)).sub
        (intervalIntegral.continuous_primitive (fun a b => (hc _).intervalIntegrable a b) 0))
  have hder : ∀ y ∈ Set.Ioo 0 z,
      HasDerivAt Φ (thirdPriceBid D N y * secondBelowPDF D (N - 1) z y) y := by
    intro y hy
    have hy' := hopen y hy
    have hh : 0 < highestPDF D (N - 2) y :=
      mul_pos (mul_pos (by exact_mod_cast (by omega : 0 < N - 2)) (pow_pos (D.F_pos hy.1) _))
        (D.f_pos_of_mem hy')
    have h1 := ((D.hasDerivAt_F hy').const_sub (D.F z)).const_mul ((N - 1 : ℕ) : ℝ)
    have h2 := (hasDerivAt_id y).mul (hasDerivAt_F_pow D (N - 2) hy')
    have h3 := ((hasDerivAt_id y).mul (hasDerivAt_F_pow D (N - 1) hy')).sub
      ((hc (N - 1)).integral_hasStrictDerivAt 0 y).hasDerivAt
    refine ((h1.mul h2).add h3).congr_deriv ?_
    have h4 : highestPDF D (N - 1) y = ((N - 1 : ℕ) : ℝ) * D.F y ^ (N - 2) * D.f y := by
      rw [highestPDF, hN1]
    rw [thirdPriceBid_eq D hN hy', secondBelowPDF, hN1, h4]
    simp only [id_eq, Pi.mul_apply]
    field_simp
    ring
  have hnn : ∀ y ∈ Set.Ioo 0 z, 0 ≤ thirdPriceBid D N y * secondBelowPDF D (N - 1) z y :=
    fun y hy => mul_nonneg (hy.1.trans (thirdPriceBid_gt D hN (hopen y hy))).le
      (secondBelowPDF_nonneg D _ hy.2.le)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1 hΦc.continuousOn hder
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz.1).2
      (intervalIntegral.integrableOn_deriv_of_nonneg hΦc.continuousOn hder hnn))]
  simp [hΦ, envPay_zero]

/-! ### Proposition 3.2 -/

/-- **Proposition 3.2** with the exact condition: if `x + F(x) / ((N-2) f(x))` is strictly
increasing on `(0, ω)`, it is an increasing symmetric equilibrium of the third-price auction. -/
theorem proposition_3_2_of_strictMono (h3 : 3 ≤ Fintype.card ι) (D : ValueDist)
    (h : StrictMonoOn (thirdPriceBid D (Fintype.card ι)) (openSupport D.ω)) :
    IsIncreasingEq (thirdPrice ι 0) D (thirdPriceBid D (Fintype.card ι)) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have := D.isProbabilityMeasure_law
  have hβ := thirdPriceBid_strictMono_half D h3 h
  have h0 : 0 ≤ thirdPriceBid D (Fintype.card ι) 0 := (thirdPriceBid_zero D _).ge
  have hp := thirdPrice_paysAtMostBid h3
  have hA := thirdPrice_isMeasurable (ι := ι) 0
  have hpay : ∀ i : ι, ∀ z ∈ halfSupport D.ω, (thirdPrice ι 0).interimPayment (fun _ => D.law)
      (fun _ => thirdPriceBid D (Fintype.card ι)) i (thirdPriceBid D (Fintype.card ι) z) =
        envPay (fun y => D.F y ^ (Fintype.card ι - 1)) z := fun i z hz => by
    rw [thirdPrice_interimPayment h3 hβ h0 i
      (h0.trans (hβ.monotoneOn (zero_mem_half D.ω_pos) hz hz.1)) hz.1
      fun _ hy => hβ.lt_iff_lt (openSupport_subset_half _ hy) hz,
      thirdPriceBid_integral D h3 (halfSupport_subset_closed _ hz)]
  refine hp.eq_of_payment hA rfl hβ h0 (thirdPriceBid_continuousOn D h3) hpay
    fun i b hb habove z hz => ?_
  -- a bid above all others pays the same price more often
  have hm := half_aemeasurable hβ.monotoneOn
  rw [← hpay i z hz]
  refine integral_mono_ae (hp.integrable hA hm i _) (hp.integrable hA hm i _) ?_
  filter_upwards [ae_values_mem D] with y hy
  have h1 : highestRival (fun j => thirdPriceBid D (Fintype.card ι) (y j)) i < b :=
    (highestRival_lt_iff _ i b).2 fun j _ => habove _ (hy j)
  rw [thirdPrice_payment h3, thirdPrice_payment h3, secondRival_update, secondRival_update,
    winProb_update_of_lt hb h1, one_mul]
  exact mul_le_of_le_one_left (le_max_left _ _) (winProb_le_one _ _ _)

/-- **Proposition 3.2** (Krishna, p. 32). Suppose that there are at least three bidders and `F` is
log-concave. Then

`β^III(x) = x + F(x) / ((N-2) f(x))`

is a symmetric equilibrium of the third-price auction: if the others follow it, the bid `β^III(x)`
maximizes the expected payoff over all bids, for every value `x ∈ [0, ω)`. It is strictly
increasing. The upper end `ω` may be infinite, the density may vanish there, and the mean of `F`
need not be finite. For the value `ω` itself see `proposition_3_2_closed`. -/
theorem proposition_3_2 (h3 : 3 ≤ Fintype.card ι) (D : ValueDist) (h : LogConcaveCDF D) :
    IsSymmetricEqBelow (thirdPrice ι 0) D (thirdPriceBid D (Fintype.card ι)) ∧
      IsIncreasingEq (thirdPrice ι 0) D (thirdPriceBid D (Fintype.card ι)) := by
  have h1 := proposition_3_2_of_strictMono h3 D
    ((thirdPriceBid_strictMonoOn D h3 h).mono (openSupport_subset_half _))
  exact ⟨h1.isEq, h1⟩

/-- **Proposition 3.2** at all values in `[0, ω]`. If `ω` is finite, the value of the density at `ω`
matters for the bid `β^III(ω)`, and formula (3.5) requires `f(ω) > 0`. If the density is continuous
and positive at `ω` (from the left), the bid `β^III(ω)` is optimal too. For `ω = ∞` the extra
condition is empty. -/
theorem proposition_3_2_closed (h3 : 3 ≤ Fintype.card ι) (D : ValueDist) (h : LogConcaveCDF D)
    (hf : ∀ w : ℝ, D.ω = w → 0 < D.f w ∧ ContinuousWithinAt D.f (Set.Iio w) w) :
    (thirdPrice ι 0).IsSymmetricEq D (thirdPriceBid D (Fintype.card ι)) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hhalf := thirdPriceBid_strictMonoOn D h3 h
  have h2 : (0 : ℝ) < ((Fintype.card ι - 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card ι - 2)
  have hz := zero_mem_half D.ω_pos
  have hβ : StrictMonoOn (thirdPriceBid D (Fintype.card ι)) (closedSupport D.ω) := by
    intro x hx y hy hxy
    rcases hy.2.lt_or_eq with hlt | heq
    · exact hhalf ⟨hx.1, (EReal.coe_lt_coe_iff.2 hxy).trans hlt⟩ ⟨hy.1, hlt⟩ hxy
    obtain ⟨hf0, hfc⟩ := hf y heq.symm
    have hy0 : 0 < y := hx.1.trans_lt hxy
    have hlim : Tendsto (thirdPriceBid D (Fintype.card ι)) (𝓝[<] y)
        (𝓝 (thirdPriceBid D (Fintype.card ι) y)) :=
      (continuousWithinAt_id.add (D.F_continuous.continuousWithinAt.div
        (continuousWithinAt_const.mul hfc) (mul_pos h2 hf0).ne'))
    have hm : (x + y) / 2 ∈ halfSupport D.ω :=
      ⟨by linarith [hx.1], by rw [← heq]; exact EReal.coe_lt_coe_iff.2 (by linarith)⟩
    have hx' : x ∈ halfSupport D.ω := ⟨hx.1, by rw [← heq]; exact EReal.coe_lt_coe_iff.2 hxy⟩
    refine (hhalf hx' hm (by linarith)).trans_le (ge_of_tendsto hlim ?_)
    filter_upwards [Ioo_mem_nhdsLT (show (x + y) / 2 < y by linarith)] with t ht
    exact (hhalf hm ⟨hm.1.trans ht.1.le, by rw [← heq]; exact EReal.coe_lt_coe_iff.2 ht.2⟩
      ht.1).le
  refine symmetricEq_of_below (thirdPrice_paysAtMostBid h3) (thirdPrice_isMeasurable 0)
    (proposition_3_2 h3 D h).2 hβ fun i w hw => ?_
  have hw0 : 0 ≤ w := by have := D.ω_pos.le; rw [hw] at this; exact_mod_cast this
  have hwc : w ∈ closedSupport D.ω := ⟨hw0, hw.ge⟩
  rw [thirdPrice_interimPayment h3 hhalf (thirdPriceBid_zero D _).ge i
    ((thirdPriceBid_zero D _).ge.trans (hβ.monotoneOn (halfSupport_subset_closed _ hz) hwc hw0)) hw0
    fun _ hy => hβ.lt_iff_lt (openSupport_subset_closedSupport _ hy) hwc,
    thirdPriceBid_integral D h3 hwc]

/-! ### The derivation: necessity and uniqueness -/

/-- A nondecreasing function on `[0, ω)` has points of continuity in every interval. -/
theorem exists_continuousAt {ω : EReal} {β : ℝ → ℝ} (hβ : MonotoneOn β (halfSupport ω)) {a b : ℝ}
    (hab : a < b) (hsub : Set.Ioo a b ⊆ openSupport ω) : ∃ t ∈ Set.Ioo a b, ContinuousAt β t := by
  have hc := (hβ.mono (openSupport_subset_half ω)).countable_not_continuousWithinAt
  by_contra hn
  push Not at hn
  have h1 : Set.Ioo a b ⊆ {x ∈ openSupport ω | ¬ ContinuousWithinAt β (openSupport ω) x} :=
    fun t ht => ⟨hsub ht, fun h => hn t ht
      (h.continuousAt ((isOpen_openSupport ω).mem_nhds (hsub ht)))⟩
  exact (Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 hab)) (hc.mono h1)

/-- **p. 31** (Krishna), the first differentiation: in an increasing equilibrium of the third-price
auction with nonnegative bids, `∫₀ˣ β(y) f₁^{(N-2)}(y) dy = x F₁^{(N-2)}(x)`. The proof uses the
points at which the monotone function `β` is continuous. -/
theorem thirdPrice_first_derivative (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (h : IsIncreasingEq (thirdPrice ι 0) D β) {x : ℝ} (hx : x ∈ halfSupport D.ω) :
    IntervalIntegrable (fun y => β y * highestPDF D (Fintype.card ι - 2) y) volume 0 x ∧
      ∫ y in (0 : ℝ)..x, β y * highestPDF D (Fintype.card ι - 2) y =
        x * D.F x ^ (Fintype.card ι - 2) := by
  have hne : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have i : ι := Classical.arbitrary ι
  set N := Fintype.card ι with hN
  set q : ℝ → ℝ := fun y => β y * highestPDF D (N - 2) y with hq
  have hz := zero_mem_half D.ω_pos
  have h0 : 0 ≤ β 0 := h.sold 0 hz
  have hN1 : N - 1 - 1 = N - 2 := by omega
  have hNpos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hsub : ∀ z ∈ halfSupport D.ω, Set.Icc 0 z ⊆ halfSupport D.ω := fun z hz y hy =>
    half_of_le hz hy.1 hy.2
  have hhint : ∀ a b, IntervalIntegrable (highestPDF D (N - 2)) volume a b := fun a b =>
    (highestPDF_integrable D (by omega : 1 ≤ N - 2)).1.intervalIntegrable
  have hqi : ∀ z ∈ halfSupport D.ω, IntervalIntegrable q volume 0 z := by
    intro z hz'
    have hmono := h.strictMono.monotoneOn.mono (hsub z hz')
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz'.1]
    refine Integrable.bdd_mul (c := β z)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz'.1).1 (hhint 0 z)) ?_ ?_
    · exact (aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
        (hmono.mono Set.Ioc_subset_Icc_self)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have h1 : y ∈ halfSupport D.ω := hsub z hz' ⟨hy.1.le, hy.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (h.sold y h1)]
      exact h.strictMono.monotoneOn h1 hz' hy.2
  have hFqi : ∀ z ∈ halfSupport D.ω, IntervalIntegrable (fun y => D.F y * q y) volume 0 z :=
    fun z hz' => (hqi z hz').continuousOn_mul D.F_continuous.continuousOn
  -- the payment equation
  have hE : ∀ z ∈ halfSupport D.ω, ((N - 1 : ℕ) : ℝ) * (D.F z * (∫ y in (0 : ℝ)..z, q y) -
      ∫ y in (0 : ℝ)..z, D.F y * q y) = envPay (fun y => D.F y ^ (N - 1)) z := by
    intro z hz'
    have h1 := increasingEq_payment (thirdPrice_isMeasurable 0) h i hz'
    rw [(thirdPrice_paysAtMostBid h3).payment_zero (thirdPrice_isMeasurable 0) h i, zero_add,
      thirdPrice_interimPayment h3 h.strictMono h0 i (h.sold z hz') hz'.1
        fun _ hy => h.strictMono.lt_iff_lt (openSupport_subset_half _ hy) hz'] at h1
    rw [← h1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((hqi z hz').const_mul _) (hFqi z hz'), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [hq, secondBelowPDF, ← hN, hN1]
    ring
  have hqm : AEStronglyMeasurable q (volume.restrict (openSupport D.ω)) :=
    (aemeasurable_restrict_of_monotoneOn (measurableSet_openSupport D.ω)
      (h.strictMono.monotoneOn.mono (openSupport_subset_half _))).aestronglyMeasurable.mul
      (measurable_highestPDF D _).aestronglyMeasurable
  -- at a point of continuity the derivative gives the claim
  have hcont : ∀ t ∈ openSupport D.ω, ContinuousAt β t →
      ∫ y in (0 : ℝ)..t, q y = t * D.F t ^ (N - 2) := by
    intro t ht hβt
    have ht' := openSupport_subset_half _ ht
    have hnhds := (isOpen_openSupport D.ω).mem_nhds ht
    have hhc : ContinuousAt (highestPDF D (N - 2)) t :=
      ((highestDist D (N - 2) (by omega)).f_continuousOn).continuousAt hnhds
    have hqc : ContinuousAt q t := hβt.mul hhc
    have hB : HasDerivAt (fun z => ∫ y in (0 : ℝ)..z, q y) (q t) t :=
      intervalIntegral.integral_hasDerivAt_right (hqi t ht') ⟨_, hnhds, hqm⟩ hqc
    have hC : HasDerivAt (fun z => ∫ y in (0 : ℝ)..z, D.F y * q y) (D.F t * q t) t :=
      intervalIntegral.integral_hasDerivAt_right (hFqi t ht')
        ⟨_, hnhds, D.F_continuous.aestronglyMeasurable.mul hqm⟩
        (D.F_continuous.continuousAt.mul hqc)
    have hL := (((D.hasDerivAt_F ht).mul hB).sub hC).const_mul ((N - 1 : ℕ) : ℝ)
    have hc : Continuous fun y => D.F y ^ (N - 1) := D.F_continuous.pow _
    have hR : HasDerivAt (envPay fun y => D.F y ^ (N - 1)) (t * highestPDF D (N - 1) t) t :=
      (((hasDerivAt_id t).mul (hasDerivAt_F_pow D (N - 1) ht)).sub
        (hc.integral_hasStrictDerivAt 0 t).hasDerivAt).congr_deriv (by simp only [id_eq]; ring)
    have heq := hL.unique (hR.congr_of_eventuallyEq (by
      filter_upwards [hnhds] with z hz'
      exact hE z (openSupport_subset_half _ hz')))
    have hf := D.f_pos_of_mem ht
    rw [highestPDF, hN1] at heq
    have h5 : ((N - 1 : ℕ) : ℝ) * D.f t * (∫ y in (0 : ℝ)..t, q y) =
        ((N - 1 : ℕ) : ℝ) * D.f t * (t * D.F t ^ (N - 2)) := by linarith
    exact mul_left_cancel₀ (mul_pos hNpos hf).ne' h5
  refine ⟨hqi x hx, ?_⟩
  rcases hx.1.eq_or_lt with h0' | h0'
  · rw [← h0', intervalIntegral.integral_same, zero_mul]
  have hx' := open_of_half hx h0'
  obtain ⟨c, hxc, hcω⟩ := exists_real_between hx.2
  have hc' : c ∈ halfSupport D.ω := ⟨h0'.le.trans hxc.le, hcω⟩
  have hBc : ContinuousAt (fun z => ∫ y in (0 : ℝ)..z, q y) x := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (f := q) (a := 0) (b := c)
      (μ := volume) (by
        rw [Set.uIcc_of_le hc'.1, integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hc'.1).1 (hqi c hc'))
    rw [Set.uIcc_of_le hc'.1] at h1
    exact h1.continuousAt (Icc_mem_nhds h0' hxc)
  have hRc : ContinuousAt (fun z => z * D.F z ^ (N - 2)) x :=
    (continuous_id.mul (D.F_continuous.pow _)).continuousAt
  by_contra hne'
  obtain ⟨a, b, hab, hsubab⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (inter_mem (hBc.ne_iff_eventually_ne hRc |>.1 hne') ((isOpen_openSupport D.ω).mem_nhds hx'))
  obtain ⟨t, ht, htc⟩ := exists_continuousAt h.strictMono.monotoneOn (hab.1.trans hab.2)
    fun t ht => (hsubab ht).2
  exact (hsubab ht).1 (hcont t (hsubab ht).2 htc)

/-- **p. 31** (Krishna), the derivation of (3.5) from revenue equivalence: a strictly increasing
symmetric equilibrium of the third-price auction with nonnegative bids equals `β^III` at every
`x ∈ [0, ω)`. Neither the differentiability nor the continuity of `β` is assumed, and `F` need not
be log-concave. -/
theorem thirdPrice_necessary (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (h : IsIncreasingEq (thirdPrice ι 0) D β) :
    Set.EqOn β (thirdPriceBid D (Fintype.card ι)) (halfSupport D.ω) := by
  set N := Fintype.card ι with hN
  have hz := zero_mem_half D.ω_pos
  have h0 : 0 ≤ β 0 := h.sold 0 hz
  have hmono := h.strictMono.monotoneOn
  have hhpos : ∀ t ∈ openSupport D.ω, 0 < highestPDF D (N - 2) t := fun t ht =>
    mul_pos (mul_pos (by exact_mod_cast (by omega : 0 < N - 2)) (pow_pos (D.F_pos ht.1) _))
      (D.f_pos_of_mem ht)
  -- the second differentiation, at points of continuity
  have hcont : ∀ t ∈ openSupport D.ω, ContinuousAt β t → β t = thirdPriceBid D N t := by
    intro t ht hβt
    have hnhds := (isOpen_openSupport D.ω).mem_nhds ht
    have hhc : ContinuousAt (highestPDF D (N - 2)) t :=
      ((highestDist D (N - 2) (by omega)).f_continuousOn).continuousAt hnhds
    have hqm : AEStronglyMeasurable (fun y => β y * highestPDF D (N - 2) y)
        (volume.restrict (openSupport D.ω)) :=
      (aemeasurable_restrict_of_monotoneOn (measurableSet_openSupport D.ω)
        (hmono.mono (openSupport_subset_half _))).aestronglyMeasurable.mul
        (measurable_highestPDF D _).aestronglyMeasurable
    have hB := intervalIntegral.integral_hasDerivAt_right
      (thirdPrice_first_derivative h3 h (openSupport_subset_half _ ht)).1 ⟨_, hnhds, hqm⟩
      (hβt.mul hhc)
    have hR := (hasDerivAt_id t).mul (hasDerivAt_F_pow D (N - 2) ht)
    have heq := hB.unique (hR.congr_of_eventuallyEq (by
      filter_upwards [hnhds] with z hz'
      exact (thirdPrice_first_derivative h3 h (openSupport_subset_half _ hz')).2))
    rw [thirdPriceBid_eq D h3 ht]
    have hp := hhpos t ht
    simp only [id_eq, one_mul] at heq
    field_simp
    linarith
  have hφ := thirdPriceBid_continuousOn D h3
  intro x hx
  rcases hx.1.eq_or_lt with h0' | h0'
  · -- at the value `0`
    rw [← h0', thirdPriceBid_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) h0
    obtain ⟨c, hc⟩ := openSupport_nonempty D.ω_pos
    have hpos : 0 < min ε c := lt_min hε hc.1
    have hm : min ε c ∈ openSupport D.ω :=
      ⟨hpos, (EReal.coe_le_coe_iff.2 (min_le_right _ _)).trans_lt hc.2⟩
    obtain ⟨hi, heq⟩ := thirdPrice_first_derivative h3 h (openSupport_subset_half _ hm)
    have h1 : ∫ y in (0 : ℝ)..(min ε c), β 0 * highestPDF D (N - 2) y ≤
        ∫ y in (0 : ℝ)..(min ε c), β y * highestPDF D (N - 2) y := by
      refine intervalIntegral.integral_mono_on hpos.le
        ((highestPDF_integrable D (by omega : 1 ≤ N - 2)).1.intervalIntegrable.const_mul _) hi
        fun y hy => mul_le_mul_of_nonneg_right ?_ (highestPDF_nonneg D _ y)
      exact hmono hz (half_of_le (openSupport_subset_half _ hm) hy.1 hy.2) hy.1
    have h2 : ∫ y in (0 : ℝ)..(min ε c), highestPDF D (N - 2) y = D.F (min ε c) ^ (N - 2) := by
      have := (highestDist D (N - 2) (by omega)).F_eq_integral (min ε c)
      rw [highestDist_F] at this
      exact this.symm
    rw [intervalIntegral.integral_const_mul, h2, heq] at h1
    have := le_of_mul_le_mul_right h1 (pow_pos (D.F_pos hpos) _)
    linarith [min_le_left ε c]
  have hx' := open_of_half hx h0'
  have hφx := hφ.continuousAt ((isOpen_openSupport D.ω).mem_nhds hx')
  rcases lt_trichotomy (β x) (thirdPriceBid D N x) with hlt | heq | hlt
  · obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
      (inter_mem (hφx.eventually (lt_mem_nhds hlt)) ((isOpen_openSupport D.ω).mem_nhds hx'))
    have hsub' : Set.Ioo a x ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo_right hab.2.le
    obtain ⟨t, ht, htc⟩ := exists_continuousAt hmono hab.1 fun t ht => (hsub (hsub' ht)).2
    have h1 := hsub (hsub' ht)
    have h2 := hmono (openSupport_subset_half _ h1.2) hx ht.2.le
    rw [hcont t h1.2 htc] at h2
    exact absurd h1.1 (not_lt.2 h2)
  · exact heq
  · obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
      (inter_mem (hφx.eventually (gt_mem_nhds hlt)) ((isOpen_openSupport D.ω).mem_nhds hx'))
    have hsub' : Set.Ioo x b ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo_left hab.1.le
    obtain ⟨t, ht, htc⟩ := exists_continuousAt hmono hab.2 fun t ht => (hsub (hsub' ht)).2
    have h1 := hsub (hsub' ht)
    have h2 := hmono hx (openSupport_subset_half _ h1.2) ht.1.le
    rw [hcont t h1.2 htc] at h2
    exact absurd h1.1 (not_lt.2 h2)

/-- **Proposition 3.2**, uniqueness: if `F` is log-concave, the strictly increasing symmetric
equilibria of the third-price auction with nonnegative bids are exactly the strategies that equal
`β^III` on `[0, ω)`. -/
theorem proposition_3_2_unique (h3 : 3 ≤ Fintype.card ι) (D : ValueDist) (hD : LogConcaveCDF D)
    (β : ℝ → ℝ) : IsIncreasingEq (thirdPrice ι 0) D β ↔
      Set.EqOn β (thirdPriceBid D (Fintype.card ι)) (halfSupport D.ω) :=
  ⟨thirdPrice_necessary h3, fun h =>
    (proposition_3_2 h3 D hD).2.congr (thirdPrice_isMeasurable 0) h.symm⟩

/-- **p. 32** (Krishna): "this derivation is valid only if `β^III` is increasing". The exact
condition for the existence of a strictly increasing symmetric equilibrium with nonnegative bids is
that `x + F(x) / ((N-2) f(x))` is strictly increasing on `(0, ω)`. Log-concavity of `F` is
sufficient for all `N`, but it is not what the argument needs. -/
theorem proposition_3_2_iff (h3 : 3 ≤ Fintype.card ι) (D : ValueDist) :
    (∃ β, IsIncreasingEq (thirdPrice ι 0) D β) ↔
      StrictMonoOn (thirdPriceBid D (Fintype.card ι)) (openSupport D.ω) :=
  ⟨fun ⟨_, h⟩ => (h.strictMono.congr (thirdPrice_necessary h3 h)).mono (openSupport_subset_half _),
    fun h => ⟨_, proposition_3_2_of_strictMono h3 D h⟩⟩

/-! ### Comparison and examples -/

/-- **p. 32** (Krishna): `β^I(x) < β^II(x) = x < β^III(x)`, for every `x ∈ (0, ω)`. The strategies
are equilibria of the first-, second- and third-price auctions if `F` is log-concave; the
inequalities do not need this. At `x = 0` all three bids are `0`. -/
theorem claim_3_ranking (D : ValueDist) {N : ℕ} (hN : 3 ≤ N) :
    (∀ x ∈ openSupport D.ω, firstPriceBid D N x < x ∧ x < thirdPriceBid D N x) ∧
      firstPriceBid D N 0 = 0 ∧ thirdPriceBid D N 0 = 0 :=
  ⟨fun _ hx => ⟨(firstPriceBid_mem_Ioo D (by omega) hx.1).2, thirdPriceBid_gt D hN hx⟩,
    firstPriceBid_of_nonpos D (by omega) le_rfl, thirdPriceBid_zero D N⟩

/-- `β^III` is undominated: the equilibrium of the third-price auction does not use dominated
bids. -/
theorem thirdPriceBid_undominated (h3 : 3 ≤ Fintype.card ι) (D : ValueDist)
    (S : SignalStructure fun _ : ι => ℝ) (i : ι) :
    ((thirdPrice ι 0).game S).IsUndominated i (thirdPriceBid D (Fintype.card ι)) :=
  claim_3_f h3 S i
    (fun x hx => le_add_of_nonneg_right (div_nonneg (D.F_nonneg x)
      (mul_nonneg (Nat.cast_nonneg _) (D.f_nonneg x))))
    fun x hx => by rw [thirdPriceBid, D.F_eq_zero hx, zero_div, add_zero]

/-- Uniform values: `F` is log-concave and `β^III(x) = (N-1)/(N-2) x` for `x ∈ [0, 1)`. -/
theorem example_thirdPrice_uniform (h3 : 3 ≤ Fintype.card ι) :
    LogConcaveCDF (uniformDist 1 one_pos) ∧
      (∀ x ∈ Set.Ico (0 : ℝ) 1, thirdPriceBid (uniformDist 1 one_pos) (Fintype.card ι) x =
        ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι - 2) * x) ∧
      IsSymmetricEqBelow (thirdPrice ι 0) (uniformDist 1 one_pos) fun x =>
        ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι - 2) * x := by
  have hF : ∀ x ∈ Set.Ioo (0 : ℝ) 1, (uniformDist 1 one_pos).F x = x := fun x hx => by
    rw [uniformDist_F one_pos ⟨hx.1.le, hx.2.le⟩, div_one]
  have hf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, (uniformDist 1 one_pos).f x = 1 := fun x hx => by
    rw [uniformDist_f one_pos hx, div_one]
  have hlog : LogConcaveCDF (uniformDist 1 one_pos) := by
    rw [logConcave_iff, uniformDist_ω, openSupport_coe]
    intro x hx y hy hxy
    simp only [hF x hx, hF y hy, hf x hx, hf y hy, div_one]
    exact hxy
  have hN : (0 : ℝ) < (Fintype.card ι : ℝ) - 2 := by
    have : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h3
    linarith
  have hc : ((Fintype.card ι - 2 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hbid : ∀ x ∈ Set.Ico (0 : ℝ) 1, thirdPriceBid (uniformDist 1 one_pos) (Fintype.card ι) x =
      ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι - 2) * x := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · rw [← h, thirdPriceBid_zero, mul_zero]
    · rw [thirdPriceBid, hF x ⟨h, hx.2⟩, hf x ⟨h, hx.2⟩, hc]
      field_simp
      ring
  refine ⟨hlog, hbid, ?_⟩
  refine ((proposition_3_2 h3 _ hlog).2.congr (thirdPrice_isMeasurable 0) fun x hx => ?_).isEq
  rw [uniformDist_ω, halfSupport_coe] at hx
  exact hbid x hx

/-- Exponential values: `F` is log-concave and `β^III(x) = x + (exp(a x) - 1) / ((N-2) a)` for
`x ≥ 0`, an equilibrium with unbounded bids at all values. -/
theorem example_thirdPrice_exponential (h3 : 3 ≤ Fintype.card ι) {a : ℝ} (ha : 0 < a) :
    LogConcaveCDF (expDist a ha) ∧
      (thirdPrice ι 0).IsSymmetricEq (expDist a ha) fun x =>
        x + (Real.exp (a * x) - 1) / (((Fintype.card ι - 2 : ℕ) : ℝ) * a) := by
  have hr : ∀ x : ℝ, 0 < x → (expDist a ha).F x / (expDist a ha).f x =
      (Real.exp (a * x) - 1) / a := fun x hx => by
    rw [expDist_F ha hx.le, expDist_f ha hx, Real.exp_neg]
    have := Real.exp_pos (a * x)
    field_simp
  have hlog : LogConcaveCDF (expDist a ha) := by
    rw [logConcave_iff, expDist_ω, openSupport_top]
    intro x hx y hy hxy
    simp only [hr x hx, hr y hy]
    exact div_le_div_of_nonneg_right (sub_le_sub_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hxy ha.le)) 1) ha.le
  refine ⟨hlog, ?_⟩
  rw [← symmetricEqBelow_iff_of_top (expDist_ω a ha)]
  refine ((proposition_3_2 h3 _ hlog).2.congr (thirdPrice_isMeasurable 0) fun x hx => ?_).isEq
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, thirdPriceBid_zero]; simp
  · rw [thirdPriceBid, mul_comm _ ((expDist a ha).f x), ← div_div, hr x h, div_div,
      mul_comm a ((Fintype.card ι - 2 : ℕ) : ℝ)]

end Krishna.RevenueEquivalence
