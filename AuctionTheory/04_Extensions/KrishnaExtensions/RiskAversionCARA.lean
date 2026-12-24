/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.RiskAversionRevenue

/-!
# Constant absolute risk aversion

Krishna, *Auction Theory*, Example 4.2 (pp. 40-41).

With `u(z) = 1 - e^{-αz}` the bidder who wins the second-price auction with the bid `z` faces the
price gamble `Y₁` given `Y₁ < z`. The sure price `ρ` that he regards as equivalent, equation (4.7),
does not depend on his value (`equation_4_7`). The strategy `ρ` is the equilibrium of the
first-price auction (`example_4_2`), and the equilibrium expected utilities in the two auctions are
equal (`example_4_2_utility`).

The book calls `ρ` a risk premium. It is the certainty equivalent of the price; the risk premium in
the usual sense is `ρ(z) - E[Y₁ | Y₁ < z]`, which is positive (`example_4_2_premium`).
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues
  Krishna.RevenueEquivalence

/-! ### The utility function -/

/-- **Example 4.2** (Krishna, p. 40): the CARA utility function `u(z) = 1 - e^{-αz}`. -/
noncomputable def caraUtility (α z : ℝ) : ℝ := 1 - Real.exp (-α * z)

theorem caraUtility_deriv (α z : ℝ) :
    HasDerivAt (caraUtility α) (α * Real.exp (-α * z)) z ∧
      HasDerivAt (fun z => α * Real.exp (-α * z)) (-(α ^ 2 * Real.exp (-α * z))) z := by
  have h : HasDerivAt (fun z => Real.exp (-α * z)) (Real.exp (-α * z) * (-α * 1)) z :=
    ((hasDerivAt_id z).const_mul (-α)).exp
  exact ⟨(h.const_sub 1).congr_deriv (by ring), (h.const_mul α).congr_deriv (by ring)⟩

theorem caraUtility_continuous (α : ℝ) : Continuous (caraUtility α) := by
  unfold caraUtility; fun_prop

theorem caraUtility_strictMono {α : ℝ} (h : 0 < α) : StrictMono (caraUtility α) := fun a b hab =>
  sub_lt_sub_left (Real.exp_lt_exp.2 (by nlinarith)) 1

/-- The CARA utility functions satisfy the assumptions of §4.1. -/
theorem isRiskAverse_cara {α : ℝ} (h : 0 < α) : IsRiskAverse (caraUtility α) :=
  isRiskAverse_of_deriv (by simp [caraUtility]) (caraUtility_continuous α).continuousOn
    (fun z _ => (caraUtility_deriv α z).1) (fun z _ => mul_pos h (Real.exp_pos _))
    (fun z _ => (caraUtility_deriv α z).2)
    (fun z _ => neg_neg_of_pos (mul_pos (pow_pos h 2) (Real.exp_pos _)))
    ((caraUtility_strictMono h).strictMonoOn _)

/-- **Example 4.2** (Krishna, p. 40): `α` is the coefficient of absolute risk aversion
`-u''(z) / u'(z)`. -/
theorem example_4_2_coefficient {α : ℝ} (h : 0 < α) (z : ℝ) :
    -deriv (deriv (caraUtility α)) z / deriv (caraUtility α) z = α := by
  have h1 : deriv (caraUtility α) = fun z => α * Real.exp (-α * z) :=
    funext fun z => (caraUtility_deriv α z).1.deriv
  rw [h1, (caraUtility_deriv α z).2.deriv]
  have := (Real.exp_pos (-α * z)).ne'
  field_simp

theorem caraUtility_sub (α x y : ℝ) :
    caraUtility α (x - y) = 1 - Real.exp (-α * x) * Real.exp (α * y) := by
  rw [caraUtility, ← Real.exp_add]; congr 2; ring

/-! ### The price gamble -/

/-- The sure price that a CARA bidder regards as equivalent to the price gamble `Y` given `Y < z`,
where `Y` has the distribution `H`: `ρ(z) = (1/α) log E[e^{αY} | Y < z]`. -/
noncomputable def gamblePrice (α : ℝ) (H : ValueDist) (z : ℝ) : ℝ :=
  α⁻¹ * Real.log (H.condBelow (fun y => Real.exp (α * y)) z)

theorem cara_integrable (H : ValueDist) {φ : ℝ → ℝ} (hφ : Continuous φ) (a b : ℝ) :
    IntervalIntegrable (fun y => φ y * H.f y) volume a b :=
  (H.f_int.intervalIntegrable).continuousOn_mul hφ.continuousOn

/-- Bounds for the exponential moment over an interval. -/
theorem cara_moment_bounds {α : ℝ} (h : 0 < α) (H : ValueDist) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ∈ closedSupport H.ω) (hab : a < b) :
    Real.exp (α * a) * (H.F b - H.F a) < ∫ y in a..b, Real.exp (α * y) * H.f y ∧
      ∫ y in a..b, Real.exp (α * y) * H.f y < Real.exp (α * b) * (H.F b - H.F a) := by
  have hc : Continuous fun y => Real.exp (α * y) := by fun_prop
  have hf : ∀ y ∈ Set.Ioo a b, 0 < H.f y := fun y hy =>
    H.f_pos_of_mem ⟨ha.trans_lt hy.1, (EReal.coe_lt_coe_iff.2 hy.2).trans_le hb.2⟩
  have hi := cara_integrable H hc a b
  have hk := fun k => cara_integrable H (continuous_const (y := k)) a b
  constructor
  · rw [H.F_sub_F, ← intervalIntegral.integral_const_mul, ← sub_pos,
      ← intervalIntegral.integral_sub hi (hk _)]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hi.sub (hk _)) (fun y hy => ?_) hab
    rw [← sub_mul]
    exact mul_pos (sub_pos.2 (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hy.1 h))) (hf y hy)
  · rw [H.F_sub_F, ← intervalIntegral.integral_const_mul, ← sub_pos,
      ← intervalIntegral.integral_sub (hk _) hi]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ((hk _).sub hi) (fun y hy => ?_) hab
    rw [← sub_mul]
    exact mul_pos (sub_pos.2 (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hy.2 h))) (hf y hy)

/-- `1 < E[e^{αY} | Y < z] < e^{αz}`, and the conditional moment increases with `z`. -/
theorem cara_condBelow_strictMono {α : ℝ} (h : 0 < α) (H : ValueDist) {a b : ℝ} (ha : 0 < a)
    (hb : b ∈ closedSupport H.ω) (hab : a < b) :
    1 < H.condBelow (fun y => Real.exp (α * y)) a ∧
      H.condBelow (fun y => Real.exp (α * y)) a < H.condBelow (fun y => Real.exp (α * y)) b := by
  have ha' : a ∈ closedSupport H.ω := utilityEq_mem_of_le hb ha.le hab.le
  have hFa := H.F_pos ha
  have hFb := H.F_pos (ha.trans hab)
  have hc : Continuous fun y => Real.exp (α * y) := by fun_prop
  obtain ⟨h1, h2⟩ := cara_moment_bounds h H le_rfl ha' ha
  obtain ⟨h3, -⟩ := cara_moment_bounds h H ha.le hb hab
  rw [H.F_zero, sub_zero] at h1 h2
  rw [mul_zero, Real.exp_zero, one_mul] at h1
  have h4 : ∫ y in (0 : ℝ)..b, Real.exp (α * y) * H.f y =
      (∫ y in (0 : ℝ)..a, Real.exp (α * y) * H.f y) + ∫ y in a..b, Real.exp (α * y) * H.f y :=
    (intervalIntegral.integral_add_adjacent_intervals (cara_integrable H hc _ _)
      (cara_integrable H hc _ _)).symm
  unfold ValueDist.condBelow
  constructor
  · rw [one_div_mul_eq_div, one_lt_div hFa]
    exact h1
  · rw [one_div_mul_eq_div, one_div_mul_eq_div, div_lt_div_iff₀ hFa hFb, h4]
    have h5 := sub_pos.2 (H.F_strictMonoOn ha' hb hab)
    nlinarith [mul_lt_mul_of_pos_right h2 h5, mul_lt_mul_of_pos_right h3 hFa]

theorem cara_condBelow_pos (α : ℝ) (H : ValueDist) {z : ℝ} (hz : 0 < z) :
    0 < H.condBelow (fun y => Real.exp (α * y)) z := by
  have := H.isProbabilityMeasure_law
  have hF := H.F_pos hz
  refine mul_pos (one_div_pos.2 hF) ?_
  have hm : 0 < min 1 (Real.exp (α * z)) := lt_min one_pos (Real.exp_pos _)
  refine (mul_pos hm hF).trans_le ?_
  rw [H.F_eq_integral, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hz.le (cara_integrable H continuous_const _ _)
    (cara_integrable H (by fun_prop) _ _) fun y hy => ?_
  refine mul_le_mul_of_nonneg_right ?_ (H.f_nonneg y)
  rcases le_total 0 α with h | h
  · exact (min_le_left _ _).trans (Real.one_le_exp (mul_nonneg h hy.1))
  · exact (min_le_right _ _).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hy.2 h))

/-- **(4.7)** (Krishna, p. 41): `u(x - ρ) = E[u(x - Y₁) | Y₁ < z]`. For CARA utility the solution
`ρ` exists, is unique, and is the same for all values `x`. Here `H` is any distribution of the
price; the book has the distribution of the highest of `N - 1` values. -/
theorem equation_4_7 {α : ℝ} (h : 0 < α) (H : ValueDist) {z : ℝ} (hz : 0 < z) (x r : ℝ) :
    caraUtility α (x - r) =
        ∫ y, caraUtility α (x - y) ∂(ProbabilityTheory.cond H.law (Set.Iio z)) ↔
      r = gamblePrice α H z := by
  have hF := (H.F_pos hz).ne'
  have hc : Continuous fun y => Real.exp (α * y) := by fun_prop
  have hC := cara_condBelow_pos α H hz
  have h1 : H.condBelow (fun y => caraUtility α (x - y)) z =
      1 - Real.exp (-α * x) * H.condBelow (fun y => Real.exp (α * y)) z := by
    unfold ValueDist.condBelow
    have : ∀ y, caraUtility α (x - y) * H.f y =
        H.f y - Real.exp (-α * x) * (Real.exp (α * y) * H.f y) := fun y => by
      rw [caraUtility_sub]; ring
    simp only [this]
    rw [intervalIntegral.integral_sub H.f_int.intervalIntegrable
      ((cara_integrable H hc _ _).const_mul _), intervalIntegral.integral_const_mul,
      ← H.F_eq_integral]
    field_simp
  rw [← H.condBelow_eq_cond _ hz.le, h1, caraUtility_sub, gamblePrice, sub_right_inj,
    mul_right_inj' (Real.exp_pos _).ne', eq_inv_mul_iff_mul_eq₀ h.ne']
  constructor
  · intro e
    rw [← e, Real.log_exp]
  · intro e
    rw [e, Real.exp_log hC]

theorem gamblePrice_zero (α : ℝ) (H : ValueDist) : gamblePrice α H 0 = 0 := by
  simp [gamblePrice, ValueDist.condBelow]

theorem gamblePrice_strictMonoOn {α : ℝ} (h : 0 < α) (H : ValueDist) :
    StrictMonoOn (gamblePrice α H) (closedSupport H.ω) := by
  have hpos : ∀ {a b : ℝ}, 0 < a → b ∈ closedSupport H.ω → a < b →
      0 < gamblePrice α H a ∧ gamblePrice α H a < gamblePrice α H b := fun {a b} ha hb hab => by
    obtain ⟨h1, h2⟩ := cara_condBelow_strictMono h H ha hb hab
    exact ⟨mul_pos (inv_pos.2 h) (Real.log_pos h1),
      mul_lt_mul_of_pos_left (Real.log_lt_log (by linarith) h2) (inv_pos.2 h)⟩
  intro a ha b hb hab
  rcases ha.1.eq_or_lt with h0 | h0
  · rw [← h0, gamblePrice_zero]
    have hb0 : 0 < b := by rw [h0]; exact hab
    obtain ⟨h1, h2⟩ := hpos (half_pos hb0) hb (half_lt_self hb0)
    exact h1.trans h2
  · exact (hpos h0 hb hab).2

/-! ### The two auctions -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **p. 41** (Krishna): in the second-price auction in which the others bid their values, the
expected utility of a bidder with value `x` who bids `z ∈ [0, ω]` is `∫₀ᶻ u(x - y) g(y) dy`, that is
`G(z) E[u(x - Y₁) | Y₁ < z]`, for any increasing `u`. -/
theorem secondPrice_utility_interim [Nontrivial ι] {u : ℝ → ℝ} (h0 : u 0 = 0) (hu : StrictMono u)
    (D : ValueDist) (hN : 1 ≤ Fintype.card ι - 1) (i : ι) (x : ℝ) {z : ℝ}
    (hz : z ∈ closedSupport D.ω) :
    (utilityGame (secondPrice ι 0) u (iidSignals ι D)).interim (fun _ y => y) i x z =
        ∫ y in (0 : ℝ)..z, u (x - y) * highestPDF D (Fintype.card ι - 1) y ∧
      (utilityGame (secondPrice ι 0) u (iidSignals ι D)).interim (fun _ y => y) i x z =
        D.F z ^ (Fintype.card ι - 1) * ∫ y, u (x - y)
          ∂(ProbabilityTheory.cond (highestDist D (Fintype.card ι - 1) hN).law (Set.Iio z)) := by
  have := D.isProbabilityMeasure_law
  have hm := hu.monotone.measurable
  have e1 : (utilityGame (secondPrice ι 0) u (iidSignals ι D)).interim (fun _ y => y) i x z =
      ∫ y in (0 : ℝ)..z, u (x - y) * highestPDF D (Fintype.card ι - 1) y := by
    have h1 := interim_eq_interimUtility (μ := fun _ : ι => D.law) (β := fun _ y => y)
      (secondPrice_isMeasurable (ι := ι) 0) hm (fun _ => aemeasurable_id) i x z
    refine h1.trans ?_
    simp only [interimUtility, secondPrice_expUtility h0, highestRival_update]
    rw [integral_winProb_mul (β := fun y => y) (fun _ _ _ _ h => h) i hz hz.1
      (ψ := fun t => u (x - max 0 t)) (hm.comp (by fun_prop))]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hz.1] at hy
    simp only [max_eq_right hy.1]
  refine ⟨e1, e1.trans ?_⟩
  rw [← ValueDist.condBelow_eq_cond _ _ hz.1, ValueDist.condBelow, highestDist_F]
  rcases hz.1.eq_or_lt with h | h
  · rw [← h]; simp
  · rw [← mul_assoc, mul_one_div_cancel (pow_pos (D.F_pos h) _).ne', one_mul]; rfl

/-- **p. 41** (Krishna): `x ∈ argmax_z G(z) E[u(x - Y₁) | Y₁ < z]`. -/
theorem example_4_2_argmax {u : ℝ → ℝ} (hu : IsUtility u) (hc : Continuous u) (H : ValueDist)
    (x z : ℝ) : ∫ y in (0 : ℝ)..z, u (x - y) * H.f y ≤ ∫ y in (0 : ℝ)..x, u (x - y) * H.f y := by
  have hi := fun a b => cara_integrable H (φ := fun y => u (x - y)) (by fun_prop) a b
  rw [← sub_nonneg, intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]
  rcases le_total z x with h | h
  · exact intervalIntegral.integral_nonneg h fun y hy =>
      mul_nonneg (hu.nonneg (sub_nonneg.2 hy.2)) (H.f_nonneg y)
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg h fun y hy =>
      neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg ?_ (H.f_nonneg y))
    rw [← hu.zero]
    exact hu.strictMono.monotone (sub_nonpos.2 hy.1)

omit [DecidableEq ι] in
/-- The rewriting of the maximand with (4.7) on p. 41:
`G(z) E[u(x - Y₁) | Y₁ < z] = G(z) u(x - ρ(z))`. -/
theorem example_4_2_rewrite {α : ℝ} (h : 0 < α) (D : ValueDist) (hN : 1 ≤ Fintype.card ι - 1)
    (x : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    D.F z ^ (Fintype.card ι - 1) *
        caraUtility α (x - gamblePrice α (highestDist D (Fintype.card ι - 1) hN) z) =
      ∫ y in (0 : ℝ)..z, caraUtility α (x - y) * highestPDF D (Fintype.card ι - 1) y := by
  rcases hz.eq_or_lt with h0 | h0
  · rw [← h0, D.F_zero, zero_pow (by omega), intervalIntegral.integral_same, zero_mul]
  · rw [(equation_4_7 h _ h0 x _).2 rfl, ← ValueDist.condBelow_eq_cond _ _ hz, ValueDist.condBelow,
      highestDist_F, ← mul_assoc, mul_one_div_cancel (pow_pos (D.F_pos h0) _).ne', one_mul]
    rfl

/-- **Example 4.2** (Krishna, p. 41). For bidders with CARA utility the strategy `ρ` of (4.7), the
sure equivalent of the price gamble in the second-price auction, is an equilibrium of the
first-price auction, and it is the only increasing symmetric equilibrium. -/
theorem example_4_2 [Nontrivial ι] {α : ℝ} (h : 0 < α) (D : ValueDist)
    (hN : 1 ≤ Fintype.card ι - 1) :
    IsUtilityEq ι (caraUtility α) D (gamblePrice α (highestDist D (Fintype.card ι - 1) hN)) ∧
      ∀ γ, IsUtilityEq ι (caraUtility α) D γ → ∀ x ∈ closedSupport D.ω,
        γ x = gamblePrice α (highestDist D (Fintype.card ι - 1) hN) x := by
  set H := highestDist D (Fintype.card ι - 1) hN with hH
  have hu := (isRiskAverse_cara h).isUtility
  have hmono : StrictMonoOn (gamblePrice α H) (closedSupport D.ω) := gamblePrice_strictMonoOn h H
  have h0 := gamblePrice_zero α H
  have hic : ∀ x ∈ closedSupport D.ω, ∀ z ∈ closedSupport D.ω,
      D.F z ^ (Fintype.card ι - 1) * caraUtility α (x - gamblePrice α H z) ≤
        D.F x ^ (Fintype.card ι - 1) * caraUtility α (x - gamblePrice α H x) := by
    intro x hx z hz
    rw [hH, example_4_2_rewrite h D hN x hz.1, example_4_2_rewrite h D hN x hx.1]
    exact example_4_2_argmax hu (caraUtility_continuous α) H x z
  have hnn : ∀ x ∈ closedSupport D.ω, 0 ≤ gamblePrice α H x := fun x hx =>
    h0.symm.trans_le (hmono.monotoneOn (utilityEq_mem_zero D) hx hx.1)
  have e := isUtilityEq_of_condition hu hmono h0 (condition_continuousOn hu hic hnn h0) hic
  exact ⟨e, fun γ hγ x hx => utilityEq_unique hu (fun z _ => (caraUtility_deriv α z).1)
    (fun z _ => mul_pos h (Real.exp_pos _)) hγ e hx⟩

/-- **Example 4.2** (Krishna, p. 41), the last conclusion: at every value `x` a CARA bidder has the
same equilibrium expected utility in the first-price auction, in any increasing symmetric
equilibrium `γ`, as in the second-price auction. -/
theorem example_4_2_utility [Nontrivial ι] {α : ℝ} (h : 0 < α) {D : ValueDist} {γ : ℝ → ℝ}
    (hγ : IsUtilityEq ι (caraUtility α) D γ) (i : ι) {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    (utilityGame (firstPrice ι 0) (caraUtility α) (iidSignals ι D)).interim (fun _ => γ) i x
        (γ x) =
      (utilityGame (secondPrice ι 0) (caraUtility α) (iidSignals ι D)).interim (fun _ y => y) i x
        x := by
  have hN : 1 ≤ Fintype.card ι - 1 := by have := Fintype.one_lt_card (α := ι); omega
  have hu := (isRiskAverse_cara h).isUtility
  rw [(equation_4_1 hu hγ hx hx).1 i, (example_4_2 h D hN).2 γ hγ x hx,
    example_4_2_rewrite h D hN x hx.1,
    (secondPrice_utility_interim hu.zero hu.strictMono D hN i x hx).1]

omit [DecidableEq ι] in
/-- **Example 4.2** (Krishna, p. 41), on the term "risk premium". The amount `ρ(z)` exceeds the
expected price `E[Y₁ | Y₁ < z]`, which is the risk-neutral bid `β(z)`. The difference is what a
winning bidder would pay to remove the uncertainty. -/
theorem example_4_2_premium [Nontrivial ι] {α : ℝ} (h : 0 < α) (D : ValueDist)
    (hN : 1 ≤ Fintype.card ι - 1) {z : ℝ} (hz : z ∈ closedSupport D.ω) (hz0 : 0 < z) :
    ∫ y, y ∂(ProbabilityTheory.cond (highestDist D (Fintype.card ι - 1) hN).law (Set.Iio z)) <
      gamblePrice α (highestDist D (Fintype.card ι - 1) hN) z := by
  classical
  have h1 := claim_4_1_d (isRiskAverse_cara h) (example_4_2 (ι := ι) h D hN).1 hz hz0
  rwa [firstPriceBid_eq_condMean D hN, ValueDist.condMeanBelow_eq_cond _ hz.1] at h1

end Krishna.Extensions
