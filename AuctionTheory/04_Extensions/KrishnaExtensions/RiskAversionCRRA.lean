/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.RiskAversionRevenue
import KrishnaFoundations.StochasticOrderExamples
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Constant relative risk aversion

Krishna, *Auction Theory*, Example 4.1 (p. 40) and Problem 4.1 (p. 58).

With `u(z) = z^α`, `0 < α < 1`, the equilibrium of the first-price auction between bidders with
values from `F` is the risk-neutral equilibrium for values from `F_α = F^{1/α}` (`powDist`). The
book treats two bidders; `example_4_1_general` holds for any number `N ≥ 2`, with the same `F_α`.
Problem 4.1 is the uniform distribution with `α = 1/2`: the unique increasing symmetric equilibrium
is `γ(x) = 2x/3`.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist
  Krishna.PrivateValues Krishna.RevenueEquivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The utility function -/

/-- **Example 4.1** (Krishna, p. 40): the CRRA utility function `u(z) = z^α` for `z ≥ 0`. A loss
`z < 0`, which can occur only out of equilibrium, has utility `z`. -/
noncomputable def crraUtility (α : ℝ) : ℝ → ℝ := lossExtension fun z => z ^ α

theorem crraUtility_of_nonneg (α : ℝ) {z : ℝ} (hz : 0 ≤ z) : crraUtility α z = z ^ α :=
  lossExtension_of_nonneg _ hz

/-- The first two derivatives of the CRRA utility function. -/
theorem crraUtility_deriv (α : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (crraUtility α) (α * z ^ (α - 1)) z ∧
      HasDerivAt (fun z => α * z ^ (α - 1)) (α * ((α - 1) * z ^ (α - 1 - 1))) z := by
  refine ⟨?_, (Real.hasDerivAt_rpow_const (Or.inl hz.ne')).const_mul α⟩
  refine (Real.hasDerivAt_rpow_const (Or.inl hz.ne')).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hz] with t ht
  exact crraUtility_of_nonneg α (le_of_lt ht)

/-- The CRRA utility functions with `0 < α < 1` satisfy the assumptions of §4.1. The marginal
utility at `0` is infinite. -/
theorem isRiskAverse_crra {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : IsRiskAverse (crraUtility α) := by
  have hz : (0 : ℝ) ^ α = 0 := Real.zero_rpow h0.ne'
  refine isRiskAverse_of_deriv (by rw [crraUtility_of_nonneg α le_rfl, hz])
    ((Real.continuous_rpow_const h0.le).continuousOn.congr
      fun z hz => crraUtility_of_nonneg α hz)
    (fun z hz => (crraUtility_deriv α hz).1) (fun z hz => mul_pos h0 (Real.rpow_pos_of_pos hz _))
    (fun z hz => (crraUtility_deriv α hz).2) (fun z hz => ?_) (lossExtension_loss hz)
  exact mul_neg_of_pos_of_neg h0
    (mul_neg_of_neg_of_pos (by linarith) (Real.rpow_pos_of_pos hz _))

/-- **Example 4.1** (Krishna, p. 40): the coefficient of relative risk aversion `-z u''(z) / u'(z)`
of `u(z) = z^α` is `1 - α`. -/
theorem example_4_1_coefficient {α : ℝ} (h0 : 0 < α) {z : ℝ} (hz : 0 < z) :
    -z * deriv (deriv (crraUtility α)) z / deriv (crraUtility α) z = 1 - α := by
  have h1 : deriv (crraUtility α) =ᶠ[𝓝 z] fun z => α * z ^ (α - 1) := by
    filter_upwards [Ioi_mem_nhds hz] with t ht using (crraUtility_deriv α ht).1.deriv
  rw [h1.deriv_eq, (crraUtility_deriv α hz).2.deriv, h1.eq_of_nhds]
  have h2 := (Real.rpow_pos_of_pos hz (α - 1)).ne'
  rw [Real.rpow_sub_one hz.ne' (α - 1)]
  field_simp
  ring

/-! ### The distribution `F^{1/α}` -/

/-- **p. 40** (Krishna): for `a > 0`, `F^a` is a distribution function with the same support as `F`.
The book takes `a = 1/α`. -/
noncomputable def powDist (D : ValueDist) (a : ℝ) (ha : 0 < a) : ValueDist :=
  ValueDist.ofCDF D.ω D.ω_pos (fun x => D.F x ^ a) (fun x => a * D.F x ^ (a - 1) * D.f x)
    (fun x hx => by
      refine ((D.hasDerivAt_F hx).rpow_const (Or.inl (D.F_pos hx.1).ne')).congr_deriv ?_
      ring)
    (fun x hx => mul_pos (mul_pos ha (Real.rpow_pos_of_pos (D.F_pos hx.1) _)) (D.f_pos_of_mem hx))
    ((continuousOn_const.mul (D.F_continuous.continuousOn.rpow_const
      fun x hx => Or.inl (D.F_pos hx.1).ne')).mul D.f_cont)
    (by
      have := D.F_tendsto_zero.rpow_const (p := a) (Or.inr ha.le)
      rwa [Real.zero_rpow ha.ne'] at this)
    (by
      have := D.F_tendsto_upperEnd.rpow_const (p := a) (Or.inr ha.le)
      rwa [Real.one_rpow] at this)

theorem powDist_ω (D : ValueDist) {a : ℝ} (ha : 0 < a) : (powDist D a ha).ω = D.ω := rfl

theorem powDist_F (D : ValueDist) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (powDist D a ha).F x = D.F x ^ a := by
  rcases le_or_gt x 0 with h | h
  · rw [ValueDist.F_eq_zero _ h, D.F_eq_zero h, Real.zero_rpow ha.ne']
  rcases lt_or_ge (x : EReal) D.ω with h' | h'
  · exact ValueDist.ofCDF_F _ _ _ _ _ ⟨h, h'⟩
  · rw [ValueDist.F_eq_one (powDist D a ha) h', D.F_eq_one h', Real.one_rpow]

theorem powDist_f (D : ValueDist) {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    (powDist D a ha).f x = a * D.F x ^ (a - 1) * D.f x :=
  ValueDist.ofCDF_f _ _ _ _ _ hx

/-- **p. 40** (Krishna): `F_α ≤ F`, for `a = 1/α ≥ 1`. -/
theorem powDist_F_le (D : ValueDist) {a : ℝ} (ha : 1 ≤ a) (x : ℝ) :
    (powDist D a (one_pos.trans_le ha)).F x ≤ D.F x := by
  rw [powDist_F]
  rcases (D.F_nonneg x).eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith)]
  · simpa using Real.rpow_le_rpow_of_exponent_ge h (D.F_le_one x) ha

/-- The property of `F_α` that makes the bids higher. The inequality `F_α ≤ F` that the book quotes
is weaker, and is not sufficient for this in general (`dominance_not_higher_bids`): `F_α` has
the higher reverse hazard rate, `f_α / F_α = (1/α) f / F`, and so `F_α(y) / F_α(x) ≤ F(y) / F(x)`
for `y ≤ x`. -/
theorem powDist_reverse_hazard (D : ValueDist) {a : ℝ} (ha : 0 < a) {x : ℝ}
    (hx : x ∈ openSupport D.ω) :
    (powDist D a ha).f x / (powDist D a ha).F x = a * (D.f x / D.F x) := by
  have h := D.F_pos hx.1
  have h1 := (Real.rpow_pos_of_pos h a).ne'
  rw [powDist_F, powDist_f D ha hx, Real.rpow_sub_one h.ne']
  field_simp

/-- First-order dominance alone does not raise the bids of the first-price auction: there are values
on `[0, 1]` with a distribution function below that of the uniform distribution, for which the
risk-neutral equilibrium bid of two bidders is lower at some value. So "since `F_α ≤ F`" (p. 40) is
not a complete reason for the higher revenue. -/
theorem dominance_not_higher_bids : ∃ E : ValueDist, E.ω = (uniformDist 1 one_pos).ω ∧
    (∀ x, E.F x ≤ (uniformDist 1 one_pos).F x) ∧
    firstPriceBid E 2 (1 / 4) < firstPriceBid (uniformDist 1 one_pos) 2 (1 / 4) := by
  obtain ⟨h1, -, h2, -⟩ := figure_B_2_strict_hazard
  refine ⟨hazardOnlyDist, h1, h2, ?_⟩
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 4), hazardOnlyDist.F t = 1 - (1 - t) * (1 + t ^ 2 / 2) :=
    fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      exact ofUnitCDF_F ⟨ht.1, ht.2.trans (by norm_num)⟩
  have hU : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 4), (uniformDist 1 one_pos).F t = t := fun t ht => by
    rw [Set.uIcc_of_le (by norm_num)] at ht
    rw [uniformDist_F one_pos ⟨ht.1, ht.2.trans (by norm_num)⟩, div_one]
  have e1 : ∫ t in (0 : ℝ)..1 / 4, hazardOnlyDist.F t = 179 / 6144 := by
    rw [intervalIntegral.integral_congr hF]
    have : ∀ t : ℝ, 1 - (1 - t) * (1 + t ^ 2 / 2) = t - 1 / 2 * t ^ 2 + 1 / 2 * t ^ 3 :=
      fun t => by ring
    simp only [this]
    rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow, integral_pow]
    norm_num
  have e2 : ∫ t in (0 : ℝ)..1 / 4, (uniformDist 1 one_pos).F t = 1 / 32 := by
    rw [intervalIntegral.integral_congr hU, integral_id]
    norm_num
  rw [firstPriceBid_eq_sub _ le_rfl (by norm_num), firstPriceBid_eq_sub _ le_rfl (by norm_num)]
  simp only [Nat.add_one_sub_one, pow_one]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_div, e1, e2,
    hF _ Set.right_mem_uIcc, hU _ Set.right_mem_uIcc]
  norm_num

/-! ### The equilibrium -/

/-- **Example 4.1** (Krishna, p. 40) for any number `N ≥ 2` of bidders. The equilibrium strategy of
the first-price auction with the CRRA utility function `z^α` and values from `F` is the risk-neutral
equilibrium strategy with `N` bidders and values from `F_α = F^{1/α}`. -/
theorem example_4_1_general [Nontrivial ι] (D : ValueDist) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    IsUtilityEq ι (crraUtility α) D
      (firstPriceBid (powDist D α⁻¹ (inv_pos.2 h0)) (Fintype.card ι)) := by
  set E := powDist D α⁻¹ (inv_pos.2 h0) with hE
  have hu := (isRiskAverse_crra h0 h1).isUtility
  have he := isUtilityEq_id (ι := ι) E
  have hz := utilityEq_zero isUtility_id he
  have hc := utilityEq_continuousOn isUtility_id he
  refine isUtilityEq_of_condition hu he.strictMono hz hc fun x hx z hz => ?_
  have hx' : 0 ≤ x - firstPriceBid E (Fintype.card ι) x :=
    sub_nonneg.2 (utilityEq_le_self' isUtility_id he hx)
  have hF := fun t => pow_nonneg (D.F_nonneg t) (Fintype.card ι - 1)
  have hEF := fun t => pow_nonneg (E.F_nonneg t) (Fintype.card ι - 1)
  have key : ∀ t, (E.F t ^ (Fintype.card ι - 1)) ^ α = D.F t ^ (Fintype.card ι - 1) := fun t => by
    rw [hE, powDist_F, Real.rpow_pow_comm (D.F_nonneg t), Real.rpow_inv_rpow (hF t) h0.ne']
  rcases le_or_gt 0 (x - firstPriceBid E (Fintype.card ι) z) with h | h
  · rw [crraUtility_of_nonneg α h, crraUtility_of_nonneg α hx', ← key, ← key,
      ← Real.mul_rpow (hEF z) h, ← Real.mul_rpow (hEF x) hx']
    exact Real.rpow_le_rpow (mul_nonneg (hEF z) h) (equation_4_1 isUtility_id he hx hz).2 h0.le
  · exact (mul_nonpos_of_nonneg_of_nonpos (hF z) (hu.neg h).le).trans
      (mul_nonneg (hF x) (hu.nonneg hx'))

/-- **Example 4.1** (Krishna, p. 40), the equilibrium with two bidders. Let `F_α = F^{1/α}` and
`f_α = F_α'`. The strategy `γ(x) = 1/F_α(x) ∫₀ˣ y f_α(y) dy` is an equilibrium of the first-price
auction between two CRRA bidders with values from `F`, and of the one between two risk-neutral
bidders with values from `F_α`. It is the only increasing symmetric equilibrium of either
auction. -/
theorem example_4_1 (D : ValueDist) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {E : ValueDist}
    (hE : E = powDist D α⁻¹ (inv_pos.2 h0)) :
    IsUtilityEq (Fin 2) (crraUtility α) D
        (fun x => 1 / E.F x * ∫ y in (0 : ℝ)..x, y * E.f y) ∧
      IsUtilityEq (Fin 2) (fun z => z) E (fun x => 1 / E.F x * ∫ y in (0 : ℝ)..x, y * E.f y) ∧
      ∀ γ, IsUtilityEq (Fin 2) (crraUtility α) D γ ∨ IsUtilityEq (Fin 2) (fun z => z) E γ →
        ∀ x ∈ closedSupport D.ω, γ x = 1 / E.F x * ∫ y in (0 : ℝ)..x, y * E.f y := by
  have hu := (isRiskAverse_crra h0 h1).isUtility
  have hb : firstPriceBid E (Fintype.card (Fin 2)) =
      fun x => 1 / E.F x * ∫ y in (0 : ℝ)..x, y * E.f y := by
    funext x
    rw [Fintype.card_fin, firstPriceBid_eq_integral E le_rfl]
    simp [highestPDF]
  have e1 : IsUtilityEq (Fin 2) (crraUtility α) D (firstPriceBid E (Fintype.card (Fin 2))) := by
    rw [hE]; exact example_4_1_general D h0 h1
  have e2 := isUtilityEq_id (ι := Fin 2) E
  rw [hb] at e1 e2
  refine ⟨e1, e2, fun γ hγ x hx => ?_⟩
  rcases hγ with hγ | hγ
  · exact utilityEq_unique hu (fun z hz => (crraUtility_deriv α hz).1)
      (fun z hz => mul_pos h0 (Real.rpow_pos_of_pos hz _)) hγ e1 hx
  · refine utilityEq_unique (u' := fun _ => 1) isUtility_id (fun z _ => hasDerivAt_id z)
      (fun _ _ => one_pos) hγ e2 (show x ∈ closedSupport E.ω from ?_)
    rw [hE]; exact hx

/-- **Example 4.1** (Krishna, p. 40): for `u(z) = z^α` and two bidders, (4.2) becomes
`γ'(x) F(x) + (1/α) γ(x) f(x) = (1/α) x f(x)`, with the boundary condition `γ(0) = 0`. -/
theorem example_4_1_equation (D : ValueDist) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {γ : ℝ → ℝ}
    (h : IsUtilityEq (Fin 2) (crraUtility α) D γ) :
    γ 0 = 0 ∧ ∀ x ∈ openSupport D.ω, DifferentiableAt ℝ γ x ∧
      deriv γ x * D.F x + 1 / α * γ x * D.f x = 1 / α * x * D.f x := by
  have hu := (isRiskAverse_crra h0 h1).isUtility
  refine ⟨utilityEq_zero hu h, fun x hx => ?_⟩
  have hy := sub_pos.2 (utilityEq_lt hu h (openSupport_subset_closedSupport _ hx) hx.1)
  have hp := Real.rpow_pos_of_pos hy α
  have hd := equation_4_2 hu h hx (crraUtility_deriv α hy).1
    (mul_pos h0 (Real.rpow_pos_of_pos hy _))
  refine ⟨hd.differentiableAt, ?_⟩
  have hF := (D.F_pos hx.1).ne'
  rw [hd.deriv, crraUtility_of_nonneg α hy.le, Real.rpow_sub_one hy.ne']
  simp only [highestPDF, Fintype.card_fin, Nat.add_one_sub_one, Nat.cast_one, tsub_self, pow_zero,
    pow_one, mul_one, one_mul]
  have hy' := hy.ne'
  field_simp
  ring

/-- **Example 4.1** (Krishna, p. 40), the conclusion on revenue: with two CRRA bidders the expected
revenue in the first-price auction is greater than with risk-neutral bidders, and the expected
revenue in the second-price auction, which is the same for all utility functions, equals the
latter. -/
theorem example_4_1_revenue (D : ValueDist) (hD : Integrable (fun x => x) D.law) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) {γ : ℝ → ℝ} (h : IsUtilityEq (Fin 2) (crraUtility α) D γ) :
    (firstPrice (Fin 2) 0).expRevenue (fun _ => D.law) (fun _ => firstPriceBid D 2) <
        (firstPrice (Fin 2) 0).expRevenue (fun _ => D.law) (fun _ => γ) ∧
      (secondPrice (Fin 2) 0).expRevenue (fun _ => D.law) (fun _ y => y) =
        (firstPrice (Fin 2) 0).expRevenue (fun _ => D.law) (fun _ => firstPriceBid D 2) := by
  have h2 := (proposition_2_3 (ι := Fin 2) D).1
  rw [Fintype.card_fin] at h2
  rw [h2]
  exact ⟨(proposition_4_1 (isRiskAverse_crra h0 h1) D hD).2.2 γ h, rfl⟩

/-! ### Problem 4.1 -/

/-- **Problem 4.1** (Krishna, p. 58). Two bidders have values from the uniform distribution on
`[0, 1]` and the utility function `u(z) = √z`. The strategy `γ(x) = 2x/3` is a symmetric equilibrium
of the first-price auction, and it is the only increasing one. -/
theorem problem_4_1 : IsUtilityEq (Fin 2) (lossExtension Real.sqrt) (uniformDist 1 one_pos)
      (fun x => 2 / 3 * x) ∧
    ∀ γ, IsUtilityEq (Fin 2) (lossExtension Real.sqrt) (uniformDist 1 one_pos) γ →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, γ x = 2 / 3 * x := by
  have hs : lossExtension Real.sqrt = crraUtility (1 / 2) := by
    rw [crraUtility]; congr 1; funext z; exact Real.sqrt_eq_rpow z
  have hr := isRiskAverse_crra (α := 1 / 2) (by norm_num) (by norm_num)
  have hS : closedSupport (uniformDist 1 one_pos).ω = Set.Icc (0 : ℝ) 1 := closedSupport_coe 1
  have e : IsUtilityEq (Fin 2) (lossExtension Real.sqrt) (uniformDist 1 one_pos)
      (fun x => 2 / 3 * x) := by
    have hu : IsUtility (lossExtension Real.sqrt) := hs ▸ hr.isUtility
    refine isUtilityEq_of_condition hu (fun a _ b _ hab => by linarith) (mul_zero _)
      (by fun_prop) fun x hx z hz => ?_
    rw [hS] at hx hz
    rw [uniformDist_F one_pos hx, uniformDist_F one_pos hz, Fintype.card_fin]
    simp only [Nat.add_one_sub_one, pow_one, div_one]
    rw [lossExtension_of_nonneg _ (show 0 ≤ x - 2 / 3 * x by linarith [hx.1])]
    rcases le_or_gt 0 (x - 2 / 3 * z) with h | h
    · rw [lossExtension_of_nonneg _ h]
      refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hx.1 (Real.sqrt_nonneg _)) |>.2
      rw [mul_pow, mul_pow, Real.sq_sqrt h, Real.sq_sqrt (by linarith [hx.1])]
      nlinarith [mul_nonneg (sq_nonneg (x - z)) (show 0 ≤ x + 2 * z by linarith [hx.1, hz.1])]
    · exact (mul_nonpos_of_nonneg_of_nonpos hz.1 (hu.neg h).le).trans
        (mul_nonneg hx.1 (Real.sqrt_nonneg _))
  refine ⟨e, fun γ hγ x hx => ?_⟩
  rw [hs] at e hγ
  exact utilityEq_unique hr.isUtility (fun z hz => (crraUtility_deriv _ hz).1)
    (fun z hz => mul_pos (by norm_num) (Real.rpow_pos_of_pos hz _)) hγ e (hS.symm ▸ hx)

end Krishna.Extensions
