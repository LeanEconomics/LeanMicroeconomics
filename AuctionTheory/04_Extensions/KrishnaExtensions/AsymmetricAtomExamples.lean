/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.AsymmetricAtoms
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Example 4.4 and Problem 4.3

Krishna, *Auction Theory*, pp. 52-53 and 58. Two pairs of asymmetric distributions for which the
revenue ranking of the first-price and the second-price auction differs.

* Example 4.4: the second-price auction has the higher expected revenue,
  `2e⁻¹ + 4e^{-1/2} - 5/2 ≈ 0.662` against `1 - e⁻¹ ≈ 0.632`.
* Problem 4.3: the first-price auction has the higher expected revenue,
  `3/2 + e⁻²/2 ≈ 1.568` against `85/48 - (27/16) e^{-4/3} + (3/2) e⁻² ≈ 1.529`.

In both cases the printed strategies are optimal at all values except the lowest value `x_1 = 1` of
bidder 1, where he ties with an atom of the rival's bids (`example_4_4_printed_false`,
`problem_4_3_a_printed_false`). This value has probability zero. All statements are for arbitrary
laws with the given distribution functions, and such laws exist.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-! ### Example 4.4 -/

/-- The distributions of Example 4.4 (Krishna, pp. 52-53): `F_1(x) = x - 1` on `[1, 2]` and
`F_2(x) = exp(x/2 - 1)` on `[0, 2]`. -/
def IsExample44 (μ : Fin 2 → Measure ℝ) : Prop :=
  HasCdfOn (μ 0) 1 2 (fun x => x - 1) ∧ HasCdfOn (μ 1) 0 2 fun x => Real.exp (x / 2 - 1)

/-- The strategies of Example 4.4: `β_1(x) = x - 1` and `β_2(x) = x / 2`. -/
noncomputable def example44Bid : Fin 2 → ℝ → ℝ := ![fun x => x - 1, fun x => x / 2]

theorem isExample44_iff (μ : Fin 2 → Measure ℝ) : IsExample44 μ ↔ IsAtomFamily 1 μ := by
  have h1 : atomF₁ 1 = fun x => x - 1 := by funext x; simp [atomF₁]
  have h2 : atomF₂ 1 = fun x => Real.exp (x / 2 - 1) := by
    funext x; unfold atomF₂; congr 1; push_cast; ring
  have h3 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
  rw [IsExample44, IsAtomFamily, h1, h2, h3]

theorem example44Bid_eq : example44Bid = atomBid 1 := by
  funext i
  fin_cases i
  · rfl
  · funext x
    change x / 2 = ((1 : ℕ) : ℝ) * x / (((1 : ℕ) : ℝ) + 1)
    push_cast; ring

/-- Laws as in Example 4.4 exist. -/
theorem exists_isExample44 :
    ∃ μ : Fin 2 → Measure ℝ, (∀ i, IsProbabilityMeasure (μ i)) ∧ IsExample44 μ := by
  simp only [isExample44_iff]
  exact exists_isAtomFamily one_pos

variable {μ : Fin 2 → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]

/-- **Example 4.4** (Krishna, p. 53): the strategies `β_1(x) = x - 1` and `β_2(x) = x/2` are an
equilibrium of the first-price auction, at all values `x_1 ∈ (1, 2]` and `x_2 ∈ [0, 2]`. -/
theorem example_4_4_equilibrium (h : IsExample44 μ) :
    IsAsymmetricEq (firstPrice (Fin 2) 0) μ ![Set.Ioc 1 2, Set.Icc 0 2] example44Bid := by
  have h1 := atomFamily_isEq one_pos ((isExample44_iff μ).1 h)
  have h3 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
  rwa [h3, ← example44Bid_eq] at h1

/-- **The atom in Example 4.4** (Krishna, p. 53): `X_2 = 0`, and hence a bid of `0` by bidder 2, has
probability `e⁻¹`. -/
theorem example_4_4_atom (h : IsExample44 μ) :
    (μ 1).real {t | example44Bid 1 t = 0} = Real.exp (-1) := by
  have h1 := (atomFamily_atom ((isExample44_iff μ).1 h)).2
  rw [example44Bid_eq]
  simpa using h1

/-- **Example 4.4 at the value `x_1 = 1`**: against `β_2` bidder 1 has no optimal bid at this value.
So the printed strategies are not an equilibrium if optimality is required at all values in `[1, 2]`
and ties are broken by a fair lottery. -/
theorem example_4_4_printed_false (h : IsExample44 μ) :
    ¬ IsAsymmetricEq (firstPrice (Fin 2) 0) μ ![Set.Icc 1 2, Set.Icc 0 2] example44Bid := by
  have h0 := (isExample44_iff μ).1 h
  intro h1
  rw [example44Bid_eq, isAsymmetricEq_iff (firstPrice_isMeasurable 0)
    (atomBid_aemeasurable 1)] at h1
  obtain ⟨b, hb⟩ := atomFamily_no_best_reply one_pos h0 (atomBid 1 0 1)
  exact absurd (h1 0 1 (show (1 : ℝ) ∈ Set.Icc (1 : ℝ) 2 from ⟨le_rfl, one_le_two⟩) b)
    (not_le.2 hb)

/-- **The price distributions of Example 4.4** (Krishna, p. 53): `L(p) = p e^{p-1}` on `[0, 1]` in
the first-price auction; in the second-price auction `e^{p/2-1}` for `p ≤ 1` and
`(p - 1) + (2 - p) e^{p/2-1}` for `1 < p ≤ 2`. -/
theorem example_4_4_cdf (h : IsExample44 μ) :
    (∀ p ∈ Set.Icc (0 : ℝ) 1, (Measure.pi μ).real
      {y | max (example44Bid 0 (y 0)) (example44Bid 1 (y 1)) ≤ p} = p * Real.exp (p - 1)) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) 1, (Measure.pi μ).real {y | min (y 0) (y 1) ≤ p} =
      Real.exp (p / 2 - 1)) ∧
    ∀ p ∈ Set.Ioc (1 : ℝ) 2, (Measure.pi μ).real {y | min (y 0) (y 1) ≤ p} =
      (p - 1) + (2 - p) * Real.exp (p / 2 - 1) := by
  have h0 := (isExample44_iff μ).1 h
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have h1 := atomFamily_first_cdf one_pos h0 (p := p) (by simpa using hp)
    rw [example44Bid_eq, h1]; simp
  · rw [priceCdf_second, h.2.eq ⟨hp.1, hp.2.trans one_le_two⟩, h.1 p]
    rcases hp.2.eq_or_lt with h1 | h1
    · rw [h1]; norm_num
    · rw [ite_eq_left h1]; ring
  · rw [priceCdf_second, h.2.eq ⟨by linarith [hp.1], hp.2⟩, h.1.eq ⟨hp.1.le, hp.2⟩]; ring

/-- `E[R^I] = 1 - e⁻¹`. -/
theorem example_4_4_first_revenue (h : IsExample44 μ) :
    (firstPrice (Fin 2) 0).expRevenue μ example44Bid = 1 - Real.exp (-1) := by
  rw [example44Bid_eq, atomFamily_first_revenue one_pos ((isExample44_iff μ).1 h)]
  have h1 : ∀ p : ℝ, HasDerivAt (fun p : ℝ => p - (p - 1) * Real.exp (p - 1))
      (1 - (p / ((1 : ℕ) : ℝ)) ^ 1 * Real.exp (p - ((1 : ℕ) : ℝ))) p := fun p => by
    have h2 := (hasDerivAt_id p).sub_const 1
    refine ((hasDerivAt_id p).sub (h2.mul h2.exp)).congr_deriv ?_
    simp only [id_eq]
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => h1 p)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  push_cast
  norm_num

/-- `E[R^II] = 2e⁻¹ + 4e^{-1/2} - 5/2`. -/
theorem example_4_4_second_revenue (h : IsExample44 μ) :
    (secondPrice (Fin 2) 0).expRevenue μ (fun _ x => x) =
      2 * Real.exp (-1) + 4 * Real.exp (-(1 / 2)) - 5 / 2 := by
  rw [atomFamily_second_revenue one_pos ((isExample44_iff μ).1 h)]
  have hE : ∀ p : ℝ, HasDerivAt (fun p : ℝ => Real.exp (p / 2 - 1))
      (Real.exp (p / 2 - 1) * (1 / 2)) p := fun p =>
    (((hasDerivAt_id p).div_const 2).sub_const 1).exp
  have h1 : ∀ p : ℝ, HasDerivAt (fun p : ℝ => p - 2 * Real.exp (p / 2 - 1))
      (1 - atomF₂ 1 p) p := fun p => by
    refine ((hasDerivAt_id p).sub ((hE p).const_mul 2)).congr_deriv ?_
    have : atomF₂ 1 p = Real.exp (p / 2 - 1) := by
      unfold atomF₂; congr 1; push_cast; ring
    rw [this]; ring
  have h2 : ∀ p : ℝ, HasDerivAt
      (fun p : ℝ => 2 * p - p ^ 2 / 2 - (8 - 2 * p) * Real.exp (p / 2 - 1))
      ((1 - atomF₁ 1 p) * (1 - atomF₂ 1 p)) p := fun p => by
    have h3 : HasDerivAt (fun p : ℝ => 8 - 2 * p) (-(2 * 1)) p :=
      ((hasDerivAt_id p).const_mul 2).const_sub 8
    refine ((((hasDerivAt_id p).const_mul 2).sub ((hasDerivAt_pow 2 p).div_const 2)).sub
      (h3.mul (hE p))).congr_deriv ?_
    have h4 : atomF₂ 1 p = Real.exp (p / 2 - 1) := by
      unfold atomF₂; congr 1; push_cast; ring
    have h5 : atomF₁ 1 p = p - 1 := by simp [atomF₁]
    rw [h4, h5]
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => h1 p)
    ((continuous_const.sub (atomF₂_continuous 1)).intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => h2 p)
    (((continuous_const.sub (atomF₁_continuous 1)).mul
      (continuous_const.sub (atomF₂_continuous 1))).intervalIntegrable _ _)]
  have h6 : (1 : ℝ) / 2 - 1 = -(1 / 2) := by norm_num
  have h7 : (((1 : ℕ) : ℝ) + 1) / 2 - 1 = 0 := by norm_num
  rw [h6, h7, Real.exp_zero, zero_div, zero_sub]
  push_cast
  ring_nf

theorem exp_neg_one_bounds : 0.36787944 < Real.exp (-1) ∧ Real.exp (-1) < 0.36787945 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have h3 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-1)
  constructor <;> nlinarith

theorem exp_neg_half_bounds :
    0.60653 < Real.exp (-(1 / 2)) ∧ Real.exp (-(1 / 2)) < 0.606531 := by
  obtain ⟨h1, h2⟩ := exp_neg_one_bounds
  have h3 : Real.exp (-(1 / 2)) * Real.exp (-(1 / 2)) = Real.exp (-1) := by
    rw [← Real.exp_add]; norm_num
  have h4 := Real.exp_pos (-(1 / 2))
  constructor <;> nlinarith

/-- **Example 4.4** (Krishna, pp. 52-53): with asymmetric bidders the expected revenue in a
second-price auction can exceed that in a first-price auction. Here `E[R^I] ≈ 0.632` and
`E[R^II] ≈ 0.662`, correct to three decimals. -/
theorem example_4_4 (h : IsExample44 μ) :
    |(firstPrice (Fin 2) 0).expRevenue μ example44Bid - 0.632| < 0.0005 ∧
      |(secondPrice (Fin 2) 0).expRevenue μ (fun _ x => x) - 0.662| < 0.0005 ∧
      (firstPrice (Fin 2) 0).expRevenue μ example44Bid <
        (secondPrice (Fin 2) 0).expRevenue μ fun _ x => x := by
  obtain ⟨h1, h2⟩ := exp_neg_one_bounds
  obtain ⟨h3, h4⟩ := exp_neg_half_bounds
  rw [example_4_4_first_revenue h, example_4_4_second_revenue h, abs_lt, abs_lt]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith

/-! ### Problem 4.3 -/

/-- The distributions of Problem 4.3 (Krishna, p. 58): `F_1(x) = (x - 1)²/4` on `[1, 3]` and
`F_2(x) = exp(2x/3 - 2)` on `[0, 3]`. -/
def IsProblem43 (μ : Fin 2 → Measure ℝ) : Prop :=
  HasCdfOn (μ 0) 1 3 (fun x => 1 / 4 * (x - 1) ^ 2) ∧
    HasCdfOn (μ 1) 0 3 fun x => Real.exp (2 / 3 * x - 2)

/-- The strategies of Problem 4.3: `β_1(x) = x - 1` and `β_2(x) = 2x/3`. -/
noncomputable def problem43Bid : Fin 2 → ℝ → ℝ := ![fun x => x - 1, fun x => 2 / 3 * x]

theorem atomF₁_two (x : ℝ) : atomF₁ 2 x = 1 / 4 * (x - 1) ^ 2 := by
  unfold atomF₁; push_cast; ring

theorem atomF₂_two (x : ℝ) : atomF₂ 2 x = Real.exp (2 / 3 * x - 2) := by
  unfold atomF₂; congr 1; push_cast; ring

theorem isProblem43_iff (μ : Fin 2 → Measure ℝ) : IsProblem43 μ ↔ IsAtomFamily 2 μ := by
  have h1 : atomF₁ 2 = fun x => 1 / 4 * (x - 1) ^ 2 := funext atomF₁_two
  have h2 : atomF₂ 2 = fun x => Real.exp (2 / 3 * x - 2) := funext atomF₂_two
  have h3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  rw [IsProblem43, IsAtomFamily, h1, h2, h3]

theorem problem43Bid_eq : problem43Bid = atomBid 2 := by
  funext i
  fin_cases i
  · rfl
  · funext x
    change 2 / 3 * x = ((2 : ℕ) : ℝ) * x / (((2 : ℕ) : ℝ) + 1)
    push_cast; ring

/-- Laws as in Problem 4.3 exist. -/
theorem exists_isProblem43 :
    ∃ μ : Fin 2 → Measure ℝ, (∀ i, IsProbabilityMeasure (μ i)) ∧ IsProblem43 μ := by
  simp only [isProblem43_iff]
  exact exists_isAtomFamily two_pos

/-- **Problem 4.3 (a)** (Krishna, p. 58): the strategies `β_1(x) = x - 1` and `β_2(x) = 2x/3` are an
equilibrium of the first-price auction, at all values `x_1 ∈ (1, 3]` and `x_2 ∈ [0, 3]`. -/
theorem problem_4_3_a (h : IsProblem43 μ) :
    IsAsymmetricEq (firstPrice (Fin 2) 0) μ ![Set.Ioc 1 3, Set.Icc 0 3] problem43Bid := by
  have h1 := atomFamily_isEq two_pos ((isProblem43_iff μ).1 h)
  have h3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  rwa [h3, ← problem43Bid_eq] at h1

/-- **Problem 4.3 (a) at the value `x_1 = 1`**: as in Example 4.4 bidder 1 has no optimal bid at
this value, so that the strategies are not an equilibrium if optimality is required on all of `[1,
3]`. -/
theorem problem_4_3_a_printed_false (h : IsProblem43 μ) :
    ¬ IsAsymmetricEq (firstPrice (Fin 2) 0) μ ![Set.Icc 1 3, Set.Icc 0 3] problem43Bid := by
  have h0 := (isProblem43_iff μ).1 h
  intro h1
  rw [problem43Bid_eq, isAsymmetricEq_iff (firstPrice_isMeasurable 0)
    (atomBid_aemeasurable 2)] at h1
  obtain ⟨b, hb⟩ := atomFamily_no_best_reply two_pos h0 (atomBid 2 0 1)
  exact absurd (h1 0 1 (show (1 : ℝ) ∈ Set.Icc (1 : ℝ) 3 from ⟨le_rfl, by norm_num⟩) b)
    (not_le.2 hb)

/-- The expected revenue of the first-price auction in Problem 4.3 is `3/2 + e⁻²/2`. -/
theorem problem_4_3_b_first (h : IsProblem43 μ) :
    (firstPrice (Fin 2) 0).expRevenue μ problem43Bid = 3 / 2 + Real.exp (-2) / 2 := by
  rw [problem43Bid_eq, atomFamily_first_revenue two_pos ((isProblem43_iff μ).1 h)]
  have h1 : ∀ p : ℝ, HasDerivAt
      (fun p : ℝ => p - 1 / 4 * ((p ^ 2 - 2 * p + 2) * Real.exp (p - 2)))
      (1 - (p / ((2 : ℕ) : ℝ)) ^ 2 * Real.exp (p - ((2 : ℕ) : ℝ))) p := fun p => by
    have h2 := ((hasDerivAt_id p).sub_const 2).exp
    have h3 : HasDerivAt (fun p : ℝ => p ^ 2 - 2 * p + 2) (((2 : ℕ) : ℝ) * p ^ (2 - 1) - 2 * 1) p :=
      ((hasDerivAt_pow 2 p).sub ((hasDerivAt_id p).const_mul 2)).add_const 2
    refine ((hasDerivAt_id p).sub ((h3.mul h2).const_mul (1 / 4))).congr_deriv ?_
    simp only [id_eq]
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => h1 p)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  push_cast
  rw [sub_self, Real.exp_zero, zero_sub]
  ring_nf

/-- The expected revenue of the second-price auction in Problem 4.3 is
`85/48 - (27/16) e^{-4/3} + (3/2) e⁻²`. -/
theorem problem_4_3_b_second (h : IsProblem43 μ) :
    (secondPrice (Fin 2) 0).expRevenue μ (fun _ x => x) =
      85 / 48 - 27 / 16 * Real.exp (-(4 / 3)) + 3 / 2 * Real.exp (-2) := by
  rw [atomFamily_second_revenue two_pos ((isProblem43_iff μ).1 h)]
  have hE : ∀ p : ℝ, HasDerivAt (fun p : ℝ => Real.exp (2 / 3 * p - 2))
      (Real.exp (2 / 3 * p - 2) * (2 / 3 * 1)) p := fun p =>
    (((hasDerivAt_id p).const_mul (2 / 3)).sub_const 2).exp
  have h1 : ∀ p : ℝ, HasDerivAt (fun p : ℝ => p - 3 / 2 * Real.exp (2 / 3 * p - 2))
      (1 - atomF₂ 2 p) p := fun p => by
    refine ((hasDerivAt_id p).sub ((hE p).const_mul (3 / 2))).congr_deriv ?_
    rw [atomF₂_two]; ring
  have h2 : ∀ p : ℝ, HasDerivAt
      (fun p : ℝ => p - (p - 1) ^ 3 / 12 -
        (-(3 / 8) * p ^ 2 + 15 / 8 * p - 27 / 16) * Real.exp (2 / 3 * p - 2))
      ((1 - atomF₁ 2 p) * (1 - atomF₂ 2 p)) p := fun p => by
    have h3 : HasDerivAt (fun p : ℝ => -(3 / 8) * p ^ 2 + 15 / 8 * p - 27 / 16)
        (-(3 / 8) * (((2 : ℕ) : ℝ) * p ^ (2 - 1)) + 15 / 8 * 1) p :=
      (((hasDerivAt_pow 2 p).const_mul _).add ((hasDerivAt_id p).const_mul _)).sub_const _
    have h4 : HasDerivAt (fun p : ℝ => (p - 1) ^ 3 / 12)
        (((3 : ℕ) : ℝ) * (p - 1) ^ (3 - 1) * 1 / 12) p :=
      (((hasDerivAt_id p).sub_const 1).pow 3).div_const 12
    refine (((hasDerivAt_id p).sub h4).sub (h3.mul (hE p))).congr_deriv ?_
    rw [atomF₂_two, atomF₁_two]
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => h1 p)
    ((continuous_const.sub (atomF₂_continuous 2)).intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => h2 p)
    (((continuous_const.sub (atomF₁_continuous 2)).mul
      (continuous_const.sub (atomF₂_continuous 2))).intervalIntegrable _ _)]
  have h6 : (2 : ℝ) / 3 * 1 - 2 = -(4 / 3) := by norm_num
  have h7 : (2 : ℝ) / 3 * (((2 : ℕ) : ℝ) + 1) - 2 = 0 := by norm_num
  have h8 : (2 : ℝ) / 3 * 0 - 2 = -2 := by norm_num
  rw [h6, h7, h8, Real.exp_zero]
  push_cast
  ring

/-- **Problem 4.3 (b)** (Krishna, p. 58): the expected revenue is higher in the first-price auction,
about `1.568` against `1.529`. -/
theorem problem_4_3_b (h : IsProblem43 μ) :
    |(firstPrice (Fin 2) 0).expRevenue μ problem43Bid - 1.568| < 0.0005 ∧
      |(secondPrice (Fin 2) 0).expRevenue μ (fun _ x => x) - 1.529| < 0.0005 ∧
      (secondPrice (Fin 2) 0).expRevenue μ (fun _ x => x) <
        (firstPrice (Fin 2) 0).expRevenue μ problem43Bid := by
  obtain ⟨h1, h2⟩ := exp_neg_one_bounds
  have h3 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  have h4 : Real.exp (-2) < 0.135336 ∧ 0.135335 < Real.exp (-2) := by
    rw [h3]; constructor <;> nlinarith
  set y := Real.exp (-(1 / 3)) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have h5 : y ^ 3 = Real.exp (-1) := by rw [hy, ← Real.exp_nat_mul]; norm_num
  have h6 : Real.exp (-(4 / 3)) = Real.exp (-1) * y := by rw [hy, ← Real.exp_add]; norm_num
  have h7 : 0.7165 < y := by
    by_contra! hn
    have := pow_le_pow_left₀ hy0.le hn 3
    rw [h5] at this
    norm_num at this
    linarith
  have h8 : y < 0.7166 := by
    by_contra! hn
    have := pow_le_pow_left₀ (by norm_num) hn 3
    rw [h5] at this
    norm_num at this
    linarith
  have h9 : 0.26358 < Real.exp (-(4 / 3)) ∧ Real.exp (-(4 / 3)) < 0.26363 := by
    rw [h6]; constructor <;> nlinarith
  rw [problem_4_3_b_first h, problem_4_3_b_second h, abs_lt, abs_lt]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith [h4.1, h4.2, h9.1, h9.2]

end Krishna.Extensions
