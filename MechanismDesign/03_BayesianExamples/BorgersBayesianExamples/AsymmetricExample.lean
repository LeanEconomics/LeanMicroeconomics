/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.ThresholdAuction
import BorgersBayesianExamples.UniformExample

/-!
# Example 3.2: two buyers with different distributions

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.2.6, Example 3.2
(pp. 44-45). The distribution functions are `F_1(x) = x^2` and `F_2(x) = 2x - x^2` on `[0, 1]`.
Buyer `0` here is buyer 1 of the book, and buyer `1` is buyer 2.

The densities `2x` and `2 - 2x` vanish at `0` and at `1`, so the assumption `f_i > 0` on `[0, 1]`
of Section 3.2 fails (`example_3_2_density_printed_false`). We change each density at this single
point, which does not change the distribution (`example_3_2_cdf`). Then `ψ_1(x)` tends to `-∞` as
`x → 0`, and so Assumption 3.1 fails on `[0, 1]` whatever the density at `0` is
(`example_3_2_regular_printed_false`); it holds on `(0, 1]` (`example_3_2_regular`), which is
enough for Proposition 3.4 (`proposition_3_4_iff`).

* `equation_3_12`, …, `equation_3_16`, `example_3_2`: the optimal auction (Figure 3.1);
  `example_3_2_bias`, `example_3_2_inefficient`: it is biased against buyer 1.
* `example_3_2_welfare_second_price`, `example_3_2_welfare_first_price`: the second-price auction
  maximises expected welfare; no equilibrium of the first-price auction does.
* `example_3_2_handicap`: an auction with a handicap that maximises expected revenue
  (Problem (d)).
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)
open Krishna.MechanismDesign (ofFormat)
open Krishna.PrivateValues (winProb secondPrice firstPrice)

/-! ### The distributions -/

/-- The density `2x` on `[0, 1]`, with the value `1` at `x = 0`. -/
noncomputable def highDens : ℝ → ℝ :=
  (Set.Icc (0 : ℝ) 1).indicator fun x => if x = 0 then 1 else 2 * x

/-- The density `2 - 2x` on `[0, 1]`, with the value `1` at `x = 1`. -/
noncomputable def lowDens : ℝ → ℝ :=
  (Set.Icc (0 : ℝ) 1).indicator fun x => if x = 1 then 1 else 2 - 2 * x

theorem highDens_integral {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..x, highDens s = x ^ 2 := by
  rw [intervalIntegral.integral_congr_ae (g := fun s => 2 * s)
    (Eventually.of_forall fun s hs => ?_)]
  · rw [intervalIntegral.integral_const_mul, integral_id]; ring
  · rw [Set.uIoc_of_le hx.1] at hs
    rw [highDens, Set.indicator_of_mem (show s ∈ Set.Icc (0 : ℝ) 1 from
      ⟨hs.1.le, hs.2.trans hx.2⟩), ite_eq_right hs.1.ne']

theorem lowDens_integral {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..x, lowDens s = 2 * x - x ^ 2 := by
  have h1 : ∀ᵐ s : ℝ, s ≠ 1 := compl_mem_ae_iff.2 (measure_singleton 1)
  have h2 : IntervalIntegrable (fun s : ℝ => 2 * s) volume 0 x :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr_ae (g := fun s => 2 - 2 * s) (h1.mono fun s h hs => ?_)]
  · rw [intervalIntegral.integral_sub intervalIntegrable_const h2,
      intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  · rw [Set.uIoc_of_le hx.1] at hs
    rw [lowDens, Set.indicator_of_mem (show s ∈ Set.Icc (0 : ℝ) 1 from
      ⟨hs.1.le, hs.2.trans hx.2⟩), ite_eq_right h]

/-- The distribution `F(x) = x^2` on `[0, 1]`. -/
noncomputable def highDist : TypeDensity where
  lo := 0
  hi := 1
  lo_lt_hi := zero_lt_one
  dens := highDens
  measurable_dens := (Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_const.mul measurable_id)).indicator measurableSet_Icc
  dens_pos x hx := by
    rw [highDens, Set.indicator_of_mem hx]
    split_ifs with h
    · exact one_pos
    · have := lt_of_le_of_ne hx.1 (Ne.symm h)
      positivity
  dens_eq_zero _ hx := Set.indicator_of_notMem hx _
  integral_dens := by rw [highDens_integral ⟨zero_le_one, le_rfl⟩]; norm_num

/-- The distribution `F(x) = 2x - x^2` on `[0, 1]`. -/
noncomputable def lowDist : TypeDensity where
  lo := 0
  hi := 1
  lo_lt_hi := zero_lt_one
  dens := lowDens
  measurable_dens := (Measurable.ite (measurableSet_singleton 1) measurable_const
    (measurable_const.sub (measurable_const.mul measurable_id))).indicator measurableSet_Icc
  dens_pos x hx := by
    rw [lowDens, Set.indicator_of_mem hx]
    split_ifs with h
    · exact one_pos
    · have := lt_of_le_of_ne hx.2 h
      linarith
  dens_eq_zero _ hx := Set.indicator_of_notMem hx _
  integral_dens := by rw [lowDens_integral ⟨zero_le_one, le_rfl⟩]; norm_num

/-- The distributions of Example 3.2 (Börgers, p. 44). -/
noncomputable def asymmetric (i : Fin 2) : TypeDensity := if i = 0 then highDist else lowDist

theorem asymmetric_zero : asymmetric 0 = highDist := rfl

theorem asymmetric_one : asymmetric 1 = lowDist := rfl

theorem asymmetric_lo (i : Fin 2) : (asymmetric i).lo = 0 := by fin_cases i <;> rfl

theorem asymmetric_hi (i : Fin 2) : (asymmetric i).hi = 1 := by fin_cases i <;> rfl

/-- **Example 3.2** (Börgers, p. 44), the distribution functions `F_1(x) = x^2` and
`F_2(x) = 2x - x^2`. -/
theorem example_3_2_cdf {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (asymmetric 0).cdf x = x ^ 2 ∧ (asymmetric 1).cdf x = 2 * x - x ^ 2 :=
  ⟨highDens_integral hx, lowDens_integral hx⟩

/-- Börgers, p. 44: "player 1 is more likely to have high values than player 2". For every `x`
inside `[0, 1]` the value of buyer 1 is above `x` with a larger probability. -/
theorem example_3_2_dominance {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    1 - (asymmetric 1).cdf x < 1 - (asymmetric 0).cdf x := by
  rw [(example_3_2_cdf ⟨hx.1.le, hx.2.le⟩).1, (example_3_2_cdf ⟨hx.1.le, hx.2.le⟩).2]
  nlinarith [mul_pos hx.1 (sub_pos.2 hx.2)]

/-- **Example 3.2 violates the assumptions of Section 3.2** (Börgers, pp. 32, 44). No density that
is positive on `[0, 1]` equals `2x` there, and none equals `2 - 2x`. -/
theorem example_3_2_density_printed_false :
    (¬∃ D : TypeDensity, D.lo = 0 ∧ D.hi = 1 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, D.dens x = 2 * x) ∧
      ¬∃ D : TypeDensity, D.lo = 0 ∧ D.hi = 1 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, D.dens x = 2 - 2 * x := by
  constructor
  · rintro ⟨D, h0, h1, h⟩
    have h2 := D.dens_pos 0 ⟨h0.le, by rw [h1]; exact zero_le_one⟩
    rw [h 0 ⟨le_rfl, zero_le_one⟩] at h2
    norm_num at h2
  · rintro ⟨D, h0, h1, h⟩
    have h2 := D.dens_pos 1 ⟨by rw [h0]; exact zero_le_one, h1.ge⟩
    rw [h 1 ⟨zero_le_one, le_rfl⟩] at h2
    norm_num at h2

/-! ### Virtual valuations -/

/-- **(3.12)** (Börgers, p. 44): `ψ_1(θ_1) = (3/2) θ_1 - 1 / (2 θ_1)`, for `θ_1 > 0`. -/
theorem equation_3_12 {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    (asymmetric 0).virtualValue x = 3 / 2 * x - 1 / (2 * x) := by
  have h1 : (asymmetric 0).dens x = 2 * x := by
    change highDens x = _
    rw [highDens, Set.indicator_of_mem (show x ∈ Set.Icc (0 : ℝ) 1 from ⟨hx.1.le, hx.2⟩),
      ite_eq_right hx.1.ne']
  rw [equation_3_6, (example_3_2_cdf ⟨hx.1.le, hx.2⟩).1, h1]
  have := hx.1
  field_simp
  ring

/-- **(3.13)** (Börgers, p. 44): `ψ_2(θ_2) = (3/2) θ_2 - 1/2`. -/
theorem equation_3_13 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (asymmetric 1).virtualValue x = 3 / 2 * x - 1 / 2 := by
  rw [equation_3_6, (example_3_2_cdf hx).2]
  rcases hx.2.eq_or_lt with h | h
  · rw [h]; norm_num
  · have h1 : (asymmetric 1).dens x = 2 - 2 * x := by
      change lowDens x = _
      rw [lowDens, Set.indicator_of_mem hx, ite_eq_right h.ne]
    rw [h1]
    have h2 : (2 : ℝ) - 2 * x ≠ 0 := by linarith
    field_simp
    ring

/-- The value of buyer 2 that has the same virtual valuation as the value `x` of buyer 1:
`g(x) = x - 1 / (3x) + 1/3`, the right side of (3.16). -/
noncomputable def rivalValue (x : ℝ) : ℝ := x - 1 / (3 * x) + 1 / 3

theorem highVirtual_eq {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    (asymmetric 0).virtualValue x = 3 / 2 * (rivalValue x - 1 / 3) := by
  rw [equation_3_12 hx, rivalValue]
  have := hx.1
  field_simp
  ring

/-- **(3.14)** (Börgers, p. 44): `ψ_1(θ_1) < 0` iff `θ_1 < √(1/3)`, for `θ_1 > 0`. -/
theorem equation_3_14 {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    ((asymmetric 0).virtualValue x < 0 ↔ x < √(1 / 3)) ∧
      (0 < (asymmetric 0).virtualValue x ↔ √(1 / 3) < x) := by
  have h0 := hx.1
  have h1 : (asymmetric 0).virtualValue x = (x ^ 2 - 1 / 3) * (3 / (2 * x)) := by
    rw [equation_3_12 hx]; field_simp
  have h2 : 0 < 3 / (2 * x) := by positivity
  rw [h1, Real.lt_sqrt h0.le, Real.sqrt_lt' h0, mul_pos_iff_of_pos_right h2, sub_pos]
  refine ⟨⟨fun h => ?_, fun h => mul_neg_of_neg_of_pos (sub_neg.2 h) h2⟩, Iff.rfl⟩
  by_contra hc
  exact absurd (mul_nonneg (sub_nonneg.2 (not_lt.1 hc)) h2.le) h.not_ge

/-- **(3.15)** (Börgers, p. 44): `ψ_2(θ_2) < 0` iff `θ_2 < 1/3`. -/
theorem equation_3_15 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((asymmetric 1).virtualValue x < 0 ↔ x < 1 / 3) ∧
      (0 < (asymmetric 1).virtualValue x ↔ 1 / 3 < x) := by
  rw [equation_3_13 hx]
  constructor <;> constructor <;> intro h <;> linarith

/-- **(3.16)** (Börgers, p. 44): `ψ_1(θ_1) > ψ_2(θ_2)` iff `θ_2 < θ_1 - 1 / (3 θ_1) + 1/3`, for
`θ_1 > 0`; and the same with the opposite inequalities. -/
theorem equation_3_16 {x y : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ((asymmetric 1).virtualValue y < (asymmetric 0).virtualValue x ↔
        y < x - 1 / (3 * x) + 1 / 3) ∧
      ((asymmetric 0).virtualValue x < (asymmetric 1).virtualValue y ↔
        x - 1 / (3 * x) + 1 / 3 < y) := by
  rw [highVirtual_eq hx, equation_3_13 hy, rivalValue]
  constructor <;> constructor <;> intro h <;> linarith

/-- Regularity in Example 3.2 (Börgers, p. 44): both virtual valuations are strictly increasing on
`(0, 1]`. -/
theorem example_3_2_regular : IsRegular asymmetric := by
  intro i
  rw [asymmetric_lo, asymmetric_hi]
  intro a ha b hb hab
  fin_cases i
  · change (asymmetric 0).virtualValue a < (asymmetric 0).virtualValue b
    rw [equation_3_12 ha, equation_3_12 hb]
    have h1 : 1 / (2 * b) < 1 / (2 * a) :=
      one_div_lt_one_div_of_lt (by linarith [ha.1]) (by linarith)
    linarith
  · change (asymmetric 1).virtualValue a < (asymmetric 1).virtualValue b
    rw [equation_3_13 ⟨ha.1.le, ha.2⟩, equation_3_13 ⟨hb.1.le, hb.2⟩]
    linarith

/-- **"Again the regularity assumption is satisfied" (Börgers, p. 44) is false on the closed
interval.** Whatever positive value the density of the distribution `F_1(x) = x^2` has at the lowest
type `0`, the virtual valuation is not strictly increasing on `[0, 1]`. -/
theorem example_3_2_regular_printed_false (D : TypeDensity) (h0 : D.lo = 0) (h1 : D.hi = 1)
    (hd : ∀ x ∈ Set.Ioc (0 : ℝ) 1, D.dens x = 2 * x) :
    ¬StrictMonoOn D.virtualValue (Set.Icc D.lo D.hi) := by
  rw [h0, h1]
  intro h
  have hf : 0 < D.dens 0 := D.dens_pos 0 ⟨h0.le, by rw [h1]; exact zero_le_one⟩
  set f := D.dens 0 with hfdef
  set x := min (1 / 4) (f / 4)
  have hx0 : 0 < x := lt_min (by norm_num) (by linarith)
  have hx1 : x ≤ 1 / 4 := min_le_left _ _
  have hx2 : x ≤ f / 4 := min_le_right _ _
  have hc : D.cdf x = x ^ 2 := by
    rw [TypeDensity.cdf, h0, intervalIntegral.integral_congr_ae (g := fun s => 2 * s)
      (Eventually.of_forall fun s hs => ?_)]
    · rw [intervalIntegral.integral_const_mul, integral_id]; ring
    · rw [Set.uIoc_of_le hx0.le] at hs
      exact hd s ⟨hs.1, by linarith [hs.2]⟩
  have hc0 : D.cdf 0 = 0 := MWG.MechanismDesign.mss_cdf_of_le D h0.ge
  have h2 := h ⟨le_rfl, zero_le_one⟩ ⟨hx0.le, by linarith⟩ hx0
  rw [equation_3_6, equation_3_6, hc, hc0, ← hfdef, hd x ⟨hx0, by linarith⟩] at h2
  have h3 : (1 - x ^ 2) / (2 * x) = 1 / (2 * x) - x / 2 := by field_simp
  have h4 : 1 / (2 * x) = 1 / (4 * x) + 1 / (4 * x) := by field_simp; norm_num
  have h5 : 1 / f ≤ 1 / (4 * x) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have h6 : 1 ≤ 1 / (4 * x) := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [h3] at h2
  simp only [sub_zero, zero_sub] at h2
  linarith

/-! ### The optimal auction -/

/-- The allocation in Figure 3.1 (Börgers, p. 45): buyer 1 gets the good if `θ_1 > √(1/3)` and
`θ_2 < θ_1 - 1 / (3 θ_1) + 1/3`; buyer 2 gets it if `θ_2 > 1/3` and
`θ_2 > θ_1 - 1 / (3 θ_1) + 1/3`; otherwise it is not sold. -/
noncomputable def asymmetricRule (θ : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then (if √(1 / 3) < θ 0 ∧ θ 1 < θ 0 - 1 / (3 * θ 0) + 1 / 3 then 1 else 0)
  else if 1 / 3 < θ 1 ∧ θ 0 - 1 / (3 * θ 0) + 1 / 3 < θ 1 then 1 else 0

theorem asymmetric_ae_mem : ∀ᵐ θ ∂prior asymmetric,
    θ 0 ∈ Set.Ioc (0 : ℝ) 1 ∧ θ 1 ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [ae_isProfile asymmetric,
    ae_type_ne asymmetric 0 (measurable_const (a := (0 : ℝ))) fun _ _ => rfl] with θ h1 h2
  have h3 : θ 0 ∈ Set.Icc (0 : ℝ) 1 := h1 0
  exact ⟨⟨lt_of_le_of_ne h3.1 (Ne.symm h2), h3.2⟩, h1 1⟩

theorem asymmetricRule_eq {θ : Fin 2 → ℝ} (h0 : θ 0 ∈ Set.Ioc (0 : ℝ) 1)
    (h1 : θ 1 ∈ Set.Icc (0 : ℝ) 1) : revenueRule asymmetric θ = asymmetricRule θ := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  funext i
  fin_cases i
  · change revenueRule asymmetric θ 0 = if _ ∧ _ then 1 else 0
    split_ifs with h
    · refine winnerRule_eq_one ((equation_3_14 h0).2.2 h.1) fun j hj => ?_
      obtain rfl : j = 1 := by omega
      exact (equation_3_16 h0 h1).1.2 h.2
    · exact winnerRule_eq_zero fun h' =>
        h ⟨(equation_3_14 h0).2.1 h'.1, (equation_3_16 h0 h1).1.1 (h'.2 1 h10)⟩
  · change revenueRule asymmetric θ 1 = if _ ∧ _ then 1 else 0
    split_ifs with h
    · refine winnerRule_eq_one ((equation_3_15 h1).2.2 h.1) fun j hj => ?_
      obtain rfl : j = 0 := by omega
      exact (equation_3_16 h0 h1).2.2 h.2
    · exact winnerRule_eq_zero fun h' =>
        h ⟨(equation_3_15 h1).2.1 h'.1, (equation_3_16 h0 h1).2.1 (h'.2 0 h10.symm)⟩

/-- **Example 3.2** (Börgers, pp. 44-45). A feasible auction maximises expected revenue iff its rule
is the one of Figure 3.1, outside a set of probability zero, and the interim payments are (3.3). -/
theorem example_3_2 {K : DirectMechanism (Fin 2)} (hK : IsFeasibleAuction asymmetric K) :
    IsRevenueOptimal asymmetric K ↔ (∀ᵐ θ ∂prior asymmetric, K.q θ = asymmetricRule θ) ∧
      ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1, K.T asymmetric i x =
        x * K.Q asymmetric i x - ∫ s in (0 : ℝ)..x, K.Q asymmetric i s := by
  rw [proposition_3_4_iff example_3_2_regular hK]
  refine and_congr (eventually_congr ?_) ?_
  · filter_upwards [asymmetric_ae_mem] with θ hθ
    rw [asymmetricRule_eq hθ.1 hθ.2]
  · simp only [asymmetric_lo, asymmetric_hi]

theorem rivalValue_le {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) : rivalValue x ≤ x := by
  have h1 : 1 / 3 ≤ 1 / (3 * x) :=
    one_div_le_one_div_of_le (by linarith [hx.1]) (by linarith [hx.2])
  rw [rivalValue]; linarith

/-- Börgers, pp. 44-45: "the mechanism is biased against buyer 1". Buyer 1 gets the good only if his
value is higher than that of buyer 2. -/
theorem example_3_2_bias {θ : Fin 2 → ℝ} (h0 : θ 0 ∈ Set.Ioc (0 : ℝ) 1)
    (h : asymmetricRule θ 0 = 1) : θ 1 < θ 0 := by
  have h1 : (if √(1 / 3) < θ 0 ∧ θ 1 < θ 0 - 1 / (3 * θ 0) + 1 / 3 then (1 : ℝ) else 0) = 1 := h
  split_ifs at h1 with h2
  · exact h2.2.trans_le (rivalValue_le h0)
  · norm_num at h1

/-- Börgers, pp. 41, 43, 45: with asymmetric buyers the optimal auction may give the good to a buyer
who does not have the highest value. In Example 3.2 every optimal auction gives it to buyer 2 with
positive probability when buyer 1 has the higher value. -/
theorem example_3_2_inefficient {K : DirectMechanism (Fin 2)}
    (hK : IsRevenueOptimal asymmetric K) :
    ¬∀ᵐ θ ∂prior asymmetric, ¬(θ 1 < θ 0 ∧ K.q θ 0 = 0 ∧ K.q θ 1 = 1) := by
  intro hc
  obtain ⟨θ, h1, -, h2, h3⟩ := exists_mem_rectangle asymmetric (a := ![3 / 5, 11 / 20])
    (b := ![13 / 20, 3 / 5]) (fun i => by rw [asymmetric_lo]; fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num)
    (fun i => by rw [asymmetric_hi]; fin_cases i <;> norm_num)
    (hc.and ((example_3_2 hK.1).1 hK).1)
  have h4 : θ 0 ∈ Set.Ioo (3 / 5 : ℝ) (13 / 20) := h1 0
  have h5 : θ 1 ∈ Set.Ioo (11 / 20 : ℝ) (3 / 5) := h1 1
  have h6 : θ 0 - 1 / (3 * θ 0) + 1 / 3 < θ 1 := by
    have : 1 / (3 * (13 / 20)) < 1 / (3 * θ 0) :=
      one_div_lt_one_div_of_lt (by linarith [h4.1]) (by linarith [h4.2])
    norm_num at this ⊢
    linarith [h4.2, h5.1]
  refine h2 ⟨h5.2.trans h4.1, ?_, ?_⟩
  · have h7 : ¬(√(1 / 3) < θ 0 ∧ θ 1 < θ 0 - 1 / (3 * θ 0) + 1 / 3) := fun h =>
      absurd h.2 h6.not_gt
    rw [h3]
    exact ite_eq_right h7
  · have h7 : 1 / 3 < θ 1 ∧ θ 0 - 1 / (3 * θ 0) + 1 / 3 < θ 1 := ⟨by linarith [h5.1], h6⟩
    rw [h3]
    exact ite_eq_left h7

/-! ### Welfare -/

/-- Börgers, p. 45: a second-price auction, with reserve price zero, maximises expected welfare in
Example 3.2. -/
theorem example_3_2_welfare_second_price :
    IsWelfareOptimal asymmetric (auctionMechanism (secondPrice (Fin 2) 0) fun _ x => x) :=
  claim_3_2_second_price_welfare fun i => (asymmetric_lo i).ge

/-- Börgers, p. 45: "a first price auction will not necessarily" maximise expected welfare. In
Example 3.2 no equilibrium of the first-price auction without a reserve price does: by revenue
equivalence buyer 1 would have to bid `(x - 2x^2/3) / (2 - x)`, which is at most `1/2`, and buyer 2
would have to bid `2x/3`, so that buyer 2 would win with the values `θ_1 > 19/20 > θ_2 > 9/10`. -/
theorem example_3_2_welfare_first_price {β : Fin 2 → ℝ → ℝ} (hm : ∀ i, Measurable (β i))
    (hβ : (ofFormat (firstPrice (Fin 2) 0)).IsEquilibrium (env asymmetric) β) :
    IsFeasibleAuction asymmetric (auctionMechanism (firstPrice (Fin 2) 0) β) ∧
      ¬IsWelfareOptimal asymmetric (auctionMechanism (firstPrice (Fin 2) 0) β) := by
  refine ⟨firstPrice_equilibrium_isFeasible (fun i => (asymmetric_lo i).ge) hm hβ, fun hopt => ?_⟩
  set K := auctionMechanism (firstPrice (Fin 2) 0) β with hKdef
  have hK := hopt.1
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h0 : ∀ i, 0 ≤ (asymmetric i).lo := fun i => (asymmetric_lo i).ge
  have hq := (proposition_3_5 h0 hK).1.1 hopt
  -- the probability of winning
  have hR0 : ∀ x, rivalsCdf asymmetric 0 x = (asymmetric 1).cdf x := fun x => by
    have : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [rivalsCdf, this, Finset.prod_singleton]
  have hR1 : ∀ x, rivalsCdf asymmetric 1 x = (asymmetric 0).cdf x := fun x => by
    have : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [rivalsCdf, this, Finset.prod_singleton]
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hQ0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, K.Q asymmetric 0 x = 2 * x - x ^ 2 := fun x hx => by
    rw [Q_eq_rivalsCdf_all hK hq (i := 0) (x := x) ?_ ?_ hx, hR0, (example_3_2_cdf hx).2]
    · rw [asymmetric_lo, hR0, (example_3_2_cdf m0).2]; norm_num
    · rw [asymmetric_hi, hR0, (example_3_2_cdf m1).2]; norm_num
  have hQ1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, K.Q asymmetric 1 x = x ^ 2 := fun x hx => by
    rw [Q_eq_rivalsCdf_all hK hq (i := 1) (x := x) ?_ ?_ hx, hR1, (example_3_2_cdf hx).1]
    · rw [asymmetric_lo, hR1, (example_3_2_cdf m0).1]; norm_num
    · rw [asymmetric_hi, hR1, (example_3_2_cdf m1).1]; norm_num
  -- the winner pays his bid
  have hT : ∀ i x, K.T asymmetric i x = K.Q asymmetric i x * β i x := fun i x => by
    rw [DirectMechanism.Q, interimAlloc, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change (firstPrice (Fin 2) 0).payment _ i = _
    rw [Krishna.PrivateValues.firstPrice_payment, Function.update_self]
    rfl
  have hP0 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (2 * x - x ^ 2) * β 0 x = x * (2 * x - x ^ 2) - (x ^ 2 - x ^ 3 / 3) := fun x hx => by
    have h1 := hK.payment_le 0 (x := x) hx
    rw [DirectMechanism.U, asymmetric_lo, hT, hT, hQ0 x hx, hQ0 0 m0,
      intervalIntegral.integral_congr (g := fun s => 2 * s - s ^ 2) fun t ht => ?_] at h1
    · have i1 : IntervalIntegrable (fun s : ℝ => 2 * s) volume 0 x :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun s : ℝ => s ^ 2) volume 0 x :=
        (continuous_pow 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, integral_id,
        integral_pow] at h1
      norm_num at h1
      linarith
    · rw [Set.uIcc_of_le hx.1] at ht
      exact hQ0 t ⟨ht.1, ht.2.trans hx.2⟩
  have hP1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ 2 * β 1 x = x * x ^ 2 - x ^ 3 / 3 := fun x hx => by
    have h1 := hK.payment_le 1 (x := x) hx
    rw [DirectMechanism.U, asymmetric_lo, hT, hT, hQ1 x hx, hQ1 0 m0,
      intervalIntegral.integral_congr (g := fun s => s ^ 2) fun t ht => ?_, integral_pow] at h1
    · norm_num at h1
      linarith
    · rw [Set.uIcc_of_le hx.1] at ht
      exact hQ1 t ⟨ht.1, ht.2.trans hx.2⟩
  -- the values at which the wrong buyer wins
  obtain ⟨θ, h1, -, h2⟩ := exists_mem_rectangle asymmetric (a := ![19 / 20, 9 / 10])
    (b := ![1, 19 / 20]) (fun i => by rw [asymmetric_lo]; fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num)
    (fun i => by rw [asymmetric_hi]; fin_cases i <;> norm_num) hq
  have h3 : θ 0 ∈ Set.Ioo (19 / 20 : ℝ) 1 := h1 0
  have h4 : θ 1 ∈ Set.Ioo (9 / 10 : ℝ) (19 / 20) := h1 1
  have b0 : β 0 (θ 0) ≤ 1 / 2 := by
    have h5 := hP0 (θ 0) ⟨by linarith [h3.1], h3.2.le⟩
    have h6 : 0 < 2 * θ 0 - θ 0 ^ 2 := by nlinarith [h3.1, h3.2]
    refine le_of_mul_le_mul_left ?_ h6
    rw [h5]
    nlinarith [mul_nonneg (by linarith [h3.1] : (0 : ℝ) ≤ θ 0) (sq_nonneg (8 * θ 0 - 9)), h3.1]
  have b1 : 3 / 5 < β 1 (θ 1) := by
    have h5 := hP1 (θ 1) ⟨by linarith [h4.1], by linarith [h4.2]⟩
    have h6 : 0 < θ 1 ^ 2 := by have := h4.1; positivity
    refine lt_of_mul_lt_mul_left ?_ h6.le
    rw [h5]
    nlinarith [mul_pos h6 (by linarith [h4.1] : (0 : ℝ) < θ 1 - 9 / 10)]
  have h7 : K.q θ 0 = 1 := by
    rw [h2]
    refine welfareRule_eq_one fun j hj => ?_
    obtain rfl : j = 1 := by omega
    exact h4.2.trans h3.1
  have h8 : K.q θ 0 = 0 :=
    Krishna.PrivateValues.winProb_of_lt (j := 1) (lt_of_le_of_lt b0 (by linarith))
  rw [h7] at h8
  exact one_ne_zero h8

/-! ### An indirect implementation: a handicap for buyer 1 -/

/-- The inverse of `rivalValue`: the positive root of `3 x^2 + (1 - 3y) x - 1`. -/
noncomputable def handicapPrice (y : ℝ) : ℝ := (3 * y - 1 + √((3 * y - 1) ^ 2 + 12)) / 6

theorem handicapPrice_spec (y : ℝ) : 0 < handicapPrice y ∧
    3 * handicapPrice y ^ 2 + (1 - 3 * y) * handicapPrice y - 1 = 0 := by
  have h1 : 0 ≤ (3 * y - 1) ^ 2 + 12 := by positivity
  have h2 := Real.sq_sqrt h1
  have h3 : |3 * y - 1| < √((3 * y - 1) ^ 2 + 12) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have h4 := (abs_lt.1 h3).1
  constructor
  · rw [handicapPrice]; linarith
  · rw [handicapPrice]; linear_combination h2 / 12

/-- A value of buyer 1 is above the price `handicapPrice y` iff `rivalValue` of it is above `y`. -/
theorem handicapPrice_lt_iff {x : ℝ} (hx : 0 < x) (y : ℝ) :
    handicapPrice y < x ↔ y < rivalValue x := by
  obtain ⟨hu, he⟩ := handicapPrice_spec y
  set u := handicapPrice y
  have h1 : (rivalValue x - y) * (3 * x * u) = (x - u) * (3 * x * u + 1) := by
    rw [rivalValue]
    field_simp
    linear_combination x * he
  have h2 : 0 < 3 * x * u := by positivity
  have h3 : 0 < 3 * x * u + 1 := by positivity
  rw [← sub_pos, ← mul_pos_iff_of_pos_right h3, ← h1, mul_pos_iff_of_pos_right h2, sub_pos]

/-- The prices in the auction with a handicap. The bid `x` of buyer 1 counts as
`g(x) = x - 1 / (3x) + 1/3`, the bid of buyer 2 counts in full. The winner is the buyer whose bid
counts more, if it counts more than `1/3`, and he pays the smallest bid with which he would still
have won. -/
noncomputable def handicapPrices (θ : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then handicapPrice (max (θ 1) (1 / 3)) else max (rivalValue (θ 0)) (1 / 3)

theorem handicapPrices_isThreshold : IsThreshold asymmetric handicapPrices := by
  have hm : Measurable handicapPrice := by unfold handicapPrice; fun_prop
  have hr : Measurable rivalValue := by unfold rivalValue; fun_prop
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hsingle : ∀ θ, IsProfile asymmetric θ → handicapPrices θ 0 < θ 0 →
      ¬handicapPrices θ 1 < θ 1 := fun θ _ h1 h2 => by
    have h3 : handicapPrice (max (θ 1) (1 / 3)) < θ 0 := h1
    have h4 : max (rivalValue (θ 0)) (1 / 3) < θ 1 := h2
    have h5 := (handicapPrice_lt_iff ((handicapPrice_spec _).1.trans h3) _).1 h3
    exact absurd ((le_max_left _ _).trans_lt h5) ((le_max_left _ _).trans_lt h4).not_gt
  refine ⟨fun i => ?_, fun θ i z => ?_, fun θ hθ i => ?_, fun i => ⟨2, fun θ hθ => ?_⟩,
    fun θ hθ i j hij => ?_⟩
  · fin_cases i
    · exact hm.comp ((measurable_pi_apply 1).max measurable_const)
    · exact (hr.comp (measurable_pi_apply 0)).max measurable_const
  · fin_cases i
    · change handicapPrice (max (Function.update θ 0 z 1) (1 / 3)) = _
      rw [Function.update_of_ne h10]; rfl
    · change max (rivalValue (Function.update θ 1 z 0)) (1 / 3) = _
      rw [Function.update_of_ne h10.symm]; rfl
  · rw [asymmetric_lo]
    fin_cases i
    · exact (handicapPrice_spec _).1.le
    · exact le_trans (by norm_num) (le_max_right _ _)
  · have h0 : θ 0 ∈ Set.Icc (0 : ℝ) 1 := hθ 0
    have h1 : θ 1 ∈ Set.Icc (0 : ℝ) 1 := hθ 1
    fin_cases i
    · change |handicapPrice (max (θ 1) (1 / 3))| ≤ 2
      rw [abs_of_pos (handicapPrice_spec _).1]
      by_contra hc
      have h2 := (handicapPrice_lt_iff (x := 2) two_pos (max (θ 1) (1 / 3))).2 (by
        rw [rivalValue]
        exact lt_of_le_of_lt (max_le h1.2 (by norm_num)) (by norm_num))
      exact hc h2.le
    · change |max (rivalValue (θ 0)) (1 / 3)| ≤ 2
      rw [abs_of_nonneg (le_trans (by norm_num) (le_max_right _ _))]
      refine max_le ?_ (by norm_num)
      have : 0 ≤ 1 / (3 * θ 0) := by have := h0.1; positivity
      rw [rivalValue]; linarith [h0.2]
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hsingle θ hθ
    · exact fun h1 h2 => hsingle θ hθ h2 h1
    · exact absurd rfl hij

/-- **Problem 3.6 (d) for Example 3.2** (Börgers, p. 75). A sealed-bid auction with a handicap for
buyer 1 maximises expected revenue: the bid `x` of buyer 1 counts as `x - 1 / (3x) + 1/3`, the bid
of buyer 2 counts in full, the higher of the two wins if it counts more than `1/3`, and the winner
pays the smallest bid with which he would still have won. To bid the true value is optimal for each
buyer, whatever the other bids. -/
theorem example_3_2_handicap :
    IsRevenueOptimal asymmetric (thresholdMechanism handicapPrices) ∧
      ∀ θ i x z, x * (thresholdMechanism handicapPrices).q (Function.update θ i z) i -
          (thresholdMechanism handicapPrices).t (Function.update θ i z) i ≤
        x * (thresholdMechanism handicapPrices).q (Function.update θ i x) i -
          (thresholdMechanism handicapPrices).t (Function.update θ i x) i := by
  refine ⟨thresholdMechanism_isRevenueOptimal example_3_2_regular handicapPrices_isThreshold ?_,
    fun θ i x z => (thresholdMechanism_dominant handicapPrices_isThreshold θ i x z).1⟩
  filter_upwards [asymmetric_ae_mem] with θ hθ
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hpos : 0 < (asymmetric 0).virtualValue (θ 0) ↔ 1 / 3 < rivalValue (θ 0) := by
    rw [highVirtual_eq hθ.1]; constructor <;> intro h <;> linarith
  funext i
  fin_cases i
  · change (if handicapPrice (max (θ 1) (1 / 3)) < θ 0 then (1 : ℝ) else 0) =
      revenueRule asymmetric θ 0
    have e := handicapPrice_lt_iff hθ.1.1 (max (θ 1) (1 / 3))
    split_ifs with h
    · refine (winnerRule_eq_one (hpos.2 ((le_max_right _ _).trans_lt (e.1 h)))
        fun j hj => ?_).symm
      obtain rfl : j = 1 := by omega
      exact (equation_3_16 hθ.1 hθ.2).1.2 ((le_max_left _ _).trans_lt (e.1 h))
    · exact (winnerRule_eq_zero fun h' =>
        h (e.2 (max_lt ((equation_3_16 hθ.1 hθ.2).1.1 (h'.2 1 h10)) (hpos.1 h'.1)))).symm
  · change (if max (rivalValue (θ 0)) (1 / 3) < θ 1 then (1 : ℝ) else 0) =
      revenueRule asymmetric θ 1
    split_ifs with h
    · refine (winnerRule_eq_one ((equation_3_15 hθ.2).2.2 ((le_max_right _ _).trans_lt h))
        fun j hj => ?_).symm
      obtain rfl : j = 0 := by omega
      exact (equation_3_16 hθ.1 hθ.2).2.2 ((le_max_left _ _).trans_lt h)
    · exact (winnerRule_eq_zero fun h' => h (max_lt
        ((equation_3_16 hθ.1 hθ.2).2.1 (h'.2 0 h10.symm)) ((equation_3_15 hθ.2).2.1 h'.1))).symm

end Borgers.BayesianExamples
