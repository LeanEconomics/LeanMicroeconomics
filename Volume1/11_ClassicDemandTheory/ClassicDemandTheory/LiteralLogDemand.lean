/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.SmoothDemand
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Literal logarithmic demand and active-good switches

Kreps I, p. 275. The utility is exactly `log(x₁+1)+log(x₂+10)` and is Cⁿ for
every n on the nonnegative orthant and strictly concave there. The complete singleton
demand at unit prices has the printed switch at income 9, including zero income and
the switching point. Holding income 9 and the first price 1, the complete demand
also switches at second price 1. Both failures of differentiability are proved.

The two scalar tangent proofs are selected copies of `log_sub_log_le_tangent` and
`log_sub_log_lt_tangent` from Chapter 3 `ConsumerDemand/LogarithmicSupport.lean`,
revision `e7354d5fea2ab59de2b0aab0e2970354c0d1f1e5`; only names are adapted.
The ambient-domain weighted support, complete optimality criterion and literal
applications are new. Ordinary logarithms are used only at positive arguments.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Filter Topology

/-- The scalar logarithm lies below its tangent at any positive point. -/
theorem literal_log_tangent {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    Real.log z - Real.log x ≤ (z - x) / x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hz hx)
  rw [Real.log_div (ne_of_gt hz) (ne_of_gt hx)] at h
  convert h using 1
  field_simp

/-- The scalar logarithmic supporting inequality is strict away from its contact point. -/
theorem literal_log_tangent_strict {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (hne : z ≠ x) :
    Real.log z - Real.log x < (z - x) / x := by
  have hne' : z / x ≠ 1 := by
    intro h
    exact hne ((div_eq_one_iff_eq (ne_of_gt hx)).mp h)
  have h := Real.log_lt_sub_one_of_pos (div_pos hz hx) hne'
  rw [Real.log_div (ne_of_gt hz) (ne_of_gt hx)] at h
  convert h using 1
  field_simp

/-- A weighted shifted logarithmic utility, interpreted on its positive-argument domain. -/
noncomputable def literalLogUtility {k : ℕ} (a g x : Fin k → ℝ) : ℝ :=
  ∑ i, a i * Real.log (x i + g i)

/-- Nonnegative bundles at which every shifted logarithm has a positive argument. -/
def literalLogDomain {k : ℕ} (g : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {x | x ∈ nonnegOrthant k ∧ ∀ i, 0 < x i + g i}

/-- The complete consumer optimum on the logarithm domain and the original linear budget. -/
def literalLogDemand {k : ℕ} (a g p : Fin k → ℝ) (y : ℝ) : Set (Fin k → ℝ) :=
  {x | x ∈ literalLogDomain g ∧ p ⬝ᵥ x ≤ y ∧
    ∀ z ∈ literalLogDomain g, p ⬝ᵥ z ≤ y → literalLogUtility a g z ≤ literalLogUtility a g x}

/-- Positive weights give a strict supporting inequality between distinct admissible bundles. -/
theorem literalLog_support_strict {k : ℕ} {a g x z : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) (hx : x ∈ literalLogDomain g) (hz : z ∈ literalLogDomain g)
    (hne : z ≠ x) : literalLogUtility a g z - literalLogUtility a g x <
      ∑ i, (a i / (x i + g i)) * (z i - x i) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  rw [literalLogUtility, literalLogUtility, ← Finset.sum_sub_distrib]
  apply Finset.sum_lt_sum
  · intro i _
    have h := mul_le_mul_of_nonneg_left (literal_log_tangent (hx.2 i) (hz.2 i)) (ha i).le
    convert h using 1 <;> ring
  · refine ⟨j, Finset.mem_univ _, ?_⟩
    have h := mul_lt_mul_of_pos_left
      (literal_log_tangent_strict (hx.2 j) (hz.2 j) (fun h => hj (add_right_cancel h))) (ha j)
    convert h using 1 <;> ring

/-- Global logarithmic support turns budget exhaustion and complementary slackness into unique
demand. -/
theorem literalLogDemand_singleton {k : ℕ} {a g p x : Fin k → ℝ} {y lam : ℝ}
    (ha : ∀ i, 0 < a i) (hx : x ∈ literalLogDomain g) (hlam : 0 ≤ lam)
    (hb : p ⬝ᵥ x = y) (hfoc : ∀ i, a i / (x i + g i) ≤ lam * p i)
    (hc : ∀ i, 0 < x i → a i / (x i + g i) = lam * p i) :
    literalLogDemand a g p y = {x} := by
  have hstrict : ∀ z ∈ literalLogDomain g, p ⬝ᵥ z ≤ y → z ≠ x →
      literalLogUtility a g z < literalLogUtility a g x := by
    intro z hz hzb hne
    have h := literalLog_support_strict ha hx hz hne
    have hsum : (∑ i, a i / (x i + g i) * (z i - x i)) ≤
        lam * (p ⬝ᵥ z - p ⬝ᵥ x) := by
      simp only [dotProduct, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro i _
      have he : a i / (x i + g i) * x i = lam * p i * x i := by
        rcases (hx.1 i).lt_or_eq with hi | hi
        · rw [hc i hi]
        · rw [← hi]; ring
      have hz0 := mul_le_mul_of_nonneg_right (hfoc i) (hz.1 i)
      nlinarith
    rw [hb] at hsum
    have hn := mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hzb)
    linarith
  apply Set.Subset.antisymm
  · intro z hz
    apply Set.mem_singleton_iff.mpr
    by_contra hn
    exact (not_lt_of_ge (hz.2.2 x hx hb.le)) (hstrict z hz.1 hz.2.1 hn)
  · intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    refine ⟨hx, hb.le, fun z hz hzb => ?_⟩
    by_cases hn : z = x
    · rw [hn]
    · exact (hstrict z hz hzb hn).le

/-- With positive shifts, the logarithmic domain is the full consumer orthant. -/
theorem literalLogDemand_eq_walrasian {k : ℕ} (a g p : Fin k → ℝ) (y : ℝ)
    (hg : ∀ i, 0 < g i) :
    literalLogDemand a g p y = walrasianDemand (literalLogUtility a g) p y := by
  have he : literalLogDomain g = nonnegOrthant k := by
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, fun i => add_pos_of_nonneg_of_pos (h i) (hg i)⟩⟩
  ext x
  simp only [literalLogDemand, Set.mem_ofPred_eq, he, mem_walrasianDemand_iff]
  constructor
  · rintro ⟨hx, hb, ho⟩
    exact ⟨⟨hx, hb⟩, fun z hz => ho z hz.1 hz.2⟩
  · rintro ⟨⟨hx, hb⟩, ho⟩
    exact ⟨hx, hb, fun z hz hzb => ho z ⟨hz, hzb⟩⟩

/-- The literal two-good utility on p. 275. -/
noncomputable def switchingLogUtility (x : Fin 2 → ℝ) : ℝ :=
  Real.log (x 0 + 1) + Real.log (x 1 + 10)

/-- The printed unit-price demand formula, with the corner branch including income 9. -/
noncomputable def switchingLogBundle (y : ℝ) : Fin 2 → ℝ :=
  if y ≤ 9 then ![y, 0] else ![(y + 9) / 2, (y - 9) / 2]

/-- The utility has continuous derivatives of every order on the whole nonnegative orthant. -/
theorem switchingLog_contDiffOn (n : WithTop ℕ∞) :
    ContDiffOn ℝ n switchingLogUtility (nonnegOrthant 2) := by
  intro x hx
  have h0 : x 0 + 1 ≠ 0 := by have := hx 0; linarith
  have h1 : x 1 + 10 ≠ 0 := by have := hx 1; linarith
  exact (((contDiffAt_apply ℝ ℝ 0 x).add contDiffAt_const).log h0).add
    (((contDiffAt_apply ℝ ℝ 1 x).add contDiffAt_const).log h1) |>.contDiffWithinAt

/-- The literal shifted-log utility is strictly concave on the nonnegative orthant. -/
theorem switchingLog_strictConcave :
    StrictConcaveOn ℝ (nonnegOrthant 2) switchingLogUtility := by
  refine ⟨convex_nonnegOrthant 2, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hx0 : 0 < x 0 + 1 := by have := hx 0; linarith
  have hx1 : 0 < x 1 + 10 := by have := hx 1; linarith
  have hy0 : 0 < y 0 + 1 := by have := hy 0; linarith
  have hy1 : 0 < y 1 + 10 := by have := hy 1; linarith
  have hm (i : Fin 2) (c : ℝ) : (a • x + b • y) i + c =
      a * (x i + c) + b * (y i + c) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [congrArg (fun t : ℝ => t * c) hab]
  have h0 := strictConcaveOn_log_Ioi.concaveOn.2 hx0 hy0 ha.le hb.le hab
  have h1 := strictConcaveOn_log_Ioi.concaveOn.2 hx1 hy1 ha.le hb.le hab
  simp only [smul_eq_mul] at h0 h1
  simp only [switchingLogUtility, hm, smul_eq_mul]
  by_cases he : x 0 = y 0
  · have hn : x 1 + 10 ≠ y 1 + 10 := by
      intro he1
      apply hxy
      funext i
      fin_cases i
      · exact he
      · exact add_right_cancel he1
    have h := strictConcaveOn_log_Ioi.2 hx1 hy1 hn ha hb hab
    simp only [smul_eq_mul] at h
    linarith
  · have h := strictConcaveOn_log_Ioi.2 hx0 hy0 (fun h => he (add_right_cancel h)) ha hb hab
    simp only [smul_eq_mul] at h
    linarith

/-- At income from zero through 9, only the first good is consumed. -/
theorem switchingLog_demand_low {y : ℝ} (hy : 0 ≤ y) (hy9 : y ≤ 9) :
    walrasianDemand switchingLogUtility ![1, 1] y = {![y, 0]} := by
  have he : switchingLogUtility = literalLogUtility ![1, 1] ![1, 10] := by
    funext x
    simp [switchingLogUtility, literalLogUtility, Fin.sum_univ_succ]
  rw [he, ← literalLogDemand_eq_walrasian _ _ _ _ (by intro i; fin_cases i <;> norm_num)]
  apply literalLogDemand_singleton (lam := 1 / (y + 1))
  · intro i; fin_cases i <;> norm_num
  · constructor
    · intro i; fin_cases i <;> norm_num; exact hy
    · intro i; fin_cases i <;> norm_num; linarith
  · positivity
  · simp [dotProduct, Fin.sum_univ_succ]
  · intro i; fin_cases i <;> norm_num
    · rw [← one_div]
      apply (le_div_iff₀ (by linarith : 0 < y + 1)).mpr
      linarith
  · intro i hi; fin_cases i
    · simp
    · norm_num at hi

/-- At income at least 9, the two shifted consumptions coincide. -/
theorem switchingLog_demand_high {y : ℝ} (hy : 9 ≤ y) :
    walrasianDemand switchingLogUtility ![1, 1] y = { ![(y + 9) / 2, (y - 9) / 2]} := by
  have he : switchingLogUtility = literalLogUtility ![1, 1] ![1, 10] := by
    funext x
    simp [switchingLogUtility, literalLogUtility, Fin.sum_univ_succ]
  rw [he, ← literalLogDemand_eq_walrasian _ _ _ _ (by intro i; fin_cases i <;> norm_num)]
  apply literalLogDemand_singleton (lam := 2 / (y + 11))
  · intro i; fin_cases i <;> norm_num
  · constructor
    · intro i; fin_cases i <;> norm_num <;> linarith
    · intro i; fin_cases i <;> norm_num <;> linarith
  · positivity
  · simp [dotProduct, Fin.sum_univ_succ]; ring
  · intro i; fin_cases i <;> norm_num
    all_goals have h : y + 11 ≠ 0 := by linarith
    all_goals have h' : 11 + y ≠ 0 := by linarith
    all_goals apply le_of_eq
    all_goals field_simp
    all_goals ring_nf
    all_goals field_simp
    all_goals ring
  · intro i _; fin_cases i <;> norm_num
    all_goals have h : y + 11 ≠ 0 := by linarith
    all_goals have h' : 11 + y ≠ 0 := by linarith
    all_goals field_simp
    all_goals ring_nf
    all_goals field_simp
    all_goals ring

/-- The complete singleton demand is exactly the printed piecewise formula at every nonnegative
income. -/
theorem switchingLog_demand {y : ℝ} (hy : 0 ≤ y) :
    walrasianDemand switchingLogUtility ![1, 1] y = {switchingLogBundle y} := by
  by_cases h : y ≤ 9
  · simpa only [switchingLogBundle, ite_eq_left h] using switchingLog_demand_low hy h
  · simpa only [switchingLogBundle, ite_eq_right h] using
      switchingLog_demand_high (le_of_not_ge h)

/-- The second consumption coordinate is an explicit translated absolute-value kink. -/
theorem switchingLog_second_abs (y : ℝ) :
    switchingLogBundle y 1 = (|y - 9| + (y - 9)) / 4 := by
  by_cases h : y ≤ 9
  · simp [switchingLogBundle, h, abs_of_nonpos (sub_nonpos.mpr h)]
  · rw [switchingLogBundle, ite_eq_right h, abs_of_pos (sub_pos.mpr (lt_of_not_ge h))]
    dsimp
    ring

/-- Actual demand fails to be differentiable in income at 9. -/
theorem switchingLog_not_differentiable : ¬ DifferentiableAt ℝ switchingLogBundle 9 := by
  intro h
  have hcoord : DifferentiableAt ℝ (fun y => switchingLogBundle y 1) 9 :=
    (differentiableAt_pi.mp h) 1
  have he : (fun y => 4 * switchingLogBundle y 1 - (y - 9)) = fun y : ℝ => |y - 9| := by
    funext y
    rw [switchingLog_second_abs]
    ring
  have h' := (hcoord.const_mul 4).sub (differentiableAt_id.sub_const 9)
  change DifferentiableAt ℝ (fun y => 4 * switchingLogBundle y 1 - (y - 9)) 9 at h'
  rw [he] at h'
  have hg : DifferentiableAt ℝ (fun t : ℝ => t + 9) 0 := differentiableAt_id.add_const 9
  have hb : DifferentiableAt ℝ (fun y : ℝ => |y - 9|) (0 + 9) := by simpa using h'
  have h'' := hb.comp 0 hg
  apply not_differentiableAt_abs_zero
  simpa only [Function.comp_def, add_sub_cancel_right] using h''

/-- At income 9 and first price 1, demand switches when the second price passes 1. -/
noncomputable def switchingPriceBundle (p : ℝ) : Fin 2 → ℝ :=
  if 1 ≤ p then ![9, 0] else ![4 + 5 * p, 5 / p - 5]

/-- A second price at least 1 leaves the entire income spent on the first good. -/
theorem switchingLog_price_high {p : ℝ} (hp : 1 ≤ p) :
    walrasianDemand switchingLogUtility ![1, p] 9 = {![9, 0]} := by
  have he : switchingLogUtility = literalLogUtility ![1, 1] ![1, 10] := by
    funext x
    simp [switchingLogUtility, literalLogUtility, Fin.sum_univ_succ]
  rw [he, ← literalLogDemand_eq_walrasian _ _ _ _ (by intro i; fin_cases i <;> norm_num)]
  apply literalLogDemand_singleton (lam := 1 / 10)
  · intro i; fin_cases i <;> norm_num
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  · norm_num
  · norm_num [dotProduct, Fin.sum_univ_succ]
  · intro i; fin_cases i <;> norm_num; exact hp
  · intro i hi; fin_cases i <;> norm_num at *

/-- A second price below 1 makes both goods consumed, with these exact quantities. -/
theorem switchingLog_price_low {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    walrasianDemand switchingLogUtility ![1, p] 9 = {![4 + 5 * p, 5 / p - 5]} := by
  have he : switchingLogUtility = literalLogUtility ![1, 1] ![1, 10] := by
    funext x
    simp [switchingLogUtility, literalLogUtility, Fin.sum_univ_succ]
  rw [he, ← literalLogDemand_eq_walrasian _ _ _ _ (by intro i; fin_cases i <;> norm_num)]
  have hd : 0 < 5 + 5 * p := by positivity
  have hx1 : 0 ≤ 5 / p - 5 := by
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hp).mpr
    linarith
  have hg0 : 1 / (4 + 5 * p + 1) = 1 / (5 + 5 * p) := by congr 1; ring
  have hg1 : 1 / (5 / p - 5 + 10) = 1 / (5 + 5 * p) * p := by
    have heq : 5 / p - 5 + 10 = (5 + 5 * p) / p := by field_simp; ring
    rw [heq]
    field_simp
  apply literalLogDemand_singleton (lam := 1 / (5 + 5 * p))
  · intro i; fin_cases i <;> norm_num
  · constructor
    · intro i; fin_cases i
      · change 0 ≤ 4 + 5 * p
        positivity
      · exact hx1
    · intro i; fin_cases i
      · change 0 < 4 + 5 * p + 1
        positivity
      · change 0 < 5 / p - 5 + 10
        linarith
  · positivity
  · simp [dotProduct, Fin.sum_univ_succ]
    field_simp
    ring
  · intro i; fin_cases i
    · change 1 / (4 + 5 * p + 1) ≤ 1 / (5 + 5 * p) * 1
      simpa only [mul_one] using hg0.le
    · exact hg1.le
  · intro i _; fin_cases i
    · change 1 / (4 + 5 * p + 1) = 1 / (5 + 5 * p) * 1
      simpa only [mul_one] using hg0
    · exact hg1

/-- The literal price experiment on p. 275 gives this complete demand for every positive second
price. -/
theorem switchingLog_price_demand {p : ℝ} (hp : 0 < p) :
    walrasianDemand switchingLogUtility ![1, p] 9 = {switchingPriceBundle p} := by
  by_cases h : 1 ≤ p
  · simpa only [switchingPriceBundle, ite_eq_left h] using switchingLog_price_high h
  · simpa only [switchingPriceBundle, ite_eq_right h] using
      switchingLog_price_low hp (le_of_not_ge h)

/-- The first quantity in the price experiment has an explicit absolute-value representation. -/
theorem switchingPrice_first_abs (p : ℝ) :
    switchingPriceBundle p 0 = (13 + 5 * p - 5 * |p - 1|) / 2 := by
  by_cases h : 1 ≤ p
  · rw [switchingPriceBundle, ite_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    dsimp
    ring
  · rw [switchingPriceBundle, ite_eq_right h, abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
    dsimp
    ring

/-- At income 9 and first price 1, actual demand is not differentiable at second price 1. -/
theorem switchingLog_price_not_differentiable :
    ¬ DifferentiableAt ℝ switchingPriceBundle 1 := by
  intro h
  have hcoord : DifferentiableAt ℝ (fun p => switchingPriceBundle p 0) 1 :=
    (differentiableAt_pi.mp h) 0
  have he : (fun p => (13 + 5 * p - 2 * switchingPriceBundle p 0) / 5) =
      fun p : ℝ => |p - 1| := by
    funext p
    rw [switchingPrice_first_abs]
    ring
  have h' : DifferentiableAt ℝ
      (fun p => (13 + 5 * p - 2 * switchingPriceBundle p 0) / 5) 1 :=
    (((differentiableAt_const (c := (13 : ℝ))).add (differentiableAt_id.const_mul 5)).sub
      (hcoord.const_mul 2)).div_const 5
  rw [he] at h'
  have hg : DifferentiableAt ℝ (fun t : ℝ => t + 1) 0 := differentiableAt_id.add_const 1
  have hb : DifferentiableAt ℝ (fun p : ℝ => |p - 1|) (0 + 1) := by simpa using h'
  have h'' := hb.comp 0 hg
  apply not_differentiableAt_abs_zero
  simpa only [Function.comp_def, add_sub_cancel_right] using h''


end Kreps.ClassicDemandTheory
