/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.ResourceBoundedExistence

/-!
# Constant returns and the bounded-resource condition

Kreps I, pp. 332 and 345. Equilibrium profit vanishes under constant returns. The
literal reciprocal conversion examples with output ratios `1.1` and `1` violate the
resource bound even though the technologies are closed convex cones containing zero.
-/

namespace Kreps.GeneralEquilibrium

open scoped BigOperators

/-- The constant-returns observation on p. 332, in the nonnegative-scaling form of
Chapter 9's `ConstantReturns`: profit maximization and ray closure force zero profit. -/
theorem constantReturns_equilibrium_profit_zero {H F : Type*} [Fintype H] [Fintype F]
    {k : ℕ} {E : Economy H F k} {p x z} (hW : WalrasianEquilibrium E p x z) (f : F)
    (hscale : ∀ y ∈ E.production f, ∀ t : ℝ, 0 ≤ t → t • y ∈ E.production f) :
    p ⬝ᵥ z f = 0 := by
  have hzero : (0 : Fin k → ℝ) ∈ E.production f := by
    simpa only [zero_smul] using hscale (z f) (hW.production_mem f) 0 le_rfl
  have hnon := hW.firm_optimal f 0 hzero
  have hdouble := hW.firm_optimal f ((2 : ℝ) • z f)
    (hscale (z f) (hW.production_mem f) 2 (by norm_num))
  simp only [dotProduct_zero] at hnon
  simp only [dotProduct_smul, smul_eq_mul] at hdouble
  linarith

/-- Positive ray closure suffices under the standing closed-technology assumption;
zero production is derived by taking the limit of smaller positive rescalings. -/
theorem positiveConstantReturns_equilibrium_profit_zero {H F : Type*}
    [Fintype H] [Fintype F] {k : ℕ} {E : Economy H F k} {p x z}
    (hW : WalrasianEquilibrium E p x z) (f : F) (hclosed : IsClosed (E.production f))
    (hscale : ∀ y ∈ E.production f, ∀ t : ℝ, 0 < t → t • y ∈ E.production f) :
    p ⬝ᵥ z f = 0 := by
  have hlim : Filter.Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • z f)
      Filter.atTop (nhds (0 : Fin k → ℝ)) := by
    simpa only [zero_smul] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul
      (tendsto_const_nhds (x := z f))
  have hzero := hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n =>
    hscale (z f) (hW.production_mem f) (1 / ((n : ℝ) + 1)) (by positivity))
  apply constantReturns_equilibrium_profit_zero hW f
  intro y hy t ht
  rcases lt_or_eq_of_le ht with ht | hzeroT
  · exact hscale y hy t ht
  · simpa only [← hzeroT, zero_smul] using hzero

/-- A technology converts input good `i` to output good `j` at a fixed ratio. -/
def conversionRay (r : ℝ) (i j : Fin 2) : Set (Fin 2 → ℝ) :=
  {z | z i ≤ 0 ∧ z j = -r * z i}

/-- These constant-returns technologies are closed. -/
theorem conversionRay_closed (r : ℝ) (i j : Fin 2) : IsClosed (conversionRay r i j) :=
  (isClosed_le (continuous_apply i) continuous_const).inter
    (isClosed_eq (continuous_apply j) (by fun_prop))

/-- These technologies are convex. -/
theorem conversionRay_convex (r : ℝ) (i j : Fin 2) : Convex ℝ (conversionRay r i j) := by
  intro x hx y hy a b ha hb _
  constructor
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx.1)
      (mul_nonpos_of_nonneg_of_nonpos hb hy.1)
  · change a * x j + b * y j = -r * (a * x i + b * y i)
    rw [hx.2, hy.2]
    ring

/-- Every nonnegative rescaling of a conversion plan is feasible. -/
theorem conversionRay_scale (r : ℝ) (i j : Fin 2) {z : Fin 2 → ℝ}
    (hz : z ∈ conversionRay r i j) {t : ℝ} (ht : 0 ≤ t) :
    t • z ∈ conversionRay r i j := by
  refine ⟨mul_nonpos_of_nonneg_of_nonpos ht hz.1, ?_⟩
  change t * z j = -r * (t * z i)
  rw [hz.2]
  ring

/-- Zero production is feasible. -/
theorem conversionRay_zero (r : ℝ) (i j : Fin 2) : (0 : Fin 2 → ℝ) ∈ conversionRay r i j := by
  constructor <;> simp

/-- The first firm converts good 1 to 2; the second converts good 2 to 1. -/
def reciprocalTechnology (r : ℝ) (f : Fin 2) : Set (Fin 2 → ℝ) :=
  if f = 0 then conversionRay r 0 1 else conversionRay r 1 0

/-- Both technologies are closed, convex, contain zero and have constant returns. -/
theorem reciprocalTechnology_properties (r : ℝ) (f : Fin 2) :
    IsClosed (reciprocalTechnology r f) ∧ Convex ℝ (reciprocalTechnology r f) ∧
      (0 : Fin 2 → ℝ) ∈ reciprocalTechnology r f ∧
      ∀ z ∈ reciprocalTechnology r f, ∀ t : ℝ, 0 ≤ t → t • z ∈ reciprocalTechnology r f := by
  unfold reciprocalTechnology
  split_ifs <;> exact ⟨conversionRay_closed _ _ _, conversionRay_convex _ _ _,
    conversionRay_zero _ _ _, fun _ hz _ ht => conversionRay_scale _ _ _ hz ht⟩

/-- Both firms operate at the same nonnegative input scale. -/
def reciprocalPlans (r t : ℝ) (f : Fin 2) : Fin 2 → ℝ :=
  if f = 0 then ![-t, r * t] else ![r * t, -t]

/-- Equal-scale plans are feasible in each technology. -/
theorem reciprocalPlans_feasible (r : ℝ) {t : ℝ} (ht : 0 ≤ t) (f : Fin 2) :
    reciprocalPlans r t f ∈ reciprocalTechnology r f := by
  fin_cases f <;> simp [reciprocalPlans, reciprocalTechnology, conversionRay, ht]

/-- The two firms together produce `(r-1)t` units of each commodity. -/
theorem reciprocalPlans_aggregate (r t : ℝ) (i : Fin 2) :
    ∑ f, reciprocalPlans r t f i = (r - 1) * t := by
  fin_cases i <;> simp [reciprocalPlans, Fin.sum_univ_two] <;> ring

/-- At any ratio at least one, resource-feasible plans have no uniform bound. -/
theorem reciprocalTechnology_no_resource_bound {r : ℝ} (hr : 1 ≤ r)
    (e : Fin 2 → ℝ) (he : ∀ i, 0 ≤ e i) :
    ¬ ∃ B : ℝ, ∀ z : Fin 2 → Fin 2 → ℝ,
      (∀ f, z f ∈ reciprocalTechnology r f) →
      (∀ i, 0 ≤ e i + ∑ f, z f i) → ∀ f, euclideanBundleNorm (z f) ≤ B := by
  rintro ⟨B, hB⟩
  let t : ℝ := max B 0 + 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hBt : B < t := by have := le_max_left B 0; dsimp [t]; linarith
  have hag : ∀ i, 0 ≤ e i + ∑ f, reciprocalPlans r t f i := by
    intro i
    rw [reciprocalPlans_aggregate]
    exact add_nonneg (he i) (mul_nonneg (sub_nonneg.mpr hr) ht)
  have hnorm := coordinate_abs_le_euclideanBundleNorm (reciprocalPlans r t 0) 0
  change |(-t : ℝ)| ≤ euclideanBundleNorm (reciprocalPlans r t 0) at hnorm
  rw [abs_neg, abs_of_nonneg ht] at hnorm
  have hbound := hB (reciprocalPlans r t) (reciprocalPlans_feasible r ht) hag 0
  linarith

/-- The literal `1.1`-for-one perpetual-motion example on p. 345. -/
theorem perpetualMotion_11_tenths (e : Fin 2 → ℝ) (he : ∀ i, 0 ≤ e i) :
    ¬ ∃ B : ℝ, ∀ z : Fin 2 → Fin 2 → ℝ,
      (∀ f, z f ∈ reciprocalTechnology (11 / 10) f) →
      (∀ i, 0 ≤ e i + ∑ f, z f i) → ∀ f, euclideanBundleNorm (z f) ≤ B :=
  reciprocalTechnology_no_resource_bound (by norm_num) e he

/-- The literal one-for-one knife-edge example also violates the bound on individual plans. -/
theorem perpetualMotion_one_for_one (e : Fin 2 → ℝ) (he : ∀ i, 0 ≤ e i) :
    ¬ ∃ B : ℝ, ∀ z : Fin 2 → Fin 2 → ℝ,
      (∀ f, z f ∈ reciprocalTechnology 1 f) →
      (∀ i, 0 ≤ e i + ∑ f, z f i) → ∀ f, euclideanBundleNorm (z f) ≤ B :=
  reciprocalTechnology_no_resource_bound le_rfl e he

end Kreps.GeneralEquilibrium
