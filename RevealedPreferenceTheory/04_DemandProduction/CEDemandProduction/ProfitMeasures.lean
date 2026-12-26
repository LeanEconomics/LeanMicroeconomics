/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEDemandProduction.ProductionSets
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Set.Card

/-!
# Nonlinear profit functions, envy-freeness and measures of violation

Chambers and Echenique, *Revealed Preference Theory*, §6.2.0.1 (pp. 90-91) and §6.2.2 (p. 93):
Theorem 6.9 for nonlinear pricing, its reading as a characterisation of envy-free allocations, the
technology under which as many observations as possible maximize profit, and Varian's measure of
inefficiency. The convexity of the profit function (p. 92) is included.
-/

namespace CE.DemandProduction

/-! ### Nonlinear pricing -/

/-- A production dataset with **nonlinear pricing** (Chambers-Echenique, p. 90): net production
vectors `y k` and weakly increasing continuous profit functions `g k`. -/
structure NonlinearData (κ ι : Type*) where
  /-- the observed net production vectors -/
  y : κ → ι → ℝ
  /-- the profit functions -/
  g : κ → (ι → ℝ) → ℝ
  monotone : ∀ k, Monotone (g k)
  continuous : ∀ k, Continuous (g k)

/-- `Y` rationalizes the data with nonlinear pricing, p. 90. -/
def NonlinearData.Rationalizes {κ ι : Type*} (Y : Set (ι → ℝ)) (D : NonlinearData κ ι) : Prop :=
  (∀ k, D.y k ∈ Y) ∧ ∀ k, ∀ y ∈ Y, D.g k y ≤ D.g k (D.y k)

/-- **Theorem 6.9** (Chambers-Echenique, p. 90), for any number of observations. The following are
equivalent: (I) `g k (y k) ≥ g k (y j)` for all `j, k`; (II) the data are rationalizable; (III) they
are rationalizable by a closed and comprehensive production set. -/
theorem theorem_6_9 {κ ι : Type*} (D : NonlinearData κ ι) :
    [∀ j k, D.g k (D.y j) ≤ D.g k (D.y k),
      ∃ Y, D.Rationalizes Y,
      ∃ Y, IsClosed Y ∧ IsLowerSet Y ∧ D.Rationalizes Y].TFAE := by
  tfae_have 1 → 3 := fun h => by
    refine ⟨{y | ∀ k, D.g k y ≤ D.g k (D.y k)}, ?_, fun x y hyx hx k =>
      (D.monotone k hyx).trans (hx k), fun j k => h j k, fun k y hy => hy k⟩
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le (D.continuous k) continuous_const
  tfae_have 3 → 2 := fun ⟨Y, _, _, h⟩ => ⟨Y, h⟩
  tfae_have 2 → 1 := fun ⟨_, h⟩ j k => h.2 k _ (h.1 j)
  tfae_finish

/-- Linear prices are the special case `g k y = p k · y`. -/
def ProductionData.toNonlinear {κ ι : Type*} [Fintype ι] (D : ProductionData κ ι) :
    NonlinearData κ ι where
  y := D.y
  g := fun k y => D.p k ⬝ᵥ y
  monotone := fun k _ _ h => cost_dot_le (D.price_pos k) h
  continuous := fun k => by
    simp only [dotProduct]
    fun_prop

theorem ProductionData.toNonlinear_rationalizes {κ ι : Type*} [Fintype ι]
    (D : ProductionData κ ι) (Y : Set (ι → ℝ)) :
    D.toNonlinear.Rationalizes Y ↔ D.Rationalizes Y := Iff.rfl

/-- An allocation `y` is **envy-free** for the utilities `g` if nobody prefers the consumption of
somebody else, p. 91. -/
def EnvyFree {κ X : Type*} (g : κ → X → ℝ) (y : κ → X) : Prop :=
  ∀ j k, g k (y j) ≤ g k (y k)

/-- **Envy-free allocations** (p. 91) are those for which there is one set from which every agent
chooses her consumption by maximizing utility. No assumption on consumptions, utilities or the
number of agents is needed. -/
theorem claim_6_2_envyFree {κ X : Type*} (g : κ → X → ℝ) (y : κ → X) :
    EnvyFree g y ↔ ∃ Y : Set X, ∀ k, y k ∈ Y ∧ ∀ z ∈ Y, g k z ≤ g k (y k) := by
  refine ⟨fun h => ⟨Set.range y, fun k => ⟨⟨k, rfl⟩, ?_⟩⟩, fun ⟨Y, h⟩ j k =>
    (h k).2 _ (h j).1⟩
  rintro _ ⟨j, rfl⟩
  exact h j k

/-- An envy-free allocation with different consumptions and nonlinear utilities: `(1, 2)` for the
utility `min {2 a, b}` and `(2, 1)` for `min {a, 2 b}`. -/
theorem theorem_6_9_instance : ∃ D : NonlinearData (Fin 2) (Fin 2), Function.Injective D.y ∧
    EnvyFree D.g D.y := by
  let D : NonlinearData (Fin 2) (Fin 2) :=
    { y := ![![1, 2], ![2, 1]]
      g := ![fun x => min (2 * x 0) (x 1), fun x => min (x 0) (2 * x 1)]
      monotone := fun k x y h => by
        have h0 := h 0
        have h1 := h 1
        fin_cases k
        · exact min_le_min (by linarith) h1
        · exact min_le_min h0 (by linarith)
      continuous := fun k => by
        fin_cases k
        · change Continuous fun x : Fin 2 → ℝ => min (2 * x 0) (x 1)
          fun_prop
        · change Continuous fun x : Fin 2 → ℝ => min (x 0) (2 * x 1)
          fun_prop }
  refine ⟨D, fun j k h => ?_, fun j k => ?_⟩
  · have := congrFun h 0
    fin_cases j <;> fin_cases k <;> first | rfl | exact absurd this (by norm_num [D])
  · fin_cases j <;> fin_cases k <;> norm_num [D]

/-! ### The profit function -/

/-- **The profit function is convex** (p. 92): for any nonempty production set the largest profit is
a convex function of prices, on the convex set of prices at which profits are bounded. -/
theorem claim_6_2_1_profit_convex {ι : Type*} [Fintype ι] {Y : Set (ι → ℝ)} (hY : Y.Nonempty) :
    ConvexOn ℝ {p : ι → ℝ | BddAbove ((fun y => p ⬝ᵥ y) '' Y)}
      fun p => sSup ((fun y => p ⬝ᵥ y) '' Y) := by
  have key : ∀ p ∈ {p : ι → ℝ | BddAbove ((fun y => p ⬝ᵥ y) '' Y)},
      ∀ q ∈ {p : ι → ℝ | BddAbove ((fun y => p ⬝ᵥ y) '' Y)}, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ∀ y ∈ Y, (a • p + b • q) ⬝ᵥ y ≤ a * sSup ((fun y => p ⬝ᵥ y) '' Y) +
        b * sSup ((fun y => q ⬝ᵥ y) '' Y) := fun p hp q hq a b ha hb y hy => by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_csSup hp ⟨y, hy, rfl⟩) ha)
      (mul_le_mul_of_nonneg_left (le_csSup hq ⟨y, hy, rfl⟩) hb)
  refine ⟨fun p hp q hq a b ha hb _ => ⟨a * sSup ((fun y => p ⬝ᵥ y) '' Y) +
    b * sSup ((fun y => q ⬝ᵥ y) '' Y), ?_⟩, fun p hp q hq a b ha hb _ => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact key p hp q hq a b ha hb y hy
  · refine csSup_le (hY.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact key p hp q hq a b ha hb y hy

namespace ProductionData

variable {κ ι : Type*} [Fintype ι]

/-! ### Measuring violations, p. 93 -/

/-- The observations that maximize profit over `Y`. -/
def profitMaximizers (D : ProductionData κ ι) (Y : Set (ι → ℝ)) : Set κ :=
  {k | ∀ y ∈ Y, D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.y k}

variable (D : ProductionData κ ι)

/-- Over the lower production set an observation maximizes profit iff it does so among the observed
vectors. -/
theorem profitMaximizers_lower :
    D.profitMaximizers D.lowerProduction = {k | ∀ j, D.p k ⬝ᵥ D.y j ≤ D.p k ⬝ᵥ D.y k} := by
  ext k
  constructor
  · exact fun h j => h _ ((claim_6_2_hull_least _).1.2.2 ⟨j, rfl⟩)
  · intro h
    obtain ⟨-, h2, h3⟩ := halfspaces_spec (κ := Unit) (p := fun _ => D.p k)
      (fun _ => D.price_pos k) fun _ => D.p k ⬝ᵥ D.y k
    have := (claim_6_2_hull_least (Set.range D.y)).2 ⟨h2, h3, by
      rintro _ ⟨j, rfl⟩ -
      exact h j⟩
    exact fun y hy => this hy ()

/-- **Banker and Maindiratta** (p. 93). All observed vectors are feasible in the lower production
set, and as many of them as possible maximize profit: every observation that maximizes profit over
some production set containing the data does so over the lower one, whether or not the data are
rationalizable. -/
theorem claim_6_2_2_lower_optimal :
    (∀ k, D.y k ∈ D.lowerProduction) ∧ ∀ Y : Set (ι → ℝ), (∀ k, D.y k ∈ Y) →
      D.profitMaximizers Y ⊆ D.profitMaximizers D.lowerProduction ∧
      (Finite κ → (D.profitMaximizers Y).ncard ≤
        (D.profitMaximizers D.lowerProduction).ncard) := by
  refine ⟨fun k => (claim_6_2_hull_least _).1.2.2 ⟨k, rfl⟩, fun Y hY => ?_⟩
  have h : D.profitMaximizers Y ⊆ D.profitMaximizers D.lowerProduction := by
    rw [profitMaximizers_lower]
    exact fun k hk j => hk _ (hY j)
  exact ⟨h, fun _ => Set.ncard_le_ncard h (Set.toFinite _)⟩

/-- The version of Theorem 6.6 for data that need not be rationalizable: a convex and comprehensive
set contains the data and makes as many observations as possible maximize profit iff it lies between
the lower production set and the upper production set of the consistent observations. -/
theorem claim_6_2_2_bounds {Y : Set (ι → ℝ)} (h1 : Convex ℝ Y) (h2 : IsLowerSet Y) :
    ((∀ k, D.y k ∈ Y) ∧ D.profitMaximizers Y = D.profitMaximizers D.lowerProduction) ↔
      D.lowerProduction ⊆ Y ∧
        Y ⊆ {y | ∀ k ∈ D.profitMaximizers D.lowerProduction, D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.y k} := by
  constructor
  · rintro ⟨h3, h4⟩
    refine ⟨(claim_6_2_hull_least _).2 ⟨h1, h2, ?_⟩, fun y hy k hk => ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact h3 k
    · rw [← h4] at hk
      exact hk y hy
  · rintro ⟨h3, h4⟩
    have h5 : ∀ k, D.y k ∈ Y := fun k => h3 (D.claim_6_2_2_lower_optimal.1 k)
    exact ⟨h5, (D.claim_6_2_2_lower_optimal.2 Y h5).1.antisymm fun k hk y hy => h4 hy k hk⟩

omit [Fintype ι] in
/-- **Banker, Charnes and Cooper** (p. 93, footnote 4): the axioms convexity, comprehensivity,
feasibility of the data and minimality characterise the lower production set. -/
theorem claim_6_2_2_axioms (Y : Set (ι → ℝ)) :
    IsLeast {Z | Convex ℝ Z ∧ IsLowerSet Z ∧ ∀ k, D.y k ∈ Z} Y ↔ Y = D.lowerProduction := by
  have h : {Z : Set (ι → ℝ) | Convex ℝ Z ∧ IsLowerSet Z ∧ ∀ k, D.y k ∈ Z} =
      {Z | Convex ℝ Z ∧ IsLowerSet Z ∧ Set.range D.y ⊆ Z} := by
    ext Z
    simp [Set.range_subset_iff]
  rw [h]
  exact ⟨fun hY => hY.unique (claim_6_2_hull_least _), fun hY => hY ▸ claim_6_2_hull_least _⟩

/-- **Varian's measure** of the inefficiency of observation `k` relative to observation `j`,
p. 93. -/
noncomputable def varianMeasure (D : ProductionData κ ι) (k j : κ) : ℝ :=
  D.p k ⬝ᵥ D.y j / D.p k ⬝ᵥ D.y k - 1

/-- If the observed profit is positive, Varian's measure is the percentage gain in profit from
producing `y j` instead of `y k`, and it is positive exactly for a violation. -/
theorem claim_6_2_2_varian {k j : κ} (h : 0 < D.p k ⬝ᵥ D.y k) :
    D.p k ⬝ᵥ D.y j = (1 + D.varianMeasure k j) * (D.p k ⬝ᵥ D.y k) ∧
      (0 < D.varianMeasure k j ↔ D.p k ⬝ᵥ D.y k < D.p k ⬝ᵥ D.y j) := by
  refine ⟨?_, ?_⟩
  · rw [varianMeasure, add_sub_cancel, div_mul_cancel₀ _ h.ne']
  · rw [varianMeasure, sub_pos, one_lt_div h]

/-- **The measure needs positive profits.** At a loss every violation has a negative measure. -/
theorem claim_6_2_2_varian_loss {k j : κ} (h : D.p k ⬝ᵥ D.y k < 0)
    (hv : D.p k ⬝ᵥ D.y k < D.p k ⬝ᵥ D.y j) : D.varianMeasure k j < 0 := by
  rw [varianMeasure, sub_neg, div_lt_one_of_neg h]
  exact hv

/-- With zero observed profit a violation is no percentage gain at all. -/
theorem claim_6_2_2_varian_zero {k j : κ} (h : D.p k ⬝ᵥ D.y k = 0)
    (hv : D.p k ⬝ᵥ D.y k < D.p k ⬝ᵥ D.y j) (m : ℝ) :
    D.p k ⬝ᵥ D.y j ≠ (1 + m) * (D.p k ⬝ᵥ D.y k) := by
  rw [h] at hv ⊢
  rw [mul_zero]
  exact hv.ne'

/-- The claim of p. 93 that the measure is the percentage gain is false without a sign condition:
here a loss of `1` could have been a profit of `1`, and the measure is `- 2`. -/
theorem claim_6_2_2_varian_printed_false : ∃ D : ProductionData (Fin 2) (Fin 1),
    D.p 0 ⬝ᵥ D.y 0 < D.p 0 ⬝ᵥ D.y 1 ∧ D.varianMeasure 0 1 = -2 := by
  refine ⟨⟨![fun _ => -1, fun _ => 1], fun _ _ => 1, fun _ _ => one_pos⟩, ?_, ?_⟩ <;>
    norm_num [varianMeasure, dotProduct]

end ProductionData

end CE.DemandProduction
