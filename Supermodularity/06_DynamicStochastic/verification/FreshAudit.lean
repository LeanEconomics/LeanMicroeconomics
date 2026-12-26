import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import TopkisSupermodularFunctions.Algebra
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TopkisLattices.InducedOrder
import TopkisSupermodularFunctions.ConvexComposition
import Mathlib.Probability.CDF
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Kernel.MeasurableIntegral
import TopkisComparativeStatics.ParameterizedProblems
import TopkisComparativeStatics.IncreasingSelections
import TopkisSupermodularFunctions.Preservation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TopkisComparativeStatics.IncreasingSolutions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import TopkisNetworksPlanning.ClosureProblem
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.Layercake
import TopkisSupermodularFunctions.GeneralizedComposition
import TopkisSupermodularFunctions.IncreasingDifferences
import Mathlib.Topology.Order.Compact
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Property-inducing stochastic transformations (Topkis, Subsection 3.9.1, pp. 159-161)

A collection of distribution functions `F_t(w)` on `ℝⁿ` is a family `μ : τ → Measure E` of
probability measures on an ordered measurable space `E`; the book's case is `E = (Fin n → ℝ)` and
`τ = (Fin m → ℝ)`, with `T` a subset of `τ`. An increasing set of the book is an upper set.

* `StochIncreasingOn`, `StochDecreasingOn`, `StochSupermodularOn`, `StochSubmodularOn`,
  `StochConvexOn`, `StochConcaveOn`, `StochLE`: the definitions of p. 159.
* `theorem_3_9_1`, `theorem_3_9_1_exact`, `theorem_3_9_1_nonneg`: expectations of increasing
  functions lie in a closed convex cone. The printed statement is false
  (`theorem_3_9_1_printed_false`); the cone has to contain the constant function `-1`.
* `corollary_3_9_1_a` and its companions: Corollary 3.9.1, which holds as printed.

Conventions. Increasing sets and functions on `ℝⁿ` need not be Borel for `n ≥ 2`, so measurability
is part of the definitions and statements, and integrability is a hypothesis on the function (the
book assumes both on p. 159). Every equivalence also holds with bounded functions only.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.SupermodularFunctions

/-! ### Definitions -/

/-- `μ t` is **stochastically increasing** in `t` on `T` (Topkis, p. 159): the probability of each
(measurable) increasing set is increasing in `t`. -/
def StochIncreasingOn {τ E : Type*} [Preorder τ] [Preorder E] [MeasurableSpace E]
    (μ : τ → Measure E) (T : Set τ) : Prop :=
  ∀ ⦃S : Set E⦄, IsUpperSet S → MeasurableSet S → MonotoneOn (fun t => (μ t).real S) T

/-- `μ t` is **stochastically decreasing** in `t` on `T` (Topkis, p. 159). -/
def StochDecreasingOn {τ E : Type*} [Preorder τ] [Preorder E] [MeasurableSpace E]
    (μ : τ → Measure E) (T : Set τ) : Prop :=
  ∀ ⦃S : Set E⦄, IsUpperSet S → MeasurableSet S → AntitoneOn (fun t => (μ t).real S) T

/-- `ν` is **stochastically larger** than `μ` (Topkis, p. 159). -/
def StochLE {E : Type*} [Preorder E] [MeasurableSpace E] (μ ν : Measure E) : Prop :=
  ∀ ⦃S : Set E⦄, IsUpperSet S → MeasurableSet S → μ.real S ≤ ν.real S

/-- `μ t` is **stochastically supermodular** in `t` on `T` (Topkis, p. 159). The book uses it for
sublattices `T`. -/
def StochSupermodularOn {τ E : Type*} [Lattice τ] [Preorder E] [MeasurableSpace E]
    (μ : τ → Measure E) (T : Set τ) : Prop :=
  ∀ ⦃S : Set E⦄, IsUpperSet S → MeasurableSet S → SupermodularOn (fun t => (μ t).real S) T

/-- `μ t` is **stochastically submodular** in `t` on `T` (Topkis, p. 159). -/
def StochSubmodularOn {τ E : Type*} [Lattice τ] [Preorder E] [MeasurableSpace E]
    (μ : τ → Measure E) (T : Set τ) : Prop :=
  ∀ ⦃S : Set E⦄, IsUpperSet S → MeasurableSet S → SubmodularOn (fun t => (μ t).real S) T

/-- `μ t` is **stochastically convex** in `t` on the convex set `T` (Topkis, p. 159). -/
def StochConvexOn {τ E : Type*} [AddCommMonoid τ] [Module ℝ τ] [Preorder E] [MeasurableSpace E]
    (μ : τ → Measure E) (T : Set τ) : Prop :=
  ∀ ⦃S : Set E⦄, IsUpperSet S → MeasurableSet S → ConvexOn ℝ T (fun t => (μ t).real S)

/-- `μ t` is **stochastically concave** in `t` on the convex set `T` (Topkis, p. 159). -/
def StochConcaveOn {τ E : Type*} [AddCommMonoid τ] [Module ℝ τ] [Preorder E] [MeasurableSpace E]
    (μ : τ → Measure E) (T : Set τ) : Prop :=
  ∀ ⦃S : Set E⦄, IsUpperSet S → MeasurableSet S → ConcaveOn ℝ T (fun t => (μ t).real S)

/-- The family is stochastically increasing exactly when its members are ordered by `StochLE`. -/
theorem stochIncreasingOn_iff {τ E : Type*} [Preorder τ] [Preorder E] [MeasurableSpace E]
    {μ : τ → Measure E} {T : Set τ} :
    StochIncreasingOn μ T ↔ ∀ s ∈ T, ∀ t ∈ T, s ≤ t → StochLE (μ s) (μ t) :=
  ⟨fun h _ hs _ ht hst _ h1 h2 => h h1 h2 hs ht hst, fun h _ h1 h2 _ hs _ ht hst =>
    h _ hs _ ht hst h1 h2⟩

/-- The family is stochastically decreasing exactly when its members are reversely ordered. -/
theorem stochDecreasingOn_iff {τ E : Type*} [Preorder τ] [Preorder E] [MeasurableSpace E]
    {μ : τ → Measure E} {T : Set τ} :
    StochDecreasingOn μ T ↔ ∀ s ∈ T, ∀ t ∈ T, s ≤ t → StochLE (μ t) (μ s) :=
  ⟨fun h _ hs _ ht hst _ h1 h2 => h h1 h2 hs ht hst, fun h _ h1 h2 _ hs _ ht hst =>
    h _ hs _ ht hst h1 h2⟩

/-- **Stochastically larger** as the book words it (Topkis, p. 159): with `T = {1, 2}`, the family
is stochastically increasing exactly when `F₂` is stochastically larger than `F₁`. -/
theorem claim_3_9_stochastically_larger {E : Type*} [Preorder E] [MeasurableSpace E]
    (μ : ℕ → Measure E) : StochIncreasingOn μ {1, 2} ↔ StochLE (μ 1) (μ 2) := by
  rw [stochIncreasingOn_iff]
  constructor
  · intro h
    exact h 1 (by simp) 2 (by simp) (by norm_num)
  · rintro h s (rfl | rfl) t (rfl | rfl) hst
    · exact fun _ _ _ => le_rfl
    · exact h
    · exact absurd hst (by norm_num)
    · exact fun _ _ _ => le_rfl

/-! ### Approximation of an increasing function by increasing sets -/

/-- The step function `∑_{i < N²} 1{(i + 1)/N ≤ x} / N`, with `N = n + 1`. -/
noncomputable def stochStep (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range ((n + 1) * (n + 1)),
    ((n : ℝ) + 1)⁻¹ * if ((i : ℝ) + 1) / ((n : ℝ) + 1) ≤ x then 1 else 0

/-- The step function rounds `x` down to a multiple of `1/N`, and cuts it off at `N`. -/
theorem stochStep_eq (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    stochStep n x =
      (min ⌊x * ((n + 1 : ℕ) : ℝ)⌋₊ ((n + 1) * (n + 1)) : ℕ) / ((n + 1 : ℕ) : ℝ) := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have key : ∀ i : ℕ, ((i : ℝ) + 1) / ((n : ℝ) + 1) ≤ x ↔ i < ⌊x * ((n + 1 : ℕ) : ℝ)⌋₊ := by
    intro i
    rw [div_le_iff₀ hN, ← Nat.succ_le_iff, Nat.le_floor_iff (by positivity)]
    push_cast
    rfl
  rw [stochStep, ← Finset.mul_sum, Finset.sum_boole, inv_mul_eq_div]
  have hcard : ((Finset.range ((n + 1) * (n + 1))).filter
      fun i : ℕ => ((i : ℝ) + 1) / ((n : ℝ) + 1) ≤ x) =
        Finset.range (min ⌊x * ((n + 1 : ℕ) : ℝ)⌋₊ ((n + 1) * (n + 1))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, key, lt_min_iff]
    exact and_comm
  rw [hcard, Finset.card_range]
  push_cast
  rfl

/-- The step functions are nonnegative. -/
theorem stochStep_nonneg (n : ℕ) (x : ℝ) : 0 ≤ stochStep n x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)

/-- The step functions are below the identity. -/
theorem stochStep_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : stochStep n x ≤ x := by
  rw [stochStep_eq n hx, div_le_iff₀ (by positivity)]
  exact (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le (by positivity))

/-- The step functions converge to the identity on `[0, ∞)`. -/
theorem stochStep_tendsto {x : ℝ} (hx : 0 ≤ x) :
    Filter.Tendsto (fun n => stochStep n x) Filter.atTop (nhds x) := by
  have h1 : Filter.Tendsto (fun n : ℕ => (⌊x * ((n + 1 : ℕ) : ℝ)⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds x) :=
    (tendsto_nat_floor_mul_div_atTop hx).comp
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop ⌈x⌉₊] with n hn
  rw [stochStep_eq n hx, min_eq_left]
  refine Nat.floor_le_of_le ?_
  have h2 : x ≤ ((n + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil x).trans (Nat.cast_le.2 (hn.trans (Nat.le_succ n)))
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- The expectation of the step function of `h` is a nonnegative combination of probabilities of
the level sets of `h`. -/
theorem stochStep_integral {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    {h : E → ℝ} (hm : Measurable h) (n : ℕ) :
    ∫ w, stochStep n (h w) ∂μ = ∑ i ∈ Finset.range ((n + 1) * (n + 1)),
      ((n : ℝ) + 1)⁻¹ * μ.real {w | ((i : ℝ) + 1) / ((n : ℝ) + 1) ≤ h w} := by
  have hS : ∀ i : ℕ, MeasurableSet {w | ((i : ℝ) + 1) / ((n : ℝ) + 1) ≤ h w} := fun i =>
    measurableSet_le measurable_const hm
  have hind : ∀ i : ℕ, (fun w => if ((i : ℝ) + 1) / ((n : ℝ) + 1) ≤ h w then (1 : ℝ) else 0) =
      {w | ((i : ℝ) + 1) / ((n : ℝ) + 1) ≤ h w}.indicator 1 := fun i => by
    ext w
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  simp only [stochStep]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, hind, integral_indicator_one (hS i)]
  · intro i _
    refine Integrable.const_mul ?_ _
    rw [hind]
    exact (integrable_const (1 : ℝ)).indicator (hS i)

/-! ### Theorem 3.9.1 -/

/-- **Theorem 3.9.1** (Topkis, p. 160), the part of the printed statement that holds for each closed
convex cone `C`: if the probability of each increasing set is in `C`, as a function of the
parameter, then so is the expectation of each nonnegative increasing function. -/
theorem theorem_3_9_1_nonneg {τ E : Type*} [Preorder E] [MeasurableSpace E]
    (μ : τ → Measure E) [∀ t, IsFiniteMeasure (μ t)] (C : ConvexCone ℝ (τ → ℝ))
    (hC : IsClosed (C : Set (τ → ℝ)))
    (hS : ∀ S : Set E, IsUpperSet S → MeasurableSet S → (fun t => (μ t).real S) ∈ C)
    {h : E → ℝ} (hmono : Monotone h) (hm : Measurable h) (h0 : ∀ w, 0 ≤ h w)
    (hint : ∀ t, Integrable h (μ t)) : (fun t => ∫ w, h w ∂μ t) ∈ C := by
  have hzero : (0 : τ → ℝ) ∈ C := by
    have := hS ∅ isUpperSet_empty MeasurableSet.empty
    simp only [measureReal_empty] at this
    exact this
  have hstep : ∀ n : ℕ, (fun t => ∫ w, stochStep n (h w) ∂μ t) ∈ C := by
    intro n
    have heq : (fun t => ∫ w, stochStep n (h w) ∂μ t) =
        ∑ i ∈ Finset.range ((n + 1) * (n + 1)), ((n : ℝ) + 1)⁻¹ •
          fun t => (μ t).real {w | ((i : ℝ) + 1) / ((n : ℝ) + 1) ≤ h w} := by
      ext t
      rw [stochStep_integral (μ t) hm n, Finset.sum_apply]
      rfl
    rw [heq]
    refine Finset.sum_induction _ (· ∈ C) (fun _ _ ha hb => C.add_mem ha hb) hzero fun i _ => ?_
    exact C.smul_mem (by positivity) (hS _ (fun _ _ hab ha => le_trans ha (hmono hab))
      (measurableSet_le measurable_const hm))
  refine hC.mem_of_tendsto (b := Filter.atTop) (tendsto_pi_nhds.2 fun t => ?_)
    (Filter.Eventually.of_forall hstep)
  refine tendsto_integral_of_dominated_convergence h (fun n => ?_) (hint t) (fun n => ?_) ?_
  · refine (Finset.measurable_sum _ fun i _ => ?_).aestronglyMeasurable
    exact (Measurable.ite (measurableSet_le measurable_const hm) measurable_const
      measurable_const).const_mul _
  · refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_of_nonneg (stochStep_nonneg n _)]
    exact stochStep_le n (h0 w)
  · exact Filter.Eventually.of_forall fun w => stochStep_tendsto (h0 w)

/-- **Theorem 3.9.1** (Topkis, p. 160), corrected: for probability measures and a closed convex cone
`C` of functions of the parameter that contains the constant function `-1` (it contains the constant
function `1` as soon as the probability of the whole space is in it), the probability of each
increasing set is in `C` if and only if the expectation of each increasing function is in `C`. -/
theorem theorem_3_9_1 {τ E : Type*} [Preorder E] [MeasurableSpace E]
    (μ : τ → Measure E) [∀ t, IsProbabilityMeasure (μ t)] (C : ConvexCone ℝ (τ → ℝ))
    (hC : IsClosed (C : Set (τ → ℝ))) (hneg : (fun _ => -1) ∈ C) :
    (∀ S : Set E, IsUpperSet S → MeasurableSet S → (fun t => (μ t).real S) ∈ C) ↔
      ∀ h : E → ℝ, Monotone h → Measurable h → (∀ t, Integrable h (μ t)) →
        (fun t => ∫ w, h w ∂μ t) ∈ C := by
  constructor
  · intro hS
    have hbelow : ∀ (h : E → ℝ) (n : ℕ), Monotone h → Measurable h → (∀ w, -(n : ℝ) ≤ h w) →
        (∀ t, Integrable h (μ t)) → (fun t => ∫ w, h w ∂μ t) ∈ C := by
      intro h n hmono hm hb hint
      have h1 := theorem_3_9_1_nonneg μ C hC hS (h := fun w => h w + n)
        (fun a b hab => by have := hmono hab; dsimp only; linarith) (hm.add_const _)
        (fun w => by linarith [hb w]) fun t => (hint t).add (integrable_const _)
      have h2 : (fun t => ∫ w, h w + n ∂μ t) = fun t => ∫ w, h w ∂μ t + n := by
        ext t
        rw [integral_add (hint t) (integrable_const _), integral_const, probReal_univ, one_smul]
      rw [h2] at h1
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using h1
      · have h3 := C.add_mem h1 (C.smul_mem (Nat.cast_pos.2 hn) hneg)
        convert h3 using 1
        ext t
        simp
    intro h hmono hm hint
    have hcut : ∀ n : ℕ, (fun t => ∫ w, max (h w) (-(n : ℝ)) ∂μ t) ∈ C := fun n =>
      hbelow _ n (fun a b hab => max_le_max (hmono hab) le_rfl) (hm.max measurable_const)
        (fun w => le_max_right _ _) fun t => (hint t).sup (integrable_const _)
    refine hC.mem_of_tendsto (b := Filter.atTop) (tendsto_pi_nhds.2 fun t => ?_)
      (Filter.Eventually.of_forall hcut)
    refine tendsto_integral_of_dominated_convergence (fun w => |h w|)
      (fun n => (hm.max measurable_const).aestronglyMeasurable) (hint t).abs (fun n => ?_) ?_
    · refine Filter.Eventually.of_forall fun w => ?_
      rw [Real.norm_eq_abs, abs_le]
      refine ⟨(neg_abs_le _).trans (le_max_left _ _), max_le (le_abs_self _) ?_⟩
      exact (neg_nonpos.2 (Nat.cast_nonneg n)).trans (abs_nonneg _)
    · refine Filter.Eventually.of_forall fun w => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop ⌈-h w⌉₊] with n hn
      refine (max_eq_left ?_).symm
      have := (Nat.le_ceil (-h w)).trans (Nat.cast_le.2 hn)
      linarith
  · intro H S hS hSm
    have h1 := H (S.indicator 1) (fun a b hab => ?_) (measurable_one.indicator hSm)
      fun t => (integrable_const (1 : ℝ)).indicator hSm
    · simpa only [integral_indicator_one hSm] using h1
    · by_cases ha : a ∈ S
      · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (hS hab ha)]
        rfl
      · rw [Set.indicator_of_notMem ha]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- **Theorem 3.9.1** (Topkis, p. 160), exact form: the expectations of all increasing functions are
in the closed convex cone `C` if and only if the probabilities of all increasing sets are in `C`
**and** the constant function `-1` is. So the added condition is the weakest possible. -/
theorem theorem_3_9_1_exact {τ E : Type*} [Preorder E] [MeasurableSpace E]
    (μ : τ → Measure E) [∀ t, IsProbabilityMeasure (μ t)] (C : ConvexCone ℝ (τ → ℝ))
    (hC : IsClosed (C : Set (τ → ℝ))) :
    (∀ h : E → ℝ, Monotone h → Measurable h → (∀ t, Integrable h (μ t)) →
        (fun t => ∫ w, h w ∂μ t) ∈ C) ↔
      (∀ S : Set E, IsUpperSet S → MeasurableSet S → (fun t => (μ t).real S) ∈ C) ∧
        (fun _ => -1) ∈ C := by
  constructor
  · intro H
    have hneg : (fun _ => -1) ∈ C := by
      simpa using H (fun _ => -1) monotone_const measurable_const fun t => integrable_const _
    exact ⟨(theorem_3_9_1 μ C hC hneg).2 H, hneg⟩
  · rintro ⟨hS, hneg⟩
    exact (theorem_3_9_1 μ C hC hneg).1 hS

/-- **Theorem 3.9.1** (Topkis, p. 160), corrected, with bounded increasing functions only: these are
integrable, and they suffice. -/
theorem theorem_3_9_1_bounded {τ E : Type*} [Preorder E] [MeasurableSpace E]
    (μ : τ → Measure E) [∀ t, IsProbabilityMeasure (μ t)] (C : ConvexCone ℝ (τ → ℝ))
    (hC : IsClosed (C : Set (τ → ℝ))) (hneg : (fun _ => -1) ∈ C) :
    (∀ S : Set E, IsUpperSet S → MeasurableSet S → (fun t => (μ t).real S) ∈ C) ↔
      ∀ h : E → ℝ, Monotone h → Measurable h → (∃ M, ∀ w, |h w| ≤ M) →
        (fun t => ∫ w, h w ∂μ t) ∈ C := by
  constructor
  · rintro hS h hmono hm ⟨M, hM⟩
    exact (theorem_3_9_1 μ C hC hneg).1 hS h hmono hm fun t =>
      Integrable.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall hM)
  · intro H S hS hSm
    have h1 := H (S.indicator 1) (fun a b hab => ?_) (measurable_one.indicator hSm)
      ⟨1, fun w => ?_⟩
    · simpa only [integral_indicator_one hSm] using h1
    · by_cases ha : a ∈ S
      · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (hS hab ha)]
        rfl
      · rw [Set.indicator_of_notMem ha]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · by_cases hw : w ∈ S <;> simp [hw]

/-- The closed convex cone of nonnegative functions. -/
def stochNonnegCone (τ : Type*) : ConvexCone ℝ (τ → ℝ) where
  carrier := {g | ∀ t, 0 ≤ g t}
  smul_mem' := fun _ hc _ hg t => mul_nonneg hc.le (hg t)
  add_mem' := fun _ hf _ hg t => add_nonneg (hf t) (hg t)

/-- The cone of nonnegative functions is closed for pointwise convergence. -/
theorem stochNonnegCone_isClosed (τ : Type*) :
    IsClosed (stochNonnegCone τ : Set (τ → ℝ)) := by
  change IsClosed {g : τ → ℝ | ∀ t, 0 ≤ g t}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun t => isClosed_le continuous_const (continuous_apply t)

/-- **Theorem 3.9.1 is false as printed** (Topkis, p. 160). For one distribution on the real line
and the closed convex cone of nonnegative functions, all probabilities are in the cone, but the
expectation of the increasing function `h = -1` is not. -/
theorem theorem_3_9_1_printed_false :
    ¬ ∀ (m n : ℕ) (T : Set (Fin m → ℝ)) (μ : T → Measure (Fin n → ℝ)),
      (∀ t, IsProbabilityMeasure (μ t)) → ∀ C : ConvexCone ℝ (T → ℝ),
        IsClosed (C : Set (T → ℝ)) →
        ((∀ S : Set (Fin n → ℝ), IsUpperSet S → MeasurableSet S →
            (fun t => (μ t).real S) ∈ C) ↔
          ∀ h : (Fin n → ℝ) → ℝ, Monotone h → Measurable h → (∀ t, Integrable h (μ t)) →
            (fun t => ∫ w, h w ∂μ t) ∈ C) := by
  intro H
  have h1 := (H 1 1 Set.univ (fun _ => Measure.dirac 0) (fun _ => inferInstance)
    (stochNonnegCone _) (stochNonnegCone_isClosed _)).1
    (fun S _ _ _ => measureReal_nonneg) (fun _ => -1) monotone_const measurable_const
    (fun _ => integrable_const _) ⟨0, Set.mem_univ _⟩
  norm_num at h1

/-! ### Corollary 3.9.1 -/

/-- **Properties given by linear inequalities**: the case of Theorem 3.9.1 behind Corollary 3.9.1.
Let `L j` be continuous linear functionals of functions on `T` that vanish at the constants. Then
`L j ≥ 0` for the probabilities of all increasing sets if and only if `L j ≥ 0` for the expectations
of all increasing functions. -/
theorem stoch_linear_iff {τ E J : Type*} [Preorder E] [MeasurableSpace E] {μ : τ → Measure E}
    {T : Set τ} (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) (L : J → (T → ℝ) →L[ℝ] ℝ)
    (hL : ∀ j, L j (fun _ => 1) = 0) :
    (∀ S : Set E, IsUpperSet S → MeasurableSet S → ∀ j, 0 ≤ L j fun t => (μ t).real S) ↔
      ∀ h : E → ℝ, Monotone h → Measurable h → (∀ t ∈ T, Integrable h (μ t)) →
        ∀ j, 0 ≤ L j fun t => ∫ w, h w ∂μ t := by
  have hp : ∀ t : T, IsProbabilityMeasure (μ t) := fun t => hμ t t.2
  let C : ConvexCone ℝ (T → ℝ) :=
    { carrier := {g | ∀ j, 0 ≤ L j g}
      smul_mem' := fun c hc g hg j => by
        rw [map_smul]
        exact mul_nonneg hc.le (hg j)
      add_mem' := fun f hf g hg j => by
        rw [map_add]
        exact add_nonneg (hf j) (hg j) }
  have hC : IsClosed (C : Set (T → ℝ)) := by
    change IsClosed {g : T → ℝ | ∀ j, 0 ≤ L j g}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (L j).continuous
  have hneg : (fun _ => -1) ∈ C := fun j => by
    have : (fun _ : T => (-1 : ℝ)) = -fun _ => 1 := rfl
    rw [this, map_neg, hL, neg_zero]
  have h := theorem_3_9_1 (fun t : T => μ t) C hC hneg
  exact h.trans ⟨fun H f h1 h2 h3 => H f h1 h2 fun t => h3 t t.2,
    fun H f h1 h2 h3 => H f h1 h2 fun t ht => h3 ⟨t, ht⟩⟩

/-- The functional `g y - g x` on functions on `T`. -/
noncomputable def stochDiff {τ : Type*} {T : Set τ} (x y : T) : (T → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => ℝ) y - ContinuousLinearMap.proj x

/-- Value of the functional `stochDiff`. -/
theorem stochDiff_apply {τ : Type*} {T : Set τ} (x y : T) (g : T → ℝ) :
    stochDiff x y g = g y - g x := rfl

/-- The functional `g u + g v - (g x + g y)` on functions on `T`. -/
noncomputable def stochSquare {τ : Type*} {T : Set τ} (x y u v : T) : (T → ℝ) →L[ℝ] ℝ :=
  stochDiff x u + stochDiff y v

/-- Value of the functional `stochSquare`. -/
theorem stochSquare_apply {τ : Type*} {T : Set τ} (x y u v : T) (g : T → ℝ) :
    stochSquare x y u v g = g u + g v - (g x + g y) := by
  rw [stochSquare, add_apply, stochDiff_apply, stochDiff_apply]
  ring

/-- The functional `a g x + b g y - (a + b) g z` on functions on `T`. -/
noncomputable def stochChord {τ : Type*} {T : Set τ} (x y z : T) (a b : ℝ) : (T → ℝ) →L[ℝ] ℝ :=
  a • stochDiff z x + b • stochDiff z y

/-- Value of the functional `stochChord`. -/
theorem stochChord_apply {τ : Type*} {T : Set τ} (x y z : T) (a b : ℝ) (g : T → ℝ) :
    stochChord x y z a b g = a * (g x - g z) + b * (g y - g z) := rfl

/-- Being increasing on `T`, by linear inequalities. -/
theorem stoch_monotoneOn_iff {τ : Type*} [Preorder τ] {T : Set τ} {g : τ → ℝ} :
    MonotoneOn g T ↔ ∀ j : {p : T × T // p.1 ≤ p.2},
      0 ≤ stochDiff j.1.1 j.1.2 fun t : T => g t :=
  ⟨fun h j => sub_nonneg.2 (h j.1.1.2 j.1.2.2 j.2), fun h x hx y hy hxy =>
    sub_nonneg.1 (h ⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy⟩)⟩

/-- Being decreasing on `T`, by linear inequalities. -/
theorem stoch_antitoneOn_iff {τ : Type*} [Preorder τ] {T : Set τ} {g : τ → ℝ} :
    AntitoneOn g T ↔ ∀ j : {p : T × T // p.1 ≤ p.2},
      0 ≤ stochDiff j.1.2 j.1.1 fun t : T => g t :=
  ⟨fun h j => sub_nonneg.2 (h j.1.1.2 j.1.2.2 j.2), fun h x hx y hy hxy =>
    sub_nonneg.1 (h ⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy⟩)⟩

/-- Supermodularity on a sublattice `T`, by linear inequalities. -/
theorem stoch_supermodularOn_iff {τ : Type*} [Lattice τ] {T : Set τ} (hT : IsSublattice T)
    {g : τ → ℝ} : SupermodularOn g T ↔ ∀ j : T × T,
      0 ≤ stochSquare j.1 j.2 ⟨j.1 ⊔ j.2, hT.supClosed j.1.2 j.2.2⟩
        ⟨j.1 ⊓ j.2, hT.infClosed j.1.2 j.2.2⟩ fun t : T => g t := by
  simp only [stochSquare_apply, sub_nonneg]
  exact ⟨fun h j => h j.1.2 j.2.2, fun h x hx y hy => h (⟨x, hx⟩, ⟨y, hy⟩)⟩

/-- Submodularity on a sublattice `T`, by linear inequalities. -/
theorem stoch_submodularOn_iff {τ : Type*} [Lattice τ] {T : Set τ} (hT : IsSublattice T)
    {g : τ → ℝ} : SubmodularOn g T ↔ ∀ j : T × T,
      0 ≤ stochSquare ⟨(j.1 : τ) ⊔ j.2, hT.supClosed j.1.2 j.2.2⟩
        ⟨(j.1 : τ) ⊓ j.2, hT.infClosed j.1.2 j.2.2⟩ j.1 j.2 fun t : T => g t := by
  simp only [stochSquare_apply, sub_nonneg, submodularOn_iff]
  exact ⟨fun h j => h j.1.2 j.2.2, fun h x hx y hy => h (⟨x, hx⟩, ⟨y, hy⟩)⟩

/-- Convexity on a convex set `T`, by linear inequalities. -/
theorem stoch_convexOn_iff {τ : Type*} [AddCommMonoid τ] [Module ℝ τ] {T : Set τ}
    (hT : Convex ℝ T) {g : τ → ℝ} :
    ConvexOn ℝ T g ↔ ∀ j : (T × T) × {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 = 1},
      0 ≤ stochChord j.1.1 j.1.2 ⟨j.2.1.1 • (j.1.1 : τ) + j.2.1.2 • (j.1.2 : τ),
        hT j.1.1.2 j.1.2.2 j.2.2.1 j.2.2.2.1 j.2.2.2.2⟩ j.2.1.1 j.2.1.2 fun t : T => g t := by
  simp only [stochChord_apply]
  constructor
  · rintro h ⟨⟨x, y⟩, ⟨a, b⟩, ha, hb, hab⟩
    have := h.2 x.2 y.2 ha hb hab
    simp only [smul_eq_mul] at this ha hb hab ⊢
    linear_combination this + g (a • (x : τ) + b • (y : τ)) * hab
  · refine fun h => ⟨hT, fun x hx y hy a b ha hb hab => ?_⟩
    have := h ⟨(⟨x, hx⟩, ⟨y, hy⟩), ⟨(a, b), ha, hb, hab⟩⟩
    simp only [smul_eq_mul] at this ⊢
    linear_combination this - g (a • x + b • y) * hab

/-- Concavity on a convex set `T`, by linear inequalities. -/
theorem stoch_concaveOn_iff {τ : Type*} [AddCommMonoid τ] [Module ℝ τ] {T : Set τ}
    (hT : Convex ℝ T) {g : τ → ℝ} :
    ConcaveOn ℝ T g ↔ ∀ j : (T × T) × {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 = 1},
      0 ≤ stochChord j.1.1 j.1.2 ⟨j.2.1.1 • (j.1.1 : τ) + j.2.1.2 • (j.1.2 : τ),
        hT j.1.1.2 j.1.2.2 j.2.2.1 j.2.2.2.1 j.2.2.2.2⟩ (-j.2.1.1) (-j.2.1.2)
          fun t : T => g t := by
  rw [← neg_convexOn_iff, stoch_convexOn_iff hT]
  simp only [stochChord_apply, Pi.neg_apply]
  refine forall_congr' fun j => ?_
  rw [show ∀ a b x y z : ℝ, a * (-x - -z) + b * (-y - -z) = -a * (x - z) + -b * (y - z) from
    fun a b x y z => by ring]

/-- **Corollary 3.9.1(a)** (Lehmann; Topkis, p. 161): a family of distributions is stochastically
increasing in `t` on `T` if and only if the expectation of each increasing function is increasing in
`t` on `T`. -/
theorem corollary_3_9_1_a {τ E : Type*} [Preorder τ] [Preorder E] [MeasurableSpace E]
    {μ : τ → Measure E} {T : Set τ} (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) :
    StochIncreasingOn μ T ↔ ∀ h : E → ℝ, Monotone h → Measurable h →
      (∀ t ∈ T, Integrable h (μ t)) → MonotoneOn (fun t => ∫ w, h w ∂μ t) T := by
  simp only [StochIncreasingOn, stoch_monotoneOn_iff]
  exact stoch_linear_iff hμ (fun j : {p : T × T // p.1 ≤ p.2} => stochDiff j.1.1 j.1.2)
    fun j => sub_self _

/-- **Corollary 3.9.1(a)** (Topkis, p. 161), decreasing version. -/
theorem corollary_3_9_1_a_decreasing {τ E : Type*} [Preorder τ] [Preorder E] [MeasurableSpace E]
    {μ : τ → Measure E} {T : Set τ} (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) :
    StochDecreasingOn μ T ↔ ∀ h : E → ℝ, Monotone h → Measurable h →
      (∀ t ∈ T, Integrable h (μ t)) → AntitoneOn (fun t => ∫ w, h w ∂μ t) T := by
  simp only [StochDecreasingOn, stoch_antitoneOn_iff]
  exact stoch_linear_iff hμ (fun j : {p : T × T // p.1 ≤ p.2} => stochDiff j.1.2 j.1.1)
    fun j => sub_self _

/-- **Corollary 3.9.1(b)** (Topkis, p. 161): on a sublattice `T`, a family of distributions is
stochastically supermodular if and only if the expectation of each increasing function is
supermodular. -/
theorem corollary_3_9_1_b {τ E : Type*} [Lattice τ] [Preorder E] [MeasurableSpace E]
    {μ : τ → Measure E} {T : Set τ} (hT : IsSublattice T)
    (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) :
    StochSupermodularOn μ T ↔ ∀ h : E → ℝ, Monotone h → Measurable h →
      (∀ t ∈ T, Integrable h (μ t)) → SupermodularOn (fun t => ∫ w, h w ∂μ t) T := by
  simp only [StochSupermodularOn, stoch_supermodularOn_iff hT]
  exact stoch_linear_iff hμ (fun j : T × T => stochSquare j.1 j.2
    ⟨j.1 ⊔ j.2, hT.supClosed j.1.2 j.2.2⟩ ⟨j.1 ⊓ j.2, hT.infClosed j.1.2 j.2.2⟩)
    fun j => by rw [stochSquare_apply, sub_self]

/-- **Corollary 3.9.1(b)** (Topkis, p. 161), submodular version. -/
theorem corollary_3_9_1_b_submodular {τ E : Type*} [Lattice τ] [Preorder E] [MeasurableSpace E]
    {μ : τ → Measure E} {T : Set τ} (hT : IsSublattice T)
    (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) :
    StochSubmodularOn μ T ↔ ∀ h : E → ℝ, Monotone h → Measurable h →
      (∀ t ∈ T, Integrable h (μ t)) → SubmodularOn (fun t => ∫ w, h w ∂μ t) T := by
  simp only [StochSubmodularOn, stoch_submodularOn_iff hT]
  exact stoch_linear_iff hμ (fun j : T × T => stochSquare
    ⟨j.1 ⊔ j.2, hT.supClosed j.1.2 j.2.2⟩ ⟨j.1 ⊓ j.2, hT.infClosed j.1.2 j.2.2⟩ j.1 j.2)
    fun j => by rw [stochSquare_apply, sub_self]

/-- **Corollary 3.9.1(c)** (Topkis, p. 161): on a convex set `T`, a family of distributions is
stochastically convex if and only if the expectation of each increasing function is convex. -/
theorem corollary_3_9_1_c {τ E : Type*} [AddCommMonoid τ] [Module ℝ τ] [Preorder E]
    [MeasurableSpace E] {μ : τ → Measure E} {T : Set τ} (hT : Convex ℝ T)
    (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) :
    StochConvexOn μ T ↔ ∀ h : E → ℝ, Monotone h → Measurable h →
      (∀ t ∈ T, Integrable h (μ t)) → ConvexOn ℝ T (fun t => ∫ w, h w ∂μ t) := by
  simp only [StochConvexOn, stoch_convexOn_iff hT]
  exact stoch_linear_iff hμ
    (fun j : (T × T) × {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 = 1} =>
      stochChord j.1.1 j.1.2 ⟨j.2.1.1 • (j.1.1 : τ) + j.2.1.2 • (j.1.2 : τ),
        hT j.1.1.2 j.1.2.2 j.2.2.1 j.2.2.2.1 j.2.2.2.2⟩ j.2.1.1 j.2.1.2)
    fun j => by simp [stochChord_apply]

/-- **Corollary 3.9.1(c)** (Topkis, p. 161), concave version. -/
theorem corollary_3_9_1_c_concave {τ E : Type*} [AddCommMonoid τ] [Module ℝ τ] [Preorder E]
    [MeasurableSpace E] {μ : τ → Measure E} {T : Set τ} (hT : Convex ℝ T)
    (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) :
    StochConcaveOn μ T ↔ ∀ h : E → ℝ, Monotone h → Measurable h →
      (∀ t ∈ T, Integrable h (μ t)) → ConcaveOn ℝ T (fun t => ∫ w, h w ∂μ t) := by
  simp only [StochConcaveOn, stoch_concaveOn_iff hT]
  exact stoch_linear_iff hμ
    (fun j : (T × T) × {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 = 1} =>
      stochChord j.1.1 j.1.2 ⟨j.2.1.1 • (j.1.1 : τ) + j.2.1.2 • (j.1.2 : τ),
        hT j.1.1.2 j.1.2.2 j.2.2.1 j.2.2.2.1 j.2.2.2.2⟩ (-j.2.1.1) (-j.2.1.2))
    fun j => by simp [stochChord_apply]

/-- `ν` is stochastically larger than `μ` if and only if it gives each increasing function a larger
expectation (Corollary 3.9.1(a) for two distributions). -/
theorem stochLE_iff_integral {E : Type*} [Preorder E] [MeasurableSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    StochLE μ ν ↔ ∀ h : E → ℝ, Monotone h → Measurable h → Integrable h μ → Integrable h ν →
      ∫ w, h w ∂μ ≤ ∫ w, h w ∂ν := by
  let F : Bool → Measure E := fun b => if b then ν else μ
  have hF : ∀ b ∈ (Set.univ : Set Bool), IsProbabilityMeasure (F b) := by
    rintro (_ | _) _
    · exact ‹IsProbabilityMeasure μ›
    · exact ‹IsProbabilityMeasure ν›
  constructor
  · intro h f h1 h2 h3 h4
    have hinc : StochIncreasingOn F Set.univ := by
      rw [stochIncreasingOn_iff]
      rintro (_ | _) _ (_ | _) _ hst
      · exact fun _ _ _ => le_rfl
      · exact h
      · exact absurd hst (by decide)
      · exact fun _ _ _ => le_rfl
    exact (corollary_3_9_1_a hF).1 hinc f h1 h2 (by rintro (_ | _) _ <;> assumption)
      (Set.mem_univ false) (Set.mem_univ true) (by decide)
  · intro H S hS hSm
    have h1 := H (S.indicator 1) (fun a b hab => ?_) (measurable_one.indicator hSm)
      ((integrable_const (1 : ℝ)).indicator hSm) ((integrable_const (1 : ℝ)).indicator hSm)
    · simpa only [integral_indicator_one hSm] using h1
    · by_cases ha : a ∈ S
      · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (hS hab ha)]
        rfl
      · rw [Set.indicator_of_notMem ha]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

end Topkis.DynamicStochastic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Increasing functions on the support, images and products (Topkis, Subsection 3.9.1)

The value functions of Subsection 3.9.2 are defined and increasing on the set `D` of possible states
only, while the stochastic properties of p. 159 are stated with increasing subsets of all of `ℝⁿ`.
The book applies Corollary 3.9.1 across this gap without comment. The step is correct:

* `exists_measurable_upperSet_extension`: a Borel set that is increasing within a Borel set `D` is
  the trace on `D` of a Borel increasing set of the whole space. The proof uses Lusin's separation
  theorem for analytic sets, and works in every Polish space with a closed order.
* `corollary_3_9_1_a_support` and its companions: the forward directions of Corollary 3.9.1 for
  functions that are increasing and measurable on `D`, for distributions concentrated on `D`.

The module also contains images under increasing maps, and the remark of p. 162 on random vectors
with independent components (`claim_3_9_product_increasing`).
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.SupermodularFunctions

/-! ### Extension of increasing sets -/

/-- One separation step: a Borel set `B` disjoint from an analytic decreasing set `L` has a Borel
superset that contains all points above points of `B` and is still disjoint from `L`. -/
theorem stoch_separation_step {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E]
    [BorelSpace E] [Preorder E] [OrderClosedTopology E] {B L : Set E} (hB : MeasurableSet B)
    (hL : AnalyticSet L) (hlow : IsLowerSet L) (hBL : Disjoint B L) :
    ∃ B' : Set E, MeasurableSet B' ∧ (∀ b ∈ B, ∀ x, b ≤ x → x ∈ B') ∧ Disjoint B' L := by
  have hU : AnalyticSet (Prod.snd '' ({p : E × E | p.1 ≤ p.2} ∩ Prod.fst ⁻¹' B)) :=
    ((isClosed_le continuous_fst continuous_snd).measurableSet.inter
      (measurable_fst hB)).analyticSet_image measurable_snd
  have hdis : Disjoint (Prod.snd '' ({p : E × E | p.1 ≤ p.2} ∩ Prod.fst ⁻¹' B)) L := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨b, x⟩, ⟨hbx, hb⟩, rfl⟩ hx
    exact Set.disjoint_left.1 hBL hb (hlow hbx hx)
  obtain ⟨u, hu, hdu, hum⟩ := hU.measurablySeparable hL hdis
  exact ⟨u, hum, fun b hb x hbx => hu ⟨(b, x), ⟨hbx, hb⟩, rfl⟩, hdu.symm⟩

/-- **Borel increasing sets extend.** Let `D` be a Borel subset of a Polish space with a closed
order, and let `A ⊆ D` be a Borel set that is increasing within `D`. Then `A = S ∩ D` for a Borel
increasing set `S` of the whole space. -/
theorem exists_measurable_upperSet_extension {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] [Preorder E] [OrderClosedTopology E] {D A : Set E}
    (hD : MeasurableSet D) (hA : MeasurableSet A) (hAD : A ⊆ D)
    (hup : ∀ a ∈ A, ∀ b ∈ D, a ≤ b → b ∈ A) :
    ∃ S : Set E, IsUpperSet S ∧ MeasurableSet S ∧ S ∩ D = A := by
  set L : Set E := Prod.fst '' ({p : E × E | p.1 ≤ p.2} ∩ Prod.snd ⁻¹' (D \ A)) with hLdef
  have hL : AnalyticSet L :=
    ((isClosed_le continuous_fst continuous_snd).measurableSet.inter
      (measurable_snd (hD.diff hA))).analyticSet_image measurable_fst
  have hlow : IsLowerSet L := by
    rintro x y hyx ⟨⟨a, c⟩, ⟨hac, hc⟩, rfl⟩
    exact ⟨(y, c), ⟨le_trans hyx hac, hc⟩, rfl⟩
  have hAL : Disjoint A L := by
    rw [Set.disjoint_left]
    rintro _ ha ⟨⟨a, c⟩, ⟨hac, hc⟩, rfl⟩
    exact hc.2 (hup a ha c hc.1 hac)
  choose! next h1 h2 h3 using fun (B : Set E) (hB : MeasurableSet B ∧ Disjoint B L) =>
    stoch_separation_step hB.1 hL hlow hB.2
  let F : ℕ → Set E := fun n => Nat.rec A (fun _ B => next B) n
  have hF : ∀ n, MeasurableSet (F n) ∧ Disjoint (F n) L := by
    intro n
    induction n with
    | zero => exact ⟨hA, hAL⟩
    | succ n ih => exact ⟨h1 _ ih, h3 _ ih⟩
  refine ⟨⋃ n, F n, ?_, MeasurableSet.iUnion fun n => (hF n).1, ?_⟩
  · intro x y hxy hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨n + 1, h2 _ (hF n) x hn y hxy⟩
  · refine Set.Subset.antisymm ?_ fun a ha => ⟨Set.mem_iUnion.2 ⟨0, ha⟩, hAD ha⟩
    rintro x ⟨hx, hxD⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    by_contra hxA
    exact Set.disjoint_left.1 (hF n).2 hn ⟨(x, x), ⟨le_refl x, hxD, hxA⟩, rfl⟩

/-! ### Distributions concentrated on a set -/

/-- The expectation on the support is the expectation over the subtype. -/
theorem stoch_integral_comap {E : Type*} [MeasurableSpace E] {μ : Measure E} {D : Set E}
    (hD : MeasurableSet D) (hμ : μ Dᶜ = 0) (h : E → ℝ) :
    ∫ x : D, h x ∂(μ.comap Subtype.val) = ∫ w, h w ∂μ := by
  rw [integral_subtype_comap hD h, Measure.restrict_eq_self_of_ae_mem]
  exact mem_ae_iff.2 hμ

/-- A probability measure concentrated on `D` is a probability measure on the subtype `D`. -/
theorem stoch_comap_probability {E : Type*} [MeasurableSpace E] {μ : Measure E} {D : Set E}
    (hD : MeasurableSet D) (hμ : μ Dᶜ = 0) (hp : IsProbabilityMeasure μ) :
    IsProbabilityMeasure (μ.comap (Subtype.val : D → E)) := by
  refine ⟨?_⟩
  rw [(MeasurableEmbedding.subtype_coe hD).comap_apply, Set.image_univ, Subtype.range_coe]
  exact (prob_compl_eq_zero_iff hD).1 hμ

/-- **Properties given by linear inequalities**, for functions on the support: the step from
probabilities of increasing sets to expectations in Corollary 3.9.1, for distributions concentrated
on a Borel set `D` and functions that are increasing and measurable on `D` only. -/
theorem stoch_linear_support {τ E J : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] [Preorder E] [OrderClosedTopology E] {μ : τ → Measure E}
    {T : Set τ} (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) {D : Set E} (hD : MeasurableSet D)
    (hμD : ∀ t ∈ T, μ t Dᶜ = 0) (L : J → (T → ℝ) →L[ℝ] ℝ) (hL : ∀ j, L j (fun _ => 1) = 0)
    (hS : ∀ S : Set E, IsUpperSet S → MeasurableSet S → ∀ j, 0 ≤ L j fun t => (μ t).real S)
    {h : E → ℝ} (hmono : MonotoneOn h D) (hm : Measurable fun x : D => h x)
    (hint : ∀ t ∈ T, Integrable h (μ t)) (j : J) : 0 ≤ L j fun t => ∫ w, h w ∂μ t := by
  have hν : ∀ t ∈ T, IsProbabilityMeasure ((μ t).comap (Subtype.val : D → E)) := fun t ht =>
    stoch_comap_probability hD (hμD t ht) (hμ t ht)
  have he := MeasurableEmbedding.subtype_coe hD
  have key := (stoch_linear_iff hν L hL).1 (fun S' hS' hS'm j => ?_) (fun x : D => h x)
    (fun x y hxy => hmono x.2 y.2 hxy) hm (fun t ht => ?_) j
  · convert key using 3 with t
    exact (stoch_integral_comap hD (hμD t t.2) h).symm
  · obtain ⟨S, hSu, hSm, hSD⟩ := exists_measurable_upperSet_extension hD
      (he.measurableSet_image.2 hS'm) (Subtype.coe_image_subset D S') (by
        rintro _ ⟨a, ha, rfl⟩ b hb hab
        exact ⟨⟨b, hb⟩, hS' (show a ≤ ⟨b, hb⟩ from hab) ha, rfl⟩)
    convert hS S hSu hSm j using 3 with t
    rw [measureReal_def, measureReal_def, he.comap_apply, ← hSD]
    congr 1
    refine measure_congr ?_
    filter_upwards [mem_ae_iff.2 (hμD t t.2)] with x hx
    exact propext ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  · have h1 : IntegrableOn h D (μ t) := (hint t ht).integrableOn
    exact (integrableOn_iff_comap_subtypeVal hD).1 h1

/-- **Corollary 3.9.1(a)** (Topkis, p. 161) for functions on the support: if the distributions are
stochastically increasing on `T` and concentrated on the Borel set `D`, the expectation of each
function that is increasing on `D` is increasing in `t`. -/
theorem corollary_3_9_1_a_support {τ E : Type*} [Preorder τ] [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] [Preorder E] [OrderClosedTopology E] {μ : τ → Measure E}
    {T : Set τ} (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) {D : Set E} (hD : MeasurableSet D)
    (hμD : ∀ t ∈ T, μ t Dᶜ = 0) (hS : StochIncreasingOn μ T)
    {h : E → ℝ} (hmono : MonotoneOn h D) (hm : Measurable fun x : D => h x)
    (hint : ∀ t ∈ T, Integrable h (μ t)) : MonotoneOn (fun t => ∫ w, h w ∂μ t) T := by
  simp only [StochIncreasingOn, stoch_monotoneOn_iff] at hS ⊢
  exact stoch_linear_support hμ hD hμD
    (fun j : {p : T × T // p.1 ≤ p.2} => stochDiff j.1.1 j.1.2) (fun j => sub_self _) hS hmono hm
    hint

/-- **Corollary 3.9.1(a)** (Topkis, p. 161), decreasing version, for functions on the support. -/
theorem corollary_3_9_1_a_decreasing_support {τ E : Type*} [Preorder τ] [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E] [Preorder E] [OrderClosedTopology E]
    {μ : τ → Measure E} {T : Set τ} (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) {D : Set E}
    (hD : MeasurableSet D) (hμD : ∀ t ∈ T, μ t Dᶜ = 0) (hS : StochDecreasingOn μ T)
    {h : E → ℝ} (hmono : MonotoneOn h D) (hm : Measurable fun x : D => h x)
    (hint : ∀ t ∈ T, Integrable h (μ t)) : AntitoneOn (fun t => ∫ w, h w ∂μ t) T := by
  simp only [StochDecreasingOn, stoch_antitoneOn_iff] at hS ⊢
  exact stoch_linear_support hμ hD hμD
    (fun j : {p : T × T // p.1 ≤ p.2} => stochDiff j.1.2 j.1.1) (fun j => sub_self _) hS hmono hm
    hint

/-- **Corollary 3.9.1(b)** (Topkis, p. 161) for functions on the support: if the distributions are
stochastically supermodular on the sublattice `T` and concentrated on the Borel set `D`, the
expectation of each function that is increasing on `D` is supermodular in `t`. -/
theorem corollary_3_9_1_b_support {τ E : Type*} [Lattice τ] [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] [Preorder E] [OrderClosedTopology E] {μ : τ → Measure E}
    {T : Set τ} (hT : IsSublattice T) (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) {D : Set E}
    (hD : MeasurableSet D) (hμD : ∀ t ∈ T, μ t Dᶜ = 0) (hS : StochSupermodularOn μ T)
    {h : E → ℝ} (hmono : MonotoneOn h D) (hm : Measurable fun x : D => h x)
    (hint : ∀ t ∈ T, Integrable h (μ t)) : SupermodularOn (fun t => ∫ w, h w ∂μ t) T := by
  simp only [StochSupermodularOn, stoch_supermodularOn_iff hT] at hS ⊢
  exact stoch_linear_support hμ hD hμD (fun j : T × T => stochSquare j.1 j.2
    ⟨j.1 ⊔ j.2, hT.supClosed j.1.2 j.2.2⟩ ⟨j.1 ⊓ j.2, hT.infClosed j.1.2 j.2.2⟩)
    (fun j => by rw [stochSquare_apply, sub_self]) hS hmono hm hint

/-- **Corollary 3.9.1(b)** (Topkis, p. 161), submodular version, for functions on the support. -/
theorem corollary_3_9_1_b_submodular_support {τ E : Type*} [Lattice τ] [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E] [Preorder E] [OrderClosedTopology E]
    {μ : τ → Measure E} {T : Set τ} (hT : IsSublattice T)
    (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) {D : Set E} (hD : MeasurableSet D)
    (hμD : ∀ t ∈ T, μ t Dᶜ = 0) (hS : StochSubmodularOn μ T)
    {h : E → ℝ} (hmono : MonotoneOn h D) (hm : Measurable fun x : D => h x)
    (hint : ∀ t ∈ T, Integrable h (μ t)) : SubmodularOn (fun t => ∫ w, h w ∂μ t) T := by
  simp only [StochSubmodularOn, stoch_submodularOn_iff hT] at hS ⊢
  exact stoch_linear_support hμ hD hμD (fun j : T × T => stochSquare
    ⟨j.1 ⊔ j.2, hT.supClosed j.1.2 j.2.2⟩ ⟨j.1 ⊓ j.2, hT.infClosed j.1.2 j.2.2⟩ j.1 j.2)
    (fun j => by rw [stochSquare_apply, sub_self]) hS hmono hm hint

/-! ### Images under increasing maps -/

/-- The image of a stochastically increasing family under an increasing map. -/
theorem StochIncreasingOn.map {τ E F : Type*} [Preorder τ] [Preorder E] [MeasurableSpace E]
    [Preorder F] [MeasurableSpace F] {μ : τ → Measure E} {T : Set τ} (h : StochIncreasingOn μ T)
    {φ : E → F} (hφ : Monotone φ) (hm : Measurable φ) :
    StochIncreasingOn (fun t => (μ t).map φ) T := fun S hS hSm => by
  simp only [map_measureReal_apply hm hSm]
  exact h (hS.preimage hφ) (hm hSm)

/-- The image of a stochastically decreasing family under an increasing map. -/
theorem StochDecreasingOn.map {τ E F : Type*} [Preorder τ] [Preorder E] [MeasurableSpace E]
    [Preorder F] [MeasurableSpace F] {μ : τ → Measure E} {T : Set τ} (h : StochDecreasingOn μ T)
    {φ : E → F} (hφ : Monotone φ) (hm : Measurable φ) :
    StochDecreasingOn (fun t => (μ t).map φ) T := fun S hS hSm => by
  simp only [map_measureReal_apply hm hSm]
  exact h (hS.preimage hφ) (hm hSm)

/-- The image of a stochastically supermodular family under an increasing map. -/
theorem StochSupermodularOn.map {τ E F : Type*} [Lattice τ] [Preorder E] [MeasurableSpace E]
    [Preorder F] [MeasurableSpace F] {μ : τ → Measure E} {T : Set τ}
    (h : StochSupermodularOn μ T) {φ : E → F} (hφ : Monotone φ) (hm : Measurable φ) :
    StochSupermodularOn (fun t => (μ t).map φ) T := fun S hS hSm => by
  simp only [map_measureReal_apply hm hSm]
  exact h (hS.preimage hφ) (hm hSm)

/-- The image of a stochastically convex family under an increasing map. -/
theorem StochConvexOn.map {τ E F : Type*} [AddCommMonoid τ] [Module ℝ τ] [Preorder E]
    [MeasurableSpace E] [Preorder F] [MeasurableSpace F] {μ : τ → Measure E} {T : Set τ}
    (h : StochConvexOn μ T) {φ : E → F} (hφ : Monotone φ) (hm : Measurable φ) :
    StochConvexOn (fun t => (μ t).map φ) T := fun S hS hSm => by
  simp only [map_measureReal_apply hm hSm]
  exact h (hS.preimage hφ) (hm hSm)

/-! ### Independent components -/

/-- The probability of a set for a product measure is the expectation of the probability of its
sections. -/
theorem stoch_prod_real {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] (μ : Measure E)
    (ν : Measure F) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {S : Set (E × F)}
    (hS : MeasurableSet S) : (μ.prod ν).real S = ∫ x, ν.real (Prod.mk x ⁻¹' S) ∂μ := by
  simp only [measureReal_def]
  rw [Measure.prod_apply hS, integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
    (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)]

/-- **Independent stochastically increasing vectors** (Shaked and Shanthikumar; Topkis, p. 162): a
random vector composed of two independent stochastically increasing random vectors is stochastically
increasing. The analogous statement for stochastic convexity is false: `example_3_9_2_vector`. -/
theorem claim_3_9_product_increasing {τ E F : Type*} [Preorder τ] [Preorder E] [MeasurableSpace E]
    [Preorder F] [MeasurableSpace F] {μ : τ → Measure E} {ν : τ → Measure F} {T : Set τ}
    (hμp : ∀ t ∈ T, IsProbabilityMeasure (μ t)) (hνp : ∀ t ∈ T, IsProbabilityMeasure (ν t))
    (hμ : StochIncreasingOn μ T) (hν : StochIncreasingOn ν T) :
    StochIncreasingOn (fun t => (μ t).prod (ν t)) T := by
  intro S hS hSm s hs t ht hst
  have := hμp s hs
  have := hμp t ht
  have := hνp s hs
  have := hνp t ht
  dsimp only
  rw [stoch_prod_real _ _ hSm, stoch_prod_real _ _ hSm]
  have hmeas : ∀ r ∈ T, Measurable fun x => (ν r).real (Prod.mk x ⁻¹' S) := fun r hr => by
    have := hνp r hr
    exact (measurable_measure_prodMk_left hSm).ennreal_toReal
  have hint : ∀ r ∈ T, ∀ r' ∈ T, Integrable (fun x => (ν r).real (Prod.mk x ⁻¹' S)) (μ r') :=
    fun r hr r' hr' => by
      have := hνp r hr
      have := hμp r' hr'
      refine Integrable.of_bound (hmeas r hr).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  have h1 : ∫ x, (ν s).real (Prod.mk x ⁻¹' S) ∂μ s ≤ ∫ x, (ν t).real (Prod.mk x ⁻¹' S) ∂μ s := by
    refine integral_mono (hint s hs s hs) (hint t ht s hs) fun x => ?_
    exact hν (S := Prod.mk x ⁻¹' S) (hS.preimage fun a b hab => ⟨le_rfl, hab⟩)
      (measurable_prodMk_left hSm) hs ht hst
  have hup : Monotone fun x => (ν t).real (Prod.mk x ⁻¹' S) := fun a b hab => by
    refine measureReal_mono fun y hy => ?_
    exact hS (show (a, y) ≤ (b, y) from ⟨hab, le_rfl⟩) hy
  exact h1.trans ((corollary_3_9_1_a hμp).1 hμ _ hup (hmeas t ht) (fun r hr => hint t ht r hr)
    hs ht hst)

end Topkis.DynamicStochastic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Generating stochastically supermodular families (Topkis, Subsection 3.9.1, pp. 162-163)

* `lemma_3_9_2`: a stochastically decreasing and stochastically convex family, composed with an
  increasing submodular function, is stochastically supermodular.
* `lemma_3_9_3`: two families side by side, the first constant and the second stochastically
  increasing.

Both lemmas are stated for families on an arbitrary ordered measurable space, and Lemma 3.9.3 for
arbitrary chains in place of subsets of the real line.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.Lattices Topkis.SupermodularFunctions

/-- A decreasing convex function of an increasing submodular function is supermodular: the case of
Lemma 2.6.4 (Topkis, p. 56) that Lemma 3.9.2 uses. -/
theorem stoch_comp_convex_antitone {ζ : Type*} [Lattice ζ] {Z : Set ζ} (hZ : IsSublattice Z)
    {T : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ T φ) (hanti : AntitoneOn φ T) {t : ζ → ℝ}
    (ht : Set.MapsTo t Z T) (hmono : MonotoneOn t Z) (hsub : SubmodularOn t Z) :
    SupermodularOn (fun z => φ (t z)) Z := by
  intro x hx y hy
  have hj := hZ.supClosed hx hy
  have hm := hZ.infClosed hx hy
  have h1 := submodularOn_iff.1 hsub hx hy
  have h2 : t (x ⊓ y) ≤ t x := hmono hm hx inf_le_left
  have h3 : t x ≤ t (x ⊔ y) := hmono hx hj le_sup_left
  have h4 : t (x ⊓ y) ≤ t y := hmono hm hy inf_le_right
  -- the point `t y - (t x - t (x ⊓ y))` is replaced by a comparison of increments
  have h5 : t (x ⊓ y) + (t (x ⊔ y) - t x) ∈ T := by
    refine hφ.1.ordConnected.out (ht hm) (ht hy) ⟨by linarith, by linarith⟩
  have h6 := convexOn_increment hφ (p := t (x ⊓ y)) (q := t x) (d := t (x ⊔ y) - t x) (ht hm)
    (by simpa using ht hj) h2 (by linarith)
  rw [add_sub_cancel] at h6
  have h7 : φ (t y) ≤ φ (t (x ⊓ y) + (t (x ⊔ y) - t x)) := hanti h5 (ht hy) (by linarith)
  dsimp only
  linarith

/-- **Lemma 3.9.2** (Topkis, p. 162): if the family `F_t` is stochastically decreasing and
stochastically convex in `t` on a convex set `T` of real numbers, and `t(z)` is an increasing
submodular function from a sublattice `Z` into `T`, then `F_{t(z)}` is stochastically supermodular
in `z` on `Z`. -/
theorem lemma_3_9_2 {ζ E : Type*} [Lattice ζ] [Preorder E] [MeasurableSpace E]
    {μ : ℝ → Measure E} {T : Set ℝ} (hdec : StochDecreasingOn μ T) (hconv : StochConvexOn μ T)
    {Z : Set ζ} (hZ : IsSublattice Z) {t : ζ → ℝ} (ht : Set.MapsTo t Z T) (hmono : MonotoneOn t Z)
    (hsub : SubmodularOn t Z) : StochSupermodularOn (fun z => μ (t z)) Z := fun _ hS hSm =>
  stoch_comp_convex_antitone hZ (hconv hS hSm) (hdec hS hSm) ht hmono hsub

/-- The union `Z₁ × {1} ∪ Z₂ × {2}` of Lemma 3.9.3 is a sublattice. -/
theorem lemma_3_9_3_sublattice {ζ ι : Type*} [LinearOrder ζ] [LinearOrder ι] {Z₁ Z₂ : Set ζ}
    (hZ : InducedLE Z₁ Z₂) {a b : ι} (hab : a < b) :
    IsSublattice (Z₁ ×ˢ {a} ∪ Z₂ ×ˢ {b}) := by
  have hself : ∀ Z : Set ζ, ∀ x ∈ Z, ∀ y ∈ Z, x ⊔ y ∈ Z ∧ x ⊓ y ∈ Z := fun Z x hx y hy => by
    rcases le_total x y with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h]
      exact ⟨hy, hx⟩
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
      exact ⟨hx, hy⟩
  constructor
  · rintro ⟨x, i⟩ (⟨hx, rfl⟩ | ⟨hx, rfl⟩) ⟨y, j⟩ (⟨hy, hj⟩ | ⟨hy, hj⟩) <;>
      obtain rfl : j = _ := hj
    · exact .inl ⟨(hself _ x hx y hy).1, sup_idem _⟩
    · exact .inr ⟨(hZ hx hy).2, sup_eq_right.2 hab.le⟩
    · refine .inr ⟨?_, sup_eq_left.2 hab.le⟩
      have := (hZ hy hx).2
      rwa [sup_comm] at this
    · exact .inr ⟨(hself _ x hx y hy).1, sup_idem _⟩
  · rintro ⟨x, i⟩ (⟨hx, rfl⟩ | ⟨hx, rfl⟩) ⟨y, j⟩ (⟨hy, hj⟩ | ⟨hy, hj⟩) <;>
      obtain rfl : j = _ := hj
    · exact .inl ⟨(hself _ x hx y hy).2, inf_idem _⟩
    · exact .inl ⟨(hZ hx hy).1, inf_eq_left.2 hab.le⟩
    · refine .inl ⟨?_, inf_eq_right.2 hab.le⟩
      have := (hZ hy hx).1
      rwa [inf_comm] at this
    · exact .inr ⟨(hself _ x hx y hy).2, inf_idem _⟩

/-- **Lemma 3.9.3** (Topkis, p. 163): let `Z₁ ⊑ Z₂` be subsets of a chain (of the real line in the
book), let the distribution `F_{z,a}` not depend on `z ∈ Z₁`, and let `F_{z,b}` be stochastically
increasing in `z` on `Z₂`, where `a < b` (`a = 1`, `b = 2` in the book). Then `F_{z,i}` is
stochastically supermodular in `(z, i)` on `Z₁ × {a} ∪ Z₂ × {b}`. -/
theorem lemma_3_9_3 {ζ ι E : Type*} [LinearOrder ζ] [LinearOrder ι] [Preorder E]
    [MeasurableSpace E] {μ : ζ × ι → Measure E} {Z₁ Z₂ : Set ζ} (hZ : InducedLE Z₁ Z₂) {a b : ι}
    (hab : a < b) (h1 : ∀ x ∈ Z₁, ∀ y ∈ Z₁, μ (x, a) = μ (y, a))
    (h2 : StochIncreasingOn (fun z => μ (z, b)) Z₂) :
    StochSupermodularOn μ (Z₁ ×ˢ {a} ∪ Z₂ ×ˢ {b}) := by
  intro S hS hSm
  have key : ∀ x ∈ Z₁, ∀ y ∈ Z₂, (μ (x, a)).real S + (μ (y, b)).real S ≤
      (μ (x ⊔ y, b)).real S + (μ (x ⊓ y, a)).real S := by
    intro x hx y hy
    obtain ⟨hm, hj⟩ := hZ hx hy
    rw [h1 x hx _ hm, add_comm]
    exact add_le_add (h2 hS hSm hy hj le_sup_right) le_rfl
  refine supermodularOn_of_unordered ?_
  rintro ⟨x, i⟩ (⟨hx, rfl⟩ | ⟨hx, rfl⟩) ⟨y, j⟩ (⟨hy, hj⟩ | ⟨hy, hj⟩) hn1 hn2 <;>
    obtain rfl : j = _ := hj
  · exact ((le_total x y).elim (fun h => hn1 ⟨h, le_rfl⟩) fun h => hn2 ⟨h, le_rfl⟩).elim
  · simpa only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hab.le, inf_eq_left.2 hab.le]
      using key x hx y hy
  · have := key y hy x hx
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hab.le, inf_eq_right.2 hab.le]
    rw [sup_comm x y, inf_comm x y]
    linarith
  · exact ((le_total x y).elim (fun h => hn1 ⟨h, le_rfl⟩) fun h => hn2 ⟨h, le_rfl⟩).elim

end Topkis.DynamicStochastic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Families of distributions on the real line (Topkis, Lemma 3.9.1, p. 161)

For distributions on `ℝ` the stochastic properties can be read off the survival function
`1 - F_t(w)`, where `F_t(w)` is Mathlib's `ProbabilityTheory.cdf (μ t) w`.

* `lemma_3_9_1_a`: a set `𝓕` of functions of `t` that is closed for pointwise convergence contains
  the probabilities of all increasing sets if and only if it contains `t ↦ 1 - F_t(w)` for all `w`.
  The set `𝓕` need not contain constants: `0` and `1` are limits of survival functions.
* `lemma_3_9_1_b`, `lemma_3_9_1_c`, `lemma_3_9_1_d` and their dual versions.
* `stoch_exists_law`: a continuous increasing function with limits `0` and `1` is a distribution
  function, used for the families of Example 3.9.1.

Increasing subsets of the real line are Borel sets, so there is no measurability condition here.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.SupermodularFunctions

/-- An increasing subset of the real line is empty, everything, a closed half-line or an open
half-line (Topkis, p. 161, proof of Lemma 3.9.1). -/
theorem stoch_upperSet_real_cases {S : Set ℝ} (hS : IsUpperSet S) :
    S = ∅ ∨ S = Set.univ ∨ ∃ a, S = Set.Ici a ∨ S = Set.Ioi a := by
  rcases S.eq_empty_or_nonempty with h | hne
  · exact .inl h
  by_cases hb : BddBelow S
  · refine .inr (.inr ⟨sInf S, ?_⟩)
    have hIoi : Set.Ioi (sInf S) ⊆ S := fun x hx => by
      obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hne hx
      exact hS hyx.le hy
    by_cases ha : sInf S ∈ S
    · exact .inl (Set.Subset.antisymm (fun x hx => csInf_le hb hx) fun x hx => hS hx ha)
    · refine .inr (Set.Subset.antisymm (fun x hx => ?_) hIoi)
      exact lt_of_le_of_ne (csInf_le hb hx) fun e => ha (e ▸ hx)
  · refine .inr (.inl (Set.eq_univ_of_forall fun x => ?_))
    obtain ⟨y, hy, hyx⟩ := not_bddBelow_iff.1 hb x
    exact hS hyx.le hy

/-- An increasing subset of the real line is a Borel set. -/
theorem stoch_upperSet_real_measurable {S : Set ℝ} (hS : IsUpperSet S) : MeasurableSet S :=
  hS.ordConnected.measurableSet

/-- The survival function is the probability of an open half-line. -/
theorem stoch_survival_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (w : ℝ) :
    1 - ProbabilityTheory.cdf μ w = μ.real (Set.Ioi w) := by
  rw [ProbabilityTheory.cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]

/-- **Lemma 3.9.1(a)** (Topkis, p. 161): for distributions on the real line and a set `𝓕` of
functions of the parameter that is closed for pointwise convergence, the probability of each
increasing set is in `𝓕` if and only if `1 - F_t(w)` is in `𝓕` for each real `w`. -/
theorem lemma_3_9_1_a {τ : Type*} (μ : τ → Measure ℝ) [∀ t, IsProbabilityMeasure (μ t)]
    {𝓕 : Set (τ → ℝ)} (hF : IsClosed 𝓕) :
    (∀ S : Set ℝ, IsUpperSet S → (fun t => (μ t).real S) ∈ 𝓕) ↔
      ∀ w : ℝ, (fun t => 1 - ProbabilityTheory.cdf (μ t) w) ∈ 𝓕 := by
  constructor
  · intro h w
    simp only [stoch_survival_eq]
    exact h _ (isUpperSet_Ioi w)
  · intro h S hS
    rcases stoch_upperSet_real_cases hS with rfl | rfl | ⟨a, rfl | rfl⟩
    · refine hF.mem_of_tendsto (b := Filter.atTop) (tendsto_pi_nhds.2 fun t => ?_)
        (Filter.Eventually.of_forall h)
      rw [measureReal_empty]
      simpa using (ProbabilityTheory.tendsto_cdf_atTop (μ t)).const_sub 1
    · refine hF.mem_of_tendsto (b := Filter.atBot) (tendsto_pi_nhds.2 fun t => ?_)
        (Filter.Eventually.of_forall h)
      rw [probReal_univ]
      simpa using (ProbabilityTheory.tendsto_cdf_atBot (μ t)).const_sub 1
    · refine hF.mem_of_tendsto (b := Filter.atTop)
        (f := fun (n : ℕ) t => 1 - ProbabilityTheory.cdf (μ t) (a - 1 / ((n : ℝ) + 1)))
        (tendsto_pi_nhds.2 fun t => ?_) (Filter.Eventually.of_forall fun n => h _)
      simp only [stoch_survival_eq]
      have hI : ⋂ n : ℕ, Set.Ioi (a - 1 / ((n : ℝ) + 1)) = Set.Ici a := by
        ext x
        simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_Ici]
        constructor
        · intro hx
          refine le_of_forall_pos_lt_add fun ε hε => ?_
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          linarith [hx n]
        · intro hx n
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
          linarith
      rw [← hI]
      refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
        (tendsto_measure_iInter_atTop (fun n => measurableSet_Ioi.nullMeasurableSet) ?_
          ⟨0, measure_ne_top _ _⟩)
      intro n m hnm x hx
      have := Nat.one_div_le_one_div (α := ℝ) hnm
      exact lt_of_le_of_lt (sub_le_sub_left this a) hx
    · have := h a
      simpa only [stoch_survival_eq] using this

/-- Lemma 3.9.1(a) for properties given by linear inequalities on a set `T` of parameters. -/
theorem stoch_linear_cdf_iff {τ J : Type*} {μ : τ → Measure ℝ} {T : Set τ}
    (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) (L : J → (T → ℝ) →L[ℝ] ℝ) :
    (∀ S : Set ℝ, IsUpperSet S → MeasurableSet S → ∀ j, 0 ≤ L j fun t => (μ t).real S) ↔
      ∀ w : ℝ, ∀ j, 0 ≤ L j fun t => 1 - ProbabilityTheory.cdf (μ t) w := by
  have hp : ∀ t : T, IsProbabilityMeasure (μ t) := fun t => hμ t t.2
  have hC : IsClosed {g : T → ℝ | ∀ j, 0 ≤ L j g} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (L j).continuous
  have h := lemma_3_9_1_a (fun t : T => μ t) hC
  exact ⟨fun H => h.1 fun S hS => H S hS (stoch_upperSet_real_measurable hS),
    fun H S hS _ => h.2 H S hS⟩

/-- **Lemma 3.9.1(b)** (Topkis, p. 161): distributions on the real line are stochastically
increasing in `t` on `T` if and only if `1 - F_t(w)` is increasing in `t` on `T` for each `w`. -/
theorem lemma_3_9_1_b {τ : Type*} [Preorder τ] {μ : τ → Measure ℝ} {T : Set τ}
    (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) :
    StochIncreasingOn μ T ↔ ∀ w, MonotoneOn (fun t => 1 - ProbabilityTheory.cdf (μ t) w) T := by
  simp only [StochIncreasingOn, stoch_monotoneOn_iff]
  exact stoch_linear_cdf_iff hμ (fun j : {p : T × T // p.1 ≤ p.2} => stochDiff j.1.1 j.1.2)

/-- **Lemma 3.9.1(b)** (Topkis, p. 161), decreasing version. -/
theorem lemma_3_9_1_b_decreasing {τ : Type*} [Preorder τ] {μ : τ → Measure ℝ} {T : Set τ}
    (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) :
    StochDecreasingOn μ T ↔ ∀ w, AntitoneOn (fun t => 1 - ProbabilityTheory.cdf (μ t) w) T := by
  simp only [StochDecreasingOn, stoch_antitoneOn_iff]
  exact stoch_linear_cdf_iff hμ (fun j : {p : T × T // p.1 ≤ p.2} => stochDiff j.1.2 j.1.1)

/-- **Lemma 3.9.1(c)** (Topkis, p. 161): on a sublattice `T`, distributions on the real line are
stochastically supermodular if and only if `1 - F_t(w)` is supermodular in `t` for each `w`. -/
theorem lemma_3_9_1_c {τ : Type*} [Lattice τ] {μ : τ → Measure ℝ} {T : Set τ}
    (hT : IsSublattice T) (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) :
    StochSupermodularOn μ T ↔
      ∀ w, SupermodularOn (fun t => 1 - ProbabilityTheory.cdf (μ t) w) T := by
  simp only [StochSupermodularOn, stoch_supermodularOn_iff hT]
  exact stoch_linear_cdf_iff hμ (fun j : T × T => stochSquare j.1 j.2
    ⟨j.1 ⊔ j.2, hT.supClosed j.1.2 j.2.2⟩ ⟨j.1 ⊓ j.2, hT.infClosed j.1.2 j.2.2⟩)

/-- **Lemma 3.9.1(c)** (Topkis, p. 161), submodular version. -/
theorem lemma_3_9_1_c_submodular {τ : Type*} [Lattice τ] {μ : τ → Measure ℝ} {T : Set τ}
    (hT : IsSublattice T) (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) :
    StochSubmodularOn μ T ↔
      ∀ w, SubmodularOn (fun t => 1 - ProbabilityTheory.cdf (μ t) w) T := by
  simp only [StochSubmodularOn, stoch_submodularOn_iff hT]
  exact stoch_linear_cdf_iff hμ (fun j : T × T => stochSquare
    ⟨j.1 ⊔ j.2, hT.supClosed j.1.2 j.2.2⟩ ⟨j.1 ⊓ j.2, hT.infClosed j.1.2 j.2.2⟩ j.1 j.2)

/-- **Lemma 3.9.1(d)** (Topkis, p. 161): on a convex set `T`, distributions on the real line are
stochastically convex if and only if `1 - F_t(w)` is convex in `t` for each `w`. -/
theorem lemma_3_9_1_d {τ : Type*} [AddCommMonoid τ] [Module ℝ τ] {μ : τ → Measure ℝ} {T : Set τ}
    (hT : Convex ℝ T) (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) :
    StochConvexOn μ T ↔ ∀ w, ConvexOn ℝ T (fun t => 1 - ProbabilityTheory.cdf (μ t) w) := by
  simp only [StochConvexOn, stoch_convexOn_iff hT]
  exact stoch_linear_cdf_iff hμ
    (fun j : (T × T) × {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 = 1} =>
      stochChord j.1.1 j.1.2 ⟨j.2.1.1 • (j.1.1 : τ) + j.2.1.2 • (j.1.2 : τ),
        hT j.1.1.2 j.1.2.2 j.2.2.1 j.2.2.2.1 j.2.2.2.2⟩ j.2.1.1 j.2.1.2)

/-- **Lemma 3.9.1(d)** (Topkis, p. 161), concave version. -/
theorem lemma_3_9_1_d_concave {τ : Type*} [AddCommMonoid τ] [Module ℝ τ] {μ : τ → Measure ℝ}
    {T : Set τ} (hT : Convex ℝ T) (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) :
    StochConcaveOn μ T ↔ ∀ w, ConcaveOn ℝ T (fun t => 1 - ProbabilityTheory.cdf (μ t) w) := by
  simp only [StochConcaveOn, stoch_concaveOn_iff hT]
  exact stoch_linear_cdf_iff hμ
    (fun j : (T × T) × {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 = 1} =>
      stochChord j.1.1 j.1.2 ⟨j.2.1.1 • (j.1.1 : τ) + j.2.1.2 • (j.1.2 : τ),
        hT j.1.1.2 j.1.2.2 j.2.2.1 j.2.2.2.1 j.2.2.2.2⟩ (-j.2.1.1) (-j.2.1.2))

/-- A continuous increasing function with limits `0` and `1` is the distribution function of a
probability measure. -/
theorem stoch_exists_law {F : ℝ → ℝ} (hmono : Monotone F) (hcont : Continuous F)
    (h0 : Filter.Tendsto F Filter.atBot (nhds 0)) (h1 : Filter.Tendsto F Filter.atTop (nhds 1)) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ w, ProbabilityTheory.cdf μ w = F w := by
  let G : StieltjesFunction ℝ := ⟨F, hmono, fun x => hcont.continuousWithinAt⟩
  exact ⟨G.measure, G.isProbabilityMeasure h0 h1, fun w => by
    rw [ProbabilityTheory.cdf_measure_stieltjesFunction G h0 h1]⟩

end Topkis.DynamicStochastic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Weibull, uniform and Bernoulli distributions (Topkis, Examples 3.9.1 and 3.9.2, p. 162)

* `example_3_9_1_a`, `example_3_9_1_b`, `example_3_9_1_c`: each family is stochastically decreasing
  and stochastically convex. The first two are stated for every family of probability measures with
  the distribution function of the book, and `weibull_exists`, `uniform_exists` show that there are
  such families; the Bernoulli family `bernoulliLaw` is given explicitly.
* `example_3_9_2`: the sum of two independent Bernoulli variables is not stochastically convex, and
  `example_3_9_2_vector`: neither is the vector of the two variables.
* `families_instance`: a stochastically supermodular family from Lemma 3.9.2.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.SupermodularFunctions

/-! ### Example 3.9.1 -/

/-- The Weibull distribution function with shape `α` and parameter `t` (Topkis, p. 162). -/
noncomputable def weibullDistribution (α t w : ℝ) : ℝ :=
  if w ≤ 0 then 0 else 1 - Real.exp (-t * w ^ α)

/-- The distribution function of the uniform distribution on `[α, α + 1/t]` (Topkis, p. 162). -/
noncomputable def uniformDistribution (α t w : ℝ) : ℝ :=
  if w ≤ α then 0 else if w ≤ α + 1 / t then t * (w - α) else 1

/-- The Bernoulli distribution function (Topkis, p. 162): the value `0` has probability `t` and the
value `1` has probability `1 - t`. -/
noncomputable def bernoulliDistribution (t w : ℝ) : ℝ := if w < 0 then 0 else if w < 1 then t else 1

/-- Exponentials of linear functions are convex. -/
theorem stoch_convexOn_exp_mul (c : ℝ) {T : Set ℝ} (hT : Convex ℝ T) :
    ConvexOn ℝ T fun t => Real.exp (-t * c) := by
  have h := (convexOn_exp.comp_linearMap ((-c) • LinearMap.id)).subset (Set.subset_univ T) hT
  refine h.congr fun t _ => ?_
  simp only [Function.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  congr 1
  ring

/-- **Example 3.9.1(a)** (Topkis, p. 162): the Weibull distributions with a fixed shape `α > 0` are
stochastically decreasing and stochastically convex in the parameter `t` on `(0, ∞)`. The proof does
not use `α > 0`, which is needed for these to be distribution functions. -/
theorem example_3_9_1_a (α : ℝ) {μ : ℝ → Measure ℝ}
    (hμ : ∀ t ∈ Set.Ioi (0 : ℝ), IsProbabilityMeasure (μ t))
    (hF : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ w, ProbabilityTheory.cdf (μ t) w = weibullDistribution α t w) :
    StochDecreasingOn μ (Set.Ioi 0) ∧ StochConvexOn μ (Set.Ioi 0) := by
  have key : ∀ w, ∀ t ∈ Set.Ioi (0 : ℝ), 1 - ProbabilityTheory.cdf (μ t) w =
      if w ≤ 0 then 1 else Real.exp (-t * w ^ α) := fun w t ht => by
    rw [hF t ht, weibullDistribution]
    split_ifs <;> ring
  constructor
  · refine (lemma_3_9_1_b_decreasing hμ).2 fun w s hs t ht hst => ?_
    dsimp only
    rw [key w s hs, key w t ht]
    split_ifs with hw
    · exact le_rfl
    · refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hst) ?_)
      exact Real.rpow_nonneg (not_le.1 hw).le _
  · refine (lemma_3_9_1_d (convex_Ioi 0) hμ).2 fun w => ?_
    refine ConvexOn.congr ?_ fun t ht => (key w t ht).symm
    split_ifs with hw
    · exact convexOn_const _ (convex_Ioi 0)
    · exact stoch_convexOn_exp_mul _ (convex_Ioi 0)

/-- There are distributions with the Weibull distribution functions, for each shape `α > 0`. -/
theorem weibull_exists {α : ℝ} (hα : 0 < α) : ∃ μ : ℝ → Measure ℝ, ∀ t ∈ Set.Ioi (0 : ℝ),
    IsProbabilityMeasure (μ t) ∧
      ∀ w, ProbabilityTheory.cdf (μ t) w = weibullDistribution α t w := by
  have h : ∀ t : ℝ, ∃ μ : Measure ℝ, t ∈ Set.Ioi (0 : ℝ) → IsProbabilityMeasure μ ∧
      ∀ w, ProbabilityTheory.cdf μ w = weibullDistribution α t w := by
    intro t
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    swap
    · exact ⟨0, fun h => absurd h ht⟩
    have ht0 : (0 : ℝ) < t := ht
    have heq : ∀ w, weibullDistribution α t w = 1 - Real.exp (-t * (max w 0) ^ α) := by
      intro w
      rw [weibullDistribution]
      split_ifs with hw
      · rw [max_eq_right hw, Real.zero_rpow hα.ne', mul_zero, Real.exp_zero, sub_self]
      · rw [max_eq_left (not_le.1 hw).le]
    refine Exists.elim (stoch_exists_law (F := weibullDistribution α t) ?_ ?_ ?_ ?_)
      fun μ hμ => ⟨μ, fun _ => hμ⟩
    · intro v w hvw
      rw [heq, heq]
      refine sub_le_sub_left (Real.exp_le_exp.2 ?_) _
      refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.2 ht0.le)
      exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max hvw le_rfl) hα.le
    · rw [funext heq]
      have : Continuous fun w : ℝ => (max w 0) ^ α :=
        (Real.continuous_rpow_const hα.le).comp (continuous_id.max continuous_const)
      fun_prop
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_le_atBot 0] with w hw
      rw [weibullDistribution]
      split_ifs <;> rfl
    · have h3 : Filter.Tendsto (fun w : ℝ => 1 - Real.exp (-(t * w ^ α))) Filter.atTop
          (nhds (1 - 0)) := by
        refine tendsto_const_nhds.sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
        exact (tendsto_rpow_atTop hα).const_mul_atTop ht0
      rw [sub_zero] at h3
      refine h3.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 0] with w hw
      rw [heq, max_eq_left hw, neg_mul]
  choose μ hμ using h
  exact ⟨μ, fun t ht => hμ t ht⟩

/-- **Example 3.9.1(a)** (Topkis, p. 162): the exponential distributions are the case `α = 1` of the
Weibull distributions, and so they are stochastically decreasing and stochastically convex. -/
theorem example_3_9_1_a_exponential :
    (∀ t ∈ Set.Ioi (0 : ℝ), ∀ w,
      ProbabilityTheory.cdf (ProbabilityTheory.expMeasure t) w = weibullDistribution 1 t w) ∧
    StochDecreasingOn ProbabilityTheory.expMeasure (Set.Ioi 0) ∧
    StochConvexOn ProbabilityTheory.expMeasure (Set.Ioi 0) := by
  have h : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ w,
      ProbabilityTheory.cdf (ProbabilityTheory.expMeasure t) w = weibullDistribution 1 t w := by
    intro t ht w
    rw [ProbabilityTheory.cdf_expMeasure_eq ht, weibullDistribution, Real.rpow_one, neg_mul]
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · simp [hw.not_ge, hw.le]
    · simp
    · simp [hw.le, hw.not_ge]
  exact ⟨h, example_3_9_1_a 1
    (fun t ht => ProbabilityTheory.isProbabilityMeasure_expMeasure ht) h⟩

/-- **Example 3.9.1(b)** (Topkis, p. 162): the uniform distributions on `[α, α + 1/t]` are
stochastically decreasing and stochastically convex in `t` on `(0, ∞)`. -/
theorem example_3_9_1_b (α : ℝ) {μ : ℝ → Measure ℝ}
    (hμ : ∀ t ∈ Set.Ioi (0 : ℝ), IsProbabilityMeasure (μ t))
    (hF : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ w, ProbabilityTheory.cdf (μ t) w = uniformDistribution α t w) :
    StochDecreasingOn μ (Set.Ioi 0) ∧ StochConvexOn μ (Set.Ioi 0) := by
  have key : ∀ w, ∀ t ∈ Set.Ioi (0 : ℝ), 1 - ProbabilityTheory.cdf (μ t) w =
      if w ≤ α then 1 else max (1 - t * (w - α)) 0 := fun w t ht => by
    have ht0 : (0 : ℝ) < t := ht
    rw [hF t ht, uniformDistribution]
    split_ifs with h1 h2
    · ring
    · rw [max_eq_left]
      have : w - α ≤ 1 / t := by linarith
      rw [le_div_iff₀ ht0] at this
      linarith
    · rw [max_eq_right, sub_self]
      have : 1 / t < w - α := by linarith
      rw [div_lt_iff₀ ht0] at this
      linarith
  constructor
  · refine (lemma_3_9_1_b_decreasing hμ).2 fun w s hs t ht hst => ?_
    dsimp only
    rw [key w s hs, key w t ht]
    split_ifs with hw
    · exact le_rfl
    · refine max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right hst ?_) _) le_rfl
      linarith
  · refine (lemma_3_9_1_d (convex_Ioi 0) hμ).2 fun w => ?_
    refine ConvexOn.congr ?_ fun t ht => (key w t ht).symm
    split_ifs with hw
    · exact convexOn_const _ (convex_Ioi 0)
    · refine ConvexOn.sup ⟨convex_Ioi 0, fun x _ y _ a b _ _ hab => ?_⟩
        (convexOn_const _ (convex_Ioi 0))
      simp only [smul_eq_mul]
      linear_combination (-hab)

/-- There are distributions with the uniform distribution functions of Example 3.9.1(b). -/
theorem uniform_exists (α : ℝ) : ∃ μ : ℝ → Measure ℝ, ∀ t ∈ Set.Ioi (0 : ℝ),
    IsProbabilityMeasure (μ t) ∧
      ∀ w, ProbabilityTheory.cdf (μ t) w = uniformDistribution α t w := by
  have h : ∀ t : ℝ, ∃ μ : Measure ℝ, t ∈ Set.Ioi (0 : ℝ) → IsProbabilityMeasure μ ∧
      ∀ w, ProbabilityTheory.cdf μ w = uniformDistribution α t w := by
    intro t
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    swap
    · exact ⟨0, fun h => absurd h ht⟩
    have ht0 : (0 : ℝ) < t := ht
    have heq : ∀ w, uniformDistribution α t w = max 0 (min 1 (t * (w - α))) := by
      intro w
      rw [uniformDistribution]
      split_ifs with h1 h2
      · have : t * (w - α) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0.le (by linarith)
        rw [max_eq_left ((min_le_right _ _).trans this)]
      · have h3 : w - α ≤ 1 / t := by linarith
        rw [le_div_iff₀ ht0] at h3
        have h4 : 0 ≤ t * (w - α) := mul_nonneg ht0.le (by linarith)
        rw [min_eq_right (by linarith), max_eq_right h4]
      · have h3 : 1 / t < w - α := by linarith
        rw [div_lt_iff₀ ht0] at h3
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    refine Exists.elim (stoch_exists_law (F := uniformDistribution α t) ?_ ?_ ?_ ?_)
      fun μ hμ => ⟨μ, fun _ => hμ⟩
    · intro v w hvw
      rw [heq, heq]
      exact max_le_max le_rfl (min_le_min le_rfl
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hvw _) ht0.le))
    · rw [funext heq]
      fun_prop
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_le_atBot α] with w hw
      rw [uniformDistribution]
      split_ifs <;> rfl
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (α + 1 / t)] with w hw
      have : 0 < 1 / t := one_div_pos.2 ht0
      rw [uniformDistribution]
      split_ifs with h1 h2
      · linarith
      · linarith
      · rfl
  choose μ hμ using h
  exact ⟨μ, fun t ht => hμ t ht⟩

/-- The Bernoulli distribution of the book: the value `0` with probability `t`, the value `1` with
probability `1 - t`. -/
noncomputable def bernoulliLaw (t : ℝ) : Measure ℝ :=
  ENNReal.ofReal t • Measure.dirac 0 + ENNReal.ofReal (1 - t) • Measure.dirac 1

/-- For `t ∈ [0, 1]` the Bernoulli distribution is a probability measure. -/
theorem bernoulliLaw_isProbabilityMeasure {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliLaw t) := by
  refine ⟨?_⟩
  rw [bernoulliLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ,
    measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add ht.1 (sub_nonneg.2 ht.2), add_sub_cancel, ENNReal.ofReal_one]

/-- Expectation for a Bernoulli distribution. -/
theorem bernoulliLaw_integral {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (h : ℝ → ℝ) :
    ∫ w, h w ∂bernoulliLaw t = t * h 0 + (1 - t) * h 1 := by
  have h1 : ∀ x : ℝ, Integrable h (Measure.dirac x) := fun x => integrable_dirac (by simp)
  rw [bernoulliLaw, integral_add_measure ((h1 0).smul_measure ENNReal.ofReal_ne_top)
    ((h1 1).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal ht.1,
    ENNReal.toReal_ofReal (sub_nonneg.2 ht.2), smul_eq_mul, smul_eq_mul]

/-- Probability of a set for a Bernoulli distribution. -/
theorem bernoulliLaw_real {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {S : Set ℝ} (hS : MeasurableSet S) :
    (bernoulliLaw t).real S = t * S.indicator 1 0 + (1 - t) * S.indicator 1 1 := by
  rw [← integral_indicator_one hS, bernoulliLaw_integral ht]

/-- The distribution function of the Bernoulli distribution. -/
theorem bernoulliLaw_cdf {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (w : ℝ) :
    ProbabilityTheory.cdf (bernoulliLaw t) w = bernoulliDistribution t w := by
  have := bernoulliLaw_isProbabilityMeasure ht
  rw [ProbabilityTheory.cdf_eq_real, bernoulliLaw_real ht measurableSet_Iic, bernoulliDistribution]
  simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
  split_ifs <;> linarith

/-- **Example 3.9.1(c)** (Topkis, p. 162): the Bernoulli distributions are stochastically decreasing
and stochastically convex in `t` on `[0, 1]`. -/
theorem example_3_9_1_c :
    StochDecreasingOn bernoulliLaw (Set.Icc 0 1) ∧ StochConvexOn bernoulliLaw (Set.Icc 0 1) := by
  have key : ∀ S : Set ℝ, IsUpperSet S → (S.indicator 1 0 : ℝ) ≤ S.indicator 1 1 := by
    intro S hS
    by_cases h : (0 : ℝ) ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hS zero_le_one h)]
      rfl
    · rw [Set.indicator_of_notMem h]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  constructor
  · intro S hS hSm s hs t ht hst
    dsimp only
    rw [bernoulliLaw_real hs hSm, bernoulliLaw_real ht hSm]
    have := mul_le_mul_of_nonneg_left (key S hS) (sub_nonneg.2 hst)
    linarith
  · intro S _ hSm
    refine ConvexOn.congr ?_ fun t ht => (bernoulliLaw_real ht hSm).symm
    refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    linear_combination (-(S.indicator 1 1 : ℝ)) * hab

/-- **Example 3.9.1(c)** (Topkis, p. 162) for any family with the Bernoulli distribution functions:
such a family consists of the measures `bernoulliLaw t`. -/
theorem example_3_9_1_c_unique {μ : ℝ → Measure ℝ}
    (hμ : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (μ t))
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w,
      ProbabilityTheory.cdf (μ t) w = bernoulliDistribution t w) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, μ t = bernoulliLaw t := by
  intro t ht
  have := hμ t ht
  have := bernoulliLaw_isProbabilityMeasure ht
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun w => ?_)
  rw [hF t ht, bernoulliLaw_cdf ht]

/-! ### Example 3.9.2 -/

/-- The distribution of the sum of two independent Bernoulli variables with parameter `t`. -/
noncomputable def bernoulliSumLaw (t : ℝ) : Measure ℝ :=
  ((bernoulliLaw t).prod (bernoulliLaw t)).map fun p => p.1 + p.2

/-- The distribution function `G_t` of Example 3.9.2 (Topkis, p. 162). -/
theorem example_3_9_2_cdf {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (w : ℝ) :
    ProbabilityTheory.cdf (bernoulliSumLaw t) w =
      if w < 0 then 0 else if w < 1 then t ^ 2 else if w < 2 then 2 * t - t ^ 2 else 1 := by
  have := bernoulliLaw_isProbabilityMeasure ht
  have hm : Measurable fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
  have : IsProbabilityMeasure (bernoulliSumLaw t) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hsec : ∀ x : ℝ, MeasurableSet (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Iic w)) :=
    fun x => measurable_prodMk_left (hm measurableSet_Iic)
  rw [ProbabilityTheory.cdf_eq_real, bernoulliSumLaw, map_measureReal_apply hm measurableSet_Iic,
    stoch_prod_real _ _ (hm measurableSet_Iic), bernoulliLaw_integral ht,
    bernoulliLaw_real ht (hsec 0), bernoulliLaw_real ht (hsec 1)]
  classical
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_Iic, Pi.one_apply]
  norm_num
  split_ifs <;> linarith

/-- **Example 3.9.2** (Topkis, p. 162): the sum of two independent Bernoulli variables, each
stochastically decreasing and stochastically convex in `t`, is not stochastically convex, because
`1 - G_t(w) = 1 - t²` for `0 ≤ w < 1`. -/
theorem example_3_9_2 : ¬ StochConvexOn bernoulliSumLaw (Set.Icc 0 1) := by
  intro h
  have hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (bernoulliSumLaw t) := fun t ht => by
    have := bernoulliLaw_isProbabilityMeasure ht
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have h1 := ((lemma_3_9_1_d (convex_Icc 0 1) hp).1 h 0).2 (Set.left_mem_Icc.2 zero_le_one)
    (Set.right_mem_Icc.2 zero_le_one) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  dsimp only at h1
  rw [example_3_9_2_cdf (by norm_num), example_3_9_2_cdf (by norm_num),
    example_3_9_2_cdf (by norm_num)] at h1
  norm_num at h1

/-- **Example 3.9.2**, for the random vector (Topkis, p. 162): the vector of two independent
stochastically convex variables need not be stochastically convex. -/
theorem example_3_9_2_vector :
    ¬ StochConvexOn (fun t => (bernoulliLaw t).prod (bernoulliLaw t)) (Set.Icc 0 1) := fun h =>
  example_3_9_2 (h.map (φ := fun p : ℝ × ℝ => p.1 + p.2)
    (fun _ _ hab => add_le_add hab.1 hab.2) (by fun_prop))

/-! ### Instance of Lemma 3.9.2 -/

/-- An instance of Lemma 3.9.2: the exponential distributions with parameter `max (z₁, z₂)`, for
positive `z₁` and `z₂`, are stochastically supermodular in `(z₁, z₂)`. -/
theorem families_instance : StochSupermodularOn
    (fun z : ℝ × ℝ => ProbabilityTheory.expMeasure (max z.1 z.2)) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  obtain ⟨-, h1, h2⟩ := example_3_9_1_a_exponential
  have hZ : IsSublattice (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    constructor
    · rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨c, d⟩ ⟨hc, hd⟩
      exact ⟨lt_max_of_lt_left (b := a) (c := c) ha, lt_max_of_lt_left (b := b) (c := d) hb⟩
    · rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨c, d⟩ ⟨hc, hd⟩
      exact ⟨lt_min (b := a) (c := c) ha hc, lt_min (b := b) (c := d) hb hd⟩
  refine lemma_3_9_2 h1 h2 hZ (t := fun z => max z.1 z.2) (fun z hz => ?_) (fun z _ w _ hzw => ?_)
    (submodularOn_iff.2 ?_)
  · exact lt_max_of_lt_left (b := z.1) (c := z.2) hz.1
  · exact max_le_max hzw.1 hzw.2
  · rintro ⟨a, b⟩ - ⟨c, d⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total a b with h | h <;> rcases le_total c d with h' | h' <;>
      rcases le_total a c with h'' | h'' <;> rcases le_total b d with h''' | h''' <;>
      rcases le_total b c with h4 | h4 <;> rcases le_total a d with h5 | h5 <;>
      simp [*] <;> linarith

end Topkis.DynamicStochastic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Markov decision processes (Topkis, Subsection 3.9.2, pp. 163-164)

A nonstationary discounted decision process with periods `1, …, k`. In period `i` the state `t` is
in `T_i`, the decision `x` is in a finite nonempty set `X_{t,i}`, the return is `r_i(x, t)`, and the
state of the next period has the distribution `F_{x,t,i}`.

* `DecisionModel`: the data. `DecisionModel.graph i` is the set `S_i` of pairs `(x, t)`.
* `DecisionModel.value n i`, `DecisionModel.postValue n i`: the recursion (3.9.1)-(3.9.2) with `n`
  periods after period `i`; `DecisionModel.f k i` and `DecisionModel.g k i` are the functions `f_i`
  and `g_i` of the book for the horizon `k`.
* `IsRegular`: the standing assumptions of pp. 163-164 (finite nonempty decision sets, bounded
  returns, distributions concentrated on the possible states).
* `MeasurableValues`: the value functions are Borel measurable on the sets of states, as the book
  assumes throughout the section (p. 159). `claim_3_9_measurable_values` derives this from
  measurability of the data when the decisions are in a countable set.
* `claim_3_9_value_is_maximum`: `f_i(t)` is the maximum of the expected present value over all
  sequences of decision rules, which is how the book introduces `f_i`.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- The data of a Markov decision process (Topkis, pp. 163-164): the possible states, the feasible
decisions, the returns and the distributions of the next state in each period, and the discount
factor. -/
structure DecisionModel (α τ : Type*) [MeasurableSpace τ] where
  states : ℕ → Set τ
  decisions : ℕ → τ → Set α
  ret : ℕ → α → τ → ℝ
  trans : ℕ → α → τ → Measure τ
  γ : ℝ

variable {α τ : Type*} [MeasurableSpace τ]

/-- The set `S_i` of pairs `(x, t)` of a feasible decision and a state (Topkis, p. 163). -/
def DecisionModel.graph (P : DecisionModel α τ) (i : ℕ) : Set (α × τ) :=
  {p | p.2 ∈ P.states i ∧ p.1 ∈ P.decisions i p.2}

/-- The section of `S_i` at the decision `x`: the states in which `x` is feasible. -/
def DecisionModel.statesAt (P : DecisionModel α τ) (i : ℕ) (x : α) : Set τ :=
  {t | t ∈ P.states i ∧ x ∈ P.decisions i t}

/-- The maximal expected present value when `n` periods follow period `i` (Topkis, p. 164). -/
noncomputable def DecisionModel.value (P : DecisionModel α τ) : ℕ → ℕ → τ → ℝ
  | 0, i, t => sSup ((fun x => P.ret i x t) '' P.decisions i t)
  | n + 1, i, t => sSup ((fun x => P.ret i x t +
      P.γ * ∫ w, DecisionModel.value P n (i + 1) w ∂P.trans i x t) '' P.decisions i t)

/-- The maximal expected present value given the decision `x` in period `i`, when `n` periods follow
(Topkis, p. 164). -/
noncomputable def DecisionModel.postValue (P : DecisionModel α τ) : ℕ → ℕ → α → τ → ℝ
  | 0, i, x, t => P.ret i x t
  | n + 1, i, x, t => P.ret i x t + P.γ * ∫ w, P.value n (i + 1) w ∂P.trans i x t

/-- The function `f_i(t)` of the book for the horizon `k` (Topkis, p. 164). -/
noncomputable def DecisionModel.f (P : DecisionModel α τ) (k i : ℕ) (t : τ) : ℝ :=
  P.value (k - i) i t

/-- The function `g_i(x, t)` of the book for the horizon `k` (Topkis, p. 164). -/
noncomputable def DecisionModel.g (P : DecisionModel α τ) (k i : ℕ) (x : α) (t : τ) : ℝ :=
  P.postValue (k - i) i x t

/-- The value is the supremum of the values given the decision. -/
theorem DecisionModel.value_eq (P : DecisionModel α τ) (n i : ℕ) (t : τ) :
    P.value n i t = sSup ((fun x => P.postValue n i x t) '' P.decisions i t) := by
  cases n <;> rfl

/-- The **standing assumptions** on the process with periods `1, …, k` (Topkis, pp. 163-164). -/
structure IsRegular (P : DecisionModel α τ) (k : ℕ) : Prop where
  γ_nonneg : 0 ≤ P.γ
  measurable_states : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → MeasurableSet (P.states i)
  finite : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ t ∈ P.states i, (P.decisions i t).Finite
  nonempty : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ t ∈ P.states i, (P.decisions i t).Nonempty
  bounded : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∃ M, ∀ p ∈ P.graph i, |P.ret i p.1 p.2| ≤ M
  probability : ∀ ⦃i⦄, 1 ≤ i → i < k → ∀ p ∈ P.graph i, IsProbabilityMeasure (P.trans i p.1 p.2)
  support : ∀ ⦃i⦄, 1 ≤ i → i < k → ∀ p ∈ P.graph i, P.trans i p.1 p.2 (P.states (i + 1))ᶜ = 0

/-- The value functions are **Borel measurable** on the sets of states (assumed on p. 159). -/
def MeasurableValues (P : DecisionModel α τ) (k : ℕ) : Prop :=
  ∀ ⦃n i⦄, 1 ≤ i → i + n = k → Measurable fun t : P.states i => P.value n i t

/-- `MeasurableValues` in terms of the functions `f_i`. -/
theorem measurableValues_iff {P : DecisionModel α τ} {k : ℕ} :
    MeasurableValues P k ↔ ∀ i, 1 ≤ i → i ≤ k → Measurable fun t : P.states i => P.f k i t := by
  constructor
  · intro h i h1 h2
    exact h h1 (by omega)
  · intro h n i h1 h2
    have := h i h1 (by omega)
    simpa only [DecisionModel.f, show k - i = n by omega] using this

/-! ### Integrals of functions on the set of states -/

/-- A bounded measurable function on the support is integrable. -/
theorem process_integrable {μ : Measure τ} [IsProbabilityMeasure μ] {D : Set τ}
    (hD : MeasurableSet D) (hμ : μ Dᶜ = 0) {V : τ → ℝ} (hV : Measurable fun t : D => V t) {M : ℝ}
    (hM : ∀ t ∈ D, |V t| ≤ M) : Integrable V μ := by
  have hp := stoch_comap_probability hD hμ inferInstance
  have h1 : IntegrableOn V D μ := (integrableOn_iff_comap_subtypeVal hD).2
    (Integrable.of_bound hV.aestronglyMeasurable M (Filter.Eventually.of_forall fun t => hM t t.2))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμ)] at h1

/-- Bound on the expectation of a function bounded on the support. -/
theorem process_abs_integral_le {μ : Measure τ} [IsProbabilityMeasure μ] {D : Set τ}
    (hμ : μ Dᶜ = 0) {V : τ → ℝ} {M : ℝ} (hM : ∀ t ∈ D, |V t| ≤ M) : |∫ w, V w ∂μ| ≤ M := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := V) (C := M)
    (by filter_upwards [mem_ae_iff.2 hμ] with t ht using hM t ht)
  simpa using h

/-- Two functions that agree on the support have the same expectation. -/
theorem process_integral_congr {μ : Measure τ} {D : Set τ} (hμ : μ Dᶜ = 0) {V W : τ → ℝ}
    (h : ∀ t ∈ D, V t = W t) : ∫ w, V w ∂μ = ∫ w, W w ∂μ :=
  integral_congr_ae (by filter_upwards [mem_ae_iff.2 hμ] with t ht using h t ht)

/-- Monotonicity of the expectation for functions ordered on the support. -/
theorem process_integral_mono {μ : Measure τ} {D : Set τ} (hμ : μ Dᶜ = 0) {V W : τ → ℝ}
    (hV : Integrable V μ) (hW : Integrable W μ) (h : ∀ t ∈ D, V t ≤ W t) :
    ∫ w, V w ∂μ ≤ ∫ w, W w ∂μ :=
  integral_mono_ae hV hW (by filter_upwards [mem_ae_iff.2 hμ] with t ht using h t ht)

/-- The difference of two expectations is bounded by a bound on the difference on the support. -/
theorem process_integral_sub_le {μ : Measure τ} [IsProbabilityMeasure μ] {D : Set τ}
    (hμ : μ Dᶜ = 0) {V W : τ → ℝ} (hV : Integrable V μ) (hW : Integrable W μ) {ε : ℝ}
    (h : ∀ t ∈ D, |V t - W t| ≤ ε) : |∫ w, V w ∂μ - ∫ w, W w ∂μ| ≤ ε := by
  rw [← integral_sub hV hW]
  exact process_abs_integral_le hμ h

/-! ### Equations (3.9.1) and (3.9.2) -/

/-- The supremum in the recursion is an attained maximum. -/
theorem value_isGreatest {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k) {n i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ k) {t : τ} (ht : t ∈ P.states i) :
    IsGreatest ((fun x => P.postValue n i x t) '' P.decisions i t) (P.value n i t) := by
  rw [P.value_eq]
  have hne := (hP.nonempty h1 h2 t ht).image fun x => P.postValue n i x t
  have hfin := (hP.finite h1 h2 t ht).image fun x => P.postValue n i x t
  exact ⟨hne.csSup_mem hfin, fun _ hy => le_csSup hfin.bddAbove hy⟩

/-- **Equation (3.9.1)** (Topkis, p. 164): `f_i(t)` is the maximum of `g_i(x, t)` over the feasible
decisions, and the maximum is attained. -/
theorem equation_3_9_1 {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ k) {t : τ} (ht : t ∈ P.states i) :
    IsGreatest ((fun x => P.g k i x t) '' P.decisions i t) (P.f k i t) :=
  value_isGreatest hP h1 h2 ht

/-- **Equation (3.9.2)** (Topkis, p. 164), with the starting value `g_k = r_k`. -/
theorem equation_3_9_2 (P : DecisionModel α τ) (k : ℕ) (x : α) (t : τ) :
    P.g k k x t = P.ret k x t ∧ ∀ i, i < k →
      P.g k i x t = P.ret i x t + P.γ * ∫ w, P.f k (i + 1) w ∂P.trans i x t := by
  constructor
  · rw [DecisionModel.g, Nat.sub_self]
    rfl
  · intro i hi
    rw [DecisionModel.g, show k - i = (k - (i + 1)) + 1 by omega]
    rfl

/-- The set of optimal decisions in state `t` of period `i` (Topkis, p. 164). -/
abbrev optimalDecisions (P : DecisionModel α τ) (k i : ℕ) (t : τ) : Set α :=
  optimalSolutions (P.g k i) (P.decisions i) t

/-- The sets of optimal decisions are nonempty (Topkis, p. 164). -/
theorem claim_3_9_optimal_nonempty {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ k) {t : τ} (ht : t ∈ P.states i) :
    (optimalDecisions P k i t).Nonempty := by
  obtain ⟨⟨x, hx, he⟩, hmax⟩ := equation_3_9_1 hP h1 h2 ht
  exact ⟨x, hx, fun y hy => (hmax ⟨y, hy, rfl⟩).trans he.ge⟩

/-- A decision is optimal exactly when it is feasible and attains `f_i(t)`. -/
theorem mem_optimalDecisions_iff {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ k) {t : τ} (ht : t ∈ P.states i) {x : α} :
    x ∈ optimalDecisions P k i t ↔ x ∈ P.decisions i t ∧ P.g k i x t = P.f k i t := by
  obtain ⟨⟨y, hy, he⟩, hmax⟩ := equation_3_9_1 hP h1 h2 ht
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, le_antisymm (hmax ⟨x, hx, rfl⟩) (he.ge.trans (h y hy))⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun z hz => (hmax ⟨z, hz, rfl⟩).trans h.ge⟩

/-- Each `f_i` is bounded on the states, in terms of the number of remaining periods. -/
theorem value_bounded {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k) :
    ∀ (n : ℕ) {i : ℕ}, 1 ≤ i → i + n = k → ∃ M, ∀ t ∈ P.states i, |P.value n i t| ≤ M := by
  intro n
  induction n with
  | zero =>
    intro i h1 h2
    obtain ⟨M, hM⟩ := hP.bounded h1 (by omega)
    refine ⟨M, fun t ht => ?_⟩
    obtain ⟨⟨x, hx, he⟩, -⟩ := value_isGreatest hP (n := 0) h1 (by omega) ht
    rw [← he]
    exact hM (x, t) ⟨ht, hx⟩
  | succ n ih =>
    intro i h1 h2
    obtain ⟨M, hM⟩ := hP.bounded h1 (by omega)
    obtain ⟨M', hM'⟩ := ih (i := i + 1) (by omega) (by omega)
    refine ⟨M + P.γ * M', fun t ht => ?_⟩
    obtain ⟨⟨x, hx, he⟩, -⟩ := value_isGreatest hP (n := n + 1) h1 (by omega) ht
    rw [← he]
    have := hP.probability h1 (by omega) (x, t) ⟨ht, hx⟩
    refine (abs_add_le _ _).trans (add_le_add (hM (x, t) ⟨ht, hx⟩) ?_)
    rw [abs_mul, abs_of_nonneg hP.γ_nonneg]
    exact mul_le_mul_of_nonneg_left (process_abs_integral_le
      (hP.support h1 (by omega) (x, t) ⟨ht, hx⟩) hM') hP.γ_nonneg

/-- **Boundedness** (Topkis, p. 164): each `f_i` is bounded on `T_i` and each `g_i` is bounded on
`S_i`. -/
theorem claim_3_9_bounded {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ k) : (∃ M, ∀ t ∈ P.states i, |P.f k i t| ≤ M) ∧
      ∃ M, ∀ p ∈ P.graph i, |P.g k i p.1 p.2| ≤ M := by
  refine ⟨value_bounded hP _ h1 (by omega), ?_⟩
  obtain ⟨M, hM⟩ := hP.bounded h1 h2
  rcases h2.eq_or_lt with rfl | h3
  · refine ⟨M, fun p hp => ?_⟩
    rw [(equation_3_9_2 P i p.1 p.2).1]
    exact hM p hp
  · obtain ⟨M', hM'⟩ := value_bounded hP (k - (i + 1)) (i := i + 1) (by omega) (by omega)
    refine ⟨M + P.γ * M', fun p hp => ?_⟩
    rw [(equation_3_9_2 P k p.1 p.2).2 i h3]
    have := hP.probability h1 h3 p hp
    refine (abs_add_le _ _).trans (add_le_add (hM p hp) ?_)
    rw [abs_mul, abs_of_nonneg hP.γ_nonneg]
    exact mul_le_mul_of_nonneg_left (process_abs_integral_le
      (hP.support h1 h3 p hp) hM') hP.γ_nonneg

/-- The next-period value function is integrable for each feasible pair. -/
theorem value_integrable {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k)
    (hm : MeasurableValues P k) {n i : ℕ} (h1 : 1 ≤ i) (h2 : i + (n + 1) = k) {p : α × τ}
    (hp : p ∈ P.graph i) : Integrable (P.value n (i + 1)) (P.trans i p.1 p.2) := by
  have := hP.probability h1 (by omega) p hp
  obtain ⟨M, hM⟩ := value_bounded hP n (i := i + 1) (by omega) (by omega)
  exact process_integrable (hP.measurable_states (by omega) (by omega))
    (hP.support h1 (by omega) p hp) (hm (by omega) (by omega)) hM

/-! ### Decision rules -/

/-- The expected present value from period `i` on, with `n` periods after period `i`, of using the
decision `δ j t` in state `t` of period `j`. -/
noncomputable def DecisionModel.policyValue (P : DecisionModel α τ) (δ : ℕ → τ → α) :
    ℕ → ℕ → τ → ℝ
  | 0, i, t => P.ret i (δ i t) t
  | n + 1, i, t => P.ret i (δ i t) t +
      P.γ * ∫ w, DecisionModel.policyValue P δ n (i + 1) w ∂P.trans i (δ i t) t

/-- A sequence of decision rules is **admissible** for the horizon `k` if the decisions are feasible
and the resulting expected values are Borel measurable functions of the state. -/
structure IsAdmissible (P : DecisionModel α τ) (k : ℕ) (δ : ℕ → τ → α) : Prop where
  feasible : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ t ∈ P.states i, δ i t ∈ P.decisions i t
  measurable : ∀ ⦃n i⦄, 1 ≤ i → i + n = k → Measurable fun t : P.states i => P.policyValue δ n i t

/-- The values of an admissible sequence of decision rules are bounded. -/
theorem policyValue_bounded {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k) {δ : ℕ → τ → α}
    (hδ : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ t ∈ P.states i, δ i t ∈ P.decisions i t) :
    ∀ (n : ℕ) {i : ℕ}, 1 ≤ i → i + n = k →
      ∃ M, ∀ t ∈ P.states i, |P.policyValue δ n i t| ≤ M := by
  intro n
  induction n with
  | zero =>
    intro i h1 h2
    obtain ⟨M, hM⟩ := hP.bounded h1 (by omega)
    exact ⟨M, fun t ht => hM (δ i t, t) ⟨ht, hδ h1 (by omega) t ht⟩⟩
  | succ n ih =>
    intro i h1 h2
    obtain ⟨M, hM⟩ := hP.bounded h1 (by omega)
    obtain ⟨M', hM'⟩ := ih (i := i + 1) (by omega) (by omega)
    refine ⟨M + P.γ * M', fun t ht => ?_⟩
    have hp : (δ i t, t) ∈ P.graph i := ⟨ht, hδ h1 (by omega) t ht⟩
    have := hP.probability h1 (by omega) _ hp
    refine (abs_add_le _ _).trans (add_le_add (hM _ hp) ?_)
    rw [abs_mul, abs_of_nonneg hP.γ_nonneg]
    exact mul_le_mul_of_nonneg_left (process_abs_integral_le
      (hP.support h1 (by omega) _ hp) hM') hP.γ_nonneg

/-- The next-period value of an admissible sequence of decision rules is integrable. -/
theorem policyValue_integrable {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k)
    {δ : ℕ → τ → α} (hδ : IsAdmissible P k δ) {n i : ℕ} (h1 : 1 ≤ i) (h2 : i + (n + 1) = k)
    {p : α × τ} (hp : p ∈ P.graph i) :
    Integrable (P.policyValue δ n (i + 1)) (P.trans i p.1 p.2) := by
  have := hP.probability h1 (by omega) p hp
  obtain ⟨M, hM⟩ := policyValue_bounded hP hδ.feasible n (i := i + 1) (by omega) (by omega)
  exact process_integrable (hP.measurable_states (by omega) (by omega))
    (hP.support h1 (by omega) p hp) (hδ.measurable (by omega) (by omega)) hM

/-- No admissible sequence of decision rules does better than the recursion. -/
theorem policyValue_le_value {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k)
    (hm : MeasurableValues P k) {δ : ℕ → τ → α} (hδ : IsAdmissible P k δ) :
    ∀ (n : ℕ) {i : ℕ}, 1 ≤ i → i + n = k → ∀ t ∈ P.states i,
      P.policyValue δ n i t ≤ P.value n i t := by
  intro n
  induction n with
  | zero =>
    intro i h1 h2 t ht
    exact (value_isGreatest hP (n := 0) h1 (by omega) ht).2
      ⟨_, hδ.feasible h1 (by omega) t ht, rfl⟩
  | succ n ih =>
    intro i h1 h2 t ht
    have hp : (δ i t, t) ∈ P.graph i := ⟨ht, hδ.feasible h1 (by omega) t ht⟩
    refine le_trans ?_ ((value_isGreatest hP (n := n + 1) h1 (by omega) ht).2 ⟨_, hp.2, rfl⟩)
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hP.γ_nonneg)
    exact process_integral_mono (hP.support h1 (by omega) _ hp)
      (policyValue_integrable hP hδ h1 h2 hp) (value_integrable hP hm h1 h2 hp)
      (ih (by omega) (by omega))

/-- Decision rules that choose an optimal decision in each state attain the values of the
recursion. -/
theorem policyValue_eq_value {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k) {δ : ℕ → τ → α}
    (hδ : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ t ∈ P.states i, δ i t ∈ optimalDecisions P k i t) :
    ∀ (n : ℕ) {i : ℕ}, 1 ≤ i → i + n = k → ∀ t ∈ P.states i,
      P.policyValue δ n i t = P.value n i t := by
  have key : ∀ (n : ℕ) {i : ℕ}, 1 ≤ i → i + n = k → ∀ t ∈ P.states i,
      P.postValue n i (δ i t) t = P.value n i t := by
    intro n i h1 h2 t ht
    have h := ((mem_optimalDecisions_iff hP h1 (by omega) ht).1 (hδ h1 (by omega) t ht)).2
    simpa only [DecisionModel.f, DecisionModel.g, show k - i = n by omega] using h
  intro n
  induction n with
  | zero => exact fun {i} h1 h2 t ht => key 0 h1 h2 t ht
  | succ n ih =>
    intro i h1 h2 t ht
    rw [← key (n + 1) h1 h2 t ht]
    have hp : (δ i t, t) ∈ P.graph i := ⟨ht, (hδ h1 (by omega) t ht).1⟩
    simp only [DecisionModel.policyValue, DecisionModel.postValue]
    rw [process_integral_congr (hP.support h1 (by omega) _ hp)
      (ih (i := i + 1) (by omega) (by omega))]

/-- There is an admissible sequence of decision rules that chooses optimal decisions. -/
theorem exists_optimal_rules {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k)
    (hm : MeasurableValues P k) (hα : Nonempty α) : ∃ δ : ℕ → τ → α, IsAdmissible P k δ ∧
      ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ t ∈ P.states i, δ i t ∈ optimalDecisions P k i t := by
  have h : ∀ (i : ℕ) (t : τ), ∃ x : α, 1 ≤ i → i ≤ k → t ∈ P.states i →
      x ∈ optimalDecisions P k i t := by
    intro i t
    by_cases hc : 1 ≤ i ∧ i ≤ k ∧ t ∈ P.states i
    · obtain ⟨x, hx⟩ := claim_3_9_optimal_nonempty hP hc.1 hc.2.1 hc.2.2
      exact ⟨x, fun _ _ _ => hx⟩
    · exact ⟨hα.some, fun a b c => absurd ⟨a, b, c⟩ hc⟩
  choose δ hδ using h
  have hδ' : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ t ∈ P.states i, δ i t ∈ optimalDecisions P k i t :=
    fun i h1 h2 t ht => hδ i t h1 h2 ht
  refine ⟨δ, ⟨fun i h1 h2 t ht => (hδ' h1 h2 t ht).1, fun n i h1 h2 => ?_⟩, hδ'⟩
  have : (fun t : P.states i => P.policyValue δ n i t) = fun t : P.states i => P.value n i t :=
    funext fun t => policyValue_eq_value hP hδ' n h1 h2 t t.2
  rw [this]
  exact hm h1 h2

/-- **The meaning of `f_i`** (Topkis, p. 164): `f_i(t)` is the maximum, over all admissible
sequences of decision rules, of the expected present value in period `i` of the returns in periods
`i, …, k` given the state `t` in period `i`. -/
theorem claim_3_9_value_is_maximum {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k)
    (hm : MeasurableValues P k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k) {t : τ} (ht : t ∈ P.states i) :
    IsGreatest {v | ∃ δ : ℕ → τ → α, IsAdmissible P k δ ∧ v = P.policyValue δ (k - i) i t}
      (P.f k i t) := by
  constructor
  · obtain ⟨δ, hδ, hopt⟩ := exists_optimal_rules hP hm ⟨(hP.nonempty h1 h2 t ht).some⟩
    exact ⟨δ, hδ, (policyValue_eq_value hP hopt _ h1 (by omega) t ht).symm⟩
  · rintro _ ⟨δ, hδ, rfl⟩
    exact policyValue_le_value hP hm hδ _ h1 (by omega) t ht

/-- **The meaning of `g_i`** (Topkis, p. 164): `g_i(x, t)` is the maximum over the decision
rules for the later periods `i + 1, …, k`, given the state `t` and the decision `x` in period
`i < k`. -/
theorem claim_3_9_post_value_is_maximum {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k)
    (hm : MeasurableValues P k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < k) {p : α × τ}
    (hp : p ∈ P.graph i) :
    IsGreatest {v | ∃ δ : ℕ → τ → α, IsAdmissible P k δ ∧ v = P.ret i p.1 p.2 +
      P.γ * ∫ w, P.policyValue δ (k - (i + 1)) (i + 1) w ∂P.trans i p.1 p.2}
      (P.g k i p.1 p.2) := by
  rw [(equation_3_9_2 P k p.1 p.2).2 i h2]
  constructor
  · obtain ⟨δ, hδ, hopt⟩ := exists_optimal_rules hP hm ⟨p.1⟩
    refine ⟨δ, hδ, ?_⟩
    rw [process_integral_congr (hP.support h1 h2 p hp)
      (policyValue_eq_value hP hopt (k - (i + 1)) (i := i + 1) (by omega) (by omega))]
    rfl
  · rintro _ ⟨δ, hδ, rfl⟩
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hP.γ_nonneg)
    exact process_integral_mono (hP.support h1 h2 p hp)
      (policyValue_integrable hP hδ h1 (by omega) hp)
      (value_integrable hP hm (n := k - (i + 1)) h1 (by omega) hp)
      (policyValue_le_value hP hm hδ _ (by omega) (by omega))

/-! ### Measurability from the data -/

/-- **Measurable data** of the process with periods `1, …, k`: for each decision `x`, the set of
states in which `x` is feasible is a Borel set, and on it the return and the probability of each
Borel set in the next period are Borel measurable functions of the state. -/
structure MeasurableData (P : DecisionModel α τ) (k : ℕ) : Prop where
  statesAt : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ x, MeasurableSet (P.statesAt i x)
  ret : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ x, Measurable fun t : P.statesAt i x => P.ret i x t
  trans : ∀ ⦃i⦄, 1 ≤ i → i < k → ∀ x, Measurable fun t : P.statesAt i x => P.trans i x t

/-- The expected value of a function on the states is measurable in the present state. -/
theorem process_measurable_integral {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k)
    (hd : MeasurableData P k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < k) (x : α) {V : τ → ℝ}
    (hV : Measurable fun t : P.states (i + 1) => V t) :
    Measurable fun t : P.statesAt i x => ∫ w, V w ∂P.trans i x t := by
  have hD := hP.measurable_states (i := i + 1) (by omega) (by omega)
  have hW : Measurable ((P.states (i + 1)).indicator V) := by
    refine measurable_of_restrict_of_restrict_compl hD ?_ ?_
    · convert hV using 1
      ext t
      exact Set.indicator_of_mem t.2 V
    · convert (measurable_const : Measurable fun _ : ((P.states (i + 1))ᶜ : Set τ) => (0 : ℝ))
        using 1
      ext t
      exact Set.indicator_of_notMem t.2 V
  let κ : ProbabilityTheory.Kernel (P.statesAt i x) τ := ⟨fun t => P.trans i x t, hd.trans h1 h2 x⟩
  have hκ : ProbabilityTheory.IsMarkovKernel κ := ⟨fun t => hP.probability h1 h2 (x, t) t.2⟩
  have h : StronglyMeasurable fun t => ∫ w, (P.states (i + 1)).indicator V w ∂κ t :=
    hW.stronglyMeasurable.integral_kernel
  convert h.measurable using 1
  ext t
  exact process_integral_congr (hP.support h1 h2 (x, t) t.2) fun w hw =>
    (Set.indicator_of_mem hw V).symm

/-- **Measurability of the value functions** (assumed on p. 159 of Topkis): with measurable data and
all decisions in a countable set `C`, each `f_i` is Borel measurable on `T_i`. -/
theorem claim_3_9_measurable_values {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k)
    (hd : MeasurableData P k) {C : Set α} (hC : C.Countable)
    (hCX : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ t ∈ P.states i, P.decisions i t ⊆ C) :
    MeasurableValues P k := by
  have step : ∀ (n i : ℕ), 1 ≤ i → i ≤ k →
      (∀ x, Measurable fun t : P.statesAt i x => P.postValue n i x t) →
        Measurable fun t : P.states i => P.value n i t := by
    intro n i h1 h2 hg
    refine measurable_of_Ioi fun a => ?_
    have he : (fun t : P.states i => P.value n i t) ⁻¹' Set.Ioi a =
        ⋃ x ∈ C, Subtype.val ⁻¹' (Subtype.val ''
          ((fun t : P.statesAt i x => P.postValue n i x t) ⁻¹' Set.Ioi a)) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_image, Subtype.exists,
        exists_and_right, exists_eq_right, exists_prop]
      obtain ⟨⟨x, hx, he⟩, hmax⟩ := value_isGreatest hP (n := n) h1 h2 t.2
      constructor
      · intro h
        exact ⟨x, ⟨hCX h1 h2 t t.2 hx, t.2, hx⟩, h.trans_eq he.symm⟩
      · rintro ⟨y, ⟨-, hy⟩, h⟩
        exact h.trans_le (hmax ⟨y, hy.2, rfl⟩)
    rw [he]
    exact MeasurableSet.biUnion hC fun x _ => measurable_subtype_coe
      ((MeasurableEmbedding.subtype_coe (hd.statesAt h1 h2 x)).measurableSet_image.2
        (hg x measurableSet_Ioi))
  intro n
  induction n with
  | zero => exact fun i h1 h2 => step 0 i h1 (by omega) (hd.ret h1 (by omega))
  | succ n ih =>
    intro i h1 h2
    refine step (n + 1) i h1 (by omega) fun x => ?_
    exact (hd.ret h1 (by omega) x).add
      ((process_measurable_integral hP hd h1 (by omega) x (ih (by omega) (by omega))).const_mul _)

/-- Let all decisions be in a countable set `C`. Decision rules are measurable when each decision is
chosen on a Borel set of states. Their expected values are then Borel measurable functions of the
state. -/
theorem isAdmissible_of_measurable {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k)
    (hd : MeasurableData P k) {C : Set α} (hC : C.Countable)
    (hCX : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ t ∈ P.states i, P.decisions i t ⊆ C) {δ : ℕ → τ → α}
    (hf : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ t ∈ P.states i, δ i t ∈ P.decisions i t)
    (hδ : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ x, MeasurableSet {t | t ∈ P.states i ∧ δ i t = x}) :
    IsAdmissible P k δ := by
  have step : ∀ (i : ℕ), 1 ≤ i → i ≤ k → ∀ G : α → τ → ℝ,
      (∀ x, Measurable fun t : P.statesAt i x => G x t) →
        Measurable fun t : P.states i => G (δ i t) t := by
    intro i h1 h2 G hG A hA
    have he : (fun t : P.states i => G (δ i t) t) ⁻¹' A =
        ⋃ x ∈ C, Subtype.val ⁻¹' ({t | t ∈ P.states i ∧ δ i t = x} ∩ Subtype.val ''
          ((fun t : P.statesAt i x => G x t) ⁻¹' A)) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right, exists_prop]
      constructor
      · intro h
        exact ⟨_, ⟨⟨hCX h1 h2 t t.2 (hf h1 h2 t t.2), t.2⟩, rfl⟩, ⟨t.2, hf h1 h2 t t.2⟩, h⟩
      · rintro ⟨x, ⟨-, rfl⟩, -, h⟩
        exact h
    rw [he]
    exact MeasurableSet.biUnion hC fun x _ => measurable_subtype_coe ((hδ h1 h2 x).inter
      ((MeasurableEmbedding.subtype_coe (hd.statesAt h1 h2 x)).measurableSet_image.2 (hG x hA)))
  refine ⟨hf, fun n => ?_⟩
  induction n with
  | zero => exact fun i h1 h2 => step i h1 (by omega) (P.ret i) (hd.ret h1 (by omega))
  | succ n ih =>
    intro i h1 h2
    refine step i h1 (by omega)
      (fun x t => P.ret i x t + P.γ * ∫ w, P.policyValue δ n (i + 1) w ∂P.trans i x t) fun x => ?_
    exact (hd.ret h1 (by omega) x).add
      ((process_measurable_integral hP hd h1 (by omega) x (ih (by omega) (by omega))).const_mul _)

end Topkis.DynamicStochastic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Monotone values and monotone decisions (Topkis, Lemma 3.9.4 and Theorem 3.9.2, pp. 164-165)

* `IncreasingModel`: the hypotheses of Lemma 3.9.4. `lemma_3_9_4`: each `f_i` is increasing.
* `SupermodularModel`: the hypotheses of Theorem 3.9.2. `theorem_3_9_2_a` to `theorem_3_9_2_d`:
  `g_i` is supermodular on `S_i`, `f_i` is supermodular on `T_i`, and the sets of optimal decisions
  and the greatest and least optimal decisions are increasing in the state.

The states are in any lattice with a Polish topology and a closed order, such as `ℝᵐ`, and the
decisions in any lattice. The step from an increasing function on the set of possible states to
Corollary 3.9.1 uses the module `StochasticOrderSupport`.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

variable {α τ : Type*} [MeasurableSpace τ] (P : DecisionModel α τ) (k : ℕ)

/-- The hypotheses of **Lemma 3.9.4** (Topkis, p. 164): decisions feasible in a state are
feasible in each higher state, returns are increasing in the state, and the distribution of the next
state is stochastically increasing in the state. -/
structure IncreasingModel [Preorder τ] : Prop where
  decisions_subset : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ s ∈ P.states i, ∀ t ∈ P.states i, s ≤ t →
    P.decisions i s ⊆ P.decisions i t
  ret_monotone : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ x, MonotoneOn (P.ret i x) (P.statesAt i x)
  trans_increasing : ∀ ⦃i⦄, 1 ≤ i → i < k → ∀ x, StochIncreasingOn (P.trans i x) (P.statesAt i x)

/-- The hypotheses of **Theorem 3.9.2** (Topkis, p. 165): those of Lemma 3.9.4, and in addition each
`S_i` is a sublattice, returns are supermodular in the decision and the state, and the distribution
of the next state is stochastically supermodular in the decision and the state. -/
structure SupermodularModel [Lattice α] [Lattice τ] : Prop where
  increasing : IncreasingModel P k
  sublattice : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → IsSublattice (P.graph i)
  ret_supermodular : ∀ ⦃i⦄, 1 ≤ i → i ≤ k →
    SupermodularOn (fun p : α × τ => P.ret i p.1 p.2) (P.graph i)
  trans_supermodular : ∀ ⦃i⦄, 1 ≤ i → i < k →
    StochSupermodularOn (fun p : α × τ => P.trans i p.1 p.2) (P.graph i)

/-! ### Lemma 3.9.4 -/

/-- One step of the backward induction for Lemma 3.9.4: the expected value of a function that is
increasing on the states of the next period is increasing in the present state. -/
theorem process_monotone_step {α τ : Type*} [MeasurableSpace τ] [TopologicalSpace τ]
    [PolishSpace τ] [BorelSpace τ] [Preorder τ] [OrderClosedTopology τ] {P : DecisionModel α τ}
    {k : ℕ} (hP : IsRegular P k) (hI : IncreasingModel P k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < k)
    {V : τ → ℝ} (hmono : MonotoneOn V (P.states (i + 1)))
    (hm : Measurable fun t : P.states (i + 1) => V t)
    (hint : ∀ p ∈ P.graph i, Integrable V (P.trans i p.1 p.2)) (x : α) :
    MonotoneOn (fun t => P.ret i x t + P.γ * ∫ w, V w ∂P.trans i x t) (P.statesAt i x) := by
  have h := corollary_3_9_1_a_support (μ := P.trans i x) (T := P.statesAt i x)
    (fun t ht => hP.probability h1 h2 (x, t) ht)
    (hP.measurable_states (i := i + 1) (by omega) (by omega))
    (fun t ht => hP.support h1 h2 (x, t) ht) (hI.trans_increasing h1 h2 x) hmono hm
    fun t ht => hint (x, t) ht
  intro s hs t ht hst
  exact add_le_add (hI.ret_monotone h1 h2.le x hs ht hst)
    (mul_le_mul_of_nonneg_left (h hs ht hst) hP.γ_nonneg)

/-- A maximum of functions increasing in the parameter over sets that grow with the parameter is
increasing. -/
theorem process_max_monotone {α τ : Type*} [MeasurableSpace τ] [Preorder τ]
    {P : DecisionModel α τ} {k : ℕ} (hI : IncreasingModel P k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k)
    {G : α → τ → ℝ} (hG : ∀ x, MonotoneOn (G x) (P.statesAt i x)) {V : τ → ℝ}
    (hV : ∀ t ∈ P.states i, IsGreatest ((fun x => G x t) '' P.decisions i t) (V t)) :
    MonotoneOn V (P.states i) := by
  intro s hs t ht hst
  obtain ⟨⟨x, hx, he⟩, -⟩ := hV s hs
  have hxt := hI.decisions_subset h1 h2 s hs t ht hst hx
  rw [← he]
  exact (hG x ⟨hs, hx⟩ ⟨ht, hxt⟩ hst).trans ((hV t ht).2 ⟨x, hxt, rfl⟩)

/-- The induction for Lemma 3.9.4, on the number of remaining periods. -/
theorem value_monotone {α τ : Type*} [MeasurableSpace τ] [TopologicalSpace τ] [PolishSpace τ]
    [BorelSpace τ] [Preorder τ] [OrderClosedTopology τ] {P : DecisionModel α τ} {k : ℕ}
    (hP : IsRegular P k) (hm : MeasurableValues P k) (hI : IncreasingModel P k) :
    ∀ (n : ℕ) {i : ℕ}, 1 ≤ i → i + n = k →
      (∀ x, MonotoneOn (P.postValue n i x) (P.statesAt i x)) ∧
        MonotoneOn (P.value n i) (P.states i) := by
  intro n
  induction n with
  | zero =>
    intro i h1 h2
    have h : ∀ x, MonotoneOn (P.postValue 0 i x) (P.statesAt i x) :=
      hI.ret_monotone h1 (by omega)
    exact ⟨h, process_max_monotone hI h1 (by omega) h fun t ht =>
      value_isGreatest hP h1 (by omega) ht⟩
  | succ n ih =>
    intro i h1 h2
    have h : ∀ x, MonotoneOn (P.postValue (n + 1) i x) (P.statesAt i x) :=
      process_monotone_step hP hI h1 (by omega) (ih (by omega) (by omega)).2
        (hm (by omega) (by omega)) fun p hp => value_integrable hP hm h1 h2 hp
    exact ⟨h, process_max_monotone hI h1 (by omega) h fun t ht =>
      value_isGreatest hP h1 (by omega) ht⟩

/-- **Lemma 3.9.4** (Topkis, p. 164): if the feasible decisions grow with the state, the returns are
increasing in the state and the distributions of the next state are stochastically increasing in the
state, then `f_i(t)` is increasing in the state `t` on `T_i` for each period `i`. -/
theorem lemma_3_9_4 {α τ : Type*} [MeasurableSpace τ] [TopologicalSpace τ] [PolishSpace τ]
    [BorelSpace τ] [Preorder τ] [OrderClosedTopology τ] {P : DecisionModel α τ} {k : ℕ}
    (hP : IsRegular P k) (hm : MeasurableValues P k) (hI : IncreasingModel P k) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ k) : MonotoneOn (P.f k i) (P.states i) :=
  (value_monotone hP hm hI (k - i) h1 (by omega)).2

/-- **Lemma 3.9.4**, the statement proved in its proof (Topkis, p. 164): `g_i(x, t)` is
increasing in the state `t` on the section of `S_i` at each decision `x`. -/
theorem lemma_3_9_4_post {α τ : Type*} [MeasurableSpace τ] [TopologicalSpace τ] [PolishSpace τ]
    [BorelSpace τ] [Preorder τ] [OrderClosedTopology τ] {P : DecisionModel α τ} {k : ℕ}
    (hP : IsRegular P k) (hm : MeasurableValues P k) (hI : IncreasingModel P k) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ k) (x : α) : MonotoneOn (P.g k i x) (P.statesAt i x) :=
  (value_monotone hP hm hI (k - i) h1 (by omega)).1 x

/-! ### Theorem 3.9.2 -/

/-- The section of `S_i` at a state is the set of feasible decisions. -/
theorem sectionAt_graph {α τ : Type*} [MeasurableSpace τ] (P : DecisionModel α τ) {i : ℕ} {t : τ}
    (ht : t ∈ P.states i) : sectionAt (P.graph i) t = P.decisions i t :=
  Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩

/-- The set of states is the projection of `S_i`, because there is a feasible decision in each
state. -/
theorem image_snd_graph {α τ : Type*} [MeasurableSpace τ] {P : DecisionModel α τ} {k : ℕ}
    (hP : IsRegular P k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k) :
    Prod.snd '' P.graph i = P.states i := by
  ext t
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp.1
  · intro ht
    obtain ⟨x, hx⟩ := hP.nonempty h1 h2 t ht
    exact ⟨(x, t), ⟨ht, hx⟩, rfl⟩

/-- One step of the backward induction for Theorem 3.9.2(a): the return plus the expected value of a
function that is increasing on the states of the next period is supermodular on `S_i`. -/
theorem process_supermodular_step {α τ : Type*} [Lattice α] [MeasurableSpace τ]
    [TopologicalSpace τ] [PolishSpace τ] [BorelSpace τ] [Lattice τ] [OrderClosedTopology τ]
    {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k) (hS : SupermodularModel P k) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i < k) {V : τ → ℝ} (hmono : MonotoneOn V (P.states (i + 1)))
    (hm : Measurable fun t : P.states (i + 1) => V t)
    (hint : ∀ p ∈ P.graph i, Integrable V (P.trans i p.1 p.2)) :
    SupermodularOn (fun p : α × τ => P.ret i p.1 p.2 + P.γ * ∫ w, V w ∂P.trans i p.1 p.2)
      (P.graph i) := by
  have h := corollary_3_9_1_b_support (μ := fun p : α × τ => P.trans i p.1 p.2)
    (hS.sublattice h1 h2.le) (hP.probability h1 h2)
    (hP.measurable_states (i := i + 1) (by omega) (by omega)) (hP.support h1 h2)
    (hS.trans_supermodular h1 h2) hmono hm hint
  refine lemma_2_6_1_b (hS.ret_supermodular h1 h2.le) fun p hp q hq => ?_
  have := mul_le_mul_of_nonneg_left (h hp hq) hP.γ_nonneg
  linarith

/-- The set of maximizers of a function that is supermodular on `S_i` over the feasible decisions is
increasing in the state, with increasing greatest and least elements (Theorems 2.8.2 and 2.8.3 for a
decision process). -/
theorem process_optimal_increasing {α τ : Type*} [Lattice α] [MeasurableSpace τ] [Lattice τ]
    {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k)
    (hsub : IsSublattice (P.graph i)) {G : α → τ → ℝ}
    (hG : SupermodularOn (fun p : α × τ => G p.1 p.2) (P.graph i)) :
    IncreasingCorrOn (optimalSolutions G (P.decisions i)) (P.states i) ∧
      IncreasingExtremes (optimalSolutions G (P.decisions i)) (P.states i) := by
  have h : IncreasingCorrOn (optimalSolutions G (P.decisions i))
      (solvableSet G (P.decisions i) (P.states i)) := by
    intro s hs t ht hst
    have h3 := theorem_2_8_2 hsub hG
      (show (optimalSolutions G (sectionAt (P.graph i)) s).Nonempty by
        rw [optimalSolutions, sectionAt_graph P hs.1]
        exact hs.2)
      (show (optimalSolutions G (sectionAt (P.graph i)) t).Nonempty by
        rw [optimalSolutions, sectionAt_graph P ht.1]
        exact ht.2) hst
    rwa [optimalSolutions, optimalSolutions, sectionAt_graph P hs.1, sectionAt_graph P ht.1] at h3
  exact ⟨problems_increasing_solvable_iff.1 h,
    extremes_of_finite h (hP.nonempty h1 h2) (hP.finite h1 h2)⟩

/-- **Theorem 3.9.2(a)** (Topkis, p. 165): `g_i(x, t)` is supermodular in `(x, t)` on `S_i`. -/
theorem theorem_3_9_2_a {α τ : Type*} [Lattice α] [MeasurableSpace τ] [TopologicalSpace τ]
    [PolishSpace τ] [BorelSpace τ] [Lattice τ] [OrderClosedTopology τ] {P : DecisionModel α τ}
    {k : ℕ} (hP : IsRegular P k) (hm : MeasurableValues P k) (hS : SupermodularModel P k) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ k) :
    SupermodularOn (fun p : α × τ => P.g k i p.1 p.2) (P.graph i) := by
  rcases h2.eq_or_lt with rfl | h3
  · simp only [(equation_3_9_2 P i _ _).1]
    exact hS.ret_supermodular h1 le_rfl
  · simp only [(equation_3_9_2 P k _ _).2 i h3]
    exact process_supermodular_step hP hS h1 h3
      (lemma_3_9_4 hP hm hS.increasing (by omega) (by omega))
      (measurableValues_iff.1 hm (i + 1) (by omega) (by omega)) fun p hp =>
        value_integrable hP hm (n := k - (i + 1)) h1 (by omega) hp

/-- **Theorem 3.9.2(b)** (Topkis, p. 165): `f_i(t)` is supermodular in the state `t` on `T_i`, so
that the components of the state are complementary. -/
theorem theorem_3_9_2_b {α τ : Type*} [Lattice α] [MeasurableSpace τ] [TopologicalSpace τ]
    [PolishSpace τ] [BorelSpace τ] [Lattice τ] [OrderClosedTopology τ] {P : DecisionModel α τ}
    {k : ℕ} (hP : IsRegular P k) (hm : MeasurableValues P k) (hS : SupermodularModel P k) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ k) : SupermodularOn (P.f k i) (P.states i) := by
  have himg := image_snd_graph hP h1 h2
  have h := theorem_2_7_6_max (hS.sublattice h1 h2) (theorem_3_9_2_a hP hm hS h1 h2)
    (g := P.f k i) fun t ht => by
      rw [himg] at ht
      rw [sectionAt_graph P ht]
      exact equation_3_9_1 hP h1 h2 ht
  rwa [himg] at h

/-- **Theorem 3.9.2(c)** (Topkis, p. 165): the set of optimal decisions in period `i` is increasing
in the state `t` on `T_i`. -/
theorem theorem_3_9_2_c {α τ : Type*} [Lattice α] [MeasurableSpace τ] [TopologicalSpace τ]
    [PolishSpace τ] [BorelSpace τ] [Lattice τ] [OrderClosedTopology τ] {P : DecisionModel α τ}
    {k : ℕ} (hP : IsRegular P k) (hm : MeasurableValues P k) (hS : SupermodularModel P k) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ k) : IncreasingCorrOn (optimalDecisions P k i) (P.states i) :=
  (process_optimal_increasing hP h1 h2 (hS.sublattice h1 h2) (theorem_3_9_2_a hP hm hS h1 h2)).1

/-- **Theorem 3.9.2(d)** (Topkis, p. 165): there are a greatest and a least optimal decision for
each state, and both are increasing in the state. -/
theorem theorem_3_9_2_d {α τ : Type*} [Lattice α] [MeasurableSpace τ] [TopologicalSpace τ]
    [PolishSpace τ] [BorelSpace τ] [Lattice τ] [OrderClosedTopology τ] {P : DecisionModel α τ}
    {k : ℕ} (hP : IsRegular P k) (hm : MeasurableValues P k) (hS : SupermodularModel P k) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ k) : IncreasingExtremes (optimalDecisions P k i) (P.states i) :=
  (process_optimal_increasing hP h1 h2 (hS.sublattice h1 h2) (theorem_3_9_2_a hP hm hS h1 h2)).2

/-- **Complementary states** (Topkis, p. 165, text): when the set of states is a product of two
sublattices, the optimal return has increasing differences in the two parts of the state. -/
theorem claim_3_9_states_complementary {α τ₁ τ₂ : Type*} [Lattice α] [Lattice τ₁] [Lattice τ₂]
    [MeasurableSpace (τ₁ × τ₂)] [TopologicalSpace (τ₁ × τ₂)] [PolishSpace (τ₁ × τ₂)]
    [BorelSpace (τ₁ × τ₂)] [OrderClosedTopology (τ₁ × τ₂)] {P : DecisionModel α (τ₁ × τ₂)}
    {k : ℕ} (hP : IsRegular P k) (hm : MeasurableValues P k) (hS : SupermodularModel P k) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ k) :
    IncreasingDiffOn (fun a b => P.f k i (a, b)) (P.states i) := by
  intro x y s t hxy hst hxs hys hxt hyt
  have h := theorem_3_9_2_b hP hm hS h1 h2 hys hxt
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hxy, inf_eq_right.2 hxy,
    sup_eq_right.2 hst, inf_eq_left.2 hst] at h
  linarith

end Topkis.DynamicStochastic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The infinite-horizon stationary process (Topkis, Subsection 3.9.2, pp. 165-166)

The data do not depend on the period, and the discount factor is in `(0, 1)`. The book assumes that
the feasible decisions do not depend on the state either; that is the case of a constant function
`X`, and it is not needed here.

* `stationaryModel`: the process. `claim_3_9_horizon_shift` is `f_{i,k} = f_{i+1,k+1}`, and
  `equation_3_9_3` the recursion (3.9.3).
* `claim_3_9_uniform_convergence`: `f_{1,k}` converges uniformly on the states to
  `stationaryLimit`; `equation_3_9_4` is the optimality equation (3.9.4).
* `claim_3_9_blackwell`: the limit is the maximal expected present value over all sequences of
  measurable decision rules (the book cites Blackwell 1965), and `claim_3_9_stationary_optimal`: a
  stationary decision rule is optimal exactly when it chooses maximizers of (3.9.5).
* `claim_3_9_limit_increasing`, `claim_3_9_limit_supermodular`, `claim_3_9_infinite_decisions`: the
  infinite-horizon form of Theorem 3.9.2.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

variable {α τ : Type*} [MeasurableSpace τ]

/-- The stationary process with states `T`, feasible decisions `X t`, return `r x t`, distribution
`F x t` of the next state and discount factor `γ` (Topkis, pp. 165-166). -/
def stationaryModel (T : Set τ) (X : τ → Set α) (r : α → τ → ℝ) (F : α → τ → Measure τ) (γ : ℝ) :
    DecisionModel α τ where
  states _ := T
  decisions _ := X
  ret _ := r
  trans _ := F
  γ := γ

/-- In a stationary process the value depends on the number of remaining periods only. -/
theorem stationary_value_eq (T : Set τ) (X : τ → Set α) (r : α → τ → ℝ) (F : α → τ → Measure τ)
    (γ : ℝ) : ∀ n i j : ℕ,
      (stationaryModel T X r F γ).value n i = (stationaryModel T X r F γ).value n j := by
  intro n
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro i j
    ext t
    simp only [DecisionModel.value]
    rw [ih (i + 1) (j + 1)]
    rfl

/-- **Horizon shift** (Topkis, p. 166): `f_{i,k}(t) = f_{i+1,k+1}(t)`. -/
theorem claim_3_9_horizon_shift (T : Set τ) (X : τ → Set α) (r : α → τ → ℝ)
    (F : α → τ → Measure τ) (γ : ℝ) (k i : ℕ) :
    (stationaryModel T X r F γ).f k i = (stationaryModel T X r F γ).f (k + 1) (i + 1) := by
  ext t
  rw [DecisionModel.f, DecisionModel.f, Nat.add_sub_add_right,
    stationary_value_eq T X r F γ (k - i) i (i + 1)]

/-- **Equation (3.9.3)** (Topkis, p. 166): the recursion on the number of periods, with an attained
maximum. -/
theorem equation_3_9_3 {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ} {F : α → τ → Measure τ}
    {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k) {k : ℕ} (hk : 2 ≤ k) {t : τ}
    (ht : t ∈ T) :
    IsGreatest ((fun x => r x t + γ * ∫ w, (stationaryModel T X r F γ).f (k - 1) 1 w ∂F x t) '' X t)
      ((stationaryModel T X r F γ).f k 1 t) := by
  have h := equation_3_9_1 (hP k) le_rfl (by omega) (t := t) ht
  simp only [(equation_3_9_2 _ k _ t).2 1 (by omega)] at h
  have h2 := claim_3_9_horizon_shift T X r F γ (k - 1) 1
  rw [show k - 1 + 1 = k by omega] at h2
  rw [h2]
  exact h

/-! ### Convergence -/

/-- The difference of two present values with the same current return. -/
theorem process_sub_form (a c u v : ℝ) : (a + c * u) - (a + c * v) = c * (u - v) := by ring

/-- The maxima of two functions differ by at most the largest difference of the functions. -/
theorem process_max_sub_le {X : Set α} {a b : α → ℝ} {A B ε : ℝ} (hA : IsGreatest (a '' X) A)
    (hB : IsGreatest (b '' X) B) (h : ∀ x ∈ X, |a x - b x| ≤ ε) : |A - B| ≤ ε := by
  obtain ⟨⟨x, hx, rfl⟩, hA'⟩ := hA
  obtain ⟨⟨y, hy, rfl⟩, hB'⟩ := hB
  have h1 := abs_le.1 (h x hx)
  have h2 := abs_le.1 (h y hy)
  have h3 := hA' ⟨y, hy, rfl⟩
  have h4 := hB' ⟨x, hx, rfl⟩
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Successive values differ by a geometrically decreasing amount. -/
theorem stationary_value_sub_le {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) : ∃ C, ∀ n, ∀ t ∈ T,
      |(stationaryModel T X r F γ).value n 1 t - (stationaryModel T X r F γ).value (n + 1) 1 t| ≤
        C * γ ^ n := by
  set P := stationaryModel T X r F γ with hPdef
  have hγ : 0 ≤ γ := (hP 1).γ_nonneg
  obtain ⟨M, hM⟩ := value_bounded (hP 1) 0 (i := 1) le_rfl (by omega)
  refine ⟨γ * M, fun n => ?_⟩
  induction n with
  | zero =>
    intro t ht
    refine process_max_sub_le (value_isGreatest (hP 2) (n := 0) le_rfl (by omega) ht)
      (value_isGreatest (hP 2) (n := 1) le_rfl (by omega) ht) fun x hx => ?_
    have := (hP 2).probability le_rfl (by omega) (x, t) ⟨ht, hx⟩
    have h1 : P.postValue 0 1 x t - P.postValue 1 1 x t =
        -(γ * ∫ w, P.value 0 1 w ∂F x t) := by
      rw [stationary_value_eq T X r F γ 0 1 2]
      exact sub_add_cancel_left _ _
    rw [h1, abs_neg, abs_mul, abs_of_nonneg hγ, pow_zero, mul_one]
    exact mul_le_mul_of_nonneg_left (process_abs_integral_le
      ((hP 2).support le_rfl (by omega) (x, t) ⟨ht, hx⟩) hM) hγ
  | succ n ih =>
    intro t ht
    refine process_max_sub_le (value_isGreatest (hP (n + 3)) (n := n + 1) le_rfl (by omega) ht)
      (value_isGreatest (hP (n + 3)) (n := n + 2) le_rfl (by omega) ht) fun x hx => ?_
    have hp : (x, t) ∈ P.graph 1 := ⟨ht, hx⟩
    have := (hP 2).probability le_rfl (by omega) (x, t) hp
    have i1 := value_integrable (hP (n + 2)) (hm (n + 2)) (n := n) le_rfl (by omega) hp
    have i2 := value_integrable (hP (n + 3)) (hm (n + 3)) (n := n + 1) le_rfl (by omega) hp
    have h1 : P.postValue (n + 1) 1 x t - P.postValue (n + 2) 1 x t =
        γ * (∫ w, P.value n 2 w ∂F x t - ∫ w, P.value (n + 1) 2 w ∂F x t) := by
      exact process_sub_form (r x t) γ _ _
    rw [h1, abs_mul, abs_of_nonneg hγ]
    refine (mul_le_mul_of_nonneg_left (process_integral_sub_le
      ((hP 2).support le_rfl (by omega) (x, t) hp) i1 i2 fun w hw => ?_) hγ).trans_eq
      (show γ * (γ * M * γ ^ n) = γ * M * γ ^ (n + 1) by ring)
    have := ih w hw
    rwa [stationary_value_eq T X r F γ n 1 2, stationary_value_eq T X r F γ (n + 1) 1 2] at this

/-- The limit `f(t)` of the maximal values `f_{1,k}(t)` as the number `k` of periods goes to
infinity (Topkis, p. 166). -/
noncomputable def stationaryLimit (T : Set τ) (X : τ → Set α) (r : α → τ → ℝ)
    (F : α → τ → Measure τ) (γ : ℝ) (t : τ) : ℝ :=
  Filter.limUnder Filter.atTop fun n => (stationaryModel T X r F γ).value n 1 t

/-- Geometric rate of convergence of the values, uniformly on the states. -/
theorem stationary_rate {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1) :
    ∃ C, ∀ n, ∀ t ∈ T,
      |(stationaryModel T X r F γ).value n 1 t - stationaryLimit T X r F γ t| ≤ C * γ ^ n := by
  obtain ⟨C, hC⟩ := stationary_value_sub_le hP hm
  refine ⟨C / (1 - γ), fun n t ht => ?_⟩
  have h0 : ∀ n, dist ((stationaryModel T X r F γ).value n 1 t)
      ((stationaryModel T X r F γ).value (n + 1) 1 t) ≤ C * γ ^ n := fun n => hC n t ht
  have h2 := dist_le_of_le_geometric_of_tendsto γ C hγ h0
    (cauchySeq_of_le_geometric γ C hγ h0).tendsto_limUnder n
  rw [Real.dist_eq] at h2
  exact h2.trans_eq (by ring)

/-- The values converge to the limit in each state. -/
theorem stationary_tendsto {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1) {t : τ} (ht : t ∈ T) :
    Filter.Tendsto (fun n => (stationaryModel T X r F γ).value n 1 t) Filter.atTop
      (nhds (stationaryLimit T X r F γ t)) := by
  obtain ⟨C, hC⟩ := stationary_value_sub_le hP hm
  have h0 : ∀ n, dist ((stationaryModel T X r F γ).value n 1 t)
      ((stationaryModel T X r F γ).value (n + 1) 1 t) ≤ C * γ ^ n := fun n => hC n t ht
  exact (cauchySeq_of_le_geometric γ C hγ h0).tendsto_limUnder

/-- **Uniform convergence** (Topkis, p. 166): the maximal values `f_{1,k}` converge uniformly on the
set of states as `k` goes to infinity. -/
theorem claim_3_9_uniform_convergence {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1) :
    TendstoUniformlyOn (fun k => (stationaryModel T X r F γ).f k 1) (stationaryLimit T X r F γ)
      Filter.atTop T := by
  obtain ⟨C, hC⟩ := stationary_rate hP hm hγ
  have h0 : Filter.Tendsto (fun k : ℕ => C * γ ^ (k - 1)) Filter.atTop (nhds 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (hP 1).γ_nonneg hγ).comp
      (Filter.tendsto_sub_atTop_nat 1)).const_mul C
    rw [mul_zero] at this
    exact this
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [h0.eventually_lt_const hε] with k hk t ht
  rw [dist_comm, Real.dist_eq]
  exact (hC (k - 1) t ht).trans_lt hk

/-- The limit is Borel measurable on the states. -/
theorem stationaryLimit_measurable {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1) :
    Measurable fun t : T => stationaryLimit T X r F γ t :=
  measurable_of_tendsto_metrizable (fun n => hm (1 + n) (n := n) (i := 1) le_rfl rfl)
    (tendsto_pi_nhds.2 fun t => stationary_tendsto hP hm hγ t.2)

/-- The limit is bounded on the states. -/
theorem stationaryLimit_bounded {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1) :
    ∃ M, ∀ t ∈ T, |stationaryLimit T X r F γ t| ≤ M := by
  obtain ⟨C, hC⟩ := stationary_rate hP hm hγ
  obtain ⟨M, hM⟩ := value_bounded (hP 1) 0 (i := 1) le_rfl (by omega)
  refine ⟨M + C, fun t ht => ?_⟩
  have h1 := abs_le.1 (hC 0 t ht)
  have h2 := abs_le.1 (hM t ht)
  rw [pow_zero, mul_one] at h1
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The limit is integrable with respect to the distribution of the next state. -/
theorem stationaryLimit_integrable {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1) {t : τ} (ht : t ∈ T)
    {x : α} (hx : x ∈ X t) : Integrable (stationaryLimit T X r F γ) (F x t) := by
  have := (hP 2).probability le_rfl (by omega) (x, t) ⟨ht, hx⟩
  obtain ⟨M, hM⟩ := stationaryLimit_bounded hP hm hγ
  exact process_integrable ((hP 1).measurable_states le_rfl le_rfl)
    ((hP 2).support le_rfl (by omega) (x, t) ⟨ht, hx⟩) (stationaryLimit_measurable hP hm hγ) hM

/-- The function `g(x, t) = r(x, t) + γ ∫ f(w) dF_{x,t}(w)` of equation (3.9.5) (Topkis, p. 166). -/
noncomputable def stationaryPost (T : Set τ) (X : τ → Set α) (r : α → τ → ℝ)
    (F : α → τ → Measure τ) (γ : ℝ) (x : α) (t : τ) : ℝ :=
  r x t + γ * ∫ w, stationaryLimit T X r F γ w ∂F x t

/-- **Equation (3.9.4)**, the optimality equation (Topkis, p. 166): the limit `f(t)` is the attained
maximum of `r(x, t) + γ ∫ f(w) dF_{x,t}(w)` over the feasible decisions. -/
theorem equation_3_9_4 {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1) {t : τ} (ht : t ∈ T) :
    IsGreatest ((fun x => stationaryPost T X r F γ x t) '' X t) (stationaryLimit T X r F γ t) := by
  obtain ⟨C, hC⟩ := stationary_rate hP hm hγ
  have hγ0 : 0 ≤ γ := (hP 1).γ_nonneg
  have hne := ((hP 1).nonempty le_rfl le_rfl t ht).image fun x => stationaryPost T X r F γ x t
  have hfin := ((hP 1).finite le_rfl le_rfl t ht).image fun x => stationaryPost T X r F γ x t
  have hA : IsGreatest ((fun x => stationaryPost T X r F γ x t) '' X t)
      (sSup ((fun x => stationaryPost T X r F γ x t) '' X t)) :=
    ⟨hne.csSup_mem hfin, fun _ hy => le_csSup hfin.bddAbove hy⟩
  have hclose : ∀ n, |(stationaryModel T X r F γ).value (n + 1) 1 t -
      sSup ((fun x => stationaryPost T X r F γ x t) '' X t)| ≤ γ * (C * γ ^ n) := by
    intro n
    refine process_max_sub_le (value_isGreatest (hP (n + 2)) (n := n + 1) le_rfl (by omega) ht) hA
      fun x hx => ?_
    have hp : (x, t) ∈ (stationaryModel T X r F γ).graph 1 := ⟨ht, hx⟩
    have := (hP 2).probability le_rfl (by omega) (x, t) hp
    have i1 := value_integrable (hP (n + 2)) (hm (n + 2)) (n := n) le_rfl (by omega) hp
    have h1 : (stationaryModel T X r F γ).postValue (n + 1) 1 x t - stationaryPost T X r F γ x t =
        γ * (∫ w, (stationaryModel T X r F γ).value n 2 w ∂F x t -
          ∫ w, stationaryLimit T X r F γ w ∂F x t) := by
      exact process_sub_form (r x t) γ _ _
    rw [h1, abs_mul, abs_of_nonneg hγ0]
    refine mul_le_mul_of_nonneg_left (process_integral_sub_le
      ((hP 2).support le_rfl (by omega) (x, t) hp) i1 (stationaryLimit_integrable hP hm hγ ht hx)
      fun w hw => ?_) hγ0
    rw [← stationary_value_eq T X r F γ n 1 2]
    exact hC n w hw
  have h0 : Filter.Tendsto (fun n : ℕ => γ * (C * γ ^ n)) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ).const_mul C).const_mul γ
  have h1 : Filter.Tendsto (fun n => (stationaryModel T X r F γ).value (n + 1) 1 t) Filter.atTop
      (nhds (sSup ((fun x => stationaryPost T X r F γ x t) '' X t))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (Real.dist_eq _ _).trans_le (hclose n)) h0
  rwa [tendsto_nhds_unique
    ((Filter.tendsto_add_atTop_iff_nat 1).2 (stationary_tendsto hP hm hγ ht)) h1]

/-! ### The value over infinitely many periods -/

/-- A sequence of decision rules is **admissible for the infinite horizon** if it is admissible for
each finite horizon. -/
def IsAdmissibleForever (P : DecisionModel α τ) (δ : ℕ → τ → α) : Prop := ∀ k, IsAdmissible P k δ

/-- `v` is the **expected present value over infinitely many periods** of the decision rules `δ`
when the state in period 1 is `t`: the limit of the values over the first `n + 1` periods. -/
def HasInfiniteValue (P : DecisionModel α τ) (δ : ℕ → τ → α) (t : τ) (v : ℝ) : Prop :=
  Filter.Tendsto (fun n => P.policyValue δ n 1 t) Filter.atTop (nhds v)

/-- The values of the first `n + 1` periods of admissible decision rules form a Cauchy sequence, so
that the value over infinitely many periods exists. -/
theorem claim_3_9_infinite_value_exists {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hγ : γ < 1) {δ : ℕ → τ → α} (hδ : IsAdmissibleForever (stationaryModel T X r F γ) δ) {t : τ}
    (ht : t ∈ T) : ∃ v, HasInfiniteValue (stationaryModel T X r F γ) δ t v := by
  have hγ0 : 0 ≤ γ := (hP 1).γ_nonneg
  obtain ⟨M, hM⟩ := (hP 1).bounded le_rfl le_rfl
  have key : ∀ n i, 1 ≤ i → ∀ t ∈ T, |(stationaryModel T X r F γ).policyValue δ n i t -
      (stationaryModel T X r F γ).policyValue δ (n + 1) i t| ≤ γ * M * γ ^ n := by
    intro n
    induction n with
    | zero =>
      intro i hi t ht
      have hp : (δ i t, t) ∈ (stationaryModel T X r F γ).graph i :=
        ⟨ht, (hδ i).feasible hi le_rfl t ht⟩
      have := (hP (i + 1)).probability hi (by omega) _ hp
      have h1 : (stationaryModel T X r F γ).policyValue δ 0 i t -
          (stationaryModel T X r F γ).policyValue δ (0 + 1) i t =
          -(γ * ∫ w, (stationaryModel T X r F γ).policyValue δ 0 (i + 1) w ∂F (δ i t) t) :=
        sub_add_cancel_left _ _
      rw [h1, abs_neg, abs_mul, abs_of_nonneg hγ0, pow_zero, mul_one]
      refine mul_le_mul_of_nonneg_left (process_abs_integral_le
        ((hP (i + 1)).support hi (by omega) _ hp) fun w hw => ?_) hγ0
      exact hM (δ (i + 1) w, w) ⟨hw, (hδ (i + 1)).feasible (by omega) le_rfl w hw⟩
    | succ n ih =>
      intro i hi t ht
      have hp : (δ i t, t) ∈ (stationaryModel T X r F γ).graph i :=
        ⟨ht, (hδ i).feasible hi le_rfl t ht⟩
      have := (hP (i + 1)).probability hi (by omega) _ hp
      have i1 := policyValue_integrable (hP (i + (n + 1))) (hδ _) (n := n) hi rfl hp
      have i2 := policyValue_integrable (hP (i + (n + 1 + 1))) (hδ _) (n := n + 1) hi rfl hp
      have h1 : (stationaryModel T X r F γ).policyValue δ (n + 1) i t -
          (stationaryModel T X r F γ).policyValue δ (n + 1 + 1) i t =
          γ * (∫ w, (stationaryModel T X r F γ).policyValue δ n (i + 1) w ∂F (δ i t) t -
            ∫ w, (stationaryModel T X r F γ).policyValue δ (n + 1) (i + 1) w ∂F (δ i t) t) := by
        exact process_sub_form (r (δ i t) t) γ _ _
      rw [h1, abs_mul, abs_of_nonneg hγ0]
      exact (mul_le_mul_of_nonneg_left (process_integral_sub_le
        ((hP (i + 1)).support hi (by omega) _ hp) i1 i2 fun w hw => ih (i + 1) (by omega) w hw)
        hγ0).trans_eq (by ring)
  exact cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric γ (γ * M) hγ fun n => key n 1 le_rfl t ht)

/-- No admissible sequence of decision rules has a value over infinitely many periods above the
limit `f(t)`. -/
theorem infinite_value_le {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1) {δ : ℕ → τ → α}
    (hδ : IsAdmissibleForever (stationaryModel T X r F γ) δ) {t : τ} (ht : t ∈ T) {v : ℝ}
    (hv : HasInfiniteValue (stationaryModel T X r F γ) δ t v) : v ≤ stationaryLimit T X r F γ t :=
  le_of_tendsto_of_tendsto' hv (stationary_tendsto hP hm hγ ht) fun n =>
    policyValue_le_value (hP (1 + n)) (hm _) (hδ _) n le_rfl rfl t ht

/-- The value `V` of an admissible stationary decision rule satisfies `V = r + γ ∫ V dF` along the
rule, and a bounded measurable solution of this equation is the value. -/
theorem stationary_rule_value {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hγ : γ < 1) {d : τ → α} (hδ : IsAdmissibleForever (stationaryModel T X r F γ) fun _ => d)
    {V : τ → ℝ} (hVm : Measurable fun t : T => V t) {M : ℝ} (hVb : ∀ t ∈ T, |V t| ≤ M)
    (hV : ∀ t ∈ T, V t = r (d t) t + γ * ∫ w, V w ∂F (d t) t) {t : τ} (ht : t ∈ T) :
    HasInfiniteValue (stationaryModel T X r F γ) (fun _ => d) t (V t) := by
  have hγ0 : 0 ≤ γ := (hP 1).γ_nonneg
  have key : ∀ n i, 1 ≤ i → ∀ t ∈ T,
      |(stationaryModel T X r F γ).policyValue (fun _ => d) n i t - V t| ≤ γ * M * γ ^ n := by
    intro n
    induction n with
    | zero =>
      intro i hi t ht
      have hp : (d t, t) ∈ (stationaryModel T X r F γ).graph 1 :=
        ⟨ht, (hδ 1).feasible le_rfl le_rfl t ht⟩
      have := (hP 2).probability le_rfl (by omega) _ hp
      have h1 : (stationaryModel T X r F γ).policyValue (fun _ => d) 0 i t - V t =
          -(γ * ∫ w, V w ∂F (d t) t) := by
        rw [hV t ht]
        exact sub_add_cancel_left _ _
      rw [h1, abs_neg, abs_mul, abs_of_nonneg hγ0, pow_zero, mul_one]
      exact mul_le_mul_of_nonneg_left (process_abs_integral_le
        ((hP 2).support le_rfl (by omega) _ hp) hVb) hγ0
    | succ n ih =>
      intro i hi t ht
      have hp : (d t, t) ∈ (stationaryModel T X r F γ).graph i :=
        ⟨ht, (hδ i).feasible hi le_rfl t ht⟩
      have := (hP (i + 1)).probability hi (by omega) _ hp
      have hs := (hP (i + 1)).support hi (by omega) _ hp
      have i1 := policyValue_integrable (hP (i + (n + 1))) (hδ _) (n := n) hi rfl hp
      have i2 : Integrable V (F (d t) t) :=
        process_integrable ((hP 1).measurable_states le_rfl le_rfl) hs hVm hVb
      have h1 : (stationaryModel T X r F γ).policyValue (fun _ => d) (n + 1) i t - V t =
          γ * (∫ w, (stationaryModel T X r F γ).policyValue (fun _ => d) n (i + 1) w ∂F (d t) t -
            ∫ w, V w ∂F (d t) t) := by
        rw [hV t ht]
        exact process_sub_form (r (d t) t) γ _ _
      rw [h1, abs_mul, abs_of_nonneg hγ0]
      exact (mul_le_mul_of_nonneg_left (process_integral_sub_le hs i1 i2
        fun w hw => ih (i + 1) (by omega) w hw) hγ0).trans_eq (by ring)
  rw [HasInfiniteValue, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun n => (Real.dist_eq _ _).trans_le (key n 1 le_rfl t ht)) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ).const_mul (γ * M)

/-- **Optimal stationary decision rules** (Topkis, p. 166): the set of optimal decisions in each
period, given the state `t`, is the set of maximizers of `g(x, t)`. Precisely, an admissible
stationary decision rule attains the maximal value `f(t)` in each state if and only if it chooses a
maximizer of `g(·, t)` in each state. -/
theorem claim_3_9_stationary_optimal {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1) {d : τ → α}
    (hδ : IsAdmissibleForever (stationaryModel T X r F γ) fun _ => d) :
    (∀ t ∈ T, HasInfiniteValue (stationaryModel T X r F γ) (fun _ => d) t
      (stationaryLimit T X r F γ t)) ↔
      ∀ t ∈ T, d t ∈ optimalSolutions (stationaryPost T X r F γ) X t := by
  constructor
  · intro h t ht
    have hdt : d t ∈ X t := (hδ 1).feasible le_rfl le_rfl t ht
    have hp : (d t, t) ∈ (stationaryModel T X r F γ).graph 1 := ⟨ht, hdt⟩
    have hprob : IsProbabilityMeasure (F (d t) t) := (hP 2).probability le_rfl (by omega) _ hp
    have hs := (hP 2).support le_rfl (by omega) _ hp
    obtain ⟨M, hM⟩ := (hP 1).bounded le_rfl le_rfl
    have hγ0 : 0 ≤ γ := (hP 1).γ_nonneg
    -- the values of the stationary rule do not depend on the period
    have hshift : ∀ n i j, (stationaryModel T X r F γ).policyValue (fun _ => d) n i =
        (stationaryModel T X r F γ).policyValue (fun _ => d) n j := by
      intro n
      induction n with
      | zero => exact fun _ _ => rfl
      | succ n ih =>
        intro i j
        ext s
        simp only [DecisionModel.policyValue]
        rw [ih (i + 1) (j + 1)]
        rfl
    -- uniform bound on the values of the rule
    have hbound : ∀ n i, 1 ≤ i → ∀ s ∈ T,
        |(stationaryModel T X r F γ).policyValue (fun _ => d) n i s| ≤ |M| / (1 - γ) := by
      have h1 : 0 < 1 - γ := by linarith
      have h2 : |M| ≤ |M| / (1 - γ) := by
        rw [le_div_iff₀ h1]
        nlinarith [abs_nonneg M]
      intro n
      induction n with
      | zero =>
        intro i hi s hs
        have hq : (d s, s) ∈ (stationaryModel T X r F γ).graph 1 :=
          ⟨hs, (hδ 1).feasible le_rfl le_rfl s hs⟩
        exact ((hM _ hq).trans (le_abs_self M)).trans h2
      | succ n ih =>
        intro i hi s hs
        have hq : (d s, s) ∈ (stationaryModel T X r F γ).graph 1 :=
          ⟨hs, (hδ 1).feasible le_rfl le_rfl s hs⟩
        have := (hP 2).probability le_rfl (by omega) _ hq
        have h3 : |M| + γ * (|M| / (1 - γ)) = |M| / (1 - γ) := by
          field_simp
          ring
        rw [← h3]
        refine (abs_add_le _ _).trans (add_le_add ((hM _ hq).trans (le_abs_self M)) ?_)
        rw [abs_mul, abs_of_nonneg (show 0 ≤ (stationaryModel T X r F γ).γ from hγ0)]
        exact mul_le_mul_of_nonneg_left (process_abs_integral_le
          ((hP 2).support le_rfl (by omega) _ hq) (ih (i + 1) (by omega))) hγ0
    have hlim : Filter.Tendsto
        (fun n => ∫ w, (stationaryModel T X r F γ).policyValue (fun _ => d) n 2 w ∂F (d t) t)
        Filter.atTop (nhds (∫ w, stationaryLimit T X r F γ w ∂F (d t) t)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => |M| / (1 - γ))
        (fun n => (policyValue_integrable (hP (1 + (n + 1))) (hδ _) (n := n) le_rfl rfl
          hp).aestronglyMeasurable) (integrable_const _) (fun n => ?_) ?_
      · filter_upwards [mem_ae_iff.2 hs] with w hw using hbound n 2 (by omega) w hw
      · filter_upwards [mem_ae_iff.2 hs] with w hw
        have := h w hw
        rw [HasInfiniteValue] at this
        simpa only [hshift _ 1 2] using this
    have h3 : Filter.Tendsto
        (fun n => (stationaryModel T X r F γ).policyValue (fun _ => d) (n + 1) 1 t) Filter.atTop
        (nhds (stationaryPost T X r F γ (d t) t)) :=
      (hlim.const_mul γ).const_add (r (d t) t)
    have h4 := tendsto_nhds_unique ((Filter.tendsto_add_atTop_iff_nat 1).2 (h t ht)) h3
    refine ⟨hdt, fun y hy => ?_⟩
    exact ((equation_3_9_4 hP hm hγ ht).2 ⟨y, hy, rfl⟩).trans h4.le
  · intro h t ht
    obtain ⟨M, hM⟩ := stationaryLimit_bounded hP hm hγ
    refine stationary_rule_value hP hγ hδ (stationaryLimit_measurable hP hm hγ) hM
      (fun s hs => ?_) ht
    obtain ⟨⟨x, hx, he⟩, hmax⟩ := equation_3_9_4 hP hm hγ hs
    exact le_antisymm (he.ge.trans ((h s hs).2 x hx)) (hmax ⟨d s, (h s hs).1, rfl⟩)

/-- The set of states in which a given decision is a maximizer of `g(·, t)` is a Borel set. -/
theorem stationary_optimal_measurable {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hd : ∀ k, MeasurableData (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1) (y : α) :
    MeasurableSet {t | t ∈ T ∧ y ∈ optimalSolutions (stationaryPost T X r F γ) X t} := by
  obtain ⟨D, hD⟩ : ∃ D : Set τ, D = (stationaryModel T X r F γ).statesAt 1 y := ⟨_, rfl⟩
  have hDT : ∀ t ∈ D, t ∈ T ∧ y ∈ X t := fun t ht => by rwa [hD] at ht
  have hTD : ∀ t ∈ T, y ∈ X t → t ∈ D := fun t h1 h2 => by
    rw [hD]
    exact ⟨h1, h2⟩
  have hDm : MeasurableSet D := by
    rw [hD]
    exact (hd 1).statesAt (i := 1) le_rfl le_rfl y
  have hr : Measurable fun t : D => r y t := by
    subst hD
    exact (hd 1).ret (i := 1) le_rfl le_rfl y
  have hi : Measurable fun t : D => ∫ w, stationaryLimit T X r F γ w ∂F y t := by
    subst hD
    exact process_measurable_integral (hP 2) (hd 2) (i := 1) le_rfl (by omega) y
      (stationaryLimit_measurable hP hm hγ)
  have h1 : Measurable fun t : D => stationaryPost T X r F γ y t := hr.add (hi.const_mul γ)
  have hι : Measurable fun t : D => (⟨t, (hDT t t.2).1⟩ : T) := measurable_subtype_coe.subtype_mk
  obtain ⟨L, hL⟩ : ∃ L, L = stationaryLimit T X r F γ := ⟨_, rfl⟩
  have h0 : Measurable fun t : T => L t := by
    rw [hL]
    exact stationaryLimit_measurable hP hm hγ
  have h2 : Measurable fun t : D => L t := h0.comp hι
  rw [hL] at h2
  have h3 := (MeasurableEmbedding.subtype_coe hDm).measurableSet_image.2
    (measurableSet_eq_fun h1 h2)
  have he : {t | t ∈ T ∧ y ∈ optimalSolutions (stationaryPost T X r F γ) X t} = Subtype.val ''
      {t : D | stationaryPost T X r F γ y t = stationaryLimit T X r F γ t} := by
    ext t
    constructor
    · rintro ⟨ht, hy, hmax⟩
      obtain ⟨⟨z, hz, h4⟩, hmax'⟩ := equation_3_9_4 hP hm hγ ht
      exact ⟨⟨t, hTD t ht hy⟩, le_antisymm (hmax' ⟨y, hy, rfl⟩) (h4.ge.trans (hmax z hz)), rfl⟩
    · rintro ⟨⟨t, htD⟩, h4, rfl⟩
      obtain ⟨ht, hy⟩ := hDT t htD
      exact ⟨ht, hy, fun z hz => ((equation_3_9_4 hP hm hγ ht).2 ⟨z, hz, rfl⟩).trans h4.ge⟩
  rw [he]
  exact h3

/-- With measurable data and decisions in a countable set there is an admissible stationary decision
rule that chooses a maximizer of `g(·, t)` in each state. -/
theorem exists_stationary_rule {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hd : ∀ k, MeasurableData (stationaryModel T X r F γ) k) (hγ : γ < 1) {C : Set α}
    (hC : C.Countable) (hCX : ∀ t ∈ T, X t ⊆ C) (hα : Nonempty α) :
    ∃ d : τ → α, IsAdmissibleForever (stationaryModel T X r F γ) (fun _ => d) ∧
      ∀ t ∈ T, d t ∈ optimalSolutions (stationaryPost T X r F γ) X t := by
  have hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k := fun k =>
    claim_3_9_measurable_values (hP k) (hd k) hC fun _ _ _ => hCX
  obtain ⟨e, he⟩ := Set.countable_iff_exists_injOn.1 hC
  have hopt : ∀ t ∈ T, (optimalSolutions (stationaryPost T X r F γ) X t).Nonempty := by
    intro t ht
    obtain ⟨⟨x, hx, h1⟩, hmax⟩ := equation_3_9_4 hP hm hγ ht
    exact ⟨x, hx, fun y hy => (hmax ⟨y, hy, rfl⟩).trans h1.ge⟩
  -- the maximizer with the smallest index
  have h : ∀ t, ∃ x : α, t ∈ T → x ∈ optimalSolutions (stationaryPost T X r F γ) X t ∧
      ∀ y ∈ optimalSolutions (stationaryPost T X r F γ) X t, e x ≤ e y := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨x, hx, hmin⟩ := Set.exists_min_image _ e
        (((hP 1).finite le_rfl le_rfl t ht).subset fun x hx => hx.1) (hopt t ht)
      exact ⟨x, fun _ => ⟨hx, hmin⟩⟩
    · exact ⟨hα.some, fun h => absurd h ht⟩
  choose d hd' using h
  refine ⟨d, fun k => ?_, fun t ht => (hd' t ht).1⟩
  refine isAdmissible_of_measurable (hP k) (hd k) hC (fun _ _ _ => hCX)
    (fun i _ _ t ht => (hd' t ht).1.1) fun i _ _ x => ?_
  have hO := stationary_optimal_measurable hP hd hm hγ
  by_cases hxC : x ∈ C
  swap
  · convert MeasurableSet.empty (α := τ) using 1
    refine Set.eq_empty_of_forall_notMem fun t ht => hxC ?_
    exact ht.2 ▸ hCX t ht.1 (hd' t ht.1).1.1
  have hset : {t | t ∈ T ∧ d t = x} =
      {t | t ∈ T ∧ x ∈ optimalSolutions (stationaryPost T X r F γ) X t} \
        ⋃ y ∈ C ∩ {y | e y < e x},
          {t | t ∈ T ∧ y ∈ optimalSolutions (stationaryPost T X r F γ) X t} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, Set.mem_inter_iff, not_exists]
    constructor
    · rintro ⟨ht, rfl⟩
      exact ⟨⟨ht, (hd' t ht).1⟩, fun y hy h => absurd ((hd' t ht).2 y h.2) (not_le.2 hy.2)⟩
    · rintro ⟨⟨ht, hx⟩, hno⟩
      have h1 := (hd' t ht).2 x hx
      have h2 : d t ∈ C := hCX t ht (hd' t ht).1.1
      rcases h1.eq_or_lt with h3 | h3
      · exact ⟨ht, he h2 hxC h3⟩
      · exact absurd ⟨ht, (hd' t ht).1⟩ (hno (d t) ⟨h2, h3⟩)
  have hres := (hO x).diff (MeasurableSet.biUnion
    (hC.mono (Set.inter_subset_left (t := {y | e y < e x}))) fun y _ => hO y)
  rw [← hset] at hres
  exact hres

/-- **Blackwell's theorem** as the book uses it (Topkis, p. 166): the limit `f(t)` is the maximum,
over all admissible sequences of decision rules, of the expected present value in period 1 of all
returns when the process begins in state `t`. The maximum is attained by one stationary decision
rule for all states. The decisions are assumed to be in a countable set (the book has one finite set
`X`) and the data to be measurable. -/
theorem claim_3_9_blackwell {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hd : ∀ k, MeasurableData (stationaryModel T X r F γ) k) (hγ : γ < 1) {C : Set α}
    (hC : C.Countable) (hCX : ∀ t ∈ T, X t ⊆ C) {t : τ} (ht : t ∈ T) :
    IsGreatest {v | ∃ δ : ℕ → τ → α, IsAdmissibleForever (stationaryModel T X r F γ) δ ∧
      HasInfiniteValue (stationaryModel T X r F γ) δ t v} (stationaryLimit T X r F γ t) := by
  have hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k := fun k =>
    claim_3_9_measurable_values (hP k) (hd k) hC fun _ _ _ => hCX
  constructor
  · obtain ⟨d, hd1, hd2⟩ := exists_stationary_rule hP hd hγ hC hCX
      ⟨((hP 1).nonempty le_rfl le_rfl t ht).some⟩
    exact ⟨fun _ => d, hd1, (claim_3_9_stationary_optimal hP hm hγ hd1).2 hd2 t ht⟩
  · rintro v ⟨δ, hδ, hv⟩
    exact infinite_value_le hP hm hγ hδ ht hv

/-! ### Monotone optimal decisions -/

/-- **The infinite-horizon value is increasing** (Topkis, p. 166), under the hypotheses of Lemma
3.9.4. -/
theorem claim_3_9_limit_increasing [TopologicalSpace τ] [PolishSpace τ] [BorelSpace τ]
    [Preorder τ] [OrderClosedTopology τ] {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1)
    (hI : ∀ k, IncreasingModel (stationaryModel T X r F γ) k) :
    MonotoneOn (stationaryLimit T X r F γ) T := fun _ hs _ ht hst =>
  le_of_tendsto_of_tendsto' (stationary_tendsto hP hm hγ hs) (stationary_tendsto hP hm hγ ht)
    fun n => (value_monotone (hP (1 + n)) (hm _) (hI _) n le_rfl rfl).2 hs ht hst

/-- **The infinite-horizon value is supermodular** (Topkis, p. 166), under the hypotheses of Theorem
3.9.2. The book writes "on `S`" for the set `T` of states. -/
theorem claim_3_9_limit_supermodular [Lattice α] [TopologicalSpace τ] [PolishSpace τ]
    [BorelSpace τ] [Lattice τ] [OrderClosedTopology τ] {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1)
    (hS : ∀ k, SupermodularModel (stationaryModel T X r F γ) k) :
    SupermodularOn (stationaryLimit T X r F γ) T := by
  have hT : IsSublattice T := by
    have h1 := (hS 1).sublattice (i := 1) le_rfl le_rfl
    have himg : Prod.snd '' (stationaryModel T X r F γ).graph 1 = T :=
      image_snd_graph (hP 1) le_rfl le_rfl
    rw [← himg]
    exact ⟨by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      exact ⟨p ⊔ q, h1.supClosed hp hq, rfl⟩, by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      exact ⟨p ⊓ q, h1.infClosed hp hq, rfl⟩⟩
  refine lemma_2_6_1_c hT (F := fun n => (stationaryModel T X r F γ).value n 1) (fun n => ?_)
    fun t ht => stationary_tendsto hP hm hγ ht
  have := theorem_3_9_2_b (hP (1 + n)) (hm _) (hS _) (i := 1) le_rfl (by omega)
  have he : (stationaryModel T X r F γ).f (1 + n) 1 = (stationaryModel T X r F γ).value n 1 := by
    ext t
    rw [DecisionModel.f, Nat.add_sub_cancel_left]
  rw [he] at this
  exact this

/-- **Monotone optimal decisions over an infinite horizon** (Topkis, p. 166): under the hypotheses
of Theorem 3.9.2 the function `g(x, t)` of (3.9.5) is supermodular on `S`, the set of its maximizers
over the feasible decisions is increasing in the state, and there are a greatest and a least
maximizer in each state, both increasing in the state. -/
theorem claim_3_9_infinite_decisions [Lattice α] [TopologicalSpace τ] [PolishSpace τ]
    [BorelSpace τ] [Lattice τ] [OrderClosedTopology τ] {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1)
    (hS : ∀ k, SupermodularModel (stationaryModel T X r F γ) k) :
    SupermodularOn (fun p : α × τ => stationaryPost T X r F γ p.1 p.2)
        {p | p.2 ∈ T ∧ p.1 ∈ X p.2} ∧
      IncreasingCorrOn (optimalSolutions (stationaryPost T X r F γ) X) T ∧
      IncreasingExtremes (optimalSolutions (stationaryPost T X r F γ) X) T := by
  have h := process_supermodular_step (hP 2) (hS 2) (i := 1) le_rfl (by omega)
    (claim_3_9_limit_increasing hP hm hγ fun k => (hS k).increasing)
    (stationaryLimit_measurable hP hm hγ)
    fun p hp => stationaryLimit_integrable hP hm hγ hp.1 hp.2
  exact ⟨h, process_optimal_increasing (hP 1) (i := 1) le_rfl le_rfl
    ((hS 1).sublattice le_rfl le_rfl) h⟩

end Topkis.DynamicStochastic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Advertising and pricing (Topkis, Examples 3.9.3 and 3.9.4, pp. 167-168)

Stationary processes on the real line with a fixed finite set `X` of decisions.

* `IsSalesFamily T D X F`: the assumptions of the two examples on the distributions `F_{x,t}`. They
  are probability measures concentrated on `D`, stochastically increasing in the state `t ∈ T` and
  stochastically supermodular in `(x, t)` on `X × T`.
* `IsReturnFunction T X r`: bounded returns, increasing in `t` and supermodular in `(x, t)`.
* `sales_model`: the two together give all hypotheses of Theorem 3.9.2 and of its infinite-horizon
  form, for each number of periods.
* `example_3_9_3`: advertising expenditure decreases with the last period's sales.
* `example_3_9_4`: the price increases with the last period's sales. The state is the level of
  sales `min u w`, not the demand `w`, so the distribution of the next state is the image of the
  distribution of demand; the book does not make this distinction.
* `example_3_9_3_instance`, `example_3_9_4_instance`: concrete data for both.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- Assumptions on the distributions `F x t` for decisions `x ∈ X` and states `t ∈ T`: probability
measures concentrated on `D`, stochastically increasing in `t` and stochastically supermodular in
`(x, t)`, with a finite nonempty set of decisions and a Borel set of states. -/
structure IsSalesFamily (T D X : Set ℝ) (F : ℝ → ℝ → Measure ℝ) : Prop where
  states_measurable : MeasurableSet T
  finite : X.Finite
  nonempty : X.Nonempty
  probability : ∀ x ∈ X, ∀ t ∈ T, IsProbabilityMeasure (F x t)
  support : ∀ x ∈ X, ∀ t ∈ T, F x t Dᶜ = 0
  measurable : ∀ x ∈ X, Measurable fun t : T => F x t
  increasing : ∀ x ∈ X, StochIncreasingOn (F x) T
  supermodular : StochSupermodularOn (fun p : ℝ × ℝ => F p.1 p.2) (X ×ˢ T)

/-- Assumptions on the returns `r x t` for decisions `x ∈ X` and states `t ∈ T`. -/
structure IsReturnFunction (T X : Set ℝ) (r : ℝ → ℝ → ℝ) : Prop where
  bounded : ∃ M, ∀ x ∈ X, ∀ t ∈ T, |r x t| ≤ M
  measurable : ∀ x ∈ X, Measurable fun t : T => r x t
  monotone : ∀ x ∈ X, MonotoneOn (r x) T
  supermodular : SupermodularOn (fun p : ℝ × ℝ => r p.1 p.2) (X ×ˢ T)

/-- Products of subsets of the real line are sublattices of the plane. -/
theorem sales_isSublattice (X T : Set ℝ) : IsSublattice (X ×ˢ T) := by
  have h : ∀ Z : Set ℝ, ∀ a ∈ Z, ∀ b ∈ Z, a ⊔ b ∈ Z ∧ a ⊓ b ∈ Z := fun Z a ha b hb => by
    rcases le_total a b with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h]
      exact ⟨hb, ha⟩
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
      exact ⟨ha, hb⟩
  exact ⟨fun p hp q hq => ⟨(h X _ hp.1 _ hq.1).1, (h T _ hp.2 _ hq.2).1⟩,
    fun p hp q hq => ⟨(h X _ hp.1 _ hq.1).2, (h T _ hp.2 _ hq.2).2⟩⟩

/-- The graph of the stationary process with a fixed set of decisions. -/
theorem sales_graph (T X : Set ℝ) (r : ℝ → ℝ → ℝ) (F : ℝ → ℝ → Measure ℝ) (γ : ℝ) (i : ℕ) :
    (stationaryModel T (fun _ => X) r F γ).graph i = X ×ˢ T :=
  Set.ext fun _ => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- **The hypotheses of Theorem 3.9.2** for a stationary process on the real line with a fixed
finite set of decisions, for each number `k` of periods. -/
theorem sales_model {T X : Set ℝ} {r : ℝ → ℝ → ℝ} {F : ℝ → ℝ → Measure ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hF : IsSalesFamily T T X F) (hr : IsReturnFunction T X r) :
    (∀ k, IsRegular (stationaryModel T (fun _ => X) r F γ) k) ∧
      (∀ k, MeasurableData (stationaryModel T (fun _ => X) r F γ) k) ∧
      (∀ k, MeasurableValues (stationaryModel T (fun _ => X) r F γ) k) ∧
      ∀ k, SupermodularModel (stationaryModel T (fun _ => X) r F γ) k := by
  have hreg : ∀ k, IsRegular (stationaryModel T (fun _ => X) r F γ) k := fun k =>
    { γ_nonneg := hγ
      measurable_states := fun _ _ _ => hF.states_measurable
      finite := fun _ _ _ _ _ => hF.finite
      nonempty := fun _ _ _ _ _ => hF.nonempty
      bounded := fun _ _ _ => hr.bounded.imp fun M hM p hp => hM p.1 hp.2 p.2 hp.1
      probability := fun _ _ _ p hp => hF.probability p.1 hp.2 p.2 hp.1
      support := fun _ _ _ p hp => hF.support p.1 hp.2 p.2 hp.1 }
  have hat : ∀ x ∈ X, ∀ i, (stationaryModel T (fun _ => X) r F γ).statesAt i x = T :=
    fun x hx i => Set.ext fun t => ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  have hat' : ∀ x ∉ X, ∀ i, (stationaryModel T (fun _ => X) r F γ).statesAt i x = ∅ :=
    fun x hx i => Set.eq_empty_of_forall_notMem fun t h => hx h.2
  have hdata : ∀ k, MeasurableData (stationaryModel T (fun _ => X) r F γ) k := by
    intro k
    refine ⟨fun i _ _ x => ?_, fun i _ _ x => ?_, fun i _ _ x => ?_⟩
    all_goals by_cases hx : x ∈ X
    · rw [hat x hx]
      exact hF.states_measurable
    · rw [hat' x hx]
      exact MeasurableSet.empty
    · rw [hat x hx]
      exact hr.measurable x hx
    · rw [hat' x hx]
      exact measurable_of_empty _
    · rw [hat x hx]
      exact hF.measurable x hx
    · rw [hat' x hx]
      exact measurable_of_empty _
  refine ⟨hreg, hdata, fun k => claim_3_9_measurable_values (hreg k) (hdata k) hF.finite.countable
    fun _ _ _ _ _ => subset_rfl, fun k => ⟨⟨fun _ _ _ _ _ _ _ _ => subset_rfl, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · intro i _ _ x s hs t ht hst
    exact hr.monotone x hs.2 hs.1 ht.1 hst
  · intro i _ _ x S hS hSm s hs t ht hst
    exact hF.increasing x hs.2 hS hSm hs.1 ht.1 hst
  · intro i _ _
    rw [sales_graph]
    exact sales_isSublattice X T
  · intro i _ _
    rw [sales_graph]
    exact hr.supermodular
  · intro i _ _
    rw [sales_graph]
    exact hF.supermodular

/-- The expectation of a measurable function is measurable in the state. -/
theorem sales_measurable_integral {T D X : Set ℝ} {F : ℝ → ℝ → Measure ℝ}
    (hF : IsSalesFamily T D X F) {v : ℝ → ℝ} (hv : Measurable v) {x : ℝ} (hx : x ∈ X) :
    Measurable fun t : T => ∫ w, v w ∂F x t := by
  let κ : ProbabilityTheory.Kernel T ℝ := ⟨fun t => F x t, hF.measurable x hx⟩
  have hκ : ProbabilityTheory.IsMarkovKernel κ := ⟨fun t => hF.probability x hx t t.2⟩
  have h : StronglyMeasurable fun t => ∫ w, v w ∂κ t := hv.stronglyMeasurable.integral_kernel
  exact h.measurable

/-! ### Example 3.9.3 -/

/-- The return of Example 3.9.3 (Topkis, p. 167): the decision `x` is the negative of the
advertising budget and `v w` is the return from sales `w`, exclusive of advertising. -/
noncomputable def advertisingReturn (v : ℝ → ℝ) (F : ℝ → ℝ → Measure ℝ) (x t : ℝ) : ℝ :=
  x + ∫ w, v w ∂F x t

/-- **Example 3.9.3** (Topkis, p. 167): the expected net return is increasing in the last period's
sales `t` and supermodular in `(x, t)`. -/
theorem example_3_9_3_return {T X : Set ℝ} {F : ℝ → ℝ → Measure ℝ} (hF : IsSalesFamily T T X F)
    {v : ℝ → ℝ} (hv : Monotone v) (hint : ∀ x ∈ X, ∀ t ∈ T, Integrable v (F x t))
    (hb : ∃ M, ∀ x ∈ X, ∀ t ∈ T, |∫ w, v w ∂F x t| ≤ M) :
    IsReturnFunction T X (advertisingReturn v F) := by
  refine ⟨?_, fun x hx => (sales_measurable_integral hF hv.measurable hx).const_add x,
    fun x hx => ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hb
    obtain ⟨N, hN⟩ := (hF.finite.image fun x => |x|).bddAbove
    exact ⟨N + M, fun x hx t ht =>
      (abs_add_le _ _).trans (add_le_add (hN ⟨x, hx, rfl⟩) (hM x hx t ht))⟩
  · intro s hs t ht hst
    exact add_le_add le_rfl ((corollary_3_9_1_a (hF.probability x hx)).1 (hF.increasing x hx) v hv
      hv.measurable (hint x hx) hs ht hst)
  · refine lemma_2_6_1_b (f := fun p : ℝ × ℝ => p.1) (fun p _ q _ => ?_)
      ((corollary_3_9_1_b (sales_isSublattice X T)
        fun p hp => hF.probability p.1 hp.1 p.2 hp.2).1 hF.supermodular v hv hv.measurable
        fun p hp => hint p.1 hp.1 p.2 hp.2)
    exact (max_add_min p.1 q.1).ge

/-- **Example 3.9.3** (Topkis, p. 167): in the advertising problem with `k` periods the sets of
optimal decisions `x` are increasing in the last period's sales, with increasing greatest and least
elements. The advertising budget is `-x`, so optimal advertising expenditure decreases with the last
period's sales. The same holds for the infinite horizon if `γ < 1`. -/
theorem example_3_9_3 {T X : Set ℝ} {F : ℝ → ℝ → Measure ℝ} (hF : IsSalesFamily T T X F)
    {v : ℝ → ℝ} (hv : Monotone v) (hint : ∀ x ∈ X, ∀ t ∈ T, Integrable v (F x t))
    (hb : ∃ M, ∀ x ∈ X, ∀ t ∈ T, |∫ w, v w ∂F x t| ≤ M) {γ : ℝ} (hγ : 0 ≤ γ) :
    (∀ k i, 1 ≤ i → i ≤ k →
      IncreasingCorrOn (optimalDecisions
        (stationaryModel T (fun _ => X) (advertisingReturn v F) F γ) k i) T ∧
      IncreasingExtremes (optimalDecisions
        (stationaryModel T (fun _ => X) (advertisingReturn v F) F γ) k i) T) ∧
    (γ < 1 → IncreasingCorrOn (optimalSolutions
        (stationaryPost T (fun _ => X) (advertisingReturn v F) F γ) fun _ => X) T ∧
      IncreasingExtremes (optimalSolutions
        (stationaryPost T (fun _ => X) (advertisingReturn v F) F γ) fun _ => X) T) := by
  obtain ⟨h1, -, h2, h3⟩ := sales_model hγ hF (example_3_9_3_return hF hv hint hb)
  exact ⟨fun k i hi hk => ⟨theorem_3_9_2_c (h1 k) (h2 k) (h3 k) hi hk,
    theorem_3_9_2_d (h1 k) (h2 k) (h3 k) hi hk⟩,
    fun hγ1 => (claim_3_9_infinite_decisions h1 h2 hγ1 h3).2⟩

/-! ### Example 3.9.4 -/

/-- The return of Example 3.9.4 (Topkis, p. 168): the price is `x`, the unit cost `c`, the capacity
`u`, and the distribution of demand `F x t`. -/
noncomputable def pricingReturn (c u : ℝ) (F : ℝ → ℝ → Measure ℝ) (x t : ℝ) : ℝ :=
  (x - c) * ∫ w, min u w ∂F x t

/-- The distribution of sales `min u w` when demand `w` has the distribution `F x t`. -/
noncomputable def salesLaw (u : ℝ) (F : ℝ → ℝ → Measure ℝ) (x t : ℝ) : Measure ℝ :=
  (F x t).map fun w => min u w

/-- Sales form a family of distributions on `[0, u]` with the assumptions of the example, when
demand does and is nonnegative. -/
theorem salesLaw_family {u : ℝ} (hu : 0 ≤ u) {X : Set ℝ} {F : ℝ → ℝ → Measure ℝ}
    (hF : IsSalesFamily (Set.Icc 0 u) (Set.Ici 0) X F) :
    IsSalesFamily (Set.Icc 0 u) (Set.Icc 0 u) X (salesLaw u F) := by
  have hmono : Monotone fun w : ℝ => min u w := fun _ _ h => min_le_min le_rfl h
  have hm : Measurable fun w : ℝ => min u w := measurable_const.min measurable_id
  refine ⟨hF.states_measurable, hF.finite, hF.nonempty, fun x hx t ht => ?_, fun x hx t ht => ?_,
    fun x hx => (Measure.measurable_map _ hm).comp (hF.measurable x hx),
    fun x hx => (hF.increasing x hx).map hmono hm, hF.supermodular.map hmono hm⟩
  · have := hF.probability x hx t ht
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  · rw [salesLaw, Measure.map_apply hm measurableSet_Icc.compl]
    have hsub : (fun w : ℝ => min u w) ⁻¹' (Set.Icc 0 u)ᶜ ⊆ (Set.Ici 0)ᶜ := fun w hw hw0 =>
      hw ⟨le_min hu hw0, min_le_left _ _⟩
    exact measure_mono_null hsub (hF.support x hx t ht)

/-- **Example 3.9.4** (Topkis, p. 168): if no price is below the unit cost, the expected net return
is increasing in the last period's sales `t` and supermodular in `(x, t)`. -/
theorem example_3_9_4_return {c u : ℝ} (hu : 0 ≤ u) {X : Set ℝ} (hc : ∀ x ∈ X, c ≤ x)
    {F : ℝ → ℝ → Measure ℝ} (hF : IsSalesFamily (Set.Icc 0 u) (Set.Ici 0) X F) :
    IsReturnFunction (Set.Icc 0 u) X (pricingReturn c u F) := by
  have hmono : Monotone fun w : ℝ => min u w := fun _ _ h => min_le_min le_rfl h
  have hm : Measurable fun w : ℝ => min u w := measurable_const.min measurable_id
  have hbd : ∀ w ∈ Set.Ici (0 : ℝ), |min u w| ≤ u := fun w hw => by
    rw [abs_of_nonneg (le_min hu hw)]
    exact min_le_left _ _
  have hint : ∀ x ∈ X, ∀ t ∈ Set.Icc 0 u, Integrable (fun w => min u w) (F x t) :=
    fun x hx t ht => by
      have := hF.probability x hx t ht
      exact process_integrable measurableSet_Ici (hF.support x hx t ht)
        (hm.comp measurable_subtype_coe) hbd
  have hI : ∀ x ∈ X, MonotoneOn (fun t => ∫ w, min u w ∂F x t) (Set.Icc 0 u) := fun x hx =>
    (corollary_3_9_1_a (hF.probability x hx)).1 (hF.increasing x hx) _ hmono hm (hint x hx)
  have hS := (corollary_3_9_1_b (sales_isSublattice X (Set.Icc 0 u))
    fun p hp => hF.probability p.1 hp.1 p.2 hp.2).1 hF.supermodular _ hmono hm
    fun p hp => hint p.1 hp.1 p.2 hp.2
  refine ⟨?_, fun x hx => (sales_measurable_integral hF hm hx).const_mul _, fun x hx => ?_, ?_⟩
  · obtain ⟨N, hN⟩ := (hF.finite.image fun x => |x - c|).bddAbove
    refine ⟨N * u, fun x hx t ht => ?_⟩
    have := hF.probability x hx t ht
    rw [pricingReturn, abs_mul]
    exact mul_le_mul (hN ⟨x, hx, rfl⟩) (process_abs_integral_le (hF.support x hx t ht) hbd)
      (abs_nonneg _) ((abs_nonneg _).trans (hN ⟨x, hx, rfl⟩))
  · intro s hs t ht hst
    exact mul_le_mul_of_nonneg_left (hI x hx hs ht hst) (sub_nonneg.2 (hc x hx))
  · -- the two chains of inequalities on p. 168, for the prices `x ≤ y` and the sales `s ≤ t`
    have key : ∀ x ∈ X, ∀ y ∈ X, ∀ s ∈ Set.Icc 0 u, ∀ t ∈ Set.Icc 0 u, x ≤ y → s ≤ t →
        pricingReturn c u F x t + pricingReturn c u F y s ≤
          pricingReturn c u F y t + pricingReturn c u F x s := by
      intro x hx y hy s hs t ht hxy hst
      have h1 := hS (show (x, t) ∈ X ×ˢ Set.Icc 0 u from ⟨hx, ht⟩)
        (show (y, s) ∈ X ×ˢ Set.Icc 0 u from ⟨hy, hs⟩)
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hxy, inf_eq_left.2 hxy,
        sup_eq_left.2 hst, inf_eq_right.2 hst] at h1
      have h2 : ∫ w, min u w ∂F x s ≤ ∫ w, min u w ∂F x t := hI x hx hs ht hst
      have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 (hc y hy))
      have h4 := mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 h2)
      simp only [pricingReturn]
      linarith
    refine supermodularOn_of_unordered ?_
    rintro ⟨x, s⟩ ⟨hx, hs⟩ ⟨y, t⟩ ⟨hy, ht⟩ h1 h2
    rcases le_total x y with hxy | hxy
    · have hts : t ≤ s := (le_total t s).resolve_right fun h => h1 ⟨hxy, h⟩
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hxy, inf_eq_left.2 hxy,
        sup_eq_left.2 hts, inf_eq_right.2 hts]
      exact key x hx y hy t ht s hs hxy hts
    · have hst : s ≤ t := (le_total s t).resolve_right fun h => h2 ⟨hxy, h⟩
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hxy, inf_eq_right.2 hxy,
        sup_eq_right.2 hst, inf_eq_left.2 hst]
      rw [add_comm]
      exact key y hy x hx s hs t ht hxy hst

/-- **Example 3.9.4** (Topkis, p. 168): in the pricing problem with `k` periods the sets of optimal
prices are increasing in the last period's sales, with increasing greatest and least elements. The
same holds for the infinite horizon if `γ < 1`. -/
theorem example_3_9_4 {c u : ℝ} (hu : 0 ≤ u) {X : Set ℝ} (hc : ∀ x ∈ X, c ≤ x)
    {F : ℝ → ℝ → Measure ℝ} (hF : IsSalesFamily (Set.Icc 0 u) (Set.Ici 0) X F) {γ : ℝ}
    (hγ : 0 ≤ γ) :
    (∀ k i, 1 ≤ i → i ≤ k →
      IncreasingCorrOn (optimalDecisions (stationaryModel (Set.Icc 0 u) (fun _ => X)
        (pricingReturn c u F) (salesLaw u F) γ) k i) (Set.Icc 0 u) ∧
      IncreasingExtremes (optimalDecisions (stationaryModel (Set.Icc 0 u) (fun _ => X)
        (pricingReturn c u F) (salesLaw u F) γ) k i) (Set.Icc 0 u)) ∧
    (γ < 1 → IncreasingCorrOn (optimalSolutions (stationaryPost (Set.Icc 0 u) (fun _ => X)
        (pricingReturn c u F) (salesLaw u F) γ) fun _ => X) (Set.Icc 0 u) ∧
      IncreasingExtremes (optimalSolutions (stationaryPost (Set.Icc 0 u) (fun _ => X)
        (pricingReturn c u F) (salesLaw u F) γ) fun _ => X) (Set.Icc 0 u)) := by
  obtain ⟨h1, -, h2, h3⟩ := sales_model hγ (salesLaw_family hu hF) (example_3_9_4_return hu hc hF)
  exact ⟨fun k i hi hk => ⟨theorem_3_9_2_c (h1 k) (h2 k) (h3 k) hi hk,
    theorem_3_9_2_d (h1 k) (h2 k) (h3 k) hi hk⟩,
    fun hγ1 => (claim_3_9_infinite_decisions h1 h2 hγ1 h3).2⟩

/-! ### Concrete data -/

/-- Two-point families: the value `1` has probability `p x t` and the value `0` the rest. If `p` is
increasing in `t` and supermodular in `(x, t)`, the assumptions of the examples hold. -/
theorem twoPoint_family {T D X : Set ℝ} (hT : MeasurableSet T) (hfin : X.Finite)
    (hne : X.Nonempty) (h0 : (0 : ℝ) ∈ D) (h1 : (1 : ℝ) ∈ D) {p : ℝ → ℝ → ℝ}
    (hp : ∀ x ∈ X, ∀ t ∈ T, p x t ∈ Set.Icc (0 : ℝ) 1) (hm : ∀ x ∈ X, Measurable fun t : T => p x t)
    (hmono : ∀ x ∈ X, MonotoneOn (p x) T)
    (hsup : SupermodularOn (fun q : ℝ × ℝ => p q.1 q.2) (X ×ˢ T)) :
    IsSalesFamily T D X fun x t => bernoulliLaw (1 - p x t) := by
  have hp' : ∀ x ∈ X, ∀ t ∈ T, 1 - p x t ∈ Set.Icc (0 : ℝ) 1 := fun x hx t ht =>
    ⟨sub_nonneg.2 (hp x hx t ht).2, sub_le_self _ (hp x hx t ht).1⟩
  have hind : ∀ S : Set ℝ, IsUpperSet S → (S.indicator 1 0 : ℝ) ≤ S.indicator 1 1 := by
    intro S hS
    by_cases h : (0 : ℝ) ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hS zero_le_one h)]
      rfl
    · rw [Set.indicator_of_notMem h]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hreal : ∀ S : Set ℝ, MeasurableSet S → ∀ x ∈ X, ∀ t ∈ T,
      (bernoulliLaw (1 - p x t)).real S =
        S.indicator 1 0 + (S.indicator 1 1 - S.indicator 1 0) * p x t := by
    intro S hS x hx t ht
    rw [bernoulliLaw_real (hp' x hx t ht) hS]
    ring
  refine ⟨hT, hfin, hne, fun x hx t ht => bernoulliLaw_isProbabilityMeasure (hp' x hx t ht),
    fun x hx t ht => ?_, fun x hx => ?_, fun x hx S hS hSm s hs t ht hst => ?_, ?_⟩
  · simp [bernoulliLaw, h0, h1]
  · refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    simp only [bernoulliLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    have h2 : Measurable fun t : T => 1 - p x t := measurable_const.sub (hm x hx)
    exact (h2.ennreal_ofReal.mul_const _).add
      ((measurable_const.sub h2).ennreal_ofReal.mul_const _)
  · dsimp only
    rw [hreal S hSm x hx s hs, hreal S hSm x hx t ht]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmono x hx hs ht hst)
      (sub_nonneg.2 (hind S hS)))
  · intro S hS hSm a ha b hb
    have hj := (sales_isSublattice X T).supClosed ha hb
    have hi := (sales_isSublattice X T).infClosed ha hb
    dsimp only
    rw [hreal S hSm _ ha.1 _ ha.2, hreal S hSm _ hb.1 _ hb.2, hreal S hSm _ hj.1 _ hj.2,
      hreal S hSm _ hi.1 _ hi.2]
    have := mul_le_mul_of_nonneg_left (hsup ha hb) (sub_nonneg.2 (hind S hS))
    linarith

/-- An affine function of `x`, `t` and `x t` with a nonnegative coefficient of `x t` is supermodular
in the plane. -/
theorem sales_bilinear_supermodular {a b c d : ℝ} (hd : 0 ≤ d) (S : Set (ℝ × ℝ)) :
    SupermodularOn (fun q : ℝ × ℝ => a + b * q.1 + c * q.2 + d * (q.1 * q.2)) S := by
  refine supermodularOn_of_unordered ?_
  rintro ⟨x, s⟩ - ⟨y, t⟩ - h1 h2
  rcases le_total x y with hxy | hxy
  · have hts : t ≤ s := (le_total t s).resolve_right fun h => h1 ⟨hxy, h⟩
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hxy, inf_eq_left.2 hxy,
      sup_eq_left.2 hts, inf_eq_right.2 hts]
    linarith [mul_nonneg hd (mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 hts))]
  · have hst : s ≤ t := (le_total s t).resolve_right fun h => h2 ⟨hxy, h⟩
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hxy, inf_eq_right.2 hxy,
      sup_eq_right.2 hst, inf_eq_left.2 hst]
    linarith [mul_nonneg hd (mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 hst))]

/-- The probability of high sales in the instance of Example 3.9.3. -/
noncomputable def advertisingProb (x t : ℝ) : ℝ :=
  1 / 4 + (-1 / 4) * x + 1 / 2 * t + 1 / 4 * (x * t)

/-- **An instance of Example 3.9.3**: sales are `0` or `1`, the advertising budget is `0` or `1`
(decisions `0` and `-1`), the probability of high sales is `1/4` after low sales without
advertising, `1/2` after low sales with advertising, and `3/4` after high sales; the return from
sales `w` is `3 w`. -/
theorem example_3_9_3_instance :
    IsSalesFamily {0, 1} {0, 1} {-1, 0} (fun x t => bernoulliLaw (1 - advertisingProb x t)) ∧
      Monotone (fun w : ℝ => 3 * w) ∧
      (∀ x ∈ ({-1, 0} : Set ℝ), ∀ t ∈ ({0, 1} : Set ℝ),
        Integrable (fun w : ℝ => 3 * w) (bernoulliLaw (1 - advertisingProb x t))) ∧
      ∃ M, ∀ x ∈ ({-1, 0} : Set ℝ), ∀ t ∈ ({0, 1} : Set ℝ),
        |∫ w, 3 * w ∂bernoulliLaw (1 - advertisingProb x t)| ≤ M := by
  have hF : IsSalesFamily {0, 1} {0, 1} {-1, 0}
      (fun x t => bernoulliLaw (1 - advertisingProb x t)) := by
    refine twoPoint_family (Set.toFinite _).measurableSet (Set.toFinite _) (by simp) (by simp)
      (by simp) ?_ (fun x _ => ?_) ?_ (sales_bilinear_supermodular (by norm_num) _)
    · rintro x (rfl | rfl) t (rfl | rfl) <;> norm_num [advertisingProb]
    · unfold advertisingProb
      fun_prop
    · rintro x (rfl | rfl) s _ t _ hst <;> simp only [advertisingProb] <;> linarith
  have hD : ∀ w ∈ ({0, 1} : Set ℝ), |3 * w| ≤ 3 := by
    rintro w (rfl | rfl) <;> norm_num
  have hm : Measurable fun w : ({0, 1} : Set ℝ) => 3 * (w : ℝ) := by fun_prop
  refine ⟨hF, fun a b hab => mul_le_mul_of_nonneg_left hab (by norm_num), fun x hx t ht => ?_, 3,
    fun x hx t ht => ?_⟩
  · have := hF.probability x hx t ht
    exact process_integrable (Set.toFinite _).measurableSet (hF.support x hx t ht) hm hD
  · have := hF.probability x hx t ht
    exact process_abs_integral_le (hF.support x hx t ht) hD

/-- **An instance of Theorem 3.9.2** (Topkis, p. 165): the advertising problem with the data of
`example_3_9_3_instance` and the discount factor `1/2` satisfies all hypotheses of the theorem and
of its infinite-horizon form, for each number `k` of periods. -/
theorem theorem_3_9_2_instance :
    let F := fun x t => bernoulliLaw (1 - advertisingProb x t)
    let P := stationaryModel {0, 1} (fun _ => {-1, 0}) (advertisingReturn (fun w => 3 * w) F) F
      (1 / 2)
    (∀ k, IsRegular P k) ∧ (∀ k, MeasurableData P k) ∧ (∀ k, MeasurableValues P k) ∧
      ∀ k, SupermodularModel P k := by
  obtain ⟨hF, hv, hint, hb⟩ := example_3_9_3_instance
  exact sales_model (by norm_num) hF (example_3_9_3_return hF hv hint hb)

/-- The probability of high demand in the instance of Example 3.9.4. -/
noncomputable def pricingProb (x t : ℝ) : ℝ :=
  1 / 2 + (-1 / 8) * x + 1 / 4 * t + 1 / 8 * (x * t)

/-- **An instance of Example 3.9.4**: the capacity is `1`, the unit cost is `1`, the prices are `1`
and `2`, and demand is `0` or `1` with a probability of high demand that falls with the price, less
so after higher sales. -/
theorem example_3_9_4_instance :
    (∀ x ∈ ({1, 2} : Set ℝ), (1 : ℝ) ≤ x) ∧
      IsSalesFamily (Set.Icc 0 1) (Set.Ici 0) {1, 2}
        fun x t => bernoulliLaw (1 - pricingProb x t) := by
  constructor
  · rintro x (rfl | rfl) <;> norm_num
  · refine twoPoint_family measurableSet_Icc (Set.toFinite _) (by simp) (by simp) (by simp) ?_
      (fun x _ => ?_) ?_ (sales_bilinear_supermodular (by norm_num) _)
    · rintro x (rfl | rfl) t ⟨h0, h1⟩ <;> simp only [pricingProb] <;>
        constructor <;> linarith
    · unfold pricingProb
      fun_prop
    · rintro x (rfl | rfl) s _ t _ hst <;> simp only [pricingProb] <;> linarith

end Topkis.DynamicStochastic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Decision processes in a random environment (Topkis, Subsection 3.9.2, p. 166)

The state is a pair `(e, t)`. The first component is an environment that moves as a Markov process
and is not influenced by the decisions; the second component is influenced by the decisions. No
order on the environments is used.

* `EnvironmentModel P Q K k`: the next state is drawn in two steps. The next environment `e'` has
  the distribution `Q i e`, and given `e'` the second component has the conditional distribution
  `K i x (e, t) e'`.
* `EnvironmentIncreasing`, `EnvironmentSupermodular`: the hypotheses of Lemma 3.9.4 and Theorem
  3.9.2 for each fixed environment, in terms of the conditional distributions.
* `claim_3_9_environment_value`: the version of Lemma 3.9.4.
* `claim_3_9_environment_a`, `_b`, `_c`: the versions of the parts of Theorem 3.9.2, with (c) and
  (d) together.
* `claim_3_9_environment_infinite`: the versions for the infinite horizon.
* `claim_3_9_environment_instance`: concrete data.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics
open ProbabilityTheory (Kernel IsMarkovKernel)

/-- The section of the set `S_i` at the environment `e`: pairs of a decision and a second component
of the state (Topkis, p. 166). -/
def environmentGraph {α E σ : Type*} [MeasurableSpace E] [MeasurableSpace σ]
    (P : DecisionModel α (E × σ)) (i : ℕ) (e : E) : Set (α × σ) :=
  {p | (p.1, (e, p.2)) ∈ P.graph i}

variable {α E σ : Type*} [MeasurableSpace E] [MeasurableSpace σ] (P : DecisionModel α (E × σ))
  (Q : ℕ → E → Measure E) (K : ℕ → α → E × σ → Kernel E σ) (k : ℕ)

/-- A decision process **in a random environment** (Topkis, p. 166): given the state `(e, t)` and
the decision `x` in period `i`, the next environment has the distribution `Q i e`, which depends
neither on `x` nor on `t`, and `K i x (e, t) e'` is the conditional distribution of the second
component of the next state given the next environment `e'`. -/
structure EnvironmentModel : Prop where
  environment_probability : ∀ ⦃i⦄, 1 ≤ i → i < k → ∀ e, IsProbabilityMeasure (Q i e)
  conditional_markov : ∀ ⦃i⦄, 1 ≤ i → i < k → ∀ p ∈ P.graph i,
    IsMarkovKernel (K i p.1 p.2)
  trans_eq : ∀ ⦃i⦄, 1 ≤ i → i < k → ∀ p ∈ P.graph i,
    P.trans i p.1 p.2 = (Q i p.2.1).compProd (K i p.1 p.2)

/-- The hypotheses of Lemma 3.9.4 for each fixed environment (Topkis, p. 166). -/
structure EnvironmentIncreasing [Preorder σ] : Prop where
  decisions_subset : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ e s t, (e, s) ∈ P.states i → (e, t) ∈ P.states i →
    s ≤ t → P.decisions i (e, s) ⊆ P.decisions i (e, t)
  ret_monotone : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ x e,
    MonotoneOn (fun t => P.ret i x (e, t)) {t | (x, t) ∈ environmentGraph P i e}
  trans_increasing : ∀ ⦃i⦄, 1 ≤ i → i < k → ∀ x e e',
    StochIncreasingOn (fun t => K i x (e, t) e') {t | (x, t) ∈ environmentGraph P i e}

/-- The hypotheses of Theorem 3.9.2 for each fixed environment (Topkis, p. 166). -/
structure EnvironmentSupermodular [Lattice α] [Lattice σ] : Prop where
  increasing : EnvironmentIncreasing P K k
  sublattice : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ e, IsSublattice (environmentGraph P i e)
  ret_supermodular : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ e,
    SupermodularOn (fun p : α × σ => P.ret i p.1 (e, p.2)) (environmentGraph P i e)
  trans_supermodular : ∀ ⦃i⦄, 1 ≤ i → i < k → ∀ e e',
    StochSupermodularOn (fun p : α × σ => K i p.1 (e, p.2) e') (environmentGraph P i e)

/-! ### Expectations in two steps -/

/-- If four families of conditional distributions satisfy `a(S) + b(S) ≤ c(S) + d(S)` for each
increasing set and each environment, then the same inequality holds for the expectations of a
function that is increasing in the second component of the state for each environment. -/
theorem environment_integral_le {E σ : Type*} [MeasurableSpace E] [TopologicalSpace σ]
    [PolishSpace σ] [MeasurableSpace σ] [BorelSpace σ] [Preorder σ] [OrderClosedTopology σ]
    {Q : Measure E} [IsProbabilityMeasure Q] {a b c d : Kernel E σ} [IsMarkovKernel a]
    [IsMarkovKernel b] [IsMarkovKernel c] [IsMarkovKernel d]
    (hS : ∀ e, ∀ ⦃S : Set σ⦄, IsUpperSet S → MeasurableSet S →
      (a e).real S + (b e).real S ≤ (c e).real S + (d e).real S)
    {D : Set (E × σ)} (hD : MeasurableSet D) (ha : Q.compProd a Dᶜ = 0)
    (hb : Q.compProd b Dᶜ = 0) (hc : Q.compProd c Dᶜ = 0) (hd : Q.compProd d Dᶜ = 0)
    {V : E × σ → ℝ} (hmono : ∀ e, MonotoneOn (fun t => V (e, t)) {t | (e, t) ∈ D})
    (hm : Measurable fun p : D => V p) (hVa : Integrable V (Q.compProd a))
    (hVb : Integrable V (Q.compProd b)) (hVc : Integrable V (Q.compProd c))
    (hVd : Integrable V (Q.compProd d)) :
    ∫ w, V w ∂Q.compProd a + ∫ w, V w ∂Q.compProd b ≤
      ∫ w, V w ∂Q.compProd c + ∫ w, V w ∂Q.compProd d := by
  have hsupp : ∀ (κ : Kernel E σ) [IsMarkovKernel κ], Q.compProd κ Dᶜ = 0 →
      ∀ᵐ e ∂Q, κ e {t | (e, t) ∈ D}ᶜ = 0 := fun κ _ h =>
    Measure.ae_ae_of_ae_compProd (p := fun p => p ∈ D) (mem_ae_iff.2 h)
  have hinn : ∀ (κ : Kernel E σ) [IsMarkovKernel κ], Integrable V (Q.compProd κ) →
      (∀ᵐ e ∂Q, Integrable (fun t => V (e, t)) (κ e)) ∧
        Integrable (fun e => ∫ t, V (e, t) ∂κ e) Q := fun κ _ h =>
    ⟨((Measure.integrable_compProd_iff h.aestronglyMeasurable).1 h).1,
      h.integral_compProd⟩
  have key : ∀ᵐ e ∂Q, ∫ t, V (e, t) ∂a e + ∫ t, V (e, t) ∂b e ≤
      ∫ t, V (e, t) ∂c e + ∫ t, V (e, t) ∂d e := by
    filter_upwards [hsupp a ha, hsupp b hb, hsupp c hc, hsupp d hd, (hinn a hVa).1, (hinn b hVb).1,
      (hinn c hVc).1, (hinn d hVd).1] with e sa sb sc sd ia ib ic id
    have hDe : MeasurableSet {t | (e, t) ∈ D} := measurable_prodMk_left hD
    have hme : Measurable fun t : {t | (e, t) ∈ D} => V (e, t) :=
      hm.comp (((measurable_const (a := e)).prodMk measurable_subtype_coe).subtype_mk
        (h := fun t : {t | (e, t) ∈ D} => t.2))
    -- the four distributions, indexed by the lattice `{0, 1}²`
    let μ : Bool × Bool → Measure σ := fun j =>
      bif j.1 then (bif j.2 then c e else b e) else bif j.2 then a e else d e
    have h := corollary_3_9_1_b_support (μ := μ) (T := Set.univ)
      ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
      (by rintro ⟨_ | _, _ | _⟩ - <;> dsimp only [μ, cond] <;> infer_instance) hDe
      (by rintro ⟨_ | _, _ | _⟩ - <;> assumption)
      (by
        intro S hU hSm
        have h0 := hS e hU hSm
        rintro ⟨_ | _, _ | _⟩ - ⟨_ | _, _ | _⟩ - <;>
          simp only [μ, Prod.mk_sup_mk, Prod.mk_inf_mk, Bool.sup_eq_bor, Bool.inf_eq_band,
            Bool.or_false, Bool.or_true, Bool.and_false, Bool.and_true, cond] <;> linarith)
      (hmono e) hme (by rintro ⟨_ | _, _ | _⟩ - <;> assumption)
    exact h (x := (false, true)) trivial (y := (true, false)) trivial
  rw [Measure.integral_compProd hVa, Measure.integral_compProd hVb, Measure.integral_compProd hVc,
    Measure.integral_compProd hVd, ← integral_add (hinn a hVa).2 (hinn b hVb).2,
    ← integral_add (hinn c hVc).2 (hinn d hVd).2]
  exact integral_mono_ae ((hinn a hVa).2.add (hinn b hVb).2) ((hinn c hVc).2.add (hinn d hVd).2) key

/-- The expectation of a function that is increasing in the second component for each environment is
increasing in the second component of the present state. -/
theorem environment_monotone_step {α E σ : Type*} [MeasurableSpace E] [TopologicalSpace σ]
    [PolishSpace σ] [MeasurableSpace σ] [BorelSpace σ] [Preorder σ] [OrderClosedTopology σ]
    {P : DecisionModel α (E × σ)} {Q : ℕ → E → Measure E} {K : ℕ → α → E × σ → Kernel E σ}
    {k : ℕ} (hP : IsRegular P k) (hE : EnvironmentModel P Q K k)
    (hI : EnvironmentIncreasing P K k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < k) {V : E × σ → ℝ}
    (hmono : ∀ e, MonotoneOn (fun t => V (e, t)) {t | (e, t) ∈ P.states (i + 1)})
    (hm : Measurable fun t : P.states (i + 1) => V t)
    (hint : ∀ p ∈ P.graph i, Integrable V (P.trans i p.1 p.2)) (x : α) (e : E) :
    MonotoneOn (fun t => P.ret i x (e, t) + P.γ * ∫ w, V w ∂P.trans i x (e, t))
      {t | (x, t) ∈ environmentGraph P i e} := by
  intro s hs t ht hst
  have := hE.environment_probability h1 h2 e
  have := hE.conditional_markov h1 h2 (x, (e, s)) hs
  have := hE.conditional_markov h1 h2 (x, (e, t)) ht
  have es := hE.trans_eq h1 h2 (x, (e, s)) hs
  have et := hE.trans_eq h1 h2 (x, (e, t)) ht
  have ss := hP.support h1 h2 (x, (e, s)) hs
  have st := hP.support h1 h2 (x, (e, t)) ht
  have is := hint (x, (e, s)) hs
  have it := hint (x, (e, t)) ht
  dsimp only at es et ss st is it
  have h := hI.ret_monotone h1 h2.le x e hs ht hst
  dsimp only at h ⊢
  rw [es] at ss is ⊢
  rw [et] at st it ⊢
  have h3 := environment_integral_le (Q := Q i e)
    (fun e' S hU hSm => add_le_add (hI.trans_increasing h1 h2 x e e' hU hSm hs ht hst)
      (le_refl ((K i x (e, t) e').real S)))
    (hP.measurable_states (i := i + 1) (by omega) (by omega)) ss st st st hmono hm is it it it
  exact add_le_add h (mul_le_mul_of_nonneg_left (by linarith) hP.γ_nonneg)

/-- The induction for the version of Lemma 3.9.4 in a random environment. -/
theorem environment_value_monotone {α E σ : Type*} [MeasurableSpace E] [TopologicalSpace σ]
    [PolishSpace σ] [MeasurableSpace σ] [BorelSpace σ] [Preorder σ] [OrderClosedTopology σ]
    {P : DecisionModel α (E × σ)} {Q : ℕ → E → Measure E} {K : ℕ → α → E × σ → Kernel E σ}
    {k : ℕ} (hP : IsRegular P k) (hm : MeasurableValues P k) (hE : EnvironmentModel P Q K k)
    (hI : EnvironmentIncreasing P K k) : ∀ (n : ℕ) {i : ℕ}, 1 ≤ i → i + n = k → ∀ e,
      MonotoneOn (fun t => P.value n i (e, t)) {t | (e, t) ∈ P.states i} := by
  have hmax : ∀ {n i : ℕ}, 1 ≤ i → i + n = k → ∀ e,
      (∀ x, MonotoneOn (fun t => P.postValue n i x (e, t)) {t | (x, t) ∈ environmentGraph P i e}) →
      MonotoneOn (fun t => P.value n i (e, t)) {t | (e, t) ∈ P.states i} := by
    intro n i h1 h2 e hG s hs t ht hst
    obtain ⟨⟨x, hx, he⟩, -⟩ := value_isGreatest hP h1 (by omega) hs
    have hxt := hI.decisions_subset h1 (by omega) e s t hs ht hst hx
    dsimp only at he ⊢
    rw [← he]
    exact (hG x (show (x, (e, s)) ∈ P.graph i from ⟨hs, hx⟩)
      (show (x, (e, t)) ∈ P.graph i from ⟨ht, hxt⟩) hst).trans
      ((value_isGreatest hP h1 (by omega) ht).2 ⟨x, hxt, rfl⟩)
  intro n
  induction n with
  | zero => exact fun h1 h2 e => hmax h1 h2 e fun x => hI.ret_monotone h1 (by omega) x e
  | succ n ih =>
    exact fun h1 h2 e => hmax h1 h2 e fun x =>
      environment_monotone_step hP hE hI h1 (by omega) (ih (by omega) (by omega))
        (hm (by omega) (by omega)) (fun p hp => value_integrable hP hm h1 h2 hp) x e

/-- **Lemma 3.9.4 in a random environment** (Topkis, p. 166): under its hypotheses for each fixed
environment, `f_i(e, t)` is increasing in `t` for each environment `e`. -/
theorem claim_3_9_environment_value {α E σ : Type*} [MeasurableSpace E] [TopologicalSpace σ]
    [PolishSpace σ] [MeasurableSpace σ] [BorelSpace σ] [Preorder σ] [OrderClosedTopology σ]
    {P : DecisionModel α (E × σ)} {Q : ℕ → E → Measure E} {K : ℕ → α → E × σ → Kernel E σ}
    {k : ℕ} (hP : IsRegular P k) (hm : MeasurableValues P k) (hE : EnvironmentModel P Q K k)
    (hI : EnvironmentIncreasing P K k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k) (e : E) :
    MonotoneOn (fun t => P.f k i (e, t)) {t | (e, t) ∈ P.states i} :=
  environment_value_monotone hP hm hE hI (k - i) h1 (by omega) e

/-- One step of the backward induction: the return plus the expected value of a function that is
increasing in the second component for each environment is supermodular in `(x, t)` for each
environment. -/
theorem environment_supermodular_step {α E σ : Type*} [Lattice α] [MeasurableSpace E]
    [TopologicalSpace σ] [PolishSpace σ] [MeasurableSpace σ] [BorelSpace σ] [Lattice σ]
    [OrderClosedTopology σ] {P : DecisionModel α (E × σ)} {Q : ℕ → E → Measure E}
    {K : ℕ → α → E × σ → Kernel E σ} {k : ℕ} (hP : IsRegular P k)
    (hE : EnvironmentModel P Q K k) (hS : EnvironmentSupermodular P K k) {i : ℕ} (h1 : 1 ≤ i)
    (h3 : i < k) {V : E × σ → ℝ}
    (hmono : ∀ e, MonotoneOn (fun t => V (e, t)) {t | (e, t) ∈ P.states (i + 1)})
    (hm : Measurable fun t : P.states (i + 1) => V t)
    (hint : ∀ p ∈ P.graph i, Integrable V (P.trans i p.1 p.2)) (e : E) :
    SupermodularOn (fun p : α × σ => P.ret i p.1 (e, p.2) +
      P.γ * ∫ w, V w ∂P.trans i p.1 (e, p.2)) (environmentGraph P i e) := by
  intro p hp q hq
  have hj := (hS.sublattice h1 h3.le e).supClosed hp hq
  have hi := (hS.sublattice h1 h3.le e).infClosed hp hq
  have h := hS.ret_supermodular h1 h3.le e hp hq
  have := hE.environment_probability h1 h3 e
  have := hE.conditional_markov h1 h3 (p.1, (e, p.2)) hp
  have := hE.conditional_markov h1 h3 (q.1, (e, q.2)) hq
  have := hE.conditional_markov h1 h3 ((p ⊔ q).1, (e, (p ⊔ q).2)) hj
  have := hE.conditional_markov h1 h3 ((p ⊓ q).1, (e, (p ⊓ q).2)) hi
  have hall : ∀ r ∈ environmentGraph P i e,
      P.trans i r.1 (e, r.2) = (Q i e).compProd (K i r.1 (e, r.2)) ∧
        (Q i e).compProd (K i r.1 (e, r.2)) (P.states (i + 1))ᶜ = 0 ∧
        Integrable V ((Q i e).compProd (K i r.1 (e, r.2))) := by
    intro r hr
    have he := hE.trans_eq h1 h3 (r.1, (e, r.2)) hr
    have hs := hP.support h1 h3 (r.1, (e, r.2)) hr
    have hn := hint (r.1, (e, r.2)) hr
    dsimp only at he hs hn
    rw [he] at hs hn
    exact ⟨he, hs, hn⟩
  have hV := environment_integral_le (Q := Q i e)
    (fun e' S hU hSm => hS.trans_supermodular h1 h3 e e' hU hSm hp hq)
    (hP.measurable_states (i := i + 1) (by omega) (by omega)) (hall p hp).2.1 (hall q hq).2.1
    (hall _ hj).2.1 (hall _ hi).2.1
    hmono hm (hall p hp).2.2 (hall q hq).2.2
    (hall _ hj).2.2 (hall _ hi).2.2
  have h4 := mul_le_mul_of_nonneg_left hV hP.γ_nonneg
  dsimp only at h ⊢
  rw [(hall p hp).1, (hall q hq).1, (hall _ hj).1, (hall _ hi).1]
  linarith

/-- **Theorem 3.9.2(a) in a random environment** (Topkis, p. 166): for each environment `e` the
function `g_i(x, (e, t))` is supermodular in `(x, t)`. -/
theorem claim_3_9_environment_a {α E σ : Type*} [Lattice α] [MeasurableSpace E]
    [TopologicalSpace σ] [PolishSpace σ] [MeasurableSpace σ] [BorelSpace σ] [Lattice σ]
    [OrderClosedTopology σ] {P : DecisionModel α (E × σ)} {Q : ℕ → E → Measure E}
    {K : ℕ → α → E × σ → Kernel E σ} {k : ℕ} (hP : IsRegular P k) (hm : MeasurableValues P k)
    (hE : EnvironmentModel P Q K k) (hS : EnvironmentSupermodular P K k) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ k) (e : E) :
    SupermodularOn (fun p : α × σ => P.g k i p.1 (e, p.2)) (environmentGraph P i e) := by
  rcases h2.eq_or_lt with rfl | h3
  · simp only [(equation_3_9_2 P i _ _).1]
    exact hS.ret_supermodular h1 le_rfl e
  simp only [(equation_3_9_2 P k _ _).2 i h3]
  exact environment_supermodular_step hP hE hS h1 h3
    (claim_3_9_environment_value hP hm hE hS.increasing (by omega) (by omega))
    (measurableValues_iff.1 hm (i + 1) (by omega) (by omega))
    (fun r hr => value_integrable hP hm (n := k - (i + 1)) h1 (by omega) hr) e

/-- The section of `environmentGraph` at a second component is the set of feasible decisions. -/
theorem sectionAt_environmentGraph {α E σ : Type*} [MeasurableSpace E] [MeasurableSpace σ]
    (P : DecisionModel α (E × σ)) {i : ℕ} {e : E} {t : σ} (ht : (e, t) ∈ P.states i) :
    sectionAt (environmentGraph P i e) t = P.decisions i (e, t) :=
  Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩

/-- Maximization of a function that is supermodular in `(x, t)` for the environment `e`: the maximum
is supermodular in `t`, and the set of maximizers is increasing in `t`, with increasing greatest and
least elements. -/
theorem environment_maximum {α E σ : Type*} [Lattice α] [MeasurableSpace E] [MeasurableSpace σ]
    [Lattice σ] {P : DecisionModel α (E × σ)} {k : ℕ} (hP : IsRegular P k) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ k) {e : E} (hsub : IsSublattice (environmentGraph P i e)) {G : α → E × σ → ℝ}
    (hG : SupermodularOn (fun p : α × σ => G p.1 (e, p.2)) (environmentGraph P i e))
    {V : E × σ → ℝ} (hV : ∀ s ∈ P.states i,
      IsGreatest ((fun x => G x s) '' P.decisions i s) (V s)) :
    SupermodularOn (fun t => V (e, t)) {t | (e, t) ∈ P.states i} ∧
      IncreasingCorrOn (fun t => optimalSolutions G (P.decisions i) (e, t))
        {t | (e, t) ∈ P.states i} ∧
      IncreasingExtremes (fun t => optimalSolutions G (P.decisions i) (e, t))
        {t | (e, t) ∈ P.states i} := by
  constructor
  · have himg : Prod.snd '' environmentGraph P i e = {t | (e, t) ∈ P.states i} := by
      ext t
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact hp.1
      · intro ht
        obtain ⟨x, hx⟩ := hP.nonempty h1 h2 _ ht
        exact ⟨(x, t), ⟨ht, hx⟩, rfl⟩
    have h := theorem_2_7_6_max hsub hG (g := fun t => V (e, t)) fun t ht => by
      rw [himg] at ht
      rw [sectionAt_environmentGraph P ht]
      exact hV _ ht
    rwa [himg] at h
  have h : IncreasingCorrOn
      (optimalSolutions (fun x t => G x (e, t)) fun t => P.decisions i (e, t))
      (solvableSet (fun x t => G x (e, t)) (fun t => P.decisions i (e, t))
        {t | (e, t) ∈ P.states i}) := by
    intro s hs t ht hst
    have h3 := theorem_2_8_2 (f := fun x t => G x (e, t)) hsub hG
      (show (optimalSolutions _ (sectionAt (environmentGraph P i e)) s).Nonempty by
        rw [optimalSolutions, sectionAt_environmentGraph P hs.1]
        exact hs.2)
      (show (optimalSolutions _ (sectionAt (environmentGraph P i e)) t).Nonempty by
        rw [optimalSolutions, sectionAt_environmentGraph P ht.1]
        exact ht.2) hst
    rwa [optimalSolutions, optimalSolutions, sectionAt_environmentGraph P hs.1,
      sectionAt_environmentGraph P ht.1] at h3
  exact ⟨problems_increasing_solvable_iff.1 h,
    extremes_of_finite h (fun t ht => hP.nonempty h1 h2 _ ht) fun t ht => hP.finite h1 h2 _ ht⟩

/-- **Theorem 3.9.2(b) in a random environment** (Topkis, p. 166): for each environment `e` the
function `f_i(e, t)` is supermodular in `t`. -/
theorem claim_3_9_environment_b {α E σ : Type*} [Lattice α] [MeasurableSpace E]
    [TopologicalSpace σ] [PolishSpace σ] [MeasurableSpace σ] [BorelSpace σ] [Lattice σ]
    [OrderClosedTopology σ] {P : DecisionModel α (E × σ)} {Q : ℕ → E → Measure E}
    {K : ℕ → α → E × σ → Kernel E σ} {k : ℕ} (hP : IsRegular P k) (hm : MeasurableValues P k)
    (hE : EnvironmentModel P Q K k) (hS : EnvironmentSupermodular P K k) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ k) (e : E) :
    SupermodularOn (fun t => P.f k i (e, t)) {t | (e, t) ∈ P.states i} :=
  (environment_maximum hP h1 h2 (hS.sublattice h1 h2 e)
    (claim_3_9_environment_a hP hm hE hS h1 h2 e) fun _ hs => equation_3_9_1 hP h1 h2 hs).1

/-- **Theorem 3.9.2(c) and (d) in a random environment** (Topkis, p. 166): for each fixed
environment `e`, the set of optimal decisions is increasing in `t`, there are a greatest and a
least optimal decision for each `t`, and both are increasing in `t`. -/
theorem claim_3_9_environment_c {α E σ : Type*} [Lattice α] [MeasurableSpace E]
    [TopologicalSpace σ] [PolishSpace σ] [MeasurableSpace σ] [BorelSpace σ] [Lattice σ]
    [OrderClosedTopology σ] {P : DecisionModel α (E × σ)} {Q : ℕ → E → Measure E}
    {K : ℕ → α → E × σ → Kernel E σ} {k : ℕ} (hP : IsRegular P k) (hm : MeasurableValues P k)
    (hE : EnvironmentModel P Q K k) (hS : EnvironmentSupermodular P K k) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ k) (e : E) :
    IncreasingCorrOn (fun t => optimalDecisions P k i (e, t)) {t | (e, t) ∈ P.states i} ∧
      IncreasingExtremes (fun t => optimalDecisions P k i (e, t)) {t | (e, t) ∈ P.states i} :=
  (environment_maximum hP h1 h2 (hS.sublattice h1 h2 e)
    (claim_3_9_environment_a hP hm hE hS h1 h2 e) fun _ hs => equation_3_9_1 hP h1 h2 hs).2

/-- **The infinite horizon in a random environment** (Topkis, p. 166): for a stationary process with
`γ < 1` that satisfies the hypotheses of Theorem 3.9.2 for each fixed environment, the value over an
infinite horizon is increasing and supermodular in `t` for each environment `e`, and the set of
optimal decisions is increasing in `t`, with increasing greatest and least elements. -/
theorem claim_3_9_environment_infinite {α E σ : Type*} [Lattice α] [MeasurableSpace E]
    [TopologicalSpace σ] [PolishSpace σ] [MeasurableSpace σ] [BorelSpace σ] [Lattice σ]
    [OrderClosedTopology σ] {T : Set (E × σ)} {X : E × σ → Set α} {r : α → E × σ → ℝ}
    {F : α → E × σ → Measure (E × σ)} {γ : ℝ} {Q : ℕ → E → Measure E}
    {K : ℕ → α → E × σ → Kernel E σ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1)
    (hE : ∀ k, EnvironmentModel (stationaryModel T X r F γ) Q K k)
    (hS : ∀ k, EnvironmentSupermodular (stationaryModel T X r F γ) K k) (e : E) :
    MonotoneOn (fun t => stationaryLimit T X r F γ (e, t)) {t | (e, t) ∈ T} ∧
      SupermodularOn (fun t => stationaryLimit T X r F γ (e, t)) {t | (e, t) ∈ T} ∧
      IncreasingCorrOn (fun t => optimalSolutions (stationaryPost T X r F γ) X (e, t))
        {t | (e, t) ∈ T} ∧
      IncreasingExtremes (fun t => optimalSolutions (stationaryPost T X r F γ) X (e, t))
        {t | (e, t) ∈ T} := by
  have hmono : ∀ e, MonotoneOn (fun t => stationaryLimit T X r F γ (e, t)) {t | (e, t) ∈ T} :=
    fun e s hs t ht hst => le_of_tendsto_of_tendsto' (stationary_tendsto hP hm hγ hs)
      (stationary_tendsto hP hm hγ ht) fun n => environment_value_monotone (hP (1 + n)) (hm _)
        (hE _) (hS _).increasing n le_rfl rfl e hs ht hst
  have h := environment_supermodular_step (hP 2) (hE 2) (hS 2) (i := 1) le_rfl (by omega) hmono
    (stationaryLimit_measurable hP hm hγ)
    (fun p hp => stationaryLimit_integrable hP hm hγ hp.1 hp.2) e
  exact ⟨hmono e, environment_maximum (hP 1) (i := 1) le_rfl le_rfl
    ((hS 1).sublattice le_rfl le_rfl e) (G := stationaryPost T X r F γ) h
    fun _ hs => equation_3_9_4 hP hm hγ hs⟩

/-! ### Concrete data -/

/-- The distribution of the next environment in the example: a good environment (`true`) persists,
and a bad one turns good with probability `1/2`. -/
noncomputable def exampleEnvironment (e : Bool) : Measure Bool :=
  if e then Measure.dirac true else
    (2 : ENNReal)⁻¹ • Measure.dirac true + (2 : ENNReal)⁻¹ • Measure.dirac false

/-- The probability of high sales in the example: that of `example_3_9_3_instance` in a good
environment and half as much in a bad one. -/
noncomputable def environmentProb (x t : ℝ) (e : Bool) : ℝ :=
  (if e then 1 else 1 / 2) * advertisingProb x t

/-- The conditional distribution of sales in the example. -/
noncomputable def exampleConditional (x : ℝ) (s : Bool × ℝ) : Kernel Bool ℝ :=
  Kernel.ofFunOfCountable fun e => bernoulliLaw (1 - environmentProb x s.2 e)

/-- Advertising in a random environment: the decision `x` is `-1` or `0`, sales are `0` or `1`, and
the return is `x + 3 t`, plus `1` in a good environment. -/
noncomputable def environmentExample : DecisionModel ℝ (Bool × ℝ) where
  states _ := Set.univ ×ˢ {0, 1}
  decisions _ _ := {-1, 0}
  ret _ x s := x + 3 * s.2 + if s.1 then 1 else 0
  trans _ x s := (exampleEnvironment s.1).compProd (exampleConditional x s)
  γ := 1 / 2

/-- The example is a stationary process, so that `claim_3_9_environment_infinite` applies to it. -/
theorem environmentExample_stationary : environmentExample =
    stationaryModel (environmentExample.states 0) (environmentExample.decisions 0)
      (environmentExample.ret 0) (environmentExample.trans 0) (1 / 2) := rfl

/-- The conditional distributions of the example satisfy the assumptions for each environment. -/
theorem environmentExample_family (e : Bool) : IsSalesFamily {0, 1} {0, 1} {-1, 0}
    fun x t => bernoulliLaw (1 - environmentProb x t e) := by
  have hc : (0 : ℝ) ≤ (if e then 1 else 1 / 2) ∧ (if e then (1 : ℝ) else 1 / 2) ≤ 1 := by
    cases e <;> norm_num
  have hform : ∀ x t : ℝ, environmentProb x t e = (if e then (1 : ℝ) else 1 / 2) * (1 / 4) +
      (if e then (1 : ℝ) else 1 / 2) * (-1 / 4) * x + (if e then (1 : ℝ) else 1 / 2) * (1 / 2) * t +
      (if e then (1 : ℝ) else 1 / 2) * (1 / 4) * (x * t) := fun x t => by
    rw [environmentProb, advertisingProb]
    ring
  have hp : ∀ x ∈ ({-1, 0} : Set ℝ), ∀ t ∈ ({0, 1} : Set ℝ),
      advertisingProb x t ∈ Set.Icc (0 : ℝ) 1 := by
    rintro x (rfl | rfl) t (rfl | rfl) <;> norm_num [advertisingProb]
  refine twoPoint_family (Set.toFinite _).measurableSet (Set.toFinite _) (by simp) (by simp)
    (by simp) (fun x hx t ht => ?_) (fun x _ => ?_) (fun x hx s _ t _ hst => ?_) ?_
  · exact ⟨mul_nonneg hc.1 (hp x hx t ht).1,
      (mul_le_mul_of_nonneg_right hc.2 (hp x hx t ht).1).trans
        ((one_mul _).trans_le (hp x hx t ht).2)⟩
  · unfold environmentProb advertisingProb
    fun_prop
  · refine mul_le_mul_of_nonneg_left ?_ hc.1
    rcases hx with rfl | rfl <;> simp only [advertisingProb] <;> linarith
  · simp only [hform]
    exact sales_bilinear_supermodular (mul_nonneg hc.1 (by norm_num)) _

/-- The sections of the example at each environment. -/
theorem environmentExample_graph (i : ℕ) (e : Bool) :
    environmentGraph environmentExample i e = {-1, 0} ×ˢ {0, 1} :=
  Set.ext fun _ => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨trivial, h.2⟩, h.1⟩⟩

/-- **An instance of a decision process in a random environment** (Topkis, p. 166), for each number
of periods: the distribution of the next environment depends on the present one, and the conditional
distribution of sales depends on the next environment, on past sales and on the decision. -/
theorem claim_3_9_environment_instance (k : ℕ) : IsRegular environmentExample k ∧
    MeasurableValues environmentExample k ∧
    EnvironmentModel environmentExample (fun _ => exampleEnvironment)
      (fun _ => exampleConditional) k ∧
    EnvironmentSupermodular environmentExample (fun _ => exampleConditional) k := by
  have hprobE : ∀ e, IsProbabilityMeasure (exampleEnvironment e) := by
    rintro (_ | _)
    · refine ⟨?_⟩
      simp [exampleEnvironment, ENNReal.inv_two_add_inv_two]
    · simp only [exampleEnvironment, ↓reduceIte]
      infer_instance
  have hprobK : ∀ x ∈ ({-1, 0} : Set ℝ), ∀ s ∈ Set.univ ×ˢ ({0, 1} : Set ℝ),
      IsMarkovKernel (exampleConditional x s) := fun x hx s hs =>
    ⟨fun e => (environmentExample_family e).probability x hx s.2 hs.2⟩
  have hD : MeasurableSet (Set.univ ×ˢ ({0, 1} : Set ℝ) : Set (Bool × ℝ)) :=
    MeasurableSet.univ.prod (Set.toFinite _).measurableSet
  refine ⟨⟨by norm_num [environmentExample], fun i _ _ => hD,
    fun i _ _ t _ => Set.toFinite ({-1, 0} : Set ℝ),
    fun i _ _ t _ => ⟨0, by simp [environmentExample]⟩, fun i _ _ => ⟨5, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨x, e, t⟩ ⟨⟨-, ht⟩, hx⟩
    have h1 : |x| ≤ 1 := by rcases hx with rfl | rfl <;> norm_num
    have h2 : |3 * t| ≤ 3 := by rcases ht with rfl | rfl <;> norm_num
    have h3 : |if e then (1 : ℝ) else 0| ≤ 1 := by cases e <;> norm_num
    refine (abs_add_three x (3 * t) _).trans ?_
    linarith
  · rintro i _ _ ⟨x, s⟩ ⟨hs, hx⟩
    have := hprobE s.1
    have := hprobK x hx s hs
    simp only [environmentExample]
    infer_instance
  · rintro i _ _ ⟨x, s⟩ ⟨hs, hx⟩
    have := hprobE s.1
    have := hprobK x hx s hs
    simp only [environmentExample]
    rw [Measure.compProd_apply hD.compl]
    refine (lintegral_congr fun e => ?_).trans lintegral_zero
    exact measure_mono_null (fun w hw hw' => hw ⟨trivial, hw'⟩)
      ((environmentExample_family e).support x hx s.2 hs.2)
  · intro n i _ _
    have : Finite (environmentExample.states i) :=
      (Set.finite_univ.prod (Set.toFinite ({0, 1} : Set ℝ))).to_subtype
    exact measurable_of_finite _
  · exact ⟨fun _ _ _ => hprobE, fun _ _ _ p hp => hprobK p.1 hp.2 p.2 hp.1,
      fun _ _ _ _ _ => rfl⟩
  · refine ⟨⟨fun _ _ _ _ _ _ _ _ _ => subset_rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro i _ _ x e s _ t _ hst
      simp only [environmentExample]
      linarith
    · intro i _ _ x e e' S hU hSm s hs t ht hst
      exact (environmentExample_family e').increasing x hs.2 hU hSm hs.1.2 ht.1.2 hst
    · intro i _ _ e
      rw [environmentExample_graph]
      exact sales_isSublattice _ _
    · intro i _ _ e
      have h := sales_bilinear_supermodular (a := if e then 1 else 0) (b := 1) (c := 3) (d := 0)
        le_rfl (environmentGraph environmentExample i e)
      have he : (fun p : ℝ × ℝ => environmentExample.ret i p.1 (e, p.2)) =
          fun p => (if e then 1 else 0) + 1 * p.1 + 3 * p.2 + 0 * (p.1 * p.2) := by
        ext p
        simp only [environmentExample]
        ring
      rw [he]
      exact h
    · intro i _ _ e e'
      rw [environmentExample_graph]
      exact (environmentExample_family e').supermodular

end Topkis.DynamicStochastic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Maintenance of an unreliable system (Topkis, Example 3.9.5, pp. 168-169)

The state `t` of a system is an `m`-vector, higher values being better. The decisions are
`1, …, h`: decision `h` does nothing, decision `1` replaces the system, and the others are
overhauls.

* `MaintenanceModel`: the assumptions of the example.
* `example_3_9_5`: the sets of optimal decisions, and the greatest and least optimal decisions, are
  increasing in the state. The hypotheses of Theorem 3.9.2 need not hold, and the proof uses Lemma
  3.9.4 and increasing differences instead.
* `example_3_9_5_supermodular`: if the states form a chain (`m = 1`), the distributions of the next
  state are stochastically supermodular.
* `example_3_9_5_not_supermodular`: for `m = 2` they need not be, nor need the returns be
  supermodular.
* `example_3_9_5_instance`: concrete data.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

variable {τ : Type*} [MeasurableSpace τ] (P : DecisionModel ℕ τ) (h k : ℕ)

/-- The assumptions of **Example 3.9.5** (Topkis, pp. 168-169), in each period: the decisions are
among `1, …, h` with `h ≥ 2`, the set of allowable decisions is increasing in the state and grows
with it, the distribution of the next state does not depend on the state for the decisions
`x ≤ h - 1` and is stochastically increasing in the state for the decision `h`, returns are
increasing in the state, and the gain in return from a better state is increasing in the
decision. -/
structure MaintenanceModel [Preorder τ] : Prop where
  two_le : 2 ≤ h
  decisions_range : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ t ∈ P.states i, P.decisions i t ⊆ Set.Icc 1 h
  decisions_increasing : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → IncreasingCorrOn (P.decisions i) (P.states i)
  decisions_subset : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ s ∈ P.states i, ∀ t ∈ P.states i, s ≤ t →
    P.decisions i s ⊆ P.decisions i t
  trans_overhaul : ∀ ⦃i⦄, 1 ≤ i → i < k → ∀ x, x < h → ∀ s ∈ P.statesAt i x,
    ∀ t ∈ P.statesAt i x, P.trans i x s = P.trans i x t
  trans_nothing : ∀ ⦃i⦄, 1 ≤ i → i < k → StochIncreasingOn (P.trans i h) (P.statesAt i h)
  ret_monotone : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ x, MonotoneOn (P.ret i x) (P.statesAt i x)
  ret_difference : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ s ∈ P.states i, ∀ t ∈ P.states i, s ≤ t →
    MonotoneOn (fun x => P.ret i x t - P.ret i x s) (P.decisions i s)

/-- The distributions of the next state are stochastically increasing for each decision, and so the
hypotheses of Lemma 3.9.4 hold. -/
theorem MaintenanceModel.increasingModel {τ : Type*} [MeasurableSpace τ] [Preorder τ]
    {P : DecisionModel ℕ τ} {h k : ℕ} (hM : MaintenanceModel P h k) : IncreasingModel P k := by
  refine ⟨hM.decisions_subset, hM.ret_monotone, fun i h1 h2 x S hS hSm s hs t ht hst => ?_⟩
  have hx : x ≤ h := (hM.decisions_range h1 h2.le s hs.1 hs.2).2
  rcases hx.lt_or_eq with hx | rfl
  · exact (congrArg (fun μ : Measure τ => μ.real S) (hM.trans_overhaul h1 h2 x hx s hs t ht)).le
  · exact hM.trans_nothing h1 h2 hS hSm hs ht hst

/-- The gain in the present value `g_i(x, t)` from a better state is increasing in the decision. -/
theorem maintenance_difference {τ : Type*} [MeasurableSpace τ] [TopologicalSpace τ]
    [PolishSpace τ] [BorelSpace τ] [Preorder τ] [OrderClosedTopology τ] {P : DecisionModel ℕ τ}
    {h k : ℕ} (hP : IsRegular P k) (hm : MeasurableValues P k) (hM : MaintenanceModel P h k)
    {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k) {s t : τ} (hs : s ∈ P.states i) (ht : t ∈ P.states i)
    (hst : s ≤ t) : MonotoneOn (fun x => P.g k i x t - P.g k i x s) (P.decisions i s) := by
  intro x hx y hy hxy
  have hr := hM.ret_difference h1 h2 s hs t ht hst hx hy hxy
  rcases h2.eq_or_lt with rfl | h3
  · simp only [(equation_3_9_2 P i _ _).1]
    exact hr
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hyh : y ≤ h := (hM.decisions_range h1 h2 s hs hy).2
  have hxt := hM.decisions_subset h1 h2 s hs t ht hst hx
  have hyt := hM.decisions_subset h1 h2 s hs t ht hst hy
  -- the decision `x < h` makes the next state independent of the present state
  have he : P.trans i x s = P.trans i x t :=
    hM.trans_overhaul h1 h3 x (by omega) s ⟨hs, hx⟩ t ⟨ht, hxt⟩
  have hinc := process_monotone_step hP hM.increasingModel h1 h3
    (lemma_3_9_4 hP hm hM.increasingModel (by omega) (by omega))
    (measurableValues_iff.1 hm (i + 1) (by omega) (by omega))
    (fun p hp => value_integrable hP hm (n := k - (i + 1)) h1 (by omega) hp)
  have hE : ∫ w, P.f k (i + 1) w ∂P.trans i y s ≤ ∫ w, P.f k (i + 1) w ∂P.trans i y t :=
    corollary_3_9_1_a_support (μ := P.trans i y) (T := P.statesAt i y)
      (fun r hr => hP.probability h1 h3 (y, r) hr)
      (hP.measurable_states (i := i + 1) (by omega) (by omega))
      (fun r hr => hP.support h1 h3 (y, r) hr) (hM.increasingModel.trans_increasing h1 h3 y)
      (lemma_3_9_4 hP hm hM.increasingModel (by omega) (by omega))
      (measurableValues_iff.1 hm (i + 1) (by omega) (by omega))
      (fun r hr => value_integrable hP hm (n := k - (i + 1)) (p := (y, r)) h1 (by omega) hr)
      ⟨hs, hy⟩ ⟨ht, hyt⟩ hst
  simp only [(equation_3_9_2 P k _ _).2 i h3]
  dsimp only at hr
  rw [he]
  have := mul_le_mul_of_nonneg_left hE hP.γ_nonneg
  linarith

/-- **Example 3.9.5** (Topkis, pp. 168-169): optimal control decisions increase with the state of
the system. The sets of optimal decisions are increasing in the state in each period, there are a
greatest and a least optimal decision in each state, and both are increasing in the state. -/
theorem example_3_9_5 {τ : Type*} [MeasurableSpace τ] [TopologicalSpace τ]
    [PolishSpace τ] [BorelSpace τ] [Preorder τ] [OrderClosedTopology τ] {P : DecisionModel ℕ τ}
    {h k : ℕ} (hP : IsRegular P k) (hm : MeasurableValues P k) (hM : MaintenanceModel P h k)
    {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k) :
    IncreasingCorrOn (optimalDecisions P k i) (P.states i) ∧
      IncreasingExtremes (optimalDecisions P k i) (P.states i) := by
  have hcorr := lemma_2_8_1 (f := P.g k i) (hM.decisions_increasing h1 h2)
    fun s hs t ht hst x hx y hy => by
      rcases le_total x y with hxy | hxy
      · rw [inf_eq_left.2 hxy, sup_eq_right.2 hxy]
      · rw [inf_eq_right.2 hxy, sup_eq_left.2 hxy]
        have hys := (hM.decisions_increasing h1 h2 hs ht hst hx hy).1
        rw [inf_eq_right.2 hxy] at hys
        have := maintenance_difference hP hm hM h1 h2 hs ht hst hys hx hxy
        dsimp only at this
        linarith
  exact ⟨problems_increasing_solvable_iff.1 hcorr,
    extremes_of_finite hcorr (hP.nonempty h1 h2) (hP.finite h1 h2)⟩

/-- **Example 3.9.5**, the case `m = 1` (Topkis, pp. 168-169): if the states form a chain, each
`S_i` is a sublattice and the distribution of the next state is stochastically supermodular in the
decision and the state. -/
theorem example_3_9_5_supermodular {τ : Type*} [MeasurableSpace τ] [LinearOrder τ]
    {P : DecisionModel ℕ τ} {h k : ℕ} (hM : MaintenanceModel P h k) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i < k) : IsSublattice (P.graph i) ∧
      StochSupermodularOn (fun p : ℕ × τ => P.trans i p.1 p.2) (P.graph i) := by
  have hpair : ∀ x y s t, (x, s) ∈ P.graph i → (y, t) ∈ P.graph i → y ≤ x → s ≤ t →
      (x, t) ∈ P.graph i ∧ (y, s) ∈ P.graph i := by
    intro x y s t hx hy hyx hst
    have h3 := hM.decisions_increasing h1 h2.le hx.1 hy.1 hst hx.2 hy.2
    rw [inf_eq_right.2 hyx, sup_eq_left.2 hyx] at h3
    exact ⟨⟨hy.1, h3.2⟩, ⟨hx.1, h3.1⟩⟩
  constructor
  · constructor
    · rintro ⟨x, s⟩ hx ⟨y, t⟩ hy
      rcases le_total x y with h3 | h3 <;> rcases le_total s t with h4 | h4 <;>
        simp only [Prod.mk_sup_mk, h3, h4, sup_of_le_left, sup_of_le_right]
      · exact hy
      · exact (hpair y x t s hy hx h3 h4).1
      · exact (hpair x y s t hx hy h3 h4).1
      · exact hx
    · rintro ⟨x, s⟩ hx ⟨y, t⟩ hy
      rcases le_total x y with h3 | h3 <;> rcases le_total s t with h4 | h4 <;>
        simp only [Prod.mk_inf_mk, h3, h4, inf_of_le_left, inf_of_le_right]
      · exact hx
      · exact (hpair y x t s hy hx h3 h4).2
      · exact (hpair x y s t hx hy h3 h4).2
      · exact hy
  · intro S hS hSm
    have key : ∀ x y s t, (x, s) ∈ P.graph i → (y, t) ∈ P.graph i → y < x → s ≤ t →
        (P.trans i x s).real S + (P.trans i y t).real S ≤
          (P.trans i x t).real S + (P.trans i y s).real S := by
      intro x y s t hx hy hyx hst
      obtain ⟨hxt, hys⟩ := hpair x y s t hx hy hyx.le hst
      have hxh : x ≤ h := (hM.decisions_range h1 h2.le s hx.1 hx.2).2
      rw [hM.trans_overhaul h1 h2 y (by omega) t hy s hys]
      exact add_le_add (hM.increasingModel.trans_increasing h1 h2 x hS hSm hx hxt hst) le_rfl
    refine supermodularOn_of_unordered ?_
    rintro ⟨x, s⟩ hx ⟨y, t⟩ hy h3 h4
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · have hts : t ≤ s := (le_total t s).resolve_right fun h => h3 ⟨hxy.le, h⟩
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hxy.le, inf_eq_left.2 hxy.le,
        sup_eq_left.2 hts, inf_eq_right.2 hts]
      have := key y x t s hy hx hxy hts
      linarith
    · exact ((le_total s t).elim (fun h => h3 ⟨le_rfl, h⟩) fun h => h4 ⟨le_rfl, h⟩).elim
    · have hst : s ≤ t := (le_total s t).resolve_right fun h => h4 ⟨hxy.le, h⟩
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hxy.le, inf_eq_right.2 hxy.le,
        sup_eq_right.2 hst, inf_eq_left.2 hst]
      exact key x y s t hx hy hxy hst

/-- The distributions of the counterexample for `m = 2`: decision `1` leads to the state `(0, 0)`,
and decision `2` leads from the state `t` to `(max t₁ t₂, max t₁ t₂)`. -/
noncomputable def maintenanceCounterexample (x : ℕ) (t : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  if x < 2 then Measure.dirac 0 else Measure.dirac (max t.1 t.2, max t.1 t.2)

/-- The mass that a point mass gives to a measurable set. -/
theorem maintenance_dirac_real {E : Type*} [MeasurableSpace E] {S : Set E} (hS : MeasurableSet S)
    (a : E) : (Measure.dirac a).real S = S.indicator (fun _ => (1 : ℝ)) a := by
  rw [measureReal_def, Measure.dirac_apply' _ hS]
  by_cases h : a ∈ S <;> simp [h]

/-- The distributions of the counterexample are not stochastically supermodular. -/
theorem maintenanceCounterexample_not_supermodular :
    ¬ StochSupermodularOn (fun p : ℕ × (ℝ × ℝ) => maintenanceCounterexample p.1 p.2)
      (Set.Icc 1 2 ×ˢ Set.univ) := by
  intro H
  have hU : IsUpperSet {w : ℝ × ℝ | 1 ≤ w.1} := fun a b hab ha => le_trans ha hab.1
  have hUm : MeasurableSet {w : ℝ × ℝ | 1 ≤ w.1} :=
    measurableSet_le measurable_const measurable_fst
  have hval : ∀ t : ℝ × ℝ, (maintenanceCounterexample 2 t).real {w : ℝ × ℝ | 1 ≤ w.1} =
      {w : ℝ × ℝ | 1 ≤ w.1}.indicator (fun _ => (1 : ℝ)) (max t.1 t.2, max t.1 t.2) := fun t => by
    rw [maintenanceCounterexample, ite_eq_right (lt_irrefl 2), maintenance_dirac_real hUm]
  have h0 : ({w : ℝ × ℝ | 1 ≤ w.1}.indicator (fun _ => (1 : ℝ)) (0, 0)) = 0 :=
    Set.indicator_of_notMem (by norm_num) _
  have h1 : ({w : ℝ × ℝ | 1 ≤ w.1}.indicator (fun _ => (1 : ℝ)) (1, 1)) = 1 :=
    Set.indicator_of_mem (by norm_num) _
  have hS := H hU hUm (x := (2, (1, 0))) ⟨by simp, trivial⟩ (y := (2, (0, 1))) ⟨by simp, trivial⟩
  have e1 : ((2, (1, 0)) : ℕ × (ℝ × ℝ)) ⊔ (2, (0, 1)) = (2, (1, 1)) := by simp
  have e2 : ((2, (1, 0)) : ℕ × (ℝ × ℝ)) ⊓ (2, (0, 1)) = (2, (0, 0)) := by simp
  rw [e1, e2] at hS
  dsimp only at hS
  rw [hval, hval, hval, hval] at hS
  simp only [max_self, max_eq_left (zero_le_one' ℝ), max_eq_right (zero_le_one' ℝ)] at hS
  rw [h0, h1] at hS
  norm_num at hS

/-- **Example 3.9.5**, the case `m > 1` (Topkis, p. 169): with two-dimensional states, `h = 2` and
the distributions `maintenanceCounterexample`, the distribution of the next state does not depend on
the state for decision `1` and is stochastically increasing in the state for decision `2`, but it is
not stochastically supermodular in the decision and the state. Also the return `max t₁ t₂` satisfies
the assumptions on returns, but it is not supermodular. -/
theorem example_3_9_5_not_supermodular :
    (∀ s t, maintenanceCounterexample 1 s = maintenanceCounterexample 1 t) ∧
      StochIncreasingOn (maintenanceCounterexample 2) Set.univ ∧
      ¬ StochSupermodularOn (fun p : ℕ × (ℝ × ℝ) => maintenanceCounterexample p.1 p.2)
        (Set.Icc 1 2 ×ˢ Set.univ) ∧
      Monotone (fun t : ℝ × ℝ => max t.1 t.2) ∧
      ¬ SupermodularOn (fun p : ℕ × (ℝ × ℝ) => max p.2.1 p.2.2) (Set.Icc 1 2 ×ˢ Set.univ) := by
  have hmax : Monotone fun t : ℝ × ℝ => max t.1 t.2 := fun a b hab => max_le_max hab.1 hab.2
  refine ⟨fun s t => ?_, fun S hS hSm s _ t _ hst => ?_,
    maintenanceCounterexample_not_supermodular, hmax, fun H => ?_⟩
  · rw [maintenanceCounterexample, maintenanceCounterexample, ite_eq_left one_lt_two,
      ite_eq_left one_lt_two]
  · have hval : ∀ r : ℝ × ℝ, (maintenanceCounterexample 2 r).real S =
        S.indicator (fun _ => (1 : ℝ)) (max r.1 r.2, max r.1 r.2) := fun r => by
      rw [maintenanceCounterexample, ite_eq_right (lt_irrefl 2), maintenance_dirac_real hSm]
    dsimp only
    rw [hval, hval]
    by_cases hs : (max s.1 s.2, max s.1 s.2) ∈ S
    · have ht : (max t.1 t.2, max t.1 t.2) ∈ S := hS ⟨hmax hst, hmax hst⟩ hs
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem hs]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · have h1 := H (x := (2, (1, 0))) (by simp) (y := (2, (0, 1))) (by simp)
    norm_num at h1

/-- A two-state maintenance problem: the states are `0` (failed) and `1` (working). In state `0` the
system must be replaced (decision `1`), which gives a working system. In state `1` the firm may also
do nothing (decision `2`), and the system then works in the next period with probability `1/2`. The
return is `x t / 2`. -/
noncomputable def maintenanceExample : DecisionModel ℕ ℝ where
  states _ := {0, 1}
  decisions _ t := if t = 0 then {1} else {1, 2}
  ret _ x t := x * t / 2
  trans _ x t := if x < 2 then Measure.dirac 1 else
    if t = 0 then Measure.dirac 0 else bernoulliLaw (1 / 2)
  γ := 1 / 2

/-- **An instance of Example 3.9.5**: the data `maintenanceExample` satisfy all assumptions, for
each number of periods. -/
theorem example_3_9_5_instance (k : ℕ) : IsRegular maintenanceExample k ∧
    MeasurableValues maintenanceExample k ∧ MaintenanceModel maintenanceExample 2 k := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hb := bernoulliLaw_isProbabilityMeasure hhalf
  refine ⟨⟨?_, fun i _ _ => ?_, ?_, ?_, fun i _ _ => ⟨1, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · norm_num [maintenanceExample]
  · exact (Set.toFinite ({0, 1} : Set ℝ)).measurableSet
  · rintro i _ _ t (rfl | rfl) <;> simp [maintenanceExample]
  · rintro i _ _ t (rfl | rfl) <;> simp [maintenanceExample]
  · rintro ⟨x, t⟩ ⟨ht | ht, hx⟩ <;> obtain rfl : t = _ := ht
    · norm_num [maintenanceExample]
    · simp only [maintenanceExample, one_ne_zero, ↓reduceIte] at hx
      rcases hx with rfl | hx
      · norm_num [maintenanceExample, abs_of_pos]
      · obtain rfl : x = 2 := hx
        norm_num [maintenanceExample]
  · rintro i _ _ ⟨x, t⟩ -
    simp only [maintenanceExample]
    split_ifs <;> infer_instance
  · rintro i _ _ ⟨x, t⟩ -
    simp only [maintenanceExample]
    split_ifs
    · simp
    · simp
    · simp [bernoulliLaw]
  · intro n i _ _
    have : Finite (maintenanceExample.states i) := (Set.toFinite ({0, 1} : Set ℝ)).to_subtype
    exact measurable_of_finite _
  · refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro i _ _ t (rfl | rfl) x hx <;>
        simp only [maintenanceExample, one_ne_zero, ↓reduceIte] at hx
      · obtain rfl : x = 1 := hx
        simp
      · rcases hx with rfl | hx
        · simp
        · obtain rfl : x = 2 := hx
          simp
    · rintro i _ _ s (rfl | rfl) t (rfl | rfl) hst x hx y hy <;>
        simp only [maintenanceExample, one_ne_zero, ↓reduceIte, Set.mem_singleton_iff,
          Set.mem_insert_iff] at hx hy ⊢
      · subst hx hy
        simp
      · rcases hy with rfl | rfl <;> subst hx <;> simp
      · norm_num at hst
      · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
    · rintro i _ _ s (rfl | rfl) t (rfl | rfl) hst x hx <;>
        simp only [maintenanceExample, one_ne_zero, ↓reduceIte, Set.mem_singleton_iff,
          Set.mem_insert_iff] at hx ⊢
      · exact hx
      · exact .inl hx
      · norm_num at hst
      · exact hx
    · intro i _ _ x hx s _ t _
      simp only [maintenanceExample, hx, ↓reduceIte]
    · rintro i _ _ S - - s ⟨hs | hs, hsx⟩ t ⟨ht | ht, htx⟩ hst <;> obtain rfl : s = _ := hs <;>
        obtain rfl : t = _ := ht
      · exact le_rfl
      · simp [maintenanceExample] at hsx
      · norm_num at hst
      · exact le_rfl
    · intro i _ _ x s _ t _ hst
      simp only [maintenanceExample]
      have := mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg (α := ℝ) x)
      linarith
    · intro i _ _ s _ t _ hst x _ y _ hxy
      simp only [maintenanceExample]
      have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hxy) (sub_nonneg.2 hst)
      linarith

end Topkis.DynamicStochastic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Myopic decisions (Topkis, Subsection 3.8.1, pp. 152-155)

A firm chooses `x_i ∈ X_i` in the periods `i = 1, …, m`. The decision in period `i ≥ 2` must be at
least the realization of a random lower bound `z_i(x_{i-1})`, and the decision in period `1` at
least `z_1`. The present value is `∑ α_i f_i(x_i)`.

* `MyopicModel`: the data. A random lower bound is a function `z i x ω` of the previous decision and
  of a random element `ω`.
* `IsFeasiblePath`: feasibility of a sequence of decisions for given realizations `ω`.
* `IsMyopicPath`: each decision maximizes the profit of its own period over `X_i`.
* `IsDynamicMyopicPath`: the dynamic definition of p. 154, in which the lower bound is a constraint
  in each single-period problem.
* `MyopicConditions`: the hypotheses of Theorem 3.8.1 apart from the regularity conditions.
* `theorem_3_8_1_finite`, `theorem_3_8_1_compact`: **Theorem 3.8.1**, realization by realization.
  The module `MyopicRecursion` has the statements in expectation and for the dynamic program.
-/

namespace Topkis.DynamicStochastic

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- The data of the problem of Subsection 3.8.1 (Topkis, p. 152): the sets `X_i` of decisions, the
profits `f_i(x)`, the discount factors `α_i`, the initial lower bound `z_1`, and the lower bounds
`z_i(x, ω)` in period `i` after the decision `x` in period `i - 1` and the random event `ω`. -/
structure MyopicModel (α Ω : Type*) where
  X : ℕ → Set α
  f : α → ℕ → ℝ
  disc : ℕ → ℝ
  z₁ : α
  z : ℕ → α → Ω → α

variable {α Ω : Type*}

/-- The set of pairs `(x, i)` of a decision and a period with `x ∈ X_i` (Topkis, p. 154). -/
def MyopicModel.graph (M : MyopicModel α Ω) (m : ℕ) : Set (α × ℕ) :=
  {p | p.2 ∈ Set.Icc 1 m ∧ p.1 ∈ M.X p.2}

/-- The set of myopic decisions in period `i`: the maximizers of `f_i` on `X_i` (p. 153). -/
abbrev MyopicModel.myopic (M : MyopicModel α Ω) (i : ℕ) : Set α :=
  optimalSolutions M.f M.X i

variable (M : MyopicModel α Ω) (m : ℕ)

/-- A sequence of decisions is **feasible** for the realizations `ω` (Topkis, pp. 152-153). -/
structure IsFeasiblePath [LE α] (ω : ℕ → Ω) (x : ℕ → α) : Prop where
  mem : ∀ i ∈ Set.Icc 1 m, x i ∈ M.X i
  initial : M.z₁ ≤ x 1
  lower : ∀ i, 1 ≤ i → i < m → M.z (i + 1) (x i) (ω (i + 1)) ≤ x (i + 1)

/-- The present value of a sequence of decisions (Topkis, p. 153). -/
noncomputable def MyopicModel.profit (M : MyopicModel α Ω) (m : ℕ) (x : ℕ → α) : ℝ :=
  ∑ i ∈ Finset.Icc 1 m, M.disc i * M.f (x i) i

/-- A sequence of decisions is **optimal** for the realizations `ω`: it is feasible, and no feasible
sequence has a greater present value. -/
def IsOptimalPath [LE α] (M : MyopicModel α Ω) (m : ℕ) (ω : ℕ → Ω) (x : ℕ → α) : Prop :=
  IsFeasiblePath M m ω x ∧ ∀ y, IsFeasiblePath M m ω y → M.profit m y ≤ M.profit m x

/-- A sequence of **myopic** decisions (Topkis, p. 153). -/
def IsMyopicPath (M : MyopicModel α Ω) (m : ℕ) (x : ℕ → α) : Prop :=
  ∀ i ∈ Set.Icc 1 m, x i ∈ M.myopic i

/-- A sequence of myopic decisions under the **dynamic definition** (Topkis, p. 154): in each period
the profit of that period is maximized subject to the lower bound that results from the previous
decision. -/
structure IsDynamicMyopicPath [Preorder α] (ω : ℕ → Ω) (x : ℕ → α) : Prop where
  first : x 1 ∈ argmaxOn (fun y => M.f y 1) (M.X 1 ∩ Set.Ici M.z₁)
  next : ∀ i, 1 ≤ i → i < m →
    x (i + 1) ∈ argmaxOn (fun y => M.f y (i + 1))
      (M.X (i + 1) ∩ Set.Ici (M.z (i + 1) (x i) (ω (i + 1))))

/-! ### Myopic decisions are optimal when they are feasible -/

/-- No sequence of decisions in the sets `X_i` has a greater present value than a myopic one. -/
theorem myopic_profit_le {M : MyopicModel α Ω} {m : ℕ} (hd : ∀ i ∈ Set.Icc 1 m, 0 ≤ M.disc i)
    {x y : ℕ → α} (hx : IsMyopicPath M m x) (hy : ∀ i ∈ Set.Icc 1 m, y i ∈ M.X i) :
    M.profit m y ≤ M.profit m x :=
  Finset.sum_le_sum fun i hi => by
    have hi' : i ∈ Set.Icc 1 m := Finset.mem_Icc.1 hi
    exact mul_le_mul_of_nonneg_left ((hx i hi').2 _ (hy i hi')) (hd i hi')

/-- **Myopic decisions are optimal if and only if they are feasible** (Topkis, p. 153): the
conditions are `z_1 ≤ x_1` and `z_i(x_{i-1}) ≤ x_i`. -/
theorem claim_3_8_myopic_optimal_iff [LE α] {M : MyopicModel α Ω} {m : ℕ}
    (hd : ∀ i ∈ Set.Icc 1 m, 0 ≤ M.disc i) {ω : ℕ → Ω} {x : ℕ → α} (hx : IsMyopicPath M m x) :
    IsOptimalPath M m ω x ↔
      M.z₁ ≤ x 1 ∧ ∀ i, 1 ≤ i → i < m → M.z (i + 1) (x i) (ω (i + 1)) ≤ x (i + 1) :=
  ⟨fun h => ⟨h.1.initial, h.1.lower⟩, fun h => ⟨⟨fun i hi => (hx i hi).1, h.1, h.2⟩,
    fun _ hy => myopic_profit_le hd hx hy.mem⟩⟩

/-- **Sufficient conditions for feasibility** (Topkis, p. 153): the condition that some myopic
decision satisfies the lower bound holds if the lower bound is at most the previous decision and
some myopic decision is at least the previous decision. The latter holds if the set of myopic
decisions is increasing from period to period and nonempty. -/
theorem claim_3_8_sufficient [Lattice α] {M : MyopicModel α Ω} {m i : ℕ} (h1 : 1 ≤ i) (h2 : i < m)
    {x : α} (hx : x ∈ M.myopic i) {ω : Ω} (hz : M.z (i + 1) x ω ≤ x) :
    ((Set.Ici x ∩ M.myopic (i + 1)).Nonempty →
      (Set.Ici (M.z (i + 1) x ω) ∩ M.myopic (i + 1)).Nonempty) ∧
    (IncreasingCorrOn M.myopic (Set.Icc 1 m) → (M.myopic (i + 1)).Nonempty →
      (Set.Ici x ∩ M.myopic (i + 1)).Nonempty) := by
  refine ⟨fun ⟨y, hy, hy'⟩ => ⟨y, hz.trans hy, hy'⟩, fun hinc ⟨y, hy⟩ => ?_⟩
  exact ⟨x ⊔ y, le_sup_left,
    (hinc ⟨h1, h2.le⟩ ⟨by omega, h2⟩ (Nat.le_succ i) hx hy).2⟩

/-- **The assumption on the sets of decisions** (Topkis, p. 154): that `X_i` is increasing in `i`
and nonempty is equivalent to the set of pairs `(x, i)` being a sublattice and each `X_i` being
nonempty. -/
theorem claim_3_8_graph_sublattice [Lattice α] {M : MyopicModel α Ω} {m : ℕ}
    (hne : ∀ i ∈ Set.Icc 1 m, (M.X i).Nonempty) :
    IncreasingCorrOn M.X (Set.Icc 1 m) ↔ IsSublattice (M.graph m) := by
  constructor
  · intro h
    have key : ∀ (x y : α) (i j : ℕ), (x, i) ∈ M.graph m → (y, j) ∈ M.graph m → i ≤ j →
        (x ⊓ y, i) ∈ M.graph m ∧ (x ⊔ y, j) ∈ M.graph m := fun x y i j hx hy hij =>
      ⟨⟨hx.1, (h hx.1 hy.1 hij hx.2 hy.2).1⟩, ⟨hy.1, (h hx.1 hy.1 hij hx.2 hy.2).2⟩⟩
    constructor
    · rintro ⟨x, i⟩ hx ⟨y, j⟩ hy
      rcases le_total i j with hij | hij
      · rw [Prod.mk_sup_mk, sup_eq_right.2 hij]
        exact (key x y i j hx hy hij).2
      · rw [Prod.mk_sup_mk, sup_eq_left.2 hij, sup_comm]
        exact (key y x j i hy hx hij).2
    · rintro ⟨x, i⟩ hx ⟨y, j⟩ hy
      rcases le_total i j with hij | hij
      · rw [Prod.mk_inf_mk, inf_eq_left.2 hij]
        exact (key x y i j hx hy hij).1
      · rw [Prod.mk_inf_mk, inf_eq_right.2 hij, inf_comm]
        exact (key y x j i hy hx hij).1
  · intro h i hi j hj hij x hx y hy
    have h1 := theorem_2_4_5_a h (show i ∈ {t | (sectionAt (M.graph m) t).Nonempty} from
      (hne i hi).imp fun _ h => ⟨hi, h⟩) (show j ∈ {t | (sectionAt (M.graph m) t).Nonempty} from
      (hne j hj).imp fun _ h => ⟨hj, h⟩) hij (a := x) ⟨hi, hx⟩ (b := y) ⟨hj, hy⟩
    exact ⟨h1.1.2, h1.2.2⟩

/-! ### Theorem 3.8.1 -/

/-- The hypotheses of **Theorem 3.8.1** (Topkis, p. 154) apart from the regularity conditions: some
myopic decision in period `1` satisfies the initial lower bound, the lower bound in period `i + 1`
is never above the decision in period `i`, the sets `X_i` are increasing in `i`, and the profit is
supermodular in the decision and the period. -/
structure MyopicConditions [Lattice α] (M : MyopicModel α Ω) (m : ℕ) : Prop where
  periods : 1 ≤ m
  disc_nonneg : ∀ i ∈ Set.Icc 1 m, 0 ≤ M.disc i
  initial : (Set.Ici M.z₁ ∩ M.myopic 1).Nonempty
  lower : ∀ i, 1 ≤ i → i < m → ∀ x ∈ M.X i, ∀ ω, M.z (i + 1) x ω ≤ x
  nonempty : ∀ i ∈ Set.Icc 1 m, (M.X i).Nonempty
  increasing : IncreasingCorrOn M.X (Set.Icc 1 m)
  supermodular : SupermodularOn (fun p : α × ℕ => M.f p.1 p.2) (M.graph m)

/-- The sets of myopic decisions are increasing in the period (Theorem 2.8.2). -/
theorem myopic_increasing_solvable [Lattice α] {M : MyopicModel α Ω} {m : ℕ}
    (h : MyopicConditions M m) :
    IncreasingCorrOn M.myopic (solvableSet M.f M.X (Set.Icc 1 m)) := by
  have hsec : ∀ i ∈ Set.Icc 1 m, sectionAt (M.graph m) i = M.X i := fun i hi =>
    Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
  intro i hi j hj hij
  have h3 := theorem_2_8_2 ((claim_3_8_graph_sublattice h.nonempty).1 h.increasing) h.supermodular
    (show (optimalSolutions M.f (sectionAt (M.graph m)) i).Nonempty by
      rw [optimalSolutions, hsec i hi.1]
      exact hi.2)
    (show (optimalSolutions M.f (sectionAt (M.graph m)) j).Nonempty by
      rw [optimalSolutions, hsec j hj.1]
      exact hj.2) hij
  rwa [optimalSolutions, optimalSolutions, hsec i hi.1, hsec j hj.1] at h3

/-- **Greatest and least myopic decisions**, finite case (Topkis, p. 154, proof of Theorem 3.8.1):
they exist in each period and are increasing in the period. -/
theorem myopic_extremes_finite [Lattice α] {M : MyopicModel α Ω} {m : ℕ}
    (h : MyopicConditions M m) (hfin : ∀ i ∈ Set.Icc 1 m, (M.X i).Finite) :
    IncreasingExtremes M.myopic (Set.Icc 1 m) :=
  extremes_of_finite (myopic_increasing_solvable h) h.nonempty hfin

/-- **Greatest and least myopic decisions**, compact case (Topkis, p. 154, proof of Theorem 3.8.1):
they exist in each period and are increasing in the period. -/
theorem myopic_extremes_compact [Lattice α] [TopologicalSpace α] [ClosedIciTopology α]
    [ClosedIicTopology α] {M : MyopicModel α Ω} {m : ℕ} (h : MyopicConditions M m)
    (hc : ∀ i ∈ Set.Icc 1 m, IsCompact (M.X i))
    (husc : ∀ i ∈ Set.Icc 1 m, UpperSemicontinuousOn (fun x => M.f x i) (M.X i)) :
    IncreasingExtremes M.myopic (Set.Icc 1 m) :=
  extremes_of_compact (myopic_increasing_solvable h) h.nonempty hc husc

/-- The sets of myopic decisions are increasing in the period when each is nonempty. -/
theorem myopic_increasing [Lattice α] {M : MyopicModel α Ω} {m : ℕ} (h : MyopicConditions M m)
    (hE : IncreasingExtremes M.myopic (Set.Icc 1 m)) :
    IncreasingCorrOn M.myopic (Set.Icc 1 m) :=
  fun _ hi _ hj hij =>
    myopic_increasing_solvable h ⟨hi, hE.nonempty _ hi⟩ ⟨hj, hE.nonempty _ hj⟩ hij

/-- A myopic sequence that is increasing over time and satisfies the initial lower bound is optimal
for all realizations of the lower bounds. -/
theorem myopic_monotone_optimal [Lattice α] {M : MyopicModel α Ω} {m : ℕ}
    (h : MyopicConditions M m) {x : ℕ → α} (hx : IsMyopicPath M m x)
    (hmono : ∀ i, 1 ≤ i → i < m → x i ≤ x (i + 1)) (h1 : M.z₁ ≤ x 1) (ω : ℕ → Ω) :
    IsOptimalPath M m ω x :=
  (claim_3_8_myopic_optimal_iff h.disc_nonneg hx).2 ⟨h1, fun i hi1 hi2 =>
    (h.lower i hi1 hi2 _ (hx i ⟨hi1, hi2.le⟩).1 _).trans (hmono i hi1 hi2)⟩

/-- **Theorem 3.8.1** given that greatest myopic decisions exist and increase with the period: the
sequence of greatest myopic decisions is optimal for all realizations of the lower bounds. -/
theorem myopic_greatest_optimal [Lattice α] {M : MyopicModel α Ω} {m : ℕ}
    (h : MyopicConditions M m) (hE : IncreasingExtremes M.myopic (Set.Icc 1 m)) {x : ℕ → α}
    (hx : ∀ i ∈ Set.Icc 1 m, IsGreatest (M.myopic i) (x i)) (ω : ℕ → Ω) :
    IsOptimalPath M m ω x := by
  obtain ⟨y, hy1, hy2⟩ := h.initial
  exact myopic_monotone_optimal h (fun i hi => (hx i hi).1) (fun i h1 h2 =>
    hE.monotone_greatest x hx ⟨h1, h2.le⟩ ⟨by omega, h2⟩ (Nat.le_succ i))
    (le_trans hy1 ((hx 1 ⟨le_rfl, h.periods⟩).2 hy2)) ω

/-- A sequence of greatest myopic decisions. -/
theorem exists_greatest_path [Lattice α] {M : MyopicModel α Ω} {m : ℕ}
    (hE : IncreasingExtremes M.myopic (Set.Icc 1 m)) :
    ∃ x : ℕ → α, ∀ i ∈ Set.Icc 1 m, IsGreatest (M.myopic i) (x i) := by
  have : Nonempty α := ⟨M.z₁⟩
  have h1 : ∀ i, ∃ x, i ∈ Set.Icc 1 m → IsGreatest (M.myopic i) x := fun i => by
    by_cases hi : i ∈ Set.Icc 1 m
    · exact (hE.exists_isGreatest i hi).imp fun _ h _ => h
    · exact ⟨M.z₁, fun h => (hi h).elim⟩
  choose x hx using h1
  exact ⟨x, hx⟩

/-- **Theorem 3.8.1**, finite case (Topkis, p. 154): if the sets `X_i` are finite, a greatest myopic
decision exists for each period, and these decisions are increasing in the period and optimal for
all realizations of the lower bounds. -/
theorem theorem_3_8_1_finite [Lattice α] {M : MyopicModel α Ω} {m : ℕ} (h : MyopicConditions M m)
    (hfin : ∀ i ∈ Set.Icc 1 m, (M.X i).Finite) :
    ∃ x : ℕ → α, (∀ i ∈ Set.Icc 1 m, IsGreatest (M.myopic i) (x i)) ∧
      MonotoneOn x (Set.Icc 1 m) ∧ ∀ ω, IsOptimalPath M m ω x := by
  have hE := myopic_extremes_finite h hfin
  obtain ⟨x, hx⟩ := exists_greatest_path hE
  exact ⟨x, hx, hE.monotone_greatest x hx, myopic_greatest_optimal h hE hx⟩

/-- **Theorem 3.8.1**, compact case (Topkis, p. 154): if the sets `X_i` are compact, as in `ℝⁿ`, and
each profit is upper semicontinuous on `X_i`, a greatest myopic decision exists for each period, and
these decisions are increasing in the period and optimal for all realizations of the lower
bounds. -/
theorem theorem_3_8_1_compact [Lattice α] [TopologicalSpace α] [ClosedIciTopology α]
    [ClosedIicTopology α] {M : MyopicModel α Ω} {m : ℕ} (h : MyopicConditions M m)
    (hc : ∀ i ∈ Set.Icc 1 m, IsCompact (M.X i))
    (husc : ∀ i ∈ Set.Icc 1 m, UpperSemicontinuousOn (fun x => M.f x i) (M.X i)) :
    ∃ x : ℕ → α, (∀ i ∈ Set.Icc 1 m, IsGreatest (M.myopic i) (x i)) ∧
      MonotoneOn x (Set.Icc 1 m) ∧ ∀ ω, IsOptimalPath M m ω x := by
  have hE := myopic_extremes_compact h hc husc
  obtain ⟨x, hx⟩ := exists_greatest_path hE
  exact ⟨x, hx, hE.monotone_greatest x hx, myopic_greatest_optimal h hE hx⟩

/-! ### The text after Theorem 3.8.1 -/

/-- **Least myopic decisions** (Topkis, p. 154): if the least myopic decision of period `1`
satisfies the initial lower bound, the least myopic decisions of all periods are optimal. -/
theorem claim_3_8_least_optimal [Lattice α] {M : MyopicModel α Ω} {m : ℕ}
    (h : MyopicConditions M m) (hE : IncreasingExtremes M.myopic (Set.Icc 1 m)) {x : ℕ → α}
    (hx : ∀ i ∈ Set.Icc 1 m, IsLeast (M.myopic i) (x i)) (h1 : M.z₁ ≤ x 1) (ω : ℕ → Ω) :
    IsOptimalPath M m ω x :=
  myopic_monotone_optimal h (fun i hi => (hx i hi).1) (fun i h1 h2 =>
    hE.monotone_least x hx ⟨h1, h2.le⟩ ⟨by omega, h2⟩ (Nat.le_succ i)) h1 ω

/-- **The dynamic definition** (Topkis, p. 154): myopic decisions in the dynamic sense are feasible,
and if they are also myopic in the first sense they are optimal. -/
theorem claim_3_8_dynamic_feasible [Preorder α] {M : MyopicModel α Ω} {m : ℕ} {ω : ℕ → Ω}
    {x : ℕ → α} (hx : IsDynamicMyopicPath M m ω x) : IsFeasiblePath M m ω x ∧
      ((∀ i ∈ Set.Icc 1 m, 0 ≤ M.disc i) → IsMyopicPath M m x → IsOptimalPath M m ω x) := by
  have hf : IsFeasiblePath M m ω x := by
    refine ⟨fun i hi => ?_, hx.first.1.2, fun i h1 h2 => (hx.next i h1 h2).1.2⟩
    obtain ⟨h1, h2⟩ := hi
    rcases h1.eq_or_lt with rfl | h1
    · exact hx.first.1.1
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact (hx.next j (by omega) (by omega)).1.1
  exact ⟨hf, fun hd hm => ⟨hf, fun y hy => myopic_profit_le hd hm hy.mem⟩⟩

/-- A maximizer over a smaller set that contains a maximizer over the larger set is a maximizer over
the larger set. -/
theorem myopic_argmax_of_inter {f : α → ℝ} {S C : Set α} {x y : α} (hx : x ∈ argmaxOn f (S ∩ C))
    (hy : y ∈ argmaxOn f S) (hyC : y ∈ C) : x ∈ argmaxOn f S :=
  ⟨hx.1.1, fun w hw => (hy.2 w hw).trans (hx.2 y ⟨hy.1, hyC⟩)⟩

/-- **Theorem 3.8.1 with the dynamic definition** (Topkis, p. 155), in a strong form: under the
hypotheses of Theorem 3.8.1 each sequence of decisions that is myopic in the dynamic sense is myopic
in the first sense and optimal. -/
theorem claim_3_8_dynamic_optimal [Lattice α] {M : MyopicModel α Ω} {m : ℕ}
    (h : MyopicConditions M m) (hE : IncreasingExtremes M.myopic (Set.Icc 1 m)) {ω : ℕ → Ω}
    {x : ℕ → α} (hx : IsDynamicMyopicPath M m ω x) :
    IsMyopicPath M m x ∧ IsOptimalPath M m ω x := by
  have key : ∀ n, n + 1 ≤ m → x (n + 1) ∈ M.myopic (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨y, hy1, hy2⟩ := h.initial
      exact myopic_argmax_of_inter hx.first hy2 hy1
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      obtain ⟨y, hy⟩ := hE.nonempty (n + 1 + 1) ⟨by omega, hn⟩
      have h2 := (myopic_increasing h hE (s := n + 1) ⟨by omega, by omega⟩ (t := n + 1 + 1)
        ⟨by omega, hn⟩ (Nat.le_succ _) h1 hy).2
      exact myopic_argmax_of_inter (hx.next (n + 1) (by omega) (by omega)) h2
        ((h.lower (n + 1) (by omega) (by omega) _ h1.1 _).trans le_sup_left)
  have hm : IsMyopicPath M m x := fun i hi => by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by have := hi.1; omega⟩
    exact key j hi.2
  exact ⟨hm, (claim_3_8_dynamic_feasible hx).2 h.disc_nonneg hm⟩

/-- **Theorem 3.8.1 with the dynamic definition** (Topkis, p. 155), existence: the greatest myopic
decisions are myopic in the dynamic sense for all realizations, and they are at least as great as
each sequence that is myopic in the dynamic sense. -/
theorem claim_3_8_dynamic_greatest [Lattice α] {M : MyopicModel α Ω} {m : ℕ}
    (h : MyopicConditions M m) (hE : IncreasingExtremes M.myopic (Set.Icc 1 m)) {x : ℕ → α}
    (hx : ∀ i ∈ Set.Icc 1 m, IsGreatest (M.myopic i) (x i)) (ω : ℕ → Ω) :
    IsDynamicMyopicPath M m ω x ∧
      ∀ y, IsDynamicMyopicPath M m ω y → ∀ i ∈ Set.Icc 1 m, y i ≤ x i := by
  have ho := (myopic_greatest_optimal h hE hx ω).1
  refine ⟨⟨⟨⟨ho.mem 1 ⟨le_rfl, h.periods⟩, ho.initial⟩, fun y hy =>
    (hx 1 ⟨le_rfl, h.periods⟩).1.2 y hy.1⟩, fun i h1 h2 => ?_⟩, fun y hy i hi =>
    (hx i hi).2 ((claim_3_8_dynamic_optimal h hE hy).1 i hi)⟩
  exact ⟨⟨ho.mem _ ⟨by omega, h2⟩, ho.lower i h1 h2⟩, fun y hy =>
    (hx (i + 1) ⟨by omega, h2⟩).1.2 y hy.1⟩

/-- **Information needed in period 1** (Topkis, p. 155): each myopic decision `y` in period `1` with
`z_1 ≤ y`, which is found from `z_1`, `X_1` and `f_1` alone, is the first decision of a sequence
that is optimal for the problem with `m` periods, for all realizations of the lower bounds. -/
theorem claim_3_8_first_period [Lattice α] {M : MyopicModel α Ω} {m : ℕ}
    (h : MyopicConditions M m) (hE : IncreasingExtremes M.myopic (Set.Icc 1 m)) {y : α}
    (hy : y ∈ M.myopic 1) (hz : M.z₁ ≤ y) :
    ∃ x : ℕ → α, x 1 = y ∧ IsMyopicPath M m x ∧ ∀ ω, IsOptimalPath M m ω x := by
  obtain ⟨g, hg⟩ := exists_greatest_path hE
  -- continue with the greatest myopic decisions
  have hle : y ≤ g 1 := (hg 1 ⟨le_rfl, h.periods⟩).2 hy
  let x : ℕ → α := fun i => if i = 1 then y else g i
  have hx1 : x 1 = y := by simp only [x, ↓reduceIte]
  have hx : ∀ i, i ≠ 1 → x i = g i := fun i hi => by simp only [x, hi, ↓reduceIte]
  have hm : IsMyopicPath M m x := fun i hi => by
    by_cases h1 : i = 1
    · rw [h1, hx1]
      exact hy
    · rw [hx i h1]
      exact (hg i hi).1
  refine ⟨x, hx1, hm, myopic_monotone_optimal h hm (fun i h1 h2 => ?_) (hx1 ▸ hz)⟩
  have hs := hE.monotone_greatest g hg ⟨h1, h2.le⟩ ⟨by omega, h2⟩ (Nat.le_succ i)
  rw [hx (i + 1) (by omega)]
  by_cases h3 : i = 1
  · subst h3
    rw [hx1]
    exact hle.trans hs
  · rw [hx i h3]
    exact hs

/-! ### Examples -/

/-- **Why the discount factors are explicit** (Topkis, p. 152): that `f_i(x)` is supermodular in
`(x, i)` does not imply that `α_i f_i(x)` is, for discount factors `α_i ≥ 0`. -/
theorem claim_3_8_discount_not_supermodular : ∃ (f : ℝ × ℕ → ℝ) (a : ℕ → ℝ), (∀ i, 0 ≤ a i) ∧
    SupermodularOn f Set.univ ∧ ¬ SupermodularOn (fun p => a p.2 * f p) Set.univ := by
  refine ⟨fun p => p.1, fun i => if i = 0 then 1 else 0, fun i => ?_, fun p _ q _ => ?_,
    fun h => ?_⟩
  · dsimp only
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  · exact (max_add_min p.1 q.1).ge
  · have h1 := h (x := (1, 0)) trivial (y := (0, 1)) trivial
    norm_num at h1

/-- Data with two decisions `0, 1` in each period, no profit, the initial lower bound `a`, and the
lower bound `z_i(x) = x`. -/
def idleModel (a : ℝ) : MyopicModel ℝ Unit where
  X _ := {0, 1}
  f _ _ := 0
  disc _ := 1
  z₁ := a
  z _ x _ := x

/-- Each decision is myopic in `idleModel`. -/
theorem idleModel_myopic (a : ℝ) (i : ℕ) : (idleModel a).myopic i = {0, 1} :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun _ _ => le_rfl⟩⟩

/-- The hypotheses of Theorem 3.8.1 hold for `idleModel a` with `a ≤ 1` and two periods. -/
theorem idleModel_conditions {a : ℝ} (ha : a ≤ 1) : MyopicConditions (idleModel a) 2 where
  periods := one_le_two
  disc_nonneg _ _ := zero_le_one
  initial := ⟨1, ha, by simp [idleModel_myopic]⟩
  lower _ _ _ _ _ _ := le_rfl
  nonempty _ _ := ⟨0, .inl rfl⟩
  increasing := by
    rintro i _ j _ _ x (rfl | rfl) y (rfl | rfl) <;> simp [idleModel]
  supermodular _ _ _ _ := le_rfl

/-- **Least myopic decisions may not be optimal** (Topkis, p. 154): under the hypotheses of Theorem
3.8.1 the initial lower bound can make them infeasible. -/
theorem claim_3_8_least_may_fail : ∃ M : MyopicModel ℝ Unit, MyopicConditions M 2 ∧
    (∀ i ∈ Set.Icc 1 2, (M.X i).Finite) ∧ (∀ i ∈ Set.Icc 1 2, IsLeast (M.myopic i) 0) ∧
      ∀ ω, ¬ IsFeasiblePath M 2 ω fun _ => 0 := by
  refine ⟨idleModel 1, idleModel_conditions le_rfl, fun _ _ => Set.toFinite ({0, 1} : Set ℝ),
    fun i _ => ?_, fun ω h => absurd h.initial (by norm_num [idleModel])⟩
  rw [idleModel_myopic]
  refine ⟨.inl rfl, ?_⟩
  rintro x (rfl | rfl) <;> norm_num

/-- **Myopic decisions in the first sense may be infeasible although feasible myopic decisions
exist** (Topkis, p. 155), under the hypotheses of Theorem 3.8.1. -/
theorem claim_3_8_myopic_may_be_infeasible : ∃ M : MyopicModel ℝ Unit, MyopicConditions M 2 ∧
    (∃ x, IsMyopicPath M 2 x ∧ ∀ ω, IsFeasiblePath M 2 ω x) ∧
      ∃ x, IsMyopicPath M 2 x ∧ ∀ ω, ¬ IsFeasiblePath M 2 ω x := by
  refine ⟨idleModel 0, idleModel_conditions zero_le_one, ⟨fun _ => 0, fun i _ => ?_, fun ω =>
    ⟨fun i _ => .inl rfl, le_rfl, fun i _ _ => le_rfl⟩⟩, fun i => if i = 1 then 1 else 0,
    fun i _ => ?_, fun ω h => ?_⟩
  · rw [idleModel_myopic]
    exact .inl rfl
  · rw [idleModel_myopic]
    dsimp only
    split_ifs
    · exact .inr rfl
    · exact .inl rfl
  · have := h.lower 1 le_rfl one_lt_two
    norm_num [idleModel] at this

end Topkis.DynamicStochastic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Myopic decisions and the dynamic program (Topkis, Subsection 3.8.1, pp. 152-154)

The random element of period `i` has the distribution `law i`.

* `boundValue M law n i y`: the maximal expected present value in period `1` of the profits of the
  periods `i, …, i + n`, given the lower bound `y` in period `i`.
* `decisionValue M law n i x`: the same given the decision `x` in period `i`. For `m = i + n`
  this is the function `g_i(x)` of the book.
* `claim_3_8_deterministic`: with deterministic lower bounds and finite sets of decisions the
  recursion gives the maximum of the present value over all feasible sequences.
* `theorem_3_8_1_recursion`, `theorem_3_8_1_recursion_finite`, `theorem_3_8_1_recursion_compact`:
  **Theorem 3.8.1** for the dynamic program: the greatest myopic decisions maximize `g_i`
  subject to the lower bound in each period and for each realization.
* `theorem_3_8_1_expected`: the greatest myopic decisions have the maximal expected present value
  among all random feasible sequences, in particular among those chosen by decision rules.
* `theorem_3_8_1_instance`: concrete data with a random lower bound.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

variable {α Ω : Type*}

/-- The present value of the profits of the periods `i, …, i + n`. -/
noncomputable def tailProfit (M : MyopicModel α Ω) : ℕ → ℕ → (ℕ → α) → ℝ
  | 0, i, x => M.disc i * M.f (x i) i
  | n + 1, i, x => M.disc i * M.f (x i) i + tailProfit M n (i + 1) x

/-- `tailProfit` as a sum. -/
theorem tailProfit_eq_sum (M : MyopicModel α Ω) (x : ℕ → α) (n i : ℕ) :
    tailProfit M n i x = ∑ j ∈ Finset.Icc i (i + n), M.disc j * M.f (x j) j := by
  induction n generalizing i with
  | zero => rw [tailProfit, add_zero, Finset.Icc_self, Finset.sum_singleton]
  | succ n ih =>
    have h : Finset.Icc i (i + (n + 1)) = insert i (Finset.Icc (i + 1) (i + 1 + n)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [tailProfit, ih, h, Finset.sum_insert (by simp)]

/-- The present value of all profits is the present value from period `1` on. -/
theorem profit_eq_tailProfit (M : MyopicModel α Ω) (x : ℕ → α) (n : ℕ) :
    M.profit (1 + n) x = tailProfit M n 1 x :=
  (tailProfit_eq_sum M x n 1).symm

variable (M : MyopicModel α Ω) (ζ : ℕ → α → α)

/-- A sequence is feasible from period `i` to period `i + n` given the lower bound `y` in period `i`
and the deterministic lower bounds `ζ`. -/
structure IsFeasibleTail [Preorder α] (n i : ℕ) (y : α) (x : ℕ → α) : Prop where
  mem : ∀ j, i ≤ j → j ≤ i + n → x j ∈ M.X j
  initial : y ≤ x i
  lower : ∀ j, i ≤ j → j < i + n → ζ (j + 1) (x j) ≤ x (j + 1)

variable [MeasurableSpace Ω]

/-- The maximal expected present value of the profits of the periods `i, …, i + n` given the lower
bound `y` in period `i` (Topkis, p. 153). -/
noncomputable def boundValue [Preorder α] (M : MyopicModel α Ω) (law : ℕ → Measure Ω) :
    ℕ → ℕ → α → ℝ
  | 0, i, y => sSup ((fun x => M.disc i * M.f x i) '' (M.X i ∩ Set.Ici y))
  | n + 1, i, y => sSup ((fun x => M.disc i * M.f x i +
      ∫ ω, boundValue M law n (i + 1) (M.z (i + 1) x ω) ∂law (i + 1)) '' (M.X i ∩ Set.Ici y))

/-- The maximal expected present value of the profits of the periods `i, …, i + n` given the
decision `x` in period `i`: the function `g_i(x)` of the book for `m = i + n`
(Topkis, pp. 152-153). -/
noncomputable def decisionValue [Preorder α] (M : MyopicModel α Ω) (law : ℕ → Measure Ω) :
    ℕ → ℕ → α → ℝ
  | 0, i, x => M.disc i * M.f x i
  | n + 1, i, x => M.disc i * M.f x i +
      ∫ ω, boundValue M law n (i + 1) (M.z (i + 1) x ω) ∂law (i + 1)

/-- The value given the lower bound is the supremum of the values given the decision. -/
theorem boundValue_eq [Preorder α] (M : MyopicModel α Ω) (law : ℕ → Measure Ω) (n i : ℕ) (y : α) :
    boundValue M law n i y = sSup (decisionValue M law n i '' (M.X i ∩ Set.Ici y)) := by
  cases n <;> rfl

/-- If a decision maximizes the value given the decision, it attains the value given the bound. -/
theorem boundValue_eq_of_argmax [Preorder α] {M : MyopicModel α Ω} {law : ℕ → Measure Ω} {n i : ℕ}
    {x y : α} (hx : x ∈ argmaxOn (decisionValue M law n i) (M.X i ∩ Set.Ici y)) :
    boundValue M law n i y = decisionValue M law n i x := by
  rw [boundValue_eq]
  refine IsGreatest.csSup_eq ⟨⟨x, hx.1, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact hx.2 w hw

/-- The value functions are **integrable** with respect to the distributions of the random elements
(assumed on p. 152). -/
def IntegrableBounds [Preorder α] (M : MyopicModel α Ω) (law : ℕ → Measure Ω) (m : ℕ) : Prop :=
  ∀ ⦃n i⦄, 1 ≤ i → i + (n + 1) = m → ∀ x ∈ M.X i,
    Integrable (fun ω => boundValue M law n (i + 1) (M.z (i + 1) x ω)) (law (i + 1))

/-! ### Deterministic lower bounds -/

/-- **Deterministic lower bounds** (Topkis, p. 153): if the lower bounds do not depend on the random
elements, the sets of decisions are finite, and each decision leaves some feasible decision in the
next period, the dynamic program computes the maximum of the present value over the feasible
sequences. -/
theorem claim_3_8_deterministic [Preorder α] {M : MyopicModel α Ω} {law : ℕ → Measure Ω}
    [∀ i, IsProbabilityMeasure (law i)] {ζ : ℕ → α → α} (hz : ∀ i x ω, M.z i x ω = ζ i x)
    (hfin : ∀ i, (M.X i).Finite) (hnext : ∀ i, ∀ x ∈ M.X i,
      (M.X (i + 1) ∩ Set.Ici (ζ (i + 1) x)).Nonempty) (n i : ℕ) {y : α}
    (hy : (M.X i ∩ Set.Ici y).Nonempty) :
    IsGreatest ((tailProfit M n i) '' {x | IsFeasibleTail M ζ n i y x})
      (boundValue M law n i y) := by
  have hint : ∀ n i x, ∫ ω, boundValue M law n (i + 1) (M.z (i + 1) x ω) ∂law (i + 1) =
      boundValue M law n (i + 1) (ζ (i + 1) x) := fun n i x => by
    simp only [hz, integral_const, probReal_univ, one_smul]
  have hatt : ∀ n i y, (M.X i ∩ Set.Ici y).Nonempty →
      ∃ x, x ∈ argmaxOn (decisionValue M law n i) (M.X i ∩ Set.Ici y) := fun n i y h => by
    obtain ⟨x, hx, hx'⟩ := Set.exists_max_image _ (decisionValue M law n i)
      ((hfin i).subset Set.inter_subset_left) h
    exact ⟨x, hx, hx'⟩
  induction n generalizing i y with
  | zero =>
    obtain ⟨x, hx⟩ := hatt 0 i y hy
    rw [boundValue_eq_of_argmax hx]
    refine ⟨⟨fun _ => x, ⟨fun j h1 h2 => ?_, hx.1.2, fun j h1 h2 => by omega⟩, rfl⟩, ?_⟩
    · obtain rfl : j = i := by omega
      exact hx.1.1
    · rintro _ ⟨p, hp', rfl⟩
      have hp : IsFeasibleTail M ζ 0 i y p := hp'
      exact hx.2 (p i) ⟨hp.mem i le_rfl (by omega), hp.initial⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := hatt (n + 1) i y hy
    rw [boundValue_eq_of_argmax hx]
    constructor
    · obtain ⟨⟨p, hp', he⟩, -⟩ := ih (i + 1) (hnext i x hx.1.1)
      have hp : IsFeasibleTail M ζ n (i + 1) (ζ (i + 1) x) p := hp'
      let q : ℕ → α := fun j => if j = i then x else p j
      have hqi : q i = x := by simp only [q, ↓reduceIte]
      have hq : ∀ j, i + 1 ≤ j → q j = p j := fun j hj => by
        simp only [q, show j ≠ i by omega, ↓reduceIte]
      refine ⟨q, ⟨fun j h1 h2 => ?_, by rw [hqi]; exact hx.1.2, fun j h1 h2 => ?_⟩, ?_⟩
      · rcases h1.eq_or_lt with rfl | h1
        · rw [hqi]
          exact hx.1.1
        · rw [hq j h1]
          exact hp.mem j h1 (by omega)
      · rw [hq (j + 1) (by omega)]
        rcases h1.eq_or_lt with rfl | h1
        · rw [hqi]
          exact hp.initial
        · rw [hq j h1]
          exact hp.lower j h1 (by omega)
      · have ht : tailProfit M n (i + 1) q = tailProfit M n (i + 1) p := by
          rw [tailProfit_eq_sum, tailProfit_eq_sum]
          exact Finset.sum_congr rfl fun j hj => by rw [hq j (Finset.mem_Icc.1 hj).1]
        rw [tailProfit, decisionValue, hint, hqi, ht, he]
    · rintro _ ⟨p, hp', rfl⟩
      have hp : IsFeasibleTail M ζ (n + 1) i y p := hp'
      have hpi := hp.mem i le_rfl (by omega)
      refine le_trans ?_ (hx.2 (p i) ⟨hpi, hp.initial⟩)
      rw [tailProfit, decisionValue, hint]
      exact add_le_add le_rfl ((ih (i + 1) (hnext i _ hpi)).2 ⟨p,
        ⟨fun j h1 h2 => hp.mem j (by omega) (by omega), hp.lower i le_rfl (by omega),
          fun j h1 h2 => hp.lower j (by omega) (by omega)⟩, rfl⟩)

/-! ### Theorem 3.8.1 for the dynamic program -/

/-- Under the hypotheses of Theorem 3.8.1 no decision gives a greater value of the dynamic program
than the sum of the maximal profits of the single periods. -/
theorem decisionValue_le [Lattice α] {M : MyopicModel α Ω} {law : ℕ → Measure Ω}
    [∀ i, IsProbabilityMeasure (law i)] {m : ℕ} (h : MyopicConditions M m)
    (hint : IntegrableBounds M law m) {g : ℕ → α} (hg : IsMyopicPath M m g) :
    ∀ (n i : ℕ), 1 ≤ i → i + n = m → ∀ x ∈ M.X i,
      decisionValue M law n i x ≤ tailProfit M n i g := by
  intro n
  induction n with
  | zero =>
    intro i h1 h2 x hx
    exact mul_le_mul_of_nonneg_left ((hg i ⟨h1, by omega⟩).2 x hx)
      (h.disc_nonneg i ⟨h1, by omega⟩)
  | succ n ih =>
    intro i h1 h2 x hx
    refine add_le_add (mul_le_mul_of_nonneg_left ((hg i ⟨h1, by omega⟩).2 x hx)
      (h.disc_nonneg i ⟨h1, by omega⟩)) ?_
    have hle : ∀ ω, boundValue M law n (i + 1) (M.z (i + 1) x ω) ≤ tailProfit M n (i + 1) g := by
      intro ω
      obtain ⟨w, hw⟩ := h.nonempty (i + 1) ⟨by omega, by omega⟩
      have hw' := (h.increasing (s := i) ⟨h1, by omega⟩ (t := i + 1) ⟨by omega, by omega⟩
        (Nat.le_succ i) hx hw).2
      rw [boundValue_eq]
      refine csSup_le ⟨_, x ⊔ w, ⟨hw', (h.lower i h1 (by omega) x hx ω).trans le_sup_left⟩, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      exact ih (i + 1) (by omega) (by omega) v hv.1
    calc ∫ ω, boundValue M law n (i + 1) (M.z (i + 1) x ω) ∂law (i + 1)
        ≤ ∫ _, tailProfit M n (i + 1) g ∂law (i + 1) :=
          integral_mono (hint h1 h2 x hx) (integrable_const _) hle
      _ = tailProfit M n (i + 1) g := by
          rw [integral_const, probReal_univ, one_smul]

/-- A myopic sequence that is feasible for all realizations attains the bound of
`decisionValue_le`. -/
theorem decisionValue_eq [Lattice α] {M : MyopicModel α Ω} {law : ℕ → Measure Ω}
    [∀ i, IsProbabilityMeasure (law i)] {m : ℕ} (h : MyopicConditions M m)
    (hint : IntegrableBounds M law m) {g : ℕ → α} (hg : IsMyopicPath M m g)
    (hf : ∀ i, 1 ≤ i → i < m → ∀ ω, M.z (i + 1) (g i) ω ≤ g (i + 1)) :
    ∀ (n i : ℕ), 1 ≤ i → i + n = m → decisionValue M law n i (g i) = tailProfit M n i g := by
  intro n
  induction n with
  | zero => exact fun i _ _ => rfl
  | succ n ih =>
    intro i h1 h2
    have he : ∀ ω, boundValue M law n (i + 1) (M.z (i + 1) (g i) ω) = tailProfit M n (i + 1) g := by
      intro ω
      have hi := ih (i + 1) (by omega) (by omega)
      rw [← hi]
      refine boundValue_eq_of_argmax ⟨⟨(hg (i + 1) ⟨by omega, by omega⟩).1,
        hf i h1 (by omega) ω⟩, fun w hw => ?_⟩
      rw [hi]
      exact decisionValue_le h hint hg n (i + 1) (by omega) (by omega) w hw.1
    rw [decisionValue, tailProfit]
    simp only [he, integral_const, probReal_univ, one_smul]

/-- **Theorem 3.8.1 for the dynamic program** (Topkis, p. 154): a myopic sequence that is feasible
for all realizations solves the dynamic program. The decision of period `1` maximizes `g_1` subject
to the initial lower bound, the decision of each later period maximizes `g_i` subject to each
possible lower bound, and the optimal value is the present value of the sequence. -/
theorem theorem_3_8_1_recursion [Lattice α] {M : MyopicModel α Ω} {law : ℕ → Measure Ω}
    [∀ i, IsProbabilityMeasure (law i)] {m : ℕ} (h : MyopicConditions M m)
    (hint : IntegrableBounds M law m) {g : ℕ → α} (hg : IsMyopicPath M m g) (h1 : M.z₁ ≤ g 1)
    (hf : ∀ i, 1 ≤ i → i < m → ∀ ω, M.z (i + 1) (g i) ω ≤ g (i + 1)) :
    g 1 ∈ argmaxOn (decisionValue M law (m - 1) 1) (M.X 1 ∩ Set.Ici M.z₁) ∧
      (∀ i, 1 ≤ i → i < m → ∀ ω, g (i + 1) ∈
        argmaxOn (decisionValue M law (m - (i + 1)) (i + 1))
          (M.X (i + 1) ∩ Set.Ici (M.z (i + 1) (g i) ω))) ∧
      boundValue M law (m - 1) 1 M.z₁ = M.profit m g := by
  have hm := h.periods
  have key : ∀ i ∈ Set.Icc 1 m, ∀ y ≤ g i,
      g i ∈ argmaxOn (decisionValue M law (m - i) i) (M.X i ∩ Set.Ici y) := by
    rintro i ⟨hi1, hi2⟩ y hy
    refine ⟨⟨(hg i ⟨hi1, hi2⟩).1, hy⟩, fun w hw => ?_⟩
    rw [decisionValue_eq h hint hg hf (m - i) i hi1 (by omega)]
    exact decisionValue_le h hint hg (m - i) i hi1 (by omega) w hw.1
  refine ⟨key 1 ⟨le_rfl, hm⟩ _ h1, fun i hi1 hi2 ω => key (i + 1) ⟨by omega, hi2⟩ _
    (hf i hi1 hi2 ω), ?_⟩
  rw [boundValue_eq_of_argmax (key 1 ⟨le_rfl, hm⟩ _ h1),
    decisionValue_eq h hint hg hf (m - 1) 1 le_rfl (by omega), ← profit_eq_tailProfit]
  congr 1
  omega

omit [MeasurableSpace Ω] in
/-- The greatest myopic decisions are feasible for all realizations. -/
theorem greatest_path_feasible [Lattice α] {M : MyopicModel α Ω} {m : ℕ}
    (h : MyopicConditions M m) (hE : IncreasingExtremes M.myopic (Set.Icc 1 m)) {g : ℕ → α}
    (hg : ∀ i ∈ Set.Icc 1 m, IsGreatest (M.myopic i) (g i)) :
    M.z₁ ≤ g 1 ∧ ∀ i, 1 ≤ i → i < m → ∀ ω, M.z (i + 1) (g i) ω ≤ g (i + 1) := by
  obtain ⟨y, hy1, hy2⟩ := h.initial
  exact ⟨le_trans hy1 ((hg 1 ⟨le_rfl, h.periods⟩).2 hy2), fun i h1 h2 ω =>
    (myopic_greatest_optimal h hE hg fun _ => ω).1.lower i h1 h2⟩

/-- **Theorem 3.8.1 for the dynamic program**, finite case (Topkis, p. 154): the greatest myopic
decisions exist in each period and solve the dynamic program. -/
theorem theorem_3_8_1_recursion_finite [Lattice α] {M : MyopicModel α Ω} {law : ℕ → Measure Ω}
    [∀ i, IsProbabilityMeasure (law i)] {m : ℕ} (h : MyopicConditions M m)
    (hint : IntegrableBounds M law m) (hfin : ∀ i ∈ Set.Icc 1 m, (M.X i).Finite) :
    ∃ g : ℕ → α, (∀ i ∈ Set.Icc 1 m, IsGreatest (M.myopic i) (g i)) ∧
      g 1 ∈ argmaxOn (decisionValue M law (m - 1) 1) (M.X 1 ∩ Set.Ici M.z₁) ∧
      (∀ i, 1 ≤ i → i < m → ∀ ω, g (i + 1) ∈
        argmaxOn (decisionValue M law (m - (i + 1)) (i + 1))
          (M.X (i + 1) ∩ Set.Ici (M.z (i + 1) (g i) ω))) ∧
      boundValue M law (m - 1) 1 M.z₁ = M.profit m g := by
  have hE := myopic_extremes_finite h hfin
  obtain ⟨g, hg⟩ := exists_greatest_path hE
  have hf := greatest_path_feasible h hE hg
  exact ⟨g, hg, theorem_3_8_1_recursion h hint (fun i hi => (hg i hi).1) hf.1 hf.2⟩

/-- **Theorem 3.8.1 for the dynamic program**, compact case (Topkis, p. 154): the greatest myopic
decisions exist in each period and solve the dynamic program. -/
theorem theorem_3_8_1_recursion_compact [Lattice α] [TopologicalSpace α] [ClosedIciTopology α]
    [ClosedIicTopology α] {M : MyopicModel α Ω} {law : ℕ → Measure Ω}
    [∀ i, IsProbabilityMeasure (law i)] {m : ℕ} (h : MyopicConditions M m)
    (hint : IntegrableBounds M law m) (hc : ∀ i ∈ Set.Icc 1 m, IsCompact (M.X i))
    (husc : ∀ i ∈ Set.Icc 1 m, UpperSemicontinuousOn (fun x => M.f x i) (M.X i)) :
    ∃ g : ℕ → α, (∀ i ∈ Set.Icc 1 m, IsGreatest (M.myopic i) (g i)) ∧
      g 1 ∈ argmaxOn (decisionValue M law (m - 1) 1) (M.X 1 ∩ Set.Ici M.z₁) ∧
      (∀ i, 1 ≤ i → i < m → ∀ ω, g (i + 1) ∈
        argmaxOn (decisionValue M law (m - (i + 1)) (i + 1))
          (M.X (i + 1) ∩ Set.Ici (M.z (i + 1) (g i) ω))) ∧
      boundValue M law (m - 1) 1 M.z₁ = M.profit m g := by
  have hE := myopic_extremes_compact h hc husc
  obtain ⟨g, hg⟩ := exists_greatest_path hE
  have hf := greatest_path_feasible h hE hg
  exact ⟨g, hg, theorem_3_8_1_recursion h hint (fun i hi => (hg i hi).1) hf.1 hf.2⟩

omit [MeasurableSpace Ω] in
/-- **Theorem 3.8.1 in expectation** (Topkis, p. 154): let the realizations `W s` and the decisions
`y s` depend on a random element `s`, with `y s` feasible for `W s`. The expected present value of
`y` is at most that of the greatest myopic decisions, which are feasible for each `W s`. -/
theorem theorem_3_8_1_expected {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsProbabilityMeasure μ] [Lattice α] {M : MyopicModel α Ω} {m : ℕ} (h : MyopicConditions M m)
    (hE : IncreasingExtremes M.myopic (Set.Icc 1 m)) {g : ℕ → α}
    (hg : ∀ i ∈ Set.Icc 1 m, IsGreatest (M.myopic i) (g i)) (W : S → ℕ → Ω) :
    (∀ s, IsFeasiblePath M m (W s) g) ∧ ∀ y : S → ℕ → α,
      (∀ᵐ s ∂μ, IsFeasiblePath M m (W s) (y s)) → Integrable (fun s => M.profit m (y s)) μ →
        ∫ s, M.profit m (y s) ∂μ ≤ M.profit m g := by
  refine ⟨fun s => (myopic_greatest_optimal h hE hg (W s)).1, fun y hy hi => ?_⟩
  calc ∫ s, M.profit m (y s) ∂μ ≤ ∫ _, M.profit m g ∂μ :=
        integral_mono_ae hi (integrable_const _) (by
          filter_upwards [hy] with s hs using (myopic_greatest_optimal h hE hg (W s)).2 _ hs)
    _ = M.profit m g := by rw [integral_const, probReal_univ, one_smul]

/-! ### Concrete data -/

/-- Data with a random lower bound: `X_i = [0, i]`, `f_i(x) = i x - x²`, the discount factors
`(1/2) ^ i`, and a lower bound in period `i` that is the previous decision or `0`. -/
noncomputable def randomBoundModel : MyopicModel ℝ Bool where
  X i := Set.Icc 0 (i : ℝ)
  f x i := i * x - x ^ 2
  disc i := (1 / 2) ^ i
  z₁ := 0
  z _ x ω := if ω then x else 0

/-- The myopic decision of `randomBoundModel` in period `i` is `i / 2`. -/
theorem randomBoundModel_myopic (i : ℕ) : randomBoundModel.myopic i = {(i : ℝ) / 2} := by
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hm : (i : ℝ) / 2 ∈ randomBoundModel.X i := ⟨by linarith, by linarith⟩
  ext x
  constructor
  · rintro ⟨-, h⟩
    have h1 := h _ hm
    simp only [randomBoundModel] at h1
    have h2 : (x - i / 2) ^ 2 ≤ 0 := by nlinarith
    have h3 : x - i / 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
    exact sub_eq_zero.1 h3
  · rintro rfl
    refine ⟨hm, fun y _ => ?_⟩
    simp only [randomBoundModel]
    nlinarith [sq_nonneg (y - i / 2)]

/-- **An instance of Theorem 3.8.1**, compact case, with a random lower bound, for each number
`m ≥ 1` of periods: `randomBoundModel` with a fair coin satisfies all hypotheses, and the greatest
myopic decision in period `i` is `i / 2`. -/
theorem theorem_3_8_1_instance {m : ℕ} (hm : 1 ≤ m) {law : ℕ → Measure Bool}
    (hlaw : ∀ i, law i =
      (2 : ENNReal)⁻¹ • Measure.dirac true + (2 : ENNReal)⁻¹ • Measure.dirac false) :
    MyopicConditions randomBoundModel m ∧ (∀ i, IsProbabilityMeasure (law i)) ∧
      IntegrableBounds randomBoundModel law m ∧
      (∀ i ∈ Set.Icc 1 m, IsCompact (randomBoundModel.X i)) ∧
      (∀ i ∈ Set.Icc 1 m,
        UpperSemicontinuousOn (fun x => randomBoundModel.f x i) (randomBoundModel.X i)) ∧
      ∀ i, IsGreatest (randomBoundModel.myopic i) ((i : ℝ) / 2) := by
  have hprob : ∀ i, IsProbabilityMeasure (law i) := fun i => ⟨by
    rw [hlaw]
    simp [ENNReal.inv_two_add_inv_two]⟩
  refine ⟨⟨hm, fun i _ => by simp only [randomBoundModel]; positivity, ⟨(1 : ℕ) / 2, ?_, ?_⟩,
    ?_, fun i _ => ⟨0, le_rfl, Nat.cast_nonneg i⟩, ?_, ?_⟩, hprob, ?_, fun i _ => isCompact_Icc,
    fun i _ => ?_, fun i => ?_⟩
  · simp [randomBoundModel]
  · rw [randomBoundModel_myopic]
    rfl
  · intro i _ _ x hx ω
    cases ω
    · exact hx.1
    · exact le_rfl
  · intro i _ j _ hij x hx y hy
    have hij' : (i : ℝ) ≤ j := Nat.cast_le.2 hij
    exact ⟨⟨le_inf hx.1 hy.1, inf_le_left.trans hx.2⟩,
      ⟨hx.1.trans le_sup_left, sup_le (hx.2.trans hij') hy.2⟩⟩
  · refine supermodularOn_of_unordered ?_
    rintro ⟨x, i⟩ - ⟨y, j⟩ - h1 h2
    rcases le_total x y with hxy | hxy
    · have hji : j ≤ i := (le_total j i).resolve_right fun h => h1 ⟨hxy, h⟩
      have hji' : (j : ℝ) ≤ i := Nat.cast_le.2 hji
      simp only [randomBoundModel, Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hxy,
        inf_eq_left.2 hxy, sup_eq_left.2 hji, inf_eq_right.2 hji]
      linarith [mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 hji')]
    · have hij : i ≤ j := (le_total i j).resolve_right fun h => h2 ⟨hxy, h⟩
      have hij' : (i : ℝ) ≤ j := Nat.cast_le.2 hij
      simp only [randomBoundModel, Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hxy,
        inf_eq_right.2 hxy, sup_eq_right.2 hij, inf_eq_left.2 hij]
      linarith [mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 hij')]
  · intro n i _ _ x _
    have := hprob (i + 1)
    exact Integrable.of_finite
  · have hc : Continuous fun x => randomBoundModel.f x i := by
      simp only [randomBoundModel]
      fun_prop
    exact hc.upperSemicontinuous.upperSemicontinuousOn _
  · rw [randomBoundModel_myopic]
    exact isGreatest_singleton

end Topkis.DynamicStochastic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The dynamic selection problem (Topkis, Subsection 3.8.2, pp. 155-158)

In each period `i = 1, …, m` a firm selects activities from `N_i` that were not selected before. The
decision variable is the set `X_i` of all activities selected in the first `i` periods. Selecting
`x` in period `i` gives the return `r_i(x)`, and requires that the activities `y` with
`(x, y) ∈ W` are selected no later than in period `i`.

* `SelectionProblem`: the data. `SelectionProblem.feasibleSets i` is the collection `𝒳_i` of the
  closures contained in `N_i`.
* `IsSelectionPlan`, `SelectionProblem.objective`: the problem (3.8.1).
* `SelectionProblem.adjusted`: the returns `r'_i(x)`; `claim_3_8_transformation` rewrites the
  objective in terms of the single-period selection problems with these returns.
* `theorem_3_8_2`: **Theorem 3.8.2**.
* `claim_3_8_maximum_closure`, `claim_3_8_minimum_cut`: each single-period problem is a maximum
  closure problem and a minimum cut problem.
-/

namespace Topkis.DynamicStochastic

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics
open Topkis.NetworksPlanning

/-- The data of the **dynamic selection problem** (Topkis, pp. 155-156): the sets `N_i` of available
activities, the requirements `W`, the returns `r_i(x)`, and the discount factor `γ`. -/
structure SelectionProblem (V : Type*) where
  N : ℕ → Finset V
  W : V → V → Prop
  r : ℕ → V → ℝ
  γ : ℝ

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- The collection `𝒳_i` of the feasible cumulative selections of period `i` (Topkis, p. 156). -/
def SelectionProblem.feasibleSets (P : SelectionProblem V) (i : ℕ) : Set (Finset V) :=
  {X | IsClosure P.W X ∧ X ⊆ P.N i}

omit [DecidableEq V] in
/-- The constraints of problem (3.8.1) (Topkis, p. 156), with `X_0 = ∅`. -/
structure IsSelectionPlan (P : SelectionProblem V) (m : ℕ) (X : ℕ → Finset V) : Prop where
  mem : ∀ i ∈ Set.Icc 1 m, X i ∈ P.feasibleSets i
  start : X 0 = ∅
  mono : ∀ i, i < m → X i ⊆ X (i + 1)

/-- The objective of problem (3.8.1) (Topkis, p. 156): the present value of the returns of the
activities selected in each period. -/
noncomputable def SelectionProblem.objective (P : SelectionProblem V) (m : ℕ) (X : ℕ → Finset V) :
    ℝ :=
  ∑ i ∈ Finset.Icc 1 m, P.γ ^ (i - 1) * ∑ x ∈ X i \ X (i - 1), P.r i x

omit [DecidableEq V] in
/-- The returns `r'_i(x)` (Topkis, p. 156): the return from selecting `x` in period `i` less the
discounted return from selecting it in the next period. -/
noncomputable def SelectionProblem.adjusted (P : SelectionProblem V) (m i : ℕ) (x : V) : ℝ :=
  if i < m then P.r i x - P.γ * P.r (i + 1) x else (1 - P.γ) * P.r i x

omit [DecidableEq V] in
/-- The dynamic selection problem in the form of Subsection 3.8.1 (Topkis, pp. 156-157): the
decision in period `i` is `X_i ∈ 𝒳_i`, the profit is `f_i(X) = ∑ x ∈ X, r'_i(x)`, and the lower
bound is the previous decision. -/
noncomputable def SelectionProblem.toMyopic (P : SelectionProblem V) (m : ℕ) :
    MyopicModel (Finset V) Unit where
  X := P.feasibleSets
  f X i := closureWeight (P.adjusted m i) X
  disc i := if i < m then P.γ ^ (i - 1) else P.γ ^ (i - 1) / (1 - P.γ)
  z₁ := ∅
  z _ X _ := X

/-! ### The collections of feasible selections -/

/-- **The feasible cumulative selections** (Topkis, p. 156): each `𝒳_i` is a finite sublattice of
the lattice of sets of activities, it contains the empty set, and `𝒳_i` is increasing in `i` when
the sets `N_i` are. -/
theorem claim_3_8_feasible_sets (P : SelectionProblem V) :
    (∀ i, IsSublattice (P.feasibleSets i) ∧ (P.feasibleSets i).Finite ∧ ∅ ∈ P.feasibleSets i) ∧
      ∀ D : Set ℕ, MonotoneOn P.N D → IncreasingCorrOn P.feasibleSets D := by
  have hinc : ∀ D : Set ℕ, MonotoneOn P.N D → IncreasingCorrOn P.feasibleSets D := by
    intro D hN
    refine theorem_2_4_2_inter (S := fun _ => {X | IsClosure P.W X})
      (S' := fun i => {X | X ⊆ P.N i})
      (fun _ _ _ _ _ X hX Y hY => ⟨(claim_3_7_closures_sublattice P.W).infClosed hX hY,
        (claim_3_7_closures_sublattice P.W).supClosed hX hY⟩) fun i hi j hj hij X hX Y hY => ?_
    exact ⟨Finset.inter_subset_left.trans hX,
      Finset.union_subset (Finset.Subset.trans hX (hN hi hj hij)) hY⟩
  refine ⟨fun i => ⟨?_, ?_, isClosure_empty _, Finset.empty_subset _⟩, hinc⟩
  · have h := hinc {i} (by rintro a rfl b rfl _; exact le_rfl)
    exact ⟨fun X hX Y hY => (h rfl rfl le_rfl hX hY).2, fun X hX Y hY => (h rfl rfl le_rfl hX hY).1⟩
  · exact (Finset.finite_toSet (P.N i).powerset).subset fun X hX => Finset.mem_coe.2
      (Finset.mem_powerset.2 hX.2)

omit [DecidableEq V] in
/-- **The assumption on the requirements** (Topkis, p. 156): the activities available in period `i`
can all be selected in period `i` exactly if each requirement of an available activity is
available. -/
theorem claim_3_8_requirements (P : SelectionProblem V) (i : ℕ) :
    P.N i ∈ P.feasibleSets i ↔ ∀ x ∈ P.N i, ∀ y, P.W x y → y ∈ P.N i :=
  ⟨fun h => h.1, fun h => ⟨h, Finset.Subset.refl _⟩⟩

/-! ### The transformation of the objective -/

/-- Summation by parts for the transformation on p. 157. -/
theorem selection_sum_by_parts (a b : ℕ → ℝ) (γ : ℝ) (hb : b 0 = 0) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), γ ^ i * (a (i + 1) - b i) =
      ∑ i ∈ Finset.range n, γ ^ i * (a (i + 1) - γ * b (i + 1)) + γ ^ n * a (n + 1) := by
  induction n with
  | zero => simp [hb]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ n]
    ring

/-- **The transformation of the objective** (Topkis, p. 157): for `m ≥ 1` and `γ ≠ 1` the objective
of (3.8.1) is the sum of the single-period profits `f_i(X_i)` with the weights `γ ^ (i - 1)` for
`i < m` and `γ ^ (m - 1) / (1 - γ)` for `i = m`. -/
theorem claim_3_8_transformation {P : SelectionProblem V} {m : ℕ} (hm : 1 ≤ m) (hγ : P.γ ≠ 1)
    {X : ℕ → Finset V} (hX : IsSelectionPlan P m X) :
    P.objective m X = (P.toMyopic m).profit m X := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hsum : ∀ g : ℕ → ℝ, ∑ i ∈ Finset.Icc 1 (n + 1), g i =
      ∑ i ∈ Finset.range (n + 1), g (i + 1) := fun g => by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [add_comm]
  rw [SelectionProblem.objective, MyopicModel.profit, hsum, hsum]
  have h1 := selection_sum_by_parts (fun i => ∑ x ∈ X i, P.r i x)
    (fun i => ∑ x ∈ X i, P.r (i + 1) x) P.γ (by simp only [hX.start, Finset.sum_empty]) n
  have h2 : ∀ i ∈ Finset.range (n + 1), P.γ ^ (i + 1 - 1) *
      ∑ x ∈ X (i + 1) \ X (i + 1 - 1), P.r (i + 1) x =
      P.γ ^ i * (∑ x ∈ X (i + 1), P.r (i + 1) x - ∑ x ∈ X i, P.r (i + 1) x) := fun i hi => by
    rw [Nat.add_sub_cancel, Finset.sum_sdiff_eq_sub (hX.mono i (Finset.mem_range.1 hi))]
  rw [Finset.sum_congr rfl h2, h1, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i + 1 < n + 1 := by have := Finset.mem_range.1 hi; omega
    simp only [SelectionProblem.toMyopic, closureWeight, SelectionProblem.adjusted, hi', ↓reduceIte,
      Finset.sum_sub_distrib, Finset.mul_sum, Nat.add_sub_cancel]
  · simp only [SelectionProblem.toMyopic, closureWeight, SelectionProblem.adjusted, lt_irrefl,
      ↓reduceIte, Nat.add_sub_cancel, ← Finset.mul_sum]
    have : 1 - P.γ ≠ 0 := sub_ne_zero.2 hγ.symm
    field_simp

omit [DecidableEq V] in
/-- The feasible sequences of the two problems agree (Topkis, p. 157). -/
theorem claim_3_8_same_constraints {P : SelectionProblem V} {m : ℕ}
    {X : ℕ → Finset V} (h0 : X 0 = ∅) (ω : ℕ → Unit) :
    IsSelectionPlan P m X ↔ IsFeasiblePath (P.toMyopic m) m ω X := by
  constructor
  · exact fun h => ⟨h.mem, Finset.empty_subset _, fun i _ h2 => h.mono i h2⟩
  · refine fun h => ⟨h.mem, h0, fun i hi => ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · rw [h0]
      exact Finset.empty_subset _
    · exact h.lower i h1 hi

/-! ### Theorem 3.8.2 -/

omit [DecidableEq V] in
/-- The hypotheses of **Theorem 3.8.2** (Topkis, pp. 155-157): the sets of available activities grow
over time, `γ = 1 / (1 + β)` for a discount rate `β > 0`, and for each activity the return is
increasing and concave in the period over the periods in which the activity is available. -/
structure SelectionConditions (P : SelectionProblem V) (m : ℕ) : Prop where
  periods : 1 ≤ m
  discount : ∃ β : ℝ, 0 < β ∧ P.γ = 1 / (1 + β)
  available : MonotoneOn P.N (Set.Icc 1 m)
  increasing : ∀ i, 1 ≤ i → i < m → ∀ x ∈ P.N i, P.r i x ≤ P.r (i + 1) x
  concave : ∀ i, 1 ≤ i → i + 1 < m → ∀ x ∈ P.N i,
    P.r (i + 2) x - P.r (i + 1) x ≤ P.r (i + 1) x - P.r i x

omit [DecidableEq V] in
/-- The discount factor is in `(0, 1)`. -/
theorem SelectionConditions.discount_mem {P : SelectionProblem V} {m : ℕ}
    (h : SelectionConditions P m) : 0 < P.γ ∧ P.γ < 1 := by
  obtain ⟨β, hβ, he⟩ := h.discount
  rw [he]
  exact ⟨by positivity, (div_lt_one (by linarith)).2 (by linarith)⟩

omit [DecidableEq V] in
/-- **The returns `r'_i(x)` are increasing in the period** (Topkis, p. 158, (3.8.3) and (3.8.4)). -/
theorem claim_3_8_adjusted_increasing {P : SelectionProblem V} {m : ℕ}
    (h : SelectionConditions P m) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m) {x : V}
    (hx : x ∈ P.N i) : P.adjusted m i x ≤ P.adjusted m j x := by
  obtain ⟨h0, h1⟩ := h.discount_mem
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    refine (ih (by omega)).trans ?_
    have hxj : x ∈ P.N j := h.available ⟨hi, by omega⟩ ⟨by omega, by omega⟩ hij hx
    have h2 := h.increasing j (by omega) (by omega) x hxj
    rcases hj.eq_or_lt with rfl | hj'
    · simp only [SelectionProblem.adjusted, lt_irrefl, Nat.lt_succ_self, ↓reduceIte]
      linarith
    · have h3 := h.concave j (by omega) hj' x hxj
      simp only [SelectionProblem.adjusted, hj', show j < m by omega, ↓reduceIte]
      nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h2),
        mul_nonneg h0.le (sub_nonneg.2 h3)]

/-- **The profits are supermodular** in the set of activities and the period (Topkis, pp. 157-158,
(3.8.2)-(3.8.4)). -/
theorem claim_3_8_profit_supermodular {P : SelectionProblem V} {m : ℕ}
    (h : SelectionConditions P m) :
    SupermodularOn (fun p : Finset V × ℕ => closureWeight (P.adjusted m p.2) p.1)
      ((P.toMyopic m).graph m) := by
  have key : ∀ (X Y : Finset V) (i j : ℕ), 1 ≤ i → i ≤ j → j ≤ m → X ⊆ P.N i →
      closureWeight (P.adjusted m i) X + closureWeight (P.adjusted m j) Y ≤
        closureWeight (P.adjusted m j) (X ∪ Y) + closureWeight (P.adjusted m i) (X ∩ Y) := by
    intro X Y i j hi hij hj hX
    have h1 : closureWeight (P.adjusted m j) (X ∪ Y) = closureWeight (P.adjusted m j) (X \ Y) +
        closureWeight (P.adjusted m j) Y := by
      rw [← Finset.sdiff_union_self_eq_union]
      exact Finset.sum_union Finset.sdiff_disjoint
    have h2 : closureWeight (P.adjusted m i) X = closureWeight (P.adjusted m i) (X ∩ Y) +
        closureWeight (P.adjusted m i) (X \ Y) := (Finset.sum_inter_add_sum_sdiff X Y _).symm
    have h3 : closureWeight (P.adjusted m i) (X \ Y) ≤ closureWeight (P.adjusted m j) (X \ Y) :=
      Finset.sum_le_sum fun x hx =>
        claim_3_8_adjusted_increasing h hi hij hj (hX (Finset.mem_sdiff.1 hx).1)
    linarith
  rintro ⟨X, i⟩ ⟨⟨hi, hi'⟩, hX⟩ ⟨Y, j⟩ ⟨⟨hj, hj'⟩, hY⟩
  rcases le_total i j with hij | hij
  · simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hij, inf_eq_left.2 hij]
    exact key X Y i j hi hij hj' hX.2
  · simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hij, inf_eq_right.2 hij]
    have := key Y X j i hj hij hi' hY.2
    rw [Finset.union_comm, Finset.inter_comm] at this
    rw [add_comm]
    exact this

/-- The hypotheses of Theorem 3.8.1 hold for the dynamic selection problem. -/
theorem selection_myopicConditions {P : SelectionProblem V} {m : ℕ}
    (h : SelectionConditions P m) : MyopicConditions (P.toMyopic m) m := by
  obtain ⟨h0, h1⟩ := h.discount_mem
  obtain ⟨hsub, hinc⟩ := claim_3_8_feasible_sets P
  refine ⟨h.periods, fun i _ => ?_, ?_, fun _ _ _ _ _ _ => le_rfl,
    fun i _ => ⟨∅, (hsub i).2.2⟩, hinc _ h.available, claim_3_8_profit_supermodular h⟩
  · simp only [SelectionProblem.toMyopic]
    split_ifs
    · positivity
    · exact div_nonneg (by positivity) (by linarith)
  · obtain ⟨X, hX, hX'⟩ := Set.exists_max_image (P.feasibleSets 1)
      (closureWeight (P.adjusted m 1)) (hsub 1).2.1 ⟨∅, (hsub 1).2.2⟩
    exact ⟨X, Finset.empty_subset _, hX, hX'⟩

/-- **Theorem 3.8.2** (Topkis, p. 157): if the return from each activity is increasing and concave
in the period, a greatest myopic selection exists for each period, that is, a greatest maximizer
`X_i` of `f_i` over `𝒳_i`; these selections are increasing in the period, and they are optimal for
the dynamic selection problem (3.8.1). -/
theorem theorem_3_8_2 {P : SelectionProblem V} {m : ℕ} (h : SelectionConditions P m) :
    ∃ X : ℕ → Finset V, (∀ i ∈ Set.Icc 1 m,
        IsGreatest (argmaxOn (closureWeight (P.adjusted m i)) (P.feasibleSets i)) (X i)) ∧
      IsSelectionPlan P m X ∧
      ∀ Y, IsSelectionPlan P m Y → P.objective m Y ≤ P.objective m X := by
  obtain ⟨Z, hZ, -, hopt⟩ := theorem_3_8_1_finite (selection_myopicConditions h)
    fun i _ => ((claim_3_8_feasible_sets P).1 i).2.1
  -- put the empty set in period `0`
  let X : ℕ → Finset V := fun i => if i = 0 then ∅ else Z i
  have hX : ∀ i, 1 ≤ i → X i = Z i := fun i hi => by
    simp only [X, show i ≠ 0 by omega, ↓reduceIte]
  have hγ : P.γ ≠ 1 := h.discount_mem.2.ne
  have hf := (hopt fun _ => ()).1
  have hfX : IsFeasiblePath (P.toMyopic m) m (fun _ => ()) X :=
    ⟨fun i hi => by rw [hX i hi.1]; exact hf.mem i hi, Finset.empty_subset _, fun i h1 h2 => by
      rw [hX i h1, hX (i + 1) (by omega)]
      exact hf.lower i h1 h2⟩
  have hplan : IsSelectionPlan P m X :=
    (claim_3_8_same_constraints (by simp only [X, ↓reduceIte]) fun _ => ()).2 hfX
  refine ⟨X, fun i hi => by rw [hX i hi.1]; exact hZ i hi, hplan, fun Y hY => ?_⟩
  rw [claim_3_8_transformation h.periods hγ hY, claim_3_8_transformation h.periods hγ hplan]
  have he : (P.toMyopic m).profit m X = (P.toMyopic m).profit m Z :=
    Finset.sum_congr rfl fun i hi => by rw [hX i (Finset.mem_Icc.1 hi).1]
  rw [he]
  exact (hopt fun _ => ()).2 Y ((claim_3_8_same_constraints hY.start _).1 hY)

/-! ### Single-period problems -/

omit [DecidableEq V] in
/-- **Each single-period problem is a maximum closure problem** (Topkis, p. 158) in the network with
the nodes `N_i`: a set of activities available in period `i` maximizes `f_i` over `𝒳_i` if and
only if it is a maximum closure for the weights `r'_i(x)`. This uses the assumption of p. 156 that
the requirements of available activities are available. -/
theorem claim_3_8_maximum_closure {P : SelectionProblem V} {m i : ℕ}
    (hW : ∀ x ∈ P.N i, ∀ y, P.W x y → y ∈ P.N i) (X : Finset {x // x ∈ P.N i}) :
    X.map (Function.Embedding.subtype _) ∈
        argmaxOn (closureWeight (P.adjusted m i)) (P.feasibleSets i) ↔
      X ∈ maxClosures (fun x y : {x // x ∈ P.N i} => P.W x y) fun x => P.adjusted m i x := by
  have hw : ∀ Y : Finset {x // x ∈ P.N i}, closureWeight (P.adjusted m i)
      (Y.map (Function.Embedding.subtype _)) =
        closureWeight (fun x : {x // x ∈ P.N i} => P.adjusted m i x) Y := fun Y => by
    simp only [closureWeight, Finset.sum_map, Function.Embedding.subtype_apply]
  have hc : ∀ Y : Finset {x // x ∈ P.N i}, Y.map (Function.Embedding.subtype _) ∈
      P.feasibleSets i ↔ IsClosure (fun x y : {x // x ∈ P.N i} => P.W x y) Y := by
    intro Y
    constructor
    · intro h x hx y hxy
      have h1 := h.1 x (Finset.mem_map.2 ⟨x, hx, rfl⟩) y hxy
      obtain ⟨y', hy', he⟩ := Finset.mem_map.1 h1
      rwa [← Subtype.ext he]
    · intro h
      refine ⟨fun x hx y hxy => ?_, fun x hx => ?_⟩
      · obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 hx
        exact Finset.mem_map.2 ⟨⟨y, hW _ x'.2 y hxy⟩, h x' hx' _ hxy, rfl⟩
      · obtain ⟨x', -, rfl⟩ := Finset.mem_map.1 hx
        exact x'.2
  classical
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(hc X).1 h1, fun Y hY => ?_⟩
    rw [← hw, ← hw]
    exact h2 _ ((hc Y).2 hY)
  · rintro ⟨h1, h2⟩
    refine ⟨(hc X).2 h1, fun Y hY => ?_⟩
    have hmap : (Y.subtype (· ∈ P.N i)).map (Function.Embedding.subtype _) = Y :=
      Finset.subtype_map_of_mem fun x hx => hY.2 hx
    rw [← hmap, hw, hw]
    exact h2 _ ((hc _).1 (by rw [hmap]; exact hY))

/-- **Each single-period problem is a minimum cut problem** (Topkis, p. 158): with a capacity `c`
above the sum of the absolute weights on the edges of the requirements, the maximizers of `f_i` over
`𝒳_i` correspond to the minimum cuts of the network of Subsection 3.7.2. -/
theorem claim_3_8_minimum_cut {P : SelectionProblem V} {m i : ℕ}
    (hW : ∀ x ∈ P.N i, ∀ y, P.W x y → y ∈ P.N i) {c : ℝ}
    (hc : ∑ x : {x // x ∈ P.N i}, |P.adjusted m i x| < c) (X : Finset {x // x ∈ P.N i}) :
    X.map (Function.Embedding.subtype _) ∈
        argmaxOn (closureWeight (P.adjusted m i)) (P.feasibleSets i) ↔
      addSource X ∈ minCuts (selectionNetwork (fun x : {x // x ∈ P.N i} => P.adjusted m i x)
        (closureCost (fun x y : {x // x ∈ P.N i} => P.W x y) c)) (Sum.inr false) (Sum.inr true) :=
  (claim_3_8_maximum_closure hW X).trans (lemma_3_7_3_c _ hc X)

/-! ### Concrete data -/

/-- Two activities: a facility `0` with return `-1`, available from period `1`, and a project `1`
that needs the facility, is available from period `2`, and returns `i` in period `i`. The discount
factor is `1/2`. -/
noncomputable def selectionExample : SelectionProblem (Fin 2) where
  N i := if i ≤ 1 then {0} else {0, 1}
  W x y := x = 1 ∧ y = 0
  r i x := if x = 0 then -1 else i
  γ := 1 / 2

omit V in
/-- **An instance of Theorem 3.8.2** with each number `m ≥ 1` of periods. The requirements of the
available activities are available in each period. -/
theorem theorem_3_8_2_instance {m : ℕ} (hm : 1 ≤ m) : SelectionConditions selectionExample m ∧
    ∀ i, ∀ x ∈ selectionExample.N i, ∀ y, selectionExample.W x y → y ∈ selectionExample.N i := by
  refine ⟨⟨hm, ⟨1, one_pos, by norm_num [selectionExample]⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro i _ j _ hij
    simp only [selectionExample]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
    · omega
    · exact le_rfl
  · intro i _ _ x _
    simp only [selectionExample]
    split_ifs
    · exact le_rfl
    · push_cast
      linarith
  · intro i _ _ x _
    simp only [selectionExample]
    split_ifs
    · exact le_rfl
    · push_cast
      linarith
  · rintro i x - y ⟨-, rfl⟩
    simp only [selectionExample]
    split_ifs <;> simp

end Topkis.DynamicStochastic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Supermodularity-preserving stochastic transformations (Topkis, Subsection 3.10.1, pp. 169-170)

* `theorem_3_10_1`: if `F_t` is stochastically increasing in `t`, and `f(x, t, w)` has increasing
  differences in `(x, w)` and is supermodular in `(x, t)`, then the expectation of `f(x, t, w)` is
  supermodular in `(x, t)`.
* `corollary_3_10_1`: the function `∫ f(x - w, t) dF_t(w)` on the line, with `f` concave in the
  first variable; `corollary_3_10_1_submodular` is the form used for costs.
* `corollary_3_10_2`: the function `∫ f(x + w, t) dF_t(w)` on `ℝⁿ`, with `f` convex in each `z_i`.

The book assumes on p. 169 that functions are Borel measurable and integrable with respect to
appropriate distribution functions. Here `f(x, t, w)` only has to be integrable with respect to
`F_t`, for the same `t`. The proof in the book also integrates a difference at `t''` with respect to
`F_{t'}`; `preserving_integrable` shows that this difference is integrable.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.SupermodularFunctions

/-- A nonnegative increasing function that is integrable for a distribution is integrable for each
stochastically smaller distribution. -/
theorem preserving_integrable_nonneg {E : Type*} [Preorder E] [MeasurableSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : StochLE μ ν) {D : E → ℝ}
    (hD : Monotone D) (hm : Measurable D) (h0 : ∀ w, 0 ≤ D w) (hi : Integrable D ν) :
    Integrable D μ := by
  have hset : ∀ s : ℝ, μ {w | s < D w} ≤ ν {w | s < D w} := fun s =>
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
      (h (fun _ _ hab ha => lt_of_lt_of_le ha (hD hab)) (measurableSet_lt measurable_const hm))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)]
  have hν := hi.2
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)] at hν
  rw [lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall h0) hm.aemeasurable] at hν ⊢
  exact lt_of_le_of_lt (lintegral_mono fun s => hset s) hν

/-- An increasing function that is integrable for a distribution, and that has an integrable lower
bound for a stochastically smaller distribution, is integrable for the smaller one. -/
theorem preserving_integrable {E : Type*} [Preorder E] [MeasurableSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : StochLE μ ν) {d D : E → ℝ}
    (hD : Monotone D) (hm : Measurable D) (hi : Integrable D ν) (hd : Integrable d μ)
    (hdD : ∀ w, d w ≤ D w) : Integrable D μ := by
  have h1 : Integrable (fun w => max (D w) 0) μ :=
    preserving_integrable_nonneg h (fun _ _ hab => max_le_max (hD hab) le_rfl)
      (hm.max measurable_const) (fun _ => le_max_right _ _) hi.pos_part
  refine (h1.add hd.abs).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  have h2 := hdD w
  have h3 := neg_abs_le (d w)
  have h4 := abs_nonneg (d w)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rcases le_total 0 (D w) with h5 | h5
  · rw [abs_of_nonneg h5, max_eq_left h5]
    linarith
  · rw [abs_of_nonpos h5, max_eq_right h5]
    linarith

/-- **Theorem 3.10.1** (Topkis, p. 169): let `F_t` be stochastically increasing in `t` on a subset
`T` of a chain, and let `f(x, t, w)` have increasing differences in `(x, w)` for each `t` and be
supermodular in `(x, t)` on `X × T` for each `w`. Then the expectation of `f(x, t, w)` with respect
to `F_t` is supermodular in `(x, t)` on `X × T`. The book has `X` in `ℝⁿ`, `T` in `ℝ` and `w` in
`ℝᵐ`. -/
theorem theorem_3_10_1 {α τ E : Type*} [Lattice α] [LinearOrder τ] [Preorder E] [MeasurableSpace E]
    {X : Set α} {T : Set τ} {μ : τ → Measure E} {f : α → τ → E → ℝ} (hX : IsSublattice X)
    (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) (hS : StochIncreasingOn μ T)
    (hd : ∀ t ∈ T, IncreasingDiffOn (fun x w => f x t w) (X ×ˢ Set.univ))
    (hf : ∀ w, SupermodularOn (fun p : α × τ => f p.1 p.2 w) (X ×ˢ T))
    (hm : ∀ x ∈ X, ∀ t ∈ T, Measurable (f x t))
    (hi : ∀ x ∈ X, ∀ t ∈ T, Integrable (f x t) (μ t)) :
    SupermodularOn (fun p : α × τ => ∫ w, f p.1 p.2 w ∂μ p.2) (X ×ˢ T) := by
  have key : ∀ x ∈ X, ∀ y ∈ X, ∀ s ∈ T, ∀ t ∈ T, s ≤ t →
      ∫ w, f x s w ∂μ s + ∫ w, f y t w ∂μ t ≤
        ∫ w, f (x ⊔ y) t w ∂μ t + ∫ w, f (x ⊓ y) s w ∂μ s := by
    intro x hx y hy s hs t ht hst
    have hj := hX.supClosed hx hy
    have hk := hX.infClosed hx hy
    have := hμ s hs
    have := hμ t ht
    have hD : Monotone fun w => f (x ⊔ y) t w - f y t w := by
      intro v w hvw
      have := hd t ht (le_sup_right : y ≤ x ⊔ y) hvw ⟨hy, trivial⟩ ⟨hj, trivial⟩ ⟨hy, trivial⟩
        ⟨hj, trivial⟩
      simp only at this ⊢
      linarith
    have hDm : Measurable fun w => f (x ⊔ y) t w - f y t w := (hm _ hj t ht).sub (hm y hy t ht)
    have hDi : Integrable (fun w => f (x ⊔ y) t w - f y t w) (μ t) :=
      (hi _ hj t ht).sub (hi y hy t ht)
    have hdi : Integrable (fun w => f x s w - f (x ⊓ y) s w) (μ s) :=
      (hi x hx s hs).sub (hi _ hk s hs)
    have hle : ∀ w, f x s w - f (x ⊓ y) s w ≤ f (x ⊔ y) t w - f y t w := by
      intro w
      have := hf w (x := (x, s)) ⟨hx, hs⟩ (y := (y, t)) ⟨hy, ht⟩
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hst, inf_eq_left.2 hst] at this
      linarith
    have hle' := (stochIncreasingOn_iff.1 hS) s hs t ht hst
    have hDs : Integrable (fun w => f (x ⊔ y) t w - f y t w) (μ s) :=
      preserving_integrable hle' hD hDm hDi hdi hle
    have h1 : ∫ w, (f x s w - f (x ⊓ y) s w) ∂μ s ≤ ∫ w, (f (x ⊔ y) t w - f y t w) ∂μ s :=
      integral_mono hdi hDs hle
    have hpair : StochIncreasingOn μ {s, t} := by
      rw [stochIncreasingOn_iff] at hS ⊢
      have hsub : ∀ r ∈ ({s, t} : Set τ), r ∈ T := by
        rintro r (rfl | rfl)
        exacts [hs, ht]
      exact fun a ha b hb hab => hS a (hsub a ha) b (hsub b hb) hab
    have h2 : ∫ w, (f (x ⊔ y) t w - f y t w) ∂μ s ≤ ∫ w, (f (x ⊔ y) t w - f y t w) ∂μ t := by
      have h3 := (corollary_3_9_1_a (μ := μ) (T := {s, t}) (by
        rintro r (rfl | rfl)
        exacts [hμ _ hs, hμ _ ht])).1 hpair _ hD hDm (by
        rintro r (rfl | rfl)
        exacts [hDs, hDi])
      exact h3 (Or.inl rfl) (Or.inr rfl) hst
    rw [integral_sub (hi x hx s hs) (hi _ hk s hs)] at h1
    rw [integral_sub (hi _ hj t ht) (hi y hy t ht)] at h2
    linarith
  rintro ⟨x, s⟩ ⟨hx, hs⟩ ⟨y, t⟩ ⟨hy, ht⟩
  simp only at hx hs hy ht
  rcases le_total s t with hst | hst
  · have := key x hx y hy s hs t ht hst
    simpa only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hst, inf_eq_left.2 hst] using this
  · have := key y hy x hx t ht s hs hst
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hst, inf_eq_right.2 hst]
    rw [sup_comm x y, inf_comm x y]
    linarith

/-- Theorem 3.10.1 for submodular functions with decreasing differences in `(x, w)`. -/
theorem theorem_3_10_1_submodular {α τ E : Type*} [Lattice α] [LinearOrder τ] [Preorder E]
    [MeasurableSpace E] {X : Set α} {T : Set τ} {μ : τ → Measure E} {f : α → τ → E → ℝ}
    (hX : IsSublattice X) (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) (hS : StochIncreasingOn μ T)
    (hd : ∀ t ∈ T, DecreasingDiffOn (fun x w => f x t w) (X ×ˢ Set.univ))
    (hf : ∀ w, SubmodularOn (fun p : α × τ => f p.1 p.2 w) (X ×ˢ T))
    (hm : ∀ x ∈ X, ∀ t ∈ T, Measurable (f x t))
    (hi : ∀ x ∈ X, ∀ t ∈ T, Integrable (f x t) (μ t)) :
    SubmodularOn (fun p : α × τ => ∫ w, f p.1 p.2 w ∂μ p.2) (X ×ˢ T) := by
  have := theorem_3_10_1 (f := fun x t w => -f x t w) hX hμ hS hd hf
    (fun x hx t ht => (hm x hx t ht).neg) fun x hx t ht => (hi x hx t ht).neg
  simpa only [SubmodularOn, integral_neg] using this

/-- For a concave `φ` on the line, `φ(x - w)` has increasing differences in `(x, w)`. -/
theorem preserving_concave_sub {φ : ℝ → ℝ} (h : ConcaveOn ℝ Set.univ φ) :
    IncreasingDiffOn (fun x w => φ (x - w)) Set.univ := by
  intro x y v w hxy hvw _ _ _ _
  have := convexOn_increment (φ := fun z => -φ z) h.neg (p := x - w) (q := x - v) (d := y - x)
    trivial trivial (by linarith) (by linarith)
  simp only [show x - w + (y - x) = y - w by ring, show x - v + (y - x) = y - v by ring] at this
  simp only
  linarith

/-- **Corollary 3.10.1** (Topkis, p. 170): if `F_t` is stochastically increasing on the line and
`f(z, t)` is supermodular in `(z, t)` and concave in `z`, then `∫ f(x - w, t) dF_t(w)` is
supermodular in `(x, t)`. -/
theorem corollary_3_10_1 {τ : Type*} [LinearOrder τ] {T : Set τ} {μ : τ → Measure ℝ}
    {f : ℝ → τ → ℝ} (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) (hS : StochIncreasingOn μ T)
    (hf : SupermodularOn (fun p : ℝ × τ => f p.1 p.2) (Set.univ ×ˢ T))
    (hc : ∀ t ∈ T, ConcaveOn ℝ Set.univ fun z => f z t)
    (hi : ∀ x, ∀ t ∈ T, Integrable (fun w => f (x - w) t) (μ t)) :
    SupermodularOn (fun p : ℝ × τ => ∫ w, f (p.1 - w) p.2 ∂μ p.2) (Set.univ ×ˢ T) := by
  refine theorem_3_10_1 (f := fun x t w => f (x - w) t) isSublattice_univ hμ hS ?_ ?_ ?_
    fun x _ t ht => hi x t ht
  · intro t ht x y v w hxy hvw _ _ _ _
    exact preserving_concave_sub (hc t ht) hxy hvw trivial trivial trivial trivial
  · rintro w ⟨x, s⟩ ⟨-, hs⟩ ⟨y, t⟩ ⟨-, ht⟩
    have := hf (x := (x - w, s)) ⟨trivial, hs⟩ (y := (y - w, t)) ⟨trivial, ht⟩
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk] at this ⊢
    rwa [← max_sub_sub_right, ← min_sub_sub_right]
  · intro x _ t ht
    have h1 : Continuous fun z => f z t := by
      rw [← continuousOn_univ]
      exact (hc t ht).continuousOn isOpen_univ
    exact (h1.comp (continuous_const.sub continuous_id)).measurable

/-- **Corollary 3.10.1** for costs (Topkis, p. 170; used on p. 172): if `f(z, t)` is submodular in
`(z, t)` and convex in `z`, then `∫ f(x - w, t) dF_t(w)` is submodular in `(x, t)`. -/
theorem corollary_3_10_1_submodular {τ : Type*} [LinearOrder τ] {T : Set τ} {μ : τ → Measure ℝ}
    {f : ℝ → τ → ℝ} (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) (hS : StochIncreasingOn μ T)
    (hf : SubmodularOn (fun p : ℝ × τ => f p.1 p.2) (Set.univ ×ˢ T))
    (hc : ∀ t ∈ T, ConvexOn ℝ Set.univ fun z => f z t)
    (hi : ∀ x, ∀ t ∈ T, Integrable (fun w => f (x - w) t) (μ t)) :
    SubmodularOn (fun p : ℝ × τ => ∫ w, f (p.1 - w) p.2 ∂μ p.2) (Set.univ ×ˢ T) := by
  have := corollary_3_10_1 (f := fun z t => -f z t) hμ hS hf (fun t ht => (hc t ht).neg)
    fun x t ht => (hi x t ht).neg
  simpa only [SubmodularOn, integral_neg] using this

/-- **Corollary 3.10.2** (Topkis, p. 170): if `F_t` is stochastically increasing on `ℝⁿ` and
`f(z, t)` is supermodular in `(z, t)` and convex in each `z_i`, then `∫ f(x + w, t) dF_t(w)` is
supermodular in `(x, t)`. -/
theorem corollary_3_10_2 {ι τ : Type*} [Finite ι] [DecidableEq ι] [LinearOrder τ] {T : Set τ}
    {μ : τ → Measure (ι → ℝ)} {f : (ι → ℝ) → τ → ℝ} (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t))
    (hS : StochIncreasingOn μ T)
    (hf : SupermodularOn (fun p : (ι → ℝ) × τ => f p.1 p.2) (Set.univ ×ˢ T))
    (hc : ∀ t ∈ T, ∀ i z, ConvexOn ℝ Set.univ fun a => f (Function.update z i a) t)
    (hm : ∀ t ∈ T, Measurable fun z => f z t)
    (hi : ∀ x, ∀ t ∈ T, Integrable (fun w => f (x + w) t) (μ t)) :
    SupermodularOn (fun p : (ι → ℝ) × τ => ∫ w, f (p.1 + w) p.2 ∂μ p.2) (Set.univ ×ˢ T) := by
  refine theorem_3_10_1 (f := fun x t w => f (x + w) t) isSublattice_univ hμ hS ?_ ?_ ?_
    fun x _ t ht => hi x t ht
  · intro t ht x y v w hxy hvw _ _ _ _
    have hsm : SupermodularOn (fun z => f z t) Set.univ := by
      intro a _ b _
      have := hf (x := (a, t)) ⟨trivial, ht⟩ (y := (b, t)) ⟨trivial, ht⟩
      simpa only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_idem, inf_idem] using this
    have hid := theorem_2_6_1 hsm
    rw [← Set.pi_univ Set.univ] at hid
    have := increment_le_of_increasingDiff_convex (G := fun z => f z t) hid
      (fun i z _ => hc t ht i z) (u := x + v) (v := y + v) (δ := w - v) (by simp) (by simp)
      (by simp) (by simp) (by gcongr) (sub_nonneg.2 hvw)
    simp only [show x + v + (w - v) = x + w by abel, show y + v + (w - v) = y + w by abel] at this
    exact this
  · rintro w ⟨x, s⟩ ⟨-, hs⟩ ⟨y, t⟩ ⟨-, ht⟩
    have := hf (x := (x + w, s)) ⟨trivial, hs⟩ (y := (y + w, t)) ⟨trivial, ht⟩
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk] at this ⊢
    rwa [sup_add, inf_add]
  · intro x _ t ht
    exact (hm t ht).comp (measurable_const.add measurable_id)

end Topkis.DynamicStochastic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The stochastic inventory model (Topkis, Subsection 3.10.2, pp. 170-171)

A firm produces in the periods `1, …, m`. The net inventory level is `x` before production and `z`
after production, demand `w` has the distribution `F_{t,i}`, unsatisfied demand is backlogged, and
the next period starts with `z - w`. The book has `n` products, so that levels are in `ℝⁿ`; here
they are in an ordered vector space `E`, and `ℝ` is the case of a single product.

* `InventoryModel`: the production costs `c_i(y, t)`, the combined holding and penalty costs
  `L_i(z, t)`, the distributions of demand and the discount factor `γ = 1 / (1 + β)`.
* `InventoryModel.optCost`: the recursion (3.10.1), with a set `Y i` of possible production levels
  in period `i`. The book has `Y i = {y | 0 ≤ y}`, written `freeProduction`, and
  `InventoryModel.f` is its function `f_i(x, t)`. The other sets are used for the remark on upper
  bounds on production (p. 170).
* `WellPosed`: the integrals exist and the costs to be minimized are bounded below. It follows from
  the assumption of the book that all minima are attained: `wellPosed_of_attained`.
* `equation_3_10_1`: the recursion, with attained minima.
* `claim_3_10_minimal_cost`: `f_i(x, t)` is the minimum of the expected discounted cost over all
  production plans, where a plan may depend on all past demands. This is how the book introduces
  `f_i`.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.ComparativeStatics

/-- The data of the inventory problems (Topkis, pp. 170-171): the cost `c_i(y, t)` of producing `y`,
the expected holding and penalty cost `L_i(z, t)` at the level `z` after production, the
distribution of demand in period `i` of problem `t`, and the discount factor. -/
structure InventoryModel (E τ : Type*) [MeasurableSpace E] where
  cost : ℕ → E → τ → ℝ
  hold : ℕ → E → τ → ℝ
  demand : ℕ → τ → Measure E
  γ : ℝ

/-- The production levels of the book: every nonnegative level is possible (Topkis, p. 170). -/
abbrev freeProduction {E : Type*} [Preorder E] [Zero E] : ℕ → Set E := fun _ => Set.Ici 0

variable {E τ : Type*} [MeasurableSpace E] [AddCommGroup E]

/-- The minimal expected discounted cost of the `n` periods from period `i` on, with production
levels in `Y i` (Topkis, (3.10.1), p. 171). -/
noncomputable def InventoryModel.value (M : InventoryModel E τ) (Y : ℕ → Set E) :
    ℕ → ℕ → E → τ → ℝ
  | 0, _, _, _ => 0
  | n + 1, i, x, t => sInf ((fun z => M.cost i (z - x) t + M.hold i z t +
      M.γ * ∫ w, InventoryModel.value M Y n (i + 1) (z - w) t ∂M.demand i t) '' {z | z - x ∈ Y i})

/-- The function `f_i(x, t)` for the horizon `m`, with production levels in `Y i`. -/
noncomputable def InventoryModel.optCost (M : InventoryModel E τ) (Y : ℕ → Set E) (m i : ℕ)
    (x : E) (t : τ) : ℝ := M.value Y (m + 1 - i) i x t

/-- The function `f_i(x, t)` of the book for the horizon `m` (Topkis, p. 171). -/
noncomputable abbrev InventoryModel.f [Preorder E] (M : InventoryModel E τ) (m i : ℕ) (x : E)
    (t : τ) : ℝ := M.optCost freeProduction m i x t

/-- The expression that is minimized over `z` in (3.10.1): the expected discounted cost from period
`i` on if the level is raised from `x` to `z` and the firm proceeds optimally. -/
noncomputable def InventoryModel.levelCost (M : InventoryModel E τ) (Y : ℕ → Set E) (m i : ℕ)
    (z x : E) (t : τ) : ℝ :=
  M.cost i (z - x) t + M.hold i z t + M.γ * ∫ w, M.optCost Y m (i + 1) (z - w) t ∂M.demand i t

/-- The end of the recursion: `f_{m+1} = 0` (Topkis, p. 171). -/
theorem InventoryModel.optCost_last (M : InventoryModel E τ) (Y : ℕ → Set E) (m : ℕ) (x : E)
    (t : τ) : M.optCost Y m (m + 1) x t = 0 := by
  rw [InventoryModel.optCost, Nat.sub_self]
  rfl

/-- The recursion (3.10.1) with an infimum. -/
theorem InventoryModel.optCost_eq (M : InventoryModel E τ) (Y : ℕ → Set E) {m i : ℕ} (hi : i ≤ m)
    (x : E) (t : τ) : M.optCost Y m i x t =
      sInf ((fun z => M.levelCost Y m i z x t) '' {z | z - x ∈ Y i}) := by
  rw [InventoryModel.optCost, show m + 1 - i = (m + 1 - (i + 1)) + 1 by omega]
  rfl

/-- The **standing assumptions** for the problems `t ∈ T` with periods `1, …, m` (Topkis, pp. 169
and 171): demands have probability distributions, the expected future costs exist, and the costs
that are minimized are bounded below. -/
structure WellPosed (M : InventoryModel E τ) (Y : ℕ → Set E) (T : Set τ) (m : ℕ) : Prop where
  γ_nonneg : 0 ≤ M.γ
  probability : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, IsProbabilityMeasure (M.demand i t)
  integrable : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∀ z,
    Integrable (fun w => M.optCost Y m (i + 1) (z - w) t) (M.demand i t)
  bddBelow : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∀ x,
    BddBelow ((fun z => M.levelCost Y m i z x t) '' {z | z - x ∈ Y i})

/-- The assumption of the book that **all minima are attained** (Topkis, p. 171). -/
def MinimaAttained (M : InventoryModel E τ) (Y : ℕ → Set E) (T : Set τ) (m : ℕ) : Prop :=
  ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∀ x,
    (argminOn (fun z => M.levelCost Y m i z x t) {z | z - x ∈ Y i}).Nonempty

/-- If all minima are attained, then the costs are bounded below. -/
theorem wellPosed_of_attained {M : InventoryModel E τ} {Y : ℕ → Set E} {T : Set τ} {m : ℕ}
    (hγ : 0 ≤ M.γ) (hp : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, IsProbabilityMeasure (M.demand i t))
    (hi : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∀ z,
      Integrable (fun w => M.optCost Y m (i + 1) (z - w) t) (M.demand i t))
    (ha : MinimaAttained M Y T m) : WellPosed M Y T m := by
  refine ⟨hγ, hp, hi, fun i h1 h2 t ht x => ?_⟩
  obtain ⟨z, hz, hmin⟩ := ha h1 h2 t ht x
  refine ⟨M.levelCost Y m i z x t, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hmin y hy

/-- A minimizer attains the value of the recursion. -/
theorem InventoryModel.optCost_eq_of_mem {M : InventoryModel E τ} {Y : ℕ → Set E} {m i : ℕ}
    (hi : i ≤ m) {x z : E} {t : τ}
    (hz : z ∈ argminOn (fun z => M.levelCost Y m i z x t) {z | z - x ∈ Y i}) :
    M.optCost Y m i x t = M.levelCost Y m i z x t := by
  rw [M.optCost_eq Y hi]
  refine IsLeast.csInf_eq ⟨⟨z, hz.1, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hz.2 y hy

/-- The recursion with attained minima, for any sets of production levels. -/
theorem InventoryModel.optCost_isLeast {M : InventoryModel E τ} {Y : ℕ → Set E} {T : Set τ} {m : ℕ}
    (ha : MinimaAttained M Y T m) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) {t : τ} (ht : t ∈ T) (x : E) :
    IsLeast ((fun z => M.levelCost Y m i z x t) '' {z | z - x ∈ Y i}) (M.optCost Y m i x t) := by
  obtain ⟨z, hz⟩ := ha h1 h2 t ht x
  rw [InventoryModel.optCost_eq_of_mem h2 hz]
  refine ⟨⟨z, hz.1, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hz.2 y hy

omit [MeasurableSpace E] in
/-- With free production the possible levels after production are those above `x`. -/
theorem freeProduction_levels [PartialOrder E] [IsOrderedAddMonoid E] (i : ℕ) (x : E) :
    {z | z - x ∈ freeProduction (E := E) i} = Set.Ici x := by
  ext z
  simp

/-- **Equation (3.10.1)** (Topkis, p. 171): `f_i(x, t)` is the minimum over `z ≥ x` of the cost of
production, the expected holding and penalty cost, and the discounted expected cost of the later
periods; and `f_{m+1} = 0`. -/
theorem equation_3_10_1 [PartialOrder E] [IsOrderedAddMonoid E] {M : InventoryModel E τ} {T : Set τ}
    {m : ℕ} (ha : MinimaAttained M freeProduction T m) {t : τ} (ht : t ∈ T) (x : E) :
    (∀ i, 1 ≤ i → i ≤ m → IsLeast ((fun z => M.cost i (z - x) t + M.hold i z t +
      M.γ * ∫ w, M.f m (i + 1) (z - w) t ∂M.demand i t) '' {z | x ≤ z}) (M.f m i x t)) ∧
      M.f m (m + 1) x t = 0 := by
  refine ⟨fun i h1 h2 => ?_, M.optCost_last _ m x t⟩
  have := InventoryModel.optCost_isLeast ha h1 h2 ht x
  rwa [freeProduction_levels] at this

/-- The discount factor `γ = 1 / (1 + β)` for a discount rate `β ∈ [0, 1]` (Topkis, p. 171). -/
theorem claim_3_10_discount_factor {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    1 / (1 + β) ∈ Set.Icc (1 / 2 : ℝ) 1 :=
  ⟨one_div_le_one_div_of_le (by linarith [hβ.1]) (by linarith [hβ.2]),
    (div_le_one (by linarith [hβ.1])).2 (by linarith [hβ.1])⟩

/-- Induction from the last period back to the first one. -/
theorem inventory_backward {m : ℕ} {P : ℕ → Prop} (h0 : P (m + 1))
    (hs : ∀ i, 1 ≤ i → i ≤ m → P (i + 1) → P i) : ∀ i, 1 ≤ i → i ≤ m + 1 → P i := by
  have : ∀ n i, i + n = m + 1 → 1 ≤ i → P i := by
    intro n
    induction n with
    | zero =>
      intro i hi _
      rwa [show i = m + 1 by omega]
    | succ n ih =>
      intro i hi h1
      exact hs i h1 (by omega) (ih (i + 1) (by omega) (by omega))
  exact fun i h1 h2 => this (m + 1 - i) i (by omega) h1

/-! ### Production plans -/

/-- The expected discounted cost of `n` periods from period `i` on, when the level is raised to
`δ j h x` in period `j` if `h` lists the past demands and `x` is the level before production. -/
noncomputable def InventoryModel.planValue (M : InventoryModel E τ) (δ : ℕ → List E → E → E) :
    ℕ → ℕ → List E → E → τ → ℝ
  | 0, _, _, _, _ => 0
  | n + 1, i, h, x, t => M.cost i (δ i h x - x) t + M.hold i (δ i h x) t +
      M.γ * ∫ w, InventoryModel.planValue M δ n (i + 1) (w :: h) (δ i h x - w) t ∂M.demand i t

/-- The expected discounted cost of a plan from period `i` on, for the horizon `m`. -/
noncomputable def InventoryModel.planCost (M : InventoryModel E τ) (δ : ℕ → List E → E → E)
    (m i : ℕ) (h : List E) (x : E) (t : τ) : ℝ := M.planValue δ (m + 1 - i) i h x t

/-- The cost of a plan, period by period. -/
theorem InventoryModel.planCost_eq (M : InventoryModel E τ) (δ : ℕ → List E → E → E) {m i : ℕ}
    (hi : i ≤ m) (h : List E) (x : E) (t : τ) : M.planCost δ m i h x t =
      M.cost i (δ i h x - x) t + M.hold i (δ i h x) t +
        M.γ * ∫ w, M.planCost δ m (i + 1) (w :: h) (δ i h x - w) t ∂M.demand i t := by
  rw [InventoryModel.planCost, show m + 1 - i = (m + 1 - (i + 1)) + 1 by omega]
  rfl

variable (M : InventoryModel E τ) (Y : ℕ → Set E) in
/-- A plan is **admissible** in problem `t` if its production levels are possible and its expected
costs exist. -/
structure IsPlan (m : ℕ) (t : τ) (δ : ℕ → List E → E → E) : Prop where
  feasible : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ h x, δ i h x - x ∈ Y i
  integrable : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ h x,
    Integrable (fun w => M.planCost δ m (i + 1) (w :: h) (δ i h x - w) t) (M.demand i t)

/-- No admissible plan costs less than `f_i(x, t)`. -/
theorem InventoryModel.optCost_le_planCost {M : InventoryModel E τ} {Y : ℕ → Set E} {T : Set τ}
    {m : ℕ} (hW : WellPosed M Y T m) {t : τ} (ht : t ∈ T) {δ : ℕ → List E → E → E}
    (hδ : IsPlan M Y m t δ) : ∀ i, 1 ≤ i → i ≤ m + 1 → ∀ h x,
      M.optCost Y m i x t ≤ M.planCost δ m i h x t := by
  refine inventory_backward ?_ ?_
  · intro h x
    rw [M.optCost_last, InventoryModel.planCost, Nat.sub_self]
    rfl
  · intro i h1 h2 ih h x
    rw [M.optCost_eq Y h2, M.planCost_eq δ h2]
    refine (csInf_le (hW.bddBelow h1 h2 t ht x) ⟨δ i h x, hδ.feasible h1 h2 h x, rfl⟩).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (integral_mono
      (hW.integrable h1 h2 t ht _) (hδ.integrable h1 h2 h x) fun w => ih _ _) hW.γ_nonneg)

/-- A plan that uses a minimizer of (3.10.1) in each period is admissible and costs `f_i(x, t)`. -/
theorem InventoryModel.planCost_of_argmin {M : InventoryModel E τ} {Y : ℕ → Set E} {T : Set τ}
    {m : ℕ} (hW : WellPosed M Y T m) {t : τ} (ht : t ∈ T) {δ : ℕ → List E → E → E}
    (hδ : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ h x,
      δ i h x ∈ argminOn (fun z => M.levelCost Y m i z x t) {z | z - x ∈ Y i}) :
    IsPlan M Y m t δ ∧ ∀ i, 1 ≤ i → i ≤ m + 1 → ∀ h x,
      M.planCost δ m i h x t = M.optCost Y m i x t := by
  have key : ∀ i, 1 ≤ i → i ≤ m + 1 → ∀ h x, M.planCost δ m i h x t = M.optCost Y m i x t := by
    refine inventory_backward ?_ ?_
    · intro h x
      rw [M.optCost_last, InventoryModel.planCost, Nat.sub_self]
      rfl
    · intro i h1 h2 ih h x
      rw [InventoryModel.optCost_eq_of_mem h2 (hδ h1 h2 h x), M.planCost_eq δ h2]
      simp only [ih, InventoryModel.levelCost]
  refine ⟨⟨fun i h1 h2 h x => (hδ h1 h2 h x).1, fun i h1 h2 h x => ?_⟩, key⟩
  simp only [key (i + 1) (by omega) (by omega)]
  exact hW.integrable h1 h2 t ht _

/-- **The meaning of `f_i(x, t)`** (Topkis, p. 171): it is the minimum over all admissible plans of
the expected discounted cost of the periods `i, …, m`, given the level `x` before production. -/
theorem claim_3_10_minimal_cost {M : InventoryModel E τ} {Y : ℕ → Set E} {T : Set τ} {m : ℕ}
    (hW : WellPosed M Y T m) (ha : MinimaAttained M Y T m) {t : τ} (ht : t ∈ T) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ m + 1) (h : List E) (x : E) :
    IsLeast {c | ∃ δ, IsPlan M Y m t δ ∧ c = M.planCost δ m i h x t} (M.optCost Y m i x t) := by
  classical
  have hex : ∀ i x, ∃ z, 1 ≤ i → i ≤ m →
      z ∈ argminOn (fun z => M.levelCost Y m i z x t) {z | z - x ∈ Y i} := by
    intro i x
    by_cases hi : 1 ≤ i ∧ i ≤ m
    · obtain ⟨z, hz⟩ := ha hi.1 hi.2 t ht x
      exact ⟨z, fun _ _ => hz⟩
    · exact ⟨x, fun a b => absurd ⟨a, b⟩ hi⟩
  choose σ hσ using hex
  obtain ⟨hp, he⟩ := InventoryModel.planCost_of_argmin hW ht (δ := fun i _ x => σ i x)
    fun i a b _ x => hσ i x a b
  refine ⟨⟨_, hp, (he i h1 h2 h x).symm⟩, ?_⟩
  rintro _ ⟨δ, hδ, rfl⟩
  exact InventoryModel.optCost_le_planCost hW ht hδ i h1 h2 h x

end Topkis.DynamicStochastic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Inventory problems with a convex production cost (Topkis, Theorem 3.10.2, p. 172)

* `inventory_convex_sInf`: partial minimization of a convex function gives a convex function
  (Dantzig 1955, cited on p. 172).
* `inventory_step`: one step of the backward induction. If the cost is submodular in the level `z`
  after production, the level `x` before production and the parameter `t`, then its minimum is
  submodular in `(x, t)` and the sets of minimizers are increasing in `(x, t)`.
* `theorem_3_10_2_a`, `theorem_3_10_2_b`, `theorem_3_10_2_c`: the three parts of the theorem. The
  condition "so `m = 1`" in the book means `n = 1`: `m` is the number of periods.
* `claim_3_10_upper_bound_convex`: the same with an upper bound on production in each period, the
  modification mentioned on p. 170.

The production cost only has to be convex on the possible production levels. Sets of minimizers are
compared in the induced set order.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- **Convexity under minimization** (Topkis, p. 172, citing Dantzig 1955): if `F(z, x)` is convex
on a convex set of pairs, and bounded below on each section, and no section is empty, then the
infimum over `z` is convex in `x`. -/
theorem inventory_convex_sInf {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] {S : Set (E × F)} {φ : E → F → ℝ} (hφ : ConvexOn ℝ S fun p : E × F => φ p.1 p.2)
    (hne : ∀ x, ∃ z, (z, x) ∈ S) (hb : ∀ x, BddBelow ((fun z => φ z x) '' {z | (z, x) ∈ S})) :
    ConvexOn ℝ Set.univ fun x => sInf ((fun z => φ z x) '' {z | (z, x) ∈ S}) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb' hab => ?_⟩
  simp only [smul_eq_mul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hN : ∀ x, ((fun z => φ z x) '' {z | (z, x) ∈ S}).Nonempty := fun x =>
    Set.Nonempty.image _ (hne x)
  obtain ⟨_, ⟨u, hu, rfl⟩, hu'⟩ := Real.lt_sInf_add_pos (hN x) hε
  obtain ⟨_, ⟨v, hv, rfl⟩, hv'⟩ := Real.lt_sInf_add_pos (hN y) hε
  have h1 := hφ.1 hu hv ha hb' hab
  have h2 := hφ.2 hu hv ha hb' hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h1 h2 hu' hv'
  refine (csInf_le (hb _) ⟨a • u + b • v, h1, rfl⟩).trans (h2.trans ?_)
  have h3 := mul_le_mul_of_nonneg_left hu'.le ha
  have h4 := mul_le_mul_of_nonneg_left hv'.le hb'
  have h5 : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
  linarith

/-- The pairs of levels `(z, x)` with `z ≥ x` form a sublattice. -/
theorem inventory_free_sublattice {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] :
    IsSublattice {p : E × E | p.1 - p.2 ∈ Set.Ici (0 : E)} := by
  constructor
  · rintro ⟨z, x⟩ h ⟨z', x'⟩ h'
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, sub_nonneg] at h h'
    simpa only [Set.mem_ofPred_eq, Prod.mk_sup_mk, Set.mem_Ici, sub_nonneg] using sup_le_sup h h'
  · rintro ⟨z, x⟩ h ⟨z', x'⟩ h'
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, sub_nonneg] at h h'
    simpa only [Set.mem_ofPred_eq, Prod.mk_inf_mk, Set.mem_Ici, sub_nonneg] using inf_le_inf h h'

/-- The pairs of levels `(z, x)` with `x ≤ z ≤ x + u` form a sublattice. -/
theorem inventory_bounded_sublattice {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    (u : E) : IsSublattice {p : E × E | p.1 - p.2 ∈ Set.Icc 0 u} := by
  constructor
  · rintro ⟨z, x⟩ h ⟨z', x'⟩ h'
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, sub_nonneg, sub_le_iff_le_add'] at h h'
    simp only [Set.mem_ofPred_eq, Prod.mk_sup_mk, Set.mem_Icc, sub_nonneg, sub_le_iff_le_add']
    refine ⟨sup_le_sup h.1 h'.1, ?_⟩
    rw [sup_add]
    exact sup_le_sup h.2 h'.2
  · rintro ⟨z, x⟩ h ⟨z', x'⟩ h'
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, sub_nonneg, sub_le_iff_le_add'] at h h'
    simp only [Set.mem_ofPred_eq, Prod.mk_inf_mk, Set.mem_Icc, sub_nonneg, sub_le_iff_le_add']
    refine ⟨inf_le_inf h.1 h'.1, ?_⟩
    rw [inf_add]
    exact inf_le_inf h.2 h'.2

/-- For a single product and an interval `Y` of production levels, the pairs `(z, x)` with
`z - x ∈ Y` form a sublattice. -/
theorem inventory_interval_sublattice {Y : Set ℝ} (hY : Y.OrdConnected) :
    IsSublattice {p : ℝ × ℝ | p.1 - p.2 ∈ Y} := by
  have key : ∀ z x z' x' : ℝ, z - x ∈ Y → z' - x' ∈ Y →
      z ⊔ z' - x ⊔ x' ∈ Y ∧ z ⊓ z' - x ⊓ x' ∈ Y := by
    intro z x z' x' h h'
    rcases le_total z z' with h1 | h1 <;> rcases le_total x x' with h2 | h2 <;>
      simp only [sup_of_le_left, sup_of_le_right, inf_of_le_left, inf_of_le_right, h1, h2, h, h',
        and_self]
    · exact ⟨hY.out h h' ⟨by linarith, by linarith⟩, hY.out h h' ⟨by linarith, by linarith⟩⟩
    · exact ⟨hY.out h' h ⟨by linarith, by linarith⟩, hY.out h' h ⟨by linarith, by linarith⟩⟩
  exact ⟨fun p hp q hq => (key _ _ _ _ hp hq).1, fun p hp q hq => (key _ _ _ _ hp hq).2⟩

/-- **One step of the backward induction** (Topkis, pp. 172-174, by Theorems 2.7.6 and 2.8.2). If
the pairs `(z, x)` with `z - x ∈ Y` form a sublattice and `F(z, (x, t))` is submodular, then the
minimum over `z` is submodular in `(x, t)` and the sets of minimizers are increasing in `(x, t)`. -/
theorem inventory_step {E τ : Type*} [AddCommGroup E] [Lattice E] [LinearOrder τ] {Y : Set E}
    (hY : IsSublattice {p : E × E | p.1 - p.2 ∈ Y}) (hne : Y.Nonempty) {T : Set τ}
    {F : E → E × τ → ℝ}
    (hF : SubmodularOn (fun p : E × (E × τ) => F p.1 p.2) {p | p.1 - p.2.1 ∈ Y ∧ p.2.2 ∈ T}) :
    ((∀ q ∈ Set.univ ×ˢ T, BddBelow ((fun z => F z q) '' {z | z - q.1 ∈ Y})) →
      SubmodularOn (fun q => sInf ((fun z => F z q) '' {z | z - q.1 ∈ Y})) (Set.univ ×ˢ T)) ∧
      IncreasingCorrOn (fun q : E × τ => argminOn (fun z => F z q) {z | z - q.1 ∈ Y})
        (Set.univ ×ˢ T) := by
  set S : Set (E × (E × τ)) := {p | p.1 - p.2.1 ∈ Y ∧ p.2.2 ∈ T} with hS
  have hSl : IsSublattice S := by
    constructor
    · rintro ⟨z, x, s⟩ ⟨h, hs⟩ ⟨z', x', s'⟩ ⟨h', hs'⟩
      exact ⟨hY.supClosed (a := (z, x)) h (b := (z', x')) h', LinearOrder.supClosed T hs hs'⟩
    · rintro ⟨z, x, s⟩ ⟨h, hs⟩ ⟨z', x', s'⟩ ⟨h', hs'⟩
      exact ⟨hY.infClosed (a := (z, x)) h (b := (z', x')) h', LinearOrder.infClosed T hs hs'⟩
  have hsec : ∀ q ∈ (Set.univ ×ˢ T : Set (E × τ)), sectionAt S q = {z | z - q.1 ∈ Y} := by
    rintro ⟨x, t⟩ ⟨-, ht⟩
    ext z
    exact ⟨fun h => h.1, fun h => ⟨h, ht⟩⟩
  have hproj : Prod.snd '' S = Set.univ ×ˢ T := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨p, hp, he⟩
      rw [← he]
      exact ⟨trivial, hp.2⟩
    · rintro ⟨-, ht⟩
      obtain ⟨y, hy⟩ := hne
      exact ⟨(y + x, x, t), ⟨by simpa using hy, ht⟩, rfl⟩
  constructor
  · intro hb
    have h := theorem_2_7_6_min hSl hF (by
      rw [hproj]
      intro q hq
      rw [hsec q hq]
      exact hb q hq)
    rw [hproj] at h
    intro p hp q hq
    have hp' : p ⊔ q ∈ (Set.univ ×ˢ T : Set (E × τ)) := ⟨trivial, LinearOrder.supClosed T hp.2 hq.2⟩
    have hq' : p ⊓ q ∈ (Set.univ ×ˢ T : Set (E × τ)) := ⟨trivial, LinearOrder.infClosed T hp.2 hq.2⟩
    have := h hp hq
    simpa only [partialInf, hsec p hp, hsec q hq, hsec _ hp', hsec _ hq'] using this
  · intro p hp q hq hpq a ha b hb
    have h := theorem_2_8_2_min (f := F) hSl hF
    have h1 : minimalSolutions F (sectionAt S) p =
        argminOn (fun z => F z p) {z | z - p.1 ∈ Y} := by
      rw [minimalSolutions, hsec p hp]
    have h2 : minimalSolutions F (sectionAt S) q =
        argminOn (fun z => F z q) {z | z - q.1 ∈ Y} := by
      rw [minimalSolutions, hsec q hq]
    have h3 := h (s := p) (by rw [Set.mem_ofPred_eq, h1]; exact ⟨a, ha⟩) (t := q)
      (by rw [Set.mem_ofPred_eq, h2]; exact ⟨b, hb⟩) hpq
    rw [h1, h2] at h3
    exact h3 ha hb

/-- A function of the first and the third variable that is submodular on `E × T` is submodular in
all three variables. -/
theorem inventory_lift {E τ : Type*} [Lattice E] [Sub E] [LinearOrder τ] {Y : Set E} {T : Set τ}
    {G : E → τ → ℝ} (hG : SubmodularOn (fun p : E × τ => G p.1 p.2) (Set.univ ×ˢ T)) :
    SubmodularOn (fun p : E × (E × τ) => G p.1 p.2.2) {p | p.1 - p.2.1 ∈ Y ∧ p.2.2 ∈ T} := by
  rintro ⟨z, x, s⟩ ⟨-, hs⟩ ⟨z', x', s'⟩ ⟨-, hs'⟩
  exact hG (x := (z, s)) ⟨trivial, hs⟩ (y := (z', s')) ⟨trivial, hs'⟩

/-- A convex production cost `c(z - x)` is submodular in `(z, x)` (Topkis, p. 172, by part (b) of
Lemma 2.6.2). -/
theorem inventory_cost_submodular {Y : Set ℝ} {c : ℝ → ℝ} (hc : ConvexOn ℝ Y c) :
    SubmodularOn (fun p : ℝ × ℝ => c (p.1 - p.2)) {p | p.1 - p.2 ∈ Y} := by
  have key : ∀ z x z' x' : ℝ, z - x ∈ Y → z' - x' ∈ Y → z ≤ z' → x' ≤ x →
      c (z' - x) + c (z - x') ≤ c (z - x) + c (z' - x') := by
    intro z x z' x' h h' h1 h2
    have := convexOn_increment hc (p := z - x) (q := z' - x) (d := x - x') h
      (by rwa [show z' - x + (x - x') = z' - x' by ring]) (by linarith) (by linarith)
    rw [show z - x + (x - x') = z - x' by ring, show z' - x + (x - x') = z' - x' by ring] at this
    linarith
  rintro ⟨z, x⟩ h ⟨z', x'⟩ h'
  simp only [Set.mem_ofPred_eq] at h h'
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
  rcases le_total z z' with h1 | h1 <;> rcases le_total x x' with h2 | h2 <;>
    simp only [sup_of_le_left, sup_of_le_right, inf_of_le_left, inf_of_le_right, h1, h2]
  · linarith
  · have := key z x z' x' h h' h1 h2
    linarith
  · have := key z' x' z x h' h h1 h2
    linarith
  · linarith

/-- The expected cost of the later periods is convex in the level after production. -/
theorem inventory_future_convex {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    {μ : Measure E} {V : E → ℝ} (hV : ConvexOn ℝ Set.univ V)
    (hi : ∀ z, Integrable (fun w => V (z - w)) μ) :
    ConvexOn ℝ Set.univ fun z => ∫ w, V (z - w) ∂μ := by
  have h := claim_2_6_concave_expected_value (μ := μ) (g := fun z w => -V (z - w)) convex_univ
    (fun z _ => (hi z).neg) (fun w => by
      refine ConvexOn.neg ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      have h1 := hV.2 (Set.mem_univ (x - w)) (Set.mem_univ (y - w)) ha hb hab
      have h2 : a • (x - w) + b • (y - w) = a • x + b • y - w := by
        have h3 : w = a • w + b • w := by rw [← add_smul, hab, one_smul]
        conv_rhs => rw [h3]
        module
      rwa [h2] at h1)
  convert h.neg using 1
  ext z
  simp [integral_neg]

/-- One step of the induction for convexity: if `f_{i+1}(x, t)` is convex in `x`, then so is
`f_i(x, t)`. -/
theorem inventory_convex_one {E τ : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    {M : InventoryModel E τ} {Y : ℕ → Set E} {m i : ℕ} (h2 : i ≤ m) {t : τ} (hγ : 0 ≤ M.γ)
    (hi : ∀ z, Integrable (fun w => M.optCost Y m (i + 1) (z - w) t) (M.demand i t))
    (hb : ∀ x, BddBelow ((fun z => M.levelCost Y m i z x t) '' {z | z - x ∈ Y i}))
    (hne : (Y i).Nonempty) (hc : ConvexOn ℝ (Y i) fun y => M.cost i y t)
    (hL : ConvexOn ℝ Set.univ fun z => M.hold i z t)
    (ih : ConvexOn ℝ Set.univ fun x => M.optCost Y m (i + 1) x t) :
    ConvexOn ℝ Set.univ fun x => M.optCost Y m i x t := by
  have hsub : ∀ (a b : ℝ) (p q : E × E), (a • p + b • q).1 - (a • p + b • q).2 =
      a • (p.1 - p.2) + b • (q.1 - q.2) := by
    intro a b p q
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    module
  have hS : Convex ℝ {p : E × E | p.1 - p.2 ∈ Y i} := by
    intro p hp q hq a b ha hb hab
    rw [Set.mem_ofPred_eq, hsub]
    exact hc.1 hp hq ha hb hab
  have hG := hL.add ((inventory_future_convex ih hi).smul hγ)
  have hφ : ConvexOn ℝ {p : E × E | p.1 - p.2 ∈ Y i}
      fun p : E × E => M.levelCost Y m i p.1 p.2 t := by
    refine ⟨hS, fun p hp q hq a b ha hb hab => ?_⟩
    have h3 := hc.2 hp hq ha hb hab
    have h4 := hG.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
    rw [← hsub] at h3
    simp only [Pi.add_apply, smul_eq_mul, Prod.fst_add, Prod.smul_fst] at h3 h4
    simp only [InventoryModel.levelCost, smul_eq_mul, Prod.fst_add, Prod.smul_fst]
    linarith
  have := inventory_convex_sInf (φ := fun z x => M.levelCost Y m i z x t) hφ (fun x => by
    obtain ⟨y, hy⟩ := hne
    exact ⟨y + x, by simpa using hy⟩) hb
  simp only [M.optCost_eq Y h2]
  exact this

/-- **Convexity of the minimal cost** for several products and any convex sets of production levels
(the argument for part (a) of Theorem 3.10.2, Topkis, p. 172): if production costs and holding and
penalty costs are convex, then each `f_i(x, t)` is convex in `x`. -/
theorem inventory_convex {E τ : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    {M : InventoryModel E τ} {Y : ℕ → Set E} {T : Set τ} {m : ℕ} (hW : WellPosed M Y T m)
    (hne : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → (Y i).Nonempty) {t : τ} (ht : t ∈ T)
    (hc : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ConvexOn ℝ (Y i) fun y => M.cost i y t)
    (hL : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ConvexOn ℝ Set.univ fun z => M.hold i z t) :
    ∀ i, 1 ≤ i → i ≤ m + 1 → ConvexOn ℝ Set.univ fun x => M.optCost Y m i x t := by
  refine inventory_backward ?_ ?_
  · simp only [M.optCost_last]
    exact convexOn_const 0 convex_univ
  · intro i h1 h2 ih
    exact inventory_convex_one h2 hW.γ_nonneg (hW.integrable h1 h2 t ht) (hW.bddBelow h1 h2 t ht)
      (hne h1 h2) (hc h1 h2) (hL h1 h2) ih

variable {τ : Type*} [LinearOrder τ] (M : InventoryModel ℝ τ) (Y : ℕ → Set ℝ) in
/-- The **conditions of Theorem 3.10.2** (Topkis, p. 172) for a single product, with production
levels in `Y i`: the production cost is convex and does not depend on `t`, the holding and penalty
cost is convex in the level and submodular, and demand is stochastically increasing in `t`. -/
structure ConvexCostConditions (T : Set τ) (m : ℕ) : Prop where
  nonempty : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → (Y i).Nonempty
  cost_convex : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ConvexOn ℝ (Y i) fun y => M.cost i y t
  cost_indep : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ s ∈ T, ∀ t ∈ T, ∀ y ∈ Y i, M.cost i y s = M.cost i y t
  hold_convex : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ConvexOn ℝ Set.univ fun z => M.hold i z t
  hold_submodular : ∀ ⦃i⦄, 1 ≤ i → i ≤ m →
    SubmodularOn (fun p : ℝ × τ => M.hold i p.1 p.2) (Set.univ ×ˢ T)
  demand_increasing : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → StochIncreasingOn (M.demand i) T

/-- The induction step of Theorem 3.10.2: the cost that is minimized is submodular in the level
after production, the level before production and the parameter. -/
theorem inventory_convex_step {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ} {Y : ℕ → Set ℝ}
    {T : Set τ} {m : ℕ} (hW : WellPosed M Y T m) (hC : ConvexCostConditions M Y T m) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ m)
    (hs : SubmodularOn (fun p : ℝ × τ => M.optCost Y m (i + 1) p.1 p.2) (Set.univ ×ˢ T)) :
    SubmodularOn (fun p : ℝ × (ℝ × τ) => M.levelCost Y m i p.1 p.2.1 p.2.2)
      {p | p.1 - p.2.1 ∈ Y i ∧ p.2.2 ∈ T} := by
  have hfut := corollary_3_10_1_submodular (hW.probability h1 h2) (hC.demand_increasing h1 h2) hs
    (fun t ht => inventory_convex hW hC.nonempty ht (fun j a b => hC.cost_convex a b t ht)
      (fun j a b => hC.hold_convex a b t ht) (i + 1) (by omega) (by omega))
    fun z t ht => hW.integrable h1 h2 t ht z
  have hlift := inventory_lift (Y := Y i) (hC.hold_submodular h1 h2)
  have hlift' := inventory_lift (Y := Y i)
    (G := fun z t => ∫ w, M.optCost Y m (i + 1) (z - w) t ∂M.demand i t) hfut
  rintro ⟨z, x, s⟩ ⟨h, hs⟩ ⟨z', x', s'⟩ ⟨h', hs'⟩
  simp only at h h' hs hs'
  have hj : s ⊔ s' ∈ T := LinearOrder.supClosed T hs hs'
  have hk : s ⊓ s' ∈ T := LinearOrder.infClosed T hs hs'
  have hY := inventory_interval_sublattice (hC.cost_convex h1 h2 s hs).1.ordConnected
  have e1 := hlift (x := (z, x, s)) ⟨h, hs⟩ (y := (z', x', s')) ⟨h', hs'⟩
  have e2 := mul_le_mul_of_nonneg_left
    (hlift' (x := (z, x, s)) ⟨h, hs⟩ (y := (z', x', s')) ⟨h', hs'⟩) hW.γ_nonneg
  have e3 := inventory_cost_submodular (hC.cost_convex h1 h2 s hs) (x := (z, x)) h
    (y := (z', x')) h'
  have c1 := hC.cost_indep h1 h2 s' hs' s hs _ h'
  have c2 := hC.cost_indep h1 h2 _ hj s hs _ (hY.supClosed (a := (z, x)) h (b := (z', x')) h')
  have c3 := hC.cost_indep h1 h2 _ hk s hs _ (hY.infClosed (a := (z, x)) h (b := (z', x')) h')
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, InventoryModel.levelCost] at e1 e2 e3 c1 c2 c3 ⊢
  rw [c1, c2, c3]
  linarith

/-- Theorem 3.10.2 for any intervals of production levels. -/
theorem inventory_convex_cost {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ} {Y : ℕ → Set ℝ}
    {T : Set τ} {m : ℕ} (hW : WellPosed M Y T m) (hC : ConvexCostConditions M Y T m) :
    (∀ i, 1 ≤ i → i ≤ m + 1 → ∀ t ∈ T, ConvexOn ℝ Set.univ fun x => M.optCost Y m i x t) ∧
    (∀ i, 1 ≤ i → i ≤ m + 1 →
      SubmodularOn (fun p : ℝ × τ => M.optCost Y m i p.1 p.2) (Set.univ ×ˢ T)) ∧
    ∀ i, 1 ≤ i → i ≤ m → IncreasingCorrOn (fun p : ℝ × τ =>
      argminOn (fun z => M.levelCost Y m i z p.1 p.2) {z | z - p.1 ∈ Y i}) (Set.univ ×ˢ T) := by
  have hY : ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ T, IsSublattice {p : ℝ × ℝ | p.1 - p.2 ∈ Y i} :=
    fun i h1 h2 t ht => inventory_interval_sublattice (hC.cost_convex h1 h2 t ht).1.ordConnected
  have hb : ∀ i, 1 ≤ i → i ≤ m + 1 →
      SubmodularOn (fun p : ℝ × τ => M.optCost Y m i p.1 p.2) (Set.univ ×ˢ T) := by
    refine inventory_backward ?_ ?_
    · intro p _ q _
      simp only [M.optCost_last]
      norm_num
    · intro i h1 h2 ih p hp q hq
      have h := (inventory_step (hY i h1 h2 p.2 hp.2) (hC.nonempty h1 h2)
        (F := fun z q => M.levelCost Y m i z q.1 q.2) (inventory_convex_step hW hC h1 h2 ih)).1
        fun q hq => hW.bddBelow h1 h2 q.2 hq.2 q.1
      simp only [M.optCost_eq Y h2]
      exact h hp hq
  refine ⟨fun i h1 h2 t ht => inventory_convex hW hC.nonempty ht
    (fun j a b => hC.cost_convex a b t ht) (fun j a b => hC.hold_convex a b t ht) i h1 h2, hb, ?_⟩
  intro i h1 h2 p hp q hq hpq
  exact (inventory_step (hY i h1 h2 p.2 hp.2) (hC.nonempty h1 h2)
    (F := fun z q => M.levelCost Y m i z q.1 q.2)
    (inventory_convex_step hW hC h1 h2 (hb (i + 1) (by omega) (by omega)))).2 hp hq hpq

/-- **Theorem 3.10.2(a)** (Topkis, p. 172): `f_i(x, t)` is convex in `x` for each `t`. -/
theorem theorem_3_10_2_a {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ} {T : Set τ} {m : ℕ}
    (hW : WellPosed M freeProduction T m) (hC : ConvexCostConditions M freeProduction T m) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ m + 1) {t : τ} (ht : t ∈ T) :
    ConvexOn ℝ Set.univ fun x => M.f m i x t := (inventory_convex_cost hW hC).1 i h1 h2 t ht

/-- **Theorem 3.10.2(b)** (Topkis, p. 172): `f_i(x, t)` is submodular in `(x, t)`. -/
theorem theorem_3_10_2_b {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ} {T : Set τ} {m : ℕ}
    (hW : WellPosed M freeProduction T m) (hC : ConvexCostConditions M freeProduction T m) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ m + 1) :
    SubmodularOn (fun p : ℝ × τ => M.f m i p.1 p.2) (Set.univ ×ˢ T) :=
  (inventory_convex_cost hW hC).2.1 i h1 h2

/-- **Theorem 3.10.2(c)** (Topkis, p. 172): the set of optimal levels after production is increasing
in the level `x` before production and the parameter `t`. -/
theorem theorem_3_10_2_c {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ} {T : Set τ} {m : ℕ}
    (hW : WellPosed M freeProduction T m) (hC : ConvexCostConditions M freeProduction T m) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ m) :
    IncreasingCorrOn (fun p : ℝ × τ => argminOn (fun z => M.cost i (z - p.1) p.2 + M.hold i z p.2 +
      M.γ * ∫ w, M.f m (i + 1) (z - w) p.2 ∂M.demand i p.2) {z | p.1 ≤ z}) (Set.univ ×ˢ T) := by
  have := (inventory_convex_cost hW hC).2.2 i h1 h2
  simp only [freeProduction_levels] at this
  exact this

/-- **An upper bound on production** in Theorem 3.10.2 (Topkis, p. 170): if at most `u i ≥ 0` can be
produced in period `i`, where `u i` does not depend on the parameter, then the three conclusions
still hold. -/
theorem claim_3_10_upper_bound_convex {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ}
    {T : Set τ} {m : ℕ} {u : ℕ → ℝ} (hW : WellPosed M (fun i => Set.Icc 0 (u i)) T m)
    (hC : ConvexCostConditions M (fun i => Set.Icc 0 (u i)) T m) :
    (∀ i, 1 ≤ i → i ≤ m + 1 → ∀ t ∈ T,
      ConvexOn ℝ Set.univ fun x => M.optCost (fun i => Set.Icc 0 (u i)) m i x t) ∧
    (∀ i, 1 ≤ i → i ≤ m + 1 → SubmodularOn
      (fun p : ℝ × τ => M.optCost (fun i => Set.Icc 0 (u i)) m i p.1 p.2) (Set.univ ×ˢ T)) ∧
    ∀ i, 1 ≤ i → i ≤ m → IncreasingCorrOn (fun p : ℝ × τ =>
      argminOn (fun z => M.levelCost (fun i => Set.Icc 0 (u i)) m i z p.1 p.2)
        (Set.Icc p.1 (p.1 + u i))) (Set.univ ×ˢ T) := by
  have := inventory_convex_cost hW hC
  have he : ∀ (i : ℕ) (x : ℝ), {z | z - x ∈ Set.Icc 0 (u i)} = Set.Icc x (x + u i) := by
    intro i x
    ext z
    simp [add_comm x]
  simpa only [he] using this

end Topkis.DynamicStochastic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Inventory problems with a linear production cost (Topkis, pp. 172-174)

The production cost is `c_{t,i} · y`, and `g_i(x, t) = f_i(x, t) + c_{t,i} · x`, with
`c_{t,m+1} = 0`.

* `InventoryModel.postCost`: the cost `c_{t,i} · z + L_i(z, t) + γ ∫ f_{i+1}(z - w, t) dF_{t,i}(w)`
  of the level `z` after production, which does not contain the level `x` before production.
* `equation_3_10_2`, `equation_3_10_2_single`: the recursion for `g_i`.
* `theorem_3_10_3_a`, `theorem_3_10_3_b`, `theorem_3_10_3_c`: a single product ("so `m = 1`" in the
  book means `n = 1`).
* `theorem_3_10_4_a`, `theorem_3_10_4_b`: several products, with a distribution of demand that does
  not depend on the parameter, and without convexity.
* `claim_3_10_upper_bound_single`, `claim_3_10_upper_bound_several`: upper bounds on production.
* `claim_3_10_initial_inventory` and its companions: the optimal levels after production are
  increasing in the level before production, for a fixed problem.

The recursion (3.10.2) uses the mean demand of the periods before the last one, so finite means are
a hypothesis.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- The expected discounted cost of the level `z` after production, if production costs are linear
with the unit cost given by `k`, apart from the value `k x` of the level before production. -/
noncomputable def InventoryModel.postCost {E τ : Type*} [MeasurableSpace E] [AddCommGroup E]
    (M : InventoryModel E τ) (Y : ℕ → Set E) (k : E → ℝ) (m i : ℕ) (z : E) (t : τ) : ℝ :=
  k z + M.hold i z t + M.γ * ∫ w, M.optCost Y m (i + 1) (z - w) t ∂M.demand i t

/-- An infimum of a function plus a constant. -/
theorem inventory_sInf_add {α : Type*} {S : Set α} {φ : α → ℝ} (hne : S.Nonempty)
    (hb : BddBelow (φ '' S)) (c : ℝ) :
    sInf ((fun z => φ z + c) '' S) = sInf (φ '' S) + c := by
  refine IsGLB.csInf_eq ⟨?_, fun b h => ?_⟩ (hne.image _)
  · rintro _ ⟨z, hz, rfl⟩
    exact add_le_add (csInf_le hb ⟨z, hz, rfl⟩) le_rfl
  · rw [← sub_le_iff_le_add]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact sub_le_iff_le_add.2 (h ⟨z, hz, rfl⟩)

/-- With a linear production cost, the cost that is minimized in (3.10.1) is the cost of the level
after production minus the value of the level before production. -/
theorem inventory_level_eq {E τ : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    {M : InventoryModel E τ} {Y : ℕ → Set E} {m i : ℕ} {t : τ} {k : E →ₗ[ℝ] ℝ}
    (hk : ∀ y ∈ Y i, M.cost i y t = k y) {x z : E} (hz : z - x ∈ Y i) :
    M.levelCost Y m i z x t = M.postCost Y k m i z t + -k x := by
  rw [InventoryModel.levelCost, InventoryModel.postCost, hk _ hz, map_sub]
  ring

/-- The cost of the level after production in terms of `g_{i+1}`, as in (3.10.2). -/
theorem inventory_post_eq {E τ : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    {M : InventoryModel E τ} {Y : ℕ → Set E} {m i : ℕ} {t : τ} (k k' : E →ₗ[ℝ] ℝ)
    [IsProbabilityMeasure (M.demand i t)] {z : E}
    (hi : Integrable (fun w => M.optCost Y m (i + 1) (z - w) t) (M.demand i t))
    (hk' : Integrable (fun w => k' w) (M.demand i t)) :
    M.postCost Y k m i z t = (k z - M.γ * k' z) + M.hold i z t +
      M.γ * ∫ w, (M.optCost Y m (i + 1) (z - w) t + k' (z - w)) ∂M.demand i t +
      M.γ * ∫ w, k' w ∂M.demand i t := by
  have h1 : ∫ w, (M.optCost Y m (i + 1) (z - w) t + k' (z - w)) ∂M.demand i t =
      ∫ w, M.optCost Y m (i + 1) (z - w) t ∂M.demand i t +
        (k' z - ∫ w, k' w ∂M.demand i t) := by
    simp only [map_sub]
    refine (integral_add hi ((integrable_const (k' z)).sub hk')).trans ?_
    congr 1
    refine (integral_sub (integrable_const (k' z)) hk').trans ?_
    simp
  rw [h1, InventoryModel.postCost]
  ring

/-- A linear term whose coefficient is decreasing in `t` is submodular in `(z, t)` (Topkis, pp.
173-174, by Corollary 2.6.1). -/
theorem inventory_linear_submodular {E τ : Type*} [AddCommGroup E] [Module ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [LinearOrder τ] {T : Set τ} {d : τ → E → ℝ}
    (hadd : ∀ t x y, d t (x - y) = d t x - d t y)
    (hd : ∀ s ∈ T, ∀ t ∈ T, s ≤ t → ∀ y, 0 ≤ y → d t y ≤ d s y) :
    SubmodularOn (fun p : E × τ => d p.2 p.1) (Set.univ ×ˢ T) := by
  have key : ∀ x y : E, ∀ s ∈ T, ∀ t ∈ T, s ≤ t →
      d t (x ⊔ y) + d s (x ⊓ y) ≤ d s x + d t y := by
    intro x y s hs t ht hst
    have h1 := hd s hs t ht hst (x ⊔ y - y) (sub_nonneg.2 le_sup_right)
    have h2 : x ⊔ y - y = x - x ⊓ y := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm, inf_add_sup]
    have h3 := hadd s x (x ⊓ y)
    rw [← h2] at h3
    rw [hadd t] at h1
    linarith
  rintro ⟨x, s⟩ ⟨-, hs⟩ ⟨y, t⟩ ⟨-, ht⟩
  simp only at hs ht
  rcases le_total s t with h | h
  · have := key x y s hs t ht h
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 h, inf_eq_left.2 h]
    linarith
  · have := key y x t ht s hs h
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 h, inf_eq_right.2 h]
    rw [sup_comm x y, inf_comm x y]
    linarith

/-- The induction step of Theorems 3.10.3 and 3.10.4 (Topkis, pp. 173-174): if the expectation of
`g_{i+1}(z - w, t)` is submodular in `(z, t)`, then so is the cost of the level after production. -/
theorem inventory_post_submodular {E τ : Type*} [AddCommGroup E] [Module ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [MeasurableSpace E] [LinearOrder τ] {M : InventoryModel E τ}
    {Y : ℕ → Set E} {T : Set τ} {m i : ℕ} (hW : WellPosed M Y T m) (h1 : 1 ≤ i) (h2 : i ≤ m)
    {k k' : τ → E →ₗ[ℝ] ℝ} (hk' : ∀ t ∈ T, Integrable (fun w => k' t w) (M.demand i t))
    (hd : ∀ s ∈ T, ∀ t ∈ T, s ≤ t → ∀ y, 0 ≤ y →
      k t y - M.γ * k' t y ≤ k s y - M.γ * k' s y)
    (hL : SubmodularOn (fun p : E × τ => M.hold i p.1 p.2) (Set.univ ×ˢ T))
    (hg : SubmodularOn (fun p : E × τ => ∫ w, (M.optCost Y m (i + 1) (p.1 - w) p.2 +
      k' p.2 (p.1 - w)) ∂M.demand i p.2) (Set.univ ×ˢ T)) :
    SubmodularOn (fun p : E × τ => M.postCost Y (k p.2) m i p.1 p.2) (Set.univ ×ˢ T) := by
  have hlin := inventory_linear_submodular (T := T) (d := fun t y => k t y - M.γ * k' t y)
    (fun t x y => by simp only [map_sub]; ring) hd
  have he : ∀ q ∈ (Set.univ ×ˢ T : Set (E × τ)), M.postCost Y (k q.2) m i q.1 q.2 = _ :=
    fun q hq => by
      have := hW.probability h1 h2 q.2 hq.2
      exact inventory_post_eq (k q.2) (k' q.2) (hW.integrable h1 h2 q.2 hq.2 q.1) (hk' q.2 hq.2)
  intro p hp q hq
  have hj : p ⊔ q ∈ (Set.univ ×ˢ T : Set (E × τ)) := ⟨trivial, LinearOrder.supClosed T hp.2 hq.2⟩
  have hm : p ⊓ q ∈ (Set.univ ×ˢ T : Set (E × τ)) := ⟨trivial, LinearOrder.infClosed T hp.2 hq.2⟩
  have e1 := hlin hp hq
  have e2 := hL hp hq
  have e3 := mul_le_mul_of_nonneg_left (hg hp hq) hW.γ_nonneg
  have e4 : ∀ ψ : τ → ℝ, ψ (p ⊔ q).2 + ψ (p ⊓ q).2 = ψ p.2 + ψ q.2 := by
    intro ψ
    rw [Prod.snd_sup, Prod.snd_inf]
    rcases le_total p.2 q.2 with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h, add_comm]
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
  have e5 := e4 fun t => M.γ * ∫ w, k' t w ∂M.demand i t
  simp only [he p hp, he q hq, he _ hj, he _ hm] at e1 e2 e3 e5 ⊢
  linarith

/-- The conclusion of the induction step: `g_i` is submodular and the sets of optimal levels are
increasing, if the cost of the level after production is submodular. -/
theorem inventory_linear_conclusion {E τ : Type*} [AddCommGroup E] [Module ℝ E] [Lattice E]
    [MeasurableSpace E] [LinearOrder τ] {M : InventoryModel E τ} {Y : ℕ → Set E} {T : Set τ}
    {m i : ℕ} (hW : WellPosed M Y T m) (h1 : 1 ≤ i) (h2 : i ≤ m)
    (hY : IsSublattice {p : E × E | p.1 - p.2 ∈ Y i}) (hne : (Y i).Nonempty)
    {k : τ → E →ₗ[ℝ] ℝ} (hk : ∀ t ∈ T, ∀ y ∈ Y i, M.cost i y t = k t y)
    (hs : SubmodularOn (fun p : E × τ => M.postCost Y (k p.2) m i p.1 p.2) (Set.univ ×ˢ T)) :
    SubmodularOn (fun p : E × τ => M.optCost Y m i p.1 p.2 + k p.2 p.1) (Set.univ ×ˢ T) ∧
      IncreasingCorrOn (fun p : E × τ => argminOn (fun z => M.postCost Y (k p.2) m i z p.2)
        {z | z - p.1 ∈ Y i}) (Set.univ ×ˢ T) := by
  have hstep := inventory_step hY hne (F := fun z q => M.postCost Y (k q.2) m i z q.2)
    (inventory_lift (Y := Y i) (G := fun z t => M.postCost Y (k t) m i z t) hs)
  refine ⟨?_, hstep.2⟩
  have hne' : ∀ x : E, ({z | z - x ∈ Y i} : Set E).Nonempty := fun x => by
    obtain ⟨y, hy⟩ := hne
    exact ⟨y + x, by simpa using hy⟩
  have himg : ∀ q ∈ (Set.univ ×ˢ T : Set (E × τ)),
      (fun z => M.postCost Y (k q.2) m i z q.2) '' {z | z - q.1 ∈ Y i} =
        (fun z => M.levelCost Y m i z q.1 q.2 + k q.2 q.1) '' {z | z - q.1 ∈ Y i} := by
    intro q hq
    refine Set.image_congr fun z hz => ?_
    rw [inventory_level_eq (hk q.2 hq.2) hz]
    ring
  have hval : ∀ q ∈ (Set.univ ×ˢ T : Set (E × τ)), M.optCost Y m i q.1 q.2 + k q.2 q.1 =
      sInf ((fun z => M.postCost Y (k q.2) m i z q.2) '' {z | z - q.1 ∈ Y i}) := by
    intro q hq
    rw [himg q hq, inventory_sInf_add (hne' q.1) (hW.bddBelow h1 h2 q.2 hq.2 q.1),
      M.optCost_eq Y h2]
  have hb : ∀ q ∈ (Set.univ ×ˢ T : Set (E × τ)),
      BddBelow ((fun z => M.postCost Y (k q.2) m i z q.2) '' {z | z - q.1 ∈ Y i}) := by
    intro q hq
    rw [himg q hq]
    obtain ⟨b, hb⟩ := hW.bddBelow h1 h2 q.2 hq.2 q.1
    refine ⟨b + k q.2 q.1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact add_le_add (hb ⟨z, hz, rfl⟩) le_rfl
  intro p hp q hq
  have h := hstep.1 hb hp hq
  have hj : p ⊔ q ∈ (Set.univ ×ˢ T : Set (E × τ)) := ⟨trivial, LinearOrder.supClosed T hp.2 hq.2⟩
  have hm : p ⊓ q ∈ (Set.univ ×ˢ T : Set (E × τ)) := ⟨trivial, LinearOrder.infClosed T hp.2 hq.2⟩
  simp only [hval p hp, hval q hq, hval _ hj, hval _ hm]
  exact h

/-! ### A single product -/

/-- Multiplication by the unit cost, as a linear map. -/
noncomputable def unitCost (c : ℝ) : ℝ →ₗ[ℝ] ℝ := c • LinearMap.id

/-- The value of `unitCost`. -/
@[simp] theorem unitCost_apply (c y : ℝ) : unitCost c y = c * y := rfl

variable {τ : Type*} [LinearOrder τ] (M : InventoryModel ℝ τ) (Y : ℕ → Set ℝ) in
/-- The **conditions of Theorem 3.10.3** (Topkis, p. 172) for a single product, with production
levels in the interval `Y i`: the production cost is `c_{t,i} y`, the difference
`c_{t,i} - γ c_{t,i+1}` is decreasing in `t` with `c_{t,m+1} = 0`, the holding and penalty cost is
convex in the level and submodular, and demand is stochastically increasing with a finite mean. -/
structure SingleProductConditions (T : Set τ) (m : ℕ) (c : ℕ → τ → ℝ) : Prop where
  convex_levels : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → Convex ℝ (Y i)
  nonempty : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → (Y i).Nonempty
  cost_eq : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∀ y ∈ Y i, M.cost i y t = c i t * y
  cost_last : ∀ t ∈ T, c (m + 1) t = 0
  cost_decreasing : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → AntitoneOn (fun t => c i t - M.γ * c (i + 1) t) T
  mean : ∀ ⦃i⦄, 1 ≤ i → i < m → ∀ t ∈ T, Integrable (fun w => w) (M.demand i t)
  hold_convex : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ConvexOn ℝ Set.univ fun z => M.hold i z t
  hold_submodular : ∀ ⦃i⦄, 1 ≤ i → i ≤ m →
    SubmodularOn (fun p : ℝ × τ => M.hold i p.1 p.2) (Set.univ ×ˢ T)
  demand_increasing : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → StochIncreasingOn (M.demand i) T

/-- The next unit cost times demand is integrable. -/
theorem SingleProductConditions.integrable_next {τ : Type*} [LinearOrder τ]
    {M : InventoryModel ℝ τ} {Y : ℕ → Set ℝ} {T : Set τ} {m : ℕ} {c : ℕ → τ → ℝ}
    (hC : SingleProductConditions M Y T m c) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) {t : τ}
    (ht : t ∈ T) : Integrable (fun w => unitCost (c (i + 1) t) w) (M.demand i t) := by
  simp only [unitCost_apply]
  rcases h2.eq_or_lt with rfl | h3
  · simp only [hC.cost_last t ht, zero_mul]
    exact integrable_zero _ _ _
  · exact (hC.mean h1 h3 t ht).const_mul _

/-- Convexity of `f_i` with a linear production cost. -/
theorem SingleProductConditions.convex {τ : Type*} [LinearOrder τ]
    {M : InventoryModel ℝ τ} {Y : ℕ → Set ℝ} {T : Set τ} {m : ℕ} {c : ℕ → τ → ℝ}
    (hW : WellPosed M Y T m) (hC : SingleProductConditions M Y T m c) {t : τ} (ht : t ∈ T) :
    ∀ i, 1 ≤ i → i ≤ m + 1 → ConvexOn ℝ Set.univ fun x => M.optCost Y m i x t := by
  refine inventory_convex hW hC.nonempty ht (fun i h1 h2 => ?_)
    fun i h1 h2 => hC.hold_convex h1 h2 t ht
  refine ((unitCost (c i t)).convexOn (hC.convex_levels h1 h2)).congr fun y hy => ?_
  exact (hC.cost_eq h1 h2 t ht y hy).symm

/-- Theorem 3.10.3 for any intervals of production levels. -/
theorem inventory_single_product {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ}
    {Y : ℕ → Set ℝ} {T : Set τ} {m : ℕ} {c : ℕ → τ → ℝ} (hW : WellPosed M Y T m)
    (hC : SingleProductConditions M Y T m c) :
    (∀ i, 1 ≤ i → i ≤ m + 1 → ∀ t ∈ T,
      ConvexOn ℝ Set.univ fun x => M.optCost Y m i x t + c i t * x) ∧
    (∀ i, 1 ≤ i → i ≤ m + 1 →
      SubmodularOn (fun p : ℝ × τ => M.optCost Y m i p.1 p.2 + c i p.2 * p.1) (Set.univ ×ˢ T)) ∧
    ∀ i, 1 ≤ i → i ≤ m →
      SubmodularOn (fun p : ℝ × τ => M.postCost Y (fun z => c i p.2 * z) m i p.1 p.2)
        (Set.univ ×ˢ T) ∧
      IncreasingCorrOn (fun p : ℝ × τ => argminOn
        (fun z => M.postCost Y (fun z => c i p.2 * z) m i z p.2) {z | z - p.1 ∈ Y i})
        (Set.univ ×ˢ T) := by
  have ha : ∀ i, 1 ≤ i → i ≤ m + 1 → ∀ t ∈ T,
      ConvexOn ℝ Set.univ fun x => M.optCost Y m i x t + c i t * x := fun i h1 h2 t ht =>
    (SingleProductConditions.convex hW hC ht i h1 h2).add
      ((unitCost (c i t)).convexOn convex_univ)
  have hpost : ∀ i, 1 ≤ i → i ≤ m →
      SubmodularOn (fun p : ℝ × τ => M.optCost Y m (i + 1) p.1 p.2 + c (i + 1) p.2 * p.1)
        (Set.univ ×ˢ T) →
      SubmodularOn (fun p : ℝ × τ => M.postCost Y (unitCost (c i p.2)) m i p.1 p.2)
        (Set.univ ×ˢ T) := by
    intro i h1 h2 hs
    refine inventory_post_submodular hW h1 h2 (k := fun t => unitCost (c i t))
      (k' := fun t => unitCost (c (i + 1) t)) (fun t ht => hC.integrable_next h1 h2 ht) ?_
      (hC.hold_submodular h1 h2) ?_
    · intro s hs' t ht hst y hy
      have := mul_le_mul_of_nonneg_right (hC.cost_decreasing h1 h2 hs' ht hst) hy
      simp only [unitCost_apply]
      linarith
    · refine corollary_3_10_1_submodular
        (f := fun z t => M.optCost Y m (i + 1) z t + c (i + 1) t * z) (hW.probability h1 h2)
        (hC.demand_increasing h1 h2) hs (ha (i + 1) (by omega) (by omega)) fun x t ht => ?_
      have := hW.probability h1 h2 t ht
      have h3 := (integrable_const (c (i + 1) t * x)).sub (hC.integrable_next h1 h2 ht)
      refine ((hW.integrable h1 h2 t ht x).add h3).congr (Filter.Eventually.of_forall fun w => ?_)
      simp only [Pi.add_apply, Pi.sub_apply, unitCost_apply]
      ring
  have hconc : ∀ i, 1 ≤ i → i ≤ m → _ := fun i h1 h2 hs =>
    inventory_linear_conclusion hW h1 h2
      (inventory_interval_sublattice (hC.convex_levels h1 h2).ordConnected) (hC.nonempty h1 h2)
      (k := fun t => unitCost (c i t)) (fun t ht y hy => hC.cost_eq h1 h2 t ht y hy)
      (hpost i h1 h2 hs)
  have hb : ∀ i, 1 ≤ i → i ≤ m + 1 →
      SubmodularOn (fun p : ℝ × τ => M.optCost Y m i p.1 p.2 + c i p.2 * p.1)
        (Set.univ ×ˢ T) := by
    refine inventory_backward ?_ fun i h1 h2 ih => (hconc i h1 h2 ih).1
    intro p hp q hq
    have hj : (p ⊔ q).2 ∈ T := LinearOrder.supClosed T hp.2 hq.2
    have hm : (p ⊓ q).2 ∈ T := LinearOrder.infClosed T hp.2 hq.2
    simp only [M.optCost_last, hC.cost_last _ hp.2, hC.cost_last _ hq.2, hC.cost_last _ hj,
      hC.cost_last _ hm]
    norm_num
  exact ⟨ha, hb, fun i h1 h2 => ⟨hpost i h1 h2 (hb (i + 1) (by omega) (by omega)),
    (hconc i h1 h2 (hb (i + 1) (by omega) (by omega))).2⟩⟩

/-- **Theorem 3.10.3(a)** (Topkis, p. 172): `g_i(x, t) = f_i(x, t) + c_{t,i} x` is convex in `x`. -/
theorem theorem_3_10_3_a {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ} {T : Set τ} {m : ℕ}
    {c : ℕ → τ → ℝ} (hW : WellPosed M freeProduction T m)
    (hC : SingleProductConditions M freeProduction T m c) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m + 1)
    {t : τ} (ht : t ∈ T) : ConvexOn ℝ Set.univ fun x => M.f m i x t + c i t * x :=
  (inventory_single_product hW hC).1 i h1 h2 t ht

/-- **Theorem 3.10.3(b)** (Topkis, p. 172): `g_i(x, t)` is submodular in `(x, t)`. -/
theorem theorem_3_10_3_b {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ} {T : Set τ} {m : ℕ}
    {c : ℕ → τ → ℝ} (hW : WellPosed M freeProduction T m)
    (hC : SingleProductConditions M freeProduction T m c) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m + 1) :
    SubmodularOn (fun p : ℝ × τ => M.f m i p.1 p.2 + c i p.2 * p.1) (Set.univ ×ˢ T) :=
  (inventory_single_product hW hC).2.1 i h1 h2

/-- **Theorem 3.10.3(c)** (Topkis, p. 173): the set of optimal levels after production is increasing
in the level `x` before production and the parameter `t`. -/
theorem theorem_3_10_3_c {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ} {T : Set τ} {m : ℕ}
    {c : ℕ → τ → ℝ} (hW : WellPosed M freeProduction T m)
    (hC : SingleProductConditions M freeProduction T m c) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) :
    IncreasingCorrOn (fun p : ℝ × τ => argminOn (fun z => c i p.2 * z + M.hold i z p.2 +
      M.γ * ∫ w, M.f m (i + 1) (z - w) p.2 ∂M.demand i p.2) {z | p.1 ≤ z}) (Set.univ ×ˢ T) := by
  have := ((inventory_single_product hW hC).2.2 i h1 h2).2
  simp only [freeProduction_levels] at this
  exact this

/-- **Equation (3.10.2)** (Topkis, p. 172) for a single product. -/
theorem equation_3_10_2_single {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ} {T : Set τ}
    {m : ℕ} {c : ℕ → τ → ℝ} (hW : WellPosed M freeProduction T m)
    (ha : MinimaAttained M freeProduction T m) (hC : SingleProductConditions M freeProduction T m c)
    {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) {t : τ} (ht : t ∈ T) (x : ℝ) :
    IsLeast ((fun z => (c i t - M.γ * c (i + 1) t) * z + M.hold i z t +
      M.γ * ∫ w, (M.f m (i + 1) (z - w) t + c (i + 1) t * (z - w)) ∂M.demand i t +
      M.γ * (c (i + 1) t * ∫ w, w ∂M.demand i t)) '' {z | x ≤ z}) (M.f m i x t + c i t * x) := by
  have := hW.probability h1 h2 t ht
  have key : ∀ z, x ≤ z → (c i t - M.γ * c (i + 1) t) * z + M.hold i z t +
      M.γ * ∫ w, (M.f m (i + 1) (z - w) t + c (i + 1) t * (z - w)) ∂M.demand i t +
      M.γ * (c (i + 1) t * ∫ w, w ∂M.demand i t) =
      M.levelCost freeProduction m i z x t + c i t * x := by
    intro z hz
    have e1 := inventory_level_eq (M := M) (m := m) (k := unitCost (c i t))
      (fun y hy => hC.cost_eq h1 h2 t ht y hy) (x := x) (z := z) (sub_nonneg.2 hz)
    have e2 := inventory_post_eq (unitCost (c i t)) (unitCost (c (i + 1) t))
      (hW.integrable h1 h2 t ht z) (hC.integrable_next h1 h2 ht)
    have e3 : ∫ w, c (i + 1) t * w ∂M.demand i t = c (i + 1) t * ∫ w, w ∂M.demand i t :=
      integral_const_mul _ _
    simp only [unitCost_apply, e3] at e1 e2
    rw [e1, e2]
    ring
  obtain ⟨⟨z, hz, he⟩, hl⟩ := InventoryModel.optCost_isLeast ha h1 h2 ht x
  rw [freeProduction_levels] at hz hl
  constructor
  · refine ⟨z, hz, ?_⟩
    simp only at he ⊢
    rw [key z hz, he]
  · rintro _ ⟨y, hy, rfl⟩
    have := hl ⟨y, hy, rfl⟩
    simp only at this ⊢
    rw [key y hy]
    linarith

/-- **An upper bound on production** in Theorem 3.10.3 (Topkis, p. 170): if at most `u i ≥ 0` can be
produced in period `i`, where `u i` does not depend on the parameter, then the three conclusions
still hold. -/
theorem claim_3_10_upper_bound_single {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ}
    {T : Set τ} {m : ℕ} {c : ℕ → τ → ℝ} {u : ℕ → ℝ}
    (hW : WellPosed M (fun i => Set.Icc 0 (u i)) T m)
    (hC : SingleProductConditions M (fun i => Set.Icc 0 (u i)) T m c) :
    (∀ i, 1 ≤ i → i ≤ m + 1 → ∀ t ∈ T, ConvexOn ℝ Set.univ fun x =>
      M.optCost (fun i => Set.Icc 0 (u i)) m i x t + c i t * x) ∧
    (∀ i, 1 ≤ i → i ≤ m + 1 → SubmodularOn (fun p : ℝ × τ =>
      M.optCost (fun i => Set.Icc 0 (u i)) m i p.1 p.2 + c i p.2 * p.1) (Set.univ ×ˢ T)) ∧
    ∀ i, 1 ≤ i → i ≤ m → IncreasingCorrOn (fun p : ℝ × τ => argminOn (fun z =>
      M.postCost (fun i => Set.Icc 0 (u i)) (fun z => c i p.2 * z) m i z p.2)
        (Set.Icc p.1 (p.1 + u i))) (Set.univ ×ˢ T) := by
  obtain ⟨h1, h2, h3⟩ := inventory_single_product hW hC
  have he : ∀ (i : ℕ) (x : ℝ), {z | z - x ∈ Set.Icc 0 (u i)} = Set.Icc x (x + u i) := by
    intro i x
    ext z
    simp [add_comm x]
  refine ⟨h1, h2, fun i a b => ?_⟩
  have := (h3 i a b).2
  simp only [he] at this
  exact this

/-! ### Several products -/

/-- The product with a vector of unit costs, as a linear map. -/
noncomputable def unitCosts {ι : Type*} [Fintype ι] (c : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j, c j • LinearMap.proj j

/-- The value of `unitCosts`. -/
@[simp] theorem unitCosts_apply {ι : Type*} [Fintype ι] (c y : ι → ℝ) :
    unitCosts c y = ∑ j, c j * y j := by
  simp [unitCosts]

variable {ι τ : Type*} [Fintype ι] [LinearOrder τ] (M : InventoryModel (ι → ℝ) τ)
  (Y : ℕ → Set (ι → ℝ)) in
/-- The **conditions of Theorem 3.10.4** (Topkis, p. 174) for several products: the production cost
is `c_{t,i} · y`, each component of `c_{t,i} - γ c_{t,i+1}` is decreasing in `t` with
`c_{t,m+1} = 0`, the holding and penalty cost is submodular, and the distribution of demand does not
depend on `t` and has a finite mean. -/
structure SeveralProductsConditions (T : Set τ) (m : ℕ) (c : ℕ → τ → ι → ℝ) : Prop where
  nonempty : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → (Y i).Nonempty
  cost_eq : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∀ y ∈ Y i, M.cost i y t = ∑ j, c i t j * y j
  cost_last : ∀ t ∈ T, c (m + 1) t = 0
  cost_decreasing : ∀ ⦃i⦄, 1 ≤ i → i ≤ m →
    AntitoneOn (fun t => c i t - M.γ • c (i + 1) t) T
  mean : ∀ ⦃i⦄, 1 ≤ i → i < m → ∀ t ∈ T, ∀ j, Integrable (fun w => w j) (M.demand i t)
  hold_submodular : ∀ ⦃i⦄, 1 ≤ i → i ≤ m →
    SubmodularOn (fun p : (ι → ℝ) × τ => M.hold i p.1 p.2) (Set.univ ×ˢ T)
  demand_indep : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ s ∈ T, ∀ t ∈ T, M.demand i s = M.demand i t

/-- The next unit costs times demand are integrable. -/
theorem SeveralProductsConditions.integrable_next {ι τ : Type*} [Fintype ι] [LinearOrder τ]
    {M : InventoryModel (ι → ℝ) τ} {Y : ℕ → Set (ι → ℝ)} {T : Set τ} {m : ℕ} {c : ℕ → τ → ι → ℝ}
    (hC : SeveralProductsConditions M Y T m c) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) {t : τ}
    (ht : t ∈ T) : Integrable (fun w => unitCosts (c (i + 1) t) w) (M.demand i t) := by
  simp only [unitCosts_apply]
  rcases h2.eq_or_lt with rfl | h3
  · simp only [hC.cost_last t ht, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    exact integrable_zero _ _ _
  · exact integrable_finsetSum _ fun j _ => (hC.mean h1 h3 t ht j).const_mul _

/-- Theorem 3.10.4 for any sets of production levels for which the pairs `(z, x)` with
`z - x ∈ Y i` form a sublattice. -/
theorem inventory_several_products {ι τ : Type*} [Fintype ι] [LinearOrder τ]
    {M : InventoryModel (ι → ℝ) τ} {Y : ℕ → Set (ι → ℝ)} {T : Set τ} {m : ℕ} {c : ℕ → τ → ι → ℝ}
    (hW : WellPosed M Y T m)
    (hY : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → IsSublattice {p : (ι → ℝ) × (ι → ℝ) | p.1 - p.2 ∈ Y i})
    (hC : SeveralProductsConditions M Y T m c) :
    (∀ i, 1 ≤ i → i ≤ m + 1 → SubmodularOn
      (fun p : (ι → ℝ) × τ => M.optCost Y m i p.1 p.2 + ∑ j, c i p.2 j * p.1 j)
        (Set.univ ×ˢ T)) ∧
    ∀ i, 1 ≤ i → i ≤ m → IncreasingCorrOn (fun p : (ι → ℝ) × τ => argminOn
      (fun z => M.postCost Y (fun z => ∑ j, c i p.2 j * z j) m i z p.2) {z | z - p.1 ∈ Y i})
        (Set.univ ×ˢ T) := by
  have hpost : ∀ i, 1 ≤ i → i ≤ m →
      SubmodularOn (fun p : (ι → ℝ) × τ => M.optCost Y m (i + 1) p.1 p.2 +
        ∑ j, c (i + 1) p.2 j * p.1 j) (Set.univ ×ˢ T) →
      SubmodularOn (fun p : (ι → ℝ) × τ => M.postCost Y (unitCosts (c i p.2)) m i p.1 p.2)
        (Set.univ ×ˢ T) := by
    intro i h1 h2 hs
    refine inventory_post_submodular hW h1 h2 (k := fun t => unitCosts (c i t))
      (k' := fun t => unitCosts (c (i + 1) t)) (fun t ht => hC.integrable_next h1 h2 ht) ?_
      (hC.hold_submodular h1 h2) ?_
    · intro s hs' t ht hst y hy
      simp only [unitCosts_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have := mul_le_mul_of_nonneg_right (hC.cost_decreasing h1 h2 hs' ht hst j) (hy j)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      linarith
    · intro p hp q hq
      have hj : p ⊔ q ∈ (Set.univ ×ˢ T : Set ((ι → ℝ) × τ)) :=
        ⟨trivial, LinearOrder.supClosed T hp.2 hq.2⟩
      have hm : p ⊓ q ∈ (Set.univ ×ˢ T : Set ((ι → ℝ) × τ)) :=
        ⟨trivial, LinearOrder.infClosed T hp.2 hq.2⟩
      have hsub := corollary_2_6_2_submodular (M.demand i p.2) (S := Set.univ ×ˢ T)
        (g := fun (r : (ι → ℝ) × τ) w => M.optCost Y m (i + 1) (r.1 - w) r.2 +
          unitCosts (c (i + 1) r.2) (r.1 - w))
        ⟨fun _ a _ b => ⟨trivial, LinearOrder.supClosed T a.2 b.2⟩,
          fun _ a _ b => ⟨trivial, LinearOrder.infClosed T a.2 b.2⟩⟩ (by
          intro r hr
          have := hW.probability h1 h2 r.2 hr.2
          rw [hC.demand_indep h1 h2 p.2 hp.2 r.2 hr.2]
          simp only [map_sub]
          exact (hW.integrable h1 h2 r.2 hr.2 r.1).add
            ((integrable_const _).sub (hC.integrable_next h1 h2 hr.2))) (by
          rintro w ⟨a, s⟩ ⟨-, hs'⟩ ⟨b, t⟩ ⟨-, ht⟩
          have := hs (x := (a - w, s)) ⟨trivial, hs'⟩ (y := (b - w, t)) ⟨trivial, ht⟩
          simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, unitCosts_apply] at this ⊢
          rwa [sup_sub, inf_sub]) hp hq
      simp only at hsub ⊢
      rw [hC.demand_indep h1 h2 q.2 hq.2 p.2 hp.2, hC.demand_indep h1 h2 _ hj.2 p.2 hp.2,
        hC.demand_indep h1 h2 _ hm.2 p.2 hp.2]
      exact hsub
  have hconc : ∀ i, 1 ≤ i → i ≤ m → _ := fun i h1 h2 hs =>
    inventory_linear_conclusion hW h1 h2 (hY h1 h2) (hC.nonempty h1 h2)
      (k := fun t => unitCosts (c i t))
      (fun t ht y hy => (hC.cost_eq h1 h2 t ht y hy).trans (unitCosts_apply _ _).symm)
      (hpost i h1 h2 hs)
  simp only [unitCosts_apply] at hconc
  have hb : ∀ i, 1 ≤ i → i ≤ m + 1 → SubmodularOn (fun p : (ι → ℝ) × τ =>
      M.optCost Y m i p.1 p.2 + ∑ j, c i p.2 j * p.1 j) (Set.univ ×ˢ T) := by
    refine inventory_backward ?_ fun i h1 h2 ih => (hconc i h1 h2 ih).1
    intro p hp q hq
    have hj : (p ⊔ q).2 ∈ T := LinearOrder.supClosed T hp.2 hq.2
    have hm : (p ⊓ q).2 ∈ T := LinearOrder.infClosed T hp.2 hq.2
    simp only [M.optCost_last, hC.cost_last _ hp.2, hC.cost_last _ hq.2, hC.cost_last _ hj,
      hC.cost_last _ hm]
    norm_num
  refine ⟨hb, fun i h1 h2 => ?_⟩
  have h := (hconc i h1 h2 (hb (i + 1) (by omega) (by omega))).2
  have he : ∀ a : ι → ℝ, (unitCosts a : (ι → ℝ) → ℝ) = fun z => ∑ j, a j * z j :=
    fun a => funext fun z => unitCosts_apply a z
  simpa only [he] using h

/-- **Theorem 3.10.4(a)** (Topkis, p. 174): with several products, `g_i(x, t) = f_i(x, t) +
c_{t,i} · x` is submodular in `(x, t)`. -/
theorem theorem_3_10_4_a {ι τ : Type*} [Fintype ι] [LinearOrder τ] {M : InventoryModel (ι → ℝ) τ}
    {T : Set τ} {m : ℕ} {c : ℕ → τ → ι → ℝ} (hW : WellPosed M freeProduction T m)
    (hC : SeveralProductsConditions M freeProduction T m c) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ m + 1) : SubmodularOn
      (fun p : (ι → ℝ) × τ => M.f m i p.1 p.2 + ∑ j, c i p.2 j * p.1 j) (Set.univ ×ˢ T) :=
  (inventory_several_products hW (fun _ _ _ => inventory_free_sublattice) hC).1 i h1 h2

/-- **Theorem 3.10.4(b)** (Topkis, p. 174): with several products, the set of optimal vectors of
levels after production is increasing in the vector `x` of levels before production and the
parameter `t`. -/
theorem theorem_3_10_4_b {ι τ : Type*} [Fintype ι] [LinearOrder τ] {M : InventoryModel (ι → ℝ) τ}
    {T : Set τ} {m : ℕ} {c : ℕ → τ → ι → ℝ} (hW : WellPosed M freeProduction T m)
    (hC : SeveralProductsConditions M freeProduction T m c) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) :
    IncreasingCorrOn (fun p : (ι → ℝ) × τ => argminOn
      (fun z => ∑ j, c i p.2 j * z j + M.hold i z p.2 +
        M.γ * ∫ w, M.f m (i + 1) (z - w) p.2 ∂M.demand i p.2) {z | p.1 ≤ z}) (Set.univ ×ˢ T) := by
  have := (inventory_several_products hW (fun _ _ _ => inventory_free_sublattice) hC).2 i h1 h2
  simp only [freeProduction_levels] at this
  exact this

/-- **Equation (3.10.2)** (Topkis, p. 172) for several products. -/
theorem equation_3_10_2 {ι τ : Type*} [Fintype ι] [LinearOrder τ] {M : InventoryModel (ι → ℝ) τ}
    {T : Set τ} {m : ℕ} {c : ℕ → τ → ι → ℝ} (hW : WellPosed M freeProduction T m)
    (ha : MinimaAttained M freeProduction T m)
    (hc : ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∀ y, 0 ≤ y → M.cost i y t = ∑ j, c i t j * y j)
    {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) {t : τ} (ht : t ∈ T)
    (hw : ∀ j, Integrable (fun w => w j) (M.demand i t)) (x : ι → ℝ) :
    IsLeast ((fun z => ∑ j, (c i t j - M.γ * c (i + 1) t j) * z j + M.hold i z t +
      M.γ * ∫ w, (M.f m (i + 1) (z - w) t + ∑ j, c (i + 1) t j * (z j - w j)) ∂M.demand i t +
      M.γ * ∑ j, c (i + 1) t j * ∫ w, w j ∂M.demand i t) '' {z | x ≤ z})
      (M.f m i x t + ∑ j, c i t j * x j) := by
  have := hW.probability h1 h2 t ht
  have key : ∀ z, x ≤ z → ∑ j, (c i t j - M.γ * c (i + 1) t j) * z j + M.hold i z t +
      M.γ * ∫ w, (M.f m (i + 1) (z - w) t + ∑ j, c (i + 1) t j * (z j - w j)) ∂M.demand i t +
      M.γ * ∑ j, c (i + 1) t j * ∫ w, w j ∂M.demand i t =
      M.levelCost freeProduction m i z x t + ∑ j, c i t j * x j := by
    intro z hz
    have hint : ∀ j ∈ Finset.univ, Integrable (fun w => c (i + 1) t j * w j) (M.demand i t) :=
      fun j _ => (hw j).const_mul _
    have e1 := inventory_level_eq (M := M) (Y := freeProduction) (m := m)
      (k := unitCosts (c i t)) (fun y hy => (hc i h1 h2 t ht y hy).trans (unitCosts_apply _ _).symm)
      (x := x) (z := z) (sub_nonneg.2 hz)
    have e2 := inventory_post_eq (unitCosts (c i t)) (unitCosts (c (i + 1) t))
      (hW.integrable h1 h2 t ht z) (by
        simp only [unitCosts_apply]
        exact integrable_finsetSum _ hint)
    simp only [unitCosts_apply, Pi.sub_apply, integral_finsetSum _ hint, integral_const_mul]
      at e1 e2
    have e3 : ∑ j, (c i t j - M.γ * c (i + 1) t j) * z j =
        ∑ j, c i t j * z j - M.γ * ∑ j, c (i + 1) t j * z j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2, e3]
    ring
  obtain ⟨⟨z, hz, he⟩, hl⟩ := InventoryModel.optCost_isLeast ha h1 h2 ht x
  rw [freeProduction_levels] at hz hl
  constructor
  · refine ⟨z, hz, ?_⟩
    simp only at he ⊢
    rw [key z hz, he]
  · rintro _ ⟨y, hy, rfl⟩
    have := hl ⟨y, hy, rfl⟩
    simp only at this ⊢
    rw [key y hy]
    linarith

/-- **Upper bounds on production** in Theorem 3.10.4 (Topkis, p. 170): if at most the vector
`u i ≥ 0` can be produced in period `i`, where `u i` does not depend on the parameter, then the two
conclusions still hold. -/
theorem claim_3_10_upper_bound_several {ι τ : Type*} [Fintype ι] [LinearOrder τ]
    {M : InventoryModel (ι → ℝ) τ} {T : Set τ} {m : ℕ} {c : ℕ → τ → ι → ℝ} {u : ℕ → ι → ℝ}
    (hW : WellPosed M (fun i => Set.Icc 0 (u i)) T m)
    (hC : SeveralProductsConditions M (fun i => Set.Icc 0 (u i)) T m c) :
    (∀ i, 1 ≤ i → i ≤ m + 1 → SubmodularOn (fun p : (ι → ℝ) × τ =>
      M.optCost (fun i => Set.Icc 0 (u i)) m i p.1 p.2 + ∑ j, c i p.2 j * p.1 j)
        (Set.univ ×ˢ T)) ∧
    ∀ i, 1 ≤ i → i ≤ m → IncreasingCorrOn (fun p : (ι → ℝ) × τ => argminOn (fun z =>
      M.postCost (fun i => Set.Icc 0 (u i)) (fun z => ∑ j, c i p.2 j * z j) m i z p.2)
        (Set.Icc p.1 (p.1 + u i))) (Set.univ ×ˢ T) := by
  obtain ⟨h1, h2⟩ := inventory_several_products hW
    (fun i _ _ => inventory_bounded_sublattice (u i)) hC
  have he : ∀ (i : ℕ) (x : ι → ℝ), {z | z - x ∈ Set.Icc 0 (u i)} = Set.Icc x (x + u i) := by
    intro i x
    ext z
    simp [add_comm x]
  refine ⟨h1, fun i a b => ?_⟩
  have := h2 i a b
  simp only [he] at this
  exact this

/-! ### Dependence on the initial inventory -/

/-- **Optimal levels increase with the initial inventory** (Topkis, p. 171), under the conditions of
Theorem 3.10.2, for each problem `t`. -/
theorem claim_3_10_initial_inventory {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ}
    {T : Set τ} {m : ℕ} (hW : WellPosed M freeProduction T m)
    (hC : ConvexCostConditions M freeProduction T m) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) {t : τ}
    (ht : t ∈ T) : IncreasingCorrOn (fun x : ℝ => argminOn (fun z => M.cost i (z - x) t +
      M.hold i z t + M.γ * ∫ w, M.f m (i + 1) (z - w) t ∂M.demand i t) {z | x ≤ z}) Set.univ :=
  fun x _ y _ hxy => theorem_3_10_2_c hW hC h1 h2 (s := (x, t)) ⟨trivial, ht⟩ (t := (y, t))
    ⟨trivial, ht⟩ ⟨hxy, le_rfl⟩

/-- Optimal levels increase with the initial inventory (Topkis, p. 171), under the conditions of
Theorem 3.10.3. -/
theorem claim_3_10_initial_inventory_single {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ}
    {T : Set τ} {m : ℕ} {c : ℕ → τ → ℝ} (hW : WellPosed M freeProduction T m)
    (hC : SingleProductConditions M freeProduction T m c) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m)
    {t : τ} (ht : t ∈ T) : IncreasingCorrOn (fun x : ℝ => argminOn (fun z => c i t * z +
      M.hold i z t + M.γ * ∫ w, M.f m (i + 1) (z - w) t ∂M.demand i t) {z | x ≤ z}) Set.univ :=
  fun x _ y _ hxy => theorem_3_10_3_c hW hC h1 h2 (s := (x, t)) ⟨trivial, ht⟩ (t := (y, t))
    ⟨trivial, ht⟩ ⟨hxy, le_rfl⟩

/-- Optimal levels increase with the initial inventory (Topkis, p. 171), under the conditions of
Theorem 3.10.4: the levels of all products increase with the initial levels of all products. -/
theorem claim_3_10_initial_inventory_several {ι τ : Type*} [Fintype ι] [LinearOrder τ]
    {M : InventoryModel (ι → ℝ) τ} {T : Set τ} {m : ℕ} {c : ℕ → τ → ι → ℝ}
    (hW : WellPosed M freeProduction T m) (hC : SeveralProductsConditions M freeProduction T m c)
    {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) {t : τ} (ht : t ∈ T) :
    IncreasingCorrOn (fun x : ι → ℝ => argminOn (fun z => ∑ j, c i t j * z j +
      M.hold i z t + M.γ * ∫ w, M.f m (i + 1) (z - w) t ∂M.demand i t) {z | x ≤ z}) Set.univ :=
  fun x _ y _ hxy => theorem_3_10_4_b hW hC h1 h2 (s := (x, t)) ⟨trivial, ht⟩ (t := (y, t))
    ⟨trivial, ht⟩ ⟨hxy, le_rfl⟩

end Topkis.DynamicStochastic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Critical levels (Topkis, p. 173)

With a single product and a linear production cost, let `x'` minimize the cost
`c_{t,i} z + L_i(z, t) + γ ∫ f_{i+1}(z - w, t) dF_{t,i}(w)` over all real `z`. Then it is optimal to
produce up to `x'`: the level `x ∨ x'` after production is optimal for each level `x`.

* `claim_3_10_critical_level`: the statement for one period.
* `claim_3_10_order_up_to_optimal`: the plan that raises the level to `x ∨ x'` in each period has
  the minimal expected cost among all plans.
* `claim_3_10_critical_levels_increasing`: the critical levels can be selected increasing in `t`.
* `claim_3_10_critical_level_iff`: critical levels are exactly the minimizers over all real `z`, so
  such a minimizer has to exist. This is more than the minima over `z ≥ x` in (3.10.1):
  `claim_3_10_critical_level_may_not_exist` has data with attained minima and no critical level.
* `claim_3_10_upper_bound_critical_level`: with an upper bound `u` on production, the level closest
  to `x'` that can be reached is optimal.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- A convex function on the line that has a minimum at `a` is increasing above `a`. -/
theorem critical_mono_right {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {a : ℝ}
    (ha : a ∈ argminOn φ Set.univ) {y z : ℝ} (h1 : a ≤ y) (h2 : y ≤ z) : φ y ≤ φ z := by
  have h := hφ.le_max_of_mem_Icc (Set.mem_univ a) (Set.mem_univ z) ⟨h1, h2⟩
  rwa [max_eq_right (ha.2 z trivial)] at h

/-- A convex function on the line that has a minimum at `a` is decreasing below `a`. -/
theorem critical_mono_left {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {a : ℝ}
    (ha : a ∈ argminOn φ Set.univ) {y z : ℝ} (h1 : y ≤ z) (h2 : z ≤ a) : φ z ≤ φ y := by
  have h := hφ.le_max_of_mem_Icc (Set.mem_univ y) (Set.mem_univ a) ⟨h1, h2⟩
  rwa [max_eq_left (ha.2 y trivial)] at h

/-- For a convex function on the line with a minimum at `a`, the point `x ∨ a` is a minimizer over
the points above `x`. -/
theorem critical_argmin_Ici {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {a : ℝ}
    (ha : a ∈ argminOn φ Set.univ) (x : ℝ) : x ⊔ a ∈ argminOn φ {z | x ≤ z} := by
  refine ⟨show x ≤ x ⊔ a from le_sup_left, fun z hz => ?_⟩
  rcases le_total x a with h | h
  · rw [sup_eq_right.2 h]
    exact ha.2 z trivial
  · rw [sup_eq_left.2 h]
    exact critical_mono_right hφ ha h hz

/-- For a convex function on the line with a minimum at `a`, the point `(x ∨ a) ∧ y` is a minimizer
over the interval from `x` to `y`. -/
theorem critical_argmin_Icc {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {a : ℝ}
    (ha : a ∈ argminOn φ Set.univ) {x y : ℝ} (hxy : x ≤ y) :
    (x ⊔ a) ⊓ y ∈ argminOn φ (Set.Icc x y) := by
  refine ⟨⟨le_inf le_sup_left hxy, inf_le_right⟩, fun z hz => ?_⟩
  rcases le_total (x ⊔ a) y with h | h
  · rw [inf_eq_left.2 h]
    exact (critical_argmin_Ici hφ ha x).2 z hz.1
  · rw [inf_eq_right.2 h]
    rcases le_total x a with h3 | h3
    · rw [sup_eq_right.2 h3] at h
      exact critical_mono_left hφ ha hz.2 h
    · rw [sup_eq_left.2 h3] at h
      rw [show z = y from le_antisymm hz.2 (h.trans hz.1)]

/-- The cost of the level after production is convex in the level, under the conditions of Theorem
3.10.3. -/
theorem critical_postCost_convex {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ}
    {Y : ℕ → Set ℝ} {T : Set τ} {m : ℕ} {c : ℕ → τ → ℝ} (hW : WellPosed M Y T m)
    (hC : SingleProductConditions M Y T m c) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) {t : τ}
    (ht : t ∈ T) :
    ConvexOn ℝ Set.univ fun z => M.postCost Y (fun z => c i t * z) m i z t := by
  have h3 := inventory_future_convex
    (SingleProductConditions.convex hW hC ht (i + 1) (by omega) (by omega))
    (hW.integrable h1 h2 t ht)
  exact (((unitCost (c i t)).convexOn convex_univ).add (hC.hold_convex h1 h2 t ht)).add
    (h3.smul hW.γ_nonneg)

/-- The **critical levels** of period `i` in problem `t` (Topkis, p. 173): the minimizers of the
cost of the level after production over all real levels. -/
noncomputable def criticalLevels {τ : Type*} (M : InventoryModel ℝ τ) (Y : ℕ → Set ℝ)
    (c : ℕ → τ → ℝ) (m i : ℕ) (t : τ) : Set ℝ :=
  argminOn (fun z => c i t * z + M.hold i z t +
    M.γ * ∫ w, M.optCost Y m (i + 1) (z - w) t ∂M.demand i t) Set.univ

/-- **Critical levels** (Topkis, p. 173): if `x'` is any minimizer over all real `z` of
`c_{t,i} z + L_i(z, t) + γ ∫ f_{i+1}(z - w, t) dF_{t,i}(w)`, then for each level `x` before
production the level `x ∨ x'` after production is optimal. -/
theorem claim_3_10_critical_level {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ}
    {T : Set τ} {m : ℕ} {c : ℕ → τ → ℝ} (hW : WellPosed M freeProduction T m)
    (hC : SingleProductConditions M freeProduction T m c) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m)
    {t : τ} (ht : t ∈ T) {x' : ℝ} (hx' : x' ∈ criticalLevels M freeProduction c m i t) (x : ℝ) :
    x ⊔ x' ∈ argminOn (fun z => M.cost i (z - x) t + M.hold i z t +
      M.γ * ∫ w, M.f m (i + 1) (z - w) t ∂M.demand i t) {z | x ≤ z} := by
  have h := critical_argmin_Ici (critical_postCost_convex hW hC h1 h2 ht) hx' x
  have he : ∀ z, x ≤ z → M.levelCost freeProduction m i z x t =
      M.postCost freeProduction (fun z => c i t * z) m i z t + -(c i t * x) := fun z hz =>
    inventory_level_eq (M := M) (m := m) (k := unitCost (c i t))
      (fun y hy => hC.cost_eq h1 h2 t ht y hy) (x := x) (z := z) (sub_nonneg.2 hz)
  refine ⟨h.1, fun z hz => ?_⟩
  have h3 := h.2 z hz
  have h4 := he _ h.1
  have h5 := he z hz
  simp only [InventoryModel.levelCost] at h4 h5
  simp only
  rw [h4, h5]
  linarith

/-- Critical levels are exactly the minimizers over all real levels: if `x ∨ x'` is optimal for each
level `x` before production, then `x'` is such a minimizer. -/
theorem claim_3_10_critical_level_iff {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ}
    {T : Set τ} {m : ℕ} {c : ℕ → τ → ℝ} (hW : WellPosed M freeProduction T m)
    (hC : SingleProductConditions M freeProduction T m c) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m)
    {t : τ} (ht : t ∈ T) (x' : ℝ) : x' ∈ criticalLevels M freeProduction c m i t ↔
      ∀ x, x ⊔ x' ∈ argminOn (fun z => M.cost i (z - x) t + M.hold i z t +
        M.γ * ∫ w, M.f m (i + 1) (z - w) t ∂M.demand i t) {z | x ≤ z} := by
  refine ⟨fun h x => claim_3_10_critical_level hW hC h1 h2 ht h x, fun h => ⟨trivial, ?_⟩⟩
  intro z _
  have h3 := (h (z ⊓ x')).2 z (show z ⊓ x' ≤ z from inf_le_left)
  rw [sup_eq_right.2 inf_le_right] at h3
  have h4 := inventory_level_eq (M := M) (Y := freeProduction) (m := m) (k := unitCost (c i t))
    (fun y hy => hC.cost_eq h1 h2 t ht y hy) (x := z ⊓ x') (z := z)
    (Set.mem_Ici.2 (sub_nonneg.2 inf_le_left))
  have h5 := inventory_level_eq (M := M) (Y := freeProduction) (m := m) (k := unitCost (c i t))
    (fun y hy => hC.cost_eq h1 h2 t ht y hy) (x := z ⊓ x') (z := x')
    (Set.mem_Ici.2 (sub_nonneg.2 inf_le_right))
  simp only [InventoryModel.levelCost, InventoryModel.postCost, unitCost_apply] at h3 h4 h5 ⊢
  linarith

/-- **The policy with critical levels is optimal** (Topkis, p. 173): if `x' i` is a critical level
of each period `i`, then the plan that raises the level `x` to `x ∨ x' i`, so that it produces
`x ∨ x' i - x`, is admissible and its expected cost is the minimum `f_i(x, t)` over all plans. -/
theorem claim_3_10_order_up_to_optimal {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ}
    {T : Set τ} {m : ℕ} {c : ℕ → τ → ℝ} (hW : WellPosed M freeProduction T m)
    (hC : SingleProductConditions M freeProduction T m c) {t : τ} (ht : t ∈ T) {x' : ℕ → ℝ}
    (hx' : ∀ i, 1 ≤ i → i ≤ m → x' i ∈ criticalLevels M freeProduction c m i t) :
    IsPlan M freeProduction m t (fun i _ x => x ⊔ x' i) ∧ ∀ i, 1 ≤ i → i ≤ m + 1 → ∀ h x,
      M.planCost (fun i _ x => x ⊔ x' i) m i h x t = M.f m i x t ∧
      ∀ δ, IsPlan M freeProduction m t δ →
        M.planCost (fun i _ x => x ⊔ x' i) m i h x t ≤ M.planCost δ m i h x t := by
  obtain ⟨hp, he⟩ := InventoryModel.planCost_of_argmin hW ht (δ := fun i _ x => x ⊔ x' i)
    fun i h1 h2 _ x => by
      rw [freeProduction_levels]
      exact claim_3_10_critical_level hW hC h1 h2 ht (hx' i h1 h2) x
  refine ⟨hp, fun i h1 h2 h x => ⟨he i h1 h2 h x, fun δ hδ => ?_⟩⟩
  rw [he i h1 h2 h x]
  exact InventoryModel.optCost_le_planCost hW ht hδ i h1 h2 h x

/-- Nonempty closed intervals that increase with the parameter have an increasing selection: the
points closest to zero. -/
theorem critical_selection {τ : Type*} [Preorder τ] {A : τ → Set ℝ} {T : Set τ}
    (hA : IncreasingCorrOn A T) (hne : ∀ t ∈ T, (A t).Nonempty) (hcl : ∀ t ∈ T, IsClosed (A t))
    (hcv : ∀ t ∈ T, Convex ℝ (A t)) : ∃ x : τ → ℝ, MonotoneOn x T ∧ ∀ t ∈ T, x t ∈ A t := by
  have hex : ∀ t, ∃ a, t ∈ T → a ∈ A t ∧ ∀ b ∈ A t, |a| ≤ |b| := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨a, ha, he⟩ := (hcl t ht).exists_infDist_eq_dist (hne t ht) 0
      refine ⟨a, fun _ => ⟨ha, fun b hb => ?_⟩⟩
      have := Metric.infDist_le_dist_of_mem (x := (0 : ℝ)) hb
      rw [he] at this
      simpa [Real.dist_eq] using this
    · exact ⟨0, fun h => absurd h ht⟩
  choose x hx using hex
  refine ⟨x, fun s hs t ht hst => ?_, fun t ht => (hx t ht).1⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨h1, h2⟩ := hA hs ht hst (hx s hs).1 (hx t ht).1
  rw [inf_eq_right.2 hlt.le] at h1
  rw [sup_eq_left.2 hlt.le] at h2
  have h3 := (hx s hs).2 _ h1
  have h4 := (hx t ht).2 _ h2
  have h5 : x t = -x s := by
    rcases abs_eq_abs.1 (le_antisymm h3 h4) with h | h
    · exact absurd h hlt.ne'
    · linarith
  have h6 := (hcv s hs) (hx s hs).1 h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have h7 := (hx s hs).2 _ h6
  simp only [h5, smul_eq_mul] at h7
  rw [show 1 / 2 * x s + 1 / 2 * -x s = 0 by ring, abs_zero] at h7
  have h8 := abs_eq_zero.1 (le_antisymm h7 (abs_nonneg _))
  rw [h5, h8] at hlt
  norm_num at hlt

/-- The sets of critical levels are increasing in the parameter, for any intervals of production
levels. -/
theorem critical_levels_corr {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ}
    {Y : ℕ → Set ℝ} {T : Set τ} {m : ℕ} {c : ℕ → τ → ℝ} (hW : WellPosed M Y T m)
    (hC : SingleProductConditions M Y T m c) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) :
    IncreasingCorrOn (criticalLevels M Y c m i) T := by
  have hs := ((inventory_single_product hW hC).2.2 i h1 h2).1
  intro s hs' t ht hst a ha b hb
  have e1 := hs (x := (a, s)) ⟨trivial, hs'⟩ (y := (b, t)) ⟨trivial, ht⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hst, inf_eq_left.2 hst,
    InventoryModel.postCost] at e1
  have e2 := ha.2 (a ⊓ b) trivial
  have e3 := hb.2 (a ⊔ b) trivial
  simp only at e2 e3
  refine ⟨⟨trivial, fun z hz => ?_⟩, ⟨trivial, fun z hz => ?_⟩⟩
  · have := ha.2 z hz
    simp only at this ⊢
    linarith
  · have := hb.2 z hz
    simp only at this ⊢
    linarith

/-- **Critical levels can be selected increasing in the parameter** (Topkis, p. 173), under the
conditions of Theorem 3.10.3. The minimum over all real levels has to be attained for each `t`. -/
theorem claim_3_10_critical_levels_increasing {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ}
    {T : Set τ} {m : ℕ} {c : ℕ → τ → ℝ} (hW : WellPosed M freeProduction T m)
    (hC : SingleProductConditions M freeProduction T m c)
    (hne : ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ T, (criticalLevels M freeProduction c m i t).Nonempty) :
    ∃ x' : ℕ → τ → ℝ, ∀ i, 1 ≤ i → i ≤ m → MonotoneOn (x' i) T ∧
      ∀ t ∈ T, x' i t ∈ criticalLevels M freeProduction c m i t := by
  have hex : ∀ i, ∃ x : τ → ℝ, 1 ≤ i → i ≤ m → MonotoneOn x T ∧
      ∀ t ∈ T, x t ∈ criticalLevels M freeProduction c m i t := by
    intro i
    by_cases hi : 1 ≤ i ∧ i ≤ m
    · have hcv := fun t ht => critical_postCost_convex hW hC hi.1 hi.2 (t := t) ht
      have hset : ∀ t ∈ T, ∃ v, criticalLevels M freeProduction c m i t = {z | z ∈ Set.univ ∧
          M.postCost freeProduction (fun z => c i t * z) m i z t ≤ v} := by
        intro t ht
        obtain ⟨a, ha⟩ := hne i hi.1 hi.2 t ht
        refine ⟨M.postCost freeProduction (fun z => c i t * z) m i a t, ?_⟩
        ext z
        exact ⟨fun hz => ⟨trivial, hz.2 a trivial⟩,
          fun hz => ⟨trivial, fun y hy => hz.2.trans (ha.2 y hy)⟩⟩
      obtain ⟨x, hx⟩ := critical_selection (critical_levels_corr hW hC hi.1 hi.2)
        (hne i hi.1 hi.2) (fun t ht => by
          obtain ⟨v, hv⟩ := hset t ht
          have hcont := (hcv t ht).continuousOn isOpen_univ
          rw [continuousOn_univ] at hcont
          rw [hv]
          simpa using isClosed_le hcont continuous_const) (fun t ht => by
          obtain ⟨v, hv⟩ := hset t ht
          rw [hv]
          exact (hcv t ht).convex_le v)
      exact ⟨x, fun _ _ => hx⟩
    · exact ⟨fun _ => 0, fun a b => absurd ⟨a, b⟩ hi⟩
  choose x hx using hex
  exact ⟨x, hx⟩

/-- **Critical levels with an upper bound on production** (Topkis, pp. 170 and 173): if at most
`u i` can be produced in period `i` and `x'` minimizes the cost of the level after production over
all real levels, then the optimal level after production is `(x ∨ x') ∧ (x + u i)`. -/
theorem claim_3_10_upper_bound_critical_level {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ}
    {T : Set τ} {m : ℕ} {c : ℕ → τ → ℝ} {u : ℕ → ℝ}
    (hW : WellPosed M (fun i => Set.Icc 0 (u i)) T m)
    (hC : SingleProductConditions M (fun i => Set.Icc 0 (u i)) T m c) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ m) {t : τ} (ht : t ∈ T) {x' : ℝ}
    (hx' : x' ∈ criticalLevels M (fun i => Set.Icc 0 (u i)) c m i t) (x : ℝ) :
    (x ⊔ x') ⊓ (x + u i) ∈ argminOn
      (fun z => M.postCost (fun i => Set.Icc 0 (u i)) (fun z => c i t * z) m i z t)
        (Set.Icc x (x + u i)) := by
  obtain ⟨y, hy⟩ := hC.nonempty h1 h2
  exact critical_argmin_Icc (critical_postCost_convex hW hC h1 h2 ht) hx'
    (by linarith [hy.1.trans hy.2])

/-- One period without holding and penalty costs, with unit production cost one. -/
noncomputable def noCriticalModel : InventoryModel ℝ ℝ where
  cost := fun _ y _ => y
  hold := fun _ _ _ => 0
  demand := fun _ _ => Measure.dirac 0
  γ := 1

/-- **A critical level need not exist** (Topkis, p. 173): the conditions of Theorem 3.10.3 hold and
all minima in (3.10.1) are attained, but no level `x'` makes `x ∨ x'` optimal for each `x`. The
minimum over all real levels is not attained. -/
theorem claim_3_10_critical_level_may_not_exist :
    WellPosed noCriticalModel freeProduction Set.univ 1 ∧
    MinimaAttained noCriticalModel freeProduction Set.univ 1 ∧
    SingleProductConditions noCriticalModel freeProduction Set.univ 1
      (fun i _ => if i = 1 then 1 else 0) ∧
    ¬ ∃ x' : ℝ, ∀ x, x ⊔ x' ∈ argminOn (fun z => noCriticalModel.cost 1 (z - x) 0 +
      noCriticalModel.hold 1 z 0 + noCriticalModel.γ *
        ∫ w, noCriticalModel.f 1 2 (z - w) 0 ∂noCriticalModel.demand 1 0) {z | x ≤ z} := by
  have h0 : ∀ x t, noCriticalModel.f 1 2 x t = 0 := noCriticalModel.optCost_last _ 1
  have hlev : ∀ z x t, noCriticalModel.levelCost freeProduction 1 1 z x t = z - x := by
    intro z x t
    simp only [InventoryModel.levelCost]
    have : ∀ w, noCriticalModel.optCost freeProduction 1 (1 + 1) (z - w) t = 0 := fun w => h0 _ t
    simp only [this, integral_zero, mul_zero, add_zero]
    simp [noCriticalModel]
  have hatt : MinimaAttained noCriticalModel freeProduction Set.univ 1 := by
    intro i h1 h2 t _ x
    obtain rfl : i = 1 := by omega
    refine ⟨x, by simp, fun z hz => ?_⟩
    simp only [hlev, sub_self]
    exact hz
  have hint : ∀ ⦃i : ℕ⦄, 1 ≤ i → i ≤ 1 → ∀ t ∈ (Set.univ : Set ℝ), ∀ z, Integrable
      (fun w => noCriticalModel.optCost freeProduction 1 (i + 1) (z - w) t)
        (noCriticalModel.demand i t) := by
    intro i h1 h2 t _ z
    obtain rfl : i = 1 := by omega
    have : (fun w => noCriticalModel.optCost freeProduction 1 (1 + 1) (z - w) t) = fun _ => 0 :=
      funext fun w => h0 _ t
    rw [this]
    exact integrable_zero _ _ _
  have hprob : ∀ ⦃i : ℕ⦄, 1 ≤ i → i ≤ 1 → ∀ t ∈ (Set.univ : Set ℝ),
      IsProbabilityMeasure (noCriticalModel.demand i t) := fun _ _ _ _ _ =>
    Measure.dirac.isProbabilityMeasure
  refine ⟨wellPosed_of_attained zero_le_one hprob hint hatt, hatt, ?_, ?_⟩
  · refine ⟨fun _ _ _ => convex_Ici 0, fun _ _ _ => ⟨0, by simp⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i h1 h2 t _ y _
      obtain rfl : i = 1 := by omega
      simp [noCriticalModel]
    · intro t _
      simp
    · intro i _ _ s _ t _ _
      exact le_rfl
    · intro i h1 h2
      omega
    · intro i _ _ t _
      exact convexOn_const 0 convex_univ
    · intro i _ _ p _ q _
      simp [noCriticalModel]
    · intro i _ _ S _ _ s _ t _ _
      exact le_rfl
  · rintro ⟨x', h⟩
    have h1 := (h (x' - 1)).2 (x' - 1) (Set.mem_ofPred_eq.symm ▸ le_rfl)
    have h2 : ∀ z x, noCriticalModel.cost 1 (z - x) 0 + noCriticalModel.hold 1 z 0 +
        noCriticalModel.γ * ∫ w, noCriticalModel.f 1 2 (z - w) 0 ∂noCriticalModel.demand 1 0 =
          z - x := fun z x => hlev z x 0
    simp only [h2] at h1
    rw [sup_eq_right.2 (by linarith)] at h1
    linarith

end Topkis.DynamicStochastic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# When the inventory problem is well posed (Topkis, pp. 169 and 171)

The book assumes that expected values exist and that "all minima are attained" in the inventory
problem. Here both follow from conditions on the data.

* `GrowthConditions`: production, holding and penalty costs are convex, demand has a finite mean,
  holding and penalty costs grow at most linearly, and production costs are bounded below by linear
  functions `a_i(y)` such that `(a_i - γ a_{i+1})(z) + L_i(z, t)` is bounded below. With `a_i = 0`
  this covers all costs that are bounded below; with `a_i(y) = c_{t,i} · y` it covers the linear
  production costs of pp. 172-174.
* `growth_wellPosed`: under these conditions the standing assumptions `WellPosed` hold.
* `growth_minimaAttained`: all minima in (3.10.1) are attained if in addition production costs are
  continuous on closed sets of production levels and `(a_i - γ a_{i+1})(z) + L_i(z, t)` grows at
  least linearly in the norm of `z`.
* `growth_critical_attained`: the minimum over all levels `z`, which defines the critical levels, is
  then attained too.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.ComparativeStatics

variable {E τ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

variable (M : InventoryModel E τ) (Y : ℕ → Set E) in
/-- **Conditions on the data** under which the inventory problem is well posed. -/
structure GrowthConditions (T : Set τ) (m : ℕ) (a : ℕ → τ → E →L[ℝ] ℝ) : Prop where
  γ_nonneg : 0 ≤ M.γ
  probability : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, IsProbabilityMeasure (M.demand i t)
  mean : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, Integrable (fun w => w) (M.demand i t)
  zero_mem : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → 0 ∈ Y i
  cost_convex : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ConvexOn ℝ (Y i) fun y => M.cost i y t
  hold_convex : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ConvexOn ℝ Set.univ fun z => M.hold i z t
  last : ∀ t ∈ T, a (m + 1) t = 0
  cost_lower : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∃ K, ∀ y ∈ Y i, a i t y - K ≤ M.cost i y t
  hold_lower : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∃ K, ∀ z,
    -K ≤ a i t z - M.γ * a (i + 1) t z + M.hold i z t
  hold_upper : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∃ K, ∀ z, M.hold i z t ≤ K * (1 + ‖z‖)

/-- The growth of the function `f_i(x, t)` that is preserved by the backward induction. -/
def LinearGrowth (V : E → ℝ) (b : E →L[ℝ] ℝ) : Prop :=
  ConvexOn ℝ Set.univ V ∧ ∃ K, ∀ x, -b x - K ≤ V x ∧ V x ≤ K * (1 + ‖x‖)

omit [MeasurableSpace E] in
/-- A function of linear growth is bounded in absolute value by a multiple of `1 + ‖x‖`. -/
theorem LinearGrowth.abs_le {V : E → ℝ} {b : E →L[ℝ] ℝ} (h : LinearGrowth V b) :
    ∃ K, 0 ≤ K ∧ ∀ x, |V x| ≤ K * (1 + ‖x‖) := by
  obtain ⟨-, K, hK⟩ := h
  refine ⟨|K| + ‖b‖, by positivity, fun x => ?_⟩
  have h1 := (hK x).1
  have h2 := (hK x).2
  have h3 := b.le_opNorm x
  rw [Real.norm_eq_abs] at h3
  have h4 := le_abs_self (b x)
  have h5 := le_abs_self K
  have h6 := norm_nonneg x
  have h7 := norm_nonneg b
  have h8 := abs_nonneg K
  have h9 : 0 ≤ |K| * ‖x‖ := by positivity
  have h10 : K * (1 + ‖x‖) ≤ |K| * (1 + ‖x‖) := mul_le_mul_of_nonneg_right h5 (by positivity)
  have h11 : 0 ≤ ‖b‖ * ‖x‖ := by positivity
  rw [_root_.abs_le]
  constructor <;> nlinarith

/-- If `V` has linear growth and demand has a finite mean, then `V(z - w)` is integrable. -/
theorem LinearGrowth.integrable [FiniteDimensional ℝ E] [BorelSpace E] {V : E → ℝ}
    {b : E →L[ℝ] ℝ} (h : LinearGrowth V b) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun w => w) μ) (z : E) : Integrable (fun w => V (z - w)) μ := by
  have hc : Continuous V := by
    rw [← continuousOn_univ]
    exact h.1.continuousOn isOpen_univ
  obtain ⟨K, hK0, hK⟩ := LinearGrowth.abs_le h
  have hb : Integrable (fun w => K * (1 + ‖z‖) + K * ‖w‖) μ :=
    (integrable_const _).add (hμ.norm.const_mul K)
  refine hb.mono' (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs]
  refine (hK _).trans ?_
  have := mul_le_mul_of_nonneg_left (norm_sub_le z w) hK0
  linarith

/-- The expected future cost is bounded below by a linear function. -/
theorem LinearGrowth.integral_lower [FiniteDimensional ℝ E] [BorelSpace E] {V : E → ℝ}
    {b : E →L[ℝ] ℝ} (h : LinearGrowth V b) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun w => w) μ) : ∃ K, ∀ z, -b z - K ≤ ∫ w, V (z - w) ∂μ := by
  obtain ⟨K, hK⟩ := h.2
  refine ⟨K - ∫ w, b w ∂μ, fun z => ?_⟩
  have hb : Integrable (fun w => b w) μ := b.integrable_comp hμ
  have h1 : ∫ w, ((-b z - K) + b w) ∂μ ≤ ∫ w, V (z - w) ∂μ := by
    refine integral_mono ((integrable_const _).add hb) (h.integrable hμ z) fun w => ?_
    have := (hK (z - w)).1
    rw [map_sub] at this
    simp only
    linarith
  have h2 : ∫ w, ((-b z - K) + b w) ∂μ = (-b z - K) + ∫ w, b w ∂μ := by
    refine (integral_add (integrable_const (-b z - K)) hb).trans ?_
    simp
  linarith

/-- The expected future cost grows at most linearly. -/
theorem LinearGrowth.integral_upper [FiniteDimensional ℝ E] [BorelSpace E] {V : E → ℝ}
    {b : E →L[ℝ] ℝ} (h : LinearGrowth V b) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun w => w) μ) :
    ∃ K, 0 ≤ K ∧ ∀ z, ∫ w, V (z - w) ∂μ ≤ K * (1 + ‖z‖) := by
  obtain ⟨K, hK0, hK⟩ := h.abs_le
  have hI : 0 ≤ ∫ w, ‖w‖ ∂μ := integral_nonneg fun w => norm_nonneg w
  refine ⟨K + K * ∫ w, ‖w‖ ∂μ, by positivity, fun z => ?_⟩
  have h1 : ∫ w, V (z - w) ∂μ ≤ ∫ w, (K * (1 + ‖z‖) + K * ‖w‖) ∂μ := by
    refine integral_mono (h.integrable hμ z) ((integrable_const _).add (hμ.norm.const_mul K))
      fun w => ?_
    have h2 := (le_abs_self _).trans (hK (z - w))
    have h3 := mul_le_mul_of_nonneg_left (norm_sub_le z w) hK0
    simp only
    linarith
  have h2 : ∫ w, (K * (1 + ‖z‖) + K * ‖w‖) ∂μ = K * (1 + ‖z‖) + K * ∫ w, ‖w‖ ∂μ := by
    refine (integral_add (integrable_const _) (hμ.norm.const_mul K)).trans ?_
    rw [integral_const_mul K fun w : E => ‖w‖]
    simp
  have h3 : 0 ≤ K * (∫ w, ‖w‖ ∂μ) * ‖z‖ := by positivity
  linarith

/-- A lower bound for the cost of a level after production, if `f_{i+1}` has linear growth. -/
theorem growth_level_lower [FiniteDimensional ℝ E] [BorelSpace E] {M : InventoryModel E τ}
    {Y : ℕ → Set E} {T : Set τ} {m : ℕ} {a : ℕ → τ → E →L[ℝ] ℝ}
    (hG : GrowthConditions M Y T m a) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) {t : τ} (ht : t ∈ T)
    (h : LinearGrowth (fun x => M.optCost Y m (i + 1) x t) (a (i + 1) t)) :
    ∃ K, ∀ x z, z - x ∈ Y i → a i t z - M.γ * a (i + 1) t z + M.hold i z t - a i t x - K ≤
      M.levelCost Y m i z x t := by
  have := hG.probability h1 h2 t ht
  obtain ⟨K₁, hK₁⟩ := hG.cost_lower h1 h2 t ht
  obtain ⟨K₂, hK₂⟩ := h.integral_lower (hG.mean h1 h2 t ht)
  refine ⟨K₁ + M.γ * K₂, fun x z hz => ?_⟩
  have h3 := hK₁ _ hz
  have h4 := mul_le_mul_of_nonneg_left (hK₂ z) hG.γ_nonneg
  rw [map_sub] at h3
  rw [InventoryModel.levelCost]
  linarith

/-- The costs that are minimized are bounded below, if `f_{i+1}` has linear growth. -/
theorem growth_bddBelow [FiniteDimensional ℝ E] [BorelSpace E] {M : InventoryModel E τ}
    {Y : ℕ → Set E} {T : Set τ} {m : ℕ} {a : ℕ → τ → E →L[ℝ] ℝ}
    (hG : GrowthConditions M Y T m a) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) {t : τ} (ht : t ∈ T)
    (h : LinearGrowth (fun x => M.optCost Y m (i + 1) x t) (a (i + 1) t)) :
    ∃ K, ∀ x, ∀ b ∈ (fun z => M.levelCost Y m i z x t) '' {z | z - x ∈ Y i}, -a i t x - K ≤ b := by
  obtain ⟨K₁, hK₁⟩ := growth_level_lower hG h1 h2 ht h
  obtain ⟨K₂, hK₂⟩ := hG.hold_lower h1 h2 t ht
  refine ⟨K₁ + K₂, fun x => ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h3 := hK₁ x z hz
  have h4 := hK₂ z
  simp only
  linarith

/-- Under the growth conditions each `f_i(x, t)` is convex and of linear growth in `x`. -/
theorem growth_optCost [FiniteDimensional ℝ E] [BorelSpace E] {M : InventoryModel E τ}
    {Y : ℕ → Set E} {T : Set τ} {m : ℕ} {a : ℕ → τ → E →L[ℝ] ℝ}
    (hG : GrowthConditions M Y T m a) {t : τ} (ht : t ∈ T) : ∀ i, 1 ≤ i → i ≤ m + 1 →
      LinearGrowth (fun x => M.optCost Y m i x t) (a i t) := by
  refine inventory_backward ?_ ?_
  · refine ⟨?_, 0, fun x => ?_⟩
    · simp only [M.optCost_last]
      exact convexOn_const 0 convex_univ
    · simp [M.optCost_last, hG.last t ht]
  · intro i h1 h2 ih
    have := hG.probability h1 h2 t ht
    obtain ⟨K₁, hK₁⟩ := growth_bddBelow hG h1 h2 ht ih
    obtain ⟨K₂, hK₂⟩ := hG.hold_upper h1 h2 t ht
    obtain ⟨K₃, hK₃, hK₃'⟩ := ih.integral_upper (hG.mean h1 h2 t ht)
    have hzero : ∀ x : E, x ∈ {z | z - x ∈ Y i} := fun x => by
      simpa using hG.zero_mem h1 h2
    refine ⟨inventory_convex_one h2 hG.γ_nonneg (ih.integrable (hG.mean h1 h2 t ht))
      (fun x => ⟨_, hK₁ x⟩) ⟨0, hG.zero_mem h1 h2⟩ (hG.cost_convex h1 h2 t ht)
      (hG.hold_convex h1 h2 t ht) ih.1, |K₁| + |M.cost i 0 t| + |K₂| + M.γ * K₃, fun x => ?_⟩
    have e1 : 0 ≤ |K₁| := abs_nonneg _
    have e2 : 0 ≤ |M.cost i 0 t| := abs_nonneg _
    have e3 : 0 ≤ |K₂| := abs_nonneg _
    have e4 : 0 ≤ M.γ * K₃ := mul_nonneg hG.γ_nonneg hK₃
    have e5 : 0 ≤ ‖x‖ := norm_nonneg x
    constructor
    · have h3 : -a i t x - K₁ ≤ M.optCost Y m i x t := by
        rw [M.optCost_eq Y h2]
        exact le_csInf ⟨_, x, hzero x, rfl⟩ (hK₁ x)
      have := le_abs_self K₁
      simp only
      linarith
    · have h3 : M.optCost Y m i x t ≤ M.levelCost Y m i x x t := by
        rw [M.optCost_eq Y h2]
        exact csInf_le ⟨_, hK₁ x⟩ ⟨x, hzero x, rfl⟩
      rw [InventoryModel.levelCost, sub_self] at h3
      have h4 := mul_le_mul_of_nonneg_left (hK₃' x) hG.γ_nonneg
      have h5 := hK₂ x
      have h6 := le_abs_self (M.cost i 0 t)
      have h7 : K₂ * (1 + ‖x‖) ≤ |K₂| * (1 + ‖x‖) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      have h8 : 0 ≤ (|K₁| + |M.cost i 0 t|) * ‖x‖ := by positivity
      simp only
      linarith

/-- **The standing assumptions follow from conditions on the data** (Topkis, pp. 169 and 171): the
expected future costs exist and the costs to be minimized are bounded below. -/
theorem growth_wellPosed [FiniteDimensional ℝ E] [BorelSpace E] {M : InventoryModel E τ}
    {Y : ℕ → Set E} {T : Set τ} {m : ℕ} {a : ℕ → τ → E →L[ℝ] ℝ}
    (hG : GrowthConditions M Y T m a) : WellPosed M Y T m := by
  refine ⟨hG.γ_nonneg, hG.probability, fun i h1 h2 t ht z => ?_, fun i h1 h2 t ht x => ?_⟩
  · have := hG.probability h1 h2 t ht
    exact (growth_optCost hG ht (i + 1) (by omega) (by omega)).integrable (hG.mean h1 h2 t ht) z
  · obtain ⟨K, hK⟩ :=
      growth_bddBelow hG h1 h2 ht (growth_optCost hG ht (i + 1) (by omega) (by omega))
    exact ⟨_, hK x⟩

omit [NormedSpace ℝ E] [MeasurableSpace E] in
/-- A function that is continuous on a nonempty closed set and grows at least linearly in the norm
attains its minimum on the set. -/
theorem growth_attained [ProperSpace E] {φ : E → ℝ} {S : Set E} (hS : IsClosed S)
    (hne : S.Nonempty) (hφ : ContinuousOn φ S) {ε K : ℝ} (hε : 0 < ε)
    (h : ∀ z ∈ S, ε * ‖z‖ - K ≤ φ z) : (argminOn φ S).Nonempty := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨z, hz, hmin⟩ := hφ.exists_isMinOn' hS hz₀ (by
    rw [Filter.eventually_inf_principal]
    filter_upwards [(tendsto_norm_cocompact_atTop (E := E)).eventually_ge_atTop
      ((φ z₀ + K) / ε)] with z hz hzS
    have h1 := h z hzS
    have h2 := (div_le_iff₀ hε).1 hz
    linarith)
  exact ⟨z, hz, fun y hy => hmin hy⟩

/-- The cost of the level after production, apart from the production cost, is continuous. -/
theorem growth_continuous [FiniteDimensional ℝ E] [BorelSpace E] {M : InventoryModel E τ}
    {Y : ℕ → Set E} {T : Set τ} {m : ℕ} {a : ℕ → τ → E →L[ℝ] ℝ}
    (hG : GrowthConditions M Y T m a) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) {t : τ} (ht : t ∈ T) :
    Continuous fun z => M.hold i z t +
      M.γ * ∫ w, M.optCost Y m (i + 1) (z - w) t ∂M.demand i t := by
  have h := (hG.hold_convex h1 h2 t ht).add ((inventory_future_convex
    (growth_optCost hG ht (i + 1) (by omega) (by omega)).1
    ((growth_wellPosed hG).integrable h1 h2 t ht)).smul hG.γ_nonneg)
  rw [← continuousOn_univ]
  exact h.continuousOn isOpen_univ

/-- **All minima in (3.10.1) are attained** (Topkis, p. 171) if production costs are continuous on
closed sets of production levels and the holding and penalty costs outweigh the linear bounds. -/
theorem growth_minimaAttained [FiniteDimensional ℝ E] [BorelSpace E] {M : InventoryModel E τ}
    {Y : ℕ → Set E} {T : Set τ} {m : ℕ} {a : ℕ → τ → E →L[ℝ] ℝ}
    (hG : GrowthConditions M Y T m a) (hY : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → IsClosed (Y i))
    (hc : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ContinuousOn (fun y => M.cost i y t) (Y i))
    (hL : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∃ ε K, 0 < ε ∧ ∀ z,
      ε * ‖z‖ - K ≤ a i t z - M.γ * a (i + 1) t z + M.hold i z t) :
    MinimaAttained M Y T m := by
  intro i h1 h2 t ht x
  have := FiniteDimensional.proper ℝ E
  obtain ⟨K₁, hK₁⟩ :=
    growth_level_lower hG h1 h2 ht (growth_optCost hG ht (i + 1) (by omega) (by omega))
  obtain ⟨ε, K₂, hε, hK₂⟩ := hL h1 h2 t ht
  have hsub : Continuous fun z : E => z - x := continuous_id.sub continuous_const
  refine growth_attained ((hY h1 h2).preimage hsub)
    ⟨x, by simpa using hG.zero_mem h1 h2⟩ ?_ hε (K := K₂ + a i t x + K₁) fun z hz => ?_
  · have h3 : ContinuousOn (fun z => M.cost i (z - x) t) {z | z - x ∈ Y i} :=
      (hc h1 h2 t ht).comp hsub.continuousOn fun z hz => hz
    refine (h3.add (growth_continuous hG h1 h2 ht).continuousOn).congr fun z _ => ?_
    simp only [InventoryModel.levelCost, Pi.add_apply]
    ring
  · have h3 := hK₁ x z hz
    have h4 := hK₂ z
    linarith

/-- **The minimum over all levels is attained** (Topkis, p. 173): the function
`a_i(z) + L_i(z, t) + γ ∫ f_{i+1}(z - w, t) dF_{t,i}(w)` has a minimizer. -/
theorem growth_critical_attained [FiniteDimensional ℝ E] [BorelSpace E] {M : InventoryModel E τ}
    {Y : ℕ → Set E} {T : Set τ} {m : ℕ} {a : ℕ → τ → E →L[ℝ] ℝ}
    (hG : GrowthConditions M Y T m a) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) {t : τ} (ht : t ∈ T)
    (hL : ∃ ε K, 0 < ε ∧ ∀ z, ε * ‖z‖ - K ≤ a i t z - M.γ * a (i + 1) t z + M.hold i z t) :
    (argminOn (fun z => a i t z + M.hold i z t +
      M.γ * ∫ w, M.optCost Y m (i + 1) (z - w) t ∂M.demand i t) Set.univ).Nonempty := by
  have := FiniteDimensional.proper ℝ E
  have := hG.probability h1 h2 t ht
  obtain ⟨K₁, hK₁⟩ := (growth_optCost hG ht (i + 1) (by omega) (by omega)).integral_lower
    (hG.mean h1 h2 t ht)
  obtain ⟨ε, K₂, hε, hK₂⟩ := hL
  refine growth_attained isClosed_univ ⟨0, trivial⟩ ?_ hε (K := K₂ + M.γ * K₁) fun z _ => ?_
  · refine ((a i t).continuous.add (growth_continuous hG h1 h2 ht)).continuousOn.congr
      fun z _ => ?_
    simp only [add_assoc, Pi.add_apply]
  · have h3 := mul_le_mul_of_nonneg_left (hK₁ z) hG.γ_nonneg
    have h4 := hK₂ z
    linarith

end Topkis.DynamicStochastic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Linear holding and penalty costs (Topkis, Lemma 3.10.1, p. 173)

* `holdingPenaltyCost`: the function
  `L(z) = p ∫ ((w - z) ∨ 0) dF(w) + h ∫ ((z - w) ∨ 0) dF(w)`.
* `lemma_3_10_1`: with a penalty cost `p_t` increasing in `t`, a holding cost `h_t` decreasing in
  `t` and stochastically increasing demand, `L(z, t)` is convex in `z` and submodular in `(z, t)`.
* `claim_3_10_conditions_single`: with these costs all hypotheses of Theorem 3.10.3 and of the
  statements on critical levels hold, including the assumptions that expected values exist and that
  minima are attained, if `-h_{t,i} < c_{t,i} - γ c_{t,i+1} < p_{t,i}`.
* `claim_3_10_conditions_convex`: the same for Theorem 3.10.2, for a continuous convex production
  cost that is bounded below, and positive holding and penalty costs.

Demand has a finite mean.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- The expected holding and penalty cost with the penalty `p` for each unit of unsatisfied demand
and the cost `h` of each unit of stock at the end of the period (Topkis, p. 173). -/
noncomputable def holdingPenaltyCost (p h : ℝ) (μ : Measure ℝ) (z : ℝ) : ℝ :=
  p * ∫ w, (w - z) ⊔ 0 ∂μ + h * ∫ w, (z - w) ⊔ 0 ∂μ

/-- The cost of a net inventory level `y` at the end of a period. -/
theorem holding_eq_integral {p h : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun w => w) μ) (z : ℝ) :
    Integrable (fun w => p * (-(z - w) ⊔ 0) + h * ((z - w) ⊔ 0)) μ ∧
      holdingPenaltyCost p h μ z = ∫ w, (p * (-(z - w) ⊔ 0) + h * ((z - w) ⊔ 0)) ∂μ := by
  have h1 : Integrable (fun w => (z - w) ⊔ 0) μ := ((integrable_const z).sub hμ).pos_part
  have h2 : Integrable (fun w => (w - z) ⊔ 0) μ := (hμ.sub (integrable_const z)).pos_part
  simp only [neg_sub]
  refine ⟨(h2.const_mul p).add (h1.const_mul h), ?_⟩
  refine Eq.symm ((integral_add (h2.const_mul p) (h1.const_mul h)).trans ?_)
  rw [integral_const_mul p, integral_const_mul h, holdingPenaltyCost]

/-- The cost of a net inventory level is convex in the level. -/
theorem holding_level_convex {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) :
    ConvexOn ℝ Set.univ fun y : ℝ => p * (-y ⊔ 0) + h * (y ⊔ 0) := by
  have h1 : ConvexOn ℝ Set.univ fun y : ℝ => y ⊔ 0 :=
    (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
  have h2 : ConvexOn ℝ Set.univ fun y : ℝ => -y ⊔ 0 :=
    (concaveOn_id convex_univ).neg.sup (convexOn_const 0 convex_univ)
  exact (h2.smul hp).add (h1.smul hh)

/-- **Lemma 3.10.1**, convexity (Topkis, p. 173). -/
theorem lemma_3_10_1_convex {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable (fun w => w) μ) :
    ConvexOn ℝ Set.univ (holdingPenaltyCost p h μ) := by
  have := inventory_future_convex (holding_level_convex hp hh)
    fun z => (holding_eq_integral hμ z).1
  exact this.congr fun z _ => (holding_eq_integral hμ z).2.symm

/-- **Lemma 3.10.1** (Topkis, p. 173): if the penalty cost `p_t ≥ 0` is increasing in `t`, the
holding cost `h_t ≥ 0` is decreasing in `t` and demand is stochastically increasing in `t`, then the
expected holding and penalty cost is convex in the level `z` and submodular in `(z, t)`. -/
theorem lemma_3_10_1 {τ : Type*} [LinearOrder τ] {T : Set τ} {p h : τ → ℝ} {μ : τ → Measure ℝ}
    (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) (hi : ∀ t ∈ T, Integrable (fun w => w) (μ t))
    (hp : ∀ t ∈ T, 0 ≤ p t) (hp' : MonotoneOn p T) (hh : ∀ t ∈ T, 0 ≤ h t) (hh' : AntitoneOn h T)
    (hS : StochIncreasingOn μ T) :
    (∀ t ∈ T, ConvexOn ℝ Set.univ fun z => holdingPenaltyCost (p t) (h t) (μ t) z) ∧
      SubmodularOn (fun q : ℝ × τ => holdingPenaltyCost (p q.2) (h q.2) (μ q.2) q.1)
        (Set.univ ×ˢ T) := by
  refine ⟨fun t ht => ?_, ?_⟩
  · have := hμ t ht
    exact lemma_3_10_1_convex (hp t ht) (hh t ht) (hi t ht)
  · have hf : SubmodularOn (fun q : ℝ × τ => p q.2 * (-q.1 ⊔ 0) + h q.2 * (q.1 ⊔ 0))
        (Set.univ ×ˢ T) := by
      refine (corollary_2_6_1_prod_submodular
        (f := fun y t => p t * (-y ⊔ 0) + h t * (y ⊔ 0))).2 ?_
      intro x y s t hxy hst hs _ ht _
      have h1 : -y ⊔ 0 ≤ -x ⊔ 0 := sup_le_sup_right (neg_le_neg hxy) 0
      have h2 : x ⊔ 0 ≤ y ⊔ 0 := sup_le_sup_right hxy 0
      have h3 := mul_nonneg (sub_nonneg.2 (hp' hs.2 ht.2 hst)) (sub_nonneg.2 h1)
      have h4 := mul_nonneg (sub_nonneg.2 (hh' hs.2 ht.2 hst)) (sub_nonneg.2 h2)
      simp only
      linarith
    have h1 := corollary_3_10_1_submodular (f := fun y t => p t * (-y ⊔ 0) + h t * (y ⊔ 0)) hμ hS hf
      (fun t ht => holding_level_convex (hp t ht) (hh t ht)) fun x t ht => by
        have := hμ t ht
        exact (holding_eq_integral (hi t ht) x).1
    have he : ∀ q ∈ (Set.univ ×ˢ T : Set (ℝ × τ)),
        holdingPenaltyCost (p q.2) (h q.2) (μ q.2) q.1 = _ := fun q hq => by
      have := hμ q.2 hq.2
      exact (holding_eq_integral (hi q.2 hq.2) q.1).2
    intro q hq r hr
    have hj : q ⊔ r ∈ (Set.univ ×ˢ T : Set (ℝ × τ)) := ⟨trivial, LinearOrder.supClosed T hq.2 hr.2⟩
    have hm : q ⊓ r ∈ (Set.univ ×ˢ T : Set (ℝ × τ)) := ⟨trivial, LinearOrder.infClosed T hq.2 hr.2⟩
    have := h1 hq hr
    simp only [he q hq, he r hr, he _ hj, he _ hm] at this ⊢
    exact this

/-- The holding and penalty cost outweighs a linear cost `k z` with `-h < k < p`. -/
theorem holding_coercive {p h k ε : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (h1 : ε ≤ p - k)
    (h2 : ε ≤ h + k) {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable (fun w => w) μ) :
    ∃ K, ∀ z, ε * |z| - K ≤ k * z + holdingPenaltyCost p h μ z := by
  have hsub : ∀ z, ∫ w, (z - w) ∂μ = z - ∫ w, w ∂μ := fun z => by
    refine (integral_sub (integrable_const z) hμ).trans ?_
    simp
  have hsub' : ∀ z, ∫ w, (w - z) ∂μ = ∫ w, w ∂μ - z := fun z => by
    refine (integral_sub hμ (integrable_const z)).trans ?_
    simp
  refine ⟨|h * ∫ w, w ∂μ| + |p * ∫ w, w ∂μ|, fun z => ?_⟩
  have i1 : Integrable (fun w => (z - w) ⊔ 0) μ := ((integrable_const z).sub hμ).pos_part
  have i2 : Integrable (fun w => (w - z) ⊔ 0) μ := (hμ.sub (integrable_const z)).pos_part
  have e1 : z - ∫ w, w ∂μ ≤ ∫ w, (z - w) ⊔ 0 ∂μ := by
    rw [← hsub]
    exact integral_mono ((integrable_const z).sub hμ) i1 fun w => le_sup_left
  have e2 : ∫ w, w ∂μ - z ≤ ∫ w, (w - z) ⊔ 0 ∂μ := by
    rw [← hsub']
    exact integral_mono (hμ.sub (integrable_const z)) i2 fun w => le_sup_left
  have e3 : 0 ≤ ∫ w, (z - w) ⊔ 0 ∂μ := integral_nonneg fun w => le_sup_right
  have e4 : 0 ≤ ∫ w, (w - z) ⊔ 0 ∂μ := integral_nonneg fun w => le_sup_right
  have f1 := mul_le_mul_of_nonneg_left e1 hh
  have f2 := mul_le_mul_of_nonneg_left e2 hp
  have f3 := mul_nonneg hh e3
  have f4 := mul_nonneg hp e4
  have g1 := neg_abs_le (h * ∫ w, w ∂μ)
  have g2 := neg_abs_le (p * ∫ w, w ∂μ)
  have g3 := le_abs_self (h * ∫ w, w ∂μ)
  have g4 := abs_nonneg (p * ∫ w, w ∂μ)
  have g5 := abs_nonneg (h * ∫ w, w ∂μ)
  rw [holdingPenaltyCost]
  rcases le_total 0 z with hz | hz
  · have h3 := mul_le_mul_of_nonneg_right h2 hz
    rw [abs_of_nonneg hz]
    linarith
  · have h3 := mul_le_mul_of_nonneg_right h1 (neg_nonneg.2 hz)
    rw [abs_of_nonpos hz]
    linarith

/-- The holding and penalty cost grows at most linearly. -/
theorem holding_upper {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable (fun w => w) μ) :
    ∃ K, 0 ≤ K ∧ ∀ z, holdingPenaltyCost p h μ z ≤ K * (1 + |z|) := by
  have hI : 0 ≤ ∫ w, |w| ∂μ := integral_nonneg fun w => abs_nonneg w
  have hadd : ∀ z, ∫ w, (|z| + |w|) ∂μ = |z| + ∫ w, |w| ∂μ := fun z => by
    refine (integral_add (integrable_const |z|) hμ.abs).trans ?_
    simp
  refine ⟨(p + h) * (1 + ∫ w, |w| ∂μ), by positivity, fun z => ?_⟩
  have hb : Integrable (fun w => |z| + |w|) μ := (integrable_const |z|).add hμ.abs
  have e1 : ∫ w, (z - w) ⊔ 0 ∂μ ≤ |z| + ∫ w, |w| ∂μ := by
    rw [← hadd]
    refine integral_mono ((integrable_const z).sub hμ).pos_part hb fun w => ?_
    exact sup_le ((le_abs_self _).trans (abs_sub z w)) (by positivity)
  have e2 : ∫ w, (w - z) ⊔ 0 ∂μ ≤ |z| + ∫ w, |w| ∂μ := by
    rw [← hadd]
    refine integral_mono (hμ.sub (integrable_const z)).pos_part hb fun w => ?_
    exact sup_le ((le_abs_self _).trans ((abs_sub w z).trans (add_comm _ _).le)) (by positivity)
  have f1 := mul_le_mul_of_nonneg_left e1 hh
  have f2 := mul_le_mul_of_nonneg_left e2 hp
  have f3 : 0 ≤ (p + h) * (1 + (∫ w, |w| ∂μ) * |z|) := by positivity
  rw [holdingPenaltyCost]
  linarith

/-- The inventory problem with the holding and penalty costs of Lemma 3.10.1 and the production
costs `κ`. -/
noncomputable def holdingModel {τ : Type*} (κ : ℕ → ℝ → τ → ℝ) (p h : ℕ → τ → ℝ)
    (μ : ℕ → τ → Measure ℝ) (γ : ℝ) : InventoryModel ℝ τ where
  cost := κ
  hold := fun i z t => holdingPenaltyCost (p i t) (h i t) (μ i t) z
  demand := μ
  γ := γ

variable {τ : Type*} [LinearOrder τ] (p h : ℕ → τ → ℝ) (μ : ℕ → τ → Measure ℝ) in
/-- The **conditions of Lemma 3.10.1** in each of the periods `1, …, m`, with demand of finite
mean. -/
structure HoldingConditions (T : Set τ) (m : ℕ) : Prop where
  probability : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, IsProbabilityMeasure (μ i t)
  mean : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, Integrable (fun w => w) (μ i t)
  penalty_nonneg : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, 0 ≤ p i t
  penalty_increasing : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → MonotoneOn (p i) T
  holding_nonneg : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, 0 ≤ h i t
  holding_decreasing : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → AntitoneOn (h i) T
  demand_increasing : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → StochIncreasingOn (μ i) T

/-- The growth conditions for the costs of Lemma 3.10.1. -/
theorem holding_growth {τ : Type*} [LinearOrder τ] {κ : ℕ → ℝ → τ → ℝ} {p h : ℕ → τ → ℝ}
    {μ : ℕ → τ → Measure ℝ} {γ : ℝ} {T : Set τ} {m : ℕ} (hH : HoldingConditions p h μ T m)
    (hγ : 0 ≤ γ) {Y : ℕ → Set ℝ} (h0 : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → 0 ∈ Y i) {c : ℕ → τ → ℝ}
    (hκ : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ConvexOn ℝ (Y i) fun y => κ i y t)
    (hκ' : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∃ K, ∀ y ∈ Y i, c i t * y - K ≤ κ i y t)
    (hc : ∀ t ∈ T, c (m + 1) t = 0)
    (hlow : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, -h i t < c i t - γ * c (i + 1) t)
    (hupp : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, c i t - γ * c (i + 1) t < p i t) :
    GrowthConditions (holdingModel κ p h μ γ) Y T m
        (fun i t => c i t • ContinuousLinearMap.id ℝ ℝ) ∧
      ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∃ ε K, 0 < ε ∧ ∀ z : ℝ, ε * ‖z‖ - K ≤
        (c i t • ContinuousLinearMap.id ℝ ℝ) z - γ * (c (i + 1) t • ContinuousLinearMap.id ℝ ℝ) z +
          (holdingModel κ p h μ γ).hold i z t := by
  have hco : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∃ ε K, 0 < ε ∧ ∀ z : ℝ, ε * ‖z‖ - K ≤
      (c i t • ContinuousLinearMap.id ℝ ℝ) z - γ * (c (i + 1) t • ContinuousLinearMap.id ℝ ℝ) z +
        (holdingModel κ p h μ γ).hold i z t := by
    intro i h1 h2 t ht
    have := hH.probability h1 h2 t ht
    have e1 := hlow h1 h2 t ht
    have e2 := hupp h1 h2 t ht
    obtain ⟨K, hK⟩ := holding_coercive (hH.penalty_nonneg h1 h2 t ht)
      (hH.holding_nonneg h1 h2 t ht) (min_le_left (p i t - (c i t - γ * c (i + 1) t))
        (h i t + (c i t - γ * c (i + 1) t))) (min_le_right _ _) (hH.mean h1 h2 t ht)
    have e3 : 0 < h i t + (c i t - γ * c (i + 1) t) := by linarith
    refine ⟨_, K, lt_min (sub_pos.2 e2) e3, fun z => ?_⟩
    have := hK z
    simp only [Real.norm_eq_abs, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, holdingModel]
    linarith
  refine ⟨⟨hγ, hH.probability, hH.mean, h0, hκ, ?_, ?_, ?_, ?_, ?_⟩, hco⟩
  · intro i h1 h2 t ht
    have := hH.probability h1 h2 t ht
    exact lemma_3_10_1_convex (hH.penalty_nonneg h1 h2 t ht) (hH.holding_nonneg h1 h2 t ht)
      (hH.mean h1 h2 t ht)
  · intro t ht
    simp [hc t ht]
  · intro i h1 h2 t ht
    obtain ⟨K, hK⟩ := hκ' h1 h2 t ht
    exact ⟨K, fun y hy => hK y hy⟩
  · intro i h1 h2 t ht
    obtain ⟨ε, K, hε, hK⟩ := hco h1 h2 t ht
    refine ⟨K, fun z => ?_⟩
    have h3 := hK z
    have h4 : 0 ≤ ε * ‖z‖ := by positivity
    have h5 : -K ≤ ε * ‖z‖ - K := by linarith
    exact h5.trans h3
  · intro i h1 h2 t ht
    have := hH.probability h1 h2 t ht
    obtain ⟨K, -, hK⟩ := holding_upper (hH.penalty_nonneg h1 h2 t ht)
      (hH.holding_nonneg h1 h2 t ht) (hH.mean h1 h2 t ht)
    exact ⟨K, hK⟩

/-- **The hypotheses of Theorem 3.10.3 hold** for the holding and penalty costs of Lemma 3.10.1
(Topkis, p. 173), if the unit costs satisfy `-h_{t,i} < c_{t,i} - γ c_{t,i+1} < p_{t,i}`: expected
values exist, all minima are attained, the conditions of the theorem hold, and critical levels
exist. The sets of production levels are closed intervals that contain `0`. -/
theorem claim_3_10_conditions_single {τ : Type*} [LinearOrder τ] {p h : ℕ → τ → ℝ}
    {μ : ℕ → τ → Measure ℝ} {γ : ℝ} {T : Set τ} {m : ℕ} (hH : HoldingConditions p h μ T m)
    (hγ : 0 ≤ γ) {Y : ℕ → Set ℝ} (h0 : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → 0 ∈ Y i)
    (hY : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → Convex ℝ (Y i)) (hY' : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → IsClosed (Y i))
    {c : ℕ → τ → ℝ} (hc : ∀ t ∈ T, c (m + 1) t = 0)
    (hd : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → AntitoneOn (fun t => c i t - γ * c (i + 1) t) T)
    (hlow : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, -h i t < c i t - γ * c (i + 1) t)
    (hupp : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, c i t - γ * c (i + 1) t < p i t) :
    WellPosed (holdingModel (fun i y t => c i t * y) p h μ γ) Y T m ∧
    MinimaAttained (holdingModel (fun i y t => c i t * y) p h μ γ) Y T m ∧
    SingleProductConditions (holdingModel (fun i y t => c i t * y) p h μ γ) Y T m c ∧
    ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ T,
      (criticalLevels (holdingModel (fun i y t => c i t * y) p h μ γ) Y c m i t).Nonempty := by
  obtain ⟨hG, hco⟩ := holding_growth (κ := fun i y t => c i t * y) hH hγ h0
    (fun i h1 h2 t _ => (unitCost (c i t)).convexOn (hY h1 h2))
    (fun i _ _ t _ => ⟨0, fun y _ => by simp⟩) hc hlow hupp
  refine ⟨growth_wellPosed hG, growth_minimaAttained hG hY' (fun i _ _ t _ =>
    (continuous_const.mul continuous_id).continuousOn) hco, ?_, fun i h1 h2 t ht => ?_⟩
  · have hL := fun i (h1 : 1 ≤ i) (h2 : i ≤ m) => lemma_3_10_1 (hH.probability h1 h2)
      (hH.mean h1 h2) (hH.penalty_nonneg h1 h2) (hH.penalty_increasing h1 h2)
      (hH.holding_nonneg h1 h2) (hH.holding_decreasing h1 h2) (hH.demand_increasing h1 h2)
    exact ⟨hY, fun i h1 h2 => ⟨0, h0 h1 h2⟩, fun _ _ _ _ _ _ _ => rfl, hc, hd,
      fun i h1 h2 => hH.mean h1 h2.le, fun i h1 h2 => (hL i h1 h2).1,
      fun i h1 h2 => (hL i h1 h2).2, hH.demand_increasing⟩
  · have := growth_critical_attained hG h1 h2 ht (hco h1 h2 t ht)
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at this
    exact this

/-- **The hypotheses of Theorem 3.10.2 hold** for the holding and penalty costs of Lemma 3.10.1
(Topkis, p. 173), if these costs are positive and the production cost `κ_i(y)` is convex, continuous
and bounded below: expected values exist, all minima are attained, and the conditions of the theorem
hold. -/
theorem claim_3_10_conditions_convex {τ : Type*} [LinearOrder τ] {p h : ℕ → τ → ℝ}
    {μ : ℕ → τ → Measure ℝ} {γ : ℝ} {T : Set τ} {m : ℕ} (hH : HoldingConditions p h μ T m)
    (hγ : 0 ≤ γ) {Y : ℕ → Set ℝ} (h0 : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → 0 ∈ Y i)
    (hY' : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → IsClosed (Y i)) {κ : ℕ → ℝ → ℝ}
    (hκ : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ConvexOn ℝ (Y i) (κ i))
    (hκc : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ContinuousOn (κ i) (Y i))
    (hκb : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∃ K, ∀ y ∈ Y i, -K ≤ κ i y)
    (hh : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, 0 < h i t)
    (hp : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, 0 < p i t) :
    WellPosed (holdingModel (fun i y _ => κ i y) p h μ γ) Y T m ∧
    MinimaAttained (holdingModel (fun i y _ => κ i y) p h μ γ) Y T m ∧
    ConvexCostConditions (holdingModel (fun i y _ => κ i y) p h μ γ) Y T m := by
  obtain ⟨hG, hco⟩ := holding_growth (κ := fun i y _ => κ i y) (c := fun _ _ => 0) hH hγ h0
    (fun i h1 h2 t _ => hκ h1 h2) (fun i h1 h2 t _ => by
      obtain ⟨K, hK⟩ := hκb h1 h2
      exact ⟨K, fun y hy => by simpa using hK y hy⟩) (fun _ _ => rfl)
    (fun i h1 h2 t ht => by simpa using hh h1 h2 t ht)
    (fun i h1 h2 t ht => by simpa using hp h1 h2 t ht)
  refine ⟨growth_wellPosed hG, growth_minimaAttained hG hY' (fun i h1 h2 t _ => hκc h1 h2) hco, ?_⟩
  have hL := fun i (h1 : 1 ≤ i) (h2 : i ≤ m) => lemma_3_10_1 (hH.probability h1 h2)
    (hH.mean h1 h2) (hH.penalty_nonneg h1 h2) (hH.penalty_increasing h1 h2)
    (hH.holding_nonneg h1 h2) (hH.holding_decreasing h1 h2) (hH.demand_increasing h1 h2)
  exact ⟨fun i h1 h2 => ⟨0, h0 h1 h2⟩, fun i h1 h2 t _ => hκ h1 h2, fun _ _ _ _ _ _ _ _ _ => rfl,
    fun i h1 h2 => (hL i h1 h2).1, fun i h1 h2 => (hL i h1 h2).2, hH.demand_increasing⟩

end Topkis.DynamicStochastic

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Concrete inventory problems (Topkis, Subsection 3.10.2, pp. 170-174)

Data with any number `m` of periods that satisfy all hypotheses of the theorems of the subsection,
so that none of them is vacuous. The parameter `t ≥ 0` is the size of a possible order: demand is
`0` or `t` with probability one half each, and the penalty cost `5 + t` increases with `t`.

* `theorem_3_10_2_instance`: a single product with the production cost `y²`.
* `theorem_3_10_3_instance`: a single product with the unit production cost `1` and discount factor
  `1 / 2`. In the last period the only critical level is `t`
  (`theorem_3_10_3_instance_critical`), so the optimal decisions do depend on the parameter.
* `theorem_3_10_4_instance`: two products whose costs interact, with a distribution of demand that
  does not depend on `t`.

Each instance is given for production levels in any closed interval (box) of nonnegative levels that
contains `0`, so that it also covers the upper bounds on production.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- Demand is `0` or `v`, with probability one half each. -/
noncomputable def coinDemand {E : Type*} [MeasurableSpace E] [Zero E] (v : E) : Measure E :=
  (2⁻¹ : ENNReal) • Measure.dirac 0 + (2⁻¹ : ENNReal) • Measure.dirac v

/-- `coinDemand v` is a probability measure. -/
theorem coinDemand_probability {E : Type*} [MeasurableSpace E] [Zero E] (v : E) :
    IsProbabilityMeasure (coinDemand v) := by
  refine ⟨?_⟩
  simp [coinDemand, ENNReal.inv_two_add_inv_two]

/-- Every function is integrable with respect to `coinDemand v`. -/
theorem coinDemand_integrable {E F : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [Zero E] [NormedAddCommGroup F] (v : E) (φ : E → F) : Integrable φ (coinDemand v) := by
  have h : ∀ a : E, Integrable φ ((2⁻¹ : ENNReal) • Measure.dirac a) := fun a =>
    (integrable_dirac (by simp)).smul_measure (by simp)
  exact (h 0).add_measure (h v)

/-- The expectation with respect to `coinDemand v`. -/
theorem coinDemand_integral {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Zero E]
    (v : E) (φ : E → ℝ) : ∫ w, φ w ∂coinDemand v = (φ 0 + φ v) / 2 := by
  have h : ∀ a : E, Integrable φ ((2⁻¹ : ENNReal) • Measure.dirac a) := fun a =>
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [coinDemand, integral_add_measure (h 0) (h v), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Demand is stochastically increasing in the size of the possible order. -/
theorem coinDemand_increasing (T : Set ℝ) : StochIncreasingOn (fun t : ℝ => coinDemand t) T := by
  intro S hS hm s _ t _ hst
  have h : ∀ v : ℝ, (coinDemand v).real S =
      ((S.indicator 1 (0 : ℝ) : ℝ) + S.indicator 1 v) / 2 := by
    intro v
    have := coinDemand_probability v
    rw [← integral_indicator_one hm, coinDemand_integral]
  simp only [h]
  have h1 : (S.indicator 1 s : ℝ) ≤ S.indicator 1 t := by
    by_cases hs : s ∈ S
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hS hst hs)]
      simp
    · rw [Set.indicator_of_notMem hs]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  linarith

/-- The absolute value is convex. -/
theorem coin_abs_convex : ConvexOn ℝ Set.univ fun y : ℝ => |y| :=
  (convexOn_id convex_univ).sup (concaveOn_id convex_univ).neg

/-- The conditions of Lemma 3.10.1 for the penalty cost `5 + t`, the holding cost `1` and the
demand `0` or `t`. -/
theorem coin_holdingConditions (m : ℕ) : HoldingConditions (fun _ t => 5 + t) (fun _ _ => 1)
    (fun _ t => coinDemand t) (Set.Ici (0 : ℝ)) m where
  probability := fun _ _ _ t _ => coinDemand_probability t
  mean := fun _ _ _ t _ => coinDemand_integrable t _
  penalty_nonneg := fun _ _ _ t ht => add_nonneg (by norm_num) ht
  penalty_increasing := fun _ _ _ s _ t _ hst => add_le_add le_rfl hst
  holding_nonneg := fun _ _ _ _ _ => zero_le_one
  holding_decreasing := fun _ _ _ _ _ _ _ _ => le_rfl
  demand_increasing := fun _ _ _ => coinDemand_increasing _

/-- **An instance of Theorem 3.10.2** (Topkis, p. 172) with `m` periods and the production cost
`y²`. -/
theorem theorem_3_10_2_instance (m : ℕ) {Y : ℕ → Set ℝ} (h0 : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → 0 ∈ Y i)
    (hY : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → Convex ℝ (Y i)) (hY' : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → IsClosed (Y i)) :
    let M := holdingModel (fun _ y _ => y ^ 2) (fun _ t => 5 + t) (fun _ _ => 1)
      (fun _ t => coinDemand t) (1 / 2)
    WellPosed M Y (Set.Ici 0) m ∧ MinimaAttained M Y (Set.Ici 0) m ∧
      ConvexCostConditions M Y (Set.Ici 0) m :=
  claim_3_10_conditions_convex (κ := fun _ y => y ^ 2) (coin_holdingConditions m) (by norm_num) h0
    hY' (fun _ h1 h2 => (even_two.convexOn_pow).subset (Set.subset_univ _) (hY h1 h2))
    (fun _ _ _ => (continuous_pow 2).continuousOn)
    (fun _ _ _ => ⟨0, fun y _ => by simpa using sq_nonneg y⟩) (fun _ _ _ _ _ => zero_lt_one)
    fun _ _ _ t ht => add_pos_of_pos_of_nonneg (by norm_num) ht

/-- The unit production cost of the periods `1, …, m` is one, and `c_{t,m+1} = 0`. -/
noncomputable def coinCost (m : ℕ) : ℕ → ℝ → ℝ := fun i _ => if i ≤ m then 1 else 0

/-- The difference `c_{t,i} - γ c_{t,i+1}` for `coinCost` and `γ = 1 / 2`. -/
theorem coinCost_bounds {m i : ℕ} (h2 : i ≤ m) (t : ℝ) :
    1 / 2 ≤ coinCost m i t - 1 / 2 * coinCost m (i + 1) t ∧
      coinCost m i t - 1 / 2 * coinCost m (i + 1) t ≤ 1 := by
  simp only [coinCost, h2, ↓reduceIte]
  split_ifs <;> norm_num

/-- **An instance of Theorem 3.10.3** (Topkis, p. 172) and of the statements on critical levels
(p. 173), with `m` periods and the unit production cost one. -/
theorem theorem_3_10_3_instance (m : ℕ) {Y : ℕ → Set ℝ} (h0 : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → 0 ∈ Y i)
    (hY : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → Convex ℝ (Y i)) (hY' : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → IsClosed (Y i)) :
    let M := holdingModel (fun i y t => coinCost m i t * y) (fun _ t => 5 + t) (fun _ _ => 1)
      (fun _ t => coinDemand t) (1 / 2)
    WellPosed M Y (Set.Ici 0) m ∧ MinimaAttained M Y (Set.Ici 0) m ∧
      SingleProductConditions M Y (Set.Ici 0) m (coinCost m) ∧
      ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ Set.Ici (0 : ℝ),
        (criticalLevels M Y (coinCost m) m i t).Nonempty :=
  claim_3_10_conditions_single (coin_holdingConditions m) (by norm_num) h0 hY hY'
    (fun t _ => by simp [coinCost]) (fun _ _ _ _ _ _ _ _ => le_rfl)
    (fun _ _ h2 t _ => by linarith [(coinCost_bounds h2 t).1])
    fun _ _ h2 t ht => by
      have h3 : (0 : ℝ) ≤ t := ht
      linarith [(coinCost_bounds h2 t).2]

/-- In the instance of Theorem 3.10.3 the critical level of the last period is `t`: the optimal
decisions depend on the parameter. -/
theorem theorem_3_10_3_instance_critical {m : ℕ} (Y : ℕ → Set ℝ) {t : ℝ} (ht : 0 ≤ t) :
    criticalLevels (holdingModel (fun i y t => coinCost m i t * y) (fun _ t => 5 + t)
      (fun _ _ => 1) (fun _ t => coinDemand t) (1 / 2)) Y (coinCost m) m m t = {t} := by
  set G : ℝ → ℝ := fun z => z + ((5 + t) * (((0 - z) ⊔ 0 + (t - z) ⊔ 0) / 2) +
    1 * (((z - 0) ⊔ 0 + (z - t) ⊔ 0) / 2)) with hG
  have he : criticalLevels (holdingModel (fun i y t => coinCost m i t * y) (fun _ t => 5 + t)
      (fun _ _ => 1) (fun _ t => coinDemand t) (1 / 2)) Y (coinCost m) m m t =
        argminOn G Set.univ := by
    rw [criticalLevels]
    congr 1
    funext z
    simp only [InventoryModel.optCost_last, integral_zero, mul_zero, add_zero, holdingModel,
      holdingPenaltyCost, coinDemand_integral, coinCost, le_refl, ↓reduceIte, one_mul, hG]
  have hGt : G t = t + t / 2 := by
    simp only [hG, sub_self, sup_idem, sub_zero, sup_eq_left.2 ht,
      sup_eq_right.2 (show 0 - t ≤ 0 by linarith)]
    ring
  have hlt : ∀ z, z ≠ t → G t < G z := by
    intro z hz
    rw [hGt]
    simp only [hG]
    rcases le_total z 0 with h1 | h1
    · rw [sup_eq_left.2 (show 0 ≤ 0 - z by linarith), sup_eq_left.2 (show 0 ≤ t - z by linarith),
        sup_eq_right.2 (show z - 0 ≤ 0 by linarith), sup_eq_right.2 (show z - t ≤ 0 by linarith)]
      have h2 := mul_nonneg ht (neg_nonneg.2 h1)
      rcases h1.eq_or_lt with rfl | h3
      · have h4 : 0 < t := lt_of_le_of_ne ht hz
        nlinarith [mul_pos h4 h4]
      · nlinarith [mul_nonneg ht ht]
    · rcases le_total z t with h2 | h2
      · have h3 : z < t := lt_of_le_of_ne h2 hz
        rw [sup_eq_right.2 (show 0 - z ≤ 0 by linarith),
          sup_eq_left.2 (show 0 ≤ t - z by linarith), sup_eq_left.2 (show 0 ≤ z - 0 by linarith),
          sup_eq_right.2 (show z - t ≤ 0 by linarith)]
        nlinarith [mul_nonneg ht (sub_nonneg.2 h2)]
      · have h3 : t < z := lt_of_le_of_ne h2 (Ne.symm hz)
        rw [sup_eq_right.2 (show 0 - z ≤ 0 by linarith),
          sup_eq_right.2 (show t - z ≤ 0 by linarith), sup_eq_left.2 (show 0 ≤ z - 0 by linarith),
          sup_eq_left.2 (show 0 ≤ z - t by linarith)]
        linarith
  rw [he]
  ext z
  constructor
  · intro hz
    by_contra hne
    exact absurd (hz.2 t trivial) (not_le.2 (hlt z hne))
  · rintro rfl
    refine ⟨trivial, fun y _ => ?_⟩
    rcases eq_or_ne y z with rfl | h
    · exact le_rfl
    · exact (hlt y h).le

/-! ### Two products -/

/-- The possible orders for the two products are `1` and `2`. -/
def twoOrders : Fin 2 → ℝ := ![1, 2]

/-- Two products with unit production costs one. The holding and penalty costs are the expected
costs of the two products, with the penalty cost `5 + t` and the holding cost `1`, plus the
difference `|z₁ - z₂|` of the two levels. Demand is the vector `0` or `(1, 2)`. -/
noncomputable def twoProductModel (m : ℕ) : InventoryModel (Fin 2 → ℝ) ℝ where
  cost := fun i y t => ∑ j, coinCost m i t * y j
  hold := fun _ z t => ∑ j, ((5 + t) * ∫ w, (w j - z j) ⊔ 0 ∂coinDemand twoOrders +
    1 * ∫ w, (z j - w j) ⊔ 0 ∂coinDemand twoOrders) + |z 0 - z 1|
  demand := fun _ _ => coinDemand twoOrders
  γ := 1 / 2

/-- The holding and penalty costs of the two products in terms of `holdingPenaltyCost`. -/
theorem twoProductModel_hold (m i : ℕ) (z : Fin 2 → ℝ) (t : ℝ) : (twoProductModel m).hold i z t =
    ∑ j, holdingPenaltyCost (5 + t) 1 (coinDemand (twoOrders j)) (z j) + |z 0 - z 1| := by
  simp only [twoProductModel, holdingPenaltyCost, coinDemand_integral, Pi.zero_apply]

/-- The holding and penalty costs of the two products are submodular in the levels and the
parameter. -/
theorem twoProductModel_submodular (m i : ℕ) : SubmodularOn
    (fun p : (Fin 2 → ℝ) × ℝ => (twoProductModel m).hold i p.1 p.2) (Set.univ ×ˢ Set.Ici 0) := by
  simp only [twoProductModel_hold]
  refine lemma_2_6_1_b_submodular (submodularOn_sum _ fun j _ => ?_) ?_
  · have h := (lemma_3_10_1 (T := Set.Ici (0 : ℝ)) (p := fun t => 5 + t) (h := fun _ => 1)
      (μ := fun _ => coinDemand (twoOrders j)) (fun _ _ => coinDemand_probability _)
      (fun _ _ => coinDemand_integrable _ _) (fun t ht => add_nonneg (by norm_num) ht)
      (fun s _ t _ hst => add_le_add le_rfl hst) (fun _ _ => zero_le_one)
      (fun _ _ _ _ _ => le_rfl) fun _ _ _ _ _ _ _ _ => le_rfl).2
    rintro ⟨a, s⟩ ⟨-, hs⟩ ⟨b, t⟩ ⟨-, ht⟩
    exact h (x := (a j, s)) ⟨trivial, hs⟩ (y := (b j, t)) ⟨trivial, ht⟩
  · have h := inventory_cost_submodular (Y := Set.univ) (c := fun y : ℝ => |y|) coin_abs_convex
    rintro ⟨a, s⟩ - ⟨b, t⟩ -
    exact h (x := (a 0, a 1)) trivial (y := (b 0, b 1)) trivial

/-- The growth conditions for the two products. -/
theorem twoProductModel_growth (m : ℕ) {Y : ℕ → Set (Fin 2 → ℝ)}
    (h0 : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → 0 ∈ Y i) (hY : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → Convex ℝ (Y i)) :
    GrowthConditions (twoProductModel m) Y (Set.Ici 0) m
        (fun i t => LinearMap.toContinuousLinearMap (unitCosts fun _ => coinCost m i t)) ∧
      ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ Set.Ici (0 : ℝ), ∃ ε K, 0 < ε ∧ ∀ z : Fin 2 → ℝ, ε * ‖z‖ - K ≤
        LinearMap.toContinuousLinearMap (unitCosts fun _ => coinCost m i t) z -
          (twoProductModel m).γ *
            LinearMap.toContinuousLinearMap (unitCosts fun _ => coinCost m (i + 1) t) z +
          (twoProductModel m).hold i z t := by
  have hn : ∀ z : Fin 2 → ℝ, ‖z‖ ≤ |z 0| + |z 1| := by
    intro z
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    rw [Real.norm_eq_abs]
    fin_cases j
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  have hn' : ∀ (z : Fin 2 → ℝ) j, |z j| ≤ ‖z‖ := fun z j => by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm z j
  have hp : ∀ v : ℝ, IsProbabilityMeasure (coinDemand v) := coinDemand_probability
  have hco : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ Set.Ici (0 : ℝ), ∃ ε K, 0 < ε ∧
      ∀ z : Fin 2 → ℝ, ε * ‖z‖ - K ≤
        LinearMap.toContinuousLinearMap (unitCosts fun _ => coinCost m i t) z -
          (twoProductModel m).γ *
            LinearMap.toContinuousLinearMap (unitCosts fun _ => coinCost m (i + 1) t) z +
          (twoProductModel m).hold i z t := by
    intro i _ h2 t ht
    have ht' : (0 : ℝ) ≤ t := ht
    obtain ⟨b1, b2⟩ := coinCost_bounds h2 t
    have hK := fun j => holding_coercive (p := 5 + t) (h := 1) (ε := 1)
      (k := coinCost m i t - 1 / 2 * coinCost m (i + 1) t) (by linarith) zero_le_one
      (by linarith) (by linarith) (coinDemand_integrable (twoOrders j) fun w => w)
    choose K hK using hK
    refine ⟨1, K 0 + K 1, one_pos, fun z => ?_⟩
    have e0 := hK 0 (z 0)
    have e1 := hK 1 (z 1)
    have e2 := hn z
    have e3 := abs_nonneg (z 0 - z 1)
    rw [twoProductModel_hold]
    simp only [LinearMap.coe_toContinuousLinearMap', unitCosts_apply, Fin.sum_univ_two,
      twoProductModel]
    linarith
  refine ⟨⟨by norm_num [twoProductModel], fun _ _ _ _ _ => coinDemand_probability _, ?_, h0, ?_, ?_,
    ?_, ?_, ?_, ?_⟩, hco⟩
  · intro i _ _ t _
    exact coinDemand_integrable _ _
  · intro i h1 h2 t _
    refine ((unitCosts fun _ => coinCost m i t).convexOn (hY h1 h2)).congr fun y _ => ?_
    rw [unitCosts_apply]
    rfl
  · intro i _ _ t ht
    have hj : ∀ j : Fin 2, ConvexOn ℝ Set.univ fun z : Fin 2 → ℝ =>
        holdingPenaltyCost (5 + t) 1 (coinDemand (twoOrders j)) (z j) := fun j =>
      (lemma_3_10_1_convex (add_nonneg (by norm_num) ht) zero_le_one
        (coinDemand_integrable (twoOrders j) fun w => w)).comp_linearMap
          (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j)
    have ha : ConvexOn ℝ Set.univ fun z : Fin 2 → ℝ => |z 0 - z 1| :=
      coin_abs_convex.comp_linearMap (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 -
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)
    refine (((hj 0).add (hj 1)).add ha).congr fun z _ => ?_
    rw [twoProductModel_hold, Fin.sum_univ_two]
    rfl
  · intro t _
    ext z
    simp [coinCost]
  · intro i _ _ t _
    refine ⟨0, fun y _ => ?_⟩
    simp [twoProductModel]
  · intro i h1 h2 t ht
    obtain ⟨ε, K, hε, hK⟩ := hco h1 h2 t ht
    refine ⟨K, fun z => ?_⟩
    have h4 : 0 ≤ ε * ‖z‖ := by positivity
    have h5 : -K ≤ ε * ‖z‖ - K := by linarith
    exact h5.trans (hK z)
  · intro i _ _ t ht
    have hK := fun j => holding_upper (p := 5 + t) (h := 1) (add_nonneg (by norm_num) ht)
      zero_le_one (coinDemand_integrable (twoOrders j) fun w => w)
    choose K hK0 hK using hK
    refine ⟨K 0 + K 1 + 2, fun z => ?_⟩
    have e0 := (hK 0 (z 0)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hn' z 0)) (hK0 0))
    have e1 := (hK 1 (z 1)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hn' z 1)) (hK0 1))
    have e2 := abs_sub (z 0) (z 1)
    have e3 := hn' z 0
    have e4 := hn' z 1
    rw [twoProductModel_hold, Fin.sum_univ_two]
    linarith

/-- **An instance of Theorem 3.10.4** (Topkis, p. 174) with two products and `m` periods. -/
theorem theorem_3_10_4_instance (m : ℕ) {Y : ℕ → Set (Fin 2 → ℝ)}
    (h0 : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → 0 ∈ Y i) (hY : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → Convex ℝ (Y i))
    (hY' : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → IsClosed (Y i)) :
    WellPosed (twoProductModel m) Y (Set.Ici 0) m ∧
    MinimaAttained (twoProductModel m) Y (Set.Ici 0) m ∧
    SeveralProductsConditions (twoProductModel m) Y (Set.Ici 0) m
      (fun i t _ => coinCost m i t) := by
  obtain ⟨hG, hco⟩ := twoProductModel_growth m h0 hY
  refine ⟨growth_wellPosed hG, growth_minimaAttained hG hY' (fun i _ _ t _ => ?_) hco, ?_⟩
  · refine Continuous.continuousOn ?_
    simp only [twoProductModel]
    fun_prop
  · exact ⟨fun i h1 h2 => ⟨0, h0 h1 h2⟩, fun _ _ _ _ _ _ _ => rfl,
      fun t _ => funext fun j => by simp [coinCost], fun _ _ _ _ _ _ _ _ => le_rfl,
      fun _ _ _ _ _ j => coinDemand_integrable _ _, fun i _ _ => twoProductModel_submodular m i,
      fun _ _ _ _ _ _ _ => rfl⟩

/-- The book's sets of production levels satisfy the hypotheses of the three instances. -/
theorem freeProduction_admissible (ι : Type*) :
    (0 ∈ Set.Ici (0 : ι → ℝ) ∧ Convex ℝ (Set.Ici (0 : ι → ℝ)) ∧ IsClosed (Set.Ici (0 : ι → ℝ))) ∧
      0 ∈ Set.Ici (0 : ℝ) ∧ Convex ℝ (Set.Ici (0 : ℝ)) ∧ IsClosed (Set.Ici (0 : ℝ)) :=
  ⟨⟨Set.mem_Ici.2 le_rfl, convex_Ici 0, isClosed_Ici⟩, Set.mem_Ici.2 le_rfl, convex_Ici 0,
    isClosed_Ici⟩

/-- **The conclusions for a concrete problem** (Topkis, pp. 172-173): for the data of
`theorem_3_10_3_instance` with free production and any number of periods, there are critical levels
that increase in the parameter, and the plan that uses them has the least expected cost. -/
theorem claim_3_10_instance_conclusion (m : ℕ) :
    let M := holdingModel (fun i y t => coinCost m i t * y) (fun _ t => 5 + t) (fun _ _ => 1)
      (fun _ t => coinDemand t) (1 / 2)
    ∃ x' : ℕ → ℝ → ℝ, (∀ i, 1 ≤ i → i ≤ m → MonotoneOn (x' i) (Set.Ici 0)) ∧
      ∀ t, 0 ≤ t → IsPlan M freeProduction m t (fun i _ x => x ⊔ x' i t) ∧
        ∀ δ, IsPlan M freeProduction m t δ → ∀ i, 1 ≤ i → i ≤ m + 1 → ∀ h x,
          M.planCost (fun i _ x => x ⊔ x' i t) m i h x t ≤ M.planCost δ m i h x t := by
  intro M
  obtain ⟨hW, -, hC, hne⟩ := theorem_3_10_3_instance m (Y := freeProduction)
    (fun _ _ _ => Set.mem_Ici.2 le_rfl) (fun _ _ _ => convex_Ici 0) fun _ _ _ => isClosed_Ici
  obtain ⟨x', hx'⟩ := claim_3_10_critical_levels_increasing hW hC hne
  refine ⟨x', fun i h1 h2 => (hx' i h1 h2).1, fun t ht => ?_⟩
  obtain ⟨hp, ho⟩ := claim_3_10_order_up_to_optimal hW hC ht (x' := fun i => x' i t)
    fun i h1 h2 => (hx' i h1 h2).2 t ht
  exact ⟨hp, fun δ hδ i h1 h2 h x => (ho i h1 h2 h x).2 δ hδ⟩

end Topkis.DynamicStochastic

set_option linter.style.longLine false
#print axioms Topkis.DynamicStochastic.StochIncreasingOn
#print axioms Topkis.DynamicStochastic.StochDecreasingOn
#print axioms Topkis.DynamicStochastic.StochLE
#print axioms Topkis.DynamicStochastic.StochSupermodularOn
#print axioms Topkis.DynamicStochastic.StochSubmodularOn
#print axioms Topkis.DynamicStochastic.StochConvexOn
#print axioms Topkis.DynamicStochastic.StochConcaveOn
#print axioms Topkis.DynamicStochastic.stochIncreasingOn_iff
#print axioms Topkis.DynamicStochastic.stochDecreasingOn_iff
#print axioms Topkis.DynamicStochastic.claim_3_9_stochastically_larger
#print axioms Topkis.DynamicStochastic.stochStep
#print axioms Topkis.DynamicStochastic.stochStep_eq
#print axioms Topkis.DynamicStochastic.stochStep_nonneg
#print axioms Topkis.DynamicStochastic.stochStep_le
#print axioms Topkis.DynamicStochastic.stochStep_tendsto
#print axioms Topkis.DynamicStochastic.stochStep_integral
#print axioms Topkis.DynamicStochastic.theorem_3_9_1_nonneg
#print axioms Topkis.DynamicStochastic.theorem_3_9_1
#print axioms Topkis.DynamicStochastic.theorem_3_9_1_exact
#print axioms Topkis.DynamicStochastic.theorem_3_9_1_bounded
#print axioms Topkis.DynamicStochastic.stochNonnegCone
#print axioms Topkis.DynamicStochastic.stochNonnegCone_isClosed
#print axioms Topkis.DynamicStochastic.theorem_3_9_1_printed_false
#print axioms Topkis.DynamicStochastic.stoch_linear_iff
#print axioms Topkis.DynamicStochastic.stochDiff
#print axioms Topkis.DynamicStochastic.stochDiff_apply
#print axioms Topkis.DynamicStochastic.stochSquare
#print axioms Topkis.DynamicStochastic.stochSquare_apply
#print axioms Topkis.DynamicStochastic.stochChord
#print axioms Topkis.DynamicStochastic.stochChord_apply
#print axioms Topkis.DynamicStochastic.stoch_monotoneOn_iff
#print axioms Topkis.DynamicStochastic.stoch_antitoneOn_iff
#print axioms Topkis.DynamicStochastic.stoch_supermodularOn_iff
#print axioms Topkis.DynamicStochastic.stoch_submodularOn_iff
#print axioms Topkis.DynamicStochastic.stoch_convexOn_iff
#print axioms Topkis.DynamicStochastic.stoch_concaveOn_iff
#print axioms Topkis.DynamicStochastic.corollary_3_9_1_a
#print axioms Topkis.DynamicStochastic.corollary_3_9_1_a_decreasing
#print axioms Topkis.DynamicStochastic.corollary_3_9_1_b
#print axioms Topkis.DynamicStochastic.corollary_3_9_1_b_submodular
#print axioms Topkis.DynamicStochastic.corollary_3_9_1_c
#print axioms Topkis.DynamicStochastic.corollary_3_9_1_c_concave
#print axioms Topkis.DynamicStochastic.stochLE_iff_integral
#print axioms Topkis.DynamicStochastic.stoch_separation_step
#print axioms Topkis.DynamicStochastic.exists_measurable_upperSet_extension
#print axioms Topkis.DynamicStochastic.stoch_integral_comap
#print axioms Topkis.DynamicStochastic.stoch_comap_probability
#print axioms Topkis.DynamicStochastic.stoch_linear_support
#print axioms Topkis.DynamicStochastic.corollary_3_9_1_a_support
#print axioms Topkis.DynamicStochastic.corollary_3_9_1_a_decreasing_support
#print axioms Topkis.DynamicStochastic.corollary_3_9_1_b_support
#print axioms Topkis.DynamicStochastic.corollary_3_9_1_b_submodular_support
#print axioms Topkis.DynamicStochastic.StochIncreasingOn.map
#print axioms Topkis.DynamicStochastic.StochDecreasingOn.map
#print axioms Topkis.DynamicStochastic.StochSupermodularOn.map
#print axioms Topkis.DynamicStochastic.StochConvexOn.map
#print axioms Topkis.DynamicStochastic.stoch_prod_real
#print axioms Topkis.DynamicStochastic.claim_3_9_product_increasing
#print axioms Topkis.DynamicStochastic.stoch_comp_convex_antitone
#print axioms Topkis.DynamicStochastic.lemma_3_9_2
#print axioms Topkis.DynamicStochastic.lemma_3_9_3_sublattice
#print axioms Topkis.DynamicStochastic.lemma_3_9_3
#print axioms Topkis.DynamicStochastic.stoch_upperSet_real_cases
#print axioms Topkis.DynamicStochastic.stoch_upperSet_real_measurable
#print axioms Topkis.DynamicStochastic.stoch_survival_eq
#print axioms Topkis.DynamicStochastic.lemma_3_9_1_a
#print axioms Topkis.DynamicStochastic.stoch_linear_cdf_iff
#print axioms Topkis.DynamicStochastic.lemma_3_9_1_b
#print axioms Topkis.DynamicStochastic.lemma_3_9_1_b_decreasing
#print axioms Topkis.DynamicStochastic.lemma_3_9_1_c
#print axioms Topkis.DynamicStochastic.lemma_3_9_1_c_submodular
#print axioms Topkis.DynamicStochastic.lemma_3_9_1_d
#print axioms Topkis.DynamicStochastic.lemma_3_9_1_d_concave
#print axioms Topkis.DynamicStochastic.stoch_exists_law
#print axioms Topkis.DynamicStochastic.weibullDistribution
#print axioms Topkis.DynamicStochastic.uniformDistribution
#print axioms Topkis.DynamicStochastic.bernoulliDistribution
#print axioms Topkis.DynamicStochastic.stoch_convexOn_exp_mul
#print axioms Topkis.DynamicStochastic.example_3_9_1_a
#print axioms Topkis.DynamicStochastic.weibull_exists
#print axioms Topkis.DynamicStochastic.example_3_9_1_a_exponential
#print axioms Topkis.DynamicStochastic.example_3_9_1_b
#print axioms Topkis.DynamicStochastic.uniform_exists
#print axioms Topkis.DynamicStochastic.bernoulliLaw
#print axioms Topkis.DynamicStochastic.bernoulliLaw_isProbabilityMeasure
#print axioms Topkis.DynamicStochastic.bernoulliLaw_integral
#print axioms Topkis.DynamicStochastic.bernoulliLaw_real
#print axioms Topkis.DynamicStochastic.bernoulliLaw_cdf
#print axioms Topkis.DynamicStochastic.example_3_9_1_c
#print axioms Topkis.DynamicStochastic.example_3_9_1_c_unique
#print axioms Topkis.DynamicStochastic.bernoulliSumLaw
#print axioms Topkis.DynamicStochastic.example_3_9_2_cdf
#print axioms Topkis.DynamicStochastic.example_3_9_2
#print axioms Topkis.DynamicStochastic.example_3_9_2_vector
#print axioms Topkis.DynamicStochastic.families_instance
#print axioms Topkis.DynamicStochastic.DecisionModel
#print axioms Topkis.DynamicStochastic.DecisionModel.mk
#print axioms Topkis.DynamicStochastic.DecisionModel.states
#print axioms Topkis.DynamicStochastic.DecisionModel.decisions
#print axioms Topkis.DynamicStochastic.DecisionModel.ret
#print axioms Topkis.DynamicStochastic.DecisionModel.trans
#print axioms Topkis.DynamicStochastic.DecisionModel.γ
#print axioms Topkis.DynamicStochastic.DecisionModel.graph
#print axioms Topkis.DynamicStochastic.DecisionModel.statesAt
#print axioms Topkis.DynamicStochastic.DecisionModel.value
#print axioms Topkis.DynamicStochastic.DecisionModel.postValue
#print axioms Topkis.DynamicStochastic.DecisionModel.f
#print axioms Topkis.DynamicStochastic.DecisionModel.g
#print axioms Topkis.DynamicStochastic.DecisionModel.value_eq
#print axioms Topkis.DynamicStochastic.IsRegular
#print axioms Topkis.DynamicStochastic.IsRegular.mk
#print axioms Topkis.DynamicStochastic.IsRegular.γ_nonneg
#print axioms Topkis.DynamicStochastic.IsRegular.measurable_states
#print axioms Topkis.DynamicStochastic.IsRegular.finite
#print axioms Topkis.DynamicStochastic.IsRegular.nonempty
#print axioms Topkis.DynamicStochastic.IsRegular.bounded
#print axioms Topkis.DynamicStochastic.IsRegular.probability
#print axioms Topkis.DynamicStochastic.IsRegular.support
#print axioms Topkis.DynamicStochastic.MeasurableValues
#print axioms Topkis.DynamicStochastic.measurableValues_iff
#print axioms Topkis.DynamicStochastic.process_integrable
#print axioms Topkis.DynamicStochastic.process_abs_integral_le
#print axioms Topkis.DynamicStochastic.process_integral_congr
#print axioms Topkis.DynamicStochastic.process_integral_mono
#print axioms Topkis.DynamicStochastic.process_integral_sub_le
#print axioms Topkis.DynamicStochastic.value_isGreatest
#print axioms Topkis.DynamicStochastic.equation_3_9_1
#print axioms Topkis.DynamicStochastic.equation_3_9_2
#print axioms Topkis.DynamicStochastic.optimalDecisions
#print axioms Topkis.DynamicStochastic.claim_3_9_optimal_nonempty
#print axioms Topkis.DynamicStochastic.mem_optimalDecisions_iff
#print axioms Topkis.DynamicStochastic.value_bounded
#print axioms Topkis.DynamicStochastic.claim_3_9_bounded
#print axioms Topkis.DynamicStochastic.value_integrable
#print axioms Topkis.DynamicStochastic.DecisionModel.policyValue
#print axioms Topkis.DynamicStochastic.IsAdmissible
#print axioms Topkis.DynamicStochastic.IsAdmissible.mk
#print axioms Topkis.DynamicStochastic.IsAdmissible.feasible
#print axioms Topkis.DynamicStochastic.IsAdmissible.measurable
#print axioms Topkis.DynamicStochastic.policyValue_bounded
#print axioms Topkis.DynamicStochastic.policyValue_integrable
#print axioms Topkis.DynamicStochastic.policyValue_le_value
#print axioms Topkis.DynamicStochastic.policyValue_eq_value
#print axioms Topkis.DynamicStochastic.exists_optimal_rules
#print axioms Topkis.DynamicStochastic.claim_3_9_value_is_maximum
#print axioms Topkis.DynamicStochastic.claim_3_9_post_value_is_maximum
#print axioms Topkis.DynamicStochastic.MeasurableData
#print axioms Topkis.DynamicStochastic.MeasurableData.mk
#print axioms Topkis.DynamicStochastic.MeasurableData.statesAt
#print axioms Topkis.DynamicStochastic.MeasurableData.ret
#print axioms Topkis.DynamicStochastic.MeasurableData.trans
#print axioms Topkis.DynamicStochastic.process_measurable_integral
#print axioms Topkis.DynamicStochastic.claim_3_9_measurable_values
#print axioms Topkis.DynamicStochastic.isAdmissible_of_measurable
#print axioms Topkis.DynamicStochastic.IncreasingModel
#print axioms Topkis.DynamicStochastic.IncreasingModel.mk
#print axioms Topkis.DynamicStochastic.IncreasingModel.decisions_subset
#print axioms Topkis.DynamicStochastic.IncreasingModel.ret_monotone
#print axioms Topkis.DynamicStochastic.IncreasingModel.trans_increasing
#print axioms Topkis.DynamicStochastic.SupermodularModel
#print axioms Topkis.DynamicStochastic.SupermodularModel.mk
#print axioms Topkis.DynamicStochastic.SupermodularModel.increasing
#print axioms Topkis.DynamicStochastic.SupermodularModel.sublattice
#print axioms Topkis.DynamicStochastic.SupermodularModel.ret_supermodular
#print axioms Topkis.DynamicStochastic.SupermodularModel.trans_supermodular
#print axioms Topkis.DynamicStochastic.process_monotone_step
#print axioms Topkis.DynamicStochastic.process_max_monotone
#print axioms Topkis.DynamicStochastic.value_monotone
#print axioms Topkis.DynamicStochastic.lemma_3_9_4
#print axioms Topkis.DynamicStochastic.lemma_3_9_4_post
#print axioms Topkis.DynamicStochastic.sectionAt_graph
#print axioms Topkis.DynamicStochastic.image_snd_graph
#print axioms Topkis.DynamicStochastic.process_supermodular_step
#print axioms Topkis.DynamicStochastic.process_optimal_increasing
#print axioms Topkis.DynamicStochastic.theorem_3_9_2_a
#print axioms Topkis.DynamicStochastic.theorem_3_9_2_b
#print axioms Topkis.DynamicStochastic.theorem_3_9_2_c
#print axioms Topkis.DynamicStochastic.theorem_3_9_2_d
#print axioms Topkis.DynamicStochastic.claim_3_9_states_complementary
#print axioms Topkis.DynamicStochastic.stationaryModel
#print axioms Topkis.DynamicStochastic.stationary_value_eq
#print axioms Topkis.DynamicStochastic.claim_3_9_horizon_shift
#print axioms Topkis.DynamicStochastic.equation_3_9_3
#print axioms Topkis.DynamicStochastic.process_sub_form
#print axioms Topkis.DynamicStochastic.process_max_sub_le
#print axioms Topkis.DynamicStochastic.stationary_value_sub_le
#print axioms Topkis.DynamicStochastic.stationaryLimit
#print axioms Topkis.DynamicStochastic.stationary_rate
#print axioms Topkis.DynamicStochastic.stationary_tendsto
#print axioms Topkis.DynamicStochastic.claim_3_9_uniform_convergence
#print axioms Topkis.DynamicStochastic.stationaryLimit_measurable
#print axioms Topkis.DynamicStochastic.stationaryLimit_bounded
#print axioms Topkis.DynamicStochastic.stationaryLimit_integrable
#print axioms Topkis.DynamicStochastic.stationaryPost
#print axioms Topkis.DynamicStochastic.equation_3_9_4
#print axioms Topkis.DynamicStochastic.IsAdmissibleForever
#print axioms Topkis.DynamicStochastic.HasInfiniteValue
#print axioms Topkis.DynamicStochastic.claim_3_9_infinite_value_exists
#print axioms Topkis.DynamicStochastic.infinite_value_le
#print axioms Topkis.DynamicStochastic.stationary_rule_value
#print axioms Topkis.DynamicStochastic.claim_3_9_stationary_optimal
#print axioms Topkis.DynamicStochastic.stationary_optimal_measurable
#print axioms Topkis.DynamicStochastic.exists_stationary_rule
#print axioms Topkis.DynamicStochastic.claim_3_9_blackwell
#print axioms Topkis.DynamicStochastic.claim_3_9_limit_increasing
#print axioms Topkis.DynamicStochastic.claim_3_9_limit_supermodular
#print axioms Topkis.DynamicStochastic.claim_3_9_infinite_decisions
#print axioms Topkis.DynamicStochastic.IsSalesFamily
#print axioms Topkis.DynamicStochastic.IsSalesFamily.mk
#print axioms Topkis.DynamicStochastic.IsSalesFamily.states_measurable
#print axioms Topkis.DynamicStochastic.IsSalesFamily.finite
#print axioms Topkis.DynamicStochastic.IsSalesFamily.nonempty
#print axioms Topkis.DynamicStochastic.IsSalesFamily.probability
#print axioms Topkis.DynamicStochastic.IsSalesFamily.support
#print axioms Topkis.DynamicStochastic.IsSalesFamily.measurable
#print axioms Topkis.DynamicStochastic.IsSalesFamily.increasing
#print axioms Topkis.DynamicStochastic.IsSalesFamily.supermodular
#print axioms Topkis.DynamicStochastic.IsReturnFunction
#print axioms Topkis.DynamicStochastic.IsReturnFunction.mk
#print axioms Topkis.DynamicStochastic.IsReturnFunction.bounded
#print axioms Topkis.DynamicStochastic.IsReturnFunction.measurable
#print axioms Topkis.DynamicStochastic.IsReturnFunction.monotone
#print axioms Topkis.DynamicStochastic.IsReturnFunction.supermodular
#print axioms Topkis.DynamicStochastic.sales_isSublattice
#print axioms Topkis.DynamicStochastic.sales_graph
#print axioms Topkis.DynamicStochastic.sales_model
#print axioms Topkis.DynamicStochastic.sales_measurable_integral
#print axioms Topkis.DynamicStochastic.advertisingReturn
#print axioms Topkis.DynamicStochastic.example_3_9_3_return
#print axioms Topkis.DynamicStochastic.example_3_9_3
#print axioms Topkis.DynamicStochastic.pricingReturn
#print axioms Topkis.DynamicStochastic.salesLaw
#print axioms Topkis.DynamicStochastic.salesLaw_family
#print axioms Topkis.DynamicStochastic.example_3_9_4_return
#print axioms Topkis.DynamicStochastic.example_3_9_4
#print axioms Topkis.DynamicStochastic.twoPoint_family
#print axioms Topkis.DynamicStochastic.sales_bilinear_supermodular
#print axioms Topkis.DynamicStochastic.advertisingProb
#print axioms Topkis.DynamicStochastic.example_3_9_3_instance
#print axioms Topkis.DynamicStochastic.theorem_3_9_2_instance
#print axioms Topkis.DynamicStochastic.pricingProb
#print axioms Topkis.DynamicStochastic.example_3_9_4_instance
#print axioms Topkis.DynamicStochastic.environmentGraph
#print axioms Topkis.DynamicStochastic.EnvironmentModel
#print axioms Topkis.DynamicStochastic.EnvironmentModel.mk
#print axioms Topkis.DynamicStochastic.EnvironmentModel.environment_probability
#print axioms Topkis.DynamicStochastic.EnvironmentModel.conditional_markov
#print axioms Topkis.DynamicStochastic.EnvironmentModel.trans_eq
#print axioms Topkis.DynamicStochastic.EnvironmentIncreasing
#print axioms Topkis.DynamicStochastic.EnvironmentIncreasing.mk
#print axioms Topkis.DynamicStochastic.EnvironmentIncreasing.decisions_subset
#print axioms Topkis.DynamicStochastic.EnvironmentIncreasing.ret_monotone
#print axioms Topkis.DynamicStochastic.EnvironmentIncreasing.trans_increasing
#print axioms Topkis.DynamicStochastic.EnvironmentSupermodular
#print axioms Topkis.DynamicStochastic.EnvironmentSupermodular.mk
#print axioms Topkis.DynamicStochastic.EnvironmentSupermodular.increasing
#print axioms Topkis.DynamicStochastic.EnvironmentSupermodular.sublattice
#print axioms Topkis.DynamicStochastic.EnvironmentSupermodular.ret_supermodular
#print axioms Topkis.DynamicStochastic.EnvironmentSupermodular.trans_supermodular
#print axioms Topkis.DynamicStochastic.environment_integral_le
#print axioms Topkis.DynamicStochastic.environment_monotone_step
#print axioms Topkis.DynamicStochastic.environment_value_monotone
#print axioms Topkis.DynamicStochastic.claim_3_9_environment_value
#print axioms Topkis.DynamicStochastic.environment_supermodular_step
#print axioms Topkis.DynamicStochastic.claim_3_9_environment_a
#print axioms Topkis.DynamicStochastic.sectionAt_environmentGraph
#print axioms Topkis.DynamicStochastic.environment_maximum
#print axioms Topkis.DynamicStochastic.claim_3_9_environment_b
#print axioms Topkis.DynamicStochastic.claim_3_9_environment_c
#print axioms Topkis.DynamicStochastic.claim_3_9_environment_infinite
#print axioms Topkis.DynamicStochastic.exampleEnvironment
#print axioms Topkis.DynamicStochastic.environmentProb
#print axioms Topkis.DynamicStochastic.exampleConditional
#print axioms Topkis.DynamicStochastic.environmentExample
#print axioms Topkis.DynamicStochastic.environmentExample_stationary
#print axioms Topkis.DynamicStochastic.environmentExample_family
#print axioms Topkis.DynamicStochastic.environmentExample_graph
#print axioms Topkis.DynamicStochastic.claim_3_9_environment_instance
#print axioms Topkis.DynamicStochastic.MaintenanceModel
#print axioms Topkis.DynamicStochastic.MaintenanceModel.mk
#print axioms Topkis.DynamicStochastic.MaintenanceModel.two_le
#print axioms Topkis.DynamicStochastic.MaintenanceModel.decisions_range
#print axioms Topkis.DynamicStochastic.MaintenanceModel.decisions_increasing
#print axioms Topkis.DynamicStochastic.MaintenanceModel.decisions_subset
#print axioms Topkis.DynamicStochastic.MaintenanceModel.trans_overhaul
#print axioms Topkis.DynamicStochastic.MaintenanceModel.trans_nothing
#print axioms Topkis.DynamicStochastic.MaintenanceModel.ret_monotone
#print axioms Topkis.DynamicStochastic.MaintenanceModel.ret_difference
#print axioms Topkis.DynamicStochastic.MaintenanceModel.increasingModel
#print axioms Topkis.DynamicStochastic.maintenance_difference
#print axioms Topkis.DynamicStochastic.example_3_9_5
#print axioms Topkis.DynamicStochastic.example_3_9_5_supermodular
#print axioms Topkis.DynamicStochastic.maintenanceCounterexample
#print axioms Topkis.DynamicStochastic.maintenance_dirac_real
#print axioms Topkis.DynamicStochastic.maintenanceCounterexample_not_supermodular
#print axioms Topkis.DynamicStochastic.example_3_9_5_not_supermodular
#print axioms Topkis.DynamicStochastic.maintenanceExample
#print axioms Topkis.DynamicStochastic.example_3_9_5_instance
#print axioms Topkis.DynamicStochastic.MyopicModel
#print axioms Topkis.DynamicStochastic.MyopicModel.mk
#print axioms Topkis.DynamicStochastic.MyopicModel.X
#print axioms Topkis.DynamicStochastic.MyopicModel.f
#print axioms Topkis.DynamicStochastic.MyopicModel.disc
#print axioms Topkis.DynamicStochastic.MyopicModel.z₁
#print axioms Topkis.DynamicStochastic.MyopicModel.z
#print axioms Topkis.DynamicStochastic.MyopicModel.graph
#print axioms Topkis.DynamicStochastic.MyopicModel.myopic
#print axioms Topkis.DynamicStochastic.IsFeasiblePath
#print axioms Topkis.DynamicStochastic.IsFeasiblePath.mk
#print axioms Topkis.DynamicStochastic.IsFeasiblePath.mem
#print axioms Topkis.DynamicStochastic.IsFeasiblePath.initial
#print axioms Topkis.DynamicStochastic.IsFeasiblePath.lower
#print axioms Topkis.DynamicStochastic.MyopicModel.profit
#print axioms Topkis.DynamicStochastic.IsOptimalPath
#print axioms Topkis.DynamicStochastic.IsMyopicPath
#print axioms Topkis.DynamicStochastic.IsDynamicMyopicPath
#print axioms Topkis.DynamicStochastic.IsDynamicMyopicPath.mk
#print axioms Topkis.DynamicStochastic.IsDynamicMyopicPath.first
#print axioms Topkis.DynamicStochastic.IsDynamicMyopicPath.next
#print axioms Topkis.DynamicStochastic.myopic_profit_le
#print axioms Topkis.DynamicStochastic.claim_3_8_myopic_optimal_iff
#print axioms Topkis.DynamicStochastic.claim_3_8_sufficient
#print axioms Topkis.DynamicStochastic.claim_3_8_graph_sublattice
#print axioms Topkis.DynamicStochastic.MyopicConditions
#print axioms Topkis.DynamicStochastic.MyopicConditions.mk
#print axioms Topkis.DynamicStochastic.MyopicConditions.periods
#print axioms Topkis.DynamicStochastic.MyopicConditions.disc_nonneg
#print axioms Topkis.DynamicStochastic.MyopicConditions.initial
#print axioms Topkis.DynamicStochastic.MyopicConditions.lower
#print axioms Topkis.DynamicStochastic.MyopicConditions.nonempty
#print axioms Topkis.DynamicStochastic.MyopicConditions.increasing
#print axioms Topkis.DynamicStochastic.MyopicConditions.supermodular
#print axioms Topkis.DynamicStochastic.myopic_increasing_solvable
#print axioms Topkis.DynamicStochastic.myopic_extremes_finite
#print axioms Topkis.DynamicStochastic.myopic_extremes_compact
#print axioms Topkis.DynamicStochastic.myopic_increasing
#print axioms Topkis.DynamicStochastic.myopic_monotone_optimal
#print axioms Topkis.DynamicStochastic.myopic_greatest_optimal
#print axioms Topkis.DynamicStochastic.exists_greatest_path
#print axioms Topkis.DynamicStochastic.theorem_3_8_1_finite
#print axioms Topkis.DynamicStochastic.theorem_3_8_1_compact
#print axioms Topkis.DynamicStochastic.claim_3_8_least_optimal
#print axioms Topkis.DynamicStochastic.claim_3_8_dynamic_feasible
#print axioms Topkis.DynamicStochastic.myopic_argmax_of_inter
#print axioms Topkis.DynamicStochastic.claim_3_8_dynamic_optimal
#print axioms Topkis.DynamicStochastic.claim_3_8_dynamic_greatest
#print axioms Topkis.DynamicStochastic.claim_3_8_first_period
#print axioms Topkis.DynamicStochastic.claim_3_8_discount_not_supermodular
#print axioms Topkis.DynamicStochastic.idleModel
#print axioms Topkis.DynamicStochastic.idleModel_myopic
#print axioms Topkis.DynamicStochastic.idleModel_conditions
#print axioms Topkis.DynamicStochastic.claim_3_8_least_may_fail
#print axioms Topkis.DynamicStochastic.claim_3_8_myopic_may_be_infeasible
#print axioms Topkis.DynamicStochastic.tailProfit
#print axioms Topkis.DynamicStochastic.tailProfit_eq_sum
#print axioms Topkis.DynamicStochastic.profit_eq_tailProfit
#print axioms Topkis.DynamicStochastic.IsFeasibleTail
#print axioms Topkis.DynamicStochastic.IsFeasibleTail.mk
#print axioms Topkis.DynamicStochastic.IsFeasibleTail.mem
#print axioms Topkis.DynamicStochastic.IsFeasibleTail.initial
#print axioms Topkis.DynamicStochastic.IsFeasibleTail.lower
#print axioms Topkis.DynamicStochastic.boundValue
#print axioms Topkis.DynamicStochastic.decisionValue
#print axioms Topkis.DynamicStochastic.boundValue_eq
#print axioms Topkis.DynamicStochastic.boundValue_eq_of_argmax
#print axioms Topkis.DynamicStochastic.IntegrableBounds
#print axioms Topkis.DynamicStochastic.claim_3_8_deterministic
#print axioms Topkis.DynamicStochastic.decisionValue_le
#print axioms Topkis.DynamicStochastic.decisionValue_eq
#print axioms Topkis.DynamicStochastic.theorem_3_8_1_recursion
#print axioms Topkis.DynamicStochastic.greatest_path_feasible
#print axioms Topkis.DynamicStochastic.theorem_3_8_1_recursion_finite
#print axioms Topkis.DynamicStochastic.theorem_3_8_1_recursion_compact
#print axioms Topkis.DynamicStochastic.theorem_3_8_1_expected
#print axioms Topkis.DynamicStochastic.randomBoundModel
#print axioms Topkis.DynamicStochastic.randomBoundModel_myopic
#print axioms Topkis.DynamicStochastic.theorem_3_8_1_instance
#print axioms Topkis.DynamicStochastic.SelectionProblem
#print axioms Topkis.DynamicStochastic.SelectionProblem.mk
#print axioms Topkis.DynamicStochastic.SelectionProblem.N
#print axioms Topkis.DynamicStochastic.SelectionProblem.W
#print axioms Topkis.DynamicStochastic.SelectionProblem.r
#print axioms Topkis.DynamicStochastic.SelectionProblem.γ
#print axioms Topkis.DynamicStochastic.SelectionProblem.feasibleSets
#print axioms Topkis.DynamicStochastic.IsSelectionPlan
#print axioms Topkis.DynamicStochastic.IsSelectionPlan.mk
#print axioms Topkis.DynamicStochastic.IsSelectionPlan.mem
#print axioms Topkis.DynamicStochastic.IsSelectionPlan.start
#print axioms Topkis.DynamicStochastic.IsSelectionPlan.mono
#print axioms Topkis.DynamicStochastic.SelectionProblem.objective
#print axioms Topkis.DynamicStochastic.SelectionProblem.adjusted
#print axioms Topkis.DynamicStochastic.SelectionProblem.toMyopic
#print axioms Topkis.DynamicStochastic.claim_3_8_feasible_sets
#print axioms Topkis.DynamicStochastic.claim_3_8_requirements
#print axioms Topkis.DynamicStochastic.selection_sum_by_parts
#print axioms Topkis.DynamicStochastic.claim_3_8_transformation
#print axioms Topkis.DynamicStochastic.claim_3_8_same_constraints
#print axioms Topkis.DynamicStochastic.SelectionConditions
#print axioms Topkis.DynamicStochastic.SelectionConditions.mk
#print axioms Topkis.DynamicStochastic.SelectionConditions.periods
#print axioms Topkis.DynamicStochastic.SelectionConditions.discount
#print axioms Topkis.DynamicStochastic.SelectionConditions.available
#print axioms Topkis.DynamicStochastic.SelectionConditions.increasing
#print axioms Topkis.DynamicStochastic.SelectionConditions.concave
#print axioms Topkis.DynamicStochastic.SelectionConditions.discount_mem
#print axioms Topkis.DynamicStochastic.claim_3_8_adjusted_increasing
#print axioms Topkis.DynamicStochastic.claim_3_8_profit_supermodular
#print axioms Topkis.DynamicStochastic.selection_myopicConditions
#print axioms Topkis.DynamicStochastic.theorem_3_8_2
#print axioms Topkis.DynamicStochastic.claim_3_8_maximum_closure
#print axioms Topkis.DynamicStochastic.claim_3_8_minimum_cut
#print axioms Topkis.DynamicStochastic.selectionExample
#print axioms Topkis.DynamicStochastic.theorem_3_8_2_instance
#print axioms Topkis.DynamicStochastic.preserving_integrable_nonneg
#print axioms Topkis.DynamicStochastic.preserving_integrable
#print axioms Topkis.DynamicStochastic.theorem_3_10_1
#print axioms Topkis.DynamicStochastic.theorem_3_10_1_submodular
#print axioms Topkis.DynamicStochastic.preserving_concave_sub
#print axioms Topkis.DynamicStochastic.corollary_3_10_1
#print axioms Topkis.DynamicStochastic.corollary_3_10_1_submodular
#print axioms Topkis.DynamicStochastic.corollary_3_10_2
#print axioms Topkis.DynamicStochastic.InventoryModel
#print axioms Topkis.DynamicStochastic.InventoryModel.mk
#print axioms Topkis.DynamicStochastic.InventoryModel.cost
#print axioms Topkis.DynamicStochastic.InventoryModel.hold
#print axioms Topkis.DynamicStochastic.InventoryModel.demand
#print axioms Topkis.DynamicStochastic.InventoryModel.γ
#print axioms Topkis.DynamicStochastic.freeProduction
#print axioms Topkis.DynamicStochastic.InventoryModel.value
#print axioms Topkis.DynamicStochastic.InventoryModel.optCost
#print axioms Topkis.DynamicStochastic.InventoryModel.f
#print axioms Topkis.DynamicStochastic.InventoryModel.levelCost
#print axioms Topkis.DynamicStochastic.InventoryModel.optCost_last
#print axioms Topkis.DynamicStochastic.InventoryModel.optCost_eq
#print axioms Topkis.DynamicStochastic.WellPosed
#print axioms Topkis.DynamicStochastic.WellPosed.mk
#print axioms Topkis.DynamicStochastic.WellPosed.γ_nonneg
#print axioms Topkis.DynamicStochastic.WellPosed.probability
#print axioms Topkis.DynamicStochastic.WellPosed.integrable
#print axioms Topkis.DynamicStochastic.WellPosed.bddBelow
#print axioms Topkis.DynamicStochastic.MinimaAttained
#print axioms Topkis.DynamicStochastic.wellPosed_of_attained
#print axioms Topkis.DynamicStochastic.InventoryModel.optCost_eq_of_mem
#print axioms Topkis.DynamicStochastic.InventoryModel.optCost_isLeast
#print axioms Topkis.DynamicStochastic.freeProduction_levels
#print axioms Topkis.DynamicStochastic.equation_3_10_1
#print axioms Topkis.DynamicStochastic.claim_3_10_discount_factor
#print axioms Topkis.DynamicStochastic.inventory_backward
#print axioms Topkis.DynamicStochastic.InventoryModel.planValue
#print axioms Topkis.DynamicStochastic.InventoryModel.planCost
#print axioms Topkis.DynamicStochastic.InventoryModel.planCost_eq
#print axioms Topkis.DynamicStochastic.IsPlan
#print axioms Topkis.DynamicStochastic.IsPlan.mk
#print axioms Topkis.DynamicStochastic.IsPlan.feasible
#print axioms Topkis.DynamicStochastic.IsPlan.integrable
#print axioms Topkis.DynamicStochastic.InventoryModel.optCost_le_planCost
#print axioms Topkis.DynamicStochastic.InventoryModel.planCost_of_argmin
#print axioms Topkis.DynamicStochastic.claim_3_10_minimal_cost
#print axioms Topkis.DynamicStochastic.inventory_convex_sInf
#print axioms Topkis.DynamicStochastic.inventory_free_sublattice
#print axioms Topkis.DynamicStochastic.inventory_bounded_sublattice
#print axioms Topkis.DynamicStochastic.inventory_interval_sublattice
#print axioms Topkis.DynamicStochastic.inventory_step
#print axioms Topkis.DynamicStochastic.inventory_lift
#print axioms Topkis.DynamicStochastic.inventory_cost_submodular
#print axioms Topkis.DynamicStochastic.inventory_future_convex
#print axioms Topkis.DynamicStochastic.inventory_convex_one
#print axioms Topkis.DynamicStochastic.inventory_convex
#print axioms Topkis.DynamicStochastic.ConvexCostConditions
#print axioms Topkis.DynamicStochastic.ConvexCostConditions.mk
#print axioms Topkis.DynamicStochastic.ConvexCostConditions.nonempty
#print axioms Topkis.DynamicStochastic.ConvexCostConditions.cost_convex
#print axioms Topkis.DynamicStochastic.ConvexCostConditions.cost_indep
#print axioms Topkis.DynamicStochastic.ConvexCostConditions.hold_convex
#print axioms Topkis.DynamicStochastic.ConvexCostConditions.hold_submodular
#print axioms Topkis.DynamicStochastic.ConvexCostConditions.demand_increasing
#print axioms Topkis.DynamicStochastic.inventory_convex_step
#print axioms Topkis.DynamicStochastic.inventory_convex_cost
#print axioms Topkis.DynamicStochastic.theorem_3_10_2_a
#print axioms Topkis.DynamicStochastic.theorem_3_10_2_b
#print axioms Topkis.DynamicStochastic.theorem_3_10_2_c
#print axioms Topkis.DynamicStochastic.claim_3_10_upper_bound_convex
#print axioms Topkis.DynamicStochastic.InventoryModel.postCost
#print axioms Topkis.DynamicStochastic.inventory_sInf_add
#print axioms Topkis.DynamicStochastic.inventory_level_eq
#print axioms Topkis.DynamicStochastic.inventory_post_eq
#print axioms Topkis.DynamicStochastic.inventory_linear_submodular
#print axioms Topkis.DynamicStochastic.inventory_post_submodular
#print axioms Topkis.DynamicStochastic.inventory_linear_conclusion
#print axioms Topkis.DynamicStochastic.unitCost
#print axioms Topkis.DynamicStochastic.unitCost_apply
#print axioms Topkis.DynamicStochastic.SingleProductConditions
#print axioms Topkis.DynamicStochastic.SingleProductConditions.mk
#print axioms Topkis.DynamicStochastic.SingleProductConditions.convex_levels
#print axioms Topkis.DynamicStochastic.SingleProductConditions.nonempty
#print axioms Topkis.DynamicStochastic.SingleProductConditions.cost_eq
#print axioms Topkis.DynamicStochastic.SingleProductConditions.cost_last
#print axioms Topkis.DynamicStochastic.SingleProductConditions.cost_decreasing
#print axioms Topkis.DynamicStochastic.SingleProductConditions.mean
#print axioms Topkis.DynamicStochastic.SingleProductConditions.hold_convex
#print axioms Topkis.DynamicStochastic.SingleProductConditions.hold_submodular
#print axioms Topkis.DynamicStochastic.SingleProductConditions.demand_increasing
#print axioms Topkis.DynamicStochastic.SingleProductConditions.integrable_next
#print axioms Topkis.DynamicStochastic.SingleProductConditions.convex
#print axioms Topkis.DynamicStochastic.inventory_single_product
#print axioms Topkis.DynamicStochastic.theorem_3_10_3_a
#print axioms Topkis.DynamicStochastic.theorem_3_10_3_b
#print axioms Topkis.DynamicStochastic.theorem_3_10_3_c
#print axioms Topkis.DynamicStochastic.equation_3_10_2_single
#print axioms Topkis.DynamicStochastic.claim_3_10_upper_bound_single
#print axioms Topkis.DynamicStochastic.unitCosts
#print axioms Topkis.DynamicStochastic.unitCosts_apply
#print axioms Topkis.DynamicStochastic.SeveralProductsConditions
#print axioms Topkis.DynamicStochastic.SeveralProductsConditions.mk
#print axioms Topkis.DynamicStochastic.SeveralProductsConditions.nonempty
#print axioms Topkis.DynamicStochastic.SeveralProductsConditions.cost_eq
#print axioms Topkis.DynamicStochastic.SeveralProductsConditions.cost_last
#print axioms Topkis.DynamicStochastic.SeveralProductsConditions.cost_decreasing
#print axioms Topkis.DynamicStochastic.SeveralProductsConditions.mean
#print axioms Topkis.DynamicStochastic.SeveralProductsConditions.hold_submodular
#print axioms Topkis.DynamicStochastic.SeveralProductsConditions.demand_indep
#print axioms Topkis.DynamicStochastic.SeveralProductsConditions.integrable_next
#print axioms Topkis.DynamicStochastic.inventory_several_products
#print axioms Topkis.DynamicStochastic.theorem_3_10_4_a
#print axioms Topkis.DynamicStochastic.theorem_3_10_4_b
#print axioms Topkis.DynamicStochastic.equation_3_10_2
#print axioms Topkis.DynamicStochastic.claim_3_10_upper_bound_several
#print axioms Topkis.DynamicStochastic.claim_3_10_initial_inventory
#print axioms Topkis.DynamicStochastic.claim_3_10_initial_inventory_single
#print axioms Topkis.DynamicStochastic.claim_3_10_initial_inventory_several
#print axioms Topkis.DynamicStochastic.critical_mono_right
#print axioms Topkis.DynamicStochastic.critical_mono_left
#print axioms Topkis.DynamicStochastic.critical_argmin_Ici
#print axioms Topkis.DynamicStochastic.critical_argmin_Icc
#print axioms Topkis.DynamicStochastic.critical_postCost_convex
#print axioms Topkis.DynamicStochastic.criticalLevels
#print axioms Topkis.DynamicStochastic.claim_3_10_critical_level
#print axioms Topkis.DynamicStochastic.claim_3_10_critical_level_iff
#print axioms Topkis.DynamicStochastic.claim_3_10_order_up_to_optimal
#print axioms Topkis.DynamicStochastic.critical_selection
#print axioms Topkis.DynamicStochastic.critical_levels_corr
#print axioms Topkis.DynamicStochastic.claim_3_10_critical_levels_increasing
#print axioms Topkis.DynamicStochastic.claim_3_10_upper_bound_critical_level
#print axioms Topkis.DynamicStochastic.noCriticalModel
#print axioms Topkis.DynamicStochastic.claim_3_10_critical_level_may_not_exist
#print axioms Topkis.DynamicStochastic.GrowthConditions
#print axioms Topkis.DynamicStochastic.GrowthConditions.mk
#print axioms Topkis.DynamicStochastic.GrowthConditions.γ_nonneg
#print axioms Topkis.DynamicStochastic.GrowthConditions.probability
#print axioms Topkis.DynamicStochastic.GrowthConditions.mean
#print axioms Topkis.DynamicStochastic.GrowthConditions.zero_mem
#print axioms Topkis.DynamicStochastic.GrowthConditions.cost_convex
#print axioms Topkis.DynamicStochastic.GrowthConditions.hold_convex
#print axioms Topkis.DynamicStochastic.GrowthConditions.last
#print axioms Topkis.DynamicStochastic.GrowthConditions.cost_lower
#print axioms Topkis.DynamicStochastic.GrowthConditions.hold_lower
#print axioms Topkis.DynamicStochastic.GrowthConditions.hold_upper
#print axioms Topkis.DynamicStochastic.LinearGrowth
#print axioms Topkis.DynamicStochastic.LinearGrowth.abs_le
#print axioms Topkis.DynamicStochastic.LinearGrowth.integrable
#print axioms Topkis.DynamicStochastic.LinearGrowth.integral_lower
#print axioms Topkis.DynamicStochastic.LinearGrowth.integral_upper
#print axioms Topkis.DynamicStochastic.growth_level_lower
#print axioms Topkis.DynamicStochastic.growth_bddBelow
#print axioms Topkis.DynamicStochastic.growth_optCost
#print axioms Topkis.DynamicStochastic.growth_wellPosed
#print axioms Topkis.DynamicStochastic.growth_attained
#print axioms Topkis.DynamicStochastic.growth_continuous
#print axioms Topkis.DynamicStochastic.growth_minimaAttained
#print axioms Topkis.DynamicStochastic.growth_critical_attained
#print axioms Topkis.DynamicStochastic.holdingPenaltyCost
#print axioms Topkis.DynamicStochastic.holding_eq_integral
#print axioms Topkis.DynamicStochastic.holding_level_convex
#print axioms Topkis.DynamicStochastic.lemma_3_10_1_convex
#print axioms Topkis.DynamicStochastic.lemma_3_10_1
#print axioms Topkis.DynamicStochastic.holding_coercive
#print axioms Topkis.DynamicStochastic.holding_upper
#print axioms Topkis.DynamicStochastic.holdingModel
#print axioms Topkis.DynamicStochastic.HoldingConditions
#print axioms Topkis.DynamicStochastic.HoldingConditions.mk
#print axioms Topkis.DynamicStochastic.HoldingConditions.probability
#print axioms Topkis.DynamicStochastic.HoldingConditions.mean
#print axioms Topkis.DynamicStochastic.HoldingConditions.penalty_nonneg
#print axioms Topkis.DynamicStochastic.HoldingConditions.penalty_increasing
#print axioms Topkis.DynamicStochastic.HoldingConditions.holding_nonneg
#print axioms Topkis.DynamicStochastic.HoldingConditions.holding_decreasing
#print axioms Topkis.DynamicStochastic.HoldingConditions.demand_increasing
#print axioms Topkis.DynamicStochastic.holding_growth
#print axioms Topkis.DynamicStochastic.claim_3_10_conditions_single
#print axioms Topkis.DynamicStochastic.claim_3_10_conditions_convex
#print axioms Topkis.DynamicStochastic.coinDemand
#print axioms Topkis.DynamicStochastic.coinDemand_probability
#print axioms Topkis.DynamicStochastic.coinDemand_integrable
#print axioms Topkis.DynamicStochastic.coinDemand_integral
#print axioms Topkis.DynamicStochastic.coinDemand_increasing
#print axioms Topkis.DynamicStochastic.coin_abs_convex
#print axioms Topkis.DynamicStochastic.coin_holdingConditions
#print axioms Topkis.DynamicStochastic.theorem_3_10_2_instance
#print axioms Topkis.DynamicStochastic.coinCost
#print axioms Topkis.DynamicStochastic.coinCost_bounds
#print axioms Topkis.DynamicStochastic.theorem_3_10_3_instance
#print axioms Topkis.DynamicStochastic.theorem_3_10_3_instance_critical
#print axioms Topkis.DynamicStochastic.twoOrders
#print axioms Topkis.DynamicStochastic.twoProductModel
#print axioms Topkis.DynamicStochastic.twoProductModel_hold
#print axioms Topkis.DynamicStochastic.twoProductModel_submodular
#print axioms Topkis.DynamicStochastic.twoProductModel_growth
#print axioms Topkis.DynamicStochastic.theorem_3_10_4_instance
#print axioms Topkis.DynamicStochastic.freeProduction_admissible
#print axioms Topkis.DynamicStochastic.claim_3_10_instance_conclusion
