/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import TopkisSupermodularFunctions.Algebra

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
