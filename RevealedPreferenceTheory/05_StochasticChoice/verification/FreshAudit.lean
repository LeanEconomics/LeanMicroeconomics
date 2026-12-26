import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.List
import Mathlib.Tactic.FieldSimp
import CEFoundations.LinearAlternative
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import CEFoundations.UtilityRepresentation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.CDF
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.UnitInterval
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.Order.Filter.Finite
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Systems of choice probabilities

Chambers and Echenique, *Revealed Preference Theory*, Chapter 7 (pp. 95-96, 103, 107, 109). The set
`X` of alternatives may be infinite; choice sets are finite.
-/

namespace CE.StochasticChoice

/-- A **system of choice probabilities** (Chambers-Echenique, p. 95): for every nonempty finite set
`A` of alternatives, `P A` is a probability distribution on `A`. The value `P A x` for `x ∉ A` is
set to zero. -/
structure ChoiceProbabilities (X : Type*) where
  /-- the probability `P_A(x)` of choosing `x` from `A` -/
  P : Finset X → X → ℝ
  nonneg : ∀ A x, 0 ≤ P A x
  eq_zero : ∀ A, ∀ x ∉ A, P A x = 0
  sum_eq_one : ∀ A : Finset X, A.Nonempty → ∑ x ∈ A, P A x = 1

namespace ChoiceProbabilities

variable {X : Type*}

/-- **Regularity**, or monotonicity (pp. 96, 109): an alternative is chosen less often from a larger
set. -/
def Regular (C : ChoiceProbabilities X) : Prop :=
  ∀ A B : Finset X, A ⊆ B → ∀ x ∈ A, C.P B x ≤ C.P A x

/-- **Luce's independence of irrelevant alternatives** (p. 103). -/
def LIIA [DecidableEq X] (C : ChoiceProbabilities X) : Prop :=
  ∀ A : Finset X, ∀ x ∈ A, ∀ y ∈ A, C.P A x * C.P {x, y} y = C.P {x, y} x * C.P A y

end ChoiceProbabilities

end CE.StochasticChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Distributions over strict preferences and stochastic rationality

Chambers and Echenique, *Revealed Preference Theory*, §7.1, pp. 95-97: strict preferences on a
finite set as one-to-one utility functions, rationalizability of a system of choice probabilities
by a distribution over strict preferences, Observation 7.1 and the axiom of revealed stochastic
preference.

A utility takes its values in `Fin |X|`, that is in `0, …, |X| - 1`, instead of `1, …, |X|`
(`claim_7_1_utilities_one_to_n`). Rationalizability and the axiom are defined for an arbitrary
family `B` of budgets, as Remark 7.5 needs; the full system is `B = Set.univ`.
-/

namespace CE.StochasticChoice

variable {X : Type*} [Fintype X]

/-- The set of **strict preferences** on the finite set `X` (p. 96), each one represented by its
one-to-one utility function with values in an initial segment of the natural numbers. -/
abbrev StrictUtility (X : Type*) [Fintype X] := X ≃ Fin (Fintype.card X)

/-- There is a strict preference on every finite set. -/
theorem strictUtility_nonempty : Nonempty (StrictUtility X) := ⟨Fintype.equivFin X⟩

/-- Two one-to-one utilities with the same strict order are equal. -/
theorem strictUtility_ext_of_lt {ω ρ : StrictUtility X}
    (h : ∀ x y, ω x < ω y ↔ ρ x < ρ y) : ω = ρ := by
  let f : Fin (Fintype.card X) ≃o Fin (Fintype.card X) :=
    { toEquiv := ω.symm.trans ρ
      map_rel_iff' := by
        intro a b
        have := h (ω.symm b) (ω.symm a)
        simp only [Equiv.apply_symm_apply] at this
        simpa using not_congr this.symm }
  have hf : f = OrderIso.refl _ := Subsingleton.elim _ _
  ext x
  have := congrArg (fun g : Fin (Fintype.card X) ≃o Fin (Fintype.card X) => g (ω x)) hf
  simp only [f, OrderIso.refl_apply] at this
  have h2 : ρ x = ω x := by simpa using this
  rw [h2]

/-- An injective function into a linear order induces exactly one strict preference. -/
theorem strictUtility_existsUnique_of_injective {R : Type*} [LinearOrder R] {U : X → R}
    (hU : Function.Injective U) : ∃! ω : StrictUtility X, ∀ x y, ω x < ω y ↔ U x < U y := by
  let _ : LinearOrder X := LinearOrder.lift' U hU
  let e : Fin (Fintype.card X) ≃o X := Fintype.orderIsoFinOfCardEq X rfl
  have he : ∀ x y, e.symm x < e.symm y ↔ U x < U y := fun x y => e.symm.lt_iff_lt
  exact ⟨e.symm.toEquiv, he, fun ρ hρ => strictUtility_ext_of_lt fun x y =>
    (hρ x y).trans (he x y).symm⟩

/-- **Strict preferences and one-to-one utilities** (Chambers-Echenique, p. 96): every strict
preference relation on `X` (a strict total order `r`, with `r x y` for "`x` is better than `y`") is
represented by exactly one one-to-one utility. -/
theorem claim_7_1_strict_preferences (r : X → X → Prop) [IsStrictTotalOrder X r] :
    ∃! ω : StrictUtility X, ∀ x y, r x y ↔ ω y < ω x := by
  classical
  let _ : LinearOrder X := linearOrderOfSTO r
  obtain ⟨ω, hω, huniq⟩ := strictUtility_existsUnique_of_injective (X := X) (R := Xᵒᵈ)
    (U := OrderDual.toDual) OrderDual.toDual.injective
  have key : ∀ x y, (OrderDual.toDual y < OrderDual.toDual x) ↔ r x y := fun x y => Iff.rfl
  exact ⟨ω, fun x y => (key x y).symm.trans (hω y x).symm, fun ρ hρ => huniq ρ fun x y =>
    (hρ y x).symm.trans (key y x).symm⟩

/-- Conversely every one-to-one utility represents a strict preference relation. -/
theorem claim_7_1_strict_preferences_converse (ω : StrictUtility X) :
    IsStrictTotalOrder X fun x y => ω y < ω x :=
  { irrefl := fun _ => lt_irrefl _
    trans := fun _ _ _ h1 h2 => h2.trans h1
    trichotomous := fun _ _ h1 h2 => ω.injective (le_antisymm (not_lt.1 h1) (not_lt.1 h2)) }

/-- **The utilities of the book** (p. 96): the one-to-one functions `X → {1, …, |X|}` are exactly
the functions `x ↦ π x + 1` with `π` a `StrictUtility`. -/
theorem claim_7_1_utilities_one_to_n (f : X → ℕ) :
    (Function.Injective f ∧ ∀ x, 1 ≤ f x ∧ f x ≤ Fintype.card X) ↔
      ∃! ω : StrictUtility X, ∀ x, (ω x : ℕ) + 1 = f x := by
  constructor
  · rintro ⟨hf, hr⟩
    let g : X → Fin (Fintype.card X) := fun x => ⟨f x - 1, by have := hr x; omega⟩
    have hg : Function.Bijective g := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun x y h => hf ?_, by simp⟩
      have h1 : f x - 1 = f y - 1 := congrArg Fin.val h
      have := hr x
      have := hr y
      omega
    refine ⟨Equiv.ofBijective g hg, fun x => ?_, fun ρ hρ => ?_⟩
    · have := hr x
      simp only [Equiv.ofBijective_apply, g]
      omega
    · ext x
      have := hρ x
      simp only [Equiv.ofBijective_apply, g]
      omega
  · rintro ⟨ω, hω, -⟩
    refine ⟨fun x y h => ω.injective (Fin.ext ?_), fun x => ?_⟩
    · have := hω x
      have := hω y
      omega
    · have := hω x
      have := (ω x).isLt
      omega

/-! ### Data on a family of budgets -/

/-- Choice probabilities observed for a family `B` of budgets only (Remark 7.5, p. 103). -/
structure BudgetData (X : Type*) (B : Set (Finset X)) where
  /-- the observed probability `P_A(x)` for `A ∈ B` -/
  P : Finset X → X → ℝ
  nonneg : ∀ A ∈ B, ∀ x ∈ A, 0 ≤ P A x
  sum_eq_one : ∀ A ∈ B, A.Nonempty → ∑ x ∈ A, P A x = 1

omit [Fintype X] in
/-- The restriction of a full system of choice probabilities to a family of budgets. -/
def ChoiceProbabilities.restrict (C : ChoiceProbabilities X) (B : Set (Finset X)) :
    BudgetData X B where
  P := C.P
  nonneg A _ x _ := C.nonneg A x
  sum_eq_one A _ hA := C.sum_eq_one A hA

variable [DecidableEq X]

/-- `ν` is a **probability distribution over strict preferences** (p. 96): `ν ≥ 0` with total mass
one. -/
def IsPreferenceDistribution (ν : StrictUtility X → ℝ) : Prop :=
  (∀ ω, 0 ≤ ν ω) ∧ ∑ ω, ν ω = 1

/-- `ν` is a probability distribution over strict preferences, and for every budget `A ∈ B` and
`x ∈ A` the probability that `x` is chosen from `A` is the `ν`-probability that `x` is best in `A`
(p. 96). -/
def Rationalizes (B : Set (Finset X)) (P : Finset X → X → ℝ) (ν : StrictUtility X → ℝ) : Prop :=
  IsPreferenceDistribution ν ∧
    ∀ A ∈ B, ∀ x ∈ A, P A x = ∑ ω : StrictUtility X with ∀ y ∈ A, ω y ≤ ω x, ν ω

/-- Data on a family of budgets are **rationalizable** if some distribution over strict preferences
rationalizes them. -/
def BudgetData.Rationalizable {B : Set (Finset X)} (D : BudgetData X B) : Prop :=
  ∃ ν, Rationalizes B D.P ν

/-- A system of choice probabilities is **rationalizable** (p. 96). -/
def ChoiceProbabilities.Rationalizable (C : ChoiceProbabilities X) : Prop :=
  ∃ ν, Rationalizes Set.univ C.P ν

/-- The definition with an indicator function, as first displayed on p. 96. -/
theorem rationalizes_iff_indicator (B : Set (Finset X)) (P : Finset X → X → ℝ)
    (ν : StrictUtility X → ℝ) : Rationalizes B P ν ↔ IsPreferenceDistribution ν ∧
      ∀ A ∈ B, ∀ x ∈ A,
        P A x = ∑ ω : StrictUtility X, ν ω * if ∀ y ∈ A, ω y ≤ ω x then 1 else 0 := by
  simp only [Rationalizes, Finset.sum_filter, mul_ite, mul_one, mul_zero]

/-- The **axiom of revealed stochastic preference** (pp. 96-97) for the budgets in `B`: for every
finite sequence of pairs `(xᵢ, Aᵢ)` with `xᵢ ∈ Aᵢ`, repetitions allowed, the sum of the choice
probabilities is at most the largest number of those choices that one strict preference makes. -/
def RevealedStochasticPreference (B : Set (Finset X)) (P : Finset X → X → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X) (A : Fin n → Finset X), (∀ i, A i ∈ B ∧ x i ∈ A i) →
    ∑ i, P (A i) (x i) ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.2 strictUtility_nonempty)
      fun ω : StrictUtility X => ∑ i, if ∀ y ∈ A i, ω y ≤ ω (x i) then (1 : ℝ) else 0

/-- The axiom applied to a family of pairs indexed by any finite type, the maximum being attained by
some preference. -/
theorem RevealedStochasticPreference.exists_preference {B : Set (Finset X)}
    {P : Finset X → X → ℝ} (h : RevealedStochasticPreference B P) {ι : Type*} [Fintype ι]
    (x : ι → X) (A : ι → Finset X) (hA : ∀ i, A i ∈ B ∧ x i ∈ A i) : ∃ ω : StrictUtility X,
      ∑ i, P (A i) (x i) ≤ ∑ i, if ∀ y ∈ A i, ω y ≤ ω (x i) then (1 : ℝ) else 0 := by
  let e := Fintype.equivFin ι
  have := h _ (fun i => x (e.symm i)) (fun i => A (e.symm i)) fun i => hA _
  obtain ⟨ω, -, hω⟩ := (Finset.le_sup'_iff _).1 this
  refine ⟨ω, ?_⟩
  rw [← e.symm.sum_comp, ← e.symm.sum_comp]
  exact hω

/-! ### Exactly one alternative is best -/

omit [DecidableEq X] in
/-- A strict preference has exactly one best element in a nonempty budget. -/
theorem existsUnique_best (ω : StrictUtility X) {A : Finset X} (hA : A.Nonempty) :
    ∃! x, x ∈ A ∧ ∀ y ∈ A, ω y ≤ ω x := by
  obtain ⟨x, hx, hmax⟩ := A.exists_max_image ω hA
  exact ⟨x, ⟨hx, hmax⟩, fun z ⟨hz, h⟩ => ω.injective (le_antisymm (hmax z hz) (h x hx))⟩

/-- The indicators of "`x` is best in `A`" sum to one over `x ∈ A`. -/
theorem sum_best_indicator (ω : StrictUtility X) {A : Finset X} (hA : A.Nonempty) :
    ∑ x ∈ A, (if ∀ y ∈ A, ω y ≤ ω x then (1 : ℝ) else 0) = 1 := by
  obtain ⟨x, ⟨hx, hbest⟩, huniq⟩ := existsUnique_best ω hA
  rw [Finset.sum_eq_single_of_mem x hx fun z hz hne => ite_eq_right fun h => hne (huniq z ⟨hz, h⟩),
    ite_eq_left hbest]

/-- The system of choice probabilities generated by a distribution over strict preferences. -/
noncomputable def inducedSystem (ν : StrictUtility X → ℝ) (hν : IsPreferenceDistribution ν) :
    ChoiceProbabilities X where
  P A x := if x ∈ A then ∑ ω : StrictUtility X with ∀ y ∈ A, ω y ≤ ω x, ν ω else 0
  nonneg A x := by
    split_ifs
    · exact Finset.sum_nonneg fun ω _ => hν.1 ω
    · exact le_rfl
  eq_zero A x hx := ite_eq_right hx
  sum_eq_one A hA := by
    rw [Finset.sum_congr rfl fun x hx => ite_eq_left hx]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm, ← hν.2]
    refine Finset.sum_congr rfl fun ω _ => ?_
    conv_rhs => rw [← mul_one (ν ω), ← sum_best_indicator ω hA, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

/-- The generated system is rationalized by the distribution. -/
theorem inducedSystem_rationalizes (ν : StrictUtility X → ℝ)
    (hν : IsPreferenceDistribution ν) :
    Rationalizes Set.univ (inducedSystem ν hν).P ν :=
  ⟨hν, fun _ _ _ hx => ite_eq_left hx⟩

/-- Two systems rationalized by the same distribution coincide. -/
theorem eq_inducedSystem {C : ChoiceProbabilities X} {ν : StrictUtility X → ℝ}
    (h : Rationalizes Set.univ C.P ν) : C.P = (inducedSystem ν h.1).P := by
  funext A x
  by_cases hx : x ∈ A
  · exact (h.2 A trivial x hx).trans (ite_eq_left hx).symm
  · rw [C.eq_zero A x hx, ChoiceProbabilities.eq_zero _ A x hx]

/-- The uniform distribution over strict preferences; hence rationalizable systems exist on every
finite set. -/
theorem uniform_isPreferenceDistribution :
    IsPreferenceDistribution
      fun _ : StrictUtility X => (Fintype.card (StrictUtility X) : ℝ)⁻¹ := by
  have : Nonempty (StrictUtility X) := strictUtility_nonempty
  refine ⟨fun _ => inv_nonneg.2 (Nat.cast_nonneg _), ?_⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- **Observation 7.1** (Chambers-Echenique, p. 96), for an arbitrary family of budgets: an
alternative of the smaller budget is chosen from it at least as often as from the larger one. -/
theorem observation_7_1_budgets {B : Set (Finset X)} {D : BudgetData X B} (h : D.Rationalizable)
    {A A' : Finset X} (hA : A ∈ B) (hA' : A' ∈ B) (hsub : A ⊆ A') {x : X} (hx : x ∈ A) :
    D.P A' x ≤ D.P A x := by
  obtain ⟨ν, hν, hP⟩ := h
  rw [hP A hA x hx, hP A' hA' x (hsub hx)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_) fun ω _ _ => hν.1 ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact fun y hy => hω y (hsub hy)

/-- **Observation 7.1** (Chambers-Echenique, p. 96): a rationalizable system of choice probabilities
is regular. -/
theorem observation_7_1 {C : ChoiceProbabilities X} (h : C.Rationalizable) : C.Regular :=
  fun _ _ hsub _ hx => observation_7_1_budgets (D := C.restrict Set.univ) h trivial trivial hsub hx

end CE.StochasticChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Block-Marschak polynomials

Chambers and Echenique, *Revealed Preference Theory*, §7.1, pp. 97-101: the Block-Marschak
polynomials, Lemma 7.4, Proposition 7.3 with its equation (7.1), and footnote 2.

Lemma 7.4 (II) fails for `A = ∅` and for `A = X` (`lemma_7_4_II_printed_false`). It holds for all
other `A` (`lemma_7_4_II`), and `lemma_7_4_II_empty` and `lemma_7_4_II_univ` give the two sides in
the exceptional cases.
-/

namespace CE.StochasticChoice

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The **Block-Marschak polynomial** `K_{x,A}` (Chambers-Echenique, p. 97). -/
def blockMarschak (P : Finset X → X → ℝ) (x : X) (A : Finset X) : ℝ :=
  ∑ i ∈ Finset.range (A.card + 1), (-1) ^ (A.card - i) * ∑ C ∈ A.powersetCard i, P Cᶜ x

/-- The Block-Marschak polynomial as one alternating sum over the subsets of `A`. -/
theorem blockMarschak_eq_sum_powerset (P : Finset X → X → ℝ) (x : X) (A : Finset X) :
    blockMarschak P x A = ∑ C ∈ A.powerset, (-1) ^ (A.card - C.card) * P Cᶜ x := by
  rw [Finset.sum_powerset, blockMarschak]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun C hC => by rw [(Finset.mem_powersetCard.1 hC).2]

/-- `K_{x,∅} = P_X(x)`. -/
theorem blockMarschak_empty (P : Finset X → X → ℝ) (x : X) :
    blockMarschak P x ∅ = P Finset.univ x := by
  simp [blockMarschak_eq_sum_powerset]

/-- **The polynomial of a singleton** (p. 97): `K_{x,{y}} = P_{X \ {y}}(x) - P_X(x)`. -/
theorem claim_7_1_blockMarschak_singleton (P : Finset X → X → ℝ) (x y : X) :
    blockMarschak P x {y} = P (Finset.univ \ {y}) x - P Finset.univ x := by
  have h : ({y} : Finset X).powerset = {∅, {y}} := by
    ext C
    simp [Finset.subset_singleton_iff]
  rw [blockMarschak_eq_sum_powerset, h, Finset.sum_pair (Finset.singleton_ne_empty y).symm]
  simp [Finset.compl_eq_univ_sdiff]
  ring

/-- **Observation 7.1 as a statement on polynomials** (p. 97): for a rationalizable system
`K_{x,{y}} ≥ 0` for `x ≠ y`. -/
theorem claim_7_1_blockMarschak_singleton_nonneg {C : ChoiceProbabilities X}
    (h : C.Rationalizable) {x y : X} (hxy : x ≠ y) : 0 ≤ blockMarschak C.P x {y} := by
  rw [claim_7_1_blockMarschak_singleton, sub_nonneg]
  exact observation_7_1 h _ _ (Finset.subset_univ _) x (by simp [hxy])

/-! ### Möbius inversion -/

omit [Fintype X] in
/-- Splitting off the whole set from a sum over subsets. -/
theorem sum_powerset_eq_add_ssubsets (f : Finset X → ℝ) (A : Finset X) :
    ∑ C ∈ A.powerset, f C = f A + ∑ C ∈ A.ssubsets, f C :=
  (Finset.add_sum_erase A.powerset f (Finset.mem_powerset_self A)).symm

omit [Fintype X] in
/-- Removing one element from the index of an alternating sum. -/
theorem moebius_insert (f : Finset X → ℝ) {a : X} {A : Finset X} (ha : a ∉ A) :
    ∑ C ∈ (insert a A).powerset, (-1) ^ ((insert a A).card - C.card) * f C =
      ∑ C ∈ A.powerset, (-1) ^ (A.card - C.card) * f (insert a C) -
        ∑ C ∈ A.powerset, (-1) ^ (A.card - C.card) * f C := by
  rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha, add_comm, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun C hC => ?_
    rw [Finset.card_insert_of_notMem fun h => ha (Finset.mem_powerset.1 hC h),
      Nat.add_sub_add_right]
  · refine Finset.sum_congr rfl fun C hC => ?_
    rw [Nat.succ_sub (Finset.card_le_card (Finset.mem_powerset.1 hC)), pow_succ]
    ring

omit [Fintype X] [DecidableEq X] in
/-- **Möbius inversion** on the lattice of finite sets: summing the alternating sums over all
subsets recovers the function. -/
theorem moebius_sum (A : Finset X) : ∀ f : Finset X → ℝ,
    ∑ C ∈ A.powerset, ∑ D ∈ C.powerset, (-1) ^ (C.card - D.card) * f D = f A := by
  classical
  induction A using Finset.induction_on with
  | empty => intro f; simp
  | insert a A ha ih =>
    intro f
    rw [Finset.sum_powerset_insert ha, ← ih fun C => f (insert a C), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [moebius_insert f fun h => ha (Finset.mem_powerset.1 hC h)]
    ring

/-- The polynomials `K_{x,C}` with `C ⊆ A` sum to `P_{Aᶜ}(x)`. -/
theorem sum_blockMarschak (P : Finset X → X → ℝ) (x : X) (A : Finset X) :
    ∑ C ∈ A.powerset, blockMarschak P x C = P Aᶜ x := by
  simp only [blockMarschak_eq_sum_powerset]
  exact moebius_sum A fun C => P Cᶜ x

/-- **Lemma 7.4 (I)** (Chambers-Echenique, p. 98): the recursive form of the Block-Marschak
polynomials. (It holds for `x ∈ A` too.) -/
theorem lemma_7_4_I (P : Finset X → X → ℝ) (x : X) (A : Finset X) :
    blockMarschak P x A = P Aᶜ x - ∑ C ∈ A.ssubsets, blockMarschak P x C := by
  rw [← sum_blockMarschak P x A, sum_powerset_eq_add_ssubsets _ A]
  ring

/-- The alternating sum over the subsets of a nonempty set vanishes. -/
theorem alternating_sum_eq_zero {Y : Type*} {A : Finset Y} (hA : A.Nonempty) :
    ∑ C ∈ A.powerset, (-1 : ℝ) ^ (A.card - C.card) = 0 := by
  classical
  obtain ⟨a, ha⟩ := hA
  have h := moebius_insert (fun _ => (1 : ℝ)) (Finset.notMem_erase a A)
  simpa [Finset.insert_erase ha] using h

/-- The difference of the two sides of Lemma 7.4 (II) for any function `P`. -/
theorem sum_blockMarschak_compl (P : Finset X → X → ℝ) (A : Finset X) :
    ∑ x ∈ Aᶜ, blockMarschak P x A = ∑ x ∈ A, blockMarschak P x (A \ {x}) +
      ∑ C ∈ A.powerset, (-1) ^ (A.card - C.card) * ∑ x ∈ Cᶜ, P Cᶜ x := by
  have h1 : ∑ x ∈ A, blockMarschak P x (A \ {x}) =
      -∑ C ∈ A.powerset, (-1) ^ (A.card - C.card) * ∑ x ∈ A \ C, P Cᶜ x := by
    have : ∀ x ∈ A, blockMarschak P x (A \ {x}) =
        -∑ C ∈ A.powerset, if x ∈ C then 0 else (-1) ^ (A.card - C.card) * P Cᶜ x := by
      intro x hx
      rw [blockMarschak_eq_sum_powerset, ← Finset.sum_neg_distrib]
      refine Finset.sum_subset_zero_on_sdiff
        (Finset.powerset_mono.2 Finset.sdiff_subset) (fun C hC => ?_) fun C hC => ?_
      · rw [Finset.mem_sdiff, Finset.mem_powerset, Finset.mem_powerset] at hC
        have : x ∈ C := by
          by_contra hxC
          exact hC.2 fun y hy => Finset.mem_sdiff.2 ⟨hC.1 hy, fun h =>
            hxC (Finset.mem_singleton.1 h ▸ hy)⟩
        rw [ite_eq_left this, neg_zero]
      · have hsub := Finset.mem_powerset.1 hC
        have hxC : x ∉ C := fun h => (Finset.mem_sdiff.1 (hsub h)).2 (Finset.mem_singleton_self x)
        have hcard := Finset.card_le_card hsub
        have h2 : (A \ {x}).card + 1 = A.card := by
          rw [Finset.sdiff_singleton_eq_erase]
          exact Finset.card_erase_add_one hx
        rw [ite_eq_right hxC, ← h2, Nat.succ_sub hcard, pow_succ]
        ring
    rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Finset.mul_sum, Finset.sdiff_eq_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp_all
  have h2 : ∑ x ∈ Aᶜ, blockMarschak P x A =
      ∑ C ∈ A.powerset, (-1) ^ (A.card - C.card) * ∑ x ∈ Aᶜ, P Cᶜ x := by
    simp only [blockMarschak_eq_sum_powerset, Finset.mul_sum]
    exact Finset.sum_comm
  rw [h1, h2, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun C hC => ?_
  have h3 : Cᶜ = Aᶜ ∪ A \ C := by
    ext x
    have : x ∈ C → x ∈ A := fun h => Finset.mem_powerset.1 hC h
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have h4 : Disjoint Aᶜ (A \ C) :=
    Finset.disjoint_left.2 fun x h h' => Finset.mem_compl.1 h (Finset.mem_sdiff.1 h').1
  have h5 : ∑ x ∈ Cᶜ, P Cᶜ x = ∑ x ∈ Aᶜ, P Cᶜ x + ∑ x ∈ A \ C, P Cᶜ x := by
    conv_lhs => rw [show ∑ x ∈ Cᶜ, P Cᶜ x = ∑ x ∈ Aᶜ ∪ A \ C, P Cᶜ x from by rw [← h3]]
    exact Finset.sum_union h4
  rw [h5]
  ring

/-- **Lemma 7.4 (II)** (Chambers-Echenique, p. 98), for `A` nonempty and different from `X`. -/
theorem lemma_7_4_II (C : ChoiceProbabilities X) {A : Finset X} (hA : A.Nonempty)
    (hA' : A ≠ Finset.univ) :
    ∑ x ∈ Aᶜ, blockMarschak C.P x A = ∑ x ∈ A, blockMarschak C.P x (A \ {x}) := by
  rw [sum_blockMarschak_compl, add_eq_left, ← alternating_sum_eq_zero hA]
  refine Finset.sum_congr rfl fun D hD => ?_
  rw [C.sum_eq_one, mul_one]
  rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
  rintro rfl
  exact hA' (Finset.univ_subset_iff.1 (Finset.mem_powerset.1 hD))

/-- For `A = ∅` the left-hand side of Lemma 7.4 (II) is one; the right-hand side is an empty
sum. -/
theorem lemma_7_4_II_empty [Nonempty X] (C : ChoiceProbabilities X) :
    ∑ x ∈ (∅ : Finset X)ᶜ, blockMarschak C.P x ∅ = 1 ∧
      ∑ x ∈ (∅ : Finset X), blockMarschak C.P x (∅ \ {x}) = 0 := by
  refine ⟨?_, Finset.sum_empty⟩
  simp only [blockMarschak_empty, Finset.compl_empty]
  exact C.sum_eq_one _ Finset.univ_nonempty

/-- For `A = X` the right-hand side of Lemma 7.4 (II) is one; the left-hand side is an empty
sum. -/
theorem lemma_7_4_II_univ [Nonempty X] (C : ChoiceProbabilities X) :
    ∑ x ∈ (Finset.univ : Finset X)ᶜ, blockMarschak C.P x Finset.univ = 0 ∧
      ∑ x : X, blockMarschak C.P x (Finset.univ \ {x}) = 1 := by
  have h0 : ∑ x ∈ (Finset.univ : Finset X)ᶜ, blockMarschak C.P x Finset.univ = 0 := by simp
  refine ⟨h0, ?_⟩
  have h := sum_blockMarschak_compl C.P Finset.univ
  have h1 := alternating_sum_eq_zero (Finset.univ_nonempty (α := X))
  rw [sum_powerset_eq_add_ssubsets] at h h1
  rw [h0] at h
  have h2 : ∑ D ∈ (Finset.univ : Finset X).ssubsets,
      (-1 : ℝ) ^ ((Finset.univ : Finset X).card - D.card) * ∑ x ∈ Dᶜ, C.P Dᶜ x =
      ∑ D ∈ (Finset.univ : Finset X).ssubsets,
        (-1 : ℝ) ^ ((Finset.univ : Finset X).card - D.card) := by
    refine Finset.sum_congr rfl fun D hD => ?_
    rw [C.sum_eq_one, mul_one]
    rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
    exact (Finset.mem_ssubsets.1 hD).ne
  rw [h2] at h
  simp only [Nat.sub_self, pow_zero, Finset.compl_univ, Finset.sum_empty, mul_zero,
    zero_add] at h h1
  linarith

/-- **Lemma 7.4 (II) is false as printed** (p. 98), where it is stated for all `A ⊆ X`: on every
nonempty `X` and for every system of choice probabilities it fails for `A = ∅` and for `A = X`. -/
theorem lemma_7_4_II_printed_false [Nonempty X] (C : ChoiceProbabilities X) :
    ∑ x ∈ (∅ : Finset X)ᶜ, blockMarschak C.P x ∅ ≠
        ∑ x ∈ (∅ : Finset X), blockMarschak C.P x (∅ \ {x}) ∧
      ∑ x ∈ (Finset.univ : Finset X)ᶜ, blockMarschak C.P x Finset.univ ≠
        ∑ x : X, blockMarschak C.P x (Finset.univ \ {x}) := by
  obtain ⟨h1, h2⟩ := lemma_7_4_II_empty C
  obtain ⟨h3, h4⟩ := lemma_7_4_II_univ C
  rw [h1, h2, h3, h4]
  norm_num

/-! ### Proposition 7.3 -/

/-- The set `M_{x,A}` (p. 98) of strict preferences that rank all of `A` above `x` and `x` at the
top of the complement of `A`. -/
def rankedAfter (x : X) (A : Finset X) : Finset (StrictUtility X) :=
  Finset.univ.filter fun ω => (∀ y ∈ A, ω x < ω y) ∧ ∀ y ∈ Aᶜ, ω y ≤ ω x

/-- The strict upper contour set of `x` for the utility `π`. -/
def strictlyAbove (ω : StrictUtility X) (x : X) : Finset X := Finset.univ.filter fun y => ω x < ω y

/-- `M_{x,A}` consists of the preferences whose strict upper contour set at `x` is exactly `A`
(p. 98). -/
theorem mem_rankedAfter_iff {x : X} {A : Finset X} {ω : StrictUtility X} :
    ω ∈ rankedAfter x A ↔ strictlyAbove ω x = A := by
  simp only [rankedAfter, strictlyAbove, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.ext_iff, Finset.mem_compl]
  refine ⟨fun h y => ⟨fun hy => ?_, h.1 y⟩, fun h => ⟨fun y => (h y).2, fun y hy =>
    not_lt.1 fun hlt => hy ((h y).1 hlt)⟩⟩
  by_contra hyA
  exact absurd (h.2 y hyA) (not_le.2 hy)

/-- `x` is best in `Aᶜ` iff everything strictly above `x` is in `A` (p. 98). -/
theorem best_compl_iff {x : X} {A : Finset X} {ω : StrictUtility X} :
    (∀ y ∈ Aᶜ, ω y ≤ ω x) ↔ strictlyAbove ω x ⊆ A := by
  simp only [strictlyAbove, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_compl]
  exact forall_congr' fun y => by rw [← not_lt, not_imp_not]

/-- **Equation (7.1)**, right-hand side (p. 98): the `ν`-probability that `x` is best in `Aᶜ` is the
sum over `B ⊆ A` of the probabilities of `M_{x,B}`. -/
theorem sum_best_eq_sum_rankedAfter (ν : StrictUtility X → ℝ) (x : X) (A : Finset X) :
    ∑ ω : StrictUtility X with ∀ y ∈ Aᶜ, ω y ≤ ω x, ν ω =
      ∑ D ∈ A.powerset, ∑ ω ∈ rankedAfter x D, ν ω := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω => strictlyAbove ω x) (t := A.powerset)
    fun ω hω => Finset.mem_powerset.2 (best_compl_iff.1 (Finset.mem_filter.1 hω).2)]
  refine Finset.sum_congr rfl fun D hD => Finset.sum_congr ?_ fun _ _ => rfl
  ext ω
  rw [Finset.mem_filter, Finset.mem_filter, mem_rankedAfter_iff, best_compl_iff]
  exact ⟨fun h => h.2, fun h => ⟨⟨Finset.mem_univ _, h ▸ Finset.mem_powerset.1 hD⟩, h⟩⟩

/-- **Equation (7.1)** (p. 98): `ν` rationalizes the system iff `P_{Aᶜ}(x) = ∑_{B ⊆ A} ν(M_{x,B})`
for all `A` and `x ∉ A`. -/
theorem equation_7_1 {C : ChoiceProbabilities X} {ν : StrictUtility X → ℝ}
    (hν : IsPreferenceDistribution ν) :
    Rationalizes Set.univ C.P ν ↔ ∀ A : Finset X, ∀ x ∈ Aᶜ,
      C.P Aᶜ x = ∑ D ∈ A.powerset, ∑ ω ∈ rankedAfter x D, ν ω := by
  constructor
  · intro h A x hx
    rw [h.2 Aᶜ trivial x hx, sum_best_eq_sum_rankedAfter]
  · refine fun h => ⟨hν, fun A _ x hx => ?_⟩
    have := h Aᶜ x (by simpa using hx)
    rw [← sum_best_eq_sum_rankedAfter, compl_compl] at this
    exact this

/-- **Proposition 7.3** (Chambers-Echenique, p. 98): a distribution `ν` over strict preferences
rationalizes the system of choice probabilities iff `K_{x,A} = ν(M_{x,A})` for all `A` and
`x ∉ A`. -/
theorem proposition_7_3 (C : ChoiceProbabilities X) {ν : StrictUtility X → ℝ}
    (hν : IsPreferenceDistribution ν) :
    Rationalizes Set.univ C.P ν ↔ ∀ A : Finset X, ∀ x ∈ Aᶜ,
      blockMarschak C.P x A = ∑ ω ∈ rankedAfter x A, ν ω := by
  rw [equation_7_1 hν]
  constructor
  · intro h A
    induction A using Finset.strongInduction with
    | H A ih =>
      intro x hx
      have h1 := h A x hx
      rw [sum_powerset_eq_add_ssubsets] at h1
      rw [lemma_7_4_I, h1, Finset.sum_congr rfl fun D hD => ih D (Finset.mem_ssubsets.1 hD) x
        (Finset.mem_compl.2 fun hxD =>
          Finset.mem_compl.1 hx ((Finset.mem_ssubsets.1 hD).subset hxD))]
      ring
  · intro h A x hx
    rw [← sum_blockMarschak C.P]
    exact Finset.sum_congr rfl fun D hD => h D x (Finset.mem_compl.2 fun hxD =>
      Finset.mem_compl.1 hx (Finset.mem_powerset.1 hD hxD))

/-! ### Footnote 2 -/

/-- **Footnote 2** (Chambers-Echenique, p. 101), the binomial identity. -/
theorem footnote_2_binomial {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range n, (-1 : ℝ) ^ (n - i) * (n.choose i : ℝ) = -1 := by
  have h := (add_pow (1 : ℝ) (-1) n).symm
  rw [add_neg_cancel, zero_pow hn.ne', Finset.sum_range_succ] at h
  simp only [one_pow, one_mul, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one] at h
  linarith

/-- **Footnote 2** (Chambers-Echenique, p. 101): if `K_{x,A} = ν(M_{x,A})`, then the total mass of
`ν` is one. (The sum over `ν` is the sum of `K_{x, X \ {x}}`, the probabilities that `x` is ranked
last.) -/
theorem footnote_2 [Nonempty X] (C : ChoiceProbabilities X) {ν : StrictUtility X → ℝ}
    (h : ∀ x, blockMarschak C.P x (Finset.univ \ {x}) =
      ∑ ω ∈ rankedAfter x (Finset.univ \ {x}), ν ω) :
    (-1) * ∑ ω, ν ω = ∑ i ∈ Finset.range (Fintype.card X),
        (-1 : ℝ) ^ (Fintype.card X - i) * ((Fintype.card X).choose i : ℝ) ∧ ∑ ω, ν ω = 1 := by
  have h1 : ∑ ω, ν ω = 1 := by
    rw [← (lemma_7_4_II_univ C).2, Finset.sum_congr rfl fun x _ => h x]
    let z : Fin (Fintype.card X) := ⟨0, Fintype.card_pos⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω : StrictUtility X => ω.symm z)
      (t := Finset.univ) fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext ω
    have hz : ∀ i : Fin (Fintype.card X), z ≤ i := fun i => Nat.zero_le _
    simp only [rankedAfter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_singleton, Finset.mem_compl, not_not, forall_eq, le_refl, and_true]
    rw [Equiv.symm_apply_eq]
    refine ⟨fun hx y hy => hx ▸ lt_of_le_of_ne (hz _) fun he => hy (ω.injective
      (he.symm.trans hx)), fun hx => ?_⟩
    by_contra hne
    have := hx (ω.symm z) fun he => hne (by rw [← he, Equiv.apply_symm_apply])
    rw [Equiv.apply_symm_apply] at this
    exact absurd (hz (ω x)) (not_le.2 this)
  exact ⟨by rw [footnote_2_binomial Fintype.card_pos, h1, mul_one], h1⟩

end CE.StochasticChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Cylinders and distributions built by successive choices

Chambers and Echenique, *Revealed Preference Theory*, §7.1.1, pp. 99-101, steps 1-3 of the proof of
Theorem 7.2: the cylinders of strict preferences with given top elements, the distribution whose
probability of a preference is the product of the conditional probabilities of the next best
element, equations (7.2)-(7.7), and the implication (III) ⇒ (I) of Theorem 7.2.

A d-sequence is written here from its last to its first term, so that extending `(x₁, …, x_k)` by
`x` is `x :: l`. For conditional probabilities `q x A` of `x` coming next after the set `A`, the
distribution is `π ↦ ∏ₓ q x (strict upper contour set of x)` (`pathDistribution`).
-/

namespace CE.StochasticChoice

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The **cylinder** of a d-sequence (p. 99): the strict preferences that rank the terms of the list
`l` in this order, from worst to best, and above all other alternatives. -/
def cylinder (l : List X) : Finset (StrictUtility X) :=
  Finset.univ.filter fun ω => l.Pairwise (fun a b => ω a < ω b) ∧ ∀ a ∈ l, ∀ b ∉ l, ω b < ω a

/-- The set `R_A` (p. 99) of the d-sequences that enumerate `A`. -/
def dSequences (A : Finset X) : Finset (List X) := (Multiset.lists A.val).toFinset

omit [Fintype X] in
/-- Members of `R_A` are the lists without repetitions whose set of terms is `A`. -/
theorem mem_dSequences {A : Finset X} {l : List X} :
    l ∈ dSequences A ↔ l.Nodup ∧ l.toFinset = A := by
  rw [dSequences, Multiset.mem_toFinset, Multiset.mem_lists_iff]
  constructor
  · intro h
    have hn : l.Nodup := by
      have := A.nodup
      rw [h] at this
      exact this
    refine ⟨hn, Finset.val_injective ?_⟩
    rw [h, List.toFinset_val, hn.dedup]
    rfl
  · rintro ⟨hn, rfl⟩
    rw [List.toFinset_val, hn.dedup]
    rfl

omit [DecidableEq X] in
/-- The strict upper contour set of `x`: membership. -/
theorem mem_strictlyAbove {ω : StrictUtility X} {x y : X} : y ∈ strictlyAbove ω x ↔ ω x < ω y := by
  simp [strictlyAbove]

/-- A preference is in the cylinder of `x :: l` iff it is in that of `l` and the elements above `x`
are the terms of `l`. -/
theorem mem_cylinder_cons {x : X} {l : List X} (hx : x ∉ l) {ω : StrictUtility X} :
    ω ∈ cylinder (x :: l) ↔ strictlyAbove ω x = l.toFinset ∧ ω ∈ cylinder l := by
  simp only [cylinder, Finset.mem_filter, Finset.mem_univ, true_and, List.pairwise_cons,
    List.mem_cons, not_or, Finset.ext_iff, mem_strictlyAbove, List.mem_toFinset]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun y => ⟨fun hy => ?_, h1 y⟩, h2, fun a ha b hb => ?_⟩
    · by_contra hyl
      exact lt_asymm hy (h3 x (Or.inl rfl) y ⟨fun h => lt_irrefl _ (h ▸ hy), hyl⟩)
    · rcases eq_or_ne b x with rfl | hbx
      · exact h1 a ha
      · exact h3 a (Or.inr ha) b ⟨hbx, hb⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun b hb => (h1 b).2 hb, h2⟩, ?_⟩
    rintro a (rfl | ha) b ⟨hba, hbl⟩
    · exact lt_of_le_of_ne (not_lt.1 fun h => hbl ((h1 b).1 h)) fun h => hba (ω.injective h)
    · exact h3 a ha b hbl

/-- Two preferences in a cylinder have the same upper contour sets at the terms of the list. -/
theorem strictlyAbove_eq_of_mem_cylinder {l : List X} (hl : l.Nodup) {ω ρ : StrictUtility X}
    (hω : ω ∈ cylinder l) (hρ : ρ ∈ cylinder l) :
    ∀ x ∈ l, strictlyAbove ω x = strictlyAbove ρ x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [mem_cylinder_cons hl.1] at hω hρ
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [hω.1, hρ.1]
    · exact ih hl.2 hω.2 hρ.2 x hx

/-- **The cylinder of a complete d-sequence is one point** (p. 101, step 3). -/
theorem cylinder_eq_singleton {l : List X} (hl : l.Nodup) (hall : ∀ x, x ∈ l) :
    ∃ ω, cylinder l = {ω} := by
  obtain ⟨ω, hω, -⟩ := strictUtility_existsUnique_of_injective (X := X)
    (U := fun x => l.idxOf x) fun x y h => (List.idxOf_inj (hall x)).1 h
  have hmem : ω ∈ cylinder l := by
    simp only [cylinder, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun a _ b hb => absurd (hall b) hb⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hω, hl.idxOf_getElem, hl.idxOf_getElem]
    exact hij
  refine ⟨ω, Finset.eq_singleton_iff_unique_mem.2 ⟨hmem, fun ρ hρ => ?_⟩⟩
  refine strictUtility_ext_of_lt fun x y => ?_
  rw [← mem_strictlyAbove, ← mem_strictlyAbove,
    strictlyAbove_eq_of_mem_cylinder hl hρ hmem x (hall x)]

/-- Splitting a cylinder according to the next best element. -/
theorem sum_cylinder_eq_sum_cons (f : StrictUtility X → ℝ) {l : List X}
    (hall : l.toFinsetᶜ.Nonempty) :
    ∑ ω ∈ cylinder l, f ω = ∑ x ∈ l.toFinsetᶜ, ∑ ω ∈ cylinder (x :: l), f ω := by
  have h : ∀ x ∈ l.toFinsetᶜ, ∑ ω ∈ cylinder (x :: l), f ω =
      ∑ ω ∈ cylinder l, f ω * if ∀ y ∈ l.toFinsetᶜ, ω y ≤ ω x then 1 else 0 := by
    intro x hx
    have hxl : x ∉ l := fun h => Finset.mem_compl.1 hx (List.mem_toFinset.2 h)
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ω
    rw [mem_cylinder_cons hxl, Finset.mem_filter, best_compl_iff, and_comm]
    refine and_congr_right fun hω => ⟨fun h => h.subset, fun h => h.antisymm fun a ha => ?_⟩
    simp only [cylinder, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    exact mem_strictlyAbove.2 (hω.2 a (List.mem_toFinset.1 ha) x hxl)
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.mul_sum, sum_best_indicator ω hall, mul_one]

/-! ### The distribution of successive choices -/

/-- The weight of a d-sequence for the conditional probabilities `q`, as in (7.4). -/
def pathWeight (q : X → Finset X → ℝ) : List X → ℝ
  | [] => 1
  | x :: l => pathWeight q l * q x l.toFinset

/-- The probability of a strict preference when its elements are chosen successively, from the best
to the worst, with conditional probabilities `q`. -/
def pathDistribution (q : X → Finset X → ℝ) (ω : StrictUtility X) : ℝ :=
  ∏ x, q x (strictlyAbove ω x)

/-- The weight of a d-sequence is a product of conditional probabilities along any preference in its
cylinder. -/
theorem pathWeight_eq_prod (q : X → Finset X → ℝ) {l : List X} (hl : l.Nodup)
    {ω : StrictUtility X} (hω : ω ∈ cylinder l) :
    pathWeight q l = ∏ x ∈ l.toFinset, q x (strictlyAbove ω x) := by
  induction l with
  | nil => simp [pathWeight]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [mem_cylinder_cons hl.1] at hω
    rw [pathWeight, List.toFinset_cons, Finset.prod_insert (by simpa using hl.1), hω.1,
      ih hl.2 hω.2, mul_comm]

/-- **The product formula on cylinders** (pp. 99-101): if the conditional probabilities of the next
element sum to one, the probability of a cylinder is the weight of its d-sequence. -/
theorem sum_cylinder_pathDistribution {q : X → Finset X → ℝ}
    (hq : ∀ A : Finset X, A ≠ Finset.univ → ∑ x ∈ Aᶜ, q x A = 1) :
    ∀ (n : ℕ) (l : List X), l.Nodup → l.toFinsetᶜ.card = n →
      ∑ ω ∈ cylinder l, pathDistribution q ω = pathWeight q l := by
  intro n
  induction n with
  | zero =>
    intro l hl hc
    have hu : l.toFinset = Finset.univ := by
      rw [← Finset.compl_eq_empty_iff]
      exact Finset.card_eq_zero.1 hc
    obtain ⟨ω, hω⟩ := cylinder_eq_singleton hl fun x =>
      List.mem_toFinset.1 (hu ▸ Finset.mem_univ x)
    rw [hω, Finset.sum_singleton, pathWeight_eq_prod q hl (hω ▸ Finset.mem_singleton_self ω), hu,
      pathDistribution]
  | succ n ih =>
    intro l hl hc
    have hne : l.toFinsetᶜ.Nonempty := Finset.card_pos.1 (by omega)
    have hu : l.toFinset ≠ Finset.univ := fun h => by simp [h] at hne
    rw [sum_cylinder_eq_sum_cons _ hne]
    have : ∀ x ∈ l.toFinsetᶜ, ∑ ω ∈ cylinder (x :: l), pathDistribution q ω =
        pathWeight q l * q x l.toFinset := by
      intro x hx
      have hxl : x ∉ l := fun h => Finset.mem_compl.1 hx (List.mem_toFinset.2 h)
      refine ih (x :: l) (List.nodup_cons.2 ⟨hxl, hl⟩) ?_
      rw [List.toFinset_cons, Finset.compl_insert, Finset.card_erase_of_mem hx, hc]
      rfl
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hq _ hu, mul_one]

/-- The strict preferences for which `A` is an upper set: all of `A` is above all of its
complement. -/
def upperEvent (A : Finset X) : Finset (StrictUtility X) :=
  Finset.univ.filter fun ω => ∀ a ∈ A, ∀ b ∉ A, ω b < ω a

/-- The elements of `A`, sorted from worst to best for `π`, form a d-sequence `l`, and `π` is in the
cylinder of `l` iff `A` is an upper set. -/
theorem exists_sorting (A : Finset X) : ∃ s : StrictUtility X → List X,
    (∀ ω, s ω ∈ dSequences A) ∧ ∀ l ∈ dSequences A, ∀ ω,
      ω ∈ cylinder l ↔ ω ∈ upperEvent A ∧ s ω = l := by
  have key : ∀ ω : StrictUtility X, ∃ s : List X, s ∈ dSequences A ∧ ∀ l ∈ dSequences A,
      (l.Pairwise (fun a b => ω a < ω b) ↔ s = l) := by
    intro ω
    let _ : LinearOrder X := LinearOrder.lift' ω ω.injective
    have hle : ∀ a b : X, a ≤ b ↔ ω a ≤ ω b := fun _ _ => Iff.rfl
    refine ⟨A.sort, mem_dSequences.2 ⟨A.sort_nodup _, A.sort_toFinset _⟩, fun l hl => ?_⟩
    obtain ⟨hn, rfl⟩ := mem_dSequences.1 hl
    rw [List.toFinset_sort _ hn]
    constructor
    · exact fun h => h.imp fun hab => (hle _ _).2 hab.le
    · exact fun h => (h.and hn).imp fun hab => lt_of_le_of_ne ((hle _ _).1 hab.1)
        fun he => hab.2 (ω.injective he)
  choose s hs1 hs2 using key
  refine ⟨s, hs1, fun l hl ω => ?_⟩
  obtain ⟨-, rfl⟩ := mem_dSequences.1 hl
  simp only [cylinder, upperEvent, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset, ← hs2 ω l hl]
  exact and_comm

/-- The event that `A` is an upper set is the disjoint union of the cylinders of the d-sequences
that enumerate `A`. -/
theorem sum_upperEvent (f : StrictUtility X → ℝ) (A : Finset X) :
    ∑ ω ∈ upperEvent A, f ω = ∑ l ∈ dSequences A, ∑ ω ∈ cylinder l, f ω := by
  obtain ⟨s, hs1, hs2⟩ := exists_sorting A
  rw [← Finset.sum_fiberwise_of_maps_to (g := s) (t := dSequences A) fun ω _ => hs1 ω]
  refine Finset.sum_congr rfl fun l hl => Finset.sum_congr ?_ fun _ _ => rfl
  ext ω
  rw [Finset.mem_filter, hs2 l hl]

/-- `M_{x,A}` is the disjoint union of the cylinders of the d-sequences that enumerate `A` and then
have `x` (p. 99, the idea behind (7.2)). -/
theorem sum_rankedAfter (f : StrictUtility X → ℝ) {x : X} {A : Finset X} (hx : x ∉ A) :
    ∑ ω ∈ rankedAfter x A, f ω = ∑ l ∈ dSequences A, ∑ ω ∈ cylinder (x :: l), f ω := by
  obtain ⟨s, hs1, hs2⟩ := exists_sorting A
  rw [← Finset.sum_fiberwise_of_maps_to (g := s) (t := dSequences A) fun ω _ => hs1 ω]
  refine Finset.sum_congr rfl fun l hl => Finset.sum_congr ?_ fun _ _ => rfl
  obtain ⟨-, hlA⟩ := mem_dSequences.1 hl
  have hxl : x ∉ l := fun h => hx (hlA ▸ List.mem_toFinset.2 h)
  ext ω
  rw [Finset.mem_filter, mem_cylinder_cons hxl, hs2 l hl, mem_rankedAfter_iff, hlA]
  refine and_congr_right fun h => ⟨fun h2 => ⟨?_, h2⟩, fun h2 => h2.2⟩
  simp only [upperEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  intro a ha b hb
  rw [← h, mem_strictlyAbove] at ha hb
  exact lt_of_le_of_lt (not_lt.1 hb) ha

/-- **Equation (7.5)** (p. 100): a nonempty `A` is an upper set iff some `x ∈ A` has exactly the
rest of `A` above it. -/
theorem sum_upperEvent_eq_sum_rankedAfter (f : StrictUtility X → ℝ) {A : Finset X}
    (hA : A.Nonempty) :
    ∑ ω ∈ upperEvent A, f ω = ∑ x ∈ A, ∑ ω ∈ rankedAfter x (A \ {x}), f ω := by
  have h : ∀ x ∈ A, ∑ ω ∈ rankedAfter x (A \ {x}), f ω =
      ∑ ω ∈ upperEvent A, if strictlyAbove ω x = A \ {x} then f ω else 0 := by
    intro x hx
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ω
    rw [mem_rankedAfter_iff, Finset.mem_filter]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    simp only [upperEvent, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a ha b hb
    have h1 : ∀ y, ω x < ω y ↔ y ∈ A ∧ y ≠ x := fun y => by
      rw [← mem_strictlyAbove, h, Finset.mem_sdiff, Finset.mem_singleton]
    have h2 : ω b < ω x := lt_of_le_of_ne (not_lt.1 fun hlt => hb ((h1 b).1 hlt).1) fun he =>
      hb (ω.injective he ▸ hx)
    rcases eq_or_ne a x with rfl | hax
    · exact h2
    · exact h2.trans ((h1 a).2 ⟨ha, hax⟩)
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω hω => ?_
  simp only [upperEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hω
  obtain ⟨x, hx, hmin⟩ := A.exists_min_image ω hA
  have habove : strictlyAbove ω x = A \ {x} := by
    ext y
    rw [mem_strictlyAbove, Finset.mem_sdiff, Finset.mem_singleton]
    refine ⟨fun hy => ⟨?_, fun he => lt_irrefl _ (he ▸ hy)⟩, fun hy =>
      lt_of_le_of_ne (hmin y hy.1) fun he => hy.2 (ω.injective he).symm⟩
    by_contra hyA
    exact lt_asymm hy (hω x hx y hyA)
  rw [Finset.sum_eq_single_of_mem x hx, ite_eq_left habove]
  intro z hz hzx
  refine ite_eq_right fun hz' => ?_
  have h1 : x ∈ strictlyAbove ω z := by
    rw [hz', Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨hx, hzx.symm⟩
  exact absurd (mem_strictlyAbove.1 h1) (not_lt.2 (hmin z hz))

omit [DecidableEq X] in
/-- The upper contour set never contains the point itself. -/
theorem notMem_strictlyAbove (ω : StrictUtility X) (x : X) : x ∉ strictlyAbove ω x := fun h =>
  lt_irrefl _ (mem_strictlyAbove.1 h)

/-- The successive-choice weights form a distribution over strict preferences. -/
theorem pathDistribution_isPreferenceDistribution {q : X → Finset X → ℝ}
    (hq0 : ∀ A : Finset X, ∀ x ∈ Aᶜ, 0 ≤ q x A)
    (hq : ∀ A : Finset X, A ≠ Finset.univ → ∑ x ∈ Aᶜ, q x A = 1) :
    IsPreferenceDistribution (pathDistribution q) := by
  refine ⟨fun ω => Finset.prod_nonneg fun x _ =>
    hq0 _ x (Finset.mem_compl.2 (notMem_strictlyAbove ω x)), ?_⟩
  have h := sum_cylinder_pathDistribution hq _ [] List.nodup_nil rfl
  simpa [cylinder, pathWeight] using h

/-- For the successive-choice distribution, the probability of `M_{x,A}` is the probability that `A`
is an upper set times the conditional probability of `x`. -/
theorem sum_rankedAfter_pathDistribution {q : X → Finset X → ℝ}
    (hq : ∀ A : Finset X, A ≠ Finset.univ → ∑ x ∈ Aᶜ, q x A = 1) {x : X} {A : Finset X}
    (hx : x ∉ A) : ∑ ω ∈ rankedAfter x A, pathDistribution q ω =
      (∑ ω ∈ upperEvent A, pathDistribution q ω) * q x A := by
  rw [sum_rankedAfter _ hx, sum_upperEvent, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl => ?_
  obtain ⟨hn, hlA⟩ := mem_dSequences.1 hl
  have hxl : x ∉ l := fun h => hx (hlA ▸ List.mem_toFinset.2 h)
  rw [sum_cylinder_pathDistribution hq _ _ (List.nodup_cons.2 ⟨hxl, hn⟩) rfl,
    sum_cylinder_pathDistribution hq _ _ hn rfl, pathWeight, hlA]

/-- **Distributions with prescribed values of the `M_{x,A}`.** Let `K x A` satisfy the
conservation law of Lemma 7.4 (II), with `∑ₓ K x ∅ = 1`, and let `q` be conditional probabilities
with `K x A = (∑_{y ∉ A} K y A) q x A`. Then the successive-choice distribution gives `M_{x,A}` the
probability `K x A`, and it gives the upper sets `A ≠ X` the probabilities `∑_{y ∉ A} K y A`. -/
theorem pathDistribution_flow {K q : X → Finset X → ℝ}
    (hq : ∀ A : Finset X, A ≠ Finset.univ → ∑ x ∈ Aᶜ, q x A = 1)
    (hKq : ∀ A : Finset X, ∀ x ∈ Aᶜ, K x A = (∑ y ∈ Aᶜ, K y A) * q x A)
    (h0 : ∑ x, K x ∅ = 1)
    (hcons : ∀ A : Finset X, A.Nonempty → A ≠ Finset.univ →
      ∑ x ∈ Aᶜ, K x A = ∑ x ∈ A, K x (A \ {x})) (A : Finset X) (hA : A ≠ Finset.univ) :
    ∑ ω ∈ upperEvent A, pathDistribution q ω = ∑ x ∈ Aᶜ, K x A ∧
      ∀ x ∈ Aᶜ, ∑ ω ∈ rankedAfter x A, pathDistribution q ω = K x A := by
  induction A using Finset.strongInduction with
  | H A ih =>
    have h1 : ∑ ω ∈ upperEvent A, pathDistribution q ω = ∑ x ∈ Aᶜ, K x A := by
      rcases A.eq_empty_or_nonempty with rfl | hne
      · rw [Finset.compl_empty, h0]
        have h := sum_cylinder_pathDistribution hq _ [] List.nodup_nil rfl
        simpa [cylinder, upperEvent, pathWeight] using h
      · rw [sum_upperEvent_eq_sum_rankedAfter _ hne, hcons A hne hA]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hss : A \ {x} ⊂ A := by
          rw [Finset.sdiff_singleton_eq_erase]
          exact Finset.erase_ssubset hx
        have hnu : A \ {x} ≠ Finset.univ := fun h => by
          have := h ▸ Finset.mem_univ x
          simp at this
        exact (ih _ hss hnu).2 x (by simp)
    exact ⟨h1, fun x hx => by
      rw [sum_rankedAfter_pathDistribution hq (Finset.mem_compl.1 hx), h1, ← hKq A x hx]⟩

/-! ### Falmagne's construction -/

/-- The conditional probability of `x` after the set `A` in (7.4), p. 100: `K_{x,A}` divided by the
sum of the `K_{y,A}`. If that sum is zero, `A` has probability zero as an upper set and the value is
immaterial; it is set to the uniform one. -/
noncomputable def falmagneStep (P : Finset X → X → ℝ) (x : X) (A : Finset X) : ℝ :=
  if ∑ y ∈ Aᶜ, blockMarschak P y A = 0 then (Aᶜ.card : ℝ)⁻¹
  else blockMarschak P x A / ∑ y ∈ Aᶜ, blockMarschak P y A

/-- The conditional probabilities of the next element sum to one. -/
theorem sum_falmagneStep (P : Finset X → X → ℝ) {A : Finset X} (hA : A ≠ Finset.univ) :
    ∑ x ∈ Aᶜ, falmagneStep P x A = 1 := by
  have hne : Aᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
    exact hA
  unfold falmagneStep
  split_ifs with h
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hne))
  · rw [← Finset.sum_div, div_self h]

/-- The conditional probabilities are nonnegative if the Block-Marschak polynomials are. -/
theorem falmagneStep_nonneg {P : Finset X → X → ℝ}
    (hK : ∀ A : Finset X, ∀ x ∈ Aᶜ, 0 ≤ blockMarschak P x A) (A : Finset X) (x : X) (hx : x ∈ Aᶜ) :
    0 ≤ falmagneStep P x A := by
  unfold falmagneStep
  split_ifs with h
  · exact inv_nonneg.2 (Nat.cast_nonneg _)
  · exact div_nonneg (hK A x hx) (Finset.sum_nonneg fun y hy => hK A y hy)

/-- The defining relation of the conditional probabilities. -/
theorem blockMarschak_eq_mul_falmagneStep {P : Finset X → X → ℝ}
    (hK : ∀ A : Finset X, ∀ x ∈ Aᶜ, 0 ≤ blockMarschak P x A) (A : Finset X) (x : X) (hx : x ∈ Aᶜ) :
    blockMarschak P x A = (∑ y ∈ Aᶜ, blockMarschak P y A) * falmagneStep P x A := by
  unfold falmagneStep
  split_ifs with h
  · rw [h, zero_mul]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y hy => hK A y hy).1 h x hx
  · rw [mul_div_cancel₀ _ h]

/-- **Falmagne's distribution** (pp. 99-101): the distribution `ν` constructed in the proof of
Theorem 7.2. -/
noncomputable def falmagneDistribution (P : Finset X → X → ℝ) : StrictUtility X → ℝ :=
  pathDistribution (falmagneStep P)

/-- The values of Falmagne's distribution: `ν(M_{x,A}) = K_{x,A}`, and `∑_{y ∉ A} K_{y,A}` is the
probability that `A` is an upper set. -/
theorem falmagneDistribution_flow [Nonempty X] (C : ChoiceProbabilities X)
    (hK : ∀ A : Finset X, ∀ x ∈ Aᶜ, 0 ≤ blockMarschak C.P x A) (A : Finset X)
    (hA : A ≠ Finset.univ) :
    ∑ ω ∈ upperEvent A, falmagneDistribution C.P ω = ∑ x ∈ Aᶜ, blockMarschak C.P x A ∧
      ∀ x ∈ Aᶜ, ∑ ω ∈ rankedAfter x A, falmagneDistribution C.P ω = blockMarschak C.P x A :=
  pathDistribution_flow (fun _ h => sum_falmagneStep C.P h) (blockMarschak_eq_mul_falmagneStep hK)
    (by simpa using (lemma_7_4_II_empty C).1) (fun _ h h' => lemma_7_4_II C h h') A hA

/-- **Theorem 7.2, (III) ⇒ (I)** (Falmagne; Chambers-Echenique, pp. 99-101): if the Block-Marschak
polynomials are nonnegative, Falmagne's distribution rationalizes the system. -/
theorem theorem_7_2_III_I [Nonempty X] (C : ChoiceProbabilities X)
    (hK : ∀ A : Finset X, ∀ x ∈ Aᶜ, 0 ≤ blockMarschak C.P x A) :
    Rationalizes Set.univ C.P (falmagneDistribution C.P) := by
  have hd : IsPreferenceDistribution (falmagneDistribution C.P) :=
    pathDistribution_isPreferenceDistribution (falmagneStep_nonneg hK)
      fun _ h => sum_falmagneStep C.P h
  refine (proposition_7_3 C hd).2 fun A x hx => ?_
  have hA : A ≠ Finset.univ := fun h => by simp [h] at hx
  exact ((falmagneDistribution_flow C hK A hA).2 x hx).symm

/-- **Equation (7.2)** (p. 99): the cylinders of the d-sequences that enumerate `A` and then have
`x` have total probability `K_{x,A}`. -/
theorem equation_7_2 [Nonempty X] (C : ChoiceProbabilities X)
    (hK : ∀ A : Finset X, ∀ x ∈ Aᶜ, 0 ≤ blockMarschak C.P x A) (A : Finset X) (x : X)
    (hx : x ∈ Aᶜ) : ∑ l ∈ dSequences A, ∑ ω ∈ cylinder (x :: l), falmagneDistribution C.P ω =
      blockMarschak C.P x A := by
  have hA : A ≠ Finset.univ := fun h => by simp [h] at hx
  rw [← sum_rankedAfter _ (Finset.mem_compl.1 hx)]
  exact (falmagneDistribution_flow C hK A hA).2 x hx

/-- **Equation (7.3)** (p. 99): the probability of a cylinder is the sum of the probabilities of its
one-step extensions. It holds for every distribution. -/
theorem equation_7_3 (ν : StrictUtility X → ℝ) {l : List X} (hl : l.toFinset ≠ Finset.univ) :
    ∑ x ∈ l.toFinsetᶜ, ∑ ω ∈ cylinder (x :: l), ν ω = ∑ ω ∈ cylinder l, ν ω := by
  refine (sum_cylinder_eq_sum_cons ν ?_).symm
  rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
  exact hl

/-- **Equations (7.5)-(7.7)** (p. 100): for `A` nonempty and different from `X` the cylinders of the
d-sequences that enumerate `A` have total probability
`∑_{x ∈ A} K_{x, A \ {x}} = ∑_{x ∉ A} K_{x,A}`. -/
theorem equation_7_5_to_7_7 [Nonempty X] (C : ChoiceProbabilities X)
    (hK : ∀ A : Finset X, ∀ x ∈ Aᶜ, 0 ≤ blockMarschak C.P x A) {A : Finset X} (hA : A.Nonempty)
    (hA' : A ≠ Finset.univ) :
    ∑ l ∈ dSequences A, ∑ ω ∈ cylinder l, falmagneDistribution C.P ω =
        ∑ x ∈ A, blockMarschak C.P x (A \ {x}) ∧
      ∑ x ∈ A, blockMarschak C.P x (A \ {x}) = ∑ x ∈ Aᶜ, blockMarschak C.P x A := by
  have h := lemma_7_4_II C hA hA'
  rw [← sum_upperEvent, (falmagneDistribution_flow C hK A hA').1, h]
  exact ⟨rfl, rfl⟩

/-- **Equation (7.4)** (p. 100): the recursive definition of the probabilities of cylinders, with
the convention of the book that the value is zero if the denominator is zero. -/
theorem equation_7_4 [Nonempty X] (C : ChoiceProbabilities X)
    (hK : ∀ A : Finset X, ∀ x ∈ Aᶜ, 0 ≤ blockMarschak C.P x A) {l : List X} (hl : l.Nodup) {x : X}
    (hx : x ∉ l) :
    ∑ ω ∈ cylinder (x :: l), falmagneDistribution C.P ω =
      if ∑ l' ∈ dSequences l.toFinset, ∑ ω ∈ cylinder l', falmagneDistribution C.P ω = 0 then 0
      else (∑ ω ∈ cylinder l, falmagneDistribution C.P ω) * blockMarschak C.P x l.toFinset /
        ∑ l' ∈ dSequences l.toFinset, ∑ ω ∈ cylinder l', falmagneDistribution C.P ω := by
  have hxc : x ∈ l.toFinsetᶜ := by simpa using hx
  have hA : l.toFinset ≠ Finset.univ := fun h => by simp [h] at hxc
  have hq : ∀ A : Finset X, A ≠ Finset.univ → ∑ x ∈ Aᶜ, falmagneStep C.P x A = 1 :=
    fun _ h => sum_falmagneStep C.P h
  have hd := pathDistribution_isPreferenceDistribution (falmagneStep_nonneg hK) hq
  have hsum : ∑ l' ∈ dSequences l.toFinset, ∑ ω ∈ cylinder l', falmagneDistribution C.P ω =
      ∑ y ∈ l.toFinsetᶜ, blockMarschak C.P y l.toFinset := by
    rw [← sum_upperEvent, (falmagneDistribution_flow C hK _ hA).1]
  have hstep : ∑ ω ∈ cylinder (x :: l), falmagneDistribution C.P ω =
      (∑ ω ∈ cylinder l, falmagneDistribution C.P ω) * falmagneStep C.P x l.toFinset := by
    unfold falmagneDistribution
    rw [sum_cylinder_pathDistribution hq _ _ (List.nodup_cons.2 ⟨hx, hl⟩) rfl,
      sum_cylinder_pathDistribution hq _ _ hl rfl, pathWeight]
  split_ifs with h
  · have h2 : ∑ ω ∈ cylinder l, falmagneDistribution C.P ω = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l' _ => Finset.sum_nonneg fun ω _ => hd.1 ω).1 h l
        (mem_dSequences.2 ⟨hl, rfl⟩)
    rw [hstep, h2, zero_mul]
  · rw [hstep, hsum, falmagneStep, ite_eq_right (hsum ▸ h), mul_div_assoc]

end CE.StochasticChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The axiom of revealed stochastic preference

Chambers and Echenique, *Revealed Preference Theory*, §7.1, pp. 97 and 101-103: Theorem 7.2 of
McFadden and Richter and of Falmagne, the steps (7.8)-(7.10) of its proof, Remark 7.5 on arbitrary
families of budgets, the finite system of linear inequalities that decides the axiom, and an example
of a regular system of choice probabilities that is not rationalizable.

All results on the axiom are proved for an arbitrary family `B` of budgets.
-/

namespace CE.StochasticChoice

variable {X : Type*} [Fintype X] [DecidableEq X]

open Classical in
/-- The matrix `W` (p. 101): the entry for the pair `(A, x)` and the preference `π` is one if `x` is
best in `A`, and zero otherwise. Rows with `A ∉ B` or `x ∉ A` are zero. -/
noncomputable def choiceMatrix (B : Set (Finset X)) (r : Finset X × X) (ω : StrictUtility X) : ℝ :=
  if (r.1 ∈ B ∧ r.2 ∈ r.1) ∧ ∀ y ∈ r.1, ω y ≤ ω r.2 then 1 else 0

open Classical in
/-- The vector `p` (p. 102) of the observed choice probabilities, with zeros for `A ∉ B` or
`x ∉ A`. -/
noncomputable def choiceVector (B : Set (Finset X)) (P : Finset X → X → ℝ) (r : Finset X × X) : ℝ :=
  if r.1 ∈ B ∧ r.2 ∈ r.1 then P r.1 r.2 else 0

/-- **The finite linear system** `p = W · ν`, `ν ≥ 0`, `ν · (1, …, 1) = 1` (p. 102): it is solvable
iff the data are rationalizable. -/
theorem rationalizes_iff_linear_system (B : Set (Finset X)) (P : Finset X → X → ℝ)
    (ν : StrictUtility X → ℝ) :
    Rationalizes B P ν ↔ (∀ ω, 0 ≤ ν ω) ∧ ν ⬝ᵥ (fun _ => 1) = 1 ∧
      ∀ r, choiceMatrix B r ⬝ᵥ ν = choiceVector B P r := by
  have h1 : ν ⬝ᵥ (fun _ => (1 : ℝ)) = ∑ ω, ν ω := by simp [dotProduct]
  have h2 : ∀ A ∈ B, ∀ x ∈ A, choiceMatrix B (A, x) ⬝ᵥ ν =
      ∑ ω : StrictUtility X with ∀ y ∈ A, ω y ≤ ω x, ν ω := by
    intro A hA x hx
    simp only [dotProduct, choiceMatrix, hA, hx, true_and, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
  rw [Rationalizes, IsPreferenceDistribution, h1, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, fun h A hA x hx => ?_⟩
  · rintro h ⟨A, x⟩
    by_cases hr : A ∈ B ∧ x ∈ A
    · rw [h2 A hr.1 x hr.2, choiceVector, ite_eq_left hr, h A hr.1 x hr.2]
    · rw [choiceVector, ite_eq_right hr]
      refine Finset.sum_eq_zero fun ω _ => ?_
      rw [choiceMatrix, ite_eq_right fun h => hr h.1, zero_mul]
  · rw [← h2 A hA x hx, h (A, x), choiceVector, ite_eq_left ⟨hA, hx⟩]

/-- **Equations (7.8)-(7.9)** (p. 102): by Farkas' lemma the data are not rationalizable iff there
are a vector `η` and a scalar `θ` with `η · W + θ (1, …, 1) ≤ 0` and `η · p + θ > 0`. -/
theorem equation_7_8_7_9 {B : Set (Finset X)} (D : BudgetData X B) :
    ¬ D.Rationalizable ↔ ∃ (η : Finset X × X → ℝ) (θ : ℝ),
      (∀ ω, ∑ r, η r * choiceMatrix B r ω + θ ≤ 0) ∧
        0 < ∑ r, η r * choiceVector B D.P r + θ := by
  have h := CE.Foundations.farkas_equations (K := ℝ)
    (fun (i : (Finset X × X) ⊕ Unit) (ω : StrictUtility X) =>
      Sum.elim (fun r => choiceMatrix B r ω) (fun _ => 1) i)
    (Sum.elim (choiceVector B D.P) fun _ => 1)
  have h1 : D.Rationalizable ↔ ∃ ν : StrictUtility X → ℝ, (∀ ω, 0 ≤ ν ω) ∧
      ∀ i : (Finset X × X) ⊕ Unit, (fun ω => Sum.elim (fun r => choiceMatrix B r ω)
        (fun _ => (1 : ℝ)) i) ⬝ᵥ ν = Sum.elim (choiceVector B D.P) (fun _ => 1) i := by
    refine exists_congr fun ν => ?_
    rw [rationalizes_iff_linear_system, Sum.forall]
    refine and_congr_right fun _ => ?_
    rw [and_comm]
    refine and_congr Iff.rfl ⟨fun h _ => ?_, fun h => ?_⟩
    · rw [dotProduct_comm]
      exact h
    · rw [dotProduct_comm]
      exact h ()
  rw [h1, h]
  push Not
  constructor
  · rintro ⟨y, hy, hlt⟩
    refine ⟨fun r => -y (Sum.inl r), -y (Sum.inr ()), fun ω => ?_, ?_⟩
    · have := hy ω
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
        Finset.sum_singleton, mul_one] at this
      simp only [neg_mul, Finset.sum_neg_distrib]
      change 0 ≤ _ + y (Sum.inr ()) at this
      linarith
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
        Finset.sum_singleton, mul_one] at hlt
      simp only [neg_mul, Finset.sum_neg_distrib]
      change _ + y (Sum.inr ()) < 0 at hlt
      linarith
  · rintro ⟨η, θ, hη, hpos⟩
    refine ⟨Sum.elim (fun r => -η r) fun _ => -θ, fun ω => ?_, ?_⟩
    · have := hη ω
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
        Finset.sum_singleton, mul_one, neg_mul, Finset.sum_neg_distrib]
      linarith
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
        Finset.sum_singleton, mul_one, neg_mul, Finset.sum_neg_distrib]
      linarith

/-- **Equation (7.10)** (pp. 102-103): a scalar `θ` that solves (7.8)-(7.9) together with `η` exists
iff `η · W^π < η · p` for every `π`; one may take `θ = - max_π η · W^π`. -/
theorem equation_7_10 (B : Set (Finset X)) (P : Finset X → X → ℝ) (η : Finset X × X → ℝ) :
    (∃ θ : ℝ, (∀ ω, ∑ r, η r * choiceMatrix B r ω + θ ≤ 0) ∧
        0 < ∑ r, η r * choiceVector B P r + θ) ↔
      ∀ ω, ∑ r, η r * choiceMatrix B r ω < ∑ r, η r * choiceVector B P r := by
  constructor
  · rintro ⟨θ, h1, h2⟩ ω
    linarith [h1 ω]
  · intro h
    obtain ⟨ρ, -, hρ⟩ := Finset.univ.exists_max_image
      (fun ω : StrictUtility X => ∑ r, η r * choiceMatrix B r ω)
      (Finset.univ_nonempty_iff.2 strictUtility_nonempty)
    exact ⟨-∑ r, η r * choiceMatrix B r ρ, fun ω => by linarith [hρ ω (Finset.mem_univ _)],
      by linarith [h ρ]⟩

open Classical in
/-- Adding a constant `c A` to all weights of the budget `A` adds the same number to both sides of
(7.10), since the indicators and the probabilities both sum to one over `A` (p. 103). -/
theorem sum_add_budget_constant {B : Set (Finset X)} (D : BudgetData X B) (η : Finset X × X → ℝ)
    (c : Finset X → ℝ) (ω : StrictUtility X) :
    ∑ r : Finset X × X, (η r + c r.1) * choiceMatrix B r ω = ∑ r, η r * choiceMatrix B r ω +
        ∑ A : Finset X, (if A ∈ B ∧ A.Nonempty then c A else 0) ∧
      ∑ r : Finset X × X, (η r + c r.1) * choiceVector B D.P r = ∑ r, η r * choiceVector B D.P r +
        ∑ A : Finset X, (if A ∈ B ∧ A.Nonempty then c A else 0) := by
  have key : ∀ f : Finset X × X → ℝ,
      (∀ A, ∑ x, f (A, x) = if A ∈ B ∧ A.Nonempty then 1 else 0) →
      ∑ r : Finset X × X, (η r + c r.1) * f r = ∑ r, η r * f r +
        ∑ A : Finset X, (if A ∈ B ∧ A.Nonempty then c A else 0) := by
    intro f hf
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [← Finset.mul_sum, hf A, mul_ite, mul_one, mul_zero]
  constructor
  · refine key (fun r => choiceMatrix B r ω) fun A => ?_
    split_ifs with hA
    · rw [← sum_best_indicator ω hA.2, ← Finset.sum_filter, ← Finset.sum_filter_add_sum_filter_not
        Finset.univ (· ∈ A)]
      have h0 : ∑ x with x ∉ A, choiceMatrix B (A, x) ω = 0 := Finset.sum_eq_zero fun x hx =>
        ite_eq_right fun h => (Finset.mem_filter.1 hx).2 h.1.2
      rw [h0, add_zero, Finset.filter_univ_mem, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [choiceMatrix, hA.1, hx]
    · refine Finset.sum_eq_zero fun x _ => ite_eq_right fun h => hA ⟨h.1.1, x, h.1.2⟩
  · refine key (choiceVector B D.P) fun A => ?_
    split_ifs with hA
    · rw [← D.sum_eq_one A hA.1 hA.2]
      simp only [choiceVector, hA.1, true_and]
      rw [← Finset.sum_filter, Finset.filter_univ_mem]
    · refine Finset.sum_eq_zero fun x _ => ite_eq_right fun h => hA ⟨h.1, x, h.2⟩

/-- **Removing a negative weight** (p. 103): if `η` satisfies (7.10) and `η(x̂, Â) < 0`, then
subtracting `η(x̂, Â)` from all the weights of `Â` gives weights `η' ≥ η` that satisfy (7.10) and
have `η'(x̂, Â) = 0`. -/
theorem claim_7_1_remove_negative {B : Set (Finset X)} (D : BudgetData X B)
    {η : Finset X × X → ℝ}
    (h : ∀ ω, ∑ r, η r * choiceMatrix B r ω < ∑ r, η r * choiceVector B D.P r)
    {A₀ : Finset X} {x₀ : X} (hneg : η (A₀, x₀) < 0) :
    ∃ η' : Finset X × X → ℝ, (∀ ω, ∑ r, η' r * choiceMatrix B r ω <
        ∑ r, η' r * choiceVector B D.P r) ∧ (∀ r, η r ≤ η' r) ∧ η' (A₀, x₀) = 0 := by
  classical
  refine ⟨fun r => η r + (if r.1 = A₀ then -η (A₀, x₀) else 0), fun ω => ?_, fun r => ?_, ?_⟩
  · have := sum_add_budget_constant D η (fun A => if A = A₀ then -η (A₀, x₀) else 0) ω
    rw [this.1, this.2]
    exact add_lt_add_left (h ω) _
  · dsimp only
    split_ifs <;> linarith
  · simp

/-- **Natural weights** (pp. 102-103): if (7.10) has a real solution, then it has one in natural
numbers. -/
theorem claim_7_1_natural_weights {B : Set (Finset X)} (D : BudgetData X B)
    {η : Finset X × X → ℝ}
    (h : ∀ ω, ∑ r, η r * choiceMatrix B r ω < ∑ r, η r * choiceVector B D.P r) :
    ∃ m : Finset X × X → ℕ, ∀ ω, ∑ r, (m r : ℝ) * choiceMatrix B r ω <
      ∑ r, (m r : ℝ) * choiceVector B D.P r := by
  classical
  have hW : ∀ r ω, 0 ≤ choiceMatrix B r ω := fun r ω => by
    unfold choiceMatrix
    split_ifs <;> norm_num
  have hV : ∀ r, 0 ≤ choiceVector B D.P r := fun r => by
    unfold choiceVector
    split_ifs with hr
    · exact D.nonneg _ hr.1 _ hr.2
    · exact le_rfl
  let ζ : Finset X × X → ℝ := fun r => η r + ∑ x, |η (r.1, x)|
  have hζ0 : ∀ r, 0 ≤ ζ r := by
    rintro ⟨A, x⟩
    have h1 : |η (A, x)| ≤ ∑ y, |η (A, y)| :=
      Finset.single_le_sum (f := fun y => |η (A, y)|) (fun y _ => abs_nonneg _) (Finset.mem_univ x)
    have h2 := neg_abs_le (η (A, x))
    simp only [ζ]
    linarith
  have hζ : ∀ ω, ∑ r, ζ r * choiceMatrix B r ω < ∑ r, ζ r * choiceVector B D.P r := by
    intro ω
    have := sum_add_budget_constant D η (fun A => ∑ x, |η (A, x)|) ω
    simp only [ζ]
    rw [this.1, this.2]
    exact add_lt_add_left (h ω) _
  obtain ⟨ρ, -, hρ⟩ := Finset.univ.exists_max_image
    (fun ω : StrictUtility X => ∑ r, ζ r * choiceMatrix B r ω)
    (Finset.univ_nonempty_iff.2 strictUtility_nonempty)
  obtain ⟨n, hn⟩ := exists_nat_gt ((∑ r, choiceVector B D.P r) /
    (∑ r, ζ r * choiceVector B D.P r - ∑ r, ζ r * choiceMatrix B r ρ))
  rw [div_lt_iff₀ (sub_pos.2 (hζ ρ))] at hn
  refine ⟨fun r => ⌊(n : ℝ) * ζ r⌋₊, fun ω => ?_⟩
  have h1 : ∑ r, (⌊(n : ℝ) * ζ r⌋₊ : ℝ) * choiceMatrix B r ω ≤
      n * ∑ r, ζ r * choiceMatrix B r ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hζ0 r))) (hW r ω)
  have h2 : n * ∑ r, ζ r * choiceVector B D.P r - ∑ r, choiceVector B D.P r ≤
      ∑ r, (⌊(n : ℝ) * ζ r⌋₊ : ℝ) * choiceVector B D.P r := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    have h3 := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one ((n : ℝ) * ζ r)).le (hV r)
    linarith
  have h4 : (n : ℝ) * ∑ r, ζ r * choiceMatrix B r ω ≤ n * ∑ r, ζ r * choiceMatrix B r ρ :=
    mul_le_mul_of_nonneg_left (hρ ω (Finset.mem_univ _)) (Nat.cast_nonneg n)
  rw [mul_sub] at hn
  linarith

/-- **(I) ⇒ (II) for a family of budgets** (p. 101): rationalizable data satisfy the axiom of
revealed stochastic preference, since an average is at most the maximum. -/
theorem revealedStochasticPreference_of_rationalizable {B : Set (Finset X)} {D : BudgetData X B}
    (h : D.Rationalizable) : RevealedStochasticPreference B D.P := by
  obtain ⟨ν, hν, hP⟩ := h
  intro n x A hA
  let c : StrictUtility X → ℝ := fun ω => ∑ i, if ∀ y ∈ A i, ω y ≤ ω (x i) then (1 : ℝ) else 0
  obtain ⟨ρ, -, hρ⟩ := Finset.univ.exists_max_image c
    (Finset.univ_nonempty_iff.2 strictUtility_nonempty)
  refine (Finset.le_sup'_iff _).2 ⟨ρ, Finset.mem_univ _, ?_⟩
  calc ∑ i, D.P (A i) (x i) = ∑ ω, ν ω * c ω := by
        simp only [c, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hP _ (hA i).1 _ (hA i).2, Finset.sum_filter]
        exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
    _ ≤ ∑ ω, ν ω * c ρ :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hρ ω (Finset.mem_univ _)) (hν.1 ω)
    _ = c ρ := by rw [← Finset.sum_mul, hν.2, one_mul]

/-- **A violation of the axiom from natural weights** (p. 102): natural weights that solve (7.10)
list a sequence of pairs that violates the axiom. -/
theorem claim_7_1_violation {B : Set (Finset X)} {P : Finset X → X → ℝ} {m : Finset X × X → ℕ}
    (h : ∀ ω, ∑ r, (m r : ℝ) * choiceMatrix B r ω < ∑ r, (m r : ℝ) * choiceVector B P r) :
    ¬ RevealedStochasticPreference B P := by
  classical
  intro hax
  let k : Finset X × X → ℕ := fun r => if r.1 ∈ B ∧ r.2 ∈ r.1 then m r else 0
  have hk : ∀ i : Σ r, Fin (k r), i.1.1 ∈ B ∧ i.1.2 ∈ i.1.1 := by
    rintro ⟨r, j⟩
    by_contra hr
    have : k r = 0 := ite_eq_right hr
    exact absurd j.isLt (by omega)
  obtain ⟨ω, hω⟩ := hax.exists_preference (fun i : Σ r, Fin (k r) => i.1.2)
    (fun i => i.1.1) hk
  have hsum : ∀ f : Finset X × X → ℝ, ∑ i : Σ r, Fin (k r), f i.1 = ∑ r, (k r : ℝ) * f r := by
    intro f
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun r _ => by simp
  rw [hsum fun r => P r.1 r.2, hsum fun r => if ∀ y ∈ r.1, ω y ≤ ω r.2 then (1 : ℝ) else 0] at hω
  have h1 : ∑ r, (k r : ℝ) * P r.1 r.2 = ∑ r, (m r : ℝ) * choiceVector B P r :=
    Finset.sum_congr rfl fun r _ => by
      by_cases hr : r.1 ∈ B ∧ r.2 ∈ r.1 <;> simp [k, choiceVector, hr]
  have h2 : ∑ r, (k r : ℝ) * (if ∀ y ∈ r.1, ω y ≤ ω r.2 then (1 : ℝ) else 0) =
      ∑ r, (m r : ℝ) * choiceMatrix B r ω := Finset.sum_congr rfl fun r _ => by
    by_cases hr : r.1 ∈ B ∧ r.2 ∈ r.1 <;> simp [k, choiceMatrix, hr]
  rw [h1, h2] at hω
  exact absurd (h ω) (not_lt.2 hω)

/-- **Remark 7.5** (Chambers-Echenique, p. 103): for an arbitrary family `B` of observed budgets the
axiom of revealed stochastic preference is necessary and sufficient for rationalizability. -/
theorem remark_7_5 {B : Set (Finset X)} (D : BudgetData X B) :
    D.Rationalizable ↔ RevealedStochasticPreference B D.P := by
  refine ⟨revealedStochasticPreference_of_rationalizable, fun h => ?_⟩
  by_contra hn
  obtain ⟨η, hη⟩ := (equation_7_8_7_9 D).1 hn
  obtain ⟨m, hm⟩ := claim_7_1_natural_weights D ((equation_7_10 B D.P η).1 hη)
  exact claim_7_1_violation hm h

/-- **The axiom is decided by a finite system of linear inequalities** (p. 97): it holds iff the
system `W ν = p`, `ν ≥ 0`, `ν · (1, …, 1) = 1` in the finitely many unknowns `ν(π)` has a
solution. -/
theorem claim_7_1_axiom_iff_linear_system {B : Set (Finset X)} (D : BudgetData X B) :
    RevealedStochasticPreference B D.P ↔ ∃ ν : StrictUtility X → ℝ, (∀ ω, 0 ≤ ν ω) ∧
      ν ⬝ᵥ (fun _ => 1) = 1 ∧ ∀ r, choiceMatrix B r ⬝ᵥ ν = choiceVector B D.P r := by
  rw [← remark_7_5]
  exact exists_congr fun ν => rationalizes_iff_linear_system B D.P ν

/-- **Theorem 7.2, (I) ⇔ (II)** (McFadden and Richter; Chambers-Echenique, p. 97). -/
theorem theorem_7_2_I_II (C : ChoiceProbabilities X) :
    C.Rationalizable ↔ RevealedStochasticPreference Set.univ C.P :=
  remark_7_5 (C.restrict Set.univ)

/-- **Theorem 7.2, (I) ⇔ (III)** (Falmagne; Chambers-Echenique, p. 97). -/
theorem theorem_7_2_I_III (C : ChoiceProbabilities X) :
    C.Rationalizable ↔ ∀ A : Finset X, ∀ x ∈ Aᶜ, 0 ≤ blockMarschak C.P x A := by
  constructor
  · rintro ⟨ν, hν⟩ A x hx
    rw [(proposition_7_3 C hν.1).1 hν A x hx]
    exact Finset.sum_nonneg fun ω _ => hν.1.1 ω
  · intro hK
    cases isEmpty_or_nonempty X with
    | inl h => exact ⟨_, uniform_isPreferenceDistribution, fun _ _ x => h.elim x⟩
    | inr h => exact ⟨_, theorem_7_2_III_I C hK⟩

/-- **Theorem 7.2** (Chambers-Echenique, p. 97): for a system of choice probabilities on a finite
set the following are equivalent: (I) it is rationalizable; (II) it satisfies the axiom of revealed
stochastic preference; (III) its Block-Marschak polynomials are nonnegative. -/
theorem theorem_7_2 (C : ChoiceProbabilities X) :
    List.TFAE [C.Rationalizable, RevealedStochasticPreference Set.univ C.P,
      ∀ A : Finset X, ∀ x ∈ Aᶜ, 0 ≤ blockMarschak C.P x A] := by
  tfae_have 1 ↔ 2 := theorem_7_2_I_II C
  tfae_have 1 ↔ 3 := theorem_7_2_I_III C
  tfae_finish

/-! ### Regularity does not characterize rationalizability -/

/-- Twice the choice probabilities of the example: on `{0, 1, 2, 3}` pairs are chosen from with
equal probabilities; from three or more alternatives `1` and `2` are chosen with probability one
half each if both are present, and otherwise the two alternatives different from `3` are. -/
def regularExampleWeight (A : Finset (Fin 4)) (x : Fin 4) : ℕ :=
  if x ∉ A then 0
  else if A.card = 1 then 2
  else if A.card = 2 then 1
  else if 1 ∈ A ∧ 2 ∈ A then (if x = 1 ∨ x = 2 then 1 else 0)
  else if x = 3 then 0 else 1

/-- The weights of the example sum to two over every nonempty set. -/
theorem sum_regularExampleWeight :
    ∀ A : Finset (Fin 4), A.Nonempty → ∑ x ∈ A, regularExampleWeight A x = 2 := by decide

/-- A regular system of choice probabilities on four alternatives. -/
noncomputable def regularExample : ChoiceProbabilities (Fin 4) where
  P A x := (regularExampleWeight A x : ℝ) / 2
  nonneg _ _ := by positivity
  eq_zero A x hx := by simp [regularExampleWeight, hx]
  sum_eq_one A hA := by
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_regularExampleWeight A hA]
    norm_num

/-- The weights of the example are monotone. -/
theorem regularExampleWeight_mono : ∀ A B : Finset (Fin 4), A ⊆ B → ∀ x ∈ A,
    regularExampleWeight B x ≤ regularExampleWeight A x := by decide

/-- **Regularity is too weak** (p. 96): a system of choice probabilities on four alternatives is
regular but `K_{0,{1,2}} = -1/2`, so it is not rationalizable. -/
theorem claim_7_1_regular_not_rationalizable :
    regularExample.Regular ∧ blockMarschak regularExample.P 0 {1, 2} = -1 / 2 ∧
      ¬ regularExample.Rationalizable := by
  have hK : blockMarschak regularExample.P 0 {1, 2} = -1 / 2 := by
    have hp : ({1, 2} : Finset (Fin 4)).powerset = {∅, {1}, {2}, {1, 2}} := by decide
    have h0 : regularExampleWeight (∅ : Finset (Fin 4))ᶜ 0 = 0 := by decide
    have h1 : regularExampleWeight ({1} : Finset (Fin 4))ᶜ 0 = 1 := by decide
    have h2 : regularExampleWeight ({2} : Finset (Fin 4))ᶜ 0 = 1 := by decide
    have h3 : regularExampleWeight ({1, 2} : Finset (Fin 4))ᶜ 0 = 1 := by decide
    rw [blockMarschak_eq_sum_powerset, hp, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [regularExample, h0, h1, h2, h3]
    norm_num
  refine ⟨fun A B h x hx => ?_, hK, fun h => ?_⟩
  · have := regularExampleWeight_mono A B h x hx
    simp only [regularExample]
    gcongr
  · have := (theorem_7_2_I_III _).1 h {1, 2} 0 (by decide)
    rw [hK] at this
    norm_num at this

end CE.StochasticChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Luce's model

Chambers and Echenique, *Revealed Preference Theory*, §7.2, pp. 103-104: Luce's independence of
irrelevant alternatives, the Luce model and equation (7.11), the relation `≽*`, the test with the
index `u = P_X`, and Debreu's example of the car and the two buses.

The set `X` of alternatives is arbitrary unless it is stated to be finite. The book lets the index
`u` take values in `ℝ₊`; (7.11) for one-element sets forces `u > 0` (`luce_index_pos`), so there is
no division by zero in a system that conforms to the model.
-/

namespace CE.StochasticChoice

variable {X : Type*}

/-- A system of choice probabilities **conforms to the Luce model with index `u`** (p. 104): `u ≥ 0`
and (7.11) holds, `P_A(y) = u(y) / ∑_{x ∈ A} u(x)`. -/
def LuceIndex (C : ChoiceProbabilities X) (u : X → ℝ) : Prop :=
  (∀ x, 0 ≤ u x) ∧ ∀ A : Finset X, ∀ y ∈ A, C.P A y = u y / ∑ x ∈ A, u x

/-- A system of choice probabilities **conforms to the Luce model** (p. 104). -/
def LuceModel (C : ChoiceProbabilities X) : Prop := ∃ u, LuceIndex C u

/-- **The index of a Luce model is strictly positive**, although only `u ≥ 0` is required. -/
theorem luce_index_pos {C : ChoiceProbabilities X} {u : X → ℝ} (h : LuceIndex C u) (x : X) :
    0 < u x := by
  refine lt_of_le_of_ne (h.1 x) fun h0 => ?_
  have h1 := h.2 {x} x (Finset.mem_singleton_self x)
  have h2 := C.sum_eq_one {x} (Finset.singleton_nonempty x)
  rw [Finset.sum_singleton] at h1 h2
  rw [h2, ← h0, zero_div] at h1
  exact one_ne_zero h1

/-- The Luce system with a given positive index. -/
noncomputable def luceSystem [DecidableEq X] (u : X → ℝ) (hu : ∀ x, 0 < u x) :
    ChoiceProbabilities X where
  P A x := if x ∈ A then u x / ∑ y ∈ A, u y else 0
  nonneg A x := by
    split_ifs
    · exact div_nonneg (hu x).le (Finset.sum_nonneg fun y _ => (hu y).le)
    · exact le_rfl
  eq_zero A x hx := ite_eq_right hx
  sum_eq_one A hA := by
    rw [Finset.sum_congr rfl fun x hx => ite_eq_left hx, ← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun y _ => hu y) hA).ne'

variable [DecidableEq X]

/-- Every positive function is the index of a Luce model. -/
theorem luceSystem_index (u : X → ℝ) (hu : ∀ x, 0 < u x) : LuceIndex (luceSystem u hu) u :=
  ⟨fun x => (hu x).le, fun _ _ hy => ite_eq_left hy⟩

/-- The binary choice probability `q_{x,y} = P_{{x,y}}(x)` (p. 104). -/
def binaryProb (C : ChoiceProbabilities X) (x y : X) : ℝ := C.P {x, y} x

/-- `P_{{x,y}}(y) = q_{y,x}`. -/
theorem binaryProb_swap (C : ChoiceProbabilities X) (x y : X) :
    C.P {x, y} y = binaryProb C y x := by
  rw [binaryProb, Finset.pair_comm]

/-! ### Independence of irrelevant alternatives -/

/-- **LIIA as an equality of ratios** (p. 103): with positive probabilities LIIA says that
`P_A(x) / P_A(y) = P_{{x,y}}(x) / P_{{x,y}}(y)`. -/
theorem claim_7_2_liia_iff_ratio {C : ChoiceProbabilities X}
    (hpos : ∀ A : Finset X, ∀ x ∈ A, 0 < C.P A x) :
    C.LIIA ↔ ∀ A : Finset X, ∀ x ∈ A, ∀ y ∈ A,
      C.P A x / C.P A y = C.P {x, y} x / C.P {x, y} y := by
  refine forall_congr' fun A => forall₂_congr fun x _ => forall₂_congr fun y hy => ?_
  rw [div_eq_div_iff (hpos A y hy).ne' (hpos {x, y} y (by simp)).ne']

/-- **First step to (7.11)** (p. 104): under LIIA `1 = P_A(y) ∑_{x ∈ A} q_{x,y} / q_{y,x}`. -/
theorem claim_7_2_sum_ratio {C : ChoiceProbabilities X} (h : C.LIIA)
    (hpos : ∀ A : Finset X, ∀ x ∈ A, 0 < C.P A x) {A : Finset X} {y : X} (hy : y ∈ A) :
    1 = C.P A y * ∑ x ∈ A, binaryProb C x y / binaryProb C y x := by
  rw [← C.sum_eq_one A ⟨y, hy⟩, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h1 := h A x hx y hy
  rw [binaryProb_swap] at h1
  have h2 : 0 < binaryProb C y x := hpos _ _ (by simp)
  rw [← mul_div_assoc, eq_div_iff h2.ne', h1, mul_comm]
  rfl

/-- **Second step to (7.11)** (p. 104): with `u(x) = q_{x,z} / q_{z,x}` for a fixed `z`,
`q_{x,y} / q_{y,x} = P_{{x,y,z}}(x) / P_{{x,y,z}}(y) = u(x) / u(y)`. -/
theorem claim_7_2_ratio_eq_index {C : ChoiceProbabilities X} (h : C.LIIA)
    (hpos : ∀ A : Finset X, ∀ x ∈ A, 0 < C.P A x) (x y z : X) :
    binaryProb C x y / binaryProb C y x = C.P {x, y, z} x / C.P {x, y, z} y ∧
      C.P {x, y, z} x / C.P {x, y, z} y =
        (binaryProb C x z / binaryProb C z x) / (binaryProb C y z / binaryProb C z y) := by
  have hr := (claim_7_2_liia_iff_ratio hpos).1 h {x, y, z}
  have h1 := hr x (by simp) y (by simp)
  have h2 := hr x (by simp) z (by simp)
  have h3 := hr y (by simp) z (by simp)
  rw [binaryProb_swap] at h1 h2 h3
  refine ⟨h1.symm, ?_⟩
  change _ = binaryProb C x z / binaryProb C z x at h2
  change _ = binaryProb C y z / binaryProb C z y at h3
  rw [← h2, ← h3, div_div_div_cancel_right₀ (hpos _ z (by simp)).ne']

/-- **Equation (7.11)** (Chambers-Echenique, p. 104): if all choice probabilities are positive and
LIIA holds, then the system conforms to the Luce model with index `u(x) = q_{x,z} / q_{z,x}`, for
any fixed `z`. -/
theorem equation_7_11 {C : ChoiceProbabilities X} (h : C.LIIA)
    (hpos : ∀ A : Finset X, ∀ x ∈ A, 0 < C.P A x) (z : X) :
    LuceIndex C fun x => binaryProb C x z / binaryProb C z x := by
  have hq : ∀ x y, 0 < binaryProb C x y := fun x y => hpos _ _ (by simp)
  refine ⟨fun x => (div_pos (hq x z) (hq z x)).le, fun A y hy => ?_⟩
  have h1 := claim_7_2_sum_ratio h hpos hy
  have h2 : ∀ x ∈ A, binaryProb C x y / binaryProb C y x =
      (binaryProb C x z / binaryProb C z x) / (binaryProb C y z / binaryProb C z y) :=
    fun x _ => (claim_7_2_ratio_eq_index h hpos x y z).1.trans
      (claim_7_2_ratio_eq_index h hpos x y z).2
  rw [Finset.sum_congr rfl h2, ← Finset.sum_div] at h1
  have h3 : 0 < binaryProb C y z / binaryProb C z y := div_pos (hq y z) (hq z y)
  have h4 : 0 < ∑ x ∈ A, binaryProb C x z / binaryProb C z x :=
    Finset.sum_pos (fun x _ => div_pos (hq x z) (hq z x)) ⟨y, hy⟩
  rw [eq_div_iff h4.ne']
  rw [← mul_div_assoc, eq_div_iff h3.ne', one_mul] at h1
  exact h1.symm

/-- **The Luce model and LIIA** (pp. 103-104): a system conforms to the Luce model iff it satisfies
LIIA and all choice probabilities are positive. -/
theorem claim_7_2_luce_iff_liia (C : ChoiceProbabilities X) :
    LuceModel C ↔ C.LIIA ∧ ∀ A : Finset X, ∀ x ∈ A, 0 < C.P A x := by
  constructor
  · rintro ⟨u, hu⟩
    have hpos := luce_index_pos hu
    have hs : ∀ A : Finset X, ∀ x ∈ A, 0 < ∑ y ∈ A, u y := fun A x hx =>
      Finset.sum_pos (fun y _ => hpos y) ⟨x, hx⟩
    refine ⟨fun A x hx y hy => ?_, fun A x hx => ?_⟩
    · rw [hu.2 A x hx, hu.2 A y hy, hu.2 {x, y} x (by simp), hu.2 {x, y} y (by simp)]
      ring
    · rw [hu.2 A x hx]
      exact div_pos (hpos x) (hs A x hx)
  · rintro ⟨h, hpos⟩
    cases isEmpty_or_nonempty X with
    | inl he => exact ⟨fun _ => 1, fun _ => zero_le_one, fun _ y => he.elim y⟩
    | inr hne => exact ⟨_, equation_7_11 h hpos hne.some⟩

/-- The system on two alternatives in which `1` is always chosen if it is available. -/
def deterministicPair : ChoiceProbabilities (Fin 2) where
  P A x := if x ∈ A ∧ ∀ y ∈ A, y ≤ x then 1 else 0
  nonneg A x := by split_ifs <;> norm_num
  eq_zero A x hx := ite_eq_right fun h => hx h.1
  sum_eq_one A hA := by
    have h : ∀ A : Finset (Fin 2), A.Nonempty →
        ∑ x ∈ A, (if x ∈ A ∧ ∀ y ∈ A, y ≤ x then 1 else 0 : ℕ) = 1 := by decide
    exact_mod_cast h A hA

/-- **Positivity is needed for (7.11)** (p. 104): a deterministic choice satisfies LIIA but does not
conform to the Luce model. -/
theorem claim_7_2_positivity_needed :
    deterministicPair.LIIA ∧ ¬ LuceModel deterministicPair := by
  constructor
  · have h : ∀ A : Finset (Fin 2), ∀ x ∈ A, ∀ y ∈ A,
        (if x ∈ A ∧ ∀ z ∈ A, z ≤ x then 1 else 0 : ℕ) *
            (if y ∈ ({x, y} : Finset (Fin 2)) ∧ ∀ z ∈ ({x, y} : Finset (Fin 2)), z ≤ y
              then 1 else 0) =
          (if x ∈ ({x, y} : Finset (Fin 2)) ∧ ∀ z ∈ ({x, y} : Finset (Fin 2)), z ≤ x
              then 1 else 0) * (if y ∈ A ∧ ∀ z ∈ A, z ≤ y then 1 else 0) := by decide
    intro A x hx y hy
    have := h A x hx y hy
    simp only [deterministicPair]
    exact_mod_cast this
  · intro h
    have := ((claim_7_2_luce_iff_liia _).1 h).2 {0, 1} 0 (by decide)
    simp [deterministicPair] at this

/-! ### The relation `≽*` and the index -/

/-- The relation `x ≽* y` (p. 104): `x` is chosen from `{x, y}` with probability at least one
half. -/
def StochasticallyPreferred (C : ChoiceProbabilities X) (x y : X) : Prop :=
  1 / 2 ≤ binaryProb C x y

/-- **The index represents `≽*`** (p. 104): in a Luce model `x ≽* y` iff `u(x) ≥ u(y)`. -/
theorem claim_7_2_index_represents {C : ChoiceProbabilities X} {u : X → ℝ}
    (h : LuceIndex C u) : CE.Foundations.Represents u (StochasticallyPreferred C) := by
  intro x y
  have hx := luce_index_pos h x
  have hy := luce_index_pos h y
  rw [StochasticallyPreferred, binaryProb, h.2 _ x (by simp)]
  rcases eq_or_ne x y with rfl | hxy
  · rw [Finset.pair_eq_singleton, Finset.sum_singleton, div_self hx.ne']
    norm_num
  · rw [Finset.sum_pair hxy, div_le_div_iff₀ two_pos (add_pos hx hy)]
    constructor <;> intro h <;> linarith

/-- In a Luce model `≽*` is a preference relation: complete and transitive (p. 104). -/
theorem claim_7_2_preference_relation {C : ChoiceProbabilities X} (h : LuceModel C) :
    CE.Foundations.IsPreference (StochasticallyPreferred C) := by
  obtain ⟨u, hu⟩ := h
  exact (claim_7_2_index_represents hu).isPreference

omit [DecidableEq X] in
/-- **Utility intensities** (p. 104): in a Luce model an alternative with a higher utility has a
higher probability of being chosen, from every set that contains both. -/
theorem claim_7_2_intensity {C : ChoiceProbabilities X} {u : X → ℝ} (h : LuceIndex C u)
    {A : Finset X} {x y : X} (hx : x ∈ A) (hy : y ∈ A) : C.P A y < C.P A x ↔ u y < u x := by
  rw [h.2 A x hx, h.2 A y hy]
  exact div_lt_div_iff_of_pos_right (Finset.sum_pos (fun z _ => luce_index_pos h z) ⟨x, hx⟩)

omit [DecidableEq X] in
/-- The index of a Luce model is unique up to a positive factor. -/
theorem claim_7_2_index_unique {C : ChoiceProbabilities X} {u w : X → ℝ} (hu : LuceIndex C u)
    (hw : LuceIndex C w) : ∀ x y, u x / u y = w x / w y := by
  classical
  have key : ∀ {v : X → ℝ}, LuceIndex C v → ∀ x y, v x / v y = C.P {x, y} x / C.P {x, y} y := by
    intro v hv x y
    have h0 : 0 < ∑ z ∈ {x, y}, v z :=
      Finset.sum_pos (fun z _ => luce_index_pos hv z) (Finset.insert_nonempty _ _)
    rw [hv.2 _ x (by simp), hv.2 _ y (by simp), div_div_div_cancel_right₀ h0.ne']
  exact fun x y => (key hu x y).trans (key hw x y).symm

omit [DecidableEq X] in
/-- **The test of Luce's model** (p. 104): for a finite set `X` the system conforms to the model iff
it conforms with the index `u(x) = P_X(x)`. -/
theorem claim_7_2_test [Fintype X] (C : ChoiceProbabilities X) :
    LuceModel C ↔ LuceIndex C (C.P Finset.univ) := by
  refine ⟨fun ⟨u, hu⟩ => ⟨fun x => C.nonneg _ x, fun A y hy => ?_⟩, fun h => ⟨_, h⟩⟩
  have h0 : 0 < ∑ x, u x := Finset.sum_pos (fun z _ => luce_index_pos hu z) ⟨y, Finset.mem_univ y⟩
  have h1 : ∀ x, C.P Finset.univ x = u x / ∑ x, u x := fun x => hu.2 _ x (Finset.mem_univ x)
  rw [hu.2 A y hy, h1 y, Finset.sum_congr rfl fun x _ => h1 x, ← Finset.sum_div,
    div_div_div_cancel_right₀ h0.ne']

/-! ### The car and the two buses -/

/-- **Debreu's example** (pp. 103-104), alternatives `0 = car`, `1 = bus₁`, `2 = bus₂`: if the car
is chosen with probability one half against each of the buses, LIIA implies that every alternative
is chosen from the three with probability one third. -/
theorem claim_7_2_bus {C : ChoiceProbabilities (Fin 3)} (h : C.LIIA)
    (h1 : C.P {0, 1} 0 = 1 / 2) (h2 : C.P {0, 2} 0 = 1 / 2) (x : Fin 3) :
    C.P Finset.univ x = 1 / 3 := by
  have e1 := C.sum_eq_one {0, 1} (by simp)
  have e2 := C.sum_eq_one {0, 2} (by simp)
  have e3 := C.sum_eq_one Finset.univ (by simp)
  rw [Finset.sum_pair (by decide)] at e1 e2
  rw [Fin.sum_univ_three] at e3
  have l1 := h Finset.univ 0 (by simp) 1 (by simp)
  have l2 := h Finset.univ 0 (by simp) 2 (by simp)
  rw [h1, show C.P {0, 1} 1 = 1 / 2 by linarith] at l1
  rw [h2, show C.P {0, 2} 2 = 1 / 2 by linarith] at l2
  fin_cases x
  · change C.P Finset.univ 0 = 1 / 3
    linarith
  · change C.P Finset.univ 1 = 1 / 3
    linarith
  · change C.P Finset.univ 2 = 1 / 3
    linarith

/-- The data that the example names, probability one half in `{car, bus₁}`, do not suffice for the
conclusion: it uses also that the buses are treated alike. With the index `(1, 1, 2)` the car is
chosen with probability one quarter from the three alternatives. -/
theorem claim_7_2_bus_second_bus_needed : ∃ C : ChoiceProbabilities (Fin 3), LuceModel C ∧
    C.LIIA ∧ C.P {0, 1} 0 = 1 / 2 ∧ C.P Finset.univ 0 = 1 / 4 := by
  have hu : ∀ x : Fin 3, (0 : ℝ) < ![1, 1, 2] x := by
    intro x
    fin_cases x <;> simp
  have hL : LuceModel (luceSystem ![1, 1, 2] hu) := ⟨_, luceSystem_index _ hu⟩
  refine ⟨_, hL, ((claim_7_2_luce_iff_liia _).1 hL).1, ?_, ?_⟩
  · rw [(luceSystem_index _ hu).2 _ 0 (by simp), Finset.sum_pair (by decide)]
    norm_num
  · rw [(luceSystem_index _ hu).2 _ 0 (by simp), Fin.sum_univ_three]
    norm_num

end CE.StochasticChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Luce's model is rationalizable

Chambers and Echenique, *Revealed Preference Theory*, §7.2 and §7.2.1, pp. 104-106: Theorem 7.6
with the explicit distribution over strict preferences, and Halmos' example of a rationalizable
system that does not conform to Luce's model.

The book obtains the distribution from an infinite sequence of independent draws. Here it is shown
that in a Luce system `K_{x,A} = (∑_{y ∉ A} K_{y,A}) u(x) / ∑_{y ∉ A} u(y)`, so the conditional
probabilities of Falmagne's construction are Luce's own, and the product formula of p. 106 is that
construction. The geometric series that the book sums is `claim_7_2_series`.
-/

namespace CE.StochasticChoice

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The conditional probability that `x` comes next after the set `A` in a Luce model. -/
noncomputable def luceStep (u : X → ℝ) (x : X) (A : Finset X) : ℝ := u x / ∑ y ∈ Aᶜ, u y

/-- **The distribution over strict preferences of a Luce model** (p. 106): the product over `x` of
`u(x)` divided by the sum of `u` over `x` and everything ranked below `x`. -/
noncomputable def luceDistribution (u : X → ℝ) : StrictUtility X → ℝ :=
  pathDistribution (luceStep u)

/-- The conditional probabilities of a Luce model sum to one. -/
theorem sum_luceStep {u : X → ℝ} (hu : ∀ x, 0 < u x) {A : Finset X} (hA : A ≠ Finset.univ) :
    ∑ x ∈ Aᶜ, luceStep u x A = 1 := by
  have hne : Aᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
    exact hA
  unfold luceStep
  rw [← Finset.sum_div, div_self (Finset.sum_pos (fun y _ => hu y) hne).ne']

/-- The factor of the Block-Marschak polynomials of a Luce model that does not depend on `x`. -/
noncomputable def luceFactor (u : X → ℝ) (A : Finset X) : ℝ :=
  ∑ C ∈ A.powerset, (-1) ^ (A.card - C.card) * (∑ y ∈ Cᶜ, u y)⁻¹

/-- In a Luce model `K_{x,A} = u(x) g(A)` for `x ∉ A`. -/
theorem blockMarschak_luce {C : ChoiceProbabilities X} {u : X → ℝ} (h : LuceIndex C u)
    {A : Finset X} {x : X} (hx : x ∈ Aᶜ) : blockMarschak C.P x A = u x * luceFactor u A := by
  rw [blockMarschak_eq_sum_powerset, luceFactor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D hD => ?_
  rw [h.2 Dᶜ x (Finset.mem_compl.2 fun hxD =>
    Finset.mem_compl.1 hx (Finset.mem_powerset.1 hD hxD)), div_eq_mul_inv]
  ring

/-- The common factor is positive for every `A ≠ X`. -/
theorem luceFactor_pos {C : ChoiceProbabilities X} {u : X → ℝ} (h : LuceIndex C u)
    (A : Finset X) (hA : A ≠ Finset.univ) : 0 < luceFactor u A := by
  have hu := luce_index_pos h
  have hsum : ∀ A : Finset X, A ≠ Finset.univ → 0 < ∑ y ∈ Aᶜ, u y := by
    intro A hA
    refine Finset.sum_pos (fun y _ => hu y) ?_
    rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
    exact hA
  induction A using Finset.strongInduction with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simpa [luceFactor] using hsum ∅ hA
    · have h1 := lemma_7_4_II C hne hA
      rw [Finset.sum_congr rfl fun x hx => blockMarschak_luce h hx, ← Finset.sum_mul] at h1
      have h2 : 0 < ∑ x ∈ A, blockMarschak C.P x (A \ {x}) := by
        refine Finset.sum_pos (fun x hx => ?_) hne
        have hss : A \ {x} ⊂ A := by
          rw [Finset.sdiff_singleton_eq_erase]
          exact Finset.erase_ssubset hx
        have hnu : A \ {x} ≠ Finset.univ := fun h => by
          have := h ▸ Finset.mem_univ x
          simp at this
        rw [blockMarschak_luce h (by simp)]
        exact mul_pos (hu x) (ih _ hss hnu)
      rw [← h1] at h2
      exact (pos_iff_pos_of_mul_pos h2).1 (hsum A hA)

/-- **Block-Marschak polynomials of a Luce model** are positive. -/
theorem blockMarschak_luce_pos {C : ChoiceProbabilities X} {u : X → ℝ} (h : LuceIndex C u)
    {A : Finset X} {x : X} (hx : x ∈ Aᶜ) : 0 < blockMarschak C.P x A := by
  have hA : A ≠ Finset.univ := fun h => by simp [h] at hx
  rw [blockMarschak_luce h hx]
  exact mul_pos (luce_index_pos h x) (luceFactor_pos h A hA)

/-- **Theorem 7.6, with the distribution** (Chambers-Echenique, pp. 104-106): a system that conforms
to Luce's model with index `u` is rationalized by `luceDistribution u`. -/
theorem theorem_7_6_distribution {C : ChoiceProbabilities X} {u : X → ℝ} (h : LuceIndex C u) :
    Rationalizes Set.univ C.P (luceDistribution u) := by
  have hu := luce_index_pos h
  have hq : ∀ A : Finset X, A ≠ Finset.univ → ∑ x ∈ Aᶜ, luceStep u x A = 1 :=
    fun _ h => sum_luceStep hu h
  have hd : IsPreferenceDistribution (luceDistribution u) :=
    pathDistribution_isPreferenceDistribution
      (fun A x _ => div_nonneg (hu x).le (Finset.sum_nonneg fun y _ => (hu y).le)) hq
  refine (proposition_7_3 C hd).2 fun A x hx => ?_
  have hA : A ≠ Finset.univ := fun h => by simp [h] at hx
  have : Nonempty X := ⟨x⟩
  refine ((pathDistribution_flow (K := blockMarschak C.P) hq (fun A x hx => ?_)
    (by simpa using (lemma_7_4_II_empty C).1) (fun _ h h' => lemma_7_4_II C h h') A hA).2 x hx).symm
  have hs : 0 < ∑ y ∈ Aᶜ, u y := Finset.sum_pos (fun y _ => hu y) ⟨x, hx⟩
  rw [Finset.sum_congr rfl fun x hx => blockMarschak_luce h hx, ← Finset.sum_mul,
    blockMarschak_luce h hx, luceStep]
  field_simp

/-- **Theorem 7.6** (Block and Marschak; Chambers-Echenique, p. 104): if a system of choice
probabilities conforms to Luce's model, then it is rationalizable. -/
theorem theorem_7_6 {C : ChoiceProbabilities X} (h : LuceModel C) : C.Rationalizable :=
  let ⟨_, hu⟩ := h
  ⟨_, theorem_7_6_distribution hu⟩

/-! ### The product formula -/

/-- The alternative `x_j^π` with the `j`-th highest value of `π` (p. 105), counted from `j = 0`. -/
def rankedAt (ω : StrictUtility X) (j : Fin (Fintype.card X)) : X := ω.symm j.rev

omit [DecidableEq X] in
/-- `π(x_j^π) = |X| - 1 - j` in the present numbering of values and ranks (p. 105). -/
theorem rankedAt_value (ω : StrictUtility X) (j : Fin (Fintype.card X)) :
    (ω (rankedAt ω j) : ℕ) = Fintype.card X - 1 - j := by
  rw [rankedAt, Equiv.apply_symm_apply, Fin.val_rev]
  omega

/-- The product formula with all `|X|` factors. -/
theorem luceDistribution_eq_prod (u : X → ℝ) (ω : StrictUtility X) :
    luceDistribution u ω = ∏ k, u (rankedAt ω k) / ∑ l with k ≤ l, u (rankedAt ω l) := by
  let e : Fin (Fintype.card X) ≃ X := Fin.revPerm.trans ω.symm
  have he : ∀ j, e j = rankedAt ω j := fun j => rfl
  rw [luceDistribution, pathDistribution, ← e.prod_comp]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [luceStep, he]
  congr 1
  refine (Finset.sum_nbij e (fun l hl => ?_) e.injective.injOn (fun y hy => ?_)
    fun l _ => rfl).symm
  · rw [Finset.mem_compl, mem_strictlyAbove, he, rankedAt, rankedAt, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Fin.rev_lt_rev, not_lt]
    exact (Finset.mem_filter.1 hl).2
  · refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [Finset.mem_coe, Finset.mem_compl, mem_strictlyAbove, rankedAt, Equiv.apply_symm_apply,
      not_lt] at hy
    have h1 : ω y = (e.symm y).rev := by
      simp [e]
    rw [Finset.mem_coe, Finset.mem_filter]
    rw [h1, Fin.rev_le_rev] at hy
    exact ⟨Finset.mem_univ _, hy⟩

/-- **The product formula for `ν(π)`** (p. 106): `ν(π) = ∏_{k=1}^{|X|-1} u(x_k^π) / ∑_{l=k}^{|X|}
u(x_l^π)`, where `x_1^π, x_2^π, …` lists `X` from the best to the worst alternative; ranks are
counted from zero here. -/
theorem claim_7_2_product_formula {u : X → ℝ} (hu : ∀ x, 0 < u x) (ω : StrictUtility X) :
    luceDistribution u ω = ∏ k : Fin (Fintype.card X) with k.val + 1 < Fintype.card X,
      u (rankedAt ω k) / ∑ l with k ≤ l, u (rankedAt ω l) := by
  rw [luceDistribution_eq_prod, Finset.prod_filter]
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs with hk
  · rfl
  · have : (Finset.univ.filter fun l => k ≤ l) = {k} := by
      ext l
      rw [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun h => ?_, fun h => ⟨Finset.mem_univ _, h.ge⟩⟩
      have h1 : k.val ≤ l.val := h.2
      exact Fin.ext (by omega)
    rw [this, Finset.sum_singleton, div_self (hu _).ne']

/-- **The multiple geometric series** (p. 106): `∑_{h₁, …, h_m ≥ 0} v₁^{h₁} ⋯ v_m^{h_m} =
∏ₖ 1 / (1 - vₖ)` for `0 ≤ vₖ < 1`. -/
theorem claim_7_2_series : ∀ (m : ℕ) (v : Fin m → ℝ), (∀ k, 0 ≤ v k) → (∀ k, v k < 1) →
    HasSum (fun h : Fin m → ℕ => ∏ k, v k ^ h k) (∏ k, (1 - v k)⁻¹) := by
  intro m
  induction m with
  | zero =>
    intro v _ _
    simp
  | succ m ih =>
    intro v h0 h1
    have ha := hasSum_geometric_of_lt_one (h0 0) (h1 0)
    have hb := ih (fun k => v k.succ) (fun k => h0 _) fun k => h1 _
    have hs := ha.summable.mul_of_nonneg hb.summable (fun n => pow_nonneg (h0 0) n) fun h =>
      Finset.prod_nonneg fun k _ => pow_nonneg (h0 _) _
    have hab := ha.mul hb hs
    rw [Fin.prod_univ_succ, ← (Fin.consEquiv fun _ : Fin (m + 1) => ℕ).hasSum_iff]
    convert! hab using 1
    funext p
    simp [Fin.prod_univ_succ, Fin.consEquiv]

/-- **The derivation of the product formula** (pp. 105-106): for `∑ₓ u(x) = 1` and
`v_k = ∑_{l ≤ k} u(x_l^π)`, the product `∏_z u(z) ∏_{k < |X|} 1 / (1 - v_k)` equals `ν(π)`. -/
theorem claim_7_2_product_steps {u : X → ℝ} (hsum : ∑ x, u x = 1)
    (ω : StrictUtility X) :
    (∏ z, u z) * ∏ k : Fin (Fintype.card X) with k.val + 1 < Fintype.card X,
        (1 - ∑ l with l ≤ k, u (rankedAt ω l))⁻¹ = luceDistribution u ω := by
  let e : Fin (Fintype.card X) ≃ X := Fin.revPerm.trans ω.symm
  have he : ∀ j, e j = rankedAt ω j := fun j => rfl
  have hsum' : ∑ l, u (rankedAt ω l) = 1 := by
    rw [← hsum, ← e.sum_comp]
    rfl
  have h1 : ∀ k, 1 - ∑ l with l ≤ k, u (rankedAt ω l) = ∑ l with k < l, u (rankedAt ω l) := by
    intro k
    rw [← hsum', ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ k), add_sub_cancel_left]
    simp only [not_le]
  rw [luceDistribution_eq_prod, ← e.prod_comp, Finset.prod_div_distrib, div_eq_mul_inv,
    ← Finset.prod_inv_distrib]
  congr 1
  simp only [h1]
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card X = n + 1 := by
    refine ⟨Fintype.card X - 1, ?_⟩
    have : Fintype.card X ≠ 0 := fun h => by
      rw [Fintype.card_eq_zero_iff] at h
      simp at hsum
    omega
  generalize hw : (fun l => u (rankedAt ω l)) = w at hsum'
  clear hw h1 he e
  revert w
  rw [hn]
  intro w hw
  have h2 : (Finset.univ.filter fun k : Fin (n + 1) => k.val + 1 < n + 1) =
      Finset.univ.map Fin.castSuccEmb := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun h => ⟨⟨k, by omega⟩, rfl⟩, ?_⟩
    rintro ⟨j, rfl⟩
    have := j.isLt
    simp
  rw [h2, Finset.prod_map, Fin.prod_univ_succ]
  have h3 : ∑ l with (0 : Fin (n + 1)) ≤ l, w l = 1 := by
    rw [← hw]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  rw [h3, inv_one, one_mul]
  refine Finset.prod_congr rfl fun k _ => ?_
  congr 1

/-! ### A finite random utility model -/

/-- **A finite random utility model** (pp. 104-105): `p` is a probability on the finite set `S` and
the utility function `U s` has no ties if `p s > 0`. The induced choice probabilities form a
rationalizable system. -/
theorem claim_7_2_finite_random_utility {S : Type*} [Fintype S] (p : S → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s, p s = 1) (U : S → X → ℕ) (hU : ∀ s, p s ≠ 0 → Function.Injective (U s)) :
    ∃ C : ChoiceProbabilities X, C.Rationalizable ∧
      ∀ A : Finset X, ∀ x ∈ A, C.P A x = ∑ s with ∀ y ∈ A, U s y ≤ U s x, p s := by
  classical
  have hω : ∀ s, ∃ ω : StrictUtility X, p s ≠ 0 → ∀ x y, ω x ≤ ω y ↔ U s x ≤ U s y := by
    intro s
    by_cases hs : p s = 0
    · exact ⟨strictUtility_nonempty.some, fun h => absurd hs h⟩
    · obtain ⟨ω, h, -⟩ := strictUtility_existsUnique_of_injective (hU s hs)
      exact ⟨ω, fun _ x y => by rw [← not_lt, h, not_lt]⟩
  choose r hr using hω
  have hν : IsPreferenceDistribution fun ω => ∑ s with r s = ω, p s := by
    refine ⟨fun ω => Finset.sum_nonneg fun s _ => hp s, ?_⟩
    rw [Finset.sum_fiberwise, hp1]
  refine ⟨inducedSystem _ hν, ⟨_, inducedSystem_rationalizes _ hν⟩, fun A x hx => ?_⟩
  rw [(inducedSystem_rationalizes _ hν).2 A trivial x hx, Finset.sum_filter, Finset.sum_filter]
  rw [← Finset.sum_fiberwise Finset.univ r]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs with h
  · refine Finset.sum_congr rfl fun s hs => ?_
    obtain rfl := (Finset.mem_filter.1 hs).2
    by_cases h0 : p s = 0
    · simp [h0]
    · rw [ite_eq_left fun y hy => (hr s h0 y x).1 (h y hy)]
  · refine (Finset.sum_eq_zero fun s hs => ?_).symm
    obtain rfl := (Finset.mem_filter.1 hs).2
    by_cases h0 : p s = 0
    · simp [h0]
    · exact ite_eq_right fun h' => h fun y hy => (hr s h0 y x).2 (h' y hy)

/-! ### Halmos' example -/

/-- The table of p. 104: the distributions of the utilities of `a`, `b`, `c` (the alternatives `0`,
`1`, `2`) on `{1, …, 6}`; the column `i` stands for the value `i + 1`. -/
noncomputable def halmosTable : Fin 3 → Fin 6 → ℝ :=
  ![![0, 0, 1 / 2, 1 / 2, 0, 0], ![0, 3 / 5, 0, 0, 0, 2 / 5], ![2 / 5, 0, 0, 0, 3 / 5, 0]]

/-- Independent draws of the three utilities: the probability of a triple of values. -/
noncomputable def halmosProb (s : Fin 6 × Fin 6 × Fin 6) : ℝ :=
  halmosTable 0 s.1 * halmosTable 1 s.2.1 * halmosTable 2 s.2.2

/-- The utility function that belongs to a triple of values. -/
def halmosUtility (s : Fin 6 × Fin 6 × Fin 6) : Fin 3 → ℕ :=
  ![s.1.val + 1, s.2.1.val + 1, s.2.2.val + 1]

/-- Sums of a function against the probabilities of the example: only eight triples matter. -/
theorem sum_halmosProb (f : Fin 6 × Fin 6 × Fin 6 → ℝ) :
    ∑ s, halmosProb s * f s =
      3 / 25 * f (2, 1, 0) + 9 / 50 * f (2, 1, 4) + 2 / 25 * f (2, 5, 0) + 3 / 25 * f (2, 5, 4) +
      3 / 25 * f (3, 1, 0) + 9 / 50 * f (3, 1, 4) + 2 / 25 * f (3, 5, 0) +
        3 / 25 * f (3, 5, 4) := by
  have h0 : ∀ g : Fin 6 → ℝ, ∑ i, halmosTable 0 i * g i = 1 / 2 * g 2 + 1 / 2 * g 3 := by
    intro g
    simp [Fin.sum_univ_six, halmosTable]
  have h1 : ∀ g : Fin 6 → ℝ, ∑ i, halmosTable 1 i * g i = 3 / 5 * g 1 + 2 / 5 * g 5 := by
    intro g
    simp [Fin.sum_univ_six, halmosTable]
  have h2 : ∀ g : Fin 6 → ℝ, ∑ i, halmosTable 2 i * g i = 2 / 5 * g 0 + 3 / 5 * g 4 := by
    intro g
    simp [Fin.sum_univ_six, halmosTable]
  simp only [Fintype.sum_prod_type, halmosProb, mul_assoc, ← Finset.mul_sum, h0, h1, h2]
  ring

/-- The probabilities of the example are nonnegative. -/
theorem halmosProb_nonneg (s : Fin 6 × Fin 6 × Fin 6) : 0 ≤ halmosProb s := by
  have h : ∀ i j, 0 ≤ halmosTable i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [halmosTable] <;> norm_num
  exact mul_nonneg (mul_nonneg (h _ _) (h _ _)) (h _ _)

/-- Ties have probability zero in the example. -/
theorem halmosUtility_injective (s : Fin 6 × Fin 6 × Fin 6) (hs : halmosProb s ≠ 0) :
    Function.Injective (halmosUtility s) := by
  obtain ⟨i, j, k⟩ := s
  have h0 : i = 2 ∨ i = 3 := by
    by_contra h
    refine hs ?_
    have : halmosTable 0 i = 0 := by
      fin_cases i <;> simp_all [halmosTable]
    simp [halmosProb, this]
  have h1 : j = 1 ∨ j = 5 := by
    by_contra h
    refine hs ?_
    have : halmosTable 1 j = 0 := by
      fin_cases j <;> simp_all [halmosTable]
    simp [halmosProb, this]
  have h2 : k = 0 ∨ k = 4 := by
    by_contra h
    refine hs ?_
    have : halmosTable 2 k = 0 := by
      fin_cases k <;> simp_all [halmosTable]
    simp [halmosProb, this]
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide

/-- **Halmos' example** (pp. 104-105). Three independent random utilities with the distributions of
the table generate a rationalizable system with `q_{a,b} = 0.6`, `q_{b,c} = 0.64`, `q_{c,a} = 0.6`.
So `a ≽* b`, `b ≽* c` and `c ≽* a`, all strictly; `≽*` has no utility representation and the system
does not conform to Luce's model. -/
theorem claim_7_2_halmos : ∃ C : ChoiceProbabilities (Fin 3), C.Rationalizable ∧
    (∀ A : Finset (Fin 3), ∀ x ∈ A,
      C.P A x = ∑ s with ∀ y ∈ A, halmosUtility s y ≤ halmosUtility s x, halmosProb s) ∧
    binaryProb C 0 1 = 3 / 5 ∧ binaryProb C 1 2 = 16 / 25 ∧ binaryProb C 2 0 = 3 / 5 ∧
    (¬ ∃ u, CE.Foundations.Represents u (StochasticallyPreferred C)) ∧ ¬ LuceModel C := by
  have h1 : ∑ s, halmosProb s = 1 := by
    have := sum_halmosProb fun _ => 1
    simp only [mul_one] at this
    rw [this]
    norm_num
  obtain ⟨C, hC, hP⟩ := claim_7_2_finite_random_utility halmosProb halmosProb_nonneg h1
    halmosUtility halmosUtility_injective
  have key : ∀ x y : Fin 3, binaryProb C x y = ∑ s, halmosProb s *
      if ∀ z ∈ ({x, y} : Finset (Fin 3)), halmosUtility s z ≤ halmosUtility s x then 1 else 0 := by
    intro x y
    rw [binaryProb, hP _ x (by simp), Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
  have q1 : binaryProb C 0 1 = 3 / 5 := by
    rw [key, sum_halmosProb]
    simp [halmosUtility]
    norm_num
  have q2 : binaryProb C 1 2 = 16 / 25 := by
    rw [key, sum_halmosProb]
    simp [halmosUtility]
    norm_num
  have q3 : binaryProb C 2 0 = 3 / 5 := by
    rw [key, sum_halmosProb]
    simp [halmosUtility]
    norm_num
  have hno : ¬ ∃ u, CE.Foundations.Represents u (StochasticallyPreferred C) := by
    rintro ⟨u, hu⟩
    have e1 : u 1 ≤ u 0 := (hu 0 1).1 (by rw [StochasticallyPreferred, q1]; norm_num)
    have e3 : u 0 ≤ u 2 := (hu 2 0).1 (by rw [StochasticallyPreferred, q3]; norm_num)
    have e2 : ¬ StochasticallyPreferred C 2 1 := by
      have hs := C.sum_eq_one {1, 2} (by simp)
      rw [Finset.sum_pair (by decide), binaryProb_swap] at hs
      change binaryProb C 1 2 + _ = 1 at hs
      rw [StochasticallyPreferred, not_le]
      linarith
    exact e2 ((hu 2 1).2 (e1.trans e3))
  exact ⟨C, hC, fun A x hx => (hP A x hx).trans (by congr!), q1, q2, q3, hno,
    fun ⟨u, hu⟩ => hno ⟨u, claim_7_2_index_represents hu⟩⟩

/-- **The choice that is expected in the example of the buses** (pp. 103-104): the car with
probability one half whether one or two buses are available, and the buses with one quarter each.
It is rationalizable but violates LIIA. -/
theorem claim_7_2_bus_rationalizable : ∃ C : ChoiceProbabilities (Fin 3), C.Rationalizable ∧
    C.P {0, 1} 0 = 1 / 2 ∧ C.P {0, 2} 0 = 1 / 2 ∧ C.P Finset.univ 0 = 1 / 2 ∧
    C.P Finset.univ 1 = 1 / 4 ∧ C.P Finset.univ 2 = 1 / 4 ∧ ¬ C.LIIA := by
  let U : Fin 4 → Fin 3 → ℕ := ![![3, 2, 1], ![3, 1, 2], ![1, 2, 3], ![1, 3, 2]]
  obtain ⟨C, hC, hP⟩ := claim_7_2_finite_random_utility (fun _ : Fin 4 => (1 / 4 : ℝ))
    (fun _ => by norm_num) (by simp) U fun s _ => by
      revert s
      decide
  have hP : ∀ A : Finset (Fin 3), ∀ x ∈ A,
      C.P A x = ∑ s : Fin 4 with ∀ y ∈ A, U s y ≤ U s x, (1 / 4 : ℝ) := fun A x hx =>
    (hP A x hx).trans (by congr!)
  have h1 : C.P {0, 1} 0 = 1 / 2 := by
    rw [hP _ 0 (by simp), show (Finset.univ.filter fun s => ∀ y ∈ ({0, 1} : Finset (Fin 3)),
      U s y ≤ U s 0) = {0, 1} by decide]
    norm_num
  have h2 : C.P {0, 2} 0 = 1 / 2 := by
    rw [hP _ 0 (by simp), show (Finset.univ.filter fun s => ∀ y ∈ ({0, 2} : Finset (Fin 3)),
      U s y ≤ U s 0) = {0, 1} by decide]
    norm_num
  have h3 : C.P Finset.univ 0 = 1 / 2 := by
    rw [hP _ 0 (by simp), show (Finset.univ.filter fun s => ∀ y ∈ (Finset.univ : Finset (Fin 3)),
      U s y ≤ U s 0) = {0, 1} by decide]
    norm_num
  refine ⟨C, hC, h1, h2, h3, ?_, ?_, fun h => ?_⟩
  · rw [hP _ 1 (by simp), show (Finset.univ.filter fun s => ∀ y ∈ (Finset.univ : Finset (Fin 3)),
      U s y ≤ U s 1) = {3} by decide]
    norm_num
  · rw [hP _ 2 (by simp), show (Finset.univ.filter fun s => ∀ y ∈ (Finset.univ : Finset (Fin 3)),
      U s y ≤ U s 2) = {2} by decide]
    norm_num
  · have := claim_7_2_bus h h1 h2 0
    rw [h3] at this
    norm_num at this

end CE.StochasticChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Random utility models on a probability space

Chambers and Echenique, *Revealed Preference Theory*, pp. 96 and 104-107: a specification of random
utilities without ties is the same as a distribution over strict preferences
(`claim_7_2_random_utility_iff`); the probability of the first draw from a set (footnote 3); the
choice probabilities generated by independent and identically distributed shocks as an integral.
-/

namespace CE.StochasticChoice

open MeasureTheory ProbabilityTheory

universe u

/-! ### Random utilities and distributions over strict preferences -/

/-- **Random utilities induce a distribution over strict preferences** (pp. 96, 105): if the
utilities `U x` are random variables on a probability space and ties have probability zero, then the
probabilities that `x` maximises utility in `A` form a rationalizable system. -/
theorem claim_7_2_random_utility {X : Type*} [Fintype X] [DecidableEq X] {S : Type*}
    [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ] (U : X → S → ℝ)
    (hU : ∀ x, Measurable (U x)) (hties : ∀ᵐ s ∂μ, Function.Injective fun x => U x s) :
    ∃ C : ChoiceProbabilities X, C.Rationalizable ∧
      ∀ A : Finset X, ∀ x ∈ A, C.P A x = μ.real {s | ∀ y ∈ A, U y s ≤ U x s} := by
  let E : StrictUtility X → Set S := fun ω => {s | ∀ x y, ω x < ω y ↔ U x s < U y s}
  have hE : ∀ ω, MeasurableSet (E ω) := by
    intro ω
    have h1 : E ω = ⋂ x, ⋂ y, {s | ω x < ω y ↔ U x s < U y s} := by
      ext s
      simp [E]
    rw [h1]
    refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun y => ?_
    by_cases h : ω x < ω y
    · simpa [h] using measurableSet_lt (hU x) (hU y)
    · simpa [h] using measurableSet_le (hU y) (hU x)
  have hd : ∀ F : Finset (StrictUtility X), (F : Set (StrictUtility X)).PairwiseDisjoint E := by
    intro F ω _ ρ _ hne
    refine Set.disjoint_left.2 fun s h1 h2 => hne ?_
    exact strictUtility_ext_of_lt fun x y => (h1 x y).trans (h2 x y).symm
  have key : ∀ (F : Finset (StrictUtility X)) (T : Set S),
      (∀ᵐ s ∂μ, s ∈ T ↔ ∃ ω ∈ F, s ∈ E ω) → μ.real T = ∑ ω ∈ F, μ.real (E ω) := by
    intro F T h
    rw [← measureReal_biUnion_finset (hd F) fun ω _ => hE ω]
    refine measureReal_congr ?_
    filter_upwards [h] with s hs
    refine propext (hs.trans ?_)
    simp only [Set.mem_iUnion, exists_prop]
  have hν : IsPreferenceDistribution fun ω => μ.real (E ω) := by
    refine ⟨fun ω => measureReal_nonneg, ?_⟩
    rw [← key Finset.univ Set.univ, probReal_univ]
    filter_upwards [hties] with s hs
    obtain ⟨ω, hω, -⟩ := strictUtility_existsUnique_of_injective hs
    exact ⟨fun _ => ⟨ω, Finset.mem_univ _, hω⟩, fun _ => trivial⟩
  refine ⟨inducedSystem _ hν, ⟨_, inducedSystem_rationalizes _ hν⟩, fun A x hx => ?_⟩
  rw [(inducedSystem_rationalizes _ hν).2 A trivial x hx]
  refine (key _ _ ?_).symm
  filter_upwards [hties] with s hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨ω, hω, -⟩ := strictUtility_existsUnique_of_injective hs
    exact ⟨ω, fun y hy => not_lt.1 fun hlt => not_lt.2 (h y hy) ((hω x y).1 hlt), hω⟩
  · rintro ⟨ω, h, hω⟩ y hy
    exact not_lt.1 fun hlt => not_lt.2 (h y hy) ((hω x y).2 hlt)

/-- **Rationalizability is random utility** (pp. 96, 105): a system of choice probabilities is
rationalizable iff there are random utilities on some probability space, almost surely without ties,
such that `P_A(x)` is the probability that `x` has the highest utility in `A`. -/
theorem claim_7_2_random_utility_iff {X : Type u} [Fintype X] [DecidableEq X]
    (C : ChoiceProbabilities X) :
    C.Rationalizable ↔ ∃ (S : Type u) (_ : MeasurableSpace S) (μ : Measure S) (U : X → S → ℝ),
      IsProbabilityMeasure μ ∧ (∀ x, Measurable (U x)) ∧
        (∀ᵐ s ∂μ, Function.Injective fun x => U x s) ∧
          ∀ A : Finset X, ∀ x ∈ A, C.P A x = μ.real {s | ∀ y ∈ A, U y s ≤ U x s} := by
  constructor
  · rintro ⟨ν, hν, hP⟩
    let _ : MeasurableSpace (StrictUtility X) := ⊤
    let μ : Measure (StrictUtility X) := ∑ ω, ENNReal.ofReal (ν ω) • Measure.dirac ω
    have hμ : ∀ T : Set (StrictUtility X), μ T = ENNReal.ofReal (∑ ω, T.indicator ν ω) := by
      intro T
      rw [ENNReal.ofReal_sum_of_nonneg fun ω _ => Set.indicator_nonneg (fun ω _ => hν.1 ω) ω]
      simp only [μ, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Measure.dirac_apply' _ (show MeasurableSet[⊤] T from trivial)]
      by_cases h : ω ∈ T <;> simp [h]
    refine ⟨StrictUtility X, ⊤, μ, fun x ω => (ω x : ℕ), ⟨?_⟩, fun x => measurable_from_top,
      Filter.Eventually.of_forall fun ω x y h => ?_, fun A x hx => ?_⟩
    · rw [hμ]
      simp [hν.2]
    · have h' : ((ω x : ℕ) : ℝ) = (ω y : ℕ) := h
      exact ω.injective (Fin.ext (by exact_mod_cast h'))
    · rw [hP A trivial x hx, measureReal_def, hμ, ENNReal.toReal_ofReal
        (Finset.sum_nonneg fun ω _ => Set.indicator_nonneg (fun ω _ => hν.1 ω) ω),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : ∀ y ∈ A, ω y ≤ ω x
      · rw [ite_eq_left h, Set.indicator_of_mem]
        intro y hy
        change ((ω y : ℕ) : ℝ) ≤ (ω x : ℕ)
        exact_mod_cast h y hy
      · rw [ite_eq_right h, Set.indicator_of_notMem]
        refine fun h' => h fun y hy => ?_
        have h2 : ((ω y : ℕ) : ℝ) ≤ (ω x : ℕ) := h' y hy
        exact_mod_cast h2
  · rintro ⟨S, _, μ, U, hμ, hU, hties, hP⟩
    obtain ⟨D, ⟨ν, hν⟩, hD⟩ := claim_7_2_random_utility μ U hU hties
    exact ⟨ν, hν.1, fun A hA x hx => ((hP A x hx).trans (hD A x hx).symm).trans (hν.2 A hA x hx)⟩

/-! ### The first draw from a set -/

/-- **Footnote 3** (p. 105): draw elements of `X` independently, each `z` with probability `u(z)`.
The probability `q` that `x` is drawn before every other element of `A` is `u(x) / ∑_{y ∈ A} u(y)`,
and it solves `q = u(x) + (1 - ∑_{y ∈ A} u(y)) q`. -/
theorem footnote_3 {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsProbabilityMeasure μ] (hpos : ∀ x, 0 < μ.real {x}) {A : Finset X} {x : X}
    (hx : x ∈ A) :
    (Measure.infinitePi fun _ : ℕ => μ).real {s | ∃ n, s n = x ∧ ∀ m < n, s m ∉ A} =
        μ.real {x} / ∑ y ∈ A, μ.real {y} ∧
      μ.real {x} / ∑ y ∈ A, μ.real {y} =
        μ.real {x} + (1 - ∑ y ∈ A, μ.real {y}) * (μ.real {x} / ∑ y ∈ A, μ.real {y}) := by
  classical
  have ha : 0 < ∑ y ∈ A, μ.real {y} := Finset.sum_pos (fun y _ => hpos y) ⟨x, hx⟩
  have hA : ∑ y ∈ A, μ.real {y} = μ.real (A : Set X) := by
    rw [← sum_measureReal_singleton]
  have hc : μ.real (A : Set X)ᶜ = 1 - ∑ y ∈ A, μ.real {y} := by
    rw [hA, probReal_compl_eq_one_sub A.measurableSet]
  refine ⟨?_, by field_simp; ring⟩
  let D : ℕ → Set (ℕ → X) := fun n => {s | s n = x ∧ ∀ m < n, s m ∉ A}
  have hD : ∀ n, D n = Set.pi (Finset.range (n + 1) : Set ℕ)
      fun m => if m = n then {x} else (A : Set X)ᶜ := by
    intro n
    ext s
    simp only [D, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
    constructor
    · rintro ⟨h1, h2⟩ m hm
      split_ifs with h
      · rw [h]
        exact h1
      · exact h2 m (by omega)
    · intro h
      refine ⟨by simpa using h n (by omega), fun m hm => ?_⟩
      have := h m (by omega)
      rw [ite_eq_right hm.ne] at this
      exact this
  have hmeas : ∀ m n : ℕ, MeasurableSet (if m = n then {x} else (A : Set X)ᶜ) := by
    intro m n
    split_ifs
    · exact measurableSet_singleton x
    · exact A.measurableSet.compl
  have hDm : ∀ n, MeasurableSet (D n) := fun n => by
    rw [hD n]
    exact MeasurableSet.pi (Finset.countable_toSet _) fun m _ => hmeas m n
  have hDp : ∀ n, (Measure.infinitePi fun _ : ℕ => μ).real (D n) =
      μ.real {x} * (1 - ∑ y ∈ A, μ.real {y}) ^ n := by
    intro n
    rw [measureReal_def, hD n, Measure.infinitePi_pi _ fun m _ => hmeas m n, ENNReal.toReal_prod,
      Finset.prod_range_succ, ite_eq_left rfl, mul_comm]
    congr 1
    rw [Finset.prod_congr rfl fun m hm => by rw [ite_eq_right (Finset.mem_range.1 hm).ne],
      Finset.prod_const, Finset.card_range]
    rw [← hc]
    rfl
  have hdisj : Pairwise (Function.onFun Disjoint D) := by
    have : ∀ m n, m < n → Disjoint (D m) (D n) := fun m n hmn =>
      Set.disjoint_left.2 fun s h1 h2 => h2.2 m hmn (h1.1 ▸ hx)
    intro m n hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact this m n h
    · exact (this n m h).symm
  have hU : {s : ℕ → X | ∃ n, s n = x ∧ ∀ m < n, s m ∉ A} = ⋃ n, D n := by
    ext s
    simp [D]
  have h1 : (0 : ℝ) ≤ 1 - ∑ y ∈ A, μ.real {y} := by
    rw [← hc]
    exact measureReal_nonneg
  have hs := (hasSum_geometric_of_lt_one h1 (by linarith)).mul_left (μ.real {x})
  rw [sub_sub_cancel, ← div_eq_mul_inv] at hs
  rw [hU, measureReal_def, measure_iUnion hdisj hDm,
    ENNReal.tsum_toReal_eq fun n => measure_ne_top _ _]
  exact (tsum_congr hDp).trans hs.tsum_eq

/-! ### Independent shocks -/

/-- **Choice with independent shocks as an integral** (pp. 107-108): for independent `ε(y)` with the
same distribution `μ`, the probability that each `ε(y)`, `y ∈ A \ {x}`, is in a set that depends on
`ε(x)` is an integral of a product. -/
theorem iid_probability {X : Type*} [DecidableEq X] {S : Type*} [MeasurableSpace S]
    {Q : Measure S} {ε : X → S → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hind : iIndepFun ε Q) (hε : ∀ x, Measurable (ε x)) (hlaw : ∀ x, Q.map (ε x) = μ)
    (T : X → ℝ → Set ℝ) (hT : ∀ y, MeasurableSet {p : ℝ × ℝ | p.2 ∈ T y p.1}) (A : Finset X)
    (x : X) :
    Q.real {s | ∀ y ∈ A.erase x, ε y s ∈ T y (ε x s)} =
      ∫ t, ∏ y ∈ A.erase x, μ.real (T y t) ∂μ := by
  have hprob : IsProbabilityMeasure Q := hind.isProbabilityMeasure
  let F : S → (A.erase x → ℝ) := fun s y => ε y s
  have hF : Measurable F := Measurable.of_eval fun y => hε y
  have hT' : ∀ y t, MeasurableSet (T y t) := fun y t => (hT y).preimage measurable_prodMk_left
  have hxF : IndepFun (ε x) F Q := by
    have h := hind.indepFun_finset {x} (A.erase x)
      (Finset.disjoint_singleton_left.2 (Finset.notMem_erase x A)) hε
    exact h.comp (φ := fun f : (({x} : Finset X) → ℝ) => f ⟨x, Finset.mem_singleton_self x⟩)
      (ψ := id) (measurable_pi_apply _) measurable_id
  let W : Set (ℝ × (A.erase x → ℝ)) := {p | ∀ y : A.erase x, p.2 y ∈ T y p.1}
  have hW : MeasurableSet W := by
    have : W = ⋂ y : A.erase x, (fun p : ℝ × (A.erase x → ℝ) => (p.1, p.2 y)) ⁻¹'
        {p : ℝ × ℝ | p.2 ∈ T y p.1} := by
      ext p
      simp [W]
    rw [this]
    exact MeasurableSet.iInter fun y => (hT y).preimage
      (measurable_fst.prodMk ((measurable_pi_apply y).comp measurable_snd))
  have h1 : {s | ∀ y ∈ A.erase x, ε y s ∈ T y (ε x s)} = (fun s => (ε x s, F s)) ⁻¹' W := by
    ext s
    simp [W, F]
  have h2 : ∀ t, Q.map F (Prod.mk t ⁻¹' W) = ∏ y ∈ A.erase x, μ (T y t) := by
    intro t
    rw [Measure.map_apply hF (hW.preimage measurable_prodMk_left)]
    have : F ⁻¹' (Prod.mk t ⁻¹' W) = ⋂ y ∈ A.erase x, ε y ⁻¹' T y t := by
      ext s
      simp [W, F]
    rw [this, hind.measure_inter_preimage_eq_mul (A.erase x) fun y _ => hT' y t]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [← Measure.map_apply (hε y) (hT' y t), hlaw y]
  have hmap : IsProbabilityMeasure (Q.map F) := inferInstance
  rw [h1, measureReal_def, ← Measure.map_apply ((hε x).prodMk hF) hW,
    hxF.map_prod_eq_prod_map_map (hε x).aemeasurable hF.aemeasurable, hlaw x,
    Measure.prod_apply hW, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun t => Finset.prod_nonneg fun y _ => measureReal_nonneg)]
  · congr 1
    refine lintegral_congr fun t => ?_
    rw [h2, ENNReal.ofReal_prod_of_nonneg fun y _ => measureReal_nonneg]
    exact Finset.prod_congr rfl fun y _ => (ofReal_measureReal).symm
  · refine Measurable.aestronglyMeasurable ?_
    have : (fun t => ∏ y ∈ A.erase x, μ.real (T y t)) =
        fun t => (Q.map F (Prod.mk t ⁻¹' W)).toReal := by
      funext t
      rw [h2, ENNReal.toReal_prod]
      rfl
    rw [this]
    exact (measurable_measure_prodMk_left hW).ennreal_toReal

/-- The shocks of the canonical model: coordinates of `ℝ^X` under the product measure are
independent with distribution `μ`, for an arbitrary set `X`. -/
theorem canonical_shocks {X : Type*} (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    iIndepFun (fun (x : X) (e : X → ℝ) => e x) (Measure.infinitePi fun _ : X => μ) ∧
      ∀ x : X, (Measure.infinitePi fun _ : X => μ).map (fun e => e x) = μ :=
  ⟨iIndepFun_infinitePi (P := fun _ : X => μ) (X := fun _ => id) fun _ => measurable_id,
    fun x => Measure.infinitePi_map_eval (fun _ : X => μ) x⟩

end CE.StochasticChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The experiment behind Theorem 7.6

Chambers and Echenique, *Revealed Preference Theory*, §7.2.1, pp. 105-106: elements of `X` are drawn
independently and with replacement, each `z` with probability `u(z)`. The event `C(π)` is that the
alternatives are drawn for the first time in the order of the strict preference `π`. Its probability
is the product `ν(π)` of p. 106 (`claim_7_2_drawEvent`), and the events `C(π)` form a partition up
to an event of probability zero (`claim_7_2_drawEvent_partition`).

The events are built one new alternative at a time. Lists are written from the last to the first
alternative, as in the module on cylinders.
-/

namespace CE.StochasticChoice

open MeasureTheory ProbabilityTheory

/-- The event `C(π)` (p. 105): every alternative is drawn, `j x` being the number of the first draw
of `x`, and the alternatives appear for the first time in the order of `π`, the best one first. -/
def drawEvent {X : Type*} [Fintype X] (ω : StrictUtility X) : Set (ℕ → X) :=
  {s | ∃ j : X → ℕ, (∀ x, s (j x) = x ∧ ∀ i < j x, s i ≠ x) ∧ ∀ x y, ω y < ω x → j x < j y}

/-- The event that after `n` draws the alternatives drawn are those of the list `l`, first drawn in
the order of the reversed list, and that the `n`-th draw is the first one of the head of `l`. -/
def drawPrefix {X : Type*} : List X → ℕ → Set (ℕ → X)
  | [], n => {_s | n = 0}
  | x :: l, n => {s | ∃ m i, n = m + i + 1 ∧ s ∈ drawPrefix l m ∧ (∀ k < i, s (m + k) ∈ l) ∧
      s (m + i) = x}

/-- What the event `drawPrefix` means for the first draws. -/
theorem mem_drawPrefix_iff {X : Type*} {l : List X} (hl : l.Nodup) :
    ∀ {n : ℕ} {s : ℕ → X}, s ∈ drawPrefix l n ↔ ∃ j : X → ℕ,
      (∀ x ∈ l, (s (j x) = x ∧ ∀ i < j x, s i ≠ x) ∧ j x < n) ∧ l.Pairwise (fun a b => j b < j a) ∧
        (∀ k < n, s k ∈ l) ∧ (∀ x ∈ l.head?, n = j x + 1) := by
  classical
  induction l with
  | nil =>
    intro n s
    simp only [drawPrefix, Set.mem_ofPred_eq, List.not_mem_nil, false_implies, implies_true,
      List.Pairwise.nil, true_and, List.head?_nil, Option.mem_def, reduceCtorEq, and_true]
    refine ⟨fun h => ⟨fun _ => 0, fun k hk => by omega⟩, fun ⟨_, h⟩ => ?_⟩
    by_contra hn
    exact h 0 (Nat.pos_of_ne_zero hn)
  | cons x l ih =>
    intro n s
    obtain ⟨hxl, hl'⟩ := List.nodup_cons.1 hl
    constructor
    · rintro ⟨m, i, rfl, hs, hk, hx⟩
      obtain ⟨j, h1, h2, h3, -⟩ := (ih hl').1 hs
      have hbefore : ∀ k < m + i, s k ∈ l := by
        intro k hkm
        rcases lt_or_ge k m with h | h
        · exact h3 k h
        · have := hk (k - m) (by omega)
          rwa [Nat.add_sub_cancel' h] at this
      have hne : ∀ y ∈ l, y ≠ x := fun y hy he => hxl (he ▸ hy)
      refine ⟨Function.update j x (m + i), fun y hy => ?_, ?_, fun k hkn => ?_, ?_⟩
      · rcases List.mem_cons.1 hy with rfl | hy
        · rw [Function.update_self]
          exact ⟨⟨hx, fun k hk he => hxl (he ▸ hbefore k hk)⟩, by omega⟩
        · rw [Function.update_of_ne (hne y hy)]
          exact ⟨(h1 y hy).1, by have := (h1 y hy).2; omega⟩
      · rw [List.pairwise_cons]
        refine ⟨fun y hy => ?_, h2.imp_of_mem fun ha hb hab => ?_⟩
        · rw [Function.update_self, Function.update_of_ne (hne y hy)]
          have := (h1 y hy).2
          omega
        · rw [Function.update_of_ne (hne _ ha), Function.update_of_ne (hne _ hb)]
          exact hab
      · rcases (Nat.lt_succ_iff.1 hkn).lt_or_eq with h | rfl
        · exact List.mem_cons_of_mem x (hbefore k h)
        · exact hx ▸ List.mem_cons_self
      · intro y hy
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [← hy, Function.update_self]
    · rintro ⟨j, h1, h2, h3, h4⟩
      rw [List.pairwise_cons] at h2
      have hn : n = j x + 1 := h4 x (by simp)
      have hx := (h1 x List.mem_cons_self).1
      have hbefore : ∀ k < j x, s k ∈ l := by
        intro k hk
        rcases List.mem_cons.1 (h3 k (by omega)) with h | h
        · exact absurd h (hx.2 k hk)
        · exact h
      obtain ⟨m, hm, hmj, hmh⟩ : ∃ m, m ≤ j x ∧ (∀ y ∈ l, j y < m) ∧
          ∀ y ∈ l.head?, m = j y + 1 := by
        cases l with
        | nil => exact ⟨0, Nat.zero_le _, by simp, by simp⟩
        | cons y l =>
          refine ⟨j y + 1, h2.1 y List.mem_cons_self, fun z hz => ?_, by simp⟩
          rcases List.mem_cons.1 hz with rfl | hz
          · omega
          · have := (List.pairwise_cons.1 h2.2).1 z hz
            omega
      refine ⟨m, j x - m, by omega, (ih hl').2 ⟨j, fun y hy =>
        ⟨(h1 y (List.mem_cons_of_mem x hy)).1, hmj y hy⟩, h2.2, fun k hk => hbefore k (by omega),
        hmh⟩, fun k hk => hbefore _ (by omega), ?_⟩
      rw [Nat.add_sub_cancel' hm]
      exact hx.1

/-- The event `drawPrefix l n` depends on the first `n` draws only. -/
theorem drawPrefix_congr {X : Type*} (l : List X) : ∀ {n : ℕ} {s t : ℕ → X},
    (∀ k < n, s k = t k) → s ∈ drawPrefix l n → t ∈ drawPrefix l n := by
  induction l with
  | nil => exact fun _ h => h
  | cons x l ih =>
    rintro n s t h ⟨m, i, rfl, hs, hk, hx⟩
    refine ⟨m, i, rfl, ih (fun k hk => h k (by omega)) hs, fun k hki => ?_, ?_⟩
    · rw [← h _ (by omega)]
      exact hk k hki
    · rw [← h _ (by omega)]
      exact hx

/-- The number of draws in `drawPrefix l n` is determined by the sequence. -/
theorem drawPrefix_unique {X : Type*} {l : List X} (hl : l.Nodup) : ∀ {m n : ℕ} {s : ℕ → X},
    s ∈ drawPrefix l m → s ∈ drawPrefix l n → m = n := by
  induction l with
  | nil => exact fun h1 h2 => Eq.trans h1 (Eq.symm h2)
  | cons x l ih =>
    obtain ⟨hxl, hl'⟩ := List.nodup_cons.1 hl
    rintro _ _ s ⟨m, i, rfl, hs, hk, hx⟩ ⟨m', i', rfl, hs', hk', hx'⟩
    obtain rfl := ih hl' hs hs'
    rcases lt_trichotomy i i' with h | h | h
    · exact absurd (hx ▸ hk' i h) hxl
    · rw [h]
    · exact absurd (hx' ▸ hk i' h) hxl

/-- **One more alternative** (pp. 105-106): the probability of `drawPrefix l m`, followed by `i`
draws of alternatives in `l` and a draw of `x`. -/
theorem drawPrefix_step {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [DecidableEq X] (μ : Measure X) [IsProbabilityMeasure μ] (l : List X) (x : X) (m i : ℕ) :
    (Measure.infinitePi fun _ : ℕ => μ).real
        {s | s ∈ drawPrefix l m ∧ (∀ k < i, s (m + k) ∈ l) ∧ s (m + i) = x} =
      (Measure.infinitePi fun _ : ℕ => μ).real (drawPrefix l m) *
        (μ.real (l.toFinset : Set X) ^ i * μ.real {x}) := by
  let Q : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ => μ
  have hind : iIndepFun (fun (n : ℕ) (s : ℕ → X) => s n) Q :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => id) fun _ => measurable_id
  let I : Finset ℕ := Finset.range m
  let J : Finset ℕ := (Finset.range (i + 1)).map (addLeftEmbedding m)
  have hIJ : Disjoint I J := by
    refine Finset.disjoint_left.2 fun k h1 h2 => ?_
    simp only [I, J, Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply] at h1 h2
    obtain ⟨r, -, rfl⟩ := h2
    omega
  have hIJi := hind.indepFun_finset I J hIJ fun n => measurable_pi_apply n
  have hmI : m ∈ Finset.range (m + 1) := by simp
  let A : Set (I → X) := {f | ∃ s ∈ drawPrefix l m, ∀ k : I, f k = s k}
  have hA : drawPrefix l m = (fun (s : ℕ → X) (k : I) => s k) ⁻¹' A := by
    ext s
    refine ⟨fun h => ⟨s, h, fun _ => rfl⟩, fun ⟨t, ht, h⟩ => drawPrefix_congr l (fun k hk => ?_) ht⟩
    exact (h ⟨k, Finset.mem_range.2 hk⟩).symm
  let t : ℕ → Set X := fun k => if k = m + i then {x} else (l.toFinset : Set X)
  have ht : ∀ k, MeasurableSet (t k) := fun k => (Set.toFinite _).measurableSet
  let B : Set (J → X) := {f | ∀ k : J, f k ∈ t k}
  have hB : {s : ℕ → X | (∀ k < i, s (m + k) ∈ l) ∧ s (m + i) = x} =
      (fun (s : ℕ → X) (k : J) => s k) ⁻¹' B := by
    ext s
    simp only [B, J, t, Set.mem_ofPred_eq, Set.mem_preimage, Subtype.forall, Finset.mem_map,
      Finset.mem_range, addLeftEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩ _ ⟨r, hr, rfl⟩
      split_ifs with h
      · obtain rfl : r = i := by omega
        exact h2
      · simpa using h1 r (by omega)
    · intro h
      refine ⟨fun k hk => ?_, ?_⟩
      · have := h (m + k) ⟨k, by omega, rfl⟩
        rw [ite_eq_right (by omega)] at this
        simpa using this
      · have := h (m + i) ⟨i, by omega, rfl⟩
        rw [ite_eq_left rfl] at this
        exact this
  have hBQ : Q ((fun (s : ℕ → X) (k : J) => s k) ⁻¹' B) =
      μ (l.toFinset : Set X) ^ i * μ {x} := by
    have h1 : (fun (s : ℕ → X) (k : J) => s k) ⁻¹' B = Set.pi (J : Set ℕ) t := by
      ext s
      simp [B, Set.mem_pi]
    rw [h1, Measure.infinitePi_pi _ fun k _ => ht k, Finset.prod_map, Finset.prod_range_succ]
    congr 1
    · rw [Finset.prod_congr rfl fun k hk => by
        rw [show t (addLeftEmbedding m k) = (l.toFinset : Set X) from ite_eq_right (by
          have := Finset.mem_range.1 hk
          simp only [addLeftEmbedding_apply]
          omega)], Finset.prod_const, Finset.card_range]
    · rw [show t (addLeftEmbedding m i) = {x} from ite_eq_left rfl]
  have hset : {s | s ∈ drawPrefix l m ∧ (∀ k < i, s (m + k) ∈ l) ∧ s (m + i) = x} =
      drawPrefix l m ∩ {s : ℕ → X | (∀ k < i, s (m + k) ∈ l) ∧ s (m + i) = x} := rfl
  change Q.real _ = Q.real _ * _
  rw [hset, hB, measureReal_def]
  conv_lhs => rw [hA]
  rw [hIJi.measure_inter_preimage_eq_mul _ _ (Set.toFinite A).measurableSet
    (Set.toFinite B).measurableSet, ← hA, hBQ, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow]
  rfl

/-- The events `drawPrefix` are measurable. -/
theorem measurableSet_drawPrefix {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (l : List X) (n : ℕ) : MeasurableSet (drawPrefix l n) := by
  have : drawPrefix l n = (fun (s : ℕ → X) (k : Fin n) => s k) ⁻¹'
      {f | ∃ s ∈ drawPrefix l n, ∀ k : Fin n, f k = s k} := by
    ext s
    refine ⟨fun h => ⟨s, h, fun _ => rfl⟩, fun ⟨t, ht, h⟩ => drawPrefix_congr l (fun k hk => ?_) ht⟩
    exact (h ⟨k, hk⟩).symm
  rw [this]
  exact (Set.toFinite _).measurableSet.preimage
    (Measurable.of_eval fun k => measurable_pi_apply _)

/-- **The probability that the first draws follow a d-sequence** (pp. 105-106): summing over the
numbers of the draws gives the product of Luce's conditional probabilities. -/
theorem hasSum_drawPrefix {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hpos : ∀ x, 0 < μ.real {x}) {l : List X} (hl : l.Nodup) :
    HasSum (fun n => (Measure.infinitePi fun _ : ℕ => μ).real (drawPrefix l n))
      (pathWeight (luceStep fun x => μ.real {x}) l) := by
  let Q : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ => μ
  induction l with
  | nil =>
    have h := hasSum_ite_eq (0 : ℕ) (1 : ℝ)
    refine h.congr_fun fun n => ?_
    by_cases hn : n = 0
    · simp [drawPrefix, hn]
    · simp [drawPrefix, hn]
  | cons x l ih =>
    obtain ⟨hxl, hl'⟩ := List.nodup_cons.1 hl
    have hsum : ∑ y ∈ l.toFinsetᶜ, μ.real {y} = 1 - μ.real (l.toFinset : Set X) := by
      rw [← probReal_compl_eq_one_sub (Set.toFinite _).measurableSet, ← Finset.coe_compl,
        sum_measureReal_singleton]
    have hlt : μ.real (l.toFinset : Set X) < 1 := by
      have : 0 < ∑ y ∈ l.toFinsetᶜ, μ.real {y} :=
        Finset.sum_pos (fun y _ => hpos y) ⟨x, by simpa using hxl⟩
      linarith
    have hgeo := (hasSum_geometric_of_lt_one measureReal_nonneg hlt).mul_right (μ.real {x})
    have hprod := (ih hl').mul hgeo ((ih hl').summable.mul_of_nonneg hgeo.summable
      (fun _ => measureReal_nonneg) fun _ =>
        mul_nonneg (pow_nonneg measureReal_nonneg _) measureReal_nonneg)
    have hval : pathWeight (luceStep fun x => μ.real {x}) l *
        ((1 - μ.real (l.toFinset : Set X))⁻¹ * μ.real {x}) =
          pathWeight (luceStep fun x => μ.real {x}) (x :: l) := by
      rw [pathWeight, luceStep, hsum]
      ring
    rw [hval] at hprod
    let e : ℕ × ℕ → ℕ := fun p => p.1 + p.2 + 1
    let D : ℕ × ℕ → Set (ℕ → X) := fun p =>
      {s | s ∈ drawPrefix l p.1 ∧ (∀ k < p.2, s (p.1 + k) ∈ l) ∧ s (p.1 + p.2) = x}
    have hDval : ∀ p : ℕ × ℕ, Q.real (D p) = Q.real (drawPrefix l p.1) *
        (μ.real (l.toFinset : Set X) ^ p.2 * μ.real {x}) := fun p => drawPrefix_step μ l x p.1 p.2
    have hDm : ∀ p, MeasurableSet (D p) := by
      intro p
      refine (measurableSet_drawPrefix l p.1).inter (MeasurableSet.inter ?_ ?_)
      · have : {s : ℕ → X | ∀ k < p.2, s (p.1 + k) ∈ l} =
            ⋂ k ∈ Finset.range p.2, (fun s : ℕ → X => s (p.1 + k)) ⁻¹' {y | y ∈ l} := by
          ext s
          simp
        change MeasurableSet {s : ℕ → X | ∀ k < p.2, s (p.1 + k) ∈ l}
        rw [this]
        exact Finset.measurableSet_biInter _ fun k _ =>
          (Set.toFinite _).measurableSet.preimage (measurable_pi_apply _)
      · exact (measurableSet_singleton x).preimage (measurable_pi_apply (p.1 + p.2))
    have hDd : ∀ p q, p ≠ q → Disjoint (D p) (D q) := by
      rintro ⟨m, i⟩ ⟨m', i'⟩ hne
      refine Set.disjoint_left.2 ?_
      rintro s ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
      obtain rfl : m = m' := drawPrefix_unique hl' h1 h1'
      refine hne ?_
      rcases lt_trichotomy i i' with h | h | h
      · exact absurd (h3 ▸ h2' i h) hxl
      · rw [h]
      · exact absurd (h3' ▸ h2 i' h) hxl
    have hunion : ∀ n, drawPrefix (x :: l) n =
        ⋃ p ∈ Finset.antidiagonal (n - 1), if n = 0 then ∅ else D p := by
      intro n
      ext s
      simp only [drawPrefix, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop,
        Finset.mem_antidiagonal, Prod.exists]
      constructor
      · rintro ⟨m, i, rfl, h⟩
        exact ⟨m, i, by omega, h⟩
      · rintro ⟨m, i, h1, h2⟩
        split_ifs at h2 with h0
        · exact absurd h2 (Set.notMem_empty s)
        · exact ⟨m, i, by omega, h2⟩
    have hterm : ∀ n, Q.real (drawPrefix (x :: l) (n + 1)) =
        ∑ p ∈ Finset.antidiagonal n, Q.real (D p) := by
      intro n
      rw [hunion]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      exact measureReal_biUnion_finset (fun p _ q _ hne => hDd p q hne) fun p _ => hDm p
    have hzero : Q.real (drawPrefix (x :: l) 0) = 0 := by
      rw [hunion]
      simp
    change HasSum (fun n => Q.real (drawPrefix (x :: l) n)) _
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, hzero, sub_zero]
    simp only [hterm]
    have hprod' : HasSum (fun p : ℕ × ℕ => Q.real (D p))
        (pathWeight (luceStep fun x => μ.real {x}) (x :: l)) := hprod.congr_fun hDval
    have hs := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 hprod'
    refine (hs.sigma fun n => hasSum_fintype _).congr_fun fun n => ?_
    exact (Finset.sum_coe_sort (Finset.antidiagonal n) fun p => Q.real (D p)).symm

/-- The event `C(π)` in terms of the events `drawPrefix` for the list of all alternatives. -/
theorem drawEvent_eq_iUnion {X : Type*} [Fintype X] [DecidableEq X] {ω : StrictUtility X}
    {l : List X} (hl : l.Nodup) (hall : ∀ x, x ∈ l) (hω : ω ∈ cylinder l) :
    drawEvent ω = ⋃ n, drawPrefix l n := by
  have hpw : l.Pairwise fun a b => ω a < ω b := by
    simp only [cylinder, Finset.mem_filter] at hω
    exact hω.2.1
  ext s
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨j, h1, h2⟩
    have hpwj : l.Pairwise fun a b => j b < j a := hpw.imp fun h => h2 _ _ h
    cases l with
    | nil => exact ⟨0, rfl⟩
    | cons x l =>
      refine ⟨j x + 1, (mem_drawPrefix_iff hl).2 ⟨j, fun y hy => ⟨h1 y, ?_⟩, hpwj,
        fun k _ => hall _, by simp⟩⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · omega
      · have := (List.pairwise_cons.1 hpwj).1 y hy
        omega
  · rintro ⟨n, hn⟩
    obtain ⟨j, h1, h2, -, -⟩ := (mem_drawPrefix_iff hl).1 hn
    refine ⟨j, fun x => (h1 x (hall x)).1, fun x y hxy => ?_⟩
    have h3 : l.Pairwise fun a b => ω a < ω b ∧ j b < j a := hpw.and h2
    let R : X → X → Prop := fun a b => (ω a < ω b → j b < j a) ∧ (ω b < ω a → j a < j b)
    have h4 : l.Pairwise R :=
      h3.imp fun h => ⟨fun _ => h.2, fun h' => absurd h' (lt_asymm h.1)⟩
    have : Std.Symm R := ⟨fun a b h => ⟨h.2, h.1⟩⟩
    exact (h4.forall_of_forall (fun a _ => ⟨fun h => absurd h (lt_irrefl _),
      fun h => absurd h (lt_irrefl _)⟩) (hall y) (hall x)).1 hxy

/-- **The probability of `C(π)`** (pp. 105-106): if elements of `X` are drawn independently, each
`x` with probability `u(x) > 0`, then the alternatives are first drawn in the order of `π` with
probability `ν(π) = ∏_k u(x_k^π) / ∑_{l ≥ k} u(x_l^π)`. -/
theorem claim_7_2_drawEvent {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hpos : ∀ x, 0 < μ.real {x}) (ω : StrictUtility X) :
    (Measure.infinitePi fun _ : ℕ => μ).real (drawEvent ω) =
      luceDistribution (fun x => μ.real {x}) ω := by
  obtain ⟨s, hs1, hs2⟩ := exists_sorting (Finset.univ : Finset X)
  obtain ⟨hl, hu⟩ := mem_dSequences.1 (hs1 ω)
  have hall : ∀ x, x ∈ s ω := fun x => List.mem_toFinset.1 (hu ▸ Finset.mem_univ x)
  have hω : ω ∈ cylinder (s ω) := (hs2 _ (hs1 ω) ω).2 ⟨by simp [upperEvent], rfl⟩
  rw [drawEvent_eq_iUnion hl hall hω, measureReal_def, measure_iUnion
    (fun m n hne => Set.disjoint_left.2 fun t h1 h2 => hne (drawPrefix_unique hl h1 h2))
    fun n => measurableSet_drawPrefix _ n, ENNReal.tsum_toReal_eq fun n => measure_ne_top _ _]
  refine (hasSum_drawPrefix μ hpos hl).tsum_eq.trans ?_
  rw [pathWeight_eq_prod _ hl hω, hu]
  rfl

/-- **The events `C(π)` form a partition** (p. 105), up to an event of probability zero: they are
pairwise disjoint and their probabilities sum to one. -/
theorem claim_7_2_drawEvent_partition {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hpos : ∀ x, 0 < μ.real {x}) :
    (∀ ω ρ : StrictUtility X, ω ≠ ρ → Disjoint (drawEvent ω) (drawEvent ρ)) ∧
      ∑ ω : StrictUtility X, (Measure.infinitePi fun _ : ℕ => μ).real (drawEvent ω) = 1 := by
  constructor
  · intro ω ρ hne
    refine Set.disjoint_left.2 ?_
    rintro s ⟨j, h1, h2⟩ ⟨j', h1', h2'⟩
    have hj : j = j' := by
      funext x
      rcases lt_trichotomy (j x) (j' x) with h | h | h
      · exact absurd (h1 x).1 ((h1' x).2 _ h)
      · exact h
      · exact absurd (h1' x).1 ((h1 x).2 _ h)
    subst hj
    refine hne (strictUtility_ext_of_lt fun x y => ?_)
    have key : ∀ {σ τ : StrictUtility X}, (∀ x y, σ y < σ x → j x < j y) →
        (∀ x y, τ y < τ x → j x < j y) → ∀ x y, σ x < σ y → τ x < τ y := by
      intro σ τ hσ hτ x y h
      by_contra hn
      rcases (not_lt.1 hn).lt_or_eq with h3 | h3
      · exact lt_asymm (hσ y x h) (hτ x y h3)
      · exact lt_irrefl _ (τ.injective h3 ▸ h)
    exact ⟨key h2 h2' x y, key h2' h2 x y⟩
  · simp only [claim_7_2_drawEvent μ hpos]
    exact (theorem_7_6_distribution (luceSystem_index _ hpos)).1.2

/-- For every positive `u` with `∑ₓ u(x) = 1` there is a distribution of a single draw that gives
each `x` the probability `u(x)`, so the results on draws apply to every normalised index. -/
theorem exists_draw_distribution {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {u : X → ℝ} (hu : ∀ x, 0 ≤ u x) (hsum : ∑ x, u x = 1) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ x, μ.real {x} = u x := by
  classical
  let μ : Measure X := ∑ x, ENNReal.ofReal (u x) • Measure.dirac x
  have hμ : ∀ T : Set X, MeasurableSet T → μ T = ENNReal.ofReal (∑ x, T.indicator u x) := by
    intro T hT
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => Set.indicator_nonneg (fun x _ => hu x) x]
    simp only [μ, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Measure.dirac_apply' _ hT]
    by_cases h : x ∈ T <;> simp [h]
  refine ⟨μ, ⟨?_⟩, fun x => ?_⟩
  · rw [hμ _ MeasurableSet.univ]
    simp [hsum]
  · rw [measureReal_def, hμ _ (measurableSet_singleton x), ENNReal.toReal_ofReal
      (Finset.sum_nonneg fun x _ => Set.indicator_nonneg (fun x _ => hu x) x)]
    simp [Set.indicator_apply]

/-- **Theorem 7.6 with the book's distribution** (pp. 105-106): let the system conform to Luce's
model with index `u`, `∑ₓ u(x) = 1`, and let `μ` give each `x` the probability `u(x)`. Then
`π ↦ Pr(C(π))` is a distribution over strict preferences that rationalizes the system. -/
theorem theorem_7_6_draws {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {C : ChoiceProbabilities X} {u : X → ℝ} (h : LuceIndex C u)
    (μ : Measure X) [IsProbabilityMeasure μ] (hμ : ∀ x, μ.real {x} = u x) :
    Rationalizes Set.univ C.P
      fun ω => (Measure.infinitePi fun _ : ℕ => μ).real (drawEvent ω) := by
  have h1 : (fun x => μ.real {x}) = u := funext hμ
  have hpos : ∀ x, 0 < μ.real {x} := fun x => hμ x ▸ luce_index_pos h x
  have h2 := theorem_7_6_distribution h
  rw [← h1] at h2
  exact (funext (claim_7_2_drawEvent μ hpos) : _ = _) ▸ h2

/-- The events are not a partition of the set of all sequences: with two alternatives or more, a
constant sequence is in no `C(π)`. -/
theorem claim_7_2_drawEvent_not_cover {X : Type*} [Fintype X] {x y : X} (hxy : x ≠ y)
    (ω : StrictUtility X) : (fun _ : ℕ => x) ∉ drawEvent ω := by
  rintro ⟨j, h1, -⟩
  exact hxy (h1 y).1

end CE.StochasticChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Gumbel distribution

Chambers and Echenique, *Revealed Preference Theory*, §7.2.2, pp. 106-108: the distribution function
`G(x) = exp(-α exp(-x))`, `α > 0` (`α = 1` in Proposition 7.7), is a distribution function; the
Gumbel distribution is the law of `-log δ` for an exponentially distributed `δ` with rate `α`.
-/

namespace CE.StochasticChoice

open MeasureTheory ProbabilityTheory Filter Topology

/-- The **Gumbel distribution** with parameter `α`: the law of `-log δ` where `δ` has the
exponential distribution with rate `α`. -/
noncomputable def gumbelMeasure (α : ℝ) : Measure ℝ := (expMeasure α).map fun d => -Real.log d

/-- The Gumbel distribution is a probability measure. -/
theorem isProbabilityMeasure_gumbel {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (gumbelMeasure α) := by
  have := isProbabilityMeasure_expMeasure hα
  exact inferInstanceAs (IsProbabilityMeasure ((expMeasure α).map _))

/-- Integrals with respect to the exponential distribution. -/
theorem integral_expMeasure {α : ℝ} (hα : 0 < α) (g : ℝ → ℝ) :
    ∫ d, g d ∂expMeasure α = ∫ d in Set.Ioi 0, α * Real.exp (-(α * d)) * g d := by
  have h1 : expMeasure α = volume.withDensity (exponentialPDF α) := rfl
  have h2 : Measurable (exponentialPDF α) := (measurable_exponentialPDFReal α).ennreal_ofReal
  rw [h1, integral_withDensity_eq_integral_toReal_smul h2
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_Ici_eq_integral_Ioi,
    ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun d => ?_)
  dsimp only
  by_cases hd : 0 ≤ d
  · rw [Set.indicator_of_mem (Set.mem_Ici.2 hd), exponentialPDF_of_nonneg hd,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  · rw [Set.indicator_of_notMem (by simpa using hd), exponentialPDF_of_neg (not_le.1 hd)]
    simp

/-- Integrals with respect to the Gumbel distribution, in the variable `δ = e^{-x}` (p. 107). -/
theorem integral_gumbel {α : ℝ} (hα : 0 < α) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ x, g x ∂gumbelMeasure α =
      ∫ d in Set.Ioi 0, α * Real.exp (-(α * d)) * g (-Real.log d) := by
  rw [gumbelMeasure, integral_map (φ := fun d => -Real.log d)
    Real.measurable_log.neg.aemeasurable hg.aestronglyMeasurable,
    integral_expMeasure hα]

/-- **The distribution function of the Gumbel distribution** is `G(x) = exp(-α exp(-x))`. -/
theorem gumbel_real_Iic {α : ℝ} (hα : 0 < α) (x : ℝ) :
    (gumbelMeasure α).real (Set.Iic x) = Real.exp (-α * Real.exp (-x)) := by
  rw [← integral_indicator_one measurableSet_Iic, integral_gumbel hα
    (measurable_one.indicator measurableSet_Iic)]
  have h1 : ∀ d ∈ Set.Ioi (0 : ℝ), α * Real.exp (-(α * d)) *
      (Set.Iic x).indicator (1 : ℝ → ℝ) (-Real.log d) =
        (Set.Ici (Real.exp (-x))).indicator (fun d => α * Real.exp (-α * d)) d := by
    intro d hd
    have h : -Real.log d ∈ Set.Iic x ↔ d ∈ Set.Ici (Real.exp (-x)) := by
      rw [Set.mem_Iic, Set.mem_Ici, neg_le, Real.le_log_iff_exp_le hd]
    by_cases hm : d ∈ Set.Ici (Real.exp (-x))
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (h.2 hm), Pi.one_apply, mul_one, neg_mul]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem fun h' => hm (h.1 h'), mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi h1, setIntegral_indicator measurableSet_Ici,
    Set.inter_eq_right.2 (show Set.Ici (Real.exp (-x)) ⊆ Set.Ioi 0 from
      fun d hd => lt_of_lt_of_le (Real.exp_pos _) hd),
    integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hα)]
  field_simp

/-- The distribution function in Mathlib's sense. -/
theorem cdf_gumbel {α : ℝ} (hα : 0 < α) (x : ℝ) :
    cdf (gumbelMeasure α) x = Real.exp (-α * Real.exp (-x)) := by
  have := isProbabilityMeasure_gumbel hα
  rw [cdf_eq_real, gumbel_real_Iic hα]

/-- A probability measure with distribution function `exp(-α exp(-x))` is the Gumbel
distribution. -/
theorem eq_gumbel_of_cdf {α : ℝ} (hα : 0 < α) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ∀ x, cdf μ x = Real.exp (-α * Real.exp (-x))) : μ = gumbelMeasure α := by
  have := isProbabilityMeasure_gumbel hα
  refine Measure.eq_of_cdf μ _ ?_
  ext x
  rw [h, cdf_gumbel hα]

/-- **`G(x) = exp(-α exp(-x))` is a distribution function** (pp. 107-108): it is strictly increasing
and continuous, with limits zero at `-∞` and one at `+∞`. -/
theorem claim_7_2_gumbel_is_cdf {α : ℝ} (hα : 0 < α) :
    StrictMono (fun x : ℝ => Real.exp (-α * Real.exp (-x))) ∧
      Continuous (fun x : ℝ => Real.exp (-α * Real.exp (-x))) ∧
      Tendsto (fun x : ℝ => Real.exp (-α * Real.exp (-x))) atBot (𝓝 0) ∧
      Tendsto (fun x : ℝ => Real.exp (-α * Real.exp (-x))) atTop (𝓝 1) := by
  refine ⟨fun x y hxy => ?_, by fun_prop, ?_, ?_⟩
  · have := Real.exp_lt_exp.2 (neg_lt_neg hxy)
    exact Real.exp_lt_exp.2 (by nlinarith)
  · refine Real.tendsto_exp_atBot.comp ?_
    exact (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).const_mul_atTop_of_neg
      (neg_lt_zero.2 hα)
  · have h : Tendsto (fun x : ℝ => -α * Real.exp (-x)) atTop (𝓝 (-α * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (-α)
    rw [mul_zero] at h
    have h2 := (Real.continuous_exp.tendsto 0).comp h
    rw [Real.exp_zero] at h2
    exact h2

/-- The Gumbel distribution has no atoms. -/
theorem gumbel_noAtoms {α : ℝ} (hα : 0 < α) : NullSingletonClass (gumbelMeasure α) := by
  have := isProbabilityMeasure_gumbel hα
  refine ⟨fun x => ?_⟩
  have hc : ⇑(cdf (gumbelMeasure α)) = fun x : ℝ => Real.exp (-α * Real.exp (-x)) :=
    funext (cdf_gumbel hα)
  rw [← measure_cdf (gumbelMeasure α), StieltjesFunction.measure_singleton, hc,
    ((claim_7_2_gumbel_is_cdf hα).2.1.continuousAt.continuousWithinAt).leftLim_eq, sub_self,
    ENNReal.ofReal_zero]

/-- **Exponentials of Gumbel shocks** (proof of Proposition 7.7, p. 107): `δ = e^{-ε}` satisfies
`Pr(δ ≤ a) = 1 - e^{-a}` for `a ≥ 0` if `ε` has the distribution function `exp(-exp(-x))`. -/
theorem claim_7_2_exp_neg_gumbel {a : ℝ} (ha : 0 ≤ a) :
    (gumbelMeasure 1).real {e | Real.exp (-e) ≤ a} = 1 - Real.exp (-a) := by
  have h1 := isProbabilityMeasure_gumbel one_pos
  have := gumbel_noAtoms one_pos
  rcases ha.eq_or_lt with rfl | ha
  · have : {e : ℝ | Real.exp (-e) ≤ 0} = ∅ := by
      ext e
      simp [Real.exp_pos]
    rw [this]
    simp
  · have h2 : {e : ℝ | Real.exp (-e) ≤ a} = (Set.Iio (-Real.log a))ᶜ := by
      ext e
      rw [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Iio, not_lt, neg_le,
        Real.le_log_iff_exp_le ha]
    rw [h2, probReal_compl_eq_one_sub measurableSet_Iio, measureReal_congr Iio_ae_eq_Iic,
      gumbel_real_Iic one_pos, neg_neg, Real.exp_log ha, neg_one_mul]

end CE.StochasticChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Luce's model and the logit model

Chambers and Echenique, *Revealed Preference Theory*, §7.2.2, pp. 106-107: the logistic form of
binary choice probabilities, equation (7.12), and Proposition 7.7: independent Gumbel shocks to
utility generate Luce's model.

The set `X` is arbitrary, not only finite, as the book allows from p. 107 on. The shocks are any
independent random variables with the given distribution; `gumbelMeasure 1` on `ℝ^X` is an instance.
-/

namespace CE.StochasticChoice

open MeasureTheory ProbabilityTheory Filter Topology

variable {X : Type*} [DecidableEq X]

/-! ### The logit form -/

/-- **The logistic function is a distribution function** (p. 106): `φ(t) = e^t / (1 + e^t)` is
strictly increasing and continuous, with limits zero and one. -/
theorem claim_7_2_logistic_is_cdf :
    (∀ t : ℝ, Real.sigmoid t = Real.exp t / (1 + Real.exp t)) ∧ StrictMono Real.sigmoid ∧
      Continuous Real.sigmoid ∧ Tendsto Real.sigmoid atBot (𝓝 0) ∧
        Tendsto Real.sigmoid atTop (𝓝 1) := by
  refine ⟨fun t => ?_, Real.sigmoid_strictMono, (by fun_prop), Real.tendsto_sigmoid_atBot,
    Real.tendsto_sigmoid_atTop⟩
  rw [Real.sigmoid_def, Real.exp_neg]
  have := Real.exp_pos t
  field_simp
  ring

/-- **The logistic form of binary choice** (p. 106): in a Luce model with index `u` and
`v(x) = log u(x)`, for `x ≠ y`, `q_{x,y} = u(x) / (u(x) + u(y))
= e^{v(x)-v(y)} / (1 + e^{v(x)-v(y)}) = φ(v(x) - v(y))`. -/
theorem claim_7_2_logistic {C : ChoiceProbabilities X} {u : X → ℝ} (h : LuceIndex C u) {x y : X}
    (hxy : x ≠ y) :
    binaryProb C x y = u x / (u x + u y) ∧
      binaryProb C x y = Real.exp (Real.log (u x) - Real.log (u y)) /
        (1 + Real.exp (Real.log (u x) - Real.log (u y))) ∧
      binaryProb C x y = Real.sigmoid (Real.log (u x) - Real.log (u y)) := by
  have hx := luce_index_pos h x
  have hy := luce_index_pos h y
  have h1 : binaryProb C x y = u x / (u x + u y) := by
    rw [binaryProb, h.2 _ x (by simp), Finset.sum_pair hxy]
  have h2 : u x / (u x + u y) = Real.exp (Real.log (u x) - Real.log (u y)) /
      (1 + Real.exp (Real.log (u x) - Real.log (u y))) := by
    rw [Real.exp_sub, Real.exp_log hx, Real.exp_log hy]
    field_simp
    ring
  exact ⟨h1, h1.trans h2, (h1.trans h2).trans (claim_7_2_logistic_is_cdf.1 _).symm⟩

omit [DecidableEq X] in
/-- **Equation (7.12)** (Chambers-Echenique, p. 106): in a Luce model with index `u` and
`v = log u`, `P_A(x) = e^{v(x)} / ∑_{y ∈ A} e^{v(y)}`. -/
theorem equation_7_12 {C : ChoiceProbabilities X} {u : X → ℝ} (h : LuceIndex C u) {A : Finset X}
    {x : X} (hx : x ∈ A) :
    C.P A x = Real.exp (Real.log (u x)) / ∑ y ∈ A, Real.exp (Real.log (u y)) := by
  rw [h.2 A x hx, Real.exp_log (luce_index_pos h x)]
  congr 1
  exact Finset.sum_congr rfl fun y _ => (Real.exp_log (luce_index_pos h y)).symm

/-! ### Independent shocks to utility -/

/-- **Choice with independent shocks, weak inequalities** (p. 107): the probability that `x` has the
highest utility `v + ε` in `A`, ties included, is `∫ ∏_{y ∈ A, y ≠ x} G(v(x) - v(y) + t) dG(t)`. -/
theorem weak_choice_eq_integral {S : Type*} [MeasurableSpace S] {Q : Measure S} {ε : X → S → ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hind : iIndepFun ε Q)
    (hε : ∀ x, Measurable (ε x)) (hlaw : ∀ x, Q.map (ε x) = μ) (v : X → ℝ) (A : Finset X)
    (x : X) : Q.real {s | ∀ y ∈ A, v y + ε y s ≤ v x + ε x s} =
      ∫ t, ∏ y ∈ A.erase x, μ.real (Set.Iic (v x - v y + t)) ∂μ := by
  rw [← iid_probability hind hε hlaw (fun y t => Set.Iic (v x - v y + t))
    (fun y => measurableSet_le measurable_snd (measurable_const.add measurable_fst)) A x]
  congr 1
  ext s
  constructor
  · intro h y hy
    have := h y (Finset.mem_of_mem_erase hy)
    exact Set.mem_Iic.2 (by linarith)
  · intro h y hy
    rcases eq_or_ne y x with rfl | hyx
    · exact le_rfl
    · have := Set.mem_Iic.1 (h y (Finset.mem_erase.2 ⟨hyx, hy⟩))
      linarith

/-- **Choice with independent shocks, strict inequalities** (p. 107): the probability that `x` has a
higher utility `v + ε` than every other element of `A`. -/
theorem strict_choice_eq_integral {S : Type*} [MeasurableSpace S] {Q : Measure S}
    {ε : X → S → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] (hind : iIndepFun ε Q)
    (hε : ∀ x, Measurable (ε x)) (hlaw : ∀ x, Q.map (ε x) = μ) (v : X → ℝ) (A : Finset X)
    (x : X) : Q.real {s | ∀ y ∈ A, y ≠ x → v y + ε y s < v x + ε x s} =
      ∫ t, ∏ y ∈ A.erase x, μ.real (Set.Iio (v x - v y + t)) ∂μ := by
  rw [← iid_probability hind hε hlaw (fun y t => Set.Iio (v x - v y + t))
    (fun y => measurableSet_lt measurable_snd (measurable_const.add measurable_fst)) A x]
  congr 1
  ext s
  constructor
  · intro h y hy
    have := h y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)
    exact Set.mem_Iio.2 (by linarith)
  · intro h y hy hyx
    have := Set.mem_Iio.1 (h y (Finset.mem_erase.2 ⟨hyx, hy⟩))
    linarith

omit [DecidableEq X] in
/-- **The logit model** (Proposition 7.7, p. 107), the value of the choice probabilities: for
independent shocks with the Gumbel distribution of parameter `α`, the probability that `x` has the
highest utility `v + ε` in `A` is `e^{v(x)} / ∑_{y ∈ A} e^{v(y)}`. -/
theorem gumbel_choice_probability {S : Type*} [MeasurableSpace S] {Q : Measure S}
    {ε : X → S → ℝ} {α : ℝ} (hα : 0 < α) (hind : iIndepFun ε Q) (hε : ∀ x, Measurable (ε x))
    (hlaw : ∀ x, Q.map (ε x) = gumbelMeasure α) (v : X → ℝ) {A : Finset X} {x : X} (hx : x ∈ A) :
    Q.real {s | ∀ y ∈ A, v y + ε y s ≤ v x + ε x s} =
      Real.exp (v x) / ∑ y ∈ A, Real.exp (v y) := by
  classical
  have := isProbabilityMeasure_gumbel hα
  rw [weak_choice_eq_integral hind hε hlaw v A x]
  have h1 : ∀ t, ∏ y ∈ A.erase x, (gumbelMeasure α).real (Set.Iic (v x - v y + t)) =
      Real.exp (-α * Real.exp (-t) * ∑ y ∈ A.erase x, Real.exp (v y - v x)) := by
    intro t
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [gumbel_real_Iic hα, mul_assoc, ← Real.exp_add]
    congr 3
    ring
  simp only [h1]
  have hm : Measurable fun t : ℝ =>
      Real.exp (-α * Real.exp (-t) * ∑ y ∈ A.erase x, Real.exp (v y - v x)) := by fun_prop
  rw [integral_gumbel hα hm]
  have h0 : 0 ≤ ∑ y ∈ A.erase x, Real.exp (v y - v x) :=
    Finset.sum_nonneg fun y _ => (Real.exp_pos _).le
  have h2 : ∀ d ∈ Set.Ioi (0 : ℝ), α * Real.exp (-(α * d)) * Real.exp (-α *
      Real.exp (- -Real.log d) * ∑ y ∈ A.erase x, Real.exp (v y - v x)) =
        α * Real.exp (-(α * (1 + ∑ y ∈ A.erase x, Real.exp (v y - v x))) * d) := by
    intro d hd
    rw [neg_neg, Real.exp_log hd, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h2, integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.2 (mul_pos hα (by linarith)))]
  have h3 : ∑ y ∈ A, Real.exp (v y) =
      Real.exp (v x) * (1 + ∑ y ∈ A.erase x, Real.exp (v y - v x)) := by
    rw [← Finset.add_sum_erase A _ hx, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have h4 := Real.exp_pos (v x)
  rw [h3, mul_zero, Real.exp_zero]
  field_simp

omit [DecidableEq X] in
/-- **Proposition 7.7** (Holman and Marley; Chambers-Echenique, p. 107): let `ε(x)`, `x ∈ X`, be
independent with distribution function `G(a) = exp(-exp(-a))`, and let
`P_A(x) = Pr(v(y) + ε(y) ≤ v(x) + ε(x) for all y ∈ A)`. Then the system conforms to Luce's model
with index `u(x) = e^{v(x)}`. -/
theorem proposition_7_7 {S : Type*} [MeasurableSpace S] {Q : Measure S} {ε : X → S → ℝ}
    (hind : iIndepFun ε Q) (hε : ∀ x, Measurable (ε x))
    (hG : ∀ x a, Q.real {s | ε x s ≤ a} = Real.exp (-Real.exp (-a))) (v : X → ℝ)
    {C : ChoiceProbabilities X}
    (hC : ∀ A : Finset X, ∀ x ∈ A, C.P A x = Q.real {s | ∀ y ∈ A, v y + ε y s ≤ v x + ε x s}) :
    LuceIndex C fun x => Real.exp (v x) := by
  have hprob := hind.isProbabilityMeasure
  have hlaw : ∀ x, Q.map (ε x) = gumbelMeasure 1 := by
    intro x
    refine eq_gumbel_of_cdf one_pos fun a => ?_
    rw [cdf_eq_real, map_measureReal_apply (hε x) measurableSet_Iic, neg_one_mul]
    exact hG x a
  exact ⟨fun x => (Real.exp_pos _).le, fun A x hx =>
    (hC A x hx).trans (gumbel_choice_probability one_pos hind hε hlaw v hx)⟩

omit [DecidableEq X] in
/-- **The logit system exists** (Proposition 7.7, p. 107): independent Gumbel shocks exist on `ℝ^X`
for every set `X`, and the probabilities `Pr(v(y) + ε(y) ≤ v(x) + ε(x) for all y ∈ A)` form a system
of choice probabilities, which conforms to Luce's model with index `e^v`. -/
theorem proposition_7_7_exists (v : X → ℝ) :
    ∃ C : ChoiceProbabilities X, (∀ A : Finset X, ∀ x ∈ A, C.P A x =
        (Measure.infinitePi fun _ : X => gumbelMeasure 1).real
          {e | ∀ y ∈ A, v y + e y ≤ v x + e x}) ∧ LuceIndex C fun x => Real.exp (v x) := by
  classical
  have := isProbabilityMeasure_gumbel one_pos
  have hu : ∀ x, 0 < Real.exp (v x) := fun x => Real.exp_pos _
  obtain ⟨hind, hlaw⟩ := canonical_shocks (X := X) (gumbelMeasure 1)
  refine ⟨luceSystem _ hu, fun A x hx => ?_, luceSystem_index _ hu⟩
  rw [(luceSystem_index _ hu).2 A x hx]
  exact (gumbel_choice_probability one_pos hind (fun x => measurable_pi_apply x) hlaw v hx).symm

omit [DecidableEq X] in
/-- **Differences of Gumbel shocks are logistic** (p. 106): for independent `ε(x)`, `ε(y)` with the
Gumbel distribution, `Pr(ε(y) - ε(x) ≤ t) = φ(t)`. So `q_{x,y}` is the probability that a logistic
random variable is below `v(x) - v(y)`. -/
theorem claim_7_2_gumbel_difference {S : Type*} [MeasurableSpace S] {Q : Measure S}
    {ε : X → S → ℝ} (hind : iIndepFun ε Q) (hε : ∀ x, Measurable (ε x))
    (hlaw : ∀ x, Q.map (ε x) = gumbelMeasure 1) {x y : X} (hxy : x ≠ y) (t : ℝ) :
    Q.real {s | ε y s - ε x s ≤ t} = Real.sigmoid t := by
  classical
  have h := gumbel_choice_probability one_pos hind hε hlaw (fun z => if z = x then t else 0)
    (A := {x, y}) (x := x) (by simp)
  rw [Finset.sum_pair hxy, ite_eq_left rfl, ite_eq_right hxy.symm, Real.exp_zero, add_comm] at h
  rw [claim_7_2_logistic_is_cdf.1, ← h]
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, le_refl, true_and, ite_eq_right hxy.symm, ite_true]
  constructor <;> intro h <;> linarith

end CE.StochasticChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# McFadden's uniqueness theorem for the logit model

Chambers and Echenique, *Revealed Preference Theory*, §7.2.2, pp. 107-109: choice probabilities
generated by a utility `v` and independent shocks with a common distribution, translation complete
distributions, and Proposition 7.8: if `v` is onto `ℝ`, the distribution is translation complete and
the choice probabilities are those of Luce's model with index `e^v`, then the distribution function
is `exp(-α exp(-x))` for some `α > 0`.

Points on which the text is not explicit:

* "`x` is chosen if `v(y) + ε(y) < v(x) + ε(x)` for all `y ∈ A`" is read with `y ≠ x`. Since the
  probabilities over `A` sum to one, ties have probability zero, and the definition with weak
  inequalities gives the same numbers (`GeneratedFrom.weak`).
* Translation completeness quantifies over functions for which the integral makes sense. Only
  bounded Borel functions are used here, which makes the hypothesis weaker and the theorem stronger.
* "`f = 0` a.s." may be read with respect to Lebesgue measure (`TranslationComplete`) or to the
  distribution itself (`TranslationCompleteAE`). The second property implies the first, and the
  first is enough for Proposition 7.8.
-/

namespace CE.StochasticChoice

open MeasureTheory ProbabilityTheory Filter Topology

/-- The system of choice probabilities is **generated from the utility `v` and the distribution
`μ`** (p. 107): `P_A(x)` is the probability that `v(y) + ε(y) < v(x) + ε(x)` for all `y ∈ A`,
`y ≠ x`, where the shocks `ε(x)`, `x ∈ X`, are independent with distribution `μ`. The set `X` may be
infinite. -/
def GeneratedFrom {X : Type*} (C : ChoiceProbabilities X) (v : X → ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : Prop :=
  ∀ A : Finset X, ∀ x ∈ A, C.P A x = (Measure.infinitePi fun _ : X => μ).real
    {e | ∀ y ∈ A, y ≠ x → v y + e y < v x + e x}

/-- A distribution is **translation complete** (p. 108): a bounded Borel function `f` with limits
zero at `±∞` and `∫ f(x + t) dG(x) = 0` for all `t` is zero almost everywhere (for Lebesgue
measure). -/
def TranslationComplete (μ : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Measurable f → (∃ M, ∀ x, |f x| ≤ M) → Tendsto f atBot (𝓝 0) →
    Tendsto f atTop (𝓝 0) → (∀ t, ∫ x, f (x + t) ∂μ = 0) → ∀ᵐ x, f x = 0

/-- Translation completeness with "almost surely" read with respect to the distribution itself. -/
def TranslationCompleteAE (μ : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Measurable f → (∃ M, ∀ x, |f x| ≤ M) → Tendsto f atBot (𝓝 0) →
    Tendsto f atTop (𝓝 0) → (∀ t, ∫ x, f (x + t) ∂μ = 0) → ∀ᵐ x ∂μ, f x = 0

/-- **The two readings of "a.s."** (p. 108): completeness with respect to the distribution implies
completeness with respect to Lebesgue measure, because every translate of `f` satisfies the
hypotheses too. -/
theorem TranslationCompleteAE.translationComplete {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : TranslationCompleteAE μ) : TranslationComplete μ := by
  intro f hf hb hbot htop hint
  have h1 : ∀ s : ℝ, ∀ᵐ x ∂μ, f (x + s) = 0 := by
    intro s
    refine h (fun x => f (x + s)) (hf.comp (measurable_add_const s)) ?_
      (hbot.comp (tendsto_atBot_add_const_right _ s tendsto_id))
      (htop.comp (tendsto_atTop_add_const_right _ s tendsto_id)) fun t => ?_
    · obtain ⟨M, hM⟩ := hb
      exact ⟨M, fun x => hM _⟩
    · simp only [add_assoc]
      exact hint (t + s)
  let W : Set (ℝ × ℝ) := {p | f (p.2 + p.1) ≠ 0}
  have hW : MeasurableSet W :=
    (hf.comp (measurable_snd.add measurable_fst)) (measurableSet_singleton (0 : ℝ)).compl
  have h2 : ((volume : Measure ℝ).prod μ) W = 0 := by
    rw [Measure.prod_apply hW]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun s => ?_)
    exact ae_iff.1 (h1 s)
  have h3 : ((volume : Measure ℝ).prod μ) W = volume {x | f x ≠ 0} := by
    rw [Measure.prod_apply_symm hW]
    have : ∀ x : ℝ, (volume : Measure ℝ) ((fun s => (s, x)) ⁻¹' W) = volume {x | f x ≠ 0} := by
      intro x
      exact measure_preimage_add volume x {x | f x ≠ 0}
    simp [this]
  rw [ae_iff, ← h3, h2]

/-! ### Ties have probability zero -/

/-- **Weak and strict inequalities** (pp. 107-108): the probabilities that `x` has the highest
utility, ties included, are the same choice probabilities. -/
theorem GeneratedFrom.weak {X : Type*} {C : ChoiceProbabilities X} {v : X → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h : GeneratedFrom C v μ) {A : Finset X} {x : X} (hx : x ∈ A) :
    C.P A x = (Measure.infinitePi fun _ : X => μ).real {e | ∀ y ∈ A, v y + e y ≤ v x + e x} := by
  classical
  let Q : Measure (X → ℝ) := Measure.infinitePi fun _ : X => μ
  let D : X → Set (X → ℝ) := fun z => {e | ∀ y ∈ A, y ≠ z → v y + e y < v z + e z}
  have hD : ∀ z, MeasurableSet (D z) := by
    intro z
    have h1 : D z = ⋂ y ∈ A.erase z, {e : X → ℝ | v y + e y < v z + e z} := by
      ext e
      simp only [D, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_erase, and_imp]
      exact ⟨fun h y h1 h2 => h y h2 h1, fun h y h1 h2 => h y h2 h1⟩
    rw [h1]
    exact Finset.measurableSet_biInter _ fun y _ => measurableSet_lt
      (measurable_const.add (measurable_pi_apply y)) (measurable_const.add (measurable_pi_apply z))
  have hdisj : (A : Set X).PairwiseDisjoint D := by
    intro y hy z hz hne
    refine Set.disjoint_left.2 fun e h1 h2 => ?_
    exact lt_asymm (h1 z hz hne.symm) (h2 y hy hne)
  let V : Set (X → ℝ) := {e | ∀ y ∈ A, v y + e y ≤ v x + e x}
  have hle : D x ⊆ V := by
    intro e he y hy
    rcases eq_or_ne y x with rfl | hyx
    · exact le_rfl
    · exact (he y hy hyx).le
  have hVd : V ⊆ (⋃ z ∈ A.erase x, D z)ᶜ := by
    intro e he hmem
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨z, hz, hez⟩ := hmem
    exact not_lt.2 (he z (Finset.mem_of_mem_erase hz))
      (hez x hx (Finset.ne_of_mem_erase hz).symm)
  have hsum : Q.real (⋃ z ∈ A.erase x, D z) = ∑ z ∈ A.erase x, C.P A z := by
    rw [measureReal_biUnion_finset
      (hdisj.subset (Finset.coe_subset.2 (Finset.erase_subset x A))) fun z _ => hD z]
    exact Finset.sum_congr rfl fun z hz => (h A z (Finset.mem_of_mem_erase hz)).symm
  have hP : C.P A x + ∑ z ∈ A.erase x, C.P A z = 1 := by
    rw [Finset.add_sum_erase A _ hx, C.sum_eq_one A ⟨x, hx⟩]
  have h1 : Q.real V ≤ C.P A x := by
    refine (measureReal_mono hVd).trans ?_
    rw [probReal_compl_eq_one_sub (Finset.measurableSet_biUnion _ fun z _ => hD z), hsum]
    linarith
  have h2 : C.P A x ≤ Q.real V := by
    rw [h A x hx]
    exact measureReal_mono hle
  exact le_antisymm h2 h1

/-- **The integral formula** (p. 108): `P_A(x) = ∫ ∏_{y ∈ A, y ≠ x} G(v(x) + t - v(y)) dG(t)`. -/
theorem GeneratedFrom.integral {X : Type*} [DecidableEq X] {C : ChoiceProbabilities X}
    {v : X → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : GeneratedFrom C v μ) {A : Finset X}
    {x : X} (hx : x ∈ A) :
    C.P A x = ∫ t, ∏ y ∈ A.erase x, cdf μ (v x - v y + t) ∂μ := by
  obtain ⟨hind, hlaw⟩ := canonical_shocks (X := X) μ
  rw [h.weak hx, weak_choice_eq_integral hind (fun x => measurable_pi_apply x) hlaw v A x]
  simp only [cdf_eq_real]

/-! ### Right-continuous functions -/

/-- Two functions that are continuous from the right at `x` and agree at points arbitrarily close to
`x` on the right agree at `x`. -/
theorem eq_of_frequently_right {f g : ℝ → ℝ} {x : ℝ} (hf : ContinuousWithinAt f (Set.Ici x) x)
    (hg : ContinuousWithinAt g (Set.Ici x) x) (h : ∃ᶠ t in 𝓝[>] x, f t = g t) : f x = g x := by
  have hf' : Tendsto f (𝓝[>] x) (𝓝 (f x)) := hf.mono Set.Ioi_subset_Ici_self
  have hg' : Tendsto g (𝓝[>] x) (𝓝 (g x)) := hg.mono Set.Ioi_subset_Ici_self
  by_contra hne
  have h1 : ∀ᶠ t in 𝓝[>] x, f t ≠ g t := by
    have h2 : ∀ᶠ p in 𝓝 (f x) ×ˢ 𝓝 (g x), p.1 ≠ p.2 := by
      rw [← nhds_prod_eq]
      exact (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne
    exact (hf'.prodMk hg').eventually h2
  exact h h1

/-- A right-continuous function that is zero almost everywhere is zero. -/
theorem eq_zero_of_ae_of_right {f : ℝ → ℝ} (h0 : ∀ᵐ x, f x = 0) (x : ℝ)
    (hf : ContinuousWithinAt f (Set.Ici x) x) : f x = 0 := by
  refine eq_of_frequently_right (g := fun _ => 0) hf continuousWithinAt_const fun hev => ?_
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have h1 : volume (Set.Ioo x b) = 0 := measure_mono_null hsub (ae_iff.1 h0)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
  exact absurd (Set.mem_Ioi.1 hb) (by linarith)

/-! ### The functional equation -/

/-- **The limit `δᵢ → 0`** (p. 108): under the hypotheses of Proposition 7.8 (except translation
completeness) `∫ G(t - w)^K dG(t) = 1 / (1 + K e^w)` for all `w` and all `K`. The points
`v(yᵢ) = w + δᵢ` are chosen distinct, below `w` and different from `v(x) = 0`. -/
theorem integral_cdf_pow {X : Type*} {C : ChoiceProbabilities X} {v : X → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h : GeneratedFrom C v μ) (hv : Function.Surjective v)
    (hL : LuceIndex C fun x => Real.exp (v x)) (K : ℕ) (w : ℝ) :
    ∫ t, cdf μ (t - w) ^ K ∂μ = 1 / (1 + K * Real.exp w) := by
  classical
  obtain ⟨x, hx⟩ := hv 0
  obtain ⟨c, hc, hcw⟩ : ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → r < 1 → w - c * r ≠ 0 := by
    rcases lt_or_ge 0 w with hw | hw
    · refine ⟨w, hw, fun r _ hr => ?_⟩
      have : 0 < w * (1 - r) := mul_pos hw (by linarith)
      exact fun h => by linarith
    · exact ⟨1, one_pos, fun r hr _ h => by linarith⟩
  let d : ℕ → ℕ → ℝ := fun n i => c * (1 / (((n : ℝ) + 2) * ((i : ℝ) + 1)))
  have hr : ∀ n i : ℕ, 0 < 1 / (((n : ℝ) + 2) * ((i : ℝ) + 1)) := fun n i => by positivity
  have hr1 : ∀ n i : ℕ, 1 / (((n : ℝ) + 2) * ((i : ℝ) + 1)) < 1 := fun n i => by
    rw [div_lt_one (by positivity)]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith [mul_nonneg hn hi]
  have hd : ∀ n i, 0 < d n i := fun n i => mul_pos hc (hr n i)
  choose y hy using fun n i => hv (w - d n i)
  have hyinj : ∀ n, Function.Injective (y n) := by
    intro n i j hij
    have h1 : d n i = d n j := by
      have := congrArg v hij
      rw [hy, hy] at this
      linarith
    have h2 := mul_left_cancel₀ hc.ne' h1
    have h3 : ((n : ℝ) + 2) * ((i : ℝ) + 1) = ((n : ℝ) + 2) * ((j : ℝ) + 1) := by
      have := congrArg (fun r : ℝ => r⁻¹) h2
      simpa only [one_div, inv_inv] using this
    have h4 := mul_left_cancel₀ (by positivity : ((n : ℝ) + 2) ≠ 0) h3
    exact_mod_cast add_right_cancel h4
  have hyx : ∀ n i, y n i ≠ x := by
    intro n i he
    have := congrArg v he
    rw [hy, hx] at this
    exact hcw _ (hr n i) (hr1 n i) this
  have key : ∀ n, 1 / (1 + ∑ i ∈ Finset.range K, Real.exp (w - d n i)) =
      ∫ t, ∏ i ∈ Finset.range K, cdf μ (t - (w - d n i)) ∂μ := by
    intro n
    have hxi : x ∉ (Finset.range K).image (y n) := fun hmem => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
      exact hyx n i hi
    have h1 := h.integral (Finset.mem_insert_self x ((Finset.range K).image (y n)))
    rw [hL.2 _ x (Finset.mem_insert_self _ _), Finset.sum_insert hxi, Finset.erase_insert hxi,
      Finset.sum_image (hyinj n).injOn] at h1
    simp only [hy, hx, Real.exp_zero] at h1
    rw [h1]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Finset.prod_image (hyinj n).injOn]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hy]
    congr 1
    ring
  have hd0 : ∀ i, Tendsto (fun n => d n i) atTop (𝓝 0) := by
    intro i
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2) * ((i : ℝ) + 1)) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const
        (by positivity)
    have h2 := (tendsto_const_nhds (x := c)).mul (tendsto_inv_atTop_zero.comp h1)
    rw [mul_zero] at h2
    simpa only [d, one_div, Function.comp_def] using h2
  have hlhs : Tendsto (fun n => 1 / (1 + ∑ i ∈ Finset.range K, Real.exp (w - d n i))) atTop
      (𝓝 (1 / (1 + K * Real.exp w))) := by
    have h1 : Tendsto (fun n => ∑ i ∈ Finset.range K, Real.exp (w - d n i)) atTop
        (𝓝 (∑ i ∈ Finset.range K, Real.exp (w - 0))) :=
      tendsto_finsetSum _ fun i _ =>
        (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.sub (hd0 i))
    rw [sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    exact tendsto_const_nhds.div (tendsto_const_nhds.add h1) (by positivity)
  have hrhs : Tendsto (fun n => ∫ t, ∏ i ∈ Finset.range K, cdf μ (t - (w - d n i)) ∂μ) atTop
      (𝓝 (∫ t, cdf μ (t - w) ^ K ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
      (integrable_const 1) (fun n => Eventually.of_forall fun t => ?_)
      (Eventually.of_forall fun t => ?_)
    · refine Measurable.aestronglyMeasurable (Finset.measurable_fun_prod _ fun i _ => ?_)
      exact (monotone_cdf μ).measurable.comp (measurable_id.sub_const _)
    · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => cdf_nonneg μ _)]
      exact Finset.prod_le_one₀ (fun i _ => cdf_nonneg μ _) fun i _ => cdf_le_one μ _
    · have h1 : Tendsto (fun n => ∏ i ∈ Finset.range K, cdf μ (t - (w - d n i))) atTop
          (𝓝 (∏ _i ∈ Finset.range K, cdf μ (t - w))) := by
        refine tendsto_finsetProd _ fun i _ => ?_
        refine ((cdf μ).right_continuous (t - w)).tendsto.comp ?_
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
        · have := (tendsto_const_nhds (x := t)).sub ((tendsto_const_nhds (x := w)).sub (hd0 i))
          rwa [sub_zero] at this
        · exact Set.mem_Ici.2 (by linarith [hd n i])
      rwa [Finset.prod_const, Finset.card_range] at h1
  exact tendsto_nhds_unique (hrhs.congr fun n => (key n).symm) hlhs

/-- **The functional equation** (p. 108): `G(t)^K = G(t - log K)` for all `t` and all positive
integers `K`. -/
theorem cdf_functional_equation {X : Type*} {C : ChoiceProbabilities X} {v : X → ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : GeneratedFrom C v μ)
    (hv : Function.Surjective v) (hL : LuceIndex C fun x => Real.exp (v x))
    (hT : TranslationComplete μ) {K : ℕ} (hK : 0 < K) (t : ℝ) :
    cdf μ t ^ K = cdf μ (t - Real.log K) := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  let f : ℝ → ℝ := fun s => cdf μ s ^ K - cdf μ (s - Real.log K)
  have hm : Measurable (cdf μ) := (monotone_cdf μ).measurable
  have hm2 : Measurable fun s => cdf μ (s - Real.log K) := hm.comp (measurable_id.sub_const _)
  have hbd : ∀ s, |f s| ≤ 1 := by
    intro s
    have h1 := pow_le_one₀ (n := K) (cdf_nonneg μ s) (cdf_le_one μ s)
    have h2 := pow_nonneg (cdf_nonneg μ s) K
    have h3 := cdf_le_one μ (s - Real.log K)
    have h4 := cdf_nonneg μ (s - Real.log K)
    exact abs_le.2 ⟨by simp only [f]; linarith, by simp only [f]; linarith⟩
  have hae : ∀ᵐ s, f s = 0 := by
    refine hT f ((hm.pow_const K).sub hm2) ⟨1, hbd⟩ ?_ ?_ fun s => ?_
    · have h1 := ((tendsto_cdf_atBot μ).pow K).sub ((tendsto_cdf_atBot μ).comp
        (tendsto_atBot_add_const_right _ (-Real.log K) tendsto_id))
      rw [zero_pow hK.ne', sub_zero] at h1
      exact h1
    · have h1 := ((tendsto_cdf_atTop μ).pow K).sub ((tendsto_cdf_atTop μ).comp
        (tendsto_atTop_add_const_right _ (-Real.log K) tendsto_id))
      rw [one_pow, sub_self] at h1
      exact h1
    · have e1 := integral_cdf_pow h hv hL K (-s)
      have e2 := integral_cdf_pow h hv hL 1 (Real.log K - s)
      simp only [sub_neg_eq_add, pow_one, Nat.cast_one, one_mul] at e1 e2
      have e3 : ∀ x, x - (Real.log K - s) = x + s - Real.log K := fun x => by ring
      simp only [e3] at e2
      have i1 : Integrable (fun x => cdf μ (x + s) ^ K) μ := by
        refine Integrable.of_bound ((hm.comp (measurable_add_const s)).pow_const K
          ).aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (cdf_nonneg μ _) K)]
        exact pow_le_one₀ (cdf_nonneg μ _) (cdf_le_one μ _)
      have i2 : Integrable (fun x => cdf μ (x + s - Real.log K)) μ := by
        refine Integrable.of_bound (hm2.comp (measurable_add_const s)
          ).aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg μ _)]
        exact cdf_le_one μ _
      simp only [f]
      rw [integral_sub i1 i2, e1, e2, Real.exp_sub, Real.exp_log hK', Real.exp_neg, sub_eq_zero]
      ring
  have hr : ContinuousWithinAt f (Set.Ici t) t := by
    refine (((cdf μ).right_continuous t).pow K).sub ?_
    refine ((cdf μ).right_continuous (t - Real.log K)).comp (f := fun s => s - Real.log K)
      (by fun_prop) fun s hs => ?_
    exact Set.mem_Ici.2 (sub_le_sub_right (Set.mem_Ici.1 hs) _)
  exact sub_eq_zero.1 (eq_zero_of_ae_of_right hae t hr)

/-- **`0 < G(0) < 1`** (p. 109), from the functional equation and the limits of `G`. -/
theorem cdf_zero_mem_Ioo {μ : Measure ℝ}
    (hF : ∀ K : ℕ, 0 < K → ∀ t, cdf μ t ^ K = cdf μ (t - Real.log K)) :
    0 < cdf μ 0 ∧ cdf μ 0 < 1 := by
  have hlog : Tendsto (fun K : ℕ => Real.log K) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  constructor
  · refine lt_of_le_of_ne (cdf_nonneg μ 0) fun h0 => ?_
    have h1 : ∀ᶠ K : ℕ in atTop, cdf μ (Real.log K) = 0 := by
      filter_upwards [eventually_gt_atTop 0] with K hK
      have := hF K hK (Real.log K)
      rw [sub_self, ← h0] at this
      exact eq_zero_of_pow_eq_zero this
    have h2 := (tendsto_cdf_atTop μ).comp hlog
    exact zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds.congr' (h1.mono fun K hK =>
      hK.symm)) h2)
  · refine lt_of_le_of_ne (cdf_le_one μ 0) fun h0 => ?_
    have h1 : ∀ᶠ K : ℕ in atTop, cdf μ (-Real.log K) = 1 := by
      filter_upwards [eventually_gt_atTop 0] with K hK
      have := hF K hK 0
      rw [h0, one_pow, zero_sub] at this
      exact this.symm
    have h2 := (tendsto_cdf_atBot μ).comp (tendsto_neg_atTop_atBot.comp hlog)
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr' (h1.mono fun K hK =>
      hK.symm)) h2)

/-- **The solution of the functional equation** (pp. 108-109): a distribution function with
`G(t)^K = G(t - log K)` for all `t` and all positive integers `K` is `exp(-α exp(-x))` with
`α = -log G(0) > 0`. -/
theorem cdf_eq_of_functional_equation {μ : Measure ℝ}
    (hF : ∀ K : ℕ, 0 < K → ∀ t, cdf μ t ^ K = cdf μ (t - Real.log K)) :
    0 < -Real.log (cdf μ 0) ∧
      ∀ x, cdf μ x = Real.exp (-(-Real.log (cdf μ 0)) * Real.exp (-x)) := by
  obtain ⟨h0, h1⟩ := cdf_zero_mem_Ioo hF
  refine ⟨neg_pos.2 (Real.log_neg h0 h1), fun x => ?_⟩
  rw [neg_neg]
  have hrat : ∀ K L : ℕ, 0 < K → 0 < L → cdf μ (Real.log (K / L)) =
      Real.exp (Real.log (cdf μ 0) * Real.exp (-Real.log (K / L))) := by
    intro K L hK hL
    have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
    have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
    have e1 := hF K hK (Real.log (K / L))
    have e2 := hF L hL 0
    rw [Real.log_div hK'.ne' hL'.ne', sub_sub_cancel_left, ← zero_sub, ← e2] at e1
    refine (pow_left_inj₀ (cdf_nonneg μ _) (Real.exp_pos _).le hK.ne').1 ?_
    rw [Real.log_div hK'.ne' hL'.ne', e1, ← Real.exp_nat_mul, neg_sub, Real.exp_sub,
      Real.exp_log hL', Real.exp_log hK']
    have e3 : (K : ℝ) * (Real.log (cdf μ 0) * (L / K)) = L * Real.log (cdf μ 0) := by
      field_simp
    rw [e3, Real.exp_nat_mul, Real.exp_log h0]
  refine eq_of_frequently_right (g := fun x => Real.exp (Real.log (cdf μ 0) * Real.exp (-x)))
    ((cdf μ).right_continuous x) (by fun_prop) fun hev => ?_
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (Real.exp_lt_exp.2 (Set.mem_Ioi.1 hb))
  have hq0 : (0 : ℝ) < q := (Real.exp_pos x).trans hq1
  have hq0' : 0 < q := by exact_mod_cast hq0
  have hnum : (q : ℝ) = (q.num.toNat : ℝ) / (q.den : ℝ) := by
    have h2 : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_pos.2 hq0').le
    have h3 : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by exact_mod_cast h2
    rw [h3]
    exact_mod_cast (Rat.num_div_den q).symm
  have hmem : Real.log q ∈ Set.Ioo x b :=
    ⟨(Real.lt_log_iff_exp_lt hq0).2 hq1, (Real.log_lt_iff_lt_exp hq0).2 hq2⟩
  refine hsub hmem ?_
  rw [hnum]
  exact hrat _ _ (by have := Rat.num_pos.2 hq0'; omega) q.den_pos

/-- **Proposition 7.8** (McFadden; Chambers-Echenique, p. 108): let the system of choice
probabilities on `X` be generated from `v : X → ℝ` and the distribution `μ` with distribution
function `G`, and let it conform to Luce's model with index `u(x) = e^{v(x)}`. If `v(X) = ℝ` and `G`
is translation complete, then `G(x) = exp(-α exp(-x))` for some `α > 0`. -/
theorem proposition_7_8 {X : Type*} {C : ChoiceProbabilities X} {v : X → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h : GeneratedFrom C v μ)
    (hL : LuceIndex C fun x => Real.exp (v x)) (hv : Set.range v = Set.univ)
    (hT : TranslationComplete μ) :
    ∃ α > 0, ∀ x, cdf μ x = Real.exp (-α * Real.exp (-x)) := by
  obtain ⟨hα, hx⟩ := cdf_eq_of_functional_equation fun K hK t =>
    cdf_functional_equation h (Set.range_eq_univ.1 hv) hL hT hK t
  exact ⟨_, hα, hx⟩

/-- **Proposition 7.8 with "a.s." read with respect to the distribution** (p. 108). -/
theorem proposition_7_8_ae {X : Type*} {C : ChoiceProbabilities X} {v : X → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h : GeneratedFrom C v μ)
    (hL : LuceIndex C fun x => Real.exp (v x)) (hv : Set.range v = Set.univ)
    (hT : TranslationCompleteAE μ) :
    ∃ α > 0, ∀ x, cdf μ x = Real.exp (-α * Real.exp (-x)) :=
  proposition_7_8 h hL hv hT.translationComplete

/-- **The converse of Proposition 7.8**: for every `v` and every `α > 0` the Luce system with index
`e^v` is generated from `v` and the Gumbel distribution with parameter `α`. -/
theorem gumbel_generates {X : Type*} [DecidableEq X] (v : X → ℝ) {α : ℝ} (hα : 0 < α)
    [IsProbabilityMeasure (gumbelMeasure α)] :
    GeneratedFrom (luceSystem (fun x => Real.exp (v x)) fun x => Real.exp_pos (v x)) v
      (gumbelMeasure α) := by
  intro A x hx
  obtain ⟨hind, hlaw⟩ := canonical_shocks (X := X) (gumbelMeasure α)
  have := gumbel_noAtoms hα
  rw [(luceSystem_index _ _).2 A x hx,
    ← gumbel_choice_probability hα hind (fun x => measurable_pi_apply x) hlaw v hx,
    weak_choice_eq_integral hind (fun x => measurable_pi_apply x) hlaw v A x,
    strict_choice_eq_integral hind (fun x => measurable_pi_apply x) hlaw v A x]
  simp only [measureReal_congr Iio_ae_eq_Iic]

end CE.StochasticChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Gumbel distribution is translation complete

Chambers and Echenique, *Revealed Preference Theory*, p. 108: the hypotheses of Proposition 7.8 can
be satisfied. In the variable `u = e^{-x}` the condition `∫ f(x + t) dG(x) = 0` for all `t` says
that the Laplace transform of the bounded function `u ↦ f(-log u)` vanishes on `(0, ∞)`; by
Weierstrass' theorem the function is then zero almost everywhere.
-/

namespace CE.StochasticChoice

open MeasureTheory ProbabilityTheory Filter Topology Polynomial

/-- The function `p ↦ g(-log p)` is continuous on `[0, 1]` if `g` is continuous with compact support
in `(0, ∞)`. -/
theorem laplace_continuous_transform {g : ℝ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g)
    (hU : tsupport g ⊆ Set.Ioi 0) : Continuous fun p : ℝ => g (-Real.log p) := by
  rw [continuous_iff_continuousAt]
  intro p
  rcases eq_or_ne p 0 with rfl | hp
  · have h0 : g 0 = 0 := by
      by_contra h
      exact lt_irrefl _ (Set.mem_Ioi.1 (hU (subset_tsupport g h)))
    obtain ⟨R, hR⟩ := hs.isCompact.bddAbove
    have h1 : ∀ᶠ p in 𝓝[≠] (0 : ℝ), g (-Real.log p) = 0 := by
      have h2 := Real.tendsto_log_nhdsNE_zero.eventually (eventually_lt_atBot (-R))
      filter_upwards [h2] with p hp
      by_contra h
      have := hR (subset_tsupport g h)
      linarith
    have h3 : Tendsto (fun p : ℝ => g (-Real.log p)) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (h1.mono fun p hp => hp.symm)
    have h4 : g (-Real.log 0) = 0 := by rw [Real.log_zero, neg_zero, h0]
    rw [← continuousWithinAt_compl_self]
    change Tendsto _ _ (𝓝 (g (-Real.log 0)))
    rw [h4]
    exact h3
  · exact hg.continuousAt.comp (Real.continuousAt_log hp).neg

/-- **Uniqueness of the Laplace transform** for bounded functions: if `h` is bounded and measurable
and `∫₀^∞ h(u) e^{-cu} du = 0` for all `c > 0`, then `h = 0` almost everywhere on `(0, ∞)`. -/
theorem laplace_unique {h : ℝ → ℝ} (hm : Measurable h) {M : ℝ} (hM : ∀ u, |h u| ≤ M)
    (h0 : ∀ c > 0, ∫ u in Set.Ioi 0, h u * Real.exp (-(c * u)) = 0) :
    ∀ᵐ u, u ∈ Set.Ioi (0 : ℝ) → h u = 0 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hexp : ∀ c : ℝ, 0 < c → IntegrableOn (fun u => Real.exp (-(c * u))) (Set.Ioi 0) := by
    intro c hc
    simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 hc
  have hint : ∀ c : ℝ, 0 < c → IntegrableOn (fun u => h u * Real.exp (-(c * u))) (Set.Ioi 0) := by
    intro c hc
    exact (hexp c hc).bdd_mul hm.aestronglyMeasurable
      (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hM u)
  have hw : IntegrableOn (fun u => h u * Real.exp (-u)) (Set.Ioi 0) := by
    simpa only [one_mul] using hint 1 one_pos
  have he : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
    simpa only [one_mul] using hexp 1 one_pos
  have hpoly : ∀ P : ℝ[X], IntegrableOn (fun u => P.eval (Real.exp (-u)) * (h u * Real.exp (-u)))
      (Set.Ioi 0) ∧ ∫ u in Set.Ioi 0, P.eval (Real.exp (-u)) * (h u * Real.exp (-u)) = 0 := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      simp only [Polynomial.eval_add, add_mul]
      refine ⟨hP.1.add hQ.1, ?_⟩
      rw [integral_add hP.1 hQ.1, hP.2, hQ.2, add_zero]
    | monomial n a =>
      have h1 : ∀ u : ℝ, (Polynomial.monomial n a).eval (Real.exp (-u)) *
          (h u * Real.exp (-u)) = a * (h u * Real.exp (-(((n : ℝ) + 1) * u))) := by
        intro u
        rw [Polynomial.eval_monomial, ← Real.exp_nat_mul]
        have : Real.exp (-(((n : ℝ) + 1) * u)) = Real.exp (n * -u) * Real.exp (-u) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [this]
        ring
      have hn : (0 : ℝ) < n + 1 := by positivity
      simp only [h1]
      exact ⟨(hint _ hn).const_mul a, by rw [integral_const_mul, h0 _ hn, mul_zero]⟩
  have key : ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g → tsupport g ⊆ Set.Ioi 0 →
      ∫ u in Set.Ioi 0, g u * (h u * Real.exp (-u)) = 0 := by
    intro g hg hs hU
    have hcont := laplace_continuous_transform hg hs hU
    obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support hs
    have hgi : IntegrableOn (fun u => g u * (h u * Real.exp (-u))) (Set.Ioi 0) :=
      hw.bdd_mul hg.aestronglyMeasurable (Eventually.of_forall hB)
    have hbound : ∀ η > 0, |∫ u in Set.Ioi 0, g u * (h u * Real.exp (-u))| ≤ η * M := by
      intro η hη
      obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 _ hcont.continuousOn η hη
      have h1 : ∫ u in Set.Ioi 0, g u * (h u * Real.exp (-u)) =
          ∫ u in Set.Ioi 0, (g u - P.eval (Real.exp (-u))) * (h u * Real.exp (-u)) := by
        simp only [sub_mul]
        rw [integral_sub hgi (hpoly P).1, (hpoly P).2, sub_zero]
      have h2 : ∫ u in Set.Ioi (0 : ℝ), η * M * Real.exp (-u) = η * M := by
        rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
      rw [h1, ← h2, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (he.const_mul _) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
      have h3 := hP (Real.exp (-u)) ⟨(Real.exp_pos _).le,
        Real.exp_le_one_iff.2 (neg_nonpos.2 (Set.mem_Ioi.1 hu).le)⟩
      rw [Real.log_exp, neg_neg, abs_sub_comm] at h3
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul h3.le (hM u) (abs_nonneg _) hη.le) (Real.exp_pos _).le
    refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) (abs_nonneg _))
    refine (hbound (η / (M + 1)) (by positivity)).trans ?_
    rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hloc : LocallyIntegrableOn (fun u => h u * Real.exp (-u)) (Set.Ioi 0) volume :=
    hw.locallyIntegrableOn
  have hae := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hs hU => by
    have h1 := key g hg.continuous hs hU
    rw [← h1]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
    have : g u = 0 := by
      by_contra hne
      exact hu (hU (subset_tsupport g hne))
    rw [this, zero_smul]
  filter_upwards [hae] with u hu hpos
  exact (mul_eq_zero.1 (hu hpos)).resolve_right (Real.exp_pos _).ne'

/-- **The Gumbel distribution is translation complete** (cf. p. 108). -/
theorem gumbel_translationComplete {α : ℝ} (hα : 0 < α) :
    TranslationComplete (gumbelMeasure α) := by
  intro f hf ⟨M, hM⟩ _ _ hint
  let h : ℝ → ℝ := fun u => f (-Real.log u)
  have hm : Measurable h := hf.comp Real.measurable_log.neg
  have h0 : ∀ c > 0, ∫ u in Set.Ioi 0, h u * Real.exp (-(c * u)) = 0 := by
    intro c hc
    have hca : 0 < c / α := div_pos hc hα
    have h1 := hint (Real.log (c / α))
    rw [integral_gumbel hα (g := fun x => f (x + Real.log (c / α)))
      (hf.comp (measurable_add_const _))] at h1
    have h2 : ∀ d ∈ Set.Ioi (0 : ℝ), α * Real.exp (-(α * d)) *
        f (-Real.log d + Real.log (c / α)) =
          α * (fun u => h u * Real.exp (-(c * u))) ((c / α)⁻¹ * d) := by
      intro d hd
      have hd' : d ≠ 0 := (Set.mem_Ioi.1 hd).ne'
      have e1 : -Real.log ((c / α)⁻¹ * d) = -Real.log d + Real.log (c / α) := by
        rw [Real.log_mul (inv_ne_zero hca.ne') hd', Real.log_inv]
        ring
      have e2 : c * ((c / α)⁻¹ * d) = α * d := by
        field_simp
      simp only [h]
      rw [e1, e2]
      ring
    have h3 : ∫ d in Set.Ioi 0, α * (fun u => h u * Real.exp (-(c * u))) ((c / α)⁻¹ * d) = 0 := by
      rw [← setIntegral_congr_fun measurableSet_Ioi h2]
      exact h1
    rw [integral_const_mul, integral_comp_mul_left_Ioi (fun u => h u * Real.exp (-(c * u))) 0
      (inv_pos.2 hca), mul_zero, inv_inv, smul_eq_mul] at h3
    exact ((mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hα.ne')).resolve_left hca.ne')
  have h4 := laplace_unique hm (fun u => hM _) h0
  have h5 : volume {u : ℝ | u ∈ Set.Ioi (0 : ℝ) ∧ h u ≠ 0} = 0 := by
    refine measure_mono_null (fun u hu => ?_) (ae_iff.1 h4)
    exact fun hc => hu.2 (hc hu.1)
  have h6 : volume ((fun u => -Real.log u) '' {u : ℝ | u ∈ Set.Ioi (0 : ℝ) ∧ h u ≠ 0}) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (fun u hu => ?_) h5
    exact ((Real.differentiableAt_log (Set.mem_Ioi.1 hu.1).ne').neg).differentiableWithinAt
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) h6
  refine ⟨Real.exp (-x), ⟨Real.exp_pos _, ?_⟩, by simp⟩
  simp only [h, Real.log_exp, neg_neg]
  exact hx

/-- The Gumbel distribution is translation complete also with "almost surely" read with respect to
the distribution itself, which has a density. -/
theorem gumbel_translationCompleteAE {α : ℝ} (hα : 0 < α) :
    TranslationCompleteAE (gumbelMeasure α) := by
  intro f hf hb h1 h2 hint
  have hae := gumbel_translationComplete hα f hf hb h1 h2 hint
  have := isProbabilityMeasure_gumbel hα
  have hN : MeasurableSet {x | f x ≠ 0} := hf (measurableSet_singleton (0 : ℝ)).compl
  have h3 : (gumbelMeasure α).real {x | f x ≠ 0} = 0 := by
    rw [← integral_indicator_one hN, integral_gumbel hα (measurable_one.indicator hN)]
    refine integral_eq_zero_of_ae ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
    have h4 : volume ((fun x => Real.exp (-x)) '' {x | f x ≠ 0}) = 0 := by
      refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (fun x _ => ?_)
        (ae_iff.1 hae)
      exact (Real.differentiableAt_exp.comp x differentiableAt_id.neg).differentiableWithinAt
    filter_upwards [compl_mem_ae_iff.2 h4] with d hd hpos
    have h5 : -Real.log d ∉ {x | f x ≠ 0} := fun hmem => hd ⟨_, hmem, by
      dsimp only
      rw [neg_neg, Real.exp_log hpos]⟩
    rw [Set.indicator_of_notMem h5, mul_zero]
    rfl
  rw [ae_iff]
  exact (measureReal_eq_zero_iff).1 h3

/-- **The hypotheses of Proposition 7.8 can be satisfied** (p. 108): `X = ℝ`, `v(x) = x`, the Gumbel
distribution with any parameter `α > 0`, and the Luce system with index `e^x`. -/
theorem proposition_7_8_instance {α : ℝ} (hα : 0 < α)
    [IsProbabilityMeasure (gumbelMeasure α)] :
    ∃ C : ChoiceProbabilities ℝ, GeneratedFrom C (fun x => x) (gumbelMeasure α) ∧
      LuceIndex C (fun x => Real.exp x) ∧ Set.range (fun x : ℝ => x) = Set.univ ∧
        TranslationComplete (gumbelMeasure α) ∧ TranslationCompleteAE (gumbelMeasure α) := by
  classical
  exact ⟨_, gumbel_generates (fun x : ℝ => x) hα, luceSystem_index _ _, Set.range_id,
    gumbel_translationComplete hα, gumbel_translationCompleteAE hα⟩

/-- **McFadden's characterisation** (Propositions 7.7 and 7.8 together): let `v(X) = ℝ` and let the
system conform to Luce's model with index `e^v`. A translation complete distribution generates the
system from `v` iff it is a Gumbel distribution. -/
theorem proposition_7_8_iff {X : Type*} {C : ChoiceProbabilities X} {v : X → ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hL : LuceIndex C fun x => Real.exp (v x))
    (hv : Set.range v = Set.univ) :
    (GeneratedFrom C v μ ∧ TranslationComplete μ) ↔ ∃ α > 0, μ = gumbelMeasure α := by
  classical
  constructor
  · rintro ⟨h, hT⟩
    obtain ⟨α, hα, hx⟩ := proposition_7_8 h hL hv hT
    exact ⟨α, hα, eq_gumbel_of_cdf hα hx⟩
  · rintro ⟨α, hα, rfl⟩
    refine ⟨fun A x hx => ?_, gumbel_translationComplete hα⟩
    rw [hL.2 A x hx, ← gumbel_generates v hα A x hx, (luceSystem_index _ _).2 A x hx]

end CE.StochasticChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Lotteries, mixtures of decision problems and the sets `N(A, x)`

Chambers and Echenique, *Revealed Preference Theory*, Section 7.3 (pp. 109-110). The set `Y` of
prizes is finite and the alternatives are the lotteries over `Y`. We define mixtures of lotteries
and of finite sets of lotteries, the set `optSet A x` of utility vectors for which `x` is optimal in
`A` (the book's `N(A, x)`), the set `cell A x` of utility vectors for which `x` is the only optimum,
and the axioms on a system of choice probabilities: linear, extreme and mixture continuous
(monotonicity is `ChoiceProbabilities.Regular`).

The weight `λ` of the linearity axiom is in the open interval `(0, 1)`: for `λ = 0` the condition
would say that `P_A(x) = 1`. Mixture continuity is continuity on the closed interval `[0, 1]`, for
weak convergence of the probability measures `P_{λA + (1 - λ)A'}`; it is stated through expected
values of continuous functions.
-/

namespace CE.StochasticChoice

variable {Y : Type*} [Fintype Y]

/-- The set of **lotteries** over the finite set `Y` of prizes (Chambers-Echenique, p. 109). -/
abbrev Lottery (Y : Type*) [Fintype Y] : Type _ := {x : Y → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- The mixture `t x + (1 - t) y` of two lotteries. -/
def mix (t : unitInterval) (x y : Lottery Y) : Lottery Y :=
  ⟨(t : ℝ) • x.1 + (1 - (t : ℝ)) • y.1,
    fun i => add_nonneg (mul_nonneg t.2.1 (x.2.1 i)) (mul_nonneg (sub_nonneg.2 t.2.2) (y.2.1 i)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        x.2.2, y.2.2]
      ring⟩

open Classical in
/-- The mixture `t A + (1 - t) B` of two finite sets of lotteries. -/
noncomputable def mixSet (t : unitInterval) (A B : Finset (Lottery Y)) : Finset (Lottery Y) :=
  (A ×ˢ B).image fun p => mix t p.1 p.2

/-- The book's `N(A, x)` (p. 110): the utility vectors for which `x` is optimal in `A`. -/
def optSet (A : Finset (Lottery Y)) (x : Lottery Y) : Set (Y → ℝ) :=
  {u | ∀ y ∈ A, u ⬝ᵥ y.1 ≤ u ⬝ᵥ x.1}

/-- The utility vectors for which `x` is strictly better than every other element of `A`. -/
def cell (A : Finset (Lottery Y)) (x : Lottery Y) : Set (Y → ℝ) :=
  {u | ∀ y ∈ A, y ≠ x → u ⬝ᵥ y.1 < u ⬝ᵥ x.1}

/-- The convex hull of a finite set of lotteries, as a set of vectors. -/
def hull (A : Finset (Lottery Y)) : Set (Y → ℝ) :=
  convexHull ℝ (Subtype.val '' (A : Set (Lottery Y)))

/-- The expected value of `f` under `P_A`. -/
def expect (C : ChoiceProbabilities (Lottery Y)) (A : Finset (Lottery Y)) (f : Lottery Y → ℝ) : ℝ :=
  ∑ x ∈ A, C.P A x * f x

/-- **Linear** systems of choice probabilities (p. 109). -/
def LinearRule (C : ChoiceProbabilities (Lottery Y)) : Prop :=
  ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 → ∀ A : Finset (Lottery Y), ∀ x ∈ A,
    ∀ y : Lottery Y, C.P (mixSet t A {y}) (mix t x y) = C.P A x

open Classical in
/-- **Extreme** systems of choice probabilities (p. 110): the extreme points of the convex hull of
`A` have probability one. -/
def ExtremeRule (C : ChoiceProbabilities (Lottery Y)) : Prop :=
  ∀ A : Finset (Lottery Y), A.Nonempty →
    ∑ x ∈ A with x.1 ∈ (hull A).extremePoints ℝ, C.P A x = 1

/-- **Mixture continuous** systems of choice probabilities (p. 110): the probability measure
`P_{t A + (1 - t) B}` is weakly continuous in `t ∈ [0, 1]`. -/
def MixtureContinuous (C : ChoiceProbabilities (Lottery Y)) : Prop :=
  ∀ A B : Finset (Lottery Y), A.Nonempty → B.Nonempty → ∀ f : Lottery Y → ℝ, Continuous f →
    Continuous fun t : unitInterval => expect C (mixSet t A B) f

theorem mix_dot (t : unitInterval) (x y : Lottery Y) (u : Y → ℝ) :
    u ⬝ᵥ (mix t x y).1 = t * (u ⬝ᵥ x.1) + (1 - t) * (u ⬝ᵥ y.1) := by
  simp only [mix, dotProduct_add, dotProduct_smul, smul_eq_mul]

theorem mix_apply (t : unitInterval) (x y : Lottery Y) (i : Y) :
    (mix t x y).1 i = t * x.1 i + (1 - t) * y.1 i := by
  simp [mix]

theorem mem_mixSet {t : unitInterval} {A B : Finset (Lottery Y)} {z : Lottery Y} :
    z ∈ mixSet t A B ↔ ∃ a ∈ A, ∃ b ∈ B, mix t a b = z := by
  classical
  simp only [mixSet, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, h⟩
    exact ⟨a, ha, b, hb, h⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨a, b, ⟨ha, hb⟩, h⟩

theorem mix_mem_mixSet (t : unitInterval) {A B : Finset (Lottery Y)} {a b : Lottery Y}
    (ha : a ∈ A) (hb : b ∈ B) : mix t a b ∈ mixSet t A B :=
  mem_mixSet.2 ⟨a, ha, b, hb, rfl⟩

theorem mixSet_nonempty (t : unitInterval) {A B : Finset (Lottery Y)} (hA : A.Nonempty)
    (hB : B.Nonempty) : (mixSet t A B).Nonempty := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  exact ⟨_, mix_mem_mixSet t ha hb⟩

theorem mix_one (x y : Lottery Y) : mix 1 x y = x := by
  apply Subtype.ext
  simp [mix]

theorem mix_zero (x y : Lottery Y) : mix 0 x y = y := by
  apply Subtype.ext
  simp [mix]

theorem mixSet_one (A : Finset (Lottery Y)) {B : Finset (Lottery Y)} (hB : B.Nonempty) :
    mixSet 1 A B = A := by
  ext z
  rw [mem_mixSet]
  obtain ⟨b, hb⟩ := hB
  constructor
  · rintro ⟨a, ha, b, -, h⟩
    rwa [← h, mix_one]
  · exact fun h => ⟨z, h, b, hb, mix_one _ _⟩

theorem mixSet_zero {A : Finset (Lottery Y)} (hA : A.Nonempty) (B : Finset (Lottery Y)) :
    mixSet 0 A B = B := by
  ext z
  rw [mem_mixSet]
  obtain ⟨a, ha⟩ := hA
  constructor
  · rintro ⟨a, -, b, hb, h⟩
    rwa [← h, mix_zero]
  · exact fun h => ⟨a, ha, z, h, mix_zero _ _⟩

theorem mix_left_cancel {t : unitInterval} (h1 : (t : ℝ) < 1) {a b b' : Lottery Y}
    (h : mix t a b = mix t a b') : b = b' := by
  apply Subtype.ext
  funext i
  have hi := congrArg (fun z : Lottery Y => z.1 i) h
  simp only [mix_apply] at hi
  have h2 : (1 - (t : ℝ)) * (b.1 i - b'.1 i) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith

theorem mix_right_cancel {t : unitInterval} (h0 : 0 < (t : ℝ)) {a a' b : Lottery Y}
    (h : mix t a b = mix t a' b) : a = a' := by
  apply Subtype.ext
  funext i
  have hi := congrArg (fun z : Lottery Y => z.1 i) h
  simp only [mix_apply] at hi
  have h2 : (t : ℝ) * (a.1 i - a'.1 i) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith

theorem continuous_mix (x y : Lottery Y) : Continuous fun t : unitInterval => mix t x y := by
  unfold mix
  fun_prop

theorem optSet_mixSet {t : unitInterval} (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1)
    {A B : Finset (Lottery Y)} {a b : Lottery Y} (ha : a ∈ A) (hb : b ∈ B) :
    optSet (mixSet t A B) (mix t a b) = optSet A a ∩ optSet B b := by
  ext u
  constructor
  · intro h
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · have := h _ (mix_mem_mixSet t hy hb)
      rw [mix_dot, mix_dot] at this
      exact le_of_mul_le_mul_left (by linarith) h0
    · have := h _ (mix_mem_mixSet t ha hy)
      rw [mix_dot, mix_dot] at this
      exact le_of_mul_le_mul_left (by linarith) (sub_pos.2 h1)
  · rintro ⟨h2, h3⟩ z hz
    obtain ⟨a', ha', b', hb', rfl⟩ := mem_mixSet.1 hz
    rw [mix_dot, mix_dot]
    exact add_le_add (mul_le_mul_of_nonneg_left (h2 _ ha') h0.le)
      (mul_le_mul_of_nonneg_left (h3 _ hb') (sub_pos.2 h1).le)

theorem cell_subset_optSet (A : Finset (Lottery Y)) (x : Lottery Y) : cell A x ⊆ optSet A x := by
  intro u hu y hy
  by_cases h : y = x
  · rw [h]
  · exact (hu y hy h).le

theorem cell_mixSet {t : unitInterval} (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1)
    {A B : Finset (Lottery Y)} {a b : Lottery Y} (ha : a ∈ A) (hb : b ∈ B) :
    cell (mixSet t A B) (mix t a b) = cell A a ∩ cell B b := by
  ext u
  constructor
  · intro h
    refine ⟨fun y hy hne => ?_, fun y hy hne => ?_⟩
    · have := h _ (mix_mem_mixSet t hy hb) fun h' => hne (mix_right_cancel h0 h')
      rw [mix_dot, mix_dot] at this
      exact lt_of_mul_lt_mul_left (by linarith) h0.le
    · have := h _ (mix_mem_mixSet t ha hy) fun h' => hne (mix_left_cancel h1 h')
      rw [mix_dot, mix_dot] at this
      exact lt_of_mul_lt_mul_left (by linarith) (sub_pos.2 h1).le
  · rintro ⟨h2, h3⟩ z hz hne
    obtain ⟨a', ha', b', hb', rfl⟩ := mem_mixSet.1 hz
    rw [mix_dot, mix_dot]
    by_cases ea : a' = a
    · subst ea
      have eb : b' ≠ b := fun e => hne (by rw [e])
      have := mul_lt_mul_of_pos_left (h3 _ hb' eb) (sub_pos.2 h1)
      linarith
    · have := mul_lt_mul_of_pos_left (h2 _ ha' ea) h0
      have := mul_le_mul_of_nonneg_left (cell_subset_optSet _ _ h3 _ hb') (sub_pos.2 h1).le
      linarith

theorem optSet_singleton (x : Lottery Y) : optSet {x} x = Set.univ := by
  ext u
  simp [optSet]

/-- Two different optimal elements are not strictly optimal. -/
theorem cell_disjoint {A : Finset (Lottery Y)} {x y : Lottery Y} (hx : x ∈ A) (hy : y ∈ A)
    (hne : x ≠ y) : Disjoint (cell A x) (optSet A y) := by
  rw [Set.disjoint_left]
  exact fun u h1 h2 => absurd (h1 y hy hne.symm) (not_lt.2 (h2 x hx))

theorem mem_hull {A : Finset (Lottery Y)} {x : Lottery Y} (hx : x ∈ A) : x.1 ∈ hull A :=
  subset_convexHull ℝ _ ⟨x, hx, rfl⟩

/-- A strict optimum is an extreme point of the convex hull. -/
theorem extreme_of_mem_cell {A : Finset (Lottery Y)} {x : Lottery Y} (hx : x ∈ A) {u : Y → ℝ}
    (hu : u ∈ cell A x) : x.1 ∈ (hull A).extremePoints ℝ := by
  have hsub : ∀ z ∈ hull A, u ⬝ᵥ z < u ⬝ᵥ x.1 ∨ z = x.1 := by
    have : hull A ⊆ {z | u ⬝ᵥ z < u ⬝ᵥ x.1 ∨ z = x.1} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        by_cases h : y = x
        · exact Or.inr (by rw [h])
        · exact Or.inl (hu y hy h)
      · intro z hz w hw a b ha hb hab
        simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hle : ∀ v : Y → ℝ, (u ⬝ᵥ v < u ⬝ᵥ x.1 ∨ v = x.1) → u ⬝ᵥ v ≤ u ⬝ᵥ x.1 := by
          rintro v (h | h)
          · exact h.le
          · rw [h]
        have e : u ⬝ᵥ x.1 = a * (u ⬝ᵥ x.1) + b * (u ⬝ᵥ x.1) := by rw [← add_mul, hab, one_mul]
        rcases ha.eq_or_lt with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1
          simpa using hw
        rcases hb.eq_or_lt with rfl | hb'
        · have ha1 : a = 1 := by linarith
          subst ha1
          simpa using hz
        rcases hz with hz | hz
        · left
          have h1 := mul_lt_mul_of_pos_left hz ha'
          have h2 := mul_le_mul_of_nonneg_left (hle w hw) hb
          linarith
        rcases hw with hw | hw
        · left
          have h1 := mul_lt_mul_of_pos_left hw hb'
          have h2 := mul_le_mul_of_nonneg_left (hle z (Or.inr hz)) ha
          linarith
        · right
          rw [hz, hw, ← add_smul, hab, one_smul]
    exact fun z hz => this hz
  rw [mem_extremePoints]
  refine ⟨mem_hull hx, fun z hz w hw hxz => ?_⟩
  obtain ⟨a, b, ha, hb, hab, h⟩ := hxz
  have e := congrArg (fun v => u ⬝ᵥ v) h
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at e
  have e' : u ⬝ᵥ x.1 = a * (u ⬝ᵥ x.1) + b * (u ⬝ᵥ x.1) := by rw [← add_mul, hab, one_mul]
  have key : ∀ v ∈ hull A, u ⬝ᵥ v ≤ u ⬝ᵥ x.1 := by
    intro v hv
    rcases hsub v hv with h | h
    · exact h.le
    · rw [h]
  constructor
  · rcases hsub z hz with h1 | h1
    · have h2 := mul_lt_mul_of_pos_left h1 ha
      have h3 := mul_le_mul_of_nonneg_left (key w hw) hb.le
      linarith
    · exact h1
  · rcases hsub w hw with h1 | h1
    · have h2 := mul_lt_mul_of_pos_left h1 hb
      have h3 := mul_le_mul_of_nonneg_left (key z hz) ha.le
      linarith
    · exact h1

/-- An extreme system gives probability zero to the elements that are not extreme points. -/
theorem ExtremeRule.eq_zero {C : ChoiceProbabilities (Lottery Y)} (hC : ExtremeRule C)
    {A : Finset (Lottery Y)} {x : Lottery Y} (hx : x ∈ A)
    (h : x.1 ∉ (hull A).extremePoints ℝ) : C.P A x = 0 := by
  classical
  have h1 := hC A ⟨x, hx⟩
  have h2 := Finset.sum_filter_add_sum_filter_not A
    (fun x : Lottery Y => x.1 ∈ (hull A).extremePoints ℝ) (C.P A)
  rw [C.sum_eq_one A ⟨x, hx⟩] at h2
  have h3 : ∑ x ∈ A with ¬ x.1 ∈ (hull A).extremePoints ℝ, C.P A x = 0 := by linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => C.nonneg A y).1 h3 x
    (Finset.mem_filter.2 ⟨hx, h⟩)

/-- A system is extreme if the points that are not extreme have probability zero. -/
theorem extremeRule_of_eq_zero {C : ChoiceProbabilities (Lottery Y)}
    (h : ∀ A : Finset (Lottery Y), ∀ x ∈ A, x.1 ∉ (hull A).extremePoints ℝ → C.P A x = 0) :
    ExtremeRule C := by
  classical
  intro A hA
  rw [Finset.sum_filter_of_ne, C.sum_eq_one A hA]
  intro x hx hne
  by_contra h'
  exact hne (h A x hx h')

/-- A point of `t A + (1 - t) B` with two representations is not an extreme point. -/
theorem not_extreme_of_two {t : unitInterval} (h1 : (t : ℝ) < 1)
    (h0 : 0 < (t : ℝ)) {A B : Finset (Lottery Y)} {a a' b b' : Lottery Y} (ha : a ∈ A)
    (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B) (hne : (a, b) ≠ (a', b'))
    (h : mix t a b = mix t a' b') :
    (mix t a b).1 ∉ (hull (mixSet t A B)).extremePoints ℝ := by
  intro hex
  rw [mem_extremePoints] at hex
  have h2 := (hex.2 _ (mem_hull (mix_mem_mixSet t ha hb')) _ (mem_hull (mix_mem_mixSet t ha' hb))
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      funext i
      have hi := congrArg (fun z : Lottery Y => z.1 i) h
      simp only [mix_apply] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mix_apply]
      linarith⟩).1
  have eb : b' = b := mix_left_cancel h1 (Subtype.ext h2)
  subst eb
  exact hne (by rw [mix_right_cancel h0 h])

/-- Sums over a mixture of two sets, for an extreme system. -/
theorem ExtremeRule.sum_mixSet {C : ChoiceProbabilities (Lottery Y)} (hC : ExtremeRule C)
    {t : unitInterval} (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) (A B : Finset (Lottery Y))
    (g : Lottery Y → ℝ) :
    ∑ z ∈ mixSet t A B, C.P (mixSet t A B) z * g z =
      ∑ a ∈ A, ∑ b ∈ B, C.P (mixSet t A B) (mix t a b) * g (mix t a b) := by
  classical
  rw [← Finset.sum_product']
  conv_lhs => rw [mixSet]
  refine Finset.sum_image_of_pairwise_eq_zero ?_
  rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq hne h
  obtain ⟨ha, hb⟩ := Finset.mem_product.1 hp
  obtain ⟨ha', hb'⟩ := Finset.mem_product.1 hq
  have := hC.eq_zero (mix_mem_mixSet t ha hb) (not_extreme_of_two h1 h0 ha ha' hb hb' hne h)
  change C.P (mixSet t A B) (mix t a b) * _ = 0
  rw [this, zero_mul]

/-- Utility vectors matter only up to a positive factor and an additive constant. -/
theorem claim_7_3_scale_translation (A : Finset (Lottery Y)) (x : Lottery Y) (u : Y → ℝ) {k : ℝ}
    (hk : 0 < k) (c : ℝ) : (fun i => k * u i + c) ∈ optSet A x ↔ u ∈ optSet A x := by
  have e : ∀ y : Lottery Y, (fun i => k * u i + c) ⬝ᵥ y.1 = k * (u ⬝ᵥ y.1) + c := by
    intro y
    have h1 : ∑ i, y.1 i = 1 := y.2.2
    simp only [dotProduct, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, h1, mul_one,
      mul_assoc]
  refine forall₂_congr fun y _ => ?_
  rw [e, e, add_le_add_iff_right]
  exact mul_le_mul_iff_right₀ hk

/-- **Footnote 5** (p. 109): expected-utility preferences satisfy independence. -/
theorem claim_7_3_independence (u : Y → ℝ) (x y z : Lottery Y) {t : unitInterval}
    (h0 : 0 < (t : ℝ)) :
    u ⬝ᵥ y.1 ≤ u ⬝ᵥ x.1 ↔ u ⬝ᵥ (mix t y z).1 ≤ u ⬝ᵥ (mix t x z).1 := by
  rw [mix_dot, mix_dot, add_le_add_iff_right]
  exact (mul_le_mul_iff_right₀ h0).symm

end CE.StochasticChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The cones `N(A, x)`

Chambers and Echenique, *Revealed Preference Theory*, Section 7.3 (pp. 110-112): the facts on
convex cones used in the discussion of Theorem 7.9, for finite sets of vectors in `ℝⁿ`.

* `N(A, x)` is a convex cone that contains `0`, and it is polyhedral.
* Every polyhedral cone is of the form `N(A, x)`. The book calls a convex cone "pointed" if it
  contains `0` and says that *any* pointed cone has this form; this needs "polyhedral"
  (`claim_7_3_pointed_cone_printed_false`), also for closed cones that contain no line
  (`claim_7_3_closed_cone_printed_false`).
* Duality: the cone spanned by `A` is `N(K, 0)` for `K = N(A, 0)`.
* `N(∑ βᵢ Dᵢ, ∑ βᵢ yᵢ)` does not depend on the weights `βᵢ > 0`.
-/

namespace CE.StochasticChoice

variable {n : Type*} [Fintype n]

/-- The set `N(A, x)` for a set `A` of vectors (Chambers-Echenique, p. 110). -/
def normalCone (A : Set (n → ℝ)) (x : n → ℝ) : Set (n → ℝ) :=
  {u | ∀ y ∈ A, u ⬝ᵥ y ≤ u ⬝ᵥ x}

theorem optSet_eq_normalCone (A : Finset (Lottery n)) (x : Lottery n) :
    optSet A x = normalCone (Subtype.val '' (A : Set (Lottery n))) x.1 := by
  ext u
  simp [optSet, normalCone]

/-- A **polyhedral cone**: a finite intersection of half-spaces through the origin (p. 110). -/
def IsPolyhedralCone (K : Set (n → ℝ)) : Prop :=
  ∃ s : Finset (n → ℝ), K = {u | ∀ a ∈ s, u ⬝ᵥ a ≤ 0}

/-- `N(A, x)` is a convex cone containing the origin (p. 110). -/
theorem claim_7_3_convex_cone (A : Set (n → ℝ)) (x : n → ℝ) :
    (0 : n → ℝ) ∈ normalCone A x ∧ ∀ u ∈ normalCone A x, ∀ v ∈ normalCone A x, ∀ α β : ℝ,
      0 ≤ α → 0 ≤ β → α • u + β • v ∈ normalCone A x := by
  refine ⟨fun y _ => by simp, fun u hu v hv α β hα hβ y hy => ?_⟩
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hu y hy) hα)
    (mul_le_mul_of_nonneg_left (hv y hy) hβ)

/-- `N(A, x) = N(A - x, 0)` (p. 110). -/
theorem claim_7_3_translate (A : Set (n → ℝ)) (x : n → ℝ) :
    normalCone A x = normalCone ((fun a => a - x) '' A) 0 := by
  ext u
  simp [normalCone, dotProduct_sub]

/-- **Cones and decision problems** (p. 110, Figure 7.1): the polyhedral cones are exactly the sets
`N(A, x)` with `A` finite and `x ∈ A`. -/
theorem claim_7_3_cone_representation (K : Set (n → ℝ)) :
    IsPolyhedralCone K ↔ ∃ A : Finset (n → ℝ), ∃ x ∈ A, K = normalCone A x := by
  classical
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨insert 0 s, 0, Finset.mem_insert_self _ _, ?_⟩
    ext u
    simp [normalCone]
  · rintro ⟨A, x, -, rfl⟩
    refine ⟨A.image fun a => a - x, ?_⟩
    ext u
    simp [normalCone, dotProduct_sub]

/-- The sets `N(A, x)` are polyhedral cones (p. 110). -/
theorem claim_7_3_polyhedral {A : Finset (n → ℝ)} {x : n → ℝ} (hx : x ∈ A) :
    IsPolyhedralCone (normalCone (A : Set (n → ℝ)) x) :=
  (claim_7_3_cone_representation _).2 ⟨A, x, hx, rfl⟩

/-- **"Any pointed cone is of the form `N(A, x)`" is false as printed** (p. 110), with "pointed" in
the book's sense, a convex cone that contains the origin: the open half-plane together with the
origin is a counterexample. -/
theorem claim_7_3_pointed_cone_printed_false : ∃ K : Set (Fin 2 → ℝ), (0 : Fin 2 → ℝ) ∈ K ∧
    (∀ u ∈ K, ∀ v ∈ K, ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α • u + β • v ∈ K) ∧
    ¬ ∃ A : Finset (Fin 2 → ℝ), ∃ x ∈ A, K = normalCone A x := by
  refine ⟨{u | u = 0 ∨ 0 < u 0}, Or.inl rfl, ?_, ?_⟩
  · intro u hu v hv α β hα hβ
    have hle : ∀ w : Fin 2 → ℝ, (w = 0 ∨ 0 < w 0) → 0 ≤ w 0 := by
      rintro w (h | h)
      · rw [h]
        exact le_rfl
      · exact h.le
    change α • u + β • v = 0 ∨ 0 < α * u 0 + β * v 0
    rcases hα.eq_or_lt with rfl | hα'
    · rcases hβ.eq_or_lt with rfl | hβ'
      · exact Or.inl (by simp)
      · rcases hv with h | h
        · exact Or.inl (by simp [h])
        · right
          rw [zero_mul, zero_add]
          exact mul_pos hβ' h
    · rcases hu with h | h
      · rcases hβ.eq_or_lt with rfl | hβ'
        · exact Or.inl (by simp [h])
        · rcases hv with h' | h'
          · exact Or.inl (by simp [h, h'])
          · right
            exact add_pos_of_nonneg_of_pos (mul_nonneg hα (hle u (Or.inl h))) (mul_pos hβ' h')
      · right
        exact add_pos_of_pos_of_nonneg (mul_pos hα' h) (mul_nonneg hβ (hle v hv))
  · rintro ⟨A, x, -, h⟩
    -- the limit point `(0, 1)` would be in `K`
    have h1 : (![0, 1] : Fin 2 → ℝ) ∈ normalCone (A : Set (Fin 2 → ℝ)) x := by
      intro y hy
      by_contra hlt
      push Not at hlt
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
        one_mul, zero_add] at hlt
      have hs : 0 < |x 0 - y 0| + 1 := by positivity
      have hmem : (![(y 1 - x 1) / (|x 0 - y 0| + 1), 1] : Fin 2 → ℝ) ∈
          normalCone (A : Set (Fin 2 → ℝ)) x := by
        rw [← h]
        exact Or.inr (div_pos (sub_pos.2 hlt) hs)
      have h2 := hmem y hy
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul] at h2
      have h3 : (y 1 - x 1) / (|x 0 - y 0| + 1) * (x 0 - y 0) < y 1 - x 1 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hs]
        refine mul_lt_mul_of_pos_left ?_ (sub_pos.2 hlt)
        linarith [le_abs_self (x 0 - y 0)]
      linarith
    rw [← h] at h1
    rcases h1 with h1 | h1
    · have := congrFun h1 1
      simp at this
    · simp at h1

/-- The claim also fails for a closed convex cone that contains no line: the circular cone in `ℝ³`
is not of the form `N(A, x)` with `A` finite. -/
theorem claim_7_3_closed_cone_printed_false : ∃ K : Set (Fin 3 → ℝ), IsClosed K ∧
    (0 : Fin 3 → ℝ) ∈ K ∧
    (∀ u ∈ K, ∀ v ∈ K, ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α • u + β • v ∈ K) ∧
    (∀ u ∈ K, -u ∈ K → u = 0) ∧
    ¬ ∃ A : Finset (Fin 3 → ℝ), ∃ x ∈ A, K = normalCone A x := by
  refine ⟨{u | 0 ≤ u 2 ∧ u 0 ^ 2 + u 1 ^ 2 ≤ u 2 ^ 2}, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : IsClosed {u : Fin 3 → ℝ | 0 ≤ u 2} := isClosed_le (by fun_prop) (by fun_prop)
    have h2 : IsClosed {u : Fin 3 → ℝ | u 0 ^ 2 + u 1 ^ 2 ≤ u 2 ^ 2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact h1.inter h2
  · simp
  · rintro u ⟨hu, hu'⟩ v ⟨hv, hv'⟩ α β hα hβ
    have hcs : u 0 * v 0 + u 1 * v 1 ≤ u 2 * v 2 := by
      refine le_of_sq_le_sq ?_ (mul_nonneg hu hv)
      have h1 : (u 0 * v 0 + u 1 * v 1) ^ 2 ≤ (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
        nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0)]
      have h2 : (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) ≤ u 2 ^ 2 * v 2 ^ 2 :=
        mul_le_mul hu' hv' (by positivity) (by positivity)
      rw [mul_pow]
      exact h1.trans h2
    refine ⟨add_nonneg (mul_nonneg hα hu) (mul_nonneg hβ hv), ?_⟩
    change (α * u 0 + β * v 0) ^ 2 + (α * u 1 + β * v 1) ^ 2 ≤ (α * u 2 + β * v 2) ^ 2
    have h1 := mul_le_mul_of_nonneg_left hu' (sq_nonneg α)
    have h2 := mul_le_mul_of_nonneg_left hv' (sq_nonneg β)
    have h3 := mul_le_mul_of_nonneg_left hcs (mul_nonneg hα hβ)
    nlinarith
  · rintro u ⟨hu, hu'⟩ ⟨hv, -⟩
    have h2 : u 2 = 0 := le_antisymm (by simpa using hv) hu
    rw [h2] at hu'
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro hK
    obtain ⟨s, hs⟩ := (claim_7_3_cone_representation _).2 hK
    let p : ℝ → Fin 3 → ℝ := fun t => ![1 - t ^ 2, 2 * t, 1 + t ^ 2]
    have hdot : ∀ t (a : Fin 3 → ℝ),
        p t ⬝ᵥ a = (1 - t ^ 2) * a 0 + 2 * t * a 1 + (1 + t ^ 2) * a 2 := by
      intro t a
      rw [dotProduct, Fin.sum_univ_three]
      rfl
    have hp : ∀ t, ∀ a ∈ s, p t ⬝ᵥ a ≤ 0 := by
      intro t
      have : p t ∈ {u : Fin 3 → ℝ | 0 ≤ u 2 ∧ u 0 ^ 2 + u 1 ^ 2 ≤ u 2 ^ 2} := by
        change 0 ≤ 1 + t ^ 2 ∧ (1 - t ^ 2) ^ 2 + (2 * t) ^ 2 ≤ (1 + t ^ 2) ^ 2
        exact ⟨by positivity, by nlinarith⟩
      rwa [hs] at this
    -- every boundary point lies on one of the finitely many hyperplanes
    have h1 : ∀ t : ℝ, ∃ a ∈ s, p t ⬝ᵥ a = 0 ∧ a 2 < 0 := by
      intro t
      by_contra hn
      push Not at hn
      have h2 : ∀ a ∈ s, ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), p t ⬝ᵥ a - ε * a 2 ≤ 0 := by
        intro a ha
        have hpos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
        rcases (hp t a ha).lt_or_eq with h | h
        · have hc : Continuous fun ε : ℝ => p t ⬝ᵥ a - ε * a 2 := by fun_prop
          have h3 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
          rw [zero_mul, sub_zero] at h3
          exact (h3.eventually_lt_const h).mono fun ε h => h.le
        · refine hpos.mono fun ε hε => ?_
          have := mul_nonneg hε.le (hn a ha h)
          linarith
      have h3 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < 1 :=
        nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
      have hpos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
      obtain ⟨ε, ⟨h4, h5⟩, h6⟩ :=
        (((Filter.eventually_all_finset s).2 h2).and h3 |>.and hpos).exists
      have h7 : (![1 - t ^ 2, 2 * t, 1 + t ^ 2 - ε] : Fin 3 → ℝ) ∈
          {u : Fin 3 → ℝ | 0 ≤ u 2 ∧ u 0 ^ 2 + u 1 ^ 2 ≤ u 2 ^ 2} := by
        rw [hs]
        intro a ha
        have h8 := h4 a ha
        rw [hdot] at h8
        rw [dotProduct, Fin.sum_univ_three]
        change (1 - t ^ 2) * a 0 + 2 * t * a 1 + (1 + t ^ 2 - ε) * a 2 ≤ 0
        linarith
      have h8 : (1 - t ^ 2) ^ 2 + (2 * t) ^ 2 ≤ (1 + t ^ 2 - ε) ^ 2 := h7.2
      nlinarith [sq_nonneg t]
    choose f hf hf0 hf2 using h1
    obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite
      fun k : ℕ => (⟨f k, hf k⟩ : s)
    have he' : f i = f j := congrArg Subtype.val he
    have hij' : (i : ℝ) - j ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hij)
    have e1 := hf0 i
    have e2 := hf0 j
    have e3 := hp (((i : ℝ) + j) / 2) (f i) (hf i)
    have e4 := hp (2 * j - i) (f i) (hf i)
    rw [← he'] at e2
    rw [hdot] at e1 e2 e3 e4
    have hd := pow_pos (abs_pos.2 hij') 2
    rw [sq_abs] at hd
    have hA : f i 2 - f i 0 = 0 := by
      have g1 : 0 ≤ (f i 2 - f i 0) * ((i : ℝ) - j) ^ 2 := by nlinarith
      have g2 : (f i 2 - f i 0) * ((i : ℝ) - j) ^ 2 ≤ 0 := by nlinarith
      exact (mul_eq_zero.1 (le_antisymm g2 g1)).resolve_right hd.ne'
    have hB : f i 1 = 0 := by
      have : ((i : ℝ) - j) * f i 1 = 0 := by nlinarith
      exact (mul_eq_zero.1 this).resolve_left hij'
    have h2 := hf2 i
    rw [hB] at e1
    nlinarith

/-- The set of nonnegative linear combinations of `A`, the book's `pos(A)` (footnote 6, p. 111). -/
def posHull (A : Finset (n → ℝ)) : Set (n → ℝ) :=
  {d | ∃ c : (n → ℝ) → ℝ, (∀ a, 0 ≤ c a) ∧ d = ∑ a ∈ A, c a • a}

/-- **Duality** (p. 111): if `K = N(A, 0)` then `pos(A) = N(K, 0)`. -/
theorem claim_7_3_pos_eq (A : Finset (n → ℝ)) :
    posHull A = normalCone (normalCone (A : Set (n → ℝ)) 0) 0 := by
  classical
  ext d
  constructor
  · rintro ⟨c, hc, rfl⟩ u hu
    rw [dotProduct_zero, sum_dotProduct]
    refine Finset.sum_nonpos fun a ha => ?_
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
    have := hu a ha
    rw [dotProduct_zero] at this
    exact mul_nonpos_of_nonneg_of_nonpos (hc a) this
  · intro hd
    obtain ⟨η, hη, he⟩ := (CE.Foundations.farkas_rows (fun a : A => -a.1) (-d)).1 fun θ hθ => by
      have := hd θ fun a ha => by
        have := hθ ⟨a, ha⟩
        rw [neg_dotProduct, dotProduct_comm] at this
        rw [dotProduct_zero]
        linarith
      rw [dotProduct_zero] at this
      rw [neg_dotProduct]
      linarith
    refine ⟨fun a => if ha : a ∈ A then η ⟨a, ha⟩ else 0, fun a => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hη _
      · exact le_rfl
    · funext i
      have h1 := he i
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_inj] at h1
      rw [h1, Finset.sum_apply, ← Finset.sum_coe_sort A]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [a.2, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]

omit [Fintype n] in
/-- If the finite set `A'` is contained in `pos(A)` and `0 ∈ A`, then `λ A' ⊆ conv(A)` for some
`λ > 0` (p. 111). -/
theorem claim_7_3_scale_into_hull {A A' : Finset (n → ℝ)} (h0 : (0 : n → ℝ) ∈ A)
    (h : ∀ d ∈ A', d ∈ posHull A) :
    ∃ t : ℝ, 0 < t ∧ ∀ d ∈ A', t • d ∈ convexHull ℝ (A : Set (n → ℝ)) := by
  classical
  choose! c hc hd using h
  set K : ℝ := ∑ d ∈ A', ∑ a ∈ A, c d a with hK
  have hK1 : ∀ d ∈ A', ∑ a ∈ A, c d a ≤ K := fun d hd =>
    Finset.single_le_sum (f := fun d => ∑ a ∈ A, c d a)
      (fun d hd => Finset.sum_nonneg fun a _ => hc d hd a) hd
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun d hd => Finset.sum_nonneg fun a _ => hc d hd a
  refine ⟨1 / (1 + K), by positivity, fun d hdA => ?_⟩
  set κ : ℝ := ∑ a ∈ A, 1 / (1 + K) * c d a with hκ
  have hκ1 : κ ≤ 1 := by
    rw [hκ, ← Finset.mul_sum, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith [hK1 d hdA]
  have key : (1 / (1 + K)) • d =
      ∑ a ∈ A, (1 / (1 + K) * c d a + if a = 0 then 1 - κ else 0) • a := by
    have h1 : ∑ a ∈ A, (if a = 0 then 1 - κ else 0) • a = 0 :=
      Finset.sum_eq_zero fun a _ => by split_ifs with ha <;> simp [ha]
    simp only [add_smul, Finset.sum_add_distrib]
    rw [h1, add_zero]
    conv_lhs => rw [hd d hdA, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_smul]
  rw [key]
  refine (convex_convexHull ℝ _).sum_mem (fun a _ => ?_) ?_ fun a ha => subset_convexHull ℝ _ ha
  · refine add_nonneg (mul_nonneg (by positivity) (hc d hdA a)) ?_
    split_ifs
    · linarith
    · exact le_rfl
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' A 0, ← hκ]
    simp [h0]

/-- The weighted sum `∑ βᵢ Dᵢ` of sets of vectors. -/
def weightedSum {k : Type*} [Fintype k] (β : k → ℝ) (D : k → Set (n → ℝ)) : Set (n → ℝ) :=
  {z | ∃ d : k → n → ℝ, (∀ i, d i ∈ D i) ∧ z = ∑ i, β i • d i}

/-- `N(∑ βᵢ Dᵢ, ∑ βᵢ yᵢ)` is the intersection of the cones `N(Dᵢ, yᵢ)` for positive weights. -/
theorem claim_7_3_weighted_eq_inter {k : Type*} [Fintype k] {β : k → ℝ} (hβ : ∀ i, 0 < β i)
    (D : k → Set (n → ℝ)) {y : k → n → ℝ} (hy : ∀ i, y i ∈ D i) :
    normalCone (weightedSum β D) (∑ i, β i • y i) = ⋂ i, normalCone (D i) (y i) := by
  classical
  ext u
  simp only [Set.mem_iInter]
  constructor
  · intro h i d hd
    have h1 := h _ ⟨Function.update y i d, fun j => ?_, rfl⟩
    · simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul] at h1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j => β j * (u ⬝ᵥ y j)) (Finset.mem_univ i)] at h1
      have h2 : ∑ j ∈ Finset.univ.erase i, β j * (u ⬝ᵥ Function.update y i d j) =
          ∑ j ∈ Finset.univ.erase i, β j * (u ⬝ᵥ y j) :=
        Finset.sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [h2, Function.update_self] at h1
      exact le_of_mul_le_mul_left (le_of_add_le_add_right h1) (hβ i)
    · by_cases hj : j = i
      · subst hj
        rwa [Function.update_self]
      · rw [Function.update_of_ne hj]
        exact hy j
  · rintro h _ ⟨d, hd, rfl⟩
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i _ (hd i)) (hβ i).le

/-- **Invariance** (p. 112): `N(∑ βᵢ Dᵢ, ∑ βᵢ yᵢ)` is independent of the weights `βᵢ`, as long as
they are positive. -/
theorem claim_7_3_weights_invariant {k : Type*} [Fintype k] {β β' : k → ℝ} (hβ : ∀ i, 0 < β i)
    (hβ' : ∀ i, 0 < β' i) (D : k → Set (n → ℝ)) {y : k → n → ℝ} (hy : ∀ i, y i ∈ D i) :
    normalCone (weightedSum β D) (∑ i, β i • y i) =
      normalCone (weightedSum β' D) (∑ i, β' i • y i) := by
  rw [claim_7_3_weighted_eq_inter hβ D hy, claim_7_3_weighted_eq_inter hβ' D hy]

end CE.StochasticChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Choice probabilities as Borel measures

Chambers and Echenique, *Revealed Preference Theory*, Section 7.3 (pp. 109-110). `P_A` is a Borel
probability measure on the space `X` of lotteries with `P_A(A) = 1`, and mixture continuity is
continuity of `λ ↦ P_{λA + (1 - λ)A'}` on `[0, 1]` for the topology of weak convergence. This module
proves that the definition of `MixtureContinuous` through expected values says exactly this.
-/

namespace CE.StochasticChoice

variable {Y : Type*} [Fintype Y]

/-- The space of lotteries is compact. -/
theorem compactSpace_lottery (Y : Type*) [Fintype Y] : CompactSpace (Lottery Y) := by
  have h1 : IsClosed {x : Y → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by
    have h2 : IsClosed {x : Y → ℝ | ∀ i, 0 ≤ x i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h3 : IsClosed {x : Y → ℝ | ∑ i, x i = 1} := isClosed_eq (by fun_prop) continuous_const
    exact h2.inter h3
  have h4 : IsCompact (Set.Icc (0 : Y → ℝ) 1) := isCompact_Icc
  refine isCompact_iff_compactSpace.1 (h4.of_isClosed_subset h1 fun x hx => ⟨hx.1, fun i => ?_⟩)
  have := Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
  rwa [hx.2] at this

/-- The Borel measure `P_A` on the space of lotteries (Chambers-Echenique, p. 109). -/
noncomputable def choiceMeasure (C : ChoiceProbabilities (Lottery Y)) (A : Finset (Lottery Y)) :
    MeasureTheory.Measure (Lottery Y) :=
  ∑ x ∈ A, ENNReal.ofReal (C.P A x) • MeasureTheory.Measure.dirac x

theorem choiceMeasure_apply (C : ChoiceProbabilities (Lottery Y)) (A : Finset (Lottery Y))
    {S : Set (Lottery Y)} (hS : MeasurableSet S) :
    choiceMeasure C A S = ∑ x ∈ A, ENNReal.ofReal (C.P A x) * S.indicator 1 x := by
  simp only [choiceMeasure, MeasureTheory.Measure.coe_finsetSum, Finset.sum_apply,
    MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.dirac_apply' _ hS, smul_eq_mul]

/-- `P_A` is a Borel probability measure on `X` with `P_A(A) = 1`, and it gives the point `x` the
probability `P_A(x)` (p. 109). -/
theorem claim_7_3_borel_measure (C : ChoiceProbabilities (Lottery Y)) {A : Finset (Lottery Y)}
    (hA : A.Nonempty) : MeasureTheory.IsProbabilityMeasure (choiceMeasure C A) ∧
      choiceMeasure C A (A : Set (Lottery Y)) = 1 ∧
      ∀ x, choiceMeasure C A {x} = ENNReal.ofReal (C.P A x) := by
  classical
  have h1 : ∑ x ∈ A, ENNReal.ofReal (C.P A x) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => C.nonneg A x, C.sum_eq_one A hA,
      ENNReal.ofReal_one]
  refine ⟨⟨?_⟩, ?_, fun x => ?_⟩
  · rw [choiceMeasure_apply C A MeasurableSet.univ]
    simpa using h1
  · rw [choiceMeasure_apply C A A.measurableSet, ← h1]
    exact Finset.sum_congr rfl fun x hx => by
      rw [Set.indicator_of_mem (Finset.mem_coe.2 hx), Pi.one_apply, mul_one]
  · rw [choiceMeasure_apply C A (measurableSet_singleton x)]
    by_cases hx : x ∈ A
    · rw [Finset.sum_eq_single_of_mem x hx fun y _ hne => by
        rw [Set.indicator_of_notMem (by simpa using hne), mul_zero]]
      simp
    · rw [C.eq_zero A x hx, ENNReal.ofReal_zero]
      exact Finset.sum_eq_zero fun y hy => by
        rw [Set.indicator_of_notMem (fun h => hx (by rwa [← Set.mem_singleton_iff.1 h])), mul_zero]

/-- The integral against `P_A` is the expected value. -/
theorem integral_choiceMeasure (C : ChoiceProbabilities (Lottery Y)) (A : Finset (Lottery Y))
    {f : Lottery Y → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂(choiceMeasure C A) = expect C A f := by
  have hi : ∀ x ∈ A, MeasureTheory.Integrable f
      (ENNReal.ofReal (C.P A x) • MeasureTheory.Measure.dirac x) := fun x _ =>
    (MeasureTheory.integrable_dirac' hf.stronglyMeasurable (by simp)).smul_measure
      ENNReal.ofReal_ne_top
  rw [choiceMeasure, MeasureTheory.integral_finsetSum_measure hi, expect]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac' _ _ hf.stronglyMeasurable,
    ENNReal.toReal_ofReal (C.nonneg A x), smul_eq_mul]

/-- `P_A` as an element of the space of probability measures with the weak topology. -/
noncomputable def choiceProb (C : ChoiceProbabilities (Lottery Y)) {A : Finset (Lottery Y)}
    (hA : A.Nonempty) : MeasureTheory.ProbabilityMeasure (Lottery Y) :=
  ⟨choiceMeasure C A, (claim_7_3_borel_measure C hA).1⟩

/-- **Mixture continuity is weak continuity** (p. 110): `MixtureContinuous` says that
`λ ↦ P_{λA + (1 - λ)B}` is continuous from `[0, 1]` to the Borel probability measures on the space
of lotteries, with the topology of weak convergence. -/
theorem claim_7_3_mixtureContinuous_iff (C : ChoiceProbabilities (Lottery Y)) :
    MixtureContinuous C ↔ ∀ A B : Finset (Lottery Y), ∀ (hA : A.Nonempty) (hB : B.Nonempty),
      Continuous fun t : unitInterval => choiceProb C (mixSet_nonempty t hA hB) := by
  have := compactSpace_lottery Y
  have key : ∀ (A B : Finset (Lottery Y)) (hA : A.Nonempty) (hB : B.Nonempty)
      (f : BoundedContinuousFunction (Lottery Y) ℝ) (t : unitInterval),
      ∫ x, f x ∂(choiceProb C (mixSet_nonempty t hA hB) : MeasureTheory.Measure (Lottery Y)) =
        expect C (mixSet t A B) f := fun A B hA hB f t =>
    integral_choiceMeasure C _ f.continuous
  refine forall₂_congr fun A B => ⟨fun h hA hB => ?_, fun h hA hB f hf => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t
    refine MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    have h2 := (h hA hB f f.continuous).tendsto t
    rw [← key A B hA hB f t] at h2
    exact h2.congr fun s => (key A B hA hB f s).symm
  · rw [continuous_iff_continuousAt]
    intro t
    have h1 := MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
      ((h hA hB).tendsto t) (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)
    have h2 := h1.congr fun s => key A B hA hB (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩) s
    have h3 := key A B hA hB (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩) t
    rw [h3] at h2
    exact h2

end CE.StochasticChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Random expected utility: rationalizability and the necessity of the axioms

Chambers and Echenique, *Revealed Preference Theory*, Section 7.3 (pp. 109-110). The probability on
utility vectors is a finitely additive probability on the algebra generated by the sets `N(A, x)`;
with countable additivity Theorem 7.9 is false (see `ExpectedCounterexamples`). Regularity of the
probability says that for every nonempty finite `A` the set of `u` with exactly one maximizer in
`A` has probability one; this set belongs to the algebra (`uniqueMax_mem`).

This module proves that a rationalizable system is monotone, linear, extreme and mixture
continuous. It also proves that regularity of the probability follows from
`P_A(x) = μ(N(A, x))` alone, because the numbers `P_A(x)` add up to one.
-/

namespace CE.StochasticChoice

/-- A **finitely additive probability** on a family `𝒜` of sets (used for algebras of sets). -/
structure IsFinAddProb {Ω : Type*} (𝒜 : Set (Set Ω)) (m : Set Ω → ℝ) : Prop where
  nonneg : ∀ S ∈ 𝒜, 0 ≤ m S
  univ : m Set.univ = 1
  add : ∀ S ∈ 𝒜, ∀ T ∈ 𝒜, Disjoint S T → m (S ∪ T) = m S + m T

namespace IsFinAddProb

variable {Ω : Type*} {𝒜 : Set (Set Ω)} {m : Set Ω → ℝ}

theorem empty (h : IsFinAddProb 𝒜 m) (h𝒜 : MeasureTheory.IsSetAlgebra 𝒜) : m ∅ = 0 := by
  have := h.add ∅ h𝒜.empty_mem ∅ h𝒜.empty_mem (Set.disjoint_empty _)
  rw [Set.union_empty] at this
  linarith

theorem inter_add_diff (h : IsFinAddProb 𝒜 m) (h𝒜 : MeasureTheory.IsSetAlgebra 𝒜) {S T : Set Ω}
    (hS : S ∈ 𝒜) (hT : T ∈ 𝒜) : m (S ∩ T) + m (S \ T) = m S := by
  rw [← h.add _ (h𝒜.inter_mem hS hT) _ (h𝒜.sdiff_mem hS hT)
    (Set.disjoint_sdiff_right.mono_left Set.inter_subset_right), Set.inter_union_sdiff]

theorem mono (h : IsFinAddProb 𝒜 m) (h𝒜 : MeasureTheory.IsSetAlgebra 𝒜) {S T : Set Ω}
    (hS : S ∈ 𝒜) (hT : T ∈ 𝒜) (hST : S ⊆ T) : m S ≤ m T := by
  have h1 := h.inter_add_diff h𝒜 hT hS
  rw [Set.inter_eq_self_of_subset_right hST] at h1
  linarith [h.nonneg _ (h𝒜.sdiff_mem hT hS)]

theorem compl (h : IsFinAddProb 𝒜 m) (h𝒜 : MeasureTheory.IsSetAlgebra 𝒜) {S : Set Ω}
    (hS : S ∈ 𝒜) : m Sᶜ = 1 - m S := by
  have h1 := h.inter_add_diff h𝒜 h𝒜.univ_mem hS
  rw [Set.univ_inter, ← Set.compl_eq_univ_sdiff, h.univ] at h1
  linarith

/-- Sets of probability one do not matter. -/
theorem inter_of_one (h : IsFinAddProb 𝒜 m) (h𝒜 : MeasureTheory.IsSetAlgebra 𝒜) {S T : Set Ω}
    (hS : S ∈ 𝒜) (hT : T ∈ 𝒜) (h1 : m T = 1) : m (S ∩ T) = m S := by
  have h2 := h.inter_add_diff h𝒜 hS hT
  have h3 := h.mono h𝒜 (h𝒜.sdiff_mem hS hT) (h𝒜.compl_mem hT) fun x hx => hx.2
  rw [h.compl h𝒜 hT] at h3
  linarith [h.nonneg _ (h𝒜.sdiff_mem hS hT)]

theorem sum_biUnion (h : IsFinAddProb 𝒜 m) (h𝒜 : MeasureTheory.IsSetAlgebra 𝒜) {ι : Type*}
    (s : Finset ι) (f : ι → Set Ω) (hf : ∀ i ∈ s, f i ∈ 𝒜)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) :
    m (⋃ i ∈ s, f i) = ∑ i ∈ s, m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.empty h𝒜]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
      h.add _ (hf a (Finset.mem_insert_self _ _)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) fun i hi j hj =>
        hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)]
    · exact h𝒜.biUnion_mem _ fun i hi => hf i (Finset.mem_insert_of_mem hi)
    · rw [Set.disjoint_iUnion₂_right]
      exact fun i hi => hd a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
        fun e => ha (e ▸ hi)

end IsFinAddProb

variable {Y : Type*} [Fintype Y]

/-- The sets `N(A, x)`, for `A` a finite set of lotteries and `x ∈ A`. -/
def optSets (Y : Type*) [Fintype Y] : Set (Set (Y → ℝ)) :=
  {S | ∃ A : Finset (Lottery Y), ∃ x ∈ A, S = optSet A x}

/-- The **algebra** of sets of utility vectors generated by the sets `N(A, x)`. -/
def optAlgebra (Y : Type*) [Fintype Y] : Set (Set (Y → ℝ)) :=
  MeasureTheory.generateSetAlgebra (optSets Y)

theorem isSetAlgebra_optAlgebra (Y : Type*) [Fintype Y] :
    MeasureTheory.IsSetAlgebra (optAlgebra Y) :=
  MeasureTheory.isSetAlgebra_generateSetAlgebra

/-- The utility vectors that have a unique maximizer in `A`. -/
def uniqueMax (A : Finset (Lottery Y)) : Set (Y → ℝ) :=
  {u | ∃! x, x ∈ A ∧ u ∈ optSet A x}

/-- A system of choice probabilities on the lotteries over `Y`. -/
abbrev LotteryRule (Y : Type*) [Fintype Y] : Type _ := ChoiceProbabilities (Lottery Y)

/-- The finitely additive probability `m` on utility vectors **rationalizes** the system `C`
(Chambers-Echenique, p. 109, with a finitely additive probability on the algebra generated by the
sets `N(A, x)`): `P_A(x) = m(N(A, x))`, and `m` is regular. -/
structure FinAddRationalizes (C : LotteryRule Y) (m : Set (Y → ℝ) → ℝ) : Prop where
  prob : IsFinAddProb (optAlgebra Y) m
  eq : ∀ A : Finset (Lottery Y), ∀ x ∈ A, C.P A x = m (optSet A x)
  regular : ∀ A : Finset (Lottery Y), A.Nonempty → m (uniqueMax A) = 1

/-- **Expected-utility rationalizable** systems (p. 109), with a finitely additive probability. -/
def FinAddRationalizable (C : ChoiceProbabilities (Lottery Y)) : Prop :=
  ∃ m : Set (Y → ℝ) → ℝ, FinAddRationalizes C m

theorem optSet_mem {A : Finset (Lottery Y)} {x : Lottery Y} (hx : x ∈ A) :
    optSet A x ∈ optAlgebra Y :=
  MeasureTheory.self_subset_generateSetAlgebra ⟨A, x, hx, rfl⟩

theorem cell_mem (A : Finset (Lottery Y)) (x : Lottery Y) : cell A x ∈ optAlgebra Y := by
  classical
  have e : cell A x = ⋂ y ∈ A.filter (· ≠ x), (optSet {x, y} y)ᶜ := by
    ext u
    simp only [cell, optSet, Set.mem_iInter, Finset.mem_filter, Set.mem_compl_iff,
      Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      le_refl, and_true, not_le, and_imp]
  rw [e]
  exact (isSetAlgebra_optAlgebra Y).biInter_mem _ fun y _ =>
    (isSetAlgebra_optAlgebra Y).compl_mem (optSet_mem (by simp))

theorem uniqueMax_eq (A : Finset (Lottery Y)) : uniqueMax A = ⋃ x ∈ A, cell A x := by
  ext u
  simp only [uniqueMax, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨hx, hu⟩, huniq⟩
    refine ⟨x, hx, fun y hy hne => lt_of_le_of_ne (hu y hy) fun e => hne (huniq y ⟨hy, ?_⟩)⟩
    intro z hz
    rw [e]
    exact hu z hz
  · rintro ⟨x, hx, hu⟩
    refine ⟨x, ⟨hx, cell_subset_optSet A x hu⟩, ?_⟩
    rintro y ⟨hy, hu'⟩
    by_contra hne
    exact absurd (hu y hy hne) (not_lt.2 (hu' x hx))

theorem uniqueMax_mem (A : Finset (Lottery Y)) : uniqueMax A ∈ optAlgebra Y := by
  rw [uniqueMax_eq]
  exact (isSetAlgebra_optAlgebra Y).biUnion_mem _ fun x _ => cell_mem A x

theorem cells_disjoint {A : Finset (Lottery Y)} {x y : Lottery Y} (hx : x ∈ A) (hy : y ∈ A)
    (hne : x ≠ y) : Disjoint (cell A x) (cell A y) :=
  (cell_disjoint hx hy hne).mono_right (cell_subset_optSet A y)

theorem optSet_inter_uniqueMax {A : Finset (Lottery Y)} {x : Lottery Y} (hx : x ∈ A) :
    optSet A x ∩ uniqueMax A = cell A x := by
  rw [uniqueMax_eq]
  ext u
  simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨h1, y, hy, h2⟩
    by_cases h : y = x
    · rwa [← h]
    · exact absurd h1 (Set.disjoint_left.1 (cell_disjoint hy hx h) h2)
  · exact fun h => ⟨cell_subset_optSet A x h, x, hx, h⟩

/-- Every nonempty finite set of lotteries has an optimal element. -/
theorem iUnion_optSet {A : Finset (Lottery Y)} (hA : A.Nonempty) :
    ⋃ x ∈ A, optSet A x = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro u
  obtain ⟨x, hx, h⟩ := A.exists_max_image (fun y => u ⬝ᵥ y.1) hA
  simp only [Set.mem_iUnion]
  exact ⟨x, hx, h⟩

namespace FinAddRationalizes

variable {C : ChoiceProbabilities (Lottery Y)} {m : Set (Y → ℝ) → ℝ}

/-- For a rationalizing probability the closed set `N(A, x)` and the set of strict optima have the
same probability. -/
theorem cell_eq (h : FinAddRationalizes C m) {A : Finset (Lottery Y)} {x : Lottery Y}
    (hx : x ∈ A) : m (cell A x) = C.P A x := by
  rw [h.eq A x hx, ← optSet_inter_uniqueMax hx]
  exact h.prob.inter_of_one (isSetAlgebra_optAlgebra Y) (optSet_mem hx) (uniqueMax_mem A)
    (h.regular A ⟨x, hx⟩)

/-- The sets `N(B, b)`, `b ∈ B`, are a partition up to probability zero. -/
theorem sum_inter (h : FinAddRationalizes C m) {S : Set (Y → ℝ)} (hS : S ∈ optAlgebra Y)
    {B : Finset (Lottery Y)} (hB : B.Nonempty) : ∑ b ∈ B, m (S ∩ optSet B b) = m S := by
  have hal := isSetAlgebra_optAlgebra Y
  have h1 : ∀ b ∈ B, m (S ∩ optSet B b) = m (S ∩ cell B b) := by
    intro b hb
    rw [← optSet_inter_uniqueMax hb, ← Set.inter_assoc]
    exact (h.prob.inter_of_one hal (hal.inter_mem hS (optSet_mem hb)) (uniqueMax_mem B)
      (h.regular B hB)).symm
  rw [Finset.sum_congr rfl h1, ← h.prob.sum_biUnion hal B _
    (fun b _ => hal.inter_mem hS (cell_mem B b))
    fun i hi j hj hne => (cells_disjoint hi hj hne).mono Set.inter_subset_right
      Set.inter_subset_right, ← Set.inter_iUnion₂, ← uniqueMax_eq]
  exact h.prob.inter_of_one hal hS (uniqueMax_mem B) (h.regular B hB)

/-- **Theorem 7.9, necessity of monotonicity** (Chambers-Echenique, pp. 109-110). -/
theorem monotone (h : FinAddRationalizes C m) : C.Regular := by
  intro A B hAB x hx
  rw [h.eq A x hx, h.eq B x (hAB hx)]
  exact h.prob.mono (isSetAlgebra_optAlgebra Y) (optSet_mem (hAB hx)) (optSet_mem hx)
    fun u hu y hy => hu y (hAB hy)

/-- **Theorem 7.9, necessity of linearity.** -/
theorem linear (h : FinAddRationalizes C m) : LinearRule C := by
  intro t h0 h1 A x hx y
  have hy : y ∈ ({y} : Finset (Lottery Y)) := Finset.mem_singleton_self y
  rw [h.eq _ _ (mix_mem_mixSet t hx hy), optSet_mixSet h0 h1 hx hy, optSet_singleton,
    Set.inter_univ, h.eq A x hx]

/-- **Theorem 7.9, necessity of extremeness.** -/
theorem extreme (h : FinAddRationalizes C m) : ExtremeRule C := by
  refine extremeRule_of_eq_zero fun A x hx hne => ?_
  have e : cell A x = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun u hu => hne (extreme_of_mem_cell hx hu)
  rw [← h.cell_eq hx, e, h.prob.empty (isSetAlgebra_optAlgebra Y)]

/-- The expected value under a mixture, on the whole closed interval. -/
theorem expect_mixSet (h : FinAddRationalizes C m) (t : unitInterval) {A B : Finset (Lottery Y)}
    (hA : A.Nonempty) (hB : B.Nonempty) (f : Lottery Y → ℝ) :
    expect C (mixSet t A B) f =
      ∑ a ∈ A, ∑ b ∈ B, m (optSet A a ∩ optSet B b) * f (mix t a b) := by
  rcases t.2.1.eq_or_lt with h0 | h0
  · have e : t = 0 := Subtype.ext h0.symm
    subst e
    rw [mixSet_zero hA, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    simp only [mix_zero]
    rw [← Finset.sum_mul, h.eq B b hb]
    congr 1
    rw [← h.sum_inter (optSet_mem hb) hA]
    exact Finset.sum_congr rfl fun a _ => by rw [Set.inter_comm]
  rcases t.2.2.eq_or_lt with h1 | h1
  · have e : t = 1 := Subtype.ext h1
    subst e
    rw [mixSet_one A hB]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [mix_one]
    rw [← Finset.sum_mul, h.eq A a ha, h.sum_inter (optSet_mem ha) hB]
  · rw [expect, h.extreme.sum_mixSet h0 h1]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    rw [h.eq _ _ (mix_mem_mixSet t ha hb), optSet_mixSet h0 h1 ha hb]

/-- **Theorem 7.9, necessity of mixture continuity**, on the closed interval `[0, 1]`. -/
theorem mixtureContinuous (h : FinAddRationalizes C m) : MixtureContinuous C := by
  intro A B hA hB f hf
  simp only [h.expect_mixSet _ hA hB]
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    continuous_const.mul (hf.comp (continuous_mix a b))

end FinAddRationalizes

/-- Regularity of the probability is automatic (p. 109): if `P_A(x) = m(N(A, x))` for all `A` and
`x`, then the utility vectors with two or more maximizers have probability zero. -/
theorem claim_7_3_regular_automatic {C : ChoiceProbabilities (Lottery Y)} {m : Set (Y → ℝ) → ℝ}
    (hm : IsFinAddProb (optAlgebra Y) m)
    (h : ∀ A : Finset (Lottery Y), ∀ x ∈ A, C.P A x = m (optSet A x)) : FinAddRationalizes C m := by
  refine ⟨hm, h, fun A hA => ?_⟩
  classical
  have hal := isSetAlgebra_optAlgebra Y
  have hU := uniqueMax_mem A
  have hge : ∀ s ⊆ A, m (⋃ x ∈ s, (optSet A x \ uniqueMax A)) ≤
      ∑ x ∈ s, m (optSet A x \ uniqueMax A) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hm.empty hal]
    | insert a s ha ih =>
      intro hs
      have hs' : s ⊆ A := fun i hi => hs (Finset.mem_insert_of_mem hi)
      have ha' := hal.sdiff_mem (optSet_mem (hs (Finset.mem_insert_self a s))) hU
      have hT := hal.biUnion_mem s (s := fun x => optSet A x \ uniqueMax A)
        fun i hi => hal.sdiff_mem (optSet_mem (hs' hi)) hU
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← Set.union_sdiff_self,
        hm.add _ ha' _ (hal.sdiff_mem hT ha') Set.disjoint_sdiff_right]
      have := hm.mono hal (hal.sdiff_mem hT ha') hT Set.sdiff_subset
      linarith [ih hs']
  -- off the set of unique maximizers every utility vector has at least two maximizers
  have h1 : ∑ x ∈ A, m (optSet A x) = 1 := by
    rw [← C.sum_eq_one A hA]
    exact Finset.sum_congr rfl fun x hx => (h A x hx).symm
  have h2 : ∑ x ∈ A, m (cell A x) = m (uniqueMax A) := by
    rw [uniqueMax_eq]
    exact (hm.sum_biUnion hal A _ (fun x _ => cell_mem A x)
      fun x hx y hy hne => cells_disjoint hx hy hne).symm
  have h3 : ∀ x ∈ A, m (cell A x) + m (optSet A x \ uniqueMax A) = m (optSet A x) := by
    intro x hx
    rw [← optSet_inter_uniqueMax hx]
    exact hm.inter_add_diff hal (optSet_mem hx) hU
  have h4 : ∑ x ∈ A, m (optSet A x \ uniqueMax A) = 1 - m (uniqueMax A) := by
    rw [← h2, ← h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x hx => by linarith [h3 x hx]
  -- each element can be left out
  have h5 : ∀ x ∈ A, m (optSet A x \ uniqueMax A) = 0 := by
    intro x hx
    have hcov : ⋃ y ∈ A.erase x, (optSet A y \ uniqueMax A) = (uniqueMax A)ᶜ := by
      ext u
      simp only [Set.mem_iUnion, Set.mem_sdiff, exists_prop, Finset.mem_erase, Set.mem_compl_iff]
      constructor
      · rintro ⟨y, -, -, hu⟩
        exact hu
      · intro hu
        obtain ⟨y, hy, hy'⟩ : ∃ y ∈ A, u ∈ optSet A y := by
          have := iUnion_optSet hA ▸ Set.mem_univ u
          simpa using this
        by_cases hyx : y = x
        · subst hyx
          have hn : ¬ u ∈ cell A y := fun hc => hu (by
            rw [uniqueMax_eq]
            simp only [Set.mem_iUnion]
            exact ⟨y, hy, hc⟩)
          simp only [cell, Set.mem_ofPred_eq, not_forall, not_lt] at hn
          obtain ⟨z, hz, hzy, hle⟩ := hn
          exact ⟨z, ⟨hzy, hz⟩, fun w hw => (hy' w hw).trans hle, hu⟩
        · exact ⟨y, ⟨hyx, hy⟩, hy', hu⟩
    have h6 := hge (A.erase x) (Finset.erase_subset x A)
    rw [hcov, hm.compl hal hU] at h6
    have h7 := Finset.add_sum_erase A (fun y => m (optSet A y \ uniqueMax A)) hx
    linarith [hm.nonneg _ (hal.sdiff_mem (optSet_mem hx) hU)]
  rw [Finset.sum_eq_zero h5] at h4
  linarith

end CE.StochasticChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Theorem 7.9: random expected utility (Gul and Pesendorfer)

Chambers and Echenique, *Revealed Preference Theory*, Section 7.3 (pp. 109-112). A system of choice
probabilities on the lotteries over a finite set of prizes is monotone, linear, extreme and mixture
continuous if and only if it is rationalized by a regular finitely additive probability on the
algebra generated by the sets `N(A, x)`. The book sketches sufficiency; the proof here is complete.

1. `prob_le_of_optSet_subset`: if `N(A, x) ⊆ N(B, y)` then `P_A(x) ≤ P_B(y)`. By Farkas' lemma a
   small copy of `B - y` is in the convex hull of a copy of `A - x`; linearity moves both copies to
   the barycentre of the simplex, extremeness shows that adding points of the convex hull changes
   no probability, and monotonicity finishes. So `P_A(x)` depends only on the cone `N(A, x)`.
2. `sum_mix_half`: `P_A(x) = ∑ b ∈ B, P_{A/2 + B/2}(x/2 + b/2)`. This is where mixture continuity at
   the end of the interval is used. The cone of the term `b` is `N(A, x) ∩ N(B, b)`, so this is
   finite additivity over the subdivision of `N(A, x)` given by `B`.
3. Every set of the algebra is a union of cells of some finite set `A`, up to the vectors with ties
   (`exists_decides`). Its probability is the sum of the probabilities of these cells (`mass`), and
   by step 2 this does not depend on `A`.
-/

namespace CE.StochasticChoice

variable {Y : Type*} [Fintype Y]

/-- Adding points of the convex hull does not change the choice probabilities. -/
theorem prob_le_of_subset_hull {C : ChoiceProbabilities (Lottery Y)} (hm : C.Regular)
    (he : ExtremeRule C) {A B : Finset (Lottery Y)} {z : Lottery Y} (hA : z ∈ A) (hB : z ∈ B)
    (h : ∀ b ∈ B, b.1 ∈ hull A) : C.P A z ≤ C.P B z := by
  classical
  have hU : hull (A ∪ B) = hull A := by
    refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _)) (convexHull_mono ?_)
    · rintro _ ⟨y, hy, rfl⟩
      rcases Finset.mem_union.1 hy with hy | hy
      · exact mem_hull hy
      · exact h y hy
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, Finset.mem_union_left _ hy, rfl⟩
  have h0 : ∀ x ∈ A ∪ B, x ∉ A → C.P (A ∪ B) x = 0 := by
    intro x hx hxA
    refine he.eq_zero hx fun hex => hxA ?_
    rw [hU] at hex
    obtain ⟨y, hy, e⟩ := extremePoints_convexHull_subset hex
    rwa [← Subtype.ext e]
  have h1 : ∑ x ∈ A, C.P (A ∪ B) x = 1 := by
    rw [Finset.sum_subset Finset.subset_union_left h0]
    exact C.sum_eq_one _ ⟨z, Finset.mem_union_left _ hA⟩
  have h2 := (Finset.sum_eq_sum_iff_of_le (hm A (A ∪ B) Finset.subset_union_left)).1
    (h1.trans (C.sum_eq_one A ⟨z, hA⟩).symm) z hA
  rw [← h2]
  exact hm B (A ∪ B) Finset.subset_union_right z hB

/-- Farkas' lemma for the cones `N(A, x)`. -/
theorem exists_coeff_of_optSet_subset {A : Finset (Lottery Y)} {x b y : Lottery Y}
    (h : ∀ u ∈ optSet A x, u ⬝ᵥ b.1 ≤ u ⬝ᵥ y.1) :
    ∃ c : Lottery Y → ℝ, (∀ a, 0 ≤ c a) ∧
      ∀ i, b.1 i - y.1 i = ∑ a ∈ A, c a * (a.1 i - x.1 i) := by
  classical
  obtain ⟨η, hη, he⟩ := (CE.Foundations.farkas_rows (fun a : A => x.1 - a.1.1) (y.1 - b.1)).1
    fun θ hθ => by
      have := h θ fun a ha => by
        have := hθ ⟨a, ha⟩
        rw [sub_dotProduct, dotProduct_comm, dotProduct_comm a.1] at this
        linarith
      rw [sub_dotProduct, dotProduct_comm, dotProduct_comm b.1]
      linarith
  refine ⟨fun a => if ha : a ∈ A then η ⟨a, ha⟩ else 0, fun a => ?_, fun i => ?_⟩
  · dsimp only
    split_ifs
    · exact hη _
    · exact le_rfl
  · have h1 := he i
    simp only [Pi.sub_apply] at h1
    rw [← Finset.sum_coe_sort A]
    have h2 : b.1 i - y.1 i = -∑ a : A, η a * (x.1 i - a.1.1 i) := by linarith
    rw [h2, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [a.2, ↓reduceDIte]
    ring

/-- A small copy of the simplex around any lottery `x` can be moved to the barycentre. -/
theorem exists_mix_eq_bary [Nonempty Y] : ∃ z : Lottery Y, ∃ t0 : ℝ, 0 < t0 ∧ t0 < 1 ∧
    ∀ t : unitInterval, (t : ℝ) ≤ t0 → ∀ x : Lottery Y, ∃ w, mix t x w = z := by
  have hN : (1 : ℝ) ≤ Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hN0 : (0 : ℝ) < Fintype.card Y := by linarith
  refine ⟨⟨fun _ => 1 / Fintype.card Y, fun _ => by positivity, by simp⟩,
    1 / (2 * Fintype.card Y), by positivity, ?_, fun t ht x => ?_⟩
  · rw [div_lt_one (by positivity)]
    linarith
  have h2 : 1 / (2 * (Fintype.card Y : ℝ)) = 1 / Fintype.card Y / 2 := by field_simp
  have h3 : 1 / (Fintype.card Y : ℝ) ≤ 1 := by rw [div_le_one hN0]; exact hN
  have ht1 : 0 < 1 - (t : ℝ) := by linarith
  have hx1 : ∀ i, x.1 i ≤ 1 := fun i => by
    have := Finset.single_le_sum (fun j _ => x.2.1 j) (Finset.mem_univ i)
    rwa [x.2.2] at this
  refine ⟨⟨fun i => (1 / Fintype.card Y - t * x.1 i) / (1 - t), fun i => ?_, ?_⟩, ?_⟩
  · refine div_nonneg ?_ ht1.le
    have : (t : ℝ) * x.1 i ≤ t * 1 := mul_le_mul_of_nonneg_left (hx1 i) t.2.1
    have : (0 : ℝ) < 1 / Fintype.card Y := by positivity
    linarith
  · rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, x.2.2]
    rw [div_eq_one_iff_eq ht1.ne']
    simp
  · apply Subtype.ext
    funext i
    rw [mix_apply]
    field_simp
    ring

/-- **The probability of `x` in `A` is monotone in the cone `N(A, x)`** (pp. 110-111). -/
theorem prob_le_of_optSet_subset {C : ChoiceProbabilities (Lottery Y)} (hm : C.Regular)
    (hl : LinearRule C) (he : ExtremeRule C) {A B : Finset (Lottery Y)} {x y : Lottery Y}
    (hx : x ∈ A) (hy : y ∈ B) (h : optSet A x ⊆ optSet B y) : C.P A x ≤ C.P B y := by
  classical
  have : Nonempty Y := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := x.2.2
    simp at this
  obtain ⟨z, t0, ht0, ht01, hz⟩ := exists_mix_eq_bary (Y := Y)
  choose! c hc0 hc using fun (b : Lottery Y) (hb : b ∈ B) =>
    exists_coeff_of_optSet_subset (x := x) (b := b) (y := y) fun u hu => h hu b hb
  set K : ℝ := ∑ b ∈ B, ∑ a ∈ A, c b a with hK
  have hK1 : ∀ b ∈ B, ∑ a ∈ A, c b a ≤ K := fun b hb =>
    Finset.single_le_sum (f := fun b => ∑ a ∈ A, c b a)
      (fun b hb => Finset.sum_nonneg fun a _ => hc0 b hb a) hb
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun b hb => Finset.sum_nonneg fun a _ => hc0 b hb a
  have hs0 : 0 < t0 / (1 + K) := by positivity
  have hst : t0 / (1 + K) ≤ t0 := div_le_self ht0.le (by linarith)
  let t : unitInterval := ⟨t0, ht0.le, ht01.le⟩
  let s : unitInterval := ⟨t0 / (1 + K), hs0.le, hst.trans ht01.le⟩
  obtain ⟨w, hw⟩ := hz t le_rfl x
  obtain ⟨w', hw'⟩ := hz s hst y
  have e1 := hl t ht0 ht01 A x hx w
  have e2 := hl s hs0 (hst.trans_lt ht01) B y hy w'
  rw [hw] at e1
  rw [hw'] at e2
  rw [← e1, ← e2]
  have hzA : z ∈ mixSet t A {w} := hw ▸ mix_mem_mixSet t hx (Finset.mem_singleton_self w)
  have hzB : z ∈ mixSet s B {w'} := hw' ▸ mix_mem_mixSet s hy (Finset.mem_singleton_self w')
  refine prob_le_of_subset_hull hm he hzA hzB fun b' hb' => ?_
  obtain ⟨b, hb, _, hww, rfl⟩ := mem_mixSet.1 hb'
  rw [Finset.mem_singleton.1 hww]
  have hsK : (s : ℝ) * ∑ a ∈ A, c b a ≤ t := by
    have h1 : (s : ℝ) * ∑ a ∈ A, c b a ≤ s * (1 + K) :=
      mul_le_mul_of_nonneg_left (by linarith [hK1 b hb]) hs0.le
    have h2 : (s : ℝ) * (1 + K) = t := div_mul_cancel₀ _ (by linarith)
    linarith
  set κ : ℝ := ∑ a ∈ A, s * c b a / t with hκ
  have hκ1 : κ ≤ 1 := by
    rw [hκ, ← Finset.sum_div, ← Finset.mul_sum]
    exact (div_le_one ht0).2 hsK
  have key : (mix s b w').1 =
      ∑ a ∈ A, (s * c b a / t + if a = x then 1 - κ else 0) • (mix t a w).1 := by
    funext i
    have h1 : (mix s y w').1 i = (mix t x w).1 i := by rw [hw, hw']
    have h2 : (mix s b w').1 i = (mix t x w).1 i + s * (b.1 i - y.1 i) := by
      rw [← h1, mix_apply, mix_apply]
      ring
    have h3 : ∀ a, (mix t a w).1 i = (mix t x w).1 i + t * (a.1 i - x.1 i) := by
      intro a
      rw [mix_apply, mix_apply]
      ring
    have h4 : ∑ a ∈ A, (if a = x then 1 - κ else 0) * (mix t a w).1 i =
        (1 - κ) * (mix t x w).1 i := by
      simp [ite_mul, hx]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    rw [h4, h2, hc b hb i, Finset.mul_sum]
    have h5 : ∑ a ∈ A, s * c b a / t * (mix t a w).1 i =
        κ * (mix t x w).1 i + ∑ a ∈ A, s * (c b a * (a.1 i - x.1 i)) := by
      rw [hκ, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have ht' : (t : ℝ) ≠ 0 := ht0.ne'
      rw [h3 a]
      field_simp
    rw [h5]
    ring
  rw [key]
  refine (convex_convexHull ℝ _).sum_mem (fun a _ => ?_) ?_ fun a ha =>
    mem_hull (mix_mem_mixSet t ha (Finset.mem_singleton_self w))
  · refine add_nonneg (div_nonneg (mul_nonneg hs0.le (hc0 b hb a)) ht0.le) ?_
    split_ifs
    · linarith
    · exact le_rfl
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' A x, ← hκ]
    simp [hx]

/-- **`μ` is well defined on the cones** (p. 110): if `N(A, x) = N(B, y)` then
`P_A(x) = P_B(y)`. -/
theorem claim_7_3_wellDefined {C : ChoiceProbabilities (Lottery Y)} (hm : C.Regular)
    (hl : LinearRule C) (he : ExtremeRule C) {A B : Finset (Lottery Y)} {x y : Lottery Y}
    (hx : x ∈ A) (hy : y ∈ B) (h : optSet A x = optSet B y) : C.P A x = C.P B y :=
  le_antisymm (prob_le_of_optSet_subset hm hl he hx hy h.subset)
    (prob_le_of_optSet_subset hm hl he hy hx h.symm.subset)

/-- An element of `A` is an extreme point of the convex hull iff it is the unique optimum for some
utility vector. -/
theorem extreme_iff_cell_nonempty {A : Finset (Lottery Y)} {x : Lottery Y} (hx : x ∈ A) :
    x.1 ∈ (hull A).extremePoints ℝ ↔ (cell A x).Nonempty := by
  classical
  refine ⟨fun hex => ?_, fun ⟨u, hu⟩ => extreme_of_mem_cell hx hu⟩
  by_contra hne
  have h1 : ¬ ∃ θ : Y → ℝ, ∀ a : A.erase x, 0 < (x.1 - a.1.1) ⬝ᵥ θ := by
    rintro ⟨θ, hθ⟩
    refine hne ⟨θ, fun y hy hyx => ?_⟩
    have := hθ ⟨y, Finset.mem_erase.2 ⟨hyx, hy⟩⟩
    rw [sub_dotProduct, dotProduct_comm, dotProduct_comm y.1] at this
    linarith
  rw [CE.Foundations.gordan_alternative, not_not] at h1
  obtain ⟨η, hη, hη1, h0⟩ := h1
  have h2 : x.1 ∈ hull (A.erase x) := by
    have e : x.1 = ∑ a : A.erase x, η a • a.1.1 := by
      funext i
      have := h0 i
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hη1,
        one_mul] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    rw [e]
    exact (convex_convexHull ℝ _).sum_mem (fun a _ => hη a) hη1 fun a _ => mem_hull a.2
  have h3 : hull A = hull (A.erase x) := by
    refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _)) (convexHull_mono ?_)
    · rintro _ ⟨y, hy, rfl⟩
      by_cases hyx : y = x
      · rwa [hyx]
      · exact mem_hull (Finset.mem_erase.2 ⟨hyx, hy⟩)
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, Finset.mem_of_mem_erase hy, rfl⟩
  rw [h3] at hex
  obtain ⟨y, hy, e⟩ := extremePoints_convexHull_subset hex
  exact Finset.ne_of_mem_erase hy (Subtype.ext e)

theorem ExtremeRule.eq_zero_of_cell {C : ChoiceProbabilities (Lottery Y)} (he : ExtremeRule C)
    {A : Finset (Lottery Y)} {x : Lottery Y} (hx : x ∈ A) (h : ¬ (cell A x).Nonempty) :
    C.P A x = 0 :=
  he.eq_zero hx fun hex => h ((extreme_iff_cell_nonempty hx).1 hex)

/-- The weight one half. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

theorem half_pos' : 0 < (half : ℝ) := by norm_num [half]

theorem half_lt_one' : (half : ℝ) < 1 := by norm_num [half]

theorem mixSet_half_comm (A B : Finset (Lottery Y)) : mixSet half A B = mixSet half B A := by
  have e : ∀ a b : Lottery Y, mix half a b = mix half b a := by
    intro a b
    apply Subtype.ext
    funext i
    simp only [mix_apply, half]
    ring
  ext z
  rw [mem_mixSet, mem_mixSet]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨b, hb, a, ha, by rw [← h, e]⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨b, hb, a, ha, by rw [← h, e]⟩

/-- On the open interval `(0, 1)` the choice probabilities from `t A + (1 - t) B` do not depend on
the weight `t`. -/
theorem prob_mix_eq {C : ChoiceProbabilities (Lottery Y)} (hm : C.Regular) (hl : LinearRule C)
    (he : ExtremeRule C) {t s : unitInterval} (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1) {A B : Finset (Lottery Y)} {a b : Lottery Y}
    (ha : a ∈ A) (hb : b ∈ B) :
    C.P (mixSet t A B) (mix t a b) = C.P (mixSet s A B) (mix s a b) :=
  claim_7_3_wellDefined hm hl he (mix_mem_mixSet t ha hb) (mix_mem_mixSet s ha hb)
    (by rw [optSet_mixSet ht0 ht1 ha hb, optSet_mixSet hs0 hs1 ha hb])

/-- Expected values from a mixture on the open interval. -/
theorem expect_mix_eq {C : ChoiceProbabilities (Lottery Y)} (hm : C.Regular) (hl : LinearRule C)
    (he : ExtremeRule C) {t : unitInterval} (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (A B : Finset (Lottery Y)) (f : Lottery Y → ℝ) :
    expect C (mixSet t A B) f =
      ∑ a ∈ A, ∑ b ∈ B, C.P (mixSet half A B) (mix half a b) * f (mix t a b) := by
  rw [expect, he.sum_mixSet ht0 ht1]
  exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by
    rw [prob_mix_eq hm hl he ht0 ht1 half_pos' half_lt_one' ha hb]

/-- A continuous function that is `1` at `x` and `0` at the other points of a finite set. -/
theorem exists_separating (A : Finset (Lottery Y)) (x : Lottery Y) :
    ∃ f : Lottery Y → ℝ, Continuous f ∧ f x = 1 ∧ ∀ a ∈ A, a ≠ x → f a = 0 := by
  classical
  refine ⟨fun z => ∏ a ∈ A.erase x, dist z a / dist x a, ?_, ?_, ?_⟩
  · exact continuous_finsetProd _ fun a _ => (continuous_id.dist continuous_const).div_const _
  · exact Finset.prod_eq_one fun a ha =>
      div_self (dist_ne_zero.2 (Finset.ne_of_mem_erase ha).symm)
  · intro a ha hne
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, ha⟩) (by simp)

/-- **Finite additivity over a subdivision** (pp. 111-112): the cone `N(A, x)` is subdivided by the
cones `N(B, b)`, and the probabilities add up. This is the only use of mixture continuity. -/
theorem sum_mix_half {C : ChoiceProbabilities (Lottery Y)} (hm : C.Regular) (hl : LinearRule C)
    (he : ExtremeRule C) (hc : MixtureContinuous C) {A B : Finset (Lottery Y)} {x : Lottery Y}
    (hx : x ∈ A) (hB : B.Nonempty) :
    ∑ b ∈ B, C.P (mixSet half A B) (mix half x b) = C.P A x := by
  classical
  obtain ⟨f, hf, hfx, hfa⟩ := exists_separating A x
  have h1 := hc A B ⟨x, hx⟩ hB f hf
  have h2 : Continuous fun t : unitInterval =>
      ∑ a ∈ A, ∑ b ∈ B, C.P (mixSet half A B) (mix half a b) * f (mix t a b) :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_const.mul (hf.comp (continuous_mix a b))
  have h3 : Set.EqOn (fun t : unitInterval => expect C (mixSet t A B) f)
      (fun t : unitInterval =>
        ∑ a ∈ A, ∑ b ∈ B, C.P (mixSet half A B) (mix half a b) * f (mix t a b))
      (Set.Ioo 0 1) := fun t ht => expect_mix_eq hm hl he ht.1 ht.2 A B f
  have h4 : (1 : unitInterval) ∈ closure (Set.Ioo (0 : unitInterval) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  have h5 := h3.closure h1 h2 h4
  simp only [mixSet_one A hB, mix_one] at h5
  have h6 : ∀ g : Lottery Y → ℝ, ∑ a ∈ A, g a * f a = g x := by
    intro g
    rw [Finset.sum_eq_single_of_mem x hx fun a ha hne => by rw [hfa a ha hne, mul_zero], hfx,
      mul_one]
  rw [expect, h6] at h5
  simp only [← Finset.sum_mul] at h5
  rw [h6 fun a => ∑ b ∈ B, C.P (mixSet half A B) (mix half a b)] at h5
  exact h5.symm

/-- The finite set `B` of lotteries **decides** the set `S` of utility vectors: `S` contains or
misses each cell of `B`. -/
def Decides (B : Finset (Lottery Y)) (S : Set (Y → ℝ)) : Prop :=
  ∀ b ∈ B, cell B b ⊆ S ∨ Disjoint (cell B b) S

open Classical in
/-- The total probability of the cells of `B` that meet `S`. -/
noncomputable def mass (C : ChoiceProbabilities (Lottery Y)) (B : Finset (Lottery Y))
    (S : Set (Y → ℝ)) : ℝ :=
  ∑ b ∈ B, C.P B b * if (cell B b ∩ S).Nonempty then 1 else 0

theorem Decides.mixSet_left {A : Finset (Lottery Y)} {S : Set (Y → ℝ)} (h : Decides A S)
    (B : Finset (Lottery Y)) : Decides (mixSet half A B) S := by
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mixSet.1 hz
  rw [cell_mixSet half_pos' half_lt_one' ha hb]
  exact (h a ha).imp (fun h => Set.inter_subset_left.trans h) fun h =>
    h.mono_left Set.inter_subset_left

theorem Decides.mixSet_right {B : Finset (Lottery Y)} {S : Set (Y → ℝ)} (h : Decides B S)
    (A : Finset (Lottery Y)) : Decides (mixSet half A B) S := by
  rw [mixSet_half_comm]
  exact h.mixSet_left A

theorem Decides.compl {B : Finset (Lottery Y)} {S : Set (Y → ℝ)} (h : Decides B S) :
    Decides B Sᶜ := fun b hb => (h b hb).symm.imp (fun h => h.subset_compl_right) fun h =>
  Set.disjoint_compl_right_iff_subset.2 h

theorem Decides.union {B : Finset (Lottery Y)} {S T : Set (Y → ℝ)} (hS : Decides B S)
    (hT : Decides B T) : Decides B (S ∪ T) := by
  intro b hb
  rcases hS b hb with h1 | h1
  · exact Or.inl (h1.trans Set.subset_union_left)
  rcases hT b hb with h2 | h2
  · exact Or.inl (h2.trans Set.subset_union_right)
  · exact Or.inr (Set.disjoint_union_right.2 ⟨h1, h2⟩)

theorem decides_optSet {A : Finset (Lottery Y)} {x : Lottery Y} (hx : x ∈ A) :
    Decides A (optSet A x) := by
  intro b hb
  by_cases h : b = x
  · subst h
    exact Or.inl (cell_subset_optSet A b)
  · exact Or.inr (cell_disjoint hb hx h)

/-- Every set of the algebra is decided by some finite set of lotteries. -/
theorem exists_decides [Nonempty Y] {S : Set (Y → ℝ)} (hS : S ∈ optAlgebra Y) :
    ∃ B : Finset (Lottery Y), B.Nonempty ∧ Decides B S := by
  induction hS using MeasureTheory.generateSetAlgebra_induction with
  | base S hS =>
    obtain ⟨A, x, hx, rfl⟩ := hS
    exact ⟨A, ⟨x, hx⟩, decides_optSet hx⟩
  | empty =>
    obtain ⟨z, -⟩ := exists_mix_eq_bary (Y := Y)
    exact ⟨{z}, Finset.singleton_nonempty z, fun b _ => Or.inr (Set.disjoint_empty _)⟩
  | compl S _ ih =>
    obtain ⟨B, hB, h⟩ := ih
    exact ⟨B, hB, h.compl⟩
  | union S T _ _ ihS ihT =>
    obtain ⟨A, hA, h1⟩ := ihS
    obtain ⟨B, hB, h2⟩ := ihT
    exact ⟨mixSet half A B, mixSet_nonempty half hA hB,
      (h1.mixSet_left B).union (h2.mixSet_right A)⟩

theorem mass_optSet {C : ChoiceProbabilities (Lottery Y)} (he : ExtremeRule C)
    {A : Finset (Lottery Y)} {x : Lottery Y} (hx : x ∈ A) : mass C A (optSet A x) = C.P A x := by
  classical
  rw [mass, Finset.sum_eq_single_of_mem x hx]
  · rw [Set.inter_eq_self_of_subset_left (cell_subset_optSet A x)]
    split_ifs with h
    · rw [mul_one]
    · rw [he.eq_zero_of_cell hx h, mul_zero]
  · intro b hb hne
    rw [Set.disjoint_iff_inter_eq_empty.1 (cell_disjoint hb hx hne)]
    simp

/-- Refining the finite set does not change the mass. -/
theorem mass_mixSet {C : ChoiceProbabilities (Lottery Y)} (hm : C.Regular) (hl : LinearRule C)
    (he : ExtremeRule C) (hc : MixtureContinuous C) {A B : Finset (Lottery Y)}
    (hB : B.Nonempty) {S : Set (Y → ℝ)} (h : Decides A S) :
    mass C (mixSet half A B) S = mass C A S := by
  classical
  rw [mass, he.sum_mixSet half_pos' half_lt_one', mass]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← sum_mix_half hm hl he hc ha hB, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  have e := cell_mixSet half_pos' half_lt_one' ha hb
  by_cases hne : (cell A a ∩ cell B b).Nonempty
  · congr 1
    rw [e]
    rcases h a ha with h1 | h1
    · rw [Set.inter_eq_self_of_subset_left (Set.inter_subset_left.trans h1),
        Set.inter_eq_self_of_subset_left h1]
      simp only [hne, hne.mono Set.inter_subset_left, ↓reduceIte]
    · rw [Set.disjoint_iff_inter_eq_empty.1 h1,
        Set.disjoint_iff_inter_eq_empty.1 (h1.mono_left Set.inter_subset_left)]
  · rw [he.eq_zero_of_cell (mix_mem_mixSet half ha hb) (by rwa [e]), zero_mul, zero_mul]

theorem mass_eq_mass {C : ChoiceProbabilities (Lottery Y)} (hm : C.Regular) (hl : LinearRule C)
    (he : ExtremeRule C) (hc : MixtureContinuous C) {A B : Finset (Lottery Y)} (hA : A.Nonempty)
    (hB : B.Nonempty) {S : Set (Y → ℝ)} (h1 : Decides A S) (h2 : Decides B S) :
    mass C A S = mass C B S := by
  rw [← mass_mixSet hm hl he hc hB h1, mixSet_half_comm, mass_mixSet hm hl he hc hA h2]

theorem mass_nonneg (C : ChoiceProbabilities (Lottery Y)) (B : Finset (Lottery Y))
    (S : Set (Y → ℝ)) : 0 ≤ mass C B S := by
  classical
  refine Finset.sum_nonneg fun b _ => mul_nonneg (C.nonneg B b) ?_
  split_ifs <;> norm_num

theorem mass_union (C : ChoiceProbabilities (Lottery Y)) {B : Finset (Lottery Y)}
    {S T : Set (Y → ℝ)} (hS : Decides B S) (hd : Disjoint S T) :
    mass C B (S ∪ T) = mass C B S + mass C B T := by
  classical
  rw [mass, mass, mass, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [← mul_add]
  congr 1
  rw [Set.inter_union_distrib_left]
  rcases hS b hb with h1 | h1
  · rw [Set.disjoint_iff_inter_eq_empty.1 (hd.mono_left h1), Set.union_empty]
    simp
  · rw [Set.disjoint_iff_inter_eq_empty.1 h1, Set.empty_union]
    simp

open Classical in
/-- The finitely additive probability constructed from the choice probabilities. -/
noncomputable def rationalizingProb (C : ChoiceProbabilities (Lottery Y)) (S : Set (Y → ℝ)) : ℝ :=
  if h : ∃ B : Finset (Lottery Y), B.Nonempty ∧ Decides B S then mass C h.choose S else 0

theorem rationalizingProb_eq {C : ChoiceProbabilities (Lottery Y)} (hm : C.Regular)
    (hl : LinearRule C) (he : ExtremeRule C) (hc : MixtureContinuous C) {B : Finset (Lottery Y)}
    (hB : B.Nonempty) {S : Set (Y → ℝ)} (h : Decides B S) :
    rationalizingProb C S = mass C B S := by
  have hex : ∃ B : Finset (Lottery Y), B.Nonempty ∧ Decides B S := ⟨B, hB, h⟩
  unfold rationalizingProb
  split_ifs
  exact mass_eq_mass hm hl he hc hex.choose_spec.1 hB hex.choose_spec.2 h

/-- **Theorem 7.9, sufficiency** (Chambers-Echenique, p. 110; Gul and Pesendorfer), with at least
one prize: the constructed finitely additive probability rationalizes the system. -/
theorem theorem_7_9_sufficiency [Nonempty Y] {C : ChoiceProbabilities (Lottery Y)}
    (hm : C.Regular) (hl : LinearRule C) (he : ExtremeRule C) (hc : MixtureContinuous C) :
    FinAddRationalizes C (rationalizingProb C) := by
  refine claim_7_3_regular_automatic ⟨fun S hS => ?_, ?_, fun S hS T hT hd => ?_⟩
    fun A x hx => ?_
  · obtain ⟨B, hB, h⟩ := exists_decides hS
    rw [rationalizingProb_eq hm hl he hc hB h]
    exact mass_nonneg C B S
  · obtain ⟨z, -⟩ := exists_mix_eq_bary (Y := Y)
    have hz : z ∈ ({z} : Finset (Lottery Y)) := Finset.mem_singleton_self z
    rw [← optSet_singleton z, rationalizingProb_eq hm hl he hc ⟨z, hz⟩ (decides_optSet hz),
      mass_optSet he hz]
    simpa using C.sum_eq_one {z} ⟨z, hz⟩
  · obtain ⟨A, hA, h1⟩ := exists_decides hS
    obtain ⟨B, hB, h2⟩ := exists_decides hT
    have hAB := mixSet_nonempty half hA hB
    have h1' := h1.mixSet_left B
    have h2' := h2.mixSet_right A
    rw [rationalizingProb_eq hm hl he hc hAB h1', rationalizingProb_eq hm hl he hc hAB h2',
      rationalizingProb_eq hm hl he hc hAB (h1'.union h2'), mass_union C h1' hd]
  · rw [rationalizingProb_eq hm hl he hc ⟨x, hx⟩ (decides_optSet hx), mass_optSet he hx]

/-- **Theorem 7.9** (Chambers-Echenique, p. 110; Gul and Pesendorfer), corrected. A system of
choice probabilities on lotteries is expected-utility rationalizable, by a regular *finitely
additive* probability on the algebra generated by the sets `N(A, x)`, if and only if it is
monotone, linear, extreme, and mixture continuous on the closed interval `[0, 1]`. -/
theorem theorem_7_9 (C : ChoiceProbabilities (Lottery Y)) :
    FinAddRationalizable C ↔
      C.Regular ∧ LinearRule C ∧ ExtremeRule C ∧ MixtureContinuous C := by
  constructor
  · rintro ⟨m, h⟩
    exact ⟨h.monotone, h.linear, h.extreme, h.mixtureContinuous⟩
  · rintro ⟨hm, hl, he, hc⟩
    rcases isEmpty_or_nonempty Y with hY | hY
    · classical
      have hno : ∀ x : Lottery Y, False := fun x => by
        have := x.2.2
        simp at this
      refine ⟨fun S => if (0 : Y → ℝ) ∈ S then 1 else 0, ⟨fun S _ => ?_, by simp,
        fun S _ T _ hd => ?_⟩, fun A x _ => (hno x).elim, fun A ⟨x, _⟩ => (hno x).elim⟩
      · split_ifs <;> norm_num
      · by_cases h1 : (0 : Y → ℝ) ∈ S
        · have h2 : (0 : Y → ℝ) ∉ T := Set.disjoint_left.1 hd h1
          simp [h1, h2]
        · simp [h1]
    · exact ⟨_, theorem_7_9_sufficiency hm hl he hc⟩

/-- The probability in Theorem 7.9 is **unique** on the algebra generated by the sets `N(A, x)`. -/
theorem theorem_7_9_unique [Nonempty Y] {C : ChoiceProbabilities (Lottery Y)}
    {m m' : Set (Y → ℝ) → ℝ} (h : FinAddRationalizes C m) (h' : FinAddRationalizes C m') :
    ∀ S ∈ optAlgebra Y, m S = m' S := by
  classical
  have key : ∀ m : Set (Y → ℝ) → ℝ, FinAddRationalizes C m → ∀ S ∈ optAlgebra Y,
      ∀ B : Finset (Lottery Y), B.Nonempty → Decides B S → m S = mass C B S := by
    intro m h S hS B hB hd
    have hal := isSetAlgebra_optAlgebra Y
    rw [← h.sum_inter hS hB, mass]
    refine Finset.sum_congr rfl fun b hb => ?_
    have h1 : m (S ∩ optSet B b) = m (S ∩ cell B b) := by
      rw [← optSet_inter_uniqueMax hb, ← Set.inter_assoc]
      exact (h.prob.inter_of_one hal (hal.inter_mem hS (optSet_mem hb)) (uniqueMax_mem B)
        (h.regular B hB)).symm
    rw [h1, Set.inter_comm]
    rcases hd b hb with h2 | h2
    · rw [Set.inter_eq_self_of_subset_left h2, h.cell_eq hb]
      split_ifs with h3
      · rw [mul_one]
      · rw [h.extreme.eq_zero_of_cell hb h3, mul_zero]
    · rw [Set.disjoint_iff_inter_eq_empty.1 h2, h.prob.empty hal]
      simp
  intro S hS
  obtain ⟨B, hB, hd⟩ := exists_decides hS
  rw [key m h S hS B hB hd, key m' h' S hS B hB hd]

/-- On the open interval `(0, 1)` mixture continuity follows from the other axioms, so the axiom
has content only at the end points (p. 110). -/
theorem claim_7_3_open_interval_automatic {C : ChoiceProbabilities (Lottery Y)} (hm : C.Regular)
    (hl : LinearRule C) (he : ExtremeRule C) (A B : Finset (Lottery Y)) {f : Lottery Y → ℝ}
    (hf : Continuous f) :
    ContinuousOn (fun t : unitInterval => expect C (mixSet t A B) f) (Set.Ioo 0 1) := by
  have h2 : Continuous fun t : unitInterval =>
      ∑ a ∈ A, ∑ b ∈ B, C.P (mixSet half A B) (mix half a b) * f (mix t a b) :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_const.mul (hf.comp (continuous_mix a b))
  exact h2.continuousOn.congr fun t ht => expect_mix_eq hm hl he ht.1 ht.2 A B f

theorem isOpen_cell (A : Finset (Lottery Y)) (x : Lottery Y) : IsOpen (cell A x) := by
  classical
  have e : cell A x = ⋂ y ∈ A.filter (· ≠ x), {u | u ⬝ᵥ y.1 < u ⬝ᵥ x.1} := by
    ext u
    simp [cell]
  rw [e]
  refine isOpen_biInter_finset fun y _ => isOpen_lt ?_ ?_ <;>
  · unfold dotProduct
    fun_prop

/-- **Footnote 7** (p. 111): two cones with disjoint interiors have an intersection of probability
zero. -/
theorem claim_7_3_intersection_null {C : ChoiceProbabilities (Lottery Y)}
    {m : Set (Y → ℝ) → ℝ} (h : FinAddRationalizes C m) {A B : Finset (Lottery Y)}
    {x y : Lottery Y} (hx : x ∈ A) (hy : y ∈ B)
    (hd : Disjoint (interior (optSet A x)) (interior (optSet B y))) :
    m (optSet A x ∩ optSet B y) = 0 := by
  have hxy := mix_mem_mixSet half hx hy
  rw [← optSet_mixSet half_pos' half_lt_one' hx hy, ← h.eq _ _ hxy]
  refine h.extreme.eq_zero_of_cell hxy ?_
  rintro ⟨u, hu⟩
  rw [cell_mixSet half_pos' half_lt_one' hx hy] at hu
  exact Set.disjoint_left.1 hd
    (interior_maximal (cell_subset_optSet A x) (isOpen_cell A x) hu.1)
    (interior_maximal (cell_subset_optSet B y) (isOpen_cell B y) hu.2)

/-- **`μ` is additive on the cones** (pp. 111-112): if `K = K' ∪ K''` are cones of the form
`N(A, x)` and `K'`, `K''` have disjoint interiors, then `μ(K) = μ(K') + μ(K'')`. -/
theorem claim_7_3_additive {C : ChoiceProbabilities (Lottery Y)} (hm : C.Regular)
    (hl : LinearRule C) (he : ExtremeRule C) (hc : MixtureContinuous C)
    {A A' A'' : Finset (Lottery Y)} {x y z : Lottery Y} (hx : x ∈ A) (hy : y ∈ A') (hz : z ∈ A'')
    (hK : optSet A x = optSet A' y ∪ optSet A'' z)
    (hd : Disjoint (interior (optSet A' y)) (interior (optSet A'' z))) :
    C.P A x = C.P A' y + C.P A'' z := by
  obtain ⟨m, h⟩ := (theorem_7_9 C).2 ⟨hm, hl, he, hc⟩
  have hal := isSetAlgebra_optAlgebra Y
  have h1 := h.prob.inter_add_diff hal (optSet_mem hy) (optSet_mem hz)
  rw [claim_7_3_intersection_null h hy hz hd, zero_add] at h1
  rw [h.eq A x hx, h.eq A' y hy, h.eq A'' z hz, hK, ← h1,
    ← h.prob.add _ (hal.sdiff_mem (optSet_mem hy) (optSet_mem hz)) _ (optSet_mem hz)
      Set.disjoint_sdiff_left, Set.sdiff_union_self]

/-- **The point `y_λ` of the sketch** (p. 112). Let `A_λ = (1 - 2λ) A + λ A' + λ A''`, here with
`s = 1 - 2λ` in `(0, 1)`. If the cone `N(A', y)` is contained in `N(A, x)` and in `N(A'', w)`, then
the point `(1 - 2λ) x + λ y + λ w` of `A_λ` has probability `P_{A'}(y)`. -/
theorem claim_7_3_sketch_vertex {C : ChoiceProbabilities (Lottery Y)} (hm : C.Regular)
    (hl : LinearRule C) (he : ExtremeRule C) {A A' A'' : Finset (Lottery Y)} {x y w : Lottery Y}
    (hx : x ∈ A) (hy : y ∈ A') (hw : w ∈ A'') (h1 : optSet A' y ⊆ optSet A x)
    (h2 : optSet A' y ⊆ optSet A'' w) {s : unitInterval} (hs0 : 0 < (s : ℝ))
    (hs1 : (s : ℝ) < 1) :
    C.P (mixSet s A (mixSet half A' A'')) (mix s x (mix half y w)) = C.P A' y := by
  have hyw := mix_mem_mixSet half hy hw
  refine claim_7_3_wellDefined hm hl he (mix_mem_mixSet s hx hyw) hy ?_
  rw [optSet_mixSet hs0 hs1 hx hyw, optSet_mixSet half_pos' half_lt_one' hy hw,
    Set.inter_eq_self_of_subset_left h2, Set.inter_eq_self_of_subset_right h1]

/-- With a **single prize** there is one lottery, every utility vector is indifferent, and every
system of choice probabilities is rationalizable; regularity of the probability is no restriction
because a choice set has one element. -/
theorem claim_7_3_one_prize [Unique Y] (C : ChoiceProbabilities (Lottery Y)) :
    FinAddRationalizable C ∧ ∀ A : Finset (Lottery Y), A.Nonempty → uniqueMax A = Set.univ := by
  classical
  have hs : ∀ x y : Lottery Y, x = y := by
    intro x y
    apply Subtype.ext
    funext i
    have h1 := x.2.2
    have h2 := y.2.2
    rw [Fintype.sum_unique] at h1 h2
    rw [Subsingleton.elim i default, h1, h2]
  have hP : ∀ A : Finset (Lottery Y), ∀ x ∈ A, C.P A x = 1 := by
    intro A x hx
    have e : A = {x} := Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y _ => hs y x⟩
    have := C.sum_eq_one A ⟨x, hx⟩
    rw [e, Finset.sum_singleton] at this
    rw [e, this]
  constructor
  · refine (theorem_7_9 C).2 ⟨fun A B hAB x hx => ?_, fun t _ _ A x hx y => ?_, ?_, ?_⟩
    · rw [hP A x hx, hP B x (hAB hx)]
    · rw [hP A x hx, hP _ _ (mix_mem_mixSet t hx (Finset.mem_singleton_self y))]
    · refine extremeRule_of_eq_zero fun A x hx h => (h ?_).elim
      exact extreme_of_mem_cell hx (u := 0) fun y _ hne => (hne (hs y x)).elim
    · intro A B hA hB f _
      obtain ⟨x, hx⟩ := hA
      have : ∀ t : unitInterval, expect C (mixSet t A B) f = f x := by
        intro t
        obtain ⟨z, hz⟩ := mixSet_nonempty t ⟨x, hx⟩ hB
        have e : mixSet t A B = {z} := Finset.eq_singleton_iff_unique_mem.2 ⟨hz, fun y _ => hs y z⟩
        rw [expect, e, Finset.sum_singleton, hP _ _ (Finset.mem_singleton_self z), one_mul, hs z x]
      simp only [this]
      exact continuous_const
  · rintro A ⟨x, hx⟩
    refine Set.eq_univ_iff_forall.2 fun u => ⟨x, ⟨hx, fun y _ => by rw [hs y x]⟩, ?_⟩
    exact fun y _ => hs y x

end CE.StochasticChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Random expected utility with countably additive probabilities

Chambers and Echenique, *Revealed Preference Theory*, Section 7.3 (p. 109). This module states
expected-utility rationalizability as printed, with a countably additive probability measure on the
σ-algebra generated by the sets `N(A, x)`, and proves the half of Theorem 7.9 that is true for it:
a rationalizable system is monotone, linear, extreme and mixture continuous. The other half is
false, see `ExpectedCounterexamples`; `RandomContinuous` has the characterization.

It also builds a system of choice probabilities from any probability for which ties have probability
zero, and gives an example: utility vectors drawn uniformly from the unit cube.
-/

namespace CE.StochasticChoice

variable {Y : Type*} [Fintype Y]

/-- The σ-algebra generated by the sets `N(A, x)` (Chambers-Echenique, p. 109). -/
abbrev optSigma (Y : Type*) [Fintype Y] : MeasurableSpace (Y → ℝ) :=
  MeasurableSpace.generateFrom (optSets Y)

/-- Probability measures on the σ-algebra generated by the sets `N(A, x)`. -/
abbrev OptMeasure (Y : Type*) [Fintype Y] : Type _ := @MeasureTheory.Measure (Y → ℝ) (optSigma Y)

/-- The countably additive probability measure `μ` **rationalizes** the system `C`, as printed on
p. 109: `P_A(x) = μ(N(A, x))`, and with probability one there is a unique maximizer. -/
structure CountablyRationalizes (C : LotteryRule Y) (μ : OptMeasure Y) : Prop where
  prob : μ Set.univ = 1
  eq : ∀ A : Finset (Lottery Y), ∀ x ∈ A, C.P A x = (μ (optSet A x)).toReal
  regular : ∀ A : Finset (Lottery Y), A.Nonempty → μ (uniqueMax A) = 1

/-- **Expected-utility rationalizable** systems, as printed on p. 109. -/
def CountablyRationalizable (C : ChoiceProbabilities (Lottery Y)) : Prop :=
  ∃ μ : OptMeasure Y, CountablyRationalizes C μ

theorem measurable_of_optAlgebra {S : Set (Y → ℝ)} (hS : S ∈ optAlgebra Y) :
    @MeasurableSet _ (optSigma Y) S := by
  have : @MeasurableSet _ (MeasurableSpace.generateFrom (optAlgebra Y)) S :=
    MeasurableSpace.measurableSet_generateFrom hS
  rwa [optAlgebra, MeasureTheory.generateFrom_generateSetAlgebra_eq] at this

/-- A probability measure is a finitely additive probability on the algebra. -/
theorem isFinAddProb_of_measure {μ : OptMeasure Y} (h : μ Set.univ = 1) :
    IsFinAddProb (optAlgebra Y) fun S => (μ S).toReal := by
  have hfin : ∀ S, μ S ≠ ⊤ := fun S => by
    refine ((MeasureTheory.measure_mono (Set.subset_univ S)).trans_lt ?_).ne
    rw [h]
    exact ENNReal.one_lt_top
  refine ⟨fun S _ => ENNReal.toReal_nonneg, by simp [h], fun S _ T hT hd => ?_⟩
  rw [MeasureTheory.measure_union hd (measurable_of_optAlgebra hT),
    ENNReal.toReal_add (hfin S) (hfin T)]

theorem CountablyRationalizes.finAdd {C : ChoiceProbabilities (Lottery Y)} {μ : OptMeasure Y}
    (h : CountablyRationalizes C μ) : FinAddRationalizes C fun S => (μ S).toReal :=
  ⟨isFinAddProb_of_measure h.prob, h.eq, fun A hA => by simp [h.regular A hA]⟩

/-- **Theorem 7.9 as printed, the true half** (p. 110): a system rationalized by a countably
additive regular probability measure is monotone, linear, extreme and mixture continuous. -/
theorem theorem_7_9_countable_necessity {C : ChoiceProbabilities (Lottery Y)}
    (h : CountablyRationalizable C) :
    C.Regular ∧ LinearRule C ∧ ExtremeRule C ∧ MixtureContinuous C := by
  obtain ⟨μ, hμ⟩ := h
  exact (theorem_7_9 C).1 ⟨_, hμ.finAdd⟩

theorem measurableSet_borel_optSet (A : Finset (Lottery Y)) (x : Lottery Y) :
    MeasurableSet (optSet A x) := by
  have e : optSet A x = ⋂ y ∈ A, {u | u ⬝ᵥ y.1 ≤ u ⬝ᵥ x.1} := by
    ext u
    simp [optSet]
  rw [e]
  refine Finset.measurableSet_biInter _ fun y _ => (isClosed_le ?_ ?_).measurableSet <;>
  · unfold dotProduct
    fun_prop

theorem optSigma_le_borel : optSigma Y ≤ (inferInstance : MeasurableSpace (Y → ℝ)) :=
  MeasurableSpace.generateFrom_le fun _ ⟨A, x, _, e⟩ => e ▸ measurableSet_borel_optSet A x

/-- A Borel probability measure on the utility vectors that rationalizes `C` restricts to a measure
on the σ-algebra generated by the sets `N(A, x)`. -/
theorem countablyRationalizable_of_borel {C : ChoiceProbabilities (Lottery Y)}
    (μ : MeasureTheory.Measure (Y → ℝ)) (h1 : μ Set.univ = 1)
    (h2 : ∀ A : Finset (Lottery Y), ∀ x ∈ A, C.P A x = (μ (optSet A x)).toReal)
    (h3 : ∀ A : Finset (Lottery Y), A.Nonempty → μ (uniqueMax A) = 1) :
    CountablyRationalizable C := by
  refine ⟨μ.trim optSigma_le_borel, ?_, fun A x hx => ?_, fun A hA => ?_⟩
  · rw [MeasureTheory.trim_measurableSet_eq _ MeasurableSet.univ, h1]
  · rw [MeasureTheory.trim_measurableSet_eq _ (measurable_of_optAlgebra (optSet_mem hx)), h2 A x hx]
  · rw [MeasureTheory.trim_measurableSet_eq _ (measurable_of_optAlgebra (uniqueMax_mem A)), h3 A hA]

open Classical in
/-- The system of choice probabilities of a finitely additive probability for which ties have
probability zero. -/
noncomputable def ofProb (m : Set (Y → ℝ) → ℝ) (hm : IsFinAddProb (optAlgebra Y) m)
    (hr : ∀ A : Finset (Lottery Y), A.Nonempty → m (uniqueMax A) = 1) :
    ChoiceProbabilities (Lottery Y) where
  P A x := if x ∈ A then m (optSet A x) else 0
  nonneg A x := by
    split_ifs with h
    · exact hm.nonneg _ (optSet_mem h)
    · exact le_rfl
  eq_zero A x hx := by simp [hx]
  sum_eq_one A hA := by
    have hal := isSetAlgebra_optAlgebra Y
    refine Eq.trans ?_ (hr A hA)
    rw [uniqueMax_eq, hm.sum_biUnion hal A _ (fun x _ => cell_mem A x)
      fun x hx y hy hne => cells_disjoint hx hy hne]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [hx, ↓reduceIte]
    rw [← optSet_inter_uniqueMax hx]
    exact (hm.inter_of_one hal (optSet_mem hx) (uniqueMax_mem A) (hr A hA)).symm

theorem ofProb_apply {m : Set (Y → ℝ) → ℝ} (hm : IsFinAddProb (optAlgebra Y) m)
    (hr : ∀ A : Finset (Lottery Y), A.Nonempty → m (uniqueMax A) = 1) {A : Finset (Lottery Y)}
    {x : Lottery Y} (hx : x ∈ A) : (ofProb m hm hr).P A x = m (optSet A x) := by
  simp [ofProb, hx]

/-- The system built from a finitely additive probability is rationalized by it. -/
theorem ofProb_rationalizes {m : Set (Y → ℝ) → ℝ} (hm : IsFinAddProb (optAlgebra Y) m)
    (hr : ∀ A : Finset (Lottery Y), A.Nonempty → m (uniqueMax A) = 1) :
    FinAddRationalizes (ofProb m hm hr) m :=
  ⟨hm, fun _ _ hx => ofProb_apply hm hr hx, hr⟩

/-- A vector has a unique maximizer in `A` if it is indifferent between no two elements. -/
theorem mem_uniqueMax_of_ne {A : Finset (Lottery Y)} (hA : A.Nonempty) {u : Y → ℝ}
    (h : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → u ⬝ᵥ x.1 ≠ u ⬝ᵥ y.1) : u ∈ uniqueMax A := by
  obtain ⟨x, hx, hmax⟩ := A.exists_max_image (fun y => u ⬝ᵥ y.1) hA
  rw [uniqueMax_eq]
  simp only [Set.mem_iUnion]
  exact ⟨x, hx, fun y hy hne => lt_of_le_of_ne (hmax y hy) (h y hy x hx hne)⟩

/-- The hyperplane of indifference between two different lotteries has Lebesgue measure zero. -/
theorem volume_indifference {x y : Lottery Y} (hne : x ≠ y) :
    MeasureTheory.volume {u : Y → ℝ | u ⬝ᵥ x.1 = u ⬝ᵥ y.1} = 0 := by
  classical
  let L : (Y → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => u ⬝ᵥ (x.1 - y.1)
      map_add' := fun u v => add_dotProduct u v _
      map_smul' := fun c u => smul_dotProduct c u _ }
  have e : {u : Y → ℝ | u ⬝ᵥ x.1 = u ⬝ᵥ y.1} = (LinearMap.ker L : Set (Y → ℝ)) := by
    ext u
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker]
    change _ ↔ u ⬝ᵥ (x.1 - y.1) = 0
    rw [dotProduct_sub, sub_eq_zero]
  rw [e]
  refine MeasureTheory.Measure.addHaar_submodule _ _ fun htop => hne (Subtype.ext ?_)
  funext i
  have h1 : (Pi.single i (1 : ℝ) : Y → ℝ) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
  have h2 : (Pi.single i (1 : ℝ) : Y → ℝ) ⬝ᵥ (x.1 - y.1) = 0 := h1
  rw [single_dotProduct, one_mul, Pi.sub_apply] at h2
  linarith

/-- **A concrete instance**: utility vectors drawn uniformly from the unit cube. The resulting
system is rationalizable as printed on p. 109, so it has all four properties of Theorem 7.9; every
extreme point of the choice set has positive probability. -/
theorem claim_7_3_uniform_instance (Y : Type*) [Fintype Y] :
    ∃ C : ChoiceProbabilities (Lottery Y), CountablyRationalizable C ∧
      ∀ A : Finset (Lottery Y), ∀ x ∈ A,
        C.P A x = (MeasureTheory.volume (optSet A x ∩ Set.Icc 0 1)).toReal ∧
          (x.1 ∈ (hull A).extremePoints ℝ → 0 < C.P A x) := by
  classical
  set ν : MeasureTheory.Measure (Y → ℝ) := MeasureTheory.volume.restrict (Set.Icc 0 1) with hν
  have h1 : ν Set.univ = 1 := by
    rw [hν, MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc_pi]
    simp
  have : MeasureTheory.IsProbabilityMeasure ν := ⟨h1⟩
  have h3 : ∀ A : Finset (Lottery Y), A.Nonempty → ν (uniqueMax A) = 1 := by
    intro A hA
    have h4 : ν (⋃ x ∈ A, ⋃ y ∈ A.erase x, {u : Y → ℝ | u ⬝ᵥ x.1 = u ⬝ᵥ y.1}) = 0 := by
      refine (MeasureTheory.measure_biUnion_null_iff A.countable_toSet).2 fun x _ =>
        (MeasureTheory.measure_biUnion_null_iff (A.erase x).countable_toSet).2 fun y hy => ?_
      refine MeasureTheory.Measure.absolutelyContinuous_of_le
        MeasureTheory.Measure.restrict_le_self ?_
      exact volume_indifference (Finset.ne_of_mem_erase hy).symm
    have h5 : ν (uniqueMax A)ᶜ = 0 := by
      refine MeasureTheory.measure_mono_null (fun u hu => ?_) h4
      by_contra hn
      refine hu (mem_uniqueMax_of_ne hA fun x hx y hy hne he => hn ?_)
      simp only [Set.mem_iUnion]
      exact ⟨x, hx, y, Finset.mem_erase.2 ⟨hne.symm, hy⟩, he⟩
    exact (MeasureTheory.prob_compl_eq_zero_iff
      (optSigma_le_borel _ (measurable_of_optAlgebra (uniqueMax_mem A)))).1 h5
  let μ : OptMeasure Y := ν.trim optSigma_le_borel
  have hμ : ∀ S ∈ optAlgebra Y, μ S = ν S := fun S hS =>
    MeasureTheory.trim_measurableSet_eq _ (measurable_of_optAlgebra hS)
  have hm := isFinAddProb_of_measure (μ := μ)
    ((hμ _ (isSetAlgebra_optAlgebra Y).univ_mem).trans h1)
  have hr : ∀ A : Finset (Lottery Y), A.Nonempty → (μ (uniqueMax A)).toReal = 1 := fun A hA => by
    rw [hμ _ (uniqueMax_mem A), h3 A hA, ENNReal.toReal_one]
  have hP : ∀ A : Finset (Lottery Y), ∀ x ∈ A,
      (ofProb _ hm hr).P A x = (ν (optSet A x)).toReal := fun A x hx => by
    rw [ofProb_apply hm hr hx, hμ _ (optSet_mem hx)]
  refine ⟨ofProb _ hm hr, countablyRationalizable_of_borel ν h1 hP h3, fun A x hx => ?_⟩
  have e : (ofProb _ hm hr).P A x =
      (MeasureTheory.volume (optSet A x ∩ Set.Icc 0 1)).toReal := by
    rw [hP A x hx, hν, MeasureTheory.Measure.restrict_apply (measurableSet_borel_optSet A x)]
  refine ⟨e, fun hex => ?_⟩
  obtain ⟨u, hu⟩ := (extreme_iff_cell_nonempty hx).1 hex
  rw [e]
  refine ENNReal.toReal_pos (ne_of_gt ?_) (ne_of_lt ?_)
  · -- a small multiple of `u`, moved to the centre of the cube, is in both open sets
    let O : Set (Y → ℝ) := cell A x ∩ Set.univ.pi fun _ => Set.Ioo 0 1
    have hO : IsOpen O := (isOpen_cell A x).inter
      (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo)
    have hsub : O ⊆ optSet A x ∩ Set.Icc 0 1 := fun v hv =>
      ⟨cell_subset_optSet A x hv.1, fun i => (hv.2 i (Set.mem_univ i)).1.le,
        fun i => (hv.2 i (Set.mem_univ i)).2.le⟩
    refine (hO.measure_pos MeasureTheory.volume ?_).trans_le (MeasureTheory.measure_mono hsub)
    set K : ℝ := ∑ i, |u i| with hK
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hk : 0 < 1 / (4 * (1 + K)) := by positivity
    refine ⟨fun i => 1 / (4 * (1 + K)) * u i + 1 / 2, fun y hy hne => ?_, fun i _ => ?_⟩
    · have h7 : ∀ y : Lottery Y, (fun i => 1 / (4 * (1 + K)) * u i + 1 / 2) ⬝ᵥ y.1 =
          1 / (4 * (1 + K)) * (u ⬝ᵥ y.1) + 1 / 2 := by
        intro y
        simp only [dotProduct, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, y.2.2, mul_one,
          mul_assoc]
      rw [h7, h7]
      have := mul_lt_mul_of_pos_left (hu y hy hne) hk
      linarith
    · have h8 : |u i| ≤ K :=
        Finset.single_le_sum (f := fun i => |u i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      have h9 : |1 / (4 * (1 + K)) * u i| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos hk, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity)
          (by norm_num)]
        linarith
      have h10 := abs_le.1 h9
      constructor <;> dsimp only <;> linarith [h10.1, h10.2]
  · refine (MeasureTheory.measure_mono Set.inter_subset_right).trans_lt ?_
    rw [Real.volume_Icc_pi]
    simp

end CE.StochasticChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Theorem 7.9 as printed is false

Chambers and Echenique, *Revealed Preference Theory*, Section 7.3 (pp. 109-110). With three prizes:

* lexicographic expected utility (first the probability of prize `0`, then that of prize `1`) is
  monotone, linear, extreme and mixture continuous, but no countably additive regular probability
  measure rationalizes it (`theorem_7_9_printed_false`). It is rationalized by the finitely
  additive probability carried by the utility vectors `(1, ε, 0)` with `ε` infinitely small;
* mixture continuity must include the end points of `[0, 1]`: if continuity is asked only on the
  open interval `(0, 1)`, there is a system with the other three properties that no finitely
  additive probability rationalizes (`theorem_7_9_open_interval_false`).
-/

namespace CE.StochasticChoice

variable {Y : Type*} [Fintype Y]

open Classical in
/-- The two-valued finitely additive probability carried by the vectors `p + ε q` for infinitely
small `ε > 0`: lexicographic expected utility, first `p`, then `q`. -/
noncomputable def lexProb (p q : Y → ℝ) (S : Set (Y → ℝ)) : ℝ :=
  if ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), p + ε • q ∈ S then 1 else 0

theorem eventually_affine (a b : ℝ) :
    (∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), a + ε * b ≤ 0) ∨
      ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < a + ε * b := by
  have hc : Filter.Tendsto (fun ε : ℝ => a + ε * b) (nhdsWithin 0 (Set.Ioi 0)) (nhds a) := by
    have h1 : Continuous fun ε : ℝ => a + ε * b := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h2
  have hpos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  rcases lt_trichotomy a 0 with h | h | h
  · exact Or.inl ((hc.eventually_lt_const h).mono fun ε h => h.le)
  · subst h
    rcases le_or_gt b 0 with hb | hb
    · refine Or.inl (hpos.mono fun ε h => ?_)
      rw [zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos h.le hb
    · refine Or.inr (hpos.mono fun ε h => ?_)
      rw [zero_add]
      exact mul_pos h hb
  · exact Or.inr (hc.eventually_const_lt h)

theorem lex_dot (p q : Y → ℝ) (ε : ℝ) (x y : Lottery Y) :
    (p + ε • q) ⬝ᵥ y.1 - (p + ε • q) ⬝ᵥ x.1 =
      (p ⬝ᵥ y.1 - p ⬝ᵥ x.1) + ε * (q ⬝ᵥ y.1 - q ⬝ᵥ x.1) := by
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

/-- Every set of the algebra contains, or misses, all vectors `p + ε q` with `ε` small. -/
theorem lex_decided (p q : Y → ℝ) {S : Set (Y → ℝ)} (hS : S ∈ optAlgebra Y) :
    (∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), p + ε • q ∈ S) ∨
      ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), p + ε • q ∉ S := by
  induction hS using MeasureTheory.generateSetAlgebra_induction with
  | base S hS =>
    obtain ⟨A, x, hx, rfl⟩ := hS
    by_cases h : ∀ y ∈ A, ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (p ⬝ᵥ y.1 - p ⬝ᵥ x.1) + ε * (q ⬝ᵥ y.1 - q ⬝ᵥ x.1) ≤ 0
    · left
      refine ((Filter.eventually_all_finset A).2 h).mono fun ε hε y hy => ?_
      have := hε y hy
      rw [← lex_dot] at this
      linarith
    · right
      simp only [not_forall] at h
      obtain ⟨y, hy, hn⟩ := h
      refine ((eventually_affine _ _).resolve_left hn).mono fun ε hε hmem => ?_
      rw [← lex_dot] at hε
      linarith [hmem y hy]
  | empty => exact Or.inr (Filter.Eventually.of_forall fun _ h => h)
  | compl S _ ih =>
    rcases ih with h | h
    · exact Or.inr (h.mono fun ε h h' => h' h)
    · exact Or.inl h
  | union S T _ _ ihS ihT =>
    rcases ihS with h | h
    · exact Or.inl (h.mono fun ε h => Or.inl h)
    rcases ihT with h' | h'
    · exact Or.inl (h'.mono fun ε h => Or.inr h)
    · exact Or.inr ((h.and h').mono fun ε h hST => hST.elim h.1 h.2)

omit [Fintype Y] in
theorem lexProb_eq_one {p q : Y → ℝ} {S : Set (Y → ℝ)}
    (h : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), p + ε • q ∈ S) : lexProb p q S = 1 := by
  simp only [lexProb, h, ↓reduceIte]

omit [Fintype Y] in
theorem lexProb_eq_zero {p q : Y → ℝ} {S : Set (Y → ℝ)}
    (h : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), p + ε • q ∉ S) : lexProb p q S = 0 := by
  have hn : ¬ ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), p + ε • q ∈ S := fun h' => by
    obtain ⟨ε, h1, h2⟩ := (h.and h').exists
    exact h1 h2
  simp only [lexProb, hn, ↓reduceIte]

theorem isFinAddProb_lexProb (p q : Y → ℝ) : IsFinAddProb (optAlgebra Y) (lexProb p q) := by
  refine ⟨fun S _ => ?_, lexProb_eq_one (Filter.Eventually.of_forall fun _ => Set.mem_univ _),
    fun S hS T hT hd => ?_⟩
  · unfold lexProb
    split_ifs <;> norm_num
  · rcases lex_decided p q hS with h1 | h1
    · rw [lexProb_eq_one h1, lexProb_eq_one (h1.mono fun ε h => Or.inl h),
        lexProb_eq_zero (h1.mono fun ε h h' => Set.disjoint_left.1 hd h h'), add_zero]
    · rcases lex_decided p q hT with h2 | h2
      · rw [lexProb_eq_zero h1, lexProb_eq_one h2, lexProb_eq_one (h2.mono fun ε h => Or.inr h),
          zero_add]
      · rw [lexProb_eq_zero h1, lexProb_eq_zero h2,
          lexProb_eq_zero ((h1.and h2).mono fun ε h hST => hST.elim h.1 h.2), add_zero]

/-- If `p` and `q` together separate the lotteries, ties have probability zero. -/
theorem lexProb_uniqueMax {p q : Y → ℝ}
    (hpq : ∀ x y : Lottery Y, p ⬝ᵥ x.1 = p ⬝ᵥ y.1 → q ⬝ᵥ x.1 = q ⬝ᵥ y.1 → x = y)
    (A : Finset (Lottery Y)) (hA : A.Nonempty) : lexProb p q (uniqueMax A) = 1 := by
  refine lexProb_eq_one ?_
  have h : ∀ x ∈ A, ∀ y ∈ A, ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), x ≠ y →
      (p + ε • q) ⬝ᵥ x.1 ≠ (p + ε • q) ⬝ᵥ y.1 := by
    intro x _ y _
    by_cases hxy : x = y
    · exact Filter.Eventually.of_forall fun ε h => (h hxy).elim
    rcases eventually_affine (p ⬝ᵥ x.1 - p ⬝ᵥ y.1) (q ⬝ᵥ x.1 - q ⬝ᵥ y.1) with h1 | h1
    · rcases eventually_affine (p ⬝ᵥ y.1 - p ⬝ᵥ x.1) (q ⬝ᵥ y.1 - q ⬝ᵥ x.1) with h2 | h2
      · exfalso
        have h3 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
            (p ⬝ᵥ x.1 - p ⬝ᵥ y.1) + ε * (q ⬝ᵥ x.1 - q ⬝ᵥ y.1) = 0 :=
          (h1.and h2).mono fun ε h => by linarith [h.1, h.2]
        have hc : Continuous fun ε : ℝ =>
            (p ⬝ᵥ x.1 - p ⬝ᵥ y.1) + ε * (q ⬝ᵥ x.1 - q ⬝ᵥ y.1) := by fun_prop
        have h4 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        have h5 := tendsto_nhds_unique h4
          ((tendsto_const_nhds (x := (0 : ℝ))).congr' (h3.mono fun ε h => h.symm))
        simp only [zero_mul, add_zero] at h5
        have hpos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
        obtain ⟨ε, h6, h7⟩ := (h3.and hpos).exists
        rw [h5, zero_add] at h6
        rcases mul_eq_zero.1 h6 with h8 | h8
        · exact h7.ne' h8
        · exact hxy (hpq x y (by linarith) (by linarith))
      · refine h2.mono fun ε h _ he => ?_
        rw [← lex_dot] at h
        linarith
    · refine h1.mono fun ε h _ he => ?_
      rw [← lex_dot] at h
      linarith
  have h2 := (Filter.eventually_all_finset A).2 fun x hx =>
    (Filter.eventually_all_finset A).2 fun y hy => h x hx y hy
  exact h2.mono fun ε h => mem_uniqueMax_of_ne hA h

/-- The system of choice probabilities of lexicographic expected utility. -/
noncomputable def lexRule (p q : Y → ℝ)
    (hpq : ∀ x y : Lottery Y, p ⬝ᵥ x.1 = p ⬝ᵥ y.1 → q ⬝ᵥ x.1 = q ⬝ᵥ y.1 → x = y) :
    ChoiceProbabilities (Lottery Y) :=
  ofProb (lexProb p q) (isFinAddProb_lexProb p q) (lexProb_uniqueMax hpq)

theorem lexRule_rationalizes {p q : Y → ℝ}
    (hpq : ∀ x y : Lottery Y, p ⬝ᵥ x.1 = p ⬝ᵥ y.1 → q ⬝ᵥ x.1 = q ⬝ᵥ y.1 → x = y) :
    FinAddRationalizes (lexRule p q hpq) (lexProb p q) :=
  ofProb_rationalizes _ _

/-- From a pair of lotteries the lexicographically better one is chosen. -/
theorem lexRule_pair {p q : Y → ℝ}
    (hpq : ∀ x y : Lottery Y, p ⬝ᵥ x.1 = p ⬝ᵥ y.1 → q ⬝ᵥ x.1 = q ⬝ᵥ y.1 → x = y)
    {A : Finset (Lottery Y)} {x y : Lottery Y} (hx : x ∈ A) (hy : y ∈ A)
    (h : p ⬝ᵥ y.1 < p ⬝ᵥ x.1 ∨ p ⬝ᵥ y.1 = p ⬝ᵥ x.1 ∧ q ⬝ᵥ y.1 < q ⬝ᵥ x.1) :
    (lexRule p q hpq).P A y = 0 := by
  rw [(lexRule_rationalizes hpq).eq A y hy]
  refine lexProb_eq_zero ?_
  have h1 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < (p ⬝ᵥ x.1 - p ⬝ᵥ y.1) + ε * (q ⬝ᵥ x.1 - q ⬝ᵥ y.1) := by
    rcases h with h | ⟨h, h'⟩
    · refine (eventually_affine _ _).resolve_left fun h2 => ?_
      have hc : Continuous fun ε : ℝ =>
          (p ⬝ᵥ x.1 - p ⬝ᵥ y.1) + ε * (q ⬝ᵥ x.1 - q ⬝ᵥ y.1) := by fun_prop
      have h4 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have h5 := le_of_tendsto h4 h2
      simp only [zero_mul, add_zero] at h5
      linarith
    · have hpos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
      refine hpos.mono fun ε hε => ?_
      rw [h, sub_self, zero_add]
      exact mul_pos hε (sub_pos.2 h')
  refine h1.mono fun ε hε hmem => ?_
  rw [← lex_dot] at hε
  linarith [hmem x hx]

/-! ### Three prizes -/

/-- The unit vector of prize `i` among three prizes. -/
def prizeVec (i : Fin 3) : Fin 3 → ℝ := fun j => if j = i then 1 else 0

theorem prizeVec_dot (i : Fin 3) (x : Fin 3 → ℝ) : prizeVec i ⬝ᵥ x = x i := by
  simp [prizeVec, dotProduct]

theorem lottery_ext_three {x y : Lottery (Fin 3)} (h0 : x.1 0 = y.1 0) (h1 : x.1 1 = y.1 1) :
    x = y := by
  have hx := x.2.2
  have hy := y.2.2
  rw [Fin.sum_univ_three] at hx hy
  apply Subtype.ext
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · change x.1 2 = y.1 2
    linarith

/-- Lexicographic expected utility with three prizes: first the probability of prize `0`, then the
probability of prize `1`. -/
noncomputable def lexThree : ChoiceProbabilities (Lottery (Fin 3)) :=
  lexRule (prizeVec 0) (prizeVec 1) fun x y h0 h1 => by
    rw [prizeVec_dot, prizeVec_dot] at h0 h1
    exact lottery_ext_three h0 h1

/-- The lottery `(1/3 + a, 1/3 + b, 1/3 - a - b)`. -/
noncomputable def triLottery (a b : ℝ) (ha : |a| ≤ 1 / 6) (hb : |b| ≤ 1 / 6) :
    Lottery (Fin 3) :=
  ⟨![1 / 3 + a, 1 / 3 + b, 1 / 3 - a - b], by
    have h1 := abs_le.1 ha
    have h2 := abs_le.1 hb
    intro i
    fin_cases i
    · change 0 ≤ 1 / 3 + a
      linarith
    · change 0 ≤ 1 / 3 + b
      linarith
    · change 0 ≤ 1 / 3 - a - b
      linarith, by
    rw [Fin.sum_univ_three]
    change 1 / 3 + a + (1 / 3 + b) + (1 / 3 - a - b) = 1
    ring⟩

theorem triLottery_dot (u : Fin 3 → ℝ) (a b : ℝ) (ha : |a| ≤ 1 / 6) (hb : |b| ≤ 1 / 6) :
    u ⬝ᵥ (triLottery a b ha hb).1 =
      (u 0 + u 1 + u 2) / 3 + a * (u 0 - u 2) + b * (u 1 - u 2) := by
  rw [dotProduct, Fin.sum_univ_three]
  change u 0 * (1 / 3 + a) + u 1 * (1 / 3 + b) + u 2 * (1 / 3 - a - b) = _
  ring

/-- Lexicographic expected utility on three prizes has the four properties of Theorem 7.9. -/
theorem lexThree_axioms : lexThree.Regular ∧ LinearRule lexThree ∧ ExtremeRule lexThree ∧
    MixtureContinuous lexThree :=
  (theorem_7_9 lexThree).1 ⟨_, lexRule_rationalizes _⟩

/-- No countably additive regular probability measure rationalizes lexicographic expected utility:
the utility vector would satisfy `u 1 > u 2` and `u 0 - u 2 ≥ k (u 1 - u 2)` for all `k`. -/
theorem lexThree_not_countably : ¬ CountablyRationalizable lexThree := by
  classical
  rintro ⟨μ, hμ⟩
  have h6 : |(1 / 6 : ℝ)| ≤ 1 / 6 := by
    rw [abs_of_pos (by norm_num)]
  have h0 : |(0 : ℝ)| ≤ 1 / 6 := by rw [abs_zero]; norm_num
  let z : Lottery (Fin 3) := triLottery 0 0 h0 h0
  let v : Lottery (Fin 3) := triLottery 0 (1 / 6) h0 h6
  have hk : ∀ k : ℕ, |(1 / (6 * ((k : ℝ) + 1)))| ≤ 1 / 6 := by
    intro k
    rw [abs_of_nonneg (by positivity)]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have h6' : |(-(1 / 6) : ℝ)| ≤ 1 / 6 := by rw [abs_neg]; exact h6
  let w : ℕ → Lottery (Fin 3) := fun k => triLottery (1 / (6 * ((k : ℝ) + 1))) (-(1 / 6)) (hk k) h6'
  have hnull : ∀ A : Finset (Lottery (Fin 3)), ∀ x ∈ A, lexThree.P A x = 0 →
      μ (optSet A x) = 0 := by
    intro A x hx h
    rw [hμ.eq A x hx, ENNReal.toReal_eq_zero_iff] at h
    refine h.resolve_right fun htop => ?_
    have := MeasureTheory.measure_mono (μ := μ) (Set.subset_univ (optSet A x))
    rw [htop, hμ.prob] at this
    exact absurd this (by simp)
  have h1 : μ (optSet {v, z} z) = 0 := by
    refine hnull _ _ (by simp) (lexRule_pair _ (x := v) (by simp) (by simp) (Or.inr ⟨?_, ?_⟩))
    · rw [triLottery_dot, triLottery_dot]
      simp [prizeVec]
    · rw [triLottery_dot, triLottery_dot]
      simp [prizeVec]
  have h2 : ∀ k, μ (optSet {w k, z} z) = 0 := by
    intro k
    refine hnull _ _ (by simp) (lexRule_pair _ (x := w k) (by simp) (by simp) (Or.inl ?_))
    rw [triLottery_dot, triLottery_dot]
    have : (0 : ℝ) < 1 / (6 * ((k : ℝ) + 1)) := by positivity
    simp only [prizeVec]
    norm_num
    positivity
  have h3 : μ (optSet {v, z} z ∪ ⋃ k, optSet {w k, z} z) = 0 :=
    MeasureTheory.measure_union_null h1 (MeasureTheory.measure_iUnion_null h2)
  have h4 : (optSet {v, z} z ∪ ⋃ k, optSet {w k, z} z) = Set.univ := by
    refine Set.eq_univ_iff_forall.2 fun u => ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, optSet, Set.mem_ofPred_eq,
      Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, le_refl, and_true,
      not_le] at hn
    obtain ⟨h5, h7⟩ := hn
    rw [triLottery_dot, triLottery_dot] at h5
    have h8 : 0 < u 1 - u 2 := by linarith
    obtain ⟨k, hk'⟩ := exists_nat_gt ((u 0 - u 2) / (u 1 - u 2))
    rw [div_lt_iff₀ h8] at hk'
    have h9 := h7 k
    rw [triLottery_dot, triLottery_dot] at h9
    have hpos : (0 : ℝ) < 6 * ((k : ℝ) + 1) := by positivity
    have h10 : 0 < (u 0 - u 2) - ((k : ℝ) + 1) * (u 1 - u 2) := by
      have h11 : 1 / (6 * ((k : ℝ) + 1)) * (u 0 - u 2) - 1 / 6 * (u 1 - u 2) =
          ((u 0 - u 2) - ((k : ℝ) + 1) * (u 1 - u 2)) / (6 * ((k : ℝ) + 1)) := by
        field_simp
      have h12 : 0 < 1 / (6 * ((k : ℝ) + 1)) * (u 0 - u 2) - 1 / 6 * (u 1 - u 2) := by linarith
      rw [h11] at h12
      exact (div_pos_iff_of_pos_right hpos).1 h12
    nlinarith
  rw [h4, hμ.prob] at h3
  exact one_ne_zero h3

/-- **Theorem 7.9 as printed is false** (Chambers-Echenique, p. 110), because the book asks for a
probability measure on the σ-algebra generated by the sets `N(A, x)`: with three prizes there is a
monotone, linear, extreme and mixture continuous system of choice probabilities that no countably
additive regular probability measure rationalizes. -/
theorem theorem_7_9_printed_false : ∃ C : ChoiceProbabilities (Lottery (Fin 3)),
    C.Regular ∧ LinearRule C ∧ ExtremeRule C ∧ MixtureContinuous C ∧
      ¬ CountablyRationalizable C :=
  ⟨lexThree, lexThree_axioms.1, lexThree_axioms.2.1, lexThree_axioms.2.2.1, lexThree_axioms.2.2.2,
    lexThree_not_countably⟩

/-! ### Mixture continuity on the open interval is not enough -/

/-- All elements of `A` give the same probability to prize `0`. -/
def Vertical (A : Finset (Lottery (Fin 3))) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x.1 0 = y.1 0

theorem lexSep (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) (x y : Lottery (Fin 3))
    (h0 : (s • prizeVec 0) ⬝ᵥ x.1 = (s • prizeVec 0) ⬝ᵥ y.1)
    (h1 : (t • prizeVec 1) ⬝ᵥ x.1 = (t • prizeVec 1) ⬝ᵥ y.1) : x = y := by
  simp only [smul_dotProduct, prizeVec_dot, smul_eq_mul] at h0 h1
  exact lottery_ext_three (mul_left_cancel₀ hs h0) (mul_left_cancel₀ ht h1)

/-- Lexicographic rules: first `s` times the probability of prize `0`, then `t` times the
probability of prize `1`. -/
noncomputable def signRule (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
    ChoiceProbabilities (Lottery (Fin 3)) :=
  lexRule (s • prizeVec 0) (t • prizeVec 1) (lexSep s t hs ht)

theorem signRule_axioms (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
    (signRule s t hs ht).Regular ∧ LinearRule (signRule s t hs ht) ∧
      ExtremeRule (signRule s t hs ht) ∧ MixtureContinuous (signRule s t hs ht) :=
  (theorem_7_9 _).1 ⟨_, lexRule_rationalizes _⟩

theorem signRule_zero {s t : ℝ} {hs : s ≠ 0} {ht : t ≠ 0} {A : Finset (Lottery (Fin 3))}
    {x y : Lottery (Fin 3)} (hx : x ∈ A) (hy : y ∈ A)
    (h : s * y.1 0 < s * x.1 0 ∨ s * y.1 0 = s * x.1 0 ∧ t * y.1 1 < t * x.1 1) :
    (signRule s t hs ht).P A y = 0 := by
  refine lexRule_pair _ hx hy ?_
  simpa only [smul_dotProduct, prizeVec_dot, smul_eq_mul] using h

theorem prob_le_one {X : Type*} (C : ChoiceProbabilities X) {A : Finset X} {x : X} (hx : x ∈ A) :
    C.P A x ≤ 1 := by
  rw [← C.sum_eq_one A ⟨x, hx⟩]
  exact Finset.single_le_sum (fun y _ => C.nonneg A y) hx

/-- First the largest probability of prize `0`, then the largest probability of prize `1`. -/
noncomputable def ruleUp : ChoiceProbabilities (Lottery (Fin 3)) :=
  signRule 1 1 one_ne_zero one_ne_zero

/-- First the smallest probability of prize `0`, then the largest probability of prize `1`. -/
noncomputable def ruleUp' : ChoiceProbabilities (Lottery (Fin 3)) :=
  signRule (-1) 1 (by norm_num) one_ne_zero

/-- First the largest probability of prize `0`, then the smallest probability of prize `1`. -/
noncomputable def ruleDown : ChoiceProbabilities (Lottery (Fin 3)) :=
  signRule 1 (-1) one_ne_zero (by norm_num)

open Classical in
/-- Toss a fair coin between two lexicographic rules: from sets on which the probability of prize
`0` is constant, choose the best or the worst element for prize `1`; from other sets, choose the
largest or the smallest probability of prize `0`, with ties broken in favour of prize `1`. -/
noncomputable def coinRule : ChoiceProbabilities (Lottery (Fin 3)) where
  P A x := if Vertical A then (ruleUp.P A x + ruleDown.P A x) / 2
    else (ruleUp.P A x + ruleUp'.P A x) / 2
  nonneg A x := by
    have h1 := ruleUp.nonneg A x
    have h2 := ruleUp'.nonneg A x
    have h3 := ruleDown.nonneg A x
    split_ifs <;> linarith
  eq_zero A x hx := by
    rw [ruleUp.eq_zero A x hx, ruleUp'.eq_zero A x hx, ruleDown.eq_zero A x hx]
    simp
  sum_eq_one A hA := by
    split_ifs
    · rw [← Finset.sum_div, Finset.sum_add_distrib, ruleUp.sum_eq_one A hA,
        ruleDown.sum_eq_one A hA]
      norm_num
    · rw [← Finset.sum_div, Finset.sum_add_distrib, ruleUp.sum_eq_one A hA,
        ruleUp'.sum_eq_one A hA]
      norm_num

theorem coinRule_regular : coinRule.Regular := by
  classical
  have r1 := (signRule_axioms 1 1 one_ne_zero one_ne_zero).1
  have r2 := (signRule_axioms (-1) 1 (by norm_num) one_ne_zero).1
  have r3 := (signRule_axioms 1 (-1) one_ne_zero (by norm_num)).1
  intro A B hAB x hx
  have h1 : ruleUp.P B x ≤ ruleUp.P A x := r1 A B hAB x hx
  have h2 : ruleUp'.P B x ≤ ruleUp'.P A x := r2 A B hAB x hx
  have h3 : ruleDown.P B x ≤ ruleDown.P A x := r3 A B hAB x hx
  simp only [coinRule]
  by_cases hB : Vertical B
  · have hA : Vertical A := fun a ha b hb => hB a (hAB ha) b (hAB hb)
    simp only [hA, hB, ↓reduceIte]
    linarith
  by_cases hA : Vertical A
  · simp only [hA, hB, ↓reduceIte]
    -- not both of `ruleUp`, `ruleUp'` can choose `x` from `B`
    have h4 : ruleUp.P B x = 0 ∨ ruleUp'.P B x = 0 := by
      by_contra hn
      push Not at hn
      refine hB fun a ha b hb => ?_
      have key : ∀ y ∈ B, y.1 0 = x.1 0 := by
        intro y hy
        refine le_antisymm ?_ ?_
        · by_contra hlt
          push Not at hlt
          exact hn.1 (signRule_zero hy (hAB hx) (Or.inl (by linarith)))
        · by_contra hlt
          push Not at hlt
          exact hn.2 (signRule_zero hy (hAB hx) (Or.inl (by linarith)))
      rw [key a ha, key b hb]
    by_cases htop : ∃ y ∈ A, x.1 1 < y.1 1
    · obtain ⟨y, hy, hlt⟩ := htop
      have e := hA x hx y hy
      have h5 : ruleUp.P B x = 0 :=
        signRule_zero (hAB hy) (hAB hx) (Or.inr ⟨by rw [e], by linarith⟩)
      have h6 : ruleUp'.P B x = 0 :=
        signRule_zero (hAB hy) (hAB hx) (Or.inr ⟨by rw [e], by linarith⟩)
      linarith [ruleUp.nonneg A x, ruleDown.nonneg A x]
    · push Not at htop
      have h5 : ruleUp.P A x = 1 := by
        rw [← ruleUp.sum_eq_one A ⟨x, hx⟩]
        refine (Finset.sum_eq_single_of_mem x hx fun y hy hne => ?_).symm
        refine signRule_zero hx hy (Or.inr ⟨by rw [hA y hy x hx], ?_⟩)
        have := lt_of_le_of_ne (htop y hy) fun e => hne (lottery_ext_three (hA y hy x hx) e)
        linarith
      have h7 : ruleUp.P B x ≤ 1 := prob_le_one _ (hAB hx)
      have h8 : ruleUp'.P B x ≤ 1 := prob_le_one _ (hAB hx)
      rcases h4 with h4 | h4 <;> linarith [ruleDown.nonneg A x]
  · simp only [hA, hB, ↓reduceIte]
    linarith

theorem coinRule_linear : LinearRule coinRule := by
  classical
  have r1 := (signRule_axioms 1 1 one_ne_zero one_ne_zero).2.1
  have r2 := (signRule_axioms (-1) 1 (by norm_num) one_ne_zero).2.1
  have r3 := (signRule_axioms 1 (-1) one_ne_zero (by norm_num)).2.1
  intro t h0 h1 A x hx y
  have e1 : ruleUp.P _ _ = ruleUp.P A x := r1 t h0 h1 A x hx y
  have e2 : ruleUp'.P _ _ = ruleUp'.P A x := r2 t h0 h1 A x hx y
  have e3 : ruleDown.P _ _ = ruleDown.P A x := r3 t h0 h1 A x hx y
  have hV : Vertical (mixSet t A {y}) ↔ Vertical A := by
    constructor
    · intro h a ha b hb
      have := h _ (mix_mem_mixSet t ha (Finset.mem_singleton_self y)) _
        (mix_mem_mixSet t hb (Finset.mem_singleton_self y))
      rw [mix_apply, mix_apply] at this
      exact mul_left_cancel₀ h0.ne' (by linarith)
    · intro h a ha b hb
      obtain ⟨a', ha', _, hy, rfl⟩ := mem_mixSet.1 ha
      obtain ⟨b', hb', _, hy', rfl⟩ := mem_mixSet.1 hb
      rw [Finset.mem_singleton.1 hy, Finset.mem_singleton.1 hy', mix_apply, mix_apply,
        h a' ha' b' hb']
  simp only [coinRule, hV, e1, e2, e3]

theorem coinRule_extreme : ExtremeRule coinRule := by
  classical
  have r1 := (signRule_axioms 1 1 one_ne_zero one_ne_zero).2.2.1
  have r2 := (signRule_axioms (-1) 1 (by norm_num) one_ne_zero).2.2.1
  have r3 := (signRule_axioms 1 (-1) one_ne_zero (by norm_num)).2.2.1
  refine extremeRule_of_eq_zero fun A x hx h => ?_
  have e1 : ruleUp.P A x = 0 := r1.eq_zero hx h
  have e2 : ruleUp'.P A x = 0 := r2.eq_zero hx h
  have e3 : ruleDown.P A x = 0 := r3.eq_zero hx h
  simp [coinRule, e1, e2, e3]

theorem coinRule_not_rationalizable : ¬ FinAddRationalizable coinRule := by
  classical
  intro hC
  obtain ⟨hm, hl, he, hc⟩ := (theorem_7_9 _).1 hC
  have h6 : |(1 / 6 : ℝ)| ≤ 1 / 6 := by
    rw [abs_of_pos (by norm_num)]
  have h0 : |(0 : ℝ)| ≤ 1 / 6 := by rw [abs_zero]; norm_num
  let z : Lottery (Fin 3) := triLottery 0 0 h0 h0
  let v : Lottery (Fin 3) := triLottery 0 (1 / 6) h0 h6
  let r : Lottery (Fin 3) := triLottery (1 / 6) 0 h6 h0
  have z0 : z.1 0 = 1 / 3 + 0 := rfl
  have z1 : z.1 1 = 1 / 3 + 0 := rfl
  have v0 : v.1 0 = 1 / 3 + 0 := rfl
  have v1 : v.1 1 = 1 / 3 + 1 / 6 := rfl
  have r0 : r.1 0 = 1 / 3 + 1 / 6 := rfl
  have hzA : z ∈ ({z, v} : Finset (Lottery (Fin 3))) := by simp
  have hvA : v ∈ ({z, v} : Finset (Lottery (Fin 3))) := by simp
  have hzv : v ≠ z := fun e => by
    have : v.1 1 = z.1 1 := by rw [e]
    rw [v1, z1] at this
    norm_num at this
  have hV : Vertical {z, v} := by
    have key : ∀ x ∈ ({z, v} : Finset (Lottery (Fin 3))), x.1 0 = 1 / 3 + 0 := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact z0
      · rw [Finset.mem_singleton.1 hx]
        exact v0
    exact fun x hx y hy => by rw [key x hx, key y hy]
  -- from the vertical pair the worse element has probability one half
  have h1 : coinRule.P {z, v} z = 1 / 2 := by
    have e1 : ruleUp.P {z, v} z = 0 :=
      signRule_zero hvA hzA (Or.inr ⟨by rw [z0, v0], by rw [z1, v1]; norm_num⟩)
    have e2 : ruleDown.P {z, v} v = 0 :=
      signRule_zero hzA hvA (Or.inr ⟨by rw [z0, v0], by rw [z1, v1]; norm_num⟩)
    have e3 := ruleDown.sum_eq_one {z, v} ⟨z, hzA⟩
    rw [Finset.sum_pair hzv.symm, e2, add_zero] at e3
    simp [coinRule, hV, e1, e3]
  -- after a small perturbation it has probability zero
  have h2 := sum_mix_half hm hl he hc hzA (B := {z, r}) ⟨z, by simp⟩
  have hnV : ¬ Vertical (mixSet half {z, v} {z, r}) := by
    intro h
    have := h _ (mix_mem_mixSet half hzA (by simp : z ∈ ({z, r} : Finset _))) _
      (mix_mem_mixSet half hzA (by simp : r ∈ ({z, r} : Finset _)))
    rw [mix_apply, mix_apply, z0, r0] at this
    norm_num [half] at this
  have h3 : ∀ b ∈ ({z, r} : Finset (Lottery (Fin 3))),
      coinRule.P (mixSet half {z, v} {z, r}) (mix half z b) = 0 := by
    intro b hb
    have e0 : (mix half z b).1 0 = (mix half v b).1 0 := by rw [mix_apply, mix_apply, z0, v0]
    have e1 : (mix half z b).1 1 < (mix half v b).1 1 := by
      rw [mix_apply, mix_apply, z1, v1]
      norm_num [half]
    have hz := mix_mem_mixSet half hzA hb
    have hv := mix_mem_mixSet half hvA hb
    have e2 : ruleUp.P (mixSet half {z, v} {z, r}) (mix half z b) = 0 :=
      signRule_zero hv hz (Or.inr ⟨by rw [e0], by linarith⟩)
    have e3 : ruleUp'.P (mixSet half {z, v} {z, r}) (mix half z b) = 0 :=
      signRule_zero hv hz (Or.inr ⟨by rw [e0], by linarith⟩)
    simp [coinRule, hnV, e2, e3]
  rw [Finset.sum_eq_zero h3, h1] at h2
  norm_num at h2

/-- **Mixture continuity must be read on the closed interval `[0, 1]`** (p. 110). With three prizes
there is a system that is monotone, linear and extreme, and for which `P_{λA + (1 - λ)A'}` is weakly
continuous in `λ` on the open interval `(0, 1)`, but that is not rationalized by any regular
probability, not even a finitely additive one. -/
theorem theorem_7_9_open_interval_false : ∃ C : ChoiceProbabilities (Lottery (Fin 3)),
    C.Regular ∧ LinearRule C ∧ ExtremeRule C ∧
      (∀ A B : Finset (Lottery (Fin 3)), ∀ f : Lottery (Fin 3) → ℝ, Continuous f →
        ContinuousOn (fun t : unitInterval => expect C (mixSet t A B) f) (Set.Ioo 0 1)) ∧
      ¬ MixtureContinuous C ∧ ¬ FinAddRationalizable C := by
  have hn := coinRule_not_rationalizable
  refine ⟨coinRule, coinRule_regular, coinRule_linear, coinRule_extreme, fun A B f hf =>
    claim_7_3_open_interval_automatic coinRule_regular coinRule_linear coinRule_extreme A B hf,
    fun hc => hn ((theorem_7_9 _).2 ⟨coinRule_regular, coinRule_linear, coinRule_extreme, hc⟩), hn⟩

end CE.StochasticChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# From the simplex to Euclidean space

Chambers and Echenique, *Revealed Preference Theory*, Section 7.3 (p. 110). With `n + 1` prizes the
simplex lies in an `n`-dimensional hyperplane, and a linear system of choice probabilities extends
in exactly one way to a linear system on all finite subsets of the hyperplane (the book omits the
details). The hyperplane is represented by the vectors with coordinate sum zero.

On a vector space linearity is equivalent to invariance under translations *and* under positive
scalar multiples. The book states only the translations, which is not enough, and later uses
`P_{λA}(0) = P_A(0)`.

The last result shows that extremeness is needed for the claim that `P_A(x)` depends only on
`N(A, x)`; the book mentions only monotonicity and linearity.
-/

namespace CE.StochasticChoice

/-! ### Linearity on a vector space -/

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Linearity for choice from finite subsets of a vector space (p. 110). -/
def LinearVec [DecidableEq V] (Q : ChoiceProbabilities V) : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → ∀ A : Finset V, ∀ x ∈ A, ∀ y : V,
    Q.P (A.image fun a => t • a + (1 - t) • y) (t • x + (1 - t) • y) = Q.P A x

/-- Invariance under translations: `P_A(x) = P_{A + y}(x + y)` (p. 110). -/
def TranslationInvariant [DecidableEq V] (Q : ChoiceProbabilities V) : Prop :=
  ∀ A : Finset V, ∀ x ∈ A, ∀ y : V, Q.P (A.image fun a => a + y) (x + y) = Q.P A x

/-- Invariance under positive scalar multiples: `P_A(x) = P_{tA}(tx)`. -/
def ScaleInvariant [DecidableEq V] (Q : ChoiceProbabilities V) : Prop :=
  ∀ A : Finset V, ∀ x ∈ A, ∀ t : ℝ, 0 < t → Q.P (A.image fun a => t • a) (t • x) = Q.P A x

/-- **Linearity in Euclidean space** (p. 110), corrected: it is equivalent to invariance under
translations and under positive scalar multiples. -/
theorem claim_7_3_linear_iff [DecidableEq V] (Q : ChoiceProbabilities V) :
    LinearVec Q ↔ TranslationInvariant Q ∧ ScaleInvariant Q := by
  constructor
  · intro h
    have hT : TranslationInvariant Q := by
      intro A x hx y
      have h1 := h (1 / 2) (by norm_num) (by norm_num) (A.image fun a => a + y) (x + y)
        (Finset.mem_image_of_mem _ hx) (-y)
      have h2 := h (1 / 2) (by norm_num) (by norm_num) A x hx 0
      have e : ∀ a : V, (1 / 2 : ℝ) • (a + y) + (1 - 1 / 2 : ℝ) • (-y) =
          (1 / 2 : ℝ) • a + (1 - 1 / 2 : ℝ) • (0 : V) := by
        intro a
        module
      rw [Finset.image_image] at h1
      simp only [Function.comp_def, e] at h1
      rw [← h1, h2]
    have hS1 : ∀ A : Finset V, ∀ x ∈ A, ∀ t : ℝ, 0 < t → t < 1 →
        Q.P (A.image fun a => t • a) (t • x) = Q.P A x := by
      intro A x hx t h0 h1
      have := h t h0 h1 A x hx 0
      simpa only [smul_zero, add_zero] using this
    refine ⟨hT, fun A x hx t h0 => ?_⟩
    rcases lt_trichotomy t 1 with h1 | h1 | h1
    · exact hS1 A x hx t h0 h1
    · subst h1
      simp
    · have h2 := hS1 (A.image fun a => t • a) (t • x) (Finset.mem_image_of_mem _ hx) t⁻¹
        (inv_pos.2 h0) (inv_lt_one_of_one_lt₀ h1)
      rw [Finset.image_image] at h2
      simp only [Function.comp_def, smul_smul, inv_mul_cancel₀ h0.ne', one_smul,
        Finset.image_id'] at h2
      exact h2.symm
  · rintro ⟨hT, hS⟩ t h0 _ A x hx y
    have h1 := hT (A.image fun a => t • a) (t • x) (Finset.mem_image_of_mem _ hx) ((1 - t) • y)
    rw [Finset.image_image] at h1
    simp only [Function.comp_def] at h1
    rw [h1, hS A x hx t h0]

/-- The logit rule on the real line. -/
noncomputable def logitLine : ChoiceProbabilities ℝ where
  P A x := open Classical in if x ∈ A then Real.exp x / ∑ a ∈ A, Real.exp a else 0
  nonneg A x := by
    split_ifs
    · exact div_nonneg (Real.exp_pos x).le (Finset.sum_nonneg fun a _ => (Real.exp_pos a).le)
    · exact le_rfl
  eq_zero A x hx := by simp [hx]
  sum_eq_one A hA := by
    have h : 0 < ∑ a ∈ A, Real.exp a := Finset.sum_pos (fun a _ => Real.exp_pos a) hA
    rw [Finset.sum_congr rfl fun x hx => ite_eq_left hx, ← Finset.sum_div, div_self h.ne']

/-- **Invariance under translations is weaker than linearity** (p. 110): the logit rule on the real
line is monotone and invariant under translations but not linear. -/
theorem claim_7_3_linear_recast_printed_false : ∃ Q : ChoiceProbabilities ℝ,
    Q.Regular ∧ TranslationInvariant Q ∧ ¬ LinearVec Q := by
  classical
  refine ⟨logitLine, fun A B hAB x hx => ?_, fun A x hx y => ?_, fun h => ?_⟩
  · have hB := hAB hx
    simp only [logitLine, hx, hB, ↓reduceIte]
    refine div_le_div_of_nonneg_left (Real.exp_pos x).le
      (Finset.sum_pos (fun a _ => Real.exp_pos a) ⟨x, hx⟩) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hAB fun a _ _ => (Real.exp_pos a).le
  · have hy : x + y ∈ A.image fun a => a + y := Finset.mem_image_of_mem _ hx
    simp only [logitLine, hx, hy, ↓reduceIte]
    rw [Finset.sum_image fun a _ b _ h => add_right_cancel h]
    simp only [Real.exp_add]
    rw [← Finset.sum_mul, mul_div_mul_right _ _ (Real.exp_pos y).ne']
  · have h1 := h (1 / 2) (by norm_num) (by norm_num) {0, 1} 0 (by simp) 0
    have e : (({0, 1} : Finset ℝ).image fun a => (1 / 2 : ℝ) • a + (1 - 1 / 2 : ℝ) • (0 : ℝ)) =
        {0, 1 / 2} := by
      rw [Finset.image_insert, Finset.image_singleton]
      norm_num
    rw [e] at h1
    have e0 : (1 / 2 : ℝ) • (0 : ℝ) + (1 - 1 / 2 : ℝ) • (0 : ℝ) = 0 := by simp
    rw [e0] at h1
    have m1 : (0 : ℝ) ∈ ({0, 1 / 2} : Finset ℝ) := by simp
    have m2 : (0 : ℝ) ∈ ({0, 1} : Finset ℝ) := by simp
    simp only [logitLine, m1, m2, ↓reduceIte] at h1
    rw [Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num), Real.exp_zero] at h1
    have p1 : (0 : ℝ) < 1 + Real.exp (1 / 2) := by positivity
    have p2 : (0 : ℝ) < 1 + Real.exp 1 := by positivity
    rw [div_eq_div_iff p1.ne' p2.ne'] at h1
    have : Real.exp (1 / 2) < Real.exp 1 := Real.exp_lt_exp.2 (by norm_num)
    linarith

/-! ### The hyperplane of the simplex -/

variable {Y : Type*} [Fintype Y]

/-- The vectors with coordinate sum zero: the directions of the hyperplane of the simplex. -/
def zeroSum (Y : Type*) [Fintype Y] : Submodule ℝ (Y → ℝ) where
  carrier := {v | ∑ i, v i = 0}
  add_mem' := by
    intro u v hu hv
    change ∑ i, (u i + v i) = 0
    rw [Finset.sum_add_distrib, show ∑ i, u i = 0 from hu, show ∑ i, v i = 0 from hv, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c v hv
    change ∑ i, c * v i = 0
    rw [← Finset.mul_sum, show ∑ i, v i = 0 from hv, mul_zero]

/-- With `n + 1` prizes the simplex lies in an `n`-dimensional hyperplane (p. 110). -/
theorem claim_7_3_hyperplane_dimension (Y : Type*) [Fintype Y] [Nonempty Y] :
    Module.finrank ℝ (zeroSum Y) + 1 = Fintype.card Y := by
  classical
  let L : (Y → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ i, v i
      map_add' := fun u v => Finset.sum_add_distrib
      map_smul' := fun c v => by simp [Finset.mul_sum] }
  have hker : LinearMap.ker L = zeroSum Y := by
    ext v
    rfl
  have hsurj : Function.Surjective L := by
    intro c
    obtain ⟨i⟩ := ‹Nonempty Y›
    refine ⟨Pi.single i c, ?_⟩
    change ∑ j, (Pi.single i c : Y → ℝ) j = c
    simp
  have h1 := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self, hker,
    Module.finrank_pi] at h1
  omega

/-- The displacement of a lottery `x` from the lottery `z`. -/
def displacement (z x : Lottery Y) : zeroSum Y :=
  ⟨x.1 - z.1, by
    change ∑ i, (x.1 i - z.1 i) = 0
    rw [Finset.sum_sub_distrib, x.2.2, z.2.2, sub_self]⟩

open Classical in
/-- The lottery `z + d` (and `z` itself if this is not a lottery). -/
noncomputable def shiftBy (z : Lottery Y) (d : zeroSum Y) : Lottery Y :=
  if h : ∀ i, 0 ≤ z.1 i + d.1 i then
    ⟨fun i => z.1 i + d.1 i, h, by
      rw [Finset.sum_add_distrib, z.2.2, show ∑ i, d.1 i = 0 from d.2, add_zero]⟩
  else z

theorem shiftBy_apply {z : Lottery Y} {d : zeroSum Y} (h : ∀ i, 0 ≤ z.1 i + d.1 i) (i : Y) :
    (shiftBy z d).1 i = z.1 i + d.1 i := by
  simp only [shiftBy, h, implies_true, ↓reduceDIte]

theorem displacement_shiftBy {z : Lottery Y} {d : zeroSum Y} (h : ∀ i, 0 ≤ z.1 i + d.1 i) :
    displacement z (shiftBy z d) = d := by
  apply Subtype.ext
  funext i
  change (shiftBy z d).1 i - z.1 i = d.1 i
  rw [shiftBy_apply h]
  ring

theorem displacement_injective (z : Lottery Y) : Function.Injective (displacement z) := by
  intro x y h
  apply Subtype.ext
  funext i
  have h1 : x.1 i - z.1 i = y.1 i - z.1 i := congrFun (congrArg Subtype.val h) i
  linarith

/-- The scale `s` is small enough for the finite set `D`: `z + s d` is a lottery for `d ∈ D`. -/
def FitsAt (z : Lottery Y) (s : ℝ) (D : Finset (zeroSum Y)) : Prop :=
  0 < s ∧ ∀ d ∈ D, ∀ i, 0 ≤ z.1 i + (s • d).1 i

theorem exists_fitsAt {z : Lottery Y} (hz : ∀ i, 0 < z.1 i) (D : Finset (zeroSum Y)) :
    ∃ s, FitsAt z s D := by
  have h : ∀ d ∈ D, ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ i, 0 ≤ z.1 i + (s • d).1 i := by
    intro d _
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous fun s : ℝ => z.1 i + s * d.1 i := by fun_prop
    have h2 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [zero_mul, add_zero] at h2
    exact (h2.eventually_const_lt (hz i)).mono fun s h => h.le
  have hpos : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < s := self_mem_nhdsWithin
  obtain ⟨s, h1, h2⟩ := (hpos.and ((Filter.eventually_all_finset D).2 h)).exists
  exact ⟨s, h1, h2⟩

theorem FitsAt.mono {z : Lottery Y} {s r : ℝ} {D : Finset (zeroSum Y)} (h : FitsAt z s D)
    (hr : 0 < r) (hrs : r ≤ s) : FitsAt z r D := by
  refine ⟨hr, fun d hd i => ?_⟩
  have h1 : 0 ≤ z.1 i + s * d.1 i := h.2 d hd i
  change 0 ≤ z.1 i + r * d.1 i
  have h2 := z.2.1 i
  rcases le_or_gt 0 (d.1 i) with h3 | h3
  · exact add_nonneg h2 (mul_nonneg hr.le h3)
  · have := mul_le_mul_of_nonpos_right hrs h3.le
    linarith

open Classical in
/-- The choice probabilities of the copy `z + s D` of `D` in the simplex. -/
noncomputable def copyProb (C : ChoiceProbabilities (Lottery Y)) (z : Lottery Y) (s : ℝ)
    (D : Finset (zeroSum Y)) (d : zeroSum Y) : ℝ :=
  C.P (D.image fun d => shiftBy z (s • d)) (shiftBy z (s • d))

/-- Mixing the copies `z + s D` with a lottery `z + s y`. -/
theorem copyProb_mix {C : ChoiceProbabilities (Lottery Y)} (hC : LinearRule C) {z : Lottery Y}
    {s t : ℝ} (h0 : 0 < t) (h1 : t < 1) {D : Finset (zeroSum Y)} {y : zeroSum Y}
    (hD : FitsAt z s D) (hy : ∀ i, 0 ≤ z.1 i + (s • y).1 i) {E : Finset (zeroSum Y)}
    {r : ℝ} (g : zeroSum Y → zeroSum Y) (hg : ∀ d ∈ D, r • g d = (t * s) • d + ((1 - t) * s) • y)
    (hE : ∀ e, e ∈ E ↔ ∃ d ∈ D, g d = e) {d : zeroSum Y} (hd : d ∈ D) :
    copyProb C z r E (g d) = copyProb C z s D d := by
  classical
  let T : unitInterval := ⟨t, h0.le, h1.le⟩
  have key : ∀ d ∈ D, mix T (shiftBy z (s • d)) (shiftBy z (s • y)) = shiftBy z (r • g d) := by
    intro d hd
    have e : ∀ i, (r • g d).1 i = t * (s * d.1 i) + (1 - t) * (s * y.1 i) := by
      intro i
      rw [hg d hd]
      change t * s * d.1 i + (1 - t) * s * y.1 i = _
      ring
    have e1 : ∀ i, 0 ≤ z.1 i + s * d.1 i := hD.2 d hd
    have e2 : ∀ i, 0 ≤ z.1 i + s * y.1 i := hy
    have h3 : ∀ i, 0 ≤ z.1 i + (r • g d).1 i := by
      intro i
      rw [e]
      have := add_nonneg (mul_nonneg h0.le (e1 i)) (mul_nonneg (sub_pos.2 h1).le (e2 i))
      linarith
    apply Subtype.ext
    funext i
    rw [mix_apply, shiftBy_apply (hD.2 d hd), shiftBy_apply hy, shiftBy_apply h3, e]
    change t * (z.1 i + s * d.1 i) + (1 - t) * (z.1 i + s * y.1 i) = _
    ring
  have h2 := hC T h0 h1 (D.image fun d => shiftBy z (s • d)) _ (Finset.mem_image_of_mem _ hd)
    (shiftBy z (s • y))
  have h3 : mixSet T (D.image fun d => shiftBy z (s • d)) {shiftBy z (s • y)} =
      E.image fun e => shiftBy z (r • e) := by
    ext w
    rw [mem_mixSet]
    simp only [Finset.mem_image, Finset.mem_singleton, exists_eq_left, exists_exists_and_eq_and]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨g d, (hE _).2 ⟨d, hd, rfl⟩, (key d hd).symm⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨d, hd, rfl⟩ := (hE e).1 he
      exact ⟨d, hd, key d hd⟩
  rw [h3, key d hd] at h2
  exact h2

/-- The probabilities of the copies of `D` do not depend on the scale. -/
theorem copyProb_eq {C : ChoiceProbabilities (Lottery Y)} (hC : LinearRule C) {z : Lottery Y}
    {s r : ℝ} {D : Finset (zeroSum Y)} (hs : FitsAt z s D) (hr : FitsAt z r D) {d : zeroSum Y}
    (hd : d ∈ D) : copyProb C z s D d = copyProb C z r D d := by
  have key : ∀ s r : ℝ, FitsAt z s D → 0 < r → r < s →
      copyProb C z r D d = copyProb C z s D d := by
    intro s r hs hr hrs
    have h0 : ∀ i, 0 ≤ z.1 i + (s • (0 : zeroSum Y)).1 i := fun i => by
      rw [smul_zero]
      change 0 ≤ z.1 i + 0
      rw [add_zero]
      exact z.2.1 i
    refine copyProb_mix hC (t := r / s) (div_pos hr hs.1) ((div_lt_one hs.1).2 hrs) (y := 0) hs
      h0 id (fun d _ => ?_) (fun e => by simp) hd
    rw [smul_zero, add_zero, div_mul_cancel₀ _ hs.1.ne', id]
  rcases lt_trichotomy s r with h | h | h
  · exact key r s hr hs.1 h
  · rw [h]
  · exact (key s r hs hr.1 h).symm

open Classical in
/-- **Extension of `P` from the simplex to the hyperplane** (p. 110). Let `z` be a lottery that
gives every prize positive probability, for example the barycentre. A linear system of choice
probabilities on the simplex has exactly one extension to a linear system on the finite subsets of
the `n`-dimensional space of vectors with coordinate sum zero, where a lottery `x` is identified
with `x - z`. -/
theorem claim_7_3_extension {C : ChoiceProbabilities (Lottery Y)} (hC : LinearRule C)
    {z : Lottery Y} (hz : ∀ i, 0 < z.1 i) :
    ∃! Q : ChoiceProbabilities (zeroSum Y), LinearVec Q ∧
      ∀ A : Finset (Lottery Y), ∀ x ∈ A,
        Q.P (A.image (displacement z)) (displacement z x) = C.P A x := by
  choose s hs using exists_fitsAt hz
  have hinj : ∀ (D : Finset (zeroSum Y)) (r : ℝ), FitsAt z r D →
      Set.InjOn (fun d => shiftBy z (r • d)) D := by
    intro D r hr d hd e he h
    have h1 := congrArg (displacement z) h
    rw [displacement_shiftBy (hr.2 d hd), displacement_shiftBy (hr.2 e he)] at h1
    exact smul_right_injective _ hr.1.ne' h1
  let Q : ChoiceProbabilities (zeroSum Y) :=
    { P := fun D d => if d ∈ D then copyProb C z (s D) D d else 0
      nonneg := fun D d => by
        split_ifs
        · exact C.nonneg _ _
        · exact le_rfl
      eq_zero := fun D d hd => by simp [hd]
      sum_eq_one := fun D hD => by
        have e : ∀ d ∈ D, (if d ∈ D then copyProb C z (s D) D d else 0) =
            C.P (D.image fun d => shiftBy z (s D • d)) (shiftBy z (s D • d)) :=
          fun d hd => ite_eq_left hd
        rw [Finset.sum_congr rfl e,
          ← Finset.sum_image (f := C.P (D.image fun d => shiftBy z (s D • d))) (hinj D _ (hs D))]
        exact C.sum_eq_one _ (hD.image _) }
  have hQ : ∀ (D : Finset (zeroSum Y)) (r : ℝ), FitsAt z r D → ∀ d ∈ D,
      Q.P D d = copyProb C z r D d := by
    intro D r hr d hd
    change (if d ∈ D then copyProb C z (s D) D d else 0) = _
    rw [ite_eq_left hd]
    exact copyProb_eq hC (hs D) hr hd
  refine ⟨Q, ⟨?_, ?_⟩, ?_⟩
  · intro t h0 h1 A x hx y
    have hA' := hs (insert y A)
    set r := s (insert y A) with hr
    have hA : FitsAt z r A := ⟨hA'.1, fun d hd => hA'.2 d (Finset.mem_insert_of_mem hd)⟩
    have hy := hA'.2 y (Finset.mem_insert_self _ _)
    have hfit : FitsAt z r (A.image fun a => t • a + (1 - t) • y) := by
      refine ⟨hA'.1, fun e he i => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
      have e1 : 0 ≤ z.1 i + r * a.1 i := hA.2 a ha i
      have e2 : 0 ≤ z.1 i + r * y.1 i := hy i
      change 0 ≤ z.1 i + r * (t * a.1 i + (1 - t) * y.1 i)
      have := add_nonneg (mul_nonneg h0.le e1) (mul_nonneg (sub_pos.2 h1).le e2)
      linarith
    rw [hQ _ r hfit _ (Finset.mem_image_of_mem _ hx), hQ A r hA x hx]
    refine copyProb_mix hC h0 h1 hA hy (fun a => t • a + (1 - t) • y) (fun d _ => ?_)
      (fun e => by simp) hx
    module
  · intro A x hx
    have hfit : FitsAt z 1 (A.image (displacement z)) := by
      refine ⟨one_pos, fun e he i => ?_⟩
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 he
      rw [one_smul]
      change 0 ≤ z.1 i + (a.1 i - z.1 i)
      linarith [a.2.1 i]
    have e : ∀ a : Lottery Y, shiftBy z ((1 : ℝ) • displacement z a) = a := by
      intro a
      apply displacement_injective z
      rw [displacement_shiftBy, one_smul]
      intro i
      rw [one_smul]
      change 0 ≤ z.1 i + (a.1 i - z.1 i)
      linarith [a.2.1 i]
    rw [hQ _ 1 hfit _ (Finset.mem_image_of_mem _ hx), copyProb, Finset.image_image, e]
    simp only [Function.comp_def, e, Finset.image_id']
  · rintro Q' ⟨hL, hE⟩
    have hP : Q'.P = Q.P := by
      funext D d
      by_cases hd : d ∈ D
      · have hr := hs D
        rw [hQ D _ hr d hd, copyProb, ← hE _ _ (Finset.mem_image_of_mem _ hd), Finset.image_image,
          displacement_shiftBy (hr.2 d hd)]
        have e : D.image (displacement z ∘ fun d => shiftBy z (s D • d)) =
            D.image fun d => s D • d :=
          Finset.image_congr fun d hd => displacement_shiftBy (hr.2 d hd)
        rw [e]
        exact (((claim_7_3_linear_iff Q').1 hL).2 D d hd _ hr.1).symm
      · rw [Q'.eq_zero D d hd, Q.eq_zero D d hd]
    cases Q'
    cases hQe : Q
    rw [hQe] at hP
    simp only at hP
    subst hP
    rfl

/-! ### Extremeness is needed for `μ` to be well defined -/

/-- The uniform rule: every element of the choice set has the same probability. -/
noncomputable def uniformRule (X : Type*) : ChoiceProbabilities X where
  P A x := open Classical in if x ∈ A then 1 / (A.card : ℝ) else 0
  nonneg A x := by split_ifs <;> positivity
  eq_zero A x hx := by simp [hx]
  sum_eq_one A hA := by
    have h : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
    rw [Finset.sum_congr rfl fun x hx => ite_eq_left hx, Finset.sum_const, nsmul_eq_mul,
      mul_one_div_cancel h]

/-- **Monotonicity and linearity alone do not make `μ` well defined** (pp. 110-111). The book
derives `P_A(x) = P_B(y)` from `N(A, x) = N(B, y)`, citing only monotonicity and linearity. The
uniform rule on lotteries over two prizes has both properties, but the probability changes when the
midpoint of the choice set is added, which leaves the cone unchanged. With extremeness the claim is
true: `claim_7_3_wellDefined`. -/
theorem claim_7_3_wellDefined_needs_extreme : ∃ C : ChoiceProbabilities (Lottery (Fin 2)),
    C.Regular ∧ LinearRule C ∧ ∃ A B : Finset (Lottery (Fin 2)), ∃ x ∈ A, ∃ y ∈ B,
      optSet A x = optSet B y ∧ C.P A x ≠ C.P B y := by
  classical
  refine ⟨uniformRule _, fun A B hAB x hx => ?_, fun t h0 h1 A x hx y => ?_, ?_⟩
  · have hB := hAB hx
    simp only [uniformRule, hx, hB, ↓reduceIte]
    have : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.2 ⟨x, hx⟩
    exact one_div_le_one_div_of_le this (by exact_mod_cast Finset.card_le_card hAB)
  · have hm := mix_mem_mixSet t hx (Finset.mem_singleton_self y)
    have hcard : (mixSet t A {y}).card = A.card := by
      have e : mixSet t A {y} = A.image fun a => mix t a y := by
        ext w
        rw [mem_mixSet]
        simp
      rw [e]
      exact Finset.card_image_of_injective _ fun a b h => mix_right_cancel h0 h
    simp only [uniformRule, hx, hm, ↓reduceIte, hcard]
  · let a : Lottery (Fin 2) := ⟨![1, 0], by
      intro i
      fin_cases i <;> simp, by simp⟩
    let b : Lottery (Fin 2) := ⟨![0, 1], by
      intro i
      fin_cases i <;> simp, by simp⟩
    have hab : a ≠ b := fun h => by
      have : a.1 0 = b.1 0 := by rw [h]
      change (1 : ℝ) = 0 at this
      norm_num at this
    let c : Lottery (Fin 2) := mix half a b
    have hac : a ≠ c := fun h => by
      have h1 : mix half a a = mix half a b := by
        rw [← show c = mix half a b from rfl, ← h]
        apply Subtype.ext
        funext i
        rw [mix_apply]
        ring
      exact hab (mix_left_cancel half_lt_one' h1)
    have hbc : b ≠ c := fun h => by
      have h1 : mix half b b = mix half a b := by
        rw [← show c = mix half a b from rfl, ← h]
        apply Subtype.ext
        funext i
        rw [mix_apply]
        ring
      exact hab (mix_right_cancel half_pos' h1).symm
    refine ⟨{a, b}, {a, b, c}, a, by simp, a, by simp, ?_, ?_⟩
    · ext u
      simp only [optSet, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq, le_refl, true_and]
      refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
      rw [mix_dot]
      have := mul_le_mul_of_nonneg_left h (sub_pos.2 half_lt_one').le
      linarith
    · have h1 : ({a, b} : Finset (Lottery (Fin 2))).card = 2 := Finset.card_pair hab
      have h2 : ({a, b, c} : Finset (Lottery (Fin 2))).card = 3 :=
        Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
      have m1 : a ∈ ({a, b} : Finset (Lottery (Fin 2))) := by simp
      have m2 : a ∈ ({a, b, c} : Finset (Lottery (Fin 2))) := by simp
      simp only [uniformRule, m1, m2, ↓reduceIte, h1, h2]
      norm_num

end CE.StochasticChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Random expected utility with a countably additive probability

Chambers and Echenique, *Revealed Preference Theory*, Section 7.3 (pp. 109-112). Theorem 7.9 is
false for countably additive probabilities. It becomes true if mixture continuity is replaced by a
stronger property: the measure `P_A` is weakly continuous in the finite set `A`, for the Hausdorff
distance (`SetContinuous`). The main result is `theorem_7_9_countably_additive`.

*Necessity.* If the finite sets `B k` converge to `A`, then for every utility vector with a unique
maximizer in `A` and in each `B k` the maximizers converge; use dominated convergence.

*Sufficiency.* Continuity gives, for every set `S` of the algebra, a closed set `T` of the algebra
that is contained in `S` up to the constant utility vectors and has almost the same probability.
Utility vectors can be normalized to a compact set, so a decreasing sequence of sets of the algebra
with empty intersection has probabilities converging to zero, and the finitely additive probability
of Theorem 7.9 extends to a measure by Carathéodory's theorem.
-/

namespace CE.StochasticChoice

variable {Y : Type*} [Fintype Y]

/-- The Borel measure `P_A` is weakly **continuous in the choice set** `A`: if the finite set `B` is
close to `A` in the Hausdorff distance, then the expected value of a continuous function under
`P_B` is close to the one under `P_A`. -/
def SetContinuous (C : ChoiceProbabilities (Lottery Y)) : Prop :=
  ∀ A : Finset (Lottery Y), A.Nonempty → ∀ f : Lottery Y → ℝ, Continuous f → ∀ ε > 0, ∃ δ > 0,
    ∀ B : Finset (Lottery Y), B.Nonempty → (∀ a ∈ A, ∃ b ∈ B, dist a b < δ) →
      (∀ b ∈ B, ∃ a ∈ A, dist a b < δ) → |expect C B f - expect C A f| < ε

/-- Continuity in the choice set implies mixture continuity. -/
theorem SetContinuous.mixtureContinuous {C : ChoiceProbabilities (Lottery Y)}
    (h : SetContinuous C) : MixtureContinuous C := by
  intro A B hA hB f hf
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := h _ (mixSet_nonempty t hA hB) f hf ε hε
  have h1 : ∀ᶠ s in nhds t, ∀ a ∈ A, ∀ b ∈ B, dist (mix s a b) (mix t a b) < δ :=
    (Filter.eventually_all_finset A).2 fun a _ => (Filter.eventually_all_finset B).2 fun b _ =>
      (Metric.tendsto_nhds.1 ((continuous_mix a b).tendsto t)) δ hδ
  refine h1.mono fun s hs => ?_
  rw [Real.dist_eq]
  refine hd _ (mixSet_nonempty s hA hB) (fun z hz => ?_) fun z hz => ?_
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_mixSet.1 hz
    exact ⟨_, mix_mem_mixSet s ha hb, by rw [dist_comm]; exact hs a ha b hb⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_mixSet.1 hz
    exact ⟨_, mix_mem_mixSet t ha hb, by rw [dist_comm]; exact hs a ha b hb⟩

/-! ### Necessity -/

theorem abs_dot_sub_le (u : Y → ℝ) (x y : Lottery Y) :
    |u ⬝ᵥ x.1 - u ⬝ᵥ y.1| ≤ (∑ i, |u i|) * dist x y := by
  rw [← dotProduct_sub, dotProduct, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : dist (x.1 i) (y.1 i) ≤ dist x.1 y.1 := dist_le_pi_dist x.1 y.1 i
  rwa [Real.dist_eq] at h1

/-- The maximizers of a utility vector converge if the choice sets converge. -/
theorem tendsto_maximizer {A : Finset (Lottery Y)} {B : ℕ → Finset (Lottery Y)} {δ : ℕ → ℝ}
    (hδ : Filter.Tendsto δ Filter.atTop (nhds 0)) (h1 : ∀ k, ∀ a ∈ A, ∃ b ∈ B k, dist a b < δ k)
    (h2 : ∀ k, ∀ b ∈ B k, ∃ a ∈ A, dist a b < δ k) {u : Y → ℝ} {x : Lottery Y} (hx : x ∈ A)
    (hu : u ∈ cell A x) {b : ℕ → Lottery Y} (hb : ∀ k, b k ∈ B k)
    (hmax : ∀ k, u ∈ optSet (B k) (b k)) : Filter.Tendsto b Filter.atTop (nhds x) := by
  set L : ℝ := ∑ i, |u i| with hL
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h3 : ∀ᶠ k in Filter.atTop, ∀ a ∈ A, a ≠ x → 2 * L * δ k < u ⬝ᵥ x.1 - u ⬝ᵥ a.1 := by
    refine (Filter.eventually_all_finset A).2 fun a ha => ?_
    by_cases hax : a = x
    · exact Filter.Eventually.of_forall fun k h => (h hax).elim
    · have h4 := hδ.const_mul (2 * L)
      rw [mul_zero] at h4
      exact (h4.eventually_lt_const (sub_pos.2 (hu a ha hax))).mono fun k h _ => h
  have h5 : ∀ᶠ k in Filter.atTop, dist (b k) x ≤ δ k := by
    refine h3.mono fun k hk => ?_
    obtain ⟨a, ha, hab⟩ := h2 k (b k) (hb k)
    obtain ⟨b', hb', hxb⟩ := h1 k x hx
    have e1 := (abs_le.1 (abs_dot_sub_le u x b')).2
    have e2 := (abs_le.1 (abs_dot_sub_le u a (b k))).1
    have e3 := hmax k b' hb'
    have e4 := mul_le_mul_of_nonneg_left hxb.le hL0
    have e5 := mul_le_mul_of_nonneg_left hab.le hL0
    have hax : a = x := by
      by_contra hne
      have := hk a ha hne
      linarith
    rw [← hax, dist_comm]
    exact hab.le
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun k => dist_nonneg) h5 hδ

/-- Expected values converge along converging choice sets, if the choice probabilities come from a
random utility vector `U` with almost surely unique maximizers. -/
theorem tendsto_expect_of_random {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {C : ChoiceProbabilities (Lottery Y)}
    {U : Ω → Y → ℝ} (hU : ∀ S ∈ optAlgebra Y, MeasurableSet (U ⁻¹' S))
    (heq : ∀ A : Finset (Lottery Y), ∀ x ∈ A, C.P A x = μ.real (U ⁻¹' cell A x))
    (hae : ∀ A : Finset (Lottery Y), A.Nonempty → ∀ᵐ ω ∂μ, U ω ∈ uniqueMax A)
    {A : Finset (Lottery Y)} (hA : A.Nonempty) {B : ℕ → Finset (Lottery Y)}
    (hB : ∀ k, (B k).Nonempty) {δ : ℕ → ℝ} (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (h1 : ∀ k, ∀ a ∈ A, ∃ b ∈ B k, dist a b < δ k)
    (h2 : ∀ k, ∀ b ∈ B k, ∃ a ∈ A, dist a b < δ k) {f : Lottery Y → ℝ} (hf : Continuous f) :
    Filter.Tendsto (fun k => expect C (B k) f) Filter.atTop (nhds (expect C A f)) := by
  classical
  have := compactSpace_lottery Y
  let F : Finset (Lottery Y) → Ω → ℝ := fun D ω =>
    ∑ x ∈ D, (U ⁻¹' cell D x).indicator (fun _ => f x) ω
  have hmeas : ∀ (D : Finset (Lottery Y)) (x : Lottery Y), MeasurableSet (U ⁻¹' cell D x) :=
    fun D x => hU _ (cell_mem D x)
  have hint : ∀ D : Finset (Lottery Y), ∫ ω, F D ω ∂μ = expect C D f := by
    intro D
    rw [MeasureTheory.integral_finsetSum _ fun x _ =>
      (MeasureTheory.integrable_const (f x)).indicator (hmeas D x), expect]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [MeasureTheory.integral_indicator_const _ (hmeas D x), heq D x hx, smul_eq_mul]
  have hval : ∀ (D : Finset (Lottery Y)) (x : Lottery Y), x ∈ D → ∀ ω, U ω ∈ cell D x →
      F D ω = f x := by
    intro D x hx ω hω
    refine (Finset.sum_eq_single_of_mem x hx fun y hy hne => ?_).trans
      (Set.indicator_of_mem (s := U ⁻¹' cell D x) hω _)
    exact Set.indicator_of_notMem (s := U ⁻¹' cell D y)
      (fun h => Set.disjoint_left.1 (cells_disjoint hy hx hne) h hω) _
  have huniq : ∀ (D : Finset (Lottery Y)) (u : Y → ℝ), u ∈ uniqueMax D →
      ∃ x ∈ D, u ∈ cell D x := by
    intro D u hu
    rw [uniqueMax_eq] at hu
    simpa using hu
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  simp only [← hint]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => K) (fun k => ?_)
    (MeasureTheory.integrable_const K) (fun k => ?_) ?_
  · exact (Finset.measurable_fun_sum _ fun x _ =>
      measurable_const.indicator (hmeas (B k) x)).aestronglyMeasurable
  · refine (hae _ (hB k)).mono fun ω hω => ?_
    obtain ⟨x, hx, hc⟩ := huniq _ _ hω
    rw [hval _ x hx ω hc]
    exact hK x (Set.mem_univ x)
  · filter_upwards [hae A hA, MeasureTheory.ae_all_iff.2 fun k => hae _ (hB k)] with ω h3 h4
    obtain ⟨x, hx, hc⟩ := huniq _ _ h3
    choose b hb hbc using fun k => huniq _ _ (h4 k)
    rw [hval _ x hx ω hc]
    have h5 := tendsto_maximizer hδ h1 h2 hx hc hb fun k => cell_subset_optSet _ _ (hbc k)
    exact ((hf.tendsto x).comp h5).congr fun k => (hval _ (b k) (hb k) ω (hbc k)).symm

/-- A system rationalized by a countably additive regular probability is continuous in the choice
set. -/
theorem CountablyRationalizes.setContinuous {C : ChoiceProbabilities (Lottery Y)}
    {μ : OptMeasure Y} (h : CountablyRationalizes C μ) : SetContinuous C := by
  intro A hA f hf ε hε
  by_contra hn
  push Not at hn
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose B hB h1 h2 h3 using fun k : ℕ => hn (1 / ((k : ℝ) + 1)) (hpos k)
  have hprob : @MeasureTheory.IsProbabilityMeasure _ (optSigma Y) μ :=
    @MeasureTheory.IsProbabilityMeasure.mk _ (optSigma Y) μ h.prob
  have h4 := @tendsto_expect_of_random Y _ (Y → ℝ) (optSigma Y) μ hprob C id
    (fun S hS => measurable_of_optAlgebra hS) (fun A x hx => (h.finAdd.cell_eq hx).symm)
    (fun A hA => (@MeasureTheory.prob_compl_eq_zero_iff _ (optSigma Y) μ _ hprob
      (measurable_of_optAlgebra (uniqueMax_mem A))).2 (h.regular A hA)) A hA B hB _
    tendsto_one_div_add_atTop_nhds_zero_nat h1 h2 f hf
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.1 h4) ε hε).exists
  rw [Real.dist_eq] at hk
  exact absurd hk (not_lt.2 (h3 k))

/-! ### Sufficiency -/

theorem IsFinAddProb.biUnion_le {Ω : Type*} {𝒜 : Set (Set Ω)} {m : Set Ω → ℝ}
    (h : IsFinAddProb 𝒜 m) (h𝒜 : MeasureTheory.IsSetAlgebra 𝒜) {ι : Type*} (s : Finset ι)
    (f : ι → Set Ω) (hf : ∀ i ∈ s, f i ∈ 𝒜) : m (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.empty h𝒜]
  | insert a s ha ih =>
    have ha' := hf a (Finset.mem_insert_self _ _)
    have hs' : ∀ i ∈ s, f i ∈ 𝒜 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hT := h𝒜.biUnion_mem s hs'
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← Set.union_sdiff_self,
      h.add _ ha' _ (h𝒜.sdiff_mem hT ha') Set.disjoint_sdiff_right]
    have := h.mono h𝒜 (h𝒜.sdiff_mem hT ha') hT Set.sdiff_subset
    linarith [ih hs']

open Classical in
/-- The lottery that gives prize `i` for sure. -/
noncomputable def sureLottery (i : Y) : Lottery Y :=
  ⟨Pi.single i 1, fun j => by by_cases h : j = i <;> simp [h], by simp⟩

theorem sureLottery_dot (u : Y → ℝ) (i : Y) : u ⬝ᵥ (sureLottery i).1 = u i := by
  classical
  simp [sureLottery]

/-- The constant utility vectors: indifference between all lotteries. -/
def constVec (Y : Type*) : Set (Y → ℝ) := {u | ∀ i j, u i = u j}

/-- With two or more prizes, a set of constant utility vectors has probability zero. -/
theorem FinAddRationalizes.const_null [Nontrivial Y] {C : ChoiceProbabilities (Lottery Y)}
    {m : Set (Y → ℝ) → ℝ} (h : FinAddRationalizes C m) {S : Set (Y → ℝ)} (hS : S ∈ optAlgebra Y)
    (hc : S ⊆ constVec Y) : m S = 0 := by
  classical
  have hal := isSetAlgebra_optAlgebra Y
  obtain ⟨i, j, hij⟩ := exists_pair_ne Y
  have hne : sureLottery i ≠ sureLottery j := by
    intro e
    have h1 : (sureLottery i).1 i = (sureLottery j).1 i := by rw [e]
    simp only [sureLottery, Pi.single_eq_same, Pi.single_eq_of_ne hij] at h1
    exact one_ne_zero h1
  let A : Finset (Lottery Y) := {sureLottery i, sureLottery j}
  have h1 : S ⊆ (uniqueMax A)ᶜ := by
    rintro u hu ⟨x, -, hx⟩
    have key : ∀ y ∈ A, y = x := by
      intro y hy
      refine hx y ⟨hy, fun z hz => ?_⟩
      have hd : ∀ w ∈ A, u ⬝ᵥ w.1 = u i := by
        intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact sureLottery_dot u i
        · rw [Finset.mem_singleton.1 hw, sureLottery_dot]
          exact hc hu j i
      rw [hd z hz, hd y hy]
    exact hne ((key _ (by simp [A])).trans (key _ (by simp [A])).symm)
  have h2 := h.prob.mono hal hS (hal.compl_mem (uniqueMax_mem A)) h1
  rw [h.prob.compl hal (uniqueMax_mem A), h.regular A ⟨sureLottery i, by simp [A]⟩, sub_self] at h2
  exact le_antisymm h2 (h.prob.nonneg S hS)

/-- If prize probabilities in `z` are positive, a nonconstant utility vector prefers some sure prize
to `z`. -/
theorem exists_sure_gt {z : Lottery Y} (hz : ∀ i, 0 < z.1 i) {u : Y → ℝ} (hu : u ∉ constVec Y) :
    ∃ i, u ⬝ᵥ z.1 < u i := by
  by_contra hn
  push Not at hn
  have h1 : ∑ i, z.1 i * (u ⬝ᵥ z.1 - u i) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, z.2.2, one_mul]
    rw [dotProduct_comm, dotProduct, sub_self]
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (hz i).le (sub_nonneg.2 (hn i))).1 h1
  have h3 : ∀ i, u i = u ⬝ᵥ z.1 := fun i => by
    have := (mul_eq_zero.1 (h2 i (Finset.mem_univ i))).resolve_left (hz i).ne'
    linarith
  exact hu fun i j => by rw [h3 i, h3 j]

theorem isClosed_optSet (A : Finset (Lottery Y)) (x : Lottery Y) : IsClosed (optSet A x) := by
  have e : optSet A x = ⋂ y ∈ A, {u | u ⬝ᵥ y.1 ≤ u ⬝ᵥ x.1} := by
    ext u
    simp [optSet]
  rw [e]
  refine isClosed_biInter fun y _ => isClosed_le ?_ ?_ <;>
  · unfold dotProduct
    fun_prop

/-- The weights `1 / (k + 2)` in the unit interval. -/
noncomputable def smallWeight (k : ℕ) : unitInterval :=
  ⟨1 / ((k : ℝ) + 2), by positivity, by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith⟩

theorem tendsto_smallWeight : Filter.Tendsto smallWeight Filter.atTop (nhds 0) := by
  rw [tendsto_subtype_rng]
  have h1 : Filter.Tendsto (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine h1.congr fun k => ?_
  change _ = 1 / ((k : ℝ) + 2)
  push_cast
  ring_nf

/-- **Inner approximation of a cell** by a closed set of the algebra. -/
theorem exists_closed_inner_cell [Nontrivial Y] {C : ChoiceProbabilities (Lottery Y)}
    {m : Set (Y → ℝ) → ℝ} (h : FinAddRationalizes C m) (hs : SetContinuous C)
    {B : Finset (Lottery Y)} {x : Lottery Y} (hx : x ∈ B) {η : ℝ} (hη : 0 < η) :
    ∃ T ∈ optAlgebra Y, IsClosed T ∧ T \ constVec Y ⊆ cell B x ∧ m (cell B x \ T) ≤ η := by
  classical
  have hal := isSetAlgebra_optAlgebra Y
  obtain ⟨z, t0, h0, h1, hz⟩ := exists_mix_eq_bary (Y := Y)
  let t : unitInterval := ⟨t0, h0.le, h1.le⟩
  have hzpos : ∀ i, 0 < z.1 i := by
    intro i
    obtain ⟨w, hw⟩ := hz t le_rfl (sureLottery i)
    rw [← hw, mix_apply]
    have e : (sureLottery i).1 i = 1 := by simp [sureLottery]
    have := mul_nonneg (sub_pos.2 h1).le (w.2.1 i)
    rw [e, mul_one]
    exact add_pos_of_pos_of_nonneg h0 this
  obtain ⟨w, hw⟩ := hz t le_rfl x
  set E : Finset (Lottery Y) := mixSet t B {w} with hE
  have hzE : z ∈ E := hw ▸ mix_mem_mixSet t hx (Finset.mem_singleton_self w)
  have hPE : C.P E z = C.P B x := by
    have := h.linear t h0 h1 B x hx w
    rwa [hw] at this
  obtain ⟨g, hg, hgz, hg0⟩ := exists_separating E z
  let f : Lottery Y → ℝ := fun y => |g y|
  have hf : Continuous f := hg.abs
  have hfz : f z = 1 := by simp [f, hgz]
  have hf0 : ∀ a ∈ E, a ≠ z → f a = 0 := fun a ha hne => by simp [f, hg0 a ha hne]
  -- the perturbed decision problems
  let D : unitInterval → Finset (Lottery Y) := fun r =>
    insert z (((E.erase z) ×ˢ (Finset.univ : Finset Y)).image fun p => mix r (sureLottery p.2) p.1)
  obtain ⟨δ, hδ, hclose⟩ := hs E ⟨z, hzE⟩ f hf (η / 2) (by positivity)
  have e1 : ∀ᶠ r in nhds (0 : unitInterval), ∀ e ∈ E, ∀ i ∈ (Finset.univ : Finset Y),
      dist (mix r (sureLottery i) e) e < δ := by
    refine (Filter.eventually_all_finset E).2 fun e _ => (Filter.eventually_all_finset _).2
      fun i _ => ?_
    have h2 := (continuous_mix (sureLottery i) e).tendsto 0
    rw [mix_zero] at h2
    exact Metric.tendsto_nhds.1 h2 δ hδ
  have e2 : ∀ᶠ r in nhds (0 : unitInterval), ∀ e ∈ E.erase z, ∀ i ∈ (Finset.univ : Finset Y),
      f (mix r (sureLottery i) e) < η / 2 := by
    refine (Filter.eventually_all_finset _).2 fun e he => (Filter.eventually_all_finset _).2
      fun i _ => ?_
    have h2 := (hf.comp (continuous_mix (sureLottery i) e)).tendsto 0
    simp only [Function.comp_apply, mix_zero] at h2
    rw [hf0 e (Finset.mem_of_mem_erase he) (Finset.ne_of_mem_erase he)] at h2
    exact h2.eventually_lt_const (by positivity)
  obtain ⟨k, hk1, hk2⟩ := (tendsto_smallWeight.eventually (e1.and e2)).exists
  set r := smallWeight k with hr
  have hr0 : 0 < (r : ℝ) := by
    change 0 < 1 / ((k : ℝ) + 2)
    positivity
  have hr1 : (r : ℝ) < 1 := by
    change 1 / ((k : ℝ) + 2) < 1
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hzD : z ∈ D r := Finset.mem_insert_self _ _
  have hDmem : ∀ e ∈ E.erase z, ∀ i, mix r (sureLottery i) e ∈ D r := fun e he i =>
    Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(e, i), by simpa using he, rfl⟩)
  have hDcases : ∀ y ∈ D r, y = z ∨ ∃ e ∈ E.erase z, ∃ i, mix r (sureLottery i) e = y := by
    intro y hy
    rcases Finset.mem_insert.1 hy with hy | hy
    · exact Or.inl hy
    · obtain ⟨⟨e, i⟩, hp, rfl⟩ := Finset.mem_image.1 hy
      exact Or.inr ⟨e, (Finset.mem_product.1 hp).1, i, rfl⟩
  obtain ⟨i0, -⟩ := exists_pair_ne Y
  have h3 := hclose (D r) ⟨z, hzD⟩ (fun e he => by
      by_cases hez : e = z
      · exact ⟨z, hzD, by rw [hez, dist_self]; exact hδ⟩
      · exact ⟨_, hDmem e (Finset.mem_erase.2 ⟨hez, he⟩) i0, by
          rw [dist_comm]; exact hk1 e he i0 (Finset.mem_univ _)⟩) fun y hy => by
      rcases hDcases y hy with rfl | ⟨e, he, i, rfl⟩
      · exact ⟨y, hzE, by rw [dist_self]; exact hδ⟩
      · exact ⟨e, Finset.mem_of_mem_erase he, by
          rw [dist_comm]; exact hk1 e (Finset.mem_of_mem_erase he) i (Finset.mem_univ _)⟩
  have h4 : expect C E f = C.P B x := by
    rw [expect, Finset.sum_eq_single_of_mem z hzE fun y hy hne => by rw [hf0 y hy hne, mul_zero],
      hfz, mul_one, hPE]
  have h5 : expect C (D r) f ≤ C.P (D r) z + η / 2 := by
    rw [expect, ← Finset.add_sum_erase _ _ hzD, hfz, mul_one]
    have h6 : ∑ y ∈ (D r).erase z, C.P (D r) y * f y ≤
        ∑ y ∈ (D r).erase z, C.P (D r) y * (η / 2) := by
      refine Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (C.nonneg _ _)
      rcases hDcases y (Finset.mem_of_mem_erase hy) with e | ⟨e, he, i, rfl⟩
      · exact (Finset.ne_of_mem_erase hy e).elim
      · exact (hk2 e he i (Finset.mem_univ _)).le
    have h7 := Finset.add_sum_erase (D r) (C.P (D r)) hzD
    rw [C.sum_eq_one _ ⟨z, hzD⟩] at h7
    rw [← Finset.sum_mul] at h6
    have h8 : ∑ y ∈ (D r).erase z, C.P (D r) y ≤ 1 := by linarith [C.nonneg (D r) z]
    have h9 := mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ η / 2)
    linarith
  have h6 : C.P B x - η ≤ m (optSet (D r) z) := by
    rw [← h.eq _ _ hzD]
    have := (abs_lt.1 h3).1
    linarith
  have hT := optSet_mem hzD
  have hsub : optSet (D r) z \ constVec Y ⊆ cell B x := by
    rintro u ⟨hu, hnc⟩ b hb hne
    obtain ⟨i, hi⟩ := exists_sure_gt hzpos hnc
    have hbz : mix t b w ≠ z := fun e => hne (mix_right_cancel h0 (e.trans hw.symm))
    have h7 := hu _ (hDmem _ (Finset.mem_erase.2
      ⟨hbz, mix_mem_mixSet t hb (Finset.mem_singleton_self w)⟩) i)
    rw [mix_dot, sureLottery_dot] at h7
    have h8 := mul_lt_mul_of_pos_left hi hr0
    have h9 : (1 - (r : ℝ)) * (u ⬝ᵥ (mix t b w).1) < (1 - r) * (u ⬝ᵥ z.1) := by linarith
    have h10 := lt_of_mul_lt_mul_left h9 (sub_pos.2 hr1).le
    rw [← hw, mix_dot, mix_dot] at h10
    exact lt_of_mul_lt_mul_left (by linarith) h0.le
  refine ⟨optSet (D r) z, hT, isClosed_optSet _ _, hsub, ?_⟩
  have h7 := h.prob.inter_add_diff hal (cell_mem B x) hT
  have h8 := h.prob.inter_add_diff hal hT (cell_mem B x)
  have h9 : m (optSet (D r) z \ cell B x) = 0 :=
    h.const_null (hal.sdiff_mem hT (cell_mem B x)) fun u hu => by
      by_contra hnc
      exact hu.2 (hsub ⟨hu.1, hnc⟩)
  rw [Set.inter_comm] at h8
  rw [h.cell_eq hx] at h7
  linarith

/-- **Inner approximation** of the sets of the algebra by closed sets of the algebra. -/
theorem exists_closed_inner [Nontrivial Y] {C : ChoiceProbabilities (Lottery Y)}
    {m : Set (Y → ℝ) → ℝ} (h : FinAddRationalizes C m) (hs : SetContinuous C) {S : Set (Y → ℝ)}
    (hS : S ∈ optAlgebra Y) {η : ℝ} (hη : 0 < η) :
    ∃ T ∈ optAlgebra Y, IsClosed T ∧ T \ constVec Y ⊆ S ∧ m (S \ T) ≤ η := by
  classical
  have hal := isSetAlgebra_optAlgebra Y
  obtain ⟨B, hB, hd⟩ := exists_decides hS
  have hcard : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  choose! T hT hcl hsub hm using fun (b : Lottery Y) (hb : b ∈ B) =>
    exists_closed_inner_cell h hs hb (div_pos hη hcard)
  let J := B.filter fun b => cell B b ⊆ S
  have hJ : ∀ b ∈ J, b ∈ B := fun b hb => (Finset.mem_filter.1 hb).1
  have hJT := hal.biUnion_mem J fun b hb => hT b (hJ b hb)
  refine ⟨⋃ b ∈ J, T b, hJT, ?_, ?_, ?_⟩
  · exact J.finite_toSet.isClosed_biUnion fun b hb => hcl b (hJ b hb)
  · rintro u ⟨hu, hnc⟩
    simp only [Set.mem_iUnion] at hu
    obtain ⟨b, hb, hu⟩ := hu
    exact (Finset.mem_filter.1 hb).2 (hsub b (hJ b hb) ⟨hu, hnc⟩)
  · have hU := uniqueMax_mem B
    have hD := hal.sdiff_mem hS hJT
    have hJ' : ∀ b ∈ J, cell B b \ T b ∈ optAlgebra Y := fun b hb =>
      hal.sdiff_mem (cell_mem B b) (hT b (hJ b hb))
    rw [← h.prob.inter_of_one hal hD hU (h.regular B hB)]
    have h1 : (S \ ⋃ b ∈ J, T b) ∩ uniqueMax B ⊆ ⋃ b ∈ J, (cell B b \ T b) := by
      rintro u ⟨⟨huS, huT⟩, huU⟩
      rw [uniqueMax_eq] at huU
      simp only [Set.mem_iUnion] at huU huT ⊢
      obtain ⟨b, hb, hu⟩ := huU
      have hbJ : b ∈ J := Finset.mem_filter.2
        ⟨hb, (hd b hb).resolve_right fun hdis => Set.disjoint_left.1 hdis hu huS⟩
      exact ⟨b, hbJ, hu, fun h' => huT ⟨b, hbJ, h'⟩⟩
    refine (h.prob.mono hal (hal.inter_mem hD hU) (hal.biUnion_mem J hJ') h1).trans ?_
    refine (h.prob.biUnion_le hal J _ hJ').trans ?_
    refine (Finset.sum_le_sum fun b hb => hm b (hJ b hb)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ hcard, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hη.le
    exact_mod_cast Finset.card_filter_le _ _

/-- The sets of the algebra are invariant under positive affine changes of the utility vector. -/
theorem optAlgebra_affine {S : Set (Y → ℝ)} (hS : S ∈ optAlgebra Y) {k : ℝ} (hk : 0 < k) (c : ℝ)
    (u : Y → ℝ) : (fun i => k * u i + c) ∈ S ↔ u ∈ S := by
  induction hS using MeasureTheory.generateSetAlgebra_induction with
  | base S hS =>
    obtain ⟨A, x, -, rfl⟩ := hS
    exact claim_7_3_scale_translation A x u hk c
  | empty => exact Iff.rfl
  | compl S _ ih => exact not_congr ih
  | union S T _ _ ihS ihT => exact or_congr ihS ihT

/-- Normalized utility vectors: values in `[0, 1]`, with `0` and `1` attained. -/
def normalizedVec (Y : Type*) : Set (Y → ℝ) :=
  Set.Icc 0 1 ∩ ({v | ∃ i, v i = 0} ∩ {v | ∃ i, v i = 1})

theorem isCompact_normalizedVec (Y : Type*) [Finite Y] : IsCompact (normalizedVec Y) := by
  have key : ∀ c : ℝ, IsClosed {v : Y → ℝ | ∃ i, v i = c} := by
    intro c
    simp only [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const
  exact isCompact_Icc.inter_right ((key 0).inter (key 1))

omit [Fintype Y] in
/-- Every nonconstant utility vector has a normalization. -/
theorem exists_normalized [Finite Y] {u : Y → ℝ} (hu : u ∉ constVec Y) :
    ∃ k > 0, ∃ c : ℝ, (fun i => k * u i + c) ∈ normalizedVec Y := by
  have hn : ¬ ∀ i j, u i = u j := hu
  simp only [not_forall] at hn
  obtain ⟨a, b, hab⟩ := hn
  have : Nonempty Y := ⟨a⟩
  obtain ⟨i, hi⟩ := Finite.exists_min u
  obtain ⟨j, hj⟩ := Finite.exists_max u
  have hij : 0 < u j - u i := by
    by_contra hle
    push Not at hle
    exact hab (by linarith [hi a, hi b, hj a, hj b])
  refine ⟨1 / (u j - u i), by positivity, -(1 / (u j - u i) * u i), ⟨fun l => ?_, fun l => ?_⟩,
    ⟨i, by ring⟩, ⟨j, ?_⟩⟩
  · change 0 ≤ 1 / (u j - u i) * u l + -(1 / (u j - u i) * u i)
    have := mul_nonneg (one_div_pos.2 hij).le (sub_nonneg.2 (hi l))
    linarith
  · change 1 / (u j - u i) * u l + -(1 / (u j - u i) * u i) ≤ 1
    have e : 1 / (u j - u i) * u l + -(1 / (u j - u i) * u i) = (u l - u i) / (u j - u i) := by ring
    rw [e, div_le_one hij]
    linarith [hj l]
  · change 1 / (u j - u i) * u j + -(1 / (u j - u i) * u i) = 1
    have e : 1 / (u j - u i) * u j + -(1 / (u j - u i) * u i) = (u j - u i) / (u j - u i) := by ring
    rw [e, div_self hij.ne']

theorem sum_geometric_bound (η : ℝ) (hη : 0 < η) (k : ℕ) :
    ∑ i ∈ Finset.range k, η / 2 ^ (i + 2) ≤ η / 2 := by
  have h : ∑ i ∈ Finset.range k, η / 2 ^ (i + 2) = η / 2 - η / 2 ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      field_simp
      ring
  rw [h]
  have : 0 < η / 2 ^ (k + 1) := by positivity
  linarith

/-- **Continuity at the empty set** of the finitely additive probability. -/
theorem exists_small_of_antitone [Nontrivial Y] {C : ChoiceProbabilities (Lottery Y)}
    {m : Set (Y → ℝ) → ℝ} (h : FinAddRationalizes C m) (hs : SetContinuous C)
    {s : ℕ → Set (Y → ℝ)} (hS : ∀ k, s k ∈ optAlgebra Y) (ha : Antitone s) (he : ⋂ k, s k = ∅)
    {η : ℝ} (hη : 0 < η) : ∃ k, m (s k) < η := by
  classical
  have hal := isSetAlgebra_optAlgebra Y
  by_contra hn
  push Not at hn
  choose T hT hcl hsub hm using fun k : ℕ =>
    exists_closed_inner h hs (hS k) (show 0 < η / 2 ^ (k + 2) by positivity)
  let R : ℕ → Set (Y → ℝ) := fun k => ⋂ i ∈ Finset.range (k + 1), T i
  have hR : ∀ k, R k ∈ optAlgebra Y := fun k => hal.biInter_mem _ fun i _ => hT i
  -- the finite intersections contain nonconstant vectors
  have h1 : ∀ k, ∃ u ∈ R k, u ∉ constVec Y := by
    intro k
    by_contra hno
    push Not at hno
    have h2 : m (s k ∩ R k) = 0 :=
      h.const_null (hal.inter_mem (hS k) (hR k)) fun u hu => hno u hu.2
    have h3 := h.prob.inter_add_diff hal (hS k) (hR k)
    have h4 : s k \ R k ⊆ ⋃ i ∈ Finset.range (k + 1), (s i \ T i) := by
      rintro u ⟨hu, hu'⟩
      simp only [R, Set.mem_iInter, not_forall] at hu'
      obtain ⟨i, hi, hui⟩ := hu'
      simp only [Set.mem_iUnion]
      exact ⟨i, hi, ha (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hu, hui⟩
    have hmem : ∀ i ∈ Finset.range (k + 1), s i \ T i ∈ optAlgebra Y := fun i _ =>
      hal.sdiff_mem (hS i) (hT i)
    have h5 := (h.prob.mono hal (hal.sdiff_mem (hS k) (hR k)) (hal.biUnion_mem _ hmem) h4).trans
      (h.prob.biUnion_le hal _ _ hmem)
    have h6 := (h5.trans (Finset.sum_le_sum fun i _ => hm i)).trans
      (sum_geometric_bound η hη (k + 1))
    linarith [hn k]
  have h2 : (⋂ k, normalizedVec Y ∩ R k).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun k => ?_)
      (fun k => ?_) ?_ fun k => ?_
    · refine Set.inter_subset_inter_right _ fun u hu => ?_
      simp only [R, Set.mem_iInter, Finset.mem_range] at hu ⊢
      exact fun i hi => hu i (by omega)
    · obtain ⟨u, hu, hnc⟩ := h1 k
      obtain ⟨c, hc, d, hv⟩ := exists_normalized hnc
      exact ⟨_, hv, (optAlgebra_affine (hR k) hc d u).2 hu⟩
    · exact (isCompact_normalizedVec Y).inter_right
        (isClosed_biInter fun i _ => hcl i)
    · exact (isCompact_normalizedVec Y).isClosed.inter (isClosed_biInter fun i _ => hcl i)
  obtain ⟨v, hv⟩ := h2
  simp only [Set.mem_iInter] at hv
  have hnc : v ∉ constVec Y := by
    obtain ⟨⟨-, ⟨i, hi⟩, ⟨j, hj⟩⟩, -⟩ := hv 0
    intro hc
    have := hc i j
    rw [hi, hj] at this
    exact zero_ne_one this
  have h3 : v ∈ ⋂ k, s k := by
    refine Set.mem_iInter.2 fun k => hsub k ⟨?_, hnc⟩
    have := (hv k).2
    simp only [R, Set.mem_iInter, Finset.mem_range] at this
    exact this k (by omega)
  rw [he] at h3
  exact h3

/-- The finitely additive probability of Theorem 7.9 as a content with values in `[0, ∞]`. -/
noncomputable def probContent {m : Set (Y → ℝ) → ℝ} (hm : IsFinAddProb (optAlgebra Y) m) :
    MeasureTheory.AddContent ENNReal (optAlgebra Y) where
  toFun S := ENNReal.ofReal (m S)
  empty' := by rw [hm.empty (isSetAlgebra_optAlgebra Y), ENNReal.ofReal_zero]
  sUnion' I hI hd _ := by
    have h1 := hm.sum_biUnion (isSetAlgebra_optAlgebra Y) I id (fun S hS => hI hS)
      fun S hS T hT hne => hd hS hT hne
    simp only [id] at h1
    rw [Set.sUnion_eq_biUnion]
    simp only [Finset.mem_coe]
    rw [h1, ENNReal.ofReal_sum_of_nonneg fun S hS => hm.nonneg S (hI hS)]

/-- **Theorem 7.9 for countably additive probabilities, sufficiency**: a monotone, linear and
extreme system that is continuous in the choice set is rationalized, as on p. 109, by a regular
probability measure on the σ-algebra generated by the sets `N(A, x)`. -/
theorem countablyRationalizable_of_setContinuous {C : ChoiceProbabilities (Lottery Y)}
    (hm : C.Regular) (hl : LinearRule C) (he : ExtremeRule C) (hs : SetContinuous C) :
    CountablyRationalizable C := by
  classical
  rcases subsingleton_or_nontrivial Y with hY | hY
  · -- at most one prize: at most one lottery
    have hone : ∀ x y : Lottery Y, x = y := by
      intro x y
      apply Subtype.ext
      funext i
      have h1 := x.2.2
      have h2 := y.2.2
      rw [Fintype.sum_subsingleton _ i] at h1 h2
      rw [h1, h2]
    have hopt : ∀ A : Finset (Lottery Y), ∀ x, optSet A x = Set.univ := fun A x =>
      Set.eq_univ_of_forall fun u y _ => by rw [hone y x]
    refine countablyRationalizable_of_borel (MeasureTheory.Measure.dirac 0)
      MeasureTheory.measure_univ (fun A x hx => ?_) fun A hA => ?_
    · have e : A = {x} := Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y _ => hone y x⟩
      have h1 := C.sum_eq_one A ⟨x, hx⟩
      rw [hopt, MeasureTheory.measure_univ, ENNReal.toReal_one, ← h1]
      exact (Finset.sum_eq_single_of_mem x hx fun y _ hne => (hne (hone y x)).elim).symm
    · obtain ⟨x, hx⟩ := hA
      have e : uniqueMax A = Set.univ := Set.eq_univ_of_forall fun u =>
        ⟨x, ⟨hx, by rw [hopt]; exact Set.mem_univ u⟩, fun y _ => hone y x⟩
      rw [e, MeasureTheory.measure_univ]
  · have h := theorem_7_9_sufficiency hm hl he hs.mixtureContinuous
    set m := rationalizingProb C with hmdef
    have hal := isSetAlgebra_optAlgebra Y
    have hgen : optSigma Y = MeasurableSpace.generateFrom (optAlgebra Y) :=
      (MeasureTheory.generateFrom_generateSetAlgebra_eq).symm
    have hsub : (probContent h.prob).IsSigmaSubadditive := by
      refine MeasureTheory.isSigmaSubadditive_of_addContent_iUnion_eq_tsum hal.isSetRing ?_
      refine MeasureTheory.addContent_iUnion_eq_sum_of_tendsto_zero hal.isSetRing _
        (fun S _ => ENNReal.ofReal_ne_top) fun s hS ha hemp => ?_
      have h1 : Filter.Tendsto (fun k => m (s k)) Filter.atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        obtain ⟨k, hk⟩ := exists_small_of_antitone h hs hS ha hemp hη
        refine ⟨k, fun l hl => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (h.prob.nonneg _ (hS l))]
        exact (h.prob.mono hal (hS l) (hS k) (ha hl)).trans_lt hk
      have h2 := ENNReal.tendsto_ofReal h1
      rw [ENNReal.ofReal_zero] at h2
      exact h2
    let μ : OptMeasure Y := @MeasureTheory.AddContent.measure _ _ (optSigma Y)
      (probContent h.prob) hal.isSetRing.isSetSemiring hgen.le hsub
    have hμ : ∀ S ∈ optAlgebra Y, μ S = ENNReal.ofReal (m S) := fun S hS =>
      @MeasureTheory.AddContent.measure_eq _ _ _ (optSigma Y) (probContent h.prob)
        hal.isSetRing.isSetSemiring hgen hsub hS
    refine ⟨μ, ?_, fun A x hx => ?_, fun A hA => ?_⟩
    · rw [hμ _ hal.univ_mem, h.prob.univ, ENNReal.ofReal_one]
    · rw [hμ _ (optSet_mem hx), ENNReal.toReal_ofReal (h.prob.nonneg _ (optSet_mem hx)),
        h.eq A x hx]
    · rw [hμ _ (uniqueMax_mem A), h.regular A hA, ENNReal.ofReal_one]

/-- **Theorem 7.9 for countably additive probabilities** (Chambers-Echenique, p. 110, with the
continuity axiom strengthened). A system of choice probabilities on lotteries is expected-utility
rationalizable in the sense of p. 109, by a regular countably additive probability measure on the
σ-algebra generated by the sets `N(A, x)`, if and only if it is monotone, linear, extreme, and
continuous in the choice set. -/
theorem theorem_7_9_countably_additive (C : ChoiceProbabilities (Lottery Y)) :
    CountablyRationalizable C ↔
      C.Regular ∧ LinearRule C ∧ ExtremeRule C ∧ SetContinuous C := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3, -⟩ := theorem_7_9_countable_necessity h
    obtain ⟨μ, hμ⟩ := h
    exact ⟨h1, h2, h3, hμ.setContinuous⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact countablyRationalizable_of_setContinuous h1 h2 h3 h4

/-- The strengthening is real: lexicographic expected utility with three prizes is mixture
continuous but not continuous in the choice set. -/
theorem claim_7_3_lex_not_setContinuous :
    MixtureContinuous lexThree ∧ ¬ SetContinuous lexThree :=
  ⟨lexThree_axioms.2.2.2, fun h => lexThree_not_countably (countablyRationalizable_of_setContinuous
    lexThree_axioms.1 lexThree_axioms.2.1 lexThree_axioms.2.2.1 h)⟩

/-- A concrete system with all the properties of `theorem_7_9_countably_additive`: utility vectors
drawn uniformly from the unit cube. -/
theorem claim_7_3_setContinuous_instance (Y : Type*) [Fintype Y] :
    ∃ C : ChoiceProbabilities (Lottery Y), C.Regular ∧ LinearRule C ∧ ExtremeRule C ∧
      SetContinuous C ∧ ∀ A : Finset (Lottery Y), ∀ x ∈ A,
        x.1 ∈ (hull A).extremePoints ℝ → 0 < C.P A x := by
  obtain ⟨C, hC, hpos⟩ := claim_7_3_uniform_instance Y
  obtain ⟨h1, h2, h3, h4⟩ := (theorem_7_9_countably_additive C).1 hC
  exact ⟨C, h1, h2, h3, h4, fun A x hx => (hpos A x hx).2⟩

end CE.StochasticChoice

set_option linter.style.longLine false
#print axioms CE.StochasticChoice.ChoiceProbabilities
#print axioms CE.StochasticChoice.ChoiceProbabilities.mk
#print axioms CE.StochasticChoice.ChoiceProbabilities.P
#print axioms CE.StochasticChoice.ChoiceProbabilities.nonneg
#print axioms CE.StochasticChoice.ChoiceProbabilities.eq_zero
#print axioms CE.StochasticChoice.ChoiceProbabilities.sum_eq_one
#print axioms CE.StochasticChoice.ChoiceProbabilities.Regular
#print axioms CE.StochasticChoice.ChoiceProbabilities.LIIA
#print axioms CE.StochasticChoice.StrictUtility
#print axioms CE.StochasticChoice.strictUtility_nonempty
#print axioms CE.StochasticChoice.strictUtility_ext_of_lt
#print axioms CE.StochasticChoice.strictUtility_existsUnique_of_injective
#print axioms CE.StochasticChoice.claim_7_1_strict_preferences
#print axioms CE.StochasticChoice.claim_7_1_strict_preferences_converse
#print axioms CE.StochasticChoice.claim_7_1_utilities_one_to_n
#print axioms CE.StochasticChoice.BudgetData
#print axioms CE.StochasticChoice.BudgetData.mk
#print axioms CE.StochasticChoice.BudgetData.P
#print axioms CE.StochasticChoice.BudgetData.nonneg
#print axioms CE.StochasticChoice.BudgetData.sum_eq_one
#print axioms CE.StochasticChoice.ChoiceProbabilities.restrict
#print axioms CE.StochasticChoice.IsPreferenceDistribution
#print axioms CE.StochasticChoice.Rationalizes
#print axioms CE.StochasticChoice.BudgetData.Rationalizable
#print axioms CE.StochasticChoice.ChoiceProbabilities.Rationalizable
#print axioms CE.StochasticChoice.rationalizes_iff_indicator
#print axioms CE.StochasticChoice.RevealedStochasticPreference
#print axioms CE.StochasticChoice.RevealedStochasticPreference.exists_preference
#print axioms CE.StochasticChoice.existsUnique_best
#print axioms CE.StochasticChoice.sum_best_indicator
#print axioms CE.StochasticChoice.inducedSystem
#print axioms CE.StochasticChoice.inducedSystem_rationalizes
#print axioms CE.StochasticChoice.eq_inducedSystem
#print axioms CE.StochasticChoice.uniform_isPreferenceDistribution
#print axioms CE.StochasticChoice.observation_7_1_budgets
#print axioms CE.StochasticChoice.observation_7_1
#print axioms CE.StochasticChoice.blockMarschak
#print axioms CE.StochasticChoice.blockMarschak_eq_sum_powerset
#print axioms CE.StochasticChoice.blockMarschak_empty
#print axioms CE.StochasticChoice.claim_7_1_blockMarschak_singleton
#print axioms CE.StochasticChoice.claim_7_1_blockMarschak_singleton_nonneg
#print axioms CE.StochasticChoice.sum_powerset_eq_add_ssubsets
#print axioms CE.StochasticChoice.moebius_insert
#print axioms CE.StochasticChoice.moebius_sum
#print axioms CE.StochasticChoice.sum_blockMarschak
#print axioms CE.StochasticChoice.lemma_7_4_I
#print axioms CE.StochasticChoice.alternating_sum_eq_zero
#print axioms CE.StochasticChoice.sum_blockMarschak_compl
#print axioms CE.StochasticChoice.lemma_7_4_II
#print axioms CE.StochasticChoice.lemma_7_4_II_empty
#print axioms CE.StochasticChoice.lemma_7_4_II_univ
#print axioms CE.StochasticChoice.lemma_7_4_II_printed_false
#print axioms CE.StochasticChoice.rankedAfter
#print axioms CE.StochasticChoice.strictlyAbove
#print axioms CE.StochasticChoice.mem_rankedAfter_iff
#print axioms CE.StochasticChoice.best_compl_iff
#print axioms CE.StochasticChoice.sum_best_eq_sum_rankedAfter
#print axioms CE.StochasticChoice.equation_7_1
#print axioms CE.StochasticChoice.proposition_7_3
#print axioms CE.StochasticChoice.footnote_2_binomial
#print axioms CE.StochasticChoice.footnote_2
#print axioms CE.StochasticChoice.cylinder
#print axioms CE.StochasticChoice.dSequences
#print axioms CE.StochasticChoice.mem_dSequences
#print axioms CE.StochasticChoice.mem_strictlyAbove
#print axioms CE.StochasticChoice.mem_cylinder_cons
#print axioms CE.StochasticChoice.strictlyAbove_eq_of_mem_cylinder
#print axioms CE.StochasticChoice.cylinder_eq_singleton
#print axioms CE.StochasticChoice.sum_cylinder_eq_sum_cons
#print axioms CE.StochasticChoice.pathWeight
#print axioms CE.StochasticChoice.pathDistribution
#print axioms CE.StochasticChoice.pathWeight_eq_prod
#print axioms CE.StochasticChoice.sum_cylinder_pathDistribution
#print axioms CE.StochasticChoice.upperEvent
#print axioms CE.StochasticChoice.exists_sorting
#print axioms CE.StochasticChoice.sum_upperEvent
#print axioms CE.StochasticChoice.sum_rankedAfter
#print axioms CE.StochasticChoice.sum_upperEvent_eq_sum_rankedAfter
#print axioms CE.StochasticChoice.notMem_strictlyAbove
#print axioms CE.StochasticChoice.pathDistribution_isPreferenceDistribution
#print axioms CE.StochasticChoice.sum_rankedAfter_pathDistribution
#print axioms CE.StochasticChoice.pathDistribution_flow
#print axioms CE.StochasticChoice.falmagneStep
#print axioms CE.StochasticChoice.sum_falmagneStep
#print axioms CE.StochasticChoice.falmagneStep_nonneg
#print axioms CE.StochasticChoice.blockMarschak_eq_mul_falmagneStep
#print axioms CE.StochasticChoice.falmagneDistribution
#print axioms CE.StochasticChoice.falmagneDistribution_flow
#print axioms CE.StochasticChoice.theorem_7_2_III_I
#print axioms CE.StochasticChoice.equation_7_2
#print axioms CE.StochasticChoice.equation_7_3
#print axioms CE.StochasticChoice.equation_7_5_to_7_7
#print axioms CE.StochasticChoice.equation_7_4
#print axioms CE.StochasticChoice.choiceMatrix
#print axioms CE.StochasticChoice.choiceVector
#print axioms CE.StochasticChoice.rationalizes_iff_linear_system
#print axioms CE.StochasticChoice.equation_7_8_7_9
#print axioms CE.StochasticChoice.equation_7_10
#print axioms CE.StochasticChoice.sum_add_budget_constant
#print axioms CE.StochasticChoice.claim_7_1_remove_negative
#print axioms CE.StochasticChoice.claim_7_1_natural_weights
#print axioms CE.StochasticChoice.revealedStochasticPreference_of_rationalizable
#print axioms CE.StochasticChoice.claim_7_1_violation
#print axioms CE.StochasticChoice.remark_7_5
#print axioms CE.StochasticChoice.claim_7_1_axiom_iff_linear_system
#print axioms CE.StochasticChoice.theorem_7_2_I_II
#print axioms CE.StochasticChoice.theorem_7_2_I_III
#print axioms CE.StochasticChoice.theorem_7_2
#print axioms CE.StochasticChoice.regularExampleWeight
#print axioms CE.StochasticChoice.sum_regularExampleWeight
#print axioms CE.StochasticChoice.regularExample
#print axioms CE.StochasticChoice.regularExampleWeight_mono
#print axioms CE.StochasticChoice.claim_7_1_regular_not_rationalizable
#print axioms CE.StochasticChoice.LuceIndex
#print axioms CE.StochasticChoice.LuceModel
#print axioms CE.StochasticChoice.luce_index_pos
#print axioms CE.StochasticChoice.luceSystem
#print axioms CE.StochasticChoice.luceSystem_index
#print axioms CE.StochasticChoice.binaryProb
#print axioms CE.StochasticChoice.binaryProb_swap
#print axioms CE.StochasticChoice.claim_7_2_liia_iff_ratio
#print axioms CE.StochasticChoice.claim_7_2_sum_ratio
#print axioms CE.StochasticChoice.claim_7_2_ratio_eq_index
#print axioms CE.StochasticChoice.equation_7_11
#print axioms CE.StochasticChoice.claim_7_2_luce_iff_liia
#print axioms CE.StochasticChoice.deterministicPair
#print axioms CE.StochasticChoice.claim_7_2_positivity_needed
#print axioms CE.StochasticChoice.StochasticallyPreferred
#print axioms CE.StochasticChoice.claim_7_2_index_represents
#print axioms CE.StochasticChoice.claim_7_2_preference_relation
#print axioms CE.StochasticChoice.claim_7_2_intensity
#print axioms CE.StochasticChoice.claim_7_2_index_unique
#print axioms CE.StochasticChoice.claim_7_2_test
#print axioms CE.StochasticChoice.claim_7_2_bus
#print axioms CE.StochasticChoice.claim_7_2_bus_second_bus_needed
#print axioms CE.StochasticChoice.luceStep
#print axioms CE.StochasticChoice.luceDistribution
#print axioms CE.StochasticChoice.sum_luceStep
#print axioms CE.StochasticChoice.luceFactor
#print axioms CE.StochasticChoice.blockMarschak_luce
#print axioms CE.StochasticChoice.luceFactor_pos
#print axioms CE.StochasticChoice.blockMarschak_luce_pos
#print axioms CE.StochasticChoice.theorem_7_6_distribution
#print axioms CE.StochasticChoice.theorem_7_6
#print axioms CE.StochasticChoice.rankedAt
#print axioms CE.StochasticChoice.rankedAt_value
#print axioms CE.StochasticChoice.luceDistribution_eq_prod
#print axioms CE.StochasticChoice.claim_7_2_product_formula
#print axioms CE.StochasticChoice.claim_7_2_series
#print axioms CE.StochasticChoice.claim_7_2_product_steps
#print axioms CE.StochasticChoice.claim_7_2_finite_random_utility
#print axioms CE.StochasticChoice.halmosTable
#print axioms CE.StochasticChoice.halmosProb
#print axioms CE.StochasticChoice.halmosUtility
#print axioms CE.StochasticChoice.sum_halmosProb
#print axioms CE.StochasticChoice.halmosProb_nonneg
#print axioms CE.StochasticChoice.halmosUtility_injective
#print axioms CE.StochasticChoice.claim_7_2_halmos
#print axioms CE.StochasticChoice.claim_7_2_bus_rationalizable
#print axioms CE.StochasticChoice.claim_7_2_random_utility
#print axioms CE.StochasticChoice.claim_7_2_random_utility_iff
#print axioms CE.StochasticChoice.footnote_3
#print axioms CE.StochasticChoice.iid_probability
#print axioms CE.StochasticChoice.canonical_shocks
#print axioms CE.StochasticChoice.drawEvent
#print axioms CE.StochasticChoice.drawPrefix
#print axioms CE.StochasticChoice.mem_drawPrefix_iff
#print axioms CE.StochasticChoice.drawPrefix_congr
#print axioms CE.StochasticChoice.drawPrefix_unique
#print axioms CE.StochasticChoice.drawPrefix_step
#print axioms CE.StochasticChoice.measurableSet_drawPrefix
#print axioms CE.StochasticChoice.hasSum_drawPrefix
#print axioms CE.StochasticChoice.drawEvent_eq_iUnion
#print axioms CE.StochasticChoice.claim_7_2_drawEvent
#print axioms CE.StochasticChoice.claim_7_2_drawEvent_partition
#print axioms CE.StochasticChoice.exists_draw_distribution
#print axioms CE.StochasticChoice.theorem_7_6_draws
#print axioms CE.StochasticChoice.claim_7_2_drawEvent_not_cover
#print axioms CE.StochasticChoice.gumbelMeasure
#print axioms CE.StochasticChoice.isProbabilityMeasure_gumbel
#print axioms CE.StochasticChoice.integral_expMeasure
#print axioms CE.StochasticChoice.integral_gumbel
#print axioms CE.StochasticChoice.gumbel_real_Iic
#print axioms CE.StochasticChoice.cdf_gumbel
#print axioms CE.StochasticChoice.eq_gumbel_of_cdf
#print axioms CE.StochasticChoice.claim_7_2_gumbel_is_cdf
#print axioms CE.StochasticChoice.gumbel_noAtoms
#print axioms CE.StochasticChoice.claim_7_2_exp_neg_gumbel
#print axioms CE.StochasticChoice.claim_7_2_logistic_is_cdf
#print axioms CE.StochasticChoice.claim_7_2_logistic
#print axioms CE.StochasticChoice.equation_7_12
#print axioms CE.StochasticChoice.weak_choice_eq_integral
#print axioms CE.StochasticChoice.strict_choice_eq_integral
#print axioms CE.StochasticChoice.gumbel_choice_probability
#print axioms CE.StochasticChoice.proposition_7_7
#print axioms CE.StochasticChoice.proposition_7_7_exists
#print axioms CE.StochasticChoice.claim_7_2_gumbel_difference
#print axioms CE.StochasticChoice.GeneratedFrom
#print axioms CE.StochasticChoice.TranslationComplete
#print axioms CE.StochasticChoice.TranslationCompleteAE
#print axioms CE.StochasticChoice.TranslationCompleteAE.translationComplete
#print axioms CE.StochasticChoice.GeneratedFrom.weak
#print axioms CE.StochasticChoice.GeneratedFrom.integral
#print axioms CE.StochasticChoice.eq_of_frequently_right
#print axioms CE.StochasticChoice.eq_zero_of_ae_of_right
#print axioms CE.StochasticChoice.integral_cdf_pow
#print axioms CE.StochasticChoice.cdf_functional_equation
#print axioms CE.StochasticChoice.cdf_zero_mem_Ioo
#print axioms CE.StochasticChoice.cdf_eq_of_functional_equation
#print axioms CE.StochasticChoice.proposition_7_8
#print axioms CE.StochasticChoice.proposition_7_8_ae
#print axioms CE.StochasticChoice.gumbel_generates
#print axioms CE.StochasticChoice.laplace_continuous_transform
#print axioms CE.StochasticChoice.laplace_unique
#print axioms CE.StochasticChoice.gumbel_translationComplete
#print axioms CE.StochasticChoice.gumbel_translationCompleteAE
#print axioms CE.StochasticChoice.proposition_7_8_instance
#print axioms CE.StochasticChoice.proposition_7_8_iff
#print axioms CE.StochasticChoice.Lottery
#print axioms CE.StochasticChoice.mix
#print axioms CE.StochasticChoice.mixSet
#print axioms CE.StochasticChoice.optSet
#print axioms CE.StochasticChoice.cell
#print axioms CE.StochasticChoice.hull
#print axioms CE.StochasticChoice.expect
#print axioms CE.StochasticChoice.LinearRule
#print axioms CE.StochasticChoice.ExtremeRule
#print axioms CE.StochasticChoice.MixtureContinuous
#print axioms CE.StochasticChoice.mix_dot
#print axioms CE.StochasticChoice.mix_apply
#print axioms CE.StochasticChoice.mem_mixSet
#print axioms CE.StochasticChoice.mix_mem_mixSet
#print axioms CE.StochasticChoice.mixSet_nonempty
#print axioms CE.StochasticChoice.mix_one
#print axioms CE.StochasticChoice.mix_zero
#print axioms CE.StochasticChoice.mixSet_one
#print axioms CE.StochasticChoice.mixSet_zero
#print axioms CE.StochasticChoice.mix_left_cancel
#print axioms CE.StochasticChoice.mix_right_cancel
#print axioms CE.StochasticChoice.continuous_mix
#print axioms CE.StochasticChoice.optSet_mixSet
#print axioms CE.StochasticChoice.cell_subset_optSet
#print axioms CE.StochasticChoice.cell_mixSet
#print axioms CE.StochasticChoice.optSet_singleton
#print axioms CE.StochasticChoice.cell_disjoint
#print axioms CE.StochasticChoice.mem_hull
#print axioms CE.StochasticChoice.extreme_of_mem_cell
#print axioms CE.StochasticChoice.ExtremeRule.eq_zero
#print axioms CE.StochasticChoice.extremeRule_of_eq_zero
#print axioms CE.StochasticChoice.not_extreme_of_two
#print axioms CE.StochasticChoice.ExtremeRule.sum_mixSet
#print axioms CE.StochasticChoice.claim_7_3_scale_translation
#print axioms CE.StochasticChoice.claim_7_3_independence
#print axioms CE.StochasticChoice.normalCone
#print axioms CE.StochasticChoice.optSet_eq_normalCone
#print axioms CE.StochasticChoice.IsPolyhedralCone
#print axioms CE.StochasticChoice.claim_7_3_convex_cone
#print axioms CE.StochasticChoice.claim_7_3_translate
#print axioms CE.StochasticChoice.claim_7_3_cone_representation
#print axioms CE.StochasticChoice.claim_7_3_polyhedral
#print axioms CE.StochasticChoice.claim_7_3_pointed_cone_printed_false
#print axioms CE.StochasticChoice.claim_7_3_closed_cone_printed_false
#print axioms CE.StochasticChoice.posHull
#print axioms CE.StochasticChoice.claim_7_3_pos_eq
#print axioms CE.StochasticChoice.claim_7_3_scale_into_hull
#print axioms CE.StochasticChoice.weightedSum
#print axioms CE.StochasticChoice.claim_7_3_weighted_eq_inter
#print axioms CE.StochasticChoice.claim_7_3_weights_invariant
#print axioms CE.StochasticChoice.compactSpace_lottery
#print axioms CE.StochasticChoice.choiceMeasure
#print axioms CE.StochasticChoice.choiceMeasure_apply
#print axioms CE.StochasticChoice.claim_7_3_borel_measure
#print axioms CE.StochasticChoice.integral_choiceMeasure
#print axioms CE.StochasticChoice.choiceProb
#print axioms CE.StochasticChoice.claim_7_3_mixtureContinuous_iff
#print axioms CE.StochasticChoice.IsFinAddProb
#print axioms CE.StochasticChoice.IsFinAddProb.mk
#print axioms CE.StochasticChoice.IsFinAddProb.nonneg
#print axioms CE.StochasticChoice.IsFinAddProb.univ
#print axioms CE.StochasticChoice.IsFinAddProb.add
#print axioms CE.StochasticChoice.IsFinAddProb.empty
#print axioms CE.StochasticChoice.IsFinAddProb.inter_add_diff
#print axioms CE.StochasticChoice.IsFinAddProb.mono
#print axioms CE.StochasticChoice.IsFinAddProb.compl
#print axioms CE.StochasticChoice.IsFinAddProb.inter_of_one
#print axioms CE.StochasticChoice.IsFinAddProb.sum_biUnion
#print axioms CE.StochasticChoice.optSets
#print axioms CE.StochasticChoice.optAlgebra
#print axioms CE.StochasticChoice.isSetAlgebra_optAlgebra
#print axioms CE.StochasticChoice.uniqueMax
#print axioms CE.StochasticChoice.LotteryRule
#print axioms CE.StochasticChoice.FinAddRationalizes
#print axioms CE.StochasticChoice.FinAddRationalizes.mk
#print axioms CE.StochasticChoice.FinAddRationalizes.prob
#print axioms CE.StochasticChoice.FinAddRationalizes.eq
#print axioms CE.StochasticChoice.FinAddRationalizes.regular
#print axioms CE.StochasticChoice.FinAddRationalizable
#print axioms CE.StochasticChoice.optSet_mem
#print axioms CE.StochasticChoice.cell_mem
#print axioms CE.StochasticChoice.uniqueMax_eq
#print axioms CE.StochasticChoice.uniqueMax_mem
#print axioms CE.StochasticChoice.cells_disjoint
#print axioms CE.StochasticChoice.optSet_inter_uniqueMax
#print axioms CE.StochasticChoice.iUnion_optSet
#print axioms CE.StochasticChoice.FinAddRationalizes.cell_eq
#print axioms CE.StochasticChoice.FinAddRationalizes.sum_inter
#print axioms CE.StochasticChoice.FinAddRationalizes.monotone
#print axioms CE.StochasticChoice.FinAddRationalizes.linear
#print axioms CE.StochasticChoice.FinAddRationalizes.extreme
#print axioms CE.StochasticChoice.FinAddRationalizes.expect_mixSet
#print axioms CE.StochasticChoice.FinAddRationalizes.mixtureContinuous
#print axioms CE.StochasticChoice.claim_7_3_regular_automatic
#print axioms CE.StochasticChoice.prob_le_of_subset_hull
#print axioms CE.StochasticChoice.exists_coeff_of_optSet_subset
#print axioms CE.StochasticChoice.exists_mix_eq_bary
#print axioms CE.StochasticChoice.prob_le_of_optSet_subset
#print axioms CE.StochasticChoice.claim_7_3_wellDefined
#print axioms CE.StochasticChoice.extreme_iff_cell_nonempty
#print axioms CE.StochasticChoice.ExtremeRule.eq_zero_of_cell
#print axioms CE.StochasticChoice.half
#print axioms CE.StochasticChoice.half_pos'
#print axioms CE.StochasticChoice.half_lt_one'
#print axioms CE.StochasticChoice.mixSet_half_comm
#print axioms CE.StochasticChoice.prob_mix_eq
#print axioms CE.StochasticChoice.expect_mix_eq
#print axioms CE.StochasticChoice.exists_separating
#print axioms CE.StochasticChoice.sum_mix_half
#print axioms CE.StochasticChoice.Decides
#print axioms CE.StochasticChoice.mass
#print axioms CE.StochasticChoice.Decides.mixSet_left
#print axioms CE.StochasticChoice.Decides.mixSet_right
#print axioms CE.StochasticChoice.Decides.compl
#print axioms CE.StochasticChoice.Decides.union
#print axioms CE.StochasticChoice.decides_optSet
#print axioms CE.StochasticChoice.exists_decides
#print axioms CE.StochasticChoice.mass_optSet
#print axioms CE.StochasticChoice.mass_mixSet
#print axioms CE.StochasticChoice.mass_eq_mass
#print axioms CE.StochasticChoice.mass_nonneg
#print axioms CE.StochasticChoice.mass_union
#print axioms CE.StochasticChoice.rationalizingProb
#print axioms CE.StochasticChoice.rationalizingProb_eq
#print axioms CE.StochasticChoice.theorem_7_9_sufficiency
#print axioms CE.StochasticChoice.theorem_7_9
#print axioms CE.StochasticChoice.theorem_7_9_unique
#print axioms CE.StochasticChoice.claim_7_3_open_interval_automatic
#print axioms CE.StochasticChoice.isOpen_cell
#print axioms CE.StochasticChoice.claim_7_3_intersection_null
#print axioms CE.StochasticChoice.claim_7_3_additive
#print axioms CE.StochasticChoice.claim_7_3_sketch_vertex
#print axioms CE.StochasticChoice.claim_7_3_one_prize
#print axioms CE.StochasticChoice.optSigma
#print axioms CE.StochasticChoice.OptMeasure
#print axioms CE.StochasticChoice.CountablyRationalizes
#print axioms CE.StochasticChoice.CountablyRationalizes.mk
#print axioms CE.StochasticChoice.CountablyRationalizes.prob
#print axioms CE.StochasticChoice.CountablyRationalizes.eq
#print axioms CE.StochasticChoice.CountablyRationalizes.regular
#print axioms CE.StochasticChoice.CountablyRationalizable
#print axioms CE.StochasticChoice.measurable_of_optAlgebra
#print axioms CE.StochasticChoice.isFinAddProb_of_measure
#print axioms CE.StochasticChoice.CountablyRationalizes.finAdd
#print axioms CE.StochasticChoice.theorem_7_9_countable_necessity
#print axioms CE.StochasticChoice.measurableSet_borel_optSet
#print axioms CE.StochasticChoice.optSigma_le_borel
#print axioms CE.StochasticChoice.countablyRationalizable_of_borel
#print axioms CE.StochasticChoice.ofProb
#print axioms CE.StochasticChoice.ofProb_apply
#print axioms CE.StochasticChoice.ofProb_rationalizes
#print axioms CE.StochasticChoice.mem_uniqueMax_of_ne
#print axioms CE.StochasticChoice.volume_indifference
#print axioms CE.StochasticChoice.claim_7_3_uniform_instance
#print axioms CE.StochasticChoice.lexProb
#print axioms CE.StochasticChoice.eventually_affine
#print axioms CE.StochasticChoice.lex_dot
#print axioms CE.StochasticChoice.lex_decided
#print axioms CE.StochasticChoice.lexProb_eq_one
#print axioms CE.StochasticChoice.lexProb_eq_zero
#print axioms CE.StochasticChoice.isFinAddProb_lexProb
#print axioms CE.StochasticChoice.lexProb_uniqueMax
#print axioms CE.StochasticChoice.lexRule
#print axioms CE.StochasticChoice.lexRule_rationalizes
#print axioms CE.StochasticChoice.lexRule_pair
#print axioms CE.StochasticChoice.prizeVec
#print axioms CE.StochasticChoice.prizeVec_dot
#print axioms CE.StochasticChoice.lottery_ext_three
#print axioms CE.StochasticChoice.lexThree
#print axioms CE.StochasticChoice.triLottery
#print axioms CE.StochasticChoice.triLottery_dot
#print axioms CE.StochasticChoice.lexThree_axioms
#print axioms CE.StochasticChoice.lexThree_not_countably
#print axioms CE.StochasticChoice.theorem_7_9_printed_false
#print axioms CE.StochasticChoice.Vertical
#print axioms CE.StochasticChoice.lexSep
#print axioms CE.StochasticChoice.signRule
#print axioms CE.StochasticChoice.signRule_axioms
#print axioms CE.StochasticChoice.signRule_zero
#print axioms CE.StochasticChoice.prob_le_one
#print axioms CE.StochasticChoice.ruleUp
#print axioms CE.StochasticChoice.ruleUp'
#print axioms CE.StochasticChoice.ruleDown
#print axioms CE.StochasticChoice.coinRule
#print axioms CE.StochasticChoice.coinRule_regular
#print axioms CE.StochasticChoice.coinRule_linear
#print axioms CE.StochasticChoice.coinRule_extreme
#print axioms CE.StochasticChoice.coinRule_not_rationalizable
#print axioms CE.StochasticChoice.theorem_7_9_open_interval_false
#print axioms CE.StochasticChoice.LinearVec
#print axioms CE.StochasticChoice.TranslationInvariant
#print axioms CE.StochasticChoice.ScaleInvariant
#print axioms CE.StochasticChoice.claim_7_3_linear_iff
#print axioms CE.StochasticChoice.logitLine
#print axioms CE.StochasticChoice.claim_7_3_linear_recast_printed_false
#print axioms CE.StochasticChoice.zeroSum
#print axioms CE.StochasticChoice.claim_7_3_hyperplane_dimension
#print axioms CE.StochasticChoice.displacement
#print axioms CE.StochasticChoice.shiftBy
#print axioms CE.StochasticChoice.shiftBy_apply
#print axioms CE.StochasticChoice.displacement_shiftBy
#print axioms CE.StochasticChoice.displacement_injective
#print axioms CE.StochasticChoice.FitsAt
#print axioms CE.StochasticChoice.exists_fitsAt
#print axioms CE.StochasticChoice.FitsAt.mono
#print axioms CE.StochasticChoice.copyProb
#print axioms CE.StochasticChoice.copyProb_mix
#print axioms CE.StochasticChoice.copyProb_eq
#print axioms CE.StochasticChoice.claim_7_3_extension
#print axioms CE.StochasticChoice.uniformRule
#print axioms CE.StochasticChoice.claim_7_3_wellDefined_needs_extreme
#print axioms CE.StochasticChoice.SetContinuous
#print axioms CE.StochasticChoice.SetContinuous.mixtureContinuous
#print axioms CE.StochasticChoice.abs_dot_sub_le
#print axioms CE.StochasticChoice.tendsto_maximizer
#print axioms CE.StochasticChoice.tendsto_expect_of_random
#print axioms CE.StochasticChoice.CountablyRationalizes.setContinuous
#print axioms CE.StochasticChoice.IsFinAddProb.biUnion_le
#print axioms CE.StochasticChoice.sureLottery
#print axioms CE.StochasticChoice.sureLottery_dot
#print axioms CE.StochasticChoice.constVec
#print axioms CE.StochasticChoice.FinAddRationalizes.const_null
#print axioms CE.StochasticChoice.exists_sure_gt
#print axioms CE.StochasticChoice.isClosed_optSet
#print axioms CE.StochasticChoice.smallWeight
#print axioms CE.StochasticChoice.tendsto_smallWeight
#print axioms CE.StochasticChoice.exists_closed_inner_cell
#print axioms CE.StochasticChoice.exists_closed_inner
#print axioms CE.StochasticChoice.optAlgebra_affine
#print axioms CE.StochasticChoice.normalizedVec
#print axioms CE.StochasticChoice.isCompact_normalizedVec
#print axioms CE.StochasticChoice.exists_normalized
#print axioms CE.StochasticChoice.sum_geometric_bound
#print axioms CE.StochasticChoice.exists_small_of_antitone
#print axioms CE.StochasticChoice.probContent
#print axioms CE.StochasticChoice.countablyRationalizable_of_setContinuous
#print axioms CE.StochasticChoice.theorem_7_9_countably_additive
#print axioms CE.StochasticChoice.claim_7_3_lex_not_setContinuous
#print axioms CE.StochasticChoice.claim_7_3_setContinuous_instance
