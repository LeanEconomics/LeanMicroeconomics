/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEStochasticChoice.Definitions
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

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
