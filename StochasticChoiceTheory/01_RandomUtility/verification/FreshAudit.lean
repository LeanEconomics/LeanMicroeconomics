import CEFoundations.Relations
import CEStochasticChoice.StochasticPreferences
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import CEStochasticChoice.IndependentUtility
import CEStochasticChoice.RevealedStochastic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import CEFoundations.UtilityRepresentation
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Prod.Lex
import Mathlib.MeasureTheory.Integral.Prod
import CEStochasticChoice.Gumbel
import Mathlib.MeasureTheory.Function.Jacobian
import CEStochasticChoice.LogitModel
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Covariance
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Stochastic choice functions and random utility: the basic objects

Strzalecki, *Stochastic Choice Theory*, Sections 1.2-1.7 (pp. 4-16). Definitions used in the whole
book: menus, stochastic choice functions (Definition 1.4), strict preferences, distributions over
strict preferences (1.6), distributions over utilities (1.7), random utility (1.8), proper random
utility (p. 14), additive random utility (1.11) and positivity (1.14).

* The set `X` of alternatives is arbitrary; finiteness is assumed only where the book does.
* A stochastic choice function is a `CE.StochasticChoice.ChoiceProbabilities`: `ρ.P A x` is the
  book's `ρ(x, A)`, and it is zero for `x ∉ A`. `scfEquiv` is the translation into a function on
  menus.
* A strict preference on a finite set is stored as its rank function, a
  `CE.StochasticChoice.StrictUtility`; `strictPreferenceEquiv` is the translation into complete,
  transitive and antisymmetric relations.
* `ℝ^X` has the product σ-algebra, which is the Borel σ-algebra if `X` is countable.
-/

namespace Strzalecki.RandomUtility

open MeasureTheory

universe u

/-! ### Menus and stochastic choice functions -/

/-- A **menu** (Strzalecki, p. 4): a nonempty finite set of alternatives. -/
abbrev Menu (X : Type*) := {A : Finset X // A.Nonempty}

/-- **Definition 1.4** (Strzalecki, p. 7). A **stochastic choice function**: for every menu `A` a
probability distribution `ρ.P A` on `X` with `∑_{x ∈ A} ρ.P A x = 1`; the book writes `ρ(x, A)` for
`ρ.P A x`. -/
abbrev SCF (X : Type*) := CE.StochasticChoice.ChoiceProbabilities X

variable {X : Type u}

/-- Two stochastic choice functions are equal if they agree on all `x ∈ A`. -/
theorem SCF.ext_of_mem {ρ τ : SCF X} (h : ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = τ.P A x) :
    ρ = τ := by
  have h1 : ρ.P = τ.P := by
    funext A x
    by_cases hx : x ∈ A
    · exact h A x hx
    · rw [ρ.eq_zero A x hx, τ.eq_zero A x hx]
  cases ρ
  cases τ
  cases h1
  rfl

/-- Every choice probability is at most one. -/
theorem SCF.le_one (ρ : SCF X) (A : Finset X) (x : X) : ρ.P A x ≤ 1 := by
  by_cases hx : x ∈ A
  · rw [← ρ.sum_eq_one A ⟨x, hx⟩]
    exact Finset.single_le_sum (fun y _ => ρ.nonneg A y) hx
  · rw [ρ.eq_zero A x hx]
    exact zero_le_one

/-- The only alternative of a one-element menu is chosen for sure. -/
theorem SCF.singleton (ρ : SCF X) (x : X) : ρ.P {x} x = 1 := by
  have h := ρ.sum_eq_one {x} (Finset.singleton_nonempty x)
  rwa [Finset.sum_singleton] at h

/-- The two probabilities of a binary menu sum to one. -/
theorem SCF.pair_add [DecidableEq X] (ρ : SCF X) {x y : X} (hxy : x ≠ y) :
    ρ.P {x, y} x + ρ.P {x, y} y = 1 := by
  have h := ρ.sum_eq_one {x, y} (Finset.insert_nonempty x {y})
  rwa [Finset.sum_pair hxy] at h

open Classical in
/-- A stochastic choice function from nonnegative numbers `r A x`, `x ∈ A`, with sum one on every
menu; the values for `x ∉ A` are replaced by zero. -/
noncomputable def SCF.mk' (r : Finset X → X → ℝ) (h0 : ∀ A, ∀ x ∈ A, 0 ≤ r A x)
    (h1 : ∀ A : Finset X, A.Nonempty → ∑ x ∈ A, r A x = 1) : SCF X where
  P A x := if x ∈ A then r A x else 0
  nonneg A x := by
    split_ifs with h
    · exact h0 A x h
    · exact le_rfl
  eq_zero A x hx := ite_eq_right hx
  sum_eq_one A hA := (Finset.sum_congr rfl fun _ hx => ite_eq_left hx).trans (h1 A hA)

/-- The values of `SCF.mk'` on the menu. -/
theorem SCF.mk'_apply {r : Finset X → X → ℝ} {h0 : ∀ A, ∀ x ∈ A, 0 ≤ r A x}
    {h1 : ∀ A : Finset X, A.Nonempty → ∑ x ∈ A, r A x = 1} {A : Finset X} {x : X} (hx : x ∈ A) :
    (SCF.mk' r h0 h1).P A x = r A x := ite_eq_left hx

/-- **Definition 1.4 with the domain of the book** (p. 7): stochastic choice functions are the same
as maps from menus to nonnegative functions on `X` that vanish outside the menu and have sum one on
it. -/
noncomputable def scfEquiv : SCF X ≃ {r : Menu X → X → ℝ // (∀ A x, 0 ≤ r A x) ∧
    (∀ A : Menu X, ∀ x ∉ A.1, r A x = 0) ∧ ∀ A : Menu X, ∑ x ∈ A.1, r A x = 1} where
  toFun ρ := ⟨fun A x => ρ.P A.1 x, fun A x => ρ.nonneg A.1 x, fun A => ρ.eq_zero A.1,
    fun A => ρ.sum_eq_one A.1 A.2⟩
  invFun r := SCF.mk' (fun A x => open Classical in if h : A.Nonempty then r.1 ⟨A, h⟩ x else 0)
    (fun A x hx => by
      have hA : A.Nonempty := ⟨x, hx⟩
      rw [dite_eq_left hA]
      exact r.2.1 _ _)
    fun A hA => by
      simp only [dite_eq_left hA]
      exact r.2.2.2 ⟨A, hA⟩
  left_inv ρ := SCF.ext_of_mem fun A x hx => by
    have hA : A.Nonempty := ⟨x, hx⟩
    rw [SCF.mk'_apply hx, dite_eq_left hA]
  right_inv r := by
    refine Subtype.ext (funext fun A => funext fun x => ?_)
    by_cases hx : x ∈ A.1
    · exact (ite_eq_left hx).trans (dite_eq_left A.2)
    · exact (ite_eq_right hx).trans (r.2.2.1 A x hx).symm

/-- On a menu, nonnegative numbers with sum one automatically vanish outside it: a probability
distribution `p` on a finite set `B ⊇ A` with `∑_{x ∈ A} p x = 1` is zero on `B \ A` (p. 7). -/
theorem claim_1_3_zero_outside {A B : Finset X} (hAB : A ⊆ B) {p : X → ℝ} (h0 : ∀ x ∈ B, 0 ≤ p x)
    (hB : ∑ x ∈ B, p x = 1) (hA : ∑ x ∈ A, p x = 1) : ∀ x ∈ B, x ∉ A → p x = 0 := by
  classical
  have h1 := Finset.sum_sdiff (f := p) hAB
  rw [hA, hB] at h1
  have h2 : ∑ x ∈ B \ A, p x = 0 := by linarith
  intro x hx hxA
  exact (Finset.sum_eq_zero_iff_of_nonneg fun y hy => h0 y (Finset.mem_sdiff.1 hy).1).1 h2 x
    (Finset.mem_sdiff.2 ⟨hx, hxA⟩)

open Classical in
/-- **Binary choice probabilities** (Strzalecki, p. 7): `ρ(x, y) = ρ(x, {x, y})` for `x ≠ y` and
`ρ(x, x) = 1/2`. -/
noncomputable def SCF.binary (ρ : SCF X) (x y : X) : ℝ := if x = y then 1 / 2 else ρ.P {x, y} x

/-- `ρ(x, x) = 1/2`. -/
theorem SCF.binary_self (ρ : SCF X) (x : X) : ρ.binary x x = 1 / 2 := ite_eq_left rfl

/-- `ρ(x, y) = ρ(x, {x, y})` for `x ≠ y`. -/
theorem SCF.binary_of_ne [DecidableEq X] (ρ : SCF X) {x y : X} (h : x ≠ y) :
    ρ.binary x y = ρ.P {x, y} x := by
  rw [SCF.binary, ite_eq_right h]
  congr!

/-- `ρ(x, y) + ρ(y, x) = 1`, also for `x = y`. -/
theorem SCF.binary_add (ρ : SCF X) (x y : X) : ρ.binary x y + ρ.binary y x = 1 := by
  classical
  by_cases h : x = y
  · subst h
    rw [ρ.binary_self]
    norm_num
  · rw [ρ.binary_of_ne h, ρ.binary_of_ne (Ne.symm h), Finset.pair_comm y x]
    exact ρ.pair_add h

/-- **Axiom 1.14, Positivity** (Strzalecki, p. 16): every alternative of a menu is chosen with
positive probability. -/
def Positivity (ρ : SCF X) : Prop := ∀ A : Finset X, ∀ x ∈ A, 0 < ρ.P A x

/-! ### Strict preferences and distributions over them -/

/-- The set of **strict preferences** of the book (p. 4): complete, transitive and antisymmetric
relations `R`, with `R x y` for `x ≽ y`. -/
abbrev StrictPreference (X : Type*) :=
  {R : X → X → Prop // CE.Foundations.IsStrictPreference R}

/-- The weak relation of a rank function is a strict preference. -/
theorem isStrictPreference_of_injective {R : Type*} [LinearOrder R] {f : X → R}
    (hf : Function.Injective f) : CE.Foundations.IsStrictPreference fun x y => f y ≤ f x :=
  ⟨fun x y => le_total (f y) (f x), fun _ _ _ h1 h2 => h2.trans h1,
    fun _ _ hne h1 h2 => hne (hf (le_antisymm h2 h1))⟩

/-- **Strict preferences and rank functions**: on a finite set the strict preferences of the book
correspond one-to-one to the elements `o` of `StrictUtility X`, where `x ≽ y` iff `o y ≤ o x`. -/
noncomputable def strictPreferenceEquiv [Fintype X] :
    CE.StochasticChoice.StrictUtility X ≃ StrictPreference X :=
  Equiv.ofBijective
    (fun o => ⟨fun x y => o y ≤ o x, isStrictPreference_of_injective o.injective⟩) <| by
      constructor
      · intro o τ h
        refine CE.StochasticChoice.strictUtility_ext_of_lt fun x y => ?_
        have h1 : (o y ≤ o x) = (τ y ≤ τ x) := congrFun (congrFun (congrArg Subtype.val h) x) y
        rw [← not_le, ← not_le, h1]
      · rintro ⟨R, hR⟩
        have hs : IsStrictTotalOrder X (CE.Foundations.StrictPart R) :=
          { irrefl := fun x h => h.2 h.1
            trans := fun _ _ _ h1 h2 => hR.trans.quasitransitive _ _ _ h1 h2
            trichotomous := fun x y h1 h2 => by
              by_contra hne
              exact hR.antisymm x y hne (hR.complete.not_strictPart_iff.1 h2)
                (hR.complete.not_strictPart_iff.1 h1) }
        obtain ⟨o, ho, -⟩ :=
          CE.StochasticChoice.claim_7_1_strict_preferences (CE.Foundations.StrictPart R)
        refine ⟨o, Subtype.ext (funext fun x => funext fun y => propext ?_)⟩
        change o y ≤ o x ↔ R x y
        rw [← not_lt, ← ho y x, hR.complete.not_strictPart_iff]

/-- The defining property of `strictPreferenceEquiv`. -/
theorem strictPreferenceEquiv_apply [Fintype X] (o : CE.StochasticChoice.StrictUtility X)
    (x y : X) : (strictPreferenceEquiv o).1 x y ↔ o y ≤ o x := Iff.rfl

/-- **Definition 1.6** (Strzalecki, p. 11), for a finite set `X`: `ρ` is represented by the
distribution `μ` over strict preferences, `ρ(x, A) = μ(N(x, A))` with `N(x, A)` the set of strict
preferences that rank `x` highest in `A`. -/
abbrev PreferenceRep [Fintype X] [DecidableEq X] (μ : CE.StochasticChoice.StrictUtility X → ℝ)
    (ρ : SCF X) : Prop := CE.StochasticChoice.Rationalizes Set.univ ρ.P μ

/-- **Definition 1.6** (Strzalecki, p. 11): `ρ` is represented by some distribution over strict
preferences. This is `ChoiceProbabilities.Rationalizable` of Chambers and Echenique. -/
abbrev HasPreferenceRep [Fintype X] [DecidableEq X] (ρ : SCF X) : Prop :=
  CE.StochasticChoice.ChoiceProbabilities.Rationalizable ρ

/-- **Definition 1.6 in terms of relations**: a distribution over strict preferences is a function
`μ ≥ 0` on the finite set of complete, transitive, antisymmetric relations with sum one, and
`ρ(x, A)` is the `μ`-probability that `x ≽ y` for all `y ∈ A`. -/
theorem hasPreferenceRep_iff_relations [Fintype X] [DecidableEq X] (ρ : SCF X) :
    HasPreferenceRep ρ ↔ ∃ μ : StrictPreference X → ℝ, (∀ R, 0 ≤ μ R) ∧ ∑ᶠ R, μ R = 1 ∧
      ∀ A : Finset X, ∀ x ∈ A, ρ.P A x =
        ∑ᶠ R ∈ {R : StrictPreference X | ∀ y ∈ A, R.1 x y}, μ R := by
  have key : ∀ (ν : CE.StochasticChoice.StrictUtility X → ℝ) (μ : StrictPreference X → ℝ),
      (∀ o, μ (strictPreferenceEquiv o) = ν o) → ∀ (A : Finset X) (x : X),
        ∑ᶠ R ∈ {R : StrictPreference X | ∀ y ∈ A, R.1 x y}, μ R =
          ∑ o : CE.StochasticChoice.StrictUtility X with ∀ y ∈ A, o y ≤ o x, ν o := by
    intro ν μ h A x
    rw [Finset.sum_filter, ← finsum_eq_sum_of_fintype, ← finsum_comp_equiv strictPreferenceEquiv]
    refine finsum_congr fun o => ?_
    rw [h]
    by_cases hp : ∀ y ∈ A, o y ≤ o x
    · rw [ite_eq_left hp]
      exact (finsum_congr_Prop (eq_true hp) fun _ => rfl).trans (finsum_true _)
    · rw [ite_eq_right hp]
      exact (finsum_congr_Prop (eq_false hp) fun _ => rfl).trans (finsum_false _)
  have hsum : ∀ (ν : CE.StochasticChoice.StrictUtility X → ℝ) (μ : StrictPreference X → ℝ),
      (∀ o, μ (strictPreferenceEquiv o) = ν o) → ∑ᶠ R, μ R = ∑ o, ν o := by
    intro ν μ h
    rw [← finsum_eq_sum_of_fintype, ← finsum_comp_equiv strictPreferenceEquiv]
    exact finsum_congr h
  constructor
  · rintro ⟨ν, ⟨h0, h1⟩, hρ⟩
    have h : ∀ o, (fun R => ν (strictPreferenceEquiv.symm R)) (strictPreferenceEquiv o) = ν o :=
      fun o => congrArg ν (strictPreferenceEquiv.symm_apply_apply o)
    refine ⟨fun R => ν (strictPreferenceEquiv.symm R), fun R => h0 _, (hsum ν _ h).trans h1, ?_⟩
    intro A x hx
    rw [key ν _ h]
    exact hρ A trivial x hx
  · rintro ⟨μ, h0, h1, hρ⟩
    refine ⟨fun o => μ (strictPreferenceEquiv o), ⟨fun o => h0 _, ?_⟩, fun A _ x hx => ?_⟩
    · rw [← h1]
      exact (hsum _ μ fun _ => rfl).symm
    · rw [hρ A x hx]
      exact key _ μ (fun _ => rfl) A x

/-! ### Distributions over utilities and random utility -/

/-- The set `N(x, A)` of utility functions that rationalize the choice of `x` from `A`
(Strzalecki, p. 11). -/
def utilityEvent (A : Finset X) (x : X) : Set (X → ℝ) := {u | ∀ y ∈ A, u y ≤ u x}

/-- **Definition 1.7** (Strzalecki, p. 12): `ρ` is represented by a distribution `μ` over
utilities, `ρ(x, A) = μ(N(x, A))`. -/
def HasUtilityRep (ρ : SCF X) : Prop := ∃ μ : Measure (X → ℝ), IsProbabilityMeasure μ ∧
  ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = μ.real (utilityEvent A x)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The event `N(x, A) = {ω : U_ω(x) ≥ U_ω(y) for all y ∈ A}` (Strzalecki, p. 12). -/
def argmaxEvent (U : Ω → X → ℝ) (A : Finset X) (x : X) : Set Ω := {ω | ∀ y ∈ A, U ω y ≤ U ω x}

/-- **Definition 1.8** (Strzalecki, p. 12): the random utility function `U` on the probability space
`(Ω, P)` represents `ρ`: `ρ(x, A) = P(N(x, A))` for all `A` and `x ∈ A`. -/
structure RURep (P : Measure Ω) (U : Ω → X → ℝ) (ρ : SCF X) : Prop where
  isProb : IsProbabilityMeasure P
  measurable : Measurable U
  prob_eq : ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = P.real (argmaxEvent U A x)

/-- **Definition 1.8** (Strzalecki, p. 12): `ρ` has a random utility representation; for a finite
set `X` this is the book's `ρ ∼ RU`. The probability space may be taken in the universe of `X`
(`RURep.hasRU`). -/
def HasRU (ρ : SCF X) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Ω → X → ℝ), RURep P U ρ

/-- A random utility is **proper** (Strzalecki, p. 14) if on every menu it has a unique maximizer
with probability one. -/
def IsProper (P : Measure Ω) (U : Ω → X → ℝ) : Prop :=
  ∀ A : Finset X, A.Nonempty → ∀ᵐ ω ∂P, ∃! x, x ∈ A ∧ ∀ y ∈ A, U ω y ≤ U ω x

/-- The events `N(x, A)` are measurable. -/
theorem measurableSet_utilityEvent (A : Finset X) (x : X) : MeasurableSet (utilityEvent A x) := by
  have h : utilityEvent A x = ⋂ y ∈ A, {u : X → ℝ | u y ≤ u x} := by
    ext u
    simp [utilityEvent]
  rw [h]
  exact Finset.measurableSet_biInter A fun y _ =>
    measurableSet_le (measurable_pi_apply y) (measurable_pi_apply x)

/-- The events `N(x, A)` are measurable. -/
theorem measurableSet_argmaxEvent {U : Ω → X → ℝ} (hU : Measurable U) (A : Finset X) (x : X) :
    MeasurableSet (argmaxEvent U A x) := hU (measurableSet_utilityEvent A x)

/-- The law of a random utility is a distribution over utilities, and conversely (parts (ii) and
(iii) of Proposition 1.9; `X` is arbitrary). -/
theorem RURep.hasUtilityRep {P : Measure Ω} {U : Ω → X → ℝ} {ρ : SCF X}
    (h : RURep P U ρ) : HasUtilityRep ρ := by
  have := h.isProb
  refine ⟨P.map U, inferInstance, fun A x hx => ?_⟩
  rw [map_measureReal_apply h.measurable (measurableSet_utilityEvent A x)]
  exact h.prob_eq A x hx

/-- **Definitions 1.7 and 1.8 agree** for every set `X`: (ii) iff (iii) in Proposition 1.9. -/
theorem hasUtilityRep_iff_hasRU (ρ : SCF X) : HasUtilityRep ρ ↔ HasRU ρ :=
  ⟨fun ⟨μ, h1, h2⟩ => ⟨X → ℝ, inferInstance, μ, fun u => u, h1, measurable_id, h2⟩,
    fun ⟨_, _, _, _, h⟩ => h.hasUtilityRep⟩

/-- A random utility representation on a probability space in any universe gives `HasRU`. -/
theorem RURep.hasRU {P : Measure Ω} {U : Ω → X → ℝ} {ρ : SCF X}
    (h : RURep P U ρ) : HasRU ρ := (hasUtilityRep_iff_hasRU ρ).1 h.hasUtilityRep

/-! ### Ties -/

/-- A random utility is proper iff every tie `U(x) = U(y)`, `x ≠ y`, has probability zero. -/
theorem isProper_iff {P : Measure Ω} {U : Ω → X → ℝ} :
    IsProper P U ↔ ∀ x y, x ≠ y → ∀ᵐ ω ∂P, U ω x ≠ U ω y := by
  classical
  constructor
  · intro h x y hxy
    filter_upwards [h {x, y} (Finset.insert_nonempty x {y})] with ω hω he
    obtain ⟨z, -, hz⟩ := hω
    have h1 : x = z := hz x ⟨by simp, by simp [he]⟩
    have h2 : y = z := hz y ⟨by simp, by simp [he]⟩
    exact hxy (h1.trans h2.symm)
  · intro h A hA
    have h1 : ∀ᵐ ω ∂P, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → U ω x ≠ U ω y := by
      refine (Filter.eventually_all_finset A).2 fun x _ =>
        (Filter.eventually_all_finset A).2 fun y _ => ?_
      by_cases hxy : x = y
      · exact Filter.Eventually.of_forall fun _ hne => absurd hxy hne
      · exact (h x y hxy).mono fun _ hω _ => hω
    filter_upwards [h1] with ω hω
    obtain ⟨x, hx, hmax⟩ := A.exists_max_image (U ω) hA
    refine ⟨x, ⟨hx, hmax⟩, fun z hz => ?_⟩
    by_contra hne
    exact hω z hz.1 x hx hne (le_antisymm (hmax z hz.1) (hz.2 x hx))

/-- For a countable `X`, a proper random utility is one-to-one with probability one. -/
theorem IsProper.ae_injective [Countable X] {P : Measure Ω} {U : Ω → X → ℝ} (h : IsProper P U) :
    ∀ᵐ ω ∂P, Function.Injective (U ω) := by
  have h1 : ∀ᵐ ω ∂P, ∀ x y, x ≠ y → U ω x ≠ U ω y := by
    refine ae_all_iff.2 fun x => ae_all_iff.2 fun y => ?_
    by_cases hxy : x = y
    · exact Filter.Eventually.of_forall fun _ hne => absurd hxy hne
    · exact (isProper_iff.1 h x y hxy).mono fun _ hω _ => hω
  exact h1.mono fun ω hω x y he => by_contra fun hne => hω x y hne he

/-- **A random utility that represents a stochastic choice function has no ties** (Strzalecki,
pp. 13-14): otherwise a tie would be counted twice and `ρ(x, y) + ρ(y, x) > 1`. The set `X` is
arbitrary. -/
theorem RURep.isProper {P : Measure Ω} {U : Ω → X → ℝ} {ρ : SCF X}
    (h : RURep P U ρ) : IsProper P U := by
  classical
  have := h.isProb
  refine isProper_iff.2 fun x y hxy => ?_
  have hx := measurableSet_argmaxEvent h.measurable {x, y} x
  have hy := measurableSet_argmaxEvent h.measurable {x, y} y
  have h1 := ρ.pair_add hxy
  rw [h.prob_eq _ x (by simp), h.prob_eq _ y (by simp)] at h1
  have h2 := measureReal_union_add_inter (μ := P) (s := argmaxEvent U {x, y} x) hy
  have h3 : argmaxEvent U {x, y} x ∪ argmaxEvent U {x, y} y = Set.univ := by
    ext ω
    simp only [argmaxEvent, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, le_refl, true_and, and_true, Set.mem_univ,
      iff_true]
    exact le_total _ _
  rw [h3, probReal_univ, h1] at h2
  have h4 : P.real (argmaxEvent U {x, y} x ∩ argmaxEvent U {x, y} y) = 0 := by linarith
  rw [measureReal_eq_zero_iff] at h4
  have h5 : ∀ᵐ ω ∂P, ω ∉ argmaxEvent U {x, y} x ∩ argmaxEvent U {x, y} y :=
    measure_eq_zero_iff_ae_notMem.1 h4
  refine h5.mono fun ω hω he => hω ⟨?_, ?_⟩ <;>
    simp [argmaxEvent, he]

/-- With a proper random utility, `x` is a maximizer iff it is the unique one, up to an event of
probability zero. -/
theorem IsProper.real_argmaxEvent {P : Measure Ω} {U : Ω → X → ℝ} (h : IsProper P U)
    {A : Finset X} {x : X} (hx : x ∈ A) :
    P.real (argmaxEvent U A x) = P.real {ω | ∀ y ∈ A, y ≠ x → U ω y < U ω x} := by
  refine measureReal_congr ?_
  filter_upwards [h A ⟨x, hx⟩] with ω hω
  obtain ⟨z, hz, hu⟩ := hω
  refine propext ⟨fun hω y hy hne => ?_, fun hω y hy => ?_⟩
  · refine lt_of_le_of_ne (hω y hy) fun he => hne ?_
    exact (hu y ⟨hy, fun w hw => (hω w hw).trans he.ge⟩).trans (hu x ⟨hx, hω⟩).symm
  · by_cases hne : y = x
    · rw [hne]
    · exact (hω y hy hne).le

/-- The maximum probabilities of a proper random utility sum to one on every menu. -/
theorem IsProper.sum_real_argmaxEvent {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X → ℝ}
    (hU : Measurable U) (h : IsProper P U) {A : Finset X} (hA : A.Nonempty) :
    ∑ x ∈ A, P.real (argmaxEvent U A x) = 1 := by
  have hd : Set.Pairwise (A : Set X) fun x y =>
      AEDisjoint P (argmaxEvent U A x) (argmaxEvent U A y) := by
    intro x hx y hy hxy
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h A hA] with ω hz hω
    obtain ⟨z, -, hu⟩ := hz
    exact hxy ((hu x ⟨hx, hω.1⟩).trans (hu y ⟨hy, hω.2⟩).symm)
  rw [← measureReal_biUnion_finset₀ hd fun x _ =>
    (measurableSet_argmaxEvent hU A x).nullMeasurableSet, ← probReal_univ (μ := P)]
  refine measureReal_congr ?_
  filter_upwards [h A hA] with ω hω
  obtain ⟨z, hz, -⟩ := hω
  refine propext ⟨fun _ => trivial, fun _ => ?_⟩
  exact Set.mem_iUnion₂.2 ⟨z, hz.1, hz.2⟩

/-- **The stochastic choice function of a proper random utility.** -/
noncomputable def scfOfProper (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → X → ℝ)
    (hU : Measurable U) (h : IsProper P U) : SCF X :=
  SCF.mk' (fun A x => P.real (argmaxEvent U A x)) (fun _ _ _ => measureReal_nonneg)
    fun _ hA => h.sum_real_argmaxEvent hU hA

/-- A proper random utility represents the stochastic choice function that it defines. -/
theorem ruRep_scfOfProper (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → X → ℝ)
    (hU : Measurable U) (h : IsProper P U) : RURep P U (scfOfProper P U hU h) :=
  ⟨inferInstance, hU, fun _ _ hx => SCF.mk'_apply hx⟩

/-! ### Additive random utility -/

/-- The distribution of the shocks `ε` is **smooth** (Strzalecki, p. 15): for every finite set `A`
of alternatives the joint distribution of `(ε(x))_{x ∈ A}` is absolutely continuous, that is, has a
density (`isSmooth_iff_density`). -/
def IsSmooth (P : Measure Ω) (ε : Ω → X → ℝ) : Prop :=
  ∀ A : Finset X, P.map (fun ω (x : A) => ε ω x) ≪ volume

/-- **Definition 1.11** (Strzalecki, p. 15): `ρ` is represented by the **additive random utility**
`v(x) + ε(x)`, where `v` is deterministic and the distribution of `ε` is smooth. -/
structure ARURep (P : Measure Ω) (v : X → ℝ) (ε : Ω → X → ℝ) (ρ : SCF X) : Prop where
  ru : RURep P (fun ω x => v x + ε ω x) ρ
  smooth : IsSmooth P ε

/-- **Definition 1.11** (Strzalecki, p. 15): `ρ` has an additive random utility representation, the
book's `ρ ∼ ARU`. -/
def HasARU (ρ : SCF X) : Prop := ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
  (v : X → ℝ) (ε : Ω → X → ℝ), ARURep P v ε ρ

/-- The shocks of an additive random utility are measurable. -/
theorem ARURep.measurable {P : Measure Ω} {v : X → ℝ} {ε : Ω → X → ℝ} {ρ : SCF X}
    (h : ARURep P v ε ρ) : Measurable ε := by
  refine measurable_pi_iff.2 fun x => ?_
  have h1 := (measurable_pi_iff.1 h.ru.measurable x).sub_const (v x)
  simpa using h1

/-- **ARU implies RU**, by definition (Proposition 1.12, first half; `X` arbitrary). -/
theorem HasARU.hasRU {ρ : SCF X} : HasARU ρ → HasRU ρ :=
  fun ⟨Ω, m, P, _, _, h⟩ => ⟨Ω, m, P, _, h.ru⟩

/-- For a finite set `X` it is enough that the joint distribution of all shocks is absolutely
continuous (Strzalecki, p. 15). -/
theorem isSmooth_iff [Fintype X] {P : Measure Ω} {ε : Ω → X → ℝ} (hε : Measurable ε) :
    IsSmooth P ε ↔ P.map ε ≪ volume := by
  classical
  constructor
  · intro h
    have h1 := h Finset.univ
    let e : (X → ℝ) ≃ᵐ ({x // x ∈ (Finset.univ : Finset X)} → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
    have he : MeasurePreserving e volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ => ℝ)
        (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
    have h2 : (fun ω (x : {x // x ∈ (Finset.univ : Finset X)}) => ε ω x) = fun ω => e (ε ω) := by
      funext ω x
      exact (Equiv.piCongrLeft_apply_apply (fun _ => ℝ)
        (Equiv.subtypeUnivEquiv Finset.mem_univ).symm (ε ω) x.1).symm
    have h3 : P.map ε =
        (P.map fun ω (x : {x // x ∈ (Finset.univ : Finset X)}) => ε ω x).map e.symm := by
      rw [h2]
      refine Eq.trans ?_ (Measure.map_map e.symm.measurable (e.measurable.comp hε)).symm
      congr 1
    rw [h3, ← (he.symm e).map_eq]
    exact h1.map e.symm.measurable
  · intro h A
    have hq : Measure.QuasiMeasurePreserving (fun (e : X → ℝ) (x : A) => e x) volume volume := by
      convert Measure.quasiMeasurePreserving_fst.comp
        (volume_preserving_piEquivPiSubtypeProd (fun _ : X => ℝ) (· ∈ A)).quasiMeasurePreserving
      rfl
    have h2 : P.map (fun ω (x : A) => ε ω x) = (P.map ε).map fun (e : X → ℝ) (x : A) => e x := by
      rw [Measure.map_map hq.measurable hε]
      rfl
    rw [h2]
    exact (h.map hq.measurable).trans hq.absolutelyContinuous

/-- **Smooth means that there is a density** (Strzalecki, p. 15), for a finite set `X`. -/
theorem isSmooth_iff_density [Fintype X] {P : Measure Ω} [IsFiniteMeasure P] {ε : Ω → X → ℝ}
    (hε : Measurable ε) : IsSmooth P ε ↔
      ∃ f : (X → ℝ) → ENNReal, Measurable f ∧ P.map ε = volume.withDensity f := by
  rw [isSmooth_iff hε]
  constructor
  · intro h
    exact ⟨_, Measure.measurable_rnDeriv _ _, (Measure.withDensity_rnDeriv_eq _ _ h).symm⟩
  · rintro ⟨f, -, hf⟩
    rw [hf]
    exact withDensity_absolutelyContinuous _ _

/-- The shocks have an **everywhere positive joint density** (Strzalecki, p. 16), for a finite set
`X`. -/
def HasPositiveDensity [Fintype X] (P : Measure Ω) (ε : Ω → X → ℝ) : Prop :=
  ∃ f : (X → ℝ) → ENNReal, Measurable f ∧ (∀ e, 0 < f e) ∧ P.map ε = volume.withDensity f

/-- Shocks with a positive density are smooth. -/
theorem HasPositiveDensity.isSmooth [Fintype X] {P : Measure Ω} {ε : Ω → X → ℝ}
    (h : HasPositiveDensity P ε) (hε : Measurable ε) : IsSmooth P ε := by
  obtain ⟨f, -, -, h⟩ := h
  rw [isSmooth_iff hε, h]
  exact withDensity_absolutelyContinuous _ _

/-- The hyperplane `{e : e(x) - e(y) = c}`, `x ≠ y`, has Lebesgue measure zero. -/
theorem volume_hyperplane {ι : Type*} [Fintype ι] {x y : ι} (hxy : x ≠ y) (c : ℝ) :
    volume {e : ι → ℝ | e x - e y = c} = 0 := by
  classical
  let L : (ι → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) x - LinearMap.proj y
  let e₀ : ι → ℝ := Pi.single x c
  have h0 : L e₀ = c := by simp [L, e₀, hxy.symm]
  let S : AffineSubspace ℝ (ι → ℝ) := AffineSubspace.mk' e₀ (LinearMap.ker L)
  have hS : {e : ι → ℝ | e x - e y = c} = (S : Set (ι → ℝ)) := by
    ext e
    have h1 : e ∈ (S : Set (ι → ℝ)) ↔ L (e - e₀) = 0 := AffineSubspace.mem_mk'
    rw [h1, map_sub, h0, sub_eq_zero]
    rfl
  rw [hS]
  refine Measure.addHaar_affineSubspace volume S fun ht => ?_
  have h2 : (Pi.single x (c + 1) : ι → ℝ) ∈ (S : Set (ι → ℝ)) := by
    rw [ht]
    trivial
  rw [← hS] at h2
  simp [hxy.symm] at h2

/-- **A smooth additive random utility is proper** (Strzalecki, p. 15): ties have probability
zero. -/
theorem IsSmooth.isProper {P : Measure Ω} {ε : Ω → X → ℝ} (hε : Measurable ε)
    (h : IsSmooth P ε) (v : X → ℝ) : IsProper P fun ω x => v x + ε ω x := by
  classical
  refine isProper_iff.2 fun x y hxy => ?_
  let A : Finset X := {x, y}
  have hx : x ∈ A := by simp [A]
  have hy : y ∈ A := by simp [A]
  have hm : Measurable fun ω (z : A) => ε ω z :=
    measurable_pi_iff.2 fun z => measurable_pi_iff.1 hε z
  have h1 := h A (volume_hyperplane (x := (⟨x, hx⟩ : A)) (y := ⟨y, hy⟩)
    (fun he => hxy (congrArg Subtype.val he)) (v y - v x))
  have h2 : ∀ᵐ ω ∂P, ε ω x - ε ω y ≠ v y - v x := ae_of_ae_map hm.aemeasurable
    (measure_eq_zero_iff_ae_notMem.1 h1)
  exact h2.mono fun ω hω he => hω (by linarith)

/-- **Additive random utilities exist**: every `v` and every smooth `ε` define a stochastic choice
function that they represent. -/
theorem exists_aruRep (P : Measure Ω) [IsProbabilityMeasure P] {ε : Ω → X → ℝ}
    (hε : Measurable ε) (h : IsSmooth P ε) (v : X → ℝ) :
    ∃ ρ : SCF X, ARURep P v ε ρ := by
  have hU : Measurable fun ω x => v x + ε ω x :=
    measurable_pi_iff.2 fun x => (measurable_pi_iff.1 hε x).const_add (v x)
  exact ⟨_, ruRep_scfOfProper P _ hU (h.isProper hε v), h⟩

end Strzalecki.RandomUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Three equivalent forms of random utility

Strzalecki, *Stochastic Choice Theory*, Section 1.5 (pp. 10-13): Proposition 1.9, that a
distribution over strict preferences, a distribution over utilities and a random utility function
are the same thing for a finite set `X`; discrete distributions are enough; without variation of the
menu, or with a distribution that depends on the menu, every stochastic choice function has such a
representation; and the version of Proposition 1.9 for a countable set `X`.

Proposition 1.9 rests on `CE.StochasticChoice.claim_7_2_random_utility_iff`. The step that is not
there, that ties have probability zero, is `RURep.isProper`.
-/

namespace Strzalecki.RandomUtility

open MeasureTheory

universe u

variable {X : Type u}

/-! ### Finitely supported laws -/

/-- The measure with mass `p s` at each point `s` of a finite set. -/
noncomputable def finiteLaw {S : Type*} [Fintype S] [MeasurableSpace S] (p : S → ℝ) : Measure S :=
  ∑ s, ENNReal.ofReal (p s) • Measure.dirac s

open Classical in
/-- The probability of an event under a finitely supported law. -/
theorem finiteLaw_real {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {p : S → ℝ} (h0 : ∀ s, 0 ≤ p s) (T : Set S) :
    (finiteLaw p).real T = ∑ s with s ∈ T, p s := by
  have h1 : finiteLaw p T = ENNReal.ofReal (∑ s with s ∈ T, p s) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun s _ => h0 s, Finset.sum_filter]
    simp only [finiteLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Measure.dirac_apply]
    by_cases hs : s ∈ T <;> simp [hs]
  rw [measureReal_def, h1, ENNReal.toReal_ofReal (Finset.sum_nonneg fun s _ => h0 s)]

/-- The probability of an event given by a decidable property under a finitely supported law. -/
theorem finiteLaw_real_setOf {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {p : S → ℝ} (h0 : ∀ s, 0 ≤ p s) (q : S → Prop)
    [DecidablePred q] : (finiteLaw p).real {s | q s} = ∑ s with q s, p s := by
  classical
  rw [finiteLaw_real h0, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : q s
  · rw [ite_eq_left hs, ite_eq_left (show s ∈ {s | q s} from hs)]
  · rw [ite_eq_right hs, ite_eq_right (show s ∉ {s | q s} from hs)]

/-- A finitely supported law with total mass one is a probability measure. -/
theorem isProbabilityMeasure_finiteLaw {S : Type*} [Fintype S] [MeasurableSpace S] {p : S → ℝ}
    (h0 : ∀ s, 0 ≤ p s) (h1 : ∑ s, p s = 1) : IsProbabilityMeasure (finiteLaw p) := by
  refine ⟨?_⟩
  simp only [finiteLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => h0 s, h1, ENNReal.ofReal_one]

/-! ### Proposition 1.9 -/

/-- **Proposition 1.9, (i) implies (ii)** (Strzalecki, p. 12). -/
theorem proposition_1_9_i_ii [Fintype X] [DecidableEq X] {ρ : SCF X} (h : HasPreferenceRep ρ) :
    HasUtilityRep ρ := by
  obtain ⟨S, m, μ, U, h1, h2, -, h4⟩ :=
    (CE.StochasticChoice.claim_7_2_random_utility_iff ρ).1 h
  exact (RURep.mk (U := fun s x => U x s) h1 (measurable_pi_iff.2 h2) h4).hasUtilityRep

/-- **Proposition 1.9, (iii) implies (i)** (Strzalecki, p. 13), for a random utility on a
probability space in any universe. -/
theorem RURep.hasPreferenceRep [Fintype X] [DecidableEq X] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → X → ℝ} {ρ : SCF X} (h : RURep P U ρ) : HasPreferenceRep ρ := by
  have := h.isProb
  obtain ⟨C, hC, hP⟩ := CE.StochasticChoice.claim_7_2_random_utility P (fun x ω => U ω x)
    (fun x => measurable_pi_iff.1 h.measurable x) h.isProper.ae_injective
  have h1 : C = ρ := SCF.ext_of_mem fun A x hx => (hP A x hx).trans (h.prob_eq A x hx).symm
  exact h1 ▸ hC

/-- **Proposition 1.9** (Strzalecki, p. 12; Block and Marschak). For a finite set `X` the following
are equivalent: (i) `ρ` is represented by a distribution over strict preferences, (ii) `ρ` is
represented by a distribution over utilities, (iii) `ρ` has a random utility representation. The
book writes `ρ ∼ RU` in this case. -/
theorem proposition_1_9 [Fintype X] [DecidableEq X] (ρ : SCF X) :
    List.TFAE [HasPreferenceRep ρ, HasUtilityRep ρ, HasRU ρ] := by
  tfae_have 1 → 2 := proposition_1_9_i_ii
  tfae_have 2 → 3 := (hasUtilityRep_iff_hasRU ρ).1
  tfae_have 3 → 1 := fun ⟨_, _, _, _, h⟩ => h.hasPreferenceRep
  tfae_finish

/-- **Proposition 1.9, (i) iff (iii)** (Strzalecki, p. 12). -/
theorem hasPreferenceRep_iff_hasRU [Fintype X] [DecidableEq X] (ρ : SCF X) :
    HasPreferenceRep ρ ↔ HasRU ρ := (proposition_1_9 ρ).out 1 3

/-- The two descriptions of the event `N(x, A)` (Strzalecki, p. 11): `u(x) ≥ u(y)` for all `y ∈ A`,
and `u(x) = max_{y ∈ A} u(y)`. -/
theorem claim_1_5_event_max {A : Finset X} {x : X} (hx : x ∈ A) :
    utilityEvent A x = {u | u x = A.sup' ⟨x, hx⟩ u} := by
  ext u
  constructor
  · intro h
    exact le_antisymm (Finset.le_sup' u hx) (Finset.sup'_le _ _ h)
  · intro h y hy
    exact (Finset.le_sup' u hy).trans (le_of_eq h.symm)

/-- **The utilities that represent a given strict preference form an open set** (Strzalecki, p. 13),
for a finite set `X`. -/
theorem claim_1_5_open [Finite X] (R : StrictPreference X) :
    IsOpen {u : X → ℝ | ∀ x y, R.1 x y ↔ u y ≤ u x} := by
  have h : {u : X → ℝ | ∀ x y, R.1 x y ↔ u y ≤ u x} =
      ⋂ x, ⋂ y, ⋂ _ : ¬ R.1 y x, {u : X → ℝ | u y < u x} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h x y hxy
      exact not_le.1 fun hle => hxy ((h y x).2 hle)
    · intro h x y
      constructor
      · intro hxy
        by_cases hyx : R.1 y x
        · by_cases he : x = y
          · rw [he]
          · exact absurd hyx (R.2.antisymm x y he hxy)
        · exact (h x y hyx).le
      · intro hle
        by_contra hn
        exact absurd (h y x hn) (not_lt.2 hle)
  rw [h]
  exact isOpen_iInter_of_finite fun x => isOpen_iInter_of_finite fun y =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply y) (continuous_apply x)

open Classical in
/-- **Discrete distributions are enough** (Strzalecki, p. 11): for a finite set `X`, a random
utility representation can be replaced by a distribution on a finite set `T` of utility functions,
all of them one-to-one. -/
theorem claim_1_5_discrete [Fintype X] (ρ : SCF X) :
    HasRU ρ ↔ ∃ (T : Finset (X → ℝ)) (w : (X → ℝ) → ℝ), (∀ u ∈ T, Function.Injective u) ∧
      (∀ u ∈ T, 0 ≤ w u) ∧ ∑ u ∈ T, w u = 1 ∧
        ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = ∑ u ∈ T with ∀ y ∈ A, u y ≤ u x, w u := by
  constructor
  · intro h
    obtain ⟨ν, ⟨h0, h1⟩, hρ⟩ := (hasPreferenceRep_iff_hasRU ρ).2 h
    let e : CE.StochasticChoice.StrictUtility X ↪ (X → ℝ) :=
      ⟨fun o x => ((o x : ℕ) : ℝ), fun o τ h => Equiv.ext fun x =>
        Fin.ext (Nat.cast_injective (congrFun h x))⟩
    have he : ∀ o, Function.extend e ν 0 (e o) = ν o := fun o => e.injective.extend_apply ν 0 o
    refine ⟨Finset.univ.map e, Function.extend e ν 0, ?_, ?_, ?_, fun A x hx => ?_⟩
    · intro u hu
      obtain ⟨o, -, rfl⟩ := Finset.mem_map.1 hu
      exact fun x y hxy => o.injective (Fin.ext (Nat.cast_injective hxy))
    · intro u hu
      obtain ⟨o, -, rfl⟩ := Finset.mem_map.1 hu
      rw [he]
      exact h0 o
    · rw [Finset.sum_map, ← h1]
      exact Finset.sum_congr rfl fun o _ => he o
    · rw [hρ A trivial x hx, Finset.sum_filter, Finset.sum_filter, Finset.sum_map]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [he]
      have h2 : (∀ y ∈ A, e o y ≤ e o x) ↔ ∀ y ∈ A, o y ≤ o x :=
        forall₂_congr fun y _ => Nat.cast_le (α := ℝ)
      by_cases hp : ∀ y ∈ A, o y ≤ o x
      · rw [ite_eq_left hp, ite_eq_left (h2.2 hp)]
      · rw [ite_eq_right hp, ite_eq_right fun h => hp (h2.1 h)]
  · rintro ⟨T, w, -, h0, h1, hρ⟩
    have h0' : ∀ s : T, 0 ≤ w s := fun s => h0 s s.2
    have := isProbabilityMeasure_finiteLaw h0' ((Finset.sum_coe_sort T w).trans h1)
    refine RURep.hasRU (P := finiteLaw fun s : T => w s) (U := fun s => s.1)
      ⟨this, measurable_subtype_coe, fun A x hx => ?_⟩
    rw [finiteLaw_real h0', hρ A x hx, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hp : ∀ y ∈ A, s.1 y ≤ s.1 x
    · rw [ite_eq_left hp, ite_eq_left (show s ∈ argmaxEvent (fun s : T => s.1) A x from hp)]
    · rw [ite_eq_right hp, ite_eq_right (show s ∉ argmaxEvent (fun s : T => s.1) A x from hp)]

/-! ### The role of menu variation -/

/-- Every alternative of a finite set is on top of some strict preference. -/
theorem exists_top_strictUtility [Fintype X] (x : X) :
    ∃ o : CE.StochasticChoice.StrictUtility X, ∀ y, o y ≤ o x := by
  classical
  have : Nonempty X := ⟨x⟩
  let o₀ : CE.StochasticChoice.StrictUtility X := Fintype.equivFin X
  obtain ⟨z, hz⟩ := Finite.exists_max o₀
  refine ⟨(Equiv.swap x z).trans o₀, fun y => ?_⟩
  simp only [Equiv.trans_apply, Equiv.swap_apply_left]
  exact hz _

/-- The distribution of the strict preference `p i`, where `i` has the finite distribution `w`. -/
def mixPreference [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (p : ι → CE.StochasticChoice.StrictUtility X) : CE.StochasticChoice.StrictUtility X → ℝ :=
  fun o => ∑ i, if p i = o then w i else 0

/-- Probabilities under the distribution of a random strict preference. -/
theorem sum_mixPreference [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (p : ι → CE.StochasticChoice.StrictUtility X)
    (q : CE.StochasticChoice.StrictUtility X → Prop) [DecidablePred q] :
    ∑ o with q o, mixPreference w p o = ∑ i with q (p i), w i := by
  simp only [mixPreference]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- The distribution of a random strict preference is a distribution over strict preferences. -/
theorem isPreferenceDistribution_mixPreference [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι]
    {w : ι → ℝ} (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (p : ι → CE.StochasticChoice.StrictUtility X) :
    CE.StochasticChoice.IsPreferenceDistribution (mixPreference w p) := by
  refine ⟨fun o => Finset.sum_nonneg fun i _ => ?_, ?_⟩
  · split_ifs
    · exact h0 i
    · exact le_rfl
  · have h := sum_mixPreference w p fun _ => True
    simpa [h1] using h

/-- **One menu is not enough to refute the model** (Strzalecki, p. 11): every probability
distribution `p` on one menu `A` is generated by a distribution over strict preferences. -/
theorem claim_1_5_one_menu [Fintype X] [DecidableEq X] {A : Finset X} {p : X → ℝ}
    (h0 : ∀ x ∈ A, 0 ≤ p x) (h1 : ∑ x ∈ A, p x = 1) :
    ∃ ν : CE.StochasticChoice.StrictUtility X → ℝ,
      CE.StochasticChoice.IsPreferenceDistribution ν ∧ ∀ x ∈ A, p x =
        ∑ o : CE.StochasticChoice.StrictUtility X with ∀ y ∈ A, o y ≤ o x, ν o := by
  choose t ht using exists_top_strictUtility (X := X)
  refine ⟨fun o => ∑ z ∈ A, if t z = o then p z else 0, ⟨fun o => ?_, ?_⟩, fun x hx => ?_⟩
  · refine Finset.sum_nonneg fun z hz => ?_
    split_ifs
    · exact h0 z hz
    · exact le_rfl
  · rw [Finset.sum_comm, ← h1]
    exact Finset.sum_congr rfl fun z _ => by simp
  · rw [Finset.sum_comm]
    have h2 : ∀ z ∈ A, (∑ o : CE.StochasticChoice.StrictUtility X with ∀ y ∈ A, o y ≤ o x,
        if t z = o then p z else 0) = if z = x then p z else 0 := by
      intro z hz
      rw [Finset.sum_ite_eq]
      by_cases hzx : z = x
      · subst hzx
        simp [ht z]
      · have h3 : ¬ ∀ y ∈ A, t z y ≤ t z x := fun h =>
          hzx ((t z).injective (le_antisymm (h z hz) (ht z x)))
        simp [h3, hzx]
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' A x p, ite_eq_left hx]

/-- **If the distribution over preferences may depend on the menu, every stochastic choice function
can be explained** (Strzalecki, p. 11, "why?"). -/
theorem claim_1_5_menu_dependent [Fintype X] [DecidableEq X] (ρ : SCF X) :
    ∃ ν : Menu X → CE.StochasticChoice.StrictUtility X → ℝ,
      (∀ A, CE.StochasticChoice.IsPreferenceDistribution (ν A)) ∧
        ∀ A : Menu X, ∀ x ∈ A.1, ρ.P A.1 x =
          ∑ o : CE.StochasticChoice.StrictUtility X with ∀ y ∈ A.1, o y ≤ o x, ν A o := by
  choose ν h1 h2 using fun A : Menu X =>
    claim_1_5_one_menu (fun x _ => ρ.nonneg A.1 x) (ρ.sum_eq_one A.1 A.2)
  exact ⟨ν, h1, h2⟩

/-- **The assumption that the distribution does not depend on the menu has content** (Strzalecki,
p. 11): on four alternatives there is a stochastic choice function without a random utility
representation, `CE.StochasticChoice.regularExample`. -/
theorem claim_1_5_invariance_has_content : ∃ ρ : SCF (Fin 4), ¬ HasRU ρ :=
  ⟨CE.StochasticChoice.regularExample, fun h =>
    CE.StochasticChoice.claim_7_1_regular_not_rationalizable.2.2
      ((hasPreferenceRep_iff_hasRU _).2 h)⟩

/-! ### Countable sets of alternatives -/

/-- There is a strict preference on every countable set. -/
theorem nonempty_strictPreference [Countable X] : Nonempty (StrictPreference X) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat X
  exact ⟨⟨_, isStrictPreference_of_injective he⟩⟩

/-- **Proposition 1.9 for a countable set `X`** (Strzalecki, p. 13; Cohen): `ρ` has a random utility
representation iff there is a probability measure `μ` on the set of strict preferences with
`ρ(x, A) = μ({≽ : x ≽ y for all y ∈ A})`. The σ-algebra on the set of strict preferences is the one
generated by the events `{≽ : x ≽ y}`. -/
theorem claim_1_5_countable [Countable X] (ρ : SCF X) :
    HasRU ρ ↔ ∃ μ : Measure (StrictPreference X), IsProbabilityMeasure μ ∧
      ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = μ.real {R | ∀ y ∈ A, R.1 x y} := by
  have hmeas : ∀ x y, MeasurableSet {R : StrictPreference X | R.1 x y} := fun x y =>
    measurableSet_setOfPred.2
      ((measurable_pi_iff.1 (measurable_pi_iff.1 measurable_subtype_coe x)) y)
  have hN : ∀ (A : Finset X) (x : X),
      MeasurableSet {R : StrictPreference X | ∀ y ∈ A, R.1 x y} := by
    intro A x
    have h : {R : StrictPreference X | ∀ y ∈ A, R.1 x y} = ⋂ y ∈ A, {R | R.1 x y} := by
      ext R
      simp
    rw [h]
    exact Finset.measurableSet_biInter A fun y _ => hmeas x y
  constructor
  · rintro ⟨Ω, m, P, U, h⟩
    have := h.isProb
    obtain ⟨R₀⟩ := nonempty_strictPreference (X := X)
    let F : Ω → X → X → Prop := fun ω x y =>
      (Function.Injective (U ω) ∧ U ω y ≤ U ω x) ∨ (¬ Function.Injective (U ω) ∧ R₀.1 x y)
    have hF : ∀ ω, CE.Foundations.IsStrictPreference (F ω) := by
      intro ω
      by_cases hi : Function.Injective (U ω)
      · have h1 : F ω = fun x y => U ω y ≤ U ω x := by
          funext x y
          simp [F, hi]
        rw [h1]
        exact isStrictPreference_of_injective hi
      · have h1 : F ω = R₀.1 := by
          funext x y
          simp [F, hi]
        rw [h1]
        exact R₀.2
    have hUx : ∀ x, Measurable fun ω => U ω x := measurable_pi_iff.1 h.measurable
    have hinj : MeasurableSet {ω | Function.Injective (U ω)} := by
      have h1 : {ω | Function.Injective (U ω)} = ⋂ x, ⋂ y, ⋂ _ : x ≠ y, {ω | U ω x = U ω y}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
        exact ⟨fun hi x y hne he => hne (hi he),
          fun hi x y he => by_contra fun hne => hi x y hne he⟩
      rw [h1]
      exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
        MeasurableSet.iInter fun _ => (measurableSet_eq_fun (hUx x) (hUx y)).compl
    have hG : Measurable fun ω => (⟨F ω, hF ω⟩ : StrictPreference X) := by
      refine Measurable.subtype_mk (measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => ?_)
      refine measurableSet_setOfPred.1 ?_
      exact (hinj.inter (measurableSet_le (hUx y) (hUx x))).union
        (hinj.compl.inter (MeasurableSet.const _))
    refine ⟨P.map fun ω => ⟨F ω, hF ω⟩, inferInstance, fun A x hx => ?_⟩
    rw [map_measureReal_apply hG (hN A x), h.prob_eq A x hx]
    refine measureReal_congr ?_
    filter_upwards [h.isProper.ae_injective] with ω hω
    refine propext (forall₂_congr fun y _ => ?_)
    simp [F, hω]
  · rintro ⟨μ, hμ, hρ⟩
    obtain ⟨e, he⟩ := Countable.exists_injective_nat X
    classical
    let V : StrictPreference X → X → ENNReal := fun R x =>
      ∑' z, if R.1 x z then (2⁻¹ : ENNReal) ^ e z else 0
    have hfin : ∀ R x, V R x ≠ ⊤ := by
      intro R x
      refine ne_top_of_le_ne_top (b := ∑' n : ℕ, (2⁻¹ : ENNReal) ^ n) ?_ ?_
      · rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
        exact ENNReal.ofNat_ne_top
      · refine le_trans (ENNReal.tsum_le_tsum fun z => ?_)
          (ENNReal.tsum_comp_le_tsum_of_injective he fun n => (2⁻¹ : ENNReal) ^ n)
        split_ifs
        · exact le_rfl
        · exact zero_le
    have hle : ∀ (R : StrictPreference X) (x y : X), (V R y).toReal ≤ (V R x).toReal ↔ R.1 x y := by
      intro R x y
      have hmono : ∀ a b, R.1 a b → ∀ z, (if R.1 b z then (2⁻¹ : ENNReal) ^ e z else 0) ≤
          if R.1 a z then (2⁻¹ : ENNReal) ^ e z else 0 := by
        intro a b hab z
        by_cases hz : R.1 b z
        · rw [ite_eq_left hz, ite_eq_left (R.2.trans a b z hab hz)]
        · rw [ite_eq_right hz]
          exact zero_le
      rw [ENNReal.toReal_le_toReal (hfin R y) (hfin R x)]
      constructor
      · intro hxy
        by_contra hn
        have hyx := (R.2.complete x y).resolve_left hn
        refine absurd hxy (not_le.2 ?_)
        refine ENNReal.tsum_lt_tsum (i := y) (hfin R x) (hmono y x hyx) ?_
        rw [ite_eq_right hn, ite_eq_left ((R.2.complete y y).elim id id)]
        exact ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _
      · exact fun hxy => ENNReal.tsum_le_tsum (hmono x y hxy)
    have hVm : Measurable fun R x => (V R x).toReal := by
      refine measurable_pi_iff.2 fun x => ENNReal.measurable_toReal.comp ?_
      exact Measurable.tsum fun z => Measurable.ite (hmeas x z) measurable_const
        measurable_const
    refine RURep.hasRU (P := μ) (U := fun R x => (V R x).toReal) ⟨hμ, hVm, fun A x hx => ?_⟩
    rw [hρ A x hx]
    congr 1
    ext R
    exact forall₂_congr fun y _ => (hle R x y).symm

end Strzalecki.RandomUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Deterministic choice

Strzalecki, *Stochastic Choice Theory*, Section 1.2 (pp. 4-6): choice functions, Sen's condition
alpha (Axiom 1.1), Proposition 1.2 and its version for a domain that contains only pairs and
triples, choice correspondences, utility functions, and Proposition 1.3.

Departure: the text says that a comparison of utility differences can always be reversed by another
utility function for the same preference. This is false if one of the two intervals contains the
other; `claim_1_2_intensity` has the exact condition.
-/

namespace Strzalecki.RandomUtility

variable {X : Type*}

/-! ### Choice functions and Proposition 1.2 -/

/-- A single-valued **choice function** (Strzalecki, p. 4): it selects an element from every
menu. -/
structure ChoiceFunction (X : Type*) where
  /-- the chosen alternative `χ(A)` -/
  choice : Menu X → X
  mem : ∀ A : Menu X, choice A ∈ A.1

/-- **Axiom 1.1, Sen's α** (Strzalecki, p. 5): if `x ∈ A ⊆ B` and `x` is chosen from `B`, then `x`
is chosen from `A`. -/
def SenAlpha (χ : ChoiceFunction X) : Prop :=
  ∀ A B : Menu X, A.1 ⊆ B.1 → ∀ x ∈ A.1, x = χ.choice B → x = χ.choice A

/-- The relation `R` **represents** the choice function `χ` (Strzalecki, p. 4): `χ(A)` is the
highest ranked element of `A`, for every menu `A`. -/
def RepresentsChoice (R : X → X → Prop) (χ : ChoiceFunction X) : Prop :=
  ∀ A : Menu X, ∀ y ∈ A.1, R (χ.choice A) y

/-- **Proposition 1.2 for a smaller domain** (Strzalecki, p. 5): the domain `D` of the choice
function `c` may be any family of menus that contains all pairs and all triples. Sen's α holds on
`D` iff some strict preference represents `c` on `D`, and that preference is unique. -/
theorem claim_1_2_pairs_triples [DecidableEq X] {D : Set (Finset X)} {c : Finset X → X}
    (hc : ∀ A ∈ D, c A ∈ A) (h2 : ∀ x y, x ≠ y → {x, y} ∈ D)
    (h3 : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → {x, y, z} ∈ D) :
    ((∀ A ∈ D, ∀ B ∈ D, A ⊆ B → ∀ x ∈ A, x = c B → x = c A) ↔
      ∃ R : X → X → Prop, CE.Foundations.IsStrictPreference R ∧ ∀ A ∈ D, ∀ y ∈ A, R (c A) y) ∧
    ∀ R S : X → X → Prop, CE.Foundations.IsStrictPreference R →
      CE.Foundations.IsStrictPreference S → (∀ A ∈ D, ∀ y ∈ A, R (c A) y) →
        (∀ A ∈ D, ∀ y ∈ A, S (c A) y) → R = S := by
  constructor
  · constructor
    · intro hα
      let R : X → X → Prop := fun x y => x = y ∨ c {x, y} = x
      have hsub : ∀ {x y : X} {A : Finset X}, A ∈ D → x ∈ A → y ∈ A → x ≠ y → c A = x →
          c {x, y} = x := by
        intro x y A hA hx hy hxy h
        refine (hα {x, y} (h2 x y hxy) A hA ?_ x (by simp) h.symm).symm
        exact Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy)
      refine ⟨R, ⟨fun x y => ?_, fun x y z hxy hyz => ?_, fun x y hne hxy hyx => ?_⟩, ?_⟩
      · by_cases hxy : x = y
        · exact Or.inl (Or.inl hxy)
        · have h := hc {x, y} (h2 x y hxy)
          rw [Finset.mem_insert, Finset.mem_singleton] at h
          refine h.imp Or.inr fun h => Or.inr ?_
          rwa [Finset.pair_comm]
      · by_cases h1 : x = y
        · exact h1 ▸ hyz
        by_cases h4 : y = z
        · exact h4 ▸ hxy
        by_cases h5 : x = z
        · exact Or.inl h5
        have hxy := hxy.resolve_left h1
        have hyz := hyz.resolve_left h4
        have hT := h3 x y z h1 h4 h5
        have h := hc _ hT
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · exact Or.inr (hsub hT (by simp) (by simp) h5 h)
        · have := hsub hT (x := y) (y := x) (by simp) (by simp) (Ne.symm h1) h
          rw [Finset.pair_comm, hxy] at this
          exact absurd this h1
        · have := hsub hT (x := z) (y := y) (by simp) (by simp) (Ne.symm h4) h
          rw [Finset.pair_comm, hyz] at this
          exact absurd this h4
      · have hxy := hxy.resolve_left hne
        have hyx := hyx.resolve_left (Ne.symm hne)
        rw [Finset.pair_comm, hxy] at hyx
        exact hne hyx
      · intro A hA y hy
        by_cases h : c A = y
        · exact Or.inl h
        · exact Or.inr (hsub hA (hc A hA) hy h rfl)
    · rintro ⟨R, hR, hrep⟩ A hA B hB hAB x hx hxB
      by_contra hne
      refine hR.antisymm x (c A) hne ?_ (hrep A hA x hx)
      rw [hxB]
      exact hrep B hB _ (hAB (hc A hA))
  · have key : ∀ R S : X → X → Prop, CE.Foundations.IsStrictPreference R →
        CE.Foundations.IsStrictPreference S → (∀ A ∈ D, ∀ y ∈ A, R (c A) y) →
          (∀ A ∈ D, ∀ y ∈ A, S (c A) y) → ∀ x y, R x y → S x y := by
      intro R S hR hS h h' x y hxy
      by_cases hne : x = y
      · subst hne
        exact (hS.complete x x).elim id id
      have hD := h2 x y hne
      have hm := hc _ hD
      rw [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm
      · have := h' _ hD y (by simp)
        rwa [hm] at this
      · have := h _ hD x (by simp)
        rw [hm] at this
        exact absurd this (hR.antisymm x y hne hxy)
    intro R S hR hS h h'
    funext x y
    exact propext ⟨key R S hR hS h h' x y, key S R hS hR h' h x y⟩

/-- **Proposition 1.2** (Strzalecki, p. 5). A choice function satisfies Sen's α iff there is a
strict preference that represents it, and that preference is unique. The set `X` is arbitrary. -/
theorem proposition_1_2 (χ : ChoiceFunction X) :
    (SenAlpha χ ↔ ∃ R, CE.Foundations.IsStrictPreference R ∧ RepresentsChoice R χ) ∧
      ∀ R S, CE.Foundations.IsStrictPreference R → CE.Foundations.IsStrictPreference S →
        RepresentsChoice R χ → RepresentsChoice S χ → R = S := by
  classical
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    let c : Finset X → X := fun A => if h : A.Nonempty then χ.choice ⟨A, h⟩ else x₀
    have hcA : ∀ A : Menu X, c A.1 = χ.choice A := fun A => dite_eq_left A.2
    obtain ⟨h1, h2⟩ := claim_1_2_pairs_triples (D := {A | A.Nonempty}) (c := c)
      (fun A hA => by rw [hcA ⟨A, hA⟩]; exact χ.mem ⟨A, hA⟩)
      (fun x y _ => Finset.insert_nonempty _ _) fun x y z _ _ _ => Finset.insert_nonempty _ _
    have h3 : ∀ R : X → X → Prop,
        RepresentsChoice R χ ↔ ∀ A ∈ {A : Finset X | A.Nonempty}, ∀ y ∈ A, R (c A) y :=
      fun R => ⟨fun h A hA y hy => by rw [hcA ⟨A, hA⟩]; exact h ⟨A, hA⟩ y hy,
        fun h A y hy => by rw [← hcA A]; exact h A.1 A.2 y hy⟩
    have h4 : SenAlpha χ ↔ ∀ A ∈ {A : Finset X | A.Nonempty}, ∀ B ∈ {A : Finset X | A.Nonempty},
        A ⊆ B → ∀ x ∈ A, x = c B → x = c A :=
      ⟨fun h A hA B hB => by rw [hcA ⟨A, hA⟩, hcA ⟨B, hB⟩]; exact h ⟨A, hA⟩ ⟨B, hB⟩,
        fun h A B => by rw [← hcA A, ← hcA B]; exact h A.1 A.2 B.1 B.2⟩
    simp only [h3, h4]
    exact ⟨h1, h2⟩
  · have hX' : IsEmpty X := not_nonempty_iff.1 hX
    refine ⟨⟨fun _ => ⟨fun _ _ => True, ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩,
      fun _ y => isEmptyElim y⟩, fun _ _ _ _ x => isEmptyElim x⟩, fun R S _ _ _ _ => ?_⟩
    funext x
    exact isEmptyElim x

/-- **There are choice functions that no strict preference represents** (Strzalecki, p. 5): on
`{0, 1, 2}` choose `1` from `{0, 1, 2}` and the smallest number from every other menu. -/
theorem claim_1_2_irrational : ∃ χ : ChoiceFunction (Fin 3),
    ¬ ∃ R, CE.Foundations.IsStrictPreference R ∧ RepresentsChoice R χ := by
  refine ⟨⟨fun A => if A.1 = {0, 1} then 0 else if A.1 = {0, 1, 2} then 1 else A.1.min' A.2,
    fun A => ?_⟩, fun h => ?_⟩
  · split_ifs with h1 h2
    · simp [h1]
    · simp [h2]
    · exact A.1.min'_mem A.2
  · have h1 := (proposition_1_2 _).1.2 h ⟨{0, 1}, by simp⟩ ⟨{0, 1, 2}, by simp⟩ (by decide) 1
      (by decide) (by decide)
    exact absurd h1 (by decide)

/-- Every alternative of an arbitrary set is on top of some strict preference. -/
theorem exists_top_strictPreference (x : X) : ∃ R : StrictPreference X, ∀ y, R.1 x y := by
  classical
  let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
  refine ⟨⟨fun a b => a = x ∨ (b ≠ x ∧ a ≤ b), ?_, ?_, ?_⟩, fun y => Or.inl rfl⟩
  · intro a b
    by_cases ha : a = x
    · exact Or.inl (Or.inl ha)
    by_cases hb : b = x
    · exact Or.inr (Or.inl hb)
    exact (le_total a b).imp (fun h => Or.inr ⟨hb, h⟩) fun h => Or.inr ⟨ha, h⟩
  · rintro a b c (rfl | ⟨hb, hab⟩) hbc
    · exact Or.inl rfl
    · obtain ⟨hc, hbc⟩ := hbc.resolve_left hb
      exact Or.inr ⟨hc, hab.trans hbc⟩
  · rintro a b hne (rfl | ⟨hb, hab⟩) hba
    · exact (hba.resolve_left (Ne.symm hne)).1 rfl
    · exact hne (le_antisymm hab (hba.resolve_left hb).2)

/-- **With preferences that depend on the menu every choice function can be explained**
(Strzalecki, p. 5), so the model without menu dependence has content. -/
theorem claim_1_2_menu_dependent (χ : ChoiceFunction X) :
    ∃ R : Menu X → StrictPreference X, ∀ A : Menu X, ∀ y ∈ A.1, (R A).1 (χ.choice A) y := by
  choose R hR using fun A : Menu X => exists_top_strictPreference (χ.choice A)
  exact ⟨R, fun A y _ => hR A y⟩

/-! ### Choice correspondences -/

/-- **Choice correspondences** (Strzalecki, p. 5). Let `c(A)` be a nonempty subset of `A` for every
menu `A`. Then `c` selects the best elements of a complete and transitive preference iff it
satisfies Sen's α and Sen's β, and iff it satisfies the weak axiom of revealed preference. -/
theorem claim_1_2_correspondence [DecidableEq X] {c : Finset X → Finset X} (hs : ∀ A, c A ⊆ A)
    (hn : ∀ A : Finset X, A.Nonempty → (c A).Nonempty) :
    List.TFAE [
      ∃ R : X → X → Prop, CE.Foundations.IsPreference R ∧
        ∀ (A : Finset X) (x : X), x ∈ c A ↔ x ∈ A ∧ ∀ y ∈ A, R x y,
      (∀ A B : Finset X, A ⊆ B → ∀ x ∈ A, x ∈ c B → x ∈ c A) ∧
        ∀ A B : Finset X, A ⊆ B → ∀ x ∈ c A, ∀ y ∈ c A, y ∈ c B → x ∈ c B,
      ∀ A B : Finset X, ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, x ∈ c A → y ∈ c B → x ∈ c B] := by
  have hpair : ∀ {x y : X} {A : Finset X}, x ∈ A → y ∈ A → {x, y} ⊆ A := fun hx hy =>
    Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy)
  tfae_have 1 → 3 := by
    rintro ⟨R, hR, h⟩ A B x hx y hy hxA hyB
    rw [Finset.mem_inter] at hx hy
    exact (h B x).2 ⟨hx.2, fun z hz =>
      hR.trans x y z (((h A x).1 hxA).2 y hy.1) (((h B y).1 hyB).2 z hz)⟩
  tfae_have 3 → 2 := by
    intro h
    refine ⟨fun A B hAB x hx hxB => ?_, fun A B hAB x hx y hy hyB => ?_⟩
    · obtain ⟨y, hy⟩ := hn A ⟨x, hx⟩
      exact h B A x (Finset.mem_inter.2 ⟨hAB hx, hx⟩) y
        (Finset.mem_inter.2 ⟨hAB (hs A hy), hs A hy⟩) hxB hy
    · exact h A B x (Finset.mem_inter.2 ⟨hs A hx, hAB (hs A hx)⟩) y
        (Finset.mem_inter.2 ⟨hs A hy, hs B hyB⟩) hx hyB
  tfae_have 2 → 1 := by
    rintro ⟨hα, hβ⟩
    refine ⟨fun x y => x ∈ c {x, y}, ⟨fun x y => ?_, fun x y z hxy hyz => ?_⟩, fun A x => ?_⟩
    · obtain ⟨z, hz⟩ := hn {x, y} (Finset.insert_nonempty _ _)
      have h := hs _ hz
      rw [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact Or.inl hz
      · exact Or.inr (by rwa [Finset.pair_comm])
    · have hx : x ∈ ({x, y, z} : Finset X) := by simp
      have hy : y ∈ ({x, y, z} : Finset X) := by simp
      have hz : z ∈ ({x, y, z} : Finset X) := by simp
      have h1 : y ∈ c {x, y, z} → x ∈ c {x, y, z} := fun h =>
        hβ {x, y} _ (hpair hx hy) x hxy y (hα _ _ (hpair hx hy) y (by simp) h) h
      have h2 : z ∈ c {x, y, z} → y ∈ c {x, y, z} := fun h =>
        hβ {y, z} _ (hpair hy hz) y hyz z (hα _ _ (hpair hy hz) z (by simp) h) h
      refine hα {x, z} _ (hpair hx hz) x (by simp) ?_
      obtain ⟨w, hw⟩ := hn {x, y, z} (Finset.insert_nonempty _ _)
      have h := hs _ hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact hw
      · exact h1 hw
      · exact h1 (h2 hw)
    · constructor
      · exact fun hx => ⟨hs A hx, fun y hy => hα _ _ (hpair (hs A hx) hy) x (by simp) hx⟩
      · rintro ⟨hx, h⟩
        obtain ⟨z, hz⟩ := hn A ⟨x, hx⟩
        have hsub := hpair hx (hs A hz)
        exact hβ {x, z} A hsub x (h z (hs A hz)) z (hα _ _ hsub z (by simp) hz) hz
  tfae_finish

/-! ### Utility functions -/

/-- **On a finite or countable set every preference has a utility function** (Strzalecki, p. 6). -/
theorem claim_1_2_utility_exists [Countable X] {R : X → X → Prop}
    (h : CE.Foundations.IsPreference R) : ∃ U : X → ℝ, CE.Foundations.Represents U R :=
  CE.Foundations.theorem_1_1_countable h

/-- **Lexicographic preferences on the plane have no utility function** (Strzalecki, p. 6). -/
theorem claim_1_2_lexicographic :
    CE.Foundations.IsStrictPreference (fun x y : ℝ × ℝ => y.1 < x.1 ∨ (y.1 = x.1 ∧ y.2 ≤ x.2)) ∧
      ¬ ∃ U : ℝ × ℝ → ℝ,
        CE.Foundations.Represents U fun x y => y.1 < x.1 ∨ (y.1 = x.1 ∧ y.2 ≤ x.2) := by
  constructor
  · refine ⟨fun x y => ?_, fun x y z hxy hyz => ?_, fun x y hne hxy hyx => ?_⟩
    · rcases lt_trichotomy x.1 y.1 with h | h | h
      · exact Or.inr (Or.inl h)
      · exact (le_total y.2 x.2).imp (fun h' => Or.inr ⟨h.symm, h'⟩) fun h' => Or.inr ⟨h, h'⟩
      · exact Or.inl (Or.inl h)
    · rcases hxy with h | ⟨h, h'⟩ <;> rcases hyz with g | ⟨g, g'⟩
      · exact Or.inl (g.trans h)
      · exact Or.inl (g ▸ h)
      · exact Or.inl (h ▸ g)
      · exact Or.inr ⟨g.trans h, g'.trans h'⟩
    · rcases hxy with h | ⟨h, h'⟩ <;> rcases hyx with g | ⟨g, g'⟩
      · exact lt_asymm h g
      · exact absurd g h.ne'
      · exact absurd h g.ne'
      · exact hne (Prod.ext g (le_antisymm g' h'))
  · rintro ⟨U, hU⟩
    have h1 : ∀ t : ℝ, U (t, 0) < U (t, 1) := by
      intro t
      refine not_le.1 fun h => ?_
      have := (hU (t, 0) (t, 1)).2 h
      norm_num at this
    choose q hq1 hq2 using fun t => exists_rat_btwn (h1 t)
    have key : StrictMono q := by
      intro s t hst
      have h2 : U (s, 1) ≤ U (t, 0) := (hU (t, 0) (s, 1)).1 (Or.inl hst)
      exact_mod_cast (hq2 s).trans (h2.trans_lt (hq1 t))
    exact not_countable (α := ℝ) key.injective.countable

/-- **Monotone transformations of a utility represent the same preference** (Strzalecki, p. 6). -/
theorem claim_1_2_monotone_transform {R : X → X → Prop} {U : X → ℝ}
    (h : CE.Foundations.Represents U R) {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Set.range U)) :
    CE.Foundations.Represents (φ ∘ U) R := fun x y =>
  (h x y).trans (hφ.le_iff_le (Set.mem_range_self y) (Set.mem_range_self x)).symm

/-- **Proposition 1.3, ordinal uniqueness** (Strzalecki, p. 6). `U₁` and `U₂` represent the same
preference on `X` iff `U₂ = φ ∘ U₁` for a strictly increasing function `φ` on the range of `U₁`. -/
theorem proposition_1_3 (U₁ U₂ : X → ℝ) :
    (∃ R : X → X → Prop, CE.Foundations.IsPreference R ∧ CE.Foundations.Represents U₁ R ∧
      CE.Foundations.Represents U₂ R) ↔
      ∃ φ : Set.range U₁ → ℝ, StrictMono φ ∧ ∀ x, U₂ x = φ ⟨U₁ x, Set.mem_range_self x⟩ := by
  constructor
  · rintro ⟨R, -, h1, h2⟩
    have hle : ∀ x y, U₁ y ≤ U₁ x ↔ U₂ y ≤ U₂ x := fun x y => (h1 x y).symm.trans (h2 x y)
    have hs : ∀ r : Set.range U₁, U₁ r.2.choose = r.1 := fun r => r.2.choose_spec
    refine ⟨fun r => U₂ r.2.choose, fun r s hrs => ?_, fun x => ?_⟩
    · refine not_le.1 fun h => ?_
      have h3 := (hle _ _).2 h
      rw [hs, hs] at h3
      exact absurd h3 (not_le.2 hrs)
    · have h3 := hs ⟨U₁ x, Set.mem_range_self x⟩
      exact le_antisymm ((hle _ _).1 h3.ge) ((hle _ _).1 h3.le)
  · rintro ⟨φ, hφ, h⟩
    have h1 := CE.Foundations.represents_self U₁
    refine ⟨_, h1.isPreference, h1, fun x y => ?_⟩
    rw [h, h, hφ.le_iff_le]
    exact Iff.rfl

/-- **Utility differences have no meaning, corrected** (Strzalecki, p. 6). Let `x ≻ y` and `z ≻ w`.
Some utility function for the same preference as `u` gives `z` over `w` a strictly larger
difference than `x` over `y` iff `z ≻ x` or `y ≻ w`, that is, unless `x ≽ z ≻ w ≽ y`. -/
theorem claim_1_2_intensity (u : X → ℝ) {x y z w : X} (hxy : u y < u x) (hzw : u w < u z) :
    (∃ U : X → ℝ, (∀ a b, U a ≤ U b ↔ u a ≤ u b) ∧ U x - U y < U z - U w) ↔
      u x < u z ∨ u w < u y := by
  constructor
  · rintro ⟨U, hU, h⟩
    by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    have h1 := (hU _ _).2 hn.1
    have h2 := (hU _ _).2 hn.2
    linarith
  · obtain ⟨M, hM, hM0⟩ : ∃ M : ℝ, u x - u y < M ∧ 0 < M :=
      ⟨u x - u y + 1, by linarith, by linarith⟩
    suffices h : u x < u z ∨ u w < u y →
        ∃ φ : ℝ → ℝ, StrictMono φ ∧ φ (u x) - φ (u y) < φ (u z) - φ (u w) by
      intro h'
      obtain ⟨φ, hφ, h1⟩ := h h'
      exact ⟨φ ∘ u, fun a b => hφ.le_iff_le, h1⟩
    rintro (h | h)
    · refine ⟨fun t => if u z ≤ t then t + M else t, fun s t hst => ?_, ?_⟩
      · dsimp only
        split_ifs <;> linarith
      · dsimp only
        rw [ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 (hxy.trans h)), ite_eq_left le_rfl,
          ite_eq_right (not_le.2 hzw)]
        linarith
    · refine ⟨fun t => if t ≤ u w then t - M else t, fun s t hst => ?_, ?_⟩
      · dsimp only
        split_ifs <;> linarith
      · dsimp only
        rw [ite_eq_right (not_le.2 (h.trans hxy)), ite_eq_right (not_le.2 h),
          ite_eq_right (not_le.2 hzw), ite_eq_left le_rfl]
        linarith

/-- **As printed the claim is false** (Strzalecki, p. 6): on `{0, 1, 2, 3}` with `u(i) = i` the
difference of `3` over `0` is larger than that of `2` over `1`, and this is so for every utility
function of the same preference. -/
theorem claim_1_2_intensity_printed_false : ∃ (u : Fin 4 → ℝ) (x y z w : Fin 4),
    u z - u w < u x - u y ∧ u y < u x ∧ u w < u z ∧ ∀ U : Fin 4 → ℝ,
      (∀ i j, U i ≤ U j ↔ u i ≤ u j) → U z - U w < U x - U y := by
  refine ⟨fun i => ((i : ℕ) : ℝ), 3, 0, 2, 1, by norm_num, by norm_num, by norm_num,
    fun U hU => ?_⟩
  have h1 : U 2 < U 3 := not_le.1 fun h => absurd ((hU 3 2).1 h) (by norm_num)
  have h2 : U 0 < U 1 := not_le.1 fun h => absurd ((hU 1 0).1 h) (by norm_num)
  linarith

end Strzalecki.RandomUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Ties and tie-breaking

Strzalecki, *Stochastic Choice Theory*, Section 1.6 (pp. 13-15): random utilities that may have
ties, uniform tie-breaking, the tie-breakers of Gul and Pesendorfer, Proposition 1.10, and the two
notions of a tie for infinite sets `X`.

* In Proposition 1.10 "improper" has to mean "not necessarily proper". If it means "not proper",
  then (i) does not imply (ii): `proposition_1_10_printed_false`. Part (iii) can always be
  obtained with a random utility that is not proper: `proposition_1_10_improper_gp`.
* The step from (iii) to (i) of the book rescales the utilities; here the utility of `x` is the
  number of alternatives that are worse than `x` in the lexicographic order of `(U, W)`.
-/

namespace Strzalecki.RandomUtility

open MeasureTheory

universe u

variable {X : Type u} {Ω : Type*} [MeasurableSpace Ω] {Ψ : Type*} [MeasurableSpace Ψ]

/-! ### Definitions -/

open Classical in
/-- The set of maximizers of `u` in the menu `A`. -/
noncomputable def maximizers (u : X → ℝ) (A : Finset X) : Finset X :=
  A.filter fun x => ∀ y ∈ A, u y ≤ u x

theorem mem_maximizers {u : X → ℝ} {A : Finset X} {x : X} :
    x ∈ maximizers u A ↔ x ∈ A ∧ ∀ y ∈ A, u y ≤ u x := by
  classical
  rw [maximizers, Finset.mem_filter]

theorem maximizers_nonempty (u : X → ℝ) {A : Finset X} (hA : A.Nonempty) :
    (maximizers u A).Nonempty := by
  obtain ⟨x, hx, h⟩ := A.exists_max_image u hA
  exact ⟨x, mem_maximizers.2 ⟨hx, h⟩⟩

open Classical in
/-- The probability that `x` is chosen from `A` if the agent with utility `u` chooses each maximizer
with the same probability. -/
noncomputable def uniformChoice (u : X → ℝ) (A : Finset X) (x : X) : ℝ :=
  if x ∈ maximizers u A then ((maximizers u A).card : ℝ)⁻¹ else 0

/-- **Uniform tie-breaking** (Strzalecki, p. 14): `ρ(x, A)` is the probability that `x` is chosen if
the agent maximizes `U` and then selects one of the maximizers at random. The random utility `U`
need not be proper. -/
structure UniformTieRep (P : Measure Ω) (U : Ω → X → ℝ) (ρ : SCF X) : Prop where
  isProb : IsProbabilityMeasure P
  measurable : Measurable U
  prob_eq : ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = ∫ ω, uniformChoice (U ω) A x ∂P

/-- The event that `x` is chosen from `A` if the agent first maximizes `U` and then breaks ties with
`W`; the state space is the product `Ω × Ψ` (Strzalecki, p. 14). -/
def tieEvent (U : Ω → X → ℝ) (W : Ψ → X → ℝ) (A : Finset X) (x : X) : Set (Ω × Ψ) :=
  {s | x ∈ maximizers (U s.1) A ∧ ∀ y ∈ maximizers (U s.1) A, W s.2 y ≤ W s.2 x}

variable (P : Measure Ω) (Q : Measure Ψ) (U : Ω → X → ℝ) (W : Ψ → X → ℝ)

/-- **Tie-breaking of Gul and Pesendorfer** (Strzalecki, p. 14): the tie-breaker `W` is a proper
random utility on its own probability space, and `ρ(x, A)` is the probability that `x` maximizes `U`
in `A` and then maximizes `W` among the maximizers of `U`. The random utility `U` need not be
proper. -/
structure TieBreakerRep (ρ : SCF X) : Prop where
  isProb : IsProbabilityMeasure P
  isProb_tie : IsProbabilityMeasure Q
  measurable : Measurable U
  measurable_tie : Measurable W
  proper : IsProper Q W
  prob_eq : ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = (P.prod Q).real (tieEvent U W A x)

variable {P Q U W}

/-! ### Both procedures define stochastic choice functions -/

theorem measurableSet_maximizers (hU : Measurable U) (A : Finset X) (x : X) :
    MeasurableSet {ω | x ∈ maximizers (U ω) A} := by
  have h : {ω | x ∈ maximizers (U ω) A} = {ω | x ∈ A} ∩ argmaxEvent U A x := by
    ext ω
    exact mem_maximizers
  rw [h]
  exact (MeasurableSet.const _).inter (measurableSet_argmaxEvent hU A x)

theorem uniformChoice_nonneg (u : X → ℝ) (A : Finset X) (x : X) : 0 ≤ uniformChoice u A x := by
  rw [uniformChoice]
  split_ifs
  · exact inv_nonneg.2 (Nat.cast_nonneg _)
  · exact le_rfl

theorem sum_uniformChoice (u : X → ℝ) {A : Finset X} (hA : A.Nonempty) :
    ∑ x ∈ A, uniformChoice u A x = 1 := by
  classical
  have hsub : maximizers u A ⊆ A := fun x hx => (mem_maximizers.1 hx).1
  have h := Finset.sum_subset (f := uniformChoice u A) hsub fun x _ hx => ite_eq_right hx
  rw [← h]
  refine (Finset.sum_congr rfl fun x hx =>
    (ite_eq_left hx : uniformChoice u A x = ((maximizers u A).card : ℝ)⁻¹)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_pos.2 (maximizers_nonempty u hA)).ne')

theorem uniformChoice_le_one (u : X → ℝ) (A : Finset X) (x : X) : uniformChoice u A x ≤ 1 := by
  by_cases hx : x ∈ A
  · rw [← sum_uniformChoice u ⟨x, hx⟩]
    exact Finset.single_le_sum (fun y _ => uniformChoice_nonneg u A y) hx
  · rw [uniformChoice, ite_eq_right fun h => hx (mem_maximizers.1 h).1]
    exact zero_le_one

theorem measurable_uniformChoice (hU : Measurable U) (A : Finset X) (x : X) :
    Measurable fun ω => uniformChoice (U ω) A x := by
  classical
  have h : ∀ ω, ((maximizers (U ω) A).card : ℝ) =
      ∑ y ∈ A, if y ∈ maximizers (U ω) A then (1 : ℝ) else 0 := by
    intro ω
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext y
    rw [Finset.mem_filter]
    exact ⟨fun hy => ⟨(mem_maximizers.1 hy).1, hy⟩, fun hy => hy.2⟩
  simp only [uniformChoice, h]
  refine Measurable.ite (measurableSet_maximizers hU A x) (Measurable.inv ?_) measurable_const
  exact Finset.measurable_fun_sum _ fun y _ =>
    Measurable.ite (measurableSet_maximizers hU A y) measurable_const measurable_const

theorem integrable_uniformChoice [IsProbabilityMeasure P] (hU : Measurable U) (A : Finset X)
    (x : X) : Integrable (fun ω => uniformChoice (U ω) A x) P :=
  Integrable.of_bound (measurable_uniformChoice hU A x).aestronglyMeasurable 1 <|
    Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (uniformChoice_nonneg _ A x)]
      exact uniformChoice_le_one _ A x

/-- **Uniform tie-breaking gives a well-defined stochastic choice function** (Strzalecki, p. 14)
for every measurable random utility, proper or not. -/
theorem claim_1_6_uniform_well_defined (P : Measure Ω) [IsProbabilityMeasure P]
    (hU : Measurable U) : ∃ ρ : SCF X, UniformTieRep P U ρ := by
  refine ⟨SCF.mk' (fun A x => ∫ ω, uniformChoice (U ω) A x ∂P)
    (fun A x _ => integral_nonneg fun ω => uniformChoice_nonneg _ A x) fun A hA => ?_,
    ⟨inferInstance, hU, fun A x hx => SCF.mk'_apply hx⟩⟩
  rw [← integral_finsetSum _ fun x _ => integrable_uniformChoice hU A x]
  simp only [sum_uniformChoice _ hA, integral_const, probReal_univ, smul_eq_mul, mul_one]

theorem measurableSet_tieEvent (hU : Measurable U) (hW : Measurable W) (A : Finset X) (x : X) :
    MeasurableSet (tieEvent U W A x) := by
  have h : tieEvent U W A x = Prod.fst ⁻¹' {ω | x ∈ maximizers (U ω) A} ∩
      ⋂ y ∈ A, (Prod.fst ⁻¹' {ω | y ∈ maximizers (U ω) A})ᶜ ∪
        Prod.snd ⁻¹' {ψ | W ψ y ≤ W ψ x} := by
    ext s
    simp only [tieEvent, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
      Set.mem_union, Set.mem_compl_iff]
    refine and_congr_right fun _ => ⟨fun h y _ => ?_, fun h y hy => ?_⟩
    · by_cases hy : y ∈ maximizers (U s.1) A
      · exact Or.inr (h y hy)
      · exact Or.inl hy
    · exact (h y (mem_maximizers.1 hy).1).resolve_left fun hn => hn hy
  rw [h]
  refine (measurable_fst (measurableSet_maximizers hU A x)).inter ?_
  refine Finset.measurableSet_biInter A fun y _ => MeasurableSet.union ?_ ?_
  · exact (measurable_fst (measurableSet_maximizers hU A y)).compl
  · exact measurable_snd (measurableSet_le (measurable_pi_iff.1 hW y) (measurable_pi_iff.1 hW x))

/-- The probability of the event that `x` is chosen, computed by integration over the states of the
first stage. -/
theorem real_tieEvent [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hU : Measurable U)
    (hW : Measurable W) (A : Finset X) (x : X) : (P.prod Q).real (tieEvent U W A x) =
      ∫ ω, Q.real {ψ | (ω, ψ) ∈ tieEvent U W A x} ∂P := by
  have hm := measurableSet_tieEvent hU hW A x
  rw [← integral_indicator_one hm, integral_prod _ ((integrable_const 1).indicator hm)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  exact integral_indicator_one (measurable_prodMk_left hm)

/-- **Tie-breaking with a proper `W` gives a well-defined stochastic choice function** (Strzalecki,
p. 14) for every measurable random utility `U`, proper or not; the set `X` is arbitrary. -/
theorem claim_1_6_gp_well_defined (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ψ)
    [IsProbabilityMeasure Q] (hU : Measurable U) (hW : Measurable W) (h : IsProper Q W) :
    ∃ ρ : SCF X, TieBreakerRep P Q U W ρ := by
  classical
  refine ⟨SCF.mk' (fun A x => (P.prod Q).real (tieEvent U W A x)) (fun _ _ _ => measureReal_nonneg)
    fun A hA => ?_, ⟨inferInstance, inferInstance, hU, hW, h, fun A x hx => SCF.mk'_apply hx⟩⟩
  have hint : ∀ x, Integrable (fun ω => Q.real {ψ | (ω, ψ) ∈ tieEvent U W A x}) P := fun x =>
    Integrable.of_bound (measurable_measure_prodMk_left
      (measurableSet_tieEvent hU hW A x)).ennreal_toReal.aestronglyMeasurable 1 <|
        Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact measureReal_le_one
  simp only [real_tieEvent hU hW]
  rw [← integral_finsetSum _ fun x _ => hint x]
  have h1 : ∀ ω, ∑ x ∈ A, Q.real {ψ | (ω, ψ) ∈ tieEvent U W A x} = 1 := by
    intro ω
    have hsub : maximizers (U ω) A ⊆ A := fun x hx => (mem_maximizers.1 hx).1
    rw [← h.sum_real_argmaxEvent hW (maximizers_nonempty (U ω) hA),
      ← Finset.sum_subset hsub fun x _ hx => ?_]
    · refine Finset.sum_congr rfl fun x hx => ?_
      congr 1
      ext ψ
      exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    · have h2 : {ψ | (ω, ψ) ∈ tieEvent U W A x} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ψ hψ => hx hψ.1
      rw [h2, measureReal_empty]
  simp only [h1, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-! ### Proposition 1.10 -/

/-- **Proposition 1.10, (i) implies (ii)** (Strzalecki, p. 14): without ties it does not matter how
they are broken. -/
theorem RURep.uniformTieRep {ρ : SCF X} (h : RURep P U ρ) : UniformTieRep P U ρ := by
  refine ⟨h.isProb, h.measurable, fun A x hx => ?_⟩
  rw [h.prob_eq A x hx, ← integral_indicator_one (measurableSet_argmaxEvent h.measurable A x)]
  refine integral_congr_ae ?_
  filter_upwards [h.isProper A ⟨x, hx⟩] with ω hω
  obtain ⟨z, hz, hu⟩ := hω
  have h1 : maximizers (U ω) A = {z} := by
    ext y
    rw [mem_maximizers, Finset.mem_singleton]
    exact ⟨hu y, fun he => he ▸ hz⟩
  by_cases hm : ω ∈ argmaxEvent U A x
  · have h2 : x ∈ maximizers (U ω) A := mem_maximizers.2 ⟨hx, hm⟩
    rw [Set.indicator_of_mem hm, uniformChoice, ite_eq_left h2, h1]
    simp
  · have h2 : x ∉ maximizers (U ω) A := fun h => hm (mem_maximizers.1 h).2
    rw [Set.indicator_of_notMem hm, uniformChoice, ite_eq_right h2]

open Classical in
/-- **Uniform tie-breaking is tie-breaking with a uniformly distributed strict preference**
(Strzalecki, p. 14): under the uniform distribution over all strict preferences every element of a
finite set `B` is best in `B` with probability `1 / |B|`. -/
theorem claim_1_6_uniform_order [Fintype X] {B : Finset X} {x : X} (hx : x ∈ B) :
    ∑ o : CE.StochasticChoice.StrictUtility X with ∀ y ∈ B, o y ≤ o x,
      (Fintype.card (CE.StochasticChoice.StrictUtility X) : ℝ)⁻¹ = (B.card : ℝ)⁻¹ := by
  set c := (Fintype.card (CE.StochasticChoice.StrictUtility X) : ℝ)⁻¹ with hc
  let f : X → ℝ := fun z =>
    ∑ o : CE.StochasticChoice.StrictUtility X, if ∀ y ∈ B, o y ≤ o z then c else 0
  have h1 : ∀ z ∈ B, f z = f x := by
    intro z hz
    refine Fintype.sum_equiv (Equiv.equivCongr (Equiv.swap x z) (Equiv.refl _)) _ _ fun o => ?_
    have h2 : (∀ y ∈ B, o y ≤ o z) ↔
        ∀ y ∈ B, (Equiv.equivCongr (Equiv.swap x z) (Equiv.refl _) o) y ≤
          (Equiv.equivCongr (Equiv.swap x z) (Equiv.refl _) o) x := by
      have h3 : ∀ y, (Equiv.equivCongr (Equiv.swap x z) (Equiv.refl _) o) y =
          o (Equiv.swap x z y) := fun y => rfl
      have h4 : ∀ y ∈ B, Equiv.swap x z y ∈ B := by
        intro y hy
        rw [Equiv.swap_apply_def]
        split_ifs
        · exact hz
        · exact hx
        · exact hy
      simp only [h3, Equiv.swap_apply_left]
      constructor
      · exact fun h y hy => h _ (h4 y hy)
      · intro h y hy
        have := h _ (h4 y hy)
        rwa [Equiv.swap_apply_self] at this
    by_cases hp : ∀ y ∈ B, o y ≤ o z
    · rw [ite_eq_left hp, ite_eq_left (h2.1 hp)]
    · rw [ite_eq_right hp, ite_eq_right fun h => hp (h2.2 h)]
  have h2 := (CE.StochasticChoice.inducedSystem _
    (CE.StochasticChoice.uniform_isPreferenceDistribution (X := X))).sum_eq_one B ⟨x, hx⟩
  have h3 : ∑ z ∈ B, f z = 1 := by
    rw [← h2]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [(CE.StochasticChoice.inducedSystem_rationalizes _ _).2 B trivial z hz, Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul] at h3
  rw [Finset.sum_filter]
  exact eq_inv_of_mul_eq_one_right h3

/-- The uniform distribution over strict preferences, as a proper random utility. -/
theorem exists_uniform_tieBreaker (X : Type u) [Finite X] :
    ∃ (Ψ : Type u) (_ : MeasurableSpace Ψ) (Q : Measure Ψ) (W : Ψ → X → ℝ),
      IsProbabilityMeasure Q ∧ Measurable W ∧ IsProper Q W ∧
        ∀ B : Finset X, ∀ x ∈ B, Q.real {ψ | ∀ y ∈ B, W ψ y ≤ W ψ x} = (B.card : ℝ)⁻¹ := by
  classical
  have := Fintype.ofFinite X
  let _ : MeasurableSpace (CE.StochasticChoice.StrictUtility X) := ⊤
  have : MeasurableSingletonClass (CE.StochasticChoice.StrictUtility X) := ⟨fun _ => trivial⟩
  obtain ⟨h0, h1⟩ := CE.StochasticChoice.uniform_isPreferenceDistribution (X := X)
  refine ⟨CE.StochasticChoice.StrictUtility X, ⊤, finiteLaw fun _ =>
    (Fintype.card (CE.StochasticChoice.StrictUtility X) : ℝ)⁻¹, fun o x => ((o x : ℕ) : ℝ),
    isProbabilityMeasure_finiteLaw h0 h1, fun _ _ => trivial, ?_, fun B x hx => ?_⟩
  · refine isProper_iff.2 fun x y hxy => Filter.Eventually.of_forall fun o he => hxy ?_
    exact o.injective (Fin.ext (Nat.cast_injective he))
  · rw [← claim_1_6_uniform_order hx]
    refine (finiteLaw_real_setOf h0 fun o => ∀ y ∈ B, ((o y : ℕ) : ℝ) ≤ ((o x : ℕ) : ℝ)).trans ?_
    refine Finset.sum_congr (Finset.filter_congr fun o _ => ?_) fun _ _ => rfl
    exact forall₂_congr fun y _ => Nat.cast_le (α := ℝ)

/-- **Proposition 1.10, (ii) implies (iii)** (Strzalecki, p. 14). -/
theorem UniformTieRep.exists_tieBreaker [Finite X] {ρ : SCF X} (h : UniformTieRep P U ρ) :
    ∃ (Ψ : Type u) (_ : MeasurableSpace Ψ) (Q : Measure Ψ) (W : Ψ → X → ℝ),
      TieBreakerRep P Q U W ρ := by
  obtain ⟨Ψ, m, Q, W, h1, h2, h3, h4⟩ := exists_uniform_tieBreaker X
  have := h.isProb
  refine ⟨Ψ, m, Q, W, h.isProb, h1, h.measurable, h2, h3, fun A x hx => ?_⟩
  rw [real_tieEvent h.measurable h2, h.prob_eq A x hx]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  by_cases hm : x ∈ maximizers (U ω) A
  · rw [uniformChoice, ite_eq_left hm, ← h4 _ x hm]
    congr 1
    ext ψ
    exact ⟨fun h => ⟨hm, h⟩, fun h => h.2⟩
  · have h5 : {ψ | (ω, ψ) ∈ tieEvent U W A x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ψ hψ => hm hψ.1
    rw [uniformChoice, ite_eq_right hm, h5, measureReal_empty]

/-- The number of worse alternatives represents any ranking of a finite set by a function with
values in a linear order. -/
theorem card_worse_le_iff [Fintype X] {L : Type*} [LinearOrder L] (f : X → L) (x y : X) :
    (Finset.univ.filter fun z => f z < f y).card ≤ (Finset.univ.filter fun z => f z < f x).card ↔
      f y ≤ f x := by
  constructor
  · intro h
    by_contra hn
    rw [not_le] at hn
    refine absurd h (not_le.2 (Finset.card_lt_card ?_))
    refine Finset.ssubset_iff_of_subset (fun z hz => ?_) |>.2 ⟨x, by simpa using hn, by simp⟩
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans hn⟩
  · intro h
    refine Finset.card_le_card fun z hz => ?_
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans_le h⟩

/-- **Proposition 1.10, (iii) implies (i)** (Strzalecki, p. 14): the lexicographic combination of
`U` and the tie-breaker is a random utility on the product space. -/
theorem TieBreakerRep.hasRU [Finite X] {ρ : SCF X} (h : TieBreakerRep P Q U W ρ) : HasRU ρ := by
  classical
  have := Fintype.ofFinite X
  have := h.isProb
  have := h.isProb_tie
  let f : Ω × Ψ → X → ℝ ×ₗ ℝ := fun s x => toLex (U s.1 x, W s.2 x)
  let Z : Ω × Ψ → X → ℝ := fun s x => ((Finset.univ.filter fun z => f s z < f s x).card : ℝ)
  have hZ : ∀ s x y, Z s y ≤ Z s x ↔ f s y ≤ f s x := fun s x y =>
    Nat.cast_le.trans (card_worse_le_iff (f s) x y)
  have hU : ∀ x, Measurable fun s : Ω × Ψ => U s.1 x := fun x =>
    (measurable_pi_iff.1 h.measurable x).comp measurable_fst
  have hW : ∀ x, Measurable fun s : Ω × Ψ => W s.2 x := fun x =>
    (measurable_pi_iff.1 h.measurable_tie x).comp measurable_snd
  have hm : Measurable Z := by
    refine measurable_pi_iff.2 fun x => ?_
    have h1 : (fun s => Z s x) = fun s => ∑ z : X, if f s z < f s x then (1 : ℝ) else 0 := by
      funext s
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    refine Finset.measurable_fun_sum _ fun z _ => Measurable.ite ?_ measurable_const
      measurable_const
    have h2 : {s | f s z < f s x} = {s | U s.1 z < U s.1 x} ∪
        ({s | U s.1 z = U s.1 x} ∩ {s | W s.2 z < W s.2 x}) := by
      ext s
      exact Prod.Lex.toLex_lt_toLex
    rw [h2]
    exact (measurableSet_lt (hU z) (hU x)).union
      ((measurableSet_eq_fun (hU z) (hU x)).inter (measurableSet_lt (hW z) (hW x)))
  refine RURep.hasRU (P := P.prod Q) (U := Z) ⟨inferInstance, hm, fun A x hx => ?_⟩
  rw [h.prob_eq A x hx]
  congr 1
  ext s
  have h3 : ∀ y, f s y ≤ f s x ↔ U s.1 y < U s.1 x ∨ U s.1 y = U s.1 x ∧ W s.2 y ≤ W s.2 x :=
    fun y => Prod.Lex.toLex_le_toLex
  constructor
  · rintro ⟨h1, h2⟩ y hy
    rw [hZ, h3]
    have h4 := (mem_maximizers.1 h1).2
    rcases (h4 y hy).lt_or_eq with h5 | h5
    · exact Or.inl h5
    · exact Or.inr ⟨h5, h2 y (mem_maximizers.2 ⟨hy, fun w hw => (h4 w hw).trans h5.ge⟩)⟩
  · intro h1
    have h4 : ∀ y ∈ A, U s.1 y ≤ U s.1 x := fun y hy =>
      ((h3 y).1 ((hZ s x y).1 (h1 y hy))).elim le_of_lt fun h => h.1.le
    refine ⟨mem_maximizers.2 ⟨hx, h4⟩, fun y hy => ?_⟩
    obtain ⟨hyA, hy⟩ := mem_maximizers.1 hy
    exact (((h3 y).1 ((hZ s x y).1 (h1 y hyA))).resolve_left (not_lt.2 (hy x hx))).2

/-- **Proposition 1.10** (Strzalecki, p. 14). For a finite set `X` the following are equivalent:
(i) `ρ` has a proper random utility representation, (ii) `ρ` has a random utility representation
with uniform tie-breaking, (iii) `ρ` has a random utility representation with a tie-breaker of Gul
and Pesendorfer. In (ii) and (iii) the random utility is not required to be proper. -/
theorem proposition_1_10 [Finite X] (ρ : SCF X) : List.TFAE [
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Ω → X → ℝ),
      IsProper P U ∧ RURep P U ρ,
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Ω → X → ℝ), UniformTieRep P U ρ,
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Ω → X → ℝ)
      (Ψ : Type u) (_ : MeasurableSpace Ψ) (Q : Measure Ψ) (W : Ψ → X → ℝ),
        TieBreakerRep P Q U W ρ] := by
  tfae_have 1 → 2 := fun ⟨Ω, m, P, U, _, h⟩ => ⟨Ω, m, P, U, h.uniformTieRep⟩
  tfae_have 2 → 3 := fun ⟨Ω, m, P, U, h⟩ => ⟨Ω, m, P, U, h.exists_tieBreaker⟩
  tfae_have 3 → 1 := by
    rintro ⟨_, _, _, _, _, _, _, _, h⟩
    obtain ⟨Ω, m, P, U, h⟩ := h.hasRU
    exact ⟨Ω, m, P, U, h.isProper, h⟩
  tfae_finish

/-- **Proposition 1.10 is false if "improper" means "not proper"** (Strzalecki, p. 14): the rule
that always chooses `1` from `{0, 1}` has a proper random utility representation, but none with
uniform tie-breaking and a random utility that is not proper. -/
theorem proposition_1_10_printed_false : ∃ ρ : SCF (Fin 2), HasRU ρ ∧
    ¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Ω → Fin 2 → ℝ),
      ¬ IsProper P U ∧ UniformTieRep P U ρ := by
  let V : Unit → Fin 2 → ℝ := fun _ x => ((x : ℕ) : ℝ)
  have hV : IsProper (Measure.dirac ()) V := isProper_iff.2 fun x y hxy =>
    Filter.Eventually.of_forall fun _ he => hxy (Fin.ext (Nat.cast_injective he))
  have hr := ruRep_scfOfProper (Measure.dirac ()) V measurable_from_top hV
  refine ⟨_, hr.hasRU, ?_⟩
  rintro ⟨Ω, m, P, U, hU, h⟩
  have := h.isProb
  have h1 := h.prob_eq {0, 1} 0 (by simp)
  have h0 : argmaxEvent V {0, 1} 0 = ∅ := by
    ext s
    simp [argmaxEvent, V]
  rw [hr.prob_eq _ 0 (by simp), h0, measureReal_empty] at h1
  have h2 := (integral_eq_zero_iff_of_nonneg (fun ω => uniformChoice_nonneg (U ω) _ 0)
    (integrable_uniformChoice h.measurable _ _)).1 h1.symm
  have h3 : ∀ᵐ ω ∂P, U ω 0 ≠ U ω 1 := by
    filter_upwards [h2] with ω hω he
    have h4 : (0 : Fin 2) ∈ maximizers (U ω) {0, 1} := mem_maximizers.2 ⟨by simp, by simp [he]⟩
    rw [Pi.zero_apply, uniformChoice, ite_eq_left h4, inv_eq_zero, Nat.cast_eq_zero,
      Finset.card_eq_zero] at hω
    rw [hω] at h4
    simp at h4
  refine hU (isProper_iff.2 fun x y hxy => ?_)
  have h5 : (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by omega
  rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h3
  · exact h3.mono fun _ hω => hω.symm

/-- **Part (iii) with a random utility that is not proper** (Strzalecki, p. 14): if `X` has at least
two elements, every random utility model is obtained from constant utility, where all alternatives
are tied, with a suitable tie-breaker. -/
theorem proposition_1_10_improper_gp [Nontrivial X] {ρ : SCF X} (h : RURep P U ρ) :
    ¬ IsProper (Measure.dirac PUnit.unit) (fun (_ : PUnit.{u + 1}) (_ : X) => (0 : ℝ)) ∧
      TieBreakerRep (Measure.dirac PUnit.unit) P (fun (_ : PUnit.{u + 1}) (_ : X) => (0 : ℝ))
        U ρ := by
  have := h.isProb
  constructor
  · intro hp
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    have h1 := isProper_iff.1 hp x y hxy
    rw [ae_dirac_eq] at h1
    exact h1 rfl
  · refine ⟨inferInstance, h.isProb, measurable_const, h.measurable, h.isProper, fun A x hx => ?_⟩
    rw [real_tieEvent measurable_const h.measurable, integral_dirac, h.prob_eq A x hx]
    have h1 : maximizers (fun _ : X => (0 : ℝ)) A = A := by
      ext y
      rw [mem_maximizers]
      exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => le_rfl⟩⟩
    congr 1
    ext ω
    simp only [tieEvent, Set.mem_ofPred_eq, h1]
    exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩

/-! ### Two notions of a tie -/

/-- **A tie is counted twice** (Strzalecki, pp. 13-14): for every random utility the probabilities
of `U(x) ≥ U(y)` and of `U(y) ≥ U(x)` add up to `1 + P(U(x) = U(y))`, so a random utility with a tie
of positive probability does not define a stochastic choice function; see `RURep.isProper`. -/
theorem claim_1_6_double_count [IsProbabilityMeasure P] (hU : Measurable U) (x y : X) :
    P.real {ω | U ω y ≤ U ω x} + P.real {ω | U ω x ≤ U ω y} = 1 + P.real {ω | U ω x = U ω y} := by
  have hx : ∀ z, Measurable fun ω => U ω z := measurable_pi_iff.1 hU
  have h := measureReal_union_add_inter (μ := P) (s := {ω | U ω y ≤ U ω x})
    (measurableSet_le (hx x) (hx y))
  have h1 : {ω | U ω y ≤ U ω x} ∪ {ω | U ω x ≤ U ω y} = Set.univ :=
    Set.eq_univ_of_forall fun ω => le_total (U ω y) (U ω x)
  have h2 : {ω | U ω y ≤ U ω x} ∩ {ω | U ω x ≤ U ω y} = {ω | U ω x = U ω y} := by
    ext ω
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  rw [h1, h2, probReal_univ] at h
  exact h.symm

omit [MeasurableSpace Ω] in
/-- The event `T` that some two alternatives are tied is the union of the events `T^{xy}` that `x`
and `y` are tied (Strzalecki, p. 15). -/
theorem claim_1_6_tie_union (U : Ω → X → ℝ) : {ω | ¬ Function.Injective (U ω)} =
    ⋃ x, ⋃ y, ⋃ _ : x ≠ y, {ω | U ω x = U ω y} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Function.Injective, not_forall]
  exact ⟨fun ⟨x, y, h, hne⟩ => ⟨x, y, hne, h⟩, fun ⟨x, y, hne, h⟩ => ⟨x, y, h, hne⟩⟩

/-- **For a finite or countable `X` the two notions of a tie agree** (Strzalecki, p. 15):
`P(T) = 0` iff `P(T^{xy}) = 0` for all `x ≠ y`. -/
theorem claim_1_6_tie_iff [Countable X] (P : Measure Ω) (U : Ω → X → ℝ) :
    P {ω | ¬ Function.Injective (U ω)} = 0 ↔ ∀ x y, x ≠ y → P {ω | U ω x = U ω y} = 0 := by
  rw [claim_1_6_tie_union]
  simp only [measure_iUnion_null_iff]

/-- A continuous function on a real vector space of dimension at least two is not one-to-one. -/
theorem claim_1_6_continuous_not_injective {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] (hE : 1 < Module.rank ℝ E)
    {u : E → ℝ} (hu : Continuous u) : ¬ Function.Injective u := by
  intro hi
  have hn : Nontrivial E := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hE)
  obtain ⟨a, b, hab⟩ : ∃ a b, u a < u b := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne E
    rcases lt_or_gt_of_ne fun h => hab (hi h) with h | h
    · exact ⟨a, b, h⟩
    · exact ⟨b, a, h⟩
  have hc : IsPreconnected (Set.univ : Set E) := convex_univ.isPreconnected
  obtain ⟨m, hm1, hm2⟩ := exists_between hab
  obtain ⟨p, -, hp⟩ := hc.intermediate_value (Set.mem_univ a) (Set.mem_univ b) hu.continuousOn
    ⟨hm1.le, hm2.le⟩
  have ha : a ∈ ({p}ᶜ : Set E) := fun h => by
    rw [Set.mem_singleton_iff.1 h, hp] at hm1
    exact lt_irrefl _ hm1
  have hb : b ∈ ({p}ᶜ : Set E) := fun h => by
    rw [Set.mem_singleton_iff.1 h, hp] at hm2
    exact lt_irrefl _ hm2
  obtain ⟨q, hq, hq2⟩ := (isConnected_compl_singleton_of_one_lt_rank hE p).isPreconnected
    |>.intermediate_value ha hb hu.continuousOn ⟨hm1.le, hm2.le⟩
  exact hq (hi (hq2.trans hp.symm))

/-- **Continuous utilities on a multidimensional set always have ties** (Strzalecki, p. 15), so that
`P(T) = 1`. -/
theorem claim_1_6_continuous_ties {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (hE : 1 < Module.rank ℝ E) (P : Measure Ω)
    [IsProbabilityMeasure P] {U : Ω → E → ℝ} (hU : ∀ ω, Continuous (U ω)) :
    P {ω | ¬ Function.Injective (U ω)} = 1 := by
  have h : {ω | ¬ Function.Injective (U ω)} = Set.univ :=
    Set.eq_univ_of_forall fun ω => claim_1_6_continuous_not_injective hE (hU ω)
  rw [h, measure_univ]

/-- **And yet any two given alternatives may be tied with probability zero** (Strzalecki, p. 15):
linear utilities `U_a(x) = a · x` on `ℝ^n`, `n ≥ 2`, with `a` uniformly distributed on the unit
cube, are continuous and proper, and there are ties with probability one. -/
theorem claim_1_6_linear_utilities {n : ℕ} (hn : 2 ≤ n) :
    ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
      (Measurable fun (a : Fin n → ℝ) (x : Fin n → ℝ) => ∑ i, a i * x i) ∧
      (∀ a : Fin n → ℝ, Continuous fun x : Fin n → ℝ => ∑ i, a i * x i) ∧
      IsProper P (fun (a : Fin n → ℝ) (x : Fin n → ℝ) => ∑ i, a i * x i) ∧
      P {a | ¬ Function.Injective fun x : Fin n → ℝ => ∑ i, a i * x i} = 1 := by
  have hP : IsProbabilityMeasure ((volume : Measure (Fin n → ℝ)).restrict (Set.Icc 0 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc_pi]
    simp
  have hc : ∀ a : Fin n → ℝ, Continuous fun x : Fin n → ℝ => ∑ i, a i * x i := fun a => by
    fun_prop
  have hr : 1 < Module.rank ℝ (Fin n → ℝ) := by
    rw [rank_fin_fun]
    exact_mod_cast hn
  refine ⟨_, hP, measurable_pi_iff.2 fun x => by fun_prop, hc, ?_,
    claim_1_6_continuous_ties hr _ hc⟩
  refine isProper_iff.2 fun x y hxy => ae_restrict_of_ae ?_
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i, (x i - y i) • LinearMap.proj i
  have hL : ∀ a, L a = ∑ i, (x i - y i) * a i := fun a => by simp [L]
  have hz : volume (LinearMap.ker L : Set (Fin n → ℝ)) = 0 := by
    refine Measure.addHaar_submodule volume _ fun ht => hxy ?_
    have h1 : L (fun i => x i - y i) = 0 := by
      have : (fun i => x i - y i) ∈ LinearMap.ker L := ht ▸ Submodule.mem_top
      exact this
    rw [hL] at h1
    funext i
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (x i - y i)).1 h1 i
      (Finset.mem_univ i)
    exact sub_eq_zero.1 (mul_self_eq_zero.1 h2)
  refine (measure_eq_zero_iff_ae_notMem.1 hz).mono fun a ha he => ha ?_
  have h3 : L a = 0 := by
    rw [hL, ← sub_eq_zero.2 he, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  exact h3

end Strzalecki.RandomUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Independent shocks with a density

Strzalecki, *Stochastic Choice Theory*, Section 1.7 (pp. 15-17): facts on distributions that the
book uses without comment. Independent shocks with absolutely continuous distributions are smooth
in the sense of Definition 1.11, also for infinite `X`; if in addition every single distribution
has a positive density, then so has the joint distribution. The Gumbel distribution has a positive
density.
-/

namespace Strzalecki.RandomUtility

open MeasureTheory ProbabilityTheory

variable {X : Type*} {Ω : Type*} [MeasurableSpace Ω]

/-! ### Products of absolutely continuous measures -/

/-- Absolute continuity can be tested after a measurable equivalence. -/
theorem absolutelyContinuous_of_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) {μ ν : Measure α} (h : μ.map e ≪ ν.map e) : μ ≪ ν := by
  have h1 : ∀ τ : Measure α, (τ.map e).map e.symm = τ := fun τ => by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  rw [← h1 μ, ← h1 ν]
  exact h.map e.symm.measurable

/-- A product of finitely many measures is absolutely continuous if the factors are; the index set
is `Fin n`. -/
theorem absolutelyContinuous_pi_fin : ∀ (n : ℕ) (μ ν : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    [∀ i, SigmaFinite (ν i)], (∀ i, μ i ≪ ν i) → Measure.pi μ ≪ Measure.pi ν
  | 0, μ, ν, _, _, _ => by
    rw [Measure.pi_of_empty μ 0, Measure.pi_of_empty ν 0]
  | n + 1, μ, ν, _, _, h => by
    refine absolutelyContinuous_of_map_equiv (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0) ?_
    rw [(measurePreserving_piFinSuccAbove μ 0).map_eq,
      (measurePreserving_piFinSuccAbove ν 0).map_eq]
    exact (h 0).prod (absolutelyContinuous_pi_fin n _ _ fun i => h _)

/-- A product of finitely many measures is absolutely continuous if the factors are. -/
theorem absolutelyContinuous_pi {ι : Type*} [Fintype ι] {μ ν : ι → Measure ℝ}
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] (h : ∀ i, μ i ≪ ν i) :
    Measure.pi μ ≪ Measure.pi ν := by
  let e := (Fintype.equivFin ι).symm
  refine absolutelyContinuous_of_map_equiv (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e).symm ?_
  rw [((measurePreserving_piCongrLeft μ e).symm _).map_eq,
    ((measurePreserving_piCongrLeft ν e).symm _).map_eq]
  exact absolutelyContinuous_pi_fin _ _ _ fun i => h _

/-! ### Independent shocks -/

/-- The joint distribution of finitely many independent shocks is the product of their
distributions. -/
theorem map_restrict_independent {P : Measure Ω} {ε : Ω → X → ℝ}
    (hind : iIndepFun (fun x ω => ε ω x) P) (hε : ∀ x, Measurable fun ω => ε ω x) (A : Finset X) :
    P.map (fun ω (x : A) => ε ω x) = Measure.pi fun x : A => P.map fun ω => ε ω x := by
  have := hind.isProbabilityMeasure
  exact (iIndepFun_iff_map_fun_eq_pi_map fun x : A => (hε x).aemeasurable).1
    (hind.precomp Subtype.val_injective)

/-- **Independent shocks with densities are smooth**; the set `X` is arbitrary. -/
theorem isSmooth_of_independent {P : Measure Ω} {ε : Ω → X → ℝ}
    (hind : iIndepFun (fun x ω => ε ω x) P) (hε : ∀ x, Measurable fun ω => ε ω x)
    (h : ∀ x, P.map (fun ω => ε ω x) ≪ volume) : IsSmooth P ε := by
  have := hind.isProbabilityMeasure
  intro A
  rw [map_restrict_independent hind hε A]
  exact absolutelyContinuous_pi fun x => h x

/-- The shocks have an everywhere positive density iff their joint distribution and Lebesgue
measure have the same sets of measure zero. -/
theorem hasPositiveDensity_iff [Fintype X] {P : Measure Ω} [IsFiniteMeasure P] {ε : Ω → X → ℝ} :
    HasPositiveDensity P ε ↔ P.map ε ≪ volume ∧ volume ≪ P.map ε := by
  constructor
  · rintro ⟨f, hf, h0, h⟩
    rw [h]
    exact ⟨withDensity_absolutelyContinuous _ _,
      withDensity_absolutelyContinuous' hf.aemeasurable (ae_of_all _ fun e => (h0 e).ne')⟩
  · rintro ⟨h1, h2⟩
    let g := (P.map ε).rnDeriv volume
    have hg : Measurable g := Measure.measurable_rnDeriv _ _
    have h3 : ∀ᵐ e ∂(volume : Measure (X → ℝ)), 0 < g e := h2.ae_le (Measure.rnDeriv_pos h1)
    refine ⟨fun e => if 0 < g e then g e else 1,
      Measurable.ite (measurableSet_lt measurable_const hg) hg measurable_const, fun e => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact h
      · exact one_pos
    · refine (Measure.withDensity_rnDeriv_eq _ _ h1).symm.trans (withDensity_congr_ae ?_)
      exact h3.mono fun e he => (ite_eq_left he).symm

/-- **Independent shocks with positive densities have a positive joint density.** -/
theorem hasPositiveDensity_of_independent [Fintype X] {P : Measure Ω} {ε : Ω → X → ℝ}
    (hind : iIndepFun (fun x ω => ε ω x) P) (hε : ∀ x, Measurable fun ω => ε ω x)
    (h : ∀ x, P.map (fun ω => ε ω x) ≪ volume) (h' : ∀ x, volume ≪ P.map fun ω => ε ω x) :
    HasPositiveDensity P ε := by
  have := hind.isProbabilityMeasure
  have h1 : P.map ε = Measure.pi fun x => P.map fun ω => ε ω x :=
    (iIndepFun_iff_map_fun_eq_pi_map fun x => (hε x).aemeasurable).1 hind
  rw [hasPositiveDensity_iff, h1]
  exact ⟨absolutelyContinuous_pi h, absolutelyContinuous_pi h'⟩

/-! ### The Gumbel distribution -/

/-- The Gumbel distribution is absolutely continuous. -/
theorem gumbel_absolutelyContinuous :
    CE.StochasticChoice.gumbelMeasure 1 ≪ (volume : Measure ℝ) := by
  have h0 : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  have hf : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  have hm : Measurable fun d : ℝ => -Real.log d := Real.measurable_log.neg
  rw [CE.StochasticChoice.gumbelMeasure, Measure.map_apply hm hN, h0,
    withDensity_apply_eq_zero hf]
  have h1 : volume ((fun t : ℝ => Real.exp (-t)) '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (Differentiable.differentiableOn (by fun_prop)) hN0
  have h2 : volume ({0} : Set ℝ) = 0 := Real.volume_singleton
  refine measure_mono_null (fun d hd => ?_) (measure_union_null h1 h2)
  rcases lt_trichotomy d 0 with h | h | h
  · exact absurd (exponentialPDF_of_neg h) hd.1
  · exact Or.inr h
  · exact Or.inl ⟨-Real.log d, hd.2, by simp only [neg_neg, Real.exp_log h]⟩

/-- Lebesgue measure is absolutely continuous with respect to the Gumbel distribution, so the
density of the Gumbel distribution is positive. -/
theorem volume_absolutelyContinuous_gumbel :
    (volume : Measure ℝ) ≪ CE.StochasticChoice.gumbelMeasure 1 := by
  have h0 : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  have hf : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  have hm : Measurable fun d : ℝ => -Real.log d := Real.measurable_log.neg
  rw [CE.StochasticChoice.gumbelMeasure, Measure.map_apply hm hN, h0,
    withDensity_apply_eq_zero hf] at hN0
  have h1 : volume (((fun d : ℝ => -Real.log d) ⁻¹' N) ∩ Set.Ioi 0) = 0 := by
    refine measure_mono_null ?_ hN0
    rintro d ⟨hd, hd0 : 0 < d⟩
    refine ⟨?_, hd⟩
    rw [Set.mem_ofPred_eq, exponentialPDF_of_nonneg hd0.le]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h2 : volume ((fun d : ℝ => -Real.log d) '' (((fun d : ℝ => -Real.log d) ⁻¹' N) ∩
      Set.Ioi 0)) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ h1
    refine DifferentiableOn.neg fun d hd => ?_
    exact (Real.differentiableAt_log (ne_of_gt hd.2)).differentiableWithinAt
  refine measure_mono_null (fun t ht => ?_) h2
  have h3 : -Real.log (Real.exp (-t)) = t := by rw [Real.log_exp, neg_neg]
  exact ⟨Real.exp (-t), ⟨by rw [Set.mem_preimage, h3]; exact ht, Real.exp_pos _⟩, h3⟩

end Strzalecki.RandomUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Additive random utility

Strzalecki, *Stochastic Choice Theory*, Section 1.7 (pp. 15-17) and Appendix A.1 (p. 167):
Proposition 1.12, that random utility and additive random utility agree for a finite set `X`, with
shocks that have a density and all moments; logit (Definition 1.13); positivity (Axiom 1.14), which
follows from a positive density and cannot be refuted with finite data; and Example A.1, that
positivity does not imply a representation with a positive density.

In the proof of Proposition 1.12 the book takes a truncated normal distribution on each cone of
utilities with a given order. Here it is the uniform distribution on a unit cube inside the cone,
so that the shocks are even bounded.
-/

namespace Strzalecki.RandomUtility

open MeasureTheory ProbabilityTheory

universe u

variable {X : Type u}

/-! ### Proposition 1.12 -/

/-- An open unit cube of utility vectors that all have the order `o`. -/
def orderCube [Fintype X] (o : CE.StochasticChoice.StrictUtility X) : Set (X → ℝ) :=
  Set.univ.pi fun x => Set.Ioo ((o x : ℕ) : ℝ) ((o x : ℕ) + 1)

theorem measurableSet_orderCube [Fintype X] (o : CE.StochasticChoice.StrictUtility X) :
    MeasurableSet (orderCube o) := MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem volume_orderCube [Fintype X] (o : CE.StochasticChoice.StrictUtility X) :
    volume (orderCube o) = 1 := by
  rw [orderCube, Real.volume_pi_Ioo]
  simp

/-- All utility vectors in the cube have the order `o`. -/
theorem le_iff_of_mem_orderCube [Fintype X] {o : CE.StochasticChoice.StrictUtility X}
    {e : X → ℝ} (he : e ∈ orderCube o) (x y : X) : e y ≤ e x ↔ o y ≤ o x := by
  have h : ∀ x, ((o x : ℕ) : ℝ) < e x ∧ e x < (o x : ℕ) + 1 := fun x => he x (Set.mem_univ x)
  have key : ∀ x y, o x < o y → e x < e y := by
    intro x y hxy
    have h1 : ((o x : ℕ) : ℝ) + 1 ≤ (o y : ℕ) := by exact_mod_cast hxy
    exact (h x).2.trans_le (h1.trans (h y).1.le)
  constructor
  · exact fun hle => not_lt.1 fun hlt => absurd hle (not_le.2 (key x y hlt))
  · intro hle
    rcases hle.lt_or_eq with hlt | heq
    · exact (key y x hlt).le
    · rw [o.injective heq]

/-- The mixture of the uniform distributions on the order cubes with weights `ν`. -/
noncomputable def cubeMixture [Fintype X] [DecidableEq X]
    (ν : CE.StochasticChoice.StrictUtility X → ℝ) : Measure (X → ℝ) :=
  ∑ o, ENNReal.ofReal (ν o) • volume.restrict (orderCube o)

theorem cubeMixture_apply [Fintype X] [DecidableEq X]
    (ν : CE.StochasticChoice.StrictUtility X → ℝ) (S : Set (X → ℝ)) :
    cubeMixture ν S = ∑ o, ENNReal.ofReal (ν o) * volume.restrict (orderCube o) S := by
  simp only [cubeMixture, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]

theorem cubeMixture_absolutelyContinuous [Fintype X] [DecidableEq X]
    (ν : CE.StochasticChoice.StrictUtility X → ℝ) : cubeMixture ν ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun S _ hS => ?_
  rw [cubeMixture_apply]
  refine Finset.sum_eq_zero fun o _ => ?_
  rw [Measure.absolutelyContinuous_restrict hS, mul_zero]

/-- The probability that `x` has the largest shock in `A`. -/
theorem cubeMixture_real [Fintype X] [DecidableEq X] {ν : CE.StochasticChoice.StrictUtility X → ℝ}
    (h0 : ∀ o, 0 ≤ ν o) (A : Finset X) (x : X) : (cubeMixture ν).real (utilityEvent A x) =
      ∑ o : CE.StochasticChoice.StrictUtility X with ∀ y ∈ A, o y ≤ o x, ν o := by
  have h1 : cubeMixture ν (utilityEvent A x) = ENNReal.ofReal
      (∑ o : CE.StochasticChoice.StrictUtility X with ∀ y ∈ A, o y ≤ o x, ν o) := by
    rw [cubeMixture_apply, ENNReal.ofReal_sum_of_nonneg fun o _ => h0 o, Finset.sum_filter]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Measure.restrict_apply (measurableSet_utilityEvent A x)]
    by_cases hp : ∀ y ∈ A, o y ≤ o x
    · have h2 : utilityEvent A x ∩ orderCube o = orderCube o :=
        Set.inter_eq_right.2 fun e he y hy => (le_iff_of_mem_orderCube he x y).2 (hp y hy)
      rw [h2, volume_orderCube, mul_one, ite_eq_left hp]
    · have h2 : utilityEvent A x ∩ orderCube o = ∅ :=
        Set.eq_empty_of_forall_notMem fun e he =>
          hp fun y hy => (le_iff_of_mem_orderCube he.2 x y).1 (he.1 y hy)
      rw [h2, measure_empty, mul_zero, ite_eq_right hp]
  rw [measureReal_def, h1, ENNReal.toReal_ofReal (Finset.sum_nonneg fun o _ => h0 o)]

theorem isProbabilityMeasure_cubeMixture [Fintype X] [DecidableEq X]
    {ν : CE.StochasticChoice.StrictUtility X → ℝ}
    (h : CE.StochasticChoice.IsPreferenceDistribution ν) :
    IsProbabilityMeasure (cubeMixture ν) := by
  refine ⟨?_⟩
  rw [cubeMixture_apply]
  simp only [Measure.restrict_apply_univ, volume_orderCube, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => h.1 o, h.2, ENNReal.ofReal_one]

/-- **Proposition 1.12, the construction** (Strzalecki, p. 16). If `X` is finite and `ρ` has a
random utility representation, then `ρ` is represented by `v + ε` with `v = 0` and shocks `ε`
that have a joint density, are bounded, and so have all moments. -/
theorem proposition_1_12_moments [Fintype X] {ρ : SCF X} (h : HasRU ρ) :
    ∃ P : Measure (X → ℝ), ARURep P (fun _ => 0) (fun e => e) ρ ∧
      (∃ f : (X → ℝ) → ENNReal, Measurable f ∧ P = volume.withDensity f) ∧
      (∀ᵐ e ∂P, ∀ x, |e x| ≤ (Fintype.card X : ℝ)) ∧
      ∀ (x : X) (k : ℕ), Integrable (fun e => |e x| ^ k) P := by
  classical
  obtain ⟨ν, hν, hρ⟩ := (hasPreferenceRep_iff_hasRU ρ).2 h
  have := isProbabilityMeasure_cubeMixture hν
  have hac := cubeMixture_absolutelyContinuous ν
  have hbd : ∀ᵐ e ∂cubeMixture ν, ∀ x, |e x| ≤ (Fintype.card X : ℝ) := by
    rw [ae_iff, cubeMixture_apply]
    refine Finset.sum_eq_zero fun o _ => mul_eq_zero_of_right _ (ae_iff.1 ?_)
    filter_upwards [ae_restrict_mem (measurableSet_orderCube o)] with e he x
    have h1 : ((o x : ℕ) : ℝ) < e x ∧ e x < (o x : ℕ) + 1 := he x (Set.mem_univ x)
    have h2 : ((o x : ℕ) : ℝ) + 1 ≤ Fintype.card X := by exact_mod_cast (o x).isLt
    rw [abs_of_pos ((Nat.cast_nonneg _).trans_lt h1.1)]
    exact h1.2.le.trans h2
  refine ⟨cubeMixture ν, ⟨⟨this, ?_, fun A x hx => ?_⟩, ?_⟩, ?_, hbd, fun x k => ?_⟩
  · simp only [zero_add]
    exact measurable_id
  · rw [hρ A trivial x hx, ← cubeMixture_real hν.1]
    simp only [zero_add]
    rfl
  · rw [isSmooth_iff measurable_id', Measure.map_id']
    exact hac
  · exact ⟨_, Measure.measurable_rnDeriv _ _, (Measure.withDensity_rnDeriv_eq _ _ hac).symm⟩
  · refine Integrable.of_bound (C := (Fintype.card X : ℝ) ^ k)
      (by fun_prop : Measurable fun e : X → ℝ => |e x| ^ k).aestronglyMeasurable ?_
    filter_upwards [hbd] with e he
    rw [norm_pow, Real.norm_eq_abs, abs_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (he x) k

/-- **Proposition 1.12** (Strzalecki, p. 16): for a finite set `X`, `ρ` has a random utility
representation iff it has an additive random utility representation. -/
theorem proposition_1_12 [Finite X] (ρ : SCF X) : HasRU ρ ↔ HasARU ρ := by
  have := Fintype.ofFinite X
  refine ⟨fun h => ?_, HasARU.hasRU⟩
  obtain ⟨P, hP, -⟩ := proposition_1_12_moments h
  exact ⟨X → ℝ, inferInstance, P, _, _, hP⟩

/-- **A proper random utility `v + ε` need not have smooth shocks** (Strzalecki, p. 15): for a
nonempty finite set `X` every random utility model is represented by `v = 0` and shocks with
finitely many values. -/
theorem claim_1_7_discrete_shocks [Finite X] [Nonempty X] {ρ : SCF X} (h : HasRU ρ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → X → ℝ),
      RURep P (fun ω x => 0 + ε ω x) ρ ∧ IsProper P (fun ω x => 0 + ε ω x) ∧
        (Set.range ε).Finite ∧ ¬ IsSmooth P ε := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨T, w, -, h0, h1, hρ⟩ := (claim_1_5_discrete ρ).1 h
  have h0' : ∀ s : T, 0 ≤ w s := fun s => h0 s s.2
  have hP := isProbabilityMeasure_finiteLaw h0' ((Finset.sum_coe_sort T w).trans h1)
  have hr : RURep (finiteLaw fun s : T => w s) (fun s x => 0 + s.1 x) ρ := by
    simp only [zero_add]
    refine ⟨hP, measurable_subtype_coe, fun A x hx => ?_⟩
    refine Eq.trans ?_ (finiteLaw_real_setOf h0' fun s : T => ∀ y ∈ A, s.1 y ≤ s.1 x).symm
    rw [hρ A x hx, Finset.sum_filter, Finset.sum_filter]
    exact (Finset.sum_coe_sort T fun u => if ∀ y ∈ A, u y ≤ u x then w u else 0).symm
  refine ⟨T, inferInstance, _, fun s => s.1, hr, hr.isProper, Set.finite_range _, fun hs => ?_⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  let F : T → ({x} : Finset X) → ℝ := fun s z => s.1 z
  have hF : Measurable F :=
    measurable_pi_iff.2 fun z => (measurable_pi_apply (z : X)).comp measurable_subtype_coe
  have hfin : (Set.range F).Finite := Set.finite_range F
  have : Nonempty ({x} : Finset X) := ⟨⟨x, Finset.mem_singleton_self x⟩⟩
  have h2 := hs {x} (hfin.measure_zero volume)
  rw [Measure.map_apply hF hfin.measurableSet, Set.preimage_range, measure_univ] at h2
  exact one_ne_zero h2

/-! ### Logit and probit -/

/-- **Definition 1.13** (Strzalecki, p. 16): `ρ` has a **logit** representation if it has an
additive random utility representation where the shocks `ε(x)` are independent with the type I
extreme value (Gumbel) distribution function `G(t) = exp(-exp(-t))`. -/
def HasLogitRep (ρ : SCF X) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (v : X → ℝ) (ε : Ω → X → ℝ),
    ARURep P v ε ρ ∧ iIndepFun (fun x ω => ε ω x) P ∧
      ∀ (x : X) (t : ℝ), P.real {ω | ε ω x ≤ t} = Real.exp (-Real.exp (-t))

/-- **Probit** (Strzalecki, p. 16): `ρ` has an additive random utility representation where the
joint distribution of the shocks on every finite set of alternatives is normal. -/
def HasProbitRep (ρ : SCF X) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (v : X → ℝ) (ε : Ω → X → ℝ),
    ARURep P v ε ρ ∧ ∀ A : Finset X, IsGaussian (P.map fun ω (x : A) => ε ω x)

/-- A shock with the distribution function of Definition 1.13 has the Gumbel distribution. -/
theorem map_eq_gumbel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {e : Ω → ℝ} (he : Measurable e)
    (h : ∀ t : ℝ, P.real {ω | e ω ≤ t} = Real.exp (-Real.exp (-t))) :
    P.map e = CE.StochasticChoice.gumbelMeasure 1 := by
  refine CE.StochasticChoice.eq_gumbel_of_cdf one_pos fun t => ?_
  rw [cdf_eq_real, map_measureReal_apply he measurableSet_Iic, neg_one_mul]
  exact h t

/-- **Independent Gumbel shocks are smooth**, so the requirement of a density in Definition 1.13 is
automatic; for a finite set `X` the density is everywhere positive. -/
theorem claim_1_7_gumbel_smooth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : Ω → X → ℝ}
    (hind : iIndepFun (fun x ω => ε ω x) P) (hε : ∀ x, Measurable fun ω => ε ω x)
    (h : ∀ (x : X) (t : ℝ), P.real {ω | ε ω x ≤ t} = Real.exp (-Real.exp (-t))) :
    IsSmooth P ε ∧ ∀ _ : Fintype X, HasPositiveDensity P ε := by
  have := hind.isProbabilityMeasure
  have h1 : ∀ x, P.map (fun ω => ε ω x) = CE.StochasticChoice.gumbelMeasure 1 := fun x =>
    map_eq_gumbel (hε x) (h x)
  refine ⟨isSmooth_of_independent hind hε fun x => ?_, fun _ =>
    hasPositiveDensity_of_independent hind hε (fun x => ?_) fun x => ?_⟩
  · rw [h1]
    exact gumbel_absolutelyContinuous
  · rw [h1]
    exact gumbel_absolutelyContinuous
  · rw [h1]
    exact volume_absolutelyContinuous_gumbel

/-- **The logit formula** (Strzalecki, pp. 16, 29): in a logit representation with representative
utility `v`, `ρ(x, A) = e^{v(x)} / ∑_{y ∈ A} e^{v(y)}`. -/
theorem claim_1_7_logit_formula {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : X → ℝ}
    {ε : Ω → X → ℝ} {ρ : SCF X} (h : ARURep P v ε ρ) (hind : iIndepFun (fun x ω => ε ω x) P)
    (hG : ∀ (x : X) (t : ℝ), P.real {ω | ε ω x ≤ t} = Real.exp (-Real.exp (-t)))
    {A : Finset X} {x : X} (hx : x ∈ A) :
    ρ.P A x = Real.exp (v x) / ∑ y ∈ A, Real.exp (v y) := by
  have := h.ru.isProb
  have hε : ∀ x, Measurable fun ω => ε ω x := measurable_pi_iff.1 h.measurable
  rw [h.ru.prob_eq A x hx]
  exact CE.StochasticChoice.gumbel_choice_probability one_pos hind hε
    (fun x => map_eq_gumbel (hε x) (hG x)) v hx

/-- **Logit models exist** for every set `X` and every representative utility `v`. -/
theorem claim_1_7_logit_exists (v : X → ℝ) : ∃ ρ : SCF X, HasLogitRep ρ ∧
    ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = Real.exp (v x) / ∑ y ∈ A, Real.exp (v y) := by
  have := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  obtain ⟨hind, hlaw⟩ :=
    CE.StochasticChoice.canonical_shocks (X := X) (CE.StochasticChoice.gumbelMeasure 1)
  have hG : ∀ (x : X) (t : ℝ), (Measure.infinitePi fun _ : X =>
      CE.StochasticChoice.gumbelMeasure 1).real {e | e x ≤ t} = Real.exp (-Real.exp (-t)) := by
    intro x t
    have h1 := map_measureReal_apply (μ := Measure.infinitePi fun _ : X =>
      CE.StochasticChoice.gumbelMeasure 1) (measurable_pi_apply x) (measurableSet_Iic (a := t))
    rw [hlaw x, CE.StochasticChoice.gumbel_real_Iic one_pos, neg_one_mul] at h1
    exact h1.symm
  obtain ⟨ρ, hρ⟩ := exists_aruRep _ (ε := fun (e : X → ℝ) => e) measurable_id
    (claim_1_7_gumbel_smooth hind (fun x => measurable_pi_apply x) hG).1 v
  exact ⟨ρ, ⟨X → ℝ, inferInstance, _, v, _, hρ, hind, hG⟩, fun A x hx =>
    claim_1_7_logit_formula hρ hind hG hx⟩

/-! ### Positivity -/

/-- With a positive density every nonempty open set of shocks has positive probability. -/
theorem HasPositiveDensity.real_pos [Fintype X] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : Ω → X → ℝ} (h : HasPositiveDensity P ε) (hε : Measurable ε)
    {O : Set (X → ℝ)} (hO : IsOpen O) (hne : O.Nonempty) : 0 < P.real (ε ⁻¹' O) := by
  refine lt_of_le_of_ne measureReal_nonneg fun h0 => ?_
  rw [← map_measureReal_apply hε hO.measurableSet, eq_comm, measureReal_eq_zero_iff] at h0
  exact (hO.measure_pos volume hne).ne' ((hasPositiveDensity_iff.1 h).2 h0)

/-- **A positive density implies positivity** (Strzalecki, p. 16), for a finite set `X`. -/
theorem claim_1_7_positive_density [Fintype X] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : X → ℝ} {ε : Ω → X → ℝ} {ρ : SCF X} (h : ARURep P v ε ρ) (hd : HasPositiveDensity P ε) :
    Positivity ρ := by
  classical
  have := h.ru.isProb
  intro A x hx
  rw [h.ru.prob_eq A x hx]
  let O : Set (X → ℝ) := ⋂ y ∈ A.erase x, {e | v y + e y < v x + e x}
  have hO : IsOpen O := isOpen_biInter_finset fun y _ => isOpen_lt (by fun_prop) (by fun_prop)
  have hne : O.Nonempty := by
    refine ⟨fun z => (if z = x then 1 else 0) - v z, Set.mem_iInter₂.2 fun y hy => ?_⟩
    simp [Finset.ne_of_mem_erase hy]
  refine (hd.real_pos h.measurable hO hne).trans_le (measureReal_mono fun ω hω y hy => ?_)
  by_cases hyx : y = x
  · rw [hyx]
  · exact (Set.mem_iInter₂.1 hω y (Finset.mem_erase.2 ⟨hyx, hy⟩)).le

/-- **A positive density makes the choice probability strictly smaller in a larger menu**, the step
behind Example A.1 (Strzalecki, p. 167). -/
theorem claim_A_1_strict [Fintype X] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : X → ℝ}
    {ε : Ω → X → ℝ} {ρ : SCF X} (h : ARURep P v ε ρ) (hd : HasPositiveDensity P ε)
    {A B : Finset X} (hAB : A ⊂ B) {x : X} (hx : x ∈ A) : ρ.P B x < ρ.P A x := by
  classical
  have := h.ru.isProb
  have hsub := hAB.subset
  obtain ⟨w, hwB, hwA⟩ := Finset.exists_of_ssubset hAB
  have hwx : w ≠ x := fun he => hwA (he ▸ hx)
  have hU := h.ru.measurable
  let O : Set (X → ℝ) := (⋂ y ∈ A.erase x, {e | v y + e y < v x + e x}) ∩
    {e | v x + e x < v w + e w}
  have hO : IsOpen O := (isOpen_biInter_finset fun y _ =>
    isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
  have hne : O.Nonempty := by
    refine ⟨fun z => (if z = x then 1 else if z = w then 2 else 0) - v z,
      Set.mem_iInter₂.2 fun y hy => ?_, ?_⟩
    · have h1 : y ≠ w := fun he => hwA (he ▸ Finset.mem_of_mem_erase hy)
      simp [Finset.ne_of_mem_erase hy, h1]
    · simp [hwx]
  have h1 := hd.real_pos h.measurable hO hne
  rw [h.ru.prob_eq A x hx, h.ru.prob_eq B x (hsub hx)]
  have hdis : Disjoint (argmaxEvent (fun ω x => v x + ε ω x) B x) (ε ⁻¹' O) :=
    Set.disjoint_left.2 fun ω hω hω' => absurd (hω w hwB) (not_le.2 hω'.2)
  have h2 := measureReal_union (μ := P) hdis (h.measurable hO.measurableSet)
  have h3 : argmaxEvent (fun ω x => v x + ε ω x) B x ∪ ε ⁻¹' O ⊆
      argmaxEvent (fun ω x => v x + ε ω x) A x := by
    rintro ω (hω | hω) y hy
    · exact hω y (hsub hy)
    · by_cases hyx : y = x
      · rw [hyx]
      · exact (Set.mem_iInter₂.1 hω.1 y (Finset.mem_erase.2 ⟨hyx, hy⟩)).le
  have h4 := measureReal_mono (μ := P) h3
  linarith

/-- **Positivity cannot be refuted by finite data** (Strzalecki, pp. 16-17; McFadden). Every
stochastic choice function is the uniform limit of functions that satisfy positivity. -/
theorem claim_1_7_positivity_approximation (ρ : SCF X) {η : ℝ} (hη : 0 < η) :
    ∃ τ : SCF X, Positivity τ ∧ ∀ (A : Finset X) (x : X), |τ.P A x - ρ.P A x| ≤ η := by
  let t : ℝ := min η 1
  have ht0 : 0 < t := lt_min hη one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  have hinv : ∀ (A : Finset X), 0 ≤ (A.card : ℝ)⁻¹ ∧ (A.card : ℝ)⁻¹ ≤ 1 := fun A =>
    ⟨inv_nonneg.2 (Nat.cast_nonneg _), Nat.cast_inv_le_one _⟩
  refine ⟨SCF.mk' (fun A x => (1 - t) * ρ.P A x + t * (A.card : ℝ)⁻¹)
    (fun A x _ => add_nonneg (mul_nonneg (by linarith) (ρ.nonneg A x))
      (mul_nonneg ht0.le (hinv A).1)) fun A hA => ?_, fun A x hx => ?_, fun A x => ?_⟩
  · have hc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hA).ne'
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ρ.sum_eq_one A hA, Finset.sum_const,
      nsmul_eq_mul]
    field_simp
    ring
  · rw [SCF.mk'_apply hx]
    have hc : 0 < (A.card : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨x, hx⟩))
    have h1 : 0 ≤ (1 - t) * ρ.P A x := mul_nonneg (by linarith) (ρ.nonneg A x)
    have h2 := mul_pos ht0 hc
    linarith
  · by_cases hx : x ∈ A
    · rw [SCF.mk'_apply hx]
      have h1 : (1 - t) * ρ.P A x + t * (A.card : ℝ)⁻¹ - ρ.P A x =
          t * ((A.card : ℝ)⁻¹ - ρ.P A x) := by ring
      rw [h1, abs_mul, abs_of_pos ht0]
      have h2 : |(A.card : ℝ)⁻¹ - ρ.P A x| ≤ 1 := by
        rw [abs_le]
        have := ρ.nonneg A x
        have := ρ.le_one A x
        have := hinv A
        constructor <;> linarith
      calc t * |(A.card : ℝ)⁻¹ - ρ.P A x| ≤ t * 1 := mul_le_mul_of_nonneg_left h2 ht0.le
        _ ≤ η := by rw [mul_one]; exact min_le_left _ _
    · rw [CE.StochasticChoice.ChoiceProbabilities.eq_zero _ A x hx, ρ.eq_zero A x hx,
        sub_self, abs_zero]
      exact hη.le

/-- **Under positivity every finite sample has positive likelihood** (Strzalecki, p. 16): the
probability of the observations `x i ∈ A i`, `i = 1, …, n`, in independent choices is not zero. -/
theorem claim_1_7_likelihood_pos {ρ : SCF X} (h : Positivity ρ) {n : ℕ} (A : Fin n → Finset X)
    (x : Fin n → X) (hx : ∀ i, x i ∈ A i) : 0 < ∏ i, ρ.P (A i) (x i) :=
  Finset.prod_pos fun i _ => h (A i) (x i) (hx i)

/-- Conversely, if all samples of size one have positive likelihood, then positivity holds. -/
theorem claim_1_7_likelihood_iff (ρ : SCF X) : Positivity ρ ↔
    ∀ (n : ℕ) (A : Fin n → Finset X) (x : Fin n → X), (∀ i, x i ∈ A i) →
      0 < ∏ i, ρ.P (A i) (x i) := by
  refine ⟨fun h n A x hx => claim_1_7_likelihood_pos h A x hx, fun h A x hx => ?_⟩
  have h1 := h 1 (fun _ => A) (fun _ => x) fun _ => hx
  rwa [Fin.prod_univ_one] at h1

/-! ### Example A.1 -/

/-- The three strict preferences of **Example A.1** (Strzalecki, p. 167) on `{x, y, z} = {0, 1, 2}`:
`x ≻ y ≻ z`, `y ≻ x ≻ z` and `z ≻ x ≻ y`. -/
def exampleA1Order : Fin 3 → CE.StochasticChoice.StrictUtility (Fin 3) :=
  ![Equiv.swap 0 2, finRotate 3, Equiv.swap 0 1]

/-- The distribution of **Example A.1**: probability `1/3` for each of the three preferences. -/
noncomputable def exampleA1Law : CE.StochasticChoice.StrictUtility (Fin 3) → ℝ :=
  mixPreference (fun _ => 1 / 3) exampleA1Order

/-- The orders in **Example A.1**: `x ≻ y ≻ z`, `y ≻ x ≻ z` and `z ≻ x ≻ y`, each with probability
`1/3`; it is a distribution over strict preferences. -/
theorem example_A_1_law :
    (exampleA1Order 0 2 < exampleA1Order 0 1 ∧ exampleA1Order 0 1 < exampleA1Order 0 0) ∧
    (exampleA1Order 1 2 < exampleA1Order 1 0 ∧ exampleA1Order 1 0 < exampleA1Order 1 1) ∧
    (exampleA1Order 2 1 < exampleA1Order 2 0 ∧ exampleA1Order 2 0 < exampleA1Order 2 2) ∧
    (∀ i, exampleA1Law (exampleA1Order i) = 1 / 3) ∧
    CE.StochasticChoice.IsPreferenceDistribution exampleA1Law := by
  refine ⟨by decide, by decide, by decide, fun i => ?_,
    isPreferenceDistribution_mixPreference (fun _ => by norm_num) (by norm_num) _⟩
  have h : ∀ i j, exampleA1Order i = exampleA1Order j ↔ i = j := by decide
  simp only [exampleA1Law, mixPreference, h]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]

/-- The stochastic choice function of **Example A.1**. -/
noncomputable def exampleA1 : SCF (Fin 3) :=
  CE.StochasticChoice.inducedSystem exampleA1Law example_A_1_law.2.2.2.2

/-- **Example A.1** (Strzalecki, p. 167; Ricky Li). The stochastic choice function `exampleA1`
satisfies positivity and has an additive random utility representation, `z` is chosen from `{y, z}`
and from `{x, y, z}` with the same probability `1/3`, and there is no additive random utility
representation with an everywhere positive density. -/
theorem example_A_1 : Positivity exampleA1 ∧ HasARU exampleA1 ∧
    exampleA1.P {1, 2} 2 = 1 / 3 ∧ exampleA1.P {0, 1, 2} 2 = 1 / 3 ∧
    ¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (v : Fin 3 → ℝ)
        (ε : Ω → Fin 3 → ℝ), ARURep P v ε exampleA1 ∧ HasPositiveDensity P ε := by
  have hr := CE.StochasticChoice.inducedSystem_rationalizes exampleA1Law example_A_1_law.2.2.2.2
  have hP : ∀ A : Finset (Fin 3), ∀ x ∈ A, exampleA1.P A x =
      ∑ i with ∀ y ∈ A, exampleA1Order i y ≤ exampleA1Order i x, (1 / 3 : ℝ) := by
    intro A x hx
    refine (hr.2 A trivial x hx).trans ?_
    convert sum_mixPreference (fun _ => (1 / 3 : ℝ)) exampleA1Order fun o => ∀ y ∈ A, o y ≤ o x
    rfl
  have h1 : exampleA1.P {1, 2} 2 = 1 / 3 := by
    rw [hP _ _ (by decide), Finset.sum_const,
      show (Finset.univ.filter fun i : Fin 3 => ∀ y ∈ ({1, 2} : Finset (Fin 3)),
        exampleA1Order i y ≤ exampleA1Order i 2).card = 1 by decide, one_smul]
  have h2 : exampleA1.P {0, 1, 2} 2 = 1 / 3 := by
    rw [hP _ _ (by decide), Finset.sum_const,
      show (Finset.univ.filter fun i : Fin 3 => ∀ y ∈ ({0, 1, 2} : Finset (Fin 3)),
        exampleA1Order i y ≤ exampleA1Order i 2).card = 1 by decide, one_smul]
  refine ⟨fun A x hx => ?_, (proposition_1_12 _).1 ((hasPreferenceRep_iff_hasRU _).1 ⟨_, hr⟩),
    h1, h2, ?_⟩
  · have h3 : ∀ A : Finset (Fin 3), ∀ x ∈ A, ∃ i, ∀ y ∈ A,
        exampleA1Order i y ≤ exampleA1Order i x := by decide
    obtain ⟨i, hi⟩ := h3 A x hx
    rw [hP A x hx]
    exact Finset.sum_pos (fun _ _ => by norm_num) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  · rintro ⟨Ω, m, P, v, ε, h, hd⟩
    have h4 := claim_A_1_strict h hd (A := {1, 2}) (B := {0, 1, 2}) (by decide) (x := 2) (by decide)
    rw [h1, h2] at h4
    exact lt_irrefl _ h4

end Strzalecki.RandomUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The law of comparative judgment

Strzalecki, *Stochastic Choice Theory*, Example 1.15 and footnote 13 (p. 17), with the stylized
facts of Example 1.5 (pp. 8-9). Thurstone's model: the perception of `x` is `γ(x) + ε(x)`, with `γ`
strictly increasing and `ε(x)` independent and normal with mean zero and standard deviation `σ`.

* `example_1_15`: `ρ(x, y) = Φ((γ(x) - γ(y)) / (σ √2))`, where `Φ` is the standard normal
  distribution function.
* S-shape means convex below some point and concave above it. It holds for `γ` affine and for
  `γ = log`, but not for every strictly increasing `γ` (`example_1_15_s_shape_printed_false`).
* With `γ = log` sensitivity is diminishing, also in the sense of footnote 8: the interquartile
  range is proportional to `y`.
* Neither the frequency of the menus nor the payoffs have an effect.
* "Probit in payoffs" gives a step function (footnote 13).
-/

namespace Strzalecki.RandomUtility

open MeasureTheory ProbabilityTheory

universe u

variable {X : Type u}

/-! ### The standard normal distribution function -/

/-- The standard normal distribution function `Φ`. -/
noncomputable def normalCDF (t : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Iic t)

theorem normalCDF_eq_cdf (t : ℝ) : normalCDF t = cdf (gaussianReal 0 1) t :=
  (cdf_eq_real _ t).symm

/-- The density of the standard normal distribution is the derivative of `Φ`. -/
theorem hasDerivAt_normalCDF (t : ℝ) :
    HasDerivAt normalCDF ((√(2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) t := by
  have h0 : ∀ x, gaussianPDFReal 0 1 x = (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    intro x
    simp [gaussianPDFReal]
  have hc : Continuous (gaussianPDFReal 0 1) := by
    rw [funext h0]
    fun_prop
  have hint : ∀ s, IntegrableOn (gaussianPDFReal 0 1) (Set.Iic s) := fun s =>
    (integrable_gaussianPDFReal 0 1).integrableOn
  have h1 : ∀ s, normalCDF s = ∫ x in Set.Iic s, gaussianPDFReal 0 1 x := by
    intro s
    rw [normalCDF, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x)]
  have h2 : normalCDF = fun s => normalCDF 0 + ∫ x in (0 : ℝ)..s, gaussianPDFReal 0 1 x := by
    funext s
    rw [← intervalIntegral.integral_Iic_sub_Iic (hint 0) (hint s), h1, h1]
    ring
  rw [h2, ← h0]
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _

theorem continuous_normalCDF : Continuous normalCDF :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_normalCDF t).continuousAt

theorem strictMono_normalCDF : StrictMono normalCDF := by
  refine strictMono_of_deriv_pos fun t => ?_
  rw [(hasDerivAt_normalCDF t).deriv]
  positivity

/-- `Φ(-t) = 1 - Φ(t)`. -/
theorem normalCDF_neg (t : ℝ) : normalCDF (-t) = 1 - normalCDF t := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h1 : gaussianReal 0 1 = (gaussianReal 0 1).map fun x => -x := by
    rw [gaussianReal_map_neg, neg_zero]
  have h2 : (gaussianReal 0 1).real (Set.Iic (-t)) = (gaussianReal 0 1).real (Set.Ici t) := by
    conv_lhs => rw [h1, map_measureReal_apply measurable_neg measurableSet_Iic]
    congr 1
    ext x
    exact neg_le_neg_iff (a := x) (b := t)
  rw [normalCDF, h2, normalCDF, ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]
  exact measureReal_congr Ioi_ae_eq_Ici.symm

/-- `Φ(0) = 1/2`. -/
theorem normalCDF_zero : normalCDF 0 = 1 / 2 := by
  have h := normalCDF_neg 0
  rw [neg_zero] at h
  linarith

theorem normalCDF_mem_Ioo (t : ℝ) : normalCDF t ∈ Set.Ioo 0 1 := by
  have h0 : ∀ s, 0 ≤ normalCDF s := fun s => measureReal_nonneg
  have h1 : ∀ s, normalCDF s ≤ 1 := fun s => measureReal_le_one
  exact ⟨(h0 (t - 1)).trans_lt (strictMono_normalCDF (by linarith)),
    (strictMono_normalCDF (by linarith : t < t + 1)).trans_le (h1 _)⟩

/-- `Φ` takes every value between zero and one. -/
theorem exists_normalCDF_eq {p : ℝ} (hp : p ∈ Set.Ioo 0 1) : ∃ q, normalCDF q = p := by
  have h1 : Filter.Tendsto normalCDF Filter.atBot (nhds 0) := by
    rw [funext normalCDF_eq_cdf]
    exact tendsto_cdf_atBot _
  have h2 : Filter.Tendsto normalCDF Filter.atTop (nhds 1) := by
    rw [funext normalCDF_eq_cdf]
    exact tendsto_cdf_atTop _
  obtain ⟨a, ha⟩ := (h1.eventually_lt_const hp.1).exists
  obtain ⟨b, hb⟩ := (h2.eventually_const_lt hp.2).exists
  exact mem_range_of_exists_le_of_exists_ge continuous_normalCDF ⟨a, ha.le⟩ ⟨b, hb.le⟩

/-! ### Thurstone's model -/

/-- **Thurstone's model** (Strzalecki, Example 1.15, p. 17): an additive random utility with
representative utility `γ` and shocks `ε(x)` that are independent and normal with mean zero and
standard deviation `σ`. -/
def IsThurstone (γ : X → ℝ) (σ : ℝ) (ρ : SCF X) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → X → ℝ), ARURep P γ ε ρ ∧
    iIndepFun (fun x ω => ε ω x) P ∧
      ∀ x, P.map (fun ω => ε ω x) = gaussianReal 0 (σ ^ 2).toNNReal

/-- **Thurstone's model exists** for every `γ` and every `σ > 0`, on every set `X`. -/
theorem example_1_15_exists (γ : X → ℝ) {σ : ℝ} (hσ : 0 < σ) : ∃ ρ : SCF X, IsThurstone γ σ ρ := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  obtain ⟨hind, hlaw⟩ :=
    CE.StochasticChoice.canonical_shocks (X := X) (gaussianReal 0 (σ ^ 2).toNNReal)
  obtain ⟨ρ, hρ⟩ := exists_aruRep _ (ε := fun (e : X → ℝ) => e) measurable_id
    (isSmooth_of_independent hind (fun x => measurable_pi_apply x) fun x => by
      rw [hlaw x]
      exact gaussianReal_absolutelyContinuous 0 hv) γ
  exact ⟨ρ, X → ℝ, inferInstance, _, _, hρ, hind, hlaw⟩

/-- **Thurstone's model is a probit model** (Strzalecki, p. 17). -/
theorem example_1_15_probit {γ : X → ℝ} {σ : ℝ} {ρ : SCF X} (h : IsThurstone γ σ ρ) :
    HasProbitRep ρ := by
  obtain ⟨Ω, m, P, ε, h, hind, hlaw⟩ := h
  refine ⟨Ω, m, P, γ, ε, h, fun A => ?_⟩
  have hε : ∀ x, Measurable fun ω => ε ω x := measurable_pi_iff.1 h.measurable
  have h1 : ∀ x : A, HasGaussianLaw (fun ω => ε ω x) P := fun x => ⟨(hε x).aemeasurable, by
    rw [hlaw x]
    infer_instance⟩
  exact (iIndepFun.hasGaussianLaw h1 (hind.precomp Subtype.val_injective)).isGaussian_map

/-- **The difference of two independent normal shocks**: `P(ε(y) - ε(x) ≤ c) = Φ(c / (σ √2))`. -/
theorem normal_difference {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : Ω → X → ℝ} {σ : ℝ}
    (hσ : 0 < σ) (hind : iIndepFun (fun x ω => ε ω x) P) (hε : ∀ x, Measurable fun ω => ε ω x)
    (hlaw : ∀ x, P.map (fun ω => ε ω x) = gaussianReal 0 (σ ^ 2).toNNReal) {x y : X} (hxy : x ≠ y)
    (c : ℝ) : P.real {ω | ε ω y - ε ω x ≤ c} = normalCDF (c / (σ * √2)) := by
  have hs : 0 < σ * √2 := by positivity
  have h1 : IndepFun (fun ω => ε ω y) (fun ω => -ε ω x) P :=
    (hind.indepFun hxy.symm).comp measurable_id measurable_neg
  have h2 : HasLaw (fun ω => -ε ω x) (gaussianReal 0 (σ ^ 2).toNNReal) P := by
    refine ⟨(hε x).neg.aemeasurable, ?_⟩
    have h3 : P.map (fun ω => -ε ω x) = (P.map fun ω => ε ω x).map fun t => -t :=
      (Measure.map_map measurable_neg (hε x)).symm
    rw [h3, hlaw, gaussianReal_map_neg, neg_zero]
  have h3 := gaussianReal_add_gaussianReal_of_indepFun h1 ⟨(hε y).aemeasurable, hlaw y⟩ h2
  have hm : Measurable ((fun ω => ε ω y) + fun ω => -ε ω x) := (hε y).add (hε x).neg
  have h4 : (P.map ((fun ω => ε ω y) + fun ω => -ε ω x)).map (fun t => t / (σ * √2)) =
      gaussianReal 0 1 := by
    rw [h3, gaussianReal_map_div_const]
    congr 1
    · simp
    · refine NNReal.eq ?_
      have h5 : ((σ ^ 2).toNNReal : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (by positivity)
      rw [NNReal.coe_div, NNReal.coe_add, h5]
      change (σ ^ 2 + σ ^ 2) / (σ * √2) ^ 2 = 1
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      field_simp
      norm_num
  rw [normalCDF, ← h4, map_measureReal_apply (by fun_prop) measurableSet_Iic,
    map_measureReal_apply hm (measurableSet_Iic.preimage (by fun_prop))]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, Pi.add_apply]
  rw [div_le_div_iff_of_pos_right hs, ← sub_eq_add_neg]

/-- **Example 1.15, the law of comparative judgment** (Strzalecki, p. 17): in Thurstone's model
`ρ(x, y) = Φ((γ(x) - γ(y)) / (σ √2))`; with the convention `ρ(x, x) = 1/2` this is true also for
`x = y`. The function `γ` is arbitrary here. -/
theorem example_1_15 {γ : X → ℝ} {σ : ℝ} (hσ : 0 < σ) {ρ : SCF X} (h : IsThurstone γ σ ρ)
    (x y : X) : ρ.binary x y = normalCDF ((γ x - γ y) / (σ * √2)) := by
  classical
  by_cases hxy : x = y
  · rw [hxy, ρ.binary_self, sub_self, zero_div, normalCDF_zero]
  obtain ⟨Ω, m, P, ε, h, hind, hlaw⟩ := h
  rw [ρ.binary_of_ne hxy, h.ru.prob_eq _ x (by simp),
    ← normal_difference hσ hind (measurable_pi_iff.1 h.measurable) hlaw hxy]
  congr 1
  ext ω
  simp only [argmaxEvent, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, le_refl, true_and]
  constructor <;> intro h <;> linarith

/-! ### Shape of the psychometric functions -/

/-- **The heavier object is chosen more often than not** and the psychometric function `ρ(·, y)` is
strictly increasing, for every strictly increasing `γ` (Strzalecki, pp. 8, 17). -/
theorem example_1_15_monotone [LinearOrder X] {γ : X → ℝ} (hγ : StrictMono γ) {σ : ℝ} (hσ : 0 < σ)
    {ρ : SCF X} (h : IsThurstone γ σ ρ) (y : X) :
    StrictMono (fun x => ρ.binary x y) ∧ ∀ x, y < x → 1 / 2 < ρ.binary x y := by
  have hs : 0 < σ * √2 := by positivity
  have h1 : StrictMono fun x => ρ.binary x y := by
    intro x x' hx
    simp only [example_1_15 hσ h]
    exact strictMono_normalCDF (div_lt_div_of_pos_right (by linarith [hγ hx]) hs)
  exact ⟨h1, fun x hx => ρ.binary_self y ▸ h1 hx⟩

/-- **S-shape with a linear perception** (Strzalecki, p. 17): if `γ(x) = a x + b` with `a > 0`, then
`ρ(·, y)` is convex below `y` and concave above `y`. -/
theorem example_1_15_s_shape_linear {a b σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) {ρ : SCF ℝ}
    (h : IsThurstone (fun x => a * x + b) σ ρ) (y : ℝ) :
    ConvexOn ℝ (Set.Iic y) (fun x => ρ.binary x y) ∧
      ConcaveOn ℝ (Set.Ici y) (fun x => ρ.binary x y) := by
  have hs : 0 < σ * √2 := by positivity
  set k := a / (σ * √2) with hk
  have hk0 : 0 < k := div_pos ha hs
  have h1 : (fun x => ρ.binary x y) = fun x => normalCDF (k * (x - y)) := by
    funext x
    rw [example_1_15 hσ h, hk]
    congr 1
    ring
  have h2 : ∀ x, HasDerivAt (fun x => normalCDF (k * (x - y)))
      ((√(2 * Real.pi))⁻¹ * Real.exp (-(k * (x - y)) ^ 2 / 2) * k) x := by
    intro x
    have h3 : HasDerivAt (fun x => k * (x - y)) k x := by
      simpa using ((hasDerivAt_id x).sub_const y).const_mul k
    exact (hasDerivAt_normalCDF _).comp x h3
  have hd : Differentiable ℝ fun x => normalCDF (k * (x - y)) := fun x =>
    (h2 x).differentiableAt
  have hder : deriv (fun x => normalCDF (k * (x - y))) = fun x =>
      (√(2 * Real.pi))⁻¹ * Real.exp (-(k * (x - y)) ^ 2 / 2) * k := funext fun x => (h2 x).deriv
  have hle : ∀ x x' : ℝ, (k * (x' - y)) ^ 2 ≤ (k * (x - y)) ^ 2 →
      (√(2 * Real.pi))⁻¹ * Real.exp (-(k * (x - y)) ^ 2 / 2) * k ≤
        (√(2 * Real.pi))⁻¹ * Real.exp (-(k * (x' - y)) ^ 2 / 2) * k := by
    intro x x' hx
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hk0.le
    exact Real.exp_le_exp.2 (by linarith)
  rw [h1]
  constructor
  · refine MonotoneOn.convexOn_of_deriv (convex_Iic y) hd.continuous.continuousOn
      hd.differentiableOn ?_
    rw [interior_Iic, hder]
    intro x hx x' hx' hxx
    refine hle x x' ?_
    rw [mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Set.mem_Iio] at hx hx'
    nlinarith
  · refine AntitoneOn.concaveOn_of_deriv (convex_Ici y) hd.continuous.continuousOn
      hd.differentiableOn ?_
    rw [interior_Ici, hder]
    intro x hx x' hx' hxx
    refine hle x' x ?_
    rw [mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Set.mem_Ioi] at hx hx'
    nlinarith

/-- The formula for `γ = log`: `ρ(x, y) = Φ(log(x / y) / (σ √2))`. -/
theorem example_1_15_log {σ : ℝ} (hσ : 0 < σ) {ρ : SCF (Set.Ioi (0 : ℝ))}
    (h : IsThurstone (fun x : Set.Ioi (0 : ℝ) => Real.log x) σ ρ) (x y : Set.Ioi (0 : ℝ)) :
    ρ.binary x y = normalCDF (Real.log (x / y) / (σ * √2)) := by
  rw [example_1_15 hσ h, Real.log_div (ne_of_gt x.2) (ne_of_gt y.2)]

/-- **S-shape with a logarithmic perception** (Strzalecki, p. 17): if `γ = log`, then `ρ(·, y)`, as
the function `x ↦ Φ(log(x / y) / (σ √2))` of the weight `x > 0`, is convex below `y e^{-2σ²}` and
concave above that point. The point of inflection is to the left of `y`. -/
theorem example_1_15_s_shape_log {σ : ℝ} (hσ : 0 < σ) {y : ℝ} (hy : 0 < y) :
    ConvexOn ℝ (Set.Ioc 0 (y * Real.exp (-(2 * σ ^ 2))))
        (fun x => normalCDF (Real.log (x / y) / (σ * √2))) ∧
      ConcaveOn ℝ (Set.Ici (y * Real.exp (-(2 * σ ^ 2))))
        (fun x => normalCDF (Real.log (x / y) / (σ * √2))) := by
  have hs : 0 < σ * √2 := by positivity
  have hs2 : (σ * √2) ^ 2 = 2 * σ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [← hs2]
  set s := σ * √2 with hsdef
  set m := y * Real.exp (-s ^ 2) with hm
  have hm0 : 0 < m := by positivity
  set C := (√(2 * Real.pi))⁻¹ * Real.exp (s ^ 2 / 2) / (s * y) with hC
  have hC0 : 0 < C := by positivity
  let u : ℝ → ℝ := fun x => Real.log (x / y) / s
  have hu : ∀ x x', 0 < x → x ≤ x' → u x ≤ u x' := fun x x' hx hxx =>
    div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right hxx hy.le)) hs.le
  have hum : u m = -s := by
    have h1 : m / y = Real.exp (-s ^ 2) := by
      rw [hm]
      field_simp
    simp only [u, h1, Real.log_exp]
    field_simp
  have h2 : ∀ x, 0 < x → HasDerivAt (fun x => normalCDF (Real.log (x / y) / s))
      (C * Real.exp (-(u x + s) ^ 2 / 2)) x := by
    intro x hx
    have h3 : HasDerivAt (fun x => Real.log (x / y) / s) (1 / y / (x / y) / s) x :=
      (((hasDerivAt_id x).div_const y).log (by positivity : x / y ≠ 0)).div_const s
    have h4 := (hasDerivAt_normalCDF (Real.log (x / y) / s)).comp x h3
    refine h4.congr_deriv ?_
    have h5 : Real.exp (-(u x + s) ^ 2 / 2) =
        Real.exp (-u x ^ 2 / 2) * Real.exp (-(s ^ 2 / 2)) * (y / x) := by
      have h6 : y / x = Real.exp (-(s * u x)) := by
        have h7 : s * u x = Real.log (x / y) := by
          simp only [u]
          field_simp
        rw [h7, Real.exp_neg, Real.exp_log (by positivity), inv_div]
      rw [h6, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [h5, hC, Real.exp_neg]
    simp only [u]
    field_simp
  have hcont : ∀ D : Set ℝ, D ⊆ Set.Ioi 0 →
      ContinuousOn (fun x => normalCDF (Real.log (x / y) / s)) D := fun D hD x hx =>
    (h2 x (hD hx)).continuousAt.continuousWithinAt
  have hdiff : ∀ D : Set ℝ, D ⊆ Set.Ioi 0 →
      DifferentiableOn ℝ (fun x => normalCDF (Real.log (x / y) / s)) D := fun D hD x hx =>
    (h2 x (hD hx)).differentiableAt.differentiableWithinAt
  constructor
  · have hsub : Set.Ioc 0 m ⊆ Set.Ioi 0 := fun x hx => hx.1
    refine MonotoneOn.convexOn_of_deriv (convex_Ioc 0 m) (hcont _ hsub)
      (hdiff _ (interior_subset.trans hsub)) ?_
    rw [interior_Ioc]
    intro x hx x' hx' hxx
    rw [(h2 x hx.1).deriv, (h2 x' hx'.1).deriv]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0.le
    have h3 := hu x x' hx.1 hxx
    have h4 := hu x' m hx'.1 hx'.2.le
    rw [hum] at h4
    nlinarith
  · have hsub : Set.Ici m ⊆ Set.Ioi 0 := fun x hx => hm0.trans_le hx
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici m) (hcont _ hsub)
      (hdiff _ (interior_subset.trans hsub)) ?_
    rw [interior_Ici]
    intro x hx x' hx' hxx
    rw [Set.mem_Ioi] at hx hx'
    rw [(h2 x (hm0.trans hx)).deriv, (h2 x' (hm0.trans hx')).deriv]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0.le
    have h3 := hu x x' (hm0.trans hx) hxx
    have h4 := hu m x hm0 hx.le
    rw [hum] at h4
    nlinarith

/-- A strictly increasing perception with jumps at `1` and at `2`. -/
noncomputable def jumpPerception (x : ℝ) : ℝ :=
  x + (if 1 ≤ x then 1 else 0) + (if 2 ≤ x then 1 else 0)

/-- **The psychometric functions are not S-shaped for every strictly increasing `γ`** (Strzalecki,
p. 17): with the perception `jumpPerception` there is no point below which `ρ(·, y)` is convex and
above which it is concave, for any `y`. -/
theorem example_1_15_s_shape_printed_false {σ : ℝ} (hσ : 0 < σ) {ρ : SCF ℝ}
    (h : IsThurstone jumpPerception σ ρ) (y : ℝ) : StrictMono jumpPerception ∧
      ¬ ∃ c, ConvexOn ℝ (Set.Iic c) (fun x => ρ.binary x y) ∧
        ConcaveOn ℝ (Set.Ici c) (fun x => ρ.binary x y) := by
  have hs : 0 < σ * √2 := by positivity
  have hjump : ∀ a B : ℝ, B < jumpPerception a → (∀ x < a, jumpPerception x ≤ B) →
      ¬ ContinuousAt (fun x => ρ.binary x y) a := by
    intro a B hB hx hc
    simp only [example_1_15 hσ h] at hc
    have h1 := le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio a)))
      (eventually_nhdsWithin_of_forall fun x hxa => strictMono_normalCDF.monotone
        (div_le_div_of_nonneg_right (sub_le_sub_right (hx x hxa) (jumpPerception y)) hs.le))
    exact absurd h1 (not_le.2 (strictMono_normalCDF
      (div_lt_div_of_pos_right (sub_lt_sub_right hB _) hs)))
  constructor
  · intro x x' hx
    unfold jumpPerception
    split_ifs <;> linarith
  · rintro ⟨c, h1, h2⟩
    by_cases hc : 1 < c
    · refine hjump 1 1 (by norm_num [jumpPerception]) (fun x hx => ?_)
        ((h1.subset Set.Iio_subset_Iic_self (convex_Iio c)).continuousOn isOpen_Iio
          |>.continuousAt (Iio_mem_nhds hc))
      unfold jumpPerception
      split_ifs <;> linarith
    · refine hjump 2 3 (by norm_num [jumpPerception]) (fun x hx => ?_)
        ((h2.subset Set.Ioi_subset_Ici_self (convex_Ioi c)).continuousOn isOpen_Ioi
          |>.continuousAt (Ioi_mem_nhds (by linarith)))
      unfold jumpPerception
      split_ifs <;> linarith

/-! ### Diminishing sensitivity -/

/-- **Diminishing sensitivity with `γ = log`** (Strzalecki, pp. 8, 17): a given difference `d > 0`
of the weights is noticed less often if both weights are larger. -/
theorem example_1_15_diminishing {σ : ℝ} (hσ : 0 < σ) {ρ : SCF (Set.Ioi (0 : ℝ))}
    (h : IsThurstone (fun x : Set.Ioi (0 : ℝ) => Real.log x) σ ρ) {d : ℝ} (hd : 0 < d)
    {y y' : Set.Ioi (0 : ℝ)} (hy : y < y') :
    ρ.binary ⟨y' + d, add_pos y'.2 hd⟩ y' < ρ.binary ⟨y + d, add_pos y.2 hd⟩ y := by
  have hs : 0 < σ * √2 := by positivity
  have h0 : 0 < (y : ℝ) := y.2
  have h0' : 0 < (y' : ℝ) := y'.2
  have hyy : (y : ℝ) < y' := hy
  rw [example_1_15_log hσ h, example_1_15_log hσ h]
  refine strictMono_normalCDF (div_lt_div_of_pos_right (Real.log_lt_log (by positivity) ?_) hs)
  rw [div_lt_div_iff₀ h0' h0]
  nlinarith

/-- **The interquartile range with `γ = log` is proportional to the reference weight** (Strzalecki,
footnote 8, p. 8, and p. 17): for `0 < p < p' < 1` there is a constant `c > 0` such that for all
`y > 0` there are unique weights `x`, `x'` with `ρ(x, y) = p`, `ρ(x', y) = p'`, and
`x' - x = c y`. The interquartile range is the case `p = 1/4`, `p' = 3/4`. -/
theorem example_1_15_interquartile {σ : ℝ} (hσ : 0 < σ) {ρ : SCF (Set.Ioi (0 : ℝ))}
    (h : IsThurstone (fun x : Set.Ioi (0 : ℝ) => Real.log x) σ ρ) {p p' : ℝ} (hp : 0 < p)
    (hpp : p < p') (hp' : p' < 1) : ∃ c > 0, ∀ y : Set.Ioi (0 : ℝ), ∃ x x' : Set.Ioi (0 : ℝ),
      (∀ z, ρ.binary z y = p ↔ z = x) ∧ (∀ z, ρ.binary z y = p' ↔ z = x') ∧
        (x' : ℝ) - x = c * y := by
  have hs : 0 < σ * √2 := by positivity
  obtain ⟨q, hq⟩ := exists_normalCDF_eq ⟨hp, hpp.trans hp'⟩
  obtain ⟨q', hq'⟩ := exists_normalCDF_eq ⟨hp.trans hpp, hp'⟩
  have hqq : q < q' := strictMono_normalCDF.lt_iff_lt.1 (by rw [hq, hq']; exact hpp)
  have key : ∀ (r : ℝ) (y z : Set.Ioi (0 : ℝ)), ρ.binary z y = normalCDF r ↔
      z = ⟨y * Real.exp (r * (σ * √2)), mul_pos y.2 (Real.exp_pos _)⟩ := by
    intro r y z
    have hy0 : 0 < (y : ℝ) := y.2
    have hz0 : 0 < (z : ℝ) := z.2
    rw [example_1_15_log hσ h, strictMono_normalCDF.injective.eq_iff, div_eq_iff hs.ne',
      Subtype.ext_iff]
    change _ ↔ (z : ℝ) = y * Real.exp (r * (σ * √2))
    constructor
    · intro h1
      rw [← h1, Real.exp_log (by positivity)]
      field_simp
    · intro h1
      rw [h1, mul_div_cancel_left₀ _ hy0.ne', Real.log_exp]
  refine ⟨Real.exp (q' * (σ * √2)) - Real.exp (q * (σ * √2)),
    sub_pos.2 (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right hqq hs)), fun y =>
      ⟨_, _, fun z => hq ▸ key q y z, fun z => hq' ▸ key q' y z, ?_⟩⟩
  ring

/-! ### No frequency-dependence and no payoff-monotonicity -/

/-- **Thurstone's model is determined by `γ` and `σ`**: there is only one stochastic choice function
for each pair, on all menus. -/
theorem example_1_15_unique {γ : X → ℝ} {σ : ℝ} {ρ τ : SCF X} (hρ : IsThurstone γ σ ρ)
    (hτ : IsThurstone γ σ τ) : ρ = τ := by
  have key : ∀ {ρ : SCF X}, IsThurstone γ σ ρ → ∀ A : Finset X, ∀ x (hx : x ∈ A), ρ.P A x =
      (Measure.pi fun _ : A => gaussianReal 0 (σ ^ 2).toNNReal).real
        {e | ∀ y : A, γ y + e y ≤ γ x + e ⟨x, hx⟩} := by
    rintro ρ ⟨Ω, m, P, ε, h, hind, hlaw⟩ A x hx
    have hε : ∀ x, Measurable fun ω => ε ω x := measurable_pi_iff.1 h.measurable
    have hm : MeasurableSet {e : A → ℝ | ∀ y : A, γ y + e y ≤ γ x + e ⟨x, hx⟩} := by
      have h1 : {e : A → ℝ | ∀ y : A, γ y + e y ≤ γ x + e ⟨x, hx⟩} =
          ⋂ y : A, {e | γ y + e y ≤ γ x + e ⟨x, hx⟩} := by
        ext e
        simp
      rw [h1]
      exact MeasurableSet.iInter fun y => measurableSet_le (by fun_prop) (by fun_prop)
    have h2 := map_restrict_independent hind hε A
    simp only [hlaw] at h2
    rw [← h2, map_measureReal_apply (measurable_pi_iff.2 fun y : A => hε y) hm,
      h.ru.prob_eq A x hx]
    congr 1
    ext ω
    exact ⟨fun h y => h y.1 y.2, fun h y hy => h ⟨y, hy⟩⟩
  exact SCF.ext_of_mem fun A x hx => (key hρ A x hx).trans (key hτ A x hx).symm

/-- **Thurstone's model explains neither frequency-dependence nor payoff-monotonicity** (Strzalecki,
p. 17). Let `t` be any feature of the experiment, such as the distribution of the menus or the
payoff for a correct answer. If the choices are described for every `t` by Thurstone's model with
the same `γ` and `σ`, then they do not depend on `t`. -/
theorem example_1_15_no_dependence {T : Type*} {γ : X → ℝ} {σ : ℝ} {ρ : T → SCF X}
    (h : ∀ t, IsThurstone γ σ (ρ t)) (t t' : T) : ρ t = ρ t' :=
  example_1_15_unique (h t) (h t')

/-- **No frequency-dependence, with random menus** (Strzalecki, p. 17): if the menu `{x, y}` is
drawn at random, independently of the shocks, then the probability of choosing `x`, given that the
menu is `{x, y}`, is `Φ((γ(x) - γ(y)) / (σ √2))`, whatever the distribution of the menus is. -/
theorem example_1_15_random_menu {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : Ω → X → ℝ}
    {γ : X → ℝ} {σ : ℝ} (hσ : 0 < σ) (hind : iIndepFun (fun x ω => ε ω x) P)
    (hε : ∀ x, Measurable fun ω => ε ω x)
    (hlaw : ∀ x, P.map (fun ω => ε ω x) = gaussianReal 0 (σ ^ 2).toNNReal)
    [MeasurableSpace X] [MeasurableSingletonClass X] {M : Ω → X × X} (hM : Measurable M)
    (hMε : IndepFun M ε P) {x y : X} (hxy : x ≠ y) (hpos : P {ω | M ω = (x, y)} ≠ 0) :
    (cond P {ω | M ω = (x, y)}).real
        {ω | γ (M ω).2 + ε ω (M ω).2 ≤ γ (M ω).1 + ε ω (M ω).1} =
      normalCDF ((γ x - γ y) / (σ * √2)) := by
  have := hind.isProbabilityMeasure
  have hE : MeasurableSet {ω | M ω = (x, y)} := hM (measurableSet_singleton (x, y))
  have hS : MeasurableSet {e : X → ℝ | e y - e x ≤ γ x - γ y} :=
    measurableSet_le (by fun_prop) measurable_const
  have h1 := hMε.measure_inter_preimage_eq_mul {(x, y)} _ (measurableSet_singleton (x, y)) hS
  rw [← normal_difference hσ hind hε hlaw hxy, measureReal_def, cond_apply hE, measureReal_def]
  have h2 : {ω | M ω = (x, y)} ∩ {ω | γ (M ω).2 + ε ω (M ω).2 ≤ γ (M ω).1 + ε ω (M ω).1} =
      M ⁻¹' {(x, y)} ∩ ε ⁻¹' {e | e y - e x ≤ γ x - γ y} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    refine and_congr_right fun hω => ?_
    rw [hω]
    constructor <;> intro h <;> linarith
  rw [h2, h1, ← mul_assoc]
  have h3 : (P {ω | M ω = (x, y)})⁻¹ * P (M ⁻¹' {(x, y)}) = 1 :=
    ENNReal.inv_mul_cancel hpos (measure_ne_top P _)
  rw [h3, one_mul]
  rfl

/-! ### Probit in payoffs (footnote 13) -/

/-- The payoff in the menu `{x, y}` of choosing `z`: the reward `r` for the heavier object, zero for
the other one. -/
noncomputable def weighingPayoff [LinearOrder X] (r : ℝ) (x y z : X) : ℝ :=
  if z = max x y then r else 0

/-- **Probit in payoffs** (Strzalecki, footnote 13, p. 17). The agent chooses the object with the
larger value of payoff plus normal shock. For `x > y` the object `x` is chosen with probability
`Φ(r / (σ √2))`, for `x < y` with probability `1 - Φ(r / (σ √2))`: as a function of `x` this is a
step function with its only jump at `y`. -/
theorem claim_1_7_probit_in_payoffs [LinearOrder X] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → X → ℝ} {σ : ℝ} (hσ : 0 < σ) (hind : iIndepFun (fun x ω => ε ω x) P)
    (hε : ∀ x, Measurable fun ω => ε ω x)
    (hlaw : ∀ x, P.map (fun ω => ε ω x) = gaussianReal 0 (σ ^ 2).toNNReal) (r : ℝ) {x y : X}
    (hxy : x ≠ y) :
    P.real {ω | weighingPayoff r x y y + ε ω y ≤ weighingPayoff r x y x + ε ω x} =
      if y < x then normalCDF (r / (σ * √2)) else 1 - normalCDF (r / (σ * √2)) := by
  have h1 : P.real {ω | weighingPayoff r x y y + ε ω y ≤ weighingPayoff r x y x + ε ω x} =
      normalCDF ((weighingPayoff r x y x - weighingPayoff r x y y) / (σ * √2)) := by
    rw [← normal_difference hσ hind hε hlaw hxy]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [h1, weighingPayoff, weighingPayoff]
  by_cases h : y < x
  · rw [max_eq_left h.le, ite_eq_left rfl, ite_eq_right hxy.symm, ite_eq_left h, sub_zero]
  · have h' : x < y := lt_of_le_of_ne (not_lt.1 h) hxy
    rw [max_eq_right h'.le, ite_eq_left rfl, ite_eq_right hxy, ite_eq_right h, ← normalCDF_neg,
      zero_sub, neg_div]

/-- **Probit in payoffs is payoff-monotone** (Strzalecki, footnote 13, p. 17): the probability
`Φ(r / (σ √2))` of a correct answer is strictly increasing in the reward `r`, and larger than `1/2`
if `r > 0`, so that the step is not trivial. -/
theorem claim_1_7_probit_in_payoffs_monotone {σ : ℝ} (hσ : 0 < σ) :
    StrictMono (fun r => normalCDF (r / (σ * √2))) ∧
      ∀ r, 0 < r → 1 / 2 < normalCDF (r / (σ * √2)) := by
  have hs : 0 < σ * √2 := by positivity
  have h1 : StrictMono fun r => normalCDF (r / (σ * √2)) := fun r r' h =>
    strictMono_normalCDF (div_lt_div_of_pos_right h hs)
  refine ⟨h1, fun r hr => ?_⟩
  have h2 := h1 hr
  simp only [zero_div, normalCDF_zero] at h2
  exact h2

end Strzalecki.RandomUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Social surplus

Strzalecki, *Stochastic Choice Theory*, Section 1.8 (p. 18): the social surplus
`V(A) = E max_{x ∈ A} U(x)` of a random utility, its form for additive random utility, and the
measure `V(A) = ∑_{x ∈ A} v(x) ρ(x, A)` for an agent whose shocks are mistakes.

Integrability of the utilities, which the book does not mention, is an explicit hypothesis.
-/

namespace Strzalecki.RandomUtility

open MeasureTheory

variable {X : Type*} {Ω : Type*} [MeasurableSpace Ω]

/-- The **social surplus** `V(A) = E max_{x ∈ A} U(x)` of the menu `A` (Strzalecki, p. 18). -/
noncomputable def socialSurplus (P : Measure Ω) (U : Ω → X → ℝ) (A : Menu X) : ℝ :=
  ∫ ω, A.1.sup' A.2 (U ω) ∂P

/-- The value `V(A) = ∑_{x ∈ A} v(x) ρ(x, A)` of a menu for an agent with utility `v` whose choices
`ρ` contain mistakes (Strzalecki, p. 18). -/
def mistakeValue (v : X → ℝ) (ρ : SCF X) (A : Menu X) : ℝ := ∑ x ∈ A.1, v x * ρ.P A.1 x

/-- The maximum of finitely many integrable utilities is integrable, so that the social surplus is a
well-defined number. -/
theorem claim_1_8_integrable {P : Measure Ω} {U : Ω → X → ℝ} (A : Menu X)
    (hU : ∀ x ∈ A.1, Integrable (fun ω => U ω x) P) :
    Integrable (fun ω => A.1.sup' A.2 (U ω)) P := by
  classical
  obtain ⟨A, hA⟩ := A
  induction hA using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hU a (by simp)
  | cons a s ha hs ih =>
    have h0 := (Finset.forall_mem_cons ha _).1 hU
    have h2 := h0.1.sup (ih h0.2)
    refine h2.congr (Filter.Eventually.of_forall fun ω => ?_)
    exact (Finset.sup'_cons (hb := ha) hs (U ω)).symm

/-- **The social surplus for additive random utility**, `V(A) = E max_{x ∈ A} (v(x) + ε(x))`
(Strzalecki, p. 18). -/
theorem claim_1_8_aru (P : Measure Ω) (v : X → ℝ) (ε : Ω → X → ℝ) (A : Menu X) :
    socialSurplus P (fun ω x => v x + ε ω x) A =
      ∫ ω, A.1.sup' A.2 (fun x => v x + ε ω x) ∂P := rfl

/-- **The social surplus is the expected utility of the chosen alternative** (Strzalecki, p. 18):
`V(A) = ∑_{x ∈ A} E[U(x); x is chosen from A]`, if `U` represents a stochastic choice function. -/
theorem claim_1_8_best_item {P : Measure Ω} {U : Ω → X → ℝ} {ρ : SCF X} (h : RURep P U ρ)
    (A : Menu X) (hU : ∀ x ∈ A.1, Integrable (fun ω => U ω x) P) :
    socialSurplus P U A = ∑ x ∈ A.1, ∫ ω in argmaxEvent U A.1 x, U ω x ∂P := by
  classical
  have h1 : ∀ x, MeasurableSet (argmaxEvent U A.1 x) := measurableSet_argmaxEvent h.measurable A.1
  simp only [← integral_indicator (h1 _)]
  rw [← integral_finsetSum _ fun x hx => (hU x hx).indicator (h1 x)]
  refine integral_congr_ae ?_
  filter_upwards [h.isProper A.1 A.2] with ω hω
  obtain ⟨z, ⟨hz, hmax⟩, huniq⟩ := hω
  have h2 : ∀ x ∈ A.1, x ≠ z → (argmaxEvent U A.1 x).indicator (fun ω => U ω x) ω = 0 :=
    fun x hx hne => Set.indicator_of_notMem
      (fun hm : ω ∈ argmaxEvent U A.1 x => hne (huniq x ⟨hx, hm⟩)) _
  rw [Finset.sum_eq_single_of_mem z hz h2,
    Set.indicator_of_mem (show ω ∈ argmaxEvent U A.1 z from hmax)]
  exact le_antisymm (Finset.sup'_le _ _ hmax) (Finset.le_sup' (U ω) hz)

/-- A larger menu has a larger social surplus. -/
theorem claim_1_8_mono {P : Measure Ω} {U : Ω → X → ℝ} {A B : Menu X} (hAB : A.1 ⊆ B.1)
    (hU : ∀ x ∈ B.1, Integrable (fun ω => U ω x) P) : socialSurplus P U A ≤ socialSurplus P U B :=
  integral_mono (claim_1_8_integrable A fun x hx => hU x (hAB hx)) (claim_1_8_integrable B hU)
    fun ω => Finset.sup'_mono (U ω) hAB A.2

/-- **The value with mistakes is the expected undistorted utility of the chosen alternative**
(Strzalecki, p. 18): `∑_{x ∈ A} v(x) ρ(x, A) = ∑_{x ∈ A} E[v(x); x is chosen from A]`. -/
theorem claim_1_8_mistakes {P : Measure Ω} {v : X → ℝ} {ε : Ω → X → ℝ} {ρ : SCF X}
    (h : ARURep P v ε ρ) (A : Menu X) : mistakeValue v ρ A =
      ∑ x ∈ A.1, ∫ _ in argmaxEvent (fun ω x => v x + ε ω x) A.1 x, v x ∂P := by
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [setIntegral_const, smul_eq_mul, mul_comm, h.ru.prob_eq A.1 x hx]

/-- **The two measures of welfare differ by the expected shock of the chosen alternative**: the
social surplus counts the shocks, the value with mistakes does not (Strzalecki, p. 18). -/
theorem claim_1_8_difference {P : Measure Ω} {v : X → ℝ} {ε : Ω → X → ℝ} {ρ : SCF X}
    (h : ARURep P v ε ρ) (A : Menu X) (hε : ∀ x ∈ A.1, Integrable (fun ω => ε ω x) P) :
    socialSurplus P (fun ω x => v x + ε ω x) A = mistakeValue v ρ A +
      ∑ x ∈ A.1, ∫ ω in argmaxEvent (fun ω x => v x + ε ω x) A.1 x, ε ω x ∂P := by
  have := h.ru.isProb
  rw [claim_1_8_best_item h.ru A fun x hx => (integrable_const (v x)).add (hε x hx),
    claim_1_8_mistakes h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x hx =>
    integral_add (integrable_const (v x)) (hε x hx).integrableOn

end Strzalecki.RandomUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Regularity

Strzalecki, *Stochastic Choice Theory*, Section 2.2 (pp. 20-23): Axiom 2.1 (Regularity), which for a
deterministic stochastic choice function is Sen's α; Proposition 2.2, that random utility implies
regularity; and the two kinds of violations in Examples 2.4 and 2.5. The set `X` of alternatives is
arbitrary.

Of Examples 2.4 and 2.5 only the inequalities are formalised, not the experiments. For both there is
a stochastic choice function with the numbers of the example (Example 2.5 has no numbers in the
book; those used here are ours).
-/

namespace Strzalecki.RandomUtility

open MeasureTheory

variable {X : Type*}

/-- **Axiom 2.1, Regularity** (Strzalecki, p. 21): if `x ∈ A ⊆ B`, then `ρ(x, B) ≤ ρ(x, A)`. This is
the condition `ChoiceProbabilities.Regular` of Chambers and Echenique. -/
abbrev Regularity (ρ : SCF X) : Prop := CE.StochasticChoice.ChoiceProbabilities.Regular ρ

/-- Axiom 2.1 in the order of quantifiers of the book. -/
theorem regularity_iff (ρ : SCF X) :
    Regularity ρ ↔ ∀ (x : X) (A B : Finset X), x ∈ A → A ⊆ B → ρ.P B x ≤ ρ.P A x :=
  ⟨fun h x A B hx hAB => h A B hAB x hx, fun h A B hAB x hx => h x A B hx hAB⟩

/-! ### Deterministic choice -/

open Classical in
/-- A choice function `χ` as a stochastic choice function: `χ(A)` is chosen with probability one. -/
noncomputable def deterministicSCF (χ : ChoiceFunction X) : SCF X :=
  SCF.mk' (fun A x => if ∃ h : A.Nonempty, x = χ.choice ⟨A, h⟩ then 1 else 0)
    (fun A x _ => by split_ifs <;> norm_num) fun A hA => by
      rw [Finset.sum_eq_single_of_mem (χ.choice ⟨A, hA⟩) (χ.mem ⟨A, hA⟩)
        fun y _ hy => ite_eq_right fun ⟨_, h⟩ => hy h]
      exact ite_eq_left ⟨hA, rfl⟩

/-- The chosen alternative has probability one. -/
theorem deterministicSCF_eq_one (χ : ChoiceFunction X) (A : Menu X) {x : X}
    (hx : x = χ.choice A) : (deterministicSCF χ).P A.1 x = 1 := by
  have h : x ∈ A.1 := hx ▸ χ.mem A
  exact (SCF.mk'_apply h).trans (ite_eq_left ⟨A.2, hx⟩)

/-- All other alternatives have probability zero. -/
theorem deterministicSCF_eq_zero (χ : ChoiceFunction X) (A : Menu X) {x : X}
    (hx : x ≠ χ.choice A) : (deterministicSCF χ).P A.1 x = 0 := by
  by_cases h : x ∈ A.1
  · exact (SCF.mk'_apply h).trans (ite_eq_right fun ⟨_, he⟩ => hx he)
  · exact (deterministicSCF χ).eq_zero A.1 x h

/-- **For a deterministic choice function Regularity is Sen's α** (Strzalecki, p. 21, "why?"). -/
theorem claim_2_2_deterministic (χ : ChoiceFunction X) :
    Regularity (deterministicSCF χ) ↔ SenAlpha χ := by
  constructor
  · intro h A B hAB x hx hxB
    by_contra hne
    have h1 := h A.1 B.1 hAB x hx
    rw [deterministicSCF_eq_one χ B hxB, deterministicSCF_eq_zero χ A hne] at h1
    linarith
  · intro h A B hAB x hx
    have hA : A.Nonempty := ⟨x, hx⟩
    by_cases hxB : x = χ.choice ⟨B, hA.mono hAB⟩
    · rw [deterministicSCF_eq_one χ ⟨A, hA⟩ (h ⟨A, hA⟩ ⟨B, hA.mono hAB⟩ hAB x hx hxB)]
      exact (deterministicSCF χ).le_one B x
    · rw [deterministicSCF_eq_zero χ ⟨B, hA.mono hAB⟩ hxB]
      exact (deterministicSCF χ).nonneg A x

/-- A stochastic choice function has only the values zero and one iff it comes from a choice
function. -/
theorem claim_2_2_deterministic_iff (ρ : SCF X) :
    (∀ A x, ρ.P A x = 0 ∨ ρ.P A x = 1) ↔ ∃ χ : ChoiceFunction X, ρ = deterministicSCF χ := by
  classical
  constructor
  · intro h
    have h1 : ∀ A : Menu X, ∃ x ∈ A.1, ρ.P A.1 x = 1 := by
      intro A
      by_contra hn
      push Not at hn
      have h2 := ρ.sum_eq_one A.1 A.2
      rw [Finset.sum_eq_zero fun x hx => (h A.1 x).resolve_right (hn x hx)] at h2
      exact zero_ne_one h2
    choose c hc h1 using h1
    refine ⟨⟨c, hc⟩, SCF.ext_of_mem fun A x hx => ?_⟩
    have hA : A.Nonempty := ⟨x, hx⟩
    by_cases hxc : x = c ⟨A, hA⟩
    · rw [deterministicSCF_eq_one ⟨c, hc⟩ ⟨A, hA⟩ hxc, hxc]
      exact h1 ⟨A, hA⟩
    · rw [deterministicSCF_eq_zero ⟨c, hc⟩ ⟨A, hA⟩ hxc]
      have h2 := ρ.sum_eq_one A hA
      rw [← Finset.add_sum_erase A _ (hc ⟨A, hA⟩), h1 ⟨A, hA⟩] at h2
      have h3 := Finset.single_le_sum (f := ρ.P A) (fun y _ => ρ.nonneg A y)
        (Finset.mem_erase.2 ⟨hxc, hx⟩)
      have h4 := ρ.nonneg A x
      linarith
  · rintro ⟨χ, rfl⟩ A x
    by_cases hx : x ∈ A
    · by_cases hxc : x = χ.choice ⟨A, x, hx⟩
      · exact Or.inr (deterministicSCF_eq_one χ ⟨A, x, hx⟩ hxc)
      · exact Or.inl (deterministicSCF_eq_zero χ ⟨A, x, hx⟩ hxc)
    · exact Or.inl ((deterministicSCF χ).eq_zero A x hx)

/-! ### Random utility implies regularity -/

/-- If `x` maximizes utility on `B ⊇ A`, then it maximizes utility on `A` (Strzalecki, p. 21). -/
theorem claim_2_2_event_antitone {Ω : Type*} (U : Ω → X → ℝ) {A B : Finset X} (h : A ⊆ B) (x : X) :
    argmaxEvent U B x ⊆ argmaxEvent U A x := fun _ hω y hy => hω y (h hy)

/-- **Proposition 2.2** (Strzalecki, p. 21; Block and Marschak): a stochastic choice function with a
random utility representation satisfies Regularity. The set `X` is arbitrary. -/
theorem proposition_2_2 {ρ : SCF X} (h : HasRU ρ) : Regularity ρ := by
  obtain ⟨Ω, m, P, U, h⟩ := h
  have := h.isProb
  intro A B hAB x hx
  rw [h.prob_eq A x hx, h.prob_eq B x (hAB hx)]
  exact measureReal_mono (claim_2_2_event_antitone U hAB x)

/-- **Regularity needs nested menus** (Strzalecki, p. 21, footnote 2): on a domain `D` without two
different nested menus, for example the binary menus, all choice probabilities satisfy it. -/
theorem claim_2_2_footnote_2 :
    (∀ D : Set (Finset X), (∀ A ∈ D, ∀ B ∈ D, A ⊆ B → A = B) → ∀ r : Finset X → X → ℝ,
      ∀ A ∈ D, ∀ B ∈ D, A ⊆ B → ∀ x ∈ A, r B x ≤ r A x) ∧
    ∀ A ∈ {A : Finset X | A.card = 2}, ∀ B ∈ {A : Finset X | A.card = 2}, A ⊆ B → A = B := by
  refine ⟨fun D h r A hA B hB hAB x _ => (congrFun (congrArg r (h A hA B hB hAB)) x).ge, ?_⟩
  intro A hA B hB hAB
  exact Finset.eq_of_subset_of_card_le hAB (le_of_eq (Eq.trans hB (Eq.symm hA)))

/-! ### Violations of regularity -/

/-- One violated inequality refutes random utility (Strzalecki, p. 22): if some alternative is
chosen more often from a larger menu, then there is no random utility representation. -/
theorem claim_2_2_refutation {ρ : SCF X} {A B : Finset X} (hAB : A ⊆ B) {x : X} (hx : x ∈ A)
    (h : ρ.P A x < ρ.P B x) : ¬ Regularity ρ ∧ ¬ HasRU ρ := by
  have h1 : ¬ Regularity ρ := fun hr => absurd (hr A B hAB x hx) (not_le.2 h)
  exact ⟨h1, fun hu => h1 (proposition_2_2 hu)⟩

/-- **Example 2.4, choice overload** (Strzalecki, p. 22). The outside option `o` is available in
both menus and `A ⊆ B`; 30 per cent of the customers buy something in `A` and 3 per cent in `B`.
This violates Regularity, so there is no random utility representation. -/
theorem example_2_4 {ρ : SCF X} {A B : Finset X} (hAB : A ⊆ B) {o : X} (ho : o ∈ A)
    (hA : 1 - ρ.P A o = 30 / 100) (hB : 1 - ρ.P B o = 3 / 100) :
    ¬ Regularity ρ ∧ ¬ HasRU ρ := claim_2_2_refutation hAB ho (by linarith)

/-- The menu with the first `n` of 24 varieties of jam and the outside option `none`. -/
def jamMenu (n : ℕ) : Finset (Option (Fin 24)) :=
  insert none ((Finset.univ.filter fun i : Fin 24 => (i : ℕ) < n).map Function.Embedding.some)

/-- A stochastic choice function with the numbers of Example 2.4: with probability `1 - c` the
outside option is taken, if available, and otherwise the choice is uniform. -/
noncomputable def jamChoice : SCF (Option (Fin 24)) :=
  SCF.mk' (fun A x => if none ∈ A then
      (1 - if A.card ≤ 7 then 35 / 100 else 3125 / 100000) * (if none = x then 1 else 0) +
        (if A.card ≤ 7 then 35 / 100 else 3125 / 100000) * (A.card : ℝ)⁻¹
      else (A.card : ℝ)⁻¹)
    (fun A x _ => by
      have hc : 0 ≤ (A.card : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
      split_ifs <;> nlinarith)
    fun A hA => by
      have hc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hA).ne'
      by_cases h : none ∈ A
      · simp only [h, ite_true, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
          Finset.sum_const, nsmul_eq_mul, mul_one]
        field_simp
        ring
      · simp only [h, ite_false, Finset.sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ hc

/-- **Example 2.4 is possible**: with 6 varieties 30 per cent of the customers buy, with 24
varieties only 3 per cent. -/
theorem example_2_4_instance : (jamMenu 6).card = 7 ∧ (jamMenu 24).card = 25 ∧
    jamMenu 6 ⊆ jamMenu 24 ∧ 1 - jamChoice.P (jamMenu 6) none = 30 / 100 ∧
    1 - jamChoice.P (jamMenu 24) none = 3 / 100 ∧ ¬ Regularity jamChoice ∧ ¬ HasRU jamChoice := by
  have h1 : (jamMenu 6).card = 7 := by decide
  have h2 : (jamMenu 24).card = 25 := by decide
  have h3 : jamMenu 6 ⊆ jamMenu 24 := by decide
  have h4 : ∀ n, none ∈ jamMenu n := fun n => Finset.mem_insert_self _ _
  have h5 : 1 - jamChoice.P (jamMenu 6) none = 30 / 100 := by
    rw [jamChoice, SCF.mk'_apply (h4 6), ite_eq_left (h4 6), h1]
    norm_num
  have h6 : 1 - jamChoice.P (jamMenu 24) none = 3 / 100 := by
    rw [jamChoice, SCF.mk'_apply (h4 24), ite_eq_left (h4 24), h2]
    norm_num
  exact ⟨h1, h2, h3, h5, h6, example_2_4 h3 (h4 6) h5 h6⟩

/-- **Example 2.5, decoy effect and compromise effect** (Strzalecki, p. 22). If adding `z` to the
menu `{x, y}` raises the probability of `y`, then Regularity fails and there is no random utility
representation. In the decoy effect `z` is dominated by `y` and not by `x`; in the compromise effect
`z` makes `y` the middle option. -/
theorem example_2_5 [DecidableEq X] {ρ : SCF X} {x y z : X}
    (h : ρ.P {x, y} y < ρ.P {x, y, z} y) : ¬ Regularity ρ ∧ ¬ HasRU ρ :=
  claim_2_2_refutation (fun a ha => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    tauto) (by simp) h

/-- A stochastic choice function on `{x, y, z} = {0, 1, 2}` with a menu effect: `x` and `y` are
chosen with equal probabilities from `{x, y}`, and `y` with probability `6/10` from `{x, y, z}`. -/
noncomputable def decoyChoice : SCF (Fin 3) :=
  SCF.mk' (fun A x => if A = Finset.univ then (![3 / 10, 6 / 10, 1 / 10] : Fin 3 → ℝ) x
      else (A.card : ℝ)⁻¹)
    (fun A x _ => by
      split_ifs
      · fin_cases x <;> norm_num
      · positivity)
    fun A hA => by
      by_cases h : A = Finset.univ
      · simp only [h, ite_true, Fin.sum_univ_three]
        norm_num
      · have hc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hA).ne'
        simp only [h, ite_false, Finset.sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ hc

/-- **Example 2.5 is possible.** -/
theorem example_2_5_instance : decoyChoice.P {0, 1} 1 = 5 / 10 ∧
    decoyChoice.P {0, 1, 2} 1 = 6 / 10 ∧ ¬ Regularity decoyChoice ∧ ¬ HasRU decoyChoice := by
  have h1 : decoyChoice.P {0, 1} 1 = 5 / 10 := by
    rw [decoyChoice, SCF.mk'_apply (by decide), ite_eq_right (by decide),
      show ({0, 1} : Finset (Fin 3)).card = 2 by decide]
    norm_num
  have h2 : decoyChoice.P {0, 1, 2} 1 = 6 / 10 := by
    rw [decoyChoice, SCF.mk'_apply (by decide), ite_eq_left (by decide)]
    norm_num
  exact ⟨h1, h2, example_2_5 (by rw [h1, h2]; norm_num)⟩

end Strzalecki.RandomUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Supermodularity and the Block-Marschak polynomials

Strzalecki, *Stochastic Choice Theory*, Section 2.3 (pp. 23-25): the partitions of the set of strict
preferences by the events `N(x, A)`, Axiom 2.6 (Supermodularity) and its equivalent form, Axiom 2.8
(Block and Marschak) with the recursive form of the polynomials `q(x, A)`, Möbius inversion, the
events `N*(x, A)`, equation (2.1), and Theorem 2.9.

The polynomials are those of Chambers and Echenique, `CE.StochasticChoice.blockMarschak`, indexed by
the menu instead of its complement: `q(x, A) = K_{x, Aᶜ}` (`bmPolynomial_eq_blockMarschak`).
Falmagne's theorem, that their nonnegativity is sufficient for random utility, is used by import.

A strict preference is stored as its rank function `o`, where `o y < o x` means `x ≻ y`.
-/

namespace Strzalecki.RandomUtility

open MeasureTheory
open CE.StochasticChoice (StrictUtility blockMarschak rankedAfter strictlyAbove
  IsPreferenceDistribution)

variable {X : Type*}

/-! ### The events `N(x, A)` -/

/-- The event `N(x, A)` of strict preferences that rank `x` highest in `A` (Strzalecki, pp. 11,
23). -/
def bestEvent [Fintype X] [DecidableEq X] (A : Finset X) (x : X) : Finset (StrictUtility X) :=
  Finset.univ.filter fun o => ∀ y ∈ A, o y ≤ o x

theorem mem_bestEvent [Fintype X] [DecidableEq X] {A : Finset X} {x : X} {o : StrictUtility X} :
    o ∈ bestEvent A x ↔ ∀ y ∈ A, o y ≤ o x := by simp [bestEvent]

/-- **The sets `N(x, A)`, `x ∈ A`, form a partition of the set of strict preferences** (Strzalecki,
p. 23, "why?"), for every menu `A`: they are nonempty, disjoint, and cover everything. -/
theorem claim_2_3_partition [Fintype X] [DecidableEq X] {A : Finset X} (hA : A.Nonempty) :
    (∀ x ∈ A, (bestEvent A x).Nonempty) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (bestEvent A x) (bestEvent A y)) ∧
        A.biUnion (bestEvent A) = Finset.univ := by
  refine ⟨fun x _ => ?_, fun x hx y hy hxy => ?_, ?_⟩
  · obtain ⟨o, ho⟩ := exists_top_strictUtility x
    exact ⟨o, mem_bestEvent.2 fun y _ => ho y⟩
  · refine Finset.disjoint_left.2 fun o h1 h2 => hxy (o.injective (le_antisymm ?_ ?_))
    · exact mem_bestEvent.1 h2 x hx
    · exact mem_bestEvent.1 h1 y hy
  · refine Finset.eq_univ_of_forall fun o => ?_
    obtain ⟨x, ⟨hx, h⟩, -⟩ := CE.StochasticChoice.existsUnique_best o hA
    exact Finset.mem_biUnion.2 ⟨x, hx, mem_bestEvent.2 h⟩

/-- `ρ(x, A) = μ(N(x, A))` in terms of `bestEvent`. -/
theorem PreferenceRep.eq_sum_bestEvent [Fintype X] [DecidableEq X] {μ : StrictUtility X → ℝ}
    {ρ : SCF X} (h : PreferenceRep μ ρ) {A : Finset X} {x : X} (hx : x ∈ A) :
    ρ.P A x = ∑ o ∈ bestEvent A x, μ o := h.2 A trivial x hx

/-! ### Supermodularity -/

/-- **Axiom 2.6, Supermodularity** (Strzalecki, p. 23): if `x ∈ A ∩ B`, then
`ρ(x, A) + ρ(x, B) ≤ ρ(x, A ∪ B) + ρ(x, A ∩ B)`. -/
def Supermodularity [DecidableEq X] (ρ : SCF X) : Prop :=
  ∀ A B : Finset X, ∀ x ∈ A ∩ B, ρ.P A x + ρ.P B x ≤ ρ.P (A ∪ B) x + ρ.P (A ∩ B) x

/-- **Supermodularity means that the effect of adding the options `G` is smaller in a larger menu**
(Strzalecki, p. 23): for disjoint `E`, `F`, `G` and `x ∈ F`,
`ρ(x, E ∪ F) - ρ(x, E ∪ F ∪ G) ≤ ρ(x, F) - ρ(x, F ∪ G)`. -/
theorem claim_2_3_supermodular_form [DecidableEq X] (ρ : SCF X) :
    Supermodularity ρ ↔ ∀ E F G : Finset X, Disjoint E F → Disjoint F G → Disjoint E G →
      ∀ x ∈ F, ρ.P (E ∪ F) x - ρ.P (E ∪ F ∪ G) x ≤ ρ.P F x - ρ.P (F ∪ G) x := by
  constructor
  · intro h E F G _ _ hEG x hx
    have h1 := h (E ∪ F) (F ∪ G) x (by simp [hx])
    have h2 : (E ∪ F) ∪ (F ∪ G) = E ∪ F ∪ G := by
      ext a
      simp only [Finset.mem_union]
      tauto
    have h3 : (E ∪ F) ∩ (F ∪ G) = F := by
      ext a
      have : a ∈ E → a ∉ G := fun h1 => Finset.disjoint_left.1 hEG h1
      simp only [Finset.mem_union, Finset.mem_inter]
      tauto
    rw [h2, h3] at h1
    linarith
  · intro h A B x hx
    have h1 := h (A \ B) (A ∩ B) (B \ A)
      (Finset.disjoint_left.2 fun a h1 h2 => by simp at h1 h2; tauto)
      (Finset.disjoint_left.2 fun a h1 h2 => by simp at h1 h2; tauto)
      (Finset.disjoint_left.2 fun a h1 h2 => by simp at h1 h2; tauto) x hx
    have h2 : A \ B ∪ A ∩ B = A := Finset.sdiff_union_inter A B
    have h3 : A ∩ B ∪ B \ A = B := by
      rw [Finset.inter_comm, Finset.union_comm]
      exact Finset.sdiff_union_inter B A
    have h4 : A ∪ B \ A = A ∪ B := Finset.union_sdiff_self_eq_union
    rw [h2, h3, h4] at h1
    linarith

/-- **Random utility implies Supermodularity** (Strzalecki, p. 23), for an arbitrary set `X`. -/
theorem claim_2_3_supermodularity [DecidableEq X] {ρ : SCF X} (h : HasRU ρ) :
    Supermodularity ρ := by
  obtain ⟨Ω, m, P, U, h⟩ := h
  have := h.isProb
  intro A B x hx
  obtain ⟨hA, hB⟩ := Finset.mem_inter.1 hx
  rw [h.prob_eq A x hA, h.prob_eq B x hB, h.prob_eq _ x hx,
    h.prob_eq _ x (Finset.mem_union_left B hA)]
  rw [← measureReal_union_add_inter (μ := P) (s := argmaxEvent U A x)
    (measurableSet_argmaxEvent h.measurable B x), add_comm]
  have h1 : argmaxEvent U A x ∩ argmaxEvent U B x = argmaxEvent U (A ∪ B) x := by
    ext ω
    simp only [argmaxEvent, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
    exact ⟨fun h y hy => hy.elim (h.1 y) (h.2 y), fun h => ⟨fun y hy => h y (Or.inl hy),
      fun y hy => h y (Or.inr hy)⟩⟩
  rw [h1]
  refine add_le_add le_rfl (measureReal_mono (Set.union_subset ?_ ?_))
  · exact claim_2_2_event_antitone U Finset.inter_subset_left x
  · exact claim_2_2_event_antitone U Finset.inter_subset_right x

/-! ### Möbius inversion -/

variable [Fintype X] [DecidableEq X]

/-- The alternating sum `∑_{B ⊇ A} (-1)^{|B \ A|} F(B)`. -/
def moebiusSum (F : Finset X → ℝ) (A : Finset X) : ℝ :=
  ∑ B with A ⊆ B, (-1) ^ (B \ A).card * F B

/-- The alternating sum over supersets as a sum over subsets of the complement. -/
theorem moebiusSum_eq (F : Finset X → ℝ) (A : Finset X) :
    moebiusSum F A = ∑ C ∈ Aᶜ.powerset, (-1) ^ (Aᶜ.card - C.card) * F Cᶜ := by
  refine Finset.sum_nbij' compl compl ?_ ?_ ?_ ?_ ?_
  · intro B hB
    simpa using hB
  · intro C hC
    simpa [Finset.subset_compl_comm] using hC
  · simp
  · simp
  · intro B hB
    have h1 : A ⊆ B := by simpa using hB
    have h2 : B \ A = Aᶜ \ Bᶜ := by
      ext a
      simp [and_comm]
    rw [h2, Finset.card_sdiff_of_subset (Finset.compl_subset_compl.2 h1), compl_compl]

/-- Sums over supersets as sums over subsets of the complement. -/
theorem sum_supersets_eq (g : Finset X → ℝ) (A : Finset X) :
    ∑ B with A ⊆ B, g B = ∑ C ∈ Aᶜ.powerset, g Cᶜ := by
  refine Finset.sum_nbij' compl compl ?_ ?_ ?_ ?_ ?_
  · intro B hB
    simpa using hB
  · intro C hC
    simpa [Finset.subset_compl_comm] using hC
  · simp
  · simp
  · simp

/-- Summing the alternating sums recovers the function. -/
theorem sum_moebiusSum (F : Finset X → ℝ) (A : Finset X) :
    ∑ B with A ⊆ B, moebiusSum F B = F A := by
  rw [sum_supersets_eq]
  simp only [moebiusSum_eq, compl_compl]
  have h := CE.StochasticChoice.moebius_sum Aᶜ fun C => F Cᶜ
  simpa using h

/-- Splitting off the smallest set. -/
theorem sum_supersets_split (g : Finset X → ℝ) (A : Finset X) :
    ∑ B with A ⊆ B, g B = g A + ∑ B with A ⊂ B, g B := by
  have h : (Finset.univ.filter fun B => A ⊆ B) = insert A (Finset.univ.filter fun B => A ⊂ B) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h => (eq_or_ssubset_of_subset h).imp Eq.symm id,
      fun h => h.elim (fun h => h ▸ subset_rfl) fun h => h.subset⟩
  rw [h, Finset.sum_insert (by simp)]

/-- Two functions with the same sums over supersets are equal. -/
theorem eq_of_sum_supersets {f g : Finset X → ℝ}
    (h : ∀ A : Finset X, ∑ B with A ⊆ B, f B = ∑ B with A ⊆ B, g B) : f = g := by
  have h1 : ∀ n, ∀ A : Finset X, Aᶜ.card = n → f A = g A := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro A hA
      have h2 := h A
      rw [sum_supersets_split, sum_supersets_split] at h2
      have h3 : ∑ B with A ⊂ B, f B = ∑ B with A ⊂ B, g B := by
        refine Finset.sum_congr rfl fun B hB => ih _ ?_ B rfl
        rw [← hA]
        exact Finset.card_lt_card (Finset.compl_ssubset_compl.2 (Finset.mem_filter.1 hB).2)
      linarith
  exact funext fun A => h1 _ A rfl

/-- **Möbius inversion on the lattice of subsets** (Strzalecki, p. 24): `F(A) = ∑_{B ⊇ A} f(B)` for
all `A` iff `f(A) = ∑_{B ⊇ A} (-1)^{|B \ A|} F(B)` for all `A`. -/
theorem claim_2_3_moebius (f F : Finset X → ℝ) :
    (∀ A, F A = ∑ B with A ⊆ B, f B) ↔ ∀ A, f A = ∑ B with A ⊆ B, (-1) ^ (B \ A).card * F B := by
  constructor
  · intro h
    exact congrFun (eq_of_sum_supersets fun A => (h A).symm.trans (sum_moebiusSum F A).symm)
  · intro h A
    have h1 : f = moebiusSum F := funext h
    rw [h1, sum_moebiusSum]

omit [Fintype X] [DecidableEq X] in
open Classical in
/-- **Möbius inversion on a finite partially ordered set** (Strzalecki, p. 24): there is a function
`m : T × T → ℝ` such that `F(t) = ∑_{s ≥ t} f(s)` for all `t` implies
`f(t) = ∑_{s ≥ t} m(t, s) F(s)`. -/
theorem claim_2_3_moebius_poset (T : Type*) [Fintype T] [PartialOrder T] :
    ∃ m : T → T → ℝ, ∀ f F : T → ℝ, (∀ t, F t = ∑ s with t ≤ s, f s) →
      ∀ t, f t = ∑ s with t ≤ s, m t s * F s := by
  let _ : Fintype (WithTop T) := inferInstanceAs (Fintype (Option T))
  let _ : LocallyFiniteOrder (WithTop T) := Fintype.toLocallyFiniteOrder
  refine ⟨fun t s => IncidenceAlgebra.mu ℝ (t : WithTop T) (s : WithTop T), fun f F h t => ?_⟩
  have hI : ∀ (t : T) (g : WithTop T → ℝ), g ⊤ = 0 →
      ∑ s ∈ Finset.Ici (t : WithTop T), g s = ∑ s with t ≤ s, g (s : WithTop T) := by
    intro t g hg
    have h1 : Finset.Ici (t : WithTop T) = Finset.univ.filter fun s => (t : WithTop T) ≤ s := by
      ext s
      simp
    rw [h1, Finset.sum_filter, Finset.sum_filter]
    have h2 : (if (t : WithTop T) ≤ (⊤ : WithTop T) then g ⊤ else 0) = 0 := by
      split_ifs
      · exact hg
      · rfl
    refine (Fintype.sum_option (α := T) _).trans ((congrArg₂ (· + ·) h2 ?_).trans (zero_add _))
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : t ≤ s
    · exact (ite_eq_left (WithTop.coe_le_coe.2 hs)).trans (ite_eq_left hs).symm
    · exact (ite_eq_right fun h => hs (WithTop.coe_le_coe.1 h)).trans (ite_eq_right hs).symm
  have key := IncidenceAlgebra.moebius_inversion_top (𝕜 := ℝ) (α := WithTop T)
    (fun s => s.recTopCoe 0 f) (fun s => s.recTopCoe 0 F) (fun s => ?_) (t : WithTop T)
  · rw [hI t _ (by simp)] at key
    simpa using key
  · induction s using WithTop.recTopCoe with
    | top => simp
    | coe s =>
      rw [hI s _ (by simp)]
      simpa using h s

/-! ### Block-Marschak polynomials -/

/-- The **Block-Marschak polynomial** `q(x, A) = ∑_{B ⊇ A} (-1)^{|B \ A|} ρ(x, B)` (Strzalecki,
p. 24). -/
def bmPolynomial (P : Finset X → X → ℝ) (x : X) (A : Finset X) : ℝ :=
  ∑ B with A ⊆ B, (-1) ^ (B \ A).card * P B x

/-- The polynomials of Strzalecki are those of Chambers and Echenique for the complement of the
menu. -/
theorem bmPolynomial_eq_blockMarschak (P : Finset X → X → ℝ) (x : X) (A : Finset X) :
    bmPolynomial P x A = blockMarschak P x Aᶜ := by
  rw [CE.StochasticChoice.blockMarschak_eq_sum_powerset]
  exact moebiusSum_eq (fun B => P B x) A

/-- **Axiom 2.8, Block and Marschak** (Strzalecki, p. 24): `q(x, A) ≥ 0` for all `x ∈ A`. -/
def BlockMarschakAxiom (ρ : SCF X) : Prop := ∀ A : Finset X, ∀ x ∈ A, 0 ≤ bmPolynomial ρ.P x A

/-- Axiom 2.8 in terms of the polynomials of Chambers and Echenique. -/
theorem blockMarschakAxiom_iff (ρ : SCF X) :
    BlockMarschakAxiom ρ ↔ ∀ A : Finset X, ∀ x ∈ Aᶜ, 0 ≤ blockMarschak ρ.P x A := by
  simp only [BlockMarschakAxiom, bmPolynomial_eq_blockMarschak]
  exact ⟨fun h A x hx => by simpa using h Aᶜ x hx, fun h A x hx => h Aᶜ x (by simpa using hx)⟩

/-- **The recursive definition of the polynomials** (Strzalecki, p. 24):
`q(x, A) = ρ(x, A) - ∑_{B ⊋ A} q(x, B)`, in particular `q(x, X) = ρ(x, X)`, and this recursion has
no other solution. -/
theorem claim_2_3_recursive (P : Finset X → X → ℝ) (x : X) :
    bmPolynomial P x Finset.univ = P Finset.univ x ∧
      ∀ q : Finset X → ℝ, (∀ A, q A = P A x - ∑ B with A ⊂ B, q B) ↔ q = bmPolynomial P x := by
  have h1 : ∀ A, ∑ B with A ⊆ B, bmPolynomial P x B = P A x := sum_moebiusSum fun B => P B x
  have h2 : ∀ q : Finset X → ℝ,
      (∀ A, q A = P A x - ∑ B with A ⊂ B, q B) ↔ q = bmPolynomial P x := by
    intro q
    constructor
    · intro h
      refine eq_of_sum_supersets fun A => ?_
      rw [h1, sum_supersets_split, h A]
      ring
    · rintro rfl A
      rw [← h1 A, sum_supersets_split]
      ring
  refine ⟨?_, h2⟩
  have h3 := (h2 _).2 rfl Finset.univ
  have h4 : (Finset.univ.filter fun B : Finset X => Finset.univ ⊂ B) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun B _ hB => hB.2 (Finset.subset_univ B)
  rwa [h4, Finset.sum_empty, sub_zero] at h3

/-! ### The events `N*(x, A)` and equation (2.1) -/

/-- The event `N*(x, A)` (Strzalecki, p. 24): `z ≻ x ≻ y` for all `z ∉ A` and all `y ∈ A`,
`y ≠ x`. -/
def starEvent (A : Finset X) (x : X) : Finset (StrictUtility X) :=
  Finset.univ.filter fun o => (∀ z ∈ Aᶜ, o x < o z) ∧ ∀ y ∈ A, y ≠ x → o y < o x

/-- `N*(x, A)` is the event `M_{x, Aᶜ}` of Chambers and Echenique. -/
theorem starEvent_eq_rankedAfter (A : Finset X) (x : X) :
    starEvent A x = rankedAfter x Aᶜ := by
  ext o
  simp only [starEvent, rankedAfter, Finset.mem_filter, Finset.mem_univ, true_and, compl_compl]
  refine and_congr_right fun _ => ⟨fun h y hy => ?_, fun h y hy hne => ?_⟩
  · by_cases hne : y = x
    · rw [hne]
    · exact (h y hy hne).le
  · exact lt_of_le_of_ne (h y hy) fun he => hne (o.injective he)

/-- `N*(x, A)` consists of the preferences for which the options better than `x` are exactly those
outside `A`. -/
theorem mem_starEvent {A : Finset X} {x : X} {o : StrictUtility X} :
    o ∈ starEvent A x ↔ strictlyAbove o x = Aᶜ := by
  rw [starEvent_eq_rankedAfter, CE.StochasticChoice.mem_rankedAfter_iff]

/-- **The events `N*`** (Strzalecki, p. 24): `N*(x, A) ⊆ N(x, A)`, and `N(x, A)` is the union of the
events `N*(x, B)`, `B ⊇ A`, which are disjoint. -/
theorem claim_2_3_star_events (A : Finset X) (x : X) :
    starEvent A x ⊆ bestEvent A x ∧
      bestEvent A x = (Finset.univ.filter fun B => A ⊆ B).biUnion (fun B => starEvent B x) ∧
        ∀ B C : Finset X, B ≠ C → Disjoint (starEvent B x) (starEvent C x) := by
  have h : ∀ o : StrictUtility X, o ∈ bestEvent A x ↔ A ⊆ (strictlyAbove o x)ᶜ := by
    intro o
    rw [mem_bestEvent, Finset.subset_compl_comm, ← CE.StochasticChoice.best_compl_iff, compl_compl]
  refine ⟨fun o ho => ?_, ?_, fun B C hBC => ?_⟩
  · rw [h, mem_starEvent.1 ho, compl_compl]
  · ext o
    simp only [h, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_starEvent]
    exact ⟨fun ho => ⟨_, ho, (compl_compl _).symm⟩, fun ⟨B, hB, ho⟩ => by rwa [ho, compl_compl]⟩
  · refine Finset.disjoint_left.2 fun o h1 h2 => hBC (compl_injective ?_)
    exact (mem_starEvent.1 h1).symm.trans (mem_starEvent.1 h2)

/-- **Equation (2.1)** (Strzalecki, p. 24): if the distribution `μ` over strict preferences
represents `ρ`, then `μ(N*(x, A)) = q(x, A)` for `x ∈ A`. -/
theorem equation_2_1 {μ : StrictUtility X → ℝ} {ρ : SCF X} (h : PreferenceRep μ ρ) {A : Finset X}
    {x : X} (hx : x ∈ A) : ∑ o ∈ starEvent A x, μ o = bmPolynomial ρ.P x A := by
  rw [bmPolynomial_eq_blockMarschak, starEvent_eq_rankedAfter]
  exact ((CE.StochasticChoice.proposition_7_3 ρ h.1).1 h Aᶜ x (by simpa using hx)).symm

/-- **Equation (2.1) characterizes the representations** (Strzalecki, p. 25; Proposition 7.3 of
Chambers and Echenique): the distribution `μ` over strict preferences represents `ρ` iff (2.1)
holds, and so `ρ ∼ RU` iff there is a `μ` with (2.1). -/
theorem claim_2_3_equation_2_1_iff (ρ : SCF X) :
    (∀ μ : StrictUtility X → ℝ, IsPreferenceDistribution μ → (PreferenceRep μ ρ ↔
      ∀ A : Finset X, ∀ x ∈ A, ∑ o ∈ starEvent A x, μ o = bmPolynomial ρ.P x A)) ∧
    (HasRU ρ ↔ ∃ μ : StrictUtility X → ℝ, IsPreferenceDistribution μ ∧
      ∀ A : Finset X, ∀ x ∈ A, ∑ o ∈ starEvent A x, μ o = bmPolynomial ρ.P x A) := by
  have h : ∀ μ : StrictUtility X → ℝ, IsPreferenceDistribution μ → (PreferenceRep μ ρ ↔
      ∀ A : Finset X, ∀ x ∈ A, ∑ o ∈ starEvent A x, μ o = bmPolynomial ρ.P x A) := by
    refine fun μ hμ => ⟨fun h A x hx => equation_2_1 h hx, fun h => ?_⟩
    refine (CE.StochasticChoice.proposition_7_3 ρ hμ).2 fun A x hx => ?_
    have h1 := h Aᶜ x hx
    rw [bmPolynomial_eq_blockMarschak, starEvent_eq_rankedAfter, compl_compl] at h1
    exact h1.symm
  refine ⟨h, ?_⟩
  rw [← hasPreferenceRep_iff_hasRU]
  exact ⟨fun ⟨μ, hμ⟩ => ⟨μ, hμ.1, (h μ hμ.1).1 hμ⟩, fun ⟨μ, hμ, he⟩ => ⟨μ, (h μ hμ).2 he⟩⟩

/-- **Theorem 2.9** (Strzalecki, p. 24; Block and Marschak): for a finite set `X`, if `ρ ∼ RU`, then
all Block-Marschak polynomials `q(x, A)`, `x ∈ A`, are nonnegative. -/
theorem theorem_2_9 {ρ : SCF X} (h : HasRU ρ) : BlockMarschakAxiom ρ := by
  obtain ⟨μ, hμ⟩ := (hasPreferenceRep_iff_hasRU ρ).2 h
  intro A x hx
  rw [← equation_2_1 hμ hx]
  exact Finset.sum_nonneg fun o _ => hμ.1.1 o

/-- **Axiom 2.8 characterizes random utility** (Theorem 2.12, (i) iff (ii); Falmagne): this is
`CE.StochasticChoice.theorem_7_2_I_III` with Proposition 1.9. -/
theorem blockMarschakAxiom_iff_hasRU (ρ : SCF X) : BlockMarschakAxiom ρ ↔ HasRU ρ := by
  rw [blockMarschakAxiom_iff, ← hasPreferenceRep_iff_hasRU]
  exact (CE.StochasticChoice.theorem_7_2_I_III ρ).symm

end Strzalecki.RandomUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Random utility on small sets of alternatives

Strzalecki, *Stochastic Choice Theory*, pp. 21-23 and 26: Proposition 2.3 (three alternatives:
Regularity is sufficient, with the explicit distribution of the proof), Proposition 2.7 (four
alternatives: Regularity and Supermodularity), and Proposition 2.13 (at most three alternatives: the
distribution over preferences is unique). Regularity is not sufficient for four alternatives, and
Regularity with Supermodularity is not sufficient for five.

The book proves Proposition 2.3 by hand and cites Proposition 2.7. Here both follow from Falmagne's
theorem: the polynomials `q(x, A)` with `|X \ A| ≤ 2` are nonnegative by positivity, Regularity and
Supermodularity, and `q(x, {x}) = ∑_{y ≠ x} q(y, {x, y})`.
-/

namespace Strzalecki.RandomUtility

open CE.StochasticChoice (StrictUtility blockMarschak strictlyAbove IsPreferenceDistribution)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Block-Marschak polynomials of large menus and of singletons -/

/-- `q(x, X) = ρ(x, X)`, and `q(x, X \ {a}) = ρ(x, X \ {a}) - ρ(x, X)`. -/
theorem blockMarschak_card_le_one (P : Finset X → X → ℝ) (x a : X) :
    blockMarschak P x ∅ = P Finset.univ x ∧
      blockMarschak P x {a} = P {a}ᶜ x - P Finset.univ x := by
  refine ⟨CE.StochasticChoice.blockMarschak_empty P x, ?_⟩
  rw [CE.StochasticChoice.claim_7_1_blockMarschak_singleton, Finset.compl_eq_univ_sdiff]

/-- `q(x, X \ {a, b}) = ρ(x, X \ {a, b}) - ρ(x, X \ {a}) - ρ(x, X \ {b}) + ρ(x, X)`. -/
theorem blockMarschak_pair (P : Finset X → X → ℝ) (x : X) {a b : X} (hab : a ≠ b) :
    blockMarschak P x {a, b} =
      P {a, b}ᶜ x - P {a}ᶜ x - P {b}ᶜ x + P Finset.univ x := by
  have h : ({b} : Finset X).powerset = {∅, {b}} := by
    ext C
    simp [Finset.subset_singleton_iff]
  have h1 := CE.StochasticChoice.moebius_insert (fun C => P Cᶜ x)
    (show a ∉ ({b} : Finset X) by simpa using hab)
  rw [CE.StochasticChoice.blockMarschak_eq_sum_powerset, h1, h,
    Finset.sum_pair (Finset.singleton_ne_empty b).symm,
    Finset.sum_pair (Finset.singleton_ne_empty b).symm]
  simp
  ring

/-- **The polynomials of singletons**: `q(x, {x}) = ∑_{y ≠ x} q(y, {x, y})` if `X` has another
element than `x`. Both sides are the probability that `x` is the worst alternative. -/
theorem bmPolynomial_singleton (ρ : SCF X) {x : X} (hx : ({x} : Finset X)ᶜ.Nonempty) :
    bmPolynomial ρ.P x {x} = ∑ y ∈ ({x} : Finset X)ᶜ, bmPolynomial ρ.P y {x, y} := by
  have h := CE.StochasticChoice.lemma_7_4_II ρ hx fun h => by
    have := h ▸ Finset.mem_univ x
    simp at this
  rw [compl_compl, Finset.sum_singleton] at h
  rw [bmPolynomial_eq_blockMarschak, h]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [bmPolynomial_eq_blockMarschak]
  congr 1
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_singleton, Finset.mem_insert, not_or]

/-- Axiom 2.8 has to be checked only for menus with at least two elements. -/
theorem blockMarschakAxiom_of_two_le (ρ : SCF X)
    (h : ∀ A : Finset X, 2 ≤ A.card → ∀ x ∈ A, 0 ≤ bmPolynomial ρ.P x A) :
    BlockMarschakAxiom ρ := by
  intro A x hx
  by_cases hA : 2 ≤ A.card
  · exact h A hA x hx
  · have h1 : A = {x} := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1
        (le_antisymm (by omega) (Finset.card_pos.2 ⟨x, hx⟩) : A.card = 1)
      rw [ha] at hx ⊢
      rw [Finset.mem_singleton.1 hx]
    rw [h1]
    by_cases hX : ({x} : Finset X)ᶜ.Nonempty
    · rw [bmPolynomial_singleton ρ hX]
      refine Finset.sum_nonneg fun y hy => h _ ?_ y (by simp)
      have hne : x ≠ y := fun he => by simp [he] at hy
      rw [Finset.card_pair hne]
    · have h2 : ({x} : Finset X) = Finset.univ := by
        rw [Finset.not_nonempty_iff_eq_empty] at hX
        exact Finset.compl_eq_empty_iff _ |>.1 hX
      rw [h2, (claim_2_3_recursive ρ.P x).1]
      exact ρ.nonneg _ x

/-- **On at most four alternatives random utility is Regularity and Supermodularity.** -/
theorem hasRU_iff_of_card_le_four (hX : Fintype.card X ≤ 4) (ρ : SCF X) :
    HasRU ρ ↔ Regularity ρ ∧ Supermodularity ρ := by
  refine ⟨fun h => ⟨proposition_2_2 h, claim_2_3_supermodularity h⟩, fun ⟨hr, hs⟩ => ?_⟩
  refine (blockMarschakAxiom_iff_hasRU ρ).1 (blockMarschakAxiom_of_two_le ρ fun A hA x hx => ?_)
  have hc : Aᶜ.card ≤ 2 := by
    rw [Finset.card_compl]
    omega
  rw [bmPolynomial_eq_blockMarschak]
  interval_cases hn : Aᶜ.card
  · rw [Finset.card_eq_zero.1 hn, (blockMarschak_card_le_one ρ.P x x).1]
    exact ρ.nonneg _ x
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hn
    rw [ha, (blockMarschak_card_le_one ρ.P x a).2, ← ha, compl_compl]
    exact sub_nonneg.2 (hr A _ (Finset.subset_univ A) x hx)
  · obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.1 hn
    have hxA : x ∉ ({a, b} : Finset X) := by
      rw [← h]
      simpa using hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxA
    rw [h, blockMarschak_pair ρ.P x hab]
    have h1 := hs {a}ᶜ {b}ᶜ x (by simp [hxA.1, hxA.2])
    have h2 : ({a}ᶜ ∪ {b}ᶜ : Finset X) = Finset.univ := by
      ext c
      simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_singleton, Finset.mem_univ,
        iff_true]
      by_contra hc
      push Not at hc
      exact hab (hc.1.symm.trans hc.2)
    have h3 : ({a}ᶜ ∩ {b}ᶜ : Finset X) = {a, b}ᶜ := by
      ext c
      simp
    rw [h2, h3] at h1
    linarith

/-! ### Three alternatives -/

omit [DecidableEq X] in
/-- **On at most three alternatives random utility is Regularity** (Strzalecki, p. 21, the text
before Proposition 2.3). -/
theorem claim_2_2_three (hX : Fintype.card X ≤ 3) (ρ : SCF X) : HasRU ρ ↔ Regularity ρ := by
  classical
  refine ⟨proposition_2_2, fun hr => ?_⟩
  refine (blockMarschakAxiom_iff_hasRU ρ).1 (blockMarschakAxiom_of_two_le ρ fun A hA x hx => ?_)
  have hc : Aᶜ.card ≤ 1 := by
    rw [Finset.card_compl]
    omega
  rw [bmPolynomial_eq_blockMarschak]
  interval_cases hn : Aᶜ.card
  · rw [Finset.card_eq_zero.1 hn, (blockMarschak_card_le_one ρ.P x x).1]
    exact ρ.nonneg _ x
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hn
    rw [ha, (blockMarschak_card_le_one ρ.P x a).2, ← ha, compl_compl]
    exact sub_nonneg.2 (hr A _ (Finset.subset_univ A) x hx)

omit [DecidableEq X] in
/-- **Proposition 2.3** (Strzalecki, p. 21; Block and Marschak): if `|X| = 3` and `ρ` satisfies
Regularity, then `ρ ∼ RU`. -/
theorem proposition_2_3 (hX : Fintype.card X = 3) {ρ : SCF X} (h : Regularity ρ) : HasRU ρ :=
  (claim_2_2_three hX.le ρ).2 h

/-- **The proof of Proposition 2.3** (Strzalecki, pp. 21-22): on three alternatives the probability
of the preference `x ≻ y ≻ z` has to be `ρ(y, {y, z}) - ρ(y, X)`. The six formulas of the book are
the six choices of `x`, `y`, `z`. -/
theorem proposition_2_3_formula (hX : Fintype.card X = 3) {ρ : SCF X} {μ : StrictUtility X → ℝ}
    (h : PreferenceRep μ ρ) {x y z : X} {o : StrictUtility X} (hxy : o y < o x) (hyz : o z < o y) :
    μ o = ρ.P {y, z} y - ρ.P Finset.univ y := by
  have h1 : y ≠ x := fun he => hxy.ne (congrArg o he)
  have h2 : z ≠ y := fun he => hyz.ne (congrArg o he)
  have h3 : z ≠ x := fun he => (hyz.trans hxy).ne (congrArg o he)
  have h4 : ({x, y, z} : Finset X) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [hX, Finset.card_eq_three]
    exact ⟨x, y, z, h1.symm, h3.symm, h2.symm, rfl⟩
  have h5 : ∀ a : X, a = x ∨ a = y ∨ a = z := fun a => by
    have := h4 ▸ Finset.mem_univ a
    simpa using this
  have h6 : ({y, z} : Finset X)ᶜ = {x} := by
    ext a
    rcases h5 a with rfl | rfl | rfl <;> simp [h1, h2, h3, h1.symm, h3.symm]
  have h7 : starEvent {y, z} y = {o} := by
    ext τ
    simp only [starEvent, h6, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      forall_eq, Finset.mem_insert, forall_eq_or_imp, ne_eq, not_true_eq_false, false_implies]
    constructor
    · rintro ⟨h8, h9⟩
      have h9 := h9 h2
      have h10 := h9.trans h8
      refine CE.StochasticChoice.strictUtility_ext_of_lt fun a b => ?_
      rcases h5 a with rfl | rfl | rfl <;> rcases h5 b with rfl | rfl | rfl <;>
        simp [*, hyz.trans hxy, hxy.not_gt, hyz.not_gt, (hyz.trans hxy).not_gt, h8.not_gt,
          h9.not_gt, h10.not_gt]
    · rintro rfl
      exact ⟨hxy, fun _ => hyz⟩
  have h8 := equation_2_1 h (A := {y, z}) (x := y) (by simp)
  rw [h7, Finset.sum_singleton, bmPolynomial_eq_blockMarschak, h6,
    (blockMarschak_card_le_one ρ.P y x).2, ← h6, compl_compl] at h8
  exact h8

/-- **Proposition 2.3 with the explicit distribution** (Strzalecki, pp. 21-22): if `|X| = 3` and `ρ`
satisfies Regularity, then `μ(xyz) = ρ(y, {y, z}) - ρ(y, X)` for the six preferences `x ≻ y ≻ z`
defines a distribution over strict preferences that represents `ρ`. -/
theorem proposition_2_3_distribution (hX : Fintype.card X = 3) {ρ : SCF X} (h : Regularity ρ) :
    ∃ μ : StrictUtility X → ℝ, PreferenceRep μ ρ ∧ ∀ (x y z : X) (o : StrictUtility X),
      o y < o x → o z < o y → μ o = ρ.P {y, z} y - ρ.P Finset.univ y := by
  obtain ⟨μ, hμ⟩ := (hasPreferenceRep_iff_hasRU ρ).2 (proposition_2_3 hX h)
  exact ⟨μ, hμ, fun x y z o h1 h2 => proposition_2_3_formula hX hμ h1 h2⟩

/-- **Proposition 2.13** (Strzalecki, p. 26; Block and Marschak): if `|X| ≤ 3`, then the
distribution over preferences that represents `ρ` is unique. -/
theorem proposition_2_13 (hX : Fintype.card X ≤ 3) {ρ : SCF X} {μ₁ μ₂ : StrictUtility X → ℝ}
    (h₁ : PreferenceRep μ₁ ρ) (h₂ : PreferenceRep μ₂ ρ) : μ₁ = μ₂ := by
  funext o
  by_cases hX2 : Fintype.card X ≤ 1
  · have h3 : Subsingleton X := Fintype.card_le_one_iff_subsingleton.1 hX2
    have h4 : ∀ τ : StrictUtility X, τ = o := fun τ =>
      CE.StochasticChoice.strictUtility_ext_of_lt fun x y => by simp [Subsingleton.elim x y]
    have h5 : (Finset.univ : Finset (StrictUtility X)) = {o} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ o, fun τ _ => h4 τ⟩
    have h6 := h₁.1.2
    have h7 := h₂.1.2
    rw [h5, Finset.sum_singleton] at h6 h7
    rw [h6, h7]
  · by_cases hX3 : Fintype.card X = 3
    · let x := o.symm ⟨2, by omega⟩
      let y := o.symm ⟨1, by omega⟩
      let z := o.symm ⟨0, by omega⟩
      have h3 : o y < o x := by simp [x, y]
      have h4 : o z < o y := by simp [y, z]
      rw [proposition_2_3_formula hX3 h₁ h3 h4, proposition_2_3_formula hX3 h₂ h3 h4]
    · have hX4 : Fintype.card X = 2 := by omega
      let x := o.symm ⟨1, by omega⟩
      have h3 : ∀ τ ∈ bestEvent Finset.univ x, τ = o := by
        intro τ hτ
        have h4 : ∀ σ : StrictUtility X, (∀ y, σ y ≤ σ x) → ∀ y, y ≠ x → (σ y : ℕ) = 0 := by
          intro σ hσ y hy
          have h5 : σ y < σ x := lt_of_le_of_ne (hσ y) fun he => hy (σ.injective he)
          have h6 := (σ x).isLt
          have h7 : (σ y : ℕ) < σ x := h5
          omega
        have h5 : ∀ σ : StrictUtility X, (∀ y, σ y ≤ σ x) → (σ x : ℕ) = 1 := by
          intro σ hσ
          have h6 : σ (σ.symm ⟨1, by omega⟩) ≤ σ x := hσ _
          rw [Equiv.apply_symm_apply] at h6
          have h7 : 1 ≤ (σ x : ℕ) := h6
          have h8 := (σ x).isLt
          omega
        have h6 : ∀ y, o y ≤ o x := by
          intro y
          have h7 : (o x : ℕ) = 1 := by simp [x]
          have h8 := (o y).isLt
          have : (o y : ℕ) ≤ o x := by omega
          exact this
        have h7 := fun y => mem_bestEvent.1 hτ y (Finset.mem_univ y)
        ext y
        by_cases hy : y = x
        · rw [hy, h5 τ h7, h5 o h6]
        · rw [h4 τ h7 y hy, h4 o h6 y hy]
      have h8 : o ∈ bestEvent Finset.univ x := by
        refine mem_bestEvent.2 fun y _ => ?_
        have h7 : (o x : ℕ) = 1 := by simp [x]
        have h8 := (o y).isLt
        have : (o y : ℕ) ≤ o x := by omega
        exact this
      have h9 : bestEvent Finset.univ x = {o} := Finset.eq_singleton_iff_unique_mem.2 ⟨h8, h3⟩
      have h10 := h₁.eq_sum_bestEvent (Finset.mem_univ x)
      have h11 := h₂.eq_sum_bestEvent (Finset.mem_univ x)
      rw [h9, Finset.sum_singleton] at h10 h11
      rw [← h10, ← h11]

/-! ### Four and five alternatives -/

/-- **Proposition 2.7** (Strzalecki, p. 23; Block and Marschak): if `|X| = 4`, then `ρ` satisfies
Regularity and Supermodularity iff `ρ ∼ RU`. -/
theorem proposition_2_7 (hX : Fintype.card X = 4) (ρ : SCF X) :
    Regularity ρ ∧ Supermodularity ρ ↔ HasRU ρ := (hasRU_iff_of_card_le_four hX.le ρ).symm

omit [Fintype X] [DecidableEq X] in
/-- **Regularity is not enough for four alternatives** (Strzalecki, pp. 21-23): the example of
Chambers and Echenique satisfies Regularity, but not Supermodularity, and is not random utility. -/
theorem claim_2_2_not_sufficient : ∃ ρ : SCF (Fin 4),
    Regularity ρ ∧ ¬ Supermodularity ρ ∧ ¬ HasRU ρ := by
  have h := CE.StochasticChoice.claim_7_1_regular_not_rationalizable
  have h1 : ¬ HasRU CE.StochasticChoice.regularExample := fun hu =>
    h.2.2 ((hasPreferenceRep_iff_hasRU _).2 hu)
  exact ⟨_, h.1, fun hs => h1 ((proposition_2_7 (by simp) _).1 ⟨h.1, hs⟩), h1⟩

/-- Sixty times the choice probabilities of the example with five alternatives: the uniform
distribution on every menu, but `0` is chosen from `{0, 1}` with probability `5/12`. -/
def fiveWeight (A : Finset (Fin 5)) (x : Fin 5) : ℕ :=
  if x ∉ A then 0 else if A = {0, 1} then (if x = 0 then 25 else 35) else 60 / A.card

/-- The weights sum to sixty on every menu. -/
theorem sum_fiveWeight : ∀ A : Finset (Fin 5), A.Nonempty → ∑ x ∈ A, fiveWeight A x = 60 := by
  decide +kernel

/-- The weights satisfy Regularity. -/
theorem fiveWeight_regular : ∀ A B : Finset (Fin 5), A ⊆ B → ∀ x ∈ A,
    fiveWeight B x ≤ fiveWeight A x := by decide +kernel

/-- The weights satisfy Supermodularity. -/
theorem fiveWeight_supermodular : ∀ A B : Finset (Fin 5), ∀ x ∈ A ∩ B,
    fiveWeight A x + fiveWeight B x ≤ fiveWeight (A ∪ B) x + fiveWeight (A ∩ B) x := by
  decide +kernel

/-- A stochastic choice function on five alternatives. -/
noncomputable def fiveExample : SCF (Fin 5) where
  P A x := (fiveWeight A x : ℝ) / 60
  nonneg _ _ := by positivity
  eq_zero A x hx := by simp [fiveWeight, hx]
  sum_eq_one A hA := by
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_fiveWeight A hA]
    norm_num

omit [Fintype X] [DecidableEq X] in
/-- **Every further alternative needs a further axiom** (Strzalecki, p. 24), first step: for five
alternatives Regularity and Supermodularity together do not imply random utility. In the example
`q(0, {0, 1}) = 5/12 - 3/3 + 3/4 - 1/5 < 0`. -/
theorem claim_2_3_five : Regularity fiveExample ∧ Supermodularity fiveExample ∧
    bmPolynomial fiveExample.P 0 {0, 1} = -1 / 30 ∧ ¬ HasRU fiveExample := by
  have h1 : bmPolynomial fiveExample.P 0 {0, 1} = -1 / 30 := by
    have h2 : ∑ B : Finset (Fin 5) with {0, 1} ⊆ B,
        (-1 : ℤ) ^ (B \ {0, 1}).card * (fiveWeight B 0 : ℤ) = -2 := by decide +kernel
    have h3 : bmPolynomial fiveExample.P 0 {0, 1} = ((∑ B : Finset (Fin 5) with {0, 1} ⊆ B,
        (-1 : ℤ) ^ (B \ {0, 1}).card * (fiveWeight B 0 : ℤ) : ℤ) : ℝ) / 60 := by
      rw [bmPolynomial, Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun B _ => ?_
      simp only [fiveExample]
      push_cast
      ring
    rw [h3, h2]
    norm_num
  refine ⟨fun A B hAB x hx => ?_, fun A B x hx => ?_, h1, fun hu => ?_⟩
  · have := fiveWeight_regular A B hAB x hx
    exact div_le_div_of_nonneg_right (by exact_mod_cast this) (by norm_num)
  · have h2 : (fiveWeight A x : ℝ) + fiveWeight B x ≤
        fiveWeight (A ∪ B) x + fiveWeight (A ∩ B) x := by
      exact_mod_cast fiveWeight_supermodular A B x hx
    simp only [fiveExample]
    linarith
  · have h2 := theorem_2_9 hu {0, 1} 0 (by simp)
    rw [h1] at h2
    norm_num at h2

end Strzalecki.RandomUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Coherency, revealed stochastic preference, and the characterization of random utility

Strzalecki, *Stochastic Choice Theory*, Section 2.3 (pp. 25-26): Axiom 2.10 (ARSP), Axiom 2.11
(Coherency) and Theorem 2.12, that random utility, the Block-Marschak axiom, Coherency and ARSP are
equivalent on a finite set `X`, and that random utility, Coherency and ARSP are equivalent for data
on an arbitrary family `D` of menus.

The equivalences with the Block-Marschak axiom and with ARSP are results of Chambers and Echenique,
`theorem_7_2_I_III` and `remark_7_5`, used by import. Coherency is new here: the sufficiency proof
applies Farkas' lemma (`equation_7_8_7_9`), where the constant in the alternative is a bet on all
choices from one observed menu.

Data on a family `D` of menus are a `BudgetData X D`. Random utility for such data means, as in
Definition 1.8, a random utility function whose maximum probabilities are the data for all menus in
`D`; ties are then excluded only at the maximum over menus in `D`.
-/

namespace Strzalecki.RandomUtility

open MeasureTheory
open CE.StochasticChoice (StrictUtility BudgetData IsPreferenceDistribution Rationalizes)

universe u

variable {X : Type u}

/-! ### The two axioms -/

open Classical in
/-- The number `p_≽(x, A)`: one if the strict preference `o` chooses `x` from `A` and zero
otherwise. For given `o` this is the vector `p_≽` of the book, and for given `(x, A)` the vector
`p_{(x, A)}` (Strzalecki, p. 25). -/
noncomputable def choiceIndicator [Fintype X] (o : StrictUtility X) (A : Finset X) (x : X) : ℝ :=
  if ∀ y ∈ A, o y ≤ o x then 1 else 0

/-- **Axiom 2.10, the axiom of revealed stochastic preference (ARSP)** (Strzalecki, p. 25), for data
on the menus in `D`. This is the axiom of Chambers and Echenique. -/
abbrev ARSP [Fintype X] [DecidableEq X] (D : Set (Finset X)) (P : Finset X → X → ℝ) : Prop :=
  CE.StochasticChoice.RevealedStochasticPreference D P

/-- Axiom 2.10 as it is printed (Strzalecki, p. 25), with the numbers `p_≽(x, A)`. -/
theorem arsp_iff [Fintype X] [DecidableEq X] (D : Set (Finset X)) (P : Finset X → X → ℝ) :
    ARSP D P ↔ ∀ (k : ℕ) (x : Fin k → X) (A : Fin k → Finset X), (∀ i, A i ∈ D ∧ x i ∈ A i) →
      ∃ m, IsGreatest (Set.range fun o : StrictUtility X => ∑ i, choiceIndicator o (A i) (x i)) m ∧
        ∑ i, P (A i) (x i) ≤ m := by
  refine forall₃_congr fun k x A => forall_congr' fun _ => ?_
  have h : ∀ o : StrictUtility X, ∑ i, choiceIndicator o (A i) (x i) =
      ∑ i, if ∀ y ∈ A i, o y ≤ o (x i) then (1 : ℝ) else 0 := fun o =>
    Finset.sum_congr rfl fun i _ => by simp only [choiceIndicator]; congr
  simp only [h]
  have hg : IsGreatest (Set.range fun o : StrictUtility X =>
      ∑ i, if ∀ y ∈ A i, o y ≤ o (x i) then (1 : ℝ) else 0)
      (Finset.univ.sup' (Finset.univ_nonempty_iff.2 CE.StochasticChoice.strictUtility_nonempty)
        fun o : StrictUtility X => ∑ i, if ∀ y ∈ A i, o y ≤ o (x i) then (1 : ℝ) else 0) := by
    constructor
    · obtain ⟨o, -, ho⟩ := Finset.exists_mem_eq_sup'
        (Finset.univ_nonempty_iff.2 CE.StochasticChoice.strictUtility_nonempty)
        fun o : StrictUtility X => ∑ i, if ∀ y ∈ A i, o y ≤ o (x i) then (1 : ℝ) else 0
      exact ⟨o, ho.symm⟩
    · rintro _ ⟨o, rfl⟩
      exact Finset.le_sup' (fun o : StrictUtility X =>
        ∑ i, if ∀ y ∈ A i, o y ≤ o (x i) then (1 : ℝ) else 0) (Finset.mem_univ o)
  exact ⟨fun h => ⟨_, hg, h⟩, fun ⟨m, hm, hle⟩ => hle.trans (hm.unique hg).le⟩

/-- **Axiom 2.11, Coherency** (Strzalecki, p. 25; Clark), for data on the menus in `D`: for all
finite sequences of pairs `(xᵢ, Aᵢ)` with `xᵢ ∈ Aᵢ` and of real numbers `λᵢ`, if
`∑ λᵢ p_≽(xᵢ, Aᵢ) ≥ 0` for every strict preference, then `∑ λᵢ ρ(xᵢ, Aᵢ) ≥ 0`. -/
def Coherency [Fintype X] (D : Set (Finset X)) (P : Finset X → X → ℝ) : Prop :=
  ∀ (k : ℕ) (x : Fin k → X) (A : Fin k → Finset X) (l : Fin k → ℝ),
    (∀ i, A i ∈ D ∧ x i ∈ A i) →
      (∀ o : StrictUtility X, 0 ≤ ∑ i, l i * choiceIndicator o (A i) (x i)) →
        0 ≤ ∑ i, l i * P (A i) (x i)

/-- Coherency for a family of pairs indexed by any finite type. -/
theorem Coherency.of_fintype [Fintype X] {D : Set (Finset X)} {P : Finset X → X → ℝ}
    (h : Coherency D P) {ι : Type*} [Fintype ι] (x : ι → X) (A : ι → Finset X) (l : ι → ℝ)
    (hA : ∀ i, A i ∈ D ∧ x i ∈ A i)
    (hl : ∀ o : StrictUtility X, 0 ≤ ∑ i, l i * choiceIndicator o (A i) (x i)) :
    0 ≤ ∑ i, l i * P (A i) (x i) := by
  let e := (Fintype.equivFin ι).symm
  have h1 := h _ (fun i => x (e i)) (fun i => A (e i)) (fun i => l (e i)) (fun i => hA _)
    fun o => by
      rw [e.sum_comp fun i => l i * choiceIndicator o (A i) (x i)]
      exact hl o
  rwa [e.sum_comp fun i => l i * P (A i) (x i)] at h1

/-- **Coherency implies the Block-Marschak axiom** (Strzalecki, p. 25): take the pairs `(x, B)` with
`B ⊇ A` and the numbers `λ = (-1)^{|B \ A|}`. -/
theorem claim_2_3_coherency_blockMarschak [Fintype X] [DecidableEq X] {ρ : SCF X}
    (h : Coherency Set.univ ρ.P) : BlockMarschakAxiom ρ := by
  intro A x hx
  let ι := {B : Finset X // A ⊆ B}
  have hsum : ∀ f : Finset X → ℝ, ∑ B : ι, (-1) ^ (B.1 \ A).card * f B.1 =
      ∑ B with A ⊆ B, (-1) ^ (B \ A).card * f B := fun f =>
    (Finset.sum_subtype (Finset.univ.filter fun B => A ⊆ B) (by simp)
      fun B => (-1) ^ (B \ A).card * f B).symm
  have h1 := h.of_fintype (ι := ι) (fun _ => x) (fun B => B.1) (fun B => (-1) ^ (B.1 \ A).card)
    (fun B => ⟨trivial, B.2 hx⟩) fun o => ?_
  · rw [hsum fun B => ρ.P B x] at h1
    exact h1
  · rw [hsum fun B => choiceIndicator o B x]
    have h2 : ∀ B : Finset X, choiceIndicator o B x =
        ∑ C with B ⊆ C, if o ∈ starEvent C x then (1 : ℝ) else 0 := by
      intro B
      have h3 : ∀ C : Finset X, o ∈ starEvent C x ↔
          (CE.StochasticChoice.strictlyAbove o x)ᶜ = C := fun C => by
        rw [mem_starEvent]
        exact ⟨fun h => by rw [h, compl_compl], fun h => by rw [← h, compl_compl]⟩
      simp only [h3]
      rw [Finset.sum_ite_eq]
      have h4 : (∀ y ∈ B, o y ≤ o x) ↔ B ⊆ (CE.StochasticChoice.strictlyAbove o x)ᶜ := by
        rw [Finset.subset_compl_comm, ← CE.StochasticChoice.best_compl_iff, compl_compl]
      by_cases hp : ∀ y ∈ B, o y ≤ o x
      · rw [choiceIndicator, ite_eq_left hp, ite_eq_left (by simpa using h4.1 hp)]
      · rw [choiceIndicator, ite_eq_right hp, ite_eq_right (by simpa using fun h => hp (h4.2 h))]
    rw [← (claim_2_3_moebius _ _).1 h2 A]
    split_ifs <;> norm_num

/-! ### Random utility on a family of menus -/

/-- **Random utility for data on the menus in `D`** (Definition 1.8 with an arbitrary domain,
Strzalecki, p. 26): the data are the maximum probabilities of a random utility function. -/
def HasRUOn (D : Set (Finset X)) (P : Finset X → X → ℝ) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Q : Measure Ω) (U : Ω → X → ℝ), IsProbabilityMeasure Q ∧
    Measurable U ∧ ∀ A ∈ D, ∀ x ∈ A, P A x = Q.real (argmaxEvent U A x)

/-- Every utility function on a finite set is refined by a strict preference. -/
theorem exists_strictUtility_refining [Fintype X] (u : X → ℝ) :
    ∃ o : StrictUtility X, ∀ x y, u y < u x → o y < o x := by
  let f : X → ℝ ×ₗ Fin (Fintype.card X) := fun x => toLex (u x, Fintype.equivFin X x)
  have hf : Function.Injective f := fun x y h =>
    (Fintype.equivFin X).injective (congrArg (fun p => (ofLex p).2) h)
  obtain ⟨o, ho, -⟩ := CE.StochasticChoice.strictUtility_existsUnique_of_injective hf
  exact ⟨o, fun x y h => (ho y x).2 (Prod.Lex.toLex_lt_toLex.2 (Or.inl h))⟩

/-- If the maximum probabilities on `A` sum to one, then the maximizer is unique with probability
one. -/
theorem ae_unique_of_sum_eq_one {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {U : Ω → X → ℝ} (hU : Measurable U) {A : Finset X}
    (h : ∑ x ∈ A, Q.real (argmaxEvent U A x) = 1) :
    ∀ᵐ ω ∂Q, ∀ x ∈ A, ∀ y ∈ A, ω ∈ argmaxEvent U A x → ω ∈ argmaxEvent U A y → x = y := by
  classical
  have hA : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at h
  let f : Ω → ℝ := fun ω => ∑ x ∈ A, (argmaxEvent U A x).indicator 1 ω
  have hint : ∀ x, Integrable ((argmaxEvent U A x).indicator (1 : Ω → ℝ)) Q := fun x =>
    (integrable_const (1 : ℝ)).indicator (measurableSet_argmaxEvent hU A x)
  have hfi : Integrable f Q := integrable_finsetSum A fun x _ => hint x
  have hf1 : ∀ ω, 1 ≤ f ω := by
    intro ω
    obtain ⟨x, hx, hmax⟩ := A.exists_max_image (U ω) hA
    have h1 : (argmaxEvent U A x).indicator (1 : Ω → ℝ) ω = 1 := 
      Set.indicator_of_mem (show ω ∈ argmaxEvent U A x from hmax) _
    rw [← h1]
    exact Finset.single_le_sum (f := fun x => (argmaxEvent U A x).indicator (1 : Ω → ℝ) ω)
      (fun y _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω) hx
  have hf2 : ∫ ω, f ω ∂Q = 1 := by
    rw [← h, integral_finsetSum A fun x _ => hint x]
    exact Finset.sum_congr rfl fun x _ =>
      integral_indicator_one (measurableSet_argmaxEvent hU A x)
  have h2 : ∫ ω, (f ω - 1) ∂Q = 0 := by
    rw [integral_sub hfi (integrable_const 1), hf2]
    simp
  have h3 := (integral_eq_zero_iff_of_nonneg (fun ω => sub_nonneg.2 (hf1 ω))
    (hfi.sub (integrable_const 1))).1 h2
  filter_upwards [h3] with ω hω x hx y hy hxω hyω
  by_contra hne
  have h4 : f ω = 1 := sub_eq_zero.1 hω
  have h5 : ∑ z ∈ ({x, y} : Finset X), (argmaxEvent U A z).indicator (1 : Ω → ℝ) ω ≤ f ω :=
    Finset.sum_le_sum_of_subset_of_nonneg (by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hx
      · exact Finset.mem_singleton.1 hz ▸ hy)
      fun z _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  rw [Finset.sum_pair hne, Set.indicator_of_mem hxω, Set.indicator_of_mem hyω, h4] at h5
  norm_num at h5

/-- **Random utility implies Coherency**, for data on an arbitrary family of menus. -/
theorem HasRUOn.coherency [Fintype X] {D : Set (Finset X)} (d : BudgetData X D)
    (h : HasRUOn D d.P) : Coherency D d.P := by
  classical
  obtain ⟨Ω, m, Q, U, hQ, hU, h⟩ := h
  intro k x A l hA hl
  have hu : ∀ᵐ ω ∂Q, ∀ i, ∀ x' ∈ A i, ∀ y ∈ A i,
      ω ∈ argmaxEvent U (A i) x' → ω ∈ argmaxEvent U (A i) y → x' = y := by
    refine ae_all_iff.2 fun i => ae_unique_of_sum_eq_one hU ?_
    rw [← d.sum_eq_one (A i) (hA i).1 ⟨x i, (hA i).2⟩]
    exact Finset.sum_congr rfl fun y hy => (h (A i) (hA i).1 y hy).symm
  have hint : ∀ i, Integrable
      (fun ω => l i * (argmaxEvent U (A i) (x i)).indicator (1 : Ω → ℝ) ω) Q := fun i =>
    ((integrable_const (1 : ℝ)).indicator (measurableSet_argmaxEvent hU _ _)).const_mul _
  have h1 : ∑ i, l i * d.P (A i) (x i) =
      ∫ ω, ∑ i, l i * (argmaxEvent U (A i) (x i)).indicator (1 : Ω → ℝ) ω ∂Q := by
    rw [integral_finsetSum _ fun i _ => hint i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_indicator_one (measurableSet_argmaxEvent hU _ _),
      h (A i) (hA i).1 _ (hA i).2]
  rw [h1]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hu] with ω hω
  obtain ⟨o, ho⟩ := exists_strictUtility_refining (U ω)
  refine (hl o).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  congr 1
  obtain ⟨z, hz, hmax⟩ := (A i).exists_max_image (U ω) ⟨x i, (hA i).2⟩
  by_cases hp : ω ∈ argmaxEvent U (A i) (x i)
  · rw [Set.indicator_of_mem hp, choiceIndicator, ite_eq_left]
    · rfl
    · intro y hy
      by_contra hlt
      have h2 : ¬ U ω y < U ω (x i) := fun h3 => hlt (ho _ _ h3).le
      have h3 : ω ∈ argmaxEvent U (A i) y := fun w hw => (hp w hw).trans (not_lt.1 h2)
      exact hlt (hω i _ (hA i).2 y hy hp h3 ▸ le_rfl)
  · rw [Set.indicator_of_notMem hp, choiceIndicator, ite_eq_right]
    intro h2
    have h3 : U ω (x i) < U ω z := by
      by_contra h4
      exact hp fun w hw => (hmax w hw).trans (not_lt.1 h4)
    exact absurd (h2 z hz) (not_le.2 (ho _ _ h3))

/-- **Coherency implies random utility**, for data on an arbitrary family of menus: Farkas'
lemma. -/
theorem Coherency.rationalizable [Fintype X] [DecidableEq X] {D : Set (Finset X)}
    {d : BudgetData X D} (h : Coherency D d.P) : d.Rationalizable := by
  classical
  by_contra hn
  obtain ⟨η, θ, h1, h2⟩ := (CE.StochasticChoice.equation_7_8_7_9 d).1 hn
  by_cases hD : ∃ A₀ ∈ D, A₀.Nonempty
  · obtain ⟨A₀, hA₀, hne⟩ := hD
    let ι := {r : Finset X × X // r.1 ∈ D ∧ r.2 ∈ r.1}
    have key : ∀ f : Finset X × X → ℝ, (∀ r, ¬ (r.1 ∈ D ∧ r.2 ∈ r.1) → f r = 0) →
        (∑ x ∈ A₀, f (A₀, x) = 1) →
        ∑ r : ι, -(η r.1 + if r.1.1 = A₀ then θ else 0) * f r.1 = -(∑ r, η r * f r + θ) := by
      intro f hf hs
      have h3 : ∑ r : ι, -(η r.1 + if r.1.1 = A₀ then θ else 0) * f r.1 =
          ∑ r : Finset X × X, -(η r + if r.1 = A₀ then θ else 0) * f r := by
        rw [← Finset.sum_subtype (Finset.univ.filter fun r : Finset X × X => r.1 ∈ D ∧ r.2 ∈ r.1)
          (by simp) fun r => -(η r + if r.1 = A₀ then θ else 0) * f r]
        refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
        rw [hf r (by simpa using hr), mul_zero]
      have h4 : ∑ r : Finset X × X, (if r.1 = A₀ then θ else 0) * f r = θ := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single A₀]
        · simp only [ite_true]
          rw [← Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ A₀), hs, mul_one]
          exact fun x _ hx => hf _ fun h => hx h.2
        · intro A _ hA
          simp [hA]
        · simp
      rw [h3]
      simp only [neg_mul, add_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib]
      rw [h4]
    have h3 := h.of_fintype (ι := ι) (fun r => r.1.2) (fun r => r.1.1)
      (fun r => -(η r.1 + if r.1.1 = A₀ then θ else 0)) (fun r => r.2) fun o => ?_
    · have h4 := key (CE.StochasticChoice.choiceVector D d.P)
        (fun r hr => ite_eq_right hr) (by
          rw [← d.sum_eq_one A₀ hA₀ hne]
          exact Finset.sum_congr rfl fun x hx => ite_eq_left ⟨hA₀, hx⟩)
      have h5 : ∑ r : ι, -(η r.1 + if r.1.1 = A₀ then θ else 0) * d.P r.1.1 r.1.2 =
          ∑ r : ι, -(η r.1 + if r.1.1 = A₀ then θ else 0) *
            CE.StochasticChoice.choiceVector D d.P r.1 :=
        Finset.sum_congr rfl fun r _ => by
          rw [CE.StochasticChoice.choiceVector, ite_eq_left r.2]
      rw [h5, h4] at h3
      linarith
    · have h4 := key (fun r => CE.StochasticChoice.choiceMatrix D r o)
        (fun r hr => ite_eq_right fun h => hr h.1) (by
          rw [← CE.StochasticChoice.sum_best_indicator o hne]
          refine Finset.sum_congr rfl fun x hx => ?_
          simp only [CE.StochasticChoice.choiceMatrix, hA₀, hx, true_and])
      have h5 : ∑ r : ι, -(η r.1 + if r.1.1 = A₀ then θ else 0) *
          choiceIndicator o r.1.1 r.1.2 =
          ∑ r : ι, -(η r.1 + if r.1.1 = A₀ then θ else 0) *
            CE.StochasticChoice.choiceMatrix D r.1 o :=
        Finset.sum_congr rfl fun r _ => by
          simp only [CE.StochasticChoice.choiceMatrix, choiceIndicator, r.2, true_and]
          congr!
      rw [h5, h4]
      linarith [h1 o]
  · refine hn ⟨_, CE.StochasticChoice.uniform_isPreferenceDistribution, fun A hA x hx => ?_⟩
    exact absurd ⟨A, hA, x, hx⟩ hD

/-- Data on a family of menus are rationalizable iff they are the restriction of a random utility
stochastic choice function on all menus. -/
theorem rationalizable_iff_extension [Fintype X] [DecidableEq X] {D : Set (Finset X)}
    (d : BudgetData X D) :
    d.Rationalizable ↔ ∃ ρ : SCF X, HasRU ρ ∧ ∀ A ∈ D, ∀ x ∈ A, d.P A x = ρ.P A x := by
  constructor
  · rintro ⟨μ, hμ, h⟩
    have h1 := CE.StochasticChoice.inducedSystem_rationalizes μ hμ
    exact ⟨CE.StochasticChoice.inducedSystem μ hμ, (hasPreferenceRep_iff_hasRU _).1 ⟨μ, h1⟩,
      fun A hA x hx => (h A hA x hx).trans (h1.2 A trivial x hx).symm⟩
  · rintro ⟨ρ, hρ, h⟩
    obtain ⟨μ, hμ, h1⟩ := (hasPreferenceRep_iff_hasRU ρ).2 hρ
    exact ⟨μ, hμ, fun A hA x hx => (h A hA x hx).trans (h1 A trivial x hx)⟩

/-- A random utility stochastic choice function gives random utility for its restriction. -/
theorem HasRU.hasRUOn {ρ : SCF X} (h : HasRU ρ) {D : Set (Finset X)} {P : Finset X → X → ℝ}
    (hP : ∀ A ∈ D, ∀ x ∈ A, P A x = ρ.P A x) : HasRUOn D P := by
  obtain ⟨Ω, m, Q, U, h⟩ := h
  exact ⟨Ω, m, Q, U, h.isProb, h.measurable,
    fun A hA x hx => (hP A hA x hx).trans (h.prob_eq A x hx)⟩

/-! ### Theorem 2.12 -/

/-- **Theorem 2.12, (i), (iii) and (iv) on an arbitrary domain** (Strzalecki, p. 26; Clark, McFadden
and Richter). For choice probabilities on an arbitrary family `D` of menus of a finite set `X` the
following are equivalent: random utility; a distribution over strict preferences; a random utility
stochastic choice function on all menus that extends the data; Coherency; ARSP. -/
theorem theorem_2_12_domain [Fintype X] [DecidableEq X] {D : Set (Finset X)}
    (d : BudgetData X D) :
    List.TFAE [HasRUOn D d.P, d.Rationalizable,
      ∃ ρ : SCF X, HasRU ρ ∧ ∀ A ∈ D, ∀ x ∈ A, d.P A x = ρ.P A x,
      Coherency D d.P, ARSP D d.P] := by
  tfae_have 2 ↔ 3 := rationalizable_iff_extension d
  tfae_have 3 → 1 := fun ⟨_, h1, h2⟩ => h1.hasRUOn h2
  tfae_have 1 → 4 := HasRUOn.coherency d
  tfae_have 4 → 2 := Coherency.rationalizable
  tfae_have 2 ↔ 5 := CE.StochasticChoice.remark_7_5 d
  tfae_finish

/-- For an SCF on all menus `HasRUOn` is `HasRU`. -/
theorem hasRUOn_univ [Finite X] (ρ : SCF X) : HasRUOn Set.univ ρ.P ↔ HasRU ρ :=
  ⟨fun ⟨Ω, m, Q, U, h1, h2, h3⟩ => ⟨Ω, m, Q, U, h1, h2, fun A x hx => h3 A trivial x hx⟩,
    fun h => h.hasRUOn fun _ _ _ _ => rfl⟩

/-- **Theorem 2.12** (Strzalecki, p. 26). For a stochastic choice function `ρ` on a finite set `X`
the following are equivalent: (i) `ρ ∼ RU`; (ii) the Block-Marschak axiom; (iii) Coherency; (iv)
ARSP. -/
theorem theorem_2_12 [Fintype X] [DecidableEq X] (ρ : SCF X) :
    List.TFAE [HasRU ρ, BlockMarschakAxiom ρ, Coherency Set.univ ρ.P, ARSP Set.univ ρ.P] := by
  have h := theorem_2_12_domain (ρ.restrict Set.univ)
  tfae_have 1 ↔ 2 := (blockMarschakAxiom_iff_hasRU ρ).symm
  tfae_have 1 ↔ 3 := (hasRUOn_univ ρ).symm.trans (h.out 1 4)
  tfae_have 1 ↔ 4 := (hasRUOn_univ ρ).symm.trans (h.out 1 5)
  tfae_finish

/-- **Data on an incomplete domain**: the hypotheses of `theorem_2_12_domain` hold for the cycle
where `0` is chosen from `{0, 1}`, `1` from `{1, 2}` and `2` from `{0, 2}` with probability `t`; for
`t = 1/2` it is random utility and for `t = 1` it is not. -/
theorem theorem_2_12_domain_instance (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ d : BudgetData (Fin 3) {{0, 1}, {1, 2}, {0, 2}},
      d.P {0, 1} 0 = t ∧ d.P {1, 2} 1 = t ∧ d.P {0, 2} 2 = t ∧
        (t = 1 / 2 → HasRUOn {{0, 1}, {1, 2}, {0, 2}} d.P) ∧
        (t = 1 → ¬ HasRUOn {{0, 1}, {1, 2}, {0, 2}} d.P) := by
  let r : Finset (Fin 3) → Fin 3 → ℝ := fun A x =>
    if (A = {0, 1} ∧ x = 0) ∨ (A = {1, 2} ∧ x = 1) ∨ (A = {0, 2} ∧ x = 2) then t else 1 - t
  have e1 : r {0, 1} 0 = t := ite_eq_left (by decide)
  have e2 : r {0, 1} 1 = 1 - t := ite_eq_right (by decide)
  have e3 : r {1, 2} 1 = t := ite_eq_left (by decide)
  have e4 : r {1, 2} 2 = 1 - t := ite_eq_right (by decide)
  have e5 : r {0, 2} 2 = t := ite_eq_left (by decide)
  have e6 : r {0, 2} 0 = 1 - t := ite_eq_right (by decide)
  let d : BudgetData (Fin 3) {{0, 1}, {1, 2}, {0, 2}} :=
    { P := r
      nonneg := fun A _ x _ => by
        simp only [r]
        split_ifs <;> linarith
      sum_eq_one := by
        rintro A (rfl | rfl | rfl) -
        · rw [Finset.sum_pair (by decide), e1, e2]
          ring
        · rw [Finset.sum_pair (by decide), e3, e4]
          ring
        · rw [Finset.sum_pair (by decide), e6, e5]
          ring }
  refine ⟨d, e1, e3, e5, fun ht => ?_, fun ht hu => ?_⟩
  · refine ((theorem_2_12_domain d).out 1 5).2 ((theorem_2_12_domain d).out 2 5 |>.1 ?_)
    refine ⟨mixPreference (fun _ : Fin 2 => 1 / 2) ![Equiv.refl _, Equiv.swap 0 2],
      isPreferenceDistribution_mixPreference (fun _ => by norm_num) (by norm_num) _, ?_⟩
    have h2 : ∀ A ∈ ({{0, 1}, {1, 2}, {0, 2}} : Set (Finset (Fin 3))), ∀ x ∈ A,
        r A x = 1 / 2 := by
      intro A _ x _
      simp only [r, ht]
      split_ifs <;> norm_num
    intro A hA x hx
    refine (h2 A hA x hx).trans ?_
    rw [sum_mixPreference, Finset.sum_const]
    have h3 : ∀ A ∈ ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 3))), ∀ x ∈ A,
        (Finset.univ.filter fun i : Fin 2 => ∀ y ∈ A,
          (![Equiv.refl _, Equiv.swap 0 2] : Fin 2 → Equiv.Perm (Fin 3)) i y ≤
            (![Equiv.refl _, Equiv.swap 0 2] : Fin 2 → Equiv.Perm (Fin 3)) i x).card = 1 := by
      decide
    have h4 := h3 A (by simpa using hA) x hx
    refine Eq.trans ?_ (congrArg (fun n : ℕ => n • (1 / 2 : ℝ)) (Eq.trans ?_ h4)).symm
    · norm_num
    · congr!
  · have h2 : ARSP _ d.P := ((theorem_2_12_domain d).out 1 5).1 hu
    obtain ⟨o, ho⟩ := h2.exists_preference (ι := Fin 3) ![0, 1, 2] ![{0, 1}, {1, 2}, {0, 2}]
      fun i => by fin_cases i <;> simp
    have h3 : ∀ o : StrictUtility (Fin 3), ¬ ((∀ y ∈ ({0, 1} : Finset (Fin 3)), o y ≤ o 0) ∧
        (∀ y ∈ ({1, 2} : Finset (Fin 3)), o y ≤ o 1) ∧
        ∀ y ∈ ({0, 2} : Finset (Fin 3)), o y ≤ o 2) := by decide
    have h4 : d.P {0, 1} 0 + d.P {1, 2} 1 + d.P {0, 2} 2 ≤
        (if ∀ y ∈ ({0, 1} : Finset (Fin 3)), o y ≤ o 0 then (1 : ℝ) else 0) +
          (if ∀ y ∈ ({1, 2} : Finset (Fin 3)), o y ≤ o 1 then (1 : ℝ) else 0) +
          (if ∀ y ∈ ({0, 2} : Finset (Fin 3)), o y ≤ o 2 then (1 : ℝ) else 0) := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at ho
      convert ho <;> rfl
    have h5 : d.P {0, 1} 0 + d.P {1, 2} 1 + d.P {0, 2} 2 = 3 := by
      have h6 : d.P {0, 1} 0 + d.P {1, 2} 1 + d.P {0, 2} 2 = t + t + t := by
        rw [← e1.trans rfl]
        exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (e3.trans e1.symm)) (e5.trans e1.symm)
      rw [h6, ht]
      norm_num
    rw [h5] at h4
    by_cases p1 : ∀ y ∈ ({0, 1} : Finset (Fin 3)), o y ≤ o 0
    · by_cases p2 : ∀ y ∈ ({1, 2} : Finset (Fin 3)), o y ≤ o 1
      · by_cases p3 : ∀ y ∈ ({0, 2} : Finset (Fin 3)), o y ≤ o 2
        · exact h3 o ⟨p1, p2, p3⟩
        · rw [ite_eq_left p1, ite_eq_left p2, ite_eq_right p3] at h4
          norm_num at h4
      · rw [ite_eq_left p1, ite_eq_right p2] at h4
        split_ifs at h4 <;> norm_num at h4
    · rw [ite_eq_right p1] at h4
      split_ifs at h4 <;> norm_num at h4

/-! ### ARSP as a convex hull -/

/-- The pairs of a menu in `D` and one of its elements. -/
abbrev ItemMenu (D : Set (Finset X)) := {r : Finset X × X // r.1 ∈ D ∧ r.2 ∈ r.1}

/-- **Random utility means that `ρ` is in the convex hull of the vectors `p_≽`** (Strzalecki, p. 25;
Stoye), for data on an arbitrary family of menus. -/
theorem claim_2_3_convex_hull [Fintype X] {D : Set (Finset X)}
    (d : BudgetData X D) : HasRUOn D d.P ↔ (fun r : ItemMenu D => d.P r.1.1 r.1.2) ∈
      convexHull ℝ (Set.range fun (o : StrictUtility X) (r : ItemMenu D) =>
        choiceIndicator o r.1.1 r.1.2) := by
  classical
  refine ((theorem_2_12_domain d).out 1 2 : HasRUOn D d.P ↔ d.Rationalizable).trans ?_
  have key : ∀ μ : StrictUtility X → ℝ, IsPreferenceDistribution μ →
      (Rationalizes D d.P μ ↔ (fun r : ItemMenu D => d.P r.1.1 r.1.2) =
        ∑ o, μ o • fun r : ItemMenu D => choiceIndicator o r.1.1 r.1.2) := by
    intro μ hμ
    rw [CE.StochasticChoice.rationalizes_iff_indicator]
    simp only [hμ, true_and]
    constructor
    · intro h
      funext r
      rw [h r.1.1 r.2.1 r.1.2 r.2.2, Finset.sum_apply]
      refine Finset.sum_congr rfl fun o _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, choiceIndicator]
    · intro h A hA x hx
      have h1 := congrFun h ⟨(A, x), hA, hx⟩
      rw [Finset.sum_apply] at h1
      refine h1.trans (Finset.sum_congr rfl fun o _ => ?_)
      simp only [Pi.smul_apply, smul_eq_mul, choiceIndicator]
  constructor
  · rintro ⟨μ, hμ⟩
    rw [(key μ hμ.1).1 hμ]
    exact (convex_convexHull ℝ _).sum_mem (fun o _ => hμ.1.1 o) hμ.1.2
      fun o _ => subset_convexHull ℝ _ ⟨o, rfl⟩
  · intro h
    obtain ⟨μ, h0, h1, h2⟩ : ∃ μ : StrictUtility X → ℝ, (∀ o, 0 ≤ μ o) ∧ ∑ o, μ o = 1 ∧
        ∑ o, μ o • (fun r : ItemMenu D => choiceIndicator o r.1.1 r.1.2) =
          fun r : ItemMenu D => d.P r.1.1 r.1.2 := by
      refine convexHull_min (t := {v | ∃ μ : StrictUtility X → ℝ, (∀ o, 0 ≤ μ o) ∧
        ∑ o, μ o = 1 ∧ ∑ o, μ o • (fun r : ItemMenu D => choiceIndicator o r.1.1 r.1.2) = v})
        ?_ ?_ h
      · rintro _ ⟨o, rfl⟩
        refine ⟨fun τ => if τ = o then 1 else 0, fun τ => ?_, by simp, by simp⟩
        dsimp only
        split_ifs <;> norm_num
      · rintro _ ⟨μ, h0, h1, rfl⟩ _ ⟨ν, k0, k1, rfl⟩ a b ha hb hab
        refine ⟨fun o => a * μ o + b * ν o, fun o => add_nonneg (mul_nonneg ha (h0 o))
          (mul_nonneg hb (k0 o)), ?_, ?_⟩
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, k1, mul_one,
            mul_one, hab]
        · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
    exact ⟨μ, (key μ ⟨h0, h1⟩).2 h2.symm⟩

/-- **It is enough to check natural numbers** (Strzalecki, p. 25): `ρ` is random utility iff
`⟨ρ, λ⟩ ≤ max_≽ ⟨p_≽, λ⟩` for all vectors `λ` of natural numbers. -/
theorem claim_2_3_natural_weights [Fintype X] {D : Set (Finset X)}
    [Fintype (ItemMenu D)] (d : BudgetData X D) :
    HasRUOn D d.P ↔ ∀ l : ItemMenu D → ℕ, ∃ m,
      IsGreatest (Set.range fun o : StrictUtility X =>
        ∑ r, choiceIndicator o r.1.1 r.1.2 * (l r : ℝ)) m ∧
        ∑ r : ItemMenu D, d.P r.1.1 r.1.2 * (l r : ℝ) ≤ m := by
  classical
  constructor
  · intro h l
    let c : StrictUtility X → ℝ := fun o => ∑ r, choiceIndicator o r.1.1 r.1.2 * (l r : ℝ)
    have : Nonempty (StrictUtility X) := CE.StochasticChoice.strictUtility_nonempty
    obtain ⟨o₀, h₀⟩ := Finite.exists_max c
    refine ⟨c o₀, ⟨⟨o₀, rfl⟩, by rintro _ ⟨o, rfl⟩; exact h₀ o⟩, ?_⟩
    have h1 := (claim_2_3_convex_hull d).1 h
    have h2 : convexHull ℝ (Set.range fun (o : StrictUtility X) (r : ItemMenu D) =>
        choiceIndicator o r.1.1 r.1.2) ⊆ {v | ∑ r, v r * (l r : ℝ) ≤ c o₀} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨o, rfl⟩
        exact h₀ o
      · intro v hv w hw a b ha hb hab
        simp only [Set.mem_ofPred_eq] at hv hw ⊢
        have h3 : ∑ r, (a • v + b • w) r * (l r : ℝ) =
            a * ∑ r, v r * (l r : ℝ) + b * ∑ r, w r * (l r : ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [h3]
        calc _ ≤ a * c o₀ + b * c o₀ := add_le_add (mul_le_mul_of_nonneg_left hv ha)
              (mul_le_mul_of_nonneg_left hw hb)
          _ = c o₀ := by rw [← add_mul, hab, one_mul]
    exact h2 h1
  · intro h
    refine ((theorem_2_12_domain d).out 1 2).2 ?_
    by_contra hn
    obtain ⟨η, hη⟩ := (CE.StochasticChoice.equation_7_8_7_9 d).1 hn
    obtain ⟨m, hm⟩ := CE.StochasticChoice.claim_7_1_natural_weights d
      ((CE.StochasticChoice.equation_7_10 D d.P η).1 hη)
    obtain ⟨_, ⟨⟨o, rfl⟩, -⟩, hle⟩ := h fun r => m r.1
    refine absurd hle (not_le.2 ?_)
    have h3 : ∀ f : Finset X × X → ℝ, (∀ r, ¬ (r.1 ∈ D ∧ r.2 ∈ r.1) → f r = 0) →
        ∑ r : ItemMenu D, f r.1 * (m r.1 : ℝ) = ∑ r, (m r : ℝ) * f r := by
      intro f hf
      rw [← Finset.sum_subtype (Finset.univ.filter fun r : Finset X × X => r.1 ∈ D ∧ r.2 ∈ r.1)
        (by simp) fun r => f r * (m r : ℝ)]
      rw [Finset.sum_subset (Finset.subset_univ _) fun r _ hr => by
        rw [hf r (by simpa using hr), zero_mul]]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    have h4 := h3 (CE.StochasticChoice.choiceVector D d.P) fun r hr => ite_eq_right hr
    have h5 := h3 (fun r => CE.StochasticChoice.choiceMatrix D r o)
      fun r hr => ite_eq_right fun h => hr h.1
    have h6 : ∑ r : ItemMenu D, d.P r.1.1 r.1.2 * (m r.1 : ℝ) =
        ∑ r : ItemMenu D, CE.StochasticChoice.choiceVector D d.P r.1 * (m r.1 : ℝ) :=
      Finset.sum_congr rfl fun r _ => by rw [CE.StochasticChoice.choiceVector, ite_eq_left r.2]
    have h7 : ∑ r : ItemMenu D, choiceIndicator o r.1.1 r.1.2 * (m r.1 : ℝ) =
        ∑ r : ItemMenu D, CE.StochasticChoice.choiceMatrix D r.1 o * (m r.1 : ℝ) :=
      Finset.sum_congr rfl fun r _ => by
        simp only [CE.StochasticChoice.choiceMatrix, choiceIndicator, r.2, true_and]
    refine (h7.trans h5).trans_lt ?_
    rw [h6, h4]
    exact hm o

end Strzalecki.RandomUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The support function criterion for convex hulls

Strzalecki, *Stochastic Choice Theory*, p. 25: a point `r` is in the convex hull of `Q ⊆ ℝⁿ` iff
`⟨r, λ⟩ ≤ max_{p ∈ Q} ⟨p, λ⟩` for all `λ`. The book says this for any set `Q`. It is true for a
nonempty compact set, in particular for the finite set to which the book applies it, and false in
general, with a maximum and with a supremum. That vectors `λ` of natural numbers are enough is a
property of the vectors `p_≽` (`claim_2_3_natural_weights`) and not of all finite sets.
-/

namespace Strzalecki.RandomUtility

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- The convex hull of a compact set in `ℝⁿ` is compact (by Carathéodory's theorem). -/
theorem isCompact_convexHull_pi [Finite ι] {Q : Set (ι → ℝ)} (hQ : IsCompact Q) :
    IsCompact (convexHull ℝ Q) := by
  have := Fintype.ofFinite ι
  rcases Q.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · simp
  let N := Fintype.card ι + 1
  let F : (Fin N → ℝ) × (Fin N → ι → ℝ) → ι → ℝ := fun p => ∑ i, p.1 i • p.2 i
  have hF : Continuous F := by fun_prop
  let S : Set (Fin N → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hS : IsCompact S := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin N → ℝ)) (b := 1)) ?_ ?_
    · have h1 : S = (⋂ i, {w | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by
        ext w
        simp [S]
      rw [h1]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    · intro w hw
      refine ⟨hw.1, fun i => ?_⟩
      change w i ≤ 1
      rw [← hw.2]
      exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
  have hK : IsCompact (S ×ˢ Set.univ.pi fun _ : Fin N => Q) :=
    hS.prod (isCompact_univ_pi fun _ => hQ)
  have h : convexHull ℝ Q = F '' (S ×ˢ Set.univ.pi fun _ : Fin N => Q) := by
    refine Set.Subset.antisymm (fun x hx => ?_) ?_
    · obtain ⟨κ, _, z, w, hz, hind, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card κ ≤ Fintype.card (Fin N) := by
        rw [Fintype.card_fin]
        refine hind.card_le_finrank_succ.trans (Nat.add_le_add_right ?_ 1)
        exact (Submodule.finrank_le _).trans (by simp)
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
      have hout : ∀ i ∉ Set.range e, Function.extend e w 0 i = 0 := fun i hi =>
        Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hi ⟨a, ha⟩
      refine ⟨(Function.extend e w 0, Function.extend e z fun _ => q), ⟨⟨fun i => ?_, ?_⟩,
        fun i _ => ?_⟩, ?_⟩
      · by_cases hi : i ∈ Set.range e
        · obtain ⟨a, rfl⟩ := hi
          exact (hw a).le.trans_eq (e.injective.extend_apply w 0 a).symm
        · exact (hout i hi).ge
      · rw [← hw1]
        exact (Fintype.sum_of_injective e e.injective w _ hout
          fun a => (e.injective.extend_apply w 0 a).symm).symm
      · by_cases hi : i ∈ Set.range e
        · obtain ⟨a, rfl⟩ := hi
          change Function.extend e z (fun _ => q) (e a) ∈ Q
          rw [e.injective.extend_apply]
          exact hz ⟨a, rfl⟩
        · change Function.extend e z (fun _ => q) i ∈ Q
          rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hi ⟨a, ha⟩]
          exact hq
      · rw [← hsum]
        refine (Fintype.sum_of_injective e e.injective (fun a => w a • z a) _ (fun i hi => ?_)
          fun a => ?_).symm
        · simp only [hout i hi, zero_smul]
        · simp only [e.injective.extend_apply]
    · rintro _ ⟨⟨w, z⟩, ⟨⟨h0, h1⟩, hz⟩, rfl⟩
      exact (convex_convexHull ℝ Q).sum_mem (fun i _ => h0 i) h1
        fun i _ => subset_convexHull ℝ Q (hz i trivial)
  rw [h]
  exact hK.image hF

/-- **The criterion for convex hulls** (Strzalecki, p. 25), for a nonempty compact set `Q ⊆ ℝⁿ`:
`r` is in the convex hull of `Q` iff `⟨r, λ⟩ ≤ max_{p ∈ Q} ⟨p, λ⟩` for all `λ ∈ ℝⁿ`. -/
theorem claim_2_3_hull_criterion {Q : Set (ι → ℝ)} (hQ : IsCompact Q) (hne : Q.Nonempty)
    (r : ι → ℝ) : r ∈ convexHull ℝ Q ↔ ∀ l : ι → ℝ, ∃ m,
      IsGreatest ((fun p => ∑ i, p i * l i) '' Q) m ∧ ∑ i, r i * l i ≤ m := by
  classical
  constructor
  · intro hr l
    obtain ⟨p, hp, hmax⟩ := hQ.exists_isMaxOn hne
      (f := fun p : ι → ℝ => ∑ i, p i * l i) (by fun_prop)
    refine ⟨_, ⟨⟨p, hp, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact hmax hq⟩, ?_⟩
    have h : convexHull ℝ Q ⊆ {v | ∑ i, v i * l i ≤ ∑ i, p i * l i} := by
      refine convexHull_min (fun q hq => hmax hq) fun v hv w hw a b ha hb hab => ?_
      simp only [Set.mem_ofPred_eq] at hv hw ⊢
      have h3 : ∑ i, (a • v + b • w) i * l i = a * ∑ i, v i * l i + b * ∑ i, w i * l i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [h3]
      calc _ ≤ a * ∑ i, p i * l i + b * ∑ i, p i * l i :=
            add_le_add (mul_le_mul_of_nonneg_left hv ha) (mul_le_mul_of_nonneg_left hw hb)
        _ = _ := by rw [← add_mul, hab, one_mul]
    exact h hr
  · intro h
    by_contra hr
    obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ Q)
      (isCompact_convexHull_pi hQ).isClosed hr
    have hl : ∀ v : ι → ℝ, f v = ∑ i, v i * f (Pi.single i 1) := by
      intro v
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (Pi.single i (v i) : ι → ℝ) = v i • Pi.single i 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [h1, map_smul, smul_eq_mul]
    obtain ⟨m, ⟨⟨p, hp, hpm⟩, -⟩, hle⟩ := h fun i => f (Pi.single i 1)
    have h1 := hf p (subset_convexHull ℝ Q hp)
    simp only at hpm
    rw [hl] at h1 hu
    linarith

/-- **The criterion for a finite set**, the case that the book uses (Strzalecki, p. 25). -/
theorem claim_2_3_hull_criterion_finite {Q : Set (ι → ℝ)} (hQ : Q.Finite) (hne : Q.Nonempty)
    (r : ι → ℝ) : r ∈ convexHull ℝ Q ↔ ∀ l : ι → ℝ, ∃ m,
      IsGreatest ((fun p => ∑ i, p i * l i) '' Q) m ∧ ∑ i, r i * l i ≤ m :=
  claim_2_3_hull_criterion hQ.isCompact hne r

/-- **The criterion is false for "any set of points"** (Strzalecki, p. 25). For the open interval
`Q = (0, 1)` in `ℝ¹` the point `1/2` is in the convex hull, but the maximum does not exist for
`λ = 1`; and with the supremum in place of the maximum the point `1` satisfies all inequalities,
but it is not in the convex hull. -/
theorem claim_2_3_hull_criterion_printed_false : ∃ Q : Set (Fin 1 → ℝ), Q.Nonempty ∧
    (∃ r ∈ convexHull ℝ Q, ∃ l : Fin 1 → ℝ,
      ¬ ∃ m, IsGreatest ((fun p => ∑ i, p i * l i) '' Q) m) ∧
    ∃ r ∉ convexHull ℝ Q, ∀ l : Fin 1 → ℝ,
      BddAbove ((fun p => ∑ i, p i * l i) '' Q) ∧
        ∑ i, r i * l i ≤ sSup ((fun p => ∑ i, p i * l i) '' Q) := by
  let Q : Set (Fin 1 → ℝ) := {v | 0 < v 0 ∧ v 0 < 1}
  have hconv : Convex ℝ Q := by
    intro v hv w hw a b ha hb hab
    have h1 : (a • v + b • w) 0 = a * v 0 + b * w 0 := rfl
    change 0 < (a • v + b • w) 0 ∧ (a • v + b • w) 0 < 1
    rw [h1]
    obtain ⟨hv0, hv1⟩ := hv
    obtain ⟨hw0, hw1⟩ := hw
    have hb' : b = 1 - a := by linarith
    subst hb'
    rcases ha.eq_or_lt with rfl | ha'
    · constructor <;> linarith
    · constructor <;> nlinarith [mul_pos ha' hv0, mul_pos ha' (sub_pos.2 hv1),
        mul_nonneg hb hw0.le, mul_nonneg hb (sub_pos.2 hw1).le]
  have hmem : ∀ t : ℝ, 0 < t → t < 1 → (fun _ => t : Fin 1 → ℝ) ∈ Q := fun t h0 h1 => ⟨h0, h1⟩
  refine ⟨Q, ⟨_, hmem (1 / 2) (by norm_num) (by norm_num)⟩, ⟨fun _ => 1 / 2, subset_convexHull ℝ Q
    (hmem _ (by norm_num) (by norm_num)), fun _ => 1, ?_⟩, fun _ => 1, ?_, fun l => ?_⟩
  · rintro ⟨m, ⟨p, hp, rfl⟩, hm⟩
    have h1 := hm ⟨_, hmem ((p 0 + 1) / 2) (by linarith [hp.1]) (by linarith [hp.2]), rfl⟩
    simp only [Fin.sum_univ_one, mul_one] at h1
    linarith [hp.2]
  · rw [hconv.convexHull_eq]
    exact fun h => lt_irrefl _ h.2
  · have hb : BddAbove ((fun p : Fin 1 → ℝ => ∑ i, p i * l i) '' Q) := by
      refine ⟨|l 0|, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      simp only [Fin.sum_univ_one]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_pos hp.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hp.2.le
    refine ⟨hb, ?_⟩
    have h1 : ∀ t : ℝ, 0 < t → t < 1 →
        t * l 0 ≤ sSup ((fun p : Fin 1 → ℝ => ∑ i, p i * l i) '' Q) := by
      intro t h0 h1
      have h2 := le_csSup hb ⟨_, hmem t h0 h1, rfl⟩
      simpa using h2
    suffices h : l 0 ≤ sSup ((fun p : Fin 1 → ℝ => ∑ i, p i * l i) '' Q) by
      simpa using h
    generalize sSup ((fun p : Fin 1 → ℝ => ∑ i, p i * l i) '' Q) = S at h1 ⊢
    by_contra hlt
    rw [not_le] at hlt
    have h2 := h1 (1 / 2) (by norm_num) (by norm_num)
    have h3 : 0 < l 0 := by linarith
    have h4 : 0 < S := by linarith
    have h5 : S / l 0 < 1 := (div_lt_one h3).2 hlt
    have h6 := h1 ((S / l 0 + 1) / 2) (by positivity) (by linarith)
    have h7 : S / l 0 * l 0 = S := div_mul_cancel₀ S h3.ne'
    nlinarith

/-- **Natural numbers are not enough for a general finite set** `Q`: for `Q = {0}` in `ℝ¹` the point
`-1` satisfies the inequalities for all natural numbers `λ`. -/
theorem claim_2_3_natural_not_general : (fun _ => -1 : Fin 1 → ℝ) ∉ convexHull ℝ {0} ∧
    ∀ l : Fin 1 → ℕ, IsGreatest ((fun p : Fin 1 → ℝ => ∑ i, p i * (l i : ℝ)) '' {0}) 0 ∧
      ∑ i, (fun _ => -1 : Fin 1 → ℝ) i * (l i : ℝ) ≤ 0 := by
  refine ⟨?_, fun l => ⟨by simp, by simp⟩⟩
  rw [convexHull_singleton, Set.mem_singleton_iff]
  intro h
  have := congrFun h 0
  norm_num at this

end Strzalecki.RandomUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Identification of the distribution over preferences

Strzalecki, *Stochastic Choice Theory*, Section 2.4.1 (pp. 26-27): Example 2.14 (Fishburn), that two
distributions with disjoint supports can give the same choice probabilities; Proposition 2.15, that
the distribution of the rank of every alternative is identified; the probabilities of all events
`N*(x, A)` are identified; and footnote 3, which cites three results without precise statements:
non-uniqueness for full support (McClellon), a characterization of uniqueness, and that the
distribution is unique iff its support is unique (Turansick). All three are proved here.

Our characterization: the distribution is unique iff no two preferences in its support *cross*. Two
strict preferences cross if for some `k` they have the same set of `k` worst alternatives, but
rank both this set and its complement differently. Then the lower parts can be exchanged without
any effect on choice.
-/

namespace Strzalecki.RandomUtility

open CE.StochasticChoice (StrictUtility strictlyAbove IsPreferenceDistribution)

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
/-- Conditional expressions with equivalent conditions, for any decision procedures. -/
theorem ite_eq_ite_of_iff {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) (a b : ℝ) :
    (if p then a else b) = if q then a else b := if_congr h rfl rfl

/-! ### What is identified -/

/-- **The probabilities of all events `N*(x, A)` are identified** (Strzalecki, p. 27). -/
theorem claim_2_4_star_identified {ρ : SCF X} {μ₁ μ₂ : StrictUtility X → ℝ}
    (h₁ : PreferenceRep μ₁ ρ) (h₂ : PreferenceRep μ₂ ρ) (x : X) (A : Finset X) :
    ∑ o ∈ starEvent A x, μ₁ o = ∑ o ∈ starEvent A x, μ₂ o := by
  by_cases hx : x ∈ A
  · rw [equation_2_1 h₁ hx, equation_2_1 h₂ hx]
  · have h : starEvent A x = ∅ := Finset.filter_eq_empty_iff.2 fun o _ ho =>
      lt_irrefl _ (ho.1 x (Finset.mem_compl.2 hx))
    rw [h, Finset.sum_empty, Finset.sum_empty]

/-- The event that `x` is the `k`-th best alternative in `X`: exactly `k - 1` alternatives are
better. -/
def kthBestEvent (k : ℕ) (x : X) : Finset (StrictUtility X) :=
  Finset.univ.filter fun o => (strictlyAbove o x).card + 1 = k

/-- **The event that `x` is `k`-th best** (Strzalecki, p. 27) is the disjoint union of the events
`N*(x, A)` over the menus `A` that contain `x` and have `|X| - k + 1` elements. -/
theorem claim_2_4_kth_best {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ Fintype.card X) (x : X) :
    kthBestEvent k x = (Finset.univ.filter fun A : Finset X =>
      x ∈ A ∧ A.card = Fintype.card X - k + 1).biUnion fun A => starEvent A x := by
  ext o
  simp only [kthBestEvent, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
    mem_starEvent]
  constructor
  · intro h
    refine ⟨(strictlyAbove o x)ᶜ, ⟨by simp [strictlyAbove], ?_⟩, (compl_compl _).symm⟩
    rw [Finset.card_compl]
    omega
  · rintro ⟨A, ⟨-, hA⟩, ho⟩
    rw [ho, Finset.card_compl]
    omega

/-- **Proposition 2.15** (Strzalecki, p. 27; Falmagne): if `μ₁` and `μ₂` are distributions over
preferences that represent the same `ρ`, then the probability that `x` is `k`-th best in `X` is the
same, for all `x` and all `k = 1, …, |X|`. -/
theorem proposition_2_15 {ρ : SCF X} {μ₁ μ₂ : StrictUtility X → ℝ} (h₁ : PreferenceRep μ₁ ρ)
    (h₂ : PreferenceRep μ₂ ρ) (x : X) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ Fintype.card X) :
    ∑ o ∈ kthBestEvent k x, μ₁ o = ∑ o ∈ kthBestEvent k x, μ₂ o := by
  have hd := (claim_2_3_star_events (∅ : Finset X) x).2.2
  rw [claim_2_4_kth_best h1 hk, Finset.sum_biUnion fun A _ B _ hAB => hd A B hAB,
    Finset.sum_biUnion fun A _ B _ hAB => hd A B hAB]
  exact Finset.sum_congr rfl fun A _ => claim_2_4_star_identified h₁ h₂ x A

/-! ### Example 2.14 -/

/-- The four strict preferences of **Example 2.14** (Strzalecki, p. 27, Figure 2.2) on
`{x, y, z, w} = {0, 1, 2, 3}`: `y ≻ x ≻ w ≻ z`, `x ≻ y ≻ z ≻ w`, `y ≻ x ≻ z ≻ w` and
`x ≻ y ≻ w ≻ z`. -/
def fishburnOrder : Fin 4 → StrictUtility (Fin 4) :=
  ![⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun x => by revert x; decide,
      fun x => by revert x; decide⟩,
    ⟨![3, 2, 1, 0], ![3, 2, 1, 0], fun x => by revert x; decide,
      fun x => by revert x; decide⟩,
    ⟨![2, 3, 1, 0], ![3, 2, 0, 1], fun x => by revert x; decide,
      fun x => by revert x; decide⟩,
    ⟨![3, 2, 0, 1], ![2, 3, 1, 0], fun x => by revert x; decide,
      fun x => by revert x; decide⟩]

/-- The distribution `μ₁` of Example 2.14: probability `1/2` for `y ≻ x ≻ w ≻ z` and for
`x ≻ y ≻ z ≻ w`. -/
noncomputable def fishburnLaw₁ : StrictUtility (Fin 4) → ℝ :=
  mixPreference (fun _ : Fin 2 => 1 / 2) ![fishburnOrder 0, fishburnOrder 1]

/-- The distribution `μ₂` of Example 2.14: probability `1/2` for `y ≻ x ≻ z ≻ w` and for
`x ≻ y ≻ w ≻ z`. -/
noncomputable def fishburnLaw₂ : StrictUtility (Fin 4) → ℝ :=
  mixPreference (fun _ : Fin 2 => 1 / 2) ![fishburnOrder 2, fishburnOrder 3]

/-- The four orders of Example 2.14 are those of Figure 2.2. -/
theorem fishburnOrder_spec :
    (fishburnOrder 0 2 < fishburnOrder 0 3 ∧ fishburnOrder 0 3 < fishburnOrder 0 0 ∧
      fishburnOrder 0 0 < fishburnOrder 0 1) ∧
    (fishburnOrder 1 3 < fishburnOrder 1 2 ∧ fishburnOrder 1 2 < fishburnOrder 1 1 ∧
      fishburnOrder 1 1 < fishburnOrder 1 0) ∧
    (fishburnOrder 2 3 < fishburnOrder 2 2 ∧ fishburnOrder 2 2 < fishburnOrder 2 0 ∧
      fishburnOrder 2 0 < fishburnOrder 2 1) ∧
    (fishburnOrder 3 2 < fishburnOrder 3 3 ∧ fishburnOrder 3 3 < fishburnOrder 3 1 ∧
      fishburnOrder 3 1 < fishburnOrder 3 0) := by decide

/-- **Example 2.14** (Strzalecki, p. 27, "why?"; Fishburn): `μ₁` and `μ₂` are distributions over
strict preferences that represent the same stochastic choice function, their supports are disjoint,
and the event "`y ≻ x` and `w ≻ z`" has probability `1/2` under `μ₁` and zero under `μ₂`. -/
theorem example_2_14 : (∃ ρ : SCF (Fin 4), PreferenceRep fishburnLaw₁ ρ ∧
      PreferenceRep fishburnLaw₂ ρ) ∧
    (∀ o, fishburnLaw₁ o = 0 ∨ fishburnLaw₂ o = 0) ∧ fishburnLaw₁ ≠ fishburnLaw₂ ∧
    ∑ o with o 0 < o 1 ∧ o 2 < o 3, fishburnLaw₁ o = 1 / 2 ∧
    ∑ o with o 0 < o 1 ∧ o 2 < o 3, fishburnLaw₂ o = 0 := by
  have hd : ∀ i j : Fin 2, (![fishburnOrder 0, fishburnOrder 1] : Fin 2 → StrictUtility (Fin 4)) i ≠
      (![fishburnOrder 2, fishburnOrder 3] : Fin 2 → StrictUtility (Fin 4)) j := by decide
  have d1 : IsPreferenceDistribution fishburnLaw₁ :=
    isPreferenceDistribution_mixPreference (fun _ => by norm_num) (by norm_num) _
  have d2 : IsPreferenceDistribution fishburnLaw₂ :=
    isPreferenceDistribution_mixPreference (fun _ => by norm_num) (by norm_num) _
  have e1 : ∑ o with o 0 < o 1 ∧ o 2 < o 3, fishburnLaw₁ o = 1 / 2 := by
    rw [fishburnLaw₁, sum_mixPreference, Finset.sum_filter, Fin.sum_univ_two,
      ite_eq_left (by decide), ite_eq_right (by decide), add_zero]
  have e2 : ∑ o with o 0 < o 1 ∧ o 2 < o 3, fishburnLaw₂ o = 0 := by
    rw [fishburnLaw₂, sum_mixPreference, Finset.sum_filter, Fin.sum_univ_two,
      ite_eq_right (by decide), ite_eq_right (by decide), add_zero]
  refine ⟨⟨CE.StochasticChoice.inducedSystem fishburnLaw₁ d1,
    CE.StochasticChoice.inducedSystem_rationalizes _ d1, d2, fun A _ x hx => ?_⟩, fun o => ?_,
    fun h => ?_, e1, e2⟩
  · refine ((CE.StochasticChoice.inducedSystem_rationalizes _ d1).2 A trivial x hx).trans ?_
    rw [fishburnLaw₁, fishburnLaw₂, sum_mixPreference, sum_mixPreference, Finset.sum_filter,
      Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_two]
    have key : ∀ (A : Finset (Fin 4)), ∀ x ∈ A,
        ((∀ y ∈ A, fishburnOrder 0 y ≤ fishburnOrder 0 x) ↔
            ∀ y ∈ A, fishburnOrder 2 y ≤ fishburnOrder 2 x) ∧
          ((∀ y ∈ A, fishburnOrder 1 y ≤ fishburnOrder 1 x) ↔
            ∀ y ∈ A, fishburnOrder 3 y ≤ fishburnOrder 3 x) ∨
        ((∀ y ∈ A, fishburnOrder 0 y ≤ fishburnOrder 0 x) ↔
            ∀ y ∈ A, fishburnOrder 3 y ≤ fishburnOrder 3 x) ∧
          ((∀ y ∈ A, fishburnOrder 1 y ≤ fishburnOrder 1 x) ↔
            ∀ y ∈ A, fishburnOrder 2 y ≤ fishburnOrder 2 x) := by decide
    rcases key A x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact congrArg₂ (· + ·) (ite_eq_ite_of_iff h1 _ _) (ite_eq_ite_of_iff h2 _ _)
    · rw [add_comm]
      exact congrArg₂ (· + ·) (ite_eq_ite_of_iff h2 _ _) (ite_eq_ite_of_iff h1 _ _)
  · by_cases ho : ∃ i : Fin 2,
        (![fishburnOrder 0, fishburnOrder 1] : Fin 2 → StrictUtility (Fin 4)) i = o
    · obtain ⟨i, rfl⟩ := ho
      exact Or.inr (by
        rw [fishburnLaw₂, mixPreference]
        exact Finset.sum_eq_zero fun j _ => ite_eq_right (hd i j).symm)
    · exact Or.inl (by
        rw [fishburnLaw₁, mixPreference]
        exact Finset.sum_eq_zero fun i _ => ite_eq_right fun h => ho ⟨i, h⟩)
  · rw [h, e2] at e1
    norm_num at e1

/-- **What can be determined and what cannot** (Strzalecki, p. 27): the probability that `x` is
better than `y` is `ρ(x, {x, y})`. -/
theorem claim_2_4_pairs {ρ : SCF X} {μ : StrictUtility X → ℝ} (h : PreferenceRep μ ρ) {x y : X}
    (hxy : x ≠ y) : ∑ o with o y < o x, μ o = ρ.P {x, y} x := by
  rw [h.eq_sum_bestEvent (by simp)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext o
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_bestEvent, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, le_refl]
  exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle fun he => hxy (o.injective he).symm⟩

/-! ### Crossing preferences -/

/-- Two strict preferences **cross** if for some `k` they have the same `k` worst alternatives, but
rank the others differently and rank these `k` alternatives differently. -/
def Crossing (o τ : StrictUtility X) : Prop := ∃ k : ℕ,
  (∀ x, k ≤ (o x : ℕ) ↔ k ≤ (τ x : ℕ)) ∧ (∃ x, k ≤ (o x : ℕ) ∧ o x ≠ τ x) ∧
    ∃ x, (o x : ℕ) < k ∧ o x ≠ τ x

omit [DecidableEq X] in
/-- The preference that ranks the alternatives with rank at least `k` as `o` does, and the others as
`τ` does. -/
theorem exists_splice {o τ : StrictUtility X} {k : ℕ}
    (h : ∀ x, k ≤ (o x : ℕ) ↔ k ≤ (τ x : ℕ)) : ∃ σ : StrictUtility X,
      (∀ x, k ≤ (o x : ℕ) → σ x = o x) ∧ ∀ x, (o x : ℕ) < k → σ x = τ x := by
  let f : X → Fin (Fintype.card X) := fun x => if k ≤ (o x : ℕ) then o x else τ x
  have h1 : ∀ x, k ≤ (o x : ℕ) → f x = o x := fun x hx => ite_eq_left hx
  have h2 : ∀ x, ¬ k ≤ (o x : ℕ) → f x = τ x := fun x hx => ite_eq_right hx
  have hf : Function.Injective f := by
    intro x y hxy
    by_cases hx : k ≤ (o x : ℕ) <;> by_cases hy : k ≤ (o y : ℕ)
    · rw [h1 x hx, h1 y hy] at hxy
      exact o.injective hxy
    · rw [h1 x hx, h2 y hy] at hxy
      exact absurd ((h y).2 (hxy ▸ hx)) hy
    · rw [h2 x hx, h1 y hy] at hxy
      exact absurd ((h x).2 (hxy ▸ hy)) hx
    · rw [h2 x hx, h2 y hy] at hxy
      exact τ.injective hxy
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩),
    h1, fun x hx => h2 x (not_le.2 hx)⟩

omit [DecidableEq X] in
/-- If two preferences agree on the alternatives of rank at least `k`, then they choose the same
from a menu that contains one of these. -/
theorem choiceIndicator_eq_of_top {o τ : StrictUtility X} {k : ℕ}
    (h : ∀ x, k ≤ (o x : ℕ) ↔ k ≤ (τ x : ℕ)) (hs : ∀ x, k ≤ (o x : ℕ) → o x = τ x)
    {A : Finset X} (hA : ∃ a ∈ A, k ≤ (o a : ℕ)) (x : X) :
    choiceIndicator o A x = choiceIndicator τ A x := by
  have key : ∀ {o τ : StrictUtility X}, (∀ x, k ≤ (o x : ℕ) ↔ k ≤ (τ x : ℕ)) →
      (∀ x, k ≤ (o x : ℕ) → o x = τ x) → (∃ a ∈ A, k ≤ (o a : ℕ)) →
        (∀ y ∈ A, o y ≤ o x) → ∀ y ∈ A, τ y ≤ τ x := by
    intro o τ h hs hA hb y hy
    obtain ⟨a, ha, hka⟩ := hA
    have hx : k ≤ (o x : ℕ) := hka.trans (hb a ha)
    by_cases hy' : k ≤ (o y : ℕ)
    · rw [← hs x hx, ← hs y hy']
      exact hb y hy
    · have h1 : (τ y : ℕ) < k := not_le.1 fun h2 => hy' ((h y).2 h2)
      exact (h1.trans_le ((h x).1 hx)).le
  obtain ⟨a, ha, hka⟩ := hA
  have h1 : (∀ y ∈ A, o y ≤ o x) ↔ ∀ y ∈ A, τ y ≤ τ x :=
    ⟨key h hs ⟨a, ha, hka⟩, key (fun x => (h x).symm) (fun x hx => (hs x ((h x).2 hx)).symm)
      ⟨a, ha, (h a).1 hka⟩⟩
  simp only [choiceIndicator]
  exact ite_eq_ite_of_iff h1 _ _

omit [DecidableEq X] in
/-- Two preferences that agree on a menu choose the same from it. -/
theorem choiceIndicator_eq_of_eq {o τ : StrictUtility X} {A : Finset X}
    (hs : ∀ x ∈ A, o x = τ x) {x : X} (hx : x ∈ A) :
    choiceIndicator o A x = choiceIndicator τ A x := by
  have h1 : (∀ y ∈ A, o y ≤ o x) ↔ ∀ y ∈ A, τ y ≤ τ x :=
    forall₂_congr fun y hy => by rw [hs x hx, hs y hy]
  simp only [choiceIndicator]
  exact ite_eq_ite_of_iff h1 _ _

omit [DecidableEq X] in
/-- **Exchange of the lower parts**: for two crossing preferences there are two others which
together make the same choices. -/
theorem Crossing.exchange {o τ : StrictUtility X} (h : Crossing o τ) :
    ∃ σ₁ σ₂ : StrictUtility X, σ₁ ≠ o ∧ σ₁ ≠ τ ∧ σ₂ ≠ o ∧ σ₂ ≠ τ ∧
      ∀ A : Finset X, ∀ x ∈ A, choiceIndicator o A x + choiceIndicator τ A x =
        choiceIndicator σ₁ A x + choiceIndicator σ₂ A x := by
  obtain ⟨k, hk, ⟨a, ha, hne⟩, b, hb, hne'⟩ := h
  obtain ⟨σ₁, h1, h2⟩ := exists_splice hk
  obtain ⟨σ₂, h3, h4⟩ := exists_splice fun x => (hk x).symm
  have hb' : (τ b : ℕ) < k := not_le.1 fun h => absurd ((hk b).2 h) (not_le.2 hb)
  refine ⟨σ₁, σ₂, fun he => ?_, fun he => ?_, fun he => ?_, fun he => ?_, fun A x hx => ?_⟩
  · exact hne' (by rw [← h2 b hb, he])
  · exact hne (by rw [← h1 a ha, he])
  · exact hne (by rw [← h3 a ((hk a).1 ha), he])
  · exact hne' (by rw [← h4 b hb', he])
  · have e1 : ∀ x, k ≤ (o x : ℕ) ↔ k ≤ (σ₁ x : ℕ) := fun x => by
      by_cases hx : k ≤ (o x : ℕ)
      · rw [h1 x hx]
      · rw [h2 x (not_le.1 hx), hk]
    have e2 : ∀ x, k ≤ (τ x : ℕ) ↔ k ≤ (σ₂ x : ℕ) := fun x => by
      by_cases hx : k ≤ (τ x : ℕ)
      · rw [h3 x hx]
      · rw [h4 x (not_le.1 hx), ← hk]
    by_cases hA : ∃ a ∈ A, k ≤ (o a : ℕ)
    · obtain ⟨c, hc, hkc⟩ := hA
      rw [choiceIndicator_eq_of_top e1 (fun x hx => (h1 x hx).symm) ⟨c, hc, hkc⟩,
        choiceIndicator_eq_of_top e2 (fun x hx => (h3 x hx).symm) ⟨c, hc, (hk c).1 hkc⟩]
    · push Not at hA
      rw [choiceIndicator_eq_of_eq (τ := σ₂) (fun y hy => (h4 y
          (not_le.1 fun h => absurd ((hk y).2 h) (not_le.2 (hA y hy)))).symm) hx,
        choiceIndicator_eq_of_eq (o := τ) (τ := σ₁) (fun y hy => (h2 y (hA y hy)).symm) hx,
        add_comm]

/-- `PreferenceRep` with the numbers `p_≽(x, A)`. -/
theorem preferenceRep_iff_choiceIndicator {μ : StrictUtility X → ℝ} {ρ : SCF X} :
    PreferenceRep μ ρ ↔ IsPreferenceDistribution μ ∧
      ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = ∑ o, μ o * choiceIndicator o A x := by
  rw [PreferenceRep, CE.StochasticChoice.rationalizes_iff_indicator]
  refine and_congr_right fun _ => ⟨fun h A x hx => (h A trivial x hx).trans ?_,
    fun h A _ x hx => (h A x hx).trans ?_⟩ <;>
  · refine Finset.sum_congr rfl fun o _ => ?_
    simp only [choiceIndicator]
    exact congrArg (μ o * ·) (ite_eq_ite_of_iff Iff.rfl _ _)

/-- If two preferences with positive probability cross, then there is another representation of the
same `ρ`, and its support is different: one of the two preferences has probability zero. -/
theorem exists_other_rep {μ : StrictUtility X → ℝ} {ρ : SCF X} (h : PreferenceRep μ ρ)
    {o τ : StrictUtility X} (ho : 0 < μ o) (hτ : 0 < μ τ) (hc : Crossing o τ) :
    ∃ μ' : StrictUtility X → ℝ, PreferenceRep μ' ρ ∧ (μ' o = 0 ∨ μ' τ = 0) := by
  have hne : o ≠ τ := by
    rintro rfl
    obtain ⟨k, -, ⟨x, -, hx⟩, -⟩ := hc
    exact hx rfl
  obtain ⟨σ₁, σ₂, a1, a2, b1, b2, hex⟩ := hc.exchange
  rw [preferenceRep_iff_choiceIndicator] at h
  let e : ℝ := min (μ o) (μ τ)
  have he : 0 < e := lt_min ho hτ
  let δ : StrictUtility X → StrictUtility X → ℝ := fun σ ω => if ω = σ then 1 else 0
  have hδ : ∀ σ ω, 0 ≤ δ σ ω := fun σ ω => by
    simp only [δ]
    split_ifs <;> norm_num
  let μ' : StrictUtility X → ℝ := fun ω => μ ω + e * (δ σ₁ ω + δ σ₂ ω - δ o ω - δ τ ω)
  have hsum : ∀ f : StrictUtility X → ℝ,
      ∑ ω, μ' ω * f ω = ∑ ω, μ ω * f ω + e * (f σ₁ + f σ₂ - f o - f τ) := by
    intro f
    have h1 : ∀ σ, ∑ ω, δ σ ω * f ω = f σ := fun σ => by simp [δ]
    rw [← h1 σ₁, ← h1 σ₂, ← h1 o, ← h1 τ, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [μ']
    ring
  have ho' : μ' o = μ o - e := by
    simp [μ', δ, a1.symm, b1.symm, hne]
    ring
  have hτ' : μ' τ = μ τ - e := by
    simp [μ', δ, a2.symm, b2.symm, hne.symm]
    ring
  refine ⟨μ', preferenceRep_iff_choiceIndicator.2 ⟨⟨fun ω => ?_, ?_⟩, fun A x hx => ?_⟩, ?_⟩
  · by_cases h1 : ω = o
    · rw [h1, ho']
      exact sub_nonneg.2 (min_le_left _ _)
    by_cases h2 : ω = τ
    · rw [h2, hτ']
      exact sub_nonneg.2 (min_le_right _ _)
    have h3 : μ' ω = μ ω + e * (δ σ₁ ω + δ σ₂ ω) := by simp [μ', δ, h1, h2]
    rw [h3]
    exact add_nonneg (h.1.1 ω) (mul_nonneg he.le (add_nonneg (hδ _ _) (hδ _ _)))
  · have h1 := hsum fun _ => 1
    simp only [mul_one] at h1
    rw [h1, h.1.2]
    ring
  · rw [hsum, h.2 A x hx]
    have h1 := hex A x hx
    have h2 : choiceIndicator σ₁ A x + choiceIndicator σ₂ A x - choiceIndicator o A x -
        choiceIndicator τ A x = 0 := by linarith
    rw [h2, mul_zero, add_zero]
  · rw [ho', hτ']
    rcases min_choice (μ o) (μ τ) with h1 | h1
    · exact Or.inl (sub_eq_zero.2 h1.symm)
    · exact Or.inr (sub_eq_zero.2 h1.symm)

/-! ### Uniqueness -/

omit [DecidableEq X] in
/-- The number of alternatives above `x` determines the rank of `x`. -/
theorem card_strictlyAbove (o : StrictUtility X) (x : X) :
    (strictlyAbove o x).card = Fintype.card X - 1 - (o x : ℕ) := by
  have h : strictlyAbove o x = (Finset.Ioi (o x)).map o.symm.toEmbedding := by
    ext y
    simp [strictlyAbove]
  rw [h, Finset.card_map, Fin.card_Ioi]

omit [DecidableEq X] in
/-- If the same alternatives are above `x`, then `x` has the same rank and the same alternatives
have at least any rank `k` from the rank of `x` to the next one. -/
theorem rank_of_strictlyAbove_eq {o τ : StrictUtility X} {x : X}
    (h : strictlyAbove o x = strictlyAbove τ x) : o x = τ x ∧
      (∀ y, (o x : ℕ) + 1 ≤ (o y : ℕ) ↔ (o x : ℕ) + 1 ≤ (τ y : ℕ)) ∧
        ∀ y, (o x : ℕ) ≤ (o y : ℕ) ↔ (o x : ℕ) ≤ (τ y : ℕ) := by
  have h1 : (o x : ℕ) = τ x := by
    have h2 := congrArg Finset.card h
    rw [card_strictlyAbove, card_strictlyAbove] at h2
    have := (o x).isLt
    have := (τ x).isLt
    omega
  have h3 : ∀ y, o x < o y ↔ τ x < τ y := fun y => by
    have := Finset.ext_iff.1 h y
    simpa [strictlyAbove] using this
  have h4 : ∀ y, (o x : ℕ) + 1 ≤ (o y : ℕ) ↔ (o x : ℕ) + 1 ≤ (τ y : ℕ) := fun y => by
    have := h3 y
    rw [Fin.lt_def, Fin.lt_def, ← h1] at this
    exact this
  refine ⟨Fin.ext h1, h4, fun y => ?_⟩
  by_cases hy : y = x
  · rw [hy, ← h1]
  · have h5 : (o y : ℕ) ≠ o x := fun h => hy (o.injective (Fin.ext h))
    have h6 : (τ y : ℕ) ≠ o x := fun h => hy (τ.injective (Fin.ext (h.trans h1)))
    have := h4 y
    omega

omit [DecidableEq X] in
/-- If no two preferences in `S` cross, then every preference in `S` is the only element of `S` in
one of the events `N*`. -/
theorem exists_isolating [Nonempty X] {S : Set (StrictUtility X)}
    (hS : ∀ o ∈ S, ∀ τ ∈ S, ¬ Crossing o τ) {o : StrictUtility X} (ho : o ∈ S) :
    ∃ x, ∀ τ ∈ S, strictlyAbove o x = strictlyAbove τ x → τ = o := by
  classical
  let p : ℕ → Prop := fun k => ∀ τ ∈ S, (∀ x, k ≤ (o x : ℕ) ↔ k ≤ (τ x : ℕ)) →
    ∀ x, k ≤ (o x : ℕ) → o x = τ x
  have hp : ∃ k, p k := ⟨Fintype.card X, fun τ _ _ x hx =>
    absurd (o x).isLt (not_lt.2 hx)⟩
  have hspec := Nat.find_spec hp
  by_cases h0 : Nat.find hp = 0
  · obtain ⟨x⟩ := ‹Nonempty X›
    refine ⟨x, fun τ hτ _ => Equiv.ext fun y => ?_⟩
    rw [h0] at hspec
    exact (hspec τ hτ (fun _ => by simp) y (Nat.zero_le _)).symm
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [hj] at hspec
    have hmin : ¬ p j := Nat.find_min hp (by omega)
    simp only [p] at hmin
    push Not at hmin
    obtain ⟨τ₀, hτ₀, hag, y, hy, hne⟩ := hmin
    have hjn : j < Fintype.card X := hy.trans_lt (o y).isLt
    let x := o.symm ⟨j, hjn⟩
    have hx : (o x : ℕ) = j := by simp [x]
    refine ⟨x, fun τ hτ hab => ?_⟩
    obtain ⟨r1, r2, r3⟩ := rank_of_strictlyAbove_eq hab
    rw [hx] at r2 r3
    have htop : ∀ z, j ≤ (o z : ℕ) → o z = τ z := by
      intro z hz
      rcases hz.eq_or_lt with h1 | h1
      · have h2 : z = x := o.injective (Fin.ext (by rw [hx, ← h1]))
        rw [h2, r1]
      · exact hspec τ hτ r2 z h1
    have hlow1 : ∀ z, (o z : ℕ) < j → o z = τ₀ z := by
      intro z hz
      by_contra hn
      exact hS o ho τ₀ hτ₀ ⟨j, hag, ⟨y, hy, hne⟩, z, hz, hn⟩
    refine Equiv.ext fun z => ?_
    by_cases hz : j ≤ (o z : ℕ)
    · exact (htop z hz).symm
    · have hz' : ¬ j ≤ (τ z : ℕ) := fun h => hz ((r3 z).2 h)
      by_contra hn
      refine hS τ hτ τ₀ hτ₀ ⟨j, fun w => (r3 w).symm.trans (hag w), ⟨y, (r3 y).1 hy, ?_⟩, z,
        not_le.1 hz', ?_⟩
      · rw [← htop y hy]
        exact hne
      · rw [← hlow1 z (not_le.1 hz)]
        exact hn

omit [DecidableEq X] in
/-- If no two preferences in `S` cross, then a preference that is in the same event `N*(x, ·)` as
some element of `S`, for every `x`, belongs to `S`. -/
theorem mem_of_strictlyAbove {S : Set (StrictUtility X)} (hne : S.Nonempty)
    (hS : ∀ o ∈ S, ∀ τ ∈ S, ¬ Crossing o τ) {o : StrictUtility X}
    (h : ∀ x, ∃ τ ∈ S, strictlyAbove o x = strictlyAbove τ x) : o ∈ S := by
  have key : ∀ m ≤ Fintype.card X, ∃ q ∈ S, ∀ x, Fintype.card X - m ≤ (o x : ℕ) → o x = q x := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨q, hq⟩ := hne
      exact ⟨q, hq, fun x hx => absurd (o x).isLt (by omega)⟩
    | succ m ih =>
      intro hm
      obtain ⟨q, hq, hqo⟩ := ih (by omega)
      let j := Fintype.card X - (m + 1)
      have hj : Fintype.card X - m = j + 1 := by omega
      have hjn : j < Fintype.card X := by omega
      let x := o.symm ⟨j, hjn⟩
      have hx : (o x : ℕ) = j := by simp [x]
      obtain ⟨r, hr, hor⟩ := h x
      obtain ⟨r1, r2, -⟩ := rank_of_strictlyAbove_eq hor
      rw [hx] at r2
      rw [hj] at hqo
      have hqo' : ∀ y, j + 1 ≤ (o y : ℕ) ↔ j + 1 ≤ (q y : ℕ) := by
        intro y
        refine ⟨fun hy => hqo y hy ▸ hy, fun hy => ?_⟩
        have h1 := hqo (o.symm (q y)) (by simpa using hy)
        rw [Equiv.apply_symm_apply] at h1
        have h2 := q.injective h1
        rw [h2, Equiv.apply_symm_apply]
        exact hy
      have hqr : ∀ y, j + 1 ≤ (q y : ℕ) ↔ j + 1 ≤ (r y : ℕ) := fun y => (hqo' y).symm.trans (r2 y)
      have hstep : ∀ y, j ≤ (o y : ℕ) → j + 1 ≤ (o y : ℕ) ∨ y = x := by
        intro y hy
        rcases hy.eq_or_lt with h1 | h1
        · exact Or.inr (o.injective (Fin.ext (by rw [hx, ← h1])))
        · exact Or.inl h1
      by_cases htop : ∀ y, j + 1 ≤ (q y : ℕ) → q y = r y
      · refine ⟨r, hr, fun y hy => ?_⟩
        rcases hstep y hy with h1 | rfl
        · exact (hqo y h1).trans (htop y ((hqo' y).1 h1))
        · exact r1
      · push Not at htop
        obtain ⟨y₀, hy₀, hne₀⟩ := htop
        refine ⟨q, hq, fun y hy => ?_⟩
        rcases hstep y hy with h1 | rfl
        · exact hqo y h1
        · by_contra hn
          refine hS q hq r hr ⟨j + 1, hqr, ⟨y₀, hy₀, hne₀⟩, x, ?_, fun h1 => hn (r1.trans h1.symm)⟩
          exact not_le.1 fun h1 => absurd ((hqo' x).2 h1) (by omega)
  obtain ⟨q, hq, h1⟩ := key (Fintype.card X) le_rfl
  have h2 : o = q := Equiv.ext fun x => h1 x (by omega)
  exact h2 ▸ hq

/-- **Characterization of uniqueness** (Strzalecki, p. 27, footnote 3; Turansick): the distribution
`μ` over strict preferences that represents `ρ` is unique iff no two preferences in the support of
`μ` cross. The condition is stated in our own form. -/
theorem footnote_3_characterization {μ : StrictUtility X → ℝ} {ρ : SCF X}
    (h : PreferenceRep μ ρ) : (∀ μ' : StrictUtility X → ℝ, PreferenceRep μ' ρ → μ' = μ) ↔
      ∀ o τ, 0 < μ o → 0 < μ τ → ¬ Crossing o τ := by
  constructor
  · intro hu o τ ho hτ hc
    obtain ⟨μ', h1, h2⟩ := exists_other_rep h ho hτ hc
    rw [hu μ' h1] at h2
    exact h2.elim ho.ne' hτ.ne'
  · intro hc μ' h'
    cases isEmpty_or_nonempty X with
    | inl hX =>
      have h1 : ∀ o τ : StrictUtility X, o = τ := fun o τ => Equiv.ext fun x => hX.elim x
      funext o
      have h2 : (Finset.univ : Finset (StrictUtility X)) = {o} :=
        Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ o, fun τ _ => h1 τ o⟩
      have h3 := h.1.2
      have h4 := h'.1.2
      rw [h2, Finset.sum_singleton] at h3 h4
      rw [h3, h4]
    | inr hX =>
      let S : Set (StrictUtility X) := {o | 0 < μ o}
      have hS : ∀ o ∈ S, ∀ τ ∈ S, ¬ Crossing o τ := fun o ho τ hτ => hc o τ ho hτ
      have hpos : ∀ {ν : StrictUtility X → ℝ}, PreferenceRep ν ρ → ∀ o, ¬ 0 < ν o → ν o = 0 :=
        fun hν o ho => le_antisymm (not_lt.1 ho) (hν.1.1 o)
      have hne : S.Nonempty := by
        by_contra hn
        have h1 := h.1.2
        rw [Finset.sum_eq_zero fun o _ => hpos h o fun ho => hn ⟨o, ho⟩] at h1
        exact zero_ne_one h1
      have hmem : ∀ (o τ : StrictUtility X) x, τ ∈ starEvent (strictlyAbove o x)ᶜ x ↔
          strictlyAbove o x = strictlyAbove τ x := fun o τ x => by
        rw [mem_starEvent, compl_compl, eq_comm]
      have hsub : ∀ o, 0 < μ' o → o ∈ S := by
        intro o ho
        refine mem_of_strictlyAbove hne hS fun x => ?_
        by_contra hn
        push Not at hn
        have h1 := claim_2_4_star_identified h h' x (strictlyAbove o x)ᶜ
        rw [Finset.sum_eq_zero fun τ hτ => hpos h τ fun h2 => hn τ h2 ((hmem o τ x).1 hτ)] at h1
        have h2 := Finset.single_le_sum (f := μ') (fun τ _ => h'.1.1 τ) ((hmem o o x).2 rfl)
        linarith
      funext o
      by_cases ho : 0 < μ o
      · obtain ⟨x, hx⟩ := exists_isolating hS (o := o) ho
        have h1 := claim_2_4_star_identified h h' x (strictlyAbove o x)ᶜ
        rw [Finset.sum_eq_single_of_mem o ((hmem o o x).2 rfl) fun τ hτ hne' =>
            hpos h τ fun h2 => hne' (hx τ h2 ((hmem o τ x).1 hτ)),
          Finset.sum_eq_single_of_mem o ((hmem o o x).2 rfl) fun τ hτ hne' =>
            hpos h' τ fun h2 => hne' (hx τ (hsub τ h2) ((hmem o τ x).1 hτ))] at h1
        exact h1.symm
      · rw [hpos h o ho]
        exact hpos h' o fun h1 => ho (hsub o h1)

/-- **The distribution is unique iff its support is unique** (Strzalecki, p. 27, footnote 3;
Turansick): all representations of `ρ` are equal to `μ` iff they all have the support of `μ`. -/
theorem footnote_3_support {μ : StrictUtility X → ℝ} {ρ : SCF X} (h : PreferenceRep μ ρ) :
    (∀ μ' : StrictUtility X → ℝ, PreferenceRep μ' ρ → μ' = μ) ↔
      ∀ μ' : StrictUtility X → ℝ, PreferenceRep μ' ρ → ∀ o, 0 < μ' o ↔ 0 < μ o := by
  constructor
  · intro hu μ' h' o
    rw [hu μ' h']
  · intro hs
    refine (footnote_3_characterization h).2 fun o τ ho hτ hc => ?_
    obtain ⟨μ', h1, h2 | h2⟩ := exists_other_rep h ho hτ hc
    · exact absurd ((hs μ' h1 o).2 ho) (h2 ▸ lt_irrefl _)
    · exact absurd ((hs μ' h1 τ).2 hτ) (h2 ▸ lt_irrefl _)

/-- Exchange of the ranks `0` and `1` and of the two highest ranks. -/
def endSwap {n : ℕ} (hn : 4 ≤ n) (v : Fin n) : Fin n :=
  ⟨if (v : ℕ) = 0 then 1 else if (v : ℕ) = 1 then 0 else if (v : ℕ) = n - 1 then n - 2
    else if (v : ℕ) = n - 2 then n - 1 else v, by
      have := v.isLt
      split_ifs <;> omega⟩

theorem endSwap_involutive {n : ℕ} (hn : 4 ≤ n) : Function.Involutive (endSwap hn) := by
  intro v
  have := v.isLt
  refine Fin.ext ?_
  simp only [endSwap]
  split_ifs <;> first | contradiction | omega

omit [DecidableEq X] in
/-- With at least four alternatives every strict preference is crossed by another one. -/
theorem exists_crossing (hX : 4 ≤ Fintype.card X) (o : StrictUtility X) :
    ∃ τ : StrictUtility X, Crossing o τ := by
  let τ : StrictUtility X := o.trans (endSwap_involutive hX).toPerm
  have hτ : ∀ x, (τ x : ℕ) = (endSwap hX (o x) : ℕ) := fun _ => rfl
  refine ⟨τ, 2, fun x => ?_, ⟨o.symm ⟨Fintype.card X - 1, by omega⟩, ?_, fun he => ?_⟩,
    o.symm ⟨0, by omega⟩, by simp, fun he => ?_⟩
  · have := (o x).isLt
    rw [hτ]
    simp only [endSwap]
    split_ifs <;> omega
  · simp only [Equiv.apply_symm_apply]
    omega
  · have h1 := congrArg Fin.val he
    rw [hτ] at h1
    simp only [Equiv.apply_symm_apply, endSwap] at h1
    split_ifs at h1 <;> omega
  · have h1 := congrArg Fin.val he
    rw [hτ] at h1
    simp [endSwap] at h1

/-- **No uniqueness for full support** (Strzalecki, p. 27, footnote 3; McClellon): if `|X| ≥ 4` and
`μ` represents `ρ` and gives positive probability to every strict preference, then there is another
distribution over strict preferences that represents `ρ`. -/
theorem footnote_3_full_support (hX : 4 ≤ Fintype.card X) {μ : StrictUtility X → ℝ} {ρ : SCF X}
    (h : PreferenceRep μ ρ) (hpos : ∀ o, 0 < μ o) :
    ∃ μ' : StrictUtility X → ℝ, PreferenceRep μ' ρ ∧ μ' ≠ μ := by
  obtain ⟨o⟩ := CE.StochasticChoice.strictUtility_nonempty (X := X)
  obtain ⟨τ, hτ⟩ := exists_crossing hX o
  by_contra hn
  push Not at hn
  exact (footnote_3_characterization h).1 hn o τ (hpos o) (hpos τ) hτ

/-- Representations with full support exist on every finite set. -/
theorem footnote_3_full_support_instance : ∃ (ρ : SCF X) (μ : StrictUtility X → ℝ),
    PreferenceRep μ ρ ∧ ∀ o, 0 < μ o := by
  have h := CE.StochasticChoice.uniform_isPreferenceDistribution (X := X)
  have : Nonempty (StrictUtility X) := CE.StochasticChoice.strictUtility_nonempty
  exact ⟨_, _, CE.StochasticChoice.inducedSystem_rationalizes _ h,
    fun _ => inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)⟩

/-- **No single preference is isolated** (Strzalecki, p. 23): with more than three
alternatives no event `N(x, A)` and no event `N*(x, A)` consists of exactly one strict
preference. -/
theorem claim_2_3_no_isolation (hX : 4 ≤ Fintype.card X) (A : Finset X) (x : X) :
    (starEvent A x).card ≠ 1 ∧ (bestEvent A x).card ≠ 1 := by
  have key : ∀ o : StrictUtility X, ∃ τ : StrictUtility X, τ ≠ o ∧
      strictlyAbove τ x = strictlyAbove o x := by
    intro o
    by_cases hx : 2 ≤ (o x : ℕ)
    · refine ⟨o.trans (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩), fun he => ?_, ?_⟩
      · have h1 := congrArg (fun τ : StrictUtility X => (τ (o.symm ⟨0, by omega⟩) : ℕ)) he
        simp at h1
      · ext y
        simp only [strictlyAbove, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply,
          Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff]
        split_ifs <;> simp only <;> omega
    · refine ⟨o.trans (Equiv.swap ⟨Fintype.card X - 1, by omega⟩ ⟨Fintype.card X - 2, by omega⟩),
        fun he => ?_, ?_⟩
      · have h1 := congrArg (fun τ : StrictUtility X =>
          (τ (o.symm ⟨Fintype.card X - 1, by omega⟩) : ℕ)) he
        simp at h1
        omega
      · ext y
        simp only [strictlyAbove, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply,
          Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff]
        split_ifs <;> simp only <;> omega
  constructor
  · intro h
    obtain ⟨o, ho⟩ := Finset.card_eq_one.1 h
    obtain ⟨τ, hne, h1⟩ := key o
    have h2 : o ∈ starEvent A x := ho ▸ Finset.mem_singleton_self o
    have h3 : τ ∈ starEvent A x := mem_starEvent.2 (h1.trans (mem_starEvent.1 h2))
    rw [ho] at h3
    exact hne (Finset.mem_singleton.1 h3)
  · intro h
    obtain ⟨o, ho⟩ := Finset.card_eq_one.1 h
    obtain ⟨τ, hne, h1⟩ := key o
    have h2 : o ∈ bestEvent A x := ho ▸ Finset.mem_singleton_self o
    have h3 : τ ∈ bestEvent A x := by
      have h4 := CE.StochasticChoice.best_compl_iff (x := x) (A := Aᶜ) (ω := o)
      have h5 := CE.StochasticChoice.best_compl_iff (x := x) (A := Aᶜ) (ω := τ)
      rw [compl_compl] at h4 h5
      exact mem_bestEvent.2 (h5.2 (h1 ▸ h4.1 (mem_bestEvent.1 h2)))
    rw [ho] at h3
    exact hne (Finset.mem_singleton.1 h3)

end Strzalecki.RandomUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The deterministic utility is not identified

Strzalecki, *Stochastic Choice Theory*, Section 2.4 (pp. 26-28): the distribution over utilities is
never identified; in additive random utility every deterministic utility can be absorbed by the
shocks; and Proposition 2.16, that this remains true if the shocks must have mean zero.

**Proposition 2.16 is false as printed.** If `x` is chosen from `{x, y}` for sure, then the mean
utility of `x` is at least that of `y`, so with mean-zero shocks `v(x) ≥ v(y)`
(`proposition_2_16_printed_false`). It is true if every alternative is chosen from `X` with positive
probability (`proposition_2_16`); positive probabilities on all pairs are not enough
(`proposition_2_16_pairs_not_enough`).

Proof of the corrected statement: take the mixture of uniform distributions on unit cubes, one for
each strict preference, that represents `ρ`. For every `x` choose a preference `o_x` with positive
probability and `x` on top. Moving the cube of `o_x` in the direction of `x` does not change its
order, and moving all cubes along the diagonal does not change any order. These movements generate
all mean vectors.
-/

namespace Strzalecki.RandomUtility

open MeasureTheory

universe u

variable {X : Type u}

/-! ### Transformations without effect on choice -/

/-- An event that happens almost surely has probability one. -/
theorem measure_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ S) : P S = 1 := by
  rw [← measure_univ (μ := P)]
  exact measure_congr (h.mono fun ω hω => propext ⟨fun _ => trivial, fun _ => hω⟩)

/-- **Adding the same number to all utilities has no effect on choice**: if `U` represents `ρ`, then
so does `U(x) + η` for every random variable `η`. The set `X` is arbitrary. -/
theorem RURep.add_common {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → X → ℝ} {ρ : SCF X}
    (h : RURep P U ρ) {η : Ω → ℝ} (hη : Measurable η) : RURep P (fun ω x => U ω x + η ω) ρ := by
  refine ⟨h.isProb, measurable_pi_iff.2 fun x => (measurable_pi_iff.1 h.measurable x).add hη,
    fun A x hx => ?_⟩
  rw [h.prob_eq A x hx]
  congr 1
  ext ω
  exact forall₂_congr fun y _ => (add_le_add_iff_right (η ω)).symm

/-- **The distribution over utilities is never identified** (Strzalecki, p. 26), because utility is
unique only ordinally: for a nonempty finite set `X` every random utility stochastic choice function
is represented by two different distributions over utilities. -/
theorem claim_2_4_utility_not_identified [Finite X] [Nonempty X] {ρ : SCF X} (h : HasRU ρ) :
    ∃ μ₁ μ₂ : Measure (X → ℝ), IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧ μ₁ ≠ μ₂ ∧
      (∀ A : Finset X, ∀ x ∈ A, ρ.P A x = μ₁.real (utilityEvent A x)) ∧
        ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = μ₂.real (utilityEvent A x) := by
  have := Fintype.ofFinite X
  obtain ⟨P, hP, -, hbd, -⟩ := proposition_1_12_moments h
  have := hP.ru.isProb
  have hr := hP.ru
  simp only [zero_add] at hr
  let c : ℝ := 2 * (Fintype.card X : ℝ) + 1
  let T : (X → ℝ) → X → ℝ := fun e x => e x + c
  have hT : Measurable T := by fun_prop
  have hr' : RURep P T ρ := hr.add_common measurable_const
  refine ⟨P, P.map T, inferInstance, inferInstance, fun he => ?_, hr.prob_eq, fun A x hx => ?_⟩
  · obtain ⟨x⟩ := ‹Nonempty X›
    have hS : MeasurableSet {e : X → ℝ | e x ≤ Fintype.card X} :=
      measurableSet_le (measurable_pi_apply x) measurable_const
    have h1 : P {e : X → ℝ | e x ≤ Fintype.card X} = 1 :=
      measure_eq_one_of_ae (hbd.mono fun e he => (le_abs_self _).trans (he x))
    have h2 : P.map T {e : X → ℝ | e x ≤ Fintype.card X} = 0 := by
      rw [Measure.map_apply hT hS]
      refine measure_eq_zero_iff_ae_notMem.2 (hbd.mono fun e he hle => ?_)
      have h3 := neg_abs_le (e x)
      have h4 := he x
      have h5 : e x + c ≤ Fintype.card X := hle
      simp only [c] at h5
      linarith
    rw [← he, h1] at h2
    exact one_ne_zero h2
  · rw [map_measureReal_apply hT (measurableSet_utilityEvent A x)]
    exact hr'.prob_eq A x hx

/-- Smoothness is preserved if constants are added to the shocks. -/
theorem IsSmooth.const_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : Ω → X → ℝ}
    (hε : Measurable ε) (h : IsSmooth P ε) (c : X → ℝ) : IsSmooth P fun ω x => c x + ε ω x := by
  intro A
  have h1 : Measurable fun ω (x : A) => ε ω x :=
    measurable_pi_iff.2 fun x => measurable_pi_iff.1 hε x
  have h2 : P.map (fun ω (x : A) => c x + ε ω x) =
      (P.map fun ω (x : A) => ε ω x).map ((fun x : A => c x) + ·) := by
    rw [Measure.map_map (measurable_const_add _) h1]
    rfl
  rw [h2, ← map_add_left_eq_self (volume : Measure (A → ℝ)) fun x : A => c x]
  exact (h A).map (measurable_const_add _)

/-- **Every deterministic utility can be absorbed by the shocks** (Strzalecki, p. 28): if
`ρ ∼ ARU(v₁, ε₁)`, then `ρ ∼ ARU(v₂, ε₂)` with `ε₂(x) = v₁(x) - v₂(x) + ε₁(x)`. The set `X` is
arbitrary. -/
theorem claim_2_4_absorb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v₁ : X → ℝ}
    {ε₁ : Ω → X → ℝ} {ρ : SCF X} (h : ARURep P v₁ ε₁ ρ) (v₂ : X → ℝ) :
    ARURep P v₂ (fun ω x => v₁ x - v₂ x + ε₁ ω x) ρ := by
  refine ⟨?_, h.smooth.const_add h.measurable fun x => v₁ x - v₂ x⟩
  have h1 : (fun ω x => v₂ x + (v₁ x - v₂ x + ε₁ ω x)) = fun ω x => v₁ x + ε₁ ω x := by
    funext ω x
    ring
  rw [h1]
  exact h.ru

/-! ### Unit boxes -/

/-- The uniform distribution on the open unit box with lower corner `a`. -/
noncomputable def unitBox [Fintype X] (a : X → ℝ) : Measure (X → ℝ) :=
  volume.restrict (Set.univ.pi fun x => Set.Ioo (a x) (a x + 1))

/-- It is a product measure. -/
theorem unitBox_eq_pi [Fintype X] (a : X → ℝ) :
    unitBox a = Measure.pi fun x => volume.restrict (Set.Ioo (a x) (a x + 1)) := by
  rw [unitBox, volume_pi, Measure.restrict_pi_pi]

theorem isProbabilityMeasure_unitInterval (c : ℝ) :
    IsProbabilityMeasure (volume.restrict (Set.Ioo c (c + 1))) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; simp⟩

theorem isProbabilityMeasure_unitBox [Fintype X] (a : X → ℝ) :
    IsProbabilityMeasure (unitBox a) := by
  have := fun x => isProbabilityMeasure_unitInterval (a x)
  rw [unitBox_eq_pi]
  infer_instance

/-- Points of the box. -/
theorem ae_unitBox [Fintype X] (a : X → ℝ) :
    ∀ᵐ e ∂unitBox a, ∀ x, a x < e x ∧ e x < a x + 1 := by
  have h : MeasurableSet (Set.univ.pi fun x => Set.Ioo (a x) (a x + 1)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  filter_upwards [ae_restrict_mem h] with e he x
  exact he x (Set.mem_univ x)

/-- Coordinates are integrable on the box. -/
theorem integrable_unitBox [Fintype X] (a : X → ℝ) (x : X) :
    Integrable (fun e => e x) (unitBox a) := by
  have := isProbabilityMeasure_unitBox a
  refine Integrable.of_bound (C := |a x| + 1) (measurable_pi_apply x).aestronglyMeasurable ?_
  filter_upwards [ae_unitBox a] with e he
  rw [Real.norm_eq_abs, abs_le]
  have h1 := neg_abs_le (a x)
  have h2 := le_abs_self (a x)
  have h3 := he x
  constructor <;> linarith

/-- The mean of a coordinate on the box. -/
theorem integral_unitBox [Fintype X] (a : X → ℝ) (x : X) :
    ∫ e, e x ∂unitBox a = a x + 1 / 2 := by
  have := fun x => isProbabilityMeasure_unitInterval (a x)
  rw [unitBox_eq_pi, integral_comp_eval (μ := fun x => volume.restrict (Set.Ioo (a x) (a x + 1)))
    (f := fun t : ℝ => t) measurable_id.aestronglyMeasurable, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith), integral_id]
  ring

/-! ### Proposition 2.16 -/

/-- The mixture of the uniform distributions on the boxes with corners `a o` and weights `ν o`. -/
noncomputable def boxMixture [Fintype X] [DecidableEq X]
    (ν : CE.StochasticChoice.StrictUtility X → ℝ)
    (a : CE.StochasticChoice.StrictUtility X → X → ℝ) : Measure (X → ℝ) :=
  ∑ o, ENNReal.ofReal (ν o) • unitBox (a o)

/-- **Additive random utility from a mixture of boxes.** If `ν` represents `ρ` and the box with
corner `a o` lies in the cone of utilities with the order `o`, then the mixture represents `ρ`, with
any `v` and the shocks `e - v`; the shocks are integrable and their means are explicit. -/
theorem boxMixture_represents [Fintype X] [DecidableEq X]
    {ν : CE.StochasticChoice.StrictUtility X → ℝ} {ρ : SCF X} (h : PreferenceRep ν ρ)
    {a : CE.StochasticChoice.StrictUtility X → X → ℝ}
    (ha : ∀ o x y, o y < o x → a o y + 1 ≤ a o x) (v : X → ℝ) :
    ARURep (boxMixture ν a) v (fun e x => e x - v x) ρ ∧ ∀ x,
      Integrable (fun e => e x - v x) (boxMixture ν a) ∧
        ∫ e, (e x - v x) ∂boxMixture ν a = ∑ o, ν o * (a o x + 1 / 2) - v x := by
  have hp := fun o => isProbabilityMeasure_unitBox (a o)
  have happ : ∀ S, boxMixture ν a S = ∑ o, ENNReal.ofReal (ν o) * unitBox (a o) S := fun S => by
    simp only [boxMixture, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      smul_eq_mul]
  have hprob : IsProbabilityMeasure (boxMixture ν a) := by
    refine ⟨?_⟩
    rw [happ]
    simp only [measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => h.1.1 o, h.1.2, ENNReal.ofReal_one]
  have hord : ∀ o, ∀ᵐ e ∂unitBox (a o), ∀ x y, e y ≤ e x ↔ o y ≤ o x := by
    intro o
    filter_upwards [ae_unitBox (a o)] with e he x y
    have key : ∀ x y, o x < o y → e x < e y := fun x y hxy =>
      (he x).2.trans_le ((ha o y x hxy).trans (he y).1.le)
    constructor
    · exact fun hle => not_lt.1 fun hlt => absurd hle (not_le.2 (key x y hlt))
    · intro hle
      rcases hle.lt_or_eq with hlt | heq
      · exact (key y x hlt).le
      · rw [o.injective heq]
  have hac : boxMixture ν a ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun S _ hS => ?_
    rw [happ]
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [unitBox, Measure.absolutelyContinuous_restrict hS, mul_zero]
  have hreal : ∀ (A : Finset X) (x : X), (boxMixture ν a).real (utilityEvent A x) =
      ∑ o : CE.StochasticChoice.StrictUtility X with ∀ y ∈ A, o y ≤ o x, ν o := by
    intro A x
    have h1 : boxMixture ν a (utilityEvent A x) = ENNReal.ofReal
        (∑ o : CE.StochasticChoice.StrictUtility X with ∀ y ∈ A, o y ≤ o x, ν o) := by
      rw [happ, ENNReal.ofReal_sum_of_nonneg fun o _ => h.1.1 o, Finset.sum_filter]
      refine Finset.sum_congr rfl fun o _ => ?_
      by_cases hq : ∀ y ∈ A, o y ≤ o x
      · have h2 : unitBox (a o) (utilityEvent A x) = 1 := by
          refine measure_eq_one_of_ae ?_
          filter_upwards [hord o] with e he y hy
          exact (he x y).2 (hq y hy)
        rw [h2, mul_one, ite_eq_left hq]
      · have h2 : unitBox (a o) (utilityEvent A x) = 0 := by
          refine measure_eq_zero_iff_ae_notMem.2 ?_
          filter_upwards [hord o] with e he hmem
          exact hq fun y hy => (he x y).1 (hmem y hy)
        rw [h2, mul_zero, ite_eq_right hq]
    rw [measureReal_def, h1, ENNReal.toReal_ofReal (Finset.sum_nonneg fun o _ => h.1.1 o)]
  have hid : RURep (boxMixture ν a) (fun e => e) ρ :=
    ⟨hprob, measurable_id, fun A x hx => (h.2 A trivial x hx).trans (hreal A x).symm⟩
  have hsm : IsSmooth (boxMixture ν a) fun e : X → ℝ => e := by
    rw [isSmooth_iff measurable_id', Measure.map_id']
    exact hac
  have hint : ∀ x, Integrable (fun e : X → ℝ => e x) (boxMixture ν a) := fun x =>
    integrable_finsetSum_measure.2 fun o _ =>
      (integrable_unitBox (a o) x).smul_measure ENNReal.ofReal_ne_top
  refine ⟨?_, fun x => ⟨(hint x).sub (integrable_const _), ?_⟩⟩
  · have h1 : ARURep (boxMixture ν a) (fun _ => 0) (fun e => e) ρ := by
      refine ⟨?_, hsm⟩
      simp only [zero_add]
      exact hid
    have h2 := claim_2_4_absorb h1 v
    have h3 : (fun (e : X → ℝ) x => 0 - v x + e x) = fun e x => e x - v x := by
      funext e x
      ring
    rwa [h3] at h2
  · rw [integral_sub (hint x) (integrable_const _), integral_const, probReal_univ, one_smul]
    congr 1
    rw [boxMixture, integral_finsetSum_measure fun o _ =>
      (integrable_unitBox (a o) x).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [integral_smul_measure, integral_unitBox, ENNReal.toReal_ofReal (h.1.1 o), smul_eq_mul]

/-- **Proposition 2.16, corrected** (Strzalecki, p. 28; Koning and Ridder). Let `X` be finite and
`ρ ∼ ARU(v₁, ε₁)`, and let every alternative be chosen from `X` with positive probability. Then for
every `v₂` there are shocks `ε₂` with mean zero and `ρ ∼ ARU(v₂, ε₂)`. (The shocks `ε₂` are defined
on their own probability space, `ℝ^X`.) -/
theorem proposition_2_16 [Fintype X] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v₁ : X → ℝ}
    {ε₁ : Ω → X → ℝ} {ρ : SCF X} (h : ARURep P v₁ ε₁ ρ) (hpos : ∀ x, 0 < ρ.P Finset.univ x)
    (v₂ : X → ℝ) : ∃ (P₂ : Measure (X → ℝ)) (ε₂ : (X → ℝ) → X → ℝ), ARURep P₂ v₂ ε₂ ρ ∧
      ∀ x, Integrable (fun e => ε₂ e x) P₂ ∧ ∫ e, ε₂ e x ∂P₂ = 0 := by
  classical
  obtain ⟨ν, hν⟩ := h.ru.hasPreferenceRep
  have h1 : ∀ x, ∃ o, 0 < ν o ∧ ∀ y, o y ≤ o x := by
    intro x
    by_contra hn
    push Not at hn
    have h2 := PreferenceRep.eq_sum_bestEvent hν (Finset.mem_univ x)
    rw [Finset.sum_eq_zero fun o ho => ?_] at h2
    · exact (hpos x).ne' h2
    · refine le_antisymm (not_lt.1 fun h3 => ?_) (hν.1.1 o)
      obtain ⟨y, hy⟩ := hn o h3
      exact absurd (mem_bestEvent.1 ho y (Finset.mem_univ y)) (not_le.2 hy)
  choose p hp0 hp using h1
  let m : X → ℝ := fun x => ∑ o, ν o * (((o x : ℕ) : ℝ) + 1 / 2)
  let s : ℝ := -∑ x, |v₂ x - m x|
  have hs : ∀ x, 0 ≤ v₂ x - m x - s := by
    intro x
    have h2 := Finset.single_le_sum (f := fun x => |v₂ x - m x|) (fun y _ => abs_nonneg _)
      (Finset.mem_univ x)
    have h3 := neg_abs_le (v₂ x - m x)
    simp only [s]
    linarith
  let t : X → ℝ := fun x => (v₂ x - m x - s) / ν (p x)
  let a : CE.StochasticChoice.StrictUtility X → X → ℝ := fun o x =>
    ((o x : ℕ) : ℝ) + (s + if o = p x then t x else 0)
  have ha : ∀ o x y, o y < o x → a o y + 1 ≤ a o x := by
    intro o x y hxy
    have h2 : o ≠ p y := fun he => absurd (hp y x) (not_le.2 (he ▸ hxy))
    have h3 : 0 ≤ if o = p x then t x else 0 := by
      split_ifs
      · exact div_nonneg (hs x) (hp0 x).le
      · exact le_rfl
    have h4 : ((o y : ℕ) : ℝ) + 1 ≤ (o x : ℕ) := by exact_mod_cast hxy
    simp only [a, ite_eq_right h2]
    linarith
  obtain ⟨h2, h3⟩ := boxMixture_represents hν ha v₂
  refine ⟨_, _, h2, fun x => ⟨(h3 x).1, ?_⟩⟩
  rw [(h3 x).2]
  have h4 : ∑ o, ν o * (a o x + 1 / 2) = m x + s + ν (p x) * t x := by
    have h5 : ∀ o, ν o * (a o x + 1 / 2) =
        ν o * (((o x : ℕ) : ℝ) + 1 / 2) + ν o * s + if o = p x then ν o * t x else 0 := by
      intro o
      simp only [a]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun o _ => h5 o, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hν.1.2, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), one_mul]
  have h6 : ν (p x) * t x = v₂ x - m x - s := mul_div_cancel₀ _ (hp0 x).ne'
  rw [h4, h6]
  ring

/-- **The hypothesis of Proposition 2.16 holds for every logit model.** -/
theorem proposition_2_16_instance [Fintype X] (v₁ : X → ℝ) : ∃ ρ : SCF X, HasARU ρ ∧
    (∀ x, 0 < ρ.P Finset.univ x) ∧ ∀ v₂ : X → ℝ, ∃ (P₂ : Measure (X → ℝ))
      (ε₂ : (X → ℝ) → X → ℝ), ARURep P₂ v₂ ε₂ ρ ∧
        ∀ x, Integrable (fun e => ε₂ e x) P₂ ∧ ∫ e, ε₂ e x ∂P₂ = 0 := by
  obtain ⟨ρ, ⟨Ω, m, P, v, ε, h, -⟩, hf⟩ := claim_1_7_logit_exists v₁
  have hpos : ∀ x, 0 < ρ.P Finset.univ x := fun x => by
    rw [hf _ x (Finset.mem_univ x)]
    exact div_pos (Real.exp_pos _)
      (Finset.sum_pos (fun y _ => Real.exp_pos _) ⟨x, Finset.mem_univ x⟩)
  exact ⟨ρ, ⟨Ω, m, P, v, ε, h⟩, hpos, proposition_2_16 h hpos⟩

/-- An event with probability one happens almost surely. -/
theorem ae_mem_of_real_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Set Ω} (hS : MeasurableSet S) (h : P.real S = 1) :
    ∀ᵐ ω ∂P, ω ∈ S := by
  have h1 : P.real Sᶜ = 0 := by rw [probReal_compl_eq_one_sub hS, h, sub_self]
  rw [measureReal_eq_zero_iff] at h1
  exact (measure_eq_zero_iff_ae_notMem.1 h1).mono fun ω hω => not_not.1 hω

/-- With integrable shocks of mean zero the mean utility is `v`. -/
theorem integral_add_shock {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {e : Ω → ℝ} (he : Integrable e P) (h0 : ∫ ω, e ω ∂P = 0) (c : ℝ) :
    Integrable (fun ω => c + e ω) P ∧ ∫ ω, (c + e ω) ∂P = c := by
  refine ⟨(integrable_const c).add he, ?_⟩
  rw [integral_add (integrable_const c) he, h0]
  simp

/-- The strict preference `0 ≻ 1` on `{0, 1}`. -/
def firstBest : CE.StochasticChoice.StrictUtility (Fin 2) := (Equiv.swap 0 1 : Equiv.Perm (Fin 2))

/-- **Proposition 2.16 is false as printed** (Strzalecki, p. 28). On `X = {0, 1}` the stochastic
choice function that always chooses `0` has an additive random utility representation, but for
`v₂(0) = 0`, `v₂(1) = 1` there is no representation with shocks of mean zero. -/
theorem proposition_2_16_printed_false : ∃ ρ : SCF (Fin 2), HasARU ρ ∧
    ¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → Fin 2 → ℝ),
      ARURep P ![0, 1] ε ρ ∧ ∀ x, Integrable (fun ω => ε ω x) P ∧ ∫ ω, ε ω x ∂P = 0 := by
  have hd : CE.StochasticChoice.IsPreferenceDistribution
      (mixPreference (fun _ : Fin 1 => 1) fun _ => firstBest) :=
    isPreferenceDistribution_mixPreference (fun _ => zero_le_one) (by simp) _
  have hr := CE.StochasticChoice.inducedSystem_rationalizes _ hd
  refine ⟨CE.StochasticChoice.inducedSystem _ hd,
    (proposition_1_12 _).1 ((hasPreferenceRep_iff_hasRU _).1 ⟨_, hr⟩), ?_⟩
  rintro ⟨Ω, m, P, ε, h, hε⟩
  have := h.ru.isProb
  have h1 : P.real (argmaxEvent (fun ω x => (![0, 1] : Fin 2 → ℝ) x + ε ω x) {0, 1} 0) = 1 := by
    rw [← h.ru.prob_eq {0, 1} 0 (by decide), hr.2 _ trivial 0 (by decide), sum_mixPreference,
      Finset.sum_filter, Fin.sum_univ_one, ite_eq_left (by decide)]
  have h2 := ae_mem_of_real_eq_one (measurableSet_argmaxEvent h.ru.measurable _ _) h1
  obtain ⟨i0, e0⟩ := integral_add_shock (hε 0).1 (hε 0).2 0
  obtain ⟨i1, e1⟩ := integral_add_shock (hε 1).1 (hε 1).2 1
  have h3 := integral_mono_ae i1 i0 (h2.mono fun ω hω => by simpa using hω 1 (by decide))
  rw [e0, e1] at h3
  norm_num at h3

/-- The four strict preferences `a ≻ c ≻ b ≻ d`, `b ≻ d ≻ a ≻ c`, `a ≻ d ≻ b ≻ c` and
`b ≻ c ≻ a ≻ d` on `{a, b, c, d} = {0, 1, 2, 3}`. -/
def pairsOrder : Fin 4 → CE.StochasticChoice.StrictUtility (Fin 4) :=
  ![⟨![3, 1, 2, 0], ![3, 1, 2, 0], fun x => by revert x; decide, fun x => by revert x; decide⟩,
    ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun x => by revert x; decide, fun x => by revert x; decide⟩,
    ⟨![3, 1, 0, 2], ![2, 1, 3, 0], fun x => by revert x; decide, fun x => by revert x; decide⟩,
    ⟨![1, 3, 2, 0], ![3, 0, 2, 1], fun x => by revert x; decide, fun x => by revert x; decide⟩]

/-- **Positive probabilities on all pairs are not enough for Proposition 2.16.** For the uniform
distribution on `pairsOrder` every alternative is chosen from every pair with probability at least
`1/4`. But in every random utility representation `U(a) + U(b) ≥ U(c) + U(d)` with probability one,
so `v₂ = (0, 0, 1, 1)` is impossible with shocks of mean zero. -/
theorem proposition_2_16_pairs_not_enough : ∃ ρ : SCF (Fin 4), HasARU ρ ∧
    (∀ x y : Fin 4, x ≠ y → 1 / 4 ≤ ρ.P {x, y} x) ∧
    ¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → Fin 4 → ℝ),
      ARURep P ![0, 0, 1, 1] ε ρ ∧ ∀ x, Integrable (fun ω => ε ω x) P ∧ ∫ ω, ε ω x ∂P = 0 := by
  have hd : CE.StochasticChoice.IsPreferenceDistribution
      (mixPreference (fun _ : Fin 4 => 1 / 4) pairsOrder) :=
    isPreferenceDistribution_mixPreference (fun _ => by norm_num) (by norm_num) _
  have hr := CE.StochasticChoice.inducedSystem_rationalizes _ hd
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = CE.StochasticChoice.inducedSystem _ hd := ⟨_, rfl⟩
  rw [← hρ] at hr
  have hP : ∀ (n : ℕ) (A : Finset (Fin 4)), ∀ x ∈ A,
      (Finset.univ.filter fun i : Fin 4 => ∀ y ∈ A, pairsOrder i y ≤ pairsOrder i x).card = n →
        ρ.P A x = n / 4 := by
    intro n A x hx hn
    rw [hr.2 A trivial x hx, sum_mixPreference, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    congr 2
    rw [← hn]
    congr!
  refine ⟨ρ, (proposition_1_12 _).1 ((hasPreferenceRep_iff_hasRU _).1 ⟨_, hr⟩), fun x y hxy => ?_,
    ?_⟩
  · have h1 : ∀ x y : Fin 4, x ≠ y → 1 ≤ (Finset.univ.filter fun i : Fin 4 =>
        ∀ z ∈ ({x, y} : Finset (Fin 4)), pairsOrder i z ≤ pairsOrder i x).card := by decide
    rw [hP _ {x, y} x (by simp) rfl]
    have h2 := h1 x y hxy
    exact div_le_div_of_nonneg_right (by exact_mod_cast h2) (by norm_num)
  · rintro ⟨Ω, m, P, ε, h, hε⟩
    have := h.ru.isProb
    let U : Ω → Fin 4 → ℝ := fun ω x => (![0, 0, 1, 1] : Fin 4 → ℝ) x + ε ω x
    have hU : Measurable U := h.ru.measurable
    have hprob : ∀ A : Finset (Fin 4), ∀ x ∈ A, ρ.P A x = P.real (argmaxEvent U A x) :=
      h.ru.prob_eq
    have hzero : ∀ x : Fin 4, ρ.P Finset.univ x = 0 →
        ∀ᵐ ω ∂P, ω ∉ argmaxEvent U Finset.univ x := by
      intro x hx
      rw [hprob _ x (Finset.mem_univ x), measureReal_eq_zero_iff] at hx
      exact measure_eq_zero_iff_ae_notMem.1 hx
    have hor : ∀ x : Fin 4, x ≠ 2 → x ≠ 3 → ρ.P {x, 2} x = 3 / 4 → ρ.P {x, 3} x = 3 / 4 →
        ρ.P {x, 2, 3} x = 2 / 4 → ∀ᵐ ω ∂P, U ω 2 ≤ U ω x ∨ U ω 3 ≤ U ω x := by
      intro x _ _ h1 h2 h3
      rw [hprob _ x (by simp)] at h1 h2 h3
      have h4 := measureReal_union_add_inter (μ := P) (s := argmaxEvent U {x, 2} x)
        (measurableSet_argmaxEvent hU {x, 3} x)
      have h5 : argmaxEvent U {x, 2} x ∩ argmaxEvent U {x, 3} x = argmaxEvent U {x, 2, 3} x := by
        ext ω
        simp [argmaxEvent]
      rw [h5, h1, h2, h3] at h4
      have h6 := ae_mem_of_real_eq_one (P := P) ((measurableSet_argmaxEvent hU {x, 2} x).union
        (measurableSet_argmaxEvent hU {x, 3} x)) (by linarith)
      filter_upwards [h6] with ω hω
      exact hω.imp (fun h => h 2 (by simp)) fun h => h 3 (by simp)
    have h1 := hzero 2 (by rw [hP 0 _ 2 (by decide) (by decide)]; norm_num)
    have h2 := hzero 3 (by rw [hP 0 _ 3 (by decide) (by decide)]; norm_num)
    have h3 := hor 0 (by decide) (by decide)
      (by rw [hP 3 _ 0 (by decide) (by decide)]; norm_num)
      (by rw [hP 3 _ 0 (by decide) (by decide)]; norm_num)
      (by rw [hP 2 _ 0 (by decide) (by decide)]; norm_num)
    have h4 := hor 1 (by decide) (by decide)
      (by rw [hP 3 _ 1 (by decide) (by decide)]; norm_num)
      (by rw [hP 3 _ 1 (by decide) (by decide)]; norm_num)
      (by rw [hP 2 _ 1 (by decide) (by decide)]; norm_num)
    have h5 : ∀ᵐ ω ∂P, U ω 2 + U ω 3 ≤ U ω 0 + U ω 1 := by
      filter_upwards [h1, h2, h3, h4] with ω k1 k2 k3 k4
      obtain ⟨z, hz⟩ := Finite.exists_max (U ω)
      have z0 := hz 0
      have z1 := hz 1
      have z2 := hz 2
      have z3 := hz 3
      have hz' : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by
        have : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
        exact this z
      rcases hz' with rfl | rfl | rfl | rfl
      · rcases k4 with k4 | k4 <;> linarith
      · rcases k3 with k3 | k3 <;> linarith
      · exact absurd (fun y _ => hz y) k1
      · exact absurd (fun y _ => hz y) k2
    have key := fun x => integral_add_shock (hε x).1 (hε x).2 ((![0, 0, 1, 1] : Fin 4 → ℝ) x)
    have h6 := integral_mono_ae ((key 2).1.add (key 3).1) ((key 0).1.add (key 1).1) h5
    simp only [Pi.add_apply] at h6
    rw [integral_add (key 2).1 (key 3).1, integral_add (key 0).1 (key 1).1, (key 0).2, (key 1).2,
      (key 2).2, (key 3).2] at h6
    norm_num at h6

end Strzalecki.RandomUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A common shock does not change choice

Strzalecki, *Stochastic Choice Theory*, Section 2.4.2 (p. 28): Proposition 2.17, that adding a
random variable `η` that is the same for all alternatives to the shocks does not change the choice
probabilities, and the remark that independent shocks can in this way be made as correlated as we
want.

**Proposition 2.17 is false as printed**, because Definition 1.11 requires that the shocks have a
density and a common shock can destroy it: `η = -ε(x)` gives the shock zero to `x`
(`proposition_2_17_printed_false`). It is true for random utility without the requirement of a
density (`proposition_2_17_random_utility`), whenever the new shocks have a density
(`proposition_2_17_iff`), and in particular if `η` is independent of `ε` (`proposition_2_17`).
-/

namespace Strzalecki.RandomUtility

open MeasureTheory ProbabilityTheory

universe u

variable {X : Type u} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : X → ℝ} {ε : Ω → X → ℝ}
  {ρ : SCF X}

/-! ### Proposition 2.17 -/

/-- **Proposition 2.17 without the density** (Strzalecki, p. 28): if the random utility `v + ε`
represents `ρ`, then so does `v + ε'` with `ε'(x) = ε(x) + η`, for every random variable `η`. -/
theorem proposition_2_17_random_utility (h : RURep P (fun ω x => v x + ε ω x) ρ) {η : Ω → ℝ}
    (hη : Measurable η) : RURep P (fun ω x => v x + (ε ω x + η ω)) ρ := by
  have h1 := h.add_common hη
  have h2 : (fun ω x => v x + ε ω x + η ω) = fun ω x => v x + (ε ω x + η ω) := by
    funext ω x
    ring
  rwa [h2] at h1

/-- **Proposition 2.17, the exact condition** (Strzalecki, p. 28): if `ρ ∼ ARU(v, ε)`, then
`ρ ∼ ARU(v, ε + η)` iff the distribution of `ε + η` is smooth. -/
theorem proposition_2_17_iff (h : ARURep P v ε ρ) {η : Ω → ℝ} (hη : Measurable η) :
    ARURep P v (fun ω x => ε ω x + η ω) ρ ↔ IsSmooth P fun ω x => ε ω x + η ω :=
  ⟨fun h => h.smooth, fun hs => ⟨proposition_2_17_random_utility h.ru hη, hs⟩⟩

/-- **An independent common shock preserves smoothness.** -/
theorem IsSmooth.add_independent [IsProbabilityMeasure P] (hε : Measurable ε) (h : IsSmooth P ε)
    {η : Ω → ℝ} (hη : Measurable η) (hind : IndepFun ε η P) :
    IsSmooth P fun ω x => ε ω x + η ω := by
  intro A
  let r : (X → ℝ) → A → ℝ := fun e x => e x
  have hr : Measurable r := by fun_prop
  have h1 : Measurable fun ω => r (ε ω) := hr.comp hε
  have h2 : P.map (fun ω => (r (ε ω), η ω)) = (P.map fun ω => r (ε ω)).prod (P.map η) :=
    (indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable hη.aemeasurable).1
      (hind.comp hr measurable_id)
  let g : (A → ℝ) × ℝ → A → ℝ := fun p x => p.1 x + p.2
  have hg : Measurable g := by fun_prop
  have h3 : P.map (fun ω (x : A) => ε ω x + η ω) =
      ((P.map fun ω => r (ε ω)).prod (P.map η)).map g := by
    rw [← h2, Measure.map_map hg (h1.prodMk hη)]
    rfl
  rw [h3]
  refine Measure.AbsolutelyContinuous.mk fun S hS hS0 => ?_
  rw [Measure.map_apply hg hS, Measure.prod_apply_symm (hg hS)]
  refine (lintegral_congr fun t => ?_).trans lintegral_zero
  refine h A ?_
  exact (measure_preimage_add_right (volume : Measure (A → ℝ)) (fun _ => t) S).trans hS0

/-- **Proposition 2.17, corrected** (Strzalecki, p. 28): if `ρ ∼ ARU(v, ε)` and `η` is a random
variable that is independent of `ε`, then `ρ ∼ ARU(v, ε')` with `ε'(x) = ε(x) + η`. The set `X` is
arbitrary. -/
theorem proposition_2_17 (h : ARURep P v ε ρ) {η : Ω → ℝ} (hη : Measurable η)
    (hind : IndepFun ε η P) : ARURep P v (fun ω x => ε ω x + η ω) ρ := by
  have := h.ru.isProb
  exact (proposition_2_17_iff h hη).2 (h.smooth.add_independent h.measurable hη hind)

/-- **Proposition 2.17 is false as printed** (Strzalecki, p. 28), for every additive random utility
on a nonempty set `X`: there is a random variable `η` such that `ε + η` has no density, so that
`v + ε + η` is not an additive random utility in the sense of Definition 1.11. -/
theorem proposition_2_17_printed_false [Nonempty X] (h : ARURep P v ε ρ) :
    ∃ η : Ω → ℝ, Measurable η ∧ ¬ ARURep P v (fun ω x => ε ω x + η ω) ρ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have := h.ru.isProb
  refine ⟨fun ω => -ε ω x₀, (measurable_pi_iff.1 h.measurable x₀).neg, fun h' => ?_⟩
  have h1 : (fun ω (x : ({x₀} : Finset X)) => ε ω x + -ε ω x₀) = fun _ _ => 0 := by
    funext ω x
    rw [Finset.mem_singleton.1 x.2]
    ring
  have h2 := h'.smooth {x₀}
  rw [h1] at h2
  have : Nonempty ({x₀} : Finset X) := ⟨⟨x₀, Finset.mem_singleton_self x₀⟩⟩
  have h3 := h2 (measure_singleton (fun _ : ({x₀} : Finset X) => (0 : ℝ)))
  rw [Measure.map_apply measurable_const (measurableSet_singleton _)] at h3
  simp at h3

/-! ### Correlation -/

/-- **A common shock raises all covariances by its variance**: if `η` is independent of `ε`, then
`Cov(ε(x) + η, ε(y) + η) = Cov(ε(x), ε(y)) + Var(η)` for all `x`, `y`, also for `x = y`. -/
theorem claim_2_4_covariance [IsProbabilityMeasure P]
    (h2 : ∀ x, MemLp (fun ω => ε ω x) 2 P) {η : Ω → ℝ} (hη : Measurable η) (hη2 : MemLp η 2 P)
    (hind : IndepFun ε η P) (x y : X) :
    cov[fun ω => ε ω x + η ω, fun ω => ε ω y + η ω; P] =
      cov[fun ω => ε ω x, fun ω => ε ω y; P] + Var[η; P] := by
  have h3 : ∀ x, cov[fun ω => ε ω x, η; P] = 0 := fun x =>
    (hind.comp (measurable_pi_apply x) measurable_id).covariance_eq_zero (h2 x) hη2
  have h4 : ∀ x, (fun ω => ε ω x + η ω) = (fun ω => ε ω x) + η := fun _ => rfl
  rw [h4, h4, covariance_add_left (h2 x) hη2 ((h2 y).add hη2),
    covariance_add_right (h2 x) (h2 y) hη2, covariance_add_right hη2 (h2 y) hη2, h3,
    covariance_comm η, h3, covariance_self hη.aemeasurable]
  ring

/-- An additive random utility on a larger probability space. -/
theorem ARURep.prod (h : ARURep P v ε ρ) {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω')
    [IsProbabilityMeasure Q] : ARURep (P.prod Q) v (fun ω x => ε ω.1 x) ρ := by
  have := h.ru.isProb
  have hm : MeasurePreserving (Prod.fst : Ω × Ω' → Ω) (P.prod Q) P := measurePreserving_fst
  refine ⟨⟨inferInstance, h.ru.measurable.comp measurable_fst, fun A x hx => ?_⟩, fun A => ?_⟩
  · rw [h.ru.prob_eq A x hx]
    exact (hm.measureReal_preimage
      (measurableSet_argmaxEvent h.ru.measurable A x).nullMeasurableSet).symm
  · have h1 : Measurable fun ω (x : A) => ε ω x :=
      measurable_pi_iff.2 fun x => measurable_pi_iff.1 h.measurable x
    have h2 : (P.prod Q).map (fun ω (x : A) => ε ω.1 x) = P.map fun ω (x : A) => ε ω x := by
      rw [← hm.map_eq, Measure.map_map h1 measurable_fst, hm.map_eq]
      rfl
    rw [h2]
    exact h.smooth A

/-- **Independent shocks can be made as correlated as we want** (Strzalecki, p. 28). Let
`ρ ∼ ARU(v, ε)` with independent shocks that have the same variance `σ² > 0`. For every
`r ∈ [0, 1)` there are a larger probability space and a common shock `η` such that
`ρ ∼ ARU(v, ε + η)` and any two of the new shocks have the correlation `r`. -/
theorem claim_2_4_common_shock (h : ARURep P v ε ρ) (hind : iIndepFun (fun x ω => ε ω x) P)
    (h2 : ∀ x, MemLp (fun ω => ε ω x) 2 P) {s : ℝ} (hs : 0 < s)
    (hvar : ∀ x, Var[fun ω => ε ω x; P] = s) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ∃ (Q : Measure (Ω × ℝ)) (η : Ω × ℝ → ℝ), Measurable η ∧
      ARURep Q v (fun ω x => ε ω.1 x + η ω) ρ ∧
      (∀ x, 0 < Var[fun ω => ε ω.1 x + η ω; Q]) ∧
      ∀ x y, x ≠ y → cov[fun ω => ε ω.1 x + η ω, fun ω => ε ω.1 y + η ω; Q] /
        (√Var[fun ω => ε ω.1 x + η ω; Q] * √Var[fun ω => ε ω.1 y + η ω; Q]) = r := by
  have := h.ru.isProb
  have hr : 0 < 1 - r := by linarith
  have hw0 : 0 ≤ r * s / (1 - r) := by positivity
  let w : NNReal := ⟨r * s / (1 - r), hw0⟩
  let γ : Measure ℝ := gaussianReal 0 w
  let Q := P.prod γ
  have hA : ARURep Q v (fun ω x => ε ω.1 x) ρ := h.prod γ
  have hf : MeasurePreserving (Prod.fst : Ω × ℝ → Ω) Q P := measurePreserving_fst
  have hg : MeasurePreserving (Prod.snd : Ω × ℝ → ℝ) Q γ := measurePreserving_snd
  have hi : IndepFun (fun ω : Ω × ℝ => fun x => ε ω.1 x) Prod.snd Q :=
    indepFun_prod (X := ε) (Y := id) h.measurable measurable_id
  have hεx := fun x => measurable_pi_iff.1 h.measurable x
  have hL : ∀ x, MemLp (fun ω : Ω × ℝ => ε ω.1 x) 2 Q := fun x =>
    (h2 x).comp_measurePreserving hf
  have hLη : MemLp (Prod.snd : Ω × ℝ → ℝ) 2 Q :=
    (memLp_id_gaussianReal (μ := 0) (v := w) 2).comp_measurePreserving hg
  have hVη : Var[(Prod.snd : Ω × ℝ → ℝ); Q] = r * s / (1 - r) := by
    have h3 := variance_id_gaussianReal (μ := 0) (v := w)
    have h4 : Var[id; Q.map Prod.snd] = Var[id ∘ Prod.snd; Q] :=
      variance_map measurable_id.aemeasurable measurable_snd.aemeasurable
    rw [hg.map_eq] at h4
    exact h4.symm.trans h3
  have hVε : ∀ x, Var[fun ω : Ω × ℝ => ε ω.1 x; Q] = s := by
    intro x
    have h4 : Var[fun ω => ε ω x; Q.map Prod.fst] = Var[(fun ω => ε ω x) ∘ Prod.fst; Q] :=
      variance_map (hεx x).aemeasurable measurable_fst.aemeasurable
    rw [hf.map_eq, hvar] at h4
    exact h4.symm
  have hcov := claim_2_4_covariance (P := Q) (ε := fun ω x => ε ω.1 x) hL
    measurable_snd hLη hi
  have hV : ∀ x, Var[fun ω : Ω × ℝ => ε ω.1 x + ω.2; Q] = s / (1 - r) := by
    intro x
    have h3 := hcov x x
    have m1 : Measurable fun ω : Ω × ℝ => ε ω.1 x := (hεx x).comp measurable_fst
    have m2 : Measurable fun ω : Ω × ℝ => ε ω.1 x + ω.2 := m1.add measurable_snd
    rw [covariance_self m2.aemeasurable, covariance_self m1.aemeasurable, hVε, hVη] at h3
    rw [h3]
    field_simp
    ring
  have hpos : 0 < s / (1 - r) := div_pos hs hr
  refine ⟨Q, Prod.snd, measurable_snd, proposition_2_17 hA measurable_snd hi, fun x => ?_,
    fun x y hxy => ?_⟩
  · rw [hV]
    exact hpos
  · have h3 : cov[fun ω : Ω × ℝ => ε ω.1 x, fun ω => ε ω.1 y; Q] = 0 := by
      have h4 : IndepFun (fun ω : Ω × ℝ => ε ω.1 x) (fun ω : Ω × ℝ => ε ω.1 y) Q := by
        have h5 := hind.indepFun hxy
        rw [indepFun_iff_map_prod_eq_prod_map_map (hεx x).aemeasurable (hεx y).aemeasurable,
          ← hf.map_eq, Measure.map_map ((hεx x).prodMk (hεx y)) measurable_fst,
          Measure.map_map (hεx x) measurable_fst, Measure.map_map (hεx y) measurable_fst] at h5
        exact (indepFun_iff_map_prod_eq_prod_map_map
          ((hεx x).comp measurable_fst).aemeasurable
          ((hεx y).comp measurable_fst).aemeasurable).2 h5
      exact h4.covariance_eq_zero (hL x) (hL y)
    rw [hcov x y, h3, hVη, hV, hV, Real.mul_self_sqrt hpos.le]
    field_simp
    ring

/-- **The hypotheses of `claim_2_4_common_shock` hold for independent standard normal shocks**, on
every finite set `X` and for every `v`. -/
theorem claim_2_4_common_shock_instance [Finite X] (v : X → ℝ) :
    ∃ (P : Measure (X → ℝ)) (ρ : SCF X), ARURep P v (fun e => e) ρ ∧
      iIndepFun (fun (x : X) (e : X → ℝ) => e x) P ∧
      (∀ x, MemLp (fun e : X → ℝ => e x) 2 P) ∧ ∀ x, Var[fun e : X → ℝ => e x; P] = 1 := by
  have := Fintype.ofFinite X
  let γ : Measure ℝ := gaussianReal 0 1
  let P : Measure (X → ℝ) := Measure.pi fun _ => γ
  have hi : iIndepFun (fun (x : X) (e : X → ℝ) => e x) P :=
    iIndepFun_pi (X := fun _ => id) fun _ => measurable_id.aemeasurable
  have hm : ∀ x, MeasurePreserving (fun e : X → ℝ => e x) P γ := fun x =>
    measurePreserving_eval (fun _ => γ) x
  have hsm : IsSmooth P fun e : X → ℝ => e := by
    refine isSmooth_of_independent hi (fun x => measurable_pi_apply x) fun x => ?_
    rw [(hm x).map_eq]
    exact gaussianReal_absolutelyContinuous 0 one_ne_zero
  obtain ⟨ρ, hρ⟩ := exists_aruRep P (ε := fun e : X → ℝ => e) measurable_id hsm v
  refine ⟨P, ρ, hρ, hi, fun x => ?_, fun x => ?_⟩
  · exact (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving (hm x)
  · have h4 : Var[id; P.map fun e : X → ℝ => e x] = Var[id ∘ fun e : X → ℝ => e x; P] :=
      variance_map measurable_id.aemeasurable (measurable_pi_apply x).aemeasurable
    rw [(hm x).map_eq] at h4
    exact h4.symm.trans (variance_id_gaussianReal.trans NNReal.coe_one)

end Strzalecki.RandomUtility

set_option linter.style.longLine false
#print axioms Strzalecki.RandomUtility.Menu
#print axioms Strzalecki.RandomUtility.SCF
#print axioms Strzalecki.RandomUtility.SCF.ext_of_mem
#print axioms Strzalecki.RandomUtility.SCF.le_one
#print axioms Strzalecki.RandomUtility.SCF.singleton
#print axioms Strzalecki.RandomUtility.SCF.pair_add
#print axioms Strzalecki.RandomUtility.SCF.mk'
#print axioms Strzalecki.RandomUtility.SCF.mk'_apply
#print axioms Strzalecki.RandomUtility.scfEquiv
#print axioms Strzalecki.RandomUtility.claim_1_3_zero_outside
#print axioms Strzalecki.RandomUtility.SCF.binary
#print axioms Strzalecki.RandomUtility.SCF.binary_self
#print axioms Strzalecki.RandomUtility.SCF.binary_of_ne
#print axioms Strzalecki.RandomUtility.SCF.binary_add
#print axioms Strzalecki.RandomUtility.Positivity
#print axioms Strzalecki.RandomUtility.StrictPreference
#print axioms Strzalecki.RandomUtility.isStrictPreference_of_injective
#print axioms Strzalecki.RandomUtility.strictPreferenceEquiv
#print axioms Strzalecki.RandomUtility.strictPreferenceEquiv_apply
#print axioms Strzalecki.RandomUtility.PreferenceRep
#print axioms Strzalecki.RandomUtility.HasPreferenceRep
#print axioms Strzalecki.RandomUtility.hasPreferenceRep_iff_relations
#print axioms Strzalecki.RandomUtility.utilityEvent
#print axioms Strzalecki.RandomUtility.HasUtilityRep
#print axioms Strzalecki.RandomUtility.argmaxEvent
#print axioms Strzalecki.RandomUtility.RURep
#print axioms Strzalecki.RandomUtility.RURep.mk
#print axioms Strzalecki.RandomUtility.RURep.isProb
#print axioms Strzalecki.RandomUtility.RURep.measurable
#print axioms Strzalecki.RandomUtility.RURep.prob_eq
#print axioms Strzalecki.RandomUtility.HasRU
#print axioms Strzalecki.RandomUtility.IsProper
#print axioms Strzalecki.RandomUtility.measurableSet_utilityEvent
#print axioms Strzalecki.RandomUtility.measurableSet_argmaxEvent
#print axioms Strzalecki.RandomUtility.RURep.hasUtilityRep
#print axioms Strzalecki.RandomUtility.hasUtilityRep_iff_hasRU
#print axioms Strzalecki.RandomUtility.RURep.hasRU
#print axioms Strzalecki.RandomUtility.isProper_iff
#print axioms Strzalecki.RandomUtility.IsProper.ae_injective
#print axioms Strzalecki.RandomUtility.RURep.isProper
#print axioms Strzalecki.RandomUtility.IsProper.real_argmaxEvent
#print axioms Strzalecki.RandomUtility.IsProper.sum_real_argmaxEvent
#print axioms Strzalecki.RandomUtility.scfOfProper
#print axioms Strzalecki.RandomUtility.ruRep_scfOfProper
#print axioms Strzalecki.RandomUtility.IsSmooth
#print axioms Strzalecki.RandomUtility.ARURep
#print axioms Strzalecki.RandomUtility.ARURep.mk
#print axioms Strzalecki.RandomUtility.ARURep.ru
#print axioms Strzalecki.RandomUtility.ARURep.smooth
#print axioms Strzalecki.RandomUtility.HasARU
#print axioms Strzalecki.RandomUtility.ARURep.measurable
#print axioms Strzalecki.RandomUtility.HasARU.hasRU
#print axioms Strzalecki.RandomUtility.isSmooth_iff
#print axioms Strzalecki.RandomUtility.isSmooth_iff_density
#print axioms Strzalecki.RandomUtility.HasPositiveDensity
#print axioms Strzalecki.RandomUtility.HasPositiveDensity.isSmooth
#print axioms Strzalecki.RandomUtility.volume_hyperplane
#print axioms Strzalecki.RandomUtility.IsSmooth.isProper
#print axioms Strzalecki.RandomUtility.exists_aruRep
#print axioms Strzalecki.RandomUtility.finiteLaw
#print axioms Strzalecki.RandomUtility.finiteLaw_real
#print axioms Strzalecki.RandomUtility.finiteLaw_real_setOf
#print axioms Strzalecki.RandomUtility.isProbabilityMeasure_finiteLaw
#print axioms Strzalecki.RandomUtility.proposition_1_9_i_ii
#print axioms Strzalecki.RandomUtility.RURep.hasPreferenceRep
#print axioms Strzalecki.RandomUtility.proposition_1_9
#print axioms Strzalecki.RandomUtility.hasPreferenceRep_iff_hasRU
#print axioms Strzalecki.RandomUtility.claim_1_5_event_max
#print axioms Strzalecki.RandomUtility.claim_1_5_open
#print axioms Strzalecki.RandomUtility.claim_1_5_discrete
#print axioms Strzalecki.RandomUtility.exists_top_strictUtility
#print axioms Strzalecki.RandomUtility.mixPreference
#print axioms Strzalecki.RandomUtility.sum_mixPreference
#print axioms Strzalecki.RandomUtility.isPreferenceDistribution_mixPreference
#print axioms Strzalecki.RandomUtility.claim_1_5_one_menu
#print axioms Strzalecki.RandomUtility.claim_1_5_menu_dependent
#print axioms Strzalecki.RandomUtility.claim_1_5_invariance_has_content
#print axioms Strzalecki.RandomUtility.nonempty_strictPreference
#print axioms Strzalecki.RandomUtility.claim_1_5_countable
#print axioms Strzalecki.RandomUtility.ChoiceFunction
#print axioms Strzalecki.RandomUtility.ChoiceFunction.mk
#print axioms Strzalecki.RandomUtility.ChoiceFunction.choice
#print axioms Strzalecki.RandomUtility.ChoiceFunction.mem
#print axioms Strzalecki.RandomUtility.SenAlpha
#print axioms Strzalecki.RandomUtility.RepresentsChoice
#print axioms Strzalecki.RandomUtility.claim_1_2_pairs_triples
#print axioms Strzalecki.RandomUtility.proposition_1_2
#print axioms Strzalecki.RandomUtility.claim_1_2_irrational
#print axioms Strzalecki.RandomUtility.exists_top_strictPreference
#print axioms Strzalecki.RandomUtility.claim_1_2_menu_dependent
#print axioms Strzalecki.RandomUtility.claim_1_2_correspondence
#print axioms Strzalecki.RandomUtility.claim_1_2_utility_exists
#print axioms Strzalecki.RandomUtility.claim_1_2_lexicographic
#print axioms Strzalecki.RandomUtility.claim_1_2_monotone_transform
#print axioms Strzalecki.RandomUtility.proposition_1_3
#print axioms Strzalecki.RandomUtility.claim_1_2_intensity
#print axioms Strzalecki.RandomUtility.claim_1_2_intensity_printed_false
#print axioms Strzalecki.RandomUtility.maximizers
#print axioms Strzalecki.RandomUtility.mem_maximizers
#print axioms Strzalecki.RandomUtility.maximizers_nonempty
#print axioms Strzalecki.RandomUtility.uniformChoice
#print axioms Strzalecki.RandomUtility.UniformTieRep
#print axioms Strzalecki.RandomUtility.UniformTieRep.mk
#print axioms Strzalecki.RandomUtility.UniformTieRep.isProb
#print axioms Strzalecki.RandomUtility.UniformTieRep.measurable
#print axioms Strzalecki.RandomUtility.UniformTieRep.prob_eq
#print axioms Strzalecki.RandomUtility.tieEvent
#print axioms Strzalecki.RandomUtility.TieBreakerRep
#print axioms Strzalecki.RandomUtility.TieBreakerRep.mk
#print axioms Strzalecki.RandomUtility.TieBreakerRep.isProb
#print axioms Strzalecki.RandomUtility.TieBreakerRep.isProb_tie
#print axioms Strzalecki.RandomUtility.TieBreakerRep.measurable
#print axioms Strzalecki.RandomUtility.TieBreakerRep.measurable_tie
#print axioms Strzalecki.RandomUtility.TieBreakerRep.proper
#print axioms Strzalecki.RandomUtility.TieBreakerRep.prob_eq
#print axioms Strzalecki.RandomUtility.measurableSet_maximizers
#print axioms Strzalecki.RandomUtility.uniformChoice_nonneg
#print axioms Strzalecki.RandomUtility.sum_uniformChoice
#print axioms Strzalecki.RandomUtility.uniformChoice_le_one
#print axioms Strzalecki.RandomUtility.measurable_uniformChoice
#print axioms Strzalecki.RandomUtility.integrable_uniformChoice
#print axioms Strzalecki.RandomUtility.claim_1_6_uniform_well_defined
#print axioms Strzalecki.RandomUtility.measurableSet_tieEvent
#print axioms Strzalecki.RandomUtility.real_tieEvent
#print axioms Strzalecki.RandomUtility.claim_1_6_gp_well_defined
#print axioms Strzalecki.RandomUtility.RURep.uniformTieRep
#print axioms Strzalecki.RandomUtility.claim_1_6_uniform_order
#print axioms Strzalecki.RandomUtility.exists_uniform_tieBreaker
#print axioms Strzalecki.RandomUtility.UniformTieRep.exists_tieBreaker
#print axioms Strzalecki.RandomUtility.card_worse_le_iff
#print axioms Strzalecki.RandomUtility.TieBreakerRep.hasRU
#print axioms Strzalecki.RandomUtility.proposition_1_10
#print axioms Strzalecki.RandomUtility.proposition_1_10_printed_false
#print axioms Strzalecki.RandomUtility.proposition_1_10_improper_gp
#print axioms Strzalecki.RandomUtility.claim_1_6_double_count
#print axioms Strzalecki.RandomUtility.claim_1_6_tie_union
#print axioms Strzalecki.RandomUtility.claim_1_6_tie_iff
#print axioms Strzalecki.RandomUtility.claim_1_6_continuous_not_injective
#print axioms Strzalecki.RandomUtility.claim_1_6_continuous_ties
#print axioms Strzalecki.RandomUtility.claim_1_6_linear_utilities
#print axioms Strzalecki.RandomUtility.absolutelyContinuous_of_map_equiv
#print axioms Strzalecki.RandomUtility.absolutelyContinuous_pi_fin
#print axioms Strzalecki.RandomUtility.absolutelyContinuous_pi
#print axioms Strzalecki.RandomUtility.map_restrict_independent
#print axioms Strzalecki.RandomUtility.isSmooth_of_independent
#print axioms Strzalecki.RandomUtility.hasPositiveDensity_iff
#print axioms Strzalecki.RandomUtility.hasPositiveDensity_of_independent
#print axioms Strzalecki.RandomUtility.gumbel_absolutelyContinuous
#print axioms Strzalecki.RandomUtility.volume_absolutelyContinuous_gumbel
#print axioms Strzalecki.RandomUtility.orderCube
#print axioms Strzalecki.RandomUtility.measurableSet_orderCube
#print axioms Strzalecki.RandomUtility.volume_orderCube
#print axioms Strzalecki.RandomUtility.le_iff_of_mem_orderCube
#print axioms Strzalecki.RandomUtility.cubeMixture
#print axioms Strzalecki.RandomUtility.cubeMixture_apply
#print axioms Strzalecki.RandomUtility.cubeMixture_absolutelyContinuous
#print axioms Strzalecki.RandomUtility.cubeMixture_real
#print axioms Strzalecki.RandomUtility.isProbabilityMeasure_cubeMixture
#print axioms Strzalecki.RandomUtility.proposition_1_12_moments
#print axioms Strzalecki.RandomUtility.proposition_1_12
#print axioms Strzalecki.RandomUtility.claim_1_7_discrete_shocks
#print axioms Strzalecki.RandomUtility.HasLogitRep
#print axioms Strzalecki.RandomUtility.HasProbitRep
#print axioms Strzalecki.RandomUtility.map_eq_gumbel
#print axioms Strzalecki.RandomUtility.claim_1_7_gumbel_smooth
#print axioms Strzalecki.RandomUtility.claim_1_7_logit_formula
#print axioms Strzalecki.RandomUtility.claim_1_7_logit_exists
#print axioms Strzalecki.RandomUtility.HasPositiveDensity.real_pos
#print axioms Strzalecki.RandomUtility.claim_1_7_positive_density
#print axioms Strzalecki.RandomUtility.claim_A_1_strict
#print axioms Strzalecki.RandomUtility.claim_1_7_positivity_approximation
#print axioms Strzalecki.RandomUtility.claim_1_7_likelihood_pos
#print axioms Strzalecki.RandomUtility.claim_1_7_likelihood_iff
#print axioms Strzalecki.RandomUtility.exampleA1Order
#print axioms Strzalecki.RandomUtility.exampleA1Law
#print axioms Strzalecki.RandomUtility.example_A_1_law
#print axioms Strzalecki.RandomUtility.exampleA1
#print axioms Strzalecki.RandomUtility.example_A_1
#print axioms Strzalecki.RandomUtility.normalCDF
#print axioms Strzalecki.RandomUtility.normalCDF_eq_cdf
#print axioms Strzalecki.RandomUtility.hasDerivAt_normalCDF
#print axioms Strzalecki.RandomUtility.continuous_normalCDF
#print axioms Strzalecki.RandomUtility.strictMono_normalCDF
#print axioms Strzalecki.RandomUtility.normalCDF_neg
#print axioms Strzalecki.RandomUtility.normalCDF_zero
#print axioms Strzalecki.RandomUtility.normalCDF_mem_Ioo
#print axioms Strzalecki.RandomUtility.exists_normalCDF_eq
#print axioms Strzalecki.RandomUtility.IsThurstone
#print axioms Strzalecki.RandomUtility.example_1_15_exists
#print axioms Strzalecki.RandomUtility.example_1_15_probit
#print axioms Strzalecki.RandomUtility.normal_difference
#print axioms Strzalecki.RandomUtility.example_1_15
#print axioms Strzalecki.RandomUtility.example_1_15_monotone
#print axioms Strzalecki.RandomUtility.example_1_15_s_shape_linear
#print axioms Strzalecki.RandomUtility.example_1_15_log
#print axioms Strzalecki.RandomUtility.example_1_15_s_shape_log
#print axioms Strzalecki.RandomUtility.jumpPerception
#print axioms Strzalecki.RandomUtility.example_1_15_s_shape_printed_false
#print axioms Strzalecki.RandomUtility.example_1_15_diminishing
#print axioms Strzalecki.RandomUtility.example_1_15_interquartile
#print axioms Strzalecki.RandomUtility.example_1_15_unique
#print axioms Strzalecki.RandomUtility.example_1_15_no_dependence
#print axioms Strzalecki.RandomUtility.example_1_15_random_menu
#print axioms Strzalecki.RandomUtility.weighingPayoff
#print axioms Strzalecki.RandomUtility.claim_1_7_probit_in_payoffs
#print axioms Strzalecki.RandomUtility.claim_1_7_probit_in_payoffs_monotone
#print axioms Strzalecki.RandomUtility.socialSurplus
#print axioms Strzalecki.RandomUtility.mistakeValue
#print axioms Strzalecki.RandomUtility.claim_1_8_integrable
#print axioms Strzalecki.RandomUtility.claim_1_8_aru
#print axioms Strzalecki.RandomUtility.claim_1_8_best_item
#print axioms Strzalecki.RandomUtility.claim_1_8_mono
#print axioms Strzalecki.RandomUtility.claim_1_8_mistakes
#print axioms Strzalecki.RandomUtility.claim_1_8_difference
#print axioms Strzalecki.RandomUtility.Regularity
#print axioms Strzalecki.RandomUtility.regularity_iff
#print axioms Strzalecki.RandomUtility.deterministicSCF
#print axioms Strzalecki.RandomUtility.deterministicSCF_eq_one
#print axioms Strzalecki.RandomUtility.deterministicSCF_eq_zero
#print axioms Strzalecki.RandomUtility.claim_2_2_deterministic
#print axioms Strzalecki.RandomUtility.claim_2_2_deterministic_iff
#print axioms Strzalecki.RandomUtility.claim_2_2_event_antitone
#print axioms Strzalecki.RandomUtility.proposition_2_2
#print axioms Strzalecki.RandomUtility.claim_2_2_footnote_2
#print axioms Strzalecki.RandomUtility.claim_2_2_refutation
#print axioms Strzalecki.RandomUtility.example_2_4
#print axioms Strzalecki.RandomUtility.jamMenu
#print axioms Strzalecki.RandomUtility.jamChoice
#print axioms Strzalecki.RandomUtility.example_2_4_instance
#print axioms Strzalecki.RandomUtility.example_2_5
#print axioms Strzalecki.RandomUtility.decoyChoice
#print axioms Strzalecki.RandomUtility.example_2_5_instance
#print axioms Strzalecki.RandomUtility.bestEvent
#print axioms Strzalecki.RandomUtility.mem_bestEvent
#print axioms Strzalecki.RandomUtility.claim_2_3_partition
#print axioms Strzalecki.RandomUtility.PreferenceRep.eq_sum_bestEvent
#print axioms Strzalecki.RandomUtility.Supermodularity
#print axioms Strzalecki.RandomUtility.claim_2_3_supermodular_form
#print axioms Strzalecki.RandomUtility.claim_2_3_supermodularity
#print axioms Strzalecki.RandomUtility.moebiusSum
#print axioms Strzalecki.RandomUtility.moebiusSum_eq
#print axioms Strzalecki.RandomUtility.sum_supersets_eq
#print axioms Strzalecki.RandomUtility.sum_moebiusSum
#print axioms Strzalecki.RandomUtility.sum_supersets_split
#print axioms Strzalecki.RandomUtility.eq_of_sum_supersets
#print axioms Strzalecki.RandomUtility.claim_2_3_moebius
#print axioms Strzalecki.RandomUtility.claim_2_3_moebius_poset
#print axioms Strzalecki.RandomUtility.bmPolynomial
#print axioms Strzalecki.RandomUtility.bmPolynomial_eq_blockMarschak
#print axioms Strzalecki.RandomUtility.BlockMarschakAxiom
#print axioms Strzalecki.RandomUtility.blockMarschakAxiom_iff
#print axioms Strzalecki.RandomUtility.claim_2_3_recursive
#print axioms Strzalecki.RandomUtility.starEvent
#print axioms Strzalecki.RandomUtility.starEvent_eq_rankedAfter
#print axioms Strzalecki.RandomUtility.mem_starEvent
#print axioms Strzalecki.RandomUtility.claim_2_3_star_events
#print axioms Strzalecki.RandomUtility.equation_2_1
#print axioms Strzalecki.RandomUtility.claim_2_3_equation_2_1_iff
#print axioms Strzalecki.RandomUtility.theorem_2_9
#print axioms Strzalecki.RandomUtility.blockMarschakAxiom_iff_hasRU
#print axioms Strzalecki.RandomUtility.blockMarschak_card_le_one
#print axioms Strzalecki.RandomUtility.blockMarschak_pair
#print axioms Strzalecki.RandomUtility.bmPolynomial_singleton
#print axioms Strzalecki.RandomUtility.blockMarschakAxiom_of_two_le
#print axioms Strzalecki.RandomUtility.hasRU_iff_of_card_le_four
#print axioms Strzalecki.RandomUtility.claim_2_2_three
#print axioms Strzalecki.RandomUtility.proposition_2_3
#print axioms Strzalecki.RandomUtility.proposition_2_3_formula
#print axioms Strzalecki.RandomUtility.proposition_2_3_distribution
#print axioms Strzalecki.RandomUtility.proposition_2_13
#print axioms Strzalecki.RandomUtility.proposition_2_7
#print axioms Strzalecki.RandomUtility.claim_2_2_not_sufficient
#print axioms Strzalecki.RandomUtility.fiveWeight
#print axioms Strzalecki.RandomUtility.sum_fiveWeight
#print axioms Strzalecki.RandomUtility.fiveWeight_regular
#print axioms Strzalecki.RandomUtility.fiveWeight_supermodular
#print axioms Strzalecki.RandomUtility.fiveExample
#print axioms Strzalecki.RandomUtility.claim_2_3_five
#print axioms Strzalecki.RandomUtility.choiceIndicator
#print axioms Strzalecki.RandomUtility.ARSP
#print axioms Strzalecki.RandomUtility.arsp_iff
#print axioms Strzalecki.RandomUtility.Coherency
#print axioms Strzalecki.RandomUtility.Coherency.of_fintype
#print axioms Strzalecki.RandomUtility.claim_2_3_coherency_blockMarschak
#print axioms Strzalecki.RandomUtility.HasRUOn
#print axioms Strzalecki.RandomUtility.exists_strictUtility_refining
#print axioms Strzalecki.RandomUtility.ae_unique_of_sum_eq_one
#print axioms Strzalecki.RandomUtility.HasRUOn.coherency
#print axioms Strzalecki.RandomUtility.Coherency.rationalizable
#print axioms Strzalecki.RandomUtility.rationalizable_iff_extension
#print axioms Strzalecki.RandomUtility.HasRU.hasRUOn
#print axioms Strzalecki.RandomUtility.theorem_2_12_domain
#print axioms Strzalecki.RandomUtility.hasRUOn_univ
#print axioms Strzalecki.RandomUtility.theorem_2_12
#print axioms Strzalecki.RandomUtility.theorem_2_12_domain_instance
#print axioms Strzalecki.RandomUtility.ItemMenu
#print axioms Strzalecki.RandomUtility.claim_2_3_convex_hull
#print axioms Strzalecki.RandomUtility.claim_2_3_natural_weights
#print axioms Strzalecki.RandomUtility.isCompact_convexHull_pi
#print axioms Strzalecki.RandomUtility.claim_2_3_hull_criterion
#print axioms Strzalecki.RandomUtility.claim_2_3_hull_criterion_finite
#print axioms Strzalecki.RandomUtility.claim_2_3_hull_criterion_printed_false
#print axioms Strzalecki.RandomUtility.claim_2_3_natural_not_general
#print axioms Strzalecki.RandomUtility.ite_eq_ite_of_iff
#print axioms Strzalecki.RandomUtility.claim_2_4_star_identified
#print axioms Strzalecki.RandomUtility.kthBestEvent
#print axioms Strzalecki.RandomUtility.claim_2_4_kth_best
#print axioms Strzalecki.RandomUtility.proposition_2_15
#print axioms Strzalecki.RandomUtility.fishburnOrder
#print axioms Strzalecki.RandomUtility.fishburnLaw₁
#print axioms Strzalecki.RandomUtility.fishburnLaw₂
#print axioms Strzalecki.RandomUtility.fishburnOrder_spec
#print axioms Strzalecki.RandomUtility.example_2_14
#print axioms Strzalecki.RandomUtility.claim_2_4_pairs
#print axioms Strzalecki.RandomUtility.Crossing
#print axioms Strzalecki.RandomUtility.exists_splice
#print axioms Strzalecki.RandomUtility.choiceIndicator_eq_of_top
#print axioms Strzalecki.RandomUtility.choiceIndicator_eq_of_eq
#print axioms Strzalecki.RandomUtility.Crossing.exchange
#print axioms Strzalecki.RandomUtility.preferenceRep_iff_choiceIndicator
#print axioms Strzalecki.RandomUtility.exists_other_rep
#print axioms Strzalecki.RandomUtility.card_strictlyAbove
#print axioms Strzalecki.RandomUtility.rank_of_strictlyAbove_eq
#print axioms Strzalecki.RandomUtility.exists_isolating
#print axioms Strzalecki.RandomUtility.mem_of_strictlyAbove
#print axioms Strzalecki.RandomUtility.footnote_3_characterization
#print axioms Strzalecki.RandomUtility.footnote_3_support
#print axioms Strzalecki.RandomUtility.endSwap
#print axioms Strzalecki.RandomUtility.endSwap_involutive
#print axioms Strzalecki.RandomUtility.exists_crossing
#print axioms Strzalecki.RandomUtility.footnote_3_full_support
#print axioms Strzalecki.RandomUtility.footnote_3_full_support_instance
#print axioms Strzalecki.RandomUtility.claim_2_3_no_isolation
#print axioms Strzalecki.RandomUtility.measure_eq_one_of_ae
#print axioms Strzalecki.RandomUtility.RURep.add_common
#print axioms Strzalecki.RandomUtility.claim_2_4_utility_not_identified
#print axioms Strzalecki.RandomUtility.IsSmooth.const_add
#print axioms Strzalecki.RandomUtility.claim_2_4_absorb
#print axioms Strzalecki.RandomUtility.unitBox
#print axioms Strzalecki.RandomUtility.unitBox_eq_pi
#print axioms Strzalecki.RandomUtility.isProbabilityMeasure_unitInterval
#print axioms Strzalecki.RandomUtility.isProbabilityMeasure_unitBox
#print axioms Strzalecki.RandomUtility.ae_unitBox
#print axioms Strzalecki.RandomUtility.integrable_unitBox
#print axioms Strzalecki.RandomUtility.integral_unitBox
#print axioms Strzalecki.RandomUtility.boxMixture
#print axioms Strzalecki.RandomUtility.boxMixture_represents
#print axioms Strzalecki.RandomUtility.proposition_2_16
#print axioms Strzalecki.RandomUtility.proposition_2_16_instance
#print axioms Strzalecki.RandomUtility.ae_mem_of_real_eq_one
#print axioms Strzalecki.RandomUtility.integral_add_shock
#print axioms Strzalecki.RandomUtility.firstBest
#print axioms Strzalecki.RandomUtility.proposition_2_16_printed_false
#print axioms Strzalecki.RandomUtility.pairsOrder
#print axioms Strzalecki.RandomUtility.proposition_2_16_pairs_not_enough
#print axioms Strzalecki.RandomUtility.proposition_2_17_random_utility
#print axioms Strzalecki.RandomUtility.proposition_2_17_iff
#print axioms Strzalecki.RandomUtility.IsSmooth.add_independent
#print axioms Strzalecki.RandomUtility.proposition_2_17
#print axioms Strzalecki.RandomUtility.proposition_2_17_printed_false
#print axioms Strzalecki.RandomUtility.claim_2_4_covariance
#print axioms Strzalecki.RandomUtility.ARURep.prod
#print axioms Strzalecki.RandomUtility.claim_2_4_common_shock
#print axioms Strzalecki.RandomUtility.claim_2_4_common_shock_instance
