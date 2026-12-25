/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.Relations
import CEStochasticChoice.StochasticPreferences
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real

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
