/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.Lotteries
import BorgersVotingInterdependence.ExPostIncentives

/-!
# Type spaces, mechanisms and Bayesian equilibria

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 10.3-10.6 (pp. 169-181):
the definitions used in all of Chapter 10.

Agents `ι` (finitely many), payoff types `Θ i`, utilities `u i a θ` which may depend on the payoff
types of all agents. A type space `𝒯 : TypeSpace Θ T` (Definition 10.2) has the sets of types `T i`,
the maps `𝒯.payoffType i : T i → Θ i` (the book's `θ̂ᵢ`) and
`𝒯.belief i : T i → Lottery (Others T i)` (the book's `β̂ᵢ`), where `Others T i` is `T₋ᵢ`.

**Level of generality.** Beliefs and mixed strategies are lotteries with finite support (see
`Lotteries`); the sets of types, strategies and alternatives are arbitrary, also uncountable, and
utilities need not be bounded or measurable. The book leaves its measure theory open (pp. 170, 179).

**The universal type space** (Definition 10.5) is not constructed. Each result assumes the property
of the type space which its proof uses:

* `EveryPayoffType`: every payoff type occurs;
* `LargeVarietyOfCertainties` (Definition 10.7);
* `PayoffTypesFree`: every belief that occurs is held together with every payoff type;
* `IsBeliefComplete`: every payoff type is combined with every belief (of finite support);
* `IsLocallyFinite`: every type vector lies in a finite belief-closed subset.

The space of finite types (Definition 10.6) is constructed in the module `FiniteTypes`, for any
nonempty sets of payoff types, and has all five. The universal type space has the first three, the
fourth for all beliefs (not only those of finite support), and not the last.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

variable {ι : Type*} {Θ T S : ι → Type*} {A : Type*}

/-! ## Type spaces -/

/-- **Definition 10.2** (Börgers, p. 172). A type space with payoff types `Θ i`: nonempty sets `T i`
of types, a payoff type for each type, and for each type of `i` a belief about the types of the
other agents. -/
structure TypeSpace (Θ T : ι → Type*) where
  /-- Every agent has a type. -/
  nonempty : ∀ i, Nonempty (T i)
  /-- The payoff type `θ̂ᵢ(τᵢ)`. -/
  payoffType : (i : ι) → T i → Θ i
  /-- The belief type `β̂ᵢ(τᵢ)`. -/
  belief : (i : ι) → T i → Lottery (Others T i)

namespace TypeSpace

variable (𝒯 : TypeSpace Θ T)

/-- The vector `θ̂(τ)` of the payoff types of all agents. -/
def payoffTypes (τ : (i : ι) → T i) : (i : ι) → Θ i := fun i => 𝒯.payoffType i (τ i)

/-- The payoff types `θ̂₋ᵢ(τ₋ᵢ)` of the agents other than `i`. -/
def payoffTypesOthers (i : ι) (η : Others T i) : Others Θ i := fun j => 𝒯.payoffType j (η j)

@[simp]
theorem payoffTypes_apply (τ : (i : ι) → T i) (i : ι) :
    𝒯.payoffTypes τ i = 𝒯.payoffType i (τ i) := rfl

@[simp]
theorem payoffTypes_combine [DecidableEq ι] (i : ι) (x : T i) (η : Others T i) :
    𝒯.payoffTypes (combine i x η) = combine i (𝒯.payoffType i x) (𝒯.payoffTypesOthers i η) :=
  map_combine (fun j => 𝒯.payoffType j) i x η

theorem payoffTypes_update [DecidableEq ι] (τ : (i : ι) → T i) (i : ι) (x : T i) :
    𝒯.payoffTypes (Function.update τ i x) =
      Function.update (𝒯.payoffTypes τ) i (𝒯.payoffType i x) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

/-! ### Belief-closed subsets -/

/-- **Definition 10.3** (Börgers, p. 173). The sets `C i ⊆ T i` form a belief-closed subset: every
type in `C i` attaches probability one to the event that the types of the others are in `C`. -/
def IsBeliefClosed (C : (i : ι) → Set (T i)) : Prop :=
  ∀ i, ∀ x ∈ C i, prob (𝒯.belief i x) {η | ∀ j : {j // j ≠ i}, η j ∈ C j} = 1

/-- Belief-closed subsets in terms of the supports of the beliefs. -/
theorem isBeliefClosed_iff {C : (i : ι) → Set (T i)} :
    𝒯.IsBeliefClosed C ↔
      ∀ i, ∀ x ∈ C i, ∀ η ∈ (𝒯.belief i x).weights.support,
        ∀ j : {j // j ≠ i}, η j ∈ C j :=
  forall_congr' fun _ => forall₂_congr fun _ _ => prob_eq_one_iff

/-! ### Common priors -/

/-- The probability of the type `x` of agent `i` under the distribution `μ` of type vectors. -/
noncomputable def marginal (μ : Lottery ((i : ι) → T i)) (i : ι) (x : T i) : ℝ :=
  prob μ {τ | τ i = x}

/-- **Definition 10.4** (Börgers, p. 173). The distribution `μ` of type vectors is a common prior:
every type `x` of every agent `i` has positive probability, and his belief is the conditional
distribution of `τ₋ᵢ` given `τᵢ = x`. -/
def IsCommonPrior (μ : Lottery ((i : ι) → T i)) : Prop :=
  (∀ i x, 0 < marginal μ i x) ∧
    ∀ i τ, (𝒯.belief i (τ i)).weights (others i τ) = μ.weights τ / marginal μ i (τ i)

/-- **Definition 10.4** (Börgers, p. 173): common prior type spaces. -/
def HasCommonPrior : Prop := ∃ μ, 𝒯.IsCommonPrior μ

/-! ### Large type spaces -/

/-- Every payoff type of every agent is the payoff type of some type. -/
def EveryPayoffType : Prop := ∀ i, Function.Surjective (𝒯.payoffType i)

/-- **Definition 10.7** (Börgers, p. 177). The type space has a large variety of certainties: for
every agent `i` and all payoff types `θᵢ` and `θ₋ᵢ` there is a type of `i` with payoff type `θᵢ`
who is certain that the payoff types of the others are `θ₋ᵢ`. -/
def LargeVarietyOfCertainties : Prop :=
  ∀ i (x : Θ i) (η : Others Θ i), ∃ y : T i, 𝒯.payoffType i y = x ∧
    prob (𝒯.belief i y) {ζ | 𝒯.payoffTypesOthers i ζ = η} = 1

/-- Every belief that occurs is held together with every payoff type. -/
def PayoffTypesFree : Prop :=
  ∀ i (y : T i) (x : Θ i), ∃ y' : T i, 𝒯.payoffType i y' = x ∧ 𝒯.belief i y' = 𝒯.belief i y

/-- Every payoff type is combined with every belief of finite support. In the universal type space
(Definition 10.5) every belief occurs with every payoff type. -/
def IsBeliefComplete : Prop :=
  ∀ i (x : Θ i) (β : Lottery (Others T i)), ∃ y : T i, 𝒯.payoffType i y = x ∧ 𝒯.belief i y = β

/-- Every type vector lies in a finite belief-closed subset: the property of the space of finite
types (Definition 10.6) which the proof of Proposition 10.5 uses (Börgers, p. 181). -/
def IsLocallyFinite : Prop :=
  ∀ τ : (i : ι) → T i, ∃ C : (i : ι) → Set (T i), 𝒯.IsBeliefClosed C ∧ (∀ i, (C i).Finite) ∧
    ∀ i, τ i ∈ C i

end TypeSpace

/-! ## Mechanisms -/

/-- **Definition 10.8** (Börgers, p. 177). A mechanism: nonempty strategy sets `S i` and a function
which assigns to every strategy vector a lottery over the set `A` of alternatives. A *finite*
mechanism is one with `[∀ i, Finite (S i)]`. -/
structure Mechanism (S : ι → Type*) (A : Type*) where
  /-- Every agent has a strategy. -/
  nonempty : ∀ i, Nonempty (S i)
  /-- The lottery `g(s)`. -/
  outcome : ((i : ι) → S i) → Lottery A

/-- **Definition 10.9** (Börgers, p. 177). A direct mechanism for types `T`: the strategies are the
types. -/
abbrev DirectMechanism (T : ι → Type*) (A : Type*) := Mechanism T A

/-- **Definition 10.10** (Börgers, p. 178). A reduced direct mechanism: the strategies are the
payoff types. -/
abbrev ReducedMechanism (Θ : ι → Type*) (A : Type*) := Mechanism Θ A

/-- A strategy vector `σ` (Definition 10.11): a mixed strategy for every type of every agent. -/
abbrev StrategyProfile (T S : ι → Type*) := (i : ι) → T i → Lottery (S i)

/-- The mixed strategies chosen by the types `τ`. -/
def StrategyProfile.at (σ : StrategyProfile T S) (τ : (i : ι) → T i) : (i : ι) → Lottery (S i) :=
  fun i => σ i (τ i)

/-- The mixed strategies chosen by the types `τ₋ᵢ` of the agents other than `i`. -/
def StrategyProfile.atOthers (σ : StrategyProfile T S) (i : ι) (η : Others T i) :
    Others (fun j => Lottery (S j)) i := fun j => σ j (η j)

variable [Fintype ι] [DecidableEq ι]

/-- The lottery `g(m₁, …, m_N)` over alternatives if the agents play the mixed strategies `m i`
(Börgers, p. 179). -/
noncomputable def Mechanism.mixedOutcome (M : Mechanism S A) (m : (i : ι) → Lottery (S i)) :
    Lottery A := bind (independent m) M.outcome

/-- The lottery over alternatives if the types are `τ` and the strategies are `σ`. -/
noncomputable def Mechanism.outcomeAt (M : Mechanism S A) (σ : StrategyProfile T S)
    (τ : (i : ι) → T i) : Lottery A := M.mixedOutcome (σ.at τ)

/-! ## Bayesian equilibria -/

/-- The expected utility of type `x` of agent `i` if he plays the mixed strategy `ν` and the others
play according to `σ`. -/
noncomputable def interimUtility (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (M : Mechanism S A) (σ : StrategyProfile T S) (i : ι) (x : T i) (ν : Lottery (S i)) : ℝ :=
  expect (𝒯.belief i x) fun η =>
    expect (M.mixedOutcome (combine i ν (σ.atOthers i η))) fun a =>
      u i a (𝒯.payoffTypes (combine i x η))

/-- The strategies `σ` are optimal for all types in the sets `C i`. If `C` is belief-closed this
says that the restriction of `σ` to `C` is a Bayesian equilibrium of the mechanism on `C`. -/
def IsBayesianEquilibriumOn (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (M : Mechanism S A) (σ : StrategyProfile T S) (C : (i : ι) → Set (T i)) : Prop :=
  ∀ i, ∀ x ∈ C i, ∀ ν, interimUtility u 𝒯 M σ i x ν ≤ interimUtility u 𝒯 M σ i x (σ i x)

/-- **Definition 10.11** (Börgers, p. 178). The strategies `σ` are a Bayesian equilibrium: the
choice of every type of every agent maximises his expected utility, computed with his own belief. -/
def IsBayesianEquilibrium (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (M : Mechanism S A) (σ : StrategyProfile T S) : Prop :=
  ∀ i x ν, interimUtility u 𝒯 M σ i x ν ≤ interimUtility u 𝒯 M σ i x (σ i x)

omit [Fintype ι] [DecidableEq ι] in
/-- **Definition 10.12** (Börgers, p. 179), the condition on the strategies: types with the same
payoff type choose the same strategy. -/
def IsBeliefIndependent (𝒯 : TypeSpace Θ T) (σ : StrategyProfile T S) : Prop :=
  ∀ i x y, 𝒯.payoffType i x = 𝒯.payoffType i y → σ i x = σ i y

/-- The expected utility of agent `i` at the type vector `τ` if he plays `ν` and the other types
play according to `σ`: his utility if he knew the types of all agents. -/
noncomputable def exPostUtility (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (M : Mechanism S A) (σ : StrategyProfile T S) (i : ι) (τ : (i : ι) → T i)
    (ν : Lottery (S i)) : ℝ :=
  expect (M.mixedOutcome (Function.update (σ.at τ) i ν)) fun a => u i a (𝒯.payoffTypes τ)

/-- **Definition 10.13** (Börgers, p. 180). A Bayesian equilibrium is an ex post Bayesian
equilibrium if every choice remains optimal when the agent is certain of the types of the others,
whatever they are. -/
def IsExPostEquilibrium (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (M : Mechanism S A) (σ : StrategyProfile T S) : Prop :=
  IsBayesianEquilibrium u 𝒯 M σ ∧
    ∀ i τ ν, exPostUtility u 𝒯 M σ i τ ν ≤ exPostUtility u 𝒯 M σ i τ (σ i (τ i))

/-! ### First properties -/

omit [Fintype ι] in
theorem StrategyProfile.at_combine (σ : StrategyProfile T S) (i : ι) (x : T i) (η : Others T i) :
    σ.at (combine i x η) = combine i (σ i x) (σ.atOthers i η) := map_combine σ i x η

omit [Fintype ι] in
theorem StrategyProfile.update_at (σ : StrategyProfile T S) (i : ι) (τ : (i : ι) → T i)
    (ν : Lottery (S i)) :
    Function.update (σ.at τ) i ν = combine i ν (σ.atOthers i (others i τ)) := by
  rw [← combine_others]; rfl

/-- Interim utility is the expected value of ex post utility. -/
theorem interimUtility_eq_expect (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (M : Mechanism S A) (σ : StrategyProfile T S) (i : ι) (x : T i) (ν : Lottery (S i)) :
    interimUtility u 𝒯 M σ i x ν =
      expect (𝒯.belief i x) fun η => exPostUtility u 𝒯 M σ i (combine i x η) ν := by
  simp only [interimUtility, exPostUtility, StrategyProfile.update_at, others_combine]

/-- The expected value of a function of the alternative if agent `i` plays `ν`: first draw his
strategy, then the strategies of the others. -/
theorem expect_mixedOutcome_combine (M : Mechanism S A) (i : ι) (ν : Lottery (S i))
    (m : Others (fun j => Lottery (S j)) i) (f : A → ℝ) :
    expect (M.mixedOutcome (combine i ν m)) f =
      expect ν fun s => expect (M.mixedOutcome (combine i (dirac s) m)) f := by
  simp only [Mechanism.mixedOutcome, expect_bind, expect_independent_combine, expect_dirac]

/-- Expected utility is linear in the own mixed strategy. -/
theorem interimUtility_eq_pure (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (M : Mechanism S A) (σ : StrategyProfile T S) (i : ι) (x : T i) (ν : Lottery (S i)) :
    interimUtility u 𝒯 M σ i x ν =
      expect ν fun s => interimUtility u 𝒯 M σ i x (dirac s) := by
  unfold interimUtility
  rw [← expect_comm]
  exact congrArg _ (funext fun η => expect_mixedOutcome_combine M i ν _ _)

/-- Ex post utility is linear in the own mixed strategy. -/
theorem exPostUtility_eq_pure (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (M : Mechanism S A) (σ : StrategyProfile T S) (i : ι) (τ : (i : ι) → T i)
    (ν : Lottery (S i)) :
    exPostUtility u 𝒯 M σ i τ ν = expect ν fun s => exPostUtility u 𝒯 M σ i τ (dirac s) := by
  simp only [exPostUtility, StrategyProfile.update_at]
  exact expect_mixedOutcome_combine M i ν _ _

/-- Only deviations to pure strategies have to be checked. -/
theorem isBayesianEquilibriumOn_iff_pure {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    {M : Mechanism S A} {σ : StrategyProfile T S} {C : (i : ι) → Set (T i)} :
    IsBayesianEquilibriumOn u 𝒯 M σ C ↔ ∀ i, ∀ x ∈ C i, ∀ s,
      interimUtility u 𝒯 M σ i x (dirac s) ≤ interimUtility u 𝒯 M σ i x (σ i x) := by
  refine ⟨fun h i x hx s => h i x hx _, fun h i x hx ν => ?_⟩
  rw [interimUtility_eq_pure]
  exact (expect_mono fun s _ => h i x hx s).trans_eq (expect_const ν _)

theorem isBayesianEquilibriumOn_univ {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    {M : Mechanism S A} {σ : StrategyProfile T S} :
    IsBayesianEquilibriumOn u 𝒯 M σ (fun _ => Set.univ) ↔ IsBayesianEquilibrium u 𝒯 M σ :=
  ⟨fun h i x ν => h i x trivial ν, fun h i x _ ν => h i x ν⟩

/-- Only deviations to pure strategies have to be checked. -/
theorem isBayesianEquilibrium_iff_pure {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    {M : Mechanism S A} {σ : StrategyProfile T S} :
    IsBayesianEquilibrium u 𝒯 M σ ↔ ∀ i x s,
      interimUtility u 𝒯 M σ i x (dirac s) ≤ interimUtility u 𝒯 M σ i x (σ i x) := by
  rw [← isBayesianEquilibriumOn_univ, isBayesianEquilibriumOn_iff_pure]
  exact ⟨fun h i x s => h i x trivial s, fun h i x _ s => h i x s⟩

/-- Strategies which are optimal ex post, for all types of the others, are optimal at the interim
stage, for all beliefs. So the second condition of Definition 10.13 implies the first. -/
theorem isExPostEquilibrium_iff {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    {M : Mechanism S A} {σ : StrategyProfile T S} :
    IsExPostEquilibrium u 𝒯 M σ ↔
      ∀ i τ ν, exPostUtility u 𝒯 M σ i τ ν ≤ exPostUtility u 𝒯 M σ i τ (σ i (τ i)) := by
  refine ⟨fun h => h.2, fun h => ⟨fun i x ν => ?_, h⟩⟩
  rw [interimUtility_eq_expect, interimUtility_eq_expect]
  refine expect_mono fun η _ => ?_
  simpa using h i (combine i x η) ν

/-! ## Direct mechanisms with transfers

In the quasi-linear case (Börgers, pp. 183-194) an outcome is an alternative `a` with payments
`t₁, …, t_N` of the agents, and utilities are `uᵢ(a, θ) - tᵢ`. A direct mechanism on a type space is
`(q, t)` with `q : (∀ i, T i) → A` and `t : ι → (∀ i, T i) → ℝ`. -/

omit [Fintype ι] in
/-- The interim expected utility of type `x` of agent `i` who reports the type `y` in the direct
mechanism `(q, t)`, if the others are truthful. -/
noncomputable def reportUtility (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (q : ((i : ι) → T i) → A) (t : ι → ((i : ι) → T i) → ℝ) (i : ι) (x y : T i) : ℝ :=
  expect (𝒯.belief i x) fun η =>
    u i (q (combine i y η)) (𝒯.payoffTypes (combine i x η)) - t i (combine i y η)

omit [Fintype ι] in
/-- The interim expected payment of type `x` of agent `i` who reports `y`. -/
noncomputable def interimPayment (𝒯 : TypeSpace Θ T) (t : ι → ((i : ι) → T i) → ℝ) (i : ι)
    (x y : T i) : ℝ := expect (𝒯.belief i x) fun η => t i (combine i y η)

omit [Fintype ι] in
/-- The interim expected utility from the alternative, without the payment. -/
noncomputable def reportValue (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (q : ((i : ι) → T i) → A) (i : ι) (x y : T i) : ℝ :=
  expect (𝒯.belief i x) fun η => u i (q (combine i y η)) (𝒯.payoffTypes (combine i x η))

omit [Fintype ι] in
/-- The direct mechanism `(q, t)` is Bayesian incentive-compatible on the type space: truth-telling
is a Bayesian equilibrium (see `isBayesianIC_iff`). -/
def IsBayesianIC (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (q : ((i : ι) → T i) → A) (t : ι → ((i : ι) → T i) → ℝ) : Prop :=
  ∀ i x y, reportUtility u 𝒯 q t i x y ≤ reportUtility u 𝒯 q t i x x

omit [Fintype ι] in
/-- The direct mechanism `(q, t)` is interim individually rational: every type expects at least the
utility zero of not participating. -/
def IsInterimIR (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (q : ((i : ι) → T i) → A) (t : ι → ((i : ι) → T i) → ℝ) : Prop :=
  ∀ i x, 0 ≤ reportUtility u 𝒯 q t i x x

omit [Fintype ι] in
theorem reportUtility_eq (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (q : ((i : ι) → T i) → A) (t : ι → ((i : ι) → T i) → ℝ) (i : ι) (x y : T i) :
    reportUtility u 𝒯 q t i x y = reportValue u 𝒯 q i x y - interimPayment 𝒯 t i x y :=
  expect_sub _ _ _

omit [Fintype ι] [DecidableEq ι] in
/-- The quasi-linear utility of an alternative with payments. -/
def quasiLinear (u : ι → A → ((i : ι) → Θ i) → ℝ) (i : ι) (o : A × (ι → ℝ))
    (θ : (i : ι) → Θ i) : ℝ := u i o.1 θ - o.2 i

omit [Fintype ι] [DecidableEq ι] in
/-- The direct mechanism `(q, t)` as a mechanism whose outcomes are alternatives with payments. -/
noncomputable def transferMechanism (hT : ∀ i, Nonempty (T i)) (q : ((i : ι) → T i) → A)
    (t : ι → ((i : ι) → T i) → ℝ) : DirectMechanism T (A × (ι → ℝ)) where
  nonempty := hT
  outcome τ := dirac (q τ, fun i => t i τ)

omit [Fintype ι] [DecidableEq ι] in
/-- Truth-telling in a direct mechanism (Börgers, p. 179). -/
noncomputable def truthful (T : ι → Type*) : StrategyProfile T T := fun _ x => dirac x

omit [Fintype ι] [DecidableEq ι] in
/-- Truthful reports of the payoff types in a reduced direct mechanism (Börgers, p. 180). -/
noncomputable def truthfulReduced (𝒯 : TypeSpace Θ T) : StrategyProfile T Θ :=
  fun i x => dirac (𝒯.payoffType i x)

/-- The outcome of a profile of pure strategies. -/
theorem mixedOutcome_dirac (M : Mechanism S A) (s : (i : ι) → S i) :
    M.mixedOutcome (fun i => dirac (s i)) = M.outcome s := by
  rw [Mechanism.mixedOutcome, independent_dirac, dirac_bind]

/-- The outcome if the others play pure strategies and `i` plays the pure strategy `s`. -/
theorem mixedOutcome_combine_dirac (M : Mechanism S A) (i : ι) (s : S i) (η : Others S i) :
    M.mixedOutcome (combine i (dirac s) fun j => dirac (η j)) = M.outcome (combine i s η) := by
  rw [← mixedOutcome_dirac]
  exact congrArg _ (map_combine (fun _ => dirac) i s η).symm

/-- The expected utility of a report in a direct mechanism if the others are truthful. -/
theorem interimUtility_truthful (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (M : DirectMechanism T A) (i : ι) (x y : T i) :
    interimUtility u 𝒯 M (truthful T) i x (dirac y) = expect (𝒯.belief i x) fun η =>
      expect (M.outcome (combine i y η)) fun a => u i a (𝒯.payoffTypes (combine i x η)) := by
  unfold interimUtility
  exact congrArg _ (funext fun η => by rw [← mixedOutcome_combine_dirac M i y η]; rfl)

/-- Bayesian incentive compatibility of `(q, t)` says that truth-telling is a Bayesian equilibrium
(Definition 10.11) of the direct mechanism. -/
theorem isBayesianIC_iff {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    {q : ((i : ι) → T i) → A} {t : ι → ((i : ι) → T i) → ℝ} :
    IsBayesianIC u 𝒯 q t ↔ IsBayesianEquilibrium (quasiLinear u) 𝒯
      (transferMechanism 𝒯.nonempty q t) (truthful T) := by
  rw [isBayesianEquilibrium_iff_pure]
  have h : ∀ i x y, interimUtility (quasiLinear u) 𝒯 (transferMechanism 𝒯.nonempty q t)
      (truthful T) i x (dirac y) = reportUtility u 𝒯 q t i x y := by
    intro i x y
    rw [interimUtility_truthful]
    simp only [transferMechanism, expect_dirac, quasiLinear, reportUtility]
  refine forall₃_congr fun i x y => ?_
  rw [h, show truthful T i x = dirac x from rfl, h]

/-- If every payoff type occurs, truth-telling is an ex post Bayesian equilibrium of the reduced
direct mechanism `(q, t)` exactly if `(q, t)` is ex post incentive-compatible in the sense of
Chapter 9 (p. 162). -/
theorem isExPostEquilibrium_reduced_iff {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    (h𝒯 : 𝒯.EveryPayoffType) (hΘ : ∀ i, Nonempty (Θ i)) {q : ((i : ι) → Θ i) → A}
    {t : ι → ((i : ι) → Θ i) → ℝ} :
    IsExPostEquilibrium (quasiLinear u) 𝒯 (transferMechanism hΘ q t) (truthfulReduced 𝒯) ↔
      VotingInterdependence.IsExPostIC u q t := by
  have h : ∀ i τ y, exPostUtility (quasiLinear u) 𝒯 (transferMechanism hΘ q t)
      (truthfulReduced 𝒯) i τ (dirac y) = VotingInterdependence.expostPayoff u q t i
        (𝒯.payoffTypes τ) (Function.update (𝒯.payoffTypes τ) i y) := by
    intro i τ y
    have h1 : Function.update ((truthfulReduced 𝒯).at τ) i (dirac y) =
        fun j => dirac (Function.update (𝒯.payoffTypes τ) i y j) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]; rfl
    unfold exPostUtility
    rw [h1, mixedOutcome_dirac]
    simp only [transferMechanism, expect_dirac, quasiLinear, VotingInterdependence.expostPayoff]
  rw [isExPostEquilibrium_iff]
  constructor
  · intro H i θ y
    choose τ hτ using fun j => h𝒯 j (θ j)
    have hθ : 𝒯.payoffTypes τ = θ := funext hτ
    have h1 := H i τ (dirac y)
    rw [show truthfulReduced 𝒯 i (τ i) = dirac (𝒯.payoffTypes τ i) from rfl, h, h, hθ,
      Function.update_eq_self] at h1
    exact h1
  · intro H i τ ν
    rw [exPostUtility_eq_pure]
    refine (expect_mono fun y _ => ?_).trans_eq (expect_const ν _)
    rw [show truthfulReduced 𝒯 i (τ i) = dirac (𝒯.payoffTypes τ i) from rfl, h, h,
      Function.update_eq_self]
    exact H i _ y

end Borgers.RobustDesign
