import ORStrategicGames.NashEquilibrium
import MWGSimultaneousMoveGames.TwoPlayerConverse
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Distributions.Uniform
import MWGSimultaneousMoveGames.Dominance
import MWGSimultaneousMoveGames.Bimatrix
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import ORMixedCorrelatedEvolutionary.GuessAverage
import ORStrategicGames.Examples
import MWGSimultaneousMoveGames.Examples8CD
import ORStrategicGames.Location
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Rationalizability

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 4, chapter opener and §4.1
(pp. 53-57).

The games are payoff games `N : NormalForm ι A` (MWG Chapter 7's `⟨N, (Aᵢ), (uᵢ)⟩`, the form
O&R use from Chapter 3 on: the expectation of `uᵢ` represents `≿ᵢ` over lotteries). Player and
action types are arbitrary; finiteness is assumed only where a proof needs it.

* **Beliefs** (claim 4.1 (b), p. 54). A belief of player `i` is `Belief A i`, a probability mass
  function on `A₋ᵢ = OthersProfile A i` (O&R 01). Beliefs may be *correlated*: they need not be
  products (`claim_4_1_b_correlated`). The expected payoff of `xᵢ` against `μ` is
  `beliefValue N i μ xᵢ = ∑' a₋ᵢ, μ(a₋ᵢ) uᵢ(a₋ᵢ, xᵢ)`, and `IsBRToBelief N i μ xᵢ` says that no
  action yields a higher expected payoff (`claim_4_1_b`).
* **Definition 55.1** (primary). `IsRationalizingFamily N Z`: every `aⱼ ∈ Zⱼ` is a best response
  to a belief supported on `Z₋ⱼ = othersSet Z j`; `IsRationalizable N i xᵢ` iff `xᵢ ∈ Zᵢ` for
  such a family (`definition_55_1`); `rationalizableSet N j` is the set of rationalizable
  actions of `j`. Unions of rationalizing families rationalize (`claim_4_1_i`), and the
  rationalizable sets form the largest rationalizing family (`claim_4_1_j`).
* **Definition 54.1** (belief hierarchies). `IsBeliefHierarchy N i xᵢ X μ₁ μ` holds the four
  conditions of the definition, `IsRationalizableHier` is the notion (`definition_54_1`), and
  **Lemma 56.1** (`lemma_56_1`) proves the equivalence with Definition 55.1, through the
  canonical hierarchy `hierarchySets` built by conditions (2) and (4) from given beliefs.
  Conditions (2) and (4) are superfluous (`claim_4_1_e`); `claim_4_1_f` (forced empty sets with
  two players, and an instance with three players where only `Xᵢ¹` is empty), `claim_4_1_g` and
  `claim_4_1_h` (the illustration on p. 55).
* **Independent beliefs** (claims 4.1 (o), (p), p. 57). `IsProductBelief μ`,
  `IsRationalizableIndep` (Definition 55.1 with product beliefs, the Bernheim–Pearce notion);
  with two players every belief is a product and the two notions coincide (`claim_4_1_o`).
* **Bridge to MWG Chapter 8.** For finite games, `toFullBelief` and `othersMarginal` translate
  between `Belief A i` and MWG's correlated beliefs `IsBelief` on full profiles, with
  `beliefPayoff N i (toFullBelief μ x₀) (pureMixed y) = beliefValue N i μ y`; hence an action is
  a best response to some belief iff it is so in MWG's sense
  (`exists_isBRToBelief_iff_isBelief`), iff it is not strictly dominated by a mixed strategy
  (`exists_isBRToBelief_iff_not_mixedStrictlyDominated`, MWG's `correlated_iff_not_dominated`).
  With two players, O&R rationalizability implies MWG's rationalizability with probabilistic
  conjectures (`rationalizableConv_of_isRationalizable_two`, through
  `mixedPayoff_marginal_eq_beliefPayoff`).
* **Weaker than Nash equilibrium** (claim 4.1 (a)): every action of a pure Nash equilibrium is
  rationalizable (`claim_4_1_a`).

Departures. For infinite action sets the book's beliefs are probability measures on `A₋ᵢ`,
for which "support" and the expectation are not defined without further structure; we use
probability mass functions (countable support). The expected payoff is the series
`∑' a₋ᵢ, μ(a₋ᵢ) uᵢ(a₋ᵢ, xᵢ)`, which is summable when payoffs are bounded
(`summable_beliefValue`) and a finite sum in finite games (`beliefValue_eq_sum`); for unbounded
payoffs Lean's convention assigns a non-summable series the value `0`, so results about infinite
games should assume bounded payoffs (all the book's examples have them).
-/

namespace OR.Rationalizability

open OR.StrategicGames MWG.NoncooperativeGames Function

variable {ι : Type*} {A : ι → Type*}

/-! ### Beliefs and best responses (claim 4.1 (b), p. 54) -/

/-- **Claim** (O&R, §4.1, p. 54). A *belief* of player `i` about the actions of the other
players: a probability distribution on `A₋ᵢ = ×_{j ≠ i} Aⱼ`. It need not be a product of
independent distributions (correlation is allowed). We use probability mass functions
(countable support); for finite action sets these are all probability distributions. -/
abbrev Belief (A : ι → Type*) (i : ι) : Type _ := PMF (OthersProfile A i)

/-- **Claim** (O&R, §4.1, p. 54). Player `i`'s expected payoff from the action `xᵢ` given the
belief `μ`: `∑ a₋ᵢ, μ(a₋ᵢ) uᵢ(a₋ᵢ, xᵢ)` (a series; see `summable_beliefValue`). -/
noncomputable def beliefValue [DecidableEq ι] (N : NormalForm ι A) (i : ι) (μ : Belief A i)
    (x : A i) : ℝ :=
  ∑' b, (μ b).toReal * N.payoff i (combine b x)

/-- **Claim** (O&R, §4.1, p. 54). The action `xᵢ` is a *best response* to the belief `μ`: no
action of player `i` yields a higher expected payoff given `μ`. -/
def IsBRToBelief [DecidableEq ι] (N : NormalForm ι A) (i : ι) (μ : Belief A i) (x : A i) :
    Prop :=
  ∀ y, beliefValue N i μ y ≤ beliefValue N i μ x

/-- `Z₋ᵢ = ×_{k ≠ i} Z_k`: the profiles of the players other than `i` with each entry in the
corresponding set. -/
def othersSet (Z : (j : ι) → Set (A j)) (i : ι) : Set (OthersProfile A i) :=
  {b | ∀ k : {k // k ≠ i}, b k ∈ Z k}

/-- `Z₋ᵢ` is monotone in the family `(Z_k)`. -/
theorem othersSet_mono {Z Z' : (j : ι) → Set (A j)} (h : ∀ k, Z k ⊆ Z' k) (i : ι) :
    othersSet Z i ⊆ othersSet Z' i :=
  fun _ hb k => h k (hb k)

/-- **Claim** (O&R, §4.1, p. 54). `xᵢ` is a best response to `μ` iff there is no other action
that yields player `i` a higher payoff given the belief. -/
theorem claim_4_1_b [DecidableEq ι] (N : NormalForm ι A) (i : ι) (μ : Belief A i) (x : A i) :
    IsBRToBelief N i μ x ↔ ¬∃ y, beliefValue N i μ x < beliefValue N i μ y := by
  simp only [IsBRToBelief, not_exists, not_lt]

/-- The expected payoff against a degenerate belief is the payoff at that profile. -/
theorem beliefValue_pure [DecidableEq ι] (N : NormalForm ι A) (i : ι) (b : OthersProfile A i)
    (x : A i) : beliefValue N i (PMF.pure b) x = N.payoff i (combine b x) := by
  unfold beliefValue
  rw [tsum_eq_single b fun b' hb' => by simp [PMF.pure_apply, hb']]
  simp

/-- With bounded payoffs the series defining the expected payoff is summable. -/
theorem summable_beliefValue [DecidableEq ι] (N : NormalForm ι A) (i : ι) (μ : Belief A i)
    (x : A i) (hb : ∃ C, ∀ a, |N.payoff i a| ≤ C) :
    Summable fun b => (μ b).toReal * N.payoff i (combine b x) := by
  obtain ⟨C, hC⟩ := hb
  refine Summable.of_norm_bounded ((ENNReal.summable_toReal μ.tsum_coe_ne_top).mul_right C)
    fun b => ?_
  rw [Real.norm_eq_abs, abs_mul, ENNReal.abs_toReal]
  exact mul_le_mul_of_nonneg_left (hC _) ENNReal.toReal_nonneg

/-- In a finite game the expected payoff is a finite sum. -/
theorem beliefValue_eq_sum [DecidableEq ι] (N : NormalForm ι A) (i : ι)
    [Fintype (OthersProfile A i)] (μ : Belief A i) (x : A i) :
    beliefValue N i μ x = ∑ b, (μ b).toReal * N.payoff i (combine b x) :=
  tsum_fintype _

/-! ### Definition 55.1 (p. 55) -/

/-- The condition of **Definition 55.1** (O&R, p. 55) on a family `(Zⱼ)_{j ∈ N}`, `Zⱼ ⊆ Aⱼ`:
every action `aⱼ ∈ Zⱼ` is a best response to a belief `μⱼ(aⱼ)` of player `j` whose support is a
subset of `Z₋ⱼ`. -/
def IsRationalizingFamily [DecidableEq ι] (N : NormalForm ι A) (Z : (j : ι) → Set (A j)) :
    Prop :=
  ∀ j, ∀ x ∈ Z j, ∃ μ : Belief A j, μ.support ⊆ othersSet Z j ∧ IsBRToBelief N j μ x

/-- **Definition 55.1** (O&R, p. 55). The action `xᵢ` is *rationalizable* if it lies in `Zᵢ`
for some family `(Zⱼ)` satisfying `IsRationalizingFamily`. -/
def IsRationalizable [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) : Prop :=
  ∃ Z, IsRationalizingFamily N Z ∧ x ∈ Z i

/-- The set of rationalizable actions of player `j`. -/
def rationalizableSet [DecidableEq ι] (N : NormalForm ι A) (j : ι) : Set (A j) :=
  {x | IsRationalizable N j x}

/-- **Definition 55.1** (O&R, p. 55), as printed: `aᵢ` is rationalizable iff for each `j` there
is `Zⱼ ⊆ Aⱼ` with `aᵢ ∈ Zᵢ` and every `aⱼ ∈ Zⱼ` a best response to a belief `μⱼ(aⱼ)` of player
`j` whose support is a subset of `Z₋ⱼ`. -/
theorem definition_55_1 [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) :
    IsRationalizable N i x ↔ ∃ Z : (j : ι) → Set (A j), x ∈ Z i ∧
      ∀ j, ∀ a ∈ Z j, ∃ μ : Belief A j, IsBRToBelief N j μ a ∧ μ.support ⊆ othersSet Z j :=
  ⟨fun ⟨Z, hZ, hx⟩ => ⟨Z, hx, fun j a ha =>
      let ⟨μ, h1, h2⟩ := hZ j a ha; ⟨μ, h2, h1⟩⟩,
    fun ⟨Z, hx, hZ⟩ => ⟨Z, fun j a ha => let ⟨μ, h1, h2⟩ := hZ j a ha; ⟨μ, h2, h1⟩, hx⟩⟩

/-- **Claim** (O&R, §4.1, p. 55). If `(Zⱼ)` and `(Z'ⱼ)` satisfy Definition 55.1 then so does
`(Zⱼ ∪ Z'ⱼ)`; indeed so does the union of any collection of such families. -/
theorem claim_4_1_i [DecidableEq ι] (N : NormalForm ι A) {Z Z' : (j : ι) → Set (A j)}
    (hZ : IsRationalizingFamily N Z) (hZ' : IsRationalizingFamily N Z') :
    IsRationalizingFamily N (fun j => Z j ∪ Z' j) := by
  intro j x hx
  rcases hx with hx | hx
  · obtain ⟨μ, hμ, hbr⟩ := hZ j x hx
    exact ⟨μ, hμ.trans (othersSet_mono (fun _ => Set.subset_union_left) j), hbr⟩
  · obtain ⟨μ, hμ, hbr⟩ := hZ' j x hx
    exact ⟨μ, hμ.trans (othersSet_mono (fun _ => Set.subset_union_right) j), hbr⟩

/-- **Claim** (O&R, §4.1, p. 55). The union of an arbitrary collection of families satisfying
Definition 55.1 satisfies it. -/
theorem claim_4_1_i_iUnion [DecidableEq ι] (N : NormalForm ι A) {κ : Type*}
    (Z : κ → (j : ι) → Set (A j)) (hZ : ∀ c, IsRationalizingFamily N (Z c)) :
    IsRationalizingFamily N (fun j => ⋃ c, Z c j) := by
  intro j x hx
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hx
  obtain ⟨μ, hμ, hbr⟩ := hZ c j x hc
  exact ⟨μ, hμ.trans (othersSet_mono (fun k => Set.subset_iUnion (fun c => Z c k) c) j), hbr⟩

/-- Every action in a rationalizing family is rationalizable. -/
theorem subset_rationalizableSet [DecidableEq ι] (N : NormalForm ι A)
    {Z : (j : ι) → Set (A j)} (hZ : IsRationalizingFamily N Z) (j : ι) :
    Z j ⊆ rationalizableSet N j :=
  fun _ hx => ⟨Z, hZ, hx⟩

/-- The sets of rationalizable actions form a rationalizing family. -/
theorem isRationalizingFamily_rationalizableSet [DecidableEq ι] (N : NormalForm ι A) :
    IsRationalizingFamily N (rationalizableSet N) := by
  intro j x ⟨Z, hZ, hx⟩
  obtain ⟨μ, hμ, hbr⟩ := hZ j x hx
  exact ⟨μ, hμ.trans (othersSet_mono (subset_rationalizableSet N hZ) j), hbr⟩

/-- **Claim** (O&R, §4.1, p. 55). The family `(Rⱼ)` of the sets of rationalizable actions
satisfies Definition 55.1 and contains every family that does; hence the set of profiles of
rationalizable actions `×ⱼ Rⱼ` is the largest set `×ⱼ Zⱼ` for which `(Zⱼ)` satisfies the
definition. -/
theorem claim_4_1_j [DecidableEq ι] (N : NormalForm ι A) :
    IsRationalizingFamily N (rationalizableSet N) ∧
      (∀ Z, IsRationalizingFamily N Z → ∀ j, Z j ⊆ rationalizableSet N j) ∧
      IsGreatest {P : Set (Profile A) | ∃ Z, IsRationalizingFamily N Z ∧ P = Set.univ.pi Z}
        (Set.univ.pi (rationalizableSet N)) := by
  refine ⟨isRationalizingFamily_rationalizableSet N, fun Z hZ => subset_rationalizableSet N hZ,
    ⟨⟨_, isRationalizingFamily_rationalizableSet N, rfl⟩, ?_⟩⟩
  rintro _ ⟨Z, hZ, rfl⟩
  exact Set.pi_mono fun j _ => subset_rationalizableSet N hZ j

/-! ### Definition 54.1 and Lemma 56.1 (pp. 54-56) -/

variable [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) (X : ℕ → (j : ι) → Set (A j))
  (μ₁ : Belief A i) (μ : ℕ → (j : ι) → A j → Belief A j) in
/-- The first and third conditions of **Definition 54.1** (O&R, pp. 54-55), with the support
requirements: sets `Xⱼᵗ ⊆ Aⱼ` (`X t j`, `t ≥ 1`; the index `0` is unused), a belief `μᵢ¹`
supported on `X₋ᵢ¹` to which `xᵢ` is a best response, and for every `t ≥ 1`, `j` and
`aⱼ ∈ Xⱼᵗ` a belief `μⱼᵗ⁺¹(aⱼ)` (`μ (t + 1) j aⱼ`) supported on `X₋ⱼᵗ⁺¹` to which `aⱼ` is a best
response. -/
structure IsWeakBeliefHierarchy : Prop where
  /-- `xᵢ` is a best response to `μᵢ¹`. -/
  br_first : IsBRToBelief N i μ₁ x
  /-- The support of `μᵢ¹` is a subset of `X₋ᵢ¹`. -/
  supp_first : μ₁.support ⊆ othersSet (X 1) i
  /-- Every `aⱼ ∈ Xⱼᵗ` is a best response to `μⱼᵗ⁺¹(aⱼ)`. -/
  br : ∀ t, 1 ≤ t → ∀ j, ∀ a ∈ X t j, IsBRToBelief N j (μ (t + 1) j a) a
  /-- The support of `μⱼᵗ⁺¹(aⱼ)` is a subset of `X₋ⱼᵗ⁺¹`. -/
  supp : ∀ t, 1 ≤ t → ∀ j, ∀ a ∈ X t j, (μ (t + 1) j a).support ⊆ othersSet (X (t + 1)) j

variable [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) (X : ℕ → (j : ι) → Set (A j))
  (μ₁ : Belief A i) (μ : ℕ → (j : ι) → A j → Belief A j) in
/-- **Definition 54.1** (O&R, pp. 54-55): `(X, μᵢ¹, μ)` is a belief hierarchy rationalizing
`xᵢ`. Besides the conditions of `IsWeakBeliefHierarchy`: `Xᵢ¹ = ∅`; for `j ≠ i`, `Xⱼ¹` is the set
of `j`-th coordinates of the profiles `a₋ᵢ` in the support of `μᵢ¹`; and for `t ≥ 2`, `Xⱼᵗ` is the
set of `j`-th coordinates of the profiles `a₋ₖ` in the support of some `μₖᵗ(aₖ)` with `k ≠ j`
and `aₖ ∈ Xₖᵗ⁻¹` (the book's "`a'ⱼ = aⱼ`" means: `a'ⱼ` is the `j`-th coordinate of `a₋ₖ`). -/
structure IsBeliefHierarchy : Prop where
  /-- The first and third conditions, with the support requirements. -/
  toIsWeakBeliefHierarchy : IsWeakBeliefHierarchy N i x X μ₁ μ
  /-- `Xᵢ¹ = ∅`. -/
  first_self : X 1 i = ∅
  /-- For `j ≠ i`, `Xⱼ¹` is the set of `j`-th coordinates of the support of `μᵢ¹`. -/
  first_others : ∀ j (hj : j ≠ i), X 1 j = {a | ∃ b ∈ μ₁.support, b ⟨j, hj⟩ = a}
  /-- For `t ≥ 2`, `Xⱼᵗ` is generated by the beliefs `μₖᵗ(aₖ)`, `k ≠ j`, `aₖ ∈ Xₖᵗ⁻¹`. -/
  later : ∀ t, 2 ≤ t → ∀ j, X t j =
    {a | ∃ k, ∃ hk : j ≠ k, ∃ c ∈ X (t - 1) k, ∃ b ∈ (μ t k c).support, b ⟨j, hk⟩ = a}

/-- **Definition 54.1** (O&R, p. 54). The action `xᵢ` is *rationalizable* in the sense of belief
hierarchies. -/
def IsRationalizableHier [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) : Prop :=
  ∃ X μ₁ μ, IsBeliefHierarchy N i x X μ₁ μ

/-- **Definition 54.1** (O&R, pp. 54-55), as printed: there are sets `Xⱼᵗ`, a belief `μᵢ¹` with
support in `X₋ᵢ¹`, and beliefs `μⱼᵗ⁺¹(aⱼ)` (`aⱼ ∈ Xⱼᵗ`) with supports in `X₋ⱼᵗ⁺¹`, such that the
four listed conditions hold. -/
theorem definition_54_1 [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) :
    IsRationalizableHier N i x ↔
      ∃ (X : ℕ → (j : ι) → Set (A j)) (μ₁ : Belief A i) (μ : ℕ → (j : ι) → A j → Belief A j),
        μ₁.support ⊆ othersSet (X 1) i ∧
        (∀ t, 1 ≤ t → ∀ j, ∀ a ∈ X t j, (μ (t + 1) j a).support ⊆ othersSet (X (t + 1)) j) ∧
        IsBRToBelief N i μ₁ x ∧
        (X 1 i = ∅ ∧ ∀ j (hj : j ≠ i), X 1 j = {a | ∃ b ∈ μ₁.support, b ⟨j, hj⟩ = a}) ∧
        (∀ t, 1 ≤ t → ∀ j, ∀ a ∈ X t j, IsBRToBelief N j (μ (t + 1) j a) a) ∧
        ∀ t, 2 ≤ t → ∀ j, X t j =
          {a | ∃ k, ∃ hk : j ≠ k, ∃ c ∈ X (t - 1) k, ∃ b ∈ (μ t k c).support, b ⟨j, hk⟩ = a} := by
  constructor
  · rintro ⟨X, μ₁, μ, h⟩
    exact ⟨X, μ₁, μ, h.1.supp_first, h.1.supp, h.1.br_first, ⟨h.first_self, h.first_others⟩,
      h.1.br, h.later⟩
  · rintro ⟨X, μ₁, μ, h1, h2, h3, ⟨h4, h5⟩, h6, h7⟩
    exact ⟨X, μ₁, μ, ⟨⟨h3, h1, h6, h2⟩, h4, h5, h7⟩⟩

/-- The sets defined by conditions (2) and (4) of Definition 54.1 from the beliefs `μᵢ¹` and
`ν k aₖ` (the same belief at every level): `Xⱼ¹` from `μᵢ¹`, `Xⱼᵗ⁺²` from `Xₖᵗ⁺¹`, `k ≠ j`. -/
def hierarchySets (i : ι) (μ₁ : Belief A i) (ν : (k : ι) → A k → Belief A k) :
    ℕ → (j : ι) → Set (A j)
  | 0 => fun _ => ∅
  | 1 => fun j => {a | ∃ hj : j ≠ i, ∃ b ∈ μ₁.support, b ⟨j, hj⟩ = a}
  | t + 2 => fun j => {a | ∃ k, ∃ hk : j ≠ k, ∃ c ∈ hierarchySets i μ₁ ν (t + 1) k,
      ∃ b ∈ (ν k c).support, b ⟨j, hk⟩ = a}

/-- The canonical hierarchy: if `xᵢ` is a best response to `μᵢ¹` and every action in the sets
`hierarchySets i μᵢ¹ ν` is a best response to its belief, all conditions of Definition 54.1 hold
(the support conditions and conditions (2), (4) hold by construction). -/
theorem isBeliefHierarchy_hierarchySets [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i)
    (μ₁ : Belief A i) (ν : (k : ι) → A k → Belief A k) (hx : IsBRToBelief N i μ₁ x)
    (hν : ∀ t, 1 ≤ t → ∀ j, ∀ a ∈ hierarchySets i μ₁ ν t j, IsBRToBelief N j (ν j a) a) :
    IsBeliefHierarchy N i x (hierarchySets i μ₁ ν) μ₁ (fun _ => ν) where
  toIsWeakBeliefHierarchy :=
    { br_first := hx
      supp_first := fun b hb k => ⟨k.2, b, hb, rfl⟩
      br := hν
      supp := by
        intro t ht j a ha b hb k
        obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        exact ⟨j, k.2, a, ha, b, hb, rfl⟩ }
  first_self := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h, _⟩ => h rfl
  first_others := fun j hj => by
    ext a
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hj, h⟩⟩
  later := by
    intro t ht j
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
    rfl

/-- Definition 54.1 without its second and fourth conditions implies Definition 55.1: take
`Zᵢ = {xᵢ} ∪ ⋃ₜ Xᵢᵗ` and `Zⱼ = ⋃ₜ Xⱼᵗ` (the first half of the proof of Lemma 56.1). -/
theorem isRationalizable_of_isWeakBeliefHierarchy [DecidableEq ι] {N : NormalForm ι A} {i : ι}
    {x : A i} {X : ℕ → (j : ι) → Set (A j)} {μ₁ : Belief A i}
    {μ : ℕ → (j : ι) → A j → Belief A j} (h : IsWeakBeliefHierarchy N i x X μ₁ μ) :
    IsRationalizable N i x := by
  set Z : (j : ι) → Set (A j) :=
    fun j => {a | (∃ hj : j = i, cast (congrArg A hj) a = x) ∨ ∃ t, 1 ≤ t ∧ a ∈ X t j} with hZ
  have hXZ : ∀ t, 1 ≤ t → ∀ j, X t j ⊆ Z j := fun t ht j a ha => Or.inr ⟨t, ht, ha⟩
  refine ⟨Z, ?_, Or.inl ⟨rfl, rfl⟩⟩
  rintro j a (⟨rfl, rfl⟩ | ⟨t, ht, ha⟩)
  · exact ⟨μ₁, h.supp_first.trans (othersSet_mono (hXZ 1 le_rfl) _), h.br_first⟩
  · exact ⟨μ (t + 1) j a,
      (h.supp t ht j a ha).trans (othersSet_mono (hXZ (t + 1) (by omega)) _), h.br t ht j a ha⟩

/-- Definition 55.1 implies Definition 54.1: take `μᵢ¹ = μᵢ(xᵢ)`, `μⱼᵗ(aⱼ) = μⱼ(aⱼ)` and the sets
of conditions (2) and (4), which lie in the `Zⱼ` (the second half of the proof of Lemma 56.1). -/
theorem isRationalizableHier_of_isRationalizable [DecidableEq ι] {N : NormalForm ι A} {i : ι}
    {x : A i} (h : IsRationalizable N i x) : IsRationalizableHier N i x := by
  obtain ⟨Z, hZ, hx⟩ := h
  obtain ⟨μx, -, -⟩ := hZ i x hx
  obtain ⟨b₀, -⟩ := μx.support_nonempty
  have hA : ∀ k, Nonempty (A k) := by
    intro k
    by_cases hk : k = i
    · subst hk
      exact ⟨x⟩
    · exact ⟨b₀ ⟨k, hk⟩⟩
  have hB : ∀ k, Nonempty (Belief A k) := fun k => ⟨PMF.pure fun l => (hA l).some⟩
  let ν : (k : ι) → A k → Belief A k := fun k a =>
    @Classical.epsilon _ (hB k) fun m => m.support ⊆ othersSet Z k ∧ IsBRToBelief N k m a
  have hν : ∀ k, ∀ a ∈ Z k, (ν k a).support ⊆ othersSet Z k ∧ IsBRToBelief N k (ν k a) a :=
    fun k a ha => Classical.epsilon_spec (hZ k a ha)
  have hsub : ∀ s j, hierarchySets i (ν i x) ν (s + 1) j ⊆ Z j := by
    intro s
    induction s with
    | zero =>
      rintro j a ⟨hj, b, hb, rfl⟩
      exact (hν i x hx).1 hb ⟨j, hj⟩
    | succ s ih =>
      rintro j a ⟨k, hk, c, hc, b, hb, rfl⟩
      exact (hν k c (ih k hc)).1 hb ⟨j, hk⟩
  refine ⟨_, _, _, isBeliefHierarchy_hierarchySets N i x (ν i x) ν (hν i x hx).2 ?_⟩
  intro t ht j a ha
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  exact (hν j a (hsub s j ha)).2

/-- **Lemma 56.1** (O&R, p. 56). Definitions 54.1 and 55.1 are equivalent. -/
theorem lemma_56_1 [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) :
    IsRationalizableHier N i x ↔ IsRationalizable N i x :=
  ⟨fun ⟨_, _, _, h⟩ => isRationalizable_of_isWeakBeliefHierarchy h.toIsWeakBeliefHierarchy,
    isRationalizableHier_of_isRationalizable⟩

/-- **Claim** (O&R, §4.1, p. 55). The second and fourth conditions of Definition 54.1 are
superfluous: dropping them gives an equivalent definition. -/
theorem claim_4_1_e [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) :
    IsRationalizableHier N i x ↔ ∃ X μ₁ μ, IsWeakBeliefHierarchy N i x X μ₁ μ :=
  ⟨fun ⟨X, μ₁, μ, h⟩ => ⟨X, μ₁, μ, h.toIsWeakBeliefHierarchy⟩,
    fun ⟨_, _, _, h⟩ => isRationalizableHier_of_isRationalizable
      (isRationalizable_of_isWeakBeliefHierarchy h)⟩

/-- The game in which every payoff is `0`: every action is a best response to every belief. -/
def zeroPayoffGame (ι : Type*) (A : ι → Type*) : NormalForm ι A := ⟨fun _ _ => 0⟩

/-- In the zero-payoff game every action is a best response to every belief. -/
theorem isBRToBelief_zeroPayoffGame [DecidableEq ι] (i : ι) (μ : Belief A i) (x : A i) :
    IsBRToBelief (zeroPayoffGame ι A) i μ x := fun _ => by
  simp [beliefValue, zeroPayoffGame]

/-- **Claim** (O&R, §4.1, p. 55). `Xᵢ¹` is required to be empty; with two players `i ≠ j` the
conditions force `Xᵢᵗ = ∅` for every odd `t` and `Xⱼᵗ = ∅` for every even `t`. -/
theorem claim_4_1_f [DecidableEq ι] {N : NormalForm ι A} {i j : ι} {x : A i}
    {X : ℕ → (j : ι) → Set (A j)} {μ₁ : Belief A i} {μ : ℕ → (j : ι) → A j → Belief A j}
    (h : IsBeliefHierarchy N i x X μ₁ μ) (htwo : ∀ k, k = i ∨ k = j) :
    ∀ s, X (2 * s + 1) i = ∅ ∧ X (2 * s + 2) j = ∅ := by
  have step : ∀ t, 1 ≤ t → ∀ l l' : ι, (∀ k, k ≠ l → k = l') → X t l' = ∅ → X (t + 1) l = ∅ := by
    intro t ht l l' hl hX
    rw [h.later (t + 1) (by omega) l, Nat.add_sub_cancel]
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro a ⟨k, hk, c, hc, -⟩
    obtain rfl := hl k (Ne.symm hk)
    rw [hX] at hc
    exact hc
  have hj : ∀ k, k ≠ j → k = i := fun k hk => (htwo k).resolve_right hk
  have hi : ∀ k, k ≠ i → k = j := fun k hk => (htwo k).resolve_left hk
  intro s
  induction s with
  | zero => exact ⟨h.first_self, step 1 le_rfl j i hj h.first_self⟩
  | succ s ih =>
    have h1 : X (2 * (s + 1) + 1) i = ∅ := by
      rw [show 2 * (s + 1) + 1 = (2 * s + 2) + 1 by ring]
      exact step _ (by omega) i j hi ih.2
    refine ⟨h1, ?_⟩
    rw [show 2 * (s + 1) + 2 = (2 * (s + 1) + 1) + 1 by ring]
    exact step _ (by omega) j i hj h1

/-- **Claim** (O&R, §4.1, p. 55). With at least three players, `Xᵢ¹` is the only set forced to be
empty: in the game with zero payoffs (any nonempty action sets) there is a belief hierarchy for
any action `xᵢ` in which every other `Xⱼᵗ` (`t ≥ 1`) is nonempty. -/
theorem claim_4_1_f_three [DecidableEq ι] [∀ j, Nonempty (A j)]
    (h3 : ∀ j k : ι, ∃ l, l ≠ j ∧ l ≠ k) (i : ι) (x : A i) :
    ∃ X μ₁ μ, IsBeliefHierarchy (zeroPayoffGame ι A) i x X μ₁ μ ∧
      ∀ t, 1 ≤ t → ∀ j, (t = 1 → j ≠ i) → (X t j).Nonempty := by
  let c : Profile A := fun l => Classical.arbitrary (A l)
  let ν : (k : ι) → A k → Belief A k := fun k _ => PMF.pure (others c k)
  refine ⟨_, _, _, isBeliefHierarchy_hierarchySets _ i x (PMF.pure (others c i)) ν
    (isBRToBelief_zeroPayoffGame _ _ _) fun _ _ _ _ _ => isBRToBelief_zeroPayoffGame _ _ _, ?_⟩
  have h1 : ∀ j, j ≠ i → c j ∈ hierarchySets i (PMF.pure (others c i)) ν 1 j :=
    fun j hj => ⟨hj, others c i, by simp, rfl⟩
  have h2 : ∀ s j, c j ∈ hierarchySets i (PMF.pure (others c i)) ν (s + 2) j := by
    intro s
    induction s with
    | zero =>
      intro j
      obtain ⟨l, hlj, hli⟩ := h3 j i
      exact ⟨l, Ne.symm hlj, c l, h1 l hli, others c l, by simp [ν], rfl⟩
    | succ s ih =>
      intro j
      obtain ⟨l, hlj, -⟩ := h3 j j
      exact ⟨l, Ne.symm hlj, c l, ih l, others c l, by simp [ν], rfl⟩
  intro t ht j hj
  rcases Nat.lt_or_ge t 2 with h | h
  · obtain rfl : t = 1 := by omega
    exact ⟨c j, h1 j (hj rfl)⟩
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
    exact ⟨c j, h2 s j⟩

/-- **Claim** (O&R, §4.1, p. 55). Interpretation of the sets of Definition 54.1: for `j ≠ i`,
`Xⱼ¹` is the set of actions of `j` assigned positive probability by (the `j`-marginal of) `μᵢ¹`;
for `t ≥ 2`, `Xⱼᵗ` is the set of actions of `j` assigned positive probability by some belief
`μₖᵗ(aₖ)` with `k ≠ j` and `aₖ ∈ Xₖᵗ⁻¹`. -/
theorem claim_4_1_g [DecidableEq ι] {N : NormalForm ι A} {i : ι} {x : A i}
    {X : ℕ → (j : ι) → Set (A j)} {μ₁ : Belief A i} {μ : ℕ → (j : ι) → A j → Belief A j}
    (h : IsBeliefHierarchy N i x X μ₁ μ) :
    (∀ j (hj : j ≠ i), X 1 j = (μ₁.map fun b => b ⟨j, hj⟩).support) ∧
      ∀ t, 2 ≤ t → ∀ j, X t j =
        ⋃ k, ⋃ (hk : j ≠ k), ⋃ c ∈ X (t - 1) k, ((μ t k c).map fun b => b ⟨j, hk⟩).support := by
  refine ⟨fun j hj => by rw [h.first_others j hj, PMF.support_map]; rfl, fun t ht j => ?_⟩
  rw [h.later t ht j]
  ext a
  simp only [PMF.support_map, Set.mem_iUnion, Set.mem_image, exists_prop]
  rfl

/-- **Claim** (O&R, §4.1, p. 55). The illustration of Definition 54.1: three players (`0`, `1`,
`2` for the book's players 1, 2, 3), each with the actions `A` (`true`) and `B` (`false`). If the
belief `μ₁¹` rationalizing player 1's action assigns positive probability to the choices
`(A, A)` and `(B, B)` of players 2 and 3, then `X₂¹ = X₃¹ = {A, B}`, and `X₁²` consists of all
actions of player 1 assigned positive probability by `μ₂²(A)`, `μ₂²(B)`, `μ₃²(A)` or `μ₃²(B)`. -/
theorem claim_4_1_h (N : NormalForm (Fin 3) fun _ => Bool) (x : Bool)
    {X : ℕ → (j : Fin 3) → Set Bool} {μ₁ : Belief (fun _ : Fin 3 => Bool) 0}
    {μ : ℕ → (j : Fin 3) → Bool → Belief (fun _ : Fin 3 => Bool) j}
    (h : IsBeliefHierarchy N 0 x X μ₁ μ) (hAA : μ₁ (fun _ => true) ≠ 0)
    (hBB : μ₁ (fun _ => false) ≠ 0) :
    X 1 1 = Set.univ ∧ X 1 2 = Set.univ ∧
      X 2 0 = {a | ∃ k : Fin 3, ∃ hk : (0 : Fin 3) ≠ k, ∃ c : Bool,
        ∃ b ∈ (μ 2 k c).support, b ⟨0, hk⟩ = a} := by
  have hX1 : ∀ k : Fin 3, k ≠ 0 → X 1 k = Set.univ := by
    intro k hk
    rw [h.first_others k hk]
    refine Set.eq_univ_of_forall fun a => ?_
    cases a
    · exact ⟨fun _ => false, (PMF.mem_support_iff _ _).mpr hBB, rfl⟩
    · exact ⟨fun _ => true, (PMF.mem_support_iff _ _).mpr hAA, rfl⟩
  refine ⟨hX1 1 (by decide), hX1 2 (by decide), ?_⟩
  rw [h.later 2 le_rfl 0]
  ext a
  constructor
  · rintro ⟨k, hk, c, -, b, hb, rfl⟩
    exact ⟨k, hk, c, b, hb, rfl⟩
  · rintro ⟨k, hk, c, b, hb, rfl⟩
    refine ⟨k, hk, c, ?_, b, hb, rfl⟩
    rw [show (2 : ℕ) - 1 = 1 from rfl, hX1 k (Ne.symm hk)]
    trivial

/-- The belief of player 1 in the illustration on p. 55: players 2 and 3 choose `(A, A)` or
`(B, B)`, each with probability `1/2` (a correlated belief). -/
noncomputable def illustrationBelief : Belief (fun _ : Fin 3 => Bool) 0 :=
  (PMF.uniformOfFintype Bool).map fun c _ => c

/-- `illustrationBelief` gives `(A, A)` and `(B, B)` positive probability. -/
theorem illustrationBelief_ne_zero (c : Bool) : illustrationBelief (fun _ => c) ≠ 0 := by
  rw [← PMF.mem_support_iff, illustrationBelief, PMF.support_map]
  exact ⟨c, by simp, rfl⟩

/-- **Claim** (O&R, §4.1, p. 55). In the illustration, the beliefs of players 2 and 3 justifying
their choices need not induce the same belief about player 1: here (zero payoffs, player 1's
belief `illustrationBelief`) `μ₂²(A)` gives player 1 the action `B` and `μ₃²(A)` the action `A`
for sure. -/
theorem claim_4_1_h_disagree :
    ∃ X μ, IsBeliefHierarchy (zeroPayoffGame (Fin 3) fun _ => Bool) 0 true X
        illustrationBelief μ ∧
      illustrationBelief (fun _ => true) ≠ 0 ∧ illustrationBelief (fun _ => false) ≠ 0 ∧
      (μ 2 1 true).map (fun b => b ⟨0, by decide⟩) ≠
        (μ 2 2 true).map (fun b => b ⟨0, by decide⟩) := by
  let ν : (k : Fin 3) → Bool → Belief (fun _ : Fin 3 => Bool) k :=
    fun k _ => PMF.pure fun _ => decide (k = 2)
  refine ⟨_, _, isBeliefHierarchy_hierarchySets _ 0 true illustrationBelief ν
    (isBRToBelief_zeroPayoffGame _ _ _) fun _ _ _ _ _ => isBRToBelief_zeroPayoffGame _ _ _,
    illustrationBelief_ne_zero true, illustrationBelief_ne_zero false, ?_⟩
  intro h
  have := congrArg PMF.support h
  simp [ν, PMF.pure_map, PMF.support_pure] at this

/-- **Claim** (O&R, §4.1, p. 55). In the illustration, the beliefs of players 2 and 3 need not
assign positive probability to player 1's action `A`: here (zero payoffs, player 1's belief
`illustrationBelief`) none of `μ₂²(A)`, `μ₂²(B)`, `μ₃²(A)`, `μ₃²(B)` does, and `X₁² = {B}`. -/
theorem claim_4_1_h_no_A :
    ∃ X μ, IsBeliefHierarchy (zeroPayoffGame (Fin 3) fun _ => Bool) 0 true X
        illustrationBelief μ ∧
      (∀ k (hk : (0 : Fin 3) ≠ k) c, true ∉ ((μ 2 k c).map fun b => b ⟨0, hk⟩).support) ∧
      X 2 0 = {false} := by
  let ν : (k : Fin 3) → Bool → Belief (fun _ : Fin 3 => Bool) k :=
    fun _ _ => PMF.pure fun _ => false
  refine ⟨_, _, isBeliefHierarchy_hierarchySets _ 0 true illustrationBelief ν
    (isBRToBelief_zeroPayoffGame _ _ _) fun _ _ _ _ _ => isBRToBelief_zeroPayoffGame _ _ _,
    fun k hk c => by simp [ν, PMF.pure_map, PMF.support_pure], ?_⟩
  ext a
  constructor
  · rintro ⟨k, hk, c, -, b, hb, rfl⟩
    simp only [ν, PMF.support_pure, Set.mem_singleton_iff] at hb
    simp [hb]
  · rintro rfl
    refine ⟨1, by decide, true, ⟨by decide, fun _ => true, ?_, rfl⟩, fun _ => false, by simp [ν],
      rfl⟩
    exact (PMF.mem_support_iff _ _).mpr (illustrationBelief_ne_zero true)

/-! ### Independent beliefs (claims 4.1 (o), (p), p. 57) -/

/-- **Claim** (O&R, §4.1, p. 57). A belief is a *product belief* if it is a product of
independent distributions, one for each of the other players. -/
def IsProductBelief [Fintype ι] [DecidableEq ι] {i : ι} (μ : Belief A i) : Prop :=
  ∃ ν : (k : {k // k ≠ i}) → PMF (A k), ∀ b, μ b = ∏ k, ν k (b k)

/-- A degenerate belief is a product belief. -/
theorem isProductBelief_pure [Fintype ι] [DecidableEq ι] {i : ι} (b₀ : OthersProfile A i) :
    IsProductBelief (PMF.pure b₀) := by
  refine ⟨fun k => PMF.pure (b₀ k), fun b => ?_⟩
  by_cases hb : b = b₀
  · subst hb
    simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hb
    simp only [PMF.pure_apply, hb, ↓reduceIte]
    exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])).symm

/-- The support of a product belief lies in `Z₋ᵢ` iff the support of each factor lies in the
corresponding `Z_k`. -/
theorem support_subset_othersSet_iff_of_prod [Fintype ι] [DecidableEq ι] {i : ι}
    {μ : Belief A i} {ν : (k : {k // k ≠ i}) → PMF (A k)} (hμ : ∀ b, μ b = ∏ k, ν k (b k))
    (Z : (j : ι) → Set (A j)) :
    μ.support ⊆ othersSet Z i ↔ ∀ k, (ν k).support ⊆ Z k := by
  constructor
  · intro h k a ha
    let b : OthersProfile A i := Function.update (fun l => (ν l).support_nonempty.some) k a
    have hb : b ∈ μ.support := by
      rw [PMF.mem_support_iff, hμ, Finset.prod_ne_zero_iff]
      intro l _
      by_cases hl : l = k
      · subst hl
        simpa [b] using (PMF.mem_support_iff _ _).mp ha
      · simp only [b, Function.update_of_ne hl]
        exact (PMF.mem_support_iff _ _).mp (ν l).support_nonempty.some_mem
    simpa [b] using h hb k
  · intro h b hb k
    rw [PMF.mem_support_iff, hμ, Finset.prod_ne_zero_iff] at hb
    exact h k ((PMF.mem_support_iff _ _).mpr (hb k (Finset.mem_univ k)))

/-- **Claim** (O&R, §4.1, p. 57). The condition of Definition 55.1 with every belief required to
be a product of independent distributions. -/
def IsIndepRationalizingFamily [Fintype ι] [DecidableEq ι] (N : NormalForm ι A)
    (Z : (j : ι) → Set (A j)) : Prop :=
  ∀ j, ∀ x ∈ Z j, ∃ μ : Belief A j, IsProductBelief μ ∧ μ.support ⊆ othersSet Z j ∧
    IsBRToBelief N j μ x

/-- **Claim** (O&R, §4.1, p. 57). Rationalizability with independent beliefs (the notion of most
of the literature): Definition 55.1 with product beliefs. -/
def IsRationalizableIndep [Fintype ι] [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) :
    Prop :=
  ∃ Z, IsIndepRationalizingFamily N Z ∧ x ∈ Z i

/-- **Claim** (O&R, §4.1, p. 57). The alternative definition: `xᵢ` is rationalizable with
independent beliefs iff there are sets `Zⱼ ⊆ Aⱼ` with `xᵢ ∈ Zᵢ` such that every `aⱼ ∈ Zⱼ` is a best
response to a product `⊗_{k ≠ j} νₖ` of independent distributions with each `νₖ` supported on
`Zₖ`. -/
theorem claim_4_1_p [Fintype ι] [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) :
    IsRationalizableIndep N i x ↔ ∃ Z : (j : ι) → Set (A j), x ∈ Z i ∧ ∀ j, ∀ a ∈ Z j,
      ∃ ν : (k : {k // k ≠ j}) → PMF (A k), (∀ k, (ν k).support ⊆ Z k) ∧
        ∃ μ : Belief A j, (∀ b, μ b = ∏ k, ν k (b k)) ∧ IsBRToBelief N j μ a := by
  constructor
  · rintro ⟨Z, hZ, hx⟩
    refine ⟨Z, hx, fun j a ha => ?_⟩
    obtain ⟨μ, ⟨ν, hν⟩, hsupp, hbr⟩ := hZ j a ha
    exact ⟨ν, (support_subset_othersSet_iff_of_prod hν Z).mp hsupp, μ, hν, hbr⟩
  · rintro ⟨Z, hx, hZ⟩
    refine ⟨Z, fun j a ha => ?_, hx⟩
    obtain ⟨ν, hsupp, μ, hν, hbr⟩ := hZ j a ha
    exact ⟨μ, ⟨ν, hν⟩, (support_subset_othersSet_iff_of_prod hν Z).mpr hsupp, hbr⟩

/-- Rationalizability with independent beliefs implies rationalizability (Definition 55.1). -/
theorem isRationalizable_of_isRationalizableIndep [Fintype ι] [DecidableEq ι]
    {N : NormalForm ι A} {i : ι} {x : A i} (h : IsRationalizableIndep N i x) :
    IsRationalizable N i x := by
  obtain ⟨Z, hZ, hx⟩ := h
  exact ⟨Z, fun j a ha => let ⟨μ, _, h1, h2⟩ := hZ j a ha; ⟨μ, h1, h2⟩, hx⟩

/-- **Claim** (O&R, §4.1, p. 54). Beliefs may be correlated: in the illustration on p. 55, the
belief of player 1 that players 2 and 3 choose `(A, A)` or `(B, B)` with equal probabilities is
not a product of independent distributions. -/
theorem claim_4_1_b_correlated : ¬IsProductBelief illustrationBelief := by
  rintro ⟨ν, hν⟩
  have hnz : ∀ k (c : Bool), ν k c ≠ 0 := by
    intro k c
    have hpos := illustrationBelief_ne_zero c
    rw [hν, Finset.prod_ne_zero_iff] at hpos
    exact hpos k (Finset.mem_univ k)
  let b : OthersProfile (fun _ : Fin 3 => Bool) 0 := fun k => decide (k.1 = 1)
  have hb0 : illustrationBelief b = 0 := by
    rw [PMF.apply_eq_zero_iff, illustrationBelief, PMF.support_map]
    rintro ⟨c, -, hc⟩
    have h1 := congrFun hc ⟨1, by decide⟩
    have h2 := congrFun hc ⟨2, by decide⟩
    simp only [b] at h1 h2
    rw [h1] at h2
    revert h2
    decide
  have := hν b
  rw [hb0] at this
  exact Finset.prod_ne_zero_iff.mpr (fun k _ => hnz k (b k)) this.symm

/-- With two players every belief is a product belief (there is only one other player). -/
theorem isProductBelief_of_two [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (htwo : ∀ k, k = i ∨ k = j) {l : ι} (μ : Belief A l) : IsProductBelief μ := by
  have hsub : ∀ a c : ι, a ≠ l → c ≠ l → a = c := by
    intro a c ha hc
    rcases htwo a with rfl | rfl <;> rcases htwo c with rfl | rfl <;>
      rcases htwo l with rfl | rfl <;> simp_all
  have o : {k // k ≠ l} :=
    if hl : l = i then ⟨j, fun h => hij (h.trans hl).symm⟩ else ⟨i, fun h => hl h.symm⟩
  have : Subsingleton {k // k ≠ l} := ⟨fun a c => Subtype.ext (hsub a c a.2 c.2)⟩
  refine ⟨fun k => μ.map fun b => b k, fun b => ?_⟩
  rw [Fintype.prod_subsingleton _ o, PMF.map_apply, tsum_eq_single b]
  · simp
  · intro b' hb'
    have hne : b o ≠ b' o := by
      intro h
      refine hb' (funext fun k => ?_)
      obtain rfl := Subsingleton.elim k o
      exact h.symm
    simp [hne]

/-- **Claim** (O&R, §4.1, p. 57). Restricting beliefs to products of independent distributions
is inconsequential in a two-player game: every belief is a product, the two kinds of
rationalizing family coincide, and so do the two notions of rationalizability. -/
theorem claim_4_1_o [Fintype ι] [DecidableEq ι] (N : NormalForm ι A) {i j : ι} (hij : i ≠ j)
    (htwo : ∀ k, k = i ∨ k = j) :
    (∀ l (μ : Belief A l), IsProductBelief μ) ∧
      (∀ Z, IsIndepRationalizingFamily N Z ↔ IsRationalizingFamily N Z) ∧
      ∀ l (a : A l), IsRationalizableIndep N l a ↔ IsRationalizable N l a := by
  have hprod : ∀ l (μ : Belief A l), IsProductBelief μ :=
    fun _ μ => isProductBelief_of_two hij htwo μ
  have hfam : ∀ Z, IsIndepRationalizingFamily N Z ↔ IsRationalizingFamily N Z := by
    intro Z
    constructor
    · intro h k a ha
      obtain ⟨μ, -, h1, h2⟩ := h k a ha
      exact ⟨μ, h1, h2⟩
    · intro h k a ha
      obtain ⟨μ, h1, h2⟩ := h k a ha
      exact ⟨μ, hprod k μ, h1, h2⟩
  exact ⟨hprod, hfam, fun l a => exists_congr fun Z => and_congr_left' (hfam Z)⟩

/-! ### Bridge to MWG Chapter 8 beliefs (finite games) -/

/-- Summing over profiles is summing over the pairs `(a₋ᵢ, yᵢ)` (`Equiv.piSplitAt`). -/
theorem sum_profile_eq_sum_combine [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)] (i : ι)
    (f : Profile A → ℝ) :
    ∑ s, f s = ∑ b : OthersProfile A i, ∑ y : A i, f (combine b y) := by
  rw [← (Equiv.piSplitAt i A).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- `((a₋ᵢ, xᵢ)₋ᵢ, yᵢ) = (a₋ᵢ, yᵢ)`, in `Function.update` form. -/
theorem update_combine [DecidableEq ι] {i : ι} (b : OthersProfile A i) (x y : A i) :
    update (combine b x) i y = combine b y := by
  rw [← combine_others, others_combine]

/-- The MWG form of a belief `μ` of player `i`: the probability vector on full profiles that
puts `μ(a₋ᵢ)` on `(a₋ᵢ, x₀)` (MWG's `beliefPayoff` ignores the `i`-th coordinate). -/
noncomputable def toFullBelief [DecidableEq ι] [∀ j, DecidableEq (A j)] {i : ι}
    (μ : Belief A i) (x₀ : A i) : Profile A → ℝ :=
  fun s => if s i = x₀ then (μ (others s i)).toReal else 0

/-- `toFullBelief μ x₀` is an MWG belief (a probability vector on full profiles). -/
theorem isBelief_toFullBelief [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] {i : ι} (μ : Belief A i) (x₀ : A i) :
    MWG.SimultaneousMoveGames.IsBelief (toFullBelief μ x₀) := by
  refine ⟨fun s => ?_, ?_⟩
  · unfold toFullBelief
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  · rw [sum_profile_eq_sum_combine i]
    simp only [toFullBelief, combine_self, others_combine, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    have h1 := μ.tsum_coe
    rw [tsum_fintype] at h1
    rw [← ENNReal.toReal_sum fun b _ => μ.apply_ne_top b, h1, ENNReal.toReal_one]

/-- MWG's expected payoff of a pure strategy against a belief on full profiles. -/
theorem beliefPayoff_pureMixed [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (N : NormalForm ι A) (i : ι) (ν : Profile A → ℝ) (y : A i) :
    MWG.SimultaneousMoveGames.beliefPayoff N i ν (pureMixed y) =
      ∑ s, ν s * N.payoff i (update s i y) := by
  unfold MWG.SimultaneousMoveGames.beliefPayoff
  simp only [MWG.SimultaneousMoveGames.mixedPayoff_pureProfile_update]

/-- MWG's expected payoff is linear in the mixed strategy:
`U(τ) = ∑_y τ(y) U(e(y))`. -/
theorem beliefPayoff_eq_sum_pure [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (N : NormalForm ι A) (i : ι) (ν : Profile A → ℝ) (τ : A i → ℝ) :
    MWG.SimultaneousMoveGames.beliefPayoff N i ν τ =
      ∑ y, τ y * MWG.SimultaneousMoveGames.beliefPayoff N i ν (pureMixed y) := by
  unfold MWG.SimultaneousMoveGames.beliefPayoff
  simp_rw [MWG.SimultaneousMoveGames.mixedPayoff_update_eq_sum_pure N _ i τ i, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The expected payoffs agree: MWG's `beliefPayoff` against `toFullBelief μ x₀` of the pure
strategy `y` is `beliefValue N i μ y`. -/
theorem beliefPayoff_toFullBelief [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (N : NormalForm ι A) (i : ι) (μ : Belief A i) (x₀ y : A i) :
    MWG.SimultaneousMoveGames.beliefPayoff N i (toFullBelief μ x₀) (pureMixed y) =
      beliefValue N i μ y := by
  rw [beliefPayoff_pureMixed, sum_profile_eq_sum_combine i, beliefValue_eq_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [toFullBelief, update_combine]

/-- The marginal on `A₋ᵢ` of an MWG belief on full profiles, as a belief of player `i`. -/
noncomputable def othersMarginal [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (i : ι) (ν : Profile A → ℝ)
    (hν : MWG.SimultaneousMoveGames.IsBelief ν) : Belief A i :=
  PMF.ofFintype (fun b => ENNReal.ofReal (∑ y, ν (combine b y))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => Finset.sum_nonneg fun y _ => hν.1 _,
      ← sum_profile_eq_sum_combine i, hν.2, ENNReal.ofReal_one])

/-- The expected payoffs agree: MWG's `beliefPayoff` against `ν` of the pure strategy `y` is
the expected payoff of `y` against the marginal of `ν` on `A₋ᵢ`. -/
theorem beliefPayoff_eq_beliefValue_othersMarginal [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] (N : NormalForm ι A) (i : ι)
    (ν : Profile A → ℝ) (hν : MWG.SimultaneousMoveGames.IsBelief ν) (y : A i) :
    MWG.SimultaneousMoveGames.beliefPayoff N i ν (pureMixed y) =
      beliefValue N i (othersMarginal i ν hν) y := by
  rw [beliefPayoff_pureMixed, sum_profile_eq_sum_combine i, beliefValue_eq_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [othersMarginal, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun y _ => hν.1 _), Finset.sum_mul]
  simp only [update_combine]

/-- Bridge to MWG Chapter 8: `xᵢ` is a best response to the belief `μ` iff, in MWG's terms,
the pure strategy `xᵢ` is a best response among all mixed strategies to the correlated belief
`toFullBelief μ x₀`. -/
theorem isBRToBelief_iff_toFullBelief [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (N : NormalForm ι A) (i : ι) (μ : Belief A i) (x₀ x : A i) :
    IsBRToBelief N i μ x ↔ ∀ τ', IsMixedStrategy τ' →
      MWG.SimultaneousMoveGames.beliefPayoff N i (toFullBelief μ x₀) τ' ≤
        MWG.SimultaneousMoveGames.beliefPayoff N i (toFullBelief μ x₀) (pureMixed x) := by
  constructor
  · intro h τ' hτ'
    rw [beliefPayoff_eq_sum_pure, beliefPayoff_toFullBelief]
    calc ∑ y, τ' y * MWG.SimultaneousMoveGames.beliefPayoff N i (toFullBelief μ x₀)
          (pureMixed y)
        ≤ ∑ y, τ' y * beliefValue N i μ x := Finset.sum_le_sum fun y _ => by
          rw [beliefPayoff_toFullBelief]
          exact mul_le_mul_of_nonneg_left (h y) (hτ'.1 y)
      _ = beliefValue N i μ x := by rw [← Finset.sum_mul, hτ'.2, one_mul]
  · intro h y
    have := h (pureMixed y) (isMixedStrategy_pureMixed y)
    rwa [beliefPayoff_toFullBelief, beliefPayoff_toFullBelief] at this

/-- Bridge to MWG Chapter 8: an action is a best response to some belief (on `A₋ᵢ`) iff it is a
best response, among mixed strategies, to some MWG correlated belief `IsBelief` on full
profiles. -/
theorem exists_isBRToBelief_iff_isBelief [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (N : NormalForm ι A) (i : ι) (x : A i) :
    (∃ μ : Belief A i, IsBRToBelief N i μ x) ↔
      ∃ ν, MWG.SimultaneousMoveGames.IsBelief ν ∧ ∀ τ', IsMixedStrategy τ' →
        MWG.SimultaneousMoveGames.beliefPayoff N i ν τ' ≤
          MWG.SimultaneousMoveGames.beliefPayoff N i ν (pureMixed x) := by
  constructor
  · rintro ⟨μ, hμ⟩
    exact ⟨toFullBelief μ x, isBelief_toFullBelief μ x,
      (isBRToBelief_iff_toFullBelief N i μ x x).mp hμ⟩
  · rintro ⟨ν, hν, h⟩
    refine ⟨othersMarginal i ν hν, fun y => ?_⟩
    rw [← beliefPayoff_eq_beliefValue_othersMarginal, ← beliefPayoff_eq_beliefValue_othersMarginal]
    exact h _ (isMixedStrategy_pureMixed y)

/-- Through MWG's `correlated_iff_not_dominated`: in a finite game an action is a best response
to some belief iff it is not strictly dominated by a mixed strategy. -/
theorem exists_isBRToBelief_iff_not_mixedStrictlyDominated [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] (N : NormalForm ι A) (i : ι) (x : A i) :
    (∃ μ : Belief A i, IsBRToBelief N i μ x) ↔
      ¬MWG.SimultaneousMoveGames.MixedStrictlyDominated N i (pureMixed x) :=
  (exists_isBRToBelief_iff_isBelief N i x).trans
    (MWG.SimultaneousMoveGames.correlated_iff_not_dominated N i x)

/-- With two players `p ≠ q`, MWG's payoff of `τ` against the independent profile of the
marginals of a belief `ν` equals MWG's expected payoff of `τ` against `ν` itself (the payoff
depends on the single rival's strategy only). -/
theorem mixedPayoff_marginal_eq_beliefPayoff [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (N : NormalForm ι A) {p q : ι} (hqp : q ≠ p)
    (hcov : ∀ l, l = p ∨ l = q) {ν : Profile A → ℝ} (hν : MWG.SimultaneousMoveGames.IsBelief ν)
    (τ : A p → ℝ) :
    N.mixedPayoff (update (MWG.SimultaneousMoveGames.marginal ν) p τ) p =
      MWG.SimultaneousMoveGames.beliefPayoff N p ν τ := by
  rw [MWG.SimultaneousMoveGames.mixedPayoff_update_eq_expect N _ p
    ((MWG.SimultaneousMoveGames.isMixedProfile_marginal hν) p).2 τ p]
  unfold MWG.SimultaneousMoveGames.beliefPayoff
  refine (MWG.SimultaneousMoveGames.expect_eq_mixedPayoff_marginals hν q _ ?_).symm
  intro s s' hs
  congr 1
  funext l
  rcases hcov l with rfl | rfl
  · simp
  · simp [update_of_ne hqp, MWG.SimultaneousMoveGames.pureProfile, hs]

/-- **Claim** (O&R, §4.1, p. 57), MWG side, one direction. With two players, an action that is
rationalizable in O&R's sense (Definition 55.1) is rationalizable in MWG's sense with
probabilistic conjectures (`RationalizableConv`, MWG Definition 8.C.2 with footnote 1). The
converse goes through Proposition 61.2 and MWG's `rationalizableConv_iff_two`. -/
theorem rationalizableConv_of_isRationalizable_two [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] (N : NormalForm ι A) {i j : ι} (hij : i ≠ j)
    (htwo : ∀ k, k = i ∨ k = j) {k : ι} {a : A k} (h : IsRationalizable N k a) :
    MWG.SimultaneousMoveGames.RationalizableConv N k (pureMixed a) := by
  obtain ⟨Z, hZ, ha⟩ := h
  have hother : ∀ p : ι, ∃ q, q ≠ p ∧ ∀ l, l = p ∨ l = q := by
    intro p
    rcases htwo p with rfl | rfl
    · exact ⟨j, hij.symm, htwo⟩
    · exact ⟨i, hij, fun l => (htwo l).symm⟩
  refine MWG.SimultaneousMoveGames.rationalizableConv_of_bestResponseSet
    (T := fun l => pureMixed '' Z l) ?_ ?_ ⟨a, ha, rfl⟩
  · rintro l _ ⟨z, -, rfl⟩
    exact isMixedStrategy_pureMixed z
  · rintro p _ ⟨z, hz, rfl⟩
    obtain ⟨q, hqp, hcov⟩ := hother p
    obtain ⟨μ, hsupp, hbr⟩ := hZ p z hz
    have hν := isBelief_toFullBelief μ z
    refine ⟨MWG.SimultaneousMoveGames.marginal (toFullBelief μ z),
      MWG.SimultaneousMoveGames.isMixedProfile_marginal hν, fun l hl => ?_,
      ⟨isMixedStrategy_pureMixed z, fun τ' hτ' => ?_⟩⟩
    · obtain rfl : l = q := (hcov l).resolve_left hl
      have hrepr : MWG.SimultaneousMoveGames.marginal (toFullBelief μ z) l =
          ∑ s ∈ Finset.univ.filter (fun s => toFullBelief μ z s ≠ 0),
            toFullBelief μ z s • pureMixed (s l) := by
        funext b
        simp only [MWG.SimultaneousMoveGames.marginal, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, pureMixed, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases h1 : toFullBelief μ z s = 0
        · simp [h1]
        · by_cases h2 : s l = b
          · simp [h1, h2]
          · simp [h1, h2, Ne.symm h2]
      have hmem : ∀ s ∈ Finset.univ.filter (fun s => toFullBelief μ z s ≠ 0), s l ∈ Z l := by
        intro s hs
        have h0 := (Finset.mem_filter.mp hs).2
        unfold toFullBelief at h0
        split_ifs at h0 with hsz
        · have hμs : μ (others s p) ≠ 0 := fun h' => h0 (by simp [h'])
          exact hsupp ((PMF.mem_support_iff _ _).mpr hμs) ⟨l, hl⟩
        · exact absurd rfl h0
      rw [hrepr]
      refine (convex_convexHull ℝ _).sum_mem (fun s _ => hν.1 s) ?_
        fun s hs => subset_convexHull ℝ _ ⟨s l, hmem s hs, rfl⟩
      rw [Finset.sum_filter_ne_zero]
      exact hν.2
    · rw [mixedPayoff_marginal_eq_beliefPayoff N hqp hcov hν,
        mixedPayoff_marginal_eq_beliefPayoff N hqp hcov hν]
      exact (isBRToBelief_iff_toFullBelief N p μ z z).mp hbr τ' hτ'

/-! ### Rationalizability is weaker than Nash equilibrium (claim 4.1 (a)) -/

/-- **Claim** (O&R, §4.1, pp. 53-54). The solution concepts of this chapter are weaker than Nash
equilibrium: every action of a (pure) Nash equilibrium is rationalizable (take `Zⱼ = {a*ⱼ}` and
the degenerate beliefs on `a*₋ⱼ`). -/
theorem claim_4_1_a [DecidableEq ι] (N : NormalForm ι A) (a : Profile A)
    (ha : (StrategicGame.ofPayoff N).IsNashEquilibrium a) (j : ι) :
    IsRationalizable N j (a j) := by
  refine ⟨fun k => {a k}, fun k y hy => ?_, rfl⟩
  obtain rfl : y = a k := hy
  refine ⟨PMF.pure (others a k), fun b hb l => ?_, fun y' => ?_⟩
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hb
    subst hb
    rfl
  · rw [beliefValue_pure, beliefValue_pure, combine_others, combine_others, update_eq_self]
    exact ha.pref_update k y'

end OR.Rationalizability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Never-best responses and dominated actions

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 4, §4.2.1 (pp. 59-60) and the
opening of §4.3 (p. 62).

* **Mixed strategies.** A mixed strategy of player `i` is a probability mass function
  `αᵢ : PMF (A i)` (the same class as the beliefs of `ORRationalizability.Rationalizable`), and
  `mixedValue N i αᵢ a₋ᵢ = Uᵢ(a₋ᵢ, αᵢ) = ∑' xᵢ, αᵢ(xᵢ) uᵢ(a₋ᵢ, xᵢ)`. For a finite action set
  these are all mixed strategies (`pmfToVec`, `vecToPMF` translate to MWG's probability
  vectors).
* **Definition 59.1.** `IsNeverBestResponse N i xᵢ`: `xᵢ` is a best response to no belief
  (`definition_59_1`). Never-best responses are not rationalizable (`claim_4_2_b`); `xᵢ` is a
  never-best response iff against every belief some action is strictly better
  (`claim_4_2_c`).
* **Definition 59.2.** `IsStrictlyDominated N i xᵢ`: some mixed strategy is strictly better
  than `xᵢ` against every `a₋ᵢ` (`definition_59_2`); for finite games it is MWG's
  `MixedStrictlyDominated N i (pureMixed xᵢ)` (`isStrictlyDominated_iff_mixedStrictlyDominated`).
* **Lemma 60.1** (`lemma_60_1`): in a finite game an action is a never-best response iff it is
  strictly dominated, through MWG's `correlated_iff_not_dominated` (Gordan's alternative). The
  direction "strictly dominated ⇒ never-best response" holds in every game with bounded
  payoffs (`isNeverBestResponse_of_isStrictlyDominated`), hence strictly dominated actions are
  not rationalizable (`not_isRationalizable_of_isStrictlyDominated`).
* **Definition 62.1.** `IsWeaklyDominated N i xᵢ` (`definition_62_1`), MWG's
  `MixedWeaklyDominated` for finite games (`isWeaklyDominated_iff_mixedWeaklyDominated`). An
  action weakly dominated by another action is weakly dominated (`claim_4_3_a`, with the bridge
  `exists_isWeaklyDominatedBy_iff_weaklyDominated` to MWG's pure `WeaklyDominated`); an action
  that is weakly but not strictly dominated is a best response to some belief (`claim_4_3_b`).
* **Dominance within a subgame.** For iterated elimination (§4.2.2, §4.3) the relative notions
  `IsStrictlyDominatedIn N X i xᵢ` and `IsWeaklyDominatedIn N X i xᵢ` (dominators supported on
  `Xᵢ`, compared against every `a₋ᵢ ∈ X₋ᵢ`) reduce to the absolute ones for `X = A`
  (`isStrictlyDominatedIn_univ`, `isWeaklyDominatedIn_univ`); `IsBRToBeliefIn` is a best
  response among the actions of `Xᵢ`. Through the restricted game `restrictGame N X` on the
  subtypes `Xⱼ` (beliefs and mixed strategies transferred by `pmfComap` and `PMF.map`),
  Lemma 60.1 holds in every subgame of a finite game (`lemma_60_1_in`).

Departures. As for beliefs, mixed strategies are probability mass functions (countable
support); on an infinite action set with unbounded payoffs a non-summable series has Lean's
value `0`, so results about infinite games assume bounded payoffs. The book's proof of
Lemma 60.1 (an auxiliary strictly competitive game on `Aᵢ \ {a*ᵢ}`) breaks down when
`|Aᵢ| = 1`; the lemma itself holds, and our proof does not split cases.
-/

namespace OR.Rationalizability

open OR.StrategicGames MWG.NoncooperativeGames Function

variable {ι : Type*} {A : ι → Type*}

/-! ### Mixed strategies against the other players' actions (p. 59) -/

/-- **Definition 59.2** (O&R, p. 59), the payoff `Uᵢ(a₋ᵢ, αᵢ)` of player `i` from the mixed
strategy `αᵢ` when the other players' vector of actions is `a₋ᵢ`:
`∑' xᵢ, αᵢ(xᵢ) uᵢ(a₋ᵢ, xᵢ)`. -/
noncomputable def mixedValue [DecidableEq ι] (N : NormalForm ι A) (i : ι) (α : PMF (A i))
    (b : OthersProfile A i) : ℝ :=
  ∑' y, (α y).toReal * N.payoff i (combine b y)

/-- The payoff of a degenerate mixed strategy is the payoff of its action. -/
theorem mixedValue_pure [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i)
    (b : OthersProfile A i) : mixedValue N i (PMF.pure x) b = N.payoff i (combine b x) := by
  unfold mixedValue
  rw [tsum_eq_single x fun y hy => by simp [PMF.pure_apply, hy]]
  simp

/-- On a finite action set the payoff of a mixed strategy is a finite sum. -/
theorem mixedValue_eq_sum [DecidableEq ι] (N : NormalForm ι A) (i : ι) [Fintype (A i)]
    (α : PMF (A i)) (b : OthersProfile A i) :
    mixedValue N i α b = ∑ y, (α y).toReal * N.payoff i (combine b y) :=
  tsum_fintype _

/-- The probability vector of a mixed strategy (MWG's representation). -/
noncomputable def pmfToVec {T : Type*} (α : PMF T) : T → ℝ := fun y => (α y).toReal

/-- On a finite set the probability vector of a probability mass function is an MWG mixed
strategy. -/
theorem isMixedStrategy_pmfToVec {T : Type*} [Fintype T] (α : PMF T) :
    IsMixedStrategy (pmfToVec α) := by
  refine ⟨fun y => ENNReal.toReal_nonneg, ?_⟩
  have h1 := α.tsum_coe
  rw [tsum_fintype] at h1
  simp only [pmfToVec]
  rw [← ENNReal.toReal_sum fun y _ => α.apply_ne_top y, h1, ENNReal.toReal_one]

/-- An MWG mixed strategy (a probability vector on a finite set) as a probability mass
function. -/
noncomputable def vecToPMF {T : Type*} [Fintype T] (τ : T → ℝ) (hτ : IsMixedStrategy τ) :
    PMF T :=
  PMF.ofFintype (fun y => ENNReal.ofReal (τ y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => hτ.1 y, hτ.2, ENNReal.ofReal_one])

/-- The probabilities of `vecToPMF τ` are the entries of `τ`. -/
theorem vecToPMF_apply_toReal {T : Type*} [Fintype T] (τ : T → ℝ) (hτ : IsMixedStrategy τ)
    (y : T) : (vecToPMF τ hτ y).toReal = τ y := by
  rw [vecToPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hτ.1 y)]

/-! ### Definition 59.1: never-best responses (p. 59) -/

/-- **Definition 59.1** (O&R, p. 59). An action of player `i` is a *never-best response* if it
is not a best response to any belief of player `i`. -/
def IsNeverBestResponse [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) : Prop :=
  ∀ μ : Belief A i, ¬IsBRToBelief N i μ x

/-- **Definition 59.1** (O&R, p. 59), as printed. -/
theorem definition_59_1 [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) :
    IsNeverBestResponse N i x ↔ ¬∃ μ : Belief A i, IsBRToBelief N i μ x := by
  simp only [IsNeverBestResponse, not_exists]

/-- **Claim** (O&R, §4.2.1, p. 59). Any action that is a never-best response is not
rationalizable. -/
theorem claim_4_2_b [DecidableEq ι] {N : NormalForm ι A} {i : ι} {x : A i}
    (h : IsNeverBestResponse N i x) : ¬IsRationalizable N i x := by
  rintro ⟨Z, hZ, hx⟩
  obtain ⟨μ, -, hbr⟩ := hZ i x hx
  exact h μ hbr

/-- **Claim** (O&R, §4.2.1, p. 59). The action `xᵢ` is a never-best response iff for every
belief of player `i` there is some action, which may depend on the belief, that is better for
player `i` than `xᵢ`. -/
theorem claim_4_2_c [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) :
    IsNeverBestResponse N i x ↔
      ∀ μ : Belief A i, ∃ y, beliefValue N i μ x < beliefValue N i μ y := by
  simp only [IsNeverBestResponse, claim_4_1_b, not_not]

/-! ### Definition 59.2: strictly dominated actions (p. 59) -/

/-- **Definition 59.2** (O&R, p. 59). The action `xᵢ` of player `i` is *strictly dominated*
if there is a mixed strategy `αᵢ` of player `i` with `Uᵢ(a₋ᵢ, αᵢ) > uᵢ(a₋ᵢ, xᵢ)` for all
`a₋ᵢ ∈ A₋ᵢ`. -/
def IsStrictlyDominated [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) : Prop :=
  ∃ α : PMF (A i), ∀ b : OthersProfile A i, N.payoff i (combine b x) < mixedValue N i α b

/-- **Definition 59.2** (O&R, p. 59), as printed. -/
theorem definition_59_2 [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) :
    IsStrictlyDominated N i x ↔
      ∃ α : PMF (A i), ∀ b : OthersProfile A i, mixedValue N i α b > N.payoff i (combine b x) :=
  Iff.rfl

/-- An action strictly dominated by another action (a degenerate mixed strategy) is strictly
dominated. -/
theorem isStrictlyDominated_of_lt [DecidableEq ι] {N : NormalForm ι A} {i : ι} {x : A i}
    (y : A i) (h : ∀ b : OthersProfile A i, N.payoff i (combine b x) < N.payoff i (combine b y)) :
    IsStrictlyDominated N i x :=
  ⟨PMF.pure y, fun b => by rw [mixedValue_pure]; exact h b⟩

/-- MWG's strict domination of a pure strategy by a mixed strategy, tested against the others'
action vectors `a₋ᵢ`. -/
theorem mixedStrictlyDominated_pureMixed_iff [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (N : NormalForm ι A) (i : ι) (x : A i) :
    MWG.SimultaneousMoveGames.MixedStrictlyDominated N i (pureMixed x) ↔
      ∃ τ, IsMixedStrategy τ ∧ ∀ b : OthersProfile A i,
        N.payoff i (combine b x) < ∑ y, τ y * N.payoff i (combine b y) := by
  unfold MWG.SimultaneousMoveGames.MixedStrictlyDominated
  refine exists_congr fun τ => and_congr_right fun _ => ?_
  rw [MWG.SimultaneousMoveGames.mixedStrictlyDominates_iff_pure]
  simp only [MWG.SimultaneousMoveGames.mixedPayoff_pureProfile_update]
  simp only [MWG.SimultaneousMoveGames.mixedPayoff_pureProfile_update_mixed]
  constructor
  · intro h b
    simpa only [update_combine] using h (combine b x)
  · intro h s
    simpa only [combine_others] using h (others s i)

/-- **Definition 59.2** (O&R, p. 59), bridge to MWG Chapter 8: in a finite game `xᵢ` is
strictly dominated iff the pure strategy `xᵢ` is strictly dominated by a mixed strategy in
MWG's sense (`MixedStrictlyDominated`, Definition 8.B.4). -/
theorem isStrictlyDominated_iff_mixedStrictlyDominated [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] (N : NormalForm ι A) (i : ι) (x : A i) :
    IsStrictlyDominated N i x ↔
      MWG.SimultaneousMoveGames.MixedStrictlyDominated N i (pureMixed x) := by
  rw [mixedStrictlyDominated_pureMixed_iff]
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨pmfToVec α, isMixedStrategy_pmfToVec α, fun b => ?_⟩
    have := hα b
    rwa [mixedValue_eq_sum] at this
  · rintro ⟨τ, hτ, h⟩
    refine ⟨vecToPMF τ hτ, fun b => ?_⟩
    simp only [mixedValue_eq_sum, vecToPMF_apply_toReal]
    exact h b

/-! ### Lemma 60.1 (p. 60) -/

/-- **Lemma 60.1** (O&R, p. 60). An action of a player in a finite strategic game is a
never-best response if and only if it is strictly dominated. Proved through MWG's
`correlated_iff_not_dominated` (Gordan's alternative) and the belief bridge
`exists_isBRToBelief_iff_not_mixedStrictlyDominated`; no case split on `|Aᵢ|` is needed. -/
theorem lemma_60_1 [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)] (N : NormalForm ι A) (i : ι)
    (x : A i) : IsNeverBestResponse N i x ↔ IsStrictlyDominated N i x := by
  classical
  have := Fintype.ofFinite ι
  have : ∀ j, Fintype (A j) := fun j => Fintype.ofFinite (A j)
  rw [definition_59_1, exists_isBRToBelief_iff_not_mixedStrictlyDominated, not_not,
    isStrictlyDominated_iff_mixedStrictlyDominated]

/-- **Lemma 60.1** (O&R, p. 60), contrapositive form: in a finite game an action is a best
response to some belief iff it is not strictly dominated. -/
theorem lemma_60_1_exists_belief [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    (N : NormalForm ι A) (i : ι) (x : A i) :
    (∃ μ : Belief A i, IsBRToBelief N i μ x) ↔ ¬IsStrictlyDominated N i x := by
  rw [← lemma_60_1, definition_59_1, not_not]

/-- **Lemma 60.1** (O&R, p. 60), the direction "strictly dominated ⇒ never-best response", in
every game (any player set, any action sets) with bounded payoffs for player `i`: if `αᵢ`
strictly dominates `xᵢ` then against any belief `μ` the expected payoff of `αᵢ`, which is the
`αᵢ`-average of the expected payoffs of actions, exceeds that of `xᵢ`. -/
theorem isNeverBestResponse_of_isStrictlyDominated [DecidableEq ι] {N : NormalForm ι A}
    {i : ι} {x : A i} (hb : ∃ C, ∀ a, |N.payoff i a| ≤ C) (h : IsStrictlyDominated N i x) :
    IsNeverBestResponse N i x := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨α, hα⟩ := h
  intro μ hbr
  have hμs : Summable fun b => (μ b).toReal := ENNReal.summable_toReal μ.tsum_coe_ne_top
  have hαs : Summable fun y => (α y).toReal := ENNReal.summable_toReal α.tsum_coe_ne_top
  have hμ1 : ∑' b, (μ b).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun b => μ.apply_ne_top b, μ.tsum_coe, ENNReal.toReal_one]
  have hα1 : ∑' y, (α y).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun y => α.apply_ne_top y, α.tsum_coe, ENNReal.toReal_one]
  -- the joint weights `μ(a₋ᵢ) αᵢ(y) uᵢ(a₋ᵢ, y)`
  let f : OthersProfile A i → A i → ℝ :=
    fun b y => (μ b).toReal * ((α y).toReal * N.payoff i (combine b y))
  have hprod : Summable (uncurry f) := by
    refine Summable.of_norm_bounded ((hμs.mul_of_nonneg hαs (fun _ => ENNReal.toReal_nonneg)
      (fun _ => ENNReal.toReal_nonneg)).mul_right C) fun p => ?_
    have h1 : (0 : ℝ) ≤ (μ p.1).toReal := ENNReal.toReal_nonneg
    have h2 : (0 : ℝ) ≤ (α p.2).toReal := ENNReal.toReal_nonneg
    simp only [f, uncurry, Real.norm_eq_abs, abs_mul, ENNReal.abs_toReal]
    calc (μ p.1).toReal * ((α p.2).toReal * |N.payoff i (combine p.1 p.2)|)
        ≤ (μ p.1).toReal * ((α p.2).toReal * C) := by gcongr; exact hC _
      _ = (μ p.1).toReal * (α p.2).toReal * C := by ring
  have hrow : ∀ b, Summable (f b) := fun b => hprod.prod_factor b
  have hcol : ∀ y, Summable fun b => f b y := fun y => hprod.prod_symm.prod_factor y
  -- expected payoff of `αᵢ` against `μ`, computed two ways
  have hleft : ∀ b, (μ b).toReal * mixedValue N i α b = ∑' y, f b y := fun b => by
    rw [mixedValue, ← tsum_mul_left]
  have hright : ∀ y, (α y).toReal * beliefValue N i μ y = ∑' b, f b y := fun y => by
    rw [beliefValue, ← tsum_mul_left]
    exact tsum_congr fun b => by ring
  have hsumL : Summable fun b => (μ b).toReal * mixedValue N i α b := by
    simp_rw [hleft]
    exact hprod.prod
  have hsumR : Summable fun y => (α y).toReal * beliefValue N i μ y := by
    simp_rw [hright]
    exact hprod.prod_symm.prod
  have hcomm : ∑' b, (μ b).toReal * mixedValue N i α b =
      ∑' y, (α y).toReal * beliefValue N i μ y := by
    simp_rw [hleft, hright]
    exact (hprod.tsum_comm' hrow hcol).symm
  -- the payoff of `xᵢ` against `μ`
  have hsumx : Summable fun b => (μ b).toReal * N.payoff i (combine b x) :=
    summable_beliefValue N i μ x ⟨C, hC⟩
  obtain ⟨b₀, hb₀⟩ := μ.support_nonempty
  have hpos : 0 < (μ b₀).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hb₀) (μ.apply_ne_top b₀)
  have hlt : beliefValue N i μ x < ∑' b, (μ b).toReal * mixedValue N i α b :=
    Summable.tsum_lt_tsum (i := b₀)
      (fun b => mul_le_mul_of_nonneg_left (hα b).le ENNReal.toReal_nonneg)
      (mul_lt_mul_of_pos_left (hα b₀) hpos) hsumx hsumL
  have hle : ∑' y, (α y).toReal * beliefValue N i μ y ≤ beliefValue N i μ x := by
    calc ∑' y, (α y).toReal * beliefValue N i μ y
        ≤ ∑' y, (α y).toReal * beliefValue N i μ x :=
          Summable.tsum_le_tsum (fun y => mul_le_mul_of_nonneg_left (hbr y)
            ENNReal.toReal_nonneg) hsumR (hαs.mul_right _)
      _ = beliefValue N i μ x := by rw [tsum_mul_right, hα1, one_mul]
  rw [hcomm] at hlt
  exact absurd hlt (not_lt.mpr hle)

/-- **Claims** (O&R, §4.2.1, p. 59, with §4.1). In a game with bounded payoffs a strictly
dominated action is not rationalizable. -/
theorem not_isRationalizable_of_isStrictlyDominated [DecidableEq ι] {N : NormalForm ι A}
    {i : ι} {x : A i} (hb : ∃ C, ∀ a, |N.payoff i a| ≤ C) (h : IsStrictlyDominated N i x) :
    ¬IsRationalizable N i x :=
  claim_4_2_b (isNeverBestResponse_of_isStrictlyDominated hb h)

/-! ### Definition 62.1: weakly dominated actions (p. 62) -/

/-- **Definition 62.1** (O&R, p. 62). The action `xᵢ` of player `i` is *weakly dominated* if
there is a mixed strategy `αᵢ` with `Uᵢ(a₋ᵢ, αᵢ) ≥ uᵢ(a₋ᵢ, xᵢ)` for all `a₋ᵢ ∈ A₋ᵢ` and
`Uᵢ(a₋ᵢ, αᵢ) > uᵢ(a₋ᵢ, xᵢ)` for some `a₋ᵢ ∈ A₋ᵢ`. -/
def IsWeaklyDominated [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) : Prop :=
  ∃ α : PMF (A i), (∀ b : OthersProfile A i, N.payoff i (combine b x) ≤ mixedValue N i α b) ∧
    ∃ b : OthersProfile A i, N.payoff i (combine b x) < mixedValue N i α b

/-- **Definition 62.1** (O&R, p. 62), as printed. -/
theorem definition_62_1 [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) :
    IsWeaklyDominated N i x ↔
      ∃ α : PMF (A i), (∀ b : OthersProfile A i, mixedValue N i α b ≥ N.payoff i (combine b x)) ∧
        ∃ b : OthersProfile A i, mixedValue N i α b > N.payoff i (combine b x) :=
  Iff.rfl

/-- A strictly dominated action is weakly dominated (when the others have some action
vector). -/
theorem IsStrictlyDominated.isWeaklyDominated [DecidableEq ι] {N : NormalForm ι A} {i : ι}
    {x : A i} [Nonempty (OthersProfile A i)] (h : IsStrictlyDominated N i x) :
    IsWeaklyDominated N i x := by
  obtain ⟨α, hα⟩ := h
  exact ⟨α, fun b => (hα b).le, Classical.arbitrary _, hα _⟩

/-- MWG's weak domination of a pure strategy by a mixed strategy, tested against the others'
action vectors `a₋ᵢ`. -/
theorem mixedWeaklyDominated_pureMixed_iff [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (N : NormalForm ι A) (i : ι) (x : A i) :
    MWG.SimultaneousMoveGames.MixedWeaklyDominated N i (pureMixed x) ↔
      ∃ τ, IsMixedStrategy τ ∧
        (∀ b : OthersProfile A i,
          N.payoff i (combine b x) ≤ ∑ y, τ y * N.payoff i (combine b y)) ∧
        ∃ b : OthersProfile A i,
          N.payoff i (combine b x) < ∑ y, τ y * N.payoff i (combine b y) := by
  unfold MWG.SimultaneousMoveGames.MixedWeaklyDominated
  refine exists_congr fun τ => and_congr_right fun _ => ?_
  rw [MWG.SimultaneousMoveGames.mixedWeaklyDominates_iff_pure]
  simp only [MWG.SimultaneousMoveGames.mixedPayoff_pureProfile_update]
  simp only [MWG.SimultaneousMoveGames.mixedPayoff_pureProfile_update_mixed]
  constructor
  · rintro ⟨h1, s, hs⟩
    refine ⟨fun b => ?_, others s i, ?_⟩
    · simpa only [update_combine] using h1 (combine b x)
    · simpa only [combine_others] using hs
  · rintro ⟨h1, b, hb⟩
    refine ⟨fun s => ?_, combine b x, ?_⟩
    · simpa only [combine_others] using h1 (others s i)
    · simpa only [update_combine] using hb

/-- **Definition 62.1** (O&R, p. 62), bridge to MWG Chapter 8: in a finite game `xᵢ` is weakly
dominated iff the pure strategy `xᵢ` is weakly dominated by a mixed strategy in MWG's sense
(`MixedWeaklyDominated`). -/
theorem isWeaklyDominated_iff_mixedWeaklyDominated [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] (N : NormalForm ι A) (i : ι) (x : A i) :
    IsWeaklyDominated N i x ↔
      MWG.SimultaneousMoveGames.MixedWeaklyDominated N i (pureMixed x) := by
  rw [mixedWeaklyDominated_pureMixed_iff]
  constructor
  · rintro ⟨α, h1, b, hb⟩
    refine ⟨pmfToVec α, isMixedStrategy_pmfToVec α, fun b' => ?_, b, ?_⟩
    · have := h1 b'
      rwa [mixedValue_eq_sum] at this
    · rwa [mixedValue_eq_sum] at hb
  · rintro ⟨τ, hτ, h1, b, hb⟩
    refine ⟨vecToPMF τ hτ, fun b' => ?_, b, ?_⟩
    · simp only [mixedValue_eq_sum, vecToPMF_apply_toReal]
      exact h1 b'
    · simp only [mixedValue_eq_sum, vecToPMF_apply_toReal]
      exact hb

/-- **Claim** (O&R, §4.3, p. 62), the informal definition: the action `yᵢ` of player `i` is at
least as good as `xᵢ` against every `a₋ᵢ` and better against some `a₋ᵢ`. -/
def IsWeaklyDominatedBy [DecidableEq ι] (N : NormalForm ι A) (i : ι) (y x : A i) : Prop :=
  (∀ b : OthersProfile A i, N.payoff i (combine b x) ≤ N.payoff i (combine b y)) ∧
    ∃ b : OthersProfile A i, N.payoff i (combine b x) < N.payoff i (combine b y)

/-- **Claim** (O&R, §4.3, p. 62). An action weakly dominated by another action (the informal
definition) is weakly dominated in the sense of Definition 62.1 (by the degenerate mixed
strategy). -/
theorem claim_4_3_a [DecidableEq ι] {N : NormalForm ι A} {i : ι} {x y : A i}
    (h : IsWeaklyDominatedBy N i y x) : IsWeaklyDominated N i x := by
  obtain ⟨h1, b, hb⟩ := h
  refine ⟨PMF.pure y, fun b' => ?_, b, ?_⟩
  · rw [mixedValue_pure]
    exact h1 b'
  · rw [mixedValue_pure]
    exact hb

/-- **Claim** (O&R, §4.3, p. 62), bridge to MWG Chapter 8: an action is weakly dominated by
another action iff it is weakly dominated in MWG's pure sense (`WeaklyDominated`,
Definition 8.B.3). -/
theorem exists_isWeaklyDominatedBy_iff_weaklyDominated [DecidableEq ι] (N : NormalForm ι A)
    (i : ι) (x : A i) :
    (∃ y, IsWeaklyDominatedBy N i y x) ↔ MWG.SimultaneousMoveGames.WeaklyDominated N i x := by
  unfold MWG.SimultaneousMoveGames.WeaklyDominated MWG.SimultaneousMoveGames.WeaklyDominates
  refine exists_congr fun y => ?_
  constructor
  · rintro ⟨h1, b, hb⟩
    refine ⟨fun r => ?_, combine b x, ?_⟩
    · simpa only [combine_others] using h1 (others r i)
    · simpa only [update_combine] using hb
  · rintro ⟨h1, r, hr⟩
    refine ⟨fun b => ?_, others r i, ?_⟩
    · simpa only [update_combine] using h1 (combine b x)
    · simpa only [combine_others] using hr

/-- **Claim** (O&R, §4.3, p. 62). By Lemma 60.1, in a finite game an action that is weakly
dominated but not strictly dominated is a best response to some belief. -/
theorem claim_4_3_b [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)] {N : NormalForm ι A}
    {i : ι} {x : A i}
    (_hw : IsWeaklyDominated N i x) (hs : ¬IsStrictlyDominated N i x) :
    ∃ μ : Belief A i, IsBRToBelief N i μ x :=
  (lemma_60_1_exists_belief N i x).mpr hs

/-! ### Dominance within a subgame (used by §4.2.2 and §4.3) -/

/-- Strict domination in the game `⟨N, (Xⱼ), (uⱼ|X)⟩` obtained by restricting each player's
actions to `Xⱼ` (Definition 60.2's subgames): a mixed strategy `αᵢ` supported on `Xᵢ` does
strictly better than `xᵢ` against every `a₋ᵢ ∈ X₋ᵢ`. -/
def IsStrictlyDominatedIn [DecidableEq ι] (N : NormalForm ι A) (X : (j : ι) → Set (A j))
    (i : ι) (x : A i) : Prop :=
  ∃ α : PMF (A i), α.support ⊆ X i ∧
    ∀ b ∈ othersSet X i, N.payoff i (combine b x) < mixedValue N i α b

/-- Weak domination in the game obtained by restricting each player's actions to `Xⱼ`. -/
def IsWeaklyDominatedIn [DecidableEq ι] (N : NormalForm ι A) (X : (j : ι) → Set (A j))
    (i : ι) (x : A i) : Prop :=
  ∃ α : PMF (A i), α.support ⊆ X i ∧
    (∀ b ∈ othersSet X i, N.payoff i (combine b x) ≤ mixedValue N i α b) ∧
    ∃ b ∈ othersSet X i, N.payoff i (combine b x) < mixedValue N i α b

/-- In the whole game (`Xⱼ = Aⱼ`) relative strict domination is strict domination. -/
theorem isStrictlyDominatedIn_univ [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) :
    IsStrictlyDominatedIn N (fun _ => Set.univ) i x ↔ IsStrictlyDominated N i x := by
  constructor
  · rintro ⟨α, -, h⟩
    exact ⟨α, fun b => h b fun _ => Set.mem_univ _⟩
  · rintro ⟨α, h⟩
    exact ⟨α, Set.subset_univ _, fun b _ => h b⟩

/-- In the whole game (`Xⱼ = Aⱼ`) relative weak domination is weak domination. -/
theorem isWeaklyDominatedIn_univ [DecidableEq ι] (N : NormalForm ι A) (i : ι) (x : A i) :
    IsWeaklyDominatedIn N (fun _ => Set.univ) i x ↔ IsWeaklyDominated N i x := by
  constructor
  · rintro ⟨α, -, h1, b, -, hb⟩
    exact ⟨α, fun b => h1 b fun _ => Set.mem_univ _, b, hb⟩
  · rintro ⟨α, h1, b, hb⟩
    exact ⟨α, Set.subset_univ _, fun b _ => h1 b, b, fun _ => Set.mem_univ _, hb⟩

/-- A best response within a subgame: `xᵢ` does at least as well against `μ` as every action of
`Xᵢ`. -/
def IsBRToBeliefIn [DecidableEq ι] (N : NormalForm ι A) (X : (j : ι) → Set (A j)) (i : ι)
    (μ : Belief A i) (x : A i) : Prop :=
  ∀ y ∈ X i, beliefValue N i μ y ≤ beliefValue N i μ x

/-- In the whole game a best response within the subgame is a best response. -/
theorem isBRToBeliefIn_univ [DecidableEq ι] (N : NormalForm ι A) (i : ι) (μ : Belief A i)
    (x : A i) : IsBRToBeliefIn N (fun _ => Set.univ) i μ x ↔ IsBRToBelief N i μ x :=
  ⟨fun h y => h y (Set.mem_univ y), fun h y _ => h y⟩

/-! ### Transfer to the restricted game -/

/-- The restriction of a probability mass function supported on the range of an injection
`e : α → β` to `α`. -/
noncomputable def pmfComap {α β : Type*} (e : α → β) (he : Injective e) (p : PMF β)
    (hp : p.support ⊆ Set.range e) : PMF α :=
  ⟨fun a => p (e a), by
    rw [ENNReal.summable.hasSum_iff, he.tsum_eq (f := ⇑p) hp, p.tsum_coe]⟩

/-- The probabilities of `pmfComap e p` are those of `p`. -/
theorem pmfComap_apply {α β : Type*} (e : α → β) (he : Injective e) (p : PMF β)
    (hp : p.support ⊆ Set.range e) (a : α) : pmfComap e he p hp a = p (e a) :=
  rfl

/-- The image of a probability mass function under an injection, at an image point. -/
theorem map_apply_of_injective {α β : Type*} {e : α → β} (he : Injective e) (p : PMF α)
    (a : α) : p.map e (e a) = p a := by
  rw [PMF.map_apply, tsum_eq_single a fun a' ha' => by
    split_ifs with h
    exacts [absurd (he h).symm ha', rfl]]
  simp

/-- The image of a probability mass function under `e` is supported on the range of `e`. -/
theorem support_map_subset_range {α β : Type*} (e : α → β) (p : PMF α) :
    (p.map e).support ⊆ Set.range e := by
  rw [PMF.support_map]
  exact Set.image_subset_range _ _

/-- Pushing the restriction back along the injection recovers the original mass function. -/
theorem map_pmfComap {α β : Type*} (e : α → β) (he : Injective e) (p : PMF β)
    (hp : p.support ⊆ Set.range e) : (pmfComap e he p hp).map e = p := by
  ext b
  by_cases hb : b ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hb
    rw [map_apply_of_injective he, pmfComap_apply]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr fun h => hb (support_map_subset_range e _ h),
      (PMF.apply_eq_zero_iff _ _).mpr fun h => hb (hp h)]

/-- A sum against the image of `p` under an injection is a sum against `p`. -/
theorem tsum_map_toReal_mul {α β : Type*} {e : α → β} (he : Injective e) (p : PMF α)
    (g : β → ℝ) : ∑' b, ((p.map e) b).toReal * g b = ∑' a, (p a).toReal * g (e a) := by
  rw [← he.tsum_eq (f := fun b => ((p.map e) b).toReal * g b) fun b hb =>
    support_map_subset_range e p ((PMF.mem_support_iff _ _).mpr fun h0 => hb (by simp [h0]))]
  simp only [map_apply_of_injective he]

/-- The game `⟨N, (Xⱼ), (uⱼ|X)⟩` obtained by restricting each player's actions to `Xⱼ`. -/
def restrictGame (N : NormalForm ι A) (X : (j : ι) → Set (A j)) : NormalForm ι fun j => X j :=
  ⟨fun i s => N.payoff i fun j => (s j : A j)⟩

/-- The others' action vector of the restricted game as one of the original game. -/
def othersVal (X : (j : ι) → Set (A j)) (i : ι) (b : OthersProfile (fun j => X j) i) :
    OthersProfile A i :=
  fun k => (b k : A k)

/-- `othersVal` is injective. -/
theorem othersVal_injective (X : (j : ι) → Set (A j)) (i : ι) : Injective (othersVal X i) :=
  fun _ _ h => funext fun k => Subtype.ext (congrFun h k)

/-- The range of `othersVal` is `X₋ᵢ`. -/
theorem range_othersVal (X : (j : ι) → Set (A j)) (i : ι) :
    Set.range (othersVal X i) = othersSet X i := by
  ext b
  constructor
  · rintro ⟨b', rfl⟩ k
    exact (b' k).2
  · intro hb
    exact ⟨fun k => ⟨b k, hb k⟩, rfl⟩

/-- Payoffs of the restricted game are payoffs of the original game. -/
theorem restrictGame_payoff_combine [DecidableEq ι] (N : NormalForm ι A)
    (X : (j : ι) → Set (A j)) (i : ι) (b : OthersProfile (fun j => X j) i) (y : X i) :
    (restrictGame N X).payoff i (combine b y) = N.payoff i (combine (othersVal X i b) y) := by
  simp only [restrictGame]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [combine_self]
  · rw [combine_of_ne _ _ hj, combine_of_ne _ _ hj]
    rfl

/-- Expected payoffs against a belief of the restricted game. -/
theorem beliefValue_restrictGame [DecidableEq ι] (N : NormalForm ι A)
    (X : (j : ι) → Set (A j)) (i : ι) (μ : Belief (fun j => X j) i) (y : X i) :
    beliefValue (restrictGame N X) i μ y =
      beliefValue N i (μ.map (othersVal X i)) (y : A i) := by
  rw [beliefValue, beliefValue, tsum_map_toReal_mul (othersVal_injective X i)]
  simp only [restrictGame_payoff_combine]

/-- Payoffs of a mixed strategy of the restricted game. -/
theorem mixedValue_restrictGame [DecidableEq ι] (N : NormalForm ι A)
    (X : (j : ι) → Set (A j)) (i : ι) (α : PMF (X i)) (b : OthersProfile (fun j => X j) i) :
    mixedValue (restrictGame N X) i α b =
      mixedValue N i (α.map Subtype.val) (othersVal X i b) := by
  rw [mixedValue, mixedValue, tsum_map_toReal_mul Subtype.val_injective]
  simp only [restrictGame_payoff_combine]

/-- **Lemma 60.1** (O&R, p. 60), in a subgame `⟨N, (Xⱼ), (uⱼ|X)⟩` of a finite game (the form
used by Proposition 61.2 and iterated elimination): an action `xᵢ ∈ Xᵢ` is a best response,
among the actions in `Xᵢ`, to some belief supported on `X₋ᵢ` iff it is not strictly dominated
in the subgame. Obtained from `lemma_60_1` applied to the restricted game. -/
theorem lemma_60_1_in [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)] (N : NormalForm ι A)
    (X : (j : ι) → Set (A j)) (i : ι) {x : A i} (hx : x ∈ X i) :
    (∃ μ : Belief A i, μ.support ⊆ othersSet X i ∧ IsBRToBeliefIn N X i μ x) ↔
      ¬IsStrictlyDominatedIn N X i x := by
  have key := lemma_60_1_exists_belief (restrictGame N X) i ⟨x, hx⟩
  have hval : ∀ (μ : Belief A i) (hμ : μ.support ⊆ othersSet X i) (y : X i),
      beliefValue (restrictGame N X) i
        (pmfComap (othersVal X i) (othersVal_injective X i) μ
          (hμ.trans (range_othersVal X i).symm.subset)) y = beliefValue N i μ y := by
    intro μ hμ y
    rw [beliefValue_restrictGame, map_pmfComap]
  constructor
  · rintro ⟨μ, hμ, hbr⟩ ⟨α, hαX, hα⟩
    have hαX' : α.support ⊆ Set.range (Subtype.val : X i → A i) := by
      rwa [Subtype.range_coe]
    refine key.mp ⟨pmfComap (othersVal X i) (othersVal_injective X i) μ
      (hμ.trans (range_othersVal X i).symm.subset), fun y => ?_⟩
      ⟨pmfComap Subtype.val Subtype.val_injective α hαX', fun b => ?_⟩
    · rw [hval μ hμ, hval μ hμ]
      exact hbr y y.2
    · rw [mixedValue_restrictGame, map_pmfComap, restrictGame_payoff_combine]
      exact hα _ ((range_othersVal X i).subset ⟨b, rfl⟩)
  · intro hnd
    obtain ⟨μ, hμ⟩ := key.mpr fun ⟨α, hα⟩ => hnd ⟨α.map Subtype.val, by
      intro a ha
      rw [PMF.support_map] at ha
      obtain ⟨y, -, rfl⟩ := ha
      exact y.2, fun b hb => by
        obtain ⟨b', rfl⟩ := (range_othersVal X i).symm.subset hb
        have := hα b'
        rwa [restrictGame_payoff_combine, mixedValue_restrictGame] at this⟩
    refine ⟨μ.map (othersVal X i), ?_, fun y hy => ?_⟩
    · rw [← range_othersVal]
      exact support_map_subset_range _ _
    · have := hμ ⟨y, hy⟩
      rwa [beliefValue_restrictGame, beliefValue_restrictGame] at this

end OR.Rationalizability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Iterated elimination of strictly dominated actions

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 4, §4.2.2 (pp. 60-62).

* **Definition 60.2.** A stage of the procedure, `IsIESDAStep N X Y` (`Yⱼ ⊆ Xⱼ`, and every
  action of `Xⱼ \ Yⱼ` is strictly dominated in the subgame `⟨N, (Xᵢ), (uᵢ|X)⟩`), the terminal
  condition `IsIESDATerminal N X`, finite chains `IsIESDAChain N T Xs` (`Xⱼ⁰ = Aⱼ`), the
  surviving families `SurvivesIESDAFamily N X` and the surviving sets of outcomes
  `SurvivesIESDA N X` (`X = ×ⱼ Xⱼ`); `definition_60_2` is the book's list of conditions.
  Bridge to MWG Chapter 8: a stage is MWG's `MSDStep`, the terminal condition is `MSDTerminal`,
  and a finite chain is MWG's `Relation.ReflTransGen (MSDStep N) (fullSets A)`
  (`survivesIESDAFamily_iff_msd`, through `reflTransGen_iff_exists_chain`).
* **Existence** (claim 4.2 (h), p. 61, stated but not proved in the book): every finite game has
  a surviving family, obtained by removing all strictly dominated actions at each stage until
  nothing changes (`iesdaIter`, `claim_4_2_h`); with nonempty action sets every set of every
  chain is nonempty (`claim_4_2_h_nonempty`), so every player has a rationalizable action
  (`rationalizableSet_nonempty`).
* **Proposition 61.2** (`proposition_61_2`, `proposition_61_2_family`): in a finite game the
  surviving sets are the sets of rationalizable actions. Hence surviving sets are unique: the
  order and speed of elimination do not matter (`claim_4_2_g`).
* **Example 61.1** (`example_61_1`, game `fig61Game` of Figure 61.1): `{(M, R)}` is the only
  surviving set, and M and R are the only rationalizable actions (`claim_4_2_e`).
* **Two players** (claim 4.1 (o), p. 57, MWG side): with two players O&R's (correlated)
  rationalizability, rationalizability with independent beliefs and MWG's rationalizability with
  probabilistic conjectures `RationalizableConv` coincide (`claim_4_1_o_rationalizableConv`,
  `claim_4_1_o_two_players`), through Proposition 61.2 and MWG's `rationalizableConv_iff_two`.

Departures. Definition 60.2 is stated for finite games; the definitions here make sense for any
game, and finiteness is assumed where the proofs need it. With an empty action set `Aₖ` every
action of every other player is vacuously strictly dominated, so Proposition 61.2 in the book's
form (`X = ×ⱼ Xⱼ` given as a set of outcomes) needs nonempty action sets, which is part of
O&R's definition of a strategic game; the family form needs no such hypothesis.
-/

namespace OR.Rationalizability

open OR.StrategicGames MWG.NoncooperativeGames Function

variable {ι : Type*} {A : ι → Type*}

/-! ### Definition 60.2 (pp. 60-61) -/

/-- One stage of **Definition 60.2** (O&R, p. 61): `Yⱼ ⊆ Xⱼ` for every `j`, and every action of
player `j` in `Xⱼ \ Yⱼ` is strictly dominated in the game `⟨N, (Xᵢ), (uᵢ|X)⟩`. -/
def IsIESDAStep [DecidableEq ι] (N : NormalForm ι A) (X Y : (j : ι) → Set (A j)) : Prop :=
  (∀ j, Y j ⊆ X j) ∧ ∀ j, ∀ x ∈ X j, x ∉ Y j → IsStrictlyDominatedIn N X j x

/-- The last condition of **Definition 60.2** (O&R, p. 61): no action in `Xⱼ` is strictly
dominated in the game `⟨N, (Xᵢ), (uᵢ|X)⟩`. -/
def IsIESDATerminal [DecidableEq ι] (N : NormalForm ι A) (X : (j : ι) → Set (A j)) : Prop :=
  ∀ j, ∀ x ∈ X j, ¬IsStrictlyDominatedIn N X j x

variable [DecidableEq ι] (N : NormalForm ι A) (T : ℕ) (Xs : ℕ → (j : ι) → Set (A j)) in
/-- The collection `((Xⱼᵗ)_{j ∈ N})_{t = 0}^T` of **Definition 60.2** (O&R, pp. 60-61):
`Xⱼ⁰ = Aⱼ`, each stage `t < T` removes only strictly dominated actions, and nothing in the last
family is strictly dominated. -/
structure IsIESDAChain : Prop where
  /-- `Xⱼ⁰ = Aⱼ`. -/
  start : ∀ j, Xs 0 j = Set.univ
  /-- `Xⱼᵗ⁺¹ ⊆ Xⱼᵗ`, and every action in `Xⱼᵗ \ Xⱼᵗ⁺¹` is strictly dominated in stage `t`. -/
  step : ∀ t < T, IsIESDAStep N (Xs t) (Xs (t + 1))
  /-- No action in `Xⱼᵀ` is strictly dominated in the game `⟨N, (Xᵢᵀ), (uᵢᵀ)⟩`. -/
  terminal : IsIESDATerminal N (Xs T)

/-- The family `(Xⱼ)` survives iterated elimination of strictly dominated actions: it is the
last family `(Xⱼᵀ)` of a collection as in Definition 60.2. -/
def SurvivesIESDAFamily [DecidableEq ι] (N : NormalForm ι A) (X : (j : ι) → Set (A j)) :
    Prop :=
  ∃ T Xs, IsIESDAChain N T Xs ∧ Xs T = X

/-- **Definition 60.2** (O&R, pp. 60-61). The set `X ⊆ A` of outcomes *survives iterated
elimination of strictly dominated actions* if `X = ×ⱼ Xⱼ` for a family `(Xⱼ)` that survives. -/
def SurvivesIESDA [DecidableEq ι] (N : NormalForm ι A) (X : Set (Profile A)) : Prop :=
  ∃ Y : (j : ι) → Set (A j), X = Set.univ.pi Y ∧ SurvivesIESDAFamily N Y

/-- **Definition 60.2** (O&R, pp. 60-61), as printed: `X = ×ⱼ Xⱼ` and there are sets `Xⱼᵗ`
(`t = 0, …, T`) such that for each `j`: `Xⱼ⁰ = Aⱼ` and `Xⱼᵀ = Xⱼ`; `Xⱼᵗ⁺¹ ⊆ Xⱼᵗ`; every action in
`Xⱼᵗ \ Xⱼᵗ⁺¹` is strictly dominated in `⟨N, (Xᵢᵗ), (uᵢᵗ)⟩`; and no action in `Xⱼᵀ` is strictly
dominated in `⟨N, (Xᵢᵀ), (uᵢᵀ)⟩`. -/
theorem definition_60_2 [DecidableEq ι] (N : NormalForm ι A) (X : Set (Profile A)) :
    SurvivesIESDA N X ↔ ∃ Y : (j : ι) → Set (A j), X = Set.univ.pi Y ∧
      ∃ (T : ℕ) (Xs : ℕ → (j : ι) → Set (A j)), ∀ j, (Xs 0 j = Set.univ ∧ Xs T j = Y j) ∧
        (∀ t < T, Xs (t + 1) j ⊆ Xs t j) ∧
        (∀ t < T, ∀ x ∈ Xs t j \ Xs (t + 1) j, IsStrictlyDominatedIn N (Xs t) j x) ∧
        ∀ x ∈ Xs T j, ¬IsStrictlyDominatedIn N (Xs T) j x := by
  constructor
  · rintro ⟨Y, rfl, T, Xs, h, rfl⟩
    exact ⟨_, rfl, T, Xs, fun j => ⟨⟨h.start j, rfl⟩, fun t ht => (h.step t ht).1 j,
      fun t ht x hx => (h.step t ht).2 j x hx.1 hx.2, h.terminal j⟩⟩
  · rintro ⟨Y, rfl, T, Xs, h⟩
    exact ⟨Y, rfl, T, Xs, ⟨fun j => (h j).1.1, fun t ht => ⟨fun j => (h j).2.1 t ht,
      fun j x hx hx' => (h j).2.2.1 t ht x ⟨hx, hx'⟩⟩, fun j => (h j).2.2.2⟩,
      funext fun j => (h j).1.2⟩

/-- Along a chain the sets shrink: `Xⱼᵗ ⊆ Xⱼˢ` for `s ≤ t ≤ T`. -/
theorem IsIESDAChain.subset [DecidableEq ι] {N : NormalForm ι A} {T : ℕ}
    {Xs : ℕ → (j : ι) → Set (A j)} (h : IsIESDAChain N T Xs) {s t : ℕ} (hst : s ≤ t)
    (htT : t ≤ T) (j : ι) : Xs t j ⊆ Xs s j := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact ((h.step t (by omega)).1 j).trans (ih (by omega))

/-! ### Proposition 61.2 (pp. 61-62) -/

/-- First half of the proof of **Proposition 61.2** (O&R, p. 61): every family satisfying
Definition 55.1 lies in every set of a chain, since an action that is a best response to a
belief on `Z₋ⱼ ⊆ X₋ⱼᵗ` is not strictly dominated in the stage-`t` game (Lemma 60.1). -/
theorem subset_of_isIESDAChain [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    {N : NormalForm ι A} {T : ℕ} {Xs : ℕ → (j : ι) → Set (A j)} (h : IsIESDAChain N T Xs)
    {Z : (j : ι) → Set (A j)} (hZ : IsRationalizingFamily N Z) :
    ∀ t ≤ T, ∀ j, Z j ⊆ Xs t j := by
  intro t
  induction t with
  | zero =>
    intro _ j
    rw [h.start j]
    exact Set.subset_univ _
  | succ t ih =>
    intro ht j x hx
    by_contra hnot
    have hxt := ih (by omega) j hx
    obtain ⟨μ, hμ, hbr⟩ := hZ j x hx
    exact (lemma_60_1_in N (Xs t) j hxt).mp
      ⟨μ, hμ.trans (othersSet_mono (fun k => ih (by omega) k) j), fun y _ => hbr y⟩
      ((h.step t (by omega)).2 j x hxt hnot)

/-- Second half of the proof of **Proposition 61.2** (O&R, pp. 61-62): the last family of a
chain satisfies Definition 55.1. An action of `Xⱼᵀ` is a best response among `Xⱼᵀ` to a belief
on `X₋ⱼᵀ` (Lemma 60.1); going back through the stages, a best response among `Xⱼᵗ` to that
belief is never eliminated, so the action is a best response among all of `Aⱼ`. -/
theorem isRationalizingFamily_of_isIESDAChain [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    {N : NormalForm ι A} {T : ℕ} {Xs : ℕ → (j : ι) → Set (A j)} (h : IsIESDAChain N T Xs) :
    IsRationalizingFamily N (Xs T) := by
  intro j x hx
  obtain ⟨μ, hμ, hbr⟩ := (lemma_60_1_in N (Xs T) j hx).mpr (h.terminal j x hx)
  refine ⟨μ, hμ, ?_⟩
  have key : ∀ s t, t + s = T → ∀ y ∈ Xs t j, beliefValue N j μ y ≤ beliefValue N j μ x := by
    intro s
    induction s with
    | zero =>
      intro t ht y hy
      obtain rfl : t = T := by omega
      exact hbr y hy
    | succ s ih =>
      intro t ht y hy
      obtain ⟨z, hz, hzmax⟩ := Set.exists_max_image (Xs t j) (fun y => beliefValue N j μ y)
        (Set.toFinite _) ⟨y, hy⟩
      refine (hzmax y hy).trans ?_
      by_cases hz' : z ∈ Xs (t + 1) j
      · exact ih (t + 1) (by omega) z hz'
      · exact absurd ((h.step t (by omega)).2 j z hz hz') ((lemma_60_1_in N (Xs t) j hz).mp
          ⟨μ, hμ.trans (othersSet_mono (fun k => h.subset (by omega) le_rfl k) j),
            fun y hy => hzmax y hy⟩)
  intro y
  exact key T 0 (by omega) y (by rw [h.start j]; trivial)

/-- **Proposition 61.2** (O&R, p. 61), for families: in a finite game, if the family `(Xⱼ)`
survives iterated elimination of strictly dominated actions then `Xⱼ` is the set of player `j`'s
rationalizable actions, for each `j`. -/
theorem proposition_61_2_family [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    {N : NormalForm ι A} {X : (j : ι) → Set (A j)} (h : SurvivesIESDAFamily N X) (j : ι) :
    X j = rationalizableSet N j := by
  obtain ⟨T, Xs, hc, rfl⟩ := h
  exact Set.Subset.antisymm
    (subset_rationalizableSet N (isRationalizingFamily_of_isIESDAChain hc) j)
    fun x ⟨Z, hZ, hx⟩ => subset_of_isIESDAChain hc hZ T le_rfl j hx

/-- **Proposition 61.2** (O&R, p. 61), set form: in a finite game a set of outcomes that survives
iterated elimination of strictly dominated actions is the set `×ⱼ Rⱼ` of profiles of
rationalizable actions. -/
theorem proposition_61_2_set [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    {N : NormalForm ι A} {X : Set (Profile A)} (h : SurvivesIESDA N X) :
    X = Set.univ.pi (rationalizableSet N) := by
  obtain ⟨Y, rfl, hY⟩ := h
  rw [show Y = rationalizableSet N from funext (proposition_61_2_family hY)]

/-! ### Existence and nonemptiness (claim 4.2 (h), p. 61) -/

/-- The stage that removes every action that is strictly dominated in the current game. -/
def iesdaFullStep [DecidableEq ι] (N : NormalForm ι A) (X : (j : ι) → Set (A j)) :
    (j : ι) → Set (A j) :=
  fun j => {x | x ∈ X j ∧ ¬IsStrictlyDominatedIn N X j x}

/-- The maximal procedure: `Xⱼ⁰ = Aⱼ`, and each stage removes all strictly dominated actions. -/
def iesdaIter [DecidableEq ι] (N : NormalForm ι A) : ℕ → (j : ι) → Set (A j)
  | 0 => fun _ => Set.univ
  | t + 1 => iesdaFullStep N (iesdaIter N t)

/-- Removing all strictly dominated actions is a stage of Definition 60.2. -/
theorem isIESDAStep_iesdaFullStep [DecidableEq ι] (N : NormalForm ι A)
    (X : (j : ι) → Set (A j)) : IsIESDAStep N X (iesdaFullStep N X) :=
  ⟨fun _ _ hx => hx.1, fun _ _ hx hn => by_contra fun hd => hn ⟨hx, hd⟩⟩

/-- In a finite game the maximal procedure stops: some stage removes nothing. -/
theorem exists_iesdaIter_succ_eq [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    (N : NormalForm ι A) : ∃ T, iesdaIter N (T + 1) = iesdaIter N T := by
  have hanti : Antitone (iesdaIter N) :=
    antitone_nat_of_succ_le fun t j => (isIESDAStep_iesdaFullStep N (iesdaIter N t)).1 j
  obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite (iesdaIter N)
  rcases Nat.lt_or_gt_of_ne hmn with h | h
  · refine ⟨m, le_antisymm (hanti (Nat.le_succ m)) ?_⟩
    rw [heq]
    exact hanti h
  · refine ⟨n, le_antisymm (hanti (Nat.le_succ n)) ?_⟩
    rw [← heq]
    exact hanti h

/-- **Claim** (O&R, §4.2.2, p. 61). In a finite game a set of outcomes that survives iterated
elimination of strictly dominated actions exists (the book states this before Proposition 61.2
without proof): the maximal procedure `iesdaIter` stops at a surviving family. -/
theorem claim_4_2_h [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)] (N : NormalForm ι A) :
    (∃ X, SurvivesIESDAFamily N X) ∧ ∃ X, SurvivesIESDA N X := by
  obtain ⟨T, hT⟩ := exists_iesdaIter_succ_eq N
  have hc : IsIESDAChain N T (iesdaIter N) :=
    { start := fun _ => rfl
      step := fun t _ => isIESDAStep_iesdaFullStep N (iesdaIter N t)
      terminal := by
        intro j x hx hd
        have hx' : x ∈ iesdaIter N (T + 1) j := by rw [hT]; exact hx
        exact hx'.2 hd }
  exact ⟨⟨_, T, _, hc, rfl⟩, ⟨_, _, rfl, T, _, hc, rfl⟩⟩

/-- **Claim** (O&R, §4.2.2, p. 61). In a finite game with nonempty action sets every set `Xⱼᵗ`
along any chain of Definition 60.2 is nonempty (so the stage games are strategic games): an
action maximizing `uⱼ(a₋ⱼ, ·)` over `Xⱼᵗ` for a fixed `a₋ⱼ ∈ X₋ⱼᵗ` is not strictly dominated in
the stage game. -/
theorem claim_4_2_h_nonempty [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    [∀ j, Nonempty (A j)] {N : NormalForm ι A} {T : ℕ} {Xs : ℕ → (j : ι) → Set (A j)}
    (h : IsIESDAChain N T Xs) : ∀ t ≤ T, ∀ j, (Xs t j).Nonempty := by
  intro t
  induction t with
  | zero =>
    intro _ j
    rw [h.start j]
    exact Set.univ_nonempty
  | succ t ih =>
    intro ht j
    have ih' := ih (by omega)
    let b : OthersProfile A j := fun k => (ih' k.1).some
    obtain ⟨y, hy, hymax⟩ := Set.exists_max_image (Xs t j)
      (fun y => N.payoff j (combine b y)) (Set.toFinite _) (ih' j)
    by_cases hy' : y ∈ Xs (t + 1) j
    · exact ⟨y, hy'⟩
    · refine absurd ((h.step t (by omega)).2 j y hy hy') ((lemma_60_1_in N (Xs t) j hy).mp
        ⟨PMF.pure b, ?_, fun z hz => ?_⟩)
      · intro b' hb' k
        rw [PMF.support_pure, Set.mem_singleton_iff] at hb'
        subst hb'
        exact (ih' k.1).some_mem
      · rw [beliefValue_pure, beliefValue_pure]
        exact hymax z hz

/-- **Claim** (O&R, §4.2.2, p. 61). In a finite game the set of profiles of rationalizable
actions survives iterated elimination of strictly dominated actions. -/
theorem survivesIESDA_rationalizableSet [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    (N : NormalForm ι A) : SurvivesIESDA N (Set.univ.pi (rationalizableSet N)) := by
  obtain ⟨X, hX⟩ := (claim_4_2_h N).1
  refine ⟨X, ?_, hX⟩
  rw [show X = rationalizableSet N from funext (proposition_61_2_family hX)]

/-- In a finite game with nonempty action sets every player has a rationalizable action
(claims 4.2 (h) and Proposition 61.2). -/
theorem rationalizableSet_nonempty [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    [∀ j, Nonempty (A j)] (N : NormalForm ι A) (j : ι) : (rationalizableSet N j).Nonempty := by
  obtain ⟨X, T, Xs, hc, rfl⟩ := (claim_4_2_h N).1
  rw [← proposition_61_2_family ⟨T, Xs, hc, rfl⟩ j]
  exact claim_4_2_h_nonempty hc T le_rfl j

/-- **Proposition 61.2** (O&R, p. 61), as printed: in a finite strategic game (nonempty action
sets), if `X = ×ⱼ Xⱼ` survives iterated elimination of strictly dominated actions then `Xⱼ` is the
set of player `j`'s rationalizable actions for each `j ∈ N`. -/
theorem proposition_61_2 [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)] [∀ j, Nonempty (A j)]
    {N : NormalForm ι A} {X : Set (Profile A)} {Y : (j : ι) → Set (A j)} (h : SurvivesIESDA N X)
    (hXY : X = Set.univ.pi Y) (j : ι) : Y j = rationalizableSet N j := by
  have hR := proposition_61_2_set h
  have hne : (Set.univ.pi (rationalizableSet N)).Nonempty :=
    Set.univ_pi_nonempty_iff.mpr (rationalizableSet_nonempty N)
  rw [← Set.eval_image_univ_pi hne, ← hR, hXY, Set.eval_image_univ_pi (by rwa [← hXY, hR])]

/-- **Claim** (O&R, §4.2.2, p. 62). The procedure of Definition 60.2 need not eliminate all
dominated actions at a stage, but by Proposition 61.2 the order and speed of elimination have no
effect: in a finite game any two surviving families, and any two surviving sets of outcomes, are
equal. -/
theorem claim_4_2_g [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)] {N : NormalForm ι A} :
    (∀ X Y : (j : ι) → Set (A j), SurvivesIESDAFamily N X → SurvivesIESDAFamily N Y → X = Y) ∧
      ∀ X Y : Set (Profile A), SurvivesIESDA N X → SurvivesIESDA N Y → X = Y :=
  ⟨fun _ _ hX hY => funext fun j => (proposition_61_2_family hX j).trans
      (proposition_61_2_family hY j).symm,
    fun _ _ hX hY => (proposition_61_2_set hX).trans (proposition_61_2_set hY).symm⟩

/-! ### Bridge to MWG Chapter 8 (`MSDStep`, `MSDTerminal`) -/

/-- A relation holds reflexive-transitively iff there is a finite chain `f 0 = a, …, f T = b`
with consecutive terms related. -/
theorem reflTransGen_iff_exists_chain {α : Type*} (R : α → α → Prop) (a b : α) :
    Relation.ReflTransGen R a b ↔
      ∃ (T : ℕ) (f : ℕ → α), f 0 = a ∧ f T = b ∧ ∀ t < T, R (f t) (f (t + 1)) := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, fun _ => a, rfl, rfl, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
    | @tail c d _ hcd ih =>
      obtain ⟨T, f, h0, hT, hf⟩ := ih
      refine ⟨T + 1, fun t => if t ≤ T then f t else d, by simp [h0], by simp, fun t ht => ?_⟩
      by_cases htT : t + 1 ≤ T
      · simp only [show t ≤ T by omega, htT, ↓reduceIte]
        exact hf t (by omega)
      · obtain rfl : t = T := by omega
        simp only [le_refl, htT, ↓reduceIte, hT]
        exact hcd
  · rintro ⟨T, f, rfl, rfl, hf⟩
    have : ∀ t ≤ T, Relation.ReflTransGen R (f 0) (f t) := by
      intro t
      induction t with
      | zero => exact fun _ => Relation.ReflTransGen.refl
      | succ t ih => exact fun ht => (ih (by omega)).tail (hf t (by omega))
    exact this T le_rfl

/-- Strict domination in a subgame is MWG's test used in `MSDStep` and `MSDTerminal`: a mixed
strategy over `Xᵢ` does strictly better than `xᵢ` against every profile whose other entries lie
in the `Xⱼ`. -/
theorem isStrictlyDominatedIn_iff_msd [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (N : NormalForm ι A) (X : (j : ι) → Set (A j)) (i : ι)
    (x : A i) :
    IsStrictlyDominatedIn N X i x ↔ ∃ τ' : A i → ℝ, IsMixedStrategy τ' ∧
      (∀ b, 0 < τ' b → b ∈ X i) ∧ ∀ r : Profile A, (∀ j, j ≠ i → r j ∈ X j) →
        N.payoff i (update r i x) <
          N.mixedPayoff (update (MWG.SimultaneousMoveGames.pureProfile r) i τ') i := by
  simp only [MWG.SimultaneousMoveGames.mixedPayoff_pureProfile_update_mixed]
  constructor
  · rintro ⟨α, hαX, hα⟩
    refine ⟨pmfToVec α, isMixedStrategy_pmfToVec α, fun b hb => hαX ?_, fun r hr => ?_⟩
    · refine (PMF.mem_support_iff _ _).mpr fun h0 => ?_
      simp [pmfToVec, h0] at hb
    · have := hα (others r i) fun k => hr k k.2
      simp only [mixedValue_eq_sum, combine_others] at this
      exact this
  · rintro ⟨τ, hτ, hτX, h⟩
    refine ⟨vecToPMF τ hτ, fun b hb => hτX b ?_, fun b hb => ?_⟩
    · rw [PMF.mem_support_iff, vecToPMF, PMF.ofFintype_apply, Ne, ENNReal.ofReal_eq_zero,
        not_le] at hb
      exact hb
    · have := h (combine b x) fun j hj => by
        rw [combine_of_ne _ _ hj]
        exact hb ⟨j, hj⟩
      simp only [update_combine] at this
      simp only [mixedValue_eq_sum, vecToPMF_apply_toReal]
      exact this

/-- **Definition 60.2** (O&R, p. 61), bridge to MWG Chapter 8: a stage of the procedure is MWG's
step `MSDStep` of iterated deletion of pure strategies strictly dominated by mixed strategies. -/
theorem isIESDAStep_iff_msdStep [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (N : NormalForm ι A) (X Y : (j : ι) → Set (A j)) :
    IsIESDAStep N X Y ↔ MWG.SimultaneousMoveGames.MSDStep N X Y := by
  simp only [IsIESDAStep, MWG.SimultaneousMoveGames.MSDStep, isStrictlyDominatedIn_iff_msd]

/-- **Definition 60.2** (O&R, p. 61), bridge to MWG Chapter 8: the terminal condition is
`MSDTerminal`. -/
theorem isIESDATerminal_iff_msdTerminal [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (N : NormalForm ι A) (X : (j : ι) → Set (A j)) :
    IsIESDATerminal N X ↔ MWG.SimultaneousMoveGames.MSDTerminal N X := by
  simp only [IsIESDATerminal, MWG.SimultaneousMoveGames.MSDTerminal, isStrictlyDominatedIn_iff_msd]

/-- **Definition 60.2** (O&R, pp. 60-61), bridge to MWG Chapter 8: in a finite game a family
survives iterated elimination of strictly dominated actions (O&R's finite chains) iff it is
reached from the full game by MWG's deletion steps (`Relation.ReflTransGen (MSDStep N)`) and is
terminal (`MSDTerminal`). -/
theorem survivesIESDAFamily_iff_msd [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (N : NormalForm ι A) (X : (j : ι) → Set (A j)) :
    SurvivesIESDAFamily N X ↔
      Relation.ReflTransGen (MWG.SimultaneousMoveGames.MSDStep N)
          (MWG.SimultaneousMoveGames.fullSets A) X ∧
        MWG.SimultaneousMoveGames.MSDTerminal N X := by
  rw [reflTransGen_iff_exists_chain]
  constructor
  · rintro ⟨T, Xs, h, rfl⟩
    exact ⟨⟨T, Xs, funext h.start, rfl,
      fun t ht => (isIESDAStep_iff_msdStep N _ _).mp (h.step t ht)⟩,
      (isIESDATerminal_iff_msdTerminal N _).mp h.terminal⟩
  · rintro ⟨⟨T, Xs, h0, hT, hf⟩, ht⟩
    refine ⟨T, Xs, ⟨fun j => by rw [h0]; rfl, fun t htT => (isIESDAStep_iff_msdStep N _ _).mpr
      (hf t htT), ?_⟩, hT⟩
    rw [hT]
    exact (isIESDATerminal_iff_msdTerminal N _).mpr ht

/-! ### Two players: O&R rationalizability and MWG's `RationalizableConv` (claim 4.1 (o)) -/

/-- **Claim** (O&R, §4.1, p. 57), MWG side. In a finite two-player game an action is
rationalizable in O&R's sense (Definition 55.1, correlated beliefs) iff it is rationalizable in
MWG's sense with probabilistic conjectures (`RationalizableConv`, MWG Definition 8.C.2 with
footnote 1): both are the actions surviving iterated elimination of strictly dominated actions
(Proposition 61.2 and MWG's `rationalizableConv_iff_two`). -/
theorem claim_4_1_o_rationalizableConv [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (N : NormalForm ι A) {i j : ι} (hij : i ≠ j)
    (htwo : ∀ k, k = i ∨ k = j) (k : ι) (a : A k) :
    MWG.SimultaneousMoveGames.RationalizableConv N k (pureMixed a) ↔ IsRationalizable N k a := by
  obtain ⟨X, hX⟩ := (claim_4_2_h N).1
  obtain ⟨hQ, ht⟩ := (survivesIESDAFamily_iff_msd N X).mp hX
  rw [MWG.SimultaneousMoveGames.rationalizableConv_iff_two N hij htwo hQ ht k a,
    proposition_61_2_family hX k]
  rfl

/-- **Claim** (O&R, §4.1, p. 57). In a finite two-player game the three notions coincide:
rationalizability with independent beliefs (`IsRationalizableIndep`), O&R's rationalizability
with correlated beliefs (Definition 55.1), and MWG's `RationalizableConv`. -/
theorem claim_4_1_o_two_players [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (N : NormalForm ι A) {i j : ι} (hij : i ≠ j)
    (htwo : ∀ k, k = i ∨ k = j) (k : ι) (a : A k) :
    (IsRationalizableIndep N k a ↔ IsRationalizable N k a) ∧
      (IsRationalizable N k a ↔ MWG.SimultaneousMoveGames.RationalizableConv N k (pureMixed a)) :=
  ⟨(claim_4_1_o N hij htwo).2.2 k a, (claim_4_1_o_rationalizableConv N hij htwo k a).symm⟩

/-! ### Example 61.1 (p. 61) -/

/-- A family of singletons `({aⱼ})` is terminal: `aⱼ` is a best response (among `{aⱼ}`) to the
degenerate belief on `a₋ⱼ`. -/
theorem isIESDATerminal_singleton [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    (N : NormalForm ι A) (a : Profile A) : IsIESDATerminal N fun j => {a j} := by
  intro j x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  refine (lemma_60_1_in N (fun j => {a j}) j rfl).mp ⟨PMF.pure (others a j), ?_, ?_⟩
  · intro b hb k
    rw [PMF.support_pure, Set.mem_singleton_iff] at hb
    subst hb
    rfl
  · intro y hy
    rw [Set.mem_singleton_iff.mp hy]

/-- Player 1's payoff in a two-player table, in the `(a₋ᵢ, aᵢ)` notation. -/
theorem bimatrix_payoff_combine_zero {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ)
    (b : OthersProfile (MWG.SimultaneousMoveGames.S2 m n) 0)
    (x : MWG.SimultaneousMoveGames.S2 m n 0) :
    (MWG.SimultaneousMoveGames.bimatrix u₁ u₂).payoff 0 (combine b x) =
      u₁ x (b ⟨1, by decide⟩) := by
  rw [MWG.SimultaneousMoveGames.bimatrix_payoff_zero, combine_self,
    combine_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]

/-- Player 2's payoff in a two-player table, in the `(a₋ᵢ, aᵢ)` notation. -/
theorem bimatrix_payoff_combine_one {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ)
    (b : OthersProfile (MWG.SimultaneousMoveGames.S2 m n) 1)
    (y : MWG.SimultaneousMoveGames.S2 m n 1) :
    (MWG.SimultaneousMoveGames.bimatrix u₁ u₂).payoff 1 (combine b y) =
      u₂ (b ⟨0, by decide⟩) y := by
  rw [MWG.SimultaneousMoveGames.bimatrix_payoff_one, combine_self,
    combine_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1)]

/-- Player 1's payoff from a mixed strategy in a two-player table. -/
theorem bimatrix_mixedValue_zero {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ)
    (α : PMF (MWG.SimultaneousMoveGames.S2 m n 0))
    (b : OthersProfile (MWG.SimultaneousMoveGames.S2 m n) 0) :
    mixedValue (MWG.SimultaneousMoveGames.bimatrix u₁ u₂) 0 α b =
      ∑ y : Fin m, (α y).toReal * u₁ y (b ⟨1, by decide⟩) := by
  rw [mixedValue_eq_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [bimatrix_payoff_combine_zero]

/-- In a two-player table, player 1's action `x` is strictly dominated in the subgame `(Xⱼ)` by a
mixed strategy `α` over `X₁` if `α` beats `x` against every column of `X₂`. -/
theorem isStrictlyDominatedIn_bimatrix_zero {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ)
    (X : (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 m n j))
    (x : MWG.SimultaneousMoveGames.S2 m n 0) (α : PMF (MWG.SimultaneousMoveGames.S2 m n 0))
    (hα : α.support ⊆ X 0) (w : Fin m → ℝ) (hw : ∀ y : Fin m, (α y).toReal = w y)
    (h : ∀ c : Fin n, c ∈ X 1 → u₁ x c < ∑ y : Fin m, w y * u₁ y c) :
    IsStrictlyDominatedIn (MWG.SimultaneousMoveGames.bimatrix u₁ u₂) X 0 x := by
  refine ⟨α, hα, fun b hb => ?_⟩
  rw [bimatrix_payoff_combine_zero, bimatrix_mixedValue_zero]
  simp only [hw]
  exact h _ (hb ⟨1, by decide⟩)

/-- In a two-player table, player 1's action `x` is strictly dominated in the subgame `(Xⱼ)` by
the action `x' ∈ X₁` if `x'` beats `x` against every column of `X₂`. -/
theorem isStrictlyDominatedIn_bimatrix_zero_pure {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ)
    (X : (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 m n j))
    (x x' : MWG.SimultaneousMoveGames.S2 m n 0) (hx' : x' ∈ X 0)
    (h : ∀ c : Fin n, c ∈ X 1 → u₁ x c < u₁ x' c) :
    IsStrictlyDominatedIn (MWG.SimultaneousMoveGames.bimatrix u₁ u₂) X 0 x := by
  refine ⟨PMF.pure x', fun z hz => ?_, fun b hb => ?_⟩
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hx'
  · rw [mixedValue_pure, bimatrix_payoff_combine_zero, bimatrix_payoff_combine_zero]
    exact h _ (hb ⟨1, by decide⟩)

/-- In a two-player table, player 2's action `y` is strictly dominated in the subgame `(Xⱼ)` by
the action `y' ∈ X₂` if `y'` beats `y` against every row of `X₁`. -/
theorem isStrictlyDominatedIn_bimatrix_one_pure {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ)
    (X : (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 m n j))
    (y y' : MWG.SimultaneousMoveGames.S2 m n 1) (hy' : y' ∈ X 1)
    (h : ∀ r : Fin m, r ∈ X 0 → u₂ r y < u₂ r y') :
    IsStrictlyDominatedIn (MWG.SimultaneousMoveGames.bimatrix u₁ u₂) X 1 y := by
  refine ⟨PMF.pure y', fun z hz => ?_, fun b hb => ?_⟩
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hy'
  · rw [mixedValue_pure, bimatrix_payoff_combine_one, bimatrix_payoff_combine_one]
    exact h _ (hb ⟨0, by decide⟩)

/-- Player 1's payoffs in Figure 61.1 (rows `T, M, B` = `0, 1, 2`; columns `L, R` = `0, 1`). -/
def fig61U₁ : Fin 3 → Fin 2 → ℝ := ![![3, 0], ![0, 3], ![1, 1]]

/-- Player 2's payoffs in Figure 61.1. -/
def fig61U₂ : Fin 3 → Fin 2 → ℝ := ![![0, 1], ![0, 1], ![1, 0]]

/-- **Example 61.1** (O&R, p. 61): the two-player game of Figure 61.1 (player 1 is `0`, with
rows `T, M, B`; player 2 is `1`, with columns `L, R`). -/
def fig61Game : NormalForm (Fin 2) (MWG.SimultaneousMoveGames.S2 3 2) :=
  MWG.SimultaneousMoveGames.bimatrix fig61U₁ fig61U₂

/-- The family `(P, Q)` of action sets of a two-player table. -/
def sets2 {m n : ℕ} (P : Set (Fin m)) (Q : Set (Fin n)) :
    (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 m n j) :=
  Fin.cons P (Fin.cons Q finZeroElim)

/-- The chain of Example 61.1: remove `B` (dominated by `½T + ½M`), then `L` (dominated by `R`),
then `T` (dominated by `M`). -/
def fig61Chain : ℕ → (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 3 2 j)
  | 0 => sets2 Set.univ Set.univ
  | 1 => sets2 {0, 1} Set.univ
  | 2 => sets2 {0, 1} {1}
  | _ => sets2 {1} {1}

/-- The mixed strategy `½T + ½M` of player 1. -/
noncomputable def fig61Half : PMF (Fin 3) :=
  vecToPMF ![1 / 2, 1 / 2, 0] ⟨fun y => by fin_cases y <;> norm_num,
    by simp only [Fin.sum_univ_three]; norm_num⟩

/-- The last family of the chain of Example 61.1 is `({M}, {R})`. -/
theorem fig61Chain_three :
    fig61Chain 3 = fun j => {MWG.SimultaneousMoveGames.pp (1 : Fin 3) (1 : Fin 2) j} := by
  funext j
  fin_cases j <;> rfl

/-- The chain of Example 61.1 satisfies Definition 60.2. -/
theorem isIESDAChain_fig61Chain : IsIESDAChain fig61Game 3 fig61Chain where
  start := Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  step := by
    intro t ht
    have hT : ∀ x : Fin 3, x ∉ ({0, 1} : Set (Fin 3)) → x = 2 := by
      intro x hx
      fin_cases x <;> simp_all
    have hL : ∀ x : Fin 2, x ∉ ({1} : Set (Fin 2)) → x = 0 := by
      intro x hx
      fin_cases x <;> simp_all
    have hM : ∀ x : Fin 3, x ∈ ({0, 1} : Set (Fin 3)) → x ∉ ({1} : Set (Fin 3)) → x = 0 := by
      intro x hx hx'
      fin_cases x <;> simp_all
    interval_cases t
    · refine ⟨Fin.forall_fin_two.mpr ⟨Set.subset_univ _, le_rfl⟩,
        Fin.forall_fin_two.mpr ⟨fun x _ hx' => ?_, fun x _ hx' => absurd (Set.mem_univ x) hx'⟩⟩
      -- `B` is strictly dominated by `½T + ½M`
      obtain rfl := hT x hx'
      refine isStrictlyDominatedIn_bimatrix_zero _ _ _ _ fig61Half (fun _ _ => trivial)
        ![1 / 2, 1 / 2, 0] (vecToPMF_apply_toReal _ _) fun c _ => ?_
      simp only [Fin.sum_univ_three]
      fin_cases c <;> norm_num [fig61U₁]
    · refine ⟨Fin.forall_fin_two.mpr ⟨le_rfl, Set.subset_univ _⟩,
        Fin.forall_fin_two.mpr ⟨fun x hx hx' => absurd hx hx', fun x _ hx' => ?_⟩⟩
      -- `L` is strictly dominated by `R` once `B` is removed
      obtain rfl := hL x hx'
      refine isStrictlyDominatedIn_bimatrix_one_pure _ _ _ _ (1 : Fin 2) trivial fun r hr => ?_
      rcases hr with rfl | rfl <;> norm_num [fig61U₂]
    · refine ⟨Fin.forall_fin_two.mpr ⟨fun x hx => Or.inr (Set.mem_singleton_iff.mp hx), le_rfl⟩,
        Fin.forall_fin_two.mpr ⟨fun x hx hx' => ?_, fun x hx hx' => absurd hx hx'⟩⟩
      -- `T` is strictly dominated by `M` once `L` is removed
      obtain rfl := hM x hx hx'
      refine isStrictlyDominatedIn_bimatrix_zero_pure _ _ _ _ (1 : Fin 3) (Or.inr rfl)
        fun c hc => ?_
      rw [Set.mem_singleton_iff.mp hc]
      norm_num [fig61U₁]
  terminal := by
    rw [fig61Chain_three]
    exact isIESDATerminal_singleton fig61Game _

/-- **Example 61.1** (O&R, p. 61). In the game of Figure 61.1, `{(M, R)}` survives iterated
elimination of strictly dominated actions (`B`, then `L`, then `T` are eliminated), and it is
the only set of outcomes that survives. -/
theorem example_61_1 :
    SurvivesIESDA fig61Game {MWG.SimultaneousMoveGames.pp (1 : Fin 3) (1 : Fin 2)} ∧
      ∀ X, SurvivesIESDA fig61Game X ↔
        X = {MWG.SimultaneousMoveGames.pp (1 : Fin 3) (1 : Fin 2)} := by
  have hs : SurvivesIESDA fig61Game {MWG.SimultaneousMoveGames.pp (1 : Fin 3) (1 : Fin 2)} :=
    ⟨fig61Chain 3, by rw [fig61Chain_three, Set.univ_pi_singleton], 3, fig61Chain,
      isIESDAChain_fig61Chain, rfl⟩
  exact ⟨hs, fun X => ⟨fun hX => claim_4_2_g.2 X _ hX hs, fun hX => hX ▸ hs⟩⟩

/-- **Claim** (O&R, §4.2.2, p. 61, caption of Figure 61.1). In the game of Figure 61.1 the only
rationalizable action of player 1 is `M` and the only rationalizable action of player 2 is `R`
(Example 61.1 and Proposition 61.2). -/
theorem claim_4_2_e :
    rationalizableSet fig61Game 0 = {(1 : Fin 3)} ∧
      rationalizableSet fig61Game 1 = {(1 : Fin 2)} :=
  have h : SurvivesIESDAFamily fig61Game (fig61Chain 3) :=
    ⟨3, fig61Chain, isIESDAChain_fig61Chain, rfl⟩
  ⟨(proposition_61_2_family h 0).symm, (proposition_61_2_family h 1).symm⟩

end OR.Rationalizability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Correlated versus independent beliefs with three players

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 4, §4.1 (pp. 57-58), Figure 58.1.

With two players rationalizability with correlated beliefs (Definition 55.1) and with
independent beliefs coincide (`claim_4_1_o`, `claim_4_1_o_two_players`). With three players
they differ (`claim_4_1_o_three_players_differ`): in the game of Figure 58.1 (`fig58Game`;
players 1, 2, 3 are `0`, `1`, `2`; player 1 chooses `U`/`D` = `0`/`1`, player 2 `L`/`R` = `0`/`1`,
player 3 the table `M1`, …, `M4` = `0`, …, `3`; all players get the same payoff) the action `M2` of
player 3 is a best response to the correlated belief that players 1 and 2 play `(U, L)` and
`(D, R)` with probability `1/2` each (`fig58_isBRToBelief_corr`), and it is rationalizable
(`fig58_isRationalizable_M2`, with `Z = ({U, D}, {L, R}, {M2})`), but it is a best response to
no product belief (`fig58_not_isBRToBelief_of_isProductBelief`), so it is not rationalizable with
independent beliefs (`fig58_not_isRationalizableIndep_M2`).

The game and these facts are the material of claims 4.1 (q)-(s) and 4.2 (i), (j), which a later
module states in the book's words.
-/

namespace OR.Rationalizability

open OR.StrategicGames MWG.NoncooperativeGames Function

/-! ### The game of Figure 58.1 -/

/-- The action sets of Figure 58.1: `{U, D}`, `{L, R}` and `{M1, M2, M3, M4}`. -/
abbrev fig58Actions : Fin 3 → Type := fun i => Fin (![2, 2, 4] i)

/-- The common payoff of Figure 58.1, `fig58Table m u l` for player 3's table `m`, player 1's row
`u` and player 2's column `l`: `M1` pays `8` at `(U, L)`, `M2` pays `4` at `(U, L)` and `(D, R)`,
`M3` pays `8` at `(D, R)`, `M4` pays `3` everywhere, and all other entries are `0`. -/
def fig58Table : Fin 4 → Fin 2 → Fin 2 → ℝ :=
  ![![![8, 0], ![0, 0]], ![![4, 0], ![0, 4]], ![![0, 0], ![0, 8]], ![![3, 3], ![3, 3]]]

/-- **Figure 58.1** (O&R, p. 58): the three-player game in which every player's payoff is
`fig58Table`. -/
def fig58Game : NormalForm (Fin 3) fig58Actions := ⟨fun _ s => fig58Table (s 2) (s 0) (s 1)⟩

/-- The profile `(u, l, m)` of Figure 58.1. -/
def fig58Prof (u l : Fin 2) (m : Fin 4) : Profile fig58Actions :=
  Fin.cons u (Fin.cons l (Fin.cons m finZeroElim))

/-- The profile `(u, l)` of the actions of players 1 and 2. -/
def fig58Others (u l : Fin 2) : OthersProfile fig58Actions 2 := others (fig58Prof u l 0) 2

/-- Player 1's entry of `fig58Others u l`. -/
@[simp] theorem fig58Others_zero (u l : Fin 2) (h : (0 : Fin 3) ≠ 2) :
    fig58Others u l ⟨0, h⟩ = u := rfl

/-- Player 2's entry of `fig58Others u l`. -/
@[simp] theorem fig58Others_one (u l : Fin 2) (h : (1 : Fin 3) ≠ 2) :
    fig58Others u l ⟨1, h⟩ = l := rfl

/-- The profiles of players 1 and 2 are the pairs `(u, l)`. -/
def fig58OthersEquiv : OthersProfile fig58Actions 2 ≃ Fin 2 × Fin 2 where
  toFun b := (b ⟨0, by decide⟩, b ⟨1, by decide⟩)
  invFun p := fig58Others p.1 p.2
  left_inv b := by
    funext k
    obtain ⟨k, hk⟩ := k
    fin_cases k
    · rfl
    · rfl
    · exact absurd rfl hk
  right_inv _ := rfl

/-- The inverse of `fig58OthersEquiv`. -/
@[simp] theorem fig58OthersEquiv_symm_apply (p : Fin 2 × Fin 2) :
    fig58OthersEquiv.symm p = fig58Others p.1 p.2 := rfl

/-- The payoff at the profile `(u, l, m)`. -/
theorem fig58Game_payoff_prof (i : Fin 3) (u l : Fin 2) (m : Fin 4) :
    fig58Game.payoff i (fig58Prof u l m) = fig58Table m u l := rfl

/-- Player 1 deviates. -/
theorem update_fig58Prof_zero (u l : Fin 2) (m : Fin 4) (y : fig58Actions 0) :
    update (fig58Prof u l m) 0 y = fig58Prof y l m := by
  funext k
  fin_cases k <;> rfl

/-- Player 2 deviates. -/
theorem update_fig58Prof_one (u l : Fin 2) (m : Fin 4) (y : fig58Actions 1) :
    update (fig58Prof u l m) 1 y = fig58Prof u y m := by
  funext k
  fin_cases k <;> rfl

/-- Player 3's payoff in the `(a₋₃, a₃)` notation. -/
theorem fig58Game_payoff_two (b : OthersProfile fig58Actions 2) (y : fig58Actions 2) :
    fig58Game.payoff 2 (combine b y) = fig58Table y (b ⟨0, by decide⟩) (b ⟨1, by decide⟩) := by
  change fig58Table (combine b y 2) (combine b y 0) (combine b y 1) = _
  rw [combine_self, combine_of_ne _ _ (by decide : (0 : Fin 3) ≠ 2),
    combine_of_ne _ _ (by decide : (1 : Fin 3) ≠ 2)]

/-- Player 3's expected payoff against any belief: `∑_{(u, l)} μ(u, l) u(u, l, y)`. -/
theorem fig58_beliefValue (μ : Belief fig58Actions 2) (y : fig58Actions 2) :
    beliefValue fig58Game 2 μ y =
      ∑ u : Fin 2, ∑ l : Fin 2, (μ (fig58Others u l)).toReal * fig58Table y u l := by
  rw [beliefValue_eq_sum, ← fig58OthersEquiv.symm.sum_comp, Fintype.sum_prod_type]
  simp only [fig58OthersEquiv_symm_apply, fig58Game_payoff_two, fig58Others_zero,
    fig58Others_one]

/-- A belief of player 3 gives total probability `1` to the four pairs `(u, l)`. -/
theorem fig58_sum_belief (μ : Belief fig58Actions 2) :
    ∑ u : Fin 2, ∑ l : Fin 2, (μ (fig58Others u l)).toReal = 1 := by
  have h1 : ∑' b, (μ b).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun b => μ.apply_ne_top b, μ.tsum_coe, ENNReal.toReal_one]
  rw [tsum_fintype, ← fig58OthersEquiv.symm.sum_comp, Fintype.sum_prod_type] at h1
  simpa only [fig58OthersEquiv_symm_apply] using h1

/-! ### `M2` is rationalizable with correlated beliefs -/

/-- The sets `Z = ({U, D}, {L, R}, {M2})`. -/
def fig58Z : (j : Fin 3) → Set (fig58Actions j) :=
  Fin.cons Set.univ (Fin.cons Set.univ (Fin.cons ({1} : Set (Fin 4)) finZeroElim))

/-- `(U, L)` and `(D, R)`, as a function of the common index `c`. -/
def fig58Diag (c : Fin 2) : OthersProfile fig58Actions 2 := fig58Others c c

/-- `fig58Diag` is injective. -/
theorem fig58Diag_injective : Injective fig58Diag := fun c c' h =>
  congrFun h ⟨0, by decide⟩

/-- The correlated belief of player 3: players 1 and 2 play `(U, L)` and `(D, R)` with
probability `1/2` each. -/
noncomputable def fig58CorrBelief : Belief fig58Actions 2 :=
  (PMF.uniformOfFintype (Fin 2)).map fig58Diag

/-- Player 3's expected payoff against the correlated belief. -/
theorem fig58_beliefValue_corr (y : fig58Actions 2) :
    beliefValue fig58Game 2 fig58CorrBelief y = (fig58Table y 0 0 + fig58Table y 1 1) / 2 := by
  refine (tsum_map_toReal_mul fig58Diag_injective _ _).trans ?_
  rw [tsum_fintype, Fin.sum_univ_two]
  simp only [fig58Diag, fig58Game_payoff_two, fig58Others_zero, fig58Others_one,
    PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  ring

/-- **Claim** (O&R, §4.1, p. 58). `M2` is a best response of player 3 to the correlated belief
`½(U, L) + ½(D, R)`: it yields `4`, as do `M1` and `M3`, and `M4` yields `3`. -/
theorem fig58_isBRToBelief_corr : IsBRToBelief fig58Game 2 fig58CorrBelief (1 : Fin 4) := by
  intro y
  have key : ∀ y : Fin 4,
      (fig58Table y 0 0 + fig58Table y 1 1) / 2 ≤ (fig58Table 1 0 0 + fig58Table 1 1 1) / 2 := by
    intro y
    fin_cases y <;> norm_num [fig58Table]
  exact (fig58_beliefValue_corr y).trans_le ((key y).trans_eq (fig58_beliefValue_corr _).symm)

/-- In Figure 58.1, `U` and `D` are best responses of player 1 to the beliefs `(L, M2)` and
`(R, M2)`, which are supported on `Z₋₁`. -/
theorem fig58_br_zero : ∀ x ∈ fig58Z 0, ∃ μ : Belief fig58Actions 0,
    μ.support ⊆ othersSet fig58Z 0 ∧ IsBRToBelief fig58Game 0 μ x := by
  have hrow : ∀ x y : Fin 2, fig58Table 1 y x ≤ fig58Table 1 x x := by
    intro x y
    fin_cases x <;> fin_cases y <;> norm_num [fig58Table]
  intro x _
  refine ⟨PMF.pure (others (fig58Prof x x 1) 0), ?_, fun y => ?_⟩
  · intro b hb k
    rw [PMF.support_pure, Set.mem_singleton_iff] at hb
    subst hb
    obtain ⟨k, hk⟩ := k
    fin_cases k
    · exact absurd rfl hk
    · trivial
    · rfl
  · rw [beliefValue_pure, beliefValue_pure, combine_others, combine_others]
    exact hrow x y

/-- In Figure 58.1, `L` and `R` are best responses of player 2 to the beliefs `(U, M2)` and
`(D, M2)`, which are supported on `Z₋₂`. -/
theorem fig58_br_one : ∀ x ∈ fig58Z 1, ∃ μ : Belief fig58Actions 1,
    μ.support ⊆ othersSet fig58Z 1 ∧ IsBRToBelief fig58Game 1 μ x := by
  have hcol : ∀ x y : Fin 2, fig58Table 1 x y ≤ fig58Table 1 x x := by
    intro x y
    fin_cases x <;> fin_cases y <;> norm_num [fig58Table]
  intro x _
  refine ⟨PMF.pure (others (fig58Prof x x 1) 1), ?_, fun y => ?_⟩
  · intro b hb k
    rw [PMF.support_pure, Set.mem_singleton_iff] at hb
    subst hb
    obtain ⟨k, hk⟩ := k
    fin_cases k
    · trivial
    · exact absurd rfl hk
    · rfl
  · rw [beliefValue_pure, beliefValue_pure, combine_others, combine_others]
    exact hcol x y

/-- In Figure 58.1, `M2` is a best response of player 3 to the correlated belief, which is
supported on `Z₋₃`. -/
theorem fig58_br_two : ∀ x ∈ fig58Z 2, ∃ μ : Belief fig58Actions 2,
    μ.support ⊆ othersSet fig58Z 2 ∧ IsBRToBelief fig58Game 2 μ x := by
  intro x hx
  obtain rfl : x = (1 : Fin 4) := hx
  refine ⟨fig58CorrBelief, fun b _ k => ?_, fig58_isBRToBelief_corr⟩
  obtain ⟨k, hk⟩ := k
  fin_cases k
  · trivial
  · trivial
  · exact absurd rfl hk

/-- **Claim** (O&R, §4.1, p. 58). In the game of Figure 58.1, `M2` is rationalizable (Definition
55.1 with correlated beliefs): with `Z = ({U, D}, {L, R}, {M2})`, `U` and `D` are best responses
to `(L, M2)` and `(R, M2)`, `L` and `R` to `(U, M2)` and `(D, M2)`, and `M2` to the correlated
belief `½(U, L) + ½(D, R)`. -/
theorem fig58_isRationalizable_M2 : IsRationalizable fig58Game 2 (1 : Fin 4) := by
  refine ⟨fig58Z, fun j => ?_, rfl⟩
  fin_cases j
  · exact fig58_br_zero
  · exact fig58_br_one
  · exact fig58_br_two

/-! ### `M2` is not rationalizable with independent beliefs -/

/-- **Claim** (O&R, §4.1, p. 58). `M2` is not a best response to any product belief
`(p, 1 - p) ⊗ (q, 1 - q)` of player 3: it would need
`4pq + 4(1 - p)(1 - q) ≥ max {8pq, 8(1 - p)(1 - q), 3}`. Here, with `a, b, c, d` the probabilities
of `(U, L)`, `(U, R)`, `(D, L)`, `(D, R)`, a best response `M2` forces `a = d ≥ 3/8`, while a
product belief has `ad = bc` and `b + c = 1 - 2a ≤ 1/4`, so `bc ≤ 1/64 < 9/64 ≤ ad`. -/
theorem fig58_not_isBRToBelief_of_isProductBelief (μ : Belief fig58Actions 2)
    (hμ : IsProductBelief μ) : ¬IsBRToBelief fig58Game 2 μ (1 : Fin 4) := by
  intro hbr
  obtain ⟨ν, hν⟩ := hμ
  have hprod : μ (fig58Others 0 0) * μ (fig58Others 1 1) =
      μ (fig58Others 0 1) * μ (fig58Others 1 0) := by
    simp only [hν, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    obtain ⟨k, hk⟩ := k
    fin_cases k
    · rfl
    · exact mul_comm _ _
    · exact absurd rfl hk
  have hr := congrArg ENNReal.toReal hprod
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at hr
  have e0 := fig58_beliefValue μ (0 : Fin 4)
  have e1 := fig58_beliefValue μ (1 : Fin 4)
  have e2 := fig58_beliefValue μ (2 : Fin 4)
  have e3 := fig58_beliefValue μ (3 : Fin 4)
  have hs := fig58_sum_belief μ
  simp only [Fin.sum_univ_two] at e0 e1 e2 e3 hs
  norm_num [fig58Table] at e0 e1 e2 e3
  have h0 := hbr (0 : Fin 4)
  have h2 := hbr (2 : Fin 4)
  have h3 := hbr (3 : Fin 4)
  have hb : 0 ≤ (μ (fig58Others 0 1)).toReal := ENNReal.toReal_nonneg
  have hc : 0 ≤ (μ (fig58Others 1 0)).toReal := ENNReal.toReal_nonneg
  rw [e0, e1] at h0
  rw [e2, e1] at h2
  rw [e3, e1] at h3
  nlinarith [sq_nonneg ((μ (fig58Others 0 1)).toReal - (μ (fig58Others 1 0)).toReal)]

/-- **Claim** (O&R, §4.1, p. 58). Hence `M2` is not rationalizable when beliefs are required to
be products of independent distributions. -/
theorem fig58_not_isRationalizableIndep_M2 : ¬IsRationalizableIndep fig58Game 2 (1 : Fin 4) := by
  rintro ⟨Z, hZ, hM⟩
  obtain ⟨μ, hprod, -, hbr⟩ := hZ 2 _ hM
  exact fig58_not_isBRToBelief_of_isProductBelief μ hprod hbr

/-- **Claim** (O&R, §4.1, p. 57). Restricting beliefs to products of independent distributions
matters with three players: in the three-player game of Figure 58.1 the action `M2` of player 3
is rationalizable with correlated beliefs (Definition 55.1) but not with independent beliefs.
(With two players the notions coincide: `claim_4_1_o`.) -/
theorem claim_4_1_o_three_players_differ :
    IsRationalizable fig58Game 2 (1 : Fin 4) ∧ ¬IsRationalizableIndep fig58Game 2 (1 : Fin 4) :=
  ⟨fig58_isRationalizable_M2, fig58_not_isRationalizableIndep_M2⟩

/-- **Claim** (O&R, §4.1, p. 57), existential form: there is a finite three-player game and an
action that is rationalizable with correlated beliefs but not with independent beliefs. -/
theorem claim_4_1_o_three_players_exists :
    ∃ (A : Fin 3 → Type) (_ : ∀ j, Fintype (A j)) (N : NormalForm (Fin 3) A) (a : A 2),
      IsRationalizable N 2 a ∧ ¬IsRationalizableIndep N 2 a :=
  ⟨fig58Actions, inferInstance, fig58Game, (1 : Fin 4), claim_4_1_o_three_players_differ⟩

end OR.Rationalizability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Finite examples of rationalizability

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 4, §4.1 (pp. 56-58) and §4.2.2
(p. 62).

* **Lemma 56.2** (`lemma_56_2`, `lemma_56_2_marginal`): every action used with positive
  probability in a correlated equilibrium (O&R 02's `CorrelatedStructure`, `IsCE`) of a finite
  game is rationalizable. The general form `isRationalizable_of_isObedient`: in a distribution
  over outcomes satisfying the obedience constraints (`IsObedient`), every action played with
  positive probability is a best response to the conditional distribution of the others' actions,
  which is supported on the actions played with positive probability.
* **Claim 4.1 (k)** (`claim_4_1_k`): actions in the support of a mixed strategy Nash equilibrium
  are rationalizable (through Proposition 45.3 and Lemma 56.2).
* **Claims 4.1 (l), (m)**: in the Prisoner's Dilemma only Confess is rationalizable
  (`claim_4_1_l`); in BoS, the coordination game, Hawk-Dove and Matching Pennies every action is
  rationalizable (`claim_4_1_m`).
* **Exercise 56.3** (`exercise_56_3`): in the game of Figure 57.1 (MWG's `bernheim`, the same
  table) the rationalizable actions are `a₁, a₂, a₃` and `b₁, b₂, b₃`; obtained from the
  elimination chain `b₄`, then `a₄` (`exr563Chain`) and Proposition 61.2; the answer agrees with
  MWG's rationalizability (`exercise_56_3_iff_mwg`).
* **Exercise 56.5** (`exercise_56_5`): in Guess the average (O&R 02's `gtaGame`) with `n ≥ 2`
  players the unique rationalizable action of each player is announcing `1`. With one player
  every action is rationalizable (`exercise_56_5_one_player`), so the exercise as printed for
  all `n` is false (`exercise_56_5_printed_false`).
* **Figure 58.1**: claims 4.1 (q), (r), (s) and 4.2 (i), (j), from the facts proved in
  `CorrelatedVsIndependent.lean`; for claim 4.2 (j) nothing is eliminated in Figure 58.1, so every
  action survives iterated elimination of strictly dominated actions (`fig58_isIESDATerminal_univ`).

Departures: Exercise 56.5 needs `n ≥ 2` (and `K ≥ 1`); claim 4.1 (m) is proved with degenerate
beliefs (`Zⱼ = Aⱼ`) rather than through mixed equilibria.
-/

namespace OR.Rationalizability

open OR.StrategicGames MWG.NoncooperativeGames Function

variable {ι : Type*} {A : ι → Type*}

/-! ### Tools -/

/-- A family `(Zⱼ)` satisfies Definition 55.1 if every `xⱼ ∈ Zⱼ` is a best response to a
degenerate belief on a profile `a₋ⱼ` with every entry `aₖ ∈ Zₖ`. -/
theorem isRationalizingFamily_of_pure [DecidableEq ι] {N : NormalForm ι A}
    {Z : (j : ι) → Set (A j)}
    (h : ∀ j, ∀ x ∈ Z j, ∃ a : Profile A, (∀ k, k ≠ j → a k ∈ Z k) ∧
      ∀ y, N.payoff j (update a j y) ≤ N.payoff j (update a j x)) :
    IsRationalizingFamily N Z := by
  intro j x hx
  obtain ⟨a, haZ, hbr⟩ := h j x hx
  refine ⟨PMF.pure (others a j), fun b hb k => ?_, fun y => ?_⟩
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hb
    subst hb
    exact haZ k.1 k.2
  · rw [beliefValue_pure, beliefValue_pure, combine_others, combine_others]
    exact hbr y

/-- In a finite game a family satisfying Definition 55.1 is terminal for iterated elimination
of strictly dominated actions: nothing in it is strictly dominated in the game restricted to it
(Lemma 60.1 in the subgame). -/
theorem isIESDATerminal_of_isRationalizingFamily [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    {N : NormalForm ι A} {Z : (j : ι) → Set (A j)} (hZ : IsRationalizingFamily N Z) :
    IsIESDATerminal N Z := fun j x hx =>
  let ⟨μ, hμ, hbr⟩ := hZ j x hx
  (lemma_60_1_in N Z j hx).mp ⟨μ, hμ, fun y _ => hbr y⟩

/-- Summing over the profiles with `aᵢ = xᵢ` is summing over `a₋ᵢ`. -/
theorem sum_filter_eq_sum_combine [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (i : ι) (x : A i) (g : Profile A → ℝ) :
    ∑ a ∈ Finset.univ.filter (fun a : Profile A => a i = x), g a =
      ∑ b : OthersProfile A i, g (combine b x) := by
  rw [Finset.sum_filter, sum_profile_eq_sum_combine i]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [combine_self, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ### Lemma 56.2 and claim 4.1 (k) (p. 56) -/

/-- **Lemma 56.2** (O&R, p. 56), for a distribution over outcomes: if the probability vector `μ`
on `A` satisfies the obedience constraints (O&R 02's `IsObedient`, the canonical form of a
correlated equilibrium) then every action `aᵢ` of an outcome `a` with `μ(a) > 0` is
rationalizable. With `Zⱼ` the set of actions `xⱼ` with `μ(aⱼ = xⱼ) > 0`, each `xⱼ ∈ Zⱼ` is a
best response to the conditional distribution of `a₋ⱼ` given `aⱼ = xⱼ`, whose support lies in
`Z₋ⱼ`. -/
theorem isRationalizable_of_isObedient [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] {N : NormalForm ι A}
    {μ : OR.MixedCorrelatedEvolutionary.MixedStrategy (Profile A)}
    (hμ : OR.MixedCorrelatedEvolutionary.IsObedient N μ) {a : Profile A} (ha : 0 < μ.1 a)
    (i : ι) : IsRationalizable N i (a i) := by
  refine ⟨fun j => {x | ∃ a' : Profile A, 0 < μ.1 a' ∧ a' j = x}, fun j x hx => ?_,
    ⟨a, ha, rfl⟩⟩
  obtain ⟨a₀, ha₀, hx₀⟩ := hx
  have hnn : ∀ b : OthersProfile A j, 0 ≤ μ.1 (combine b x) := fun b => μ.2.1 _
  have hmpos : 0 < ∑ b : OthersProfile A j, μ.1 (combine b x) := by
    have h := Finset.single_le_sum (fun b _ => hnn b) (Finset.mem_univ (others a₀ j))
    have e : combine (others a₀ j) x = a₀ := by rw [← hx₀, combine_others_self]
    rw [e] at h
    exact ha₀.trans_le h
  set m : ℝ := ∑ b : OthersProfile A j, μ.1 (combine b x) with hm
  have hsum : ∑ b : OthersProfile A j, ENNReal.ofReal (μ.1 (combine b x) / m) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => div_nonneg (hnn b) hmpos.le,
      ← Finset.sum_div, ← hm, div_self hmpos.ne', ENNReal.ofReal_one]
  set ν : Belief A j := PMF.ofFintype (fun b => ENNReal.ofReal (μ.1 (combine b x) / m)) hsum
    with hνdef
  have hν : ∀ b, (ν b).toReal = μ.1 (combine b x) / m := fun b => by
    rw [hνdef, PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (hnn b) hmpos.le)]
  have hval : ∀ y, beliefValue N j ν y =
      (∑ b : OthersProfile A j, μ.1 (combine b x) * N.payoff j (combine b y)) / m := fun y => by
    rw [beliefValue_eq_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ => by rw [hν]; ring
  refine ⟨ν, fun b hb k => ?_, fun y => ?_⟩
  · have h0 : (ν b).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr
      ⟨(PMF.mem_support_iff _ _).mp hb, ν.apply_ne_top b⟩
    rw [hν] at h0
    have hpos : 0 < μ.1 (combine b x) :=
      lt_of_le_of_ne (hnn b) fun h => h0 (by rw [← h, zero_div])
    exact ⟨combine b x, hpos, combine_of_ne _ _ k.2⟩
  · rw [hval, hval]
    refine div_le_div_of_nonneg_right ?_ hmpos.le
    have hob := hμ j x y
    rw [sum_filter_eq_sum_combine, sum_filter_eq_sum_combine] at hob
    simpa only [update_combine] using hob

/-- **Lemma 56.2** (O&R, p. 56). Every action used with positive probability by some player in a
correlated equilibrium of a finite strategic game is rationalizable: if `π(ω) > 0` then
`σᵢ(ω)` is rationalizable. Via Proposition 47.1's obedience constraints
(`obedient_outcomeDist`) and `isRationalizable_of_isObedient`. -/
theorem lemma_56_2 [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    {Ω : Type*} [Fintype Ω] {N : NormalForm ι A}
    {S : OR.MixedCorrelatedEvolutionary.CorrelatedStructure ι Ω A} (hS : S.IsCE N) (i : ι)
    {ω : Ω} (hω : 0 < S.prob.1 ω) : IsRationalizable N i (S.strategy i ω) := by
  classical
  have := Fintype.ofFinite ι
  have : ∀ j, Fintype (A j) := fun j => Fintype.ofFinite (A j)
  have hpos : 0 < S.outcomeDist.1 (S.outcome ω) := by
    rw [OR.MixedCorrelatedEvolutionary.CorrelatedStructure.outcomeDist_apply]
    exact hω.trans_le (Finset.single_le_sum (fun ω' _ => S.prob.2.1 ω')
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
  exact isRationalizable_of_isObedient (OR.MixedCorrelatedEvolutionary.obedient_outcomeDist hS)
    hpos i

/-- **Lemma 56.2** (O&R, p. 56), with "used with positive probability" as a positive marginal
probability `π({ω : σᵢ(ω) = xᵢ}) > 0`. -/
theorem lemma_56_2_marginal [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    [∀ j, DecidableEq (A j)] {Ω : Type*} [Fintype Ω] {N : NormalForm ι A}
    {S : OR.MixedCorrelatedEvolutionary.CorrelatedStructure ι Ω A} (hS : S.IsCE N) (i : ι)
    {x : A i} (hx : 0 < S.marginal i x) : IsRationalizable N i x := by
  obtain ⟨ω, -, hω⟩ : ∃ ω ∈ Finset.univ,
      0 < (if S.strategy i ω = x then S.prob.1 ω else 0) := by
    by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    exact absurd hx (not_lt.mpr (Finset.sum_nonpos fun ω hω => hcon ω hω))
  split_ifs at hω with h
  · rw [← h]
    exact lemma_56_2 hS i hω
  · exact absurd hω (lt_irrefl 0)

/-- **Claim** (O&R, §4.1, p. 56). In a finite game every action used with positive probability in
some mixed strategy Nash equilibrium is rationalizable. The book takes `Zⱼ = supp αⱼ`; here it
follows from Proposition 45.3 (a mixed equilibrium is a correlated equilibrium on `Ω = A`) and
Lemma 56.2. -/
theorem claim_4_1_k [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    {N : NormalForm ι A} {α : OR.MixedCorrelatedEvolutionary.MixedProfile A}
    (hα : OR.MixedCorrelatedEvolutionary.IsMixedNE N α) (i : ι) {x : A i}
    (hx : 0 < (α i).1 x) : IsRationalizable N i x := by
  classical
  have hob := (OR.MixedCorrelatedEvolutionary.isCE_canonical_iff N _).mp
    (OR.MixedCorrelatedEvolutionary.proposition_45_3 hα).1
  choose a₀ ha₀ using fun j => OR.MixedCorrelatedEvolutionary.mixedSupport_nonempty (α j).2
  have hpos : 0 < (OR.MixedCorrelatedEvolutionary.productDist α).1 (update a₀ i x) := by
    rw [OR.MixedCorrelatedEvolutionary.productDist_apply]
    refine Finset.prod_pos fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      rw [update_self]
      exact hx
    · rw [update_of_ne hj]
      exact ha₀ j
  simpa using isRationalizable_of_isObedient hob hpos i

/-! ### The games of §2.3: claims 4.1 (l), (m) (p. 56) -/

/-- Player 1's payoff in a two-player payoff table, in the `(a₋ᵢ, aᵢ)` notation. -/
theorem payoffTable_payoff_combine_zero {α : Type*} (u₁ u₂ : α → α → ℝ)
    (b : OthersProfile (fun _ : Fin 2 => α) 0) (x : α) :
    (payoffTable u₁ u₂).payoff 0 (combine b x) = u₁ x (b ⟨1, by decide⟩) := by
  change u₁ (combine b x 0) (combine b x 1) = _
  rw [combine_self, combine_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]

/-- Player 2's payoff in a two-player payoff table, in the `(a₋ᵢ, aᵢ)` notation. -/
theorem payoffTable_payoff_combine_one {α : Type*} (u₁ u₂ : α → α → ℝ)
    (b : OthersProfile (fun _ : Fin 2 => α) 1) (y : α) :
    (payoffTable u₁ u₂).payoff 1 (combine b y) = u₂ (b ⟨0, by decide⟩) y := by
  change u₂ (combine b y 0) (combine b y 1) = _
  rw [combine_self, combine_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1)]

/-- In a two-player payoff table in which every action of each player is a best response to some
action of the other, every action is rationalizable (`Zⱼ = Aⱼ`, degenerate beliefs). -/
theorem rationalizableSet_payoffTable_eq_univ {α : Type*} (u₁ u₂ : α → α → ℝ)
    (h₁ : ∀ x, ∃ y, ∀ x', u₁ x' y ≤ u₁ x y) (h₂ : ∀ y, ∃ x, ∀ y', u₂ x y' ≤ u₂ x y)
    (j : Fin 2) : rationalizableSet (payoffTable u₁ u₂) j = Set.univ := by
  have hZ : IsRationalizingFamily (payoffTable u₁ u₂) fun _ => Set.univ := by
    refine isRationalizingFamily_of_pure (Fin.forall_fin_two.mpr ⟨fun x _ => ?_, fun y _ => ?_⟩)
    · obtain ⟨y, hy⟩ := h₁ x
      refine ⟨prof2 x y, fun _ _ => trivial, fun x' => ?_⟩
      simp only [update_prof2_zero, payoffTable_payoff_zero]
      exact hy x'
    · obtain ⟨x, hx⟩ := h₂ y
      refine ⟨prof2 x y, fun _ _ => trivial, fun y' => ?_⟩
      simp only [update_prof2_one, payoffTable_payoff_one]
      exact hx y'
  exact Set.eq_univ_of_forall fun x => ⟨_, hZ, trivial⟩

/-- **Claim** (O&R, §4.1, p. 56). In the Prisoner's Dilemma (Example 16.2) only the Nash
equilibrium action Confess is rationalizable, for each player: Don't Confess is strictly
dominated by Confess (hence a never-best response, Lemma 60.1), and Confess is a Nash
equilibrium action (claim 4.1 (a)). -/
theorem claim_4_1_l (j : Fin 2) : rationalizableSet prisonersDilemmaPayoff j = {PD.confess} := by
  have hNE : (StrategicGame.ofPayoff prisonersDilemmaPayoff).IsNashEquilibrium
      (prof2 PD.confess PD.confess) := by
    have h := example_16_2
    rw [Set.ext_iff] at h
    exact (h _).mpr rfl
  have hdom : ∀ j : Fin 2, IsStrictlyDominated prisonersDilemmaPayoff j PD.dontConfess := by
    refine Fin.forall_fin_two.mpr ⟨isStrictlyDominated_of_lt PD.confess fun b => ?_,
      isStrictlyDominated_of_lt PD.confess fun b => ?_⟩
    · rw [prisonersDilemmaPayoff, payoffTable_payoff_combine_zero,
        payoffTable_payoff_combine_zero]
      generalize b ⟨1, _⟩ = c
      fin_cases c <;> norm_num [prisonersDilemmaU₁]
    · rw [prisonersDilemmaPayoff, payoffTable_payoff_combine_one,
        payoffTable_payoff_combine_one]
      generalize b ⟨0, _⟩ = c
      fin_cases c <;> norm_num [prisonersDilemmaU₂]
  have hconf : PD.confess ∈ rationalizableSet prisonersDilemmaPayoff j := by
    fin_cases j
    · exact claim_4_1_a _ _ hNE 0
    · exact claim_4_1_a _ _ hNE 1
  refine Set.Subset.antisymm (fun x hx => ?_) (Set.singleton_subset_iff.mpr hconf)
  have hx' : x = PD.dontConfess ∨ x = PD.confess := by
    change Fin 2 at x
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hx' with rfl | rfl
  · exact absurd hx (claim_4_2_b ((lemma_60_1 _ j _).mpr (hdom j)))
  · rfl

/-- **Claim** (O&R, §4.1, p. 56). In the other games of §2.3, BoS (Example 15.3), the
coordination game (Example 16.1), Hawk-Dove (Example 16.3) and Matching Pennies (Example 17.1),
both actions of each player are rationalizable, so rationalizability puts no restriction on the
outcomes. (The book argues that each action is used in some mixed equilibrium, `claim_4_1_k`;
here each action is a best response to a degenerate belief on an action of the other player.) -/
theorem claim_4_1_m (j : Fin 2) :
    rationalizableSet bosPayoff j = Set.univ ∧ rationalizableSet coordinationPayoff j = Set.univ ∧
      rationalizableSet hawkDovePayoff j = Set.univ ∧
      rationalizableSet matchingPenniesPayoff j = Set.univ := by
  refine ⟨rationalizableSet_payoffTable_eq_univ _ _ (fun x => ⟨x, fun x' => ?_⟩)
      (fun y => ⟨y, fun y' => ?_⟩) j,
    rationalizableSet_payoffTable_eq_univ _ _ (fun x => ⟨x, fun x' => ?_⟩)
      (fun y => ⟨y, fun y' => ?_⟩) j,
    rationalizableSet_payoffTable_eq_univ _ _ (fun x => ⟨1 - x, fun x' => ?_⟩)
      (fun y => ⟨1 - y, fun y' => ?_⟩) j,
    rationalizableSet_payoffTable_eq_univ _ _ (fun x => ⟨x, fun x' => ?_⟩)
      (fun y => ⟨1 - y, fun y' => ?_⟩) j⟩
  · fin_cases x <;> fin_cases x' <;> norm_num [bosU₁]
  · fin_cases y <;> fin_cases y' <;> norm_num [bosU₂]
  · fin_cases x <;> fin_cases x' <;> norm_num [coordinationU]
  · fin_cases y <;> fin_cases y' <;> norm_num [coordinationU]
  · fin_cases x <;> fin_cases x' <;> norm_num [hawkDoveU₁]
  · fin_cases y <;> fin_cases y' <;> norm_num [hawkDoveU₂]
  · fin_cases x <;> fin_cases x' <;> norm_num [matchingPenniesU₁]
  · fin_cases y <;> fin_cases y' <;> norm_num [matchingPenniesU₂]

/-! ### Exercise 56.3 (Figure 57.1) -/

/-- In a two-player table, the family `(P, Q)` satisfies Definition 55.1 if every row of `P` is a
best response to some column of `Q` and every column of `Q` to some row of `P`. -/
theorem isRationalizingFamily_sets2 {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ) (P : Set (Fin m))
    (Q : Set (Fin n)) (h₁ : ∀ x ∈ P, ∃ y ∈ Q, ∀ x', u₁ x' y ≤ u₁ x y)
    (h₂ : ∀ y ∈ Q, ∃ x ∈ P, ∀ y', u₂ x y' ≤ u₂ x y) :
    IsRationalizingFamily (MWG.SimultaneousMoveGames.bimatrix u₁ u₂) (sets2 P Q) := by
  refine isRationalizingFamily_of_pure (Fin.forall_fin_two.mpr ⟨fun x hx => ?_, fun y hy => ?_⟩)
  · obtain ⟨y, hy, hbr⟩ := h₁ x hx
    refine ⟨MWG.SimultaneousMoveGames.pp x y,
      Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => hy⟩, fun x' => ?_⟩
    exact hbr x'
  · obtain ⟨x, hx, hbr⟩ := h₂ y hy
    refine ⟨MWG.SimultaneousMoveGames.pp x y,
      Fin.forall_fin_two.mpr ⟨fun _ => hx, fun h => absurd rfl h⟩, fun y' => ?_⟩
    exact hbr y'

/-- The family `({a₁, a₂, a₃}, {b₁, b₂, b₃})` of Figure 57.1 satisfies Definition 55.1 with
degenerate beliefs: `a₁` is a best response to `b₃`, `a₂` to `b₂`, `a₃` to `b₁`, and `b₁`,
`b₂`, `b₃` are best responses to `a₁`, `a₂`, `a₃`. -/
theorem exercise_56_3_family :
    IsRationalizingFamily MWG.SimultaneousMoveGames.bernheim (sets2 {0, 1, 2} {0, 1, 2}) := by
  refine isRationalizingFamily_sets2 _ _ _ _ (fun x hx => ?_) (fun y hy => ?_)
  · rcases hx with rfl | rfl | rfl
    · exact ⟨2, by simp, fun x' => by
        fin_cases x' <;> norm_num [MWG.SimultaneousMoveGames.fig8C1U₁]⟩
    · exact ⟨1, by simp, fun x' => by
        fin_cases x' <;> norm_num [MWG.SimultaneousMoveGames.fig8C1U₁]⟩
    · exact ⟨0, by simp, fun x' => by
        fin_cases x' <;> norm_num [MWG.SimultaneousMoveGames.fig8C1U₁]⟩
  · rcases hy with rfl | rfl | rfl
    · exact ⟨0, by simp, fun y' => by
        fin_cases y' <;> norm_num [MWG.SimultaneousMoveGames.fig8C1U₂]⟩
    · exact ⟨1, by simp, fun y' => by
        fin_cases y' <;> norm_num [MWG.SimultaneousMoveGames.fig8C1U₂]⟩
    · exact ⟨2, by simp, fun y' => by
        fin_cases y' <;> norm_num [MWG.SimultaneousMoveGames.fig8C1U₂]⟩

/-- The elimination in Figure 57.1: `b₄` (strictly dominated by `½b₁ + ½b₃`), then `a₄`
(strictly dominated by `a₂` once `b₄` is gone). -/
def exr563Chain : ℕ → (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 4 4 j)
  | 0 => sets2 Set.univ Set.univ
  | 1 => sets2 Set.univ {0, 1, 2}
  | _ => sets2 {0, 1, 2} {0, 1, 2}

/-- The chain of Figure 57.1 satisfies Definition 60.2. -/
theorem isIESDAChain_exr563Chain :
    IsIESDAChain MWG.SimultaneousMoveGames.bernheim 2 exr563Chain where
  start := Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  step := by
    intro t ht
    have h4 : ∀ x : Fin 4, x ∉ ({0, 1, 2} : Set (Fin 4)) → x = 3 := by
      intro x hx
      fin_cases x <;> simp_all
    interval_cases t
    · refine ⟨Fin.forall_fin_two.mpr ⟨le_rfl, Set.subset_univ _⟩,
        Fin.forall_fin_two.mpr ⟨fun x _ hx' => absurd (Set.mem_univ x) hx', fun y _ hy' => ?_⟩⟩
      -- `b₄` is strictly dominated by `½b₁ + ½b₃`
      obtain rfl := h4 y hy'
      have hX : exr563Chain 0 = fun _ => Set.univ := funext fun j => by fin_cases j <;> rfl
      rw [hX]
      exact (isStrictlyDominatedIn_univ _ _ _).mpr
        ((isStrictlyDominated_iff_mixedStrictlyDominated _ _ _).mpr
          ⟨_, MWG.SimultaneousMoveGames.isMixedStrategy_halfB13,
            MWG.SimultaneousMoveGames.example_8_C_1_dominance.1⟩)
    · refine ⟨Fin.forall_fin_two.mpr ⟨Set.subset_univ _, le_rfl⟩,
        Fin.forall_fin_two.mpr ⟨fun x _ hx' => ?_, fun y hy hy' => absurd hy hy'⟩⟩
      -- `a₄` is strictly dominated by `a₂` once `b₄` is removed
      obtain rfl := h4 x hx'
      refine isStrictlyDominatedIn_bimatrix_zero_pure _ _ _ _ (1 : Fin 4) trivial
        fun c hc => ?_
      rcases hc with rfl | rfl | rfl <;> norm_num [MWG.SimultaneousMoveGames.fig8C1U₁]
  terminal := isIESDATerminal_of_isRationalizingFamily exercise_56_3_family

/-- **Exercise 56.3** (O&R, p. 56). In the two-player game of Figure 57.1 (MWG's `bernheim`, the
same table: rows `a₁, …, a₄` and columns `b₁, …, b₄` are `0, …, 3`) the set of rationalizable
actions of player 1 is `{a₁, a₂, a₃}` and that of player 2 is `{b₁, b₂, b₃}`. -/
theorem exercise_56_3 :
    rationalizableSet MWG.SimultaneousMoveGames.bernheim 0 = ({0, 1, 2} : Set (Fin 4)) ∧
      rationalizableSet MWG.SimultaneousMoveGames.bernheim 1 = ({0, 1, 2} : Set (Fin 4)) := by
  have h : SurvivesIESDAFamily MWG.SimultaneousMoveGames.bernheim (exr563Chain 2) :=
    ⟨2, exr563Chain, isIESDAChain_exr563Chain, rfl⟩
  exact ⟨(proposition_61_2_family h 0).symm, (proposition_61_2_family h 1).symm⟩

/-- **Exercise 56.3** (O&R, p. 56), bridge to MWG Chapter 8: in Figure 57.1 an action is
rationalizable (Definition 55.1) iff its degenerate mixed strategy is rationalizable in MWG's
sense (Example 8.C.1, `example_8_C_1_rationalizable`, `example_8_C_1_not_rationalizable`). -/
theorem exercise_56_3_iff_mwg (x : Fin 4) :
    (x ∈ rationalizableSet MWG.SimultaneousMoveGames.bernheim 0 ↔
        MWG.SimultaneousMoveGames.Rationalizable MWG.SimultaneousMoveGames.bernheim 0
          (pureMixed x)) ∧
      (x ∈ rationalizableSet MWG.SimultaneousMoveGames.bernheim 1 ↔
        MWG.SimultaneousMoveGames.Rationalizable MWG.SimultaneousMoveGames.bernheim 1
          (pureMixed x)) := by
  rw [exercise_56_3.1, exercise_56_3.2]
  have h3 : (3 : Fin 4) ∉ ({0, 1, 2} : Set (Fin 4)) := by
    rintro (h | h | h) <;> exact absurd h (by decide)
  fin_cases x
  · exact ⟨iff_of_true (Or.inl rfl)
        (MWG.SimultaneousMoveGames.example_8_C_1_rationalizable 0).1,
      iff_of_true (Or.inl rfl) (MWG.SimultaneousMoveGames.example_8_C_1_rationalizable 0).2⟩
  · exact ⟨iff_of_true (Or.inr (Or.inl rfl))
        (MWG.SimultaneousMoveGames.example_8_C_1_rationalizable 1).1,
      iff_of_true (Or.inr (Or.inl rfl))
        (MWG.SimultaneousMoveGames.example_8_C_1_rationalizable 1).2⟩
  · exact ⟨iff_of_true (Or.inr (Or.inr rfl))
        (MWG.SimultaneousMoveGames.example_8_C_1_rationalizable 2).1,
      iff_of_true (Or.inr (Or.inr rfl))
        (MWG.SimultaneousMoveGames.example_8_C_1_rationalizable 2).2⟩
  · exact ⟨iff_of_false h3 MWG.SimultaneousMoveGames.example_8_C_1_not_rationalizable.2,
      iff_of_false h3 MWG.SimultaneousMoveGames.example_8_C_1_not_rationalizable.1⟩

/-! ### Exercise 56.5 (Guess the average) -/

/-- **Exercise 56.5** (O&R, p. 56), the hard half: in Guess the average (Exercise 35.1, O&R 02's
`gtaGame n K`, the action `k` announcing `k + 1`) with `n ≥ 2` players, no action other than
announcing `1` is rationalizable. Let `M` be the largest action in a family `(Zⱼ)` satisfying
Definition 55.1, played by player `i`, and suppose `M` announces at least `2`. Against every
profile in the support of `i`'s belief nobody announces more than `M`, so announcing one less is
weakly better, and strictly better where `M` wins (`gta_lower_gains`); as `M` is a best response,
`M` wins with probability `0`. But copying a suitable other player wins (`gta_copy_wins`), so some
action has a positive expected payoff, and `M` is not a best response. -/
theorem exercise_56_5_subset {n K : ℕ} (hn : 2 ≤ n) (hK : 0 < K) (i : Fin n) :
    rationalizableSet (OR.MixedCorrelatedEvolutionary.gtaGame n K) i ⊆ {⟨0, hK⟩} := by
  classical
  rintro x ⟨Z, hZ, hx⟩
  obtain ⟨p, hp, hpmax⟩ :=
    (Finset.univ.filter fun q : Fin n × Fin K => q.2 ∈ Z q.1).exists_max_image (fun q => (q.2 : ℕ))
      ⟨(i, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hmax : ∀ (k : Fin n) (z : Fin K), z ∈ Z k → (z : ℕ) ≤ p.2 := fun k z hz =>
    hpmax (k, z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
  have hp' : p.2 ∈ Z p.1 := (Finset.mem_filter.mp hp).2
  suffices hM : (p.2 : ℕ) = 0 by
    have := hmax i x hx
    exact Fin.ext (by simp only at *; omega)
  by_contra hM
  obtain ⟨j, y⟩ := p
  simp only at hM hp' hmax
  obtain ⟨μ, hμ, hbr⟩ := hZ j y hp'
  let m' : Fin K := ⟨(y : ℕ) - 1, by omega⟩
  -- the payoff of `j` against `a₋ⱼ`
  let u : OthersProfile (fun _ : Fin n => Fin K) j → Fin K → ℝ :=
    fun b z => OR.MixedCorrelatedEvolutionary.gtaPayoff j (combine b z)
  have hval : ∀ z, beliefValue (OR.MixedCorrelatedEvolutionary.gtaGame n K) j μ z =
      ∑ b, (μ b).toReal * u b z := fun z => beliefValue_eq_sum _ _ _ _
  have hlow : ∀ b ∈ μ.support, u b y ≤ u b m' ∧ (0 < u b y → u b y < u b m') := by
    intro b hb
    have hm : (combine b y j : ℕ) = (m' : ℕ) + 1 := by
      simp only [combine_self, m']
      omega
    have hle : ∀ k, (combine b y k : ℕ) ≤ combine b y j := by
      intro k
      rw [combine_self]
      by_cases hk : k = j
      · subst hk
        rw [combine_self]
      · rw [combine_of_ne _ _ hk]
        exact hmax k _ (hμ hb ⟨k, hk⟩)
    have h := OR.MixedCorrelatedEvolutionary.gta_lower_gains hn (combine b y) j m' hm hle
    simp only [update_combine] at h
    exact h
  -- `y` wins with probability `0`
  have hzero : ∀ b ∈ μ.support, u b y = 0 := by
    intro b hb
    by_contra hne
    have hpos : 0 < u b y :=
      lt_of_le_of_ne (OR.MixedCorrelatedEvolutionary.gtaPayoff_nonneg _ _) (Ne.symm hne)
    have hμb : 0 < (μ b).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hb) (μ.apply_ne_top b)
    have hlt : ∑ b, (μ b).toReal * u b y < ∑ b, (μ b).toReal * u b m' := by
      refine Finset.sum_lt_sum (fun b' _ => ?_) ⟨b, Finset.mem_univ _,
        mul_lt_mul_of_pos_left ((hlow b hb).2 hpos) hμb⟩
      by_cases hb' : b' ∈ μ.support
      · exact mul_le_mul_of_nonneg_left (hlow b' hb').1 ENNReal.toReal_nonneg
      · rw [PMF.mem_support_iff, not_not] at hb'
        simp [hb']
    have := hbr m'
    rw [hval, hval] at this
    exact absurd hlt (not_lt.mpr this)
  have hy0 : beliefValue (OR.MixedCorrelatedEvolutionary.gtaGame n K) j μ y = 0 := by
    rw [hval]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b ∈ μ.support
    · rw [hzero b hb, mul_zero]
    · rw [PMF.mem_support_iff, not_not] at hb
      simp [hb]
  -- copying a suitable opponent wins with positive probability
  obtain ⟨b₀, hb₀⟩ := μ.support_nonempty
  obtain ⟨k, -, hwin⟩ := OR.MixedCorrelatedEvolutionary.gta_copy_wins hn (combine b₀ y) j
  rw [update_combine] at hwin
  have hpos : 0 < u b₀ (combine b₀ y k) :=
    (OR.MixedCorrelatedEvolutionary.gtaPayoff_pos_iff _ _).mpr hwin
  have hμb₀ : 0 < (μ b₀).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hb₀) (μ.apply_ne_top b₀)
  have hgt : 0 < beliefValue (OR.MixedCorrelatedEvolutionary.gtaGame n K) j μ
      (combine b₀ y k) := by
    have hnn : ∀ b, 0 ≤ (μ b).toReal * u b (combine b₀ y k) := fun b =>
      mul_nonneg ENNReal.toReal_nonneg (OR.MixedCorrelatedEvolutionary.gtaPayoff_nonneg j _)
    rw [hval]
    exact (mul_pos hμb₀ hpos).trans_le
      (Finset.single_le_sum (f := fun b => (μ b).toReal * u b (combine b₀ y k))
        (fun b _ => hnn b) (Finset.mem_univ b₀))
  have := hbr (combine b₀ y k)
  rw [hy0] at this
  exact absurd hgt (not_lt.mpr this)

/-- **Exercise 56.5** (O&R, p. 56). In Guess the average (Exercise 35.1) with `n ≥ 2` players and
`K ≥ 1`, each player's unique rationalizable action is his equilibrium action, announcing `1`
(the action `0`): it is a Nash equilibrium action (`exercise_35_1_pure`, claim 4.1 (a)), and no
other action is rationalizable (`exercise_56_5_subset`). -/
theorem exercise_56_5 {n K : ℕ} (hn : 2 ≤ n) (hK : 0 < K) (i : Fin n) :
    rationalizableSet (OR.MixedCorrelatedEvolutionary.gtaGame n K) i = {⟨0, hK⟩} :=
  Set.Subset.antisymm (exercise_56_5_subset hn hK i) (Set.singleton_subset_iff.mpr
    (claim_4_1_a _ _ ((OR.MixedCorrelatedEvolutionary.exercise_35_1_pure hn hK _).mpr rfl) i))

/-- With one player, Guess the average gives the whole prize to the single player whatever she
announces, so every action is rationalizable. -/
theorem exercise_56_5_one_player {K : ℕ} (x : Fin K) :
    IsRationalizable (OR.MixedCorrelatedEvolutionary.gtaGame 1 K) 0 x := by
  have hpay : ∀ s : Fin 1 → Fin K, OR.MixedCorrelatedEvolutionary.gtaPayoff 0 s = 1 := fun s =>
    OR.MixedCorrelatedEvolutionary.gtaPayoff_eq_one fun j hj => absurd (Subsingleton.elim j 0) hj
  refine ⟨fun _ => Set.univ, isRationalizingFamily_of_pure fun j z _ => ?_, trivial⟩
  obtain rfl : j = 0 := Subsingleton.elim j 0
  exact ⟨fun _ => z, fun _ _ => trivial, fun y => (hpay _).trans_le (hpay _).ge⟩

/-- **Exercise 56.5** (O&R, p. 56), as printed for all `n`: false for `n = 1` (and `K = 2`), where
both actions are rationalizable. The exercise needs `n ≥ 2`, as Exercise 35.1 does. -/
theorem exercise_56_5_printed_false :
    ¬∀ (n K : ℕ) (hK : 0 < K) (i : Fin n),
      rationalizableSet (OR.MixedCorrelatedEvolutionary.gtaGame n K) i = {⟨0, hK⟩} := by
  intro h
  have h1 : (1 : Fin 2) ∈ rationalizableSet (OR.MixedCorrelatedEvolutionary.gtaGame 1 2) 0 :=
    exercise_56_5_one_player 1
  rw [h 1 2 (by norm_num) 0, Set.mem_singleton_iff] at h1
  exact absurd h1 (by decide)

/-! ### Figure 58.1: claims 4.1 (q)-(s) and 4.2 (i), (j) -/

/-- In Figure 58.1, the action `x` of player 1 (`U` or `D`) is a best response to the degenerate
belief on `(x', M2)` with `x'` the matching column (`(L, M2)` for `U`, `(R, M2)` for `D`). -/
theorem fig58_isBRToBelief_zero (x : fig58Actions 0) :
    IsBRToBelief fig58Game 0 (PMF.pure (others (fig58Prof x x 1) 0)) x := by
  have hrow : ∀ x y : Fin 2, fig58Table 1 y x ≤ fig58Table 1 x x := by
    intro x y
    fin_cases x <;> fin_cases y <;> norm_num [fig58Table]
  intro y
  rw [beliefValue_pure, beliefValue_pure, combine_others, combine_others]
  exact hrow x y

/-- In Figure 58.1, the action `x` of player 2 (`L` or `R`) is a best response to the degenerate
belief on `(x', M2)` with `x'` the matching row (`(U, M2)` for `L`, `(D, M2)` for `R`). -/
theorem fig58_isBRToBelief_one (x : fig58Actions 1) :
    IsBRToBelief fig58Game 1 (PMF.pure (others (fig58Prof x x 1) 1)) x := by
  have hcol : ∀ x y : Fin 2, fig58Table 1 x y ≤ fig58Table 1 x x := by
    intro x y
    fin_cases x <;> fin_cases y <;> norm_num [fig58Table]
  intro y
  rw [beliefValue_pure, beliefValue_pure, combine_others, combine_others]
  exact hcol x y

/-- **Claim** (O&R, §4.1, pp. 57-58). In the game of Figure 58.1, `U` is a best response to the
belief that assigns probability one to `(L, M2)` and `D` to `(R, M2)`; `L` and `R` are best
responses to beliefs on `(U, M2)` and `(D, M2)`; `M2` is a best response to the belief in which
players 1 and 2 play `(U, L)` and `(D, R)` with equal probabilities; hence, with `Z₁ = {U, D}`,
`Z₂ = {L, R}`, `Z₃ = {M2}`, Definition 55.1 holds and `M2` is rationalizable. -/
theorem claim_4_1_q :
    IsBRToBelief fig58Game 0 (PMF.pure (others (fig58Prof 0 0 1) 0)) (0 : Fin 2) ∧
      IsBRToBelief fig58Game 0 (PMF.pure (others (fig58Prof 1 1 1) 0)) (1 : Fin 2) ∧
      IsBRToBelief fig58Game 1 (PMF.pure (others (fig58Prof 0 0 1) 1)) (0 : Fin 2) ∧
      IsBRToBelief fig58Game 1 (PMF.pure (others (fig58Prof 1 1 1) 1)) (1 : Fin 2) ∧
      IsBRToBelief fig58Game 2 fig58CorrBelief (1 : Fin 4) ∧
      IsRationalizingFamily fig58Game fig58Z ∧ IsRationalizable fig58Game 2 (1 : Fin 4) := by
  refine ⟨fig58_isBRToBelief_zero (0 : Fin 2), fig58_isBRToBelief_zero (1 : Fin 2),
    fig58_isBRToBelief_one (0 : Fin 2), fig58_isBRToBelief_one (1 : Fin 2),
    fig58_isBRToBelief_corr, fun j => ?_, fig58_isRationalizable_M2⟩
  fin_cases j
  · exact fig58_br_zero
  · exact fig58_br_one
  · exact fig58_br_two

/-- **Claim** (O&R, §4.1, p. 58). `M2` is not a best response to any pair of independent mixed
strategies: the book's inequality `4pq + 4(1 - p)(1 - q) ≥ max {8pq, 8(1 - p)(1 - q), 3}` has no
solution `(p, q)` (the first two comparisons force `p + q = 1`, and then `8pq ≤ 2 < 3`); in the
game, `M2` is a best response to no product belief of player 3
(`fig58_not_isBRToBelief_of_isProductBelief`). -/
theorem claim_4_1_r :
    (∀ p q : ℝ, ¬max (8 * p * q) (max (8 * (1 - p) * (1 - q)) 3) ≤
      4 * p * q + 4 * (1 - p) * (1 - q)) ∧
      ∀ μ : Belief fig58Actions 2, IsProductBelief μ → ¬IsBRToBelief fig58Game 2 μ (1 : Fin 4) := by
  refine ⟨fun p q h => ?_, fig58_not_isBRToBelief_of_isProductBelief⟩
  rw [max_le_iff, max_le_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hq : q = 1 - p := by linarith
  subst hq
  nlinarith [sq_nonneg (2 * p - 1)]

/-- **Claim** (O&R, §4.1, p. 58). Hence `M2` is not rationalizable under the modified definition
in which each player's belief is a product of independent beliefs (claim 4.1 (p)). -/
theorem claim_4_1_s : ¬IsRationalizableIndep fig58Game 2 (1 : Fin 4) :=
  fig58_not_isRationalizableIndep_M2

/-- **Claim** (O&R, §4.2.2, p. 62). Lemma 60.1 fails for independent beliefs: in Figure 58.1 the
action `M2` is not strictly dominated (it is a best response to the correlated belief
`½(U, L) + ½(D, R)`), yet it is a best response to no product belief. -/
theorem claim_4_2_i :
    ¬IsStrictlyDominated fig58Game 2 (1 : Fin 4) ∧
      ∀ μ : Belief fig58Actions 2, IsProductBelief μ → ¬IsBRToBelief fig58Game 2 μ (1 : Fin 4) :=
  ⟨(lemma_60_1_exists_belief fig58Game 2 _).mp ⟨_, fig58_isBRToBelief_corr⟩,
    fig58_not_isBRToBelief_of_isProductBelief⟩

/-- In Figure 58.1 every action is a best response to some belief: `U`, `D`, `L`, `R` as in
claim 4.1 (q), `M1` to `(U, L)`, `M2` to `½(U, L) + ½(D, R)`, `M3` to `(D, R)` and `M4` to
`(U, R)`. So `Zⱼ = Aⱼ` satisfies Definition 55.1. -/
theorem fig58_isRationalizingFamily_univ :
    IsRationalizingFamily fig58Game fun _ => Set.univ := by
  have hpure : ∀ (u l : Fin 2) (x : fig58Actions 2),
      (∀ y : Fin 4, fig58Table y u l ≤ fig58Table x u l) →
      IsBRToBelief fig58Game 2 (PMF.pure (fig58Others u l)) x := by
    intro u l x h y
    rw [beliefValue_pure, beliefValue_pure, fig58Game_payoff_two, fig58Game_payoff_two]
    exact h y
  intro j x _
  fin_cases j
  · exact ⟨_, fun _ _ _ => trivial, fig58_isBRToBelief_zero x⟩
  · exact ⟨_, fun _ _ _ => trivial, fig58_isBRToBelief_one x⟩
  · change Fin 4 at x
    fin_cases x
    · exact ⟨_, fun _ _ _ => trivial, hpure 0 0 (0 : Fin 4) fun y => by
        fin_cases y <;> norm_num [fig58Table]⟩
    · exact ⟨_, fun _ _ _ => trivial, fig58_isBRToBelief_corr⟩
    · exact ⟨_, fun _ _ _ => trivial, hpure 1 1 (2 : Fin 4) fun y => by
        fin_cases y <;> norm_num [fig58Table]⟩
    · exact ⟨_, fun _ _ _ => trivial, hpure 0 1 (3 : Fin 4) fun y => by
        fin_cases y <;> norm_num [fig58Table]⟩

/-- In Figure 58.1 no action is strictly dominated, so iterated elimination of strictly dominated
actions eliminates nothing. -/
theorem fig58_isIESDATerminal_univ : IsIESDATerminal fig58Game fun _ => Set.univ :=
  isIESDATerminal_of_isRationalizingFamily fig58_isRationalizingFamily_univ

/-- **Claim** (O&R, §4.2.2, p. 62). The equivalence of iterated elimination of strictly dominated
actions and rationalizability (Proposition 61.2) fails for independent beliefs: in Figure 58.1
nothing is eliminated, so the whole set of outcomes survives and every action (in particular
`M2`) is rationalizable, yet `M2` is not rationalizable with independent beliefs. -/
theorem claim_4_2_j :
    SurvivesIESDA fig58Game Set.univ ∧ (∀ j, rationalizableSet fig58Game j = Set.univ) ∧
      ¬IsRationalizableIndep fig58Game 2 (1 : Fin 4) := by
  have hfam : SurvivesIESDAFamily fig58Game fun _ => Set.univ :=
    ⟨0, fun _ _ => Set.univ, ⟨fun _ => rfl, fun t ht => absurd ht (Nat.not_lt_zero t),
      fig58_isIESDATerminal_univ⟩, rfl⟩
  exact ⟨⟨_, Set.pi_univ _ |>.symm, hfam⟩, fun j => (proposition_61_2_family hfam j).symm,
    fig58_not_isRationalizableIndep_M2⟩

end OR.Rationalizability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Rationalizability in games with infinite action sets

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 4, §4.1 (pp. 56-57): Exercises 56.4
and 57.1, both two-player games in which each player chooses a point of the unit interval
(`UnitActions = [0, 1]`). Beliefs are this project's `Belief A i`, probability mass functions
on the other player's actions (countable support); the payoffs are bounded, so expected payoffs
are absolutely summable series.

* **Exercise 56.4** (Cournot duopoly, `cournot56`, `uᵢ(a₁, a₂) = aᵢ(1 − a₁ − a₂)`). Against a
  belief with mean `E` of the opponent's quantity the expected payoff is `x(1 − x) − xE`
  (`tsum_pmf_cournot`), whose unique maximiser on `[0, 1]` is `(1 − E)/2` (`cournot56_argmax`,
  `cournot56_br`). For a family `(Zⱼ)` satisfying Definition 55.1, let `M` and `m` be the
  supremum and infimum of `Z₁ ∪ Z₂`; then `M ≤ (1 − m)/2` and `m ≥ (1 − M)/2`, so `M = m = 1/3`.
  Hence each player's only rationalizable action is `1/3` (`exercise_56_4`), his unique Nash
  equilibrium action (`exercise_56_4_nash`).
* **Exercise 57.1** (location game `location57`, payoff `−|a₁ − a₂|`). (a) Every action is
  rationalizable (`exercise_57_1_a`); (b) the Nash equilibria are the profiles with `a₁ = a₂`
  (`exercise_57_1_b`). With the distance revealed, the modified Definition 55.1 is
  `IsDistRationalizingFamily`/`IsDistRationalizable`: sets `Zⱼ` of action–distance pairs, each
  `(aⱼ, d) ∈ Zⱼ` a best response to a belief whose support consists of actions `b ∈ {aⱼ − d,
  aⱼ + d}` with `(b, d)` in the opponent's set. (c) For `d > 0` no pair `(aᵢ, d)` is
  rationalizable (`exercise_57_1_c`): a best response to a belief on `{aⱼ − d, aⱼ + d}` must put
  positive probability on `aⱼ − d` (`location57_descent`), and iterating gives actions
  `aᵢ − nd ≥ 0` for every `n`; no compactness is used. (d) Every `(aᵢ, 0)` is rationalizable
  (`exercise_57_1_d`). The modified notion refines Definition 55.1
  (`isRationalizable_of_isDistRationalizable`).

Departures. The book's beliefs on `[0, 1]` are probability measures; we use probability mass
functions (the project's notion of belief). The support condition of Exercise 57.1 is printed
as `{aⱼ − d, aⱼ + d}` for a belief rationalizing `(aᵢ, d)`; it is read with the rationalized
action (`aⱼ` in the indexing of Definition 55.1), the opponent's pairs carrying the same `d`.
Read literally with `aⱼ` the opponent's action in the support, the condition is unsatisfiable
for `d > 0` (`exercise_57_1_literal_vacuous`).
-/

namespace OR.Rationalizability

open OR.StrategicGames MWG.NoncooperativeGames Function

/-! ### Tools: expectations under a probability mass function -/

/-- The probabilities of a probability mass function, as reals, sum to `1`. -/
theorem pmf_tsum_toReal {β : Type*} (ν : PMF β) : ∑' b, (ν b).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq fun b => ν.apply_ne_top b, ν.tsum_coe, ENNReal.toReal_one]

/-- The expectation of a bounded function under a probability mass function is summable. -/
theorem summable_pmf_toReal_mul {β : Type*} (ν : PMF β) (f : β → ℝ) (C : ℝ)
    (hf : ∀ b, |f b| ≤ C) : Summable fun b => (ν b).toReal * f b := by
  refine Summable.of_norm_bounded ((ENNReal.summable_toReal ν.tsum_coe_ne_top).mul_right C)
    fun b => ?_
  rw [Real.norm_eq_abs, abs_mul, ENNReal.abs_toReal]
  exact mul_le_mul_of_nonneg_left (hf b) ENNReal.toReal_nonneg

/-- The expectation of a function bounded below by `m` on the support is at least `m`. -/
theorem le_tsum_pmf {β : Type*} (ν : PMF β) (f : β → ℝ) (C : ℝ) (hf : ∀ b, |f b| ≤ C)
    (m : ℝ) (hm : ∀ b ∈ ν.support, m ≤ f b) : m ≤ ∑' b, (ν b).toReal * f b := by
  have hpt : ∀ b, (ν b).toReal * m ≤ (ν b).toReal * f b := by
    intro b
    by_cases hb : b ∈ ν.support
    · exact mul_le_mul_of_nonneg_left (hm b hb) ENNReal.toReal_nonneg
    · rw [PMF.mem_support_iff, not_not] at hb
      simp [hb]
  calc m = ∑' b, (ν b).toReal * m := by rw [tsum_mul_right, pmf_tsum_toReal, one_mul]
    _ ≤ _ := Summable.tsum_le_tsum hpt
        ((ENNReal.summable_toReal ν.tsum_coe_ne_top).mul_right m)
        (summable_pmf_toReal_mul ν f C hf)

/-- The expectation of a function bounded above by `M` on the support is at most `M`. -/
theorem tsum_pmf_le {β : Type*} (ν : PMF β) (f : β → ℝ) (C : ℝ) (hf : ∀ b, |f b| ≤ C)
    (M : ℝ) (hM : ∀ b ∈ ν.support, f b ≤ M) : ∑' b, (ν b).toReal * f b ≤ M := by
  have h := le_tsum_pmf ν (fun b => -f b) C (fun b => by rw [abs_neg]; exact hf b) (-M)
    fun b hb => neg_le_neg (hM b hb)
  simp_rw [mul_neg, tsum_neg] at h
  linarith

/-- The expectation of a function that is constant (`= r`) on the support is `r`. -/
theorem tsum_pmf_eq_of_support {β : Type*} (ν : PMF β) (f : β → ℝ) (r : ℝ)
    (hf : ∀ b ∈ ν.support, f b = r) : ∑' b, (ν b).toReal * f b = r := by
  have h : (fun b => (ν b).toReal * f b) = fun b => (ν b).toReal * r := by
    funext b
    by_cases hb : b ∈ ν.support
    · rw [hf b hb]
    · rw [PMF.mem_support_iff, not_not] at hb
      simp [hb]
  rw [h, tsum_mul_right, pmf_tsum_toReal, one_mul]

/-- The unit interval `[0, 1]`: the action set of each player in Exercises 56.4 and 57.1. -/
abbrev UnitActions : Type := Set.Icc (0 : ℝ) 1

/-- With two players, every player has an opponent. -/
theorem exists_ne_fin_two (j : Fin 2) : ∃ k : Fin 2, k ≠ j :=
  ⟨j + 1, by fin_cases j <;> decide⟩

/-! ### Exercise 56.4: Cournot duopoly (p. 56) -/

/-- The Cournot duopoly of **Exercise 56.4** (O&R, p. 56): `N = {1, 2}`, `Aᵢ = [0, 1]` and
`uᵢ(a₁, a₂) = aᵢ(1 − a₁ − a₂)`. -/
def cournot56 : NormalForm (Fin 2) fun _ => UnitActions :=
  payoffTable (fun x y => (x : ℝ) * (1 - x - y)) (fun x y => (y : ℝ) * (1 - x - y))

/-- The quantity `1/3`. -/
noncomputable def cournot56Third : UnitActions := ⟨1 / 3, by norm_num, by norm_num⟩

/-- The payoff of player `j` in the Cournot duopoly, in the `(a₋ⱼ, aⱼ)` notation, with `k` the
opponent: `y(1 − y − a_k)`. -/
theorem cournot56_payoff_combine (j : Fin 2)
    (b : OthersProfile (fun _ : Fin 2 => UnitActions) j) (y : UnitActions)
    (k : {k // k ≠ j}) : cournot56.payoff j (combine b y) = (y : ℝ) * (1 - y - b k) := by
  obtain ⟨k, hk⟩ := k
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · obtain rfl : k = 1 := by fin_cases k <;> simp_all
    rw [cournot56, payoffTable_payoff_combine_zero]
  · obtain rfl : k = 0 := by fin_cases k <;> simp_all
    rw [cournot56, payoffTable_payoff_combine_one]
    ring

/-- The expected Cournot payoff of the quantity `x` against a distribution of the opponent's
quantity `f` with mean `E`: `x(1 − x) − xE`. -/
theorem tsum_pmf_cournot {β : Type*} (ν : PMF β) (f : β → ℝ) (hf : ∀ b, |f b| ≤ 1) (x : ℝ) :
    ∑' b, (ν b).toReal * (x * (1 - x - f b)) =
      x * (1 - x) - x * ∑' b, (ν b).toReal * f b := by
  have h1 := ENNReal.summable_toReal ν.tsum_coe_ne_top
  have h2 := summable_pmf_toReal_mul ν f 1 hf
  have h : (fun b => (ν b).toReal * (x * (1 - x - f b))) =
      fun b => (ν b).toReal * (x * (1 - x)) - x * ((ν b).toReal * f b) := by
    funext b
    ring
  rw [h, (h1.mul_right _).tsum_sub (h2.mul_left _), tsum_mul_right, tsum_mul_left,
    pmf_tsum_toReal]
  ring

/-- Against a mean opponent quantity `E ∈ [0, 1]` the unique best quantity in `[0, 1]` is
`(1 − E)/2`. -/
theorem cournot56_argmax {x E : ℝ} (hE : E ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ y ∈ Set.Icc (0 : ℝ) 1, y * (1 - y) - y * E ≤ x * (1 - x) - x * E) :
    x = (1 - E) / 2 := by
  have h' := h ((1 - E) / 2) ⟨by linarith [hE.2], by linarith [hE.1]⟩
  have hsq : (x - (1 - E) / 2) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  have := (pow_eq_zero_iff two_ne_zero).mp hsq
  linarith

/-- In the Cournot duopoly, an action `x` of player `j` that is a best response to a belief `μ`
is `(1 − E)/2`, where `E` is the mean of the opponent's quantity under `μ`. -/
theorem cournot56_br {j : Fin 2} {μ : Belief (fun _ : Fin 2 => UnitActions) j} {x : UnitActions}
    (k : {k // k ≠ j}) (h : IsBRToBelief cournot56 j μ x) :
    (x : ℝ) = (1 - ∑' b, (μ b).toReal * (b k : ℝ)) / 2 := by
  have hb : ∀ b : OthersProfile (fun _ : Fin 2 => UnitActions) j, |((b k : UnitActions) : ℝ)| ≤ 1 :=
    fun b => abs_le.mpr ⟨by linarith [(b k).2.1], (b k).2.2⟩
  have hval : ∀ y : UnitActions, beliefValue cournot56 j μ y =
      (y : ℝ) * (1 - y) - y * ∑' b, (μ b).toReal * (b k : ℝ) := by
    intro y
    unfold beliefValue
    simp_rw [cournot56_payoff_combine j _ y k]
    exact tsum_pmf_cournot μ _ hb y
  refine cournot56_argmax ⟨le_tsum_pmf μ _ 1 hb 0 fun b _ => (b k).2.1,
    tsum_pmf_le μ _ 1 hb 1 fun b _ => (b k).2.2⟩ fun y hy => ?_
  have := h ⟨y, hy⟩
  rwa [hval, hval] at this

/-- **Exercise 56.4** (O&R, p. 56), Nash equilibrium: the unique Nash equilibrium of the
Cournot duopoly is `(1/3, 1/3)`. -/
theorem exercise_56_4_nash (x y : UnitActions) :
    (StrategicGame.ofPayoff cournot56).IsNashEquilibrium (prof2 x y) ↔
      x = cournot56Third ∧ y = cournot56Third := by
  rw [cournot56, isNashEquilibrium_payoffTable_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hx := cournot56_argmax y.2 fun z hz => by
      have := h1 ⟨z, hz⟩
      simp only at this
      linarith
    have hy := cournot56_argmax x.2 fun z hz => by
      have := h2 ⟨z, hz⟩
      simp only at this
      linarith
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · change (x : ℝ) = 1 / 3
      linarith
    · change (y : ℝ) = 1 / 3
      linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun x' => ?_, fun y' => ?_⟩
    · change (x' : ℝ) * (1 - x' - 1 / 3) ≤ 1 / 3 * (1 - 1 / 3 - 1 / 3)
      nlinarith [sq_nonneg ((x' : ℝ) - 1 / 3)]
    · change (y' : ℝ) * (1 - 1 / 3 - y') ≤ 1 / 3 * (1 - 1 / 3 - 1 / 3)
      nlinarith [sq_nonneg ((y' : ℝ) - 1 / 3)]

/-- **Exercise 56.4** (O&R, p. 56), the hard half: in the Cournot duopoly no quantity other than
`1/3` is rationalizable. For a family `(Zⱼ)` satisfying Definition 55.1, every `z ∈ Zⱼ` is
`(1 − E)/2` with `E` the mean of a belief supported in the opponent's set, so with `M` and `m`
the supremum and infimum of `Z₁ ∪ Z₂`: `(1 − M)/2 ≤ z ≤ (1 − m)/2`; hence `M ≤ (1 − m)/2`,
`m ≥ (1 − M)/2`, which force `m = M = 1/3`. -/
theorem exercise_56_4_subset (i : Fin 2) : rationalizableSet cournot56 i ⊆ {cournot56Third} := by
  rintro x ⟨Z, hZ, hx⟩
  let S : Set ℝ := {v | ∃ j, ∃ z ∈ Z j, (z : ℝ) = v}
  have hxS : (x : ℝ) ∈ S := ⟨i, x, hx, rfl⟩
  have hSne : S.Nonempty := ⟨x, hxS⟩
  have hbdd : BddAbove S := ⟨1, by rintro v ⟨j, z, -, rfl⟩; exact z.2.2⟩
  have hbdd' : BddBelow S := ⟨0, by rintro v ⟨j, z, -, rfl⟩; exact z.2.1⟩
  have key : ∀ v ∈ S, (1 - sSup S) / 2 ≤ v ∧ v ≤ (1 - sInf S) / 2 := by
    rintro v ⟨j, z, hz, rfl⟩
    obtain ⟨μ, hμ, hbr⟩ := hZ j z hz
    obtain ⟨k, hk⟩ := exists_ne_fin_two j
    have hb : ∀ b : OthersProfile (fun _ : Fin 2 => UnitActions) j,
        |((b ⟨k, hk⟩ : UnitActions) : ℝ)| ≤ 1 :=
      fun b => abs_le.mpr ⟨by linarith [(b ⟨k, hk⟩).2.1], (b ⟨k, hk⟩).2.2⟩
    have hin : ∀ b ∈ μ.support, ((b ⟨k, hk⟩ : UnitActions) : ℝ) ∈ S :=
      fun b hbs => ⟨k, b ⟨k, hk⟩, hμ hbs ⟨k, hk⟩, rfl⟩
    have hE1 := tsum_pmf_le μ _ 1 hb (sSup S) fun b hbs => le_csSup hbdd (hin b hbs)
    have hE2 := le_tsum_pmf μ _ 1 hb (sInf S) fun b hbs => csInf_le hbdd' (hin b hbs)
    have hz' := cournot56_br ⟨k, hk⟩ hbr
    constructor <;> linarith
  have hM : sSup S ≤ (1 - sInf S) / 2 := csSup_le hSne fun v hv => (key v hv).2
  have hm : (1 - sSup S) / 2 ≤ sInf S := le_csInf hSne fun v hv => (key v hv).1
  have h1 := csInf_le hbdd' hxS
  have h2 := le_csSup hbdd hxS
  refine Set.mem_singleton_iff.mpr (Subtype.ext ?_)
  change (x : ℝ) = 1 / 3
  linarith

/-- **Exercise 56.4** (O&R, p. 56). In the Cournot duopoly with `Aᵢ = [0, 1]` and
`uᵢ(a₁, a₂) = aᵢ(1 − a₁ − a₂)`, each player's only rationalizable action is his unique Nash
equilibrium action `1/3` (`exercise_56_4_nash`): `1/3` is rationalizable as a Nash equilibrium
action (claim 4.1 (a)), and nothing else is (`exercise_56_4_subset`). -/
theorem exercise_56_4 (i : Fin 2) : rationalizableSet cournot56 i = {cournot56Third} := by
  refine Set.Subset.antisymm (exercise_56_4_subset i) (Set.singleton_subset_iff.mpr ?_)
  have hNE := (exercise_56_4_nash cournot56Third cournot56Third).mpr ⟨rfl, rfl⟩
  have h := claim_4_1_a cournot56 _ hNE i
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · exact h
  · exact h

/-! ### Exercise 57.1: the location game (p. 57) -/

/-- The location game of **Exercise 57.1** (O&R, p. 57): two players choose locations
`a₁, a₂ ∈ [0, 1]` and each wishes to be as close as possible to the other, the payoff of each
being `−|a₁ − a₂|`. -/
def location57 : NormalForm (Fin 2) fun _ => UnitActions :=
  payoffTable (fun x y => -|(x : ℝ) - y|) (fun x y => -|(x : ℝ) - y|)

/-- The payoff of player `j` in the location game, in the `(a₋ⱼ, aⱼ)` notation, with `k` the
opponent: `−|y − a_k|`. -/
theorem location57_payoff_combine (j : Fin 2)
    (b : OthersProfile (fun _ : Fin 2 => UnitActions) j) (y : UnitActions)
    (k : {k // k ≠ j}) : location57.payoff j (combine b y) = -|(y : ℝ) - b k| := by
  obtain ⟨k, hk⟩ := k
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · obtain rfl : k = 1 := by fin_cases k <;> simp_all
    rw [location57, payoffTable_payoff_combine_zero]
  · obtain rfl : k = 0 := by fin_cases k <;> simp_all
    rw [location57, payoffTable_payoff_combine_one, abs_sub_comm]

/-- **Exercise 57.1 (a)** (O&R, p. 57). In the location game every action of each player is
rationalizable: each location is a best response to the belief that the opponent chooses the
same location (`Zⱼ = [0, 1]`). -/
theorem exercise_57_1_a (j : Fin 2) : rationalizableSet location57 j = Set.univ :=
  rationalizableSet_payoffTable_eq_univ _ _ (fun x => ⟨x, fun x' => by simp⟩)
    (fun y => ⟨y, fun y' => by simp⟩) j

/-- **Exercise 57.1 (b)** (O&R, p. 57). The set of Nash equilibria of the location game is
`{(a₁, a₂) : a₁ = a₂}`. -/
theorem exercise_57_1_b :
    {a | (StrategicGame.ofPayoff location57).IsNashEquilibrium a} = {a | a 0 = a 1} := by
  ext a
  obtain ⟨x, y, rfl⟩ : ∃ x y : UnitActions, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
  change (StrategicGame.ofPayoff location57).IsNashEquilibrium (prof2 x y) ↔ x = y
  rw [location57, isNashEquilibrium_payoffTable_iff]
  constructor
  · rintro ⟨h1, -⟩
    have h := h1 y
    simp only [sub_self, abs_zero, neg_zero, neg_nonneg] at h
    exact Subtype.ext (sub_eq_zero.mp (abs_nonpos_iff.mp h))
  · rintro rfl
    exact ⟨fun x' => by simp, fun y' => by simp⟩

/-- The modified Definition 55.1 of **Exercise 57.1 (c)** (O&R, p. 57), each player being
informed of the distance to his opponent: a family `(Zⱼ)` of sets of action–distance pairs
such that every `(aⱼ, d) ∈ Zⱼ` is a best response (in the location game) to a belief `μ` of
player `j` whose support consists of opponent's actions `b ∈ {aⱼ − d, aⱼ + d}` with `(b, d)` in
the opponent's set (the opponent observes the same distance). (The book prints the support
condition with the index of the opponent; see the module docstring.) -/
def IsDistRationalizingFamily (Z : Fin 2 → Set (UnitActions × ℝ)) : Prop :=
  ∀ j, ∀ p ∈ Z j, ∃ μ : Belief (fun _ : Fin 2 => UnitActions) j,
    IsBRToBelief location57 j μ p.1 ∧ ∀ b ∈ μ.support, ∀ k : {k // k ≠ j},
      ((b k : ℝ) = p.1 - p.2 ∨ (b k : ℝ) = p.1 + p.2) ∧ (b k, p.2) ∈ Z k

/-- **Exercise 57.1 (c)** (O&R, p. 57): the pair `(x, d)` of player `i` is rationalizable in the
modified sense of Definition 55.1 (distance revealed). -/
def IsDistRationalizable (i : Fin 2) (x : UnitActions) (d : ℝ) : Prop :=
  ∃ Z, IsDistRationalizingFamily Z ∧ (x, d) ∈ Z i

/-- The modified notion refines Definition 55.1: if `(x, d)` is rationalizable with the distance
revealed, then `x` is rationalizable in the location game. -/
theorem isRationalizable_of_isDistRationalizable {i : Fin 2} {x : UnitActions} {d : ℝ}
    (h : IsDistRationalizable i x d) : IsRationalizable location57 i x := by
  obtain ⟨Z, hZ, hx⟩ := h
  refine ⟨fun j => Prod.fst '' Z j, fun j a ha => ?_, ⟨(x, d), hx, rfl⟩⟩
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨μ, hbr, hsupp⟩ := hZ j p hp
  exact ⟨μ, fun b hb k => ⟨(b k, p.2), (hsupp b hb k).2, rfl⟩, hbr⟩

/-- The descent step of Exercise 57.1 (c): if `(x, d) ∈ Zⱼ` with `d > 0`, then `(x − d, d)` lies
in some `Zₖ`. Otherwise the rationalizing belief is concentrated on `x + d`, to which `x` (at
distance `d > 0`) is not a best response. -/
theorem location57_descent {Z : Fin 2 → Set (UnitActions × ℝ)} (hZ : IsDistRationalizingFamily Z)
    {j : Fin 2} {x : UnitActions} {d : ℝ} (hd : 0 < d) (hx : (x, d) ∈ Z j) :
    ∃ k : Fin 2, ∃ y : UnitActions, (y, d) ∈ Z k ∧ (y : ℝ) = x - d := by
  obtain ⟨μ, hbr, hsupp⟩ := hZ j (x, d) hx
  obtain ⟨k, hk⟩ := exists_ne_fin_two j
  by_cases hex : ∃ b ∈ μ.support, ((b ⟨k, hk⟩ : UnitActions) : ℝ) = x - d
  · obtain ⟨b, hb, hbv⟩ := hex
    exact ⟨k, b ⟨k, hk⟩, (hsupp b hb ⟨k, hk⟩).2, hbv⟩
  · have hall : ∀ b ∈ μ.support, ((b ⟨k, hk⟩ : UnitActions) : ℝ) = x + d := fun b hb =>
      (hsupp b hb ⟨k, hk⟩).1.resolve_left fun h => hex ⟨b, hb, h⟩
    have hval : ∀ y : UnitActions, beliefValue location57 j μ y = -|(y : ℝ) - (x + d)| := by
      intro y
      unfold beliefValue
      simp_rw [location57_payoff_combine j _ y ⟨k, hk⟩]
      exact tsum_pmf_eq_of_support μ _ _ fun b hb => by rw [hall b hb]
    obtain ⟨b₀, hb₀⟩ := μ.support_nonempty
    have h := hbr (b₀ ⟨k, hk⟩)
    rw [hval, hval, hall b₀ hb₀] at h
    simp only [sub_self, abs_zero, neg_zero, sub_add_cancel_left, abs_neg, abs_of_pos hd] at h
    linarith

/-- **Exercise 57.1 (c)** (O&R, p. 57). With the distance revealed, for no `d > 0` is there an
action `aᵢ` for which `(aᵢ, d)` is rationalizable in the modified sense. By the descent step
(`location57_descent`), `(aᵢ − n d, d)` belongs to some `Zₖ` for every `n`, so `aᵢ − n d ≥ 0`
for every `n`, which fails for `n > 1/d`. -/
theorem exercise_57_1_c (i : Fin 2) (x : UnitActions) {d : ℝ} (hd : 0 < d) :
    ¬IsDistRationalizable i x d := by
  rintro ⟨Z, hZ, hx⟩
  have hiter : ∀ n : ℕ, ∃ k : Fin 2, ∃ y : UnitActions, (y, d) ∈ Z k ∧ (y : ℝ) = x - n * d := by
    intro n
    induction n with
    | zero => exact ⟨i, x, hx, by simp⟩
    | succ n ih =>
      obtain ⟨k, y, hy, hyv⟩ := ih
      obtain ⟨k', y', hy', hy'v⟩ := location57_descent hZ hd hy
      exact ⟨k', y', hy', by rw [hy'v, hyv]; push_cast; ring⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
  obtain ⟨k, y, -, hyv⟩ := hiter n
  have hnd : 1 < n * d := by
    rw [div_lt_iff₀ hd] at hn
    exact hn
  linarith [y.2.1, x.2.2]

/-- **Exercise 57.1 (d)** (O&R, p. 57). With the distance revealed, `(aᵢ, 0)` is rationalizable
for every `aᵢ` (`Zⱼ = {(aᵢ, 0)}` for both players, with the belief that the opponent chooses
`aᵢ`). -/
theorem exercise_57_1_d (i : Fin 2) (x : UnitActions) : IsDistRationalizable i x 0 := by
  refine ⟨fun _ => {(x, 0)}, fun j p hp => ?_, rfl⟩
  obtain rfl : p = (x, 0) := hp
  obtain ⟨k, hk⟩ := exists_ne_fin_two j
  refine ⟨PMF.pure fun _ => x, fun y => ?_, fun b hb k' => ?_⟩
  · rw [beliefValue_pure, beliefValue_pure, location57_payoff_combine j _ _ ⟨k, hk⟩,
      location57_payoff_combine j _ _ ⟨k, hk⟩]
    simp
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hb
    subst hb
    exact ⟨Or.inl (sub_zero _).symm, rfl⟩

/-- The support condition of Exercise 57.1 as printed, `supp μ ⊆ {aⱼ − d, aⱼ + d}`, read
literally with `aⱼ` the opponent's action at the point of the support, cannot hold for any
belief when `d > 0`; so the printed index must refer to the rationalized action (the reading of
`IsDistRationalizingFamily`). -/
theorem exercise_57_1_literal_vacuous {j : Fin 2} (μ : Belief (fun _ : Fin 2 => UnitActions) j)
    {d : ℝ} (hd : 0 < d) :
    ¬∀ b ∈ μ.support, ∀ k : {k // k ≠ j}, (b k : ℝ) = b k - d ∨ (b k : ℝ) = b k + d := by
  intro h
  obtain ⟨b, hb⟩ := μ.support_nonempty
  obtain ⟨k, hk⟩ := exists_ne_fin_two j
  rcases h b hb ⟨k, hk⟩ with h' | h' <;> linarith

end OR.Rationalizability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Iterated elimination of weakly dominated actions

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 4, §4.3 (pp. 62-64).

* **The procedure** (claim 4.3 (d), p. 63). As Definition 60.2 with weak domination
  (Definition 62.1, in the current subgame: `IsWeaklyDominatedIn`) in place of strict
  domination: a stage `IsIEWDAStep N X Y`, the terminal condition `IsIEWDATerminal N X`, finite
  chains `IsIEWDAChain N T Xs` (`Xⱼ⁰ = Aⱼ`), surviving families `SurvivesIEWDAFamily` and
  surviving sets of outcomes `SurvivesIEWDA` (`claim_4_3_d` is the book-style list). In a finite
  game a surviving family exists: remove every weakly dominated action at each stage
  (`iewdaIter`) until nothing changes (`exists_survivesIEWDA`).
* **Tools.** An action weakly dominated by an action of the subgame is weakly dominated in it
  (`isWeaklyDominatedIn_of_pure`); an action that is at least as good as every action of the
  subgame against every `a₋ᵢ` of the subgame is not (`not_isWeaklyDominatedIn_of_forall_le`),
  nor is a unique best reply to some `a₋ᵢ` of the subgame
  (`not_isWeaklyDominatedIn_of_unique_best`). If every player has an action that is weakly
  dominant and the unique best reply to the others' dominant actions, the profile of these
  actions is the only outcome that survives (`survivesIEWDAFamily_iff_of_dominant`,
  `survivesIEWDA_iff_of_dominant`; used for Exercise 63.1).
* **Figure 63.1** (claim 4.3 (e)): the surviving set depends on the order of elimination.
  Eliminating `T` then `L` leaves `{M, B} × {R}` with payoffs `(2, 1)`; eliminating `B` then `R`
  leaves `{T, M} × {L}` with payoffs `(1, 1)` (`claim_4_3_e`).
* **Exercise 63.2.** Dominance solvability (`IsDominanceSolvable`: all players are indifferent
  among the outcomes surviving the procedure that removes all weakly dominated actions at each
  stage; it does not depend on the stopping stage, `isDominanceSolvable_iff`). The `2 × 2` game
  `ex632Game` is dominance solvable, but removing only `R` at the first stage leaves
  `{T, B} × {L}`, between whose outcomes player 2 is not indifferent (`exercise_63_2`).
* **Exercise 64.2** (`exercise_64_2`): in a finite game (nonempty action sets) a mixed strategy
  that is not weakly dominated (`IsMixedWeaklyDominated`) is a best response, among all mixed
  strategies, to a belief that gives positive probability to every `a₋ᵢ ∈ A₋ᵢ`. The proof uses
  Stiemke's alternative (MWG's `stiemke_alternative`) for the matrix
  `uᵢ(a₋ᵢ, aᵢ) - Uᵢ(a₋ᵢ, mᵢ)` with rows `aᵢ` and columns `a₋ᵢ` ("player `i` against `A₋ᵢ`"),
  which covers any number of players; the converse holds as well
  (`exercise_64_2_converse`, `exercise_64_2_iff`); for actions: `exercise_64_2_action`.
  Claim 4.3 (g) (p. 64) puts this next to Lemma 60.1 (`claim_4_3_g`).

Departures. Exercise 64.2 needs the other players' action sets to be nonempty (part of O&R's
definition of a strategic game): otherwise no belief exists while nothing is weakly dominated.
The book's hint (Exercise 36.3 on `P(ε)` and `ε → 0`) is replaced by Stiemke's alternative.
-/

namespace OR.Rationalizability

open OR.StrategicGames MWG.NoncooperativeGames Function

variable {ι : Type*} {A : ι → Type*}

/-! ### Claim 4.3 (d): iterated elimination of weakly dominated actions (p. 63) -/

/-- One stage of the procedure of **claim 4.3 (d)** (O&R, p. 63): `Yⱼ ⊆ Xⱼ` for every `j`, and
every action of player `j` in `Xⱼ \ Yⱼ` is weakly dominated in the game `⟨N, (Xᵢ), (uᵢ|X)⟩`. -/
def IsIEWDAStep [DecidableEq ι] (N : NormalForm ι A) (X Y : (j : ι) → Set (A j)) : Prop :=
  (∀ j, Y j ⊆ X j) ∧ ∀ j, ∀ x ∈ X j, x ∉ Y j → IsWeaklyDominatedIn N X j x

/-- The terminal condition of **claim 4.3 (d)** (O&R, p. 63): no action in `Xⱼ` is weakly
dominated in the game `⟨N, (Xᵢ), (uᵢ|X)⟩`. -/
def IsIEWDATerminal [DecidableEq ι] (N : NormalForm ι A) (X : (j : ι) → Set (A j)) : Prop :=
  ∀ j, ∀ x ∈ X j, ¬IsWeaklyDominatedIn N X j x

variable [DecidableEq ι] (N : NormalForm ι A) (T : ℕ) (Xs : ℕ → (j : ι) → Set (A j)) in
/-- **Claim** (O&R, §4.3, p. 63). A collection `((Xⱼᵗ)_{j ∈ N})_{t = 0}^T` as in Definition 60.2
with "weakly dominated" in place of "strictly dominated": `Xⱼ⁰ = Aⱼ`, each stage removes only
weakly dominated actions, and nothing in the last family is weakly dominated. -/
structure IsIEWDAChain : Prop where
  /-- `Xⱼ⁰ = Aⱼ`. -/
  start : ∀ j, Xs 0 j = Set.univ
  /-- `Xⱼᵗ⁺¹ ⊆ Xⱼᵗ`, and every action in `Xⱼᵗ \ Xⱼᵗ⁺¹` is weakly dominated in stage `t`. -/
  step : ∀ t < T, IsIEWDAStep N (Xs t) (Xs (t + 1))
  /-- No action in `Xⱼᵀ` is weakly dominated in the game `⟨N, (Xᵢᵀ), (uᵢᵀ)⟩`. -/
  terminal : IsIEWDATerminal N (Xs T)

/-- The family `(Xⱼ)` survives iterated elimination of weakly dominated actions: it is the last
family of a chain as in claim 4.3 (d). -/
def SurvivesIEWDAFamily [DecidableEq ι] (N : NormalForm ι A) (X : (j : ι) → Set (A j)) :
    Prop :=
  ∃ T Xs, IsIEWDAChain N T Xs ∧ Xs T = X

/-- **Claim** (O&R, §4.3, p. 63). The set `X ⊆ A` of outcomes *survives iterated elimination of
weakly dominated actions* if `X = ×ⱼ Xⱼ` for a family `(Xⱼ)` that survives. -/
def SurvivesIEWDA [DecidableEq ι] (N : NormalForm ι A) (X : Set (Profile A)) : Prop :=
  ∃ Y : (j : ι) → Set (A j), X = Set.univ.pi Y ∧ SurvivesIEWDAFamily N Y

/-- **Claim** (O&R, §4.3, p. 63), as stated: the procedure analogous to Definition 60.2 with
weakly dominated actions. `X` survives iff `X = ×ⱼ Xⱼ` and there are sets `Xⱼᵗ`
(`t = 0, …, T`) with `Xⱼ⁰ = Aⱼ`, `Xⱼᵀ = Xⱼ`, `Xⱼᵗ⁺¹ ⊆ Xⱼᵗ`, every action in `Xⱼᵗ \ Xⱼᵗ⁺¹` weakly
dominated in `⟨N, (Xᵢᵗ), (uᵢᵗ)⟩` (Definition 62.1), and no action in `Xⱼᵀ` weakly dominated in
`⟨N, (Xᵢᵀ), (uᵢᵀ)⟩`. -/
theorem claim_4_3_d [DecidableEq ι] (N : NormalForm ι A) (X : Set (Profile A)) :
    SurvivesIEWDA N X ↔ ∃ Y : (j : ι) → Set (A j), X = Set.univ.pi Y ∧
      ∃ (T : ℕ) (Xs : ℕ → (j : ι) → Set (A j)), ∀ j, (Xs 0 j = Set.univ ∧ Xs T j = Y j) ∧
        (∀ t < T, Xs (t + 1) j ⊆ Xs t j) ∧
        (∀ t < T, ∀ x ∈ Xs t j \ Xs (t + 1) j, IsWeaklyDominatedIn N (Xs t) j x) ∧
        ∀ x ∈ Xs T j, ¬IsWeaklyDominatedIn N (Xs T) j x := by
  constructor
  · rintro ⟨Y, rfl, T, Xs, h, rfl⟩
    exact ⟨_, rfl, T, Xs, fun j => ⟨⟨h.start j, rfl⟩, fun t ht => (h.step t ht).1 j,
      fun t ht x hx => (h.step t ht).2 j x hx.1 hx.2, h.terminal j⟩⟩
  · rintro ⟨Y, rfl, T, Xs, h⟩
    exact ⟨Y, rfl, T, Xs, ⟨fun j => (h j).1.1, fun t ht => ⟨fun j => (h j).2.1 t ht,
      fun j x hx hx' => (h j).2.2.1 t ht x ⟨hx, hx'⟩⟩, fun j => (h j).2.2.2⟩,
      funext fun j => (h j).1.2⟩

/-- Along a chain the sets shrink: `Xⱼᵗ ⊆ Xⱼˢ` for `s ≤ t ≤ T`. -/
theorem IsIEWDAChain.subset [DecidableEq ι] {N : NormalForm ι A} {T : ℕ}
    {Xs : ℕ → (j : ι) → Set (A j)} (h : IsIEWDAChain N T Xs) {s t : ℕ} (hst : s ≤ t)
    (htT : t ≤ T) (j : ι) : Xs t j ⊆ Xs s j := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact ((h.step t (by omega)).1 j).trans (ih (by omega))

/-! ### Removing all weakly dominated actions at each stage -/

/-- The stage that removes every action that is weakly dominated in the current game. -/
def iewdaFullStep [DecidableEq ι] (N : NormalForm ι A) (X : (j : ι) → Set (A j)) :
    (j : ι) → Set (A j) :=
  fun j => {x | x ∈ X j ∧ ¬IsWeaklyDominatedIn N X j x}

/-- The procedure of Exercise 63.2: `Xⱼ⁰ = Aⱼ`, and each stage removes all weakly dominated
actions of every player. -/
def iewdaIter [DecidableEq ι] (N : NormalForm ι A) : ℕ → (j : ι) → Set (A j)
  | 0 => fun _ => Set.univ
  | t + 1 => iewdaFullStep N (iewdaIter N t)

/-- Removing all weakly dominated actions is a stage of the procedure. -/
theorem isIEWDAStep_iewdaFullStep [DecidableEq ι] (N : NormalForm ι A)
    (X : (j : ι) → Set (A j)) : IsIEWDAStep N X (iewdaFullStep N X) :=
  ⟨fun _ _ hx => hx.1, fun _ _ hx hn => by_contra fun hd => hn ⟨hx, hd⟩⟩

/-- A terminal family is not changed by the full stage. -/
theorem iewdaFullStep_eq_self [DecidableEq ι] {N : NormalForm ι A} {X : (j : ι) → Set (A j)}
    (h : IsIEWDATerminal N X) : iewdaFullStep N X = X :=
  funext fun j => Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, h j x hx⟩⟩

/-- The family reached by the full procedure is terminal when the next stage changes
nothing. -/
theorem isIEWDATerminal_of_succ_eq [DecidableEq ι] {N : NormalForm ι A} {T : ℕ}
    (hT : iewdaIter N (T + 1) = iewdaIter N T) : IsIEWDATerminal N (iewdaIter N T) := by
  intro j x hx hd
  have hx' : x ∈ iewdaIter N (T + 1) j := by rw [hT]; exact hx
  exact hx'.2 hd

/-- When the full procedure stops at stage `T`, its stages form a chain of claim 4.3 (d). -/
theorem isIEWDAChain_iewdaIter [DecidableEq ι] {N : NormalForm ι A} {T : ℕ}
    (hT : iewdaIter N (T + 1) = iewdaIter N T) : IsIEWDAChain N T (iewdaIter N) where
  start _ := rfl
  step t _ := isIEWDAStep_iewdaFullStep N (iewdaIter N t)
  terminal := isIEWDATerminal_of_succ_eq hT

/-- Once the full procedure stops, it stays put. -/
theorem iewdaIter_add_of_succ_eq [DecidableEq ι] {N : NormalForm ι A} {T : ℕ}
    (hT : iewdaIter N (T + 1) = iewdaIter N T) (s : ℕ) : iewdaIter N (T + s) = iewdaIter N T := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [← Nat.add_assoc, iewdaIter, ih]
    exact iewdaFullStep_eq_self (isIEWDATerminal_of_succ_eq hT)

/-- The stopping family of the full procedure does not depend on the stopping stage. -/
theorem iewdaIter_eq_of_succ_eq [DecidableEq ι] {N : NormalForm ι A} {T T' : ℕ}
    (hT : iewdaIter N (T + 1) = iewdaIter N T) (hT' : iewdaIter N (T' + 1) = iewdaIter N T') :
    iewdaIter N T = iewdaIter N T' := by
  rcases le_total T T' with h | h
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (iewdaIter_add_of_succ_eq hT s).symm
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    exact iewdaIter_add_of_succ_eq hT' s

/-- In a finite game the full procedure stops: some stage removes nothing. -/
theorem exists_iewdaIter_succ_eq [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    (N : NormalForm ι A) : ∃ T, iewdaIter N (T + 1) = iewdaIter N T := by
  have hanti : Antitone (iewdaIter N) :=
    antitone_nat_of_succ_le fun t j => (isIEWDAStep_iewdaFullStep N (iewdaIter N t)).1 j
  obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite (iewdaIter N)
  rcases Nat.lt_or_gt_of_ne hmn with h | h
  · refine ⟨m, le_antisymm (hanti (Nat.le_succ m)) ?_⟩
    rw [heq]
    exact hanti h
  · refine ⟨n, le_antisymm (hanti (Nat.le_succ n)) ?_⟩
    rw [← heq]
    exact hanti h

/-- **Claim** (O&R, §4.3, p. 63). In a finite game a family, and a set of outcomes, that survive
iterated elimination of weakly dominated actions exist (the full procedure stops at one). -/
theorem exists_survivesIEWDA [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    (N : NormalForm ι A) : (∃ X, SurvivesIEWDAFamily N X) ∧ ∃ X, SurvivesIEWDA N X := by
  obtain ⟨T, hT⟩ := exists_iewdaIter_succ_eq N
  exact ⟨⟨_, T, _, isIEWDAChain_iewdaIter hT, rfl⟩,
    ⟨_, _, rfl, T, _, isIEWDAChain_iewdaIter hT, rfl⟩⟩

/-! ### Tools for weak domination in a subgame -/

/-- An action weakly dominated by an action `yᵢ ∈ Xᵢ` of the subgame (against the others'
actions in `X₋ᵢ`) is weakly dominated in the subgame. -/
theorem isWeaklyDominatedIn_of_pure [DecidableEq ι] (N : NormalForm ι A)
    {X : (j : ι) → Set (A j)} {i : ι} {x y : A i} (hy : y ∈ X i)
    (hle : ∀ b ∈ othersSet X i, N.payoff i (combine b x) ≤ N.payoff i (combine b y))
    (hlt : ∃ b ∈ othersSet X i, N.payoff i (combine b x) < N.payoff i (combine b y)) :
    IsWeaklyDominatedIn N X i x := by
  obtain ⟨b, hb, h⟩ := hlt
  refine ⟨PMF.pure y, fun z hz => ?_, fun b' hb' => ?_, b, hb, ?_⟩
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hy
  · rw [mixedValue_pure]
    exact hle b' hb'
  · rw [mixedValue_pure]
    exact h

/-- The probabilities of a mixed strategy on a finite set sum to one. -/
theorem sum_toReal_pmf {T : Type*} [Fintype T] (α : PMF T) : ∑ y, (α y).toReal = 1 :=
  (isMixedStrategy_pmfToVec α).2

/-- A mixed strategy supported on `S` against `a₋ᵢ` yields at most a bound `v` on the payoffs of
the actions of `S` against `a₋ᵢ`. -/
theorem mixedValue_le_of_support [DecidableEq ι] (N : NormalForm ι A) {i : ι}
    [Finite (A i)] {α : PMF (A i)} {S : Set (A i)} (hα : α.support ⊆ S)
    (b : OthersProfile A i) {v : ℝ} (h : ∀ y ∈ S, N.payoff i (combine b y) ≤ v) :
    mixedValue N i α b ≤ v := by
  have := Fintype.ofFinite (A i)
  rw [mixedValue_eq_sum]
  calc ∑ y, (α y).toReal * N.payoff i (combine b y) ≤ ∑ y, (α y).toReal * v :=
        Finset.sum_le_sum fun y _ => by
          by_cases hy : α y = 0
          · simp [hy]
          · exact mul_le_mul_of_nonneg_left (h y (hα ((PMF.mem_support_iff _ _).mpr hy)))
              ENNReal.toReal_nonneg
    _ = v := by rw [← Finset.sum_mul, sum_toReal_pmf, one_mul]

/-- An action that is at least as good as every action of the subgame against every `a₋ᵢ` of
the subgame is not weakly dominated in the subgame. -/
theorem not_isWeaklyDominatedIn_of_forall_le [DecidableEq ι] (N : NormalForm ι A)
    {X : (j : ι) → Set (A j)} {i : ι} [Finite (A i)] {x : A i}
    (h : ∀ b ∈ othersSet X i, ∀ y ∈ X i, N.payoff i (combine b y) ≤ N.payoff i (combine b x)) :
    ¬IsWeaklyDominatedIn N X i x := by
  rintro ⟨α, hα, -, b, hb, hlt⟩
  exact absurd hlt (not_lt.mpr (mixedValue_le_of_support N hα b (h b hb)))

/-- An action `xᵢ ∈ Xᵢ` that is the unique best reply, among the actions of `Xᵢ`, to some
`a₋ᵢ ∈ X₋ᵢ` is not weakly dominated in the subgame: a mixed strategy that is at least as good
against `a₋ᵢ` must be the degenerate `xᵢ`. -/
theorem not_isWeaklyDominatedIn_of_unique_best [DecidableEq ι] (N : NormalForm ι A)
    {X : (j : ι) → Set (A j)} {i : ι} [Finite (A i)] {x : A i} {b : OthersProfile A i}
    (hb : b ∈ othersSet X i)
    (h : ∀ y ∈ X i, y ≠ x → N.payoff i (combine b y) < N.payoff i (combine b x)) :
    ¬IsWeaklyDominatedIn N X i x := by
  rintro ⟨α, hα, hle, b', -, hlt⟩
  have := Fintype.ofFinite (A i)
  have hzero : ∀ y, y ≠ x → (α y).toReal = 0 := by
    intro y₀ hy₀x
    by_contra hy₀
    have hy₀S : y₀ ∈ X i := hα ((PMF.mem_support_iff _ _).mpr fun h0 => hy₀ (by simp [h0]))
    have key := hle b hb
    rw [mixedValue_eq_sum] at key
    have hlt' : ∑ y, (α y).toReal * N.payoff i (combine b y) <
        ∑ y, (α y).toReal * N.payoff i (combine b x) := by
      refine Finset.sum_lt_sum (fun y _ => ?_) ⟨y₀, Finset.mem_univ _,
        mul_lt_mul_of_pos_left (h y₀ hy₀S hy₀x)
          (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hy₀))⟩
      by_cases hy : α y = 0
      · simp [hy]
      · by_cases hyx : y = x
        · rw [hyx]
        · exact mul_le_mul_of_nonneg_left
            (h y (hα ((PMF.mem_support_iff _ _).mpr hy)) hyx).le ENNReal.toReal_nonneg
    rw [← Finset.sum_mul, sum_toReal_pmf, one_mul] at hlt'
    linarith
  have hx1 : (α x).toReal = 1 := by
    have hs := sum_toReal_pmf α
    rwa [Finset.sum_eq_single x (fun y _ hy => hzero y hy) (by simp)] at hs
  rw [mixedValue_eq_sum, Finset.sum_eq_single x (fun y _ hy => by rw [hzero y hy, zero_mul])
    (by simp), hx1, one_mul] at hlt
  exact lt_irrefl _ hlt

/-- A family of singletons `({aⱼ})` is terminal for iterated elimination of weakly dominated
actions. -/
theorem isIEWDATerminal_singleton [DecidableEq ι] [∀ j, Finite (A j)] (N : NormalForm ι A)
    (a : Profile A) : IsIEWDATerminal N fun j => {a j} := by
  intro j x hx
  refine not_isWeaklyDominatedIn_of_forall_le N fun b _ y hy => ?_
  rw [Set.mem_singleton_iff.mp hy, Set.mem_singleton_iff.mp hx]

/-- The two-stage chain `A`, then `({aⱼ})`. -/
def dominantChain (a : Profile A) : ℕ → (j : ι) → Set (A j)
  | 0 => fun _ => Set.univ
  | _ => fun j => {a j}

/-- If every player `i` has an action `aᵢ` that is weakly dominant (at least as good as every
action against every `a₋ᵢ`) and the unique best reply to `a₋ᵢ`, then `({aⱼ})` is the only
family that survives iterated elimination of weakly dominated actions, whatever the order of
elimination: `aⱼ` is never weakly dominated, and in the last family every other action is
weakly dominated by `aⱼ`. -/
theorem survivesIEWDAFamily_iff_of_dominant [DecidableEq ι] [∀ j, Finite (A j)]
    (N : NormalForm ι A) (a : Profile A)
    (hdom : ∀ i (b : OthersProfile A i) (y : A i),
      N.payoff i (combine b y) ≤ N.payoff i (combine b (a i)))
    (hstrict : ∀ i (y : A i), y ≠ a i →
      N.payoff i (combine (others a i) y) < N.payoff i (combine (others a i) (a i)))
    (X : (j : ι) → Set (A j)) : SurvivesIEWDAFamily N X ↔ X = fun j => {a j} := by
  constructor
  · rintro ⟨T, Xs, h, rfl⟩
    have hmem : ∀ t ≤ T, ∀ j, a j ∈ Xs t j := by
      intro t
      induction t with
      | zero =>
        intro _ j
        rw [h.start j]
        exact Set.mem_univ _
      | succ t ih =>
        intro ht j
        by_contra hn
        exact not_isWeaklyDominatedIn_of_forall_le N (fun b _ y _ => hdom j b y)
          ((h.step t (by omega)).2 j (a j) (ih (by omega) j) hn)
    funext j
    refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · by_contra hxa
      exact h.terminal j x hx (isWeaklyDominatedIn_of_pure N (hmem T le_rfl j)
        (fun b _ => hdom j b x) ⟨others a j, fun k => hmem T le_rfl k, hstrict j x hxa⟩)
    · rw [Set.mem_singleton_iff.mp hx]
      exact hmem T le_rfl j
  · rintro rfl
    refine ⟨1, dominantChain a, ⟨fun _ => rfl, fun t ht => ?_, ?_⟩, rfl⟩
    · obtain rfl : t = 0 := by omega
      refine ⟨fun _ => Set.subset_univ _, fun j x _ hx => ?_⟩
      exact isWeaklyDominatedIn_of_pure N (Set.mem_univ (a j)) (fun b _ => hdom j b x)
        ⟨others a j, fun _ => Set.mem_univ _, hstrict j x hx⟩
    · exact isIEWDATerminal_singleton N a

/-- Set form of `survivesIEWDAFamily_iff_of_dominant`: `{a}` is the only set of outcomes that
survives iterated elimination of weakly dominated actions. -/
theorem survivesIEWDA_iff_of_dominant [DecidableEq ι] [∀ j, Finite (A j)]
    (N : NormalForm ι A) (a : Profile A)
    (hdom : ∀ i (b : OthersProfile A i) (y : A i),
      N.payoff i (combine b y) ≤ N.payoff i (combine b (a i)))
    (hstrict : ∀ i (y : A i), y ≠ a i →
      N.payoff i (combine (others a i) y) < N.payoff i (combine (others a i) (a i)))
    (X : Set (Profile A)) : SurvivesIEWDA N X ↔ X = {a} := by
  constructor
  · rintro ⟨Y, rfl, hY⟩
    rw [(survivesIEWDAFamily_iff_of_dominant N a hdom hstrict Y).mp hY, Set.univ_pi_singleton]
  · rintro rfl
    exact ⟨fun j => {a j}, Set.univ_pi_singleton a |>.symm,
      (survivesIEWDAFamily_iff_of_dominant N a hdom hstrict _).mpr rfl⟩

/-! ### Two-player tables -/

/-- In a two-player table, the others' action vector of player 1 whose column is `c`. -/
theorem others_pp_mem_zero {m n : ℕ}
    (X : (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 m n j)) (r : Fin m) (c : Fin n)
    (hc : c ∈ X 1) : others (MWG.SimultaneousMoveGames.pp r c) 0 ∈ othersSet X 0 := by
  rintro ⟨k, hk⟩
  obtain rfl : k = 1 := by fin_cases k <;> simp_all
  exact hc

/-- In a two-player table, the others' action vector of player 2 whose row is `r`. -/
theorem others_pp_mem_one {m n : ℕ}
    (X : (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 m n j)) (r : Fin m) (c : Fin n)
    (hr : r ∈ X 0) : others (MWG.SimultaneousMoveGames.pp r c) 1 ∈ othersSet X 1 := by
  rintro ⟨k, hk⟩
  obtain rfl : k = 0 := by fin_cases k <;> simp_all
  exact hr

/-- In a two-player table, player 1's action `x` is weakly dominated in the subgame `(Xⱼ)` by
`x' ∈ X₁` if `x'` is at least as good against every column of `X₂` and better against the
column `c ∈ X₂`. -/
theorem isWeaklyDominatedIn_bimatrix_zero {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ)
    (X : (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 m n j))
    (x x' : MWG.SimultaneousMoveGames.S2 m n 0) (hx' : x' ∈ X 0)
    (hle : ∀ c : Fin n, c ∈ X 1 → u₁ x c ≤ u₁ x' c) (r : Fin m) (c : Fin n) (hc : c ∈ X 1)
    (hlt : u₁ x c < u₁ x' c) :
    IsWeaklyDominatedIn (MWG.SimultaneousMoveGames.bimatrix u₁ u₂) X 0 x := by
  refine isWeaklyDominatedIn_of_pure _ hx' (fun b hb => ?_)
    ⟨_, others_pp_mem_zero X r c hc, ?_⟩
  · rw [bimatrix_payoff_combine_zero, bimatrix_payoff_combine_zero]
    exact hle _ (hb ⟨1, by decide⟩)
  · rw [bimatrix_payoff_combine_zero, bimatrix_payoff_combine_zero]
    exact hlt

/-- In a two-player table, player 2's action `y` is weakly dominated in the subgame `(Xⱼ)` by
`y' ∈ X₂` if `y'` is at least as good against every row of `X₁` and better against the row
`r ∈ X₁`. -/
theorem isWeaklyDominatedIn_bimatrix_one {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ)
    (X : (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 m n j))
    (y y' : MWG.SimultaneousMoveGames.S2 m n 1) (hy' : y' ∈ X 1)
    (hle : ∀ r : Fin m, r ∈ X 0 → u₂ r y ≤ u₂ r y') (r : Fin m) (c : Fin n) (hr : r ∈ X 0)
    (hlt : u₂ r y < u₂ r y') :
    IsWeaklyDominatedIn (MWG.SimultaneousMoveGames.bimatrix u₁ u₂) X 1 y := by
  refine isWeaklyDominatedIn_of_pure _ hy' (fun b hb => ?_)
    ⟨_, others_pp_mem_one X r c hr, ?_⟩
  · rw [bimatrix_payoff_combine_one, bimatrix_payoff_combine_one]
    exact hle _ (hb ⟨0, by decide⟩)
  · rw [bimatrix_payoff_combine_one, bimatrix_payoff_combine_one]
    exact hlt

/-- In a two-player table, player 1's action `x` is not weakly dominated in the subgame `(Xⱼ)`
if it is at least as good as every row of `X₁` against every column of `X₂`. -/
theorem not_isWeaklyDominatedIn_bimatrix_zero {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ)
    (X : (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 m n j))
    (x : MWG.SimultaneousMoveGames.S2 m n 0)
    (h : ∀ c : Fin n, c ∈ X 1 → ∀ y : Fin m, y ∈ X 0 → u₁ y c ≤ u₁ x c) :
    ¬IsWeaklyDominatedIn (MWG.SimultaneousMoveGames.bimatrix u₁ u₂) X 0 x :=
  not_isWeaklyDominatedIn_of_forall_le _ fun b hb y hy => by
    rw [bimatrix_payoff_combine_zero, bimatrix_payoff_combine_zero]
    exact h _ (hb ⟨1, by decide⟩) y hy

/-- In a two-player table, player 2's action `y` is not weakly dominated in the subgame `(Xⱼ)`
if it is at least as good as every column of `X₂` against every row of `X₁`. -/
theorem not_isWeaklyDominatedIn_bimatrix_one {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ)
    (X : (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 m n j))
    (y : MWG.SimultaneousMoveGames.S2 m n 1)
    (h : ∀ r : Fin m, r ∈ X 0 → ∀ z : Fin n, z ∈ X 1 → u₂ r z ≤ u₂ r y) :
    ¬IsWeaklyDominatedIn (MWG.SimultaneousMoveGames.bimatrix u₁ u₂) X 1 y :=
  not_isWeaklyDominatedIn_of_forall_le _ fun b hb z hz => by
    rw [bimatrix_payoff_combine_one, bimatrix_payoff_combine_one]
    exact h _ (hb ⟨0, by decide⟩) z hz

/-- In a two-player table, player 1's action `x` is not weakly dominated in the subgame `(Xⱼ)`
if it is the unique best row of `X₁` against the column `c ∈ X₂`. -/
theorem not_isWeaklyDominatedIn_bimatrix_zero_unique {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ)
    (X : (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 m n j))
    (x : MWG.SimultaneousMoveGames.S2 m n 0) (r : Fin m) (c : Fin n) (hc : c ∈ X 1)
    (h : ∀ y : Fin m, y ∈ X 0 → y ≠ x → u₁ y c < u₁ x c) :
    ¬IsWeaklyDominatedIn (MWG.SimultaneousMoveGames.bimatrix u₁ u₂) X 0 x :=
  not_isWeaklyDominatedIn_of_unique_best _ (others_pp_mem_zero X r c hc) fun y hy hyx => by
    rw [bimatrix_payoff_combine_zero, bimatrix_payoff_combine_zero]
    exact h y hy hyx

/-- In a two-player table, player 2's action `y` is not weakly dominated in the subgame `(Xⱼ)`
if it is the unique best column of `X₂` against the row `r ∈ X₁`. -/
theorem not_isWeaklyDominatedIn_bimatrix_one_unique {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ)
    (X : (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 m n j))
    (y : MWG.SimultaneousMoveGames.S2 m n 1) (r : Fin m) (c : Fin n) (hr : r ∈ X 0)
    (h : ∀ z : Fin n, z ∈ X 1 → z ≠ y → u₂ r z < u₂ r y) :
    ¬IsWeaklyDominatedIn (MWG.SimultaneousMoveGames.bimatrix u₁ u₂) X 1 y :=
  not_isWeaklyDominatedIn_of_unique_best _ (others_pp_mem_one X r c hr) fun z hz hzy => by
    rw [bimatrix_payoff_combine_one, bimatrix_payoff_combine_one]
    exact h z hz hzy

/-- A family `(P, Q)` of singletons of a two-player table is a family of singletons. -/
theorem sets2_singleton {m n : ℕ} (r : Fin m) (c : Fin n) :
    sets2 {r} {c} = fun j => {MWG.SimultaneousMoveGames.pp r c j} := by
  funext j
  fin_cases j <;> rfl

/-! ### Claim 4.3 (e): Figure 63.1 (p. 63) -/

/-- Player 1's payoffs in Figure 63.1 (rows `T, M, B` = `0, 1, 2`; columns `L, R` = `0, 1`). -/
def fig63U₁ : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![1, 2], ![0, 2]]

/-- Player 2's payoffs in Figure 63.1. -/
def fig63U₂ : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![1, 1], ![0, 1]]

/-- **Figure 63.1** (O&R, p. 63): the two-player game in which the outcome of iterated
elimination of weakly dominated actions depends on the order of elimination. -/
def fig63Game : NormalForm (Fin 2) (MWG.SimultaneousMoveGames.S2 3 2) :=
  MWG.SimultaneousMoveGames.bimatrix fig63U₁ fig63U₂

/-- The first order of Figure 63.1: remove `T` (weakly dominated by `M`), then `L` (weakly
dominated by `R`). -/
def fig63ChainTL : ℕ → (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 3 2 j)
  | 0 => sets2 Set.univ Set.univ
  | 1 => sets2 {1, 2} Set.univ
  | _ => sets2 {1, 2} {1}

/-- The second order of Figure 63.1: remove `B` (weakly dominated by `M`), then `R` (weakly
dominated by `L`). -/
def fig63ChainBR : ℕ → (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 3 2 j)
  | 0 => sets2 Set.univ Set.univ
  | 1 => sets2 {0, 1} Set.univ
  | _ => sets2 {0, 1} {0}

/-- The first order of Figure 63.1 is a chain of claim 4.3 (d). -/
theorem isIEWDAChain_fig63ChainTL : IsIEWDAChain fig63Game 2 fig63ChainTL where
  start := Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  step := by
    have hT : ∀ x : Fin 3, x ∉ ({1, 2} : Set (Fin 3)) → x = 0 := by
      intro x hx
      fin_cases x <;> simp_all
    have hL : ∀ x : Fin 2, x ∉ ({1} : Set (Fin 2)) → x = 0 := by
      intro x hx
      fin_cases x <;> simp_all
    intro t ht
    interval_cases t
    · refine ⟨Fin.forall_fin_two.mpr ⟨Set.subset_univ _, le_rfl⟩,
        Fin.forall_fin_two.mpr ⟨fun x _ hx' => ?_, fun x _ hx' => absurd (Set.mem_univ x) hx'⟩⟩
      -- `T` is weakly dominated by `M`
      obtain rfl := hT x hx'
      refine isWeaklyDominatedIn_bimatrix_zero fig63U₁ fig63U₂ _ _ (1 : Fin 3) trivial
        (fun c _ => ?_) 0 1 trivial (by norm_num [fig63U₁])
      fin_cases c <;> norm_num [fig63U₁]
    · refine ⟨Fin.forall_fin_two.mpr ⟨le_rfl, Set.subset_univ _⟩,
        Fin.forall_fin_two.mpr ⟨fun x hx hx' => absurd hx hx', fun x _ hx' => ?_⟩⟩
      -- `L` is weakly dominated by `R` once `T` is removed
      obtain rfl := hL x hx'
      refine isWeaklyDominatedIn_bimatrix_one fig63U₁ fig63U₂ _ _ (1 : Fin 2) trivial
        (fun r hr => ?_) 2 0 (Or.inr rfl) (by norm_num [fig63U₂])
      rcases hr with rfl | rfl <;> norm_num [fig63U₂]
  terminal := by
    refine Fin.forall_fin_two.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
    · refine not_isWeaklyDominatedIn_bimatrix_zero fig63U₁ fig63U₂ _ _ fun c hc y hy => ?_
      rw [Set.mem_singleton_iff.mp hc]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num [fig63U₁]
    · refine not_isWeaklyDominatedIn_bimatrix_one fig63U₁ fig63U₂ _ _ fun r _ z hz => ?_
      rw [Set.mem_singleton_iff.mp hz, Set.mem_singleton_iff.mp hx]

/-- The second order of Figure 63.1 is a chain of claim 4.3 (d). -/
theorem isIEWDAChain_fig63ChainBR : IsIEWDAChain fig63Game 2 fig63ChainBR where
  start := Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  step := by
    have hB : ∀ x : Fin 3, x ∉ ({0, 1} : Set (Fin 3)) → x = 2 := by
      intro x hx
      fin_cases x <;> simp_all
    have hR : ∀ x : Fin 2, x ∉ ({0} : Set (Fin 2)) → x = 1 := by
      intro x hx
      fin_cases x <;> simp_all
    intro t ht
    interval_cases t
    · refine ⟨Fin.forall_fin_two.mpr ⟨Set.subset_univ _, le_rfl⟩,
        Fin.forall_fin_two.mpr ⟨fun x _ hx' => ?_, fun x _ hx' => absurd (Set.mem_univ x) hx'⟩⟩
      -- `B` is weakly dominated by `M`
      obtain rfl := hB x hx'
      refine isWeaklyDominatedIn_bimatrix_zero fig63U₁ fig63U₂ _ _ (1 : Fin 3) trivial
        (fun c _ => ?_) 0 0 trivial (by norm_num [fig63U₁])
      fin_cases c <;> norm_num [fig63U₁]
    · refine ⟨Fin.forall_fin_two.mpr ⟨le_rfl, Set.subset_univ _⟩,
        Fin.forall_fin_two.mpr ⟨fun x hx hx' => absurd hx hx', fun x _ hx' => ?_⟩⟩
      -- `R` is weakly dominated by `L` once `B` is removed
      obtain rfl := hR x hx'
      refine isWeaklyDominatedIn_bimatrix_one fig63U₁ fig63U₂ _ _ (0 : Fin 2) trivial
        (fun r hr => ?_) 0 0 (Or.inl rfl) (by norm_num [fig63U₂])
      rcases hr with rfl | rfl <;> norm_num [fig63U₂]
  terminal := by
    refine Fin.forall_fin_two.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
    · refine not_isWeaklyDominatedIn_bimatrix_zero fig63U₁ fig63U₂ _ _ fun c hc y hy => ?_
      rw [Set.mem_singleton_iff.mp hc]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num [fig63U₁]
    · refine not_isWeaklyDominatedIn_bimatrix_one fig63U₁ fig63U₂ _ _ fun r _ z hz => ?_
      rw [Set.mem_singleton_iff.mp hz, Set.mem_singleton_iff.mp hx]

/-- **Claim** (O&R, §4.3, p. 63, Figure 63.1). In the game of Figure 63.1 the set of outcomes
that survives iterated elimination of weakly dominated actions depends on the order of
elimination: eliminating `T` (weakly dominated by `M`) and then `L` (weakly dominated by `R`)
leaves `{M, B} × {R}`, where player 2 chooses `R` and the payoff profile is `(2, 1)`;
eliminating `B` (weakly dominated by `M`) and then `R` (weakly dominated by `L`) leaves
`{T, M} × {L}`, where player 2 chooses `L` and the payoff profile is `(1, 1)`. -/
theorem claim_4_3_e :
    SurvivesIEWDA fig63Game (Set.univ.pi (sets2 {1, 2} {1})) ∧
      SurvivesIEWDA fig63Game (Set.univ.pi (sets2 {0, 1} {0})) ∧
      (∀ (r : Fin 3) (c : Fin 2),
        MWG.SimultaneousMoveGames.pp r c ∈ Set.univ.pi (sets2 {1, 2} {1}) →
        c = 1 ∧ fig63Game.payoff 0 (MWG.SimultaneousMoveGames.pp r c) = 2 ∧
          fig63Game.payoff 1 (MWG.SimultaneousMoveGames.pp r c) = 1) ∧
      (∀ (r : Fin 3) (c : Fin 2),
        MWG.SimultaneousMoveGames.pp r c ∈ Set.univ.pi (sets2 {0, 1} {0}) →
        c = 0 ∧ fig63Game.payoff 0 (MWG.SimultaneousMoveGames.pp r c) = 1 ∧
          fig63Game.payoff 1 (MWG.SimultaneousMoveGames.pp r c) = 1) := by
  refine ⟨⟨_, rfl, 2, fig63ChainTL, isIEWDAChain_fig63ChainTL, rfl⟩,
    ⟨_, rfl, 2, fig63ChainBR, isIEWDAChain_fig63ChainBR, rfl⟩, fun r c h => ?_,
    fun r c h => ?_⟩
  · have hr : r ∈ ({1, 2} : Set (Fin 3)) := h 0 trivial
    have hc : c = 1 := h 1 trivial
    subst hc
    refine ⟨rfl, ?_⟩
    rcases hr with rfl | rfl <;> norm_num [fig63Game, fig63U₁, fig63U₂]
  · have hr : r ∈ ({0, 1} : Set (Fin 3)) := h 0 trivial
    have hc : c = 0 := h 1 trivial
    subst hc
    refine ⟨rfl, ?_⟩
    rcases hr with rfl | rfl <;> norm_num [fig63Game, fig63U₁, fig63U₂]

/-! ### Exercise 63.2: dominance solvability (p. 63) -/

/-- **Exercise 63.2** (O&R, p. 63), the definition. A game is *dominance solvable* if all
players are indifferent between all outcomes that survive the procedure in which all the weakly
dominated actions of each player are eliminated at each stage (`iewdaIter`, stopped at a stage
`T` after which nothing changes). -/
def IsDominanceSolvable [DecidableEq ι] (N : NormalForm ι A) : Prop :=
  ∃ T, iewdaIter N (T + 1) = iewdaIter N T ∧
    ∀ i, ∀ a ∈ Set.univ.pi (iewdaIter N T), ∀ a' ∈ Set.univ.pi (iewdaIter N T),
      N.payoff i a = N.payoff i a'

/-- Dominance solvability can be checked at any stage at which the full procedure stops. -/
theorem isDominanceSolvable_iff [DecidableEq ι] {N : NormalForm ι A} {T : ℕ}
    (hT : iewdaIter N (T + 1) = iewdaIter N T) :
    IsDominanceSolvable N ↔ ∀ i, ∀ a ∈ Set.univ.pi (iewdaIter N T),
      ∀ a' ∈ Set.univ.pi (iewdaIter N T), N.payoff i a = N.payoff i a' := by
  constructor
  · rintro ⟨T', hT', h⟩
    rw [iewdaIter_eq_of_succ_eq hT hT']
    exact h
  · exact fun h => ⟨T, hT, h⟩

/-- A game in which the full procedure stops at a single outcome is dominance solvable. -/
theorem isDominanceSolvable_of_singleton [DecidableEq ι] {N : NormalForm ι A} {T : ℕ}
    (hT : iewdaIter N (T + 1) = iewdaIter N T) {a : Profile A}
    (ha : iewdaIter N T = fun j => {a j}) : IsDominanceSolvable N := by
  refine ⟨T, hT, fun i a₁ h₁ a₂ h₂ => ?_⟩
  rw [ha, Set.univ_pi_singleton, Set.mem_singleton_iff] at h₁ h₂
  rw [h₁, h₂]

/-- Player 1's payoffs in the example of Exercise 63.2 (rows `T, B` = `0, 1`; columns
`L, R` = `0, 1`): `T = (0, 0), (0, 0)` and `B = (0, 1), (1, 0)`. -/
def ex632U₁ : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![0, 1]]

/-- Player 2's payoffs in the example of Exercise 63.2. -/
def ex632U₂ : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![1, 0]]

/-- **Exercise 63.2** (O&R, p. 63), the example: a `2 × 2` game. -/
def ex632Game : NormalForm (Fin 2) (MWG.SimultaneousMoveGames.S2 2 2) :=
  MWG.SimultaneousMoveGames.bimatrix ex632U₁ ex632U₂

/-- In the example of Exercise 63.2 the first stage of the full procedure removes `T` (weakly
dominated by `B`) and `R` (weakly dominated by `L`) and keeps `B` (the unique best reply to
`R`) and `L` (the unique best reply to `B`). -/
theorem iewdaIter_ex632Game_one : iewdaIter ex632Game 1 = sets2 {1} {0} := by
  have h0 : ∀ x : Fin 2, x ∉ ({1} : Set (Fin 2)) → x = 0 := by
    intro x hx
    fin_cases x <;> simp_all
  have h1 : ∀ x : Fin 2, x ∉ ({0} : Set (Fin 2)) → x = 1 := by
    intro x hx
    fin_cases x <;> simp_all
  refine funext (Fin.forall_fin_two.mpr ⟨Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩,
    Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩)
  · by_contra hx'
    obtain rfl := h0 x hx'
    exact hx.2 (isWeaklyDominatedIn_bimatrix_zero ex632U₁ ex632U₂ _ _ (1 : Fin 2) trivial
      (fun c _ => by fin_cases c <;> norm_num [ex632U₁]) 0 1 trivial (by norm_num [ex632U₁]))
  · have hx1 : x = (1 : Fin 2) := hx
    subst hx1
    refine ⟨trivial, not_isWeaklyDominatedIn_bimatrix_zero_unique ex632U₁ ex632U₂ _ _ 0 1
      trivial fun y _ hy => ?_⟩
    obtain rfl := h0 y hy
    norm_num [ex632U₁]
  · by_contra hx'
    obtain rfl := h1 x hx'
    exact hx.2 (isWeaklyDominatedIn_bimatrix_one ex632U₁ ex632U₂ _ _ (0 : Fin 2) trivial
      (fun r _ => by fin_cases r <;> norm_num [ex632U₂]) 1 0 trivial (by norm_num [ex632U₂]))
  · have hx0 : x = (0 : Fin 2) := hx
    subst hx0
    refine ⟨trivial, not_isWeaklyDominatedIn_bimatrix_one_unique ex632U₁ ex632U₂ _ _ 1 0
      trivial fun z _ hz => ?_⟩
    obtain rfl := h1 z hz
    norm_num [ex632U₂]

/-- In the example of Exercise 63.2 the full procedure stops at `{(B, L)}`. -/
theorem iewdaIter_ex632Game_two : iewdaIter ex632Game (1 + 1) = iewdaIter ex632Game 1 := by
  change iewdaFullStep ex632Game (iewdaIter ex632Game 1) = _
  rw [iewdaIter_ex632Game_one, sets2_singleton]
  exact iewdaFullStep_eq_self (isIEWDATerminal_singleton _ _)

/-- The order of Exercise 63.2 that removes only `R` at the first stage. -/
def ex632ChainR : ℕ → (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 2 2 j)
  | 0 => sets2 Set.univ Set.univ
  | _ => sets2 Set.univ {0}

/-- Removing only `R` leaves the terminal family `{T, B} × {L}`. -/
theorem isIEWDAChain_ex632ChainR : IsIEWDAChain ex632Game 1 ex632ChainR where
  start := Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  step := by
    have h1 : ∀ x : Fin 2, x ∉ ({0} : Set (Fin 2)) → x = 1 := by
      intro x hx
      fin_cases x <;> simp_all
    intro t ht
    obtain rfl : t = 0 := by omega
    refine ⟨Fin.forall_fin_two.mpr ⟨le_rfl, Set.subset_univ _⟩,
      Fin.forall_fin_two.mpr ⟨fun x _ hx' => absurd (Set.mem_univ x) hx', fun x _ hx' => ?_⟩⟩
    obtain rfl := h1 x hx'
    exact isWeaklyDominatedIn_bimatrix_one ex632U₁ ex632U₂ _ _ (0 : Fin 2) trivial
      (fun r _ => by fin_cases r <;> norm_num [ex632U₂]) 1 0 trivial (by norm_num [ex632U₂])
  terminal := by
    have hz : ∀ y : Fin 2, ex632U₁ y 0 = 0 := by
      intro y
      fin_cases y <;> rfl
    refine Fin.forall_fin_two.mpr ⟨fun x _ => ?_, fun x hx => ?_⟩
    · refine not_isWeaklyDominatedIn_bimatrix_zero ex632U₁ ex632U₂ _ _ fun c hc y _ => ?_
      rw [Set.mem_singleton_iff.mp hc, hz, hz x]
    · refine not_isWeaklyDominatedIn_bimatrix_one ex632U₁ ex632U₂ _ _ fun r _ z hz' => ?_
      rw [Set.mem_singleton_iff.mp hz', Set.mem_singleton_iff.mp hx]

/-- **Exercise 63.2** (O&R, p. 63). The game `ex632Game` (rows `T = (0, 0), (0, 0)` and
`B = (0, 1), (1, 0)`) is dominance solvable: the full procedure removes `T` and `R` together and
stops at `{(B, L)}`. But removing only `R` at the first stage leaves `{T, B} × {L}`, which
survives iterated elimination of weakly dominated actions, and player 2 is not indifferent
between its outcomes `(T, L)` (payoff `0`) and `(B, L)` (payoff `1`). -/
theorem exercise_63_2 :
    IsDominanceSolvable ex632Game ∧
      Set.univ.pi (iewdaIter ex632Game 1) = {MWG.SimultaneousMoveGames.pp 1 0} ∧
      ∃ X, SurvivesIEWDA ex632Game X ∧ ∃ i, ∃ a ∈ X, ∃ a' ∈ X,
        ex632Game.payoff i a ≠ ex632Game.payoff i a' := by
  have hone : iewdaIter ex632Game 1 = fun j => {MWG.SimultaneousMoveGames.pp 1 0 j} := by
    rw [iewdaIter_ex632Game_one, sets2_singleton]
  refine ⟨isDominanceSolvable_of_singleton iewdaIter_ex632Game_two hone,
    by rw [hone, Set.univ_pi_singleton], Set.univ.pi (sets2 Set.univ {0}),
    ⟨_, rfl, 1, ex632ChainR, isIEWDAChain_ex632ChainR, rfl⟩, 1,
    MWG.SimultaneousMoveGames.pp 0 0, ?_, MWG.SimultaneousMoveGames.pp 1 0, ?_, ?_⟩
  · intro j _
    fin_cases j
    · trivial
    · rfl
  · intro j _
    fin_cases j
    · trivial
    · rfl
  · simp only [ex632Game, MWG.SimultaneousMoveGames.bimatrix_payoff_one,
      MWG.SimultaneousMoveGames.pp_zero, MWG.SimultaneousMoveGames.pp_one]
    norm_num [ex632U₂]

/-! ### Exercise 64.2 (p. 64) -/

/-- **Exercise 64.2** (O&R, p. 64). The mixed strategy `mᵢ` of player `i` is *weakly dominated*
if some mixed strategy `αᵢ` satisfies `Uᵢ(a₋ᵢ, αᵢ) ≥ Uᵢ(a₋ᵢ, mᵢ)` for all `a₋ᵢ ∈ A₋ᵢ` and
`Uᵢ(a₋ᵢ, αᵢ) > Uᵢ(a₋ᵢ, mᵢ)` for some `a₋ᵢ ∈ A₋ᵢ` (Definition 62.1 for mixed strategies). -/
def IsMixedWeaklyDominated [DecidableEq ι] (N : NormalForm ι A) (i : ι) (m : PMF (A i)) :
    Prop :=
  ∃ α : PMF (A i), (∀ b, mixedValue N i m b ≤ mixedValue N i α b) ∧
    ∃ b, mixedValue N i m b < mixedValue N i α b

/-- A degenerate mixed strategy is weakly dominated iff its action is (Definition 62.1). -/
theorem isMixedWeaklyDominated_pure_iff [DecidableEq ι] (N : NormalForm ι A) (i : ι)
    (x : A i) : IsMixedWeaklyDominated N i (PMF.pure x) ↔ IsWeaklyDominated N i x := by
  simp only [IsMixedWeaklyDominated, IsWeaklyDominated, mixedValue_pure]

/-- Player `i`'s expected payoff from the mixed strategy `αᵢ` given the belief `μ`:
`∑ a₋ᵢ, μ(a₋ᵢ) Uᵢ(a₋ᵢ, αᵢ)`. -/
noncomputable def mixedBeliefValue [DecidableEq ι] (N : NormalForm ι A) (i : ι)
    (μ : Belief A i) (α : PMF (A i)) : ℝ :=
  ∑' b, (μ b).toReal * mixedValue N i α b

/-- The expected payoff of a degenerate mixed strategy given a belief is that of its action. -/
theorem mixedBeliefValue_pure [DecidableEq ι] (N : NormalForm ι A) (i : ι) (μ : Belief A i)
    (x : A i) : mixedBeliefValue N i μ (PMF.pure x) = beliefValue N i μ x := by
  simp only [mixedBeliefValue, mixedValue_pure, beliefValue]

/-- **Exercise 64.2** (O&R, p. 64). In a finite strategic game (nonempty action sets) a mixed
strategy `mᵢ` of player `i` that is not weakly dominated is a best response, among all mixed
strategies of player `i`, to a belief that assigns positive probability to every vector
`a₋ᵢ ∈ A₋ᵢ` of actions of the other players.

Proof (Stiemke's alternative, MWG's `stiemke_alternative`, in place of the book's hint): let
`g(aᵢ, a₋ᵢ) = uᵢ(a₋ᵢ, aᵢ) - Uᵢ(a₋ᵢ, mᵢ)`. A nonnegative vector `τ` on `Aᵢ` with
`∑ τ(aᵢ) g(aᵢ, a₋ᵢ) ≥ 0` for all `a₋ᵢ` and `> 0` for some would, normalised, weakly dominate
`mᵢ`; so by Stiemke there is `y ≫ 0` on `A₋ᵢ` with `∑ y(a₋ᵢ) g(aᵢ, a₋ᵢ) ≤ 0` for every `aᵢ`,
and the belief `y / ∑ y` works. -/
theorem exercise_64_2 [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)] [∀ j, Nonempty (A j)]
    (N : NormalForm ι A) (i : ι) (m : PMF (A i)) (hnd : ¬IsMixedWeaklyDominated N i m) :
    ∃ μ : Belief A i, (∀ b, μ b ≠ 0) ∧
      ∀ α : PMF (A i), mixedBeliefValue N i μ α ≤ mixedBeliefValue N i μ m := by
  classical
  have := Fintype.ofFinite ι
  have : ∀ j, Fintype (A j) := fun j => Fintype.ofFinite (A j)
  have hno : ∀ τ : A i → ℝ, (∀ a, 0 ≤ τ a) →
      (∀ b, 0 ≤ ∑ a, τ a * (N.payoff i (combine b a) - mixedValue N i m b)) →
      ∀ b, ∑ a, τ a * (N.payoff i (combine b a) - mixedValue N i m b) = 0 := by
    intro τ hτ0 hge b₀
    by_contra hne
    have hpos : 0 < ∑ a, τ a * (N.payoff i (combine b₀ a) - mixedValue N i m b₀) :=
      (hge b₀).lt_of_ne (Ne.symm hne)
    have htpos : 0 < ∑ a, τ a := by
      rcases (Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => hτ0 a).eq_or_lt with h0 | h0
      · have hz : ∀ a, τ a = 0 := fun a =>
          (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hτ0 a).1 h0.symm a (Finset.mem_univ a)
        simp [hz] at hpos
      · exact h0
    have hτm : IsMixedStrategy fun a => τ a / ∑ a, τ a := by
      refine ⟨fun a => div_nonneg (hτ0 a) htpos.le, ?_⟩
      rw [← Finset.sum_div, div_self htpos.ne']
    have hcmp : ∀ b, mixedValue N i (vecToPMF _ hτm) b - mixedValue N i m b =
        (∑ a, τ a * (N.payoff i (combine b a) - mixedValue N i m b)) / ∑ a, τ a := by
      intro b
      rw [mixedValue_eq_sum]
      simp only [vecToPMF_apply_toReal]
      have e1 : ∑ a, τ a * (N.payoff i (combine b a) - mixedValue N i m b) =
          ∑ a, τ a * N.payoff i (combine b a) - (∑ a, τ a) * mixedValue N i m b := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [e1, sub_div, mul_div_cancel_left₀ _ htpos.ne', Finset.sum_div]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by ring
    refine hnd ⟨vecToPMF _ hτm, fun b => ?_, b₀, ?_⟩
    · have h1 := hcmp b
      have h2 := div_nonneg (hge b) htpos.le
      linarith
    · have h1 := hcmp b₀
      have h2 := div_pos hpos htpos
      linarith
  obtain ⟨y, hypos, hya⟩ := MWG.SimultaneousMoveGames.stiemke_alternative
    (fun a b => N.payoff i (combine b a) - mixedValue N i m b) hno
  have hY : 0 < ∑ b, y b := Finset.sum_pos (fun b _ => hypos b) Finset.univ_nonempty
  have hμ : IsMixedStrategy fun b => y b / ∑ b, y b := by
    refine ⟨fun b => div_nonneg (hypos b).le hY.le, ?_⟩
    rw [← Finset.sum_div, div_self hY.ne']
  have hkey : ∀ a, ∑ b, y b / (∑ b, y b) * N.payoff i (combine b a) ≤
      ∑ b, y b / (∑ b, y b) * mixedValue N i m b := by
    intro a
    have h : ∑ b, y b * (N.payoff i (combine b a) - mixedValue N i m b) ≤ 0 := hya a
    have e : ∑ b, y b / (∑ b, y b) * N.payoff i (combine b a) -
        ∑ b, y b / (∑ b, y b) * mixedValue N i m b =
        (∑ b, y b * (N.payoff i (combine b a) - mixedValue N i m b)) / ∑ b, y b := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun b _ => by ring
    have h2 := div_nonpos_of_nonpos_of_nonneg h hY.le
    linarith
  have hval : ∀ α' : PMF (A i), mixedBeliefValue N i (vecToPMF _ hμ) α' =
      ∑ b, y b / (∑ b, y b) * mixedValue N i α' b := by
    intro α'
    rw [mixedBeliefValue, tsum_fintype]
    simp only [vecToPMF_apply_toReal]
  refine ⟨vecToPMF _ hμ, fun b h0 => ?_, fun α => ?_⟩
  · have h := vecToPMF_apply_toReal _ hμ b
    rw [h0, ENNReal.toReal_zero] at h
    exact (div_pos (hypos b) hY).ne' h.symm
  · rw [hval, hval]
    calc ∑ b, y b / (∑ b, y b) * mixedValue N i α b =
          ∑ a, (α a).toReal * ∑ b, y b / (∑ b, y b) * N.payoff i (combine b a) := by
          simp only [mixedValue_eq_sum, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ ≤ ∑ a, (α a).toReal * ∑ b, y b / (∑ b, y b) * mixedValue N i m b :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hkey a) ENNReal.toReal_nonneg
      _ = ∑ b, y b / (∑ b, y b) * mixedValue N i m b := by
          rw [← Finset.sum_mul, sum_toReal_pmf, one_mul]

/-- **Exercise 64.2** (O&R, p. 64), the converse: in a finite game a mixed strategy that is a
best response to a belief assigning positive probability to every `a₋ᵢ` is not weakly
dominated. -/
theorem exercise_64_2_converse [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    (N : NormalForm ι A) (i : ι) (m : PMF (A i)) (μ : Belief A i) (hμ : ∀ b, μ b ≠ 0)
    (hbr : ∀ α : PMF (A i), mixedBeliefValue N i μ α ≤ mixedBeliefValue N i μ m) :
    ¬IsMixedWeaklyDominated N i m := by
  have := Fintype.ofFinite ι
  have : ∀ j, Fintype (A j) := fun j => Fintype.ofFinite (A j)
  rintro ⟨α, hle, b₀, hlt⟩
  have h := hbr α
  rw [mixedBeliefValue, mixedBeliefValue, tsum_fintype, tsum_fintype] at h
  have h2 : ∑ b, (μ b).toReal * mixedValue N i m b < ∑ b, (μ b).toReal * mixedValue N i α b :=
    Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hle b) ENNReal.toReal_nonneg)
      ⟨b₀, Finset.mem_univ _,
        mul_lt_mul_of_pos_left hlt (ENNReal.toReal_pos (hμ b₀) (μ.apply_ne_top b₀))⟩
  linarith

/-- **Exercise 64.2** (O&R, p. 64), both directions: in a finite strategic game a mixed strategy
is not weakly dominated iff it is a best response to a belief that assigns positive probability
to every vector of actions of the other players. -/
theorem exercise_64_2_iff [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    [∀ j, Nonempty (A j)] (N : NormalForm ι A) (i : ι) (m : PMF (A i)) :
    ¬IsMixedWeaklyDominated N i m ↔ ∃ μ : Belief A i, (∀ b, μ b ≠ 0) ∧
      ∀ α : PMF (A i), mixedBeliefValue N i μ α ≤ mixedBeliefValue N i μ m :=
  ⟨exercise_64_2 N i m, fun ⟨μ, hμ, hbr⟩ => exercise_64_2_converse N i m μ hμ hbr⟩

/-- **Exercise 64.2** (O&R, p. 64), for actions: in a finite strategic game an action that is
not weakly dominated (Definition 62.1) is a best response to a belief that assigns positive
probability to every vector of actions of the other players. -/
theorem exercise_64_2_action [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    [∀ j, Nonempty (A j)] (N : NormalForm ι A) (i : ι) (x : A i)
    (hnd : ¬IsWeaklyDominated N i x) :
    ∃ μ : Belief A i, (∀ b, μ b ≠ 0) ∧ IsBRToBelief N i μ x := by
  obtain ⟨μ, hμ, hbr⟩ :=
    exercise_64_2 N i (PMF.pure x) ((isMixedWeaklyDominated_pure_iff N i x).not.mpr hnd)
  refine ⟨μ, hμ, fun y => ?_⟩
  have h := hbr (PMF.pure y)
  rwa [mixedBeliefValue_pure, mixedBeliefValue_pure] at h

/-- Exercise 64.2 needs the other players' action sets to be nonempty (part of the definition
of a strategic game): with an empty `Aₖ`, `k ≠ i`, no belief of player `i` exists, while no
mixed strategy is weakly dominated. -/
theorem exercise_64_2_needs_nonempty :
    ¬IsMixedWeaklyDominated (zeroPayoffGame (Fin 2) fun k => if k = 0 then Unit else Empty) 0
        (PMF.pure ()) ∧
      IsEmpty (Belief (fun k : Fin 2 => if k = 0 then Unit else Empty) 0) := by
  have hE : IsEmpty (OthersProfile (fun k : Fin 2 => if k = 0 then Unit else Empty) 0) :=
    ⟨fun b => (b ⟨1, by decide⟩ : Empty).elim⟩
  refine ⟨fun ⟨_, _, b, _⟩ => hE.elim b, ⟨fun μ => ?_⟩⟩
  obtain ⟨b, -⟩ := μ.support_nonempty
  exact hE.elim b

/-- **Claim** (O&R, §4.3, p. 64). By Lemma 60.1, in a finite game an action that is not strictly
dominated is a best response to some belief; Exercise 64.2 strengthens this for an action that
is not weakly dominated: it is a best response to a belief that assigns positive probability to
every vector of actions of the other players. -/
theorem claim_4_3_g [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)] [∀ j, Nonempty (A j)]
    (N : NormalForm ι A) (i : ι) (x : A i) :
    (¬IsStrictlyDominated N i x → ∃ μ : Belief A i, IsBRToBelief N i μ x) ∧
      (¬IsWeaklyDominated N i x → ∃ μ : Belief A i, (∀ b, μ b ≠ 0) ∧ IsBRToBelief N i μ x) :=
  ⟨(lemma_60_1_exists_belief N i x).mpr, exercise_64_2_action N i x⟩

end OR.Rationalizability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercises on iterated elimination of weakly dominated actions

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 4, §4.3 (pp. 63-64): Exercises 63.1
and 64.1.

* **Exercise 63.1** (location game on a grid). The game of Example 18.6 (O&R 01's
  `locationGame`, with its rank representation `locRank` of the preferences "unique winner ≻
  tie ≻ stay out ≻ enter and lose") with two players, uniformly distributed favourite positions
  (`isCitizenCDF_uniform`) and positions restricted to `ℓ / m`, `ℓ = 0, …, m`, `m = 2k`
  (`gridPos`); each player may also stay out. Payoffs are `g ∘ locRank` for any strictly
  increasing `g` (`locGridGame`), i.e. any payoff function representing the ranking; the
  game's preferences are those of `locationGame` (`locGridGame_payoff_le_iff`). With two
  candidates at distinct positions `p < q` the votes are `(p + q) / 2` and `1 - (p + q) / 2`
  (`locVotes_two_of_lt`), so a candidate at `½` beats a candidate elsewhere
  (`locRank_half_vs`). Hence `½` is a weakly dominant action and the unique best reply to `½`,
  and `(½, ½)` is the only outcome that survives iterated elimination of weakly dominated
  actions, whatever the order (`exercise_63_1`, through `survivesIEWDA_iff_of_dominant`); the
  same holds if entry is forced (`exercise_63_1_forced`).
* **Exercise 64.1** (Brams–Taylor). `Aᵢ = {0, …, 100}` (`Fin 101`), payoffs `btNat`
  (`btGame`). The procedure that removes all weakly dominated actions at each stage removes
  `0, …, 50` at the first stage (each is weakly dominated by `51`; `51, …, 99` are unique best
  replies to the next number and `100` to `0`), then `100, 99, …, 52` one at a time (on
  `{51, …, M}`, `M` is weakly dominated by `M - 1`; every `a < M` is the unique best reply to
  `a + 1`): `iewdaIter btGame t = {51, …, 101 - t}` for `1 ≤ t ≤ 50` (`iewdaIter_btGame`), and
  it stops at `{(51, 51)}` with payoffs `(50, 50)`. So the game is dominance solvable
  (`exercise_64_1_a`) and the set of surviving outcomes is `{(51, 51)}` (`exercise_64_1_b`).

Departures. Exercise 63.1 needs `m ≥ 2` (for `m = 0` the grid `ℓ / m` is undefined): we take
`m = 2k` with `k ≥ 1`. Example 18.6 ranks only four classes of outcomes; as in O&R 01 we assume
indifference within each class. Definition 62.1 uses mixed strategies, so payoffs must be vNM
payoffs; the answer is the same for every payoff function `g ∘ locRank` with `g` strictly
increasing.
-/

namespace OR.Rationalizability

open OR.StrategicGames MWG.NoncooperativeGames Function

/-! ### Two candidates and the uniform distribution -/

variable {ι : Type*} [Fintype ι]

/-- A candidate who is the only one at his position has count `1`. -/
theorem locCount_eq_one {a : ι → LocAction} {i : ι} (h : ∀ l, l ≠ i → a l ≠ a i) :
    locCount a i = 1 := by
  unfold locCount
  rw [Finset.card_eq_one]
  refine ⟨i, Finset.ext fun l => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hl => by_contra fun hne => h l hne hl, fun hl => hl ▸ rfl⟩

/-- A rank is at most `3`. -/
theorem locRank_le_three {F : ℝ → ℝ} (hF : IsCitizenCDF F) (a : ι → LocAction) (i : ι) :
    locRank hF a i ≤ 3 := by
  unfold locRank
  split_ifs <;> norm_num

/-- With two people, a candidate whose opponent stays out is the unique winner. -/
theorem locRank_alone {F : ℝ → ℝ} (hF : IsCitizenCDF F) {i j : ι}
    (hall : ∀ l, l = i ∨ l = j) {a : ι → LocAction} {p : Set.Icc (0 : ℝ) 1}
    (hi : a i = some p) (hj : a j = none) : locRank hF a i = 3 := by
  refine locRank_eq_three hF (by rw [hi]; exact Option.some_ne_none p) fun l hl hla => ?_
  rcases hall l with rfl | rfl
  · exact absurd rfl hl
  · exact absurd hj hla

/-- With two people, two candidates at the same position tie. -/
theorem locRank_same {F : ℝ → ℝ} (hF : IsCitizenCDF F) {i j : ι} (hij : i ≠ j)
    (hall : ∀ l, l = i ∨ l = j) {a : ι → LocAction} {p : Set.Icc (0 : ℝ) 1}
    (hi : a i = some p) (hj : a j = some p) : locRank hF a i = 2 := by
  have hv : locVotes hF a i = locVotes hF a j := locVotes_congr hF (hi.trans hj.symm)
  refine locRank_eq_two hF ⟨by rw [hi]; exact Option.some_ne_none p, fun l _ => ?_⟩
    (Ne.symm hij) (by rw [hj]; exact Option.some_ne_none p) hv.le
  rcases hall l with rfl | rfl
  · exact le_rfl
  · exact hv.symm.le

/-- With two candidates at positions `p < q` and uniformly distributed favourite positions, the
candidate at `p` receives the votes `(p + q) / 2` and the candidate at `q` the votes
`1 - (p + q) / 2`. -/
theorem locVotes_two_of_lt {i j : ι} (hij : i ≠ j) (hall : ∀ l, l = i ∨ l = j)
    {a : ι → LocAction} {p q : Set.Icc (0 : ℝ) 1} (hi : a i = some p) (hj : a j = some q)
    (hpq : (p : ℝ) < q) :
    locVotes isCitizenCDF_uniform a i = ((p : ℝ) + q) / 2 ∧
      locVotes isCitizenCDF_uniform a j = 1 - ((p : ℝ) + q) / 2 := by
  have hmem : ∀ r, r ∈ locPos a → r = p ∨ r = q := by
    intro r hr
    obtain ⟨l, q', hl, rfl⟩ := mem_locPos.1 hr
    rcases hall l with rfl | rfl
    · rw [hi, Option.some_inj] at hl
      subst hl
      exact Or.inl rfl
    · rw [hj, Option.some_inj] at hl
      subst hl
      exact Or.inr rfl
  have hp : (p : ℝ) ∈ locPos a := mem_locPos_of hi
  have hq : (q : ℝ) ∈ locPos a := mem_locPos_of hj
  have hpq' : p ≠ q := fun h => by rw [h] at hpq; exact lt_irrefl _ hpq
  have hci : locCount a i = 1 := locCount_eq_one fun l hl => by
    rcases hall l with rfl | rfl
    · exact absurd rfl hl
    · rw [hi, hj]
      exact fun h => hpq' (Option.some_inj.mp h).symm
  have hcj : locCount a j = 1 := locCount_eq_one fun l hl => by
    rcases hall l with rfl | rfl
    · rw [hi, hj]
      exact fun h => hpq' (Option.some_inj.mp h)
    · exact absurd rfl hl
  have hHi : locHi (locPos a) p = ((p : ℝ) + q) / 2 :=
    locHi_eq_mid hq hpq (fun r hr hpr => by
      rcases hmem r hr with rfl | rfl
      · exact absurd hpr (lt_irrefl _)
      · exact le_rfl) (by linarith [p.2.2, q.2.2])
  have hLo : locLo (locPos a) p = 0 := locLo_eq_zero fun r hr => by
    rcases hmem r hr with rfl | rfl
    · exact lt_irrefl _
    · exact not_lt.mpr hpq.le
  have hLo' : locLo (locPos a) q = ((p : ℝ) + q) / 2 :=
    locLo_eq_mid hp hpq (fun r hr hrq => by
      rcases hmem r hr with rfl | rfl
      · exact le_rfl
      · exact absurd hrq (lt_irrefl _)) (by linarith [p.2.1, q.2.1])
  have hHi' : locHi (locPos a) q = 1 := locHi_eq_one fun r hr => by
    rcases hmem r hr with rfl | rfl
    · exact not_lt.mpr hpq.le
    · exact lt_irrefl _
  have hmid : max 0 (min (((p : ℝ) + q) / 2) 1) = ((p : ℝ) + q) / 2 := by
    rw [min_eq_left (by linarith [p.2.2, q.2.2]), max_eq_right (by linarith [p.2.1, q.2.1])]
  refine ⟨?_, ?_⟩
  · rw [locVotes_of_eq_some isCitizenCDF_uniform hi, hHi, hLo, hci, hmid]
    norm_num
  · rw [locVotes_of_eq_some isCitizenCDF_uniform hj, hHi', hLo', hcj, hmid]
    norm_num

/-- With two candidates and uniformly distributed favourite positions, a candidate at `½` is
the unique winner against a candidate at any other position, who loses. -/
theorem locRank_half_vs {i j : ι} (hij : i ≠ j) (hall : ∀ l, l = i ∨ l = j)
    {a : ι → LocAction} {h q : Set.Icc (0 : ℝ) 1} (hi : a i = some h) (hh : (h : ℝ) = 1 / 2)
    (hj : a j = some q) (hq : (q : ℝ) ≠ 1 / 2) :
    locRank isCitizenCDF_uniform a i = 3 ∧ locRank isCitizenCDF_uniform a j = 0 := by
  have hv : locVotes isCitizenCDF_uniform a j < locVotes isCitizenCDF_uniform a i := by
    rcases lt_or_gt_of_ne hq with hlt | hlt
    · have := locVotes_two_of_lt (Ne.symm hij) (fun l => (hall l).symm) hj hi (by linarith)
      rw [this.1, this.2, hh]
      linarith
    · have := locVotes_two_of_lt hij hall hi hj (by linarith)
      rw [this.1, this.2, hh]
      linarith
  have hin : a i ≠ none := by rw [hi]; exact Option.some_ne_none h
  have hjn : a j ≠ none := by rw [hj]; exact Option.some_ne_none q
  refine ⟨locRank_eq_three _ hin fun l hl _ => ?_, locRank_eq_zero _ hjn hin hv⟩
  rcases hall l with rfl | rfl
  · exact absurd rfl hl
  · exact hv

/-! ### Exercise 63.1: the location game on a grid (p. 63) -/

/-- **Exercise 63.1** (O&R, p. 63). The position `ℓ / m` of the grid, `m = 2k`. -/
noncomputable def gridPos (k : ℕ) (l : Fin (2 * k + 1)) : Set.Icc (0 : ℝ) 1 :=
  ⟨((l : ℕ) : ℝ) / (2 * k), div_nonneg (Nat.cast_nonneg _) (by positivity),
    div_le_one_of_le₀ (by exact_mod_cast (by omega : (l : ℕ) ≤ 2 * k)) (by positivity)⟩

/-- The middle point `ℓ = k` of the grid. -/
def gridHalf (k : ℕ) : Fin (2 * k + 1) :=
  ⟨k, by omega⟩

/-- For `k ≥ 1` the grid position `ℓ / 2k` is `½` iff `ℓ = k`. -/
theorem gridPos_eq_half_iff {k : ℕ} (hk : 0 < k) (l : Fin (2 * k + 1)) :
    (gridPos k l : ℝ) = 1 / 2 ↔ l = gridHalf k := by
  have hk' : (0 : ℝ) < 2 * k := by positivity
  constructor
  · intro h
    have h' : ((l : ℕ) : ℝ) = 1 / 2 * (2 * k) := (div_eq_iff hk'.ne').mp h
    refine Fin.ext ?_
    have h'' : ((l : ℕ) : ℝ) = (k : ℝ) := by rw [h']; ring
    exact_mod_cast h''
  · rintro rfl
    exact (div_eq_iff hk'.ne').mpr (by simp only [gridHalf]; ring)

/-- The candidates' positions of a profile of grid actions (`none` = stay out). -/
noncomputable def gridProfile (k : ℕ) (s : Fin 2 → Option (Fin (2 * k + 1))) : Fin 2 → LocAction :=
  fun l => (s l).map (gridPos k)

/-- **Exercise 63.1** (O&R, p. 63), the game: two players, uniformly distributed favourite
positions, actions "stay out" or a grid position `ℓ / 2k`, and payoffs `g ∘ locRank` for a
strictly increasing `g` (any payoff function representing the preferences of Example 18.6). -/
noncomputable def locGridGame (k : ℕ) (g : ℝ → ℝ) :
    NormalForm (Fin 2) fun _ => Option (Fin (2 * k + 1)) :=
  ⟨fun i s => g (locRank isCitizenCDF_uniform (gridProfile k s) i)⟩

/-- **Exercise 63.1** (O&R, p. 63): the preferences of `locGridGame` are those of the location
game of Example 18.6 (O&R 01's `locationGame`) on the corresponding positions. -/
theorem locGridGame_payoff_le_iff (k : ℕ) {g : ℝ → ℝ} (hg : StrictMono g) (i : Fin 2)
    (s t : Fin 2 → Option (Fin (2 * k + 1))) :
    (locGridGame k g).payoff i t ≤ (locGridGame k g).payoff i s ↔
      (locationGame (Fin 2) isCitizenCDF_uniform).pref i (gridProfile k s) (gridProfile k t) := by
  rw [(exercise_19_1_1 isCitizenCDF_uniform i).1]
  exact hg.le_iff_le

/-- In a two-player game the other player. -/
theorem exists_other_fin_two (i : Fin 2) : ∃ j : Fin 2, j ≠ i ∧ ∀ l, l = i ∨ l = j := by
  fin_cases i
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩

/-- The positions of `(a₋ᵢ, xᵢ)`: player `i`'s entry. -/
theorem gridProfile_combine_self {k : ℕ} {i : Fin 2}
    (b : OthersProfile (fun _ : Fin 2 => Option (Fin (2 * k + 1))) i)
    (x : Option (Fin (2 * k + 1))) : gridProfile k (combine b x) i = x.map (gridPos k) := by
  simp only [gridProfile, combine_self]

/-- The positions of `(a₋ᵢ, xᵢ)`: the other player's entry. -/
theorem gridProfile_combine_ne {k : ℕ} {i j : Fin 2} (hj : j ≠ i)
    (b : OthersProfile (fun _ : Fin 2 => Option (Fin (2 * k + 1))) i)
    (x : Option (Fin (2 * k + 1))) :
    gridProfile k (combine b x) j = (b ⟨j, hj⟩).map (gridPos k) := by
  simp only [gridProfile, combine_of_ne _ _ hj]

/-- In the grid location game, `½` is a weakly dominant action: against any action of the
opponent it yields the highest rank. -/
theorem locGridGame_rank_le {k : ℕ} (hk : 0 < k) (i : Fin 2)
    (b : OthersProfile (fun _ : Fin 2 => Option (Fin (2 * k + 1))) i)
    (y : Option (Fin (2 * k + 1))) :
    locRank isCitizenCDF_uniform (gridProfile k (combine b y)) i ≤
      locRank isCitizenCDF_uniform (gridProfile k (combine b (some (gridHalf k)))) i := by
  obtain ⟨j, hji, hall⟩ := exists_other_fin_two i
  have hhalf : (gridPos k (gridHalf k) : ℝ) = 1 / 2 := (gridPos_eq_half_iff hk _).mpr rfl
  have hxi : gridProfile k (combine b (some (gridHalf k))) i = some (gridPos k (gridHalf k)) :=
    gridProfile_combine_self b _
  have hyi : gridProfile k (combine b y) i = y.map (gridPos k) := gridProfile_combine_self b y
  have hcj : ∀ z, gridProfile k (combine b z) j = (b ⟨j, hji⟩).map (gridPos k) :=
    fun z => gridProfile_combine_ne hji b z
  rcases hc : b ⟨j, hji⟩ with _ | c
  · rw [locRank_alone _ hall hxi (by rw [hcj, hc]; rfl)]
    exact locRank_le_three _ _ _
  · by_cases hck : c = gridHalf k
    · subst hck
      rw [locRank_same _ (Ne.symm hji) hall hxi (by rw [hcj, hc]; rfl)]
      rcases y with _ | y'
      · rw [locRank_of_eq_none _ hyi]
        norm_num
      · by_cases hyk : y' = gridHalf k
        · subst hyk
          rw [locRank_same _ (Ne.symm hji) hall hyi (by rw [hcj, hc]; rfl)]
        · rw [((locRank_half_vs hji (fun l => (hall l).symm) (by rw [hcj, hc]; rfl) hhalf hyi
            (fun h => hyk ((gridPos_eq_half_iff hk y').mp h))).2)]
          norm_num
    · rw [(locRank_half_vs (Ne.symm hji) hall hxi hhalf (by rw [hcj, hc]; rfl)
        (fun h => hck ((gridPos_eq_half_iff hk c).mp h))).1]
      exact locRank_le_three _ _ _

/-- In the grid location game, `½` is the unique best reply to `½`. -/
theorem locGridGame_rank_lt {k : ℕ} (hk : 0 < k) (i : Fin 2) (y : Option (Fin (2 * k + 1)))
    (hy : y ≠ some (gridHalf k)) :
    locRank isCitizenCDF_uniform
        (gridProfile k (combine (others (fun _ => some (gridHalf k)) i) y)) i <
      locRank isCitizenCDF_uniform (gridProfile k
        (combine (others (fun _ => some (gridHalf k)) i) (some (gridHalf k)))) i := by
  obtain ⟨j, hji, hall⟩ := exists_other_fin_two i
  have hhalf : (gridPos k (gridHalf k) : ℝ) = 1 / 2 := (gridPos_eq_half_iff hk _).mpr rfl
  have hcj : ∀ z, gridProfile k (combine (others (fun _ => some (gridHalf k)) i) z) j =
      some (gridPos k (gridHalf k)) := fun z => gridProfile_combine_ne hji _ z
  have hxi : gridProfile k (combine (others (fun _ => some (gridHalf k)) i)
      (some (gridHalf k))) i = some (gridPos k (gridHalf k)) := gridProfile_combine_self _ _
  rw [locRank_same _ (Ne.symm hji) hall hxi (hcj _)]
  rcases y with _ | y'
  · rw [locRank_of_eq_none _ (gridProfile_combine_self _ _)]
    norm_num
  · have hyk : y' ≠ gridHalf k := fun h => hy (by rw [h])
    rw [((locRank_half_vs hji (fun l => (hall l).symm) (hcj _) hhalf
      (gridProfile_combine_self _ _) (fun h => hyk ((gridPos_eq_half_iff hk y').mp h))).2)]
    norm_num

/-- **Exercise 63.1** (O&R, p. 63). In the two-player location game with uniformly distributed
favourite positions and positions restricted to the grid `ℓ / m`, `m = 2k` even (`k ≥ 1`), each
player also being able to stay out, the only outcome that survives iterated elimination of
weakly dominated actions is the one in which both players choose the position `½`
(`gridHalf k`, `gridPos_eq_half_iff`), for any order of elimination and any payoff function
`g ∘ locRank` representing the preferences. -/
theorem exercise_63_1 {k : ℕ} (hk : 0 < k) {g : ℝ → ℝ} (hg : StrictMono g)
    (X : Set (Profile fun _ : Fin 2 => Option (Fin (2 * k + 1)))) :
    SurvivesIEWDA (locGridGame k g) X ↔ X = {fun _ => some (gridHalf k)} :=
  survivesIEWDA_iff_of_dominant _ _ (fun i b y => hg.monotone (locGridGame_rank_le hk i b y))
    (fun i y hy => hg (locGridGame_rank_lt hk i y hy)) X

/-- **Exercise 63.1** (O&R, p. 63), the position: `gridHalf k` is the position `½`. -/
theorem exercise_63_1_position {k : ℕ} (hk : 0 < k) : (gridPos k (gridHalf k) : ℝ) = 1 / 2 :=
  (gridPos_eq_half_iff hk _).mpr rfl

/-- The candidates' positions when entry is forced. -/
noncomputable def gridProfileForced (k : ℕ) (s : Fin 2 → Fin (2 * k + 1)) : Fin 2 → LocAction :=
  fun l => some (gridPos k (s l))

/-- **Exercise 63.1** (O&R, p. 63), the variant with forced entry: both players must choose a
grid position. -/
noncomputable def locGridGameForced (k : ℕ) (g : ℝ → ℝ) :
    NormalForm (Fin 2) fun _ => Fin (2 * k + 1) :=
  ⟨fun i s => g (locRank isCitizenCDF_uniform (gridProfileForced k s) i)⟩

/-- **Exercise 63.1** (O&R, p. 63), remark: the answer is the same if entry is forced. The only
outcome that survives iterated elimination of weakly dominated actions is `(½, ½)`. -/
theorem exercise_63_1_forced {k : ℕ} (hk : 0 < k) {g : ℝ → ℝ} (hg : StrictMono g)
    (X : Set (Profile fun _ : Fin 2 => Fin (2 * k + 1))) :
    SurvivesIEWDA (locGridGameForced k g) X ↔ X = {fun _ => gridHalf k} := by
  have hhalf : (gridPos k (gridHalf k) : ℝ) = 1 / 2 := (gridPos_eq_half_iff hk _).mpr rfl
  refine survivesIEWDA_iff_of_dominant _ _ (fun i b y => hg.monotone ?_)
    (fun i y hy => hg ?_) X
  · obtain ⟨j, hji, hall⟩ := exists_other_fin_two i
    have hxi : gridProfileForced k (combine b (gridHalf k)) i = some (gridPos k (gridHalf k)) :=
      by simp only [gridProfileForced, combine_self]
    have hyi : gridProfileForced k (combine b y) i = some (gridPos k y) := by
      simp only [gridProfileForced, combine_self]
    have hcj : ∀ z, gridProfileForced k (combine b z) j = some (gridPos k (b ⟨j, hji⟩)) :=
      fun z => by simp only [gridProfileForced, combine_of_ne _ _ hji]
    by_cases hck : b ⟨j, hji⟩ = gridHalf k
    · rw [locRank_same _ (Ne.symm hji) hall hxi (by rw [hcj, hck])]
      by_cases hyk : y = gridHalf k
      · rw [hyk, locRank_same _ (Ne.symm hji) hall hxi (by rw [hcj, hck])]
      · rw [((locRank_half_vs hji (fun l => (hall l).symm) (by rw [hcj, hck]) hhalf hyi
          (fun h => hyk ((gridPos_eq_half_iff hk y).mp h))).2)]
        norm_num
    · rw [(locRank_half_vs (Ne.symm hji) hall hxi hhalf (hcj _)
        (fun h => hck ((gridPos_eq_half_iff hk _).mp h))).1]
      exact locRank_le_three _ _ _
  · obtain ⟨j, hji, hall⟩ := exists_other_fin_two i
    have hcj : ∀ z, gridProfileForced k (combine (others (fun _ => gridHalf k) i) z) j =
        some (gridPos k (gridHalf k)) :=
      fun z => by simp only [gridProfileForced, combine_of_ne _ _ hji, others_apply]
    have hself : ∀ z, gridProfileForced k (combine (others (fun _ => gridHalf k) i) z) i =
        some (gridPos k z) := fun z => by simp only [gridProfileForced, combine_self]
    rw [locRank_same _ (Ne.symm hji) hall (hself _) (hcj _),
      ((locRank_half_vs hji (fun l => (hall l).symm) (hcj _) hhalf (hself y)
        (fun h => hy ((gridPos_eq_half_iff hk y).mp h))).2)]
    norm_num

/-! ### Exercise 64.1: the Brams–Taylor game (p. 64) -/

/-- **Exercise 64.1** (O&R, p. 64). The payoff of a player who announces `a` when the other
announces `c`: `a` if `a + c ≤ 100`; if `a + c > 100`, `a` if `a < c`, `100 - c` if `a > c`,
and `50` if `a = c`. -/
def btNat (a c : ℕ) : ℕ :=
  if a + c ≤ 100 then a else if a < c then a else if c < a then 100 - c else 50

/-- **Exercise 64.1** (O&R, p. 64), the game: each of two players announces an integer in
`{0, …, 100}` (`Fin 101`); the payoffs are `btNat`. -/
def btGame : NormalForm (Fin 2) fun _ => Fin 101 :=
  ⟨fun i s => (btNat (s i) (s (Fin.rev i)) : ℝ)⟩

/-- With two players, `Fin.rev i` is the other player. -/
theorem fin_two_rev_ne (i : Fin 2) : Fin.rev i ≠ i := by
  fin_cases i <;> decide

/-- The payoff of `(c, x)` in the Brams–Taylor game. -/
theorem btGame_payoff_const (i : Fin 2) (c x : Fin 101) :
    btGame.payoff i (combine (i := i) (fun _ => c) x) = btNat x c := by
  simp only [btGame, combine_self, combine_of_ne _ _ (fin_two_rev_ne i)]

/-- With two players, the others' action vector is a single action. -/
theorem bt_others_eq {i : Fin 2} (b : OthersProfile (fun _ : Fin 2 => Fin 101) i) :
    b = fun _ => b ⟨Fin.rev i, fin_two_rev_ne i⟩ := by
  funext ⟨l, hl⟩
  obtain rfl : l = Fin.rev i := by
    fin_cases i <;> fin_cases l <;> first | rfl | exact absurd rfl hl
  rfl

/-- In the Brams–Taylor game, if both players' action sets are `S`, an action `x` weakly
dominated by `y ∈ S` against the opponent's actions in `S` is weakly dominated. -/
theorem bt_weaklyDominated {i : Fin 2} {S : Set (Fin 101)} {x y : Fin 101} (hy : y ∈ S)
    (hle : ∀ c ∈ S, btNat x c ≤ btNat y c) {c₀ : Fin 101} (hc₀ : c₀ ∈ S)
    (hlt : btNat x c₀ < btNat y c₀) : IsWeaklyDominatedIn btGame (fun _ => S) i x := by
  refine isWeaklyDominatedIn_of_pure _ hy (fun b hb => ?_) ⟨fun _ => c₀, fun _ => hc₀, ?_⟩
  · rw [bt_others_eq b, btGame_payoff_const, btGame_payoff_const]
    exact_mod_cast hle _ (hb _)
  · rw [btGame_payoff_const, btGame_payoff_const]
    exact_mod_cast hlt

/-- In the Brams–Taylor game, if both players' action sets are `S`, a unique best reply in `S`
to some `c ∈ S` is not weakly dominated. -/
theorem bt_not_weaklyDominated {i : Fin 2} {S : Set (Fin 101)} {x c : Fin 101} (hc : c ∈ S)
    (h : ∀ y ∈ S, y ≠ x → btNat y c < btNat x c) :
    ¬IsWeaklyDominatedIn btGame (fun _ => S) i x :=
  not_isWeaklyDominatedIn_of_unique_best _ (b := fun _ => c) (fun _ => hc) fun y hy hyx => by
    rw [btGame_payoff_const, btGame_payoff_const]
    exact_mod_cast h y hy hyx

/-- Each `a ≤ 50` is weakly dominated by `51`. -/
theorem btNat_le_51 (x c : ℕ) (hx : x ≤ 50) : btNat x c ≤ btNat 51 c := by
  unfold btNat
  split_ifs <;> omega

/-- `51` is strictly better than `a ≤ 50` against `0`. -/
theorem btNat_lt_51 (x : ℕ) (hx : x ≤ 50) : btNat x 0 < btNat 51 0 := by
  unfold btNat
  split_ifs <;> omega

/-- For `a ≥ 51`, `a` is the unique best reply to `a + 1`. -/
theorem btNat_lt_succ (x y : ℕ) (hx : 51 ≤ x) (hy : y ≠ x) : btNat y (x + 1) < btNat x (x + 1) := by
  unfold btNat
  split_ifs <;> omega

/-- `100` is the unique best reply to `0` among `{0, …, 100}`. -/
theorem btNat_lt_100 (y : ℕ) (hy : y < 100) : btNat y 0 < btNat 100 0 := by
  unfold btNat
  split_ifs <;> omega

/-- On `{51, …, M}` (`M ≥ 52`), `M` is weakly dominated by `M - 1`. -/
theorem btNat_top_le (M c : ℕ) (hM : 52 ≤ M) (hc : 51 ≤ c) (hcM : c ≤ M) :
    btNat M c ≤ btNat (M - 1) c := by
  unfold btNat
  split_ifs <;> omega

/-- `M - 1` is strictly better than `M` against `M - 1` (`M ≥ 52`). -/
theorem btNat_top_lt (M : ℕ) (hM : 52 ≤ M) : btNat M (M - 1) < btNat (M - 1) (M - 1) := by
  unfold btNat
  split_ifs <;> omega

/-- The set `{51, …, M}`. -/
def btSet (M : ℕ) : Set (Fin 101) :=
  {x | 51 ≤ (x : ℕ) ∧ (x : ℕ) ≤ M}

/-- **Exercise 64.1** (O&R, p. 64), the first stage: the actions `0, …, 50` are weakly dominated
(by `51`), and `51, …, 100` are not (each `a ≤ 99` is the unique best reply to `a + 1`, and
`100` to `0`). -/
theorem iewdaIter_btGame_one : iewdaIter btGame 1 = fun _ => btSet 100 := by
  funext i
  refine Set.ext fun x => ⟨fun hx => ⟨?_, by omega⟩, fun hx => ⟨Set.mem_univ x, ?_⟩⟩
  · by_contra h51
    exact hx.2 (bt_weaklyDominated (y := ⟨51, by norm_num⟩) (Set.mem_univ _)
      (fun c _ => btNat_le_51 _ _ (by omega)) (c₀ := ⟨0, by norm_num⟩) (Set.mem_univ _)
      (btNat_lt_51 _ (by omega)))
  · obtain ⟨h1, h2⟩ := hx
    rcases Nat.lt_or_ge (x : ℕ) 100 with hlt | hge
    · exact bt_not_weaklyDominated (c := ⟨x + 1, by omega⟩) (Set.mem_univ _)
        fun y _ hyx => btNat_lt_succ x y h1 fun h => hyx (Fin.ext h)
    · have hx100 : (x : ℕ) = 100 := by omega
      refine bt_not_weaklyDominated (c := ⟨0, by norm_num⟩) (Set.mem_univ _) fun y _ hyx => ?_
      have hy100 : (y : ℕ) ≠ 100 := fun h => hyx (Fin.ext (h.trans hx100.symm))
      rw [hx100]
      exact btNat_lt_100 y (by have := y.isLt; omega)

/-- A grid number in `{51, …, M}`. -/
theorem mem_btSet_mk {M a : ℕ} (h : a < 101) (h1 : 51 ≤ a) (h2 : a ≤ M) :
    (⟨a, h⟩ : Fin 101) ∈ btSet M :=
  ⟨h1, h2⟩

/-- **Exercise 64.1** (O&R, p. 64), the later stages: on `{51, …, M}` with `52 ≤ M ≤ 100` the
full stage removes exactly `M` (weakly dominated by `M - 1`); every `a < M` is the unique best
reply to `a + 1`. -/
theorem iewdaFullStep_btSet {M : ℕ} (hM : 52 ≤ M) (hM' : M ≤ 100) :
    iewdaFullStep btGame (fun _ => btSet M) = fun _ => btSet (M - 1) := by
  funext i
  refine Set.ext fun x => ⟨fun hx => ⟨hx.1.1, ?_⟩,
    fun hx => ⟨⟨hx.1, hx.2.trans (Nat.sub_le M 1)⟩, ?_⟩⟩
  · by_contra hxM
    have hxM' : (x : ℕ) = M := by have := hx.1.2; omega
    refine hx.2 (bt_weaklyDominated (y := ⟨M - 1, by omega⟩)
      (mem_btSet_mk _ (by omega) (by omega)) (fun c hc => ?_) (c₀ := ⟨M - 1, by omega⟩)
      (mem_btSet_mk _ (by omega) (by omega)) ?_)
    · rw [hxM']
      exact btNat_top_le M c hM hc.1 hc.2
    · rw [hxM']
      exact btNat_top_lt M hM
  · obtain ⟨h1, h2⟩ := hx
    exact bt_not_weaklyDominated (c := ⟨x + 1, by omega⟩)
      (mem_btSet_mk _ (by omega) (by omega))
      fun y _ hyx => btNat_lt_succ x y h1 fun h => hyx (Fin.ext h)

/-- **Exercise 64.1** (O&R, p. 64): after stage `t` (`1 ≤ t ≤ 50`) of the procedure that
removes all weakly dominated actions, each player's set of actions is `{51, …, 101 - t}`. -/
theorem iewdaIter_btGame {t : ℕ} (h1 : 1 ≤ t) (h50 : t ≤ 50) :
    iewdaIter btGame t = fun _ => btSet (101 - t) := by
  induction t, h1 using Nat.le_induction with
  | base => exact iewdaIter_btGame_one
  | succ t ht ih =>
    change iewdaFullStep btGame (iewdaIter btGame t) = _
    rw [ih (by omega), iewdaFullStep_btSet (by omega) (by omega)]
    have e : 101 - t - 1 = 101 - (t + 1) := by omega
    rw [e]

/-- The family `({51}, {51})`. -/
theorem btSet_51 : (fun _ : Fin 2 => btSet 51) = fun j => {(fun _ : Fin 2 =>
    (⟨51, by norm_num⟩ : Fin 101)) j} := by
  funext j
  refine Set.ext fun x => ⟨fun hx => Fin.ext ?_, fun hx => ?_⟩
  · obtain ⟨h1, h2⟩ := hx
    exact le_antisymm h2 h1
  · rw [Set.mem_singleton_iff.mp hx]
    exact mem_btSet_mk _ le_rfl le_rfl

/-- **Exercise 64.1** (O&R, p. 64): the procedure stops after stage `50`, at `{(51, 51)}`. -/
theorem iewdaIter_btGame_fixed : iewdaIter btGame (50 + 1) = iewdaIter btGame 50 := by
  change iewdaFullStep btGame (iewdaIter btGame 50) = _
  rw [iewdaIter_btGame (by norm_num) le_rfl, btSet_51]
  exact iewdaFullStep_eq_self (isIEWDATerminal_singleton _ _)

/-- **Exercise 64.1 (a)** (O&R, p. 64). The Brams–Taylor game is dominance solvable. -/
theorem exercise_64_1_a : IsDominanceSolvable btGame :=
  isDominanceSolvable_of_singleton iewdaIter_btGame_fixed
    (by rw [iewdaIter_btGame (by norm_num) le_rfl]; exact btSet_51)

/-- **Exercise 64.1 (b)** (O&R, p. 64). The set of outcomes surviving the procedure that removes
all weakly dominated actions at each stage is `{(51, 51)}`, with payoffs `(50, 50)`; it is
reached after 50 stages (`iewdaIter_btGame`), and it does not depend on the stage at which the
procedure is stopped once it has stopped (`iewdaIter_eq_of_succ_eq`). -/
theorem exercise_64_1_b :
    Set.univ.pi (iewdaIter btGame 50) = {fun _ => (⟨51, by norm_num⟩ : Fin 101)} ∧
      (∀ T, iewdaIter btGame (T + 1) = iewdaIter btGame T →
        Set.univ.pi (iewdaIter btGame T) = {fun _ => (⟨51, by norm_num⟩ : Fin 101)}) ∧
      ∀ i, btGame.payoff i (fun _ => (⟨51, by norm_num⟩ : Fin 101)) = 50 := by
  have h50 : Set.univ.pi (iewdaIter btGame 50) = {fun _ => (⟨51, by norm_num⟩ : Fin 101)} := by
    rw [iewdaIter_btGame (by norm_num) le_rfl, btSet_51, Set.univ_pi_singleton]
  refine ⟨h50, fun T hT => ?_, fun i => ?_⟩
  · rw [iewdaIter_eq_of_succ_eq hT iewdaIter_btGame_fixed, h50]
  · simp only [btGame, btNat]
    norm_num

end OR.Rationalizability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Never-best responses and strict domination without von Neumann–Morgenstern preferences

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 4, §4.2.1 (p. 60). After the proof
of Lemma 60.1 the book remarks that the argument depends on the players' preferences over
lotteries satisfying the assumptions of von Neumann and Morgenstern, and that otherwise the
properties of being a never-best response and being strictly dominated are not equivalent in
general (claim 4.2 (f)). This module gives an explicit instance.

* The preference: player 1 values a lottery `L` over outcomes by its worst outcome,
  `min_{o ∈ supp L} v(o)` (`worstOutcomeValue`; extreme pessimism). It is a complete preorder
  on lotteries but has no expected-utility representation
  (`worstOutcomeValue_not_expectedUtility`).
* Both Definition 59.1 and Definition 59.2 compare lotteries over outcomes: a belief `μ` and an
  action `r` give the lottery `(r, c)` with `c ∼ μ` (`worstBeliefValue`), and a mixed strategy
  `α` against the column `c` gives the lottery `(r, c)` with `r ∼ α` (`worstMixedValue`). With
  the worst-outcome preference they become `IsWorstCaseNeverBestResponse` and
  `IsWorstCaseStrictlyDominated`.
* The game: player 1 chooses `T, M, C` (`0, 1, 2`), player 2 chooses `L, R` (`0, 1`), and
  player 1's payoffs are `T = (4, 0)`, `M = (2, 0)`, `C = (1, 1)` (`claim42fU₁`; player 2's
  payoffs play no role and are `0`). Under the worst-outcome preference `M` is a never-best
  response (against a belief putting positive probability on `R`, `C` is better; against `L`
  for sure, `T` is better), but no mixed strategy strictly dominates it (a mixed strategy that
  beats `M` at `L` in the worst case must be `T` for sure, which does not beat `M` at `R`):
  `claim_4_2_f`. With expected utility the two notions agree (Lemma 60.1) and indeed `M` is
  strictly dominated by `½T + ½C` (`claim_4_2_f_vNM`).
-/

namespace OR.Rationalizability

open OR.StrategicGames MWG.NoncooperativeGames

/-! ### The worst-outcome preference over lotteries -/

/-- **Claim** (O&R, §4.2.1, p. 60), a preference over lotteries that does not satisfy the
assumptions of von Neumann and Morgenstern: the lottery `L` on outcomes is valued by the payoff
`v` of its worst outcome, `inf_{o ∈ supp L} v(o)`. -/
noncomputable def worstOutcomeValue {O : Type*} (v : O → ℝ) (L : PMF O) : ℝ :=
  sInf (v '' L.support)

/-- With finitely many outcomes, the worst-outcome value is at most the payoff of every outcome
in the support. -/
theorem worstOutcomeValue_le {O : Type*} [Finite O] (v : O → ℝ) (L : PMF O) {o : O}
    (ho : o ∈ L.support) : worstOutcomeValue v L ≤ v o :=
  csInf_le (Set.toFinite _).bddBelow ⟨o, ho, rfl⟩

/-- A lower bound for the payoffs on the support is a lower bound for the worst-outcome
value. -/
theorem le_worstOutcomeValue {O : Type*} (v : O → ℝ) (L : PMF O) {t : ℝ}
    (h : ∀ o ∈ L.support, t ≤ v o) : t ≤ worstOutcomeValue v L :=
  le_csInf (L.support_nonempty.image v) (by rintro _ ⟨o, ho, rfl⟩; exact h o ho)

/-- The worst-outcome value of a degenerate lottery is the payoff of its outcome. -/
theorem worstOutcomeValue_pure {O : Type*} (v : O → ℝ) (o : O) :
    worstOutcomeValue v (PMF.pure o) = v o := by
  rw [worstOutcomeValue, PMF.support_pure, Set.image_singleton, csInf_singleton]

/-- The expected utility `∑ₒ L(o) w(o)` of a lottery on a finite set of outcomes. -/
noncomputable def lotteryExpectedUtility {O : Type*} [Fintype O] (w : O → ℝ) (L : PMF O) : ℝ :=
  ∑ o, (L o).toReal * w o

/-- The expected utility of a degenerate lottery is the utility of its outcome. -/
theorem lotteryExpectedUtility_pure {O : Type*} [Fintype O] (w : O → ℝ) (o : O) :
    lotteryExpectedUtility w (PMF.pure o) = w o := by
  classical
  rw [lotteryExpectedUtility, Finset.sum_eq_single o (fun b _ hb => by simp [PMF.pure_apply, hb])
    (fun h => absurd (Finset.mem_univ o) h)]
  simp

/-! ### The game of claim 4.2 (f) -/

/-- Player 1's payoffs in the game of claim 4.2 (f) (rows `T, M, C` = `0, 1, 2`; columns
`L, R` = `0, 1`): `T = (4, 0)`, `M = (2, 0)`, `C = (1, 1)`. -/
def claim42fU₁ : Fin 3 → Fin 2 → ℝ := ![![4, 0], ![2, 0], ![1, 1]]

/-- Player 2's payoffs in the game of claim 4.2 (f): constant `0` (they play no role). -/
def claim42fU₂ : Fin 3 → Fin 2 → ℝ := fun _ _ => 0

/-- The game of claim 4.2 (f), as a two-player table. -/
def claim42fGame : NormalForm (Fin 2) (MWG.SimultaneousMoveGames.S2 3 2) :=
  MWG.SimultaneousMoveGames.bimatrix claim42fU₁ claim42fU₂

/-- **Claim** (O&R, §4.2.1, p. 60): the worst-outcome value of the lottery over outcomes
induced by the action `r` of player 1 and the belief `μ` about player 2's action. -/
noncomputable def worstBeliefValue {m n : ℕ} (u₁ : Fin m → Fin n → ℝ) (μ : PMF (Fin n))
    (r : Fin m) : ℝ :=
  worstOutcomeValue (Function.uncurry u₁) (μ.map fun c => (r, c))

/-- **Claim** (O&R, §4.2.1, p. 60): the worst-outcome value of the lottery over outcomes
induced by the mixed strategy `α` of player 1 against player 2's action `c`. -/
noncomputable def worstMixedValue {m n : ℕ} (u₁ : Fin m → Fin n → ℝ) (α : PMF (Fin m))
    (c : Fin n) : ℝ :=
  worstOutcomeValue (Function.uncurry u₁) (α.map fun r => (r, c))

/-- **Definition 59.1** (O&R, p. 59) with the worst-outcome preference: player 1's action `r`
is a never-best response if for no belief `μ` is `r` at least as good as every action. -/
def IsWorstCaseNeverBestResponse {m n : ℕ} (u₁ : Fin m → Fin n → ℝ) (r : Fin m) : Prop :=
  ∀ μ : PMF (Fin n), ¬∀ r', worstBeliefValue u₁ μ r' ≤ worstBeliefValue u₁ μ r

/-- **Definition 59.2** (O&R, p. 59) with the worst-outcome preference: player 1's action `r`
is strictly dominated if some mixed strategy `α` gives, against every action `c` of player 2,
a lottery strictly preferred to the outcome `(r, c)`. -/
def IsWorstCaseStrictlyDominated {m n : ℕ} (u₁ : Fin m → Fin n → ℝ) (r : Fin m) : Prop :=
  ∃ α : PMF (Fin m), ∀ c,
    worstOutcomeValue (Function.uncurry u₁) (PMF.pure (r, c)) < worstMixedValue u₁ α c

/-- The worst-outcome value of a belief is at most the payoff against any action in its
support. -/
theorem worstBeliefValue_le {m n : ℕ} (u₁ : Fin m → Fin n → ℝ) (μ : PMF (Fin n)) (r : Fin m)
    {c : Fin n} (hc : c ∈ μ.support) : worstBeliefValue u₁ μ r ≤ u₁ r c :=
  worstOutcomeValue_le _ _ (o := (r, c)) (by rw [PMF.support_map]; exact ⟨c, hc, rfl⟩)

/-- A lower bound for the payoffs against the support of a belief bounds its worst-outcome
value. -/
theorem le_worstBeliefValue {m n : ℕ} (u₁ : Fin m → Fin n → ℝ) (μ : PMF (Fin n)) (r : Fin m)
    {t : ℝ} (h : ∀ c ∈ μ.support, t ≤ u₁ r c) : t ≤ worstBeliefValue u₁ μ r := by
  refine le_worstOutcomeValue _ _ fun o ho => ?_
  rw [PMF.support_map] at ho
  obtain ⟨c, hc, rfl⟩ := ho
  exact h c hc

/-- The worst-outcome value of a mixed strategy is at most the payoff of any action in its
support. -/
theorem worstMixedValue_le {m n : ℕ} (u₁ : Fin m → Fin n → ℝ) (α : PMF (Fin m)) (c : Fin n)
    {r : Fin m} (hr : r ∈ α.support) : worstMixedValue u₁ α c ≤ u₁ r c :=
  worstOutcomeValue_le _ _ (o := (r, c)) (by rw [PMF.support_map]; exact ⟨r, hr, rfl⟩)

/-- **Claim 4.2 (f)** (O&R, §4.2.1, p. 60). If preferences over lotteries do not satisfy the
assumptions of von Neumann and Morgenstern, being a never-best response and being strictly
dominated are not equivalent: in the game `claim42fU₁` (`T = (4, 0)`, `M = (2, 0)`,
`C = (1, 1)`), with player 1 valuing every lottery over outcomes by its worst outcome, `M` is a
never-best response but is not strictly dominated by any mixed strategy. -/
theorem claim_4_2_f :
    IsWorstCaseNeverBestResponse claim42fU₁ 1 ∧ ¬IsWorstCaseStrictlyDominated claim42fU₁ 1 := by
  constructor
  · intro μ hbr
    by_cases hR : (1 : Fin 2) ∈ μ.support
    · -- `C` guarantees `1`, while `M` can yield `0`
      have hM : worstBeliefValue claim42fU₁ μ 1 ≤ 0 :=
        (worstBeliefValue_le claim42fU₁ μ 1 hR).trans_eq (by norm_num [claim42fU₁])
      have hC := le_worstBeliefValue claim42fU₁ μ 2 (t := 1) fun c _ => by
        fin_cases c <;> norm_num [claim42fU₁]
      have := hbr 2
      linarith
    · -- the belief is `L` for sure: `T` yields `4`, `M` yields `2`
      have hL : ∀ c ∈ μ.support, c = 0 := by
        intro c hc
        fin_cases c
        · rfl
        · exact absurd hc hR
      obtain ⟨c₀, hc₀⟩ := μ.support_nonempty
      have h0 : (0 : Fin 2) ∈ μ.support := hL c₀ hc₀ ▸ hc₀
      have hM : worstBeliefValue claim42fU₁ μ 1 ≤ 2 :=
        (worstBeliefValue_le claim42fU₁ μ 1 h0).trans_eq (by norm_num [claim42fU₁])
      have hT := le_worstBeliefValue claim42fU₁ μ 0 (t := 4) fun c hc => by
        rw [hL c hc]
        norm_num [claim42fU₁]
      have := hbr 0
      linarith
  · rintro ⟨α, hα⟩
    simp only [worstOutcomeValue_pure, Function.uncurry_apply_pair] at hα
    -- beating `M` at `L` in the worst case forces every action in the support to be `T`
    have hT : ∀ r ∈ α.support, r = 0 := by
      intro r hr
      have h1 := hα 0
      have h2 := worstMixedValue_le claim42fU₁ α 0 hr
      fin_cases r
      · rfl
      · norm_num [claim42fU₁] at h1 h2
        linarith
      · norm_num [claim42fU₁] at h1 h2
        linarith
    obtain ⟨r₀, hr₀⟩ := α.support_nonempty
    have h0 : (0 : Fin 3) ∈ α.support := hT r₀ hr₀ ▸ hr₀
    -- but `T` does not beat `M` at `R`
    have h1 := hα 1
    have h2 := worstMixedValue_le claim42fU₁ α 1 h0
    norm_num [claim42fU₁] at h1 h2
    linarith

/-- The mixed strategy `½T + ½C` of player 1 in the game of claim 4.2 (f). -/
noncomputable def claim42fHalf : PMF (Fin 3) :=
  vecToPMF ![1 / 2, 0, 1 / 2] ⟨fun y => by fin_cases y <;> norm_num,
    by simp only [Fin.sum_univ_three]; norm_num⟩

/-- **Claim 4.2 (f)** (O&R, §4.2.1, p. 60), the contrast: with expected-utility (vNM)
preferences given by the same payoffs, `M` is strictly dominated (Definition 59.2) by
`½T + ½C`, which yields `(5/2, 1/2) > (2, 0)`; by Lemma 60.1 it is then also a never-best
response, so the two notions agree, as they must. -/
theorem claim_4_2_f_vNM : IsStrictlyDominated claim42fGame 0 (1 : Fin 3) := by
  refine (isStrictlyDominatedIn_univ _ _ _).mp ?_
  refine isStrictlyDominatedIn_bimatrix_zero _ _ _ _ claim42fHalf (fun _ _ => trivial)
    ![1 / 2, 0, 1 / 2] (vecToPMF_apply_toReal _ _) fun c _ => ?_
  simp only [Fin.sum_univ_three]
  fin_cases c <;> norm_num [claim42fU₁]

/-- **Claim 4.2 (f)** (O&R, §4.2.1, p. 60), the preference is not of vNM type: on the outcomes
of the game of claim 4.2 (f), no utility `w` on outcomes represents the worst-outcome
preference over lotteries by expected utility. (The degenerate lotteries force
`w(T, L) > w(C, L) > w(T, R)`; a lottery on `(T, L)` and `(T, R)` with enough weight on
`(T, L)` then has higher expected utility than `(C, L)` but a worse worst outcome.) -/
theorem worstOutcomeValue_not_expectedUtility :
    ¬∃ w : Fin 3 × Fin 2 → ℝ, ∀ L L' : PMF (Fin 3 × Fin 2),
      worstOutcomeValue (Function.uncurry claim42fU₁) L ≤
          worstOutcomeValue (Function.uncurry claim42fU₁) L' ↔
        lotteryExpectedUtility w L ≤ lotteryExpectedUtility w L' := by
  rintro ⟨w, hw⟩
  have hpure : ∀ o o' : Fin 3 × Fin 2, Function.uncurry claim42fU₁ o ≤
      Function.uncurry claim42fU₁ o' ↔ w o ≤ w o' := by
    intro o o'
    have := hw (PMF.pure o) (PMF.pure o')
    rwa [worstOutcomeValue_pure, worstOutcomeValue_pure, lotteryExpectedUtility_pure,
      lotteryExpectedUtility_pure] at this
  have hab : w (2, 0) < w (0, 0) := by
    by_contra h
    have := (hpure (0, 0) (2, 0)).mpr (not_lt.mp h)
    norm_num [claim42fU₁] at this
  have hbc : w (0, 1) < w (2, 0) := by
    by_contra h
    have := (hpure (2, 0) (0, 1)).mpr (not_lt.mp h)
    norm_num [claim42fU₁] at this
  set a := w (0, 0)
  set b := w (0, 1)
  set c := w (2, 0)
  -- the weight on `(T, L)`
  set p : ℝ := ((c - b) / (a - b) + 1) / 2 with hp
  have hab' : 0 < a - b := by linarith
  have hq : (c - b) / (a - b) < 1 := (div_lt_one hab').mpr (by linarith)
  have hq0 : 0 < (c - b) / (a - b) := div_pos (by linarith) hab'
  have hp1 : p < 1 := by rw [hp]; linarith
  have hp0 : 0 < p := by rw [hp]; linarith
  have hpc : c < p * a + (1 - p) * b := by
    have h1 : (c - b) / (a - b) * (a - b) = c - b := div_mul_cancel₀ _ hab'.ne'
    nlinarith
  let τ : Fin 3 × Fin 2 → ℝ := fun o => if o = (0, 0) then p else if o = (0, 1) then 1 - p else 0
  have hτ : IsMixedStrategy τ := by
    refine ⟨fun o => ?_, ?_⟩
    · simp only [τ]
      split_ifs <;> linarith
    · simp only [τ, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
      simp
  let L := vecToPMF τ hτ
  have hEU : lotteryExpectedUtility w L = p * a + (1 - p) * b := by
    simp only [lotteryExpectedUtility, L, vecToPMF_apply_toReal, τ, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fin.sum_univ_two]
    simp [a, b]
  have hsupp : ((0 : Fin 3), (1 : Fin 2)) ∈ L.support := by
    rw [PMF.mem_support_iff]
    intro h0
    have h1 := vecToPMF_apply_toReal τ hτ (0, 1)
    rw [h0] at h1
    simp only [τ] at h1
    norm_num at h1
    linarith
  have hworst := worstOutcomeValue_le (Function.uncurry claim42fU₁) L hsupp
  have hiff := hw (PMF.pure (2, 0)) L
  rw [worstOutcomeValue_pure, lotteryExpectedUtility_pure, hEU] at hiff
  have := hiff.mpr hpc.le
  norm_num [claim42fU₁] at this hworst
  linarith

end OR.Rationalizability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercise 56.4 with beliefs that are probability measures

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 4, §4.1 (pp. 54-56): a belief of
player `i` is a probability measure on `A₋ᵢ`. The library's notion of belief is a probability
mass function (`Belief`, docs/corrections.md item 1), which is exact for finite games. This
module proves Exercise 56.4 (the Cournot duopoly `cournot56` on `[0, 1]`) also with the book's
beliefs: Borel probability measures on the opponent's action set `[0, 1]`.

* `measureBeliefValue2 N j ν y`: in a two-player game whose players share the measurable action
  set `α`, the expected payoff `∫ uⱼ(b, y) dν(b)` of player `j`'s action `y` against the
  probability measure `ν` on the opponent's actions.
* `IsMeasureRationalizingFamily2`, `IsMeasureRationalizable2`: Definition 55.1 with these
  beliefs; the support condition "`supp ν ⊆ Z₋ⱼ`" is `ν(Zₖᶜ) = 0` for the opponent `k` (no
  measurability of `Zₖ` is required, the measure of a set being its outer measure).
* In the Cournot duopoly the expected payoff is affine in the opponent's quantity, so it is
  `y(1 − y) − y∫b dν` (`cournot56_measureBeliefValue`) and the unique best response is
  `(1 − ∫b dν)/2` (`cournot56_measure_br`). The sup/inf argument of `exercise_56_4_subset` then
  applies verbatim: each player's only measure-rationalizable action is `1/3`
  (`exercise_56_4_measure`), so the two notions agree in this game
  (`exercise_56_4_measure_eq_rationalizableSet`).
-/

namespace OR.Rationalizability

open OR.StrategicGames MWG.NoncooperativeGames MeasureTheory

/-! ### Beliefs as probability measures in two-player games -/

/-- In a two-player game whose players share the action set `α`, the profile of the other
players (the opponent) in which the opponent chooses `b`. -/
def oppProfile2 {α : Type*} (j : Fin 2) (b : α) : OthersProfile (fun _ : Fin 2 => α) j :=
  fun _ => b

/-- **Claim** (O&R, §4.1, p. 54), beliefs as probability measures: player `j`'s expected payoff
from the action `y` when his belief about the opponent's action is the measure `ν`,
`∫ uⱼ(b, y) dν(b)`. -/
noncomputable def measureBeliefValue2 {α : Type*} [MeasurableSpace α]
    (N : NormalForm (Fin 2) fun _ => α) (j : Fin 2) (ν : Measure α) (y : α) : ℝ :=
  ∫ b, N.payoff j (combine (oppProfile2 j b) y) ∂ν

/-- **Definition 55.1** (O&R, p. 55) with beliefs that are probability measures, in a
two-player game with common action set `α`: every `x ∈ Zⱼ` is a best response to a probability
measure `ν` on the opponent's actions with `ν(Zₖᶜ) = 0` for the opponent `k`. -/
def IsMeasureRationalizingFamily2 {α : Type*} [MeasurableSpace α]
    (N : NormalForm (Fin 2) fun _ => α) (Z : Fin 2 → Set α) : Prop :=
  ∀ j, ∀ x ∈ Z j, ∃ ν : Measure α, IsProbabilityMeasure ν ∧ (∀ k, k ≠ j → ν (Z k)ᶜ = 0) ∧
    ∀ y, measureBeliefValue2 N j ν y ≤ measureBeliefValue2 N j ν x

/-- **Definition 55.1** (O&R, p. 55) with beliefs that are probability measures: `x` is
rationalizable for player `j` if it lies in `Zⱼ` for a family satisfying
`IsMeasureRationalizingFamily2`. -/
def IsMeasureRationalizable2 {α : Type*} [MeasurableSpace α]
    (N : NormalForm (Fin 2) fun _ => α) (j : Fin 2) (x : α) : Prop :=
  ∃ Z, IsMeasureRationalizingFamily2 N Z ∧ x ∈ Z j

/-! ### Exercise 56.4 with measure-valued beliefs (p. 56) -/

/-- The opponent's quantity is integrable against every probability measure on `[0, 1]`. -/
theorem integrable_unitActions_coe (ν : Measure UnitActions) [IsProbabilityMeasure ν] :
    Integrable (fun b : UnitActions => (b : ℝ)) ν :=
  Integrable.of_bound measurable_subtype_coe.aestronglyMeasurable 1
    (ae_of_all _ fun b => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [b.2.1], b.2.2⟩)

/-- The mean of a probability measure on `[0, 1]` lies in `[0, 1]`. -/
theorem integral_unitActions_mem (ν : Measure UnitActions) [IsProbabilityMeasure ν] :
    ∫ b : UnitActions, (b : ℝ) ∂ν ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun b => b.2.1, ?_⟩
  calc ∫ b : UnitActions, (b : ℝ) ∂ν ≤ ∫ _ : UnitActions, (1 : ℝ) ∂ν :=
        integral_mono_ae (integrable_unitActions_coe ν) (integrable_const 1)
          (ae_of_all _ fun b => b.2.2)
    _ = 1 := by simp

/-- **Exercise 56.4** (O&R, p. 56), measure-valued beliefs: the expected Cournot payoff of the
quantity `y` against a probability measure `ν` on the opponent's quantity is
`y(1 − y) − y∫b dν`; it depends on `ν` only through its mean. -/
theorem cournot56_measureBeliefValue (j : Fin 2) (ν : Measure UnitActions)
    [IsProbabilityMeasure ν] (y : UnitActions) :
    measureBeliefValue2 cournot56 j ν y = y * (1 - y) - y * ∫ b : UnitActions, (b : ℝ) ∂ν := by
  obtain ⟨k, hk⟩ := exists_ne_fin_two j
  unfold measureBeliefValue2
  simp_rw [cournot56_payoff_combine j _ y ⟨k, hk⟩]
  have h : (fun b : UnitActions => (y : ℝ) * (1 - y - (oppProfile2 j b ⟨k, hk⟩ : ℝ))) =
      fun b : UnitActions => (y : ℝ) * (1 - y) - y * (b : ℝ) := by
    funext b
    simp only [oppProfile2]
    ring
  rw [h, integral_sub (integrable_const _) ((integrable_unitActions_coe ν).const_mul _),
    integral_const, integral_const_mul]
  simp

/-- **Exercise 56.4** (O&R, p. 56), measure-valued beliefs: a best response of player `j` to
the probability measure `ν` is `(1 − ∫b dν)/2`. -/
theorem cournot56_measure_br {j : Fin 2} {ν : Measure UnitActions} [IsProbabilityMeasure ν]
    {x : UnitActions} (h : ∀ y, measureBeliefValue2 cournot56 j ν y ≤
      measureBeliefValue2 cournot56 j ν x) :
    (x : ℝ) = (1 - ∫ b : UnitActions, (b : ℝ) ∂ν) / 2 := by
  refine cournot56_argmax (integral_unitActions_mem ν) fun y hy => ?_
  have := h ⟨y, hy⟩
  rwa [cournot56_measureBeliefValue, cournot56_measureBeliefValue] at this

/-- **Exercise 56.4** (O&R, p. 56), measure-valued beliefs, the hard half: no quantity other than
`1/3` is rationalizable when beliefs are Borel probability measures on `[0, 1]`. As in
`exercise_56_4_subset`, with `M` and `m` the supremum and infimum of `Z₁ ∪ Z₂`, every `z ∈ Zⱼ` is
`(1 − E)/2` with `E` the mean of a probability measure concentrated on the opponent's set, so
`M ≤ (1 − m)/2` and `m ≥ (1 − M)/2`, which force `m = M = 1/3`. -/
theorem exercise_56_4_measure_subset (i : Fin 2) :
    {x | IsMeasureRationalizable2 cournot56 i x} ⊆ {cournot56Third} := by
  rintro x ⟨Z, hZ, hx⟩
  let S : Set ℝ := {v | ∃ j, ∃ z ∈ Z j, (z : ℝ) = v}
  have hxS : (x : ℝ) ∈ S := ⟨i, x, hx, rfl⟩
  have hSne : S.Nonempty := ⟨x, hxS⟩
  have hbdd : BddAbove S := ⟨1, by rintro v ⟨j, z, -, rfl⟩; exact z.2.2⟩
  have hbdd' : BddBelow S := ⟨0, by rintro v ⟨j, z, -, rfl⟩; exact z.2.1⟩
  have key : ∀ v ∈ S, (1 - sSup S) / 2 ≤ v ∧ v ≤ (1 - sInf S) / 2 := by
    rintro v ⟨j, z, hz, rfl⟩
    obtain ⟨ν, hν, hsupp, hbr⟩ := hZ j z hz
    obtain ⟨k, hk⟩ := exists_ne_fin_two j
    have hae : ∀ᵐ b ∂ν, b ∈ Z k := ae_iff.mpr (hsupp k hk)
    have hint := integrable_unitActions_coe ν
    have hE1 : ∫ b : UnitActions, (b : ℝ) ∂ν ≤ sSup S := by
      calc ∫ b : UnitActions, (b : ℝ) ∂ν ≤ ∫ _ : UnitActions, sSup S ∂ν :=
            integral_mono_ae hint (integrable_const _)
              (hae.mono fun b hb => le_csSup hbdd ⟨k, b, hb, rfl⟩)
        _ = sSup S := by simp
    have hE2 : sInf S ≤ ∫ b : UnitActions, (b : ℝ) ∂ν := by
      calc sInf S = ∫ _ : UnitActions, sInf S ∂ν := by simp
        _ ≤ ∫ b : UnitActions, (b : ℝ) ∂ν :=
            integral_mono_ae (integrable_const _) hint
              (hae.mono fun b hb => csInf_le hbdd' ⟨k, b, hb, rfl⟩)
    have hz' := cournot56_measure_br hbr
    constructor <;> linarith
  have hM : sSup S ≤ (1 - sInf S) / 2 := csSup_le hSne fun v hv => (key v hv).2
  have hm : (1 - sSup S) / 2 ≤ sInf S := le_csInf hSne fun v hv => (key v hv).1
  have h1 := csInf_le hbdd' hxS
  have h2 := le_csSup hbdd hxS
  refine Set.mem_singleton_iff.mpr (Subtype.ext ?_)
  change (x : ℝ) = 1 / 3
  linarith

/-- **Exercise 56.4** (O&R, p. 56), measure-valued beliefs, the easy half: `1/3` is
rationalizable with `Z₁ = Z₂ = {1/3}`, each rationalized by the point mass at `1/3`. -/
theorem cournot56Third_isMeasureRationalizable2 (i : Fin 2) :
    IsMeasureRationalizable2 cournot56 i cournot56Third := by
  refine ⟨fun _ => {cournot56Third}, fun j x hx => ?_, rfl⟩
  rw [Set.mem_singleton_iff] at hx
  subst hx
  refine ⟨Measure.dirac cournot56Third, inferInstance, fun k _ => ?_, fun y => ?_⟩
  · rw [Measure.dirac_apply, Set.indicator_of_notMem (by simp)]
  · rw [cournot56_measureBeliefValue, cournot56_measureBeliefValue, integral_dirac]
    change (y : ℝ) * (1 - y) - y * (1 / 3) ≤ 1 / 3 * (1 - 1 / 3) - 1 / 3 * (1 / 3)
    nlinarith [sq_nonneg ((y : ℝ) - 1 / 3)]

/-- **Exercise 56.4** (O&R, p. 56), with the book's beliefs (Borel probability measures on the
opponent's action set `[0, 1]`): in the Cournot duopoly each player's only rationalizable action
is `1/3`, his unique Nash equilibrium action (`exercise_56_4_nash`). -/
theorem exercise_56_4_measure (i : Fin 2) :
    {x | IsMeasureRationalizable2 cournot56 i x} = {cournot56Third} :=
  Set.Subset.antisymm (exercise_56_4_measure_subset i)
    (Set.singleton_subset_iff.mpr (cournot56Third_isMeasureRationalizable2 i))

/-- **Exercise 56.4** (O&R, p. 56): in the Cournot duopoly, rationalizability with beliefs that
are probability measures and with the library's beliefs (probability mass functions,
`exercise_56_4`) give the same set of actions. -/
theorem exercise_56_4_measure_eq_rationalizableSet (i : Fin 2) :
    {x | IsMeasureRationalizable2 cournot56 i x} = rationalizableSet cournot56 i := by
  rw [exercise_56_4_measure, exercise_56_4]

end OR.Rationalizability

set_option linter.style.longLine false
#print axioms OR.Rationalizability.Belief
#print axioms OR.Rationalizability.beliefValue
#print axioms OR.Rationalizability.IsBRToBelief
#print axioms OR.Rationalizability.othersSet
#print axioms OR.Rationalizability.othersSet_mono
#print axioms OR.Rationalizability.claim_4_1_b
#print axioms OR.Rationalizability.beliefValue_pure
#print axioms OR.Rationalizability.summable_beliefValue
#print axioms OR.Rationalizability.beliefValue_eq_sum
#print axioms OR.Rationalizability.IsRationalizingFamily
#print axioms OR.Rationalizability.IsRationalizable
#print axioms OR.Rationalizability.rationalizableSet
#print axioms OR.Rationalizability.definition_55_1
#print axioms OR.Rationalizability.claim_4_1_i
#print axioms OR.Rationalizability.claim_4_1_i_iUnion
#print axioms OR.Rationalizability.subset_rationalizableSet
#print axioms OR.Rationalizability.isRationalizingFamily_rationalizableSet
#print axioms OR.Rationalizability.claim_4_1_j
#print axioms OR.Rationalizability.IsWeakBeliefHierarchy
#print axioms OR.Rationalizability.IsWeakBeliefHierarchy.mk
#print axioms OR.Rationalizability.IsWeakBeliefHierarchy.br_first
#print axioms OR.Rationalizability.IsWeakBeliefHierarchy.supp_first
#print axioms OR.Rationalizability.IsWeakBeliefHierarchy.br
#print axioms OR.Rationalizability.IsWeakBeliefHierarchy.supp
#print axioms OR.Rationalizability.IsBeliefHierarchy
#print axioms OR.Rationalizability.IsBeliefHierarchy.mk
#print axioms OR.Rationalizability.IsBeliefHierarchy.toIsWeakBeliefHierarchy
#print axioms OR.Rationalizability.IsBeliefHierarchy.first_self
#print axioms OR.Rationalizability.IsBeliefHierarchy.first_others
#print axioms OR.Rationalizability.IsBeliefHierarchy.later
#print axioms OR.Rationalizability.IsRationalizableHier
#print axioms OR.Rationalizability.definition_54_1
#print axioms OR.Rationalizability.hierarchySets
#print axioms OR.Rationalizability.isBeliefHierarchy_hierarchySets
#print axioms OR.Rationalizability.isRationalizable_of_isWeakBeliefHierarchy
#print axioms OR.Rationalizability.isRationalizableHier_of_isRationalizable
#print axioms OR.Rationalizability.lemma_56_1
#print axioms OR.Rationalizability.claim_4_1_e
#print axioms OR.Rationalizability.zeroPayoffGame
#print axioms OR.Rationalizability.isBRToBelief_zeroPayoffGame
#print axioms OR.Rationalizability.claim_4_1_f
#print axioms OR.Rationalizability.claim_4_1_f_three
#print axioms OR.Rationalizability.claim_4_1_g
#print axioms OR.Rationalizability.claim_4_1_h
#print axioms OR.Rationalizability.illustrationBelief
#print axioms OR.Rationalizability.illustrationBelief_ne_zero
#print axioms OR.Rationalizability.claim_4_1_h_disagree
#print axioms OR.Rationalizability.claim_4_1_h_no_A
#print axioms OR.Rationalizability.IsProductBelief
#print axioms OR.Rationalizability.isProductBelief_pure
#print axioms OR.Rationalizability.support_subset_othersSet_iff_of_prod
#print axioms OR.Rationalizability.IsIndepRationalizingFamily
#print axioms OR.Rationalizability.IsRationalizableIndep
#print axioms OR.Rationalizability.claim_4_1_p
#print axioms OR.Rationalizability.isRationalizable_of_isRationalizableIndep
#print axioms OR.Rationalizability.claim_4_1_b_correlated
#print axioms OR.Rationalizability.isProductBelief_of_two
#print axioms OR.Rationalizability.claim_4_1_o
#print axioms OR.Rationalizability.sum_profile_eq_sum_combine
#print axioms OR.Rationalizability.update_combine
#print axioms OR.Rationalizability.toFullBelief
#print axioms OR.Rationalizability.isBelief_toFullBelief
#print axioms OR.Rationalizability.beliefPayoff_pureMixed
#print axioms OR.Rationalizability.beliefPayoff_eq_sum_pure
#print axioms OR.Rationalizability.beliefPayoff_toFullBelief
#print axioms OR.Rationalizability.othersMarginal
#print axioms OR.Rationalizability.beliefPayoff_eq_beliefValue_othersMarginal
#print axioms OR.Rationalizability.isBRToBelief_iff_toFullBelief
#print axioms OR.Rationalizability.exists_isBRToBelief_iff_isBelief
#print axioms OR.Rationalizability.exists_isBRToBelief_iff_not_mixedStrictlyDominated
#print axioms OR.Rationalizability.mixedPayoff_marginal_eq_beliefPayoff
#print axioms OR.Rationalizability.rationalizableConv_of_isRationalizable_two
#print axioms OR.Rationalizability.claim_4_1_a
#print axioms OR.Rationalizability.mixedValue
#print axioms OR.Rationalizability.mixedValue_pure
#print axioms OR.Rationalizability.mixedValue_eq_sum
#print axioms OR.Rationalizability.pmfToVec
#print axioms OR.Rationalizability.isMixedStrategy_pmfToVec
#print axioms OR.Rationalizability.vecToPMF
#print axioms OR.Rationalizability.vecToPMF_apply_toReal
#print axioms OR.Rationalizability.IsNeverBestResponse
#print axioms OR.Rationalizability.definition_59_1
#print axioms OR.Rationalizability.claim_4_2_b
#print axioms OR.Rationalizability.claim_4_2_c
#print axioms OR.Rationalizability.IsStrictlyDominated
#print axioms OR.Rationalizability.definition_59_2
#print axioms OR.Rationalizability.isStrictlyDominated_of_lt
#print axioms OR.Rationalizability.mixedStrictlyDominated_pureMixed_iff
#print axioms OR.Rationalizability.isStrictlyDominated_iff_mixedStrictlyDominated
#print axioms OR.Rationalizability.lemma_60_1
#print axioms OR.Rationalizability.lemma_60_1_exists_belief
#print axioms OR.Rationalizability.isNeverBestResponse_of_isStrictlyDominated
#print axioms OR.Rationalizability.not_isRationalizable_of_isStrictlyDominated
#print axioms OR.Rationalizability.IsWeaklyDominated
#print axioms OR.Rationalizability.definition_62_1
#print axioms OR.Rationalizability.IsStrictlyDominated.isWeaklyDominated
#print axioms OR.Rationalizability.mixedWeaklyDominated_pureMixed_iff
#print axioms OR.Rationalizability.isWeaklyDominated_iff_mixedWeaklyDominated
#print axioms OR.Rationalizability.IsWeaklyDominatedBy
#print axioms OR.Rationalizability.claim_4_3_a
#print axioms OR.Rationalizability.exists_isWeaklyDominatedBy_iff_weaklyDominated
#print axioms OR.Rationalizability.claim_4_3_b
#print axioms OR.Rationalizability.IsStrictlyDominatedIn
#print axioms OR.Rationalizability.IsWeaklyDominatedIn
#print axioms OR.Rationalizability.isStrictlyDominatedIn_univ
#print axioms OR.Rationalizability.isWeaklyDominatedIn_univ
#print axioms OR.Rationalizability.IsBRToBeliefIn
#print axioms OR.Rationalizability.isBRToBeliefIn_univ
#print axioms OR.Rationalizability.pmfComap
#print axioms OR.Rationalizability.pmfComap_apply
#print axioms OR.Rationalizability.map_apply_of_injective
#print axioms OR.Rationalizability.support_map_subset_range
#print axioms OR.Rationalizability.map_pmfComap
#print axioms OR.Rationalizability.tsum_map_toReal_mul
#print axioms OR.Rationalizability.restrictGame
#print axioms OR.Rationalizability.othersVal
#print axioms OR.Rationalizability.othersVal_injective
#print axioms OR.Rationalizability.range_othersVal
#print axioms OR.Rationalizability.restrictGame_payoff_combine
#print axioms OR.Rationalizability.beliefValue_restrictGame
#print axioms OR.Rationalizability.mixedValue_restrictGame
#print axioms OR.Rationalizability.lemma_60_1_in
#print axioms OR.Rationalizability.IsIESDAStep
#print axioms OR.Rationalizability.IsIESDATerminal
#print axioms OR.Rationalizability.IsIESDAChain
#print axioms OR.Rationalizability.IsIESDAChain.mk
#print axioms OR.Rationalizability.IsIESDAChain.start
#print axioms OR.Rationalizability.IsIESDAChain.step
#print axioms OR.Rationalizability.IsIESDAChain.terminal
#print axioms OR.Rationalizability.SurvivesIESDAFamily
#print axioms OR.Rationalizability.SurvivesIESDA
#print axioms OR.Rationalizability.definition_60_2
#print axioms OR.Rationalizability.IsIESDAChain.subset
#print axioms OR.Rationalizability.subset_of_isIESDAChain
#print axioms OR.Rationalizability.isRationalizingFamily_of_isIESDAChain
#print axioms OR.Rationalizability.proposition_61_2_family
#print axioms OR.Rationalizability.proposition_61_2_set
#print axioms OR.Rationalizability.iesdaFullStep
#print axioms OR.Rationalizability.iesdaIter
#print axioms OR.Rationalizability.isIESDAStep_iesdaFullStep
#print axioms OR.Rationalizability.exists_iesdaIter_succ_eq
#print axioms OR.Rationalizability.claim_4_2_h
#print axioms OR.Rationalizability.claim_4_2_h_nonempty
#print axioms OR.Rationalizability.survivesIESDA_rationalizableSet
#print axioms OR.Rationalizability.rationalizableSet_nonempty
#print axioms OR.Rationalizability.proposition_61_2
#print axioms OR.Rationalizability.claim_4_2_g
#print axioms OR.Rationalizability.reflTransGen_iff_exists_chain
#print axioms OR.Rationalizability.isStrictlyDominatedIn_iff_msd
#print axioms OR.Rationalizability.isIESDAStep_iff_msdStep
#print axioms OR.Rationalizability.isIESDATerminal_iff_msdTerminal
#print axioms OR.Rationalizability.survivesIESDAFamily_iff_msd
#print axioms OR.Rationalizability.claim_4_1_o_rationalizableConv
#print axioms OR.Rationalizability.claim_4_1_o_two_players
#print axioms OR.Rationalizability.isIESDATerminal_singleton
#print axioms OR.Rationalizability.bimatrix_payoff_combine_zero
#print axioms OR.Rationalizability.bimatrix_payoff_combine_one
#print axioms OR.Rationalizability.bimatrix_mixedValue_zero
#print axioms OR.Rationalizability.isStrictlyDominatedIn_bimatrix_zero
#print axioms OR.Rationalizability.isStrictlyDominatedIn_bimatrix_zero_pure
#print axioms OR.Rationalizability.isStrictlyDominatedIn_bimatrix_one_pure
#print axioms OR.Rationalizability.fig61U₁
#print axioms OR.Rationalizability.fig61U₂
#print axioms OR.Rationalizability.fig61Game
#print axioms OR.Rationalizability.sets2
#print axioms OR.Rationalizability.fig61Chain
#print axioms OR.Rationalizability.fig61Half
#print axioms OR.Rationalizability.fig61Chain_three
#print axioms OR.Rationalizability.isIESDAChain_fig61Chain
#print axioms OR.Rationalizability.example_61_1
#print axioms OR.Rationalizability.claim_4_2_e
#print axioms OR.Rationalizability.fig58Actions
#print axioms OR.Rationalizability.fig58Table
#print axioms OR.Rationalizability.fig58Game
#print axioms OR.Rationalizability.fig58Prof
#print axioms OR.Rationalizability.fig58Others
#print axioms OR.Rationalizability.fig58Others_zero
#print axioms OR.Rationalizability.fig58Others_one
#print axioms OR.Rationalizability.fig58OthersEquiv
#print axioms OR.Rationalizability.fig58OthersEquiv_symm_apply
#print axioms OR.Rationalizability.fig58Game_payoff_prof
#print axioms OR.Rationalizability.update_fig58Prof_zero
#print axioms OR.Rationalizability.update_fig58Prof_one
#print axioms OR.Rationalizability.fig58Game_payoff_two
#print axioms OR.Rationalizability.fig58_beliefValue
#print axioms OR.Rationalizability.fig58_sum_belief
#print axioms OR.Rationalizability.fig58Z
#print axioms OR.Rationalizability.fig58Diag
#print axioms OR.Rationalizability.fig58Diag_injective
#print axioms OR.Rationalizability.fig58CorrBelief
#print axioms OR.Rationalizability.fig58_beliefValue_corr
#print axioms OR.Rationalizability.fig58_isBRToBelief_corr
#print axioms OR.Rationalizability.fig58_br_zero
#print axioms OR.Rationalizability.fig58_br_one
#print axioms OR.Rationalizability.fig58_br_two
#print axioms OR.Rationalizability.fig58_isRationalizable_M2
#print axioms OR.Rationalizability.fig58_not_isBRToBelief_of_isProductBelief
#print axioms OR.Rationalizability.fig58_not_isRationalizableIndep_M2
#print axioms OR.Rationalizability.claim_4_1_o_three_players_differ
#print axioms OR.Rationalizability.claim_4_1_o_three_players_exists
#print axioms OR.Rationalizability.isRationalizingFamily_of_pure
#print axioms OR.Rationalizability.isIESDATerminal_of_isRationalizingFamily
#print axioms OR.Rationalizability.sum_filter_eq_sum_combine
#print axioms OR.Rationalizability.isRationalizable_of_isObedient
#print axioms OR.Rationalizability.lemma_56_2
#print axioms OR.Rationalizability.lemma_56_2_marginal
#print axioms OR.Rationalizability.claim_4_1_k
#print axioms OR.Rationalizability.payoffTable_payoff_combine_zero
#print axioms OR.Rationalizability.payoffTable_payoff_combine_one
#print axioms OR.Rationalizability.rationalizableSet_payoffTable_eq_univ
#print axioms OR.Rationalizability.claim_4_1_l
#print axioms OR.Rationalizability.claim_4_1_m
#print axioms OR.Rationalizability.isRationalizingFamily_sets2
#print axioms OR.Rationalizability.exercise_56_3_family
#print axioms OR.Rationalizability.exr563Chain
#print axioms OR.Rationalizability.isIESDAChain_exr563Chain
#print axioms OR.Rationalizability.exercise_56_3
#print axioms OR.Rationalizability.exercise_56_3_iff_mwg
#print axioms OR.Rationalizability.exercise_56_5_subset
#print axioms OR.Rationalizability.exercise_56_5
#print axioms OR.Rationalizability.exercise_56_5_one_player
#print axioms OR.Rationalizability.exercise_56_5_printed_false
#print axioms OR.Rationalizability.fig58_isBRToBelief_zero
#print axioms OR.Rationalizability.fig58_isBRToBelief_one
#print axioms OR.Rationalizability.claim_4_1_q
#print axioms OR.Rationalizability.claim_4_1_r
#print axioms OR.Rationalizability.claim_4_1_s
#print axioms OR.Rationalizability.claim_4_2_i
#print axioms OR.Rationalizability.fig58_isRationalizingFamily_univ
#print axioms OR.Rationalizability.fig58_isIESDATerminal_univ
#print axioms OR.Rationalizability.claim_4_2_j
#print axioms OR.Rationalizability.pmf_tsum_toReal
#print axioms OR.Rationalizability.summable_pmf_toReal_mul
#print axioms OR.Rationalizability.le_tsum_pmf
#print axioms OR.Rationalizability.tsum_pmf_le
#print axioms OR.Rationalizability.tsum_pmf_eq_of_support
#print axioms OR.Rationalizability.UnitActions
#print axioms OR.Rationalizability.exists_ne_fin_two
#print axioms OR.Rationalizability.cournot56
#print axioms OR.Rationalizability.cournot56Third
#print axioms OR.Rationalizability.cournot56_payoff_combine
#print axioms OR.Rationalizability.tsum_pmf_cournot
#print axioms OR.Rationalizability.cournot56_argmax
#print axioms OR.Rationalizability.cournot56_br
#print axioms OR.Rationalizability.exercise_56_4_nash
#print axioms OR.Rationalizability.exercise_56_4_subset
#print axioms OR.Rationalizability.exercise_56_4
#print axioms OR.Rationalizability.location57
#print axioms OR.Rationalizability.location57_payoff_combine
#print axioms OR.Rationalizability.exercise_57_1_a
#print axioms OR.Rationalizability.exercise_57_1_b
#print axioms OR.Rationalizability.IsDistRationalizingFamily
#print axioms OR.Rationalizability.IsDistRationalizable
#print axioms OR.Rationalizability.isRationalizable_of_isDistRationalizable
#print axioms OR.Rationalizability.location57_descent
#print axioms OR.Rationalizability.exercise_57_1_c
#print axioms OR.Rationalizability.exercise_57_1_d
#print axioms OR.Rationalizability.exercise_57_1_literal_vacuous
#print axioms OR.Rationalizability.IsIEWDAStep
#print axioms OR.Rationalizability.IsIEWDATerminal
#print axioms OR.Rationalizability.IsIEWDAChain
#print axioms OR.Rationalizability.IsIEWDAChain.mk
#print axioms OR.Rationalizability.IsIEWDAChain.start
#print axioms OR.Rationalizability.IsIEWDAChain.step
#print axioms OR.Rationalizability.IsIEWDAChain.terminal
#print axioms OR.Rationalizability.SurvivesIEWDAFamily
#print axioms OR.Rationalizability.SurvivesIEWDA
#print axioms OR.Rationalizability.claim_4_3_d
#print axioms OR.Rationalizability.IsIEWDAChain.subset
#print axioms OR.Rationalizability.iewdaFullStep
#print axioms OR.Rationalizability.iewdaIter
#print axioms OR.Rationalizability.isIEWDAStep_iewdaFullStep
#print axioms OR.Rationalizability.iewdaFullStep_eq_self
#print axioms OR.Rationalizability.isIEWDATerminal_of_succ_eq
#print axioms OR.Rationalizability.isIEWDAChain_iewdaIter
#print axioms OR.Rationalizability.iewdaIter_add_of_succ_eq
#print axioms OR.Rationalizability.iewdaIter_eq_of_succ_eq
#print axioms OR.Rationalizability.exists_iewdaIter_succ_eq
#print axioms OR.Rationalizability.exists_survivesIEWDA
#print axioms OR.Rationalizability.isWeaklyDominatedIn_of_pure
#print axioms OR.Rationalizability.sum_toReal_pmf
#print axioms OR.Rationalizability.mixedValue_le_of_support
#print axioms OR.Rationalizability.not_isWeaklyDominatedIn_of_forall_le
#print axioms OR.Rationalizability.not_isWeaklyDominatedIn_of_unique_best
#print axioms OR.Rationalizability.isIEWDATerminal_singleton
#print axioms OR.Rationalizability.dominantChain
#print axioms OR.Rationalizability.survivesIEWDAFamily_iff_of_dominant
#print axioms OR.Rationalizability.survivesIEWDA_iff_of_dominant
#print axioms OR.Rationalizability.others_pp_mem_zero
#print axioms OR.Rationalizability.others_pp_mem_one
#print axioms OR.Rationalizability.isWeaklyDominatedIn_bimatrix_zero
#print axioms OR.Rationalizability.isWeaklyDominatedIn_bimatrix_one
#print axioms OR.Rationalizability.not_isWeaklyDominatedIn_bimatrix_zero
#print axioms OR.Rationalizability.not_isWeaklyDominatedIn_bimatrix_one
#print axioms OR.Rationalizability.not_isWeaklyDominatedIn_bimatrix_zero_unique
#print axioms OR.Rationalizability.not_isWeaklyDominatedIn_bimatrix_one_unique
#print axioms OR.Rationalizability.sets2_singleton
#print axioms OR.Rationalizability.fig63U₁
#print axioms OR.Rationalizability.fig63U₂
#print axioms OR.Rationalizability.fig63Game
#print axioms OR.Rationalizability.fig63ChainTL
#print axioms OR.Rationalizability.fig63ChainBR
#print axioms OR.Rationalizability.isIEWDAChain_fig63ChainTL
#print axioms OR.Rationalizability.isIEWDAChain_fig63ChainBR
#print axioms OR.Rationalizability.claim_4_3_e
#print axioms OR.Rationalizability.IsDominanceSolvable
#print axioms OR.Rationalizability.isDominanceSolvable_iff
#print axioms OR.Rationalizability.isDominanceSolvable_of_singleton
#print axioms OR.Rationalizability.ex632U₁
#print axioms OR.Rationalizability.ex632U₂
#print axioms OR.Rationalizability.ex632Game
#print axioms OR.Rationalizability.iewdaIter_ex632Game_one
#print axioms OR.Rationalizability.iewdaIter_ex632Game_two
#print axioms OR.Rationalizability.ex632ChainR
#print axioms OR.Rationalizability.isIEWDAChain_ex632ChainR
#print axioms OR.Rationalizability.exercise_63_2
#print axioms OR.Rationalizability.IsMixedWeaklyDominated
#print axioms OR.Rationalizability.isMixedWeaklyDominated_pure_iff
#print axioms OR.Rationalizability.mixedBeliefValue
#print axioms OR.Rationalizability.mixedBeliefValue_pure
#print axioms OR.Rationalizability.exercise_64_2
#print axioms OR.Rationalizability.exercise_64_2_converse
#print axioms OR.Rationalizability.exercise_64_2_iff
#print axioms OR.Rationalizability.exercise_64_2_action
#print axioms OR.Rationalizability.exercise_64_2_needs_nonempty
#print axioms OR.Rationalizability.claim_4_3_g
#print axioms OR.Rationalizability.locCount_eq_one
#print axioms OR.Rationalizability.locRank_le_three
#print axioms OR.Rationalizability.locRank_alone
#print axioms OR.Rationalizability.locRank_same
#print axioms OR.Rationalizability.locVotes_two_of_lt
#print axioms OR.Rationalizability.locRank_half_vs
#print axioms OR.Rationalizability.gridPos
#print axioms OR.Rationalizability.gridHalf
#print axioms OR.Rationalizability.gridPos_eq_half_iff
#print axioms OR.Rationalizability.gridProfile
#print axioms OR.Rationalizability.locGridGame
#print axioms OR.Rationalizability.locGridGame_payoff_le_iff
#print axioms OR.Rationalizability.exists_other_fin_two
#print axioms OR.Rationalizability.gridProfile_combine_self
#print axioms OR.Rationalizability.gridProfile_combine_ne
#print axioms OR.Rationalizability.locGridGame_rank_le
#print axioms OR.Rationalizability.locGridGame_rank_lt
#print axioms OR.Rationalizability.exercise_63_1
#print axioms OR.Rationalizability.exercise_63_1_position
#print axioms OR.Rationalizability.gridProfileForced
#print axioms OR.Rationalizability.locGridGameForced
#print axioms OR.Rationalizability.exercise_63_1_forced
#print axioms OR.Rationalizability.btNat
#print axioms OR.Rationalizability.btGame
#print axioms OR.Rationalizability.fin_two_rev_ne
#print axioms OR.Rationalizability.btGame_payoff_const
#print axioms OR.Rationalizability.bt_others_eq
#print axioms OR.Rationalizability.bt_weaklyDominated
#print axioms OR.Rationalizability.bt_not_weaklyDominated
#print axioms OR.Rationalizability.btNat_le_51
#print axioms OR.Rationalizability.btNat_lt_51
#print axioms OR.Rationalizability.btNat_lt_succ
#print axioms OR.Rationalizability.btNat_lt_100
#print axioms OR.Rationalizability.btNat_top_le
#print axioms OR.Rationalizability.btNat_top_lt
#print axioms OR.Rationalizability.btSet
#print axioms OR.Rationalizability.iewdaIter_btGame_one
#print axioms OR.Rationalizability.mem_btSet_mk
#print axioms OR.Rationalizability.iewdaFullStep_btSet
#print axioms OR.Rationalizability.iewdaIter_btGame
#print axioms OR.Rationalizability.btSet_51
#print axioms OR.Rationalizability.iewdaIter_btGame_fixed
#print axioms OR.Rationalizability.exercise_64_1_a
#print axioms OR.Rationalizability.exercise_64_1_b
#print axioms OR.Rationalizability.worstOutcomeValue
#print axioms OR.Rationalizability.worstOutcomeValue_le
#print axioms OR.Rationalizability.le_worstOutcomeValue
#print axioms OR.Rationalizability.worstOutcomeValue_pure
#print axioms OR.Rationalizability.lotteryExpectedUtility
#print axioms OR.Rationalizability.lotteryExpectedUtility_pure
#print axioms OR.Rationalizability.claim42fU₁
#print axioms OR.Rationalizability.claim42fU₂
#print axioms OR.Rationalizability.claim42fGame
#print axioms OR.Rationalizability.worstBeliefValue
#print axioms OR.Rationalizability.worstMixedValue
#print axioms OR.Rationalizability.IsWorstCaseNeverBestResponse
#print axioms OR.Rationalizability.IsWorstCaseStrictlyDominated
#print axioms OR.Rationalizability.worstBeliefValue_le
#print axioms OR.Rationalizability.le_worstBeliefValue
#print axioms OR.Rationalizability.worstMixedValue_le
#print axioms OR.Rationalizability.claim_4_2_f
#print axioms OR.Rationalizability.claim42fHalf
#print axioms OR.Rationalizability.claim_4_2_f_vNM
#print axioms OR.Rationalizability.worstOutcomeValue_not_expectedUtility
#print axioms OR.Rationalizability.oppProfile2
#print axioms OR.Rationalizability.measureBeliefValue2
#print axioms OR.Rationalizability.IsMeasureRationalizingFamily2
#print axioms OR.Rationalizability.IsMeasureRationalizable2
#print axioms OR.Rationalizability.integrable_unitActions_coe
#print axioms OR.Rationalizability.integral_unitActions_mem
#print axioms OR.Rationalizability.cournot56_measureBeliefValue
#print axioms OR.Rationalizability.cournot56_measure_br
#print axioms OR.Rationalizability.exercise_56_4_measure_subset
#print axioms OR.Rationalizability.cournot56Third_isMeasureRationalizable2
#print axioms OR.Rationalizability.exercise_56_4_measure
#print axioms OR.Rationalizability.exercise_56_4_measure_eq_rationalizableSet
