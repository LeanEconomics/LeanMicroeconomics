/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORStrategicGames.NashEquilibrium
import MWGSimultaneousMoveGames.TwoPlayerConverse
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Distributions.Uniform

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
