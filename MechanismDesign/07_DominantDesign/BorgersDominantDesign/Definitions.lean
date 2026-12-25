/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersIncentiveCompatibility.Definitions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card

/-!
# Dominant strategy mechanisms: definitions

Börgers, *An Introduction to the Theory of Mechanism Design*, Chapter 7 (pp. 130-138).

There are agents `ι`, a set `A` of alternatives and for each agent `i` a set `Θ i` of types. If the
alternative `a` is chosen and agent `i` pays `tᵢ`, the utility of `i` is `u i a θᵢ - tᵢ`. A direct
mechanism is a decision rule `q : (∀ i, Θ i) → A` with transfer rules
`t : ι → (∀ i, Θ i) → ℝ`, where `t i θ` is the payment of agent `i`.

The type vector `(θᵢ', θ₋ᵢ)` is `Function.update θ i θᵢ'`, and `Θ₋ᵢ` is `Others Θ i`.
Definitions 7.1-7.8 are in this module; the results are in the later modules.
-/

namespace Borgers.DominantDesign

variable {ι A : Type*} {Θ : ι → Type*}

/-! ## Type vectors without the type of one agent -/

/-- The set `Θ₋ᵢ` of the type vectors of the agents other than `i` (Börgers, p. 131). -/
abbrev Others (Θ : ι → Type*) (i : ι) : Type _ := (j : {j : ι // j ≠ i}) → Θ j

/-- The vector `θ₋ᵢ` obtained from `θ` by leaving out the type of `i` (Börgers, p. 131). -/
def others (i : ι) (θ : (j : ι) → Θ j) : Others Θ i := fun j => θ j

@[simp]
theorem others_apply (i : ι) (θ : (j : ι) → Θ j) (j : {j : ι // j ≠ i}) : others i θ j = θ j := rfl

@[simp]
theorem others_update [DecidableEq ι] (i : ι) (θ : (j : ι) → Θ j) (x : Θ i) :
    others i (Function.update θ i x) = others i θ :=
  funext fun j => Function.update_of_ne j.2 _ _

/-- Two type vectors with the same `θ₋ᵢ` have the same sections in the type of `i`. -/
theorem update_eq_of_others_eq [DecidableEq ι] {i : ι} {θ θ' : (j : ι) → Θ j}
    (h : others i θ = others i θ') (x : Θ i) :
    Function.update θ i x = Function.update θ' i x := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    exact congrFun h ⟨j, hj⟩

/-- A function of the type vector does not depend on the type of `i` if and only if it is a function
of `θ₋ᵢ`. -/
theorem exists_others_iff [DecidableEq ι] {Y : Type*} [Nonempty Y] (i : ι)
    (h : ((j : ι) → Θ j) → Y) :
    (∀ θ (x : Θ i), h (Function.update θ i x) = h θ) ↔
      ∃ τ : Others Θ i → Y, ∀ θ, h θ = τ (others i θ) := by
  classical
  constructor
  · intro hh
    refine ⟨fun η => if e : ∃ θ, others i θ = η then h e.choose else Classical.arbitrary Y,
      fun θ => ?_⟩
    have e : ∃ θ', others i θ' = others i θ := ⟨θ, rfl⟩
    simp only [e, ↓reduceDIte]
    rw [← hh e.choose (θ i), update_eq_of_others_eq e.choose_spec,
      Function.update_eq_self]
  · rintro ⟨τ, hτ⟩ θ x
    rw [hτ, hτ, others_update]

/-! ## Direct mechanisms and incentive compatibility -/

/-- **Definitions 7.1 and 7.2** (Börgers, p. 131). The direct mechanism `(q, t₁, …, t_N)` is
dominant strategy incentive-compatible: whatever the types of the others, no agent gains by
reporting another type. -/
def IsDSIC [DecidableEq ι] (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A)
    (t : ι → ((i : ι) → Θ i) → ℝ) : Prop :=
  ∀ θ i (x : Θ i), u i (q (Function.update θ i x)) (θ i) - t i (Function.update θ i x) ≤
    u i (q θ) (θ i) - t i θ

/-- The decision rule `q` is part of a dominant strategy incentive-compatible direct mechanism
(Börgers, p. 131). -/
def DSImplementable [DecidableEq ι] (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) :
    Prop :=
  ∃ t : ι → ((i : ι) → Θ i) → ℝ, IsDSIC u q t

/-- The rule faced by agent `i` when the others report `θ₋ᵢ`: it maps the report `x` of `i` to
`q (x, θ₋ᵢ)`. -/
def sectionRule [DecidableEq ι] {Y : Type*} (q : ((i : ι) → Θ i) → Y) (i : ι)
    (θ : (i : ι) → Θ i) : Θ i → Y :=
  fun x => q (Function.update θ i x)

/-- The rule `q` is weakly monotone in the type of every agent (Börgers, Proposition 7.5,
p. 135). -/
def WeaklyMonotoneInEach [DecidableEq ι] (u : (i : ι) → A → Θ i → ℝ)
    (q : ((i : ι) → Θ i) → A) : Prop :=
  ∀ i θ, IncentiveCompatibility.WeaklyMonotone (u i) (sectionRule q i θ)

/-! ## Efficiency and VCG mechanisms -/

/-- **Definition 7.3** (Börgers, p. 132). The decision rule `q` is efficient: it maximises the sum
of the agents' utilities at every type vector. -/
def IsEfficient [Fintype ι] (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) : Prop :=
  ∀ θ a, ∑ i, u i a (θ i) ≤ ∑ i, u i (q θ) (θ i)

/-- **Definition 7.4** (Börgers, p. 133), the payments: agent `i` receives the sum of the utilities
of the others and pays an amount which depends only on the types of the others. -/
def HasVCGTransfers [Fintype ι] [DecidableEq ι] (u : (i : ι) → A → Θ i → ℝ)
    (q : ((i : ι) → Θ i) → A) (t : ι → ((i : ι) → Θ i) → ℝ) : Prop :=
  ∀ i, ∃ τ : Others Θ i → ℝ, ∀ θ,
    t i θ = -∑ j ∈ Finset.univ.erase i, u j (q θ) (θ j) + τ (others i θ)

/-- **Definition 7.4** (Börgers, p. 133). The direct mechanism `(q, t)` is a Vickrey-Clarke-Groves
mechanism. -/
def IsVCG [Fintype ι] [DecidableEq ι] (u : (i : ι) → A → Θ i → ℝ)
    (q : ((i : ι) → Θ i) → A) (t : ι → ((i : ι) → Θ i) → ℝ) : Prop :=
  IsEfficient u q ∧ HasVCGTransfers u q t

/-! ## Positive association of differences -/

/-- **Definition 7.5** (Börgers, p. 135). The rule `q` satisfies positive association of differences
(PAD): if `a` is chosen at `θ` and the utility difference between `a` and every other alternative is
strictly larger at `θ'` for every agent, then `a` is chosen at `θ'`. -/
def SatisfiesPAD (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) : Prop :=
  ∀ θ θ' a, q θ = a →
    (∀ i b, b ≠ a → u i a (θ i) - u i b (θ i) < u i a (θ' i) - u i b (θ' i)) → q θ' = a

/-- **Definition 7.6** (Börgers, p. 135). The rule `q` is flexible: its range has at least three
elements. -/
def IsFlexible (q : ((i : ι) → Θ i) → A) : Prop := 3 ≤ (Set.range q).encard

/-- The domain condition of Propositions 7.6 and 7.7 (Börgers, pp. 135-136): every vector of
utilities of the alternatives is the utility of some type, for every agent. -/
def UnrestrictedDomain (u : (i : ι) → A → Θ i → ℝ) : Prop :=
  ∀ i (v : A → ℝ), ∃ x : Θ i, ∀ a, u i a x = v a

/-- The weighted utilitarian criterion with bias of Proposition 7.7 (Börgers, p. 136):
`∑ᵢ kᵢ uᵢ(a, θᵢ) + F(a)`. -/
def weightedWelfare [Fintype ι] (u : (i : ι) → A → Θ i → ℝ) (k : ι → ℝ) (F : A → ℝ)
    (θ : (i : ι) → Θ i) (a : A) : ℝ :=
  ∑ i, k i * u i a (θ i) + F a

/-- The rule `q` maximises the weighted criterion with weights `k` and bias `F` over the set `B` of
alternatives at every type vector. The book (Proposition 7.7, p. 136) takes all alternatives as `B`;
the corrected statement takes the range of `q`. -/
def IsAffineMaximizerOn [Fintype ι] (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A)
    (B : Set A) (k : ι → ℝ) (F : A → ℝ) : Prop :=
  ∀ θ, ∀ a ∈ B, weightedWelfare u k F θ a ≤ weightedWelfare u k F θ (q θ)

/-- **Roberts' theorem** (Börgers, Proposition 7.7, p. 136), the corrected statement for the
utilities `u`. If there are finitely many alternatives and the domain is unrestricted, then for
every flexible rule which satisfies PAD there are weights `kᵢ ≥ 0`, not all zero, and a bias `F`
such that the rule maximises `∑ᵢ kᵢ uᵢ(a, θᵢ) + F(a)` over *its range*. This is a definition;
the book cites the result without proof, and it is proved in `../10_RobertsHylland` as
`Borgers.RobertsHylland.robertsStatement`. The converse is
`proposition_7_7_converse`, and `robertsStatement_of_surjective` reduces the statement to surjective
rules on utility functions. -/
def RobertsStatement [Fintype ι] (u : (i : ι) → A → Θ i → ℝ) : Prop :=
  Finite A → UnrestrictedDomain u → ∀ q : ((i : ι) → Θ i) → A, IsFlexible q → SatisfiesPAD u q →
    ∃ (k : ι → ℝ) (F : A → ℝ), (∀ i, 0 ≤ k i) ∧ (∃ i, 0 < k i) ∧
      IsAffineMaximizerOn u q (Set.range q) k F

/-! ## Individual rationality and budget balance -/

/-- **Definition 7.7** (Börgers, p. 137), for one agent `i` with outside option `a`. -/
def IsExPostIRFor (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A)
    (t : ι → ((i : ι) → Θ i) → ℝ) (i : ι) (a : A) : Prop :=
  ∀ θ, u i a (θ i) ≤ u i (q θ) (θ i) - t i θ

/-- **Definition 7.7** (Börgers, p. 137). The direct mechanism is ex post individually rational with
respect to the outside options `(a₁, …, a_N)`. -/
def IsExPostIR (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A)
    (t : ι → ((i : ι) → Θ i) → ℝ) (a : ι → A) : Prop :=
  ∀ i, IsExPostIRFor u q t i (a i)

/-- **Definition 7.8** (Börgers, p. 138). The direct mechanism is ex post budget balanced: the
transfers add up to zero at every type vector. -/
def IsBudgetBalanced [Fintype ι] (t : ι → ((i : ι) → Θ i) → ℝ) : Prop := ∀ θ, ∑ i, t i θ = 0

/-! ## First consequences -/

/-- Incentive compatibility in dominant strategies is incentive compatibility in the sense of
Chapter 5 for every agent and all types of the others. -/
theorem isDSIC_iff_sections [DecidableEq ι] {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} {t : ι → ((i : ι) → Θ i) → ℝ} :
    IsDSIC u q t ↔ ∀ i θ, IncentiveCompatibility.IsIncentiveCompatible (u i) (sectionRule q i θ)
      (sectionRule (t i) i θ) := by
  constructor
  · intro h i θ x y
    simpa [sectionRule] using h (Function.update θ i x) i y
  · intro h θ i x
    simpa [sectionRule] using h i θ (θ i) x

/-- A rule is implementable in dominant strategies if and only if all its sections are implementable
in the sense of Chapter 5: the transfers for the different `θ₋ᵢ` can be chosen separately. -/
theorem dsImplementable_iff_sections [DecidableEq ι] {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} :
    DSImplementable u q ↔
      ∀ i θ, IncentiveCompatibility.Implementable (u i) (sectionRule q i θ) := by
  classical
  constructor
  · rintro ⟨t, ht⟩ i θ
    exact ⟨_, isDSIC_iff_sections.1 ht i θ⟩
  · intro h
    choose T hT using h
    refine ⟨fun i θ => if e : ∃ θ', others i θ' = others i θ then T i e.choose (θ i) else 0,
      isDSIC_iff_sections.2 fun i θ x y => ?_⟩
    have e : ∃ θ', others i θ' = others i θ := ⟨θ, rfl⟩
    have hs : sectionRule q i e.choose = sectionRule q i θ :=
      funext fun z => congrArg q (update_eq_of_others_eq e.choose_spec z)
    have key := hT i e.choose x y
    rw [hs] at key
    simpa [sectionRule, e] using key

end Borgers.DominantDesign
