/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.CommonPrior
import Mathlib.Tactic.NormNum

/-!
# Outcomes that depend only on payoff types

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.7.3 (pp. 188-189).

* `outcomeSet`, `allocationSet`: the correspondences `F(θ)` and `F̂(θ)`.
* `proposition_10_8`: if the type space has a large variety of certainties and `F(θ)` is a singleton
  for every `θ`, then truth-telling is an ex post Bayesian equilibrium of the reduced direct
  mechanism `F`. `claim_10_7_expost_iff`: so exactly the ex post implementable rules can be
  implemented in this sense.
* `proposition_10_9`: the quasi-linear case, in which only `F̂(θ)` must be a singleton. The proof
  needs that agents with the same beliefs can have every payoff type
  (`TypeSpace.HasSharedCertainties`). `claim_10_7_expost_iff_transfers`: the equivalence.
* `proposition_10_9_printed_false`: a large variety of certainties is not enough. If payoff types
  are common knowledge, a mechanism can punish inconsistent reports, and also rules can be
  implemented which are not ex post implementable.
* `finiteTypes_sharedCertainties`: the space of finite types has the stronger property. So has the
  universal type space, in which every belief is held with every payoff type.
* `claim_10_7_projection`, `claim_10_7_projection_strict`: it is weaker to require that `F̂(θ)` is a
  singleton than that `F(θ)` is (p. 189).
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

universe u v

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {Θ : ι → Type u} {T S : ι → Type*} {A : Type*}

/-! ## The correspondences -/

/-- The set `F(θ)` of the outcomes which the mechanism `M` with the strategies `σ` implements for
the payoff types `θ` (Börgers, p. 188). Outcomes are lotteries over alternatives. -/
def outcomeSet (𝒯 : TypeSpace Θ T) (M : Mechanism S A) (σ : StrategyProfile T S)
    (θ : (i : ι) → Θ i) : Set (Lottery A) := {ℓ | ∃ τ, 𝒯.payoffTypes τ = θ ∧ M.outcomeAt σ τ = ℓ}

/-- The set `F̂(θ)`: the outcomes without the transfers (Börgers, p. 188). -/
def allocationSet (𝒯 : TypeSpace Θ T) (M : Mechanism S (A × (ι → ℝ))) (σ : StrategyProfile T S)
    (θ : (i : ι) → Θ i) : Set (Lottery A) := (fun ℓ => ℓ.map Prod.fst) '' outcomeSet 𝒯 M σ θ

/-- If `F(θ)` is a singleton, so is `F̂(θ)` (Börgers, p. 189). -/
theorem claim_10_7_projection {𝒯 : TypeSpace Θ T} {M : Mechanism S (A × (ι → ℝ))}
    {σ : StrategyProfile T S} {θ : (i : ι) → Θ i} {ℓ : Lottery (A × (ι → ℝ))}
    (h : outcomeSet 𝒯 M σ θ = {ℓ}) : allocationSet 𝒯 M σ θ = {ℓ.map Prod.fst} := by
  rw [allocationSet, h, Set.image_singleton]

/-! ## Ex post equilibria of reduced direct mechanisms -/

/-- Truth-telling is an ex post Bayesian equilibrium of the reduced direct mechanism `G` if no agent
gains by a false report of his payoff type when the others report theirs truthfully. If every
payoff type occurs, this is also necessary. -/
theorem truthfulReduced_expost {u : ι → A → ((i : ι) → Θ i) → ℝ} (𝒯 : TypeSpace Θ T)
    {G : ReducedMechanism Θ A}
    (h : ∀ i θ y, expect (G.outcome (Function.update θ i y)) (fun a => u i a θ) ≤
      expect (G.outcome θ) fun a => u i a θ) : IsExPostEquilibrium u 𝒯 G (truthfulReduced 𝒯) := by
  rw [isExPostEquilibrium_iff]
  intro i τ ν
  rw [exPostUtility_eq_pure]
  have h1 : ∀ y, exPostUtility u 𝒯 G (truthfulReduced 𝒯) i τ (dirac y) =
      expect (G.outcome (Function.update (𝒯.payoffTypes τ) i y))
        fun a => u i a (𝒯.payoffTypes τ) := by
    intro y
    rw [exPostUtility, StrategyProfile.update_at, ← combine_others, ← mixedOutcome_combine_dirac]
    rfl
  refine (expect_mono fun y _ => ?_).trans_eq (expect_const ν _)
  rw [show truthfulReduced 𝒯 i (τ i) = dirac (𝒯.payoffTypes τ i) from rfl, h1, h1,
    Function.update_eq_self]
  exact h i _ y

/-- The outcome if the types `τ` report their payoff types truthfully. -/
theorem outcomeAt_truthfulReduced (𝒯 : TypeSpace Θ T) (G : ReducedMechanism Θ A)
    (τ : (i : ι) → T i) : G.outcomeAt (truthfulReduced 𝒯) τ = G.outcome (𝒯.payoffTypes τ) :=
  mixedOutcome_dirac G (𝒯.payoffTypes τ)

/-! ## Proposition 10.8 -/

/-- The argument in the proof of Proposition 10.8 (Börgers, p. 188). The type `x` with payoff type
`θᵢ` is certain that the payoff types of the others are `θ₋ᵢ`. If it plays the strategy of the type
`z`, the outcome is the one for the payoff type of `z`. -/
theorem interimUtility_certain_payoffTypes {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    {M : Mechanism S A} {σ : StrategyProfile T S} {f : ((i : ι) → Θ i) → Lottery A}
    (hF : ∀ τ, M.outcomeAt σ τ = f (𝒯.payoffTypes τ)) {i : ι} {θ : (i : ι) → Θ i} {x : T i}
    (hx : 𝒯.payoffType i x = θ i)
    (hb : prob (𝒯.belief i x) {ζ | 𝒯.payoffTypesOthers i ζ = others i θ} = 1) (z : T i) :
    interimUtility u 𝒯 M σ i x (σ i z) =
      expect (f (Function.update θ i (𝒯.payoffType i z))) fun a => u i a θ := by
  rw [interimUtility, ← expect_const (𝒯.belief i x)
    (expect (f (Function.update θ i (𝒯.payoffType i z))) fun a => u i a θ)]
  refine expect_congr fun η hη => ?_
  have h1 : 𝒯.payoffTypesOthers i η = others i θ := prob_eq_one_iff.1 hb η hη
  rw [← StrategyProfile.at_combine]
  change expect (M.outcomeAt σ (combine i z η)) _ = _
  rw [hF, TypeSpace.payoffTypes_combine, TypeSpace.payoffTypes_combine, h1, hx, combine_others,
    combine_others, Function.update_eq_self]

/-- **Proposition 10.8** (Börgers, p. 188). Let the type space have a large variety of certainties,
and let `σ` be a Bayesian equilibrium of the mechanism `M` such that for every `θ` the set `F(θ)`
contains exactly one element `f θ`. Then truth-telling is an ex post Bayesian equilibrium of the
reduced direct mechanism `f`, and the outcomes are the same.

The book compares the type `τᵢ` with a type with the same belief and another payoff type. Such a
type need not exist, but the proof does not need it: every type with the other payoff type will
do. -/
theorem proposition_10_8 {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    (hv : 𝒯.LargeVarietyOfCertainties) {M : Mechanism S A} {σ : StrategyProfile T S}
    (hσ : IsBayesianEquilibrium u 𝒯 M σ) {f : ((i : ι) → Θ i) → Lottery A}
    (hF : ∀ θ, outcomeSet 𝒯 M σ θ = {f θ}) (hΘ : ∀ i, Nonempty (Θ i)) :
    IsExPostEquilibrium u 𝒯 (⟨hΘ, f⟩ : ReducedMechanism Θ A) (truthfulReduced 𝒯) ∧
      ∀ τ, (⟨hΘ, f⟩ : ReducedMechanism Θ A).outcomeAt (truthfulReduced 𝒯) τ = M.outcomeAt σ τ := by
  have hF' : ∀ τ, M.outcomeAt σ τ = f (𝒯.payoffTypes τ) := fun τ => by
    have h : M.outcomeAt σ τ ∈ outcomeSet 𝒯 M σ (𝒯.payoffTypes τ) := ⟨τ, rfl, rfl⟩
    rwa [hF] at h
  refine ⟨truthfulReduced_expost 𝒯 fun i θ y => ?_, fun τ => by
    rw [outcomeAt_truthfulReduced, hF']⟩
  obtain ⟨x, hx, hb⟩ := hv i (θ i) (others i θ)
  obtain ⟨z, hz, -⟩ := hv i y (others i θ)
  have h := hσ i x (σ i z)
  rwa [interimUtility_certain_payoffTypes hF' hx hb,
    interimUtility_certain_payoffTypes hF' hx hb, hz, hx,
    Function.update_eq_self] at h

/-- Text after Proposition 10.8 (Börgers, p. 188): to implement a unique outcome for every vector of
payoff types, one can restrict attention to reduced direct mechanisms and ex post Bayesian
equilibria. On a type space with a large variety of certainties the rule `f` can be implemented in
this sense if and only if truth-telling is ex post optimal for the payoff types. -/
theorem claim_10_7_expost_iff {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    (hv : 𝒯.LargeVarietyOfCertainties) (f : ((i : ι) → Θ i) → Lottery A) :
    (∃ (S : ι → Type u) (M : Mechanism S A) (σ : StrategyProfile T S),
      IsBayesianEquilibrium u 𝒯 M σ ∧ ∀ θ, outcomeSet 𝒯 M σ θ = {f θ}) ↔
      ∀ i θ y, expect (f (Function.update θ i y)) (fun a => u i a θ) ≤
        expect (f θ) fun a => u i a θ := by
  constructor
  · rintro ⟨S, M, σ, hσ, hF⟩ i θ y
    have hF' : ∀ τ, M.outcomeAt σ τ = f (𝒯.payoffTypes τ) := fun τ => by
      have h : M.outcomeAt σ τ ∈ outcomeSet 𝒯 M σ (𝒯.payoffTypes τ) := ⟨τ, rfl, rfl⟩
      rwa [hF] at h
    obtain ⟨x, hx, hb⟩ := hv i (θ i) (others i θ)
    obtain ⟨z, hz, -⟩ := hv i y (others i θ)
    have h := hσ i x (σ i z)
    rwa [interimUtility_certain_payoffTypes hF' hx hb,
      interimUtility_certain_payoffTypes hF' hx hb, hz, hx,
      Function.update_eq_self] at h
  · intro h
    have hΘ : ∀ i, Nonempty (Θ i) := fun i => (𝒯.nonempty i).map (𝒯.payoffType i)
    refine ⟨Θ, ⟨hΘ, f⟩, truthfulReduced 𝒯, (truthfulReduced_expost 𝒯 h).1, fun θ => ?_⟩
    refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩
    · choose τ hτ using fun i => hv i (θ i) (others i θ)
      have h1 : 𝒯.payoffTypes τ = θ := funext fun i => (hτ i).1
      exact ⟨τ, h1, by rw [outcomeAt_truthfulReduced, h1]⟩
    · rintro ℓ ⟨τ, rfl, rfl⟩
      rw [outcomeAt_truthfulReduced]

/-! ## Proposition 10.9 -/

/-- The property of the type space which the proof of Proposition 10.9 uses (Börgers, p. 189): for
every agent `i` and all payoff types `θ₋ᵢ` of the others there is *one* belief which is certain of
`θ₋ᵢ` and which is held together with every payoff type of `i`. -/
def TypeSpace.HasSharedCertainties (𝒯 : TypeSpace Θ T) : Prop :=
  ∀ i (η : Others Θ i), ∃ β, prob β {ζ | 𝒯.payoffTypesOthers i ζ = η} = 1 ∧
    ∀ x, ∃ y, 𝒯.payoffType i y = x ∧ 𝒯.belief i y = β

omit [Fintype ι] [DecidableEq ι] in
/-- A large variety of certainties is enough if every belief that occurs is held together with every
payoff type. -/
theorem TypeSpace.LargeVarietyOfCertainties.shared {𝒯 : TypeSpace Θ T}
    (hv : 𝒯.LargeVarietyOfCertainties) (hf : 𝒯.PayoffTypesFree) : 𝒯.HasSharedCertainties := by
  intro i η
  obtain ⟨z, -, hz⟩ := hv i (𝒯.payoffType i (𝒯.nonempty i).some) η
  exact ⟨𝒯.belief i z, hz, hf i z⟩

omit [Fintype ι] [DecidableEq ι] in
theorem TypeSpace.HasSharedCertainties.largeVariety {𝒯 : TypeSpace Θ T}
    (h : 𝒯.HasSharedCertainties) : 𝒯.LargeVarietyOfCertainties := by
  intro i x η
  obtain ⟨β, hβ, hy⟩ := h i η
  obtain ⟨y, hx, hb⟩ := hy x
  exact ⟨y, hx, by rw [hb]; exact hβ⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The space of finite types has the property. -/
theorem finiteTypes_sharedCertainties [Finite ι] {hΘ : ∀ i, Nonempty (Θ i)} :
    (finiteTypes hΘ).HasSharedCertainties :=
  finiteTypes_largeVariety.shared finiteTypes_isBeliefComplete.payoffTypesFree

/-- The reduced direct mechanism which implements the lottery `f θ` over alternatives and in which
agent `i` pays `t i θ`. -/
noncomputable def reducedWithTransfers (hΘ : ∀ i, Nonempty (Θ i)) (f : ((i : ι) → Θ i) → Lottery A)
    (t : ι → ((i : ι) → Θ i) → ℝ) : ReducedMechanism Θ (A × (ι → ℝ)) where
  nonempty := hΘ
  outcome θ := (f θ).map fun a => (a, fun i => t i θ)

/-- The payment which the type `y` of agent `i` expects in the equilibrium `σ`. -/
noncomputable def equilibriumPayment (𝒯 : TypeSpace Θ T) (M : Mechanism S (A × (ι → ℝ)))
    (σ : StrategyProfile T S) (i : ι) (y : T i) : ℝ :=
  expect (𝒯.belief i y) fun η => expect (M.outcomeAt σ (combine i y η)) fun o => o.2 i

/-- **Proposition 10.9** (Börgers, p. 189), corrected. Utility is quasi-linear, and for all payoff
types `θ₋ᵢ` there is a belief certain of `θ₋ᵢ` which is held with every payoff type of `i`. Let `σ`
be a Bayesian equilibrium of `M` such that for every `θ` the set `F̂(θ)` contains exactly one
element `f θ`. Then there are transfers `t` such that truth-telling is an ex post Bayesian
equilibrium of the reduced direct mechanism `(f, t)`.

As the text after the proposition says, `t i θ` is the expected payment in the given mechanism of a
type of `i` with the payoff type `θᵢ` who is certain that the others have the payoff types `θ₋ᵢ`. -/
theorem proposition_10_9 {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    (hv : 𝒯.HasSharedCertainties) {M : Mechanism S (A × (ι → ℝ))} {σ : StrategyProfile T S}
    (hσ : IsBayesianEquilibrium (quasiLinear u) 𝒯 M σ) {f : ((i : ι) → Θ i) → Lottery A}
    (hF : ∀ θ, allocationSet 𝒯 M σ θ = {f θ}) (hΘ : ∀ i, Nonempty (Θ i)) :
    ∃ t : ι → ((i : ι) → Θ i) → ℝ,
      IsExPostEquilibrium (quasiLinear u) 𝒯 (reducedWithTransfers hΘ f t) (truthfulReduced 𝒯) ∧
      ∀ i θ, ∃ y : T i, 𝒯.payoffType i y = θ i ∧
        prob (𝒯.belief i y) {ζ | 𝒯.payoffTypesOthers i ζ = others i θ} = 1 ∧
        t i θ = equilibriumPayment 𝒯 M σ i y := by
  have hF' : ∀ τ, (M.outcomeAt σ τ).map Prod.fst = f (𝒯.payoffTypes τ) := fun τ => by
    have h : (M.outcomeAt σ τ).map Prod.fst ∈ allocationSet 𝒯 M σ (𝒯.payoffTypes τ) :=
      ⟨_, ⟨τ, rfl, rfl⟩, rfl⟩
    rwa [hF] at h
  choose β hβ y hy hb using hv
  refine ⟨fun i θ => equilibriumPayment 𝒯 M σ i (y i (others i θ) (θ i)), ?_, fun i θ =>
    ⟨y i (others i θ) (θ i), hy _ _ _, by rw [hb]; exact hβ _ _, rfl⟩⟩
  -- the utility of the type `x` who plays the strategy of the type `z` with the same belief
  have key : ∀ i θ x', interimUtility (quasiLinear u) 𝒯 M σ i (y i (others i θ) (θ i))
      (σ i (y i (others i θ) x')) =
        expect (f (Function.update θ i x')) (fun a => u i a θ) -
          equilibriumPayment 𝒯 M σ i (y i (others i θ) x') := by
    intro i θ x'
    rw [interimUtility, equilibriumPayment, hb, hb,
      ← expect_const (β i (others i θ)) (expect (f (Function.update θ i x')) fun a => u i a θ),
      ← expect_sub]
    refine expect_congr fun η hη => ?_
    have h1 : 𝒯.payoffTypesOthers i η = others i θ := prob_eq_one_iff.1 (hβ _ _) η hη
    rw [← StrategyProfile.at_combine]
    change expect (M.outcomeAt σ (combine i (y i (others i θ) x') η)) _ = _
    have h2 := hF' (combine i (y i (others i θ) x') η)
    rw [TypeSpace.payoffTypes_combine, h1, hy, combine_others] at h2
    rw [TypeSpace.payoffTypes_combine, h1, hy, combine_others, Function.update_eq_self, ← h2,
      expect_map, ← expect_sub]
    rfl
  refine truthfulReduced_expost 𝒯 fun i θ x' => ?_
  have h := hσ i (y i (others i θ) (θ i)) (σ i (y i (others i θ) x'))
  rw [key, key, Function.update_eq_self] at h
  simp only [reducedWithTransfers, expect_map, quasiLinear, expect_sub, expect_const, others_update,
    Function.update_self]
  exact h

/-- **Proposition 10.9** (Börgers, p. 189) on the space of all finite types, where no further
assumption is needed. -/
theorem proposition_10_9_finite_types {hΘ : ∀ i, Nonempty (Θ i)}
    {u : ι → A → ((i : ι) → Θ i) → ℝ} {M : Mechanism S (A × (ι → ℝ))}
    {σ : StrategyProfile (FiniteType Θ) S}
    (hσ : IsBayesianEquilibrium (quasiLinear u) (finiteTypes hΘ) M σ)
    {f : ((i : ι) → Θ i) → Lottery A} (hF : ∀ θ, allocationSet (finiteTypes hΘ) M σ θ = {f θ}) :
    ∃ t : ι → ((i : ι) → Θ i) → ℝ, IsExPostEquilibrium (quasiLinear u) (finiteTypes hΘ)
      (reducedWithTransfers hΘ f t) (truthfulReduced (finiteTypes hΘ)) :=
  (proposition_10_9 finiteTypes_sharedCertainties hσ hF hΘ).imp fun _ h => h.1

omit [Fintype ι] [DecidableEq ι] in
/-- The reduced direct mechanism for a rule `q` without lotteries. -/
theorem reducedWithTransfers_dirac (hΘ : ∀ i, Nonempty (Θ i)) (q : ((i : ι) → Θ i) → A)
    (t : ι → ((i : ι) → Θ i) → ℝ) :
    reducedWithTransfers hΘ (fun θ => dirac (q θ)) t = transferMechanism hΘ q t :=
  congrArg (Mechanism.mk hΘ) (funext fun θ => lottery_ext_expect fun g => by
    rw [expect_map, expect_dirac, expect_dirac])

/-- On a type space as in `proposition_10_9` a decision rule `q` without lotteries is the unique
element of `F̂` for some mechanism with transfers and some Bayesian equilibrium of it if and only if
it is part of an ex post incentive-compatible mechanism `(q, t)` in the sense of Chapter 9 (p. 162).
So robust implementability is ex post implementability (Börgers, p. 189). -/
theorem claim_10_7_expost_iff_transfers {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    (hv : 𝒯.HasSharedCertainties) (q : ((i : ι) → Θ i) → A) :
    (∃ (S : ι → Type u) (M : Mechanism S (A × (ι → ℝ))) (σ : StrategyProfile T S),
      IsBayesianEquilibrium (quasiLinear u) 𝒯 M σ ∧
        ∀ θ, allocationSet 𝒯 M σ θ = {dirac (q θ)}) ↔
      ∃ t : ι → ((i : ι) → Θ i) → ℝ, VotingInterdependence.IsExPostIC u q t := by
  have hΘ : ∀ i, Nonempty (Θ i) := fun i => (𝒯.nonempty i).map (𝒯.payoffType i)
  have he := hv.largeVariety.everyPayoffType
  constructor
  · rintro ⟨S, M, σ, hσ, hF⟩
    obtain ⟨t, ht, -⟩ := proposition_10_9 hv hσ hF hΘ
    rw [reducedWithTransfers_dirac] at ht
    exact ⟨t, (isExPostEquilibrium_reduced_iff he hΘ).1 ht⟩
  · rintro ⟨t, ht⟩
    have h1 := (isExPostEquilibrium_reduced_iff he hΘ).2 ht
    have h2 : ∀ τ, ((transferMechanism hΘ q t).outcomeAt (truthfulReduced 𝒯) τ).map Prod.fst =
        dirac (q (𝒯.payoffTypes τ)) := fun τ => by
      rw [outcomeAt_truthfulReduced]
      exact lottery_ext_expect fun g => by simp [transferMechanism]
    refine ⟨Θ, transferMechanism hΘ q t, truthfulReduced 𝒯, h1.1, fun θ => ?_⟩
    refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩
    · choose τ hτ using fun i => he i (θ i)
      have h3 : 𝒯.payoffTypes τ = θ := funext hτ
      exact ⟨_, ⟨τ, h3, rfl⟩, by rw [← h3]; exact h2 τ⟩
    · rintro _ ⟨_, ⟨τ, rfl, rfl⟩, rfl⟩
      exact h2 τ

/-! ## The counterexample -/

/-- The utilities of the counterexample: the value of the alternative `true` for agent 1 (index `0`)
is `1` or `2`; the alternative `false` and agent 2 have the value zero. -/
noncomputable def certaintyExampleUtility (i : Fin 2) (a : Bool) (θ : Fin 2 → Bool) : ℝ :=
  if i = 0 ∧ a = true then (if θ 0 = true then 2 else 1) else 0

/-- The mechanism of the counterexample, on the type space in which payoff types are common
knowledge: agents report the vector of all payoff types. The alternative `true` is chosen if agent 1
reports for himself the *low* value, and he pays `100` if the two reports are different. -/
theorem certaintyExample_equilibrium :
    IsBayesianIC certaintyExampleUtility (commonKnowledgeSpace fun _ : Fin 2 => ⟨true⟩)
      (fun τ => !(τ 0 0)) (fun i τ => if i = 0 ∧ τ 0 ≠ τ 1 then 100 else 0) := by
  intro i x y
  have h : ∀ z : Fin 2 → Bool, reportUtility certaintyExampleUtility
      (commonKnowledgeSpace fun _ : Fin 2 => ⟨true⟩) (fun τ => !(τ 0 0))
      (fun i τ => if i = 0 ∧ τ 0 ≠ τ 1 then 100 else 0) 0 x z =
        (if z 0 = true then 0 else if x 0 = true then 2 else 1) - if z = x then 0 else 100 := by
    intro z
    have h1 : combine (T := fun _ : Fin 2 => Fin 2 → Bool) 0 z (fun _ => x) 1 = x :=
      combine_ne _ _ _ (by decide)
    simp only [reportUtility, commonKnowledgeSpace, expect_dirac, certaintyExampleUtility,
      combine_same, h1, TypeSpace.payoffTypes]
    by_cases hz : z = x <;> cases h2 : z 0 <;> simp [hz]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [h, h]
    by_cases hy : y = x
    · rw [hy]
    · simp only [hy, ↓reduceIte]
      split_ifs <;> norm_num
  · simp [reportUtility, certaintyExampleUtility]

/-- In the counterexample the alternative depends only on the payoff types. -/
theorem certaintyExample_allocation (θ : Fin 2 → Bool) :
    allocationSet (commonKnowledgeSpace fun _ : Fin 2 => ⟨true⟩)
      (transferMechanism (commonKnowledgeSpace fun _ : Fin 2 => ⟨true⟩).nonempty
        (fun τ => !(τ 0 0)) fun i τ => if i = 0 ∧ τ 0 ≠ τ 1 then (100 : ℝ) else 0)
      (truthful _) θ = {dirac (!(θ 0))} := by
  have h : ∀ τ : Fin 2 → Fin 2 → Bool, ((transferMechanism
      (commonKnowledgeSpace fun _ : Fin 2 => ⟨true⟩).nonempty (fun τ => !(τ 0 0))
        fun i τ => if i = 0 ∧ τ 0 ≠ τ 1 then (100 : ℝ) else 0).outcomeAt (truthful _) τ).map
          Prod.fst = dirac (!(τ 0 0)) := fun τ =>
    lottery_ext_expect fun g => by
      rw [expect_map, Mechanism.outcomeAt]
      change expect (Mechanism.mixedOutcome _ fun i => dirac (τ i)) _ = _
      rw [mixedOutcome_dirac]
      simp [transferMechanism]
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨_, ⟨fun _ => θ, rfl, rfl⟩, h _⟩, ?_⟩
  rintro _ ⟨_, ⟨τ, rfl, rfl⟩, rfl⟩
  exact h τ

/-- **Proposition 10.9** (Börgers, p. 189) is false as printed: a large variety of certainties is
not enough. In the example payoff types are common knowledge, `F̂(θ)` is a singleton for every `θ`,
but no transfers make truth-telling an ex post equilibrium of the reduced direct mechanism, since
agent 1 receives the object if his value is low and not if it is high. -/
theorem proposition_10_9_printed_false : ¬ ∀ (𝒯 : TypeSpace (fun _ : Fin 2 => Bool)
      (fun _ => Fin 2 → Bool)) (u : Fin 2 → Bool → (Fin 2 → Bool) → ℝ)
    (M : DirectMechanism (fun _ : Fin 2 => Fin 2 → Bool) (Bool × (Fin 2 → ℝ)))
    (q : (Fin 2 → Bool) → Bool), 𝒯.LargeVarietyOfCertainties →
    IsBayesianEquilibrium (quasiLinear u) 𝒯 M (truthful _) →
    (∀ θ, allocationSet 𝒯 M (truthful _) θ = {dirac (q θ)}) →
    ∃ t : Fin 2 → (Fin 2 → Bool) → ℝ, IsExPostEquilibrium (quasiLinear u) 𝒯
      (transferMechanism (fun _ => ⟨true⟩) q t) (truthfulReduced 𝒯) := by
  intro h
  obtain ⟨t, ht⟩ := h (commonKnowledgeSpace fun _ : Fin 2 => ⟨true⟩) certaintyExampleUtility _
    (fun θ => !(θ 0)) commonKnowledgeSpace_largeVariety
    (isBayesianIC_iff.1 certaintyExample_equilibrium) certaintyExample_allocation
  rw [isExPostEquilibrium_reduced_iff commonKnowledgeSpace_largeVariety.everyPayoffType] at ht
  have h1 := ht 0 (fun _ => false) true
  have h2 := ht 0 (Function.update (fun _ => false) 0 true) false
  have h3 : Function.update (fun _ : Fin 2 => false) 0 false = fun _ => false :=
    Function.update_eq_self 0 _
  rw [Function.update_idem, h3] at h2
  simp [VotingInterdependence.expostPayoff, certaintyExampleUtility] at h1 h2
  linarith

/-- The set `F̂(θ)` may be a singleton for every `θ` although `F(θ)` is not (Börgers, p. 189): in
the counterexample the transfers depend on the beliefs. -/
theorem claim_10_7_projection_strict : ∃ (𝒯 : TypeSpace (fun _ : Fin 2 => Bool)
      (fun _ => Fin 2 → Bool)) (u : Fin 2 → Bool → (Fin 2 → Bool) → ℝ)
    (M : DirectMechanism (fun _ : Fin 2 => Fin 2 → Bool) (Bool × (Fin 2 → ℝ)))
    (q : (Fin 2 → Bool) → Bool), IsBayesianEquilibrium (quasiLinear u) 𝒯 M (truthful _) ∧
    (∀ θ, allocationSet 𝒯 M (truthful _) θ = {dirac (q θ)}) ∧
    ∀ θ, ¬ ∃ ℓ, outcomeSet 𝒯 M (truthful _) θ = {ℓ} := by
  refine ⟨_, _, _, _, isBayesianIC_iff.1 certaintyExample_equilibrium,
    certaintyExample_allocation, fun θ ⟨ℓ, hℓ⟩ => ?_⟩
  -- the type vector `(θ, θ)`, and one with the same payoff types and other beliefs of agent 1
  set M := transferMechanism (commonKnowledgeSpace fun _ : Fin 2 => ⟨true⟩).nonempty
    (fun τ => !(τ 0 0)) fun i τ => if i = 0 ∧ τ 0 ≠ τ 1 then (100 : ℝ) else 0 with hM
  let τ : Fin 2 → Fin 2 → Bool := ![Function.update θ 1 (!(θ 1)), θ]
  have e : ∀ ρ : Fin 2 → Fin 2 → Bool, expect (M.outcomeAt (truthful _) ρ) (fun o => o.2 0) =
      if ρ 0 ≠ ρ 1 then 100 else 0 := by
    intro ρ
    rw [Mechanism.outcomeAt]
    change expect (Mechanism.mixedOutcome _ fun i => dirac (ρ i)) _ = _
    rw [mixedOutcome_dirac]
    simp [hM, transferMechanism]
  have h1 : M.outcomeAt (truthful _) (fun _ => θ) = ℓ := by
    have : M.outcomeAt (truthful _) (fun _ => θ) ∈ outcomeSet (commonKnowledgeSpace
      fun _ : Fin 2 => ⟨true⟩) M (truthful _) θ := ⟨_, rfl, rfl⟩
    rwa [hℓ] at this
  have h2 : M.outcomeAt (truthful _) τ = ℓ := by
    have : M.outcomeAt (truthful _) τ ∈ outcomeSet (commonKnowledgeSpace
      fun _ : Fin 2 => ⟨true⟩) M (truthful _) θ := by
      refine ⟨τ, funext fun i => ?_, rfl⟩
      fin_cases i <;> simp [commonKnowledgeSpace, τ]
    rwa [hℓ] at this
  have h3 : τ 0 ≠ τ 1 := fun h => by
    have := congrFun h 1
    simp [τ] at this
  have h4 := e τ
  rw [h2, ← h1, e] at h4
  simp [h3] at h4

end Borgers.RobustDesign
