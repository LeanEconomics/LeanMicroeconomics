/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.FiniteTypes

/-!
# The revelation principle on type spaces

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.6 (pp. 178-181). The book
omits the proofs of the three propositions.

* `proposition_10_2`: the revelation principle for Bayesian equilibria on a type space.
* `proposition_10_3`: for belief-independent equilibria a reduced direct mechanism suffices. The
  construction chooses a type `r i θᵢ` with payoff type `θᵢ` for every payoff type, so it needs that
  every payoff type occurs (`claim_10_6_choice_iff`); the choice does not matter
  (`claim_10_6_choice_irrelevant`).
* `proposition_10_4`: if the type space has a large variety of certainties, belief-independent
  equilibria are ex post equilibria, and so is truth-telling in the reduced direct mechanism.
* `claim_10_6_guessing`, `claim_10_6_own_type`: a mechanism without a belief-independent equilibrium
  on any type space with a large variety of certainties (p. 180), and one with such an equilibrium.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

variable {ι : Type*} {Θ T S : ι → Type*} {A : Type*} [Fintype ι] [DecidableEq ι]
  {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T} {M : Mechanism S A}
  {σ : StrategyProfile T S}

/-! ## The revelation principle -/

/-- The direct mechanism of **Proposition 10.2** (Börgers, p. 179): the outcome for the reports `τ`
is the lottery which results if the types `τ` play the strategies `σ` in the mechanism `M`. -/
noncomputable def directOf (𝒯 : TypeSpace Θ T) (M : Mechanism S A) (σ : StrategyProfile T S) :
    DirectMechanism T A where
  nonempty := 𝒯.nonempty
  outcome := M.outcomeAt σ

/-- Reporting `y` in the direct mechanism gives the same as playing the strategy of `y` in the
original mechanism. -/
theorem interimUtility_directOf (i : ι) (x y : T i) :
    interimUtility u 𝒯 (directOf 𝒯 M σ) (truthful T) i x (dirac y) =
      interimUtility u 𝒯 M σ i x (σ i y) := by
  rw [interimUtility_truthful]
  simp only [directOf, Mechanism.outcomeAt, StrategyProfile.at_combine, interimUtility]

/-- **Proposition 10.2** (Börgers, p. 179), the revelation principle. If `σ` is a Bayesian
equilibrium of the mechanism `M`, then truth-telling is a Bayesian equilibrium of the direct
mechanism `g̃(τ) = g(σ₁(τ₁), …, σ_N(τ_N))`, and for every type vector the two equilibria give the
same lottery over alternatives. -/
theorem proposition_10_2 (h : IsBayesianEquilibrium u 𝒯 M σ) :
    IsBayesianEquilibrium u 𝒯 (directOf 𝒯 M σ) (truthful T) ∧
      ∀ τ, (directOf 𝒯 M σ).outcomeAt (truthful T) τ = M.outcomeAt σ τ := by
  refine ⟨isBayesianEquilibrium_iff_pure.2 fun i x y => ?_, fun τ => mixedOutcome_dirac _ τ⟩
  rw [show truthful T i x = dirac x from rfl, interimUtility_directOf, interimUtility_directOf]
  exact h i x _

/-! ## Belief-independent equilibria -/

/-- The reduced direct mechanism of **Propositions 10.3 and 10.4** (Börgers, pp. 180-181): for every
payoff type `θᵢ` a type `r i θᵢ` with this payoff type is chosen, and the outcome for the reports
`θ` is the one of the types `r i θᵢ`. -/
noncomputable def reducedOf (𝒯 : TypeSpace Θ T) (M : Mechanism S A) (σ : StrategyProfile T S)
    (r : (i : ι) → Θ i → T i) : ReducedMechanism Θ A where
  nonempty i := (𝒯.nonempty i).map (𝒯.payoffType i)
  outcome θ := M.outcomeAt σ fun i => r i (θ i)

omit [Fintype ι] [DecidableEq ι] in
/-- Types with every payoff type can be chosen exactly if every payoff type occurs. -/
theorem claim_10_6_choice_iff (𝒯 : TypeSpace Θ T) :
    (∃ r : (i : ι) → Θ i → T i, ∀ i x, 𝒯.payoffType i (r i x) = x) ↔ 𝒯.EveryPayoffType := by
  constructor
  · rintro ⟨r, hr⟩ i x
    exact ⟨r i x, hr i x⟩
  · intro h
    choose r hr using h
    exact ⟨r, hr⟩

/-- For belief-independent strategies the reduced direct mechanism does not depend on the choice of
the types `r i θᵢ` (Börgers, p. 180). -/
theorem claim_10_6_choice_irrelevant (hσ : IsBeliefIndependent 𝒯 σ) {r r' : (i : ι) → Θ i → T i}
    (hr : ∀ i x, 𝒯.payoffType i (r i x) = x) (hr' : ∀ i x, 𝒯.payoffType i (r' i x) = x) :
    reducedOf 𝒯 M σ r = reducedOf 𝒯 M σ r' := by
  have h : ∀ θ : (i : ι) → Θ i,
      M.outcomeAt σ (fun i => r i (θ i)) = M.outcomeAt σ fun i => r' i (θ i) :=
    fun θ => congrArg M.mixedOutcome
      (funext fun i => hσ i _ _ ((hr i (θ i)).trans (hr' i (θ i)).symm))
  unfold reducedOf
  simp only [h]

/-- Reporting `y` in the reduced direct mechanism, while the others report their payoff types, gives
the outcome of the strategy of the type `r i y`. -/
theorem mixedOutcome_reducedOf (hσ : IsBeliefIndependent 𝒯 σ) {r : (i : ι) → Θ i → T i}
    (hr : ∀ i x, 𝒯.payoffType i (r i x) = x) (i : ι) (y : Θ i) (η : Others T i) :
    (reducedOf 𝒯 M σ r).mixedOutcome
        (combine i (dirac y) ((truthfulReduced 𝒯).atOthers i η)) =
      M.mixedOutcome (combine i (σ i (r i y)) (σ.atOthers i η)) := by
  refine (mixedOutcome_combine_dirac _ i y (𝒯.payoffTypesOthers i η)).trans ?_
  refine congrArg M.mixedOutcome (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj; simp [StrategyProfile.at]
  · rw [combine_ne _ _ _ hj]
    simp only [StrategyProfile.at, combine_ne _ _ _ hj]
    exact hσ j _ _ (hr j _)

theorem outcomeAt_reducedOf (hσ : IsBeliefIndependent 𝒯 σ) {r : (i : ι) → Θ i → T i}
    (hr : ∀ i x, 𝒯.payoffType i (r i x) = x) (τ : (i : ι) → T i) :
    (reducedOf 𝒯 M σ r).outcomeAt (truthfulReduced 𝒯) τ = M.outcomeAt σ τ := by
  refine (mixedOutcome_dirac _ (𝒯.payoffTypes τ)).trans ?_
  exact congrArg M.mixedOutcome (funext fun i => hσ i _ _ (hr i _))

/-- **Proposition 10.3** (Börgers, p. 180). Let `σ` be a belief-independent Bayesian equilibrium of
the mechanism `M`, and let `r i θᵢ` be some type with payoff type `θᵢ`, for every payoff type. Then
reporting the payoff type truthfully is a Bayesian equilibrium of the reduced direct mechanism, and
for every type vector the two equilibria give the same lottery over alternatives. -/
theorem proposition_10_3 (h : IsBayesianEquilibrium u 𝒯 M σ) (hσ : IsBeliefIndependent 𝒯 σ)
    {r : (i : ι) → Θ i → T i} (hr : ∀ i x, 𝒯.payoffType i (r i x) = x) :
    IsBayesianEquilibrium u 𝒯 (reducedOf 𝒯 M σ r) (truthfulReduced 𝒯) ∧
      ∀ τ, (reducedOf 𝒯 M σ r).outcomeAt (truthfulReduced 𝒯) τ = M.outcomeAt σ τ := by
  refine ⟨isBayesianEquilibrium_iff_pure.2 fun i x y => ?_, outcomeAt_reducedOf hσ hr⟩
  have key : ∀ y, interimUtility u 𝒯 (reducedOf 𝒯 M σ r) (truthfulReduced 𝒯) i x (dirac y) =
      interimUtility u 𝒯 M σ i x (σ i (r i y)) := fun y => by
    unfold interimUtility
    simp only [mixedOutcome_reducedOf hσ hr]
  rw [show truthfulReduced 𝒯 i x = dirac (𝒯.payoffType i x) from rfl, key, key,
    hσ i (r i (𝒯.payoffType i x)) x (hr i _)]
  exact h i x _

/-! ## Ex post equilibria -/

/-- For belief-independent strategies the interim utility of a type which is certain of the payoff
types of the others is the ex post utility. -/
theorem interimUtility_of_certain (hσ : IsBeliefIndependent 𝒯 σ) {i : ι} {τ : (i : ι) → T i}
    {y : T i} (hy : 𝒯.payoffType i y = 𝒯.payoffType i (τ i))
    (hb : prob (𝒯.belief i y)
      {ζ | 𝒯.payoffTypesOthers i ζ = 𝒯.payoffTypesOthers i (others i τ)} = 1)
    (ν : Lottery (S i)) : interimUtility u 𝒯 M σ i y ν = exPostUtility u 𝒯 M σ i τ ν := by
  rw [prob_eq_one_iff] at hb
  unfold interimUtility exPostUtility
  rw [expect_congr (g := fun _ => expect (M.mixedOutcome (Function.update (σ.at τ) i ν)) fun a =>
    u i a (𝒯.payoffTypes τ)) fun ζ hζ => ?_, expect_const]
  have h1 := hb ζ hζ
  have h2 : σ.atOthers i ζ = σ.atOthers i (others i τ) :=
    funext fun j => hσ j _ _ (congrFun h1 j)
  have h3 : 𝒯.payoffTypes (combine i y ζ) = 𝒯.payoffTypes τ := by
    rw [𝒯.payoffTypes_combine, h1, hy, ← 𝒯.payoffTypes_combine, combine_self]
  rw [h2, h3, StrategyProfile.update_at]

/-- **Proposition 10.4** (Börgers, pp. 180-181). Let `σ` be a belief-independent Bayesian
equilibrium of the mechanism `M` on a type space with a large variety of certainties. Then `σ` is an
ex post Bayesian equilibrium; truthful reports are an ex post Bayesian equilibrium of the reduced
direct mechanism of Proposition 10.3; and the two equilibria give the same lottery for every type
vector. -/
theorem proposition_10_4 (h : IsBayesianEquilibrium u 𝒯 M σ) (hσ : IsBeliefIndependent 𝒯 σ)
    (hv : 𝒯.LargeVarietyOfCertainties) :
    IsExPostEquilibrium u 𝒯 M σ ∧
      ∀ r : (i : ι) → Θ i → T i, (∀ i x, 𝒯.payoffType i (r i x) = x) →
        IsExPostEquilibrium u 𝒯 (reducedOf 𝒯 M σ r) (truthfulReduced 𝒯) ∧
          ∀ τ, (reducedOf 𝒯 M σ r).outcomeAt (truthfulReduced 𝒯) τ = M.outcomeAt σ τ := by
  have key : ∀ {S' : ι → Type _} {M' : Mechanism S' A} {σ' : StrategyProfile T S'},
      IsBayesianEquilibrium u 𝒯 M' σ' → IsBeliefIndependent 𝒯 σ' →
        IsExPostEquilibrium u 𝒯 M' σ' := by
    intro S' M' σ' h' hσ'
    refine ⟨h', fun i τ ν => ?_⟩
    obtain ⟨y, hy, hb⟩ := hv i (𝒯.payoffType i (τ i)) (𝒯.payoffTypesOthers i (others i τ))
    rw [← interimUtility_of_certain hσ' hy hb, ← interimUtility_of_certain hσ' hy hb,
      ← hσ' i y (τ i) hy]
    exact h' i y ν
  refine ⟨key h hσ, fun r hr => ?_⟩
  obtain ⟨h1, h2⟩ := proposition_10_3 h hσ hr
  refine ⟨?_, h2⟩
  refine isExPostEquilibrium_iff.2 fun i τ ν => ?_
  obtain ⟨y, hy, hb⟩ := hv i (𝒯.payoffType i (τ i)) (𝒯.payoffTypesOthers i (others i τ))
  have hσ' : IsBeliefIndependent 𝒯 (truthfulReduced 𝒯) := fun i x y hxy => by
    simp only [truthfulReduced, hxy]
  rw [← interimUtility_of_certain hσ' hy hb, ← interimUtility_of_certain hσ' hy hb,
    ← hσ' i y (τ i) hy]
  exact h1 i y ν

/-- Propositions 10.3 and 10.4 for the space of finite types: there the construction is always
possible. -/
theorem proposition_10_4_finite_types {hΘ : ∀ i, Nonempty (Θ i)}
    {σ : StrategyProfile (FiniteType Θ) S}
    (h : IsBayesianEquilibrium u (finiteTypes hΘ) M σ)
    (hσ : IsBeliefIndependent (finiteTypes hΘ) σ) :
    IsExPostEquilibrium u (finiteTypes hΘ) M σ ∧ ∃ G : ReducedMechanism Θ A,
      IsExPostEquilibrium u (finiteTypes hΘ) G (truthfulReduced (finiteTypes hΘ)) ∧
        ∀ τ, G.outcomeAt (truthfulReduced (finiteTypes hΘ)) τ = M.outcomeAt σ τ := by
  obtain ⟨r, hr⟩ := (claim_10_6_choice_iff (finiteTypes hΘ)).2
    finiteTypes_isBeliefComplete.everyPayoffType
  have h1 := proposition_10_4 h hσ finiteTypes_largeVariety
  exact ⟨h1.1, _, h1.2 r hr⟩

/-! ## Mechanisms with and without belief-independent equilibria -/

/-- The mechanism for two agents in which the first agent chooses one of two alternatives. -/
noncomputable def firstChooses : Mechanism (fun _ : Fin 2 => Bool) Bool where
  nonempty _ := ⟨true⟩
  outcome s := dirac (s 0)

theorem expect_firstChooses (m : Fin 2 → Lottery Bool) (f : Bool → ℝ) :
    expect (firstChooses.mixedOutcome m) f = expect (m 0) f := by
  have h := expect_independent_combine 0 (m 0) (others 0 m) fun s => expect (dirac (s 0)) f
  rw [combine_self] at h
  rw [Mechanism.mixedOutcome, expect_bind]
  refine h.trans ?_
  simp

/-- The utility of the first agent is one if the alternative is the payoff type of the agent `k`,
and zero otherwise; the second agent does not care. -/
noncomputable def matchUtility (k i : Fin 2) (a : Bool) (θ : Fin 2 → Bool) : ℝ :=
  if i = 0 then if a = θ k then 1 else 0 else 0

/-- Most mechanisms have no belief-independent equilibrium (Börgers, p. 180). An example: if the
first agent wants to choose the alternative which is the payoff type of the *second* agent, then the
mechanism `firstChooses` has no belief-independent Bayesian equilibrium on any type space with a
large variety of certainties, although it is a finite mechanism, for which equilibria exist on the
space of finite types by Proposition 10.5. -/
theorem claim_10_6_guessing {T : Fin 2 → Type*} {𝒯 : TypeSpace (fun _ => Bool) T}
    (hv : 𝒯.LargeVarietyOfCertainties) : ¬ ∃ σ : StrategyProfile T fun _ => Bool,
      IsBayesianEquilibrium (matchUtility 1) 𝒯 firstChooses σ ∧ IsBeliefIndependent 𝒯 σ := by
  rintro ⟨σ, h, hσ⟩
  have h1 := (proposition_10_4 h hσ hv).1.2
  have h2 : ∀ b : Bool, ∃ τ : (i : Fin 2) → T i, 𝒯.payoffTypes τ = fun _ => b := fun b => by
    choose τ hτ using fun i => hv.everyPayoffType i b
    exact ⟨τ, funext hτ⟩
  have h3 : ∀ b : Bool, ∀ τ : (i : Fin 2) → T i, 𝒯.payoffTypes τ = (fun _ => b) →
      1 ≤ (σ 0 (τ 0)).weights b := by
    intro b τ hτ
    have h4 := h1 0 τ (dirac b)
    unfold exPostUtility at h4
    rw [expect_firstChooses, expect_firstChooses, hτ, Function.update_self,
      Function.update_self, expect_dirac] at h4
    simp only [matchUtility, ↓reduceIte] at h4
    rwa [expect_single] at h4
  obtain ⟨τ, hτ⟩ := h2 true
  -- the first agent has the same type as in `τ`, the second one has the payoff type `false`
  obtain ⟨y, hy⟩ := hv.everyPayoffType 1 false
  have h5 := h1 0 (Function.update τ 1 y) (dirac false)
  unfold exPostUtility at h5
  rw [expect_firstChooses, expect_firstChooses, 𝒯.payoffTypes_update, hτ, hy,
    Function.update_self, Function.update_self, expect_dirac] at h5
  simp only [matchUtility, ↓reduceIte, Function.update_self] at h5
  rw [expect_single, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h5
  have h6 := h3 true τ hτ
  have h7 := (σ 0 (τ 0)).total_of_fintype
  rw [Fintype.sum_bool] at h7
  linarith

/-- If the first agent wants to choose his *own* payoff type, then the choice of the own payoff type
is a belief-independent Bayesian equilibrium of `firstChooses` on every type space. So the
hypotheses of Propositions 10.3 and 10.4 can be satisfied by an equilibrium in which behaviour
varies with the payoff type. -/
theorem claim_10_6_own_type {T : Fin 2 → Type*} (𝒯 : TypeSpace (fun _ => Bool) T) :
    IsBayesianEquilibrium (matchUtility 0) 𝒯 firstChooses (truthfulReduced 𝒯) ∧
      IsBeliefIndependent 𝒯 (truthfulReduced 𝒯) := by
  refine ⟨(isExPostEquilibrium_iff.2 fun i τ ν => ?_).1, fun i x y hxy => by
    simp only [truthfulReduced, hxy]⟩
  unfold exPostUtility
  by_cases hi : i = 0
  · subst hi
    rw [expect_firstChooses, expect_firstChooses, Function.update_self, Function.update_self]
    refine (expect_mono (g := fun _ => 1) fun a _ => ?_).trans ?_
    · unfold matchUtility
      split_ifs <;> norm_num
    · rw [expect_const]
      simp [truthfulReduced, matchUtility]
  · simp [matchUtility, hi]

end Borgers.RobustDesign
