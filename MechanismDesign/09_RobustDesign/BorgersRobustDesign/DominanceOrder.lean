/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.RevelationPrinciple

/-!
# The mechanism designer's ranking of mechanisms

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.9 (pp. 191-193): robust
mechanism design without a common prior.

* `WelfareFunction` (Definition 10.14); `exPostParetoWelfare`, `interimParetoWelfare`,
  `revenueWelfare` (Definition 10.15).
* `RanksAbove` (Definition 10.16): the partial order of mechanisms and their equilibria;
  `Dominates` is the case of direct mechanisms with truth-telling.
* `undominatedMechanisms`: the set which the designer looks for (p. 193).
* `claim_10_9_any_belief`: whoever ranks one mechanism above another prefers it for every belief
  about the type vectors that does not exclude all type vectors with a strict difference (p. 193).
* `claim_10_9_incomplete_pareto`, `claim_10_9_incomplete_types`: the two sources of incompleteness
  of the ranking (p. 193).
* `claim_10_9_expost_interim`: if ex post Pareto welfare is at least as large for all type vectors,
  so is interim Pareto welfare.

The outcomes of a mechanism are lotteries, so the utilities and transfers in Definition 10.15 are
expected values under the lottery `g(τ)`. The book writes `uᵢ(g(τ))`; since utility may depend on
payoff types we use `uᵢ(g(τ), θ̂(τ))`.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

universe w

variable {ι : Type*} {Θ : ι → Type*} {A κ : Type*}

/-! ## Welfare functions -/

/-- **Definition 10.14** (Börgers, p. 191). A welfare function assigns to every type space, direct
mechanism and type vector a vector in `κ → ℝ`; the book takes `κ = {1, …, m}`. The value is welfare
if all agents report truthfully. Vectors are ordered by components (`claim_10_9_vector_order`). -/
abbrev WelfareFunction (Θ : ι → Type*) (A κ : Type*) :=
  ∀ T : ι → Type w, TypeSpace Θ T → DirectMechanism T A → ((i : ι) → T i) → κ → ℝ

/-- The order on `ℝ^m` (Börgers, p. 191): a vector is larger than another one if it is at least as
large in every component and larger in some component. -/
theorem claim_10_9_vector_order (v v' : κ → ℝ) :
    v < v' ↔ (∀ k, v k ≤ v' k) ∧ ∃ k, v k < v' k := Pi.lt_def

/-- **Definition 10.15**, part 1 (Börgers, p. 192): ex post Pareto welfare, the vector of the
utilities of the agents at the type vector `τ`. -/
noncomputable def exPostParetoWelfare (u : ι → A → ((i : ι) → Θ i) → ℝ) :
    WelfareFunction.{w} Θ A ι :=
  fun _ 𝒯 G τ i => expect (G.outcome τ) fun a => u i a (𝒯.payoffTypes τ)

/-- **Definition 10.15**, part 2 (Börgers, p. 192): interim Pareto welfare, the vector of the
expected utilities of the types `τᵢ`, each computed with the belief of `τᵢ`. -/
noncomputable def interimParetoWelfare [DecidableEq ι] (u : ι → A → ((i : ι) → Θ i) → ℝ) :
    WelfareFunction.{w} Θ A ι :=
  fun _ 𝒯 G τ i => expect (𝒯.belief i (τ i)) fun η =>
    expect (G.outcome (combine i (τ i) η)) fun a => u i a (𝒯.payoffTypes (combine i (τ i) η))

/-- **Definition 10.15**, part 3 (Börgers, p. 192): with quasi-linear utility, revenue is the sum of
the transfers of the agents. -/
noncomputable def revenueWelfare [Fintype ι] : WelfareFunction.{w} Θ (A × (ι → ℝ)) Unit :=
  fun _ _ G τ _ => expect (G.outcome τ) fun o => ∑ i, o.2 i

variable {T : ι → Type w}

/-! ## The ranking -/

/-- **Definition 10.16** (Börgers, p. 192) for direct mechanisms with truth-telling: welfare from
`G'` is at least as large as welfare from `G` for every type vector, and larger for some type
vector. -/
def Dominates (W : WelfareFunction.{w} Θ A κ) (𝒯 : TypeSpace Θ T) (G' G : DirectMechanism T A) :
    Prop :=
  (∀ τ, W _ 𝒯 G τ ≤ W _ 𝒯 G' τ) ∧ ∃ τ, W _ 𝒯 G τ < W _ 𝒯 G' τ

/-- **Definition 10.16** (Börgers, p. 192). The designer ranks the mechanism `M'` with the
strategies `σ'` above the mechanism `M` with the strategies `σ`. The welfare of a mechanism with its
equilibrium is that of the direct mechanism with the same outcomes (Proposition 10.2). -/
def RanksAbove [Fintype ι] [DecidableEq ι] {S S' : ι → Type*} (W : WelfareFunction.{w} Θ A κ)
    (𝒯 : TypeSpace Θ T) (M' : Mechanism S' A) (σ' : StrategyProfile T S') (M : Mechanism S A)
    (σ : StrategyProfile T S) : Prop := Dominates W 𝒯 (directOf 𝒯 M' σ') (directOf 𝒯 M σ)

/-- The undominated mechanisms in the set `𝓕` of feasible mechanisms (Börgers, p. 193): the designer
ranks no feasible mechanism above them. -/
def undominatedMechanisms (W : WelfareFunction.{w} Θ A κ) (𝒯 : TypeSpace Θ T)
    (𝓕 : Set (DirectMechanism T A)) : Set (DirectMechanism T A) :=
  {G | G ∈ 𝓕 ∧ ∀ G' ∈ 𝓕, ¬ Dominates W 𝒯 G' G}

/-- The ranking is a strict partial order (Börgers, pp. 192-193). -/
theorem claim_10_9_partial_order (W : WelfareFunction.{w} Θ A κ) (𝒯 : TypeSpace Θ T) :
    (∀ G, ¬ Dominates W 𝒯 G G) ∧
      ∀ G₁ G₂ G₃, Dominates W 𝒯 G₁ G₂ → Dominates W 𝒯 G₂ G₃ → Dominates W 𝒯 G₁ G₃ :=
  ⟨fun _ h => h.2.elim fun _ hτ => lt_irrefl _ hτ, fun _ _ _ h1 h2 =>
    ⟨fun τ => (h2.1 τ).trans (h1.1 τ), h1.2.imp fun τ hτ => (h2.1 τ).trans_lt hτ⟩⟩

/-- Text after Definition 10.16 (Börgers, p. 193): if the designer ranks `G'` above `G`, then she
prefers `G'` whatever her belief `μ` about the type vectors is. Expected welfare from `G'` is at
least as large in every component, and it is larger if `μ` does not ignore a type vector at which
`G'` is better. -/
theorem claim_10_9_any_belief {W : WelfareFunction.{w} Θ A κ} {𝒯 : TypeSpace Θ T}
    {G' G : DirectMechanism T A} (h : Dominates W 𝒯 G' G) (μ : Lottery ((i : ι) → T i)) :
    ((fun k => expect μ fun τ => W _ 𝒯 G τ k) ≤ fun k => expect μ fun τ => W _ 𝒯 G' τ k) ∧
      ((∃ τ ∈ μ.weights.support, W _ 𝒯 G τ < W _ 𝒯 G' τ) →
        (fun k => expect μ fun τ => W _ 𝒯 G τ k) < fun k => expect μ fun τ => W _ 𝒯 G' τ k) := by
  have h1 : (fun k => expect μ fun τ => W _ 𝒯 G τ k) ≤ fun k => expect μ fun τ => W _ 𝒯 G' τ k :=
    fun k => expect_mono fun τ _ => h.1 τ k
  refine ⟨h1, fun ⟨τ, hτ, hlt⟩ => Pi.lt_def.2 ⟨h1, ?_⟩⟩
  obtain ⟨k, hk⟩ := (Pi.lt_def.1 hlt).2
  exact ⟨k, expect_lt (fun τ _ => h.1 τ k) hτ hk⟩

/-- Interim Pareto welfare is the expected utility of truth-telling in the direct mechanism. -/
theorem interimParetoWelfare_eq [Fintype ι] [DecidableEq ι] (u : ι → A → ((i : ι) → Θ i) → ℝ)
    (𝒯 : TypeSpace Θ T) (G : DirectMechanism T A) (τ : (i : ι) → T i) (i : ι) :
    interimParetoWelfare u _ 𝒯 G τ i = interimUtility u 𝒯 G (truthful T) i (τ i) (dirac (τ i)) :=
  (interimUtility_truthful u 𝒯 G i (τ i) (τ i)).symm

/-- Interim Pareto welfare of a mechanism with its equilibrium: the vector of the equilibrium
utilities of the types. -/
theorem interimParetoWelfare_directOf [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T) (M : Mechanism S A)
    (σ : StrategyProfile T S) (τ : (i : ι) → T i) (i : ι) :
    interimParetoWelfare u _ 𝒯 (directOf 𝒯 M σ) τ i =
      interimUtility u 𝒯 M σ i (τ i) (σ i (τ i)) := by
  rw [interimParetoWelfare_eq, interimUtility_directOf]

/-- Interim Pareto welfare is the conditional expectation of ex post Pareto welfare. So interim
welfare from `G'` is at least as large for all types if ex post welfare is for all type vectors. -/
theorem claim_10_9_expost_interim [DecidableEq ι] {u : ι → A → ((i : ι) → Θ i) → ℝ}
    {𝒯 : TypeSpace Θ T} {G' G : DirectMechanism T A}
    (h : ∀ τ, exPostParetoWelfare u _ 𝒯 G τ ≤ exPostParetoWelfare u _ 𝒯 G' τ) (τ : (i : ι) → T i) :
    interimParetoWelfare u _ 𝒯 G τ ≤ interimParetoWelfare u _ 𝒯 G' τ :=
  fun i => expect_mono fun η _ => h (combine i (τ i) η) i

/-! ## The ranking is incomplete -/

/-- The first source of incompleteness (Börgers, p. 193): the welfare objective may itself be an
incomplete order. With one type of each of two agents and two alternatives, on which the agents
disagree, no constant mechanism is ranked above the other by ex post or interim Pareto welfare. -/
theorem claim_10_9_incomplete_pareto :
    ∃ (u : Fin 2 → Bool → (Fin 2 → Unit) → ℝ) (𝒯 : TypeSpace (fun _ : Fin 2 => Unit) fun _ => Unit)
      (G G' : DirectMechanism (fun _ : Fin 2 => Unit) Bool),
      (¬ Dominates (exPostParetoWelfare u) 𝒯 G G' ∧ ¬ Dominates (exPostParetoWelfare u) 𝒯 G' G) ∧
      ¬ Dominates (interimParetoWelfare u) 𝒯 G G' ∧
        ¬ Dominates (interimParetoWelfare u) 𝒯 G' G := by
  refine ⟨fun i a _ => if (i = 0 ↔ a = true) then 1 else 0,
    ⟨fun _ => ⟨()⟩, fun _ => id, fun _ _ => dirac fun _ => ()⟩,
    ⟨fun _ => ⟨()⟩, fun _ => dirac true⟩, ⟨fun _ => ⟨()⟩, fun _ => dirac false⟩,
    ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
  · have h1 := h.1 (fun _ => ()) 1
    norm_num [exPostParetoWelfare] at h1
  · have h1 := h.1 (fun _ => ()) 0
    norm_num [exPostParetoWelfare] at h1
  · have h1 := h.1 (fun _ => ()) 1
    norm_num [interimParetoWelfare] at h1
  · have h1 := h.1 (fun _ => ()) 0
    norm_num [interimParetoWelfare] at h1

/-- The second source of incompleteness (Börgers, p. 193): the comparison need not be uniform over
the type space, also with a real-valued objective. Agent 1 pays one dollar if he has the type `true`
in one mechanism, and if he has the type `false` in the other one; each has a higher revenue than
the other one for some type vectors. -/
theorem claim_10_9_incomplete_types :
    ∃ (𝒯 : TypeSpace (fun _ : Fin 2 => Bool) fun _ => Bool)
      (G G' : DirectMechanism (fun _ : Fin 2 => Bool) (Unit × (Fin 2 → ℝ))),
      ¬ Dominates revenueWelfare 𝒯 G G' ∧ ¬ Dominates revenueWelfare 𝒯 G' G := by
  refine ⟨⟨fun _ => ⟨true⟩, fun _ => id, fun _ _ => dirac fun _ => true⟩,
    ⟨fun _ => ⟨true⟩, fun τ => dirac ((), fun i => if i = 0 ∧ τ 0 = true then 1 else 0)⟩,
    ⟨fun _ => ⟨true⟩, fun τ => dirac ((), fun i => if i = 0 ∧ τ 0 = false then 1 else 0)⟩,
    fun h => ?_, fun h => ?_⟩
  · have h1 := h.1 (fun _ => false) ()
    norm_num [revenueWelfare] at h1
  · have h1 := h.1 (fun _ => true) ()
    norm_num [revenueWelfare] at h1

end Borgers.RobustDesign
