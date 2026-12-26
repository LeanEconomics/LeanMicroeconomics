/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianDesign.Definitions

/-!
# The revelation principle

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 6.2 (pp. 114-115). The
designer proposes a game and a Bayesian equilibrium of it; then truth telling is a Bayesian
equilibrium of the corresponding direct mechanism.

A game has message sets `M i`, an outcome function `g` and payments `τ`. An extensive game enters
through the plans of action of its players.

* `revelation_principle`: pure strategies. No measurability or integrability is needed.
* `revelation_principle_mixed`: mixed strategies, independent across agents. The outcome is then
  random at given types, so the direct mechanism maps type vectors into probability distributions
  over `A` (the alternatives of p. 116) and the expected payments.
* `isBIC_iff_truthful`: Definition 6.3 says that truth telling is an equilibrium of the direct
  mechanism.
* `isBIC_of_dominant`: a dominant strategy incentive-compatible mechanism is Bayesian
  incentive-compatible for all beliefs (used on p. 118).
-/

namespace Borgers.BayesianDesign

open MeasureTheory
open Krishna.InterdependentMechanisms (glue glue_self glue_ne)

variable {ι A : Type*} {Θ M : ι → Type*} [DecidableEq ι] [∀ i, MeasurableSpace (Θ i)]

/-- The messages sent at the type vector `θ` if the agents follow the strategies `σ`. -/
def messages (σ : (i : ι) → Θ i → M i) (θ : (i : ι) → Θ i) : (i : ι) → M i := fun j => σ j (θ j)

/-- **Bayesian equilibrium** (Börgers, p. 114) in pure strategies of the game with message sets
`M i`, outcome function `g` and payments `τ`: no type of any agent gains by another message. -/
def IsBayesianEquilibrium (β : (i : ι) → Θ i → Measure (Others Θ i)) (u : (i : ι) → A → Θ i → ℝ)
    (g : ((i : ι) → M i) → A) (τ : ι → ((i : ι) → M i) → ℝ) (σ : (i : ι) → Θ i → M i) : Prop :=
  ∀ i (x : Θ i) (m : M i),
    ∫ o, (u i (g (Function.update (messages σ (glue i x o)) i m)) x -
        τ i (Function.update (messages σ (glue i x o)) i m)) ∂β i x ≤
      ∫ o, (u i (g (messages σ (glue i x o))) x - τ i (messages σ (glue i x o))) ∂β i x

omit [∀ i, MeasurableSpace (Θ i)] in
theorem messages_update (σ : (i : ι) → Θ i → M i) (i : ι) (x r : Θ i) (o : Others Θ i) :
    Function.update (messages σ (glue i x o)) i (σ i r) = messages σ (glue i r o) := by
  funext j
  by_cases h : j = i
  · subst h; simp [messages]
  · rw [Function.update_of_ne h, messages, messages, glue_ne i x o ⟨j, h⟩, glue_ne i r o ⟨j, h⟩]

/-- **The revelation principle** (Börgers, pp. 114-115). If `σ` is a Bayesian equilibrium of a game,
the direct mechanism that maps types into the equilibrium outcome and payments is Bayesian
incentive-compatible. By construction it has the same decision and payments at every type vector. -/
theorem revelation_principle {β : (i : ι) → Θ i → Measure (Others Θ i)}
    {u : (i : ι) → A → Θ i → ℝ} {g : ((i : ι) → M i) → A} {τ : ι → ((i : ι) → M i) → ℝ}
    {σ : (i : ι) → Θ i → M i} (h : IsBayesianEquilibrium β u g τ σ) :
    IsBIC β u (fun θ => g (messages σ θ)) fun i θ => τ i (messages σ θ) := by
  intro i x r
  have := h i x (σ i r)
  simp only [messages_update] at this
  exact this

/-- Definition 6.3 (Börgers, p. 115): a direct mechanism is Bayesian incentive-compatible if and
only if truth telling is a Bayesian equilibrium of the game in which the agents report types. -/
theorem isBIC_iff_truthful {β : (i : ι) → Θ i → Measure (Others Θ i)} {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} {t : ι → ((i : ι) → Θ i) → ℝ} :
    IsBIC β u q t ↔ IsBayesianEquilibrium β u q t fun _ x => x :=
  forall₃_congr fun i x r => by
    have := fun o => messages_update (fun (j : ι) (y : Θ j) => y) i x r o
    simp only [this]
    rfl

/-- A mechanism in which truth telling is a dominant strategy is Bayesian incentive-compatible for
all beliefs for which the expectations exist (used by Börgers, p. 118). -/
theorem isBIC_of_dominant {β : (i : ι) → Θ i → Measure (Others Θ i)} {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} {t : ι → ((i : ι) → Θ i) → ℝ} (hu : HasInterimUtility β u q)
    (ht : HasInterimPayments β t)
    (h : ∀ θ i (r : Θ i), u i (q (Function.update θ i r)) (θ i) - t i (Function.update θ i r) ≤
      u i (q θ) (θ i) - t i θ) : IsBIC β u q t := by
  intro i x r
  refine integral_mono ((hu i x r).sub (ht i x r)) ((hu i x x).sub (ht i x x)) fun o => ?_
  have := h (glue i x o) i r
  rwa [Krishna.InterdependentMechanisms.glue_update, glue_self] at this

/-! ## Mixed strategies -/

variable [Fintype ι] [∀ i, MeasurableSpace (M i)]

/-- The distribution of the messages at the type vector `θ` if the agents mix independently
according to `σ`. -/
noncomputable def mixedMessages (σ : (i : ι) → Θ i → Measure (M i)) (θ : (i : ι) → Θ i) :
    Measure ((i : ι) → M i) := Measure.pi fun j => σ j (θ j)

/-- **Bayesian equilibrium in mixed strategies** (Börgers, p. 114): no type of any agent gains by
another probability distribution `ν` over messages. -/
def IsMixedEquilibrium (β : (i : ι) → Θ i → Measure (Others Θ i)) (u : (i : ι) → A → Θ i → ℝ)
    (g : ((i : ι) → M i) → A) (τ : ι → ((i : ι) → M i) → ℝ)
    (σ : (i : ι) → Θ i → Measure (M i)) : Prop :=
  ∀ i (x : Θ i) (ν : Measure (M i)), IsProbabilityMeasure ν →
    ∫ o, ∫ m, (u i (g m) x - τ i m)
        ∂Measure.pi (Function.update (fun j => σ j (glue i x o j)) i ν) ∂β i x ≤
      ∫ o, ∫ m, (u i (g m) x - τ i m) ∂mixedMessages σ (glue i x o) ∂β i x

/-- **The revelation principle for mixed strategies** (Börgers, pp. 114-115). Let `σ` be a Bayesian
equilibrium in mixed strategies. The direct mechanism that maps `θ` into the equilibrium
distribution of the decision and the expected equilibrium payments is Bayesian
incentive-compatible; the utility of a distribution over `A` is expected utility. -/
theorem revelation_principle_mixed [MeasurableSpace A]
    {β : (i : ι) → Θ i → Measure (Others Θ i)} {u : (i : ι) → A → Θ i → ℝ}
    {g : ((i : ι) → M i) → A} {τ : ι → ((i : ι) → M i) → ℝ} {σ : (i : ι) → Θ i → Measure (M i)}
    (hσ : ∀ i x, IsProbabilityMeasure (σ i x)) (hg : Measurable g)
    (hum : ∀ i x, Measurable fun a => u i a x)
    (hu : ∀ i x θ, Integrable (fun m => u i (g m) x) (mixedMessages σ θ))
    (hτ : ∀ i θ, Integrable (τ i) (mixedMessages σ θ)) (h : IsMixedEquilibrium β u g τ σ) :
    IsBIC β (fun i (Q : Measure A) x => ∫ a, u i a x ∂Q) (fun θ => (mixedMessages σ θ).map g)
      fun i θ => ∫ m, τ i m ∂mixedMessages σ θ := by
  have key : ∀ i x θ, ∫ a, u i a x ∂(mixedMessages σ θ).map g - ∫ m, τ i m ∂mixedMessages σ θ =
      ∫ m, (u i (g m) x - τ i m) ∂mixedMessages σ θ := by
    intro i x θ
    rw [integral_map hg.aemeasurable (hum i x).aestronglyMeasurable,
      integral_sub (hu i x θ) (hτ i θ)]
  intro i x r
  have h1 := h i x (σ i r) (hσ i r)
  have h2 : ∀ o, Function.update (fun j => σ j (glue i x o j)) i (σ i r) =
      fun j => σ j (glue i r o j) := fun o => messages_update σ i x r o
  simp only [h2] at h1
  simp only [interimUtility, key]
  exact h1

/-- The hypotheses of the revelation principle can be met: a game with a random equilibrium. A
single agent with one type picks one of two worthless alternatives with equal probability. -/
theorem revelation_principle_instance :
    let σ : Unit → Unit → Measure Bool := fun _ _ =>
      (2 : ENNReal)⁻¹ • Measure.dirac true + (2 : ENNReal)⁻¹ • Measure.dirac false
    (∀ i x, IsProbabilityMeasure (σ i x)) ∧
      IsMixedEquilibrium (Θ := fun _ : Unit => Unit) (fun _ _ => Measure.dirac fun _ => ())
        (fun _ (_ : Bool) _ => 0) (fun m => m ()) (fun _ _ => 0) σ := by
  refine ⟨fun _ _ => ⟨by simp [ENNReal.inv_two_add_inv_two]⟩, fun i x ν _ => by simp⟩

end Borgers.BayesianDesign
