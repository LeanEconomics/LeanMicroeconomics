import StrzaleckiRandomUtility.AxiomsCoherency
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic
import CEFoundations.LinearAlternative
import StrzaleckiRandomUtility.SmallSets
import Mathlib.Probability.Moments.Covariance
import StrzaleckiRandomUtility.Regularity
import CEStochasticChoice.ExpectedCountable
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Dynamic random utility: the basic objects

Strzalecki, *Stochastic Choice Theory*, Section 7.1 (pp. 100-102): the simple domain (Assumption
7.2), joint choice probabilities `ρ(x₁, x₂; A₁, A₂)`, dynamic stochastic choice functions, and
dynamic random utility (Definition 7.3).

* The sets `X₁` and `X₂` of alternatives are arbitrary.
* A `JointSCF` gives a probability distribution on `A₁ × A₂` for every pair of menus: this is the
  simple domain, where the second menu does not depend on the first choice.
* A `DynamicSCF` is a stochastic choice function in period 1 together with one in period 2 for every
  history `(x₁, A₁)`. Its values after histories of probability zero have no meaning, and no
  statement uses them.
* The two forms are equivalent if the first choice probabilities do not depend on the second menu
  (`claim_7_1_dynamic_scf`), which the book assumes in its notation.
-/

namespace Strzalecki.DynamicChoice

open MeasureTheory
open Strzalecki.RandomUtility

universe u v

/-! ### Joint choice probabilities -/

/-- **Joint choice probabilities on the simple domain** (Strzalecki, p. 101): `ρ.P A₁ A₂ x₁ x₂` is
the book's `ρ(x₁, x₂; A₁, A₂)`; it is zero if `x₁ ∉ A₁` or `x₂ ∉ A₂`. -/
structure JointSCF (X₁ : Type u) (X₂ : Type v) where
  /-- the probability `ρ(x₁, x₂; A₁, A₂)` -/
  P : Finset X₁ → Finset X₂ → X₁ → X₂ → ℝ
  nonneg : ∀ A₁ A₂ x₁ x₂, 0 ≤ P A₁ A₂ x₁ x₂
  eq_zero : ∀ A₁ A₂ x₁ x₂, ¬ (x₁ ∈ A₁ ∧ x₂ ∈ A₂) → P A₁ A₂ x₁ x₂ = 0
  sum_eq_one : ∀ (A₁ : Finset X₁) (A₂ : Finset X₂), A₁.Nonempty → A₂.Nonempty →
    ∑ x₁ ∈ A₁, ∑ x₂ ∈ A₂, P A₁ A₂ x₁ x₂ = 1

/-- **A dynamic stochastic choice function** (Strzalecki, p. 101): choice probabilities
`ρ₁(x₁, A₁)` in period 1 and `ρ₂(x₂, A₂ | x₁, A₁)` in period 2 after the history `(x₁, A₁)`. -/
structure DynamicSCF (X₁ : Type u) (X₂ : Type v) where
  /-- the choice probabilities `ρ₁` of period 1 -/
  first : SCF X₁
  /-- the choice probabilities `ρ₂(· | x₁, A₁)` of period 2; the arguments are `A₁` and `x₁` -/
  second : Finset X₁ → X₁ → SCF X₂

variable {X₁ : Type u} {X₂ : Type v}

/-- Two joint stochastic choice functions are equal if they agree on all `x₁ ∈ A₁`, `x₂ ∈ A₂`. -/
theorem JointSCF.ext_of_mem {ρ τ : JointSCF X₁ X₂}
    (h : ∀ A₁ A₂, ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, ρ.P A₁ A₂ x₁ x₂ = τ.P A₁ A₂ x₁ x₂) : ρ = τ := by
  have h1 : ρ.P = τ.P := by
    funext A₁ A₂ x₁ x₂
    by_cases hx : x₁ ∈ A₁ ∧ x₂ ∈ A₂
    · exact h A₁ A₂ x₁ hx.1 x₂ hx.2
    · rw [ρ.eq_zero _ _ _ _ hx, τ.eq_zero _ _ _ _ hx]
  cases ρ
  cases τ
  cases h1
  rfl

open Classical in
/-- Joint choice probabilities from nonnegative numbers with sum one on all pairs of menus; the
values outside the menus are replaced by zero. -/
noncomputable def JointSCF.mk' (r : Finset X₁ → Finset X₂ → X₁ → X₂ → ℝ)
    (h0 : ∀ A₁ A₂, ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, 0 ≤ r A₁ A₂ x₁ x₂)
    (h1 : ∀ (A₁ : Finset X₁) (A₂ : Finset X₂), A₁.Nonempty → A₂.Nonempty →
      ∑ x₁ ∈ A₁, ∑ x₂ ∈ A₂, r A₁ A₂ x₁ x₂ = 1) : JointSCF X₁ X₂ where
  P A₁ A₂ x₁ x₂ := if x₁ ∈ A₁ ∧ x₂ ∈ A₂ then r A₁ A₂ x₁ x₂ else 0
  nonneg A₁ A₂ x₁ x₂ := by
    split_ifs with h
    · exact h0 _ _ _ h.1 _ h.2
    · exact le_rfl
  eq_zero _ _ _ _ h := ite_eq_right h
  sum_eq_one A₁ A₂ h₁ h₂ := (Finset.sum_congr rfl fun _ hx => Finset.sum_congr rfl fun _ hy =>
    ite_eq_left ⟨hx, hy⟩).trans (h1 A₁ A₂ h₁ h₂)

/-- The values of `JointSCF.mk'` on the menus. -/
theorem JointSCF.mk'_apply {r : Finset X₁ → Finset X₂ → X₁ → X₂ → ℝ}
    {h0 : ∀ A₁ A₂, ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, 0 ≤ r A₁ A₂ x₁ x₂}
    {h1 : ∀ (A₁ : Finset X₁) (A₂ : Finset X₂), A₁.Nonempty → A₂.Nonempty →
      ∑ x₁ ∈ A₁, ∑ x₂ ∈ A₂, r A₁ A₂ x₁ x₂ = 1} {A₁ : Finset X₁} {A₂ : Finset X₂} {x₁ : X₁} {x₂ : X₂}
    (hx₁ : x₁ ∈ A₁) (hx₂ : x₂ ∈ A₂) :
    (JointSCF.mk' r h0 h1).P A₁ A₂ x₁ x₂ = r A₁ A₂ x₁ x₂ := ite_eq_left ⟨hx₁, hx₂⟩

/-- The joint choice probabilities with the two periods exchanged. -/
def JointSCF.swap (ρ : JointSCF X₁ X₂) : JointSCF X₂ X₁ where
  P A₂ A₁ x₂ x₁ := ρ.P A₁ A₂ x₁ x₂
  nonneg _ _ _ _ := ρ.nonneg _ _ _ _
  eq_zero _ _ _ _ h := ρ.eq_zero _ _ _ _ fun h' => h h'.symm
  sum_eq_one A₂ A₁ h₂ h₁ := by
    rw [Finset.sum_comm]
    exact ρ.sum_eq_one A₁ A₂ h₁ h₂

/-- The choice probabilities of period 1 if the menu of period 2 is `A₂`:
`∑_{x₂ ∈ A₂} ρ(x₁, x₂; A₁, A₂)`. -/
def JointSCF.fst (ρ : JointSCF X₁ X₂) (A₂ : Menu X₂) : SCF X₁ where
  P A₁ x₁ := ∑ x₂ ∈ A₂.1, ρ.P A₁ A₂.1 x₁ x₂
  nonneg _ _ := Finset.sum_nonneg fun _ _ => ρ.nonneg _ _ _ _
  eq_zero _ _ h := Finset.sum_eq_zero fun _ _ => ρ.eq_zero _ _ _ _ fun h' => h h'.1
  sum_eq_one A₁ h := ρ.sum_eq_one A₁ A₂.1 h A₂.2

/-- The choice probabilities of period 2 if the menu of period 1 is `A₁`:
`∑_{x₁ ∈ A₁} ρ(x₁, x₂; A₁, A₂)`. -/
def JointSCF.snd (ρ : JointSCF X₁ X₂) (A₁ : Menu X₁) : SCF X₂ := ρ.swap.fst A₁

/-- The value of `JointSCF.snd`. -/
theorem JointSCF.snd_apply (ρ : JointSCF X₁ X₂) (A₁ : Menu X₁) (A₂ : Finset X₂) (x₂ : X₂) :
    (ρ.snd A₁).P A₂ x₂ = ∑ x₁ ∈ A₁.1, ρ.P A₁.1 A₂ x₁ x₂ := rfl

/-- The joint choice probabilities `ρ₁(x₁, A₁) ρ₂(x₂, A₂ | x₁, A₁)` of a dynamic stochastic choice
function. -/
def DynamicSCF.joint (d : DynamicSCF X₁ X₂) : JointSCF X₁ X₂ where
  P A₁ A₂ x₁ x₂ := d.first.P A₁ x₁ * (d.second A₁ x₁).P A₂ x₂
  nonneg _ _ _ _ := mul_nonneg (d.first.nonneg _ _) ((d.second _ _).nonneg _ _)
  eq_zero A₁ A₂ x₁ x₂ h := by
    by_cases h1 : x₁ ∈ A₁
    · rw [(d.second A₁ x₁).eq_zero A₂ x₂ fun h2 => h ⟨h1, h2⟩, mul_zero]
    · rw [d.first.eq_zero A₁ x₁ h1, zero_mul]
  sum_eq_one A₁ A₂ h₁ h₂ := by
    simp only [← Finset.mul_sum, (d.second _ _).sum_eq_one A₂ h₂, mul_one]
    exact d.first.sum_eq_one A₁ h₁

/-- Summing the joint probabilities over the second choice gives `ρ₁`. -/
theorem DynamicSCF.sum_joint (d : DynamicSCF X₁ X₂) (A₁ : Finset X₁) (A₂ : Menu X₂) (x₁ : X₁) :
    ∑ x₂ ∈ A₂.1, d.joint.P A₁ A₂.1 x₁ x₂ = d.first.P A₁ x₁ := by
  change ∑ x₂ ∈ A₂.1, d.first.P A₁ x₁ * (d.second A₁ x₁).P A₂.1 x₂ = _
  rw [← Finset.mul_sum, (d.second A₁ x₁).sum_eq_one A₂.1 A₂.2, mul_one]

/-- The first choice probabilities do not depend on the menu of period 2; the book assumes this by
writing `ρ₁(x₁, A₁)` (Strzalecki, p. 102). It is the first half of Axiom 7.5. -/
def FirstMarginality (ρ : JointSCF X₁ X₂) : Prop := ∀ A₁ : Finset X₁, ∀ x₁ ∈ A₁, ∀ A₂ B₂ : Menu X₂,
  ∑ x₂ ∈ A₂.1, ρ.P A₁ A₂.1 x₁ x₂ = ∑ x₂ ∈ B₂.1, ρ.P A₁ B₂.1 x₁ x₂

/-- The first choice probabilities of a dynamic stochastic choice function do not depend on the
second menu. -/
theorem DynamicSCF.firstMarginality (d : DynamicSCF X₁ X₂) : FirstMarginality d.joint :=
  fun A₁ x₁ _ A₂ B₂ => (d.sum_joint A₁ A₂ x₁).trans (d.sum_joint A₁ B₂ x₁).symm

/-- A joint probability is zero if the first choice has probability zero. -/
theorem JointSCF.eq_zero_of_fst (ρ : JointSCF X₁ X₂) {A₁ : Finset X₁} {A₂ : Menu X₂} {x₁ : X₁}
    (h : (ρ.fst A₂).P A₁ x₁ = 0) (x₂ : X₂) : ρ.P A₁ A₂.1 x₁ x₂ = 0 := by
  by_cases h2 : x₂ ∈ A₂.1
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => ρ.nonneg _ _ _ y).1 h x₂ h2
  · exact ρ.eq_zero _ _ _ _ fun h' => h2 h'.2

/-- Every nonempty set has a stochastic choice function; this is used as a value after histories of
probability zero. -/
theorem nonempty_scf (X : Type*) : Nonempty (SCF X) := by
  classical
  exact ⟨SCF.mk' (fun A _ => (A.card : ℝ)⁻¹) (fun _ _ _ => by positivity) fun A hA => by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hA.card_pos.ne')⟩

/-- **The two formulations are equivalent** (Strzalecki, p. 101): joint choice probabilities come
from a dynamic stochastic choice function iff the first choice probabilities do not depend on the
second menu. The set `X₂` is nonempty. -/
theorem claim_7_1_dynamic_scf [Nonempty X₂] (ρ : JointSCF X₁ X₂) :
    (∃ d : DynamicSCF X₁ X₂, d.joint = ρ) ↔ FirstMarginality ρ := by
  classical
  constructor
  · rintro ⟨d, rfl⟩
    exact d.firstMarginality
  · intro h
    obtain ⟨x₀⟩ := ‹Nonempty X₂›
    obtain ⟨τ⟩ := nonempty_scf X₂
    let B : Menu X₂ := ⟨{x₀}, Finset.singleton_nonempty x₀⟩
    have hB : ∀ (A₁ : Finset X₁) (x₁ : X₁) (A₂ : Menu X₂),
        ∑ x₂ ∈ A₂.1, ρ.P A₁ A₂.1 x₁ x₂ = (ρ.fst B).P A₁ x₁ := by
      intro A₁ x₁ A₂
      by_cases hx : x₁ ∈ A₁
      · exact h A₁ x₁ hx A₂ B
      · exact ((ρ.fst A₂).eq_zero A₁ x₁ hx).trans ((ρ.fst B).eq_zero A₁ x₁ hx).symm
    let s : Finset X₁ → X₁ → SCF X₂ := fun A₁ x₁ => if h1 : (ρ.fst B).P A₁ x₁ = 0 then τ else
      { P := fun A₂ x₂ => ρ.P A₁ A₂ x₁ x₂ / (ρ.fst B).P A₁ x₁
        nonneg := fun _ _ => div_nonneg (ρ.nonneg _ _ _ _) ((ρ.fst B).nonneg _ _)
        eq_zero := fun A₂ x₂ hx => by rw [ρ.eq_zero _ _ _ _ fun h' => hx h'.2, zero_div]
        sum_eq_one := fun A₂ hA => by
          rw [← Finset.sum_div, hB A₁ x₁ ⟨A₂, hA⟩, div_self h1] }
    refine ⟨⟨ρ.fst B, s⟩, JointSCF.ext_of_mem fun A₁ A₂ x₁ _ x₂ hx₂ => ?_⟩
    change (ρ.fst B).P A₁ x₁ * (s A₁ x₁).P A₂ x₂ = _
    by_cases h1 : (ρ.fst B).P A₁ x₁ = 0
    · rw [h1, zero_mul]
      exact (ρ.eq_zero_of_fst (A₂ := ⟨A₂, x₂, hx₂⟩) ((hB A₁ x₁ _).trans h1) x₂).symm
    · simp only [s, dite_eq_right h1]
      exact mul_div_cancel₀ _ h1

/-- **The dynamic stochastic choice function is determined by the joint probabilities**
(Strzalecki, p. 101): `ρ₁` everywhere, and `ρ₂` after all histories with positive probability. -/
theorem claim_7_1_dynamic_scf_unique [Nonempty X₂] {d e : DynamicSCF X₁ X₂}
    (h : d.joint = e.joint) : d.first = e.first ∧
      ∀ A₁ x₁, 0 < d.first.P A₁ x₁ → d.second A₁ x₁ = e.second A₁ x₁ := by
  obtain ⟨x₀⟩ := ‹Nonempty X₂›
  have h1 : d.first = e.first := SCF.ext_of_mem fun A₁ x₁ _ => by
    rw [← d.sum_joint A₁ ⟨{x₀}, Finset.singleton_nonempty x₀⟩, h, e.sum_joint]
  refine ⟨h1, fun A₁ x₁ hpos => SCF.ext_of_mem fun A₂ x₂ _ => ?_⟩
  have h2 : d.first.P A₁ x₁ * (d.second A₁ x₁).P A₂ x₂ =
      e.first.P A₁ x₁ * (e.second A₁ x₁).P A₂ x₂ := congrArg (fun ρ => ρ.P A₁ A₂ x₁ x₂) h
  rw [← h1] at h2
  exact mul_left_cancel₀ hpos.ne' h2

/-! ### Dynamic random utility -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Definition 7.3** (Strzalecki, p. 101): the random utilities `U` and `V` of
periods 1 and 2 on the probability space `(Ω, P)` represent `ρ`:
`ρ(x₁, x₂; A₁, A₂) = P(N(x₁, A₁) ∩ N(x₂, A₂))`. -/
structure DRURep (P : Measure Ω) (U : Ω → X₁ → ℝ) (V : Ω → X₂ → ℝ) (ρ : JointSCF X₁ X₂) : Prop where
  isProb : IsProbabilityMeasure P
  measurable₁ : Measurable U
  measurable₂ : Measurable V
  prob_eq : ∀ A₁ A₂, ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂,
    ρ.P A₁ A₂ x₁ x₂ = P.real (argmaxEvent U A₁ x₁ ∩ argmaxEvent V A₂ x₂)

/-- **Definition 7.3** (Strzalecki, p. 101): `ρ` has a dynamic random utility (DRU) representation.
The probability space may be taken in the universe of `X₁ × X₂` (`DRURep.hasDRU`). -/
def HasDRU (ρ : JointSCF X₁ X₂) : Prop :=
  ∃ (Ω : Type (max u v)) (_ : MeasurableSpace Ω) (P : Measure Ω) (U₁ : Ω → X₁ → ℝ)
    (U₂ : Ω → X₂ → ℝ), DRURep P U₁ U₂ ρ

/-- A representation on a probability space in any universe gives `HasDRU`. -/
theorem DRURep.hasDRU {P : Measure Ω} {U₁ : Ω → X₁ → ℝ} {U₂ : Ω → X₂ → ℝ} {ρ : JointSCF X₁ X₂}
    (h : DRURep P U₁ U₂ ρ) : HasDRU ρ := by
  have := h.isProb
  have hm : Measurable fun ω => (U₁ ω, U₂ ω) := h.measurable₁.prodMk h.measurable₂
  refine ⟨(X₁ → ℝ) × (X₂ → ℝ), inferInstance, P.map fun ω => (U₁ ω, U₂ ω), Prod.fst, Prod.snd,
    inferInstance, measurable_fst, measurable_snd, fun A₁ A₂ x₁ hx₁ x₂ hx₂ => ?_⟩
  rw [map_measureReal_apply hm ((measurableSet_argmaxEvent measurable_fst A₁ x₁).inter
    (measurableSet_argmaxEvent measurable_snd A₂ x₂))]
  exact h.prob_eq A₁ A₂ x₁ hx₁ x₂ hx₂

omit [MeasurableSpace Ω] in
/-- In a singleton menu the only alternative is chosen. -/
theorem argmaxEvent_singleton {X : Type*} (U : Ω → X → ℝ) (x : X) :
    argmaxEvent U {x} x = Set.univ := by
  ext ω
  simp [argmaxEvent]

/-- Exchanging the two periods. -/
theorem DRURep.swap {P : Measure Ω} {U₁ : Ω → X₁ → ℝ} {U₂ : Ω → X₂ → ℝ} {ρ : JointSCF X₁ X₂}
    (h : DRURep P U₁ U₂ ρ) : DRURep P U₂ U₁ ρ.swap :=
  ⟨h.isProb, h.measurable₂, h.measurable₁, fun A₂ A₁ x₂ hx₂ x₁ hx₁ =>
    (h.prob_eq A₁ A₂ x₁ hx₁ x₂ hx₂).trans (by rw [Set.inter_comm])⟩

/-- Dynamic random utility is symmetric in the two periods. -/
theorem hasDRU_swap {ρ : JointSCF X₁ X₂} : HasDRU ρ.swap ↔ HasDRU ρ :=
  ⟨fun ⟨_, _, _, _, _, h⟩ => h.swap.hasDRU, fun ⟨_, _, _, _, _, h⟩ => h.swap.hasDRU⟩

/-- For the menu `{x₀}` in period 2 the choices of period 1 have a random utility representation. -/
theorem DRURep.fst_singleton {P : Measure Ω} {U₁ : Ω → X₁ → ℝ} {U₂ : Ω → X₂ → ℝ}
    {ρ : JointSCF X₁ X₂} (h : DRURep P U₁ U₂ ρ) (x₀ : X₂) :
    RURep P U₁ (ρ.fst ⟨{x₀}, Finset.singleton_nonempty x₀⟩) := by
  refine ⟨h.isProb, h.measurable₁, fun A₁ x₁ hx₁ => ?_⟩
  change ∑ x₂ ∈ {x₀}, ρ.P A₁ {x₀} x₁ x₂ = _
  rw [Finset.sum_singleton, h.prob_eq A₁ {x₀} x₁ hx₁ x₀ (Finset.mem_singleton_self x₀),
    argmaxEvent_singleton, Set.inter_univ]

/-- **In a dynamic random utility representation there are no ties** in period 1, if there is an
alternative in period 2. -/
theorem DRURep.isProper₁ [Nonempty X₂] {P : Measure Ω} {U₁ : Ω → X₁ → ℝ} {U₂ : Ω → X₂ → ℝ}
    {ρ : JointSCF X₁ X₂} (h : DRURep P U₁ U₂ ρ) : IsProper P U₁ :=
  (h.fst_singleton (Classical.arbitrary X₂)).isProper

/-- There are no ties in period 2, if there is an alternative in period 1. -/
theorem DRURep.isProper₂ [Nonempty X₁] {P : Measure Ω} {U₁ : Ω → X₁ → ℝ} {U₂ : Ω → X₂ → ℝ}
    {ρ : JointSCF X₁ X₂} (h : DRURep P U₁ U₂ ρ) : IsProper P U₂ := h.swap.isProper₁

/-- For a proper random utility `U` the events `N(x, A)`, `x ∈ A`, split every event `E`. -/
theorem sum_real_inter_argmaxEvent {X : Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → X → ℝ} (hU : Measurable U) (h : IsProper P U) {E : Set Ω} (hE : MeasurableSet E)
    {A : Finset X} (hA : A.Nonempty) : ∑ x ∈ A, P.real (E ∩ argmaxEvent U A x) = P.real E := by
  have hd : Set.Pairwise (A : Set X) fun x y =>
      AEDisjoint P (E ∩ argmaxEvent U A x) (E ∩ argmaxEvent U A y) := by
    intro x hx y hy hxy
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h A hA] with ω hz hω
    obtain ⟨z, -, hu⟩ := hz
    exact hxy ((hu x ⟨hx, hω.1.2⟩).trans (hu y ⟨hy, hω.2.2⟩).symm)
  rw [← measureReal_biUnion_finset₀ hd fun x _ =>
    (hE.inter (measurableSet_argmaxEvent hU A x)).nullMeasurableSet, ← Set.inter_iUnion₂]
  congr 1
  refine Set.inter_eq_left.2 fun ω _ => ?_
  obtain ⟨z, hz, hmax⟩ := A.exists_max_image (U ω) hA
  exact Set.mem_iUnion₂.2 ⟨z, hz, hmax⟩

/-- **The choice probabilities of period 1** under dynamic random utility (Strzalecki, p. 101):
`ρ₁(x₁, A₁) = P(N(x₁, A₁))`, for every menu of period 2. -/
theorem DRURep.fst {P : Measure Ω} {U₁ : Ω → X₁ → ℝ} {U₂ : Ω → X₂ → ℝ} {ρ : JointSCF X₁ X₂}
    (h : DRURep P U₁ U₂ ρ) (A₂ : Menu X₂) : RURep P U₁ (ρ.fst A₂) := by
  have := h.isProb
  refine ⟨h.isProb, h.measurable₁, fun A₁ x₁ hx₁ => ?_⟩
  have : Nonempty X₁ := ⟨x₁⟩
  rw [← sum_real_inter_argmaxEvent h.measurable₂ h.isProper₂
    (measurableSet_argmaxEvent h.measurable₁ A₁ x₁) A₂.2]
  exact Finset.sum_congr rfl fun x₂ hx₂ => h.prob_eq A₁ A₂.1 x₁ hx₁ x₂ hx₂

/-- The choice probabilities of period 2 under dynamic random utility. -/
theorem DRURep.snd {P : Measure Ω} {U₁ : Ω → X₁ → ℝ} {U₂ : Ω → X₂ → ℝ} {ρ : JointSCF X₁ X₂}
    (h : DRURep P U₁ U₂ ρ) (A₁ : Menu X₁) : RURep P U₂ (ρ.snd A₁) := h.swap.fst A₁

/-- `ρ₁(x₁, A₁) = P(N(x₁, A₁))` for a dynamic stochastic choice function (Strzalecki, p. 101). -/
theorem DRURep.first {P : Measure Ω} {U₁ : Ω → X₁ → ℝ} {U₂ : Ω → X₂ → ℝ} {d : DynamicSCF X₁ X₂}
    [Nonempty X₂] (h : DRURep P U₁ U₂ d.joint) : RURep P U₁ d.first := by
  let A₂ : Menu X₂ := ⟨{Classical.arbitrary X₂}, Finset.singleton_nonempty _⟩
  have h1 : d.joint.fst A₂ = d.first := SCF.ext_of_mem fun A₁ x₁ _ => d.sum_joint A₁ A₂ x₁
  exact h1 ▸ h.fst A₂

/-- **Definition 7.3 in terms of conditional probabilities** (Strzalecki, p. 101): the
representation means `ρ₁(x₁, A₁) = P(N(x₁, A₁))` and
`ρ₂(x₂, A₂ | x₁, A₁) = P(N(x₂, A₂) | N(x₁, A₁))` for all `(x₁, A₁)` with `ρ₁(x₁, A₁) > 0`. -/
theorem claim_7_1_conditional [Nonempty X₂] {P : Measure Ω} [IsProbabilityMeasure P]
    {U₁ : Ω → X₁ → ℝ} {U₂ : Ω → X₂ → ℝ} (h₁ : Measurable U₁) (h₂ : Measurable U₂)
    (d : DynamicSCF X₁ X₂) : DRURep P U₁ U₂ d.joint ↔
      (∀ A₁, ∀ x₁ ∈ A₁, d.first.P A₁ x₁ = P.real (argmaxEvent U₁ A₁ x₁)) ∧
      ∀ A₁, ∀ x₁ ∈ A₁, 0 < d.first.P A₁ x₁ → ∀ A₂, ∀ x₂ ∈ A₂, (d.second A₁ x₁).P A₂ x₂ =
        (ProbabilityTheory.cond P (argmaxEvent U₁ A₁ x₁)).real (argmaxEvent U₂ A₂ x₂) := by
  have hc : ∀ A₁ x₁ A₂ x₂, (ProbabilityTheory.cond P (argmaxEvent U₁ A₁ x₁)).real
      (argmaxEvent U₂ A₂ x₂) = (P.real (argmaxEvent U₁ A₁ x₁))⁻¹ *
        P.real (argmaxEvent U₁ A₁ x₁ ∩ argmaxEvent U₂ A₂ x₂) := fun A₁ x₁ A₂ x₂ => by
    rw [measureReal_def, ProbabilityTheory.cond_apply (measurableSet_argmaxEvent h₁ A₁ x₁),
      ENNReal.toReal_mul, ENNReal.toReal_inv]
    rfl
  constructor
  · intro h
    have h1 : ∀ A₁, ∀ x₁ ∈ A₁, d.first.P A₁ x₁ = P.real (argmaxEvent U₁ A₁ x₁) := h.first.prob_eq
    refine ⟨h1, fun A₁ x₁ hx₁ hpos A₂ x₂ hx₂ => ?_⟩
    rw [hc, ← h.prob_eq A₁ A₂ x₁ hx₁ x₂ hx₂, ← h1 A₁ x₁ hx₁]
    exact (inv_mul_cancel_left₀ hpos.ne' _).symm
  · rintro ⟨h1, h2⟩
    refine ⟨inferInstance, h₁, h₂, fun A₁ A₂ x₁ hx₁ x₂ hx₂ => ?_⟩
    change d.first.P A₁ x₁ * (d.second A₁ x₁).P A₂ x₂ = _
    rcases (d.first.nonneg A₁ x₁).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      rw [h1 A₁ x₁ hx₁] at h0
      refine le_antisymm measureReal_nonneg ?_
      rw [h0]
      exact measureReal_mono Set.inter_subset_left
    · rw [h2 A₁ x₁ hx₁ hpos A₂ x₂ hx₂, hc, ← h1 A₁ x₁ hx₁, mul_inv_cancel_left₀ hpos.ne']

/-- **Every pair of random utilities without ties defines joint choice probabilities** that it
represents. -/
theorem exists_druRep (P : Measure Ω) [IsProbabilityMeasure P] {U₁ : Ω → X₁ → ℝ} {U₂ : Ω → X₂ → ℝ}
    (h₁ : Measurable U₁) (h₂ : Measurable U₂) (p₁ : IsProper P U₁) (p₂ : IsProper P U₂) :
    ∃ ρ : JointSCF X₁ X₂, DRURep P U₁ U₂ ρ := by
  refine ⟨JointSCF.mk' (fun A₁ A₂ x₁ x₂ => P.real (argmaxEvent U₁ A₁ x₁ ∩ argmaxEvent U₂ A₂ x₂))
    (fun _ _ _ _ _ _ => measureReal_nonneg) (fun A₁ A₂ hA₁ hA₂ => ?_), inferInstance, h₁, h₂,
    fun A₁ A₂ x₁ hx₁ x₂ hx₂ => JointSCF.mk'_apply hx₁ hx₂⟩
  rw [Finset.sum_congr rfl fun x₁ _ => sum_real_inter_argmaxEvent h₂ p₂
    (measurableSet_argmaxEvent h₁ A₁ x₁) hA₂]
  exact p₁.sum_real_argmaxEvent h₁ hA₁

/-- The joint probabilities are determined by the representation. -/
theorem DRURep.unique {P : Measure Ω} {U₁ : Ω → X₁ → ℝ} {U₂ : Ω → X₂ → ℝ} {ρ τ : JointSCF X₁ X₂}
    (h : DRURep P U₁ U₂ ρ) (h' : DRURep P U₁ U₂ τ) : ρ = τ :=
  JointSCF.ext_of_mem fun A₁ A₂ x₁ hx₁ x₂ hx₂ =>
    (h.prob_eq A₁ A₂ x₁ hx₁ x₂ hx₂).trans (h'.prob_eq A₁ A₂ x₁ hx₁ x₂ hx₂).symm

/-! ### Independence over time -/

/-- The joint choice probabilities are the product of the stochastic choice functions `ρ₁`, `ρ₂`. -/
def productSCF (ρ₁ : SCF X₁) (ρ₂ : SCF X₂) : DynamicSCF X₁ X₂ := ⟨ρ₁, fun _ _ => ρ₂⟩

/-- **Independent utilities give independent choices** (Strzalecki, p. 102): if `U₁` and `U₂` are
independent, then `ρ(x₁, x₂; A₁, A₂) = ρ₁(x₁, A₁) ρ₂(x₂, A₂)`. -/
theorem claim_7_1_independent {P : Measure Ω} {U₁ : Ω → X₁ → ℝ} {U₂ : Ω → X₂ → ℝ}
    {ρ : JointSCF X₁ X₂} (h : DRURep P U₁ U₂ ρ) (hi : ProbabilityTheory.IndepFun U₁ U₂ P)
    (B₁ : Menu X₁) (B₂ : Menu X₂) {A₁ : Finset X₁} {A₂ : Finset X₂} {x₁ : X₁} {x₂ : X₂}
    (hx₁ : x₁ ∈ A₁) (hx₂ : x₂ ∈ A₂) :
    ρ.P A₁ A₂ x₁ x₂ = (ρ.fst B₂).P A₁ x₁ * (ρ.snd B₁).P A₂ x₂ := by
  rw [h.prob_eq A₁ A₂ x₁ hx₁ x₂ hx₂, (h.fst B₂).prob_eq A₁ x₁ hx₁, (h.snd B₁).prob_eq A₂ x₂ hx₂]
  have h1 := hi.measure_inter_preimage_eq_mul _ _ (measurableSet_utilityEvent A₁ x₁)
    (measurableSet_utilityEvent A₂ x₂)
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
  exact congrArg ENNReal.toReal h1

/-- **Independent choices have a representation with independent utilities** (Strzalecki, p. 102):
if the joint probabilities are the product of two random utility stochastic choice functions, then
there is a representation in which `U₁` and `U₂` are independent. -/
theorem claim_7_1_product_representation {ρ₁ : SCF X₁} {ρ₂ : SCF X₂} (h₁ : HasRU ρ₁)
    (h₂ : HasRU ρ₂) : ∃ (Ω : Type (max u v)) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (U₁ : Ω → X₁ → ℝ) (U₂ : Ω → X₂ → ℝ), DRURep P U₁ U₂ (productSCF ρ₁ ρ₂).joint ∧
        ProbabilityTheory.IndepFun U₁ U₂ P := by
  obtain ⟨Ω₁, m₁, P₁, V₁, h₁⟩ := h₁
  obtain ⟨Ω₂, m₂, P₂, V₂, h₂⟩ := h₂
  have := h₁.isProb
  have := h₂.isProb
  refine ⟨Ω₁ × Ω₂, inferInstance, P₁.prod P₂, fun ω => V₁ ω.1, fun ω => V₂ ω.2,
    ⟨inferInstance, h₁.measurable.comp measurable_fst, h₂.measurable.comp measurable_snd,
      fun A₁ A₂ x₁ hx₁ x₂ hx₂ => ?_⟩,
    ProbabilityTheory.indepFun_prod h₁.measurable h₂.measurable⟩
  change ρ₁.P A₁ x₁ * ρ₂.P A₂ x₂ = _
  rw [h₁.prob_eq A₁ x₁ hx₁, h₂.prob_eq A₂ x₂ hx₂, ← measureReal_prod_prod]
  rfl

/-- **Independence over time and product form** (Strzalecki, p. 102), as an equivalence: for joint
choice probabilities with a dynamic random utility representation, there is a representation with
independent `U₁`, `U₂` iff the joint is the product of the marginals. -/
theorem claim_7_1_independent_iff [Nonempty X₁] [Nonempty X₂] {ρ : JointSCF X₁ X₂}
    (h : HasDRU ρ) :
    (∃ (Ω : Type (max u v)) (_ : MeasurableSpace Ω) (P : Measure Ω) (U₁ : Ω → X₁ → ℝ)
      (U₂ : Ω → X₂ → ℝ), DRURep P U₁ U₂ ρ ∧ ProbabilityTheory.IndepFun U₁ U₂ P) ↔
    ∃ (ρ₁ : SCF X₁) (ρ₂ : SCF X₂), ρ = (productSCF ρ₁ ρ₂).joint := by
  let B₁ : Menu X₁ := ⟨{Classical.arbitrary X₁}, Finset.singleton_nonempty _⟩
  let B₂ : Menu X₂ := ⟨{Classical.arbitrary X₂}, Finset.singleton_nonempty _⟩
  constructor
  · rintro ⟨Ω, m, P, U₁, U₂, h, hi⟩
    exact ⟨ρ.fst B₂, ρ.snd B₁, JointSCF.ext_of_mem fun A₁ A₂ x₁ hx₁ x₂ hx₂ =>
      claim_7_1_independent h hi B₁ B₂ hx₁ hx₂⟩
  · rintro ⟨ρ₁, ρ₂, rfl⟩
    obtain ⟨Ω, m, P, U₁, U₂, h⟩ := h
    have e₁ : (productSCF ρ₁ ρ₂).joint.fst B₂ = ρ₁ :=
      SCF.ext_of_mem fun A₁ x₁ _ => (productSCF ρ₁ ρ₂).sum_joint A₁ B₂ x₁
    have e₂ : (productSCF ρ₁ ρ₂).joint.snd B₁ = ρ₂ := SCF.ext_of_mem fun A₂ x₂ _ => by
      change ∑ x₁ ∈ B₁.1, ρ₁.P B₁.1 x₁ * ρ₂.P A₂ x₂ = _
      rw [← Finset.sum_mul, ρ₁.sum_eq_one B₁.1 B₁.2, one_mul]
    exact claim_7_1_product_representation (e₁ ▸ (h.fst B₂).hasRU) (e₂ ▸ (h.snd B₁).hasRU)

/-! ### State-dependent utility -/

/-- **State-dependent dynamic random utility** (Strzalecki, p. 105): the period-2 utility
`U₂(x₂; x₁)` depends on the first choice, `ρ₂(x₂, A₂ | x₁, A₁) = P(U₂(x₂; x₁) =
max_{y₂ ∈ A₂} U₂(y₂; x₁) | N(x₁, A₁))`. The function `U₂ ω x₁` is the utility after the choice `x₁`;
the condition is stated for the joint probabilities. -/
def SDRURep (P : Measure Ω) (U₁ : Ω → X₁ → ℝ) (U₂ : Ω → X₁ → X₂ → ℝ) (ρ : JointSCF X₁ X₂) : Prop :=
  IsProbabilityMeasure P ∧ Measurable U₁ ∧ (∀ x₁, Measurable fun ω => U₂ ω x₁) ∧
    ∀ A₁ A₂, ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, ρ.P A₁ A₂ x₁ x₂ =
      P.real (argmaxEvent U₁ A₁ x₁ ∩ argmaxEvent (fun ω => U₂ ω x₁) A₂ x₂)

/-- `ρ` has a state-dependent dynamic random utility representation. -/
def HasSDRU (ρ : JointSCF X₁ X₂) : Prop :=
  ∃ (Ω : Type (max u v)) (_ : MeasurableSpace Ω) (P : Measure Ω) (U₁ : Ω → X₁ → ℝ)
    (U₂ : Ω → X₁ → X₂ → ℝ), SDRURep P U₁ U₂ ρ

/-- Dynamic random utility is the special case in which `U₂` does not depend on the first
choice. -/
theorem DRURep.sdruRep {P : Measure Ω} {U₁ : Ω → X₁ → ℝ} {U₂ : Ω → X₂ → ℝ} {ρ : JointSCF X₁ X₂}
    (h : DRURep P U₁ U₂ ρ) : SDRURep P U₁ (fun ω _ => U₂ ω) ρ :=
  ⟨h.isProb, h.measurable₁, fun _ => h.measurable₂, h.prob_eq⟩

/-- Dynamic random utility implies state-dependent dynamic random utility. -/
theorem HasDRU.hasSDRU {ρ : JointSCF X₁ X₂} (h : HasDRU ρ) : HasSDRU ρ := by
  obtain ⟨Ω, m, P, U₁, U₂, h⟩ := h
  exact ⟨Ω, m, P, U₁, _, h.sdruRep⟩

end Strzalecki.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Axioms for dynamic random utility

Strzalecki, *Stochastic Choice Theory*, Section 7.2 (pp. 102-104) and Appendix A.7 (p. 173):
Marginal Consistency (Axiom 7.4), Marginality (7.5), Joint Supermodularity (7.6), α-History
Independence (7.9) and Bounded History Dependence (7.10), with their necessity (Proposition A.7.1),
and Example 7.8 with all numbers of Figure 7.2.

* Axiom 7.4 is printed without a predicate. It says that the displayed sum does not depend on `A₁`.
* Menus are nonempty in Axioms 7.4 and 7.5, as everywhere in the book.
* Axiom 7.10 compares two conditional probabilities, so both histories have to have positive
  probability; this is added.
-/

namespace Strzalecki.DynamicChoice

open MeasureTheory
open Strzalecki.RandomUtility

universe u v

variable {X₁ : Type u} {X₂ : Type v}

/-! ### Marginal Consistency and Marginality -/

/-- **Axiom 7.4, Marginal Consistency** (Strzalecki, p. 102): for every `x₂ ∈ A₂` the number
`∑_{x₁ ∈ A₁} ρ₂(x₂, A₂ | x₁, A₁) ρ₁(x₁, A₁)` does not depend on the menu `A₁`. -/
def MarginalConsistency (d : DynamicSCF X₁ X₂) : Prop :=
  ∀ A₂ : Finset X₂, ∀ x₂ ∈ A₂, ∀ A₁ B₁ : Menu X₁,
    ∑ x₁ ∈ A₁.1, (d.second A₁.1 x₁).P A₂ x₂ * d.first.P A₁.1 x₁ =
      ∑ x₁ ∈ B₁.1, (d.second B₁.1 x₁).P A₂ x₂ * d.first.P B₁.1 x₁

/-- **Axiom 7.5, Marginality** (Strzalecki, p. 102): the choice probabilities of each period do not
depend on the menu of the other period. -/
def Marginality (ρ : JointSCF X₁ X₂) : Prop :=
  (∀ A₁ : Finset X₁, ∀ x₁ ∈ A₁, ∀ A₂ B₂ : Menu X₂,
    ∑ x₂ ∈ A₂.1, ρ.P A₁ A₂.1 x₁ x₂ = ∑ x₂ ∈ B₂.1, ρ.P A₁ B₂.1 x₁ x₂) ∧
  ∀ A₂ : Finset X₂, ∀ x₂ ∈ A₂, ∀ A₁ B₁ : Menu X₁,
    ∑ x₁ ∈ A₁.1, ρ.P A₁.1 A₂ x₁ x₂ = ∑ x₁ ∈ B₁.1, ρ.P B₁.1 A₂ x₁ x₂

/-- Marginality is symmetric in the two periods. -/
theorem Marginality.swap {ρ : JointSCF X₁ X₂} (h : Marginality ρ) : Marginality ρ.swap := ⟨h.2, h.1⟩

/-- **Marginal Consistency is equivalent to Marginality** (Strzalecki, p. 102), once the first
choice probabilities do not depend on the second menu, as for a dynamic stochastic choice
function. -/
theorem claim_7_2_marginal_consistency (d : DynamicSCF X₁ X₂) :
    MarginalConsistency d ↔ Marginality d.joint := by
  have h : MarginalConsistency d ↔ ∀ A₂ : Finset X₂, ∀ x₂ ∈ A₂, ∀ A₁ B₁ : Menu X₁,
      ∑ x₁ ∈ A₁.1, d.joint.P A₁.1 A₂ x₁ x₂ = ∑ x₁ ∈ B₁.1, d.joint.P B₁.1 A₂ x₁ x₂ := by
    simp only [MarginalConsistency, DynamicSCF.joint, mul_comm]
  exact h.trans ⟨fun h => ⟨d.firstMarginality, h⟩, fun h => h.2⟩

/-- **Marginality is necessary** for dynamic random utility (Strzalecki, p. 102). -/
theorem claim_7_2_marginality {ρ : JointSCF X₁ X₂} (h : HasDRU ρ) : Marginality ρ := by
  obtain ⟨Ω, m, P, U₁, U₂, h⟩ := h
  exact ⟨fun A₁ x₁ hx A₂ B₂ =>
      ((h.fst A₂).prob_eq A₁ x₁ hx).trans ((h.fst B₂).prob_eq A₁ x₁ hx).symm,
    fun A₂ x₂ hx A₁ B₁ => ((h.snd A₁).prob_eq A₂ x₂ hx).trans ((h.snd B₁).prob_eq A₂ x₂ hx).symm⟩

/-- **Marginal Consistency is necessary** for dynamic random utility (Strzalecki, p. 102). -/
theorem claim_7_2_marginal_consistency_necessary {d : DynamicSCF X₁ X₂} (h : HasDRU d.joint) :
    MarginalConsistency d := (claim_7_2_marginal_consistency d).2 (claim_7_2_marginality h)

/-! ### Joint Supermodularity -/

/-- **Axiom 7.6, Joint Supermodularity** (Strzalecki, p. 102): for `x_t ∈ A_t ⊆ B_t`,
`ρ(A₁, A₂) + ρ(B₁, B₂) ≥ ρ(A₁, B₂) + ρ(B₁, A₂)` for the joint choice of `(x₁, x₂)`. -/
def JointSupermodularity (ρ : JointSCF X₁ X₂) : Prop :=
  ∀ A₁ B₁ : Finset X₁, A₁ ⊆ B₁ → ∀ A₂ B₂ : Finset X₂, A₂ ⊆ B₂ → ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂,
    ρ.P A₁ B₂ x₁ x₂ + ρ.P B₁ A₂ x₁ x₂ ≤ ρ.P A₁ A₂ x₁ x₂ + ρ.P B₁ B₂ x₁ x₂

/-- Joint Supermodularity is symmetric in the two periods. -/
theorem JointSupermodularity.swap {ρ : JointSCF X₁ X₂} (h : JointSupermodularity ρ) :
    JointSupermodularity ρ.swap := fun A₂ B₂ h₂ A₁ B₁ h₁ x₂ hx₂ x₁ hx₁ => by
  have := h A₁ B₁ h₁ A₂ B₂ h₂ x₁ hx₁ x₂ hx₂
  change ρ.P B₁ A₂ x₁ x₂ + ρ.P A₁ B₂ x₁ x₂ ≤ ρ.P A₁ A₂ x₁ x₂ + ρ.P B₁ B₂ x₁ x₂
  linarith

/-- For events `F' ⊆ F` and `G' ⊆ G`: `P(F ∩ G') + P(F' ∩ G) ≤ P(F ∩ G) + P(F' ∩ G')`. -/
theorem real_inter_supermodular {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F F' G G' : Set Ω} (hF : F' ⊆ F) (hG : G' ⊆ G)
    (hG' : MeasurableSet G') :
    P.real (F ∩ G') + P.real (F' ∩ G) ≤ P.real (F ∩ G) + P.real (F' ∩ G') := by
  have h1 := measureReal_inter_add_sdiff (μ := P) (s := F ∩ G) hG'
  have h2 := measureReal_inter_add_sdiff (μ := P) (s := F' ∩ G) hG'
  rw [Set.inter_assoc, Set.inter_eq_self_of_subset_right hG] at h1 h2
  have h3 : P.real ((F' ∩ G) \ G') ≤ P.real ((F ∩ G) \ G') :=
    measureReal_mono (Set.sdiff_subset_sdiff_left (Set.inter_subset_inter_left _ hF))
  linarith

/-- **Joint Supermodularity is necessary** for dynamic random utility (Strzalecki, p. 102). -/
theorem claim_7_2_joint_supermodularity {ρ : JointSCF X₁ X₂} (h : HasDRU ρ) :
    JointSupermodularity ρ := by
  obtain ⟨Ω, m, P, U₁, U₂, h⟩ := h
  have := h.isProb
  intro A₁ B₁ h₁ A₂ B₂ h₂ x₁ hx₁ x₂ hx₂
  rw [h.prob_eq _ _ _ hx₁ _ hx₂, h.prob_eq _ _ _ hx₁ _ (h₂ hx₂), h.prob_eq _ _ _ (h₁ hx₁) _ hx₂,
    h.prob_eq _ _ _ (h₁ hx₁) _ (h₂ hx₂)]
  exact real_inter_supermodular (claim_2_2_event_antitone U₁ h₁ x₁)
    (claim_2_2_event_antitone U₂ h₂ x₂) (measurableSet_argmaxEvent h.measurable₂ _ _)

/-! ### History independence -/

/-- **Axiom 7.9, α-History Independence** (Strzalecki, p. 104): if `x₁ ∈ A₁ ⊆ B₁` and
`ρ₁(x₁, A₁) = ρ₁(x₁, B₁) > 0`, then `ρ₂` is the same after `(x₁, A₁)` and `(x₁, B₁)`. -/
def AlphaHistoryIndependence (d : DynamicSCF X₁ X₂) : Prop :=
  ∀ A₁ B₁ : Finset X₁, A₁ ⊆ B₁ → ∀ x₁ ∈ A₁, d.first.P A₁ x₁ = d.first.P B₁ x₁ →
    0 < d.first.P B₁ x₁ → ∀ A₂ : Finset X₂, ∀ x₂ ∈ A₂,
      (d.second A₁ x₁).P A₂ x₂ = (d.second B₁ x₁).P A₂ x₂

/-- **Axiom 7.10, Bounded History Dependence** (Strzalecki, p. 104): if `x₁ ∈ A₁ ⊆ B₁` and both
histories have positive probability, then
`|ρ₂(x₂, A₂ | x₁, A₁) - ρ₂(x₂, A₂ | x₁, B₁)| ≤ 1 - ρ₁(x₁, B₁) / ρ₁(x₁, A₁)`. -/
def BoundedHistoryDependence (d : DynamicSCF X₁ X₂) : Prop :=
  ∀ A₁ B₁ : Finset X₁, A₁ ⊆ B₁ → ∀ x₁ ∈ A₁, 0 < d.first.P A₁ x₁ → 0 < d.first.P B₁ x₁ →
    ∀ A₂ : Finset X₂, ∀ x₂ ∈ A₂,
      |(d.second A₁ x₁).P A₂ x₂ - (d.second B₁ x₁).P A₂ x₂| ≤
        1 - d.first.P B₁ x₁ / d.first.P A₁ x₁

/-- **Bounded History Dependence implies α-History Independence** (Strzalecki, p. 173). -/
theorem claim_A_7_bounded_alpha {d : DynamicSCF X₁ X₂} (h : BoundedHistoryDependence d) :
    AlphaHistoryIndependence d := by
  intro A₁ B₁ hAB x₁ hx₁ he hpos A₂ x₂ hx₂
  have h1 := h A₁ B₁ hAB x₁ hx₁ (he ▸ hpos) hpos A₂ x₂ hx₂
  rw [he, div_self hpos.ne', sub_self] at h1
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)

/-- The computation in the proof of Proposition A.7.1 (Strzalecki, p. 173) with `f = P(F)`,
`g = P(G)`, `a = P(E ∩ G)` and `b = P(E ∩ (F \ G))`. -/
theorem conditional_difference_bound {a b f g : ℝ} (ha : 0 ≤ a) (hag : a ≤ g) (hb : 0 ≤ b)
    (hbf : b ≤ f - g) (hg : 0 < g) : |(a + b) / f - a / g| ≤ 1 - g / f := by
  have hf : 0 < f := by linarith
  have h1 : (a + b) / f - a / g = (b * g - a * (f - g)) / (f * g) := by
    field_simp
    ring
  have h2 : 1 - g / f = (f - g) * g / (f * g) := by
    field_simp
  rw [h1, h2, abs_div, abs_of_pos (mul_pos hf hg)]
  refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (mul_pos hf hg).le
  · nlinarith [mul_nonneg hb hg.le, mul_le_mul_of_nonneg_right hag (hb.trans hbf)]
  · nlinarith [mul_nonneg ha (hb.trans hbf), mul_le_mul_of_nonneg_right hbf hg.le]

/-- **Proposition A.7.1** (Strzalecki, p. 173, printed as "Definition A.7.1"): dynamic random
utility implies Bounded History Dependence. -/
theorem proposition_A_7_1 [Nonempty X₂] {d : DynamicSCF X₁ X₂} (h : HasDRU d.joint) :
    BoundedHistoryDependence d := by
  obtain ⟨Ω, m, P, U₁, U₂, h⟩ := h
  have := h.isProb
  intro A₁ B₁ hAB x₁ hx₁ hA hB A₂ x₂ hx₂
  have e1 : (d.second A₁ x₁).P A₂ x₂ = d.joint.P A₁ A₂ x₁ x₂ / d.first.P A₁ x₁ :=
    (mul_div_cancel_left₀ _ hA.ne').symm
  have e2 : (d.second B₁ x₁).P A₂ x₂ = d.joint.P B₁ A₂ x₁ x₂ / d.first.P B₁ x₁ :=
    (mul_div_cancel_left₀ _ hB.ne').symm
  have hF := measurableSet_argmaxEvent h.measurable₁ A₁ x₁
  have hG := measurableSet_argmaxEvent h.measurable₁ B₁ x₁
  have hE := measurableSet_argmaxEvent h.measurable₂ A₂ x₂
  have hGF := claim_2_2_event_antitone U₁ hAB x₁
  rw [e1, e2, h.prob_eq _ _ _ hx₁ _ hx₂, h.prob_eq _ _ _ (hAB hx₁) _ hx₂]
  rw [h.first.prob_eq _ _ hx₁, h.first.prob_eq _ _ (hAB hx₁)] at *
  have h1 : P.real (argmaxEvent U₁ A₁ x₁ ∩ argmaxEvent U₂ A₂ x₂) =
      P.real (argmaxEvent U₁ B₁ x₁ ∩ argmaxEvent U₂ A₂ x₂) +
        P.real ((argmaxEvent U₁ A₁ x₁ \ argmaxEvent U₁ B₁ x₁) ∩ argmaxEvent U₂ A₂ x₂) := by
    rw [← measureReal_union (Set.disjoint_sdiff_right.mono Set.inter_subset_left
      Set.inter_subset_left) ((hF.diff hG).inter hE), ← Set.union_inter_distrib_right,
      Set.union_sdiff_cancel hGF]
  rw [h1]
  refine conditional_difference_bound measureReal_nonneg (measureReal_mono Set.inter_subset_left)
    measureReal_nonneg ?_ hB
  rw [← measureReal_sdiff hGF hG]
  exact measureReal_mono Set.inter_subset_left

/-- **Proposition A.7.1, second part** (Strzalecki, p. 173): dynamic random utility implies
α-History Independence. -/
theorem proposition_A_7_1_alpha [Nonempty X₂] {d : DynamicSCF X₁ X₂} (h : HasDRU d.joint) :
    AlphaHistoryIndependence d := claim_A_7_bounded_alpha (proposition_A_7_1 h)

/-- **The larger menu reveals weakly more** (Strzalecki, p. 104): if `x₁ ∈ A₁ ⊆ B₁`, then the event
that `x₁` is chosen from `B₁` is contained in the event that it is chosen from `A₁`. -/
theorem claim_7_2_information {Ω : Type*} (U₁ : Ω → X₁ → ℝ) {A₁ B₁ : Finset X₁} (h : A₁ ⊆ B₁)
    (x₁ : X₁) : argmaxEvent U₁ B₁ x₁ ⊆ argmaxEvent U₁ A₁ x₁ := claim_2_2_event_antitone U₁ h x₁

/-! ### Finite models -/

/-- **A finite population of types**: weights `w` on a finite set of types and one-to-one utilities
with natural numbers as values define joint choice probabilities with a dynamic random utility
representation. -/
theorem exists_finite_dru {ι : Type*} [Fintype ι] {w : ι → ℝ} (h0 : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (u₁ : ι → X₁ → ℕ) (u₂ : ι → X₂ → ℕ) (hu₁ : ∀ i, Function.Injective (u₁ i))
    (hu₂ : ∀ i, Function.Injective (u₂ i)) : ∃ ρ : JointSCF X₁ X₂, HasDRU ρ ∧
      ∀ A₁ A₂, ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, ρ.P A₁ A₂ x₁ x₂ =
        ∑ i with (∀ y ∈ A₁, u₁ i y ≤ u₁ i x₁) ∧ ∀ y ∈ A₂, u₂ i y ≤ u₂ i x₂, w i := by
  let _ : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have := isProbabilityMeasure_finiteLaw h0 h1
  obtain ⟨ρ, h⟩ := exists_druRep (finiteLaw w) (U₁ := fun i x => (u₁ i x : ℝ))
    (U₂ := fun i x => (u₂ i x : ℝ)) (fun _ _ => trivial) (fun _ _ => trivial)
    (isProper_iff.2 fun x y hxy => Filter.Eventually.of_forall fun i he =>
      hxy (hu₁ i (Nat.cast_injective he)))
    (isProper_iff.2 fun x y hxy => Filter.Eventually.of_forall fun i he =>
      hxy (hu₂ i (Nat.cast_injective he)))
  refine ⟨ρ, h.hasDRU, fun A₁ A₂ x₁ hx₁ x₂ hx₂ => ?_⟩
  rw [h.prob_eq A₁ A₂ x₁ hx₁ x₂ hx₂, ← finiteLaw_real_setOf h0]
  congr 1
  ext i
  simp only [argmaxEvent, Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.cast_le]

/-- A joint stochastic choice function with a dynamic random utility representation, as a dynamic
stochastic choice function. -/
theorem HasDRU.exists_dynamic [Nonempty X₂] {ρ : JointSCF X₁ X₂} (h : HasDRU ρ) :
    ∃ d : DynamicSCF X₁ X₂, d.joint = ρ := (claim_7_1_dynamic_scf ρ).2 (claim_7_2_marginality h).1

/-- `ρ₁(x₁, A₁)` as the sum of two joint probabilities, for a binary menu in period 2. -/
theorem DynamicSCF.first_eq_pair [DecidableEq X₂] (d : DynamicSCF X₁ X₂) (A₁ : Finset X₁) (x₁ : X₁)
    {a b : X₂} (hab : a ≠ b) :
    d.first.P A₁ x₁ = d.joint.P A₁ {a, b} x₁ a + d.joint.P A₁ {a, b} x₁ b := by
  rw [← d.sum_joint A₁ ⟨{a, b}, Finset.insert_nonempty _ _⟩ x₁, Finset.sum_pair hab]

/-- `ρ₂` is the joint probability divided by `ρ₁`. -/
theorem DynamicSCF.second_eq_div (d : DynamicSCF X₁ X₂) {A₁ : Finset X₁} {x₁ : X₁}
    (h : d.first.P A₁ x₁ ≠ 0) (A₂ : Finset X₂) (x₂ : X₂) :
    (d.second A₁ x₁).P A₂ x₂ = d.joint.P A₁ A₂ x₁ x₂ / d.first.P A₁ x₁ :=
  (mul_div_cancel_left₀ _ h).symm

/-! ### Example 7.8 -/

/-- The population shares of Example 7.8, for the six types `(best alternative in period 1, best
alternative in period 2)`. -/
noncomputable def figure72Weight : Fin 3 × Fin 2 → ℝ := fun t =>
  (![![72 / 100, 8 / 100], ![975 / 10000, 525 / 10000], ![225 / 10000, 275 / 10000]] :
    Fin 3 → Fin 2 → ℝ) t.1 t.2

/-- The utilities of the types of Example 7.8 in period 1: `x ≻ y ≻ z`, `y ≻ x ≻ z`, `z ≻ y ≻ x`. -/
def figure72First : Fin 3 × Fin 2 → Fin 3 → ℕ := fun t =>
  (![![2, 1, 0], ![1, 2, 0], ![0, 1, 2]] : Fin 3 → Fin 3 → ℕ) t.1

/-- The utilities of the types of Example 7.8 in period 2: `x ≻ y` or `y ≻ x`. -/
def figure72Second : Fin 3 × Fin 2 → Fin 2 → ℕ := fun t =>
  (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℕ) t.2

/-- **Example 7.8 with the numbers of Figure 7.2** (Strzalecki, p. 103), `x = 0`, `y = 1`, `z = 2`.
There is a dynamic stochastic choice function with a dynamic random utility representation and
exactly the choice probabilities of the figure: in the first menu `A₁ = {x, y}` and in `B₁ =
{x, y, z}`, and in period 2 after each of the five histories. -/
theorem example_7_8 : ∃ d : DynamicSCF (Fin 3) (Fin 2), HasDRU d.joint ∧
    (d.first.P {0, 1} 0 = 80 / 100 ∧ d.first.P {0, 1} 1 = 20 / 100) ∧
    (d.first.P {0, 1, 2} 0 = 80 / 100 ∧ d.first.P {0, 1, 2} 1 = 15 / 100 ∧
      d.first.P {0, 1, 2} 2 = 5 / 100) ∧
    ((d.second {0, 1} 0).P {0, 1} 0 = 90 / 100 ∧ (d.second {0, 1} 0).P {0, 1} 1 = 10 / 100) ∧
    ((d.second {0, 1} 1).P {0, 1} 0 = 60 / 100 ∧ (d.second {0, 1} 1).P {0, 1} 1 = 40 / 100) ∧
    ((d.second {0, 1, 2} 0).P {0, 1} 0 = 90 / 100 ∧
      (d.second {0, 1, 2} 0).P {0, 1} 1 = 10 / 100) ∧
    ((d.second {0, 1, 2} 1).P {0, 1} 0 = 65 / 100 ∧
      (d.second {0, 1, 2} 1).P {0, 1} 1 = 35 / 100) ∧
    ((d.second {0, 1, 2} 2).P {0, 1} 0 = 45 / 100 ∧
      (d.second {0, 1, 2} 2).P {0, 1} 1 = 55 / 100) := by
  obtain ⟨ρ, hρ, h⟩ := exists_finite_dru (w := figure72Weight)
    (by rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> norm_num [figure72Weight])
    (by simp [Fintype.sum_prod_type, Fin.sum_univ_succ, figure72Weight]; norm_num)
    figure72First figure72Second (by decide) (by decide)
  obtain ⟨d, rfl⟩ := hρ.exists_dynamic
  have a00 : d.joint.P {0, 1} {0, 1} 0 0 = 72 / 100 := by
    rw [h _ _ _ (by decide) _ (by decide)]
    refine (Finset.sum_congr (s₂ := {(0, 0)}) (by decide) fun _ _ => rfl).trans ?_
    norm_num [figure72Weight]
  have a01 : d.joint.P {0, 1} {0, 1} 0 1 = 8 / 100 := by
    rw [h _ _ _ (by decide) _ (by decide)]
    refine (Finset.sum_congr (s₂ := {(0, 1)}) (by decide) fun _ _ => rfl).trans ?_
    norm_num [figure72Weight]
  have a10 : d.joint.P {0, 1} {0, 1} 1 0 = 12 / 100 := by
    rw [h _ _ _ (by decide) _ (by decide)]
    refine (Finset.sum_congr (s₂ := {(1, 0), (2, 0)}) (by decide) fun _ _ => rfl).trans ?_
    norm_num [figure72Weight]
  have a11 : d.joint.P {0, 1} {0, 1} 1 1 = 8 / 100 := by
    rw [h _ _ _ (by decide) _ (by decide)]
    refine (Finset.sum_congr (s₂ := {(1, 1), (2, 1)}) (by decide) fun _ _ => rfl).trans ?_
    norm_num [figure72Weight]
  have b00 : d.joint.P {0, 1, 2} {0, 1} 0 0 = 72 / 100 := by
    rw [h _ _ _ (by decide) _ (by decide)]
    refine (Finset.sum_congr (s₂ := {(0, 0)}) (by decide) fun _ _ => rfl).trans ?_
    norm_num [figure72Weight]
  have b01 : d.joint.P {0, 1, 2} {0, 1} 0 1 = 8 / 100 := by
    rw [h _ _ _ (by decide) _ (by decide)]
    refine (Finset.sum_congr (s₂ := {(0, 1)}) (by decide) fun _ _ => rfl).trans ?_
    norm_num [figure72Weight]
  have b10 : d.joint.P {0, 1, 2} {0, 1} 1 0 = 975 / 10000 := by
    rw [h _ _ _ (by decide) _ (by decide)]
    refine (Finset.sum_congr (s₂ := {(1, 0)}) (by decide) fun _ _ => rfl).trans ?_
    norm_num [figure72Weight]
  have b11 : d.joint.P {0, 1, 2} {0, 1} 1 1 = 525 / 10000 := by
    rw [h _ _ _ (by decide) _ (by decide)]
    refine (Finset.sum_congr (s₂ := {(1, 1)}) (by decide) fun _ _ => rfl).trans ?_
    norm_num [figure72Weight]
  have b20 : d.joint.P {0, 1, 2} {0, 1} 2 0 = 225 / 10000 := by
    rw [h _ _ _ (by decide) _ (by decide)]
    refine (Finset.sum_congr (s₂ := {(2, 0)}) (by decide) fun _ _ => rfl).trans ?_
    norm_num [figure72Weight]
  have b21 : d.joint.P {0, 1, 2} {0, 1} 2 1 = 275 / 10000 := by
    rw [h _ _ _ (by decide) _ (by decide)]
    refine (Finset.sum_congr (s₂ := {(2, 1)}) (by decide) fun _ _ => rfl).trans ?_
    norm_num [figure72Weight]
  have a0 : d.first.P {0, 1} 0 = 80 / 100 := by
    rw [d.first_eq_pair {0, 1} 0 (a := 0) (b := 1) (by decide), a00, a01]
    norm_num
  have a1 : d.first.P {0, 1} 1 = 20 / 100 := by
    rw [d.first_eq_pair {0, 1} 1 (a := 0) (b := 1) (by decide), a10, a11]
    norm_num
  have b0 : d.first.P {0, 1, 2} 0 = 80 / 100 := by
    rw [d.first_eq_pair {0, 1, 2} 0 (a := 0) (b := 1) (by decide), b00, b01]
    norm_num
  have b1 : d.first.P {0, 1, 2} 1 = 15 / 100 := by
    rw [d.first_eq_pair {0, 1, 2} 1 (a := 0) (b := 1) (by decide), b10, b11]
    norm_num
  have b2 : d.first.P {0, 1, 2} 2 = 5 / 100 := by
    rw [d.first_eq_pair {0, 1, 2} 2 (a := 0) (b := 1) (by decide), b20, b21]
    norm_num
  have hs : ∀ (A₁ : Finset (Fin 3)) (i : Fin 3) (j : Fin 2) (p q r : ℝ), d.first.P A₁ i = p →
      d.joint.P A₁ {0, 1} i j = q → p ≠ 0 → q = r * p → (d.second A₁ i).P {0, 1} j = r := by
    intro A₁ i j p q r h1 h2 h3 h4
    rw [d.second_eq_div (h1 ▸ h3), h1, h2, h4, mul_div_cancel_right₀ _ h3]
  exact ⟨d, hρ, ⟨a0, a1⟩, ⟨b0, b1, b2⟩,
    ⟨hs _ _ _ _ _ _ a0 a00 (by norm_num) (by norm_num),
      hs _ _ _ _ _ _ a0 a01 (by norm_num) (by norm_num)⟩,
    ⟨hs _ _ _ _ _ _ a1 a10 (by norm_num) (by norm_num),
      hs _ _ _ _ _ _ a1 a11 (by norm_num) (by norm_num)⟩,
    ⟨hs _ _ _ _ _ _ b0 b00 (by norm_num) (by norm_num),
      hs _ _ _ _ _ _ b0 b01 (by norm_num) (by norm_num)⟩,
    ⟨hs _ _ _ _ _ _ b1 b10 (by norm_num) (by norm_num),
      hs _ _ _ _ _ _ b1 b11 (by norm_num) (by norm_num)⟩,
    ⟨hs _ _ _ _ _ _ b2 b20 (by norm_num) (by norm_num),
      hs _ _ _ _ _ _ b2 b21 (by norm_num) (by norm_num)⟩⟩

/-- **The comparison in Example 7.8** (Strzalecki, p. 103), from Marginal Consistency and α-History
Independence alone. If `z` does not steal customers from `x`, `ρ₁(x, {x, y}) = ρ₁(x, {x, y, z})`,
then it steals only from `y`: the customers who choose `y` from `{x, y}` are a mixture of those who
choose `y` and those who choose `z` from `{x, y, z}`, also in their period-2 choices. -/
theorem example_7_8_mixture [DecidableEq X₁] [Nonempty X₂] {d : DynamicSCF X₁ X₂}
    (hm : MarginalConsistency d) (ha : AlphaHistoryIndependence d) {x y z : X₁} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (h : d.first.P {x, y} x = d.first.P {x, y, z} x) :
    d.first.P {x, y} y = d.first.P {x, y, z} y + d.first.P {x, y, z} z ∧
      ∀ A₂ : Finset X₂, ∀ x₂ ∈ A₂, d.first.P {x, y} y * (d.second {x, y} y).P A₂ x₂ =
        d.first.P {x, y, z} y * (d.second {x, y, z} y).P A₂ x₂ +
          d.first.P {x, y, z} z * (d.second {x, y, z} z).P A₂ x₂ := by
  have h3 : x ∉ ({y, z} : Finset X₁) := by simp [hxy, hxz]
  have hs : ∀ f : X₁ → ℝ, ∑ i ∈ ({x, y, z} : Finset X₁), f i = f x + (f y + f z) := fun f => by
    rw [Finset.sum_insert h3, Finset.sum_pair hyz]
  constructor
  · have h1 := d.first.sum_eq_one {x, y} (Finset.insert_nonempty _ _)
    have h2 := d.first.sum_eq_one {x, y, z} (Finset.insert_nonempty _ _)
    rw [Finset.sum_pair hxy] at h1
    rw [hs] at h2
    linarith
  · intro A₂ x₂ hx₂
    have h1 := hm A₂ x₂ hx₂ ⟨{x, y}, Finset.insert_nonempty _ _⟩
      ⟨{x, y, z}, Finset.insert_nonempty _ _⟩
    simp only [Finset.sum_pair hxy, hs] at h1
    have h2 : (d.second {x, y} x).P A₂ x₂ * d.first.P {x, y} x =
        (d.second {x, y, z} x).P A₂ x₂ * d.first.P {x, y, z} x := by
      rcases (d.first.nonneg {x, y, z} x).eq_or_lt with h0 | hpos
      · rw [h, ← h0, mul_zero, mul_zero]
      · rw [h, ha {x, y} {x, y, z} (by grind) x (by simp) h hpos A₂ x₂ hx₂]
    linarith

/-- **Condition (ii) of Axiom 7.9 is crucial** (Strzalecki, p. 104): in Example 7.8 the choice of
`y` from `{x, y}` and from the larger menu `{x, y, z}` both have positive probability, but they are
followed by different choice probabilities. -/
theorem claim_7_2_condition_ii : ∃ d : DynamicSCF (Fin 3) (Fin 2), HasDRU d.joint ∧
    0 < d.first.P {0, 1} 1 ∧ 0 < d.first.P {0, 1, 2} 1 ∧
      (d.second {0, 1} 1).P {0, 1} 0 ≠ (d.second {0, 1, 2} 1).P {0, 1} 0 := by
  obtain ⟨d, h, ⟨-, h1⟩, ⟨-, h2, -⟩, -, ⟨h3, -⟩, -, ⟨h4, -⟩, -⟩ := example_7_8
  refine ⟨d, h, ?_, ?_, ?_⟩
  · rw [h1]; norm_num
  · rw [h2]; norm_num
  · rw [h3, h4]; norm_num

/-- **Condition (i) of Axiom 7.9 is crucial** (Strzalecki, p. 104): for menus that are not nested
the same choice with the same positive probability can be followed by different choices. There are
two types, `y ≻ x ≻ z` and `z ≻ x ≻ y` with `x = 0`, `y = 1`, `z = 2`: the second one chooses `x`
from `{x, y}` and the first one chooses `x` from `{x, z}`. -/
theorem claim_7_2_condition_i : ∃ d : DynamicSCF (Fin 3) (Fin 2), HasDRU d.joint ∧
    d.first.P {0, 1} 0 = d.first.P {0, 2} 0 ∧ 0 < d.first.P {0, 2} 0 ∧
      (d.second {0, 1} 0).P {0, 1} 0 ≠ (d.second {0, 2} 0).P {0, 1} 0 := by
  obtain ⟨ρ, hρ, h⟩ := exists_finite_dru (w := fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ => by norm_num)
    (by norm_num) (![![1, 2, 0], ![1, 0, 2]] : Fin 2 → Fin 3 → ℕ)
    (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℕ) (by decide) (by decide)
  obtain ⟨d, rfl⟩ := hρ.exists_dynamic
  have a0 : d.joint.P {0, 1} {0, 1} 0 0 = 0 := by
    rw [h _ _ _ (by decide) _ (by decide)]
    exact Finset.sum_congr (s₂ := ∅) (by decide) fun _ _ => rfl
  have a1 : d.joint.P {0, 1} {0, 1} 0 1 = 1 / 2 := by
    rw [h _ _ _ (by decide) _ (by decide)]
    refine (Finset.sum_congr (s₂ := {1}) (by decide) fun _ _ => rfl).trans (by simp)
  have b0 : d.joint.P {0, 2} {0, 1} 0 0 = 1 / 2 := by
    rw [h _ _ _ (by decide) _ (by decide)]
    refine (Finset.sum_congr (s₂ := {0}) (by decide) fun _ _ => rfl).trans (by simp)
  have b1 : d.joint.P {0, 2} {0, 1} 0 1 = 0 := by
    rw [h _ _ _ (by decide) _ (by decide)]
    exact Finset.sum_congr (s₂ := ∅) (by decide) fun _ _ => rfl
  have a : d.first.P {0, 1} 0 = 1 / 2 := by
    rw [d.first_eq_pair _ _ (a := 0) (b := 1) (by decide), a0, a1]
    norm_num
  have b : d.first.P {0, 2} 0 = 1 / 2 := by
    rw [d.first_eq_pair _ _ (a := 0) (b := 1) (by decide), b0, b1]
    norm_num
  refine ⟨d, hρ, a.trans b.symm, by rw [b]; norm_num, ?_⟩
  rw [d.second_eq_div (by rw [a]; norm_num), d.second_eq_div (by rw [b]; norm_num), a, b, a0, b0]
  norm_num

/-- The hypotheses of Section 7.2 hold together: the population of Example 7.8 satisfies
Marginality, Marginal Consistency, Joint Supermodularity, Bounded History Dependence and α-History
Independence. -/
theorem claim_7_2_axioms_instance : ∃ d : DynamicSCF (Fin 3) (Fin 2), HasDRU d.joint ∧
    Marginality d.joint ∧ MarginalConsistency d ∧ JointSupermodularity d.joint ∧
      BoundedHistoryDependence d ∧ AlphaHistoryIndependence d := by
  obtain ⟨d, h, -⟩ := example_7_8
  exact ⟨d, h, claim_7_2_marginality h, claim_7_2_marginal_consistency_necessary h,
    claim_7_2_joint_supermodularity h, proposition_A_7_1 h, proposition_A_7_1_alpha h⟩

end Strzalecki.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Joint revealed stochastic preference and joint Coherency

Strzalecki, *Stochastic Choice Theory*, Section 7.2 (p. 103): dynamic random utility is
characterized by a joint version of ARSP (Axiom 2.10) and by a joint version of Coherency (Axiom
2.11), for finite sets `X₁`, `X₂` of any size and any collection of observed pairs of menus. The
book cites this from Chambers, Masatlioglu and Turansick and from Li; here it is proved
(`claim_7_2_joint_arsp`).

The proof is a statement about finite linear systems (`linear_system_tfae`): Farkas' lemma gives
Coherency, and rounding the weights to natural numbers gives ARSP.
-/

namespace Strzalecki.DynamicChoice

open MeasureTheory
open Strzalecki.RandomUtility
open CE.StochasticChoice (StrictUtility)

universe u v

/-! ### Finite linear systems -/

/-- **A finite system `p = W ν`, `ν ≥ 0`, `∑ ν = 1`**, where `W ≥ 0`, `p ≥ 0` and all columns of `W`
and the vector `p` have the same sum `K ≠ 0`. It is solvable iff `λ · W ≥ 0` implies `λ · p ≥ 0` for
all real weights `λ`, and iff for all natural weights `m` some column `θ` has
`m · p ≤ m · W^θ`. -/
theorem linear_system_tfae {I Θ : Type*} [Fintype I] [Fintype Θ] [Nonempty Θ] {W : I → Θ → ℝ}
    {p : I → ℝ} (hW : ∀ i θ, 0 ≤ W i θ) (hp : ∀ i, 0 ≤ p i) {K : ℝ} (hK : K ≠ 0)
    (hWK : ∀ θ, ∑ i, W i θ = K) (hpK : ∑ i, p i = K) :
    List.TFAE [∃ ν : Θ → ℝ, (∀ θ, 0 ≤ ν θ) ∧ ∑ θ, ν θ = 1 ∧ ∀ i, p i = ∑ θ, ν θ * W i θ,
      ∀ l : I → ℝ, (∀ θ, 0 ≤ ∑ i, l i * W i θ) → 0 ≤ ∑ i, l i * p i,
      ∀ m : I → ℕ, ∃ θ, ∑ i, (m i : ℝ) * p i ≤ ∑ i, (m i : ℝ) * W i θ] := by
  have key : ∀ ν : Θ → ℝ, (∀ i, p i = ∑ θ, ν θ * W i θ) → ∀ l : I → ℝ,
      ∑ i, l i * p i = ∑ θ, ν θ * ∑ i, l i * W i θ := by
    intro ν h l
    simp only [h, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun i _ => by ring
  tfae_have 1 → 3 := by
    rintro ⟨ν, h0, h1, h⟩ m
    obtain ⟨θ, hθ⟩ := Finite.exists_max fun θ => ∑ i, (m i : ℝ) * W i θ
    refine ⟨θ, ?_⟩
    rw [key ν h]
    calc _ ≤ ∑ θ', ν θ' * ∑ i, (m i : ℝ) * W i θ :=
          Finset.sum_le_sum fun θ' _ => mul_le_mul_of_nonneg_left (hθ θ') (h0 θ')
      _ = _ := by rw [← Finset.sum_mul, h1, one_mul]
  tfae_have 3 → 2 := by
    intro h l hl
    by_contra hneg
    rw [not_le] at hneg
    let C : ℝ := ∑ i, |l i|
    have hC : ∀ i, 0 ≤ C - l i := fun i => by
      have h1 : |l i| ≤ C := Finset.single_le_sum (f := fun j => |l j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      linarith [le_abs_self (l i)]
    let S : ℝ := ∑ i, l i * p i
    have hS : S < 0 := hneg
    obtain ⟨n, hn⟩ := exists_nat_gt (K / (-S))
    rw [div_lt_iff₀ (by linarith)] at hn
    obtain ⟨θ, hθ⟩ := h fun i => ⌊(n : ℝ) * (C - l i)⌋₊
    have h1 : ∑ i, (⌊(n : ℝ) * (C - l i)⌋₊ : ℝ) * W i θ ≤ n * (C * K) := by
      have h2 : ∑ i, (⌊(n : ℝ) * (C - l i)⌋₊ : ℝ) * W i θ ≤ ∑ i, n * (C - l i) * W i θ :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
          (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hC i))) (hW i θ)
      have h3 : ∑ i, n * (C - l i) * W i θ = n * (C * K - ∑ i, l i * W i θ) := by
        rw [← hWK θ, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h3] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (by linarith [hl θ]) (Nat.cast_nonneg n))
    have h4 : n * (C * K - S) - K ≤ ∑ i, (⌊(n : ℝ) * (C - l i)⌋₊ : ℝ) * p i := by
      have h5 : n * (C * K - S) - K = ∑ i, (n * (C - l i) - 1) * p i := by
        simp only [S]
        rw [← hpK, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h5]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (by linarith [Nat.lt_floor_add_one ((n : ℝ) * (C - l i))]) (hp i)
    have h6 := h4.trans (hθ.trans h1)
    nlinarith
  tfae_have 2 → 1 := by
    intro h
    obtain ⟨ν, h0, h1⟩ := (CE.Foundations.farkas_equations (K := ℝ) W p).2 h
    have h2 : ∀ i, p i = ∑ θ, ν θ * W i θ := fun i => (h1 i).symm.trans
      (Finset.sum_congr rfl fun θ _ => mul_comm _ _)
    refine ⟨ν, h0, ?_, h2⟩
    have h3 := key ν h2 fun _ => 1
    simp only [one_mul, hWK, hpK] at h3
    rw [← Finset.sum_mul] at h3
    exact mul_right_cancel₀ hK (h3.symm.trans (one_mul K).symm)
  tfae_finish

/-! ### Data on a family of pairs of menus -/

/-- Joint choice probabilities observed for the pairs of menus in `D` only. -/
structure JointBudgetData (X₁ : Type u) (X₂ : Type v) (D : Set (Finset X₁ × Finset X₂)) where
  /-- the observed probability `ρ(x₁, x₂; A₁, A₂)` for `(A₁, A₂) ∈ D` -/
  P : Finset X₁ → Finset X₂ → X₁ → X₂ → ℝ
  nonneg : ∀ A₁ A₂, (A₁, A₂) ∈ D → ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, 0 ≤ P A₁ A₂ x₁ x₂
  sum_eq_one : ∀ A₁ A₂, (A₁, A₂) ∈ D → A₁.Nonempty → A₂.Nonempty →
    ∑ x₁ ∈ A₁, ∑ x₂ ∈ A₂, P A₁ A₂ x₁ x₂ = 1

variable {X₁ : Type u} {X₂ : Type v}

/-- The restriction of joint choice probabilities to a family of pairs of menus. -/
def JointSCF.restrict (ρ : JointSCF X₁ X₂) (D : Set (Finset X₁ × Finset X₂)) :
    JointBudgetData X₁ X₂ D where
  P := ρ.P
  nonneg _ _ _ _ _ _ _ := ρ.nonneg _ _ _ _
  sum_eq_one A₁ A₂ _ h₁ h₂ := ρ.sum_eq_one A₁ A₂ h₁ h₂

/-- **Dynamic random utility for data on the pairs of menus in `D`**: Definition 7.3 with an
arbitrary domain (Strzalecki, p. 103). -/
def HasDRUOn (D : Set (Finset X₁ × Finset X₂)) (p : Finset X₁ → Finset X₂ → X₁ → X₂ → ℝ) : Prop :=
  ∃ (Ω : Type (max u v)) (_ : MeasurableSpace Ω) (Q : Measure Ω) (U₁ : Ω → X₁ → ℝ)
    (U₂ : Ω → X₂ → ℝ), IsProbabilityMeasure Q ∧ Measurable U₁ ∧ Measurable U₂ ∧
      ∀ A₁ A₂, (A₁, A₂) ∈ D → ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂,
        p A₁ A₂ x₁ x₂ = Q.real (argmaxEvent U₁ A₁ x₁ ∩ argmaxEvent U₂ A₂ x₂)

/-- On the full domain this is Definition 7.3. -/
theorem hasDRUOn_univ (ρ : JointSCF X₁ X₂) : HasDRUOn Set.univ ρ.P ↔ HasDRU ρ :=
  ⟨fun ⟨Ω, m, Q, U₁, U₂, h1, h2, h3, h4⟩ => ⟨Ω, m, Q, U₁, U₂, h1, h2, h3,
      fun A₁ A₂ x₁ hx₁ x₂ hx₂ => h4 A₁ A₂ trivial x₁ hx₁ x₂ hx₂⟩,
    fun ⟨Ω, m, Q, U₁, U₂, h⟩ => ⟨Ω, m, Q, U₁, U₂, h.isProb, h.measurable₁, h.measurable₂,
      fun A₁ A₂ _ => h.prob_eq A₁ A₂⟩⟩

/-- **A joint distribution over pairs of strict preferences** `κ` represents the data: `κ ≥ 0` has
total mass one, and `ρ(x₁, x₂; A₁, A₂)` is the probability that the first preference chooses `x₁`
from `A₁` and the second one chooses `x₂` from `A₂`. -/
def JointPreferenceRepOn [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    (D : Set (Finset X₁ × Finset X₂)) (p : Finset X₁ → Finset X₂ → X₁ → X₂ → ℝ)
    (κ : StrictUtility X₁ × StrictUtility X₂ → ℝ) : Prop :=
  (∀ o, 0 ≤ κ o) ∧ ∑ o, κ o = 1 ∧
    ∀ A₁ A₂, (A₁, A₂) ∈ D → ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, p A₁ A₂ x₁ x₂ =
      ∑ o, κ o * (choiceIndicator o.1 A₁ x₁ * choiceIndicator o.2 A₂ x₂)

/-- **Joint Coherency** (Strzalecki, p. 103; Axiom 2.11 for pairs of choices), for data on `D`: for
all finite sequences of observations `(x₁, x₂; A₁, A₂)` and real numbers `λᵢ`, if the sum
`∑ λᵢ p(x₁, x₂; A₁, A₂)` is nonnegative for every pair of strict preferences, then it is nonnegative
for the data. -/
def JointCoherency [Fintype X₁] [Fintype X₂] (D : Set (Finset X₁ × Finset X₂))
    (p : Finset X₁ → Finset X₂ → X₁ → X₂ → ℝ) : Prop :=
  ∀ (k : ℕ) (x₁ : Fin k → X₁) (x₂ : Fin k → X₂) (A₁ : Fin k → Finset X₁) (A₂ : Fin k → Finset X₂)
    (l : Fin k → ℝ), (∀ i, (A₁ i, A₂ i) ∈ D ∧ x₁ i ∈ A₁ i ∧ x₂ i ∈ A₂ i) →
      (∀ (o₁ : StrictUtility X₁) (o₂ : StrictUtility X₂), 0 ≤
        ∑ i, l i * (choiceIndicator o₁ (A₁ i) (x₁ i) * choiceIndicator o₂ (A₂ i) (x₂ i))) →
      0 ≤ ∑ i, l i * p (A₁ i) (A₂ i) (x₁ i) (x₂ i)

/-- **The joint axiom of revealed stochastic preference** (Strzalecki, p. 103; Axiom 2.10 for pairs
of choices), for data on `D`: for all finite sequences of observations, repetitions allowed, the sum
of the choice probabilities is at most the maximum over all pairs of strict preferences of the
number of these choices that the pair makes. -/
def JointARSP [Fintype X₁] [Fintype X₂] (D : Set (Finset X₁ × Finset X₂))
    (p : Finset X₁ → Finset X₂ → X₁ → X₂ → ℝ) : Prop :=
  ∀ (k : ℕ) (x₁ : Fin k → X₁) (x₂ : Fin k → X₂) (A₁ : Fin k → Finset X₁) (A₂ : Fin k → Finset X₂),
    (∀ i, (A₁ i, A₂ i) ∈ D ∧ x₁ i ∈ A₁ i ∧ x₂ i ∈ A₂ i) →
      ∃ m, IsGreatest (Set.range fun o : StrictUtility X₁ × StrictUtility X₂ =>
        ∑ i, choiceIndicator o.1 (A₁ i) (x₁ i) * choiceIndicator o.2 (A₂ i) (x₂ i)) m ∧
        ∑ i, p (A₁ i) (A₂ i) (x₁ i) (x₂ i) ≤ m

/-- If finitely many events cover the space and their probabilities sum to one, then with
probability one only one of them occurs. -/
theorem ae_unique_of_cover {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {J : Type*} {s : Finset J} {E : J → Set Ω} (hE : ∀ j, MeasurableSet (E j))
    (hc : ∀ ω, ∃ j ∈ s, ω ∈ E j) (h : ∑ j ∈ s, Q.real (E j) = 1) :
    ∀ᵐ ω ∂Q, ∀ i ∈ s, ∀ j ∈ s, ω ∈ E i → ω ∈ E j → i = j := by
  classical
  let f : Ω → ℝ := fun ω => ∑ j ∈ s, (E j).indicator 1 ω
  have hint : ∀ j, Integrable ((E j).indicator (1 : Ω → ℝ)) Q := fun j =>
    (integrable_const (1 : ℝ)).indicator (hE j)
  have hfi : Integrable f Q := integrable_finsetSum s fun j _ => hint j
  have hn : ∀ ω, ∀ j ∈ s, 0 ≤ (E j).indicator (1 : Ω → ℝ) ω := fun ω j _ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hf1 : ∀ ω, 1 ≤ f ω := by
    intro ω
    obtain ⟨j, hj, hω⟩ := hc ω
    have h1 : (E j).indicator (1 : Ω → ℝ) ω = 1 := Set.indicator_of_mem hω _
    rw [← h1]
    exact Finset.single_le_sum (hn ω) hj
  have hf2 : ∫ ω, f ω ∂Q = 1 := by
    rw [← h, integral_finsetSum s fun j _ => hint j]
    exact Finset.sum_congr rfl fun j _ => integral_indicator_one (hE j)
  have h2 : ∫ ω, (f ω - 1) ∂Q = 0 := by
    rw [integral_sub hfi (integrable_const 1), hf2]
    simp
  have h3 := (integral_eq_zero_iff_of_nonneg (fun ω => sub_nonneg.2 (hf1 ω))
    (hfi.sub (integrable_const 1))).1 h2
  filter_upwards [h3] with ω hω i hi j hj hiω hjω
  by_contra hne
  have h4 : f ω = 1 := sub_eq_zero.1 hω
  have h5 : ∑ z ∈ ({i, j} : Finset J), (E z).indicator (1 : Ω → ℝ) ω ≤ f ω :=
    Finset.sum_le_sum_of_subset_of_nonneg (by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hi
      · exact Finset.mem_singleton.1 hz ▸ hj) fun z hz _ => hn ω z hz
  rw [Finset.sum_pair hne, Set.indicator_of_mem hiω, Set.indicator_of_mem hjω, h4] at h5
  norm_num at h5

/-- `p_≽(x, A) = 1` if `x` is best in `A`. -/
theorem choiceIndicator_eq_one {X : Type*} [Fintype X] {o : StrictUtility X} {A : Finset X} {x : X}
    (h : ∀ y ∈ A, o y ≤ o x) : choiceIndicator o A x = 1 := ite_eq_left h

/-- `p_≽(x, A) = 0` if `x` is not best in `A`. -/
theorem choiceIndicator_eq_zero {X : Type*} [Fintype X] {o : StrictUtility X} {A : Finset X} {x : X}
    (h : ¬ ∀ y ∈ A, o y ≤ o x) : choiceIndicator o A x = 0 := ite_eq_right h

/-- If `p_≽(x, A) ≠ 0`, then `x` is the best element of `A`. -/
theorem eq_of_choiceIndicator_ne_zero {X : Type*} [Fintype X] {o : StrictUtility X} {A : Finset X}
    {x w : X} (hx : x ∈ A) (hw : w ∈ A) (hmax : ∀ y ∈ A, o y ≤ o w)
    (h : choiceIndicator o A x ≠ 0) : x = w := by
  have h1 : ∀ y ∈ A, o y ≤ o x := by_contra fun h1 => h (choiceIndicator_eq_zero h1)
  exact o.injective (le_antisymm (hmax x hx) (h1 w hw))

/-- **Dynamic random utility implies joint Coherency**, on an arbitrary family of pairs of menus. -/
theorem HasDRUOn.jointCoherency [Fintype X₁] [Fintype X₂] {D : Set (Finset X₁ × Finset X₂)}
    (d : JointBudgetData X₁ X₂ D) (h : HasDRUOn D d.P) : JointCoherency D d.P := by
  classical
  obtain ⟨Ω, m, Q, U₁, U₂, hQ, hU₁, hU₂, h⟩ := h
  intro k x₁ x₂ A₁ A₂ l hA hl
  let E : Fin k → X₁ × X₂ → Set Ω := fun i y =>
    argmaxEvent U₁ (A₁ i) y.1 ∩ argmaxEvent U₂ (A₂ i) y.2
  have hE : ∀ i y, MeasurableSet (E i y) := fun i y =>
    (measurableSet_argmaxEvent hU₁ _ _).inter (measurableSet_argmaxEvent hU₂ _ _)
  have hu : ∀ᵐ ω ∂Q, ∀ i, ∀ y ∈ A₁ i ×ˢ A₂ i, ∀ z ∈ A₁ i ×ˢ A₂ i,
      ω ∈ E i y → ω ∈ E i z → y = z := by
    refine ae_all_iff.2 fun i => ae_unique_of_cover (hE i) (fun ω => ?_) ?_
    · obtain ⟨y, hy, hy'⟩ := (A₁ i).exists_max_image (U₁ ω) ⟨_, (hA i).2.1⟩
      obtain ⟨z, hz, hz'⟩ := (A₂ i).exists_max_image (U₂ ω) ⟨_, (hA i).2.2⟩
      exact ⟨(y, z), Finset.mem_product.2 ⟨hy, hz⟩, hy', hz'⟩
    · rw [Finset.sum_product,
        ← d.sum_eq_one (A₁ i) (A₂ i) (hA i).1 ⟨_, (hA i).2.1⟩ ⟨_, (hA i).2.2⟩]
      exact Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun z hz =>
        (h _ _ (hA i).1 y hy z hz).symm
  have hint : ∀ i, Integrable
      (fun ω => l i * (E i (x₁ i, x₂ i)).indicator (1 : Ω → ℝ) ω) Q := fun i =>
    ((integrable_const (1 : ℝ)).indicator (hE _ _)).const_mul _
  have h1 : ∑ i, l i * d.P (A₁ i) (A₂ i) (x₁ i) (x₂ i) =
      ∫ ω, ∑ i, l i * (E i (x₁ i, x₂ i)).indicator (1 : Ω → ℝ) ω ∂Q := by
    rw [integral_finsetSum _ fun i _ => hint i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_indicator_one (hE _ _),
      h _ _ (hA i).1 _ (hA i).2.1 _ (hA i).2.2]
  rw [h1]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hu] with ω hω
  obtain ⟨o₁, ho₁⟩ := exists_strictUtility_refining (U₁ ω)
  obtain ⟨o₂, ho₂⟩ := exists_strictUtility_refining (U₂ ω)
  refine (hl o₁ o₂).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  congr 1
  obtain ⟨y, hy, hy'⟩ := (A₁ i).exists_max_image o₁ ⟨_, (hA i).2.1⟩
  obtain ⟨z, hz, hz'⟩ := (A₂ i).exists_max_image o₂ ⟨_, (hA i).2.2⟩
  have hyz : ω ∈ E i (y, z) :=
    ⟨fun w hw => not_lt.1 fun hlt => absurd (ho₁ _ _ hlt) (not_lt.2 (hy' w hw)),
      fun w hw => not_lt.1 fun hlt => absurd (ho₂ _ _ hlt) (not_lt.2 (hz' w hw))⟩
  have hmem : (y, z) ∈ A₁ i ×ˢ A₂ i := Finset.mem_product.2 ⟨hy, hz⟩
  have hmem' : (x₁ i, x₂ i) ∈ A₁ i ×ˢ A₂ i := Finset.mem_product.2 (hA i).2
  by_cases hp : ω ∈ E i (x₁ i, x₂ i)
  · have he := hω i _ hmem' _ hmem hp hyz
    rw [Set.indicator_of_mem hp, choiceIndicator_eq_one, choiceIndicator_eq_one]
    · simp
    · rw [(Prod.mk.inj he).2]
      exact hz'
    · rw [(Prod.mk.inj he).1]
      exact hy'
  · rw [Set.indicator_of_notMem hp]
    by_contra hne
    have h3 : choiceIndicator o₁ (A₁ i) (x₁ i) ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
    have h4 : choiceIndicator o₂ (A₂ i) (x₂ i) ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
    refine hp ?_
    rw [eq_of_choiceIndicator_ne_zero (hA i).2.1 hy hy' h3,
      eq_of_choiceIndicator_ne_zero (hA i).2.2 hz hz' h4]
    exact hyz

/-- A distribution over pairs of strict preferences gives dynamic random utility. -/
theorem JointPreferenceRepOn.hasDRUOn [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    {D : Set (Finset X₁ × Finset X₂)} {p : Finset X₁ → Finset X₂ → X₁ → X₂ → ℝ}
    {κ : StrictUtility X₁ × StrictUtility X₂ → ℝ} (h : JointPreferenceRepOn D p κ) :
    HasDRUOn D p := by
  classical
  let _ : MeasurableSpace (StrictUtility X₁ × StrictUtility X₂) := ⊤
  have : MeasurableSingletonClass (StrictUtility X₁ × StrictUtility X₂) := ⟨fun _ => trivial⟩
  refine ⟨StrictUtility X₁ × StrictUtility X₂, ⊤, finiteLaw κ, fun o x => ((o.1 x : ℕ) : ℝ),
    fun o x => ((o.2 x : ℕ) : ℝ), isProbabilityMeasure_finiteLaw h.1 h.2.1,
    fun _ _ => trivial, fun _ _ => trivial, fun A₁ A₂ hA x₁ hx₁ x₂ hx₂ => ?_⟩
  rw [h.2.2 A₁ A₂ hA x₁ hx₁ x₂ hx₂, finiteLaw_real h.1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun o _ => ?_
  have h1 : o ∈ argmaxEvent (fun (o : StrictUtility X₁ × StrictUtility X₂) x =>
      ((o.1 x : ℕ) : ℝ)) A₁ x₁ ∩ argmaxEvent (fun (o : StrictUtility X₁ × StrictUtility X₂) x =>
      ((o.2 x : ℕ) : ℝ)) A₂ x₂ ↔ (∀ y ∈ A₁, o.1 y ≤ o.1 x₁) ∧ ∀ y ∈ A₂, o.2 y ≤ o.2 x₂ := by
    simp only [argmaxEvent, Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.cast_le, Fin.val_fin_le]
  by_cases h2 : ∀ y ∈ A₁, o.1 y ≤ o.1 x₁
  · by_cases h3 : ∀ y ∈ A₂, o.2 y ≤ o.2 x₂
    · rw [choiceIndicator_eq_one h2, choiceIndicator_eq_one h3, ite_eq_left (h1.2 ⟨h2, h3⟩),
        mul_one, mul_one]
    · rw [choiceIndicator_eq_zero h3, ite_eq_right fun h => h3 (h1.1 h).2, mul_zero, mul_zero]
  · rw [choiceIndicator_eq_zero h2, ite_eq_right fun h => h2 (h1.1 h).1, zero_mul, mul_zero]

/-- The numbers `p_≽(x, A)`, `x ∈ A`, sum to one. -/
theorem sum_choiceIndicator {X : Type*} [Fintype X] (o : StrictUtility X) {A : Finset X}
    (hA : A.Nonempty) : ∑ x ∈ A, choiceIndicator o A x = 1 := by
  classical
  rw [← CE.StochasticChoice.sum_best_indicator o hA]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : ∀ y ∈ A, o y ≤ o x
  · rw [choiceIndicator_eq_one h, ite_eq_left h]
  · rw [choiceIndicator_eq_zero h, ite_eq_right h]

/-- The numbers `p_≽(x, A)` are nonnegative. -/
theorem choiceIndicator_nonneg {X : Type*} [Fintype X] (o : StrictUtility X) (A : Finset X)
    (x : X) : 0 ≤ choiceIndicator o A x := by
  rw [choiceIndicator]
  split_ifs <;> norm_num

/-- **Joint ARSP and joint Coherency characterize dynamic random utility** (Strzalecki, p. 103;
Chambers, Masatlioglu and Turansick; Li), for finite sets `X₁` and `X₂` of any size and data on an
arbitrary collection `D` of pairs of menus. -/
theorem claim_7_2_joint_arsp [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    {D : Set (Finset X₁ × Finset X₂)}
    (d : JointBudgetData X₁ X₂ D) : List.TFAE [HasDRUOn D d.P,
      ∃ κ, JointPreferenceRepOn D d.P κ, JointARSP D d.P, JointCoherency D d.P] := by
  classical
  have : Nonempty (StrictUtility X₁) := CE.StochasticChoice.strictUtility_nonempty
  have : Nonempty (StrictUtility X₂) := CE.StochasticChoice.strictUtility_nonempty
  let I := Σ c : {c : Finset X₁ × Finset X₂ // c ∈ D}, {x // x ∈ c.1.1} × {x // x ∈ c.1.2}
  let Θ := StrictUtility X₁ × StrictUtility X₂
  let W : I → Θ → ℝ := fun i o =>
    choiceIndicator o.1 i.1.1.1 i.2.1.1 * choiceIndicator o.2 i.1.1.2 i.2.2.1
  let q : I → ℝ := fun i => d.P i.1.1.1 i.1.1.2 i.2.1.1 i.2.2.1
  let K : ℝ := ∑ c : {c : Finset X₁ × Finset X₂ // c ∈ D},
    if c.1.1.Nonempty ∧ c.1.2.Nonempty then 1 else 0
  have hsum : ∀ g : Finset X₁ → Finset X₂ → X₁ → X₂ → ℝ, (∀ A₁ A₂, (A₁, A₂) ∈ D → A₁.Nonempty →
      A₂.Nonempty → ∑ x₁ ∈ A₁, ∑ x₂ ∈ A₂, g A₁ A₂ x₁ x₂ = 1) →
      ∑ i : I, g i.1.1.1 i.1.1.2 i.2.1.1 i.2.2.1 = K := by
    intro g hg
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_prod_type]
    have h1 : ∑ x : {x // x ∈ c.1.1}, ∑ y : {x // x ∈ c.1.2}, g c.1.1 c.1.2 x.1 y.1 =
        ∑ x₁ ∈ c.1.1, ∑ x₂ ∈ c.1.2, g c.1.1 c.1.2 x₁ x₂ := by
      rw [← Finset.sum_coe_sort c.1.1]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_coe_sort c.1.2 fun y => g c.1.1 c.1.2 x.1 y
    refine h1.trans ?_
    split_ifs with h
    · exact hg _ _ c.2 h.1 h.2
    · rcases not_and_or.1 h with h | h
      · rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty]
      · refine Finset.sum_eq_zero fun x _ => ?_
        rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty]
  have hWK : ∀ o, ∑ i, W i o = K := fun o =>
    hsum (fun A₁ A₂ x₁ x₂ => choiceIndicator o.1 A₁ x₁ * choiceIndicator o.2 A₂ x₂)
      fun A₁ A₂ _ h₁ h₂ => by
        simp only [← Finset.mul_sum, sum_choiceIndicator o.2 h₂, mul_one]
        exact sum_choiceIndicator o.1 h₁
  have hqK : ∑ i, q i = K := hsum d.P d.sum_eq_one
  have hW : ∀ i o, 0 ≤ W i o := fun i o =>
    mul_nonneg (choiceIndicator_nonneg _ _ _) (choiceIndicator_nonneg _ _ _)
  have hq : ∀ i, 0 ≤ q i := fun i => d.nonneg _ _ i.1.2 _ i.2.1.2 _ i.2.2.2
  have hrep : (∃ ν : Θ → ℝ, (∀ θ, 0 ≤ ν θ) ∧ ∑ θ, ν θ = 1 ∧ ∀ i, q i = ∑ θ, ν θ * W i θ) →
      ∃ κ, JointPreferenceRepOn D d.P κ := fun ⟨ν, h0, h1, h2⟩ =>
    ⟨ν, h0, h1, fun A₁ A₂ hA x₁ hx₁ x₂ hx₂ => h2 ⟨⟨(A₁, A₂), hA⟩, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩⟩
  have hsys : IsEmpty I ∨ List.TFAE [
      ∃ ν : Θ → ℝ, (∀ θ, 0 ≤ ν θ) ∧ ∑ θ, ν θ = 1 ∧ ∀ i, q i = ∑ θ, ν θ * W i θ,
      ∀ l : I → ℝ, (∀ θ, 0 ≤ ∑ i, l i * W i θ) → 0 ≤ ∑ i, l i * q i,
      ∀ m : I → ℕ, ∃ θ, ∑ i, (m i : ℝ) * q i ≤ ∑ i, (m i : ℝ) * W i θ] := by
    rcases isEmpty_or_nonempty I with hI | ⟨⟨i⟩⟩
    · exact Or.inl hI
    · refine Or.inr (linear_system_tfae hW hq (K := K) ?_ hWK hqK)
      have h1 : (1 : ℝ) ≤ K := by
        have h2 := Finset.single_le_sum
          (f := fun c : {c : Finset X₁ × Finset X₂ // c ∈ D} =>
            if c.1.1.Nonempty ∧ c.1.2.Nonempty then (1 : ℝ) else 0)
          (fun c _ => by split_ifs <;> norm_num) (Finset.mem_univ i.1)
        rwa [ite_eq_left ⟨⟨_, i.2.1.2⟩, ⟨_, i.2.2.2⟩⟩] at h2
      linarith
  have hempty : IsEmpty I → ∃ κ, JointPreferenceRepOn D d.P κ := fun hI => hrep
    ⟨fun _ => (Fintype.card Θ : ℝ)⁻¹, fun _ => by positivity, by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), fun i => hI.elim i⟩
  tfae_have 2 → 1 := fun ⟨_, h⟩ => h.hasDRUOn
  tfae_have 1 → 4 := HasDRUOn.jointCoherency d
  tfae_have 4 → 2 := by
    intro h
    rcases hsys with hI | hsys
    · exact hempty hI
    · refine hrep ((hsys.out 1 2).2 fun l hl => ?_)
      let e := (Fintype.equivFin I).symm
      have h1 := h _ (fun j => (e j).2.1.1) (fun j => (e j).2.2.1) (fun j => (e j).1.1.1)
        (fun j => (e j).1.1.2) (fun j => l (e j))
        (fun j => ⟨(e j).1.2, (e j).2.1.2, (e j).2.2.2⟩) fun o₁ o₂ =>
          (hl (o₁, o₂)).trans_eq (e.sum_comp fun i => l i * W i (o₁, o₂)).symm
      exact h1.trans_eq (e.sum_comp fun i => l i * q i)
  tfae_have 2 → 3 := by
    rintro ⟨κ, h⟩ k x₁ x₂ A₁ A₂ hA
    obtain ⟨o, ho⟩ := Finite.exists_max fun o : Θ =>
      ∑ i, choiceIndicator o.1 (A₁ i) (x₁ i) * choiceIndicator o.2 (A₂ i) (x₂ i)
    refine ⟨_, ⟨⟨o, rfl⟩, by rintro _ ⟨τ, rfl⟩; exact ho τ⟩, ?_⟩
    rw [Finset.sum_congr rfl fun i _ => h.2.2 _ _ (hA i).1 _ (hA i).2.1 _ (hA i).2.2,
      Finset.sum_comm]
    simp only [← Finset.mul_sum]
    refine (Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (ho τ) (h.1 τ)).trans ?_
    rw [← Finset.sum_mul, h.2.1, one_mul]
  tfae_have 3 → 2 := by
    intro h
    rcases hsys with hI | hsys
    · exact hempty hI
    · refine hrep ((hsys.out 1 3).2 fun m => ?_)
      let J := Σ i : I, Fin (m i)
      let e := (Fintype.equivFin J).symm
      obtain ⟨M, ⟨⟨o, rfl⟩, -⟩, hle⟩ := h _ (fun j => (e j).1.2.1.1) (fun j => (e j).1.2.2.1)
        (fun j => (e j).1.1.1.1) (fun j => (e j).1.1.1.2)
        (fun j => ⟨(e j).1.1.2, (e j).1.2.1.2, (e j).1.2.2.2⟩)
      have hJ : ∀ f : I → ℝ, ∑ j, f (e j).1 = ∑ i, (m i : ℝ) * f i := by
        intro f
        rw [e.sum_comp fun j : J => f j.1, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (Finset.sum_const (f i)).trans (by simp)
      exact ⟨o, (hJ q).symm.trans_le (hle.trans_eq (hJ fun i => W i o))⟩
  tfae_finish

/-- Definition 7.3 for finite sets, in terms of a distribution over pairs of strict preferences. -/
theorem hasDRU_iff_jointPreferenceRep [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    (ρ : JointSCF X₁ X₂) :
    HasDRU ρ ↔ ∃ κ, JointPreferenceRepOn Set.univ ρ.P κ :=
  (hasDRUOn_univ ρ).symm.trans ((claim_7_2_joint_arsp (ρ.restrict Set.univ)).out 1 2)

/-- **The characterization by joint ARSP and joint Coherency on the full domain** (Strzalecki,
p. 103). -/
theorem claim_7_2_joint_arsp_full [Fintype X₁] [Fintype X₂] (ρ : JointSCF X₁ X₂) :
    List.TFAE [HasDRU ρ, JointARSP Set.univ ρ.P, JointCoherency Set.univ ρ.P] := by
  classical
  have h := claim_7_2_joint_arsp (ρ.restrict Set.univ)
  tfae_have 1 ↔ 2 := (hasDRUOn_univ ρ).symm.trans (h.out 1 3)
  tfae_have 1 ↔ 3 := (hasDRUOn_univ ρ).symm.trans (h.out 1 4)
  tfae_finish

end Strzalecki.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The joint Block-Marschak axiom

Strzalecki, *Stochastic Choice Theory*, Section 7.2 (pp. 102-103), for finite sets `X₁`, `X₂`: the
version of Axiom 7.6 with Block-Marschak polynomials in both periods.

* It is necessary, also for state-dependent utility (`claim_7_2_joint_blockMarschak`), and it
  implies Joint Supermodularity.
* With Marginality it is sufficient if in one of the two periods the stochastic choice function has
  a unique distribution over strict preferences (`claim_7_2_unique_marginal`), in particular if
  `|X₁| ≤ 3` or `|X₂| ≤ 3` (`claim_7_2_three_or_three`). The book cites these results from Chambers,
  Masatlioglu and Turansick; the proof is our own.
-/

namespace Strzalecki.DynamicChoice

open MeasureTheory
open Strzalecki.RandomUtility
open CE.StochasticChoice (StrictUtility)

universe u v

/-! ### Möbius sums -/

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A Möbius sum at `A` uses only the values at `B ⊇ A`. -/
theorem moebiusSum_congr {F G : Finset X → ℝ} {A : Finset X} (h : ∀ B, A ⊆ B → F B = G B) :
    moebiusSum F A = moebiusSum G A :=
  Finset.sum_congr rfl fun B hB => by rw [h B (Finset.mem_filter.1 hB).2]

/-- Möbius sums of finite sums. -/
theorem moebiusSum_finsetSum {J : Type*} (s : Finset J) (F : J → Finset X → ℝ) (A : Finset X) :
    moebiusSum (fun B => ∑ j ∈ s, F j B) A = ∑ j ∈ s, moebiusSum (F j) A := by
  simp only [moebiusSum, Finset.mul_sum]
  exact Finset.sum_comm

/-- Möbius sums of differences. -/
theorem moebiusSum_sub (F G : Finset X → ℝ) (A : Finset X) :
    moebiusSum (fun B => F B - G B) A = moebiusSum F A - moebiusSum G A := by
  simp only [moebiusSum, mul_sub, Finset.sum_sub_distrib]

/-- Two Möbius sums commute. -/
theorem moebiusSum_comm {Y : Type*} [Fintype Y] [DecidableEq Y] (F : Finset X → Finset Y → ℝ)
    (A : Finset X) (C : Finset Y) :
    moebiusSum (fun B => moebiusSum (F B) C) A =
      moebiusSum (fun D => moebiusSum (fun B => F B D) A) C := by
  simp only [moebiusSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun B _ => by ring

/-- For a random set `L`: the Möbius sum of `P(E, B ⊆ L)` is `P(E, L = A)`. -/
theorem moebiusSum_real {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    {L : Ω → Finset X} (hL : ∀ B, MeasurableSet {ω | L ω = B}) {E : Set Ω} (hE : MeasurableSet E)
    (A : Finset X) :
    moebiusSum (fun B => Q.real (E ∩ {ω | B ⊆ L ω})) A = Q.real (E ∩ {ω | L ω = A}) := by
  refine ((claim_2_3_moebius (fun B => Q.real (E ∩ {ω | L ω = B}))
    (fun B => Q.real (E ∩ {ω | B ⊆ L ω}))).1 (fun C => ?_) A).symm
  rw [← measureReal_biUnion_finset]
  · congr 1
    ext ω
    simp
  · intro B _ D _ hBD
    exact Set.disjoint_left.2 fun ω h1 h2 => hBD (h1.2.symm.trans h2.2)
  · exact fun B _ => hE.inter (hL B)

/-- The set of alternatives that are not better than `x`. -/
noncomputable def worseSet {Ω : Type*} (U : Ω → X → ℝ) (x : X) (ω : Ω) : Finset X :=
  Finset.univ.filter fun z => U ω z ≤ U ω x

omit [DecidableEq X] in
/-- `N(x, B)` is the event that no element of `B` is better than `x`. -/
theorem argmaxEvent_eq_worseSet {Ω : Type*} (U : Ω → X → ℝ) (B : Finset X) (x : X) :
    argmaxEvent U B x = {ω | B ⊆ worseSet U x ω} := by
  ext ω
  simp [argmaxEvent, worseSet, Finset.subset_iff]

omit [DecidableEq X] in
/-- The random set `worseSet U x` is measurable. -/
theorem measurableSet_worseSet {Ω : Type*} [MeasurableSpace Ω] {U : Ω → X → ℝ} (hU : Measurable U)
    (x : X) (B : Finset X) : MeasurableSet {ω | worseSet U x ω = B} := by
  have h : {ω | worseSet U x ω = B} = ⋂ z, {ω | U ω z ≤ U ω x ↔ z ∈ B} := by
    ext ω
    simp [worseSet, Finset.ext_iff]
  rw [h]
  refine MeasurableSet.iInter fun z => ?_
  have h1 : MeasurableSet {ω | U ω z ≤ U ω x} :=
    measurableSet_le (measurable_pi_iff.1 hU z) (measurable_pi_iff.1 hU x)
  by_cases hz : z ∈ B
  · simpa [hz] using h1
  · have h2 : {ω | U ω z ≤ U ω x ↔ z ∈ B} = {ω | U ω z ≤ U ω x}ᶜ := by
      ext ω
      simp [hz]
    rw [h2]
    exact h1.compl

/-! ### Weights on strict preferences -/

omit [Fintype X] [DecidableEq X] in
/-- Nonnegative numbers `R A x`, `x ∈ A`, with the same sum `m` on all menus are zero or a multiple
of a stochastic choice function. -/
theorem exists_scf_scale [Finite X] [Nonempty X] {R : Finset X → X → ℝ} {m : ℝ}
    (h0 : ∀ A, ∀ x ∈ A, 0 ≤ R A x) (hs : ∀ A : Finset X, A.Nonempty → ∑ x ∈ A, R A x = m) :
    (∀ A, ∀ x ∈ A, R A x = 0) ∨ 0 < m ∧ ∃ ρ : SCF X, ∀ A, ∀ x ∈ A, R A x = m * ρ.P A x := by
  have := Fintype.ofFinite X
  have hm : 0 ≤ m := by
    rw [← hs Finset.univ Finset.univ_nonempty]
    exact Finset.sum_nonneg fun x hx => h0 _ x hx
  rcases hm.eq_or_lt with rfl | hm
  · exact Or.inl fun A x hx => (Finset.sum_eq_zero_iff_of_nonneg fun y hy => h0 A y hy).1
      (hs A ⟨x, hx⟩) x hx
  · refine Or.inr ⟨hm, SCF.mk' (fun A x => R A x / m) (fun A x hx => div_nonneg (h0 A x hx) hm.le)
      (fun A hA => ?_), fun A x hx => ?_⟩
    · rw [← Finset.sum_div, hs A hA, div_self hm.ne']
    · rw [SCF.mk'_apply hx, mul_div_cancel₀ _ hm.ne']

/-- Block-Marschak polynomials of a multiple of a stochastic choice function. -/
theorem bmPolynomial_scale {R : Finset X → X → ℝ} {m : ℝ} {ρ : SCF X}
    (h : ∀ A, ∀ x ∈ A, R A x = m * ρ.P A x) {A : Finset X} {x : X} (hx : x ∈ A) :
    bmPolynomial R x A = m * bmPolynomial ρ.P x A := by
  rw [bmPolynomial, bmPolynomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [h B x ((Finset.mem_filter.1 hB).2 hx)]
  ring

/-- **Falmagne's theorem without normalization**: numbers with the same sum on all menus and
nonnegative Block-Marschak polynomials are given by nonnegative weights on strict preferences. -/
theorem exists_weights_of_bm {R : Finset X → X → ℝ} {m : ℝ}
    (hs : ∀ A : Finset X, A.Nonempty → ∑ x ∈ A, R A x = m)
    (hb : ∀ A, ∀ x ∈ A, 0 ≤ bmPolynomial R x A) : ∃ ν : StrictUtility X → ℝ, (∀ o, 0 ≤ ν o) ∧
      ∀ A, ∀ x ∈ A, R A x = ∑ o ∈ bestEvent A x, ν o := by
  have h0 : ∀ A, ∀ x ∈ A, 0 ≤ R A x := by
    intro A x hx
    rw [← sum_moebiusSum (fun B => R B x) A]
    exact Finset.sum_nonneg fun B hB => hb B x ((Finset.mem_filter.1 hB).2 hx)
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0, fun _ => le_rfl, fun _ x _ => hX.elim x⟩
  · rcases exists_scf_scale h0 hs with h | ⟨hm, ρ, h⟩
    · exact ⟨0, fun _ => le_rfl, fun A x hx => by simp [h A x hx]⟩
    · have hρ : BlockMarschakAxiom ρ := fun A x hx => by
        have h1 := hb A x hx
        rw [bmPolynomial_scale h hx] at h1
        exact nonneg_of_mul_nonneg_right h1 hm
      obtain ⟨ν, hν⟩ := (hasPreferenceRep_iff_hasRU ρ).2 ((blockMarschakAxiom_iff_hasRU ρ).1 hρ)
      refine ⟨fun o => m * ν o, fun o => mul_nonneg hm.le (hν.1.1 o), fun A x hx => ?_⟩
      rw [h A x hx, PreferenceRep.eq_sum_bestEvent hν hx, Finset.mul_sum]

/-- In a singleton menu every preference chooses the only alternative. -/
theorem bestEvent_singleton (x : X) : bestEvent {x} x = Finset.univ := by
  ext o
  simp [mem_bestEvent]

/-- **If the distribution over preferences is unique, then so are its parts**: two families of
nonnegative weights with the same choice probabilities agree if one of them is dominated by a
multiple of the unique distribution `μ`. -/
theorem weights_eq_of_unique [Nonempty X] {μ : StrictUtility X → ℝ} {ρ : SCF X}
    (h : PreferenceRep μ ρ) (hu : ∀ ν, PreferenceRep ν ρ → ν = μ) {E F : StrictUtility X → ℝ}
    (hF : ∀ o, 0 ≤ F o) {K : ℝ} (hK : 0 < K) (hE : ∀ o, E o ≤ K * μ o)
    (hEF : ∀ A, ∀ x ∈ A, ∑ o ∈ bestEvent A x, E o = ∑ o ∈ bestEvent A x, F o) : E = F := by
  have hsum : ∀ A, ∀ x ∈ A, ∑ o ∈ bestEvent A x, (μ o - E o / K + F o / K) =
      ∑ o ∈ bestEvent A x, μ o := by
    intro A x hx
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
      hEF A x hx]
    ring
  have h1 : (fun o => μ o - E o / K + F o / K) = μ := by
    refine hu _ ⟨⟨fun o => ?_, ?_⟩, fun A _ x hx => ?_⟩
    · have h2 : E o / K ≤ μ o := (div_le_iff₀' hK).2 (hE o)
      have h3 := div_nonneg (hF o) hK.le
      linarith
    · obtain ⟨x⟩ := ‹Nonempty X›
      have h2 := hsum {x} x (Finset.mem_singleton_self x)
      rw [bestEvent_singleton] at h2
      exact h2.trans h.1.2
    · exact (PreferenceRep.eq_sum_bestEvent h hx).trans (hsum A x hx).symm
  funext o
  have h2 : μ o - E o / K + F o / K = μ o := congrFun h1 o
  have h3 : E o / K = F o / K := by linarith
  exact (div_left_inj' hK.ne').1 h3

/-! ### The joint Block-Marschak axiom -/

variable {X₁ : Type u} {X₂ : Type v} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]

/-- **The joint Block-Marschak polynomial** (Strzalecki, p. 102)
`q(x₁, x₂; A₁, A₂) = ∑_{B₁ ⊇ A₁} ∑_{B₂ ⊇ A₂} (-1)^{|B₁ \ A₁| + |B₂ \ A₂|} ρ(x₁, x₂; B₁, B₂)`: the
polynomial of Axiom 2.8 in both periods. -/
def jointBM (p : Finset X₁ → Finset X₂ → X₁ → X₂ → ℝ) (x₁ : X₁) (x₂ : X₂) (A₁ : Finset X₁)
    (A₂ : Finset X₂) : ℝ :=
  bmPolynomial (fun B₁ y₁ => bmPolynomial (fun B₂ y₂ => p B₁ B₂ y₁ y₂) x₂ A₂) x₁ A₁

/-- The joint polynomial as one double sum. -/
theorem jointBM_eq (p : Finset X₁ → Finset X₂ → X₁ → X₂ → ℝ) (x₁ : X₁) (x₂ : X₂) (A₁ : Finset X₁)
    (A₂ : Finset X₂) : jointBM p x₁ x₂ A₁ A₂ = ∑ B₁ with A₁ ⊆ B₁, ∑ B₂ with A₂ ⊆ B₂,
      (-1) ^ ((B₁ \ A₁).card + (B₂ \ A₂).card) * p B₁ B₂ x₁ x₂ := by
  refine Finset.sum_congr rfl fun B₁ _ => ?_
  refine (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun B₂ _ => ?_)
  rw [pow_add, mul_assoc]

/-- **The dynamic Block-Marschak axiom** (Strzalecki, p. 102): `q(x₁, x₂; A₁, A₂) ≥ 0` for all
`x₁ ∈ A₁`, `x₂ ∈ A₂`. -/
def JointBlockMarschak (ρ : JointSCF X₁ X₂) : Prop :=
  ∀ A₁ A₂, ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, 0 ≤ jointBM ρ.P x₁ x₂ A₁ A₂

/-- The joint Block-Marschak axiom is symmetric in the two periods. -/
theorem JointBlockMarschak.swap {ρ : JointSCF X₁ X₂} (h : JointBlockMarschak ρ) :
    JointBlockMarschak ρ.swap := fun A₂ A₁ x₂ hx₂ x₁ hx₁ =>
  (h A₁ A₂ x₁ hx₁ x₂ hx₂).trans_eq (moebiusSum_comm (fun B₁ B₂ => ρ.P B₁ B₂ x₁ x₂) A₁ A₂)

/-- Summing the joint polynomials over the menus `B₂ ⊇ A₂` gives the polynomials in period 1. -/
theorem sum_jointBM (p : Finset X₁ → Finset X₂ → X₁ → X₂ → ℝ) (x₁ : X₁) (x₂ : X₂) (A₁ : Finset X₁)
    (A₂ : Finset X₂) : ∑ B₂ with A₂ ⊆ B₂, jointBM p x₁ x₂ A₁ B₂ =
      bmPolynomial (fun B₁ y₁ => p B₁ A₂ y₁ x₂) x₁ A₁ := by
  have h := moebiusSum_finsetSum (Finset.univ.filter fun B₂ => A₂ ⊆ B₂)
    (fun B₂ B₁ => moebiusSum (fun C₂ => p B₁ C₂ x₁ x₂) B₂) A₁
  exact h.symm.trans (moebiusSum_congr fun B₁ _ => sum_moebiusSum (fun C₂ => p B₁ C₂ x₁ x₂) A₂)

/-- **The joint polynomials under state-dependent utility** are the probabilities that exactly the
elements of `A₁` are not better than `x₁` in period 1, and exactly the elements of `A₂` are not
better than `x₂` in period 2 after the choice `x₁`. -/
theorem SDRURep.jointBM_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U₁ : Ω → X₁ → ℝ}
    {U₂ : Ω → X₁ → X₂ → ℝ} {ρ : JointSCF X₁ X₂} (h : SDRURep P U₁ U₂ ρ) {A₁ : Finset X₁}
    {A₂ : Finset X₂} {x₁ : X₁} {x₂ : X₂} (hx₁ : x₁ ∈ A₁) (hx₂ : x₂ ∈ A₂) :
    jointBM ρ.P x₁ x₂ A₁ A₂ = P.real ({ω | worseSet U₁ x₁ ω = A₁} ∩
      {ω | worseSet (fun ω => U₂ ω x₁) x₂ ω = A₂}) := by
  obtain ⟨hP, h₁, h₂, h⟩ := h
  have e1 : ∀ B₁, A₁ ⊆ B₁ → moebiusSum (fun B₂ => ρ.P B₁ B₂ x₁ x₂) A₂ =
      P.real ({ω | worseSet (fun ω => U₂ ω x₁) x₂ ω = A₂} ∩ {ω | B₁ ⊆ worseSet U₁ x₁ ω}) := by
    intro B₁ hB₁
    rw [Set.inter_comm, ← argmaxEvent_eq_worseSet, ← moebiusSum_real
      (measurableSet_worseSet (h₂ x₁) x₂) (measurableSet_argmaxEvent h₁ B₁ x₁)]
    refine moebiusSum_congr fun B₂ hB₂ => ?_
    rw [h B₁ B₂ x₁ (hB₁ hx₁) x₂ (hB₂ hx₂), ← argmaxEvent_eq_worseSet]
  rw [Set.inter_comm, ← moebiusSum_real (measurableSet_worseSet h₁ x₁)
    (measurableSet_worseSet (h₂ x₁) x₂ A₂)]
  exact moebiusSum_congr e1

/-- **The dynamic Block-Marschak axiom is necessary** (Strzalecki, p. 102), even for state-dependent
utility. -/
theorem claim_7_2_joint_blockMarschak {ρ : JointSCF X₁ X₂} (h : HasSDRU ρ) :
    JointBlockMarschak ρ := by
  obtain ⟨Ω, m, P, U₁, U₂, h⟩ := h
  intro A₁ A₂ x₁ hx₁ x₂ hx₂
  rw [h.jointBM_eq hx₁ hx₂]
  exact measureReal_nonneg

/-- **The dynamic Block-Marschak axiom is a strengthening of Joint Supermodularity** (Strzalecki,
p. 102). -/
theorem claim_7_2_blockMarschak_supermodular {ρ : JointSCF X₁ X₂} (h : JointBlockMarschak ρ) :
    JointSupermodularity ρ := by
  intro A₁ B₁ h₁ A₂ B₂ h₂ x₁ hx₁ x₂ hx₂
  let q : Finset X₂ → Finset X₁ → ℝ := fun C₂ C₁ => jointBM ρ.P x₁ x₂ C₁ C₂
  have hp : ∀ C₁ C₂, ρ.P C₁ C₂ x₁ x₂ = ∑ D₁ with C₁ ⊆ D₁, ∑ D₂ with C₂ ⊆ D₂, q D₂ D₁ := by
    intro C₁ C₂
    simp only [q, sum_jointBM]
    exact (sum_moebiusSum (fun D₁ => ρ.P D₁ C₂ x₁ x₂) C₁).symm
  have hsub : ∀ D₁, A₁ ⊆ D₁ → ∑ D₂ with B₂ ⊆ D₂, q D₂ D₁ ≤ ∑ D₂ with A₂ ⊆ D₂, q D₂ D₁ := by
    intro D₁ hD₁
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun D₂ hD₂ => ?_) fun D₂ hD₂ _ => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD₂ ⊢
      exact h₂.trans hD₂
    · exact h D₁ D₂ x₁ (hD₁ hx₁) x₂ ((Finset.mem_filter.1 hD₂).2 hx₂)
  have h3 : ∑ D₁ with B₁ ⊆ D₁, (∑ D₂ with A₂ ⊆ D₂, q D₂ D₁ - ∑ D₂ with B₂ ⊆ D₂, q D₂ D₁) ≤
      ∑ D₁ with A₁ ⊆ D₁, (∑ D₂ with A₂ ⊆ D₂, q D₂ D₁ - ∑ D₂ with B₂ ⊆ D₂, q D₂ D₁) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun D₁ hD₁ => ?_) fun D₁ hD₁ _ => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD₁ ⊢
      exact h₁.trans hD₁
    · exact sub_nonneg.2 (hsub D₁ (Finset.mem_filter.1 hD₁).2)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← hp, ← hp, ← hp, ← hp] at h3
  linarith

/-- Sums over `bestEvent` with the numbers `p_≽(x, A)`. -/
theorem sum_bestEvent_eq (f : StrictUtility X → ℝ) (A : Finset X) (x : X) :
    ∑ o ∈ bestEvent A x, f o = ∑ o, f o * choiceIndicator o A x := by
  rw [bestEvent, Finset.sum_filter]
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases h : ∀ y ∈ A, o y ≤ o x
  · rw [choiceIndicator_eq_one h, ite_eq_left h, mul_one]
  · rw [choiceIndicator_eq_zero h, ite_eq_right h, mul_zero]

/-- **If one period has a unique distribution over preferences, then Marginality and the dynamic
Block-Marschak axiom characterize dynamic random utility** (Strzalecki, p. 103; Chambers,
Masatlioglu and Turansick, Theorem 3); here period 1. By Marginality it does
not matter for which menu of period 2 the choice probabilities of period 1 are taken. -/
theorem claim_7_2_unique_marginal {ρ : JointSCF X₁ X₂} (hm : Marginality ρ)
    (hb : JointBlockMarschak ρ) (C : Menu X₂) (hu : ∀ μ ν : StrictUtility X₁ → ℝ,
      PreferenceRep μ (ρ.fst C) → PreferenceRep ν (ρ.fst C) → μ = ν) : HasDRU ρ := by
  refine (hasDRU_iff_jointPreferenceRep ρ).2 ?_
  have : Nonempty (StrictUtility X₁) := CE.StochasticChoice.strictUtility_nonempty
  have : Nonempty (StrictUtility X₂) := CE.StochasticChoice.strictUtility_nonempty
  rcases isEmpty_or_nonempty X₁ with hX | hX
  · refine ⟨fun _ => (Fintype.card (StrictUtility X₁ × StrictUtility X₂) : ℝ)⁻¹,
      fun _ => by positivity, ?_, fun _ _ _ x => hX.elim x⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hsum2 : ∀ A₂, ∀ x₂ ∈ A₂, ∃ m : ℝ, ∀ A₁ : Finset X₁, A₁.Nonempty →
      ∑ x₁ ∈ A₁, ρ.P A₁ A₂ x₁ x₂ = m := fun A₂ x₂ hx₂ =>
    ⟨_, fun A₁ hA₁ => hm.2 A₂ x₂ hx₂ ⟨A₁, hA₁⟩ ⟨_, Finset.univ_nonempty⟩⟩
  -- weights for a fixed choice in period 2
  have hν : ∀ (A₂ : Finset X₂) (x₂ : X₂), ∃ ν : StrictUtility X₁ → ℝ, x₂ ∈ A₂ → (∀ o, 0 ≤ ν o) ∧
      ∀ A₁, ∀ x₁ ∈ A₁, ρ.P A₁ A₂ x₁ x₂ = ∑ o ∈ bestEvent A₁ x₁, ν o := by
    intro A₂ x₂
    by_cases hx₂ : x₂ ∈ A₂
    · obtain ⟨m, hs⟩ := hsum2 A₂ x₂ hx₂
      obtain ⟨ν, h⟩ := exists_weights_of_bm (R := fun A₁ x₁ => ρ.P A₁ A₂ x₁ x₂) hs
        fun A₁ x₁ hx₁ => by
          rw [← sum_jointBM]
          exact Finset.sum_nonneg fun B₂ hB₂ =>
            hb A₁ B₂ x₁ hx₁ x₂ ((Finset.mem_filter.1 hB₂).2 hx₂)
      exact ⟨ν, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hx₂⟩
  choose ν hν using hν
  -- weights for the Block-Marschak polynomials in period 2
  have hτ : ∀ (A₂ : Finset X₂) (x₂ : X₂), ∃ τ : StrictUtility X₁ → ℝ, x₂ ∈ A₂ → (∀ o, 0 ≤ τ o) ∧
      ∀ A₁, ∀ x₁ ∈ A₁, moebiusSum (fun B₂ => ρ.P A₁ B₂ x₁ x₂) A₂ =
        ∑ o ∈ bestEvent A₁ x₁, τ o := by
    intro A₂ x₂
    by_cases hx₂ : x₂ ∈ A₂
    · obtain ⟨τ, h⟩ := exists_weights_of_bm
        (R := fun A₁ x₁ => moebiusSum (fun B₂ => ρ.P A₁ B₂ x₁ x₂) A₂)
        (m := moebiusSum (fun B₂ => ∑ x₁, ρ.P Finset.univ B₂ x₁ x₂) A₂)
        (fun A₁ hA₁ => by
          rw [← moebiusSum_finsetSum]
          exact moebiusSum_congr fun B₂ hB₂ =>
            hm.2 B₂ x₂ (hB₂ hx₂) ⟨A₁, hA₁⟩ ⟨_, Finset.univ_nonempty⟩)
        fun A₁ x₁ hx₁ => hb A₁ A₂ x₁ hx₁ x₂ hx₂
      exact ⟨τ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hx₂⟩
  choose τ hτ using hτ
  -- the distribution in period 1
  have hrep : ∀ A₂ : Menu X₂, PreferenceRep (fun o => ∑ x₂ ∈ A₂.1, ν A₂.1 x₂ o) (ρ.fst C) := by
    intro A₂
    have h1 : ∀ A₁, ∀ x₁ ∈ A₁, (ρ.fst C).P A₁ x₁ =
        ∑ o ∈ bestEvent A₁ x₁, ∑ x₂ ∈ A₂.1, ν A₂.1 x₂ o := by
      intro A₁ x₁ hx₁
      rw [Finset.sum_comm]
      exact (hm.1 A₁ x₁ hx₁ C A₂).trans
        (Finset.sum_congr rfl fun x₂ hx₂ => (hν A₂.1 x₂ hx₂).2 A₁ x₁ hx₁)
    refine ⟨⟨fun o => Finset.sum_nonneg fun x₂ hx₂ => (hν A₂.1 x₂ hx₂).1 o, ?_⟩,
      fun A₁ _ x₁ hx₁ => h1 A₁ x₁ hx₁⟩
    obtain ⟨x⟩ := hX
    have h2 := h1 {x} x (Finset.mem_singleton_self x)
    rw [bestEvent_singleton, SCF.singleton] at h2
    exact h2.symm
  let μ : StrictUtility X₁ → ℝ := fun o => ∑ x₂ ∈ C.1, ν C.1 x₂ o
  have hμ : PreferenceRep μ (ρ.fst C) := hrep C
  have hμA : ∀ A₂ : Finset X₂, A₂.Nonempty → ∀ o, ∑ x₂ ∈ A₂, ν A₂ x₂ o = μ o := fun A₂ hA₂ o =>
    congrFun (hu _ _ (hrep ⟨A₂, hA₂⟩) hμ) o
  have hle : ∀ A₂, ∀ x₂ ∈ A₂, ∀ o, ν A₂ x₂ o ≤ μ o := fun A₂ x₂ hx₂ o => by
    rw [← hμA A₂ ⟨x₂, hx₂⟩ o]
    exact Finset.single_le_sum (f := fun y => ν A₂ y o) (fun y hy => (hν A₂ y hy).1 o) hx₂
  -- by uniqueness the polynomials of the weights are the weights of the polynomials
  have hmo : ∀ A₂, ∀ x₂ ∈ A₂, ∀ o, moebiusSum (fun B₂ => ν B₂ x₂ o) A₂ = τ A₂ x₂ o := by
    intro A₂ x₂ hx₂
    let S : Finset (Finset X₂) := Finset.univ.filter fun B₂ => A₂ ⊆ B₂
    have hS : ∀ B₂ ∈ S, x₂ ∈ B₂ := fun B₂ hB₂ => (Finset.mem_filter.1 hB₂).2 hx₂
    let E : StrictUtility X₁ → ℝ := fun o =>
      ∑ B₂ ∈ S, (if Even (B₂ \ A₂).card then 1 else 0) * ν B₂ x₂ o
    let F : StrictUtility X₁ → ℝ := fun o =>
      ∑ B₂ ∈ S, (if Even (B₂ \ A₂).card then 0 else 1) * ν B₂ x₂ o
    have hEF : ∀ g : Finset X₂ → ℝ, moebiusSum g A₂ =
        ∑ B₂ ∈ S, (if Even (B₂ \ A₂).card then 1 else 0) * g B₂ -
          ∑ B₂ ∈ S, (if Even (B₂ \ A₂).card then 0 else 1) * g B₂ := by
      intro g
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun B₂ _ => ?_
      by_cases hp : Even (B₂ \ A₂).card
      · simp [hp, hp.neg_one_pow]
      · simp [hp, (Nat.not_even_iff_odd.1 hp).neg_one_pow]
    have h1 : E = fun o => F o + τ A₂ x₂ o := by
      refine weights_eq_of_unique hμ (fun ν' h => hu _ _ h hμ) (K := S.card + 1) (fun o => ?_)
        (by positivity) (fun o => ?_) fun A₁ x₁ hx₁ => ?_
      · refine add_nonneg (Finset.sum_nonneg fun B₂ hB₂ =>
          mul_nonneg ?_ ((hν B₂ x₂ (hS B₂ hB₂)).1 o))
          ((hτ A₂ x₂ hx₂).1 o)
        split_ifs <;> norm_num
      · have h2 : E o ≤ ∑ B₂ ∈ S, μ o := by
          refine Finset.sum_le_sum fun B₂ hB₂ => ?_
          have h3 := hle B₂ x₂ (hS B₂ hB₂) o
          have h4 := (hν B₂ x₂ (hS B₂ hB₂)).1 o
          split_ifs <;> linarith
        rw [Finset.sum_const, nsmul_eq_mul] at h2
        have h5 := hμ.1.1 o
        linarith
      · have h2 : ∀ c : Finset X₂ → ℝ, ∑ o ∈ bestEvent A₁ x₁, ∑ B₂ ∈ S, c B₂ * ν B₂ x₂ o =
            ∑ B₂ ∈ S, c B₂ * ρ.P A₁ B₂ x₁ x₂ := by
          intro c
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun B₂ hB₂ => ?_
          rw [← Finset.mul_sum, (hν B₂ x₂ (hS B₂ hB₂)).2 A₁ x₁ hx₁]
        rw [Finset.sum_add_distrib, ← (hτ A₂ x₂ hx₂).2 A₁ x₁ hx₁, hEF]
        simp only [E, F, h2]
        ring
    intro o
    rw [hEF]
    have h2 : E o = F o + τ A₂ x₂ o := congrFun h1 o
    simp only [E, F] at h2
    linarith
  -- the conditional distribution in period 2
  have hκ : ∀ o₁, ∃ κ : StrictUtility X₂ → ℝ, (∀ o₂, 0 ≤ κ o₂) ∧
      ∀ A₂, ∀ x₂ ∈ A₂, ν A₂ x₂ o₁ = ∑ o₂ ∈ bestEvent A₂ x₂, κ o₂ := fun o₁ =>
    exists_weights_of_bm (R := fun A₂ x₂ => ν A₂ x₂ o₁) (fun A₂ hA₂ => hμA A₂ hA₂ o₁)
      fun A₂ x₂ hx₂ => ((hτ A₂ x₂ hx₂).1 o₁).trans_eq (hmo A₂ x₂ hx₂ o₁).symm
  choose κ hκ0 hκ using hκ
  have hfin : ∀ A₁ A₂, ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, ρ.P A₁ A₂ x₁ x₂ =
      ∑ o : StrictUtility X₁ × StrictUtility X₂, κ o.1 o.2 *
        (choiceIndicator o.1 A₁ x₁ * choiceIndicator o.2 A₂ x₂) := by
    intro A₁ A₂ x₁ hx₁ x₂ hx₂
    rw [(hν A₂ x₂ hx₂).2 A₁ x₁ hx₁, sum_bestEvent_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun o₁ _ => ?_
    rw [hκ o₁ A₂ x₂ hx₂, sum_bestEvent_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun o₂ _ => by ring
  refine ⟨fun o => κ o.1 o.2, fun o => hκ0 _ _, ?_, fun A₁ A₂ _ => hfin A₁ A₂⟩
  obtain ⟨x⟩ := hX
  obtain ⟨⟨y, hy⟩, -⟩ : C.1.Nonempty ∧ True := ⟨C.2, trivial⟩
  have h1 := hfin {x} {y} x (Finset.mem_singleton_self x) y (Finset.mem_singleton_self y)
  have h2 := ρ.sum_eq_one {x} {y} (Finset.singleton_nonempty x) (Finset.singleton_nonempty y)
  rw [Finset.sum_singleton, Finset.sum_singleton] at h2
  rw [← h2, h1]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [choiceIndicator_eq_one (by simp), choiceIndicator_eq_one (by simp), mul_one, mul_one]

/-- The same characterization, if period 2 has a unique distribution over preferences
(Strzalecki, p. 103). -/
theorem claim_7_2_unique_marginal_second {ρ : JointSCF X₁ X₂} (hm : Marginality ρ)
    (hb : JointBlockMarschak ρ) (C : Menu X₁) (hu : ∀ μ ν : StrictUtility X₂ → ℝ,
      PreferenceRep μ (ρ.snd C) → PreferenceRep ν (ρ.snd C) → μ = ν) : HasDRU ρ :=
  hasDRU_swap.1 (claim_7_2_unique_marginal hm.swap hb.swap C hu)

omit [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂] in
/-- Dynamic random utility holds trivially if period 2 has no alternatives. -/
theorem hasDRU_of_isEmpty [IsEmpty X₂] (ρ : JointSCF X₁ X₂) : HasDRU ρ :=
  DRURep.hasDRU (P := Measure.dirac ()) (U₁ := fun _ _ => 0) (U₂ := fun _ _ => 0)
    ⟨inferInstance, measurable_const, measurable_const, fun _ _ _ _ x => isEmptyElim x⟩

/-- **If `|X₁| ≤ 3` or `|X₂| ≤ 3`, then Marginality and the dynamic Block-Marschak axiom
characterize dynamic random utility** (Strzalecki, p. 102; Chambers, Masatlioglu and Turansick). -/
theorem claim_7_2_three_or_three (hX : Fintype.card X₁ ≤ 3 ∨ Fintype.card X₂ ≤ 3)
    (ρ : JointSCF X₁ X₂) : HasDRU ρ ↔ Marginality ρ ∧ JointBlockMarschak ρ := by
  refine ⟨fun h => ⟨claim_7_2_marginality h, claim_7_2_joint_blockMarschak h.hasSDRU⟩,
    fun ⟨hm, hb⟩ => ?_⟩
  rcases isEmpty_or_nonempty X₂ with h2 | ⟨⟨x₂⟩⟩
  · exact hasDRU_of_isEmpty ρ
  rcases isEmpty_or_nonempty X₁ with h1 | ⟨⟨x₁⟩⟩
  · exact hasDRU_swap.1 (hasDRU_of_isEmpty ρ.swap)
  rcases hX with hX | hX
  · exact claim_7_2_unique_marginal hm hb ⟨{x₂}, Finset.singleton_nonempty x₂⟩
      fun _ _ => proposition_2_13 hX
  · exact claim_7_2_unique_marginal_second hm hb ⟨{x₁}, Finset.singleton_nonempty x₁⟩
      fun _ _ => proposition_2_13 hX

end Strzalecki.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two periods with at most three alternatives

Strzalecki, *Stochastic Choice Theory*, Proposition 7.7 (p. 102; Li 2021), and the sentence before
Axiom 7.6 on what Joint Supermodularity implies after each history.

* Joint Supermodularity and Marginality imply that the choices after every history (and in each
  period) satisfy Regularity, if the other period has at least two alternatives
  (`claim_7_2_conditional_regularity`). They do not imply Supermodularity after each history, as the
  book says (`claim_7_2_conditional_supermodularity_printed_false`).
* Proposition 7.7 is true if both sets have two or three alternatives. It is false for one
  alternative in one period and three in the other (`proposition_7_7_printed_false`): then Axioms
  7.5 and 7.6 say nothing about the second period. `proposition_7_7` is the corrected statement, and
  `proposition_7_7_regular` holds for all sets with at most three alternatives.
-/

namespace Strzalecki.DynamicChoice

open MeasureTheory
open Strzalecki.RandomUtility

universe u v

variable {X₁ : Type u} {X₂ : Type v}

/-! ### Regularity after each history -/

/-- **Regularity in the menu of period 2, after each choice in period 1**:
`ρ(x₁, x₂; A₁, B₂) ≤ ρ(x₁, x₂; A₁, A₂)` for `x₁ ∈ A₁` and `x₂ ∈ A₂ ⊆ B₂`. -/
def RegularAfter (ρ : JointSCF X₁ X₂) : Prop :=
  ∀ A₁ : Finset X₁, ∀ x₁ ∈ A₁, ∀ A₂ B₂ : Finset X₂, A₂ ⊆ B₂ → ∀ x₂ ∈ A₂,
    ρ.P A₁ B₂ x₁ x₂ ≤ ρ.P A₁ A₂ x₁ x₂

/-- For a dynamic stochastic choice function this is Regularity of `ρ₂(· | x₁, A₁)` after every
history with positive probability. -/
theorem regularAfter_iff (d : DynamicSCF X₁ X₂) : RegularAfter d.joint ↔
    ∀ A₁ x₁, 0 < d.first.P A₁ x₁ → Regularity (d.second A₁ x₁) := by
  constructor
  · intro h A₁ x₁ hpos A₂ B₂ hAB x₂ hx₂
    have hx₁ : x₁ ∈ A₁ := by_contra fun hx => hpos.ne' (d.first.eq_zero A₁ x₁ hx)
    exact le_of_mul_le_mul_left (h A₁ x₁ hx₁ A₂ B₂ hAB x₂ hx₂) hpos
  · intro h A₁ x₁ _ A₂ B₂ hAB x₂ hx₂
    rcases (d.first.nonneg A₁ x₁).eq_or_lt with h0 | hpos
    · change d.first.P A₁ x₁ * _ ≤ d.first.P A₁ x₁ * _
      rw [← h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (h A₁ x₁ hpos A₂ B₂ hAB x₂ hx₂) hpos.le

/-- **Marginality and Joint Supermodularity imply Regularity after each history**, if there are at
least two alternatives in period 1. This is what remains of the book's remark that Axiom 7.6
"implies Supermodularity conditional on each history" (Strzalecki, p. 102). -/
theorem claim_7_2_conditional_regularity [Nontrivial X₁] {ρ : JointSCF X₁ X₂} (hm : Marginality ρ)
    (hs : JointSupermodularity ρ) : RegularAfter ρ := by
  classical
  intro A₁ y hy A₂ B₂ hAB x₂ hx₂
  let D : Finset X₁ → X₁ → ℝ := fun C x => ρ.P C A₂ x x₂ - ρ.P C B₂ x x₂
  have hD : ∀ C C' : Finset X₁, C ⊆ C' → ∀ x ∈ C, D C' x ≤ D C x := by
    intro C C' hC x hx
    have := hs C C' hC A₂ B₂ hAB x hx x₂ hx₂
    simp only [D]
    linarith
  have hsum : ∀ C C' : Finset X₁, C.Nonempty → C'.Nonempty → ∑ x ∈ C, D C x = ∑ x ∈ C', D C' x := by
    intro C C' h h'
    simp only [D, Finset.sum_sub_distrib]
    rw [hm.2 A₂ x₂ hx₂ ⟨C, h⟩ ⟨C', h'⟩, hm.2 B₂ x₂ (hAB hx₂) ⟨C, h⟩ ⟨C', h'⟩]
  -- the case of a menu with a second element
  have key : ∀ C : Finset X₁, ∀ x ∈ C, (C.erase x).Nonempty → 0 ≤ D C x := by
    intro C x hx hne
    have h1 := hsum C (C.erase x) ⟨x, hx⟩ hne
    rw [← Finset.add_sum_erase C _ hx] at h1
    have h2 : ∑ z ∈ C.erase x, D C z ≤ ∑ z ∈ C.erase x, D (C.erase x) z :=
      Finset.sum_le_sum fun z hz => hD _ _ (Finset.erase_subset x C) z hz
    linarith
  suffices h : 0 ≤ D A₁ y by
    simp only [D] at h
    linarith
  by_cases hne : (A₁.erase y).Nonempty
  · exact key A₁ y hy hne
  · obtain ⟨z, hz⟩ := exists_ne y
    have h1 : A₁ = {y} := by
      rw [← Finset.insert_erase hy, Finset.not_nonempty_iff_eq_empty.1 hne]
      rfl
    rw [h1]
    refine (key {y, z} y (by simp) ⟨z, by simp [hz]⟩).trans (hD _ _ (by simp) y (by simp))

/-- **Joint Supermodularity and Marginality imply Regularity in each period** ("the empty history",
Strzalecki, p. 102), here in period 2, if period 1 has at least two alternatives. -/
theorem claim_7_2_marginal_regularity [Nontrivial X₁] {ρ : JointSCF X₁ X₂} (hm : Marginality ρ)
    (hs : JointSupermodularity ρ) (A₁ : Menu X₁) : Regularity (ρ.snd A₁) := by
  intro A₂ B₂ hAB x₂ hx₂
  exact Finset.sum_le_sum fun x₁ hx₁ =>
    claim_7_2_conditional_regularity hm hs A₁.1 x₁ hx₁ A₂ B₂ hAB x₂ hx₂

/-- **Joint Supermodularity does not imply Supermodularity after each history** (Strzalecki, p. 102,
false as printed). In period 1 two alternatives are chosen with equal probability, and independently
of this in period 2 one of four alternatives is chosen with a stochastic choice function that
satisfies Regularity, but not Supermodularity. Then Marginality and Joint Supermodularity hold, but
`ρ₂` is not supermodular after any history, and the choices of period 2 alone are not either. -/
theorem claim_7_2_conditional_supermodularity_printed_false :
    ∃ d : DynamicSCF (Fin 2) (Fin 4), Marginality d.joint ∧ JointSupermodularity d.joint ∧
      (∀ A₁ : Finset (Fin 2), ∀ x₁ ∈ A₁, 0 < d.first.P A₁ x₁ ∧
        ¬ Supermodularity (d.second A₁ x₁)) ∧
      (∀ A₁ : Menu (Fin 2), ¬ Supermodularity (d.joint.snd A₁)) ∧
      ¬ JointBlockMarschak d.joint ∧ ¬ HasDRU d.joint := by
  obtain ⟨ρ₂, hr, hn, hu⟩ := claim_2_2_not_sufficient
  let ρ₁ : SCF (Fin 2) := SCF.mk' (fun A _ => (A.card : ℝ)⁻¹) (fun _ _ _ => by positivity)
    fun A hA => by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hA.card_pos.ne')
  have h1 : ∀ A : Finset (Fin 2), ∀ x ∈ A, ρ₁.P A x = (A.card : ℝ)⁻¹ := fun A x hx =>
    SCF.mk'_apply hx
  have hsnd : ∀ A₁ : Menu (Fin 2), (productSCF ρ₁ ρ₂).joint.snd A₁ = ρ₂ := fun A₁ =>
    SCF.ext_of_mem fun A₂ x₂ _ => by
      change ∑ x₁ ∈ A₁.1, ρ₁.P A₁.1 x₁ * ρ₂.P A₂ x₂ = _
      rw [← Finset.sum_mul, ρ₁.sum_eq_one A₁.1 A₁.2, one_mul]
  have hm : Marginality (productSCF ρ₁ ρ₂).joint :=
    ⟨(productSCF ρ₁ ρ₂).firstMarginality, fun A₂ x₂ _ A₁ B₁ =>
      (congrArg (fun ρ : SCF (Fin 4) => ρ.P A₂ x₂) ((hsnd A₁).trans (hsnd B₁).symm))⟩
  have hd : ¬ HasDRU (productSCF ρ₁ ρ₂).joint := by
    rintro ⟨Ω, m, P, U₁, U₂, h⟩
    exact hu (hsnd ⟨{0}, Finset.singleton_nonempty 0⟩ ▸ (h.snd _).hasRU)
  refine ⟨productSCF ρ₁ ρ₂, hm, ?_, fun A₁ x₁ hx₁ => ⟨?_, hn⟩, fun A₁ => (hsnd A₁).symm ▸ hn,
    fun hb => hd ((claim_7_2_three_or_three (Or.inl (by simp)) _).2 ⟨hm, hb⟩), hd⟩
  · intro A₁ B₁ hA A₂ B₂ hB x₁ hx₁ x₂ hx₂
    change ρ₁.P A₁ x₁ * ρ₂.P B₂ x₂ + ρ₁.P B₁ x₁ * ρ₂.P A₂ x₂ ≤
      ρ₁.P A₁ x₁ * ρ₂.P A₂ x₂ + ρ₁.P B₁ x₁ * ρ₂.P B₂ x₂
    have h2 : ρ₁.P B₁ x₁ ≤ ρ₁.P A₁ x₁ := by
      rw [h1 A₁ x₁ hx₁, h1 B₁ x₁ (hA hx₁)]
      exact inv_anti₀ (Nat.cast_pos.2 (Finset.card_pos.2 ⟨x₁, hx₁⟩))
        (Nat.cast_le.2 (Finset.card_le_card hA))
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (hr A₂ B₂ hB x₂ hx₂))]
  · change 0 < ρ₁.P A₁ x₁
    rw [h1 A₁ x₁ hx₁]
    exact inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨x₁, hx₁⟩))

/-! ### Proposition 7.7 -/

/-- With at most three alternatives, numbers with constant sums that decrease in the menu have
nonnegative Block-Marschak polynomials. -/
theorem bmPolynomial_nonneg_of_monotone {X : Type*} [Fintype X] [DecidableEq X]
    (hX : Fintype.card X ≤ 3) {R : Finset X → X → ℝ} {m : ℝ} (h0 : ∀ A, ∀ x ∈ A, 0 ≤ R A x)
    (hs : ∀ A : Finset X, A.Nonempty → ∑ x ∈ A, R A x = m)
    (hr : ∀ A B : Finset X, A ⊆ B → ∀ x ∈ A, R B x ≤ R A x) :
    ∀ A, ∀ x ∈ A, 0 ≤ bmPolynomial R x A := by
  intro A x hx
  have : Nonempty X := ⟨x⟩
  rcases exists_scf_scale h0 hs with h | ⟨hm, ρ, h⟩
  · refine (Finset.sum_eq_zero fun B hB => ?_).ge
    rw [h B x ((Finset.mem_filter.1 hB).2 hx), mul_zero]
  · rw [bmPolynomial_scale h hx]
    have h1 : Regularity ρ := fun A B hAB y hy => by
      have h2 := hr A B hAB y hy
      rw [h A y hy, h B y (hAB hy)] at h2
      exact le_of_mul_le_mul_left h2 hm
    exact mul_nonneg hm.le (theorem_2_9 ((claim_2_2_three hX ρ).2 h1) A x hx)

/-- With at most three alternatives in each period, Marginality, Joint Supermodularity and
Regularity after each choice of the other period imply the dynamic Block-Marschak axiom. -/
theorem jointBlockMarschak_of_card_le_three [Fintype X₁] [DecidableEq X₁] [Fintype X₂]
    [DecidableEq X₂] (h₁ : Fintype.card X₁ ≤ 3) (h₂ : Fintype.card X₂ ≤ 3) {ρ : JointSCF X₁ X₂}
    (hm : Marginality ρ) (hs : JointSupermodularity ρ) (hr₁ : RegularAfter ρ.swap)
    (hr₂ : RegularAfter ρ) : JointBlockMarschak ρ := by
  intro A₁ A₂ x₁ hx₁ x₂ hx₂
  have hne : (Finset.univ : Finset X₁).Nonempty := ⟨x₁, Finset.mem_univ _⟩
  have hc : ∀ C₂, ∀ y₂ ∈ C₂, ∀ A₁ : Finset X₁, A₁.Nonempty →
      ∑ y₁ ∈ A₁, ρ.P A₁ C₂ y₁ y₂ = ∑ y₁, ρ.P Finset.univ C₂ y₁ y₂ := fun C₂ y₂ hy₂ A₁ hA₁ =>
    hm.2 C₂ y₂ hy₂ ⟨A₁, hA₁⟩ ⟨_, hne⟩
  let S : Finset X₂ → X₂ → ℝ := fun C₂ y₂ => moebiusSum (fun B₁ => ρ.P B₁ C₂ x₁ y₂) A₁
  have hS : ∀ C₂, ∀ y₂ ∈ C₂, 0 ≤ S C₂ y₂ := fun C₂ y₂ hy₂ =>
    bmPolynomial_nonneg_of_monotone h₁ (R := fun B₁ y₁ => ρ.P B₁ C₂ y₁ y₂)
      (fun _ _ _ => ρ.nonneg _ _ _ _) (hc C₂ y₂ hy₂)
      (fun A B hAB x hx => hr₁ C₂ y₂ hy₂ A B hAB x hx) A₁ x₁ hx₁
  have hSm : ∀ C₂ D₂ : Finset X₂, C₂ ⊆ D₂ → ∀ y₂ ∈ C₂, S D₂ y₂ ≤ S C₂ y₂ := by
    intro C₂ D₂ hCD y₂ hy₂
    have h := bmPolynomial_nonneg_of_monotone h₁
      (R := fun B₁ y₁ => ρ.P B₁ C₂ y₁ y₂ - ρ.P B₁ D₂ y₁ y₂)
      (m := ∑ y₁, ρ.P Finset.univ C₂ y₁ y₂ - ∑ y₁, ρ.P Finset.univ D₂ y₁ y₂)
      (fun A x hx => sub_nonneg.2 (hr₂ A x hx C₂ D₂ hCD y₂ hy₂))
      (fun A hA => by
        rw [Finset.sum_sub_distrib, hc C₂ y₂ hy₂ A hA, hc D₂ y₂ (hCD hy₂) A hA])
      (fun A B hAB x hx => by
        have := hs A B hAB C₂ D₂ hCD x hx y₂ hy₂
        linarith) A₁ x₁ hx₁
    exact sub_nonneg.1 (h.trans_eq (moebiusSum_sub _ _ _))
  have hSs : ∀ C₂ : Finset X₂, C₂.Nonempty → ∑ y₂ ∈ C₂, S C₂ y₂ = ∑ y₂, S Finset.univ y₂ := by
    intro C₂ hC₂
    simp only [S]
    rw [← moebiusSum_finsetSum, ← moebiusSum_finsetSum]
    exact moebiusSum_congr fun B₁ hB₁ =>
      hm.1 B₁ x₁ (hB₁ hx₁) ⟨C₂, hC₂⟩ ⟨_, ⟨x₂, Finset.mem_univ _⟩⟩
  exact (bmPolynomial_nonneg_of_monotone h₂ hS hSs hSm A₂ x₂ hx₂).trans_eq
    (moebiusSum_comm (fun B₁ B₂ => ρ.P B₁ B₂ x₁ x₂) A₁ A₂).symm

/-- **Proposition 7.7 with Regularity** (Strzalecki, p. 102): for all sets with at most three
alternatives, dynamic random utility is characterized by Marginality, Joint Supermodularity, and
Regularity in each period after each choice of the other period. -/
theorem proposition_7_7_regular [Fintype X₁] [Fintype X₂] (h₁ : Fintype.card X₁ ≤ 3)
    (h₂ : Fintype.card X₂ ≤ 3) (ρ : JointSCF X₁ X₂) : HasDRU ρ ↔
      Marginality ρ ∧ JointSupermodularity ρ ∧ RegularAfter ρ.swap ∧ RegularAfter ρ := by
  classical
  constructor
  · intro h
    have key : ∀ {Y₁ : Type u} {Y₂ : Type v} {τ : JointSCF Y₁ Y₂}, HasDRU τ → RegularAfter τ := by
      rintro Y₁ Y₂ τ ⟨Ω, m, P, U₁, U₂, h⟩ A₁ x₁ hx₁ A₂ B₂ hAB x₂ hx₂
      have := h.isProb
      rw [h.prob_eq _ _ _ hx₁ _ hx₂, h.prob_eq _ _ _ hx₁ _ (hAB hx₂)]
      exact measureReal_mono (Set.inter_subset_inter_right _ (claim_2_2_event_antitone U₂ hAB x₂))
    have key' : RegularAfter ρ.swap := by
      obtain ⟨Ω, m, P, U₁, U₂, h⟩ := h
      have := h.isProb
      intro A₂ x₂ hx₂ A₁ B₁ hAB x₁ hx₁
      change ρ.P B₁ A₂ x₁ x₂ ≤ ρ.P A₁ A₂ x₁ x₂
      rw [h.prob_eq _ _ _ hx₁ _ hx₂, h.prob_eq _ _ _ (hAB hx₁) _ hx₂]
      exact measureReal_mono (Set.inter_subset_inter_left _ (claim_2_2_event_antitone U₁ hAB x₁))
    exact ⟨claim_7_2_marginality h, claim_7_2_joint_supermodularity h, key', key h⟩
  · rintro ⟨hm, hs, hr₁, hr₂⟩
    exact (claim_7_2_three_or_three (Or.inl h₁) ρ).2
      ⟨hm, jointBlockMarschak_of_card_le_three h₁ h₂ hm hs hr₁ hr₂⟩

/-- With at most two alternatives in period 2, Regularity in period 2 follows from Marginality. -/
theorem regularAfter_of_card_le_two [Fintype X₂] (h₂ : Fintype.card X₂ ≤ 2) {ρ : JointSCF X₁ X₂}
    (hm : ∀ A₁ : Finset X₁, ∀ x₁ ∈ A₁, ∀ A₂ B₂ : Menu X₂,
      ∑ x₂ ∈ A₂.1, ρ.P A₁ A₂.1 x₁ x₂ = ∑ x₂ ∈ B₂.1, ρ.P A₁ B₂.1 x₁ x₂) : RegularAfter ρ := by
  intro A₁ x₁ hx₁ A₂ B₂ hAB x₂ hx₂
  by_cases he : A₂ = B₂
  · rw [he]
  · have h1 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hAB, he⟩)
    have h2 := B₂.card_le_univ
    have h3 := Finset.card_pos.2 ⟨x₂, hx₂⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (by omega : A₂.card = 1)
    subst ha
    obtain rfl := Finset.mem_singleton.1 hx₂
    have h4 := hm A₁ x₁ hx₁ ⟨{x₂}, Finset.singleton_nonempty _⟩ ⟨B₂, ⟨x₂, hAB hx₂⟩⟩
    simp only [Finset.sum_singleton] at h4
    rw [h4]
    exact Finset.single_le_sum (f := fun y => ρ.P A₁ B₂ x₁ y) (fun y _ => ρ.nonneg _ _ _ _)
      (hAB hx₂)

/-- **Proposition 7.7, corrected** (Strzalecki, p. 102; Li 2021). Let `|X₁| ≤ 3` and `|X₂| ≤ 3`, and
exclude the case of one alternative in one period and three in the other. Then dynamic random
utility is characterized by Marginality (Axiom 7.5) and Joint Supermodularity (Axiom 7.6). -/
theorem proposition_7_7 [Fintype X₁] [Fintype X₂] (h₁ : Fintype.card X₁ ≤ 3)
    (h₂ : Fintype.card X₂ ≤ 3) (h₁₂ : Fintype.card X₁ = 1 → Fintype.card X₂ ≤ 2)
    (h₂₁ : Fintype.card X₂ = 1 → Fintype.card X₁ ≤ 2) (ρ : JointSCF X₁ X₂) :
    HasDRU ρ ↔ Marginality ρ ∧ JointSupermodularity ρ := by
  rw [proposition_7_7_regular h₁ h₂]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun ⟨hm, hs⟩ => ⟨hm, hs, ?_, ?_⟩⟩
  · rcases Nat.lt_or_ge 1 (Fintype.card X₂) with h | h
    · have := Fintype.one_lt_card_iff_nontrivial.1 h
      exact claim_7_2_conditional_regularity hm.swap hs.swap
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
      · have := Fintype.card_eq_zero_iff.1 h
        exact fun _ x => isEmptyElim x
      · exact regularAfter_of_card_le_two (h₂₁ h) hm.2
  · rcases Nat.lt_or_ge 1 (Fintype.card X₁) with h | h
    · have := Fintype.one_lt_card_iff_nontrivial.1 h
      exact claim_7_2_conditional_regularity hm hs
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
      · have := Fintype.card_eq_zero_iff.1 h
        exact fun _ x => isEmptyElim x
      · exact regularAfter_of_card_le_two (h₁₂ h) hm.1

/-- **Proposition 7.7 is false as printed** (Strzalecki, p. 102) for `|X₁| = 1` and `|X₂| = 3`: then
Marginality and Joint Supermodularity hold for every pair of a trivial choice in period 1 and an
arbitrary stochastic choice function in period 2, for example one that violates Regularity. -/
theorem proposition_7_7_printed_false : ∃ ρ : JointSCF (Fin 1) (Fin 3),
    Marginality ρ ∧ JointSupermodularity ρ ∧ ¬ HasDRU ρ := by
  obtain ⟨-, -, -, hu⟩ := example_2_5_instance
  let ρ₁ : SCF (Fin 1) := SCF.mk' (fun A _ => (A.card : ℝ)⁻¹) (fun _ _ _ => by positivity)
    fun A hA => by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hA.card_pos.ne')
  have hmenu : ∀ A : Finset (Fin 1), A.Nonempty → A = {0} := by decide
  have hsnd : ∀ A₁ : Menu (Fin 1), (productSCF ρ₁ decoyChoice).joint.snd A₁ = decoyChoice :=
    fun A₁ => SCF.ext_of_mem fun A₂ x₂ _ => by
      change ∑ x₁ ∈ A₁.1, ρ₁.P A₁.1 x₁ * decoyChoice.P A₂ x₂ = _
      rw [← Finset.sum_mul, ρ₁.sum_eq_one A₁.1 A₁.2, one_mul]
  refine ⟨(productSCF ρ₁ decoyChoice).joint, ⟨(productSCF ρ₁ _).firstMarginality,
    fun A₂ x₂ _ A₁ B₁ => ?_⟩, ?_, ?_⟩
  · exact congrArg (fun ρ : SCF (Fin 3) => ρ.P A₂ x₂) ((hsnd A₁).trans (hsnd B₁).symm)
  · intro A₁ B₁ hA A₂ B₂ _ x₁ hx₁ x₂ _
    rw [hmenu A₁ ⟨x₁, hx₁⟩, hmenu B₁ ⟨x₁, hA hx₁⟩, add_comm]
  · rintro ⟨Ω, m, P, U₁, U₂, h⟩
    exact hu (hsnd ⟨{0}, Finset.singleton_nonempty 0⟩ ▸ (h.snd _).hasRU)

/-- **An instance of Proposition 7.7** with three alternatives in the first period and two in the
second one: the population of Example 7.8. -/
theorem proposition_7_7_instance : ∃ ρ : JointSCF (Fin 3) (Fin 2), Marginality ρ ∧
    JointSupermodularity ρ ∧ HasDRU ρ := by
  obtain ⟨d, h, h1, -, h2, -⟩ := claim_7_2_axioms_instance
  exact ⟨d.joint, h1, h2, h⟩

end Strzalecki.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# History dependence: selection and state dependence

Strzalecki, *Stochastic Choice Theory*, Example 7.1 and the random effects model (pp. 99-101), and
Section 7.4 (pp. 105-107): state-dependent utility and Example 7.17 (random assignment).

* Example 7.1 is verbal; we make it exact with two types whose choices are independent over time
  (`example_7_1_persistent`) and with a habit-forming good (`example_7_1_habit`).
* In the random effects model with persistent `v` and shocks that are independent and identically
  distributed over time, a choice makes the same choice in the next period weakly more likely
  (`claim_7_1_random_effects`).
* Random assignment: if the first alternative is assigned by a lottery that is independent of the
  utilities, then the choices of period 2 depend on it only through state dependence.
-/

namespace Strzalecki.DynamicChoice

open MeasureTheory
open Strzalecki.RandomUtility

universe u v

variable {X₁ : Type u} {X₂ : Type v} {Ω : Type*} [MeasurableSpace Ω]

/-! ### State-dependent utility -/

/-- Every state-dependent random utility without ties defines joint choice probabilities. -/
theorem exists_sdruRep (P : Measure Ω) [IsProbabilityMeasure P] {U₁ : Ω → X₁ → ℝ}
    {U₂ : Ω → X₁ → X₂ → ℝ} (h₁ : Measurable U₁) (h₂ : ∀ x₁, Measurable fun ω => U₂ ω x₁)
    (p₁ : IsProper P U₁) (p₂ : ∀ x₁, IsProper P fun ω => U₂ ω x₁) :
    ∃ ρ : JointSCF X₁ X₂, SDRURep P U₁ U₂ ρ := by
  refine ⟨JointSCF.mk' (fun A₁ A₂ x₁ x₂ =>
      P.real (argmaxEvent U₁ A₁ x₁ ∩ argmaxEvent (fun ω => U₂ ω x₁) A₂ x₂))
    (fun _ _ _ _ _ _ => measureReal_nonneg) (fun A₁ A₂ hA₁ hA₂ => ?_), inferInstance, h₁, h₂,
    fun A₁ A₂ x₁ hx₁ x₂ hx₂ => JointSCF.mk'_apply hx₁ hx₂⟩
  rw [Finset.sum_congr rfl fun x₁ _ => sum_real_inter_argmaxEvent (h₂ x₁) (p₂ x₁)
    (measurableSet_argmaxEvent h₁ A₁ x₁) hA₂]
  exact p₁.sum_real_argmaxEvent h₁ hA₁

/-- Every state-dependent random utility representation can be transported to the universe of
`X₁ × X₂`. -/
theorem SDRURep.hasSDRU {P : Measure Ω} {U₁ : Ω → X₁ → ℝ} {U₂ : Ω → X₁ → X₂ → ℝ}
    {ρ : JointSCF X₁ X₂} (h : SDRURep P U₁ U₂ ρ) : HasSDRU ρ := by
  obtain ⟨hP, h₁, h₂, h⟩ := h
  have hm : Measurable fun ω => (U₁ ω, U₂ ω) := h₁.prodMk (measurable_pi_iff.2 h₂)
  refine ⟨(X₁ → ℝ) × (X₁ → X₂ → ℝ), inferInstance, P.map fun ω => (U₁ ω, U₂ ω), Prod.fst, Prod.snd,
    inferInstance, measurable_fst, fun x₁ => (measurable_pi_apply x₁).comp measurable_snd,
    fun A₁ A₂ x₁ hx₁ x₂ hx₂ => ?_⟩
  have hs : Measurable fun s : (X₁ → ℝ) × (X₁ → X₂ → ℝ) => s.2 x₁ :=
    (measurable_pi_apply x₁).comp measurable_snd
  rw [map_measureReal_apply hm ((measurableSet_argmaxEvent measurable_fst A₁ x₁).inter
    (measurableSet_argmaxEvent hs A₂ x₂))]
  exact h A₁ A₂ x₁ hx₁ x₂ hx₂

/-- **A finite population with state-dependent utilities** defines joint choice probabilities. -/
theorem exists_finite_sdru {ι : Type*} [Fintype ι] {w : ι → ℝ} (h0 : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (u₁ : ι → X₁ → ℕ) (u₂ : ι → X₁ → X₂ → ℕ)
    (hu₁ : ∀ i, Function.Injective (u₁ i)) (hu₂ : ∀ i x₁, Function.Injective (u₂ i x₁)) :
    ∃ ρ : JointSCF X₁ X₂, HasSDRU ρ ∧ ∀ A₁ A₂, ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, ρ.P A₁ A₂ x₁ x₂ =
      ∑ i with (∀ y ∈ A₁, u₁ i y ≤ u₁ i x₁) ∧ ∀ y ∈ A₂, u₂ i x₁ y ≤ u₂ i x₁ x₂, w i := by
  let _ : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have := isProbabilityMeasure_finiteLaw h0 h1
  obtain ⟨ρ, h⟩ := exists_sdruRep (finiteLaw w) (U₁ := fun i x => (u₁ i x : ℝ))
    (U₂ := fun i x₁ x => (u₂ i x₁ x : ℝ)) (fun _ _ => trivial) (fun _ _ _ => trivial)
    (isProper_iff.2 fun x y hxy => Filter.Eventually.of_forall fun i he =>
      hxy (hu₁ i (Nat.cast_injective he)))
    (fun x₁ => isProper_iff.2 fun x y hxy => Filter.Eventually.of_forall fun i he =>
      hxy (hu₂ i x₁ (Nat.cast_injective he)))
  refine ⟨ρ, h.hasSDRU, fun A₁ A₂ x₁ hx₁ x₂ hx₂ => ?_⟩
  rw [h.2.2.2 A₁ A₂ x₁ hx₁ x₂ hx₂, ← finiteLaw_real_setOf h0]
  congr 1
  ext i
  simp only [argmaxEvent, Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.cast_le]

/-- The choice of period 1 has probability `P(N(x₁, A₁))`, for each menu of period 2. -/
theorem SDRURep.sum_second {P : Measure Ω} {U₁ : Ω → X₁ → ℝ} {U₂ : Ω → X₁ → X₂ → ℝ}
    {ρ : JointSCF X₁ X₂} (h : SDRURep P U₁ U₂ ρ) {A₁ : Finset X₁} {x₁ : X₁} (hx₁ : x₁ ∈ A₁)
    (A₂ : Menu X₂) : ∑ x₂ ∈ A₂.1, ρ.P A₁ A₂.1 x₁ x₂ = P.real (argmaxEvent U₁ A₁ x₁) := by
  obtain ⟨hP, -, -, h⟩ := h
  have hle : ∀ y ∈ A₁, P.real (argmaxEvent U₁ A₁ y) ≤ ∑ x₂ ∈ A₂.1, ρ.P A₁ A₂.1 y x₂ := by
    intro y hy
    rw [Finset.sum_congr rfl fun x₂ hx₂ => h A₁ A₂.1 y hy x₂ hx₂]
    refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans
      (measureReal_biUnion_finset_le _ _)
    obtain ⟨z, hz, hmax⟩ := A₂.1.exists_max_image (U₂ ω y) A₂.2
    exact Set.mem_biUnion hz ⟨hω, hmax⟩
  have hone : 1 ≤ ∑ y ∈ A₁, P.real (argmaxEvent U₁ A₁ y) := by
    rw [← probReal_univ (μ := P)]
    refine (measureReal_mono (fun ω _ => ?_) (measure_ne_top _ _)).trans
      (measureReal_biUnion_finset_le _ _)
    obtain ⟨z, hz, hmax⟩ := A₁.exists_max_image (U₁ ω) ⟨x₁, hx₁⟩
    exact Set.mem_biUnion hz hmax
  have hsum := ρ.sum_eq_one A₁ A₂.1 ⟨x₁, hx₁⟩ A₂.2
  exact ((Finset.sum_eq_sum_iff_of_le hle).1
    (le_antisymm (Finset.sum_le_sum hle) (hsum.trans_le hone)) x₁ hx₁).symm

/-- State-dependent dynamic random utility satisfies the first half of Marginality; so it defines
`ρ₁` and `ρ₂`. The second half can fail. -/
theorem HasSDRU.firstMarginality {ρ : JointSCF X₁ X₂} (h : HasSDRU ρ) : FirstMarginality ρ := by
  obtain ⟨Ω, m, P, U₁, U₂, h⟩ := h
  exact fun A₁ x₁ hx₁ A₂ B₂ => (h.sum_second hx₁ A₂).trans (h.sum_second hx₁ B₂).symm

/-- **State-dependent utility in terms of conditional probabilities** (Strzalecki, p. 105):
`ρ₂(x₂, A₂ | x₁, A₁) = P(U₂(x₂; x₁) = max_{y₂ ∈ A₂} U₂(y₂; x₁) | N(x₁, A₁))`. -/
theorem claim_7_4_conditional {P : Measure Ω} {U₁ : Ω → X₁ → ℝ} {U₂ : Ω → X₁ → X₂ → ℝ}
    {d : DynamicSCF X₁ X₂} (h : SDRURep P U₁ U₂ d.joint) {A₁ : Finset X₁} {x₁ : X₁}
    (hx₁ : x₁ ∈ A₁) (hpos : 0 < d.first.P A₁ x₁) {A₂ : Finset X₂} {x₂ : X₂}
    (hx₂ : x₂ ∈ A₂) : (d.second A₁ x₁).P A₂ x₂ =
      (ProbabilityTheory.cond P (argmaxEvent U₁ A₁ x₁)).real
        (argmaxEvent (fun ω => U₂ ω x₁) A₂ x₂) := by
  have h1 := h.2.2.2 A₁ A₂ x₁ hx₁ x₂ hx₂
  have hd : d.first.P A₁ x₁ = P.real (argmaxEvent U₁ A₁ x₁) :=
    (d.sum_joint A₁ ⟨A₂, x₂, hx₂⟩ x₁).symm.trans (h.sum_second hx₁ ⟨A₂, x₂, hx₂⟩)
  rw [d.second_eq_div hpos.ne', h1, hd, measureReal_def (ProbabilityTheory.cond P _),
    ProbabilityTheory.cond_apply (measurableSet_argmaxEvent h.2.1 A₁ x₁), ENNReal.toReal_mul,
    ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

/-! ### Example 7.1 -/

/-- **Example 7.1, selection** (Strzalecki, pp. 99-100), as an exact model. A share `p` of the
population votes for `r = 0` with probability `a` in each period and the others with probability
`b`, independently over time given the type; `d = 1` is the other candidate. The choices have a
dynamic random utility representation, and
`ρ₂(r | r) = (p a² + (1 - p) b²) / (p a + (1 - p) b)` is larger than
`ρ₂(r | d) = (p a (1 - a) + (1 - p) b (1 - b)) / (1 - p a - (1 - p) b)`: this is (7.1), although
nobody's utility depends on past choices. -/
theorem example_7_1_persistent {p a b : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hab : a ≠ b) :
    ∃ d : DynamicSCF (Fin 2) (Fin 2), HasDRU d.joint ∧
      d.first.P {0, 1} 0 = p * a + (1 - p) * b ∧
      (d.second {0, 1} 0).P {0, 1} 0 = (p * a ^ 2 + (1 - p) * b ^ 2) / (p * a + (1 - p) * b) ∧
      (d.second {0, 1} 1).P {0, 1} 0 =
        (p * (a * (1 - a)) + (1 - p) * (b * (1 - b))) / (1 - (p * a + (1 - p) * b)) ∧
      (d.second {0, 1} 1).P {0, 1} 0 < (d.second {0, 1} 0).P {0, 1} 0 := by
  let c : Fin 2 → Fin 2 → ℝ := ![![a, 1 - a], ![b, 1 - b]]
  let w : Fin 2 × Fin 2 × Fin 2 → ℝ := fun t => ![p, 1 - p] t.1 * (c t.1 t.2.1 * c t.1 t.2.2)
  have hc : ∀ i j, 0 ≤ c i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [c] <;> linarith
  have hw0 : ∀ t, 0 ≤ w t := fun t => by
    refine mul_nonneg ?_ (mul_nonneg (hc _ _) (hc _ _))
    obtain ⟨i, j⟩ := t
    fin_cases i <;> simp <;> linarith
  have hw1 : ∑ t, w t = 1 := by
    simp only [w, c, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  let g : Fin 2 → Fin 2 → ℕ := ![![1, 0], ![0, 1]]
  obtain ⟨ρ, hρ, h⟩ := exists_finite_dru hw0 hw1 (fun t => g t.2.1) (fun t => g t.2.2)
    (by decide) (by decide)
  obtain ⟨d, rfl⟩ := hρ.exists_dynamic
  have hJ : ∀ i j, d.joint.P {0, 1} {0, 1} i j =
      p * (c 0 i * c 0 j) + (1 - p) * (c 1 i * c 1 j) := by
    intro i j
    rw [h _ _ _ (by revert i; decide) _ (by revert j; decide)]
    refine (Finset.sum_congr (s₂ := {(0, i, j), (1, i, j)}) (by revert i j; decide)
      fun _ _ => rfl).trans ?_
    rw [Finset.sum_pair (by simp)]
    rfl
  have h0 : d.first.P {0, 1} 0 = p * a + (1 - p) * b := by
    rw [d.first_eq_pair _ _ (a := 0) (b := 1) (by decide), hJ, hJ]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h1 : d.first.P {0, 1} 1 = 1 - (p * a + (1 - p) * b) := by
    rw [d.first_eq_pair _ _ (a := 0) (b := 1) (by decide), hJ, hJ]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hq : 0 < 1 - p := by linarith
  have hm0 : 0 < p * a + (1 - p) * b := by positivity
  have hm1 : 0 < 1 - (p * a + (1 - p) * b) := by
    have : 1 - (p * a + (1 - p) * b) = p * (1 - a) + (1 - p) * (1 - b) := by ring
    rw [this]
    have h2 : 0 < 1 - a := by linarith
    have h3 : 0 < 1 - b := by linarith
    positivity
  have e0 : (d.second {0, 1} 0).P {0, 1} 0 =
      (p * a ^ 2 + (1 - p) * b ^ 2) / (p * a + (1 - p) * b) := by
    rw [d.second_eq_div (by rw [h0]; exact hm0.ne'), h0, hJ]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have e1 : (d.second {0, 1} 1).P {0, 1} 0 =
      (p * (a * (1 - a)) + (1 - p) * (b * (1 - b))) / (1 - (p * a + (1 - p) * b)) := by
    rw [d.second_eq_div (by rw [h1]; exact hm1.ne'), h1, hJ]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨d, hρ, h0, e0, e1, ?_⟩
  rw [e0, e1, div_lt_div_iff₀ hm1 hm0]
  have h4 : 0 < p * (1 - p) * (a - b) ^ 2 :=
    mul_pos (mul_pos hp0 hq) (pow_pos (abs_pos.2 (sub_ne_zero.2 hab)) 2 |>.trans_eq (sq_abs _))
  nlinarith

/-- **Example 7.1, habit formation** (Strzalecki, p. 99), as an exact model. The good `r = 0` is
habit-forming: after `r` the agent chooses `r` with probability `h`, and after `d = 1` with
probability `l < h`. The first choice has probability `m` and is independent of the utilities of
period 2, so it reveals nothing about them; the representation is state-dependent, and (7.1) holds
because of state dependence alone. -/
theorem example_7_1_habit {m l h : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hl : 0 ≤ l) (hlh : l < h)
    (hh : h ≤ 1) : ∃ d : DynamicSCF (Fin 2) (Fin 2), HasSDRU d.joint ∧
      d.first.P {0, 1} 0 = m ∧ (d.second {0, 1} 0).P {0, 1} 0 = h ∧
        (d.second {0, 1} 1).P {0, 1} 0 = l ∧ ¬ HasDRU d.joint := by
  let w : Fin 2 × Fin 2 × Fin 2 → ℝ := fun t =>
    ![m, 1 - m] t.1 * (![h, 1 - h] t.2.1 * ![l, 1 - l] t.2.2)
  have hw0 : ∀ t, 0 ≤ w t := by
    rintro ⟨i, j, k⟩
    refine mul_nonneg ?_ (mul_nonneg ?_ ?_)
    · fin_cases i <;> simp <;> linarith
    · fin_cases j <;> simp <;> linarith
    · fin_cases k <;> simp <;> linarith
  have hw1 : ∑ t, w t = 1 := by
    simp only [w, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  let g : Fin 2 → Fin 2 → ℕ := ![![1, 0], ![0, 1]]
  obtain ⟨ρ, hρ, hr⟩ := exists_finite_sdru hw0 hw1 (fun t => g t.1)
    (fun t x₁ => g (![t.2.1, t.2.2] x₁)) (by decide) (by decide)
  have hρ' := hρ
  obtain ⟨d, rfl⟩ := (claim_7_1_dynamic_scf ρ).2 hρ.firstMarginality
  have j00 : d.joint.P {0, 1} {0, 1} 0 0 = m * h := by
    rw [hr _ _ _ (by decide) _ (by decide)]
    refine (Finset.sum_congr (s₂ := {(0, 0, 0), (0, 0, 1)}) (by decide) fun _ _ => rfl).trans ?_
    rw [Finset.sum_pair (by decide)]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have j01 : d.joint.P {0, 1} {0, 1} 0 1 = m * (1 - h) := by
    rw [hr _ _ _ (by decide) _ (by decide)]
    refine (Finset.sum_congr (s₂ := {(0, 1, 0), (0, 1, 1)}) (by decide) fun _ _ => rfl).trans ?_
    rw [Finset.sum_pair (by decide)]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have j10 : d.joint.P {0, 1} {0, 1} 1 0 = (1 - m) * l := by
    rw [hr _ _ _ (by decide) _ (by decide)]
    refine (Finset.sum_congr (s₂ := {(1, 0, 0), (1, 1, 0)}) (by decide) fun _ _ => rfl).trans ?_
    rw [Finset.sum_pair (by decide)]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have j11 : d.joint.P {0, 1} {0, 1} 1 1 = (1 - m) * (1 - l) := by
    rw [hr _ _ _ (by decide) _ (by decide)]
    refine (Finset.sum_congr (s₂ := {(1, 0, 1), (1, 1, 1)}) (by decide) fun _ _ => rfl).trans ?_
    rw [Finset.sum_pair (by decide)]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have s00 : d.joint.P {0} {0, 1} 0 0 = h := by
    rw [hr _ _ _ (by decide) _ (by decide)]
    refine (Finset.sum_congr (s₂ := {(0, 0, 0), (0, 0, 1), (1, 0, 0), (1, 0, 1)}) (by decide)
      fun _ _ => rfl).trans ?_
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have f0 : d.first.P {0, 1} 0 = m := by
    rw [d.first_eq_pair _ _ (a := 0) (b := 1) (by decide), j00, j01]
    ring
  have f1 : d.first.P {0, 1} 1 = 1 - m := by
    rw [d.first_eq_pair _ _ (a := 0) (b := 1) (by decide), j10, j11]
    ring
  have hm1' : (1 - m) ≠ 0 := by linarith
  refine ⟨d, hρ', f0, ?_, ?_, fun hd => ?_⟩
  · rw [d.second_eq_div (by rw [f0]; exact hm0.ne'), f0, j00, mul_div_cancel_left₀ _ hm0.ne']
  · rw [d.second_eq_div (by rw [f1]; exact hm1'), f1, j10, mul_div_cancel_left₀ _ hm1']
  · have h2 := (claim_7_2_marginality hd).2 {0, 1} 0 (by decide)
      ⟨{0, 1}, Finset.insert_nonempty _ _⟩ ⟨{0}, Finset.singleton_nonempty _⟩
    simp only [Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide), Finset.sum_singleton] at h2
    rw [j00, j10, s00] at h2
    nlinarith

/-! ### The random effects model -/

/-- For `f` with values in `[0, 1]`: `(∫ f)² ≤ ∫ f²`. -/
theorem sq_integral_le {V : Type*} [MeasurableSpace V] {μ : Measure V} [IsProbabilityMeasure μ]
    {f : V → ℝ} (hf : Measurable f) (h0 : ∀ v, 0 ≤ f v) (h1 : ∀ v, f v ≤ 1) :
    (∫ v, f v ∂μ) ^ 2 ≤ ∫ v, f v ^ 2 ∂μ := by
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 v)]
      exact h1 v)
  have hi2 : Integrable (fun v => f v ^ 2) μ :=
    Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (h0 v) (h1 v))
  let c := ∫ v, f v ∂μ
  have h2 : 0 ≤ ∫ v, (f v - c) ^ 2 ∂μ := integral_nonneg fun v => sq_nonneg _
  have h3 : ∫ v, (f v - c) ^ 2 ∂μ = ∫ v, f v ^ 2 ∂μ - c ^ 2 := by
    have h4 : (fun v => (f v - c) ^ 2) = fun v => f v ^ 2 - (2 * c * f v - c ^ 2) := by
      funext v
      ring
    have h5 : Integrable (fun v => 2 * c * f v - c ^ 2) μ :=
      (hi.const_mul _).sub (integrable_const _)
    rw [h4, integral_sub hi2 h5,
      integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    change _ - (2 * c * c - c ^ 2) = _
    ring
  change c ^ 2 ≤ _
  linarith

/-- **The random effects model** (Strzalecki, p. 101): `U_t(x) = v(x) + ε_t(x)`, where the type `v`
has the distribution `μ` and is the same in both periods, and `ε₁`, `ε₂` are independent draws from
`ν`, independent of `v`. If the utilities have no ties, this defines joint choice probabilities with
a dynamic random utility representation. -/
theorem claim_7_1_random_effects_dru {X : Type u} (μ ν : Measure (X → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hp : IsProper (μ.prod ν) fun s x => s.1 x + s.2 x) :
    ∃ ρ : JointSCF X X, DRURep (μ.prod (ν.prod ν)) (fun s x => s.1 x + s.2.1 x)
      (fun s x => s.1 x + s.2.2 x) ρ := by
  have q₁ : MeasurePreserving (fun s : (X → ℝ) × (X → ℝ) × (X → ℝ) => (s.1, s.2.1))
      (μ.prod (ν.prod ν)) (μ.prod ν) :=
    (MeasurePreserving.id μ).prod (measurePreserving_fst (μ := ν) (ν := ν))
  have q₂ : MeasurePreserving (fun s : (X → ℝ) × (X → ℝ) × (X → ℝ) => (s.1, s.2.2))
      (μ.prod (ν.prod ν)) (μ.prod ν) :=
    (MeasurePreserving.id μ).prod (measurePreserving_snd (μ := ν) (ν := ν))
  have hm : Measurable fun s : (X → ℝ) × (X → ℝ) => fun x => s.1 x + s.2 x :=
    measurable_pi_iff.2 fun x => ((measurable_pi_apply x).comp measurable_fst).add
      ((measurable_pi_apply x).comp measurable_snd)
  exact exists_druRep _ (hm.comp q₁.measurable) (hm.comp q₂.measurable)
    (fun A hA => q₁.quasiMeasurePreserving.ae (hp A hA))
    fun A hA => q₂.quasiMeasurePreserving.ae (hp A hA)

/-- **Persistent types make choices persistent** (Strzalecki, pp. 100-101): in the random effects
model the probability of choosing `x` from `A` in both periods is at least `ρ₁(x, A)²`; so
`ρ₂(x, A | x, A) ≥ ρ₁(x, A)`. -/
theorem claim_7_1_random_effects {X : Type u} [Countable X] {μ ν : Measure (X → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ρ : JointSCF X X}
    (h : DRURep (μ.prod (ν.prod ν)) (fun s x => s.1 x + s.2.1 x) (fun s x => s.1 x + s.2.2 x) ρ)
    {A : Finset X} {x : X} (hx : x ∈ A) :
    (ρ.fst ⟨A, x, hx⟩).P A x ^ 2 ≤ ρ.P A A x x := by
  let S : Set ((X → ℝ) × (X → ℝ)) := {s | ∀ y ∈ A, s.1 y + s.2 y ≤ s.1 x + s.2 x}
  have hm : Measurable fun s : (X → ℝ) × (X → ℝ) => fun x => s.1 x + s.2 x :=
    measurable_pi_iff.2 fun x => ((measurable_pi_apply x).comp measurable_fst).add
      ((measurable_pi_apply x).comp measurable_snd)
  have hS : MeasurableSet S := measurableSet_argmaxEvent hm A x
  let f : (X → ℝ) → ℝ := fun v => (ν (Prod.mk v ⁻¹' S)).toReal
  have hf : Measurable f := (measurable_measure_prodMk_left hS).ennreal_toReal
  have hf0 : ∀ v, 0 ≤ f v := fun v => ENNReal.toReal_nonneg
  have hf1 : ∀ v, f v ≤ 1 := fun v => measureReal_le_one
  have hE₁ : MeasurableSet {s : (X → ℝ) × (X → ℝ) × (X → ℝ) | (s.1, s.2.1) ∈ S} :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hS
  have hE₂ : MeasurableSet {s : (X → ℝ) × (X → ℝ) × (X → ℝ) | (s.1, s.2.2) ∈ S} :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hS
  have e1 : (ρ.fst ⟨A, x, hx⟩).P A x = ∫ v, f v ∂μ := by
    rw [(h.fst _).prob_eq A x hx]
    change (μ.prod (ν.prod ν)).real {s | (s.1, s.2.1) ∈ S} = _
    rw [measureReal_def, Measure.prod_apply hE₁, integral_toReal
      (measurable_measure_prodMk_left hS).aemeasurable
      (Filter.Eventually.of_forall fun v => measure_lt_top _ _)]
    congr 1
    refine lintegral_congr fun v => ?_
    have h1 : Prod.mk v ⁻¹' {s : (X → ℝ) × (X → ℝ) × (X → ℝ) | (s.1, s.2.1) ∈ S} =
        (Prod.mk v ⁻¹' S) ×ˢ Set.univ := by
      ext s
      simp
    rw [h1, Measure.prod_prod, measure_univ, mul_one]
  have e2 : ρ.P A A x x = ∫ v, f v ^ 2 ∂μ := by
    rw [h.prob_eq A A x hx x hx]
    change (μ.prod (ν.prod ν)).real ({s | (s.1, s.2.1) ∈ S} ∩ {s | (s.1, s.2.2) ∈ S}) = _
    have h2 : ∀ v, f v ^ 2 = (ν (Prod.mk v ⁻¹' S) * ν (Prod.mk v ⁻¹' S)).toReal := fun v => by
      rw [ENNReal.toReal_mul, sq]
    have h3 : Measurable fun v => ν (Prod.mk v ⁻¹' S) * ν (Prod.mk v ⁻¹' S) :=
      (measurable_measure_prodMk_left hS).mul (measurable_measure_prodMk_left hS)
    simp only [h2]
    rw [measureReal_def, Measure.prod_apply (hE₁.inter hE₂), integral_toReal h3.aemeasurable
      (Filter.Eventually.of_forall fun v =>
        ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _))]
    congr 1
    refine lintegral_congr fun v => ?_
    rw [← Measure.prod_prod]
    congr 1
  rw [e1, e2]
  exact sq_integral_le hf hf0 hf1

/-- **Independent choices do not make the utilities independent** (Strzalecki, p. 102): "`U_t` is
independent over time" implies that the joint choice probabilities are the product of the marginals
(`claim_7_1_independent`), but the book's "equivalently" holds only for some representation
(`claim_7_1_independent_iff`). Here `U₁ = U₂` is `(1, 0)` or `(2, 0)` with equal probability: the
choices are constant, and so independent, but the utilities are not independent. -/
theorem claim_7_1_independence_converse_false : ∃ (P : Measure (Fin 2)) (U : Fin 2 → Fin 2 → ℝ)
    (d : DynamicSCF (Fin 2) (Fin 2)), DRURep P U U d.joint ∧
      (∃ ρ : SCF (Fin 2), d.joint = (productSCF ρ ρ).joint) ∧
        ¬ ProbabilityTheory.IndepFun U U P := by
  let P : Measure (Fin 2) := finiteLaw fun _ => 1 / 2
  have hP : IsProbabilityMeasure P :=
    isProbabilityMeasure_finiteLaw (fun _ => by norm_num) (by norm_num)
  let U : Fin 2 → Fin 2 → ℝ := fun i x => if x = 0 then (i.1 : ℝ) + 1 else 0
  have hpos : ∀ i : Fin 2, (0 : ℝ) < (i.1 : ℝ) + 1 := fun i => by positivity
  have hU : Measurable U := measurable_of_countable U
  have hp : IsProper P U := isProper_iff.2 fun x y hxy => Filter.Eventually.of_forall fun i => by
    have := hpos i
    fin_cases x <;> fin_cases y <;> simp [U] at hxy ⊢ <;> linarith
  obtain ⟨ρ, hr⟩ := exists_druRep P hU hU hp hp
  obtain ⟨d, rfl⟩ := hr.hasDRU.exists_dynamic
  refine ⟨P, U, d, hr, ⟨d.first, JointSCF.ext_of_mem fun A₁ A₂ x₁ hx₁ x₂ hx₂ => ?_⟩, fun hi => ?_⟩
  · have hc : ∀ (A : Finset (Fin 2)) (x : Fin 2), argmaxEvent U A x = Set.univ ∨
        argmaxEvent U A x = ∅ := by
      intro A x
      have h1 : ∀ i, i ∈ argmaxEvent U A x ↔ (0 ∈ A → x = 0) := by
        intro i
        have := hpos i
        constructor
        · intro h h0
          by_contra hx
          have h2 := h 0 h0
          simp only [U, ite_true, hx, ite_false] at h2
          linarith
        · intro h y hy
          by_cases hy0 : y = 0
          · rw [hy0, h (hy0 ▸ hy)]
          · simp only [U, hy0, ite_false]
            split_ifs
            · exact this.le
            · exact le_rfl
      by_cases h : 0 ∈ A → x = 0
      · exact Or.inl (Set.eq_univ_of_forall fun i => (h1 i).2 h)
      · exact Or.inr (Set.eq_empty_of_forall_notMem fun i hi => h ((h1 i).1 hi))
    change d.joint.P A₁ A₂ x₁ x₂ = d.first.P A₁ x₁ * d.first.P A₂ x₂
    rw [hr.prob_eq A₁ A₂ x₁ hx₁ x₂ hx₂, hr.first.prob_eq A₁ x₁ hx₁, hr.first.prob_eq A₂ x₂ hx₂]
    rcases hc A₁ x₁ with h | h <;> rcases hc A₂ x₂ with h' | h' <;> simp [h, h']
  · have hS : MeasurableSet {u : Fin 2 → ℝ | u 0 ≤ 1} :=
      measurableSet_le (measurable_pi_apply 0) measurable_const
    have h1 := congrArg ENNReal.toReal (hi.measure_inter_preimage_eq_mul _ _ hS hS)
    have h2 : U ⁻¹' {u | u 0 ≤ 1} = {i | i = 0} := by
      ext i
      fin_cases i <;> simp [U]
    have h3 : (P {i | i = 0}).toReal = 1 / 2 := by
      have h4 : P.real {i | i = 0} = 1 / 2 := by
        rw [finiteLaw_real_setOf (fun _ => by norm_num), Finset.filter_eq',
          ite_eq_left (Finset.mem_univ 0), Finset.sum_singleton]
      exact h4
    rw [h2, Set.inter_self, ENNReal.toReal_mul, h3] at h1
    norm_num at h1

/-- **Serial correlation** (Strzalecki, p. 101): written as `U_t = v + ε'_t` with a deterministic
`v`, the shocks `ε'_t = ṽ - v + ε_t` of the random effects model are correlated over time: their
covariance is the variance of the persistent utility `ṽ`. -/
theorem claim_7_1_serial_correlation {P : Measure Ω} [IsProbabilityMeasure P] {V ε₁ ε₂ : Ω → ℝ}
    (hV : MemLp V 2 P) (h₁ : MemLp ε₁ 2 P) (h₂ : MemLp ε₂ 2 P)
    (i₁ : ProbabilityTheory.IndepFun V ε₁ P) (i₂ : ProbabilityTheory.IndepFun V ε₂ P)
    (i₁₂ : ProbabilityTheory.IndepFun ε₁ ε₂ P) (v : ℝ) :
    ProbabilityTheory.covariance (fun ω => V ω - v + ε₁ ω) (fun ω => V ω - v + ε₂ ω) P =
      ProbabilityTheory.variance V P := by
  have hc : ∀ {f g : Ω → ℝ}, MemLp f 2 P → MemLp g 2 P →
      ProbabilityTheory.covariance (fun ω => f ω - v + g ω) (fun ω => V ω - v + ε₂ ω) P =
        ProbabilityTheory.covariance (f + g) (V + ε₂) P := by
    intro f g hf hg
    have e1 : (fun ω => f ω - v + g ω) = fun ω => (f + g) ω + (-v) := by
      funext ω; simp only [Pi.add_apply]; ring
    have e2 : (fun ω => V ω - v + ε₂ ω) = fun ω => (V + ε₂) ω + (-v) := by
      funext ω; simp only [Pi.add_apply]; ring
    rw [e1, e2, ProbabilityTheory.covariance_add_const_left ((hf.add hg).integrable one_le_two),
      ProbabilityTheory.covariance_add_const_right ((hV.add h₂).integrable one_le_two)]
  rw [hc hV h₁, ProbabilityTheory.covariance_add_left hV h₁ (hV.add h₂),
    ProbabilityTheory.covariance_add_right hV hV h₂,
    ProbabilityTheory.covariance_add_right h₁ hV h₂,
    ProbabilityTheory.covariance_self hV.aestronglyMeasurable.aemeasurable,
    i₂.covariance_eq_zero hV h₂, i₁.symm.covariance_eq_zero h₁ hV, i₁₂.covariance_eq_zero h₁ h₂]
  ring

/-! ### Example 7.17: random assignment -/

/-- **Random assignment removes selection** (Strzalecki, pp. 100, 107; Example 7.17). If the first
alternative `Z` is assigned by a lottery that is independent of the utilities, then the choices of
those who are assigned `x₁` are the choices of the whole population with the utility `U₂(·; x₁)`. -/
theorem example_7_17_assignment [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → X₁} {U₂ : Ω → X₁ → X₂ → ℝ} (hZ : Measurable Z)
    (hi : ProbabilityTheory.IndepFun Z U₂ P) {x₁ : X₁} (hpos : P {ω | Z ω = x₁} ≠ 0)
    (A₂ : Finset X₂) (x₂ : X₂) :
    (ProbabilityTheory.cond P {ω | Z ω = x₁}).real (argmaxEvent (fun ω => U₂ ω x₁) A₂ x₂) =
      P.real (argmaxEvent (fun ω => U₂ ω x₁) A₂ x₂) := by
  have hm : Measurable fun u : X₁ → X₂ → ℝ => u x₁ := measurable_pi_apply x₁
  have h1 := hi.measure_inter_preimage_eq_mul {x₁} ((fun u => u x₁) ⁻¹' utilityEvent A₂ x₂)
    (measurableSet_singleton x₁) (hm (measurableSet_utilityEvent A₂ x₂))
  have h2 : P ({ω | Z ω = x₁} ∩ argmaxEvent (fun ω => U₂ ω x₁) A₂ x₂) =
      P {ω | Z ω = x₁} * P (argmaxEvent (fun ω => U₂ ω x₁) A₂ x₂) := h1
  have h3 : MeasurableSet {ω | Z ω = x₁} := hZ (measurableSet_singleton x₁)
  rw [measureReal_def, ProbabilityTheory.cond_apply h3, h2,
    ← mul_assoc, ENNReal.inv_mul_cancel hpos (measure_ne_top _ _), one_mul]
  rfl

/-- **After random assignment, history dependence proves state dependence** (Strzalecki, p. 107,
Example 7.17): if the choices differ between those assigned `x` and those assigned `y`, then the
utility of period 2 depends on the first alternative. So without state dependence the history
dependence disappears (p. 100). -/
theorem example_7_17 [MeasurableSpace X₁] [MeasurableSingletonClass X₁] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → X₁} {U₂ : Ω → X₁ → X₂ → ℝ} (hZ : Measurable Z)
    (hi : ProbabilityTheory.IndepFun Z U₂ P) {x y : X₁} (hx : P {ω | Z ω = x} ≠ 0)
    (hy : P {ω | Z ω = y} ≠ 0) {A₂ : Finset X₂} {x₂ : X₂}
    (h : (ProbabilityTheory.cond P {ω | Z ω = x}).real (argmaxEvent (fun ω => U₂ ω x) A₂ x₂) ≠
      (ProbabilityTheory.cond P {ω | Z ω = y}).real (argmaxEvent (fun ω => U₂ ω y) A₂ x₂)) :
    ¬ ∀ᵐ ω ∂P, U₂ ω x = U₂ ω y := by
  intro he
  refine h ?_
  rw [example_7_17_assignment hZ hi hx, example_7_17_assignment hZ hi hy]
  refine measureReal_congr ?_
  filter_upwards [he] with ω hω
  exact propext (by simp only [argmaxEvent, Set.mem_ofPred_eq, hω])

/-- **An instance of Example 7.17**: one of two drugs is assigned with equal probability, and
everybody continues with the drug assigned. The hypotheses hold, and the choice of drug `0` has
probability one after `0` and zero after `1`. -/
theorem example_7_17_instance : ∃ (P : Measure (Fin 2)) (_ : IsProbabilityMeasure P)
    (Z : Fin 2 → Fin 2) (U₂ : Fin 2 → Fin 2 → Fin 2 → ℝ), Measurable Z ∧
      ProbabilityTheory.IndepFun Z U₂ P ∧ (∀ x, P {ω | Z ω = x} ≠ 0) ∧
      (ProbabilityTheory.cond P {ω | Z ω = 0}).real (argmaxEvent (fun ω => U₂ ω 0) {0, 1} 0) = 1 ∧
      (ProbabilityTheory.cond P {ω | Z ω = 1}).real
        (argmaxEvent (fun ω => U₂ ω 1) {0, 1} 0) = 0 := by
  let P : Measure (Fin 2) := finiteLaw fun _ => 1 / 2
  have hP : IsProbabilityMeasure P :=
    isProbabilityMeasure_finiteLaw (fun _ => by norm_num) (by norm_num)
  let U : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ x₁ y => if y = x₁ then 1 else 0
  have hi : ProbabilityTheory.IndepFun (fun ω : Fin 2 => ω) U P :=
    ProbabilityTheory.indepFun_const_right (fun ω : Fin 2 => ω) fun x₁ y => if y = x₁ then 1 else 0
  have hpos : ∀ x : Fin 2, P {ω | ω = x} ≠ 0 := by
    intro x h
    have h1 : P.real {ω | ω = x} = 1 / 2 := by
      rw [finiteLaw_real_setOf (fun _ => by norm_num)]
      fin_cases x <;> simp [Finset.filter_eq']
    rw [measureReal_def, h] at h1
    norm_num at h1
  have hid : Measurable fun ω : Fin 2 => ω := measurable_id
  refine ⟨P, hP, fun ω => ω, U, hid, hi, hpos, ?_, ?_⟩
  · rw [example_7_17_assignment hid hi (hpos 0)]
    have : argmaxEvent (fun ω => U ω 0) {0, 1} 0 = Set.univ := by
      ext ω
      simp [argmaxEvent, U]
    rw [this, probReal_univ]
  · rw [example_7_17_assignment hid hi (hpos 1)]
    have : argmaxEvent (fun ω => U ω 1) {0, 1} 0 = ∅ := by
      ext ω
      simp [argmaxEvent, U]
    rw [this, measureReal_empty]

/-- **Choices from one tree do not separate selection from habit** (Strzalecki, p. 107, Example
7.17, the left panel of Figure 7.3): every distribution `q` of the choices from `{x, y}` in both
periods is generated by a dynamic random utility, and also by a state-dependent utility `U₂` that is
independent of the utility `U₁` of the first choice, so that there is no selection. -/
theorem example_7_17_not_identified {q : Fin 2 → Fin 2 → ℝ} (h0 : ∀ i j, 0 ≤ q i j)
    (h1 : ∑ i, ∑ j, q i j = 1) :
    (∃ ρ : JointSCF (Fin 2) (Fin 2), HasDRU ρ ∧ ∀ i j, ρ.P {0, 1} {0, 1} i j = q i j) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U₁ : Ω → Fin 2 → ℝ)
        (U₂ : Ω → Fin 2 → Fin 2 → ℝ) (ρ : JointSCF (Fin 2) (Fin 2)), SDRURep P U₁ U₂ ρ ∧
          ProbabilityTheory.IndepFun U₁ U₂ P ∧ ∀ i j, ρ.P {0, 1} {0, 1} i j = q i j := by
  let g : Fin 2 → Fin 2 → ℕ := ![![1, 0], ![0, 1]]
  have hmem : ∀ i : Fin 2, i ∈ ({0, 1} : Finset (Fin 2)) := by decide
  have hg : ∀ i j : Fin 2, (∀ y ∈ ({0, 1} : Finset (Fin 2)), g i y ≤ g i j) ↔ i = j := by decide
  have hgi : ∀ i, Function.Injective (g i) := by decide
  constructor
  · obtain ⟨ρ, hρ, h⟩ := exists_finite_dru (w := fun t : Fin 2 × Fin 2 => q t.1 t.2)
      (fun t => h0 _ _) (by rw [Fintype.sum_prod_type]; exact h1) (fun t => g t.1) (fun t => g t.2)
      (fun t => hgi _) (fun t => hgi _)
    refine ⟨ρ, hρ, fun i j => ?_⟩
    rw [h _ _ i (hmem i) j (hmem j)]
    refine (Finset.sum_congr (s₂ := {(i, j)}) (by revert i j; decide) fun _ _ => rfl).trans ?_
    rw [Finset.sum_singleton]
  · let m : Fin 2 → ℝ := fun i => ∑ j, q i j
    have hm0 : ∀ i, 0 ≤ m i := fun i => Finset.sum_nonneg fun j _ => h0 i j
    let c : Fin 2 → Fin 2 → ℝ := fun i j => if m i = 0 then 1 / 2 else q i j / m i
    have hc0 : ∀ i j, 0 ≤ c i j := fun i j => by
      simp only [c]
      split_ifs
      · norm_num
      · exact div_nonneg (h0 i j) (hm0 i)
    have hc1 : ∀ i, ∑ j, c i j = 1 := fun i => by
      by_cases hi : m i = 0
      · simp [c, hi]
      · simp only [c, hi, ite_false]
        rw [← Finset.sum_div]
        exact div_self hi
    have hmc : ∀ i j, m i * c i j = q i j := fun i j => by
      by_cases hi : m i = 0
      · rw [hi, zero_mul]
        exact ((Finset.sum_eq_zero_iff_of_nonneg fun y _ => h0 i y).1 hi j (Finset.mem_univ j)).symm
      · simp only [c, hi, ite_false]
        exact mul_div_cancel₀ _ hi
    have := isProbabilityMeasure_finiteLaw hm0 h1
    let w : Fin 2 × Fin 2 → ℝ := fun t => c 0 t.1 * c 1 t.2
    have hw0 : ∀ t, 0 ≤ w t := fun t => mul_nonneg (hc0 _ _) (hc0 _ _)
    have hw1 : ∑ t, w t = 1 := by
      simp only [w, Fintype.sum_prod_type, ← Finset.mul_sum, hc1, mul_one]
    have := isProbabilityMeasure_finiteLaw hw0 hw1
    let Q := (finiteLaw m).prod (finiteLaw w)
    let U₁ : Fin 2 × Fin 2 × Fin 2 → Fin 2 → ℝ := fun s x => g s.1 x
    let U₂ : Fin 2 × Fin 2 × Fin 2 → Fin 2 → Fin 2 → ℝ := fun s x₁ x => g (![s.2.1, s.2.2] x₁) x
    have hprop : ∀ (f : Fin 2 × Fin 2 × Fin 2 → Fin 2), IsProper Q fun s x => (g (f s) x : ℝ) :=
      fun f => isProper_iff.2 fun x y hxy => Filter.Eventually.of_forall fun s he =>
        hxy (hgi _ (Nat.cast_injective he))
    obtain ⟨ρ, hρ⟩ := exists_sdruRep Q (U₁ := U₁) (U₂ := U₂) (measurable_of_countable _)
      (fun _ => measurable_of_countable _) (hprop _) (fun x₁ => hprop _)
    have h3 := hc1 0
    have h4 := hc1 1
    rw [Fin.sum_univ_two] at h3 h4
    have hpair : ∀ a b : Fin 2 × Fin 2, a ≠ b →
        ∑ t ∈ {a, b}, w t = c 0 a.1 * c 1 a.2 + c 0 b.1 * c 1 b.2 := fun a b hab =>
      Finset.sum_pair hab
    have hmarg : ∀ i j : Fin 2, ∑ t : Fin 2 × Fin 2 with ![t.1, t.2] i = j, w t = c i j := by
      rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · refine ((Finset.sum_congr (s₂ := {(0, 0), (0, 1)}) (by decide) fun _ _ => rfl).trans
          (hpair _ _ (by decide))).trans ?_
        linear_combination c 0 0 * h4
      · refine ((Finset.sum_congr (s₂ := {(1, 0), (1, 1)}) (by decide) fun _ _ => rfl).trans
          (hpair _ _ (by decide))).trans ?_
        linear_combination c 0 1 * h4
      · refine ((Finset.sum_congr (s₂ := {(0, 0), (1, 0)}) (by decide) fun _ _ => rfl).trans
          (hpair _ _ (by decide))).trans ?_
        linear_combination c 1 0 * h3
      · refine ((Finset.sum_congr (s₂ := {(0, 1), (1, 1)}) (by decide) fun _ _ => rfl).trans
          (hpair _ _ (by decide))).trans ?_
        linear_combination c 1 1 * h3
    refine ⟨_, _, Q, U₁, U₂, ρ, hρ, ?_, fun i j => ?_⟩
    · exact ProbabilityTheory.indepFun_prod (X := fun (s : Fin 2) (x : Fin 2) => (g s x : ℝ))
        (Y := fun (s : Fin 2 × Fin 2) (x₁ x : Fin 2) => (g (![s.1, s.2] x₁) x : ℝ))
        (measurable_of_countable _) (measurable_of_countable _)
    · rw [hρ.2.2.2 _ _ i (hmem i) j (hmem j)]
      have h2 : argmaxEvent U₁ {0, 1} i ∩ argmaxEvent (fun ω => U₂ ω i) {0, 1} j =
          {s | s = i} ×ˢ {s | ![s.1, s.2] i = j} := by
        ext s
        simp only [argmaxEvent, U₁, U₂, Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.cast_le, hg,
          Set.mem_prod]
      rw [h2, measureReal_prod_prod, finiteLaw_real_setOf hm0, finiteLaw_real_setOf hw0,
        Finset.filter_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i), Finset.sum_singleton,
        ← hmc i j]
      exact congrArg _ (hmarg i j)

end Strzalecki.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Marginality and the dynamic Block-Marschak axiom are not sufficient

Strzalecki, *Stochastic Choice Theory*, Section 7.2 (p. 102): with more than three alternatives in
each period there are joint choice probabilities with a state-dependent random utility
representation that satisfy Marginality and the dynamic Block-Marschak axiom, but have no
(state-independent) dynamic random utility representation. The book refers to Example 2 of Chambers,
Masatlioglu and Turansick without details. The example here, with four alternatives in each period
and two equally likely types, is our own.

* Type 0 has `1 ≻ 0 ≻ 3 ≻ 2` in period 1; in period 2 it has `1 ≻ 0 ≻ 2 ≻ 3` after a choice of `0`
  or `1`, and `1 ≻ 0 ≻ 3 ≻ 2` after a choice of `2` or `3`.
* Type 1 is obtained from type 0 by exchanging `0` with `1` and `2` with `3`.
-/

namespace Strzalecki.DynamicChoice

open MeasureTheory
open Strzalecki.RandomUtility

/-- The utilities of period 1 in the example with four alternatives. -/
def fourFirst : Fin 2 → Fin 4 → ℕ := ![![2, 3, 0, 1], ![3, 2, 1, 0]]

/-- The state-dependent utilities of period 2 in the example with four alternatives. -/
def fourSecond : Fin 2 → Fin 4 → Fin 4 → ℕ :=
  ![![![2, 3, 1, 0], ![2, 3, 1, 0], ![2, 3, 0, 1], ![2, 3, 0, 1]],
    ![![3, 2, 0, 1], ![3, 2, 0, 1], ![3, 2, 1, 0], ![3, 2, 1, 0]]]

/-- The number of types that choose `x₁` from `A₁` and then `x₂` from `A₂`. -/
def fourCount (A₁ A₂ : Finset (Fin 4)) (x₁ x₂ : Fin 4) : ℕ :=
  (Finset.univ.filter fun i => (∀ y ∈ A₁, fourFirst i y ≤ fourFirst i x₁) ∧
    ∀ y ∈ A₂, fourSecond i x₁ y ≤ fourSecond i x₁ x₂).card

/-- The number of types that choose `x₁` does not depend on the later menu. -/
theorem fourCount_first : ∀ A₂ : Finset (Fin 4), A₂.Nonempty → ∀ A₁, ∀ x₁ ∈ A₁,
    ∑ x₂ ∈ A₂, fourCount A₁ A₂ x₁ x₂ = fourCount A₁ {0} x₁ 0 := by
  decide +kernel

/-- The number of types that choose `x₂` in period 2 does not depend on the first menu. -/
theorem fourCount_second : ∀ A₁ : Finset (Fin 4), A₁.Nonempty → ∀ A₂, ∀ x₂ ∈ A₂,
    ∑ x₁ ∈ A₁, fourCount A₁ A₂ x₁ x₂ = fourCount {0} A₂ 0 x₂ := by
  decide +kernel

/-- If `d` is never chosen from `{c, d}` after `b` from `{a, b}`, then almost surely it is not true
that `b` is at least as good as `a` and `d` at least as good as `c`. -/
theorem DRURep.ae_not_of_eq_zero {X₁ X₂ Ω : Type*} [DecidableEq X₁] [DecidableEq X₂]
    [MeasurableSpace Ω] {P : Measure Ω} {U₁ : Ω → X₁ → ℝ} {U₂ : Ω → X₂ → ℝ} {ρ : JointSCF X₁ X₂}
    (h : DRURep P U₁ U₂ ρ) {a b : X₁} {c d : X₂} (h0 : ρ.P {a, b} {c, d} b d = 0) :
    ∀ᵐ ω ∂P, ¬ (U₁ ω a ≤ U₁ ω b ∧ U₂ ω c ≤ U₂ ω d) := by
  have := h.isProb
  rw [h.prob_eq _ _ b (by simp) d (by simp), measureReal_eq_zero_iff] at h0
  have h1 : ∀ᵐ ω ∂P, ω ∉ argmaxEvent U₁ {a, b} b ∩ argmaxEvent U₂ {c, d} d :=
    measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [h1] with ω hω hle
  refine hω ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hle.1
    · rw [Finset.mem_singleton.1 hy]
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hle.2
    · rw [Finset.mem_singleton.1 hy]

/-- **With four alternatives in each period, Marginality and the dynamic Block-Marschak axiom do not
imply dynamic random utility** (Strzalecki, p. 102), not even together with a state-dependent
representation. Joint Supermodularity holds as well. -/
theorem claim_7_2_four_by_four : ∃ ρ : JointSCF (Fin 4) (Fin 4), HasSDRU ρ ∧ Marginality ρ ∧
    JointBlockMarschak ρ ∧ JointSupermodularity ρ ∧ ¬ HasDRU ρ := by
  obtain ⟨ρ, hs, h⟩ := exists_finite_sdru (ι := Fin 2) (w := fun _ => 1 / 2)
    (fun _ => by norm_num) (by norm_num) fourFirst fourSecond (by decide) (by decide)
  have hc : ∀ A₁ A₂, ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂,
      ρ.P A₁ A₂ x₁ x₂ = fourCount A₁ A₂ x₁ x₂ * (1 / 2) := by
    intro A₁ A₂ x₁ hx₁ x₂ hx₂
    rw [h A₁ A₂ x₁ hx₁ x₂ hx₂, Finset.sum_const, nsmul_eq_mul, fourCount]
    congr
  have hb := claim_7_2_joint_blockMarschak hs
  refine ⟨ρ, hs, ⟨fun A₁ x₁ hx₁ A₂ B₂ => ?_, fun A₂ x₂ hx₂ A₁ B₁ => ?_⟩, hb,
    claim_7_2_blockMarschak_supermodular hb, ?_⟩
  · have key : ∀ C : Menu (Fin 4), ∑ x₂ ∈ C.1, ρ.P A₁ C.1 x₁ x₂ =
        fourCount A₁ {0} x₁ 0 * (1 / 2) := fun C => by
      rw [Finset.sum_congr rfl fun x₂ hx₂ => hc A₁ C.1 x₁ hx₁ x₂ hx₂, ← Finset.sum_mul,
        ← Nat.cast_sum, fourCount_first C.1 C.2 A₁ x₁ hx₁]
    exact (key A₂).trans (key B₂).symm
  · have key : ∀ C : Menu (Fin 4), ∑ x₁ ∈ C.1, ρ.P C.1 A₂ x₁ x₂ =
        fourCount {0} A₂ 0 x₂ * (1 / 2) := fun C => by
      rw [Finset.sum_congr rfl fun x₁ hx₁ => hc C.1 A₂ x₁ hx₁ x₂ hx₂, ← Finset.sum_mul,
        ← Nat.cast_sum, fourCount_second C.1 C.2 A₂ x₂ hx₂]
    exact (key A₁).trans (key B₁).symm
  · rintro ⟨Ω, m, P, U₁, U₂, hr⟩
    have := hr.isProb
    have z : ∀ a b c d : Fin 4, fourCount {a, b} {c, d} b d = 0 →
        ∀ᵐ ω ∂P, ¬ (U₁ ω a ≤ U₁ ω b ∧ U₂ ω c ≤ U₂ ω d) := fun a b c d h0 =>
      hr.ae_not_of_eq_zero (by rw [hc _ _ b (by simp) d (by simp), h0, Nat.cast_zero, zero_mul])
    have hF : ∀ᵐ ω ∂P, False := by
      filter_upwards [z 0 1 1 0 (by decide), z 1 0 0 1 (by decide), z 0 1 2 3 (by decide),
        z 1 0 3 2 (by decide), z 2 3 3 2 (by decide), z 3 2 2 3 (by decide),
        z 2 3 1 0 (by decide), z 3 2 0 1 (by decide)] with ω h1 h2 h3 h4 h5 h6 h7 h8
      rcases le_total (U₁ ω 0) (U₁ ω 1) with t1 | t1
      · have t3 : U₂ ω 0 ≤ U₂ ω 1 := (le_total _ _).resolve_right fun t => h1 ⟨t1, t⟩
        have t4 : U₂ ω 3 ≤ U₂ ω 2 := (le_total _ _).resolve_left fun t => h3 ⟨t1, t⟩
        rcases le_total (U₁ ω 2) (U₁ ω 3) with t2 | t2
        · exact h5 ⟨t2, t4⟩
        · exact h8 ⟨t2, t3⟩
      · have t3 : U₂ ω 1 ≤ U₂ ω 0 := (le_total _ _).resolve_right fun t => h2 ⟨t1, t⟩
        have t4 : U₂ ω 2 ≤ U₂ ω 3 := (le_total _ _).resolve_right fun t => h4 ⟨t1, t⟩
        rcases le_total (U₁ ω 2) (U₁ ω 3) with t2 | t2
        · exact h7 ⟨t2, t3⟩
        · exact h6 ⟨t2, t4⟩
    exact IsProbabilityMeasure.ne_zero P (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 hF))

end Strzalecki.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Examples of spurious and structural state dependence

Strzalecki, *Stochastic Choice Theory*, Sections 7.4 and 7.5 (pp. 106-110).

* Example 7.15, cognitive dissonance: conditioning on an earlier choice raises the probability of
  `z ≻ y` from `1/2` to `2/3`.
* Example 7.16, experience goods: the optimal strategies are to stay with a match and to leave a
  mismatch, and they give (7.2). The book assumes that a match has probability `α > 1/2`; the
  optimal strategies are the same for all `0 < α < 1`, and the inequality in (7.2) needs only
  `α > 1/3`.
* Example 7.18, two supermarkets: self-selection into menus looks like a violation of Regularity.
* The numbers of the left panel of Figure 7.5 (Example 7.20) and what they say about the choices
  that are not observed.
-/

namespace Strzalecki.DynamicChoice

open MeasureTheory
open Strzalecki.RandomUtility

/-! ### Example 7.15 -/

/-- **Example 7.15** (Strzalecki, p. 106; Chen 2008). Three items `x = 0`, `y = 1`, `z = 2`, with
all six rankings equally likely and the same in both periods. The control group chooses `z` over `y`
with probability `1/2`; those who chose `x` over `y` before choose `z` over `y` with probability
`2/3`. -/
theorem example_7_15 : ∃ d : DynamicSCF (Fin 3) (Fin 3), HasDRU d.joint ∧
    (d.joint.snd ⟨{0}, Finset.singleton_nonempty 0⟩).P {1, 2} 2 = 1 / 2 ∧
      d.first.P {0, 1} 0 = 1 / 2 ∧ (d.second {0, 1} 0).P {1, 2} 2 = 2 / 3 := by
  obtain ⟨ρ, hρ, h⟩ := exists_finite_dru (ι := Equiv.Perm (Fin 3)) (w := fun _ => 1 / 6)
    (fun _ => by norm_num) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm]
      norm_num [Nat.factorial]) (fun s x => (s x).1) (fun s x => (s x).1)
    (fun s x y hxy => s.injective (Fin.ext hxy)) (fun s x y hxy => s.injective (Fin.ext hxy))
  obtain ⟨d, rfl⟩ := hρ.exists_dynamic
  have hc : ∀ (A₁ A₂ : Finset (Fin 3)) (x₁ x₂ : Fin 3) (n : ℕ), x₁ ∈ A₁ → x₂ ∈ A₂ →
      (Finset.univ.filter fun s : Equiv.Perm (Fin 3) => (∀ y ∈ A₁, (s y).1 ≤ (s x₁).1) ∧
        ∀ y ∈ A₂, (s y).1 ≤ (s x₂).1).card = n → d.joint.P A₁ A₂ x₁ x₂ = n * (1 / 6) := by
    intro A₁ A₂ x₁ x₂ n h₁ h₂ hn
    rw [h A₁ A₂ x₁ h₁ x₂ h₂, Finset.sum_const, nsmul_eq_mul, ← hn]
    congr
  have f0 : d.first.P {0, 1} 0 = 1 / 2 := by
    rw [d.first_eq_pair _ _ (a := 1) (b := 2) (by decide),
      hc {0, 1} {1, 2} 0 1 1 (by decide) (by decide) (by decide +kernel),
      hc {0, 1} {1, 2} 0 2 2 (by decide) (by decide) (by decide +kernel)]
    norm_num
  refine ⟨d, hρ, ?_, f0, ?_⟩
  · rw [JointSCF.snd_apply]
    refine (Finset.sum_singleton _ _).trans ?_
    rw [hc {0} {1, 2} 0 2 3 (by decide) (by decide) (by decide +kernel)]
    norm_num
  · rw [d.second_eq_div (by rw [f0]; norm_num), f0,
      hc {0, 1} {1, 2} 0 2 2 (by decide) (by decide) (by decide +kernel)]
    norm_num

/-! ### Example 7.16 -/

/-- The probability that exactly the products `x` with `t x = true` are a match, if the matches are
independent with probability `α`. -/
noncomputable def matchWeight (α : ℝ) (t : Fin 3 → Bool) : ℝ :=
  ∏ x, if t x then α else 1 - α

/-- The expected number of matches in two periods of the strategy that starts with product `a` and
continues with product `s true` after a match and with `s false` after a mismatch. -/
noncomputable def strategyValue (α : ℝ) (a : Fin 3) (s : Bool → Fin 3) : ℝ :=
  ∑ t, matchWeight α t * ((if t a then 1 else 0) + if t (s (t a)) then 1 else 0)

/-- Sums over the eight match profiles. -/
theorem sum_profiles (F : (Fin 3 → Bool) → ℝ) : ∑ t, F t =
    F ![true, true, true] + F ![true, true, false] + F ![true, false, true] +
      F ![true, false, false] + F ![false, true, true] + F ![false, true, false] +
        F ![false, false, true] + F ![false, false, false] := by
  rw [Finset.sum_eq_multiset_sum, show (Finset.univ : Finset (Fin 3 → Bool)).val =
    {![true, true, true], ![true, true, false], ![true, false, true], ![true, false, false],
      ![false, true, true], ![false, true, false], ![false, false, true],
        ![false, false, false]} by decide +kernel]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, add_assoc]

/-- The value of a strategy: `α` in the first period; after a match `1` for the same product and `α`
for a new one; after a mismatch `0` for the same product and `α` for a new one. -/
theorem strategyValue_eq (α : ℝ) (a : Fin 3) (s : Bool → Fin 3) : strategyValue α a s =
    α + α * (if s true = a then 1 else α) + (1 - α) * (if s false = a then 0 else α) := by
  obtain ⟨b, hb⟩ : ∃ b, s true = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, s false = c := ⟨_, rfl⟩
  have hs : s = fun i => if i then b else c := by
    funext i
    cases i <;> simp [hb, hc]
  subst hs
  rw [strategyValue, sum_profiles]
  simp only [matchWeight, Fin.prod_univ_three]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp <;> ring

/-- **Example 7.16, the optimal strategy** (Strzalecki, pp. 106-107): for `0 < α < 1` the largest
value is `2 α + (1 - α) α`, and it is attained exactly by the strategies that keep a match and
replace a mismatch, whatever the first product is. -/
theorem example_7_16_optimal {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (a : Fin 3) (s : Bool → Fin 3) :
    strategyValue α a s ≤ 2 * α + (1 - α) * α ∧
      (strategyValue α a s = 2 * α + (1 - α) * α ↔ s true = a ∧ s false ≠ a) := by
  have h2 : 0 < α * (1 - α) := mul_pos h0 (by linarith)
  rw [strategyValue_eq]
  by_cases ht : s true = a <;> by_cases hf : s false = a
  · rw [ite_eq_left ht, ite_eq_left hf]
    exact ⟨by nlinarith, fun h => by nlinarith, fun h => absurd hf h.2⟩
  · rw [ite_eq_left ht, ite_eq_right hf]
    exact ⟨by nlinarith, fun _ => ⟨ht, hf⟩, fun _ => by ring⟩
  · rw [ite_eq_right ht, ite_eq_left hf]
    exact ⟨by nlinarith, fun h => by nlinarith, fun h => absurd h.1 ht⟩
  · rw [ite_eq_right ht, ite_eq_right hf]
    exact ⟨by nlinarith, fun h => by nlinarith, fun h => absurd h.1 ht⟩

/-- **Example 7.16, the choices** (Strzalecki, p. 107, (7.2)). The first product is random (each has
probability `1/3`), a match is kept and a mismatch is replaced by each of the other products with
probability `1/2`. An agent is described by the first product `i.1`, the outcome of a coin `i.2.1`,
and whether the first product is a match `i.2.2`; the first choice is independent of the rest. The
choices have a state-dependent representation and `ρ₂(x | x) = α`, `ρ₂(x | y) = (1 - α) / 2` for
`y ≠ x`; the first number is larger for `α > 1/3`, in particular for `α > 1/2`. -/
theorem example_7_16 {α : ℝ} (h0 : 1 / 3 < α) (h1 : α ≤ 1) :
    ∃ d : DynamicSCF (Fin 3) (Fin 3), HasSDRU d.joint ∧ (∀ x, d.first.P Finset.univ x = 1 / 3) ∧
      (∀ x, (d.second Finset.univ x).P Finset.univ x = α) ∧
      (∀ x y, x ≠ y → (d.second Finset.univ y).P Finset.univ x = (1 - α) / 2) ∧
      (1 - α) / 2 < α := by
  let w : Fin 3 × Bool × Bool → ℝ := fun i => 1 / 6 * if i.2.2 then α else 1 - α
  let u₁ : Fin 3 × Bool × Bool → Fin 3 → ℕ := fun i x => (x - i.1 + 2 : Fin 3).1
  let u₂ : Fin 3 × Bool × Bool → Fin 3 → Fin 3 → ℕ := fun i a x =>
    if x = a then (if i.2.2 then 3 else 0) else if (x = a + 1 ↔ i.2.1 = true) then 2 else 1
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    refine mul_nonneg (by norm_num) ?_
    split_ifs <;> linarith
  have hw1 : ∑ i, w i = 1 := by
    simp only [w, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, ite_true]
    norm_num
    ring
  obtain ⟨ρ, hρ, h⟩ := exists_finite_sdru hw0 hw1 u₁ u₂ (by decide) (by decide +kernel)
  have hxx : ∀ x, ρ.P Finset.univ Finset.univ x x = α / 3 := by
    intro x
    rw [h _ _ x (Finset.mem_univ x) x (Finset.mem_univ x)]
    refine (Finset.sum_congr (s₂ := {(x, true, true), (x, false, true)})
      (by revert x; decide +kernel) fun _ _ => rfl).trans ?_
    rw [Finset.sum_pair (by simp)]
    simp only [w, ite_true]
    ring
  have hxy : ∀ x y, x ≠ y → ρ.P Finset.univ Finset.univ y x = (1 - α) / 6 := by
    intro x y hne
    rw [h _ _ y (Finset.mem_univ y) x (Finset.mem_univ x)]
    refine (Finset.sum_congr (s₂ := {(y, decide (x = y + 1), false)})
      (by revert x y; decide +kernel) fun _ _ => rfl).trans ?_
    rw [Finset.sum_singleton]
    simp only [w, Bool.false_eq_true, ite_false]
    ring
  obtain ⟨d, rfl⟩ := (claim_7_1_dynamic_scf ρ).2 hρ.firstMarginality
  have hf : ∀ x, d.first.P Finset.univ x = 1 / 3 := by
    intro x
    rw [← d.sum_joint Finset.univ ⟨Finset.univ, Finset.univ_nonempty⟩ x,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hxx,
      Finset.sum_congr rfl fun y hy => hxy y x (Finset.ne_of_mem_erase hy), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
    norm_num
    ring
  refine ⟨d, hρ, hf, fun x => ?_, fun x y hne => ?_, by linarith⟩
  · rw [d.second_eq_div (by rw [hf]; norm_num), hf, hxx]
    ring
  · rw [d.second_eq_div (by rw [hf]; norm_num), hf, hxy x y hne]
    ring

/-! ### Example 7.18 -/

/-- **Example 7.18** (Strzalecki, pp. 108-109, Figure 7.4). Every customer has a utility over
premium `0`, medium `1` and cheap `2` products that does not change, and chooses between a
conventional supermarket `0`, which sells medium and cheap products, and a premium supermarket `1`,
which sells all three. The choices are those of the figure: in the conventional supermarket `20` and
`80` percent, in the premium supermarket `60`, `25` and `15` percent; so medium products are chosen
less often from the smaller menu. The coding of the data as one stochastic choice function violates
Regularity and has no random utility representation, although the population has a dynamic one; the
customers of each of the two supermarkets satisfy Regularity. -/
theorem example_7_18 : ∃ d : DynamicSCF (Fin 2) (Fin 3), HasDRU d.joint ∧
    (d.second {0, 1} 0).P {1, 2} 1 = 20 / 100 ∧ (d.second {0, 1} 0).P {1, 2} 2 = 80 / 100 ∧
    (d.second {0, 1} 1).P Finset.univ 0 = 60 / 100 ∧
    (d.second {0, 1} 1).P Finset.univ 1 = 25 / 100 ∧
    (d.second {0, 1} 1).P Finset.univ 2 = 15 / 100 ∧
    (∀ x, Regularity (d.second {0, 1} x)) ∧
    ∀ ρ : SCF (Fin 3), ρ.P {1, 2} 1 = (d.second {0, 1} 0).P {1, 2} 1 →
      ρ.P Finset.univ 1 = (d.second {0, 1} 1).P Finset.univ 1 → ¬ Regularity ρ ∧ ¬ HasRU ρ := by
  let w : Fin 5 → ℝ := ![1 / 10, 4 / 10, 3 / 10, 1 / 8, 3 / 40]
  have hw0 : ∀ i, 0 ≤ w i := fun i => by fin_cases i <;> norm_num [w]
  have hw1 : ∑ i, w i = 1 := by norm_num [w, Fin.sum_univ_five]
  obtain ⟨ρ, hρ, h⟩ := exists_finite_dru hw0 hw1
    (![![1, 0], ![1, 0], ![0, 1], ![0, 1], ![0, 1]] : Fin 5 → Fin 2 → ℕ)
    (![![0, 2, 1], ![0, 1, 2], ![2, 1, 0], ![1, 2, 0], ![0, 1, 2]] : Fin 5 → Fin 3 → ℕ)
    (by decide) (by decide)
  obtain ⟨d, rfl⟩ := hρ.exists_dynamic
  have a1 : d.joint.P {0, 1} {1, 2} 0 1 = 1 / 10 := by
    rw [h _ _ _ (by decide) _ (by decide)]
    exact (Finset.sum_congr (s₂ := {0}) (by decide) fun _ _ => rfl).trans (Finset.sum_singleton _ _)
  have a2 : d.joint.P {0, 1} {1, 2} 0 2 = 4 / 10 := by
    rw [h _ _ _ (by decide) _ (by decide)]
    exact (Finset.sum_congr (s₂ := {1}) (by decide) fun _ _ => rfl).trans (Finset.sum_singleton _ _)
  have b0 : d.joint.P {0, 1} Finset.univ 1 0 = 3 / 10 := by
    rw [h _ _ _ (by decide) _ (by decide)]
    exact (Finset.sum_congr (s₂ := {2}) (by decide) fun _ _ => rfl).trans (Finset.sum_singleton _ _)
  have b1 : d.joint.P {0, 1} Finset.univ 1 1 = 1 / 8 := by
    rw [h _ _ _ (by decide) _ (by decide)]
    exact (Finset.sum_congr (s₂ := {3}) (by decide) fun _ _ => rfl).trans (Finset.sum_singleton _ _)
  have b2 : d.joint.P {0, 1} Finset.univ 1 2 = 3 / 40 := by
    rw [h _ _ _ (by decide) _ (by decide)]
    exact (Finset.sum_congr (s₂ := {4}) (by decide) fun _ _ => rfl).trans (Finset.sum_singleton _ _)
  have f0 : d.first.P {0, 1} 0 = 1 / 2 := by
    rw [d.first_eq_pair _ _ (a := 1) (b := 2) (by decide), a1, a2]
    norm_num
  have f1 : d.first.P {0, 1} 1 = 1 / 2 := by
    have h1 := d.first.sum_eq_one {0, 1} (Finset.insert_nonempty _ _)
    rw [Finset.sum_pair (by decide), f0] at h1
    linarith
  have c1 : (d.second {0, 1} 0).P {1, 2} 1 = 20 / 100 := by
    rw [d.second_eq_div (by rw [f0]; norm_num), f0, a1]
    norm_num
  have c2 : (d.second {0, 1} 1).P Finset.univ 1 = 25 / 100 := by
    rw [d.second_eq_div (by rw [f1]; norm_num), f1, b1]
    norm_num
  refine ⟨d, hρ, c1, ?_, ?_, c2, ?_, fun x => ?_, fun ρ h1 h2 => ?_⟩
  · rw [d.second_eq_div (by rw [f0]; norm_num), f0, a2]
    norm_num
  · rw [d.second_eq_div (by rw [f1]; norm_num), f1, b0]
    norm_num
  · rw [d.second_eq_div (by rw [f1]; norm_num), f1, b2]
    norm_num
  · have h3 := (regularAfter_iff d).1
      ((proposition_7_7_regular (by simp) (by simp) d.joint).1 hρ).2.2.2 {0, 1} x
    fin_cases x
    · exact h3 (f0.symm ▸ by norm_num)
    · exact h3 (f1.symm ▸ by norm_num)
  · have h3 : ρ.P {1, 2} 1 < ρ.P Finset.univ 1 := by
      rw [h1, h2, c1, c2]
      norm_num
    exact claim_2_2_refutation (Finset.subset_univ _) (by decide) h3

/-! ### Example 7.20: limited observability -/

/-- **Limited observability** (Strzalecki, pp. 110-111, Example 7.20, left panel of Figure 7.5).
Schools `1` and `2` are `0` and `1`; home, high quality and basic care are `0`, `1`, `2`. The figure
says that of those who choose school 1 (with the menu of all three) `10`, `30` and `60` percent
choose home, high quality and basic, and of those who choose school 2 `80` and `20` percent choose
home and high quality. Then the share `q` of the parents at school 1 who would choose home without
the basic option is between `10` and `70` percent, and all these numbers are possible. -/
theorem example_7_20_limited (q : ℝ) :
    (∃ d : DynamicSCF (Fin 2) (Fin 3), HasDRU d.joint ∧ 0 < d.first.P {0, 1} 0 ∧
      0 < d.first.P {0, 1} 1 ∧ (d.second {0, 1} 0).P Finset.univ 0 = 10 / 100 ∧
      (d.second {0, 1} 0).P Finset.univ 1 = 30 / 100 ∧
      (d.second {0, 1} 0).P Finset.univ 2 = 60 / 100 ∧
      (d.second {0, 1} 1).P {0, 1} 0 = 80 / 100 ∧ (d.second {0, 1} 1).P {0, 1} 1 = 20 / 100 ∧
      (d.second {0, 1} 0).P {0, 1} 0 = q) ↔ 10 / 100 ≤ q ∧ q ≤ 70 / 100 := by
  constructor
  · rintro ⟨d, hρ, hpos, -, h0, h1, -, -, -, hq⟩
    have hr := (regularAfter_iff d).1
      ((proposition_7_7_regular (by simp) (by simp) d.joint).1 hρ).2.2.2 {0, 1} 0 hpos
    have e0 := hr {0, 1} Finset.univ (Finset.subset_univ _) 0 (by decide)
    have e1 := hr {0, 1} Finset.univ (Finset.subset_univ _) 1 (by decide)
    have hs := (d.second {0, 1} 0).sum_eq_one {0, 1} (Finset.insert_nonempty _ _)
    rw [Finset.sum_pair (by decide)] at hs
    constructor <;> linarith
  · rintro ⟨hq0, hq1⟩
    let w : Fin 6 → ℝ :=
      ![1 / 20, 3 / 20, (q - 1 / 10) / 2, (7 / 10 - q) / 2, 4 / 10, 1 / 10]
    have hw0 : ∀ i, 0 ≤ w i := fun i => by
      fin_cases i <;> simp [w] <;> linarith
    have hw1 : ∑ i, w i = 1 := by
      simp only [w, Fin.sum_univ_six, Matrix.cons_val]
      ring
    obtain ⟨ρ, hρ, h⟩ := exists_finite_dru hw0 hw1
      (![![1, 0], ![1, 0], ![1, 0], ![1, 0], ![0, 1], ![0, 1]] : Fin 6 → Fin 2 → ℕ)
      (![![2, 1, 0], ![1, 2, 0], ![1, 0, 2], ![0, 1, 2], ![2, 1, 0], ![1, 2, 0]] :
        Fin 6 → Fin 3 → ℕ) (by decide) (by decide)
    obtain ⟨d, rfl⟩ := hρ.exists_dynamic
    have a0 : d.joint.P {0, 1} Finset.univ 0 0 = 1 / 20 := by
      rw [h _ _ _ (by decide) _ (by decide)]
      exact (Finset.sum_congr (s₂ := {0}) (by decide) fun _ _ => rfl).trans
        (Finset.sum_singleton _ _)
    have a1 : d.joint.P {0, 1} Finset.univ 0 1 = 3 / 20 := by
      rw [h _ _ _ (by decide) _ (by decide)]
      exact (Finset.sum_congr (s₂ := {1}) (by decide) fun _ _ => rfl).trans
        (Finset.sum_singleton _ _)
    have a2 : d.joint.P {0, 1} Finset.univ 0 2 = (q - 1 / 10) / 2 + (7 / 10 - q) / 2 := by
      rw [h _ _ _ (by decide) _ (by decide)]
      exact (Finset.sum_congr (s₂ := {2, 3}) (by decide) fun _ _ => rfl).trans
        (Finset.sum_pair (by decide))
    have b0 : d.joint.P {0, 1} {0, 1} 1 0 = 4 / 10 := by
      rw [h _ _ _ (by decide) _ (by decide)]
      exact (Finset.sum_congr (s₂ := {4}) (by decide) fun _ _ => rfl).trans
        (Finset.sum_singleton _ _)
    have b1 : d.joint.P {0, 1} {0, 1} 1 1 = 1 / 10 := by
      rw [h _ _ _ (by decide) _ (by decide)]
      exact (Finset.sum_congr (s₂ := {5}) (by decide) fun _ _ => rfl).trans
        (Finset.sum_singleton _ _)
    have c0 : d.joint.P {0, 1} {0, 1} 0 0 = 1 / 20 + (q - 1 / 10) / 2 := by
      rw [h _ _ _ (by decide) _ (by decide)]
      exact (Finset.sum_congr (s₂ := {0, 2}) (by decide) fun _ _ => rfl).trans
        (Finset.sum_pair (by decide))
    have f1 : d.first.P {0, 1} 1 = 1 / 2 := by
      rw [d.first_eq_pair _ _ (a := 0) (b := 1) (by decide), b0, b1]
      norm_num
    have f0 : d.first.P {0, 1} 0 = 1 / 2 := by
      have h1 := d.first.sum_eq_one {0, 1} (Finset.insert_nonempty _ _)
      rw [Finset.sum_pair (by decide), f1] at h1
      linarith
    have n0 : d.first.P {0, 1} 0 ≠ 0 := by rw [f0]; norm_num
    have n1 : d.first.P {0, 1} 1 ≠ 0 := by rw [f1]; norm_num
    refine ⟨d, hρ, by rw [f0]; norm_num, by rw [f1]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [d.second_eq_div n0, f0, a0]; norm_num
    · rw [d.second_eq_div n0, f0, a1]; norm_num
    · rw [d.second_eq_div n0, f0, a2]; ring
    · rw [d.second_eq_div n1, f1, b0]; norm_num
    · rw [d.second_eq_div n1, f1, b1]; norm_num
    · rw [d.second_eq_div n0, f0, c0]; ring

end Strzalecki.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Dynamic random expected utility

Strzalecki, *Stochastic Choice Theory*, Section 7.3 (pp. 104-105): in each period `t` the
alternatives are lotteries over a finite set `Y_t` and the utilities are expected utilities.

* The axioms of random expected utility hold after each history with positive probability
  (`claim_7_3_conditional`).
* Axiom 7.11 is necessary (`claim_7_3_linear_history_independence`), and together with Linearity of
  `ρ₁` it is a condition on the joint distribution (`claim_7_3_joint_form`).
* The book does not say what mixing with a menu means in Axiom 7.12. Our reading: `λ p₁ +
  (1 - λ) B₁` is the event that some `λ p₁ + (1 - λ) b`, `b ∈ B₁`, is chosen from
  `λ A₁ + (1 - λ) B₁`. With this reading Axiom 7.12 is necessary, it implies Axiom 7.11, and it
  implies Axiom 7.4 if `ρ₁` satisfies Linearity. Without Linearity it does not
  (`claim_7_3_strong_not_marginal`).

Theorems 7.13 and 7.14, which the book cites, are not treated here.

A distribution over expected utilities with ties has no choice probabilities in the sense of
Definition 7.3. If all utilities are the same with positive probability, this excludes three or more
prizes; the book uses tiebreakers. Our examples have two prizes.
-/

namespace Strzalecki.DynamicChoice

open MeasureTheory
open Strzalecki.RandomUtility
open CE.StochasticChoice (Lottery mix mixSet optSet mem_mixSet mix_mem_mixSet LinearRule)

variable {Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂] {Ω : Type*} [MeasurableSpace Ω]

/-! ### The representation -/

/-- The expected utility of lotteries for a random utility `u` of prizes. -/
def expectedUtility {Y : Type*} [Fintype Y] (u : Ω → Y → ℝ) : Ω → Lottery Y → ℝ :=
  fun ω p => u ω ⬝ᵥ p.1

omit [MeasurableSpace Ω] in
/-- The event `N(p, A)` is the event that the utility of prizes is in the cone `N(p, A)`. -/
theorem argmaxEvent_expectedUtility {Y : Type*} [Fintype Y] (u : Ω → Y → ℝ) (A : Finset (Lottery Y))
    (p : Lottery Y) : argmaxEvent (expectedUtility u) A p = u ⁻¹' optSet A p := rfl

/-- The expected utility is measurable. -/
theorem measurable_expectedUtility {Y : Type*} [Fintype Y] {u : Ω → Y → ℝ} (hu : Measurable u) :
    Measurable (expectedUtility u) := by
  refine measurable_pi_iff.2 fun p => ?_
  simp only [expectedUtility, dotProduct]
  exact Finset.measurable_sum _ fun i _ => ((measurable_pi_iff.1 hu) i).mul_const _

variable (P : Measure Ω) (u₁ : Ω → Y₁ → ℝ) (u₂ : Ω → Y₂ → ℝ)
  (ρ : JointSCF (Lottery Y₁) (Lottery Y₂))

/-- **Dynamic Random Expected Utility** (Strzalecki, p. 104): a dynamic random utility
representation with the expected utilities of two random utilities `u₁`, `u₂` of prizes. -/
structure DREURep : Prop where
  measurable₁ : Measurable u₁
  measurable₂ : Measurable u₂
  rep : DRURep P (expectedUtility u₁) (expectedUtility u₂) ρ

variable {P u₁ u₂ ρ}

/-- The lottery that gives the prize `y` for sure. -/
def sureLottery {Y : Type*} [Fintype Y] [DecidableEq Y] (y : Y) : Lottery Y :=
  ⟨Pi.single y 1, fun i => by
    by_cases h : i = y
    · subst h
      simp
    · simp [h], by simp⟩

/-- There is a lottery over every nonempty finite set of prizes. -/
theorem nonempty_lottery {Y : Type*} [Fintype Y] [Nonempty Y] : Nonempty (Lottery Y) := by
  classical
  exact ⟨sureLottery (Classical.arbitrary Y)⟩

/-! ### Random expected utility after each history -/

/-- The sets of the algebra generated by the cones `N(p, A)` are measurable. -/
theorem measurableSet_of_optAlgebra {Y : Type*} [Fintype Y] {S : Set (Y → ℝ)}
    (hS : S ∈ CE.StochasticChoice.optAlgebra Y) : MeasurableSet S := by
  induction hS with
  | base T hT =>
    obtain ⟨A, p, -, rfl⟩ := hT
    exact measurableSet_argmaxEvent (measurable_expectedUtility measurable_id) A p
  | empty => exact MeasurableSet.empty
  | compl T _ h => exact h.compl
  | union T T' _ _ h h' => exact h.union h'

/-- A probability on utilities of prizes is a finitely additive probability on the algebra generated
by the cones `N(p, A)`. -/
theorem isFinAddProb_real {Y : Type*} [Fintype Y] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {u : Ω → Y → ℝ} (hu : Measurable u) :
    CE.StochasticChoice.IsFinAddProb (CE.StochasticChoice.optAlgebra Y)
      fun S => Q.real (u ⁻¹' S) :=
  ⟨fun _ _ => measureReal_nonneg, by simp, fun _ _ T hT hd => by
    rw [Set.preimage_union]
    exact measureReal_union (hd.preimage u) (hu (measurableSet_of_optAlgebra hT))⟩

/-- Choice probabilities given by expected utilities satisfy the four axioms of random expected
utility. -/
theorem expectedUtility_axioms {Y : Type*} [Fintype Y] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {u : Ω → Y → ℝ} (hu : Measurable u) {ρ : SCF (Lottery Y)}
    (h : ∀ A, ∀ p ∈ A, ρ.P A p = Q.real (argmaxEvent (expectedUtility u) A p)) :
    Regularity ρ ∧ LinearRule ρ ∧ CE.StochasticChoice.ExtremeRule ρ ∧
      CE.StochasticChoice.MixtureContinuous ρ := by
  have h1 : CE.StochasticChoice.FinAddRationalizes ρ fun S => Q.real (u ⁻¹' S) :=
    CE.StochasticChoice.claim_7_3_regular_automatic (isFinAddProb_real hu) h
  exact ⟨fun A B hAB p hp => h1.monotone A B hAB p hp, h1.linear, h1.extreme, h1.mixtureContinuous⟩

/-- **The axioms of random expected utility hold conditional on all observable histories**
(Strzalecki, p. 104): Regularity, Linearity, Extremeness and Mixture Continuity hold for `ρ₁` and
for `ρ₂(· | p₁, A₁)` whenever `ρ₁(p₁, A₁) > 0`. -/
theorem claim_7_3_conditional [Nonempty Y₂] {P : Measure Ω} {u₁ : Ω → Y₁ → ℝ} {u₂ : Ω → Y₂ → ℝ}
    {d : DynamicSCF (Lottery Y₁) (Lottery Y₂)} (h : DREURep P u₁ u₂ d.joint) :
    (Regularity d.first ∧ LinearRule d.first ∧ CE.StochasticChoice.ExtremeRule d.first ∧
      CE.StochasticChoice.MixtureContinuous d.first) ∧
    ∀ A₁, ∀ p₁ ∈ A₁, 0 < d.first.P A₁ p₁ → Regularity (d.second A₁ p₁) ∧
      LinearRule (d.second A₁ p₁) ∧ CE.StochasticChoice.ExtremeRule (d.second A₁ p₁) ∧
        CE.StochasticChoice.MixtureContinuous (d.second A₁ p₁) := by
  have := h.rep.isProb
  have : Nonempty (Lottery Y₂) := nonempty_lottery
  obtain ⟨h1, h2⟩ := (claim_7_1_conditional h.rep.measurable₁ h.rep.measurable₂ d).1 h.rep
  refine ⟨expectedUtility_axioms h.measurable₁ h1, fun A₁ p₁ hp₁ hpos => ?_⟩
  have hne : P (argmaxEvent (expectedUtility u₁) A₁ p₁) ≠ 0 := by
    intro h0
    rw [h1 A₁ p₁ hp₁, measureReal_def, h0] at hpos
    simp at hpos
  have := ProbabilityTheory.cond_isProbabilityMeasure hne
  exact expectedUtility_axioms h.measurable₂ (h2 A₁ p₁ hp₁ hpos)

/-! ### Linear History Independence -/

/-- **Axiom 7.11, Linear History Independence** (Strzalecki, p. 104): the choice of
`λ p₁ + (1 - λ) q₁` from `λ A₁ + (1 - λ) {q₁}` has the same consequences as the choice of `p₁` from
`A₁`. The choice of the mixture must have positive probability, since the axiom conditions on it. -/
def LinearHistoryIndependence (d : DynamicSCF (Lottery Y₁) (Lottery Y₂)) : Prop :=
  ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 → ∀ A₁, ∀ p₁ ∈ A₁, 0 < d.first.P A₁ p₁ →
    ∀ q₁, 0 < d.first.P (mixSet t A₁ {q₁}) (mix t p₁ q₁) ∧ ∀ A₂, ∀ p₂ ∈ A₂,
      (d.second A₁ p₁).P A₂ p₂ = (d.second (mixSet t A₁ {q₁}) (mix t p₁ q₁)).P A₂ p₂

/-- **Axiom 7.12, Strong Linear History Independence** (Strzalecki, p. 104). The book leaves open
what it means to mix with a menu; here the conditioning event is that one of the lotteries
`λ p₁ + (1 - λ) b`, `b ∈ B₁`, is chosen from `λ A₁ + (1 - λ) B₁`, so the conditional probability is
`(∑_z ρ₁(z) ρ₂(p₂, A₂ | z)) / ∑_z ρ₁(z)` over the lotteries `z` of this form. -/
def StrongLinearHistoryIndependence (d : DynamicSCF (Lottery Y₁) (Lottery Y₂)) : Prop :=
  ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 → ∀ A₁, ∀ p₁ ∈ A₁, 0 < d.first.P A₁ p₁ →
    ∀ B₁ : Finset (Lottery Y₁), B₁.Nonempty →
      0 < ∑ z ∈ mixSet t {p₁} B₁, d.first.P (mixSet t A₁ B₁) z ∧ ∀ A₂, ∀ p₂ ∈ A₂,
        (d.second A₁ p₁).P A₂ p₂ =
          (∑ z ∈ mixSet t {p₁} B₁, d.first.P (mixSet t A₁ B₁) z *
            (d.second (mixSet t A₁ B₁) z).P A₂ p₂) /
              ∑ z ∈ mixSet t {p₁} B₁, d.first.P (mixSet t A₁ B₁) z

omit [Fintype Y₂] in
/-- Sums over `λ p + (1 - λ) B`. -/
theorem sum_mixSet_singleton {t : unitInterval} (h1 : (t : ℝ) < 1) (p : Lottery Y₁)
    (B : Finset (Lottery Y₁)) (f : Lottery Y₁ → ℝ) :
    ∑ z ∈ mixSet t {p} B, f z = ∑ b ∈ B, f (mix t p b) := by
  classical
  have h : mixSet t {p} B = B.image (mix t p) := by
    ext z
    simp [mem_mixSet]
  rw [h, Finset.sum_image fun a _ b _ hab => CE.StochasticChoice.mix_left_cancel h1 hab]

/-- `λ {q} + (1 - λ) B` is `(1 - λ) B + λ {q}`. -/
theorem mix_symm {Y : Type*} [Fintype Y] (t : unitInterval) (p q : Lottery Y) :
    mix t p q = mix (unitInterval.symm t) q p := by
  refine Subtype.ext (funext fun i => ?_)
  rw [CE.StochasticChoice.mix_apply, CE.StochasticChoice.mix_apply, unitInterval.coe_symm_eq]
  ring

/-- `λ A + (1 - λ) B` is `(1 - λ) B + λ A`. -/
theorem mixSet_symm {Y : Type*} [Fintype Y] (t : unitInterval) (A B : Finset (Lottery Y)) :
    mixSet t A B = mixSet (unitInterval.symm t) B A := by
  ext z
  rw [mem_mixSet, mem_mixSet]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, (mix_symm t a b).symm⟩
  · rintro ⟨b, hb, a, ha, rfl⟩
    exact ⟨a, ha, b, hb, mix_symm t a b⟩

omit [MeasurableSpace Ω] in
/-- `λ p + (1 - λ) b` is optimal in `λ A + (1 - λ) B` exactly if `p` is optimal in `A` and `b` is
optimal in `B` (Strzalecki, p. 104: the events of the two choices are the same). -/
theorem claim_7_3_same_event {Y : Type*} [Fintype Y] (u : Ω → Y → ℝ) {t : unitInterval}
    (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) {A B : Finset (Lottery Y)} {p b : Lottery Y} (hp : p ∈ A)
    (hb : b ∈ B) : argmaxEvent (expectedUtility u) (mixSet t A B) (mix t p b) =
      argmaxEvent (expectedUtility u) A p ∩ argmaxEvent (expectedUtility u) B b := by
  simp only [argmaxEvent_expectedUtility, CE.StochasticChoice.optSet_mixSet h0 h1 hp hb,
    Set.preimage_inter]

/-- **Strong Linear History Independence is necessary** for dynamic random expected utility
(Strzalecki, pp. 104-105). -/
theorem claim_7_3_strong_linear_history_independence [Nonempty Y₂] {P : Measure Ω}
    {u₁ : Ω → Y₁ → ℝ} {u₂ : Ω → Y₂ → ℝ} {d : DynamicSCF (Lottery Y₁) (Lottery Y₂)}
    (h : DREURep P u₁ u₂ d.joint) : StrongLinearHistoryIndependence d := by
  have := h.rep.isProb
  have : Nonempty (Lottery Y₂) := nonempty_lottery
  intro t h0 h1 A₁ p₁ hp₁ hpos B₁ hB₁
  have m₁ := h.rep.measurable₁
  have hU := h.rep.isProper₁
  have hN := measurableSet_argmaxEvent m₁ A₁ p₁
  have hf : ∑ z ∈ mixSet t {p₁} B₁, d.first.P (mixSet t A₁ B₁) z = d.first.P A₁ p₁ := by
    rw [sum_mixSet_singleton h1, h.rep.first.prob_eq A₁ p₁ hp₁,
      ← sum_real_inter_argmaxEvent m₁ hU hN hB₁]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [h.rep.first.prob_eq _ _ (mix_mem_mixSet t hp₁ hb), claim_7_3_same_event u₁ h0 h1 hp₁ hb]
  refine ⟨hf ▸ hpos, fun A₂ p₂ hp₂ => ?_⟩
  rw [hf, d.second_eq_div hpos.ne']
  congr 1
  rw [sum_mixSet_singleton h1]
  change _ = ∑ b ∈ B₁, d.joint.P (mixSet t A₁ B₁) A₂ (mix t p₁ b) p₂
  rw [h.rep.prob_eq A₁ A₂ p₁ hp₁ p₂ hp₂, ← sum_real_inter_argmaxEvent m₁ hU
    (hN.inter (measurableSet_argmaxEvent h.rep.measurable₂ A₂ p₂)) hB₁]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [h.rep.prob_eq _ A₂ _ (mix_mem_mixSet t hp₁ hb) p₂ hp₂, claim_7_3_same_event u₁ h0 h1 hp₁ hb,
    Set.inter_right_comm]

/-- **Axiom 7.12 implies Axiom 7.11** (Strzalecki, p. 104). -/
theorem claim_7_3_strong_implies_linear {d : DynamicSCF (Lottery Y₁) (Lottery Y₂)}
    (h : StrongLinearHistoryIndependence d) : LinearHistoryIndependence d := by
  intro t h0 h1 A₁ p₁ hp₁ hpos q₁
  obtain ⟨h2, h3⟩ := h t h0 h1 A₁ p₁ hp₁ hpos {q₁} (Finset.singleton_nonempty q₁)
  rw [sum_mixSet_singleton h1, Finset.sum_singleton] at h2
  refine ⟨h2, fun A₂ p₂ hp₂ => ?_⟩
  rw [h3 A₂ p₂ hp₂, sum_mixSet_singleton h1, sum_mixSet_singleton h1, Finset.sum_singleton,
    Finset.sum_singleton, mul_div_cancel_left₀ _ h2.ne']

/-- **Linear History Independence is necessary** for dynamic random expected utility (Strzalecki,
p. 104). -/
theorem claim_7_3_linear_history_independence [Nonempty Y₂] {P : Measure Ω} {u₁ : Ω → Y₁ → ℝ}
    {u₂ : Ω → Y₂ → ℝ} {d : DynamicSCF (Lottery Y₁) (Lottery Y₂)} (h : DREURep P u₁ u₂ d.joint) :
    LinearHistoryIndependence d :=
  claim_7_3_strong_implies_linear (claim_7_3_strong_linear_history_independence h)

/-- **Axiom 7.12 implies Axiom 7.4** (Strzalecki, p. 104), if `ρ₁` satisfies Linearity, as in
Theorem 7.13. The proof mixes the menu `B₁` with a singleton in two ways. -/
theorem claim_7_3_strong_implies_marginal {d : DynamicSCF (Lottery Y₁) (Lottery Y₂)}
    (h : StrongLinearHistoryIndependence d) (hl : LinearRule d.first) : MarginalConsistency d := by
  intro A₂ p₂ hp₂ A₁ B₁
  obtain ⟨q, -⟩ := A₁.2
  let t : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h0 : 0 < (t : ℝ) := by norm_num [t]
  have h1 : (t : ℝ) < 1 := by norm_num [t]
  have hs : unitInterval.symm t = t := Subtype.ext (by norm_num [t, unitInterval.symm])
  have hq : d.first.P {q} q = 1 := SCF.singleton d.first q
  have key : ∀ C : Menu (Lottery Y₁), ∑ x₁ ∈ C.1, (d.second C.1 x₁).P A₂ p₂ * d.first.P C.1 x₁ =
      (d.second {q} q).P A₂ p₂ := by
    intro C
    have hf : ∀ b ∈ C.1, d.first.P (mixSet t {q} C.1) (mix t q b) = d.first.P C.1 b := by
      intro b hb
      rw [mixSet_symm, mix_symm, hs]
      exact hl t h0 h1 C.1 b hb q
    obtain ⟨-, h3⟩ := h t h0 h1 {q} q (Finset.mem_singleton_self q) (hq ▸ one_pos) C.1 C.2
    rw [h3 A₂ p₂ hp₂, sum_mixSet_singleton h1, sum_mixSet_singleton h1, Finset.sum_congr rfl hf,
      d.first.sum_eq_one C.1 C.2, div_one]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [hf b hb, mul_comm]
    rcases (d.first.nonneg C.1 b).eq_or_lt with hz | hpos
    · rw [← hz, zero_mul, zero_mul]
    · have h4 := (claim_7_3_strong_implies_linear h t h0 h1 C.1 b hb hpos q).2 A₂ p₂ hp₂
      rw [h4, mixSet_symm t {q} C.1, mix_symm t q b, hs]
  exact (key A₁).trans (key B₁).symm

/-- **Linear History Independence in terms of the joint distribution** (Strzalecki, p. 105: "all
axioms in the second theorem can be expressed in terms of the joint distribution"): Linearity of
`ρ₁` and Axiom 7.11 together say that the joint probabilities do not change if the first choice is
mixed with a fixed lottery. -/
theorem claim_7_3_joint_form [Nonempty Y₂] (d : DynamicSCF (Lottery Y₁) (Lottery Y₂)) :
    LinearRule d.first ∧ LinearHistoryIndependence d ↔
      ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 → ∀ A₁, ∀ p₁ ∈ A₁, ∀ q₁, ∀ A₂, ∀ p₂ ∈ A₂,
        d.joint.P (mixSet t A₁ {q₁}) A₂ (mix t p₁ q₁) p₂ = d.joint.P A₁ A₂ p₁ p₂ := by
  obtain ⟨p⟩ : Nonempty (Lottery Y₂) := nonempty_lottery
  constructor
  · rintro ⟨hl, h⟩ t h0 h1 A₁ p₁ hp₁ q₁ A₂ p₂ hp₂
    have h2 := hl t h0 h1 A₁ p₁ hp₁ q₁
    change d.first.P _ _ * (d.second _ _).P A₂ p₂ = d.first.P A₁ p₁ * (d.second A₁ p₁).P A₂ p₂
    rw [h2]
    rcases (d.first.nonneg A₁ p₁).eq_or_lt with hz | hpos
    · rw [← hz, zero_mul, zero_mul]
    · rw [(h t h0 h1 A₁ p₁ hp₁ hpos q₁).2 A₂ p₂ hp₂]
  · intro h
    have hl : LinearRule d.first := by
      intro t h0 h1 A₁ p₁ hp₁ q₁
      have h2 := h t h0 h1 A₁ p₁ hp₁ q₁ {p} p (Finset.mem_singleton_self p)
      have h3 := d.sum_joint (mixSet t A₁ {q₁}) ⟨{p}, Finset.singleton_nonempty p⟩ (mix t p₁ q₁)
      have h4 := d.sum_joint A₁ ⟨{p}, Finset.singleton_nonempty p⟩ p₁
      simp only [Finset.sum_singleton] at h3 h4
      rw [← h3, ← h4, h2]
    refine ⟨hl, fun t h0 h1 A₁ p₁ hp₁ hpos q₁ => ?_⟩
    have h2 := hl t h0 h1 A₁ p₁ hp₁ q₁
    refine ⟨h2 ▸ hpos, fun A₂ p₂ hp₂ => ?_⟩
    rw [d.second_eq_div hpos.ne', d.second_eq_div (h2 ▸ hpos).ne', h2,
      h t h0 h1 A₁ p₁ hp₁ q₁ A₂ p₂ hp₂]

/-! ### An instance, and Axiom 7.12 without Linearity -/

/-- For two prizes, two different lotteries give each prize with different probabilities. -/
theorem lottery_two_ne {p q : Lottery (Fin 2)} (h : p ≠ q) (i : Fin 2) : p.1 i ≠ q.1 i := by
  have hp := p.2.2
  have hq := q.2.2
  rw [Fin.sum_univ_two] at hp hq
  intro hi
  refine h (Subtype.ext (funext fun j => ?_))
  revert hi
  revert i j
  rw [Fin.forall_fin_two]
  constructor <;> rw [Fin.forall_fin_two] <;> constructor <;> intro hi <;> linarith

/-- **An instance of dynamic random expected utility**: two prizes, and two equally likely types,
who want prize `0` or prize `1` in both periods. Those who choose prize `0` in period 1 choose it
again, and those who choose prize `1` never choose prize `0`. -/
theorem claim_7_3_instance : ∃ (u : Fin 2 → Fin 2 → ℝ) (P : Measure (Fin 2))
    (d : DynamicSCF (Lottery (Fin 2)) (Lottery (Fin 2))), DREURep P u u d.joint ∧
      (∀ i, d.first.P {sureLottery 0, sureLottery 1} (sureLottery i) = 1 / 2) ∧
      ∀ i, (d.second {sureLottery 0, sureLottery 1} (sureLottery i)).P
        {sureLottery 0, sureLottery 1} (sureLottery 0) = if i = 0 then 1 else 0 := by
  let u : Fin 2 → Fin 2 → ℝ := fun i => Pi.single i 1
  let P : Measure (Fin 2) := finiteLaw fun _ => 1 / 2
  have hP : IsProbabilityMeasure P :=
    isProbabilityMeasure_finiteLaw (fun _ => by norm_num) (by norm_num)
  have hu : Measurable u := measurable_of_countable u
  have hU := measurable_expectedUtility hu
  have he : ∀ i p, expectedUtility u i p = p.1 i := fun i p => by
    simp [expectedUtility, u]
  have hpr : IsProper P (expectedUtility u) := isProper_iff.2 fun p q hpq =>
    Filter.Eventually.of_forall fun i => by
      rw [he, he]
      exact lottery_two_ne hpq i
  have : Nonempty (Lottery (Fin 2)) := nonempty_lottery
  obtain ⟨ρ, hr⟩ := exists_druRep P hU hU hpr hpr
  have hne : (sureLottery 0 : Lottery (Fin 2)) ≠ sureLottery 1 := fun h => by
    have := congrArg (fun p : Lottery (Fin 2) => p.1 0) h
    simp [sureLottery] at this
  have hev : ∀ i : Fin 2, argmaxEvent (expectedUtility u) {sureLottery 0, sureLottery 1}
      (sureLottery i) = {j | j = i} := by
    intro i
    ext j
    simp only [argmaxEvent, Set.mem_ofPred_eq, he, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq]
    fin_cases i <;> fin_cases j <;> simp [sureLottery]
  have hmem : ∀ i : Fin 2,
      sureLottery i ∈ ({sureLottery 0, sureLottery 1} : Finset (Lottery (Fin 2))) := by
    intro i
    fin_cases i <;> simp
  obtain ⟨d, rfl⟩ := hr.hasDRU.exists_dynamic
  have hhalf : ∀ i : Fin 2, P.real {j | j = i} = 1 / 2 := fun i => by
    rw [finiteLaw_real_setOf (fun _ => by norm_num), Finset.filter_eq',
      ite_eq_left (Finset.mem_univ i), Finset.sum_singleton]
  have hf : ∀ i, d.first.P {sureLottery 0, sureLottery 1} (sureLottery i) = 1 / 2 := fun i => by
    rw [hr.first.prob_eq _ _ (hmem i), hev, hhalf]
  refine ⟨u, P, d, ⟨hu, hu, hr⟩, hf, fun i => ?_⟩
  rw [d.second_eq_div (by rw [hf]; norm_num), hf, hr.prob_eq _ _ _ (hmem i) _ (hmem 0), hev, hev]
  by_cases hi : i = 0
  · subst hi
    rw [Set.inter_self, hhalf, ite_eq_left rfl]
    norm_num
  · have h1 : {j : Fin 2 | j = i} ∩ {j | j = 0} = ∅ := by
      ext j
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h h' => hi (h ▸ h')
    rw [h1, measureReal_empty, zero_div, ite_eq_right hi]

/-- The menu of two sure prizes is not a mixture of menus. -/
theorem mixSet_ne_sure {t : unitInterval} (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1)
    (A B : Finset (Lottery (Fin 2))) : mixSet t A B ≠ {sureLottery 0, sureLottery 1} := by
  intro h
  have key : ∀ i : Fin 2, ∃ a ∈ A, ∃ b ∈ B, a.1 i = 0 ∧ b.1 i = 0 := by
    intro i
    have hi : ∃ j : Fin 2, sureLottery j ∈ mixSet t A B ∧ (sureLottery j).1 i = 0 := by
      rw [h]
      revert i
      rw [Fin.forall_fin_two]
      exact ⟨⟨1, by simp, by simp [sureLottery]⟩, ⟨0, by simp, by simp [sureLottery]⟩⟩
    obtain ⟨j, hj, hz⟩ := hi
    obtain ⟨a, ha, b, hb, hab⟩ := mem_mixSet.1 hj
    have h2 : (mix t a b).1 i = 0 := by rw [hab, hz]
    rw [CE.StochasticChoice.mix_apply] at h2
    have h3 := mul_nonneg h0.le (a.2.1 i)
    have h4 := mul_nonneg (sub_nonneg.2 h1.le) (b.2.1 i)
    have h5 : (t : ℝ) * a.1 i = 0 := by linarith
    have h6 : (1 - (t : ℝ)) * b.1 i = 0 := by linarith
    exact ⟨a, ha, b, hb, (mul_eq_zero.1 h5).resolve_left h0.ne',
      (mul_eq_zero.1 h6).resolve_left (sub_pos.2 h1).ne'⟩
  obtain ⟨a, ha, -, -, ha0, -⟩ := key 0
  obtain ⟨-, -, b, hb, -, hb1⟩ := key 1
  have ha1 : a.1 1 = 1 := by
    have := a.2.2
    rw [Fin.sum_univ_two] at this
    linarith
  have hb0 : b.1 0 = 1 := by
    have := b.2.2
    rw [Fin.sum_univ_two] at this
    linarith
  have h2 := mix_mem_mixSet t ha hb
  rw [h, Finset.mem_insert, Finset.mem_singleton] at h2
  have e0 := CE.StochasticChoice.mix_apply t a b 0
  have e1 := CE.StochasticChoice.mix_apply t a b 1
  rw [ha0, hb0] at e0
  rw [ha1, hb1] at e1
  rcases h2 with h2 | h2 <;> rw [h2] at e0 e1 <;> simp [sureLottery] at e0 e1 <;> linarith

/-- **Without Linearity of `ρ₁`, Axiom 7.12 does not imply Axiom 7.4** (Strzalecki, p. 104). In the
instance above change only `ρ₁` on the menu of the two sure prizes, from `1/2` to `1/3` and `2/3`.
This menu is not a mixture, so Axiom 7.12 (and Axiom 7.11) still holds; but the marginal choices of
period 2 depend on whether the first menu is this one. -/
theorem claim_7_3_strong_not_marginal : ∃ d : DynamicSCF (Lottery (Fin 2)) (Lottery (Fin 2)),
    StrongLinearHistoryIndependence d ∧ LinearHistoryIndependence d ∧ ¬ MarginalConsistency d := by
  classical
  obtain ⟨u, P, d, h, hf, hs⟩ := claim_7_3_instance
  let M : Finset (Lottery (Fin 2)) := {sureLottery 0, sureLottery 1}
  have hne : (sureLottery 0 : Lottery (Fin 2)) ≠ sureLottery 1 := fun h => by
    have := congrArg (fun p : Lottery (Fin 2) => p.1 0) h
    simp [sureLottery] at this
  let g : Finset (Lottery (Fin 2)) → Lottery (Fin 2) → ℝ := fun A p =>
    if A = M then (if p = sureLottery 0 then 1 / 3 else 2 / 3) else d.first.P A p
  let ρ₁ : SCF (Lottery (Fin 2)) := SCF.mk' g (fun A p _ => by
      simp only [g]
      split_ifs
      · norm_num
      · norm_num
      · exact d.first.nonneg A p)
    fun A hA => by
      by_cases hAM : A = M
      · simp only [g, hAM, ite_true]
        rw [Finset.sum_pair hne, ite_eq_left rfl, ite_eq_right hne.symm]
        norm_num
      · simp only [g, hAM, ite_false]
        exact d.first.sum_eq_one A hA
  have e1 : ∀ A, A ≠ M → ∀ p, ρ₁.P A p = d.first.P A p := by
    intro A hA p
    by_cases hp : p ∈ A
    · rw [SCF.mk'_apply hp]
      exact ite_eq_right hA
    · rw [ρ₁.eq_zero A p hp, d.first.eq_zero A p hp]
  have hpos : ∀ A, ∀ p ∈ A, 0 < ρ₁.P A p → 0 < d.first.P A p := by
    intro A p hp h0
    by_cases hA : A = M
    · subst hA
      rcases Finset.mem_insert.1 hp with rfl | hp
      · rw [hf 0]; norm_num
      · rw [Finset.mem_singleton.1 hp, hf 1]; norm_num
    · rwa [e1 A hA p] at h0
  have hS : StrongLinearHistoryIndependence ⟨ρ₁, d.second⟩ := by
    intro t h0 h1 A₁ p₁ hp₁ h2 B₁ hB₁
    have h3 := claim_7_3_strong_linear_history_independence h t h0 h1 A₁ p₁ hp₁
      (hpos A₁ p₁ hp₁ h2) B₁ hB₁
    simp only [e1 _ (mixSet_ne_sure h0 h1 A₁ B₁)]
    exact h3
  refine ⟨⟨ρ₁, d.second⟩, hS, claim_7_3_strong_implies_linear hS, fun hm => ?_⟩
  have hd := claim_7_2_marginal_consistency_necessary h.rep.hasDRU
  let S : Menu (Lottery (Fin 2)) := ⟨{sureLottery 0}, Finset.singleton_nonempty _⟩
  let M' : Menu (Lottery (Fin 2)) := ⟨M, Finset.insert_nonempty _ _⟩
  have hSM : S.1 ≠ M := fun hSM => hne (Finset.mem_singleton.1
    (hSM ▸ (by simp [M] : sureLottery 1 ∈ M) : sureLottery 1 ∈ S.1)).symm
  have h1 := hm M (sureLottery 0) (Finset.mem_insert_self _ _) M' S
  have h2 := hd M (sureLottery 0) (Finset.mem_insert_self _ _) M' S
  have h3 : ∑ x₁ ∈ S.1, (d.second S.1 x₁).P M (sureLottery 0) * ρ₁.P S.1 x₁ =
      ∑ x₁ ∈ S.1, (d.second S.1 x₁).P M (sureLottery 0) * d.first.P S.1 x₁ :=
    Finset.sum_congr rfl fun x _ => by rw [e1 S.1 hSM]
  have h4 := h1.trans (h3.trans h2.symm)
  have r0 : ρ₁.P M (sureLottery 0) = 1 / 3 := by
    rw [SCF.mk'_apply (Finset.mem_insert_self _ _)]
    exact (ite_eq_left rfl).trans (ite_eq_left rfl)
  change ∑ x₁ ∈ M, (d.second M x₁).P M (sureLottery 0) * ρ₁.P M x₁ =
    ∑ x₁ ∈ M, (d.second M x₁).P M (sureLottery 0) * d.first.P M x₁ at h4
  rw [Finset.sum_pair hne, Finset.sum_pair hne, hs 0, hs 1, hf 0, hf 1, r0] at h4
  norm_num at h4

end Strzalecki.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Decision trees

Strzalecki, *Stochastic Choice Theory*, Section 7.5 (pp. 108-111).

* The domain of decision trees (`TreeOutcome`, `TreeMenu`) and the simple domain as a part of it
  (`claim_7_5_simple_domain`).
* Random utility in the first two periods of a decision tree (`TreeRep`): utilities of lotteries in
  period 1, and utilities in period 2 that may depend on the consumption `z₁`. Chance moves are
  independent of the utilities, so the choice of period 2 is conditional on the choice event of
  period 1 only (`claim_7_5_consumption_history`).
* Axiom 7.19 is necessary if the utility of period 2 does not depend on `z₁`
  (`axiom_7_19_necessary`), and habit formation violates it (`axiom_7_19_habit`). In the book the
  axiom conditions on histories; `(z₁, A₂)` and `(z₁', A₂)` and the choice of `p₁` must have
  positive probability.
* Example 7.20: with expected utility a lottery between two schools selects the same people as the
  schools themselves, and it shows the choices that are not observed without it (`example_7_20`).

The characterization with Theorem 7.13, which the book cites after Axiom 7.19, is not treated here.
-/

namespace Strzalecki.DynamicChoice

open MeasureTheory
open Strzalecki.RandomUtility

universe u v

/-! ### Simple lotteries -/

/-- A simple lottery over an arbitrary set `X`: finitely many outcomes with positive
probabilities. -/
def SimpleLottery (X : Type u) : Type u :=
  {p : X →₀ ℝ // (∀ x, 0 ≤ p x) ∧ ∑ x ∈ p.support, p x = 1}

/-- The probability of an outcome. -/
def SimpleLottery.prob {X : Type u} (p : SimpleLottery X) (x : X) : ℝ := p.1 x

/-- The lottery that gives `x` for sure. -/
noncomputable def SimpleLottery.sure {X : Type u} (x : X) : SimpleLottery X :=
  ⟨Finsupp.single x 1, fun y => by
    classical
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num, by
    rw [Finsupp.support_single x one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same]⟩

/-- Lotteries are determined by the probabilities. -/
theorem SimpleLottery.ext_prob {X : Type u} {p q : SimpleLottery X} (h : ∀ x, p.prob x = q.prob x) :
    p = q := Subtype.ext (Finsupp.ext h)

/-- The probabilities of a finite set of outcomes that contains the support have the sum one. -/
theorem SimpleLottery.sum_prob {X : Type u} (p : SimpleLottery X) {s : Finset X}
    (h : p.1.support ⊆ s) : ∑ x ∈ s, p.prob x = 1 := by
  rw [← p.2.2]
  exact (Finset.sum_subset h fun x _ hx => Finsupp.notMem_support_iff.1 hx).symm

/-- The mixture `λ p + (1 - λ) q` of two simple lotteries. -/
noncomputable def SimpleLottery.mix {X : Type u} (t : unitInterval) (p q : SimpleLottery X) :
    SimpleLottery X :=
  ⟨(t : ℝ) • p.1 + (1 - (t : ℝ)) • q.1, fun x =>
    add_nonneg (mul_nonneg t.2.1 (p.2.1 x)) (mul_nonneg (sub_nonneg.2 t.2.2) (q.2.1 x)), by
    classical
    let s := p.1.support ∪ q.1.support
    have hs : ((t : ℝ) • p.1 + (1 - (t : ℝ)) • q.1).support ⊆ s :=
      Finsupp.support_add.trans
        (Finset.union_subset_union Finsupp.support_smul Finsupp.support_smul)
    rw [Finset.sum_subset hs fun x _ hx => Finsupp.notMem_support_iff.1 hx]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have h1 := p.sum_prob (s := s) Finset.subset_union_left
    have h2 := q.sum_prob (s := s) Finset.subset_union_right
    simp only [SimpleLottery.prob] at h1 h2
    rw [h1, h2]
    ring⟩

/-- The probabilities of a mixture. -/
theorem SimpleLottery.mix_prob {X : Type u} (t : unitInterval) (p q : SimpleLottery X) (x : X) :
    (mix t p q).prob x = t * p.prob x + (1 - t) * q.prob x := rfl

/-- The expected value of `f`. -/
noncomputable def SimpleLottery.expect {X : Type u} (p : SimpleLottery X) (f : X → ℝ) : ℝ :=
  p.1.sum fun x r => r * f x

/-- The expected value under a sure lottery. -/
theorem SimpleLottery.expect_sure {X : Type u} (x : X) (f : X → ℝ) : (sure x).expect f = f x := by
  simp [expect, sure]

/-- The expected value is linear in the lottery. -/
theorem SimpleLottery.expect_mix {X : Type u} (t : unitInterval) (p q : SimpleLottery X)
    (f : X → ℝ) : (mix t p q).expect f = t * p.expect f + (1 - t) * q.expect f := by
  classical
  simp only [expect, mix]
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.sum_smul_index' (fun _ => zero_mul _)]
  simp only [smul_eq_mul, mul_assoc, Finsupp.sum, Finset.mul_sum]

/-- The product of two simple lotteries. -/
noncomputable def SimpleLottery.prod {X : Type u} {Y : Type v} (p : SimpleLottery X)
    (q : SimpleLottery Y) : SimpleLottery (X × Y) :=
  ⟨Finsupp.onFinset (p.1.support ×ˢ q.1.support) (fun s => p.1 s.1 * q.1 s.2) fun s hs => by
      rw [Finset.mem_product, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
      exact ⟨left_ne_zero_of_mul hs, right_ne_zero_of_mul hs⟩,
    fun s => mul_nonneg (p.2.1 s.1) (q.2.1 s.2), by
      rw [Finset.sum_subset Finsupp.support_onFinset_subset fun s _ hs =>
        Finsupp.notMem_support_iff.1 hs]
      simp only [Finsupp.onFinset_apply]
      rw [Finset.sum_product]
      refine (Finset.sum_congr rfl fun x _ => ?_).trans p.2.2
      have h : ∑ y ∈ q.1.support, p.1 x * q.1 y = p.1 x := by
        rw [← Finset.mul_sum, q.2.2, mul_one]
      exact h⟩

/-! ### The domain of decision trees -/

/-- **The outcome spaces of decision trees** (Strzalecki, pp. 108-109; Kreps and Porteus 1978), with
`n` periods left after the current one: `X_T = Z` in the last period, and
`X_t = Z × 𝒜(Δ(X_{t+1}))` before, where `𝒜` stands for nonempty finite sets and `Δ` for simple
lotteries. -/
def TreeOutcome (Z : Type u) : ℕ → Type u
  | 0 => Z
  | n + 1 => Z × Menu (SimpleLottery (TreeOutcome Z n))

/-- The menus of decision trees with `n` periods left: nonempty finite sets of lotteries. -/
abbrev TreeMenu (Z : Type u) (n : ℕ) : Type u := Menu (SimpleLottery (TreeOutcome Z n))

/-- A lottery `p` over consumption together with a fixed lottery `π` over the next menu. -/
noncomputable def simpleTree {Z : Type u} {n : ℕ} (π₀ : SimpleLottery (TreeMenu Z n))
    (p : SimpleLottery Z) : SimpleLottery (TreeOutcome Z (n + 1)) := p.prod π₀

/-- **The simple domain is a subset of decision trees** (Strzalecki, p. 109): for a fixed lottery
`π` over the next menu the map `p ↦ p × π` is injective, and whatever the agent chooses, the next
menu has the distribution `π`; so the agent cannot influence it. -/
theorem claim_7_5_simple_domain {Z : Type u} {n : ℕ} (π₀ : SimpleLottery (TreeMenu Z n)) :
    Function.Injective (simpleTree π₀) ∧ ∀ (p : SimpleLottery Z) (A : TreeMenu Z n),
      ∑ z ∈ p.1.support, (simpleTree π₀ p).prob (z, A) = π₀.prob A := by
  constructor
  · intro p q h
    have hne : π₀.1.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have h1 := π₀.2.2
      rw [h0, Finset.sum_empty] at h1
      exact zero_ne_one h1
    obtain ⟨A, hA⟩ := hne
    refine SimpleLottery.ext_prob fun z => ?_
    have h2 : p.1 z * π₀.1 A = q.1 z * π₀.1 A :=
      congrArg (fun r : SimpleLottery (TreeOutcome Z (n + 1)) => r.prob (z, A)) h
    exact mul_right_cancel₀ (Finsupp.mem_support_iff.1 hA) h2
  · intro p A
    change ∑ z ∈ p.1.support, p.1 z * π₀.1 A = π₀.1 A
    rw [← Finset.sum_mul, p.2.2, one_mul]

/-- **Without lotteries there is only one observable menu after each choice** (Strzalecki, p. 110):
a sure alternative `(z, A₂)` leads to the menu `A₂` with probability one. -/
theorem claim_7_5_one_menu {X : Type u} (x y : X) : 0 < (SimpleLottery.sure x).prob y ↔ y = x := by
  classical
  simp only [SimpleLottery.prob, SimpleLottery.sure, Finsupp.single_apply]
  by_cases h : x = y
  · simp [h]
  · simp [h, Ne.symm h]

/-! ### Random utility in the first two periods -/

variable {Z : Type u} {X : Type v} {Ω : Type*} [MeasurableSpace Ω]

/-- If a random utility almost surely has no ties in `A`, then the events `N(x, A)` have
probabilities with sum one. -/
theorem sum_real_argmaxEvent_of_injOn {W : Type*} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {U : Ω → W → ℝ} (hU : Measurable U) {A : Finset W} (hA : A.Nonempty)
    (h : ∀ᵐ ω ∂Q, Set.InjOn (U ω) A) : ∑ x ∈ A, Q.real (argmaxEvent U A x) = 1 := by
  have hd : Set.Pairwise (A : Set W) fun x y =>
      AEDisjoint Q (argmaxEvent U A x) (argmaxEvent U A y) := by
    intro x hx y hy hxy
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h] with ω hω hm
    exact hxy (hω hx hy (le_antisymm (hm.2 x hx) (hm.1 y hy)))
  rw [← measureReal_biUnion_finset₀ hd fun x _ =>
    (measurableSet_argmaxEvent hU A x).nullMeasurableSet, ← probReal_univ (μ := Q)]
  congr 1
  refine Set.eq_univ_of_forall fun ω => ?_
  obtain ⟨x, hx, hmax⟩ := A.exists_max_image (U ω) hA
  exact Set.mem_biUnion hx hmax

variable (D : Set (Finset (SimpleLottery (Z × Menu X)))) (P : Measure Ω)
  (U₁ : Ω → SimpleLottery (Z × Menu X) → ℝ) (U₂ : Ω → Z → X → ℝ)
  (ρ₁ : Finset (SimpleLottery (Z × Menu X)) → SimpleLottery (Z × Menu X) → ℝ)
  (ρ₂ : Finset (SimpleLottery (Z × Menu X)) → SimpleLottery (Z × Menu X) → Z → Menu X → X → ℝ)

/-- **Random utility in the first two periods of decision trees** (Strzalecki, pp. 109-110). The
menus `A₁ ∈ D` of period 1 are observed. The alternatives `p₁` are lotteries over pairs `(z₁, A₂)`
of consumption and the next menu. `U₁` is the random utility of these lotteries and `U₂ ω z₁` the
utility of the alternatives of period 2 after the consumption `z₁`. There are no ties in the menus
that can occur, `ρ₁(p₁, A₁) = P(N(p₁, A₁))`, and
`ρ₂(p₂, A₂ | z₁, p₁, A₁) = P(U₂(p₂; z₁) = max_{A₂} U₂(·; z₁) | N(p₁, A₁))`. -/
structure TreeRep : Prop where
  isProb : IsProbabilityMeasure P
  measurable₁ : Measurable U₁
  measurable₂ : ∀ z, Measurable fun ω => U₂ ω z
  injOn₁ : ∀ A₁ ∈ D, ∀ᵐ ω ∂P, Set.InjOn (U₁ ω) A₁
  injOn₂ : ∀ A₁ ∈ D, ∀ p₁ ∈ A₁, ∀ z A₂, 0 < p₁.prob (z, A₂) → ∀ᵐ ω ∂P, Set.InjOn (U₂ ω z) A₂.1
  prob₁ : ∀ A₁ ∈ D, ∀ p₁ ∈ A₁, ρ₁ A₁ p₁ = P.real (argmaxEvent U₁ A₁ p₁)
  prob₂ : ∀ A₁ ∈ D, ∀ p₁ ∈ A₁, 0 < ρ₁ A₁ p₁ → ∀ z A₂, 0 < p₁.prob (z, A₂) → ∀ p₂ ∈ A₂.1,
    ρ₂ A₁ p₁ z A₂ p₂ = (ProbabilityTheory.cond P (argmaxEvent U₁ A₁ p₁)).real
      (argmaxEvent (fun ω => U₂ ω z) A₂.1 p₂)

variable {D P U₁ U₂ ρ₁ ρ₂}

/-- In a representation the choice probabilities of both periods have the sum one. -/
theorem TreeRep.sum_eq_one (h : TreeRep D P U₁ U₂ ρ₁ ρ₂) {A₁ : Finset (SimpleLottery (Z × Menu X))}
    (hD : A₁ ∈ D) (hA₁ : A₁.Nonempty) : ∑ p₁ ∈ A₁, ρ₁ A₁ p₁ = 1 ∧
      ∀ p₁ ∈ A₁, 0 < ρ₁ A₁ p₁ → ∀ z A₂, 0 < p₁.prob (z, A₂) →
        ∑ p₂ ∈ A₂.1, ρ₂ A₁ p₁ z A₂ p₂ = 1 := by
  have := h.isProb
  constructor
  · rw [Finset.sum_congr rfl fun p₁ hp₁ => h.prob₁ A₁ hD p₁ hp₁]
    exact sum_real_argmaxEvent_of_injOn h.measurable₁ hA₁ (h.injOn₁ A₁ hD)
  · intro p₁ hp₁ hpos z A₂ hz
    have hne : P (argmaxEvent U₁ A₁ p₁) ≠ 0 := by
      intro h0
      rw [h.prob₁ A₁ hD p₁ hp₁, measureReal_def, h0] at hpos
      simp at hpos
    have := ProbabilityTheory.cond_isProbabilityMeasure hne
    rw [Finset.sum_congr rfl fun p₂ hp₂ => h.prob₂ A₁ hD p₁ hp₁ hpos z A₂ hz p₂ hp₂]
    exact sum_real_argmaxEvent_of_injOn (h.measurable₂ z) A₂.2
      (ProbabilityTheory.cond_absolutelyContinuous.ae_le (h.injOn₂ A₁ hD p₁ hp₁ z A₂ hz))

/-- **Consumption histories** (Strzalecki, p. 109). Let `ν` be the distribution of the outcome of
the chosen lottery, which is drawn independently of the utilities. Then conditioning on the choice
event `N` and on an outcome `x` that has positive probability is the same as conditioning on `N`. -/
theorem claim_7_5_consumption_history {W : Type*} [MeasurableSpace W] [MeasurableSingletonClass W]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure W) [IsProbabilityMeasure ν] {N E : Set Ω}
    (hN : MeasurableSet N) {x : W} (hx : ν {x} ≠ 0) :
    (ProbabilityTheory.cond (P.prod ν) (N ×ˢ {x})).real (E ×ˢ Set.univ) =
      (ProbabilityTheory.cond P N).real E := by
  rw [measureReal_def, measureReal_def,
    ProbabilityTheory.cond_apply (hN.prod (measurableSet_singleton x)),
    ProbabilityTheory.cond_apply hN, Set.prod_inter_prod, Set.inter_univ, Measure.prod_prod,
    Measure.prod_prod]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, mul_inv]
  have h1 : (ν {x}).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hx, measure_ne_top _ _⟩
  field_simp

/-! ### Axiom 7.19 -/

/-- **Axiom 7.19, State Independence** (Strzalecki, p. 110): after the choice of `p₁` the choices
from `A₂` do not depend on the consumption, `ρ₂(·, A₂ | z₁, p₁, A₁) = ρ₂(·, A₂ | z₁', p₁, A₁)`,
whenever `ρ₁(p₁, A₁) > 0` and `p₁` gives positive probability to `(z₁, A₂)` and to `(z₁', A₂)`. -/
def StateIndependence (D : Set (Finset (SimpleLottery (Z × Menu X))))
    (ρ₁ : Finset (SimpleLottery (Z × Menu X)) → SimpleLottery (Z × Menu X) → ℝ)
    (ρ₂ : Finset (SimpleLottery (Z × Menu X)) → SimpleLottery (Z × Menu X) → Z → Menu X → X → ℝ) :
    Prop :=
  ∀ A₁ ∈ D, ∀ p₁ ∈ A₁, 0 < ρ₁ A₁ p₁ → ∀ (A₂ : Menu X) (z z' : Z), 0 < p₁.prob (z, A₂) →
    0 < p₁.prob (z', A₂) → ∀ p₂ ∈ A₂.1, ρ₂ A₁ p₁ z A₂ p₂ = ρ₂ A₁ p₁ z' A₂ p₂

/-- **Axiom 7.19 is necessary for state-independent utility** (Strzalecki, p. 110): it holds if the
utility of period 2 almost surely does not depend on the consumption of period 1. So a violation
shows state dependence, as in Example 7.17. -/
theorem axiom_7_19_necessary (h : TreeRep D P U₁ U₂ ρ₁ ρ₂)
    (hs : ∀ z z', ∀ᵐ ω ∂P, U₂ ω z = U₂ ω z') : StateIndependence D ρ₁ ρ₂ := by
  intro A₁ hD p₁ hp₁ hpos A₂ z z' hz hz' p₂ hp₂
  rw [h.prob₂ A₁ hD p₁ hp₁ hpos z A₂ hz p₂ hp₂, h.prob₂ A₁ hD p₁ hp₁ hpos z' A₂ hz' p₂ hp₂]
  refine measureReal_congr ?_
  filter_upwards [ProbabilityTheory.cond_absolutelyContinuous.ae_le (hs z z')] with ω hω
  exact propext (by simp only [argmaxEvent, Set.mem_ofPred_eq, hω])

/-- **Habit formation violates Axiom 7.19** (Strzalecki, pp. 107, 110). One of two drugs is assigned
by a lottery with equal probabilities, and in period 2 the agent wants the same drug again. -/
theorem axiom_7_19_habit : ∃ (D : Set (Finset (SimpleLottery (Fin 2 × Menu (Fin 2)))))
    (P : Measure Unit) (U₁ : Unit → SimpleLottery (Fin 2 × Menu (Fin 2)) → ℝ)
    (U₂ : Unit → Fin 2 → Fin 2 → ℝ)
    (ρ₁ : Finset (SimpleLottery (Fin 2 × Menu (Fin 2))) → SimpleLottery (Fin 2 × Menu (Fin 2)) → ℝ)
    (ρ₂ : Finset (SimpleLottery (Fin 2 × Menu (Fin 2))) → SimpleLottery (Fin 2 × Menu (Fin 2)) →
      Fin 2 → Menu (Fin 2) → Fin 2 → ℝ),
    TreeRep D P U₁ U₂ ρ₁ ρ₂ ∧ ¬ StateIndependence D ρ₁ ρ₂ := by
  let A₂ : Menu (Fin 2) := ⟨Finset.univ, Finset.univ_nonempty⟩
  let t : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : SimpleLottery (Fin 2 × Menu (Fin 2)) :=
    SimpleLottery.mix t (SimpleLottery.sure (0, A₂)) (SimpleLottery.sure (1, A₂))
  let P : Measure Unit := Measure.dirac ()
  let U₁ : Unit → SimpleLottery (Fin 2 × Menu (Fin 2)) → ℝ := fun _ _ => 0
  let U₂ : Unit → Fin 2 → Fin 2 → ℝ := fun _ z y => if y = z then 1 else 0
  have hU₂ : ∀ ω z, Function.Injective (U₂ ω z) := by
    intro ω z x y hxy
    fin_cases z <;> fin_cases x <;> fin_cases y <;> simp [U₂] at hxy ⊢
  have hN : argmaxEvent U₁ {p} p = Set.univ := argmaxEvent_singleton U₁ p
  have h1 : P.real (argmaxEvent U₁ {p} p) = 1 := by rw [hN, probReal_univ]
  have hp : ∀ z, 0 < p.prob (z, A₂) := by
    intro z
    have e : ∀ x y : Fin 2 × Menu (Fin 2), 0 ≤ (SimpleLottery.sure x).prob y := fun x y =>
      (SimpleLottery.sure x).2.1 y
    have h2 : ∀ x : Fin 2 × Menu (Fin 2), 0 < (SimpleLottery.sure x).prob x := fun x =>
      (claim_7_5_one_menu x x).2 rfl
    rw [SimpleLottery.mix_prob]
    have ht : (t : ℝ) = 1 / 2 := rfl
    rw [ht]
    revert z
    rw [Fin.forall_fin_two]
    exact ⟨by linarith [h2 (0, A₂), e (1, A₂) (0, A₂)], by linarith [h2 (1, A₂), e (0, A₂) (1, A₂)]⟩
  have hrep : TreeRep {{p}} P U₁ U₂ (fun A₁ p₁ => P.real (argmaxEvent U₁ A₁ p₁))
      (fun A₁ p₁ z A₂ p₂ => (ProbabilityTheory.cond P (argmaxEvent U₁ A₁ p₁)).real
        (argmaxEvent (fun ω => U₂ ω z) A₂.1 p₂)) :=
    ⟨inferInstance, measurable_const, fun _ => measurable_const, fun A₁ hA₁ => by
      rw [Set.mem_singleton_iff.1 hA₁, Finset.coe_singleton]
      exact Filter.Eventually.of_forall fun _ => Set.injOn_singleton _ _,
      fun _ _ _ _ z _ _ => Filter.Eventually.of_forall fun ω => (hU₂ ω z).injOn,
      fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
  refine ⟨_, P, U₁, U₂, _, _, hrep, fun hS => ?_⟩
  have h2 := hS {p} rfl p (Finset.mem_singleton_self p) (one_pos.trans_eq h1.symm) A₂ 0 1
    (hp 0) (hp 1) 0 (Finset.mem_univ 0)
  have e0 : argmaxEvent (fun ω => U₂ ω 0) A₂.1 0 = Set.univ := by
    ext ω
    simp [argmaxEvent, U₂, A₂]
  have e1 : argmaxEvent (fun ω => U₂ ω 1) A₂.1 0 = ∅ := by
    ext ω
    simp [argmaxEvent, U₂, A₂]
  simp only [hN, e0, e1, ProbabilityTheory.cond_univ, probReal_univ, measureReal_empty] at h2
  exact one_ne_zero h2

/-! ### Example 7.20 -/

omit [MeasurableSpace Ω] in
/-- **The lottery selects the same people** (Strzalecki, p. 111, Example 7.20): with expected
utilities `v` and `λ > 0`, the event that `λ p + (1 - λ) q` is chosen from it and `q` is the event
that `p` is chosen from `p` and `q`. -/
theorem example_7_20_same_event {W : Type*} [DecidableEq (SimpleLottery W)] (v : Ω → W → ℝ)
    {t : unitInterval} (h0 : 0 < (t : ℝ)) (p q : SimpleLottery W) :
    argmaxEvent (fun ω r => SimpleLottery.expect r (v ω)) {SimpleLottery.mix t p q, q}
      (SimpleLottery.mix t p q) =
        argmaxEvent (fun ω r => SimpleLottery.expect r (v ω)) {p, q} p := by
  ext ω
  simp only [argmaxEvent, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, le_refl, true_and, SimpleLottery.expect_mix]
  constructor
  · intro h
    have h1 : (t : ℝ) * q.expect (v ω) ≤ t * p.expect (v ω) := by linarith
    exact le_of_mul_le_mul_left h1 h0
  · intro h
    have h1 := mul_le_mul_of_nonneg_left h h0.le
    linarith

/-- **Example 7.20** (Strzalecki, pp. 110-111, Figure 7.5). School 1 is the alternative `(z₁, A)`
and school 2 the alternative `(z₂, B)`, where `A` and `B` are the menus of care options. In the left
tree the parents choose a school. In the right tree they choose between school 2 and a lottery that
gives school 1 with probability `λ` and school 2 otherwise. With expected utility in period 1:
(i) the lottery is chosen as often as school 1; (ii) after the lottery the choices of those at
school 1 are the same as in the left tree, which is the case of Linear History Independence that the
book mentions; (iii) the choices from `B` of those who chose the lottery and were sent to school 2
are the choices from `B` of the parents who select school 1, which are not observed in the left
tree. -/
theorem example_7_20 [DecidableEq (SimpleLottery (Z × Menu X))] {v : Ω → Z × Menu X → ℝ}
    {t : unitInterval} (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) {z₁ z₂ : Z} {A B : Menu X}
    {s₁ s₂ l : SimpleLottery (Z × Menu X)} (hs₁ : s₁ = SimpleLottery.sure (z₁, A))
    (hs₂ : s₂ = SimpleLottery.sure (z₂, B)) (hl : l = SimpleLottery.mix t s₁ s₂)
    (h : TreeRep {{s₁, s₂}, {l, s₂}} P (fun ω r => SimpleLottery.expect r (v ω)) U₂ ρ₁ ρ₂)
    (hpos : 0 < ρ₁ {s₁, s₂} s₁) :
    ρ₁ {l, s₂} l = ρ₁ {s₁, s₂} s₁ ∧
      (∀ p₂ ∈ A.1, ρ₂ {l, s₂} l z₁ A p₂ = ρ₂ {s₁, s₂} s₁ z₁ A p₂) ∧
      ∀ p₂ ∈ B.1, ρ₂ {l, s₂} l z₂ B p₂ =
        (ProbabilityTheory.cond P
          (argmaxEvent (fun ω r => SimpleLottery.expect r (v ω)) {s₁, s₂} s₁)).real
            (argmaxEvent (fun ω => U₂ ω z₂) B.1 p₂) := by
  have he := example_7_20_same_event v h0 s₁ s₂
  rw [← hl] at he
  have m₁ : ({s₁, s₂} : Finset (SimpleLottery (Z × Menu X))) ∈
      ({{s₁, s₂}, {l, s₂}} : Set (Finset (SimpleLottery (Z × Menu X)))) := Or.inl rfl
  have m₂ : ({l, s₂} : Finset (SimpleLottery (Z × Menu X))) ∈
      ({{s₁, s₂}, {l, s₂}} : Set (Finset (SimpleLottery (Z × Menu X)))) := Or.inr rfl
  have i₁ := Finset.mem_insert_self s₁ {s₂}
  have i₂ := Finset.mem_insert_self l {s₂}
  have e1 : ρ₁ {l, s₂} l = ρ₁ {s₁, s₂} s₁ := by
    rw [h.prob₁ _ m₂ _ i₂, h.prob₁ _ m₁ _ i₁, he]
  have n₁ : 0 ≤ s₁.prob (z₂, B) := s₁.2.1 _
  have n₂ : 0 ≤ s₂.prob (z₁, A) := s₂.2.1 _
  have p₁ : 0 < s₁.prob (z₁, A) := by
    rw [hs₁]
    exact (claim_7_5_one_menu _ _).2 rfl
  have p₂ : 0 < s₂.prob (z₂, B) := by
    rw [hs₂]
    exact (claim_7_5_one_menu _ _).2 rfl
  have l₁ : 0 < l.prob (z₁, A) := by
    rw [hl, SimpleLottery.mix_prob]
    have := mul_pos h0 p₁
    have := mul_nonneg (sub_nonneg.2 h1.le) n₂
    linarith
  have l₂ : 0 < l.prob (z₂, B) := by
    rw [hl, SimpleLottery.mix_prob]
    have := mul_pos (sub_pos.2 h1) p₂
    have := mul_nonneg h0.le n₁
    linarith
  refine ⟨e1, fun y hy => ?_, fun y hy => ?_⟩
  · rw [h.prob₂ _ m₂ _ i₂ (e1 ▸ hpos) z₁ A l₁ y hy, h.prob₂ _ m₁ _ i₁ hpos z₁ A p₁ y hy, he]
  · rw [h.prob₂ _ m₂ _ i₂ (e1 ▸ hpos) z₂ B l₂ y hy, he]

/-- **An instance of Example 7.20** with the numbers of the left panel of Figure 7.5: care options
home `0`, high quality `1`, basic `2`; school 1 has all three and school 2 the first two. Of those
at school 1, `10` percent choose home. The lottery shows that `40` percent of them would choose home
without the basic option. -/
theorem example_7_20_instance : ∃ (P : Measure (Fin 6)) (v : Fin 6 → Fin 2 × Menu (Fin 3) → ℝ)
    (U₂ : Fin 6 → Fin 2 → Fin 3 → ℝ)
    (ρ₁ : Finset (SimpleLottery (Fin 2 × Menu (Fin 3))) → SimpleLottery (Fin 2 × Menu (Fin 3)) → ℝ)
    (ρ₂ : Finset (SimpleLottery (Fin 2 × Menu (Fin 3))) → SimpleLottery (Fin 2 × Menu (Fin 3)) →
      Fin 2 → Menu (Fin 3) → Fin 3 → ℝ) (A B : Menu (Fin 3)) (t : unitInterval)
    (s₁ s₂ l : SimpleLottery (Fin 2 × Menu (Fin 3)))
    (_ : DecidableEq (SimpleLottery (Fin 2 × Menu (Fin 3)))),
    A.1 = {0, 1, 2} ∧ B.1 = {0, 1} ∧ 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ s₁ = SimpleLottery.sure (0, A) ∧
    s₂ = SimpleLottery.sure (1, B) ∧ l = SimpleLottery.mix t s₁ s₂ ∧
    TreeRep {{s₁, s₂}, {l, s₂}} P (fun ω r => SimpleLottery.expect r (v ω)) U₂ ρ₁ ρ₂ ∧
    ρ₁ {s₁, s₂} s₁ = 1 / 2 ∧ ρ₂ {s₁, s₂} s₁ 0 A 0 = 10 / 100 ∧ ρ₂ {s₁, s₂} s₁ 0 A 1 = 30 / 100 ∧
    ρ₂ {s₁, s₂} s₁ 0 A 2 = 60 / 100 ∧ ρ₂ {s₁, s₂} s₂ 1 B 0 = 80 / 100 ∧
    ρ₂ {s₁, s₂} s₂ 1 B 1 = 20 / 100 ∧ ρ₂ {l, s₂} l 1 B 0 = 40 / 100 := by
  classical
  let w : Fin 6 → ℝ := ![1 / 20, 3 / 20, 3 / 20, 3 / 20, 4 / 10, 1 / 10]
  have hw0 : ∀ i, 0 ≤ w i := fun i => by fin_cases i <;> norm_num [w]
  have hw1 : ∑ i, w i = 1 := by
    simp only [w, Fin.sum_univ_six, Matrix.cons_val]
    norm_num
  let P : Measure (Fin 6) := finiteLaw w
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_finiteLaw hw0 hw1
  let A : Menu (Fin 3) := ⟨{0, 1, 2}, Finset.insert_nonempty _ _⟩
  let B : Menu (Fin 3) := ⟨{0, 1}, Finset.insert_nonempty _ _⟩
  let t : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have ht : (t : ℝ) = 1 / 2 := rfl
  let a : Fin 6 → Fin 2 → ℕ := ![![1, 0], ![1, 0], ![1, 0], ![1, 0], ![0, 1], ![0, 1]]
  let b : Fin 6 → Fin 3 → ℕ :=
    ![![2, 1, 0], ![1, 2, 0], ![1, 0, 2], ![0, 1, 2], ![2, 1, 0], ![1, 2, 0]]
  let v : Fin 6 → Fin 2 × Menu (Fin 3) → ℝ := fun i x => a i x.1
  let U₁ : Fin 6 → SimpleLottery (Fin 2 × Menu (Fin 3)) → ℝ := fun i r => r.expect (v i)
  let U₂ : Fin 6 → Fin 2 → Fin 3 → ℝ := fun i _ y => b i y
  let s₁ : SimpleLottery (Fin 2 × Menu (Fin 3)) := SimpleLottery.sure (0, A)
  let s₂ : SimpleLottery (Fin 2 × Menu (Fin 3)) := SimpleLottery.sure (1, B)
  let l := SimpleLottery.mix t s₁ s₂
  have u₁ : ∀ i, U₁ i s₁ = a i 0 := fun i => SimpleLottery.expect_sure _ _
  have u₂ : ∀ i, U₁ i s₂ = a i 1 := fun i => SimpleLottery.expect_sure _ _
  have ul : ∀ i, U₁ i l = 1 / 2 := fun i => by
    have h1 : U₁ i l = t * U₁ i s₁ + (1 - t) * U₁ i s₂ := SimpleLottery.expect_mix _ _ _ _
    rw [h1, u₁, u₂, ht]
    fin_cases i <;> norm_num [a]
  have ha : ∀ i, a i 0 ≠ a i 1 := by decide
  have ha2 : ∀ i, (a i 1 : ℝ) ≠ 1 / 2 := fun i => by fin_cases i <;> norm_num [a]
  have hb : ∀ i, Function.Injective (b i) := by decide
  have hU₂ : ∀ i z, Function.Injective (U₂ i z) := fun i _ x y hxy => hb i (Nat.cast_injective hxy)
  let ρ₁ : Finset (SimpleLottery (Fin 2 × Menu (Fin 3))) →
    SimpleLottery (Fin 2 × Menu (Fin 3)) → ℝ := fun A₁ p₁ => P.real (argmaxEvent U₁ A₁ p₁)
  let ρ₂ : Finset (SimpleLottery (Fin 2 × Menu (Fin 3))) →
      SimpleLottery (Fin 2 × Menu (Fin 3)) → Fin 2 → Menu (Fin 3) → Fin 3 → ℝ :=
    fun A₁ p₁ z A₂ p₂ => (ProbabilityTheory.cond P (argmaxEvent U₁ A₁ p₁)).real
      (argmaxEvent (fun ω => U₂ ω z) A₂.1 p₂)
  have hrep : TreeRep {{s₁, s₂}, {l, s₂}} P U₁ U₂ ρ₁ ρ₂ := by
    refine ⟨hP, measurable_of_countable _, fun _ => measurable_of_countable _, fun A₁ hA₁ =>
      Filter.Eventually.of_forall fun i => ?_, fun _ _ _ _ z _ _ =>
        Filter.Eventually.of_forall fun i => (hU₂ i z).injOn, fun _ _ _ _ => rfl,
        fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
    rcases hA₁ with rfl | hA₁
    · rw [Finset.coe_pair]
      refine (Set.injOn_pair (f := U₁ i)).2 fun he => absurd ?_ (ha i)
      rw [u₁, u₂] at he
      exact Nat.cast_injective he
    · rw [Set.mem_singleton_iff.1 hA₁, Finset.coe_pair]
      refine (Set.injOn_pair (f := U₁ i)).2 fun he => absurd ?_ (ha2 i)
      rw [ul, u₂] at he
      exact he.symm
  have N₁ : argmaxEvent U₁ {s₁, s₂} s₁ = {i | a i 1 ≤ a i 0} := by
    ext i
    simp only [argmaxEvent, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq, le_refl, true_and, u₁, u₂, Nat.cast_le]
  have N₂ : argmaxEvent U₁ {s₁, s₂} s₂ = {i | a i 0 ≤ a i 1} := by
    ext i
    simp only [argmaxEvent, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq, le_refl, and_true, u₁, u₂, Nat.cast_le]
  have Nl : argmaxEvent U₁ {l, s₂} l = {i | a i 1 ≤ a i 0} :=
    (example_7_20_same_event v (by rw [ht]; norm_num) s₁ s₂).trans N₁
  have M : ∀ (z : Fin 2) (C : Menu (Fin 3)) (y : Fin 3),
      argmaxEvent (fun ω => U₂ ω z) C.1 y = {i | ∀ x ∈ C.1, b i x ≤ b i y} := by
    intro z C y
    ext i
    simp only [argmaxEvent, U₂, Set.mem_ofPred_eq, Nat.cast_le]
  have hc : ∀ (p q : Fin 6 → Prop) [DecidablePred p] [DecidablePred q],
      (ProbabilityTheory.cond P {i | p i}).real {i | q i} =
        (∑ i with p i ∧ q i, w i) / ∑ i with p i, w i := by
    intro p q _ _
    rw [measureReal_def, ProbabilityTheory.cond_apply (Set.toFinite _).measurableSet,
      ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul, ← finiteLaw_real_setOf hw0,
      ← finiteLaw_real_setOf hw0]
    rfl
  have f₁ : ∑ i with a i 1 ≤ a i 0, w i = 1 / 2 := by
    refine (Finset.sum_congr (s₂ := {0, 1, 2, 3}) (by decide) fun _ _ => rfl).trans ?_
    simp [w]
    norm_num
  have f₂ : ∑ i with a i 0 ≤ a i 1, w i = 1 / 2 := by
    refine (Finset.sum_congr (s₂ := {4, 5}) (by decide) fun _ _ => rfl).trans ?_
    simp [w]
    norm_num
  have g : ∀ (A₁ : Finset (SimpleLottery (Fin 2 × Menu (Fin 3))))
      (p₁ : SimpleLottery (Fin 2 × Menu (Fin 3))) (z : Fin 2) (C : Menu (Fin 3)) (y : Fin 3)
      (p : Fin 6 → Prop) [DecidablePred p] (T : Finset (Fin 6)) (x : ℝ),
      argmaxEvent U₁ A₁ p₁ = {i | p i} → ∑ i with p i, w i = 1 / 2 →
      (Finset.univ.filter fun i => p i ∧ ∀ x ∈ C.1, b i x ≤ b i y) = T → ∑ i ∈ T, w i = x / 2 →
        ρ₂ A₁ p₁ z C y = x := by
    intro A₁ p₁ z C y p _ T x h1 h2 h3 h4
    change (ProbabilityTheory.cond P (argmaxEvent U₁ A₁ p₁)).real
      (argmaxEvent (fun ω => U₂ ω z) C.1 y) = x
    rw [h1, M z, hc, h2, h3, h4]
    ring
  refine ⟨P, v, U₂, ρ₁, ρ₂, A, B, t, s₁, s₂, l, inferInstance, rfl, rfl, by rw [ht]; norm_num,
    by rw [ht]; norm_num, rfl, rfl, rfl, hrep, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change P.real (argmaxEvent U₁ {s₁, s₂} s₁) = _
    rw [N₁, finiteLaw_real_setOf hw0, f₁]
  · exact g _ _ 0 A _ _ {0} _ N₁ f₁ (by decide) ((Finset.sum_singleton _ _).trans
      (by norm_num [w]))
  · exact g _ _ 0 A _ _ {1} _ N₁ f₁ (by decide) ((Finset.sum_singleton _ _).trans
      (by norm_num [w]))
  · exact g _ _ 0 A _ _ {2, 3} _ N₁ f₁ (by decide) ((Finset.sum_pair (by decide)).trans
      (by norm_num [w]))
  · exact g _ _ 1 B _ _ {4} _ N₂ f₂ (by decide) ((Finset.sum_singleton _ _).trans
      (by simp only [w, Matrix.cons_val]; norm_num))
  · exact g _ _ 1 B _ _ {5} _ N₂ f₂ (by decide) ((Finset.sum_singleton _ _).trans
      (by simp only [w, Matrix.cons_val]; norm_num))
  · exact g _ _ 1 B _ _ {0, 2} _ Nl f₁ (by decide) ((Finset.sum_pair (by decide)).trans
      (by norm_num [w]))

end Strzalecki.DynamicChoice

set_option linter.style.longLine false
#print axioms Strzalecki.DynamicChoice.JointSCF
#print axioms Strzalecki.DynamicChoice.JointSCF.mk
#print axioms Strzalecki.DynamicChoice.JointSCF.P
#print axioms Strzalecki.DynamicChoice.JointSCF.nonneg
#print axioms Strzalecki.DynamicChoice.JointSCF.eq_zero
#print axioms Strzalecki.DynamicChoice.JointSCF.sum_eq_one
#print axioms Strzalecki.DynamicChoice.DynamicSCF
#print axioms Strzalecki.DynamicChoice.DynamicSCF.mk
#print axioms Strzalecki.DynamicChoice.DynamicSCF.first
#print axioms Strzalecki.DynamicChoice.DynamicSCF.second
#print axioms Strzalecki.DynamicChoice.JointSCF.ext_of_mem
#print axioms Strzalecki.DynamicChoice.JointSCF.mk'
#print axioms Strzalecki.DynamicChoice.JointSCF.mk'_apply
#print axioms Strzalecki.DynamicChoice.JointSCF.swap
#print axioms Strzalecki.DynamicChoice.JointSCF.fst
#print axioms Strzalecki.DynamicChoice.JointSCF.snd
#print axioms Strzalecki.DynamicChoice.JointSCF.snd_apply
#print axioms Strzalecki.DynamicChoice.DynamicSCF.joint
#print axioms Strzalecki.DynamicChoice.DynamicSCF.sum_joint
#print axioms Strzalecki.DynamicChoice.FirstMarginality
#print axioms Strzalecki.DynamicChoice.DynamicSCF.firstMarginality
#print axioms Strzalecki.DynamicChoice.JointSCF.eq_zero_of_fst
#print axioms Strzalecki.DynamicChoice.nonempty_scf
#print axioms Strzalecki.DynamicChoice.claim_7_1_dynamic_scf
#print axioms Strzalecki.DynamicChoice.claim_7_1_dynamic_scf_unique
#print axioms Strzalecki.DynamicChoice.DRURep
#print axioms Strzalecki.DynamicChoice.DRURep.mk
#print axioms Strzalecki.DynamicChoice.DRURep.isProb
#print axioms Strzalecki.DynamicChoice.DRURep.measurable₁
#print axioms Strzalecki.DynamicChoice.DRURep.measurable₂
#print axioms Strzalecki.DynamicChoice.DRURep.prob_eq
#print axioms Strzalecki.DynamicChoice.HasDRU
#print axioms Strzalecki.DynamicChoice.DRURep.hasDRU
#print axioms Strzalecki.DynamicChoice.argmaxEvent_singleton
#print axioms Strzalecki.DynamicChoice.DRURep.swap
#print axioms Strzalecki.DynamicChoice.hasDRU_swap
#print axioms Strzalecki.DynamicChoice.DRURep.fst_singleton
#print axioms Strzalecki.DynamicChoice.DRURep.isProper₁
#print axioms Strzalecki.DynamicChoice.DRURep.isProper₂
#print axioms Strzalecki.DynamicChoice.sum_real_inter_argmaxEvent
#print axioms Strzalecki.DynamicChoice.DRURep.fst
#print axioms Strzalecki.DynamicChoice.DRURep.snd
#print axioms Strzalecki.DynamicChoice.DRURep.first
#print axioms Strzalecki.DynamicChoice.claim_7_1_conditional
#print axioms Strzalecki.DynamicChoice.exists_druRep
#print axioms Strzalecki.DynamicChoice.DRURep.unique
#print axioms Strzalecki.DynamicChoice.productSCF
#print axioms Strzalecki.DynamicChoice.claim_7_1_independent
#print axioms Strzalecki.DynamicChoice.claim_7_1_product_representation
#print axioms Strzalecki.DynamicChoice.claim_7_1_independent_iff
#print axioms Strzalecki.DynamicChoice.SDRURep
#print axioms Strzalecki.DynamicChoice.HasSDRU
#print axioms Strzalecki.DynamicChoice.DRURep.sdruRep
#print axioms Strzalecki.DynamicChoice.HasDRU.hasSDRU
#print axioms Strzalecki.DynamicChoice.MarginalConsistency
#print axioms Strzalecki.DynamicChoice.Marginality
#print axioms Strzalecki.DynamicChoice.Marginality.swap
#print axioms Strzalecki.DynamicChoice.claim_7_2_marginal_consistency
#print axioms Strzalecki.DynamicChoice.claim_7_2_marginality
#print axioms Strzalecki.DynamicChoice.claim_7_2_marginal_consistency_necessary
#print axioms Strzalecki.DynamicChoice.JointSupermodularity
#print axioms Strzalecki.DynamicChoice.JointSupermodularity.swap
#print axioms Strzalecki.DynamicChoice.real_inter_supermodular
#print axioms Strzalecki.DynamicChoice.claim_7_2_joint_supermodularity
#print axioms Strzalecki.DynamicChoice.AlphaHistoryIndependence
#print axioms Strzalecki.DynamicChoice.BoundedHistoryDependence
#print axioms Strzalecki.DynamicChoice.claim_A_7_bounded_alpha
#print axioms Strzalecki.DynamicChoice.conditional_difference_bound
#print axioms Strzalecki.DynamicChoice.proposition_A_7_1
#print axioms Strzalecki.DynamicChoice.proposition_A_7_1_alpha
#print axioms Strzalecki.DynamicChoice.claim_7_2_information
#print axioms Strzalecki.DynamicChoice.exists_finite_dru
#print axioms Strzalecki.DynamicChoice.HasDRU.exists_dynamic
#print axioms Strzalecki.DynamicChoice.DynamicSCF.first_eq_pair
#print axioms Strzalecki.DynamicChoice.DynamicSCF.second_eq_div
#print axioms Strzalecki.DynamicChoice.figure72Weight
#print axioms Strzalecki.DynamicChoice.figure72First
#print axioms Strzalecki.DynamicChoice.figure72Second
#print axioms Strzalecki.DynamicChoice.example_7_8
#print axioms Strzalecki.DynamicChoice.example_7_8_mixture
#print axioms Strzalecki.DynamicChoice.claim_7_2_condition_ii
#print axioms Strzalecki.DynamicChoice.claim_7_2_condition_i
#print axioms Strzalecki.DynamicChoice.claim_7_2_axioms_instance
#print axioms Strzalecki.DynamicChoice.linear_system_tfae
#print axioms Strzalecki.DynamicChoice.JointBudgetData
#print axioms Strzalecki.DynamicChoice.JointBudgetData.mk
#print axioms Strzalecki.DynamicChoice.JointBudgetData.P
#print axioms Strzalecki.DynamicChoice.JointBudgetData.nonneg
#print axioms Strzalecki.DynamicChoice.JointBudgetData.sum_eq_one
#print axioms Strzalecki.DynamicChoice.JointSCF.restrict
#print axioms Strzalecki.DynamicChoice.HasDRUOn
#print axioms Strzalecki.DynamicChoice.hasDRUOn_univ
#print axioms Strzalecki.DynamicChoice.JointPreferenceRepOn
#print axioms Strzalecki.DynamicChoice.JointCoherency
#print axioms Strzalecki.DynamicChoice.JointARSP
#print axioms Strzalecki.DynamicChoice.ae_unique_of_cover
#print axioms Strzalecki.DynamicChoice.choiceIndicator_eq_one
#print axioms Strzalecki.DynamicChoice.choiceIndicator_eq_zero
#print axioms Strzalecki.DynamicChoice.eq_of_choiceIndicator_ne_zero
#print axioms Strzalecki.DynamicChoice.HasDRUOn.jointCoherency
#print axioms Strzalecki.DynamicChoice.JointPreferenceRepOn.hasDRUOn
#print axioms Strzalecki.DynamicChoice.sum_choiceIndicator
#print axioms Strzalecki.DynamicChoice.choiceIndicator_nonneg
#print axioms Strzalecki.DynamicChoice.claim_7_2_joint_arsp
#print axioms Strzalecki.DynamicChoice.hasDRU_iff_jointPreferenceRep
#print axioms Strzalecki.DynamicChoice.claim_7_2_joint_arsp_full
#print axioms Strzalecki.DynamicChoice.moebiusSum_congr
#print axioms Strzalecki.DynamicChoice.moebiusSum_finsetSum
#print axioms Strzalecki.DynamicChoice.moebiusSum_sub
#print axioms Strzalecki.DynamicChoice.moebiusSum_comm
#print axioms Strzalecki.DynamicChoice.moebiusSum_real
#print axioms Strzalecki.DynamicChoice.worseSet
#print axioms Strzalecki.DynamicChoice.argmaxEvent_eq_worseSet
#print axioms Strzalecki.DynamicChoice.measurableSet_worseSet
#print axioms Strzalecki.DynamicChoice.exists_scf_scale
#print axioms Strzalecki.DynamicChoice.bmPolynomial_scale
#print axioms Strzalecki.DynamicChoice.exists_weights_of_bm
#print axioms Strzalecki.DynamicChoice.bestEvent_singleton
#print axioms Strzalecki.DynamicChoice.weights_eq_of_unique
#print axioms Strzalecki.DynamicChoice.jointBM
#print axioms Strzalecki.DynamicChoice.jointBM_eq
#print axioms Strzalecki.DynamicChoice.JointBlockMarschak
#print axioms Strzalecki.DynamicChoice.JointBlockMarschak.swap
#print axioms Strzalecki.DynamicChoice.sum_jointBM
#print axioms Strzalecki.DynamicChoice.SDRURep.jointBM_eq
#print axioms Strzalecki.DynamicChoice.claim_7_2_joint_blockMarschak
#print axioms Strzalecki.DynamicChoice.claim_7_2_blockMarschak_supermodular
#print axioms Strzalecki.DynamicChoice.sum_bestEvent_eq
#print axioms Strzalecki.DynamicChoice.claim_7_2_unique_marginal
#print axioms Strzalecki.DynamicChoice.claim_7_2_unique_marginal_second
#print axioms Strzalecki.DynamicChoice.hasDRU_of_isEmpty
#print axioms Strzalecki.DynamicChoice.claim_7_2_three_or_three
#print axioms Strzalecki.DynamicChoice.RegularAfter
#print axioms Strzalecki.DynamicChoice.regularAfter_iff
#print axioms Strzalecki.DynamicChoice.claim_7_2_conditional_regularity
#print axioms Strzalecki.DynamicChoice.claim_7_2_marginal_regularity
#print axioms Strzalecki.DynamicChoice.claim_7_2_conditional_supermodularity_printed_false
#print axioms Strzalecki.DynamicChoice.bmPolynomial_nonneg_of_monotone
#print axioms Strzalecki.DynamicChoice.jointBlockMarschak_of_card_le_three
#print axioms Strzalecki.DynamicChoice.proposition_7_7_regular
#print axioms Strzalecki.DynamicChoice.regularAfter_of_card_le_two
#print axioms Strzalecki.DynamicChoice.proposition_7_7
#print axioms Strzalecki.DynamicChoice.proposition_7_7_printed_false
#print axioms Strzalecki.DynamicChoice.proposition_7_7_instance
#print axioms Strzalecki.DynamicChoice.exists_sdruRep
#print axioms Strzalecki.DynamicChoice.SDRURep.hasSDRU
#print axioms Strzalecki.DynamicChoice.exists_finite_sdru
#print axioms Strzalecki.DynamicChoice.SDRURep.sum_second
#print axioms Strzalecki.DynamicChoice.HasSDRU.firstMarginality
#print axioms Strzalecki.DynamicChoice.claim_7_4_conditional
#print axioms Strzalecki.DynamicChoice.example_7_1_persistent
#print axioms Strzalecki.DynamicChoice.example_7_1_habit
#print axioms Strzalecki.DynamicChoice.sq_integral_le
#print axioms Strzalecki.DynamicChoice.claim_7_1_random_effects_dru
#print axioms Strzalecki.DynamicChoice.claim_7_1_random_effects
#print axioms Strzalecki.DynamicChoice.claim_7_1_independence_converse_false
#print axioms Strzalecki.DynamicChoice.claim_7_1_serial_correlation
#print axioms Strzalecki.DynamicChoice.example_7_17_assignment
#print axioms Strzalecki.DynamicChoice.example_7_17
#print axioms Strzalecki.DynamicChoice.example_7_17_instance
#print axioms Strzalecki.DynamicChoice.example_7_17_not_identified
#print axioms Strzalecki.DynamicChoice.fourFirst
#print axioms Strzalecki.DynamicChoice.fourSecond
#print axioms Strzalecki.DynamicChoice.fourCount
#print axioms Strzalecki.DynamicChoice.fourCount_first
#print axioms Strzalecki.DynamicChoice.fourCount_second
#print axioms Strzalecki.DynamicChoice.DRURep.ae_not_of_eq_zero
#print axioms Strzalecki.DynamicChoice.claim_7_2_four_by_four
#print axioms Strzalecki.DynamicChoice.example_7_15
#print axioms Strzalecki.DynamicChoice.matchWeight
#print axioms Strzalecki.DynamicChoice.strategyValue
#print axioms Strzalecki.DynamicChoice.sum_profiles
#print axioms Strzalecki.DynamicChoice.strategyValue_eq
#print axioms Strzalecki.DynamicChoice.example_7_16_optimal
#print axioms Strzalecki.DynamicChoice.example_7_16
#print axioms Strzalecki.DynamicChoice.example_7_18
#print axioms Strzalecki.DynamicChoice.example_7_20_limited
#print axioms Strzalecki.DynamicChoice.expectedUtility
#print axioms Strzalecki.DynamicChoice.argmaxEvent_expectedUtility
#print axioms Strzalecki.DynamicChoice.measurable_expectedUtility
#print axioms Strzalecki.DynamicChoice.DREURep
#print axioms Strzalecki.DynamicChoice.DREURep.mk
#print axioms Strzalecki.DynamicChoice.DREURep.measurable₁
#print axioms Strzalecki.DynamicChoice.DREURep.measurable₂
#print axioms Strzalecki.DynamicChoice.DREURep.rep
#print axioms Strzalecki.DynamicChoice.sureLottery
#print axioms Strzalecki.DynamicChoice.nonempty_lottery
#print axioms Strzalecki.DynamicChoice.measurableSet_of_optAlgebra
#print axioms Strzalecki.DynamicChoice.isFinAddProb_real
#print axioms Strzalecki.DynamicChoice.expectedUtility_axioms
#print axioms Strzalecki.DynamicChoice.claim_7_3_conditional
#print axioms Strzalecki.DynamicChoice.LinearHistoryIndependence
#print axioms Strzalecki.DynamicChoice.StrongLinearHistoryIndependence
#print axioms Strzalecki.DynamicChoice.sum_mixSet_singleton
#print axioms Strzalecki.DynamicChoice.mix_symm
#print axioms Strzalecki.DynamicChoice.mixSet_symm
#print axioms Strzalecki.DynamicChoice.claim_7_3_same_event
#print axioms Strzalecki.DynamicChoice.claim_7_3_strong_linear_history_independence
#print axioms Strzalecki.DynamicChoice.claim_7_3_strong_implies_linear
#print axioms Strzalecki.DynamicChoice.claim_7_3_linear_history_independence
#print axioms Strzalecki.DynamicChoice.claim_7_3_strong_implies_marginal
#print axioms Strzalecki.DynamicChoice.claim_7_3_joint_form
#print axioms Strzalecki.DynamicChoice.lottery_two_ne
#print axioms Strzalecki.DynamicChoice.claim_7_3_instance
#print axioms Strzalecki.DynamicChoice.mixSet_ne_sure
#print axioms Strzalecki.DynamicChoice.claim_7_3_strong_not_marginal
#print axioms Strzalecki.DynamicChoice.SimpleLottery
#print axioms Strzalecki.DynamicChoice.SimpleLottery.prob
#print axioms Strzalecki.DynamicChoice.SimpleLottery.sure
#print axioms Strzalecki.DynamicChoice.SimpleLottery.ext_prob
#print axioms Strzalecki.DynamicChoice.SimpleLottery.sum_prob
#print axioms Strzalecki.DynamicChoice.SimpleLottery.mix
#print axioms Strzalecki.DynamicChoice.SimpleLottery.mix_prob
#print axioms Strzalecki.DynamicChoice.SimpleLottery.expect
#print axioms Strzalecki.DynamicChoice.SimpleLottery.expect_sure
#print axioms Strzalecki.DynamicChoice.SimpleLottery.expect_mix
#print axioms Strzalecki.DynamicChoice.SimpleLottery.prod
#print axioms Strzalecki.DynamicChoice.TreeOutcome
#print axioms Strzalecki.DynamicChoice.TreeMenu
#print axioms Strzalecki.DynamicChoice.simpleTree
#print axioms Strzalecki.DynamicChoice.claim_7_5_simple_domain
#print axioms Strzalecki.DynamicChoice.claim_7_5_one_menu
#print axioms Strzalecki.DynamicChoice.sum_real_argmaxEvent_of_injOn
#print axioms Strzalecki.DynamicChoice.TreeRep
#print axioms Strzalecki.DynamicChoice.TreeRep.mk
#print axioms Strzalecki.DynamicChoice.TreeRep.isProb
#print axioms Strzalecki.DynamicChoice.TreeRep.measurable₁
#print axioms Strzalecki.DynamicChoice.TreeRep.measurable₂
#print axioms Strzalecki.DynamicChoice.TreeRep.injOn₁
#print axioms Strzalecki.DynamicChoice.TreeRep.injOn₂
#print axioms Strzalecki.DynamicChoice.TreeRep.prob₁
#print axioms Strzalecki.DynamicChoice.TreeRep.prob₂
#print axioms Strzalecki.DynamicChoice.TreeRep.sum_eq_one
#print axioms Strzalecki.DynamicChoice.claim_7_5_consumption_history
#print axioms Strzalecki.DynamicChoice.StateIndependence
#print axioms Strzalecki.DynamicChoice.axiom_7_19_necessary
#print axioms Strzalecki.DynamicChoice.axiom_7_19_habit
#print axioms Strzalecki.DynamicChoice.example_7_20_same_event
#print axioms Strzalecki.DynamicChoice.example_7_20
#print axioms Strzalecki.DynamicChoice.example_7_20_instance
