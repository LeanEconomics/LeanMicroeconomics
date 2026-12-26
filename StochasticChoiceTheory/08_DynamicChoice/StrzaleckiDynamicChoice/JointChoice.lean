/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiRandomUtility.AxiomsCoherency
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic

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
