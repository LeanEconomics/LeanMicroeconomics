/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiDynamicChoice.JointChoice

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
