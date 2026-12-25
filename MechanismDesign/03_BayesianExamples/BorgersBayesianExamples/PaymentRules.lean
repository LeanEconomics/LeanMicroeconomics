/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.BayesianRevelation

/-!
# Payment rules and revenue equivalence for indirect mechanisms

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.2.3 (pp. 37-39).

* `claim_3_2_payments_not_unique`: different payment rules `t_i` lead to the same `T_i`.
* `claim_3_2_revenue_equivalence_indirect`: two indirect mechanisms with equilibria that lead to the
  same interim probabilities of getting the good and the same expected payment of the lowest types
  lead to the same interim expected payments of all types and to the same expected revenue.
* `claim_3_2_choice_of_payments`: for a rule with increasing `Q_i` the seller can choose the interim
  expected payments of the lowest types freely; they and the rule determine expected revenue.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → TypeDensity}

/-- Börgers, p. 37: the interim expected payments `T_i` do not determine the payment rules `t_i`. If
`θ_j - E[θ_j]`, for another agent `j`, is added to `t_i`, the payments change at every type vector
with `θ_j ≠ E[θ_j]`, but the interim expected payments of all agents stay the same. -/
theorem claim_3_2_payments_not_unique {K : DirectMechanism ι} (hK : K.IsAdmissible D) {i j : ι}
    (hij : j ≠ i) : ∃ K' : DirectMechanism ι, K'.IsAdmissible D ∧ K'.q = K.q ∧
      (∀ k, ∀ z ∈ Set.Icc (D k).lo (D k).hi, K'.T D k z = K.T D k z) ∧
      ∀ θ, θ j ≠ ∫ x, x ∂(D j).measure → K'.t θ i ≠ K.t θ i := by
  have := isProbabilityMeasure_prior D
  set e := ∫ x, x ∂(D j).measure with he
  set K' : DirectMechanism ι :=
    ⟨K.q, fun θ k => K.t θ k + if k = i then θ j - e else 0⟩ with hK'
  have hmp := measurePreserving_type D j
  have h0 : Integrable (fun θ : ι → ℝ => θ j) (prior D) :=
    hmp.integrable_comp_of_integrable (integrable_id_type (D j))
  have h1 : Integrable (fun θ : ι → ℝ => θ j - e) (prior D) := h0.sub (integrable_const e)
  have h2 : ∫ θ, (θ j - e) ∂prior D = 0 := by
    have h3 : ∫ θ : ι → ℝ, θ j ∂prior D = e := by
      rw [he, ← hmp.map_eq]
      exact (integral_map (f := fun x : ℝ => x) hmp.measurable.aemeasurable
        continuous_id.aestronglyMeasurable).symm
    rw [integral_sub h0 (integrable_const e), h3]
    simp
  have hsec : ∀ k z (y : ι → ℝ), K'.t (Function.update y k z) k =
      K.t (Function.update y k z) k + if k = i then y j - e else 0 := fun k z y => by
    by_cases h : k = i
    · subst h
      simp only [hK', ↓reduceIte, Function.update_of_ne hij]
    · simp only [hK', h, ↓reduceIte]
  have h4 : ∀ k, Integrable (fun y : ι → ℝ => if k = i then y j - e else 0) (prior D) ∧
      ∫ y : ι → ℝ, (if k = i then y j - e else 0) ∂prior D = 0 := fun k => by
    by_cases h : k = i
    · simp only [h, ↓reduceIte]; exact ⟨h1, h2⟩
    · simp [h]
  refine ⟨K', ⟨hK.rule, fun k => (hK.measurable_t k).add ?_, fun k =>
    (hK.integrable_t k).add (h4 k).1, fun k z hz => ?_⟩, rfl, fun k z hz => ?_, fun θ hθ h => ?_⟩
  · by_cases h : k = i
    · simp only [h, ↓reduceIte]; exact (measurable_pi_apply (X := fun _ : ι => ℝ) j).sub_const e
    · simp only [h, ↓reduceIte]; exact measurable_const
  · simp only [hsec]
    exact (hK.interim_t k z hz).add (h4 k).1
  · simp only [DirectMechanism.T, hsec]
    rw [integral_add (hK.interim_t k z hz) (h4 k).1, (h4 k).2, add_zero]
  · simp only [hK', ↓reduceIte, add_eq_left] at h
    exact hθ (sub_eq_zero.1 h)

/-- **Revenue equivalence for indirect mechanisms** (Börgers, pp. 37-38). Let `β₁` and `β₂` be
Bayesian Nash equilibria of two mechanisms, with the same interim probability of getting the good
for each type of each buyer and with the same expected payment of the lowest type of each buyer.
Then all types' interim expected payments are the same, and so is the expected revenue. -/
theorem claim_3_2_revenue_equivalence_indirect {B₁ B₂ : ι → Type*}
    {Γ₁ : Krishna.MechanismDesign.Mechanism B₁} {Γ₂ : Krishna.MechanismDesign.Mechanism B₂}
    {β₁ : ∀ i, ℝ → B₁ i} {β₂ : ∀ i, ℝ → B₂ i} {K₁ K₂ : DirectMechanism ι}
    (h₁ : Γ₁.IsEquilibrium (env D) β₁) (h₂ : Γ₂.IsEquilibrium (env D) β₂)
    (e₁ : K₁ = ⟨fun θ => Γ₁.alloc fun j => β₁ j (θ j), fun θ => Γ₁.pay fun j => β₁ j (θ j)⟩)
    (e₂ : K₂ = ⟨fun θ => Γ₂.alloc fun j => β₂ j (θ j), fun θ => Γ₂.pay fun j => β₂ j (θ j)⟩)
    (a₁ : K₁.IsAdmissible D) (a₂ : K₂.IsAdmissible D)
    (hQ : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, K₁.Q D i x = K₂.Q D i x)
    (hT : ∀ i, K₁.T D i (D i).lo = K₂.T D i (D i).lo) :
    (∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, K₁.T D i x = K₂.T D i x) ∧
      K₁.revenue D = K₂.revenue D := by
  have hIC : K₁.IsIC D ∧ K₂.IsIC D := by
    obtain ⟨L₁, i1, j1, -⟩ := proposition_3_1_pure h₁ (e₁ ▸ a₁)
    obtain ⟨L₂, i2, j2, -⟩ := proposition_3_1_pure h₂ (e₂ ▸ a₂)
    have k1 : L₁ = K₁ := by
      rw [e₁, DirectMechanism.mk.injEq]
      exact ⟨funext fun θ => (j1 θ).1, funext fun θ => (j1 θ).2⟩
    have k2 : L₂ = K₂ := by
      rw [e₂, DirectMechanism.mk.injEq]
      exact ⟨funext fun θ => (j2 θ).1, funext fun θ => (j2 θ).2⟩
    exact ⟨k1 ▸ i1, k2 ▸ i2⟩
  have h := DirectMechanism.revenue_equivalence hIC.1 hIC.2 hQ hT
  exact ⟨h.1, h.2 a₁ a₂⟩

/-- Börgers, pp. 38-39: let `q` be an admissible rule with increasing `Q_i`. For every choice `τ_i`
of the interim expected payments of the lowest types there is a payment rule that makes `q`
incentive compatible with `T_i(lo_i) = τ_i`, and all such payment rules lead to the same expected
revenue. -/
theorem claim_3_2_choice_of_payments {q : (ι → ℝ) → ι → ℝ} (hq : IsAdmissibleRule D q)
    (hm : ∀ i, MonotoneOn (interimAlloc D q i) (Set.Icc (D i).lo (D i).hi)) (τ : ι → ℝ) :
    (∃ K : DirectMechanism ι, K.q = q ∧ K.IsAdmissible D ∧ K.IsIC D ∧
      ∀ i, K.T D i (D i).lo = τ i) ∧
    ∀ K K' : DirectMechanism ι, K.q = q → K'.q = q → K.IsAdmissible D → K'.IsAdmissible D →
      K.IsIC D → K'.IsIC D → (∀ i, K.T D i (D i).lo = τ i) → (∀ i, K'.T D i (D i).lo = τ i) →
      K.revenue D = K'.revenue D := by
  set u : ι → ℝ := fun i => (D i).lo * interimAlloc D q i (D i).lo - τ i
  refine ⟨⟨canonical D q u, rfl, hq.canonical_isAdmissible u, canonical_isIC D hm u, fun i => ?_⟩,
    fun K K' e e' a a' c c' t t' => ?_⟩
  · rw [(canonical_interim D q u i (lo_mem _)).1, intervalIntegral.integral_same]
    simp only [u]; ring
  · refine (DirectMechanism.revenue_equivalence c c' (fun i x _ => ?_)
      fun i => (t i).trans (t' i).symm).2 a a'
    rw [DirectMechanism.Q, DirectMechanism.Q, e, e']

end Borgers.BayesianExamples
