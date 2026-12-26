/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Integral
import BorgersScreening.NonlinearPricing

/-!
# Nonlinear pricing with random quantities

Börgers, Section 2.3, p. 19 and note 7, p. 30. The book considers only deterministic quantities and
cites a proof that this is without loss of optimality under Assumption 2.1. Here a mechanism may
give each type a lottery over quantities. Replacing every lottery by its certainty equivalent leaves
all incentives unchanged and saves costs, so deterministic mechanisms suffice even without
Assumption 2.1.
-/

namespace Borgers.Screening

open MeasureTheory

/-- A direct mechanism with random quantities: each type `θ` of `S` gets a quantity drawn from the
probability distribution `κ θ` on `[0, ∞)`, with a finite mean, and pays `t θ`. -/
structure NonlinearStochasticMechanism (S : Set ℝ) where
  κ : ℝ → Measure ℝ
  t : ℝ → ℝ
  prob : ∀ θ ∈ S, IsProbabilityMeasure (κ θ)
  nonneg : ∀ θ ∈ S, ∀ᵐ q ∂(κ θ), 0 ≤ q
  mean : ∀ θ ∈ S, Integrable (fun q => q) (κ θ)

/-- Incentive compatibility with random quantities. -/
def NonlinearStochasticIC {S : Set ℝ} (ν : ℝ → ℝ) (m : NonlinearStochasticMechanism S) : Prop :=
  ∀ θ ∈ S, ∀ θ' ∈ S, θ * (∫ q, ν q ∂(m.κ θ')) - m.t θ' ≤ θ * (∫ q, ν q ∂(m.κ θ)) - m.t θ

/-- Individual rationality with random quantities. -/
def NonlinearStochasticIR {S : Set ℝ} (ν : ℝ → ℝ) (m : NonlinearStochasticMechanism S) : Prop :=
  ∀ θ ∈ S, 0 ≤ θ * (∫ q, ν q ∂(m.κ θ)) - m.t θ

/-- Expected profit with random quantities. -/
noncomputable def nonlinearStochasticProfit {S : Set ℝ} (f : ℝ → ℝ) (c : ℝ)
    (m : NonlinearStochasticMechanism S) : ℝ :=
  ∫ θ in S, (m.t θ - c * ∫ q, q ∂(m.κ θ)) * f θ

/-- A concave utility with `ν(0) = 0` grows at most linearly: `ν(q) ≤ ν(1) (1 + q)`. -/
theorem nonlinear_utility_le_affine {ν : ℝ → ℝ} (hν : NonlinearUtility ν) {q : ℝ} (hq : 0 ≤ q) :
    ν q ≤ ν 1 * (1 + q) := by
  have h1 : 0 ≤ ν 1 := hν.nonneg zero_le_one
  rcases le_or_gt q 1 with h | h
  · have := hν.strictMono.monotoneOn (Set.mem_Ici.2 hq) (Set.mem_Ici.2 zero_le_one) h
    nlinarith
  · have hq0 : 0 < q := by linarith
    have h2 := hν.strictConcave.concaveOn.2 (Set.mem_Ici.2 hq) (Set.mem_Ici.2 (le_refl (0 : ℝ)))
      (inv_nonneg.2 hq) (sub_nonneg.2 (inv_le_one_of_one_le₀ h.le)) (by ring)
    simp only [smul_eq_mul, hν.zero, mul_zero, add_zero, inv_mul_cancel₀ hq0.ne'] at h2
    have h3 : ν q ≤ q * ν 1 := by
      have := mul_le_mul_of_nonneg_left h2 hq
      rwa [← mul_assoc, mul_inv_cancel₀ hq0.ne', one_mul] at this
    nlinarith

/-- **Certainty equivalent.** For a lottery on `[0, ∞)` with finite mean there is a sure quantity
with the same utility `ν`, and it is at most the mean of the lottery. -/
theorem nonlinear_certainty_equivalent {ν : ℝ → ℝ} (hν : NonlinearUtility ν) (κ : Measure ℝ)
    [IsProbabilityMeasure κ] (h0 : ∀ᵐ q ∂κ, 0 ≤ q) (hm : Integrable (fun q => q) κ) :
    ∃ q, 0 ≤ q ∧ ν q = ∫ x, ν x ∂κ ∧ q ≤ ∫ x, x ∂κ := by
  have hmem : ∀ᵐ q ∂κ, q ∈ Set.Ici (0 : ℝ) := h0
  have hmeas : AEStronglyMeasurable ν κ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hmem]
    exact hν.cont.aestronglyMeasurable measurableSet_Ici
  have hi : Integrable ν κ := by
    refine Integrable.mono' (((integrable_const (1 : ℝ)).add hm).const_mul (ν 1)) hmeas ?_
    filter_upwards [h0] with q hq
    rw [Real.norm_of_nonneg (hν.nonneg hq)]
    exact nonlinear_utility_le_affine hν hq
  have hE : 0 ≤ ∫ x, x ∂κ := integral_nonneg_of_ae h0
  have hW : 0 ≤ ∫ x, ν x ∂κ := integral_nonneg_of_ae (by
    filter_upwards [h0] with q hq using hν.nonneg hq)
  have hJ : ∫ x, ν x ∂κ ≤ ν (∫ x, x ∂κ) :=
    hν.strictConcave.concaveOn.le_map_integral hν.cont isClosed_Ici hmem hm hi
  obtain ⟨q, hq, he⟩ := intermediate_value_Icc hE (hν.cont.mono Set.Icc_subset_Ici_self)
    (show ∫ x, ν x ∂κ ∈ Set.Icc (ν 0) (ν (∫ x, x ∂κ)) from ⟨by rwa [hν.zero], hJ⟩)
  exact ⟨q, hq.1, he, hq.2⟩

/-- **Deterministic mechanisms suffice** (Börgers, note 7, p. 30, stated there under Assumption 2.1
with a reference). For every incentive-compatible and individually rational mechanism with random
quantities whose expected profit exists there is a deterministic one with the same transfers, the
same utility for every type, and at least the same expected profit. Assumption 2.1 is not needed. -/
theorem claim_2_3_deterministic {ν f : ℝ → ℝ} {c lo hi : ℝ} (h : NonlinearModel ν f c lo hi)
    (m : NonlinearStochasticMechanism (Set.Icc lo hi)) (hIC : NonlinearStochasticIC ν m)
    (hIR : NonlinearStochasticIR ν m)
    (hP : IntegrableOn (fun θ => (m.t θ - c * ∫ q, q ∂(m.κ θ)) * f θ) (Set.Icc lo hi)) :
    ∃ d : NonlinearMechanism (Set.Icc lo hi), d.t = m.t ∧
      (∀ θ ∈ Set.Icc lo hi, ν (d.q θ) = ∫ q, ν q ∂(m.κ θ)) ∧ NonlinearIC ν d ∧ NonlinearIR ν d ∧
      nonlinearStochasticProfit f c m ≤ nonlinearProfit f c d := by
  have hex : ∀ θ ∈ Set.Icc lo hi,
      ∃ q, 0 ≤ q ∧ ν q = ∫ x, ν x ∂(m.κ θ) ∧ q ≤ ∫ x, x ∂(m.κ θ) := fun θ hθ => by
    have := m.prob θ hθ
    exact nonlinear_certainty_equivalent h.utility (m.κ θ) (m.nonneg θ hθ) (m.mean θ hθ)
  choose! q hq0 hq1 hq2 using hex
  have hdIC : NonlinearIC ν (⟨q, m.t, hq0⟩ : NonlinearMechanism (Set.Icc lo hi)) := by
    intro θ hθ θ' hθ'
    simp only
    rw [hq1 θ hθ, hq1 θ' hθ']
    exact hIC θ hθ θ' hθ'
  refine ⟨⟨q, m.t, hq0⟩, rfl, hq1, hdIC, fun θ hθ => ?_, ?_⟩
  · simp only
    rw [hq1 θ hθ]
    exact hIR θ hθ
  · refine setIntegral_mono_on hP
      (nonlinear_profit_integrable h.utility h.density.integrable hdIC) measurableSet_Icc
      fun θ hθ => ?_
    have := mul_le_mul_of_nonneg_left (hq2 θ hθ) h.cost_pos.le
    exact mul_le_mul_of_nonneg_right (by linarith) (h.density.pos θ hθ).le

/-- **The mechanism of Proposition 2.6 is optimal among mechanisms with random quantities**
(Börgers, note 7, p. 30). -/
theorem claim_2_3_note_7 {ν f : ℝ → ℝ} {c lo hi : ℝ} (h : NonlinearModel ν f c lo hi)
    (hreg : NonlinearRegular f lo hi) (ms : NonlinearMechanism (Set.Icc lo hi))
    (hfoc : ∀ θ ∈ Set.Icc lo hi,
      NonlinearFOC ν c (θ - (1 - ∫ x in lo..θ, f x) / f θ) (ms.q θ))
    (ht : ∀ θ ∈ Set.Icc lo hi, ms.t θ = θ * ν (ms.q θ) - ∫ x in lo..θ, ν (ms.q x))
    (m : NonlinearStochasticMechanism (Set.Icc lo hi)) (hIC : NonlinearStochasticIC ν m)
    (hIR : NonlinearStochasticIR ν m)
    (hP : IntegrableOn (fun θ => (m.t θ - c * ∫ q, q ∂(m.κ θ)) * f θ) (Set.Icc lo hi)) :
    nonlinearStochasticProfit f c m ≤ nonlinearProfit f c ms := by
  obtain ⟨d, -, -, h1, h2, h3⟩ := claim_2_3_deterministic h m hIC hIR hP
  exact h3.trans ((proposition_2_6_general h hreg ms hfoc ht).2.2.2 d h1 h2).1

/-- A deterministic mechanism as one with random quantities. -/
noncomputable def nonlinearDirac {S : Set ℝ} (m : NonlinearMechanism S) :
    NonlinearStochasticMechanism S where
  κ θ := Measure.dirac (m.q θ)
  t := m.t
  prob _ _ := inferInstance
  nonneg θ hθ := by rw [ae_dirac_eq]; exact m.q_nonneg θ hθ
  mean _ _ := integrable_dirac (by simp)

/-- The embedding of deterministic mechanisms preserves incentives and expected profit. -/
theorem nonlinearDirac_spec {S : Set ℝ} {ν f : ℝ → ℝ} {c : ℝ} (m : NonlinearMechanism S) :
    (NonlinearStochasticIC ν (nonlinearDirac m) ↔ NonlinearIC ν m) ∧
      (NonlinearStochasticIR ν (nonlinearDirac m) ↔ NonlinearIR ν m) ∧
      nonlinearStochasticProfit f c (nonlinearDirac m) = nonlinearProfit f c m := by
  simp [NonlinearStochasticIC, NonlinearIC, NonlinearStochasticIR, NonlinearIR,
    nonlinearStochasticProfit, nonlinearProfit, nonlinearDirac, integral_dirac]

end Borgers.Screening
