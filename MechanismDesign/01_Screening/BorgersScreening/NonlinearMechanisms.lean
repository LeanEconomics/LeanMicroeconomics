/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import MWGMechanismDesign.LinearBIC

/-!
# Nonlinear pricing: direct mechanisms

Börgers, Section 2.3, pp. 18-20 and Problem (e), p. 30. A monopolist sells a divisible good to one
buyer with utility `θ ν(q) - t`. This module has the assumptions on `ν`, the direct mechanisms
of Definition 2.5, incentive compatibility and individual rationality, the revelation principle for
this model, and the characterisations (2.18) and (2.19), which the book states without proof.

The set of types is an interval `S` with least element `lo`. The book has `S = [lo, hi]`;
Problem (d) needs `S = [0, ∞)`, so both are covered.

Example 2.1 and Problem (d) use utilities whose slope at zero is infinite, which the book's
assumption of differentiability at every `q ≥ 0` excludes. `NonlinearUtility` is the weaker
bundle that covers them; `NonlinearSmoothUtility` is the bundle as printed and implies it.
-/

namespace Borgers.Screening

open MeasureTheory

/-- The properties of the utility function `ν` used in Section 2.3: `ν(0) = 0`, and `ν` is
continuous, strictly increasing and strictly concave on `[0, ∞)`, and differentiable at every
positive quantity. The slope at zero may be infinite. -/
structure NonlinearUtility (ν : ℝ → ℝ) : Prop where
  zero : ν 0 = 0
  cont : ContinuousOn ν (Set.Ici 0)
  strictMono : StrictMonoOn ν (Set.Ici 0)
  strictConcave : StrictConcaveOn ℝ (Set.Ici 0) ν
  diff : ∀ q, 0 < q → DifferentiableAt ℝ ν q

/-- The assumptions on `ν` as printed on p. 18: `ν(0) = 0`, and `ν` is twice differentiable on
`[0, ∞)` (one-sided at zero) with first derivative `ν₁ > 0` and second derivative `ν₂ < 0`. -/
structure NonlinearSmoothUtility (ν ν₁ ν₂ : ℝ → ℝ) : Prop where
  zero : ν 0 = 0
  deriv₁ : ∀ q, 0 ≤ q → HasDerivWithinAt ν (ν₁ q) (Set.Ici 0) q
  deriv₂ : ∀ q, 0 ≤ q → HasDerivWithinAt ν₁ (ν₂ q) (Set.Ici 0) q
  pos : ∀ q, 0 ≤ q → 0 < ν₁ q
  neg : ∀ q, 0 ≤ q → ν₂ q < 0

/-- At a positive quantity the one-sided derivative is the derivative. -/
theorem NonlinearSmoothUtility.hasDerivAt {ν ν₁ ν₂ : ℝ → ℝ} (h : NonlinearSmoothUtility ν ν₁ ν₂)
    {q : ℝ} (hq : 0 < q) : HasDerivAt ν (ν₁ q) q :=
  (h.deriv₁ q hq.le).hasDerivAt (Ici_mem_nhds hq)

/-- The marginal utility `ν₁` is continuous on `[0, ∞)`. -/
theorem NonlinearSmoothUtility.continuousOn₁ {ν ν₁ ν₂ : ℝ → ℝ}
    (h : NonlinearSmoothUtility ν ν₁ ν₂) : ContinuousOn ν₁ (Set.Ici 0) :=
  fun q hq => (h.deriv₂ q hq).continuousWithinAt

/-- (Börgers, p. 23.) The marginal utility `ν₁` is strictly decreasing on `[0, ∞)`. -/
theorem NonlinearSmoothUtility.strictAntiOn₁ {ν ν₁ ν₂ : ℝ → ℝ}
    (h : NonlinearSmoothUtility ν ν₁ ν₂) : StrictAntiOn ν₁ (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) h.continuousOn₁ fun q hq => ?_
  rw [interior_Ici] at hq
  rw [((h.deriv₂ q (le_of_lt hq)).hasDerivAt (Ici_mem_nhds hq)).deriv]
  exact h.neg q (le_of_lt hq)

/-- The printed assumptions on `ν` imply the weaker bundle used in the proofs. -/
theorem NonlinearSmoothUtility.toUtility {ν ν₁ ν₂ : ℝ → ℝ} (h : NonlinearSmoothUtility ν ν₁ ν₂) :
    NonlinearUtility ν := by
  have hc : ContinuousOn ν (Set.Ici 0) := fun q hq => (h.deriv₁ q hq).continuousWithinAt
  refine ⟨h.zero, hc, ?_, ?_, fun q hq => (h.hasDerivAt hq).differentiableAt⟩
  · refine strictMonoOn_of_deriv_pos (convex_Ici 0) hc fun q hq => ?_
    rw [interior_Ici] at hq
    rw [(h.hasDerivAt hq).deriv]
    exact h.pos q (le_of_lt hq)
  · refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) hc ?_
    rw [interior_Ici]
    intro x hx y hy hxy
    rw [(h.hasDerivAt hx).deriv, (h.hasDerivAt hy).deriv]
    exact h.strictAntiOn₁ (Set.mem_Ici.2 (le_of_lt hx)) (Set.mem_Ici.2 (le_of_lt hy)) hxy

/-- Utility from a nonnegative quantity is nonnegative. -/
theorem NonlinearUtility.nonneg {ν : ℝ → ℝ} (h : NonlinearUtility ν) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ ν q := by
  have := h.strictMono.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hq) hq
  rwa [h.zero] at this

/-- A concrete instance of the printed assumptions: `ν(q) = 1 - 1 / (1 + q)`. -/
theorem nonlinearSmoothUtility_instance :
    NonlinearSmoothUtility (fun q => 1 - (1 + q)⁻¹) (fun q => ((1 + q) ^ 2)⁻¹)
      (fun q => -2 * ((1 + q) ^ 3)⁻¹) where
  zero := by norm_num
  deriv₁ q hq := by
    have h1 : (1 + q) ≠ 0 := by linarith
    have h := (((hasDerivAt_id q).const_add 1).inv h1).const_sub 1
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [id]
    field_simp
  deriv₂ q hq := by
    have h1 : (1 + q) ≠ 0 := by linarith
    have h := (((hasDerivAt_id q).const_add 1).pow 2).inv (pow_ne_zero 2 h1)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [id, Pi.pow_apply]
    field_simp
    norm_num
    ring
  pos q hq := by positivity
  neg q hq := by
    have : 0 < ((1 + q) ^ 3)⁻¹ := by positivity
    linarith

/-- An interval of types with least element `lo`. -/
structure NonlinearTypeSet (S : Set ℝ) (lo : ℝ) : Prop where
  lo_mem : lo ∈ S
  lo_le : ∀ θ ∈ S, lo ≤ θ
  ord : S.OrdConnected

/-- The book's set of types `[lo, hi]`. -/
theorem nonlinearTypeSet_Icc {lo hi : ℝ} (h : lo ≤ hi) : NonlinearTypeSet (Set.Icc lo hi) lo :=
  ⟨⟨le_rfl, h⟩, fun _ hθ => hθ.1, Set.ordConnected_Icc⟩

/-- The unbounded set of types `[lo, ∞)` of Problem (d). -/
theorem nonlinearTypeSet_Ici (lo : ℝ) : NonlinearTypeSet (Set.Ici lo) lo :=
  ⟨Set.mem_Ici.2 le_rfl, fun _ hθ => hθ, Set.ordConnected_Ici⟩

/-- Every type below a given type, down to `lo`, belongs to the type set. -/
theorem NonlinearTypeSet.Icc_subset {S : Set ℝ} {lo : ℝ} (h : NonlinearTypeSet S lo) {θ : ℝ}
    (hθ : θ ∈ S) : Set.Icc lo θ ⊆ S := h.ord.out h.lo_mem hθ

/-- **Definition 2.5** (Börgers, p. 19). A direct mechanism for nonlinear pricing: a quantity
`q(θ) ≥ 0` and a transfer `t(θ)` for every type `θ` in the type set `S`. -/
structure NonlinearMechanism (S : Set ℝ) where
  q : ℝ → ℝ
  t : ℝ → ℝ
  q_nonneg : ∀ θ ∈ S, 0 ≤ q θ

/-- Incentive compatibility: no type gains by reporting another type. -/
def NonlinearIC {S : Set ℝ} (ν : ℝ → ℝ) (m : NonlinearMechanism S) : Prop :=
  ∀ θ ∈ S, ∀ θ' ∈ S, θ * ν (m.q θ') - m.t θ' ≤ θ * ν (m.q θ) - m.t θ

/-- Individual rationality: every type gets at least the utility zero of not trading. -/
def NonlinearIR {S : Set ℝ} (ν : ℝ → ℝ) (m : NonlinearMechanism S) : Prop :=
  ∀ θ ∈ S, 0 ≤ θ * ν (m.q θ) - m.t θ

/-- **Revelation principle for nonlinear pricing** (Börgers, p. 19, stated there by analogy with
Proposition 2.1). A mechanism with an arbitrary message set `M`, quantities `Q ≥ 0` and transfers
`T`, and an optimal strategy `σ` of the buyer, have an incentive-compatible direct mechanism with
the same quantity and transfer for every type. If in addition some message gives every type at
least utility zero, then that direct mechanism is individually rational. -/
theorem claim_2_3_revelation {S : Set ℝ} {ν : ℝ → ℝ} {M : Type*} (Q T : M → ℝ)
    (hQ : ∀ m, 0 ≤ Q m) (σ : ℝ → M)
    (hσ : ∀ θ ∈ S, ∀ m, θ * ν (Q m) - T m ≤ θ * ν (Q (σ θ)) - T (σ θ)) :
    ∃ d : NonlinearMechanism S, (∀ θ ∈ S, d.q θ = Q (σ θ) ∧ d.t θ = T (σ θ)) ∧ NonlinearIC ν d ∧
      ((∀ θ ∈ S, ∃ m, 0 ≤ θ * ν (Q m) - T m) → NonlinearIR ν d) := by
  refine ⟨⟨fun θ => Q (σ θ), fun θ => T (σ θ), fun _ _ => hQ _⟩, fun _ _ => ⟨rfl, rfl⟩,
    fun θ hθ θ' _ => hσ θ hθ _, fun h θ hθ => ?_⟩
  obtain ⟨m, hm⟩ := h θ hθ
  exact hm.trans (hσ θ hθ m)

/-- The characterisation of incentive compatibility in terms of the utility `w(θ) = ν(q(θ))` that
the buyer gets from the good, on any interval of types. -/
theorem nonlinear_ic_iff_aux {S : Set ℝ} {lo : ℝ} (hS : NonlinearTypeSet S lo) (w t : ℝ → ℝ) :
    (∀ θ ∈ S, ∀ θ' ∈ S, θ * w θ' - t θ' ≤ θ * w θ - t θ) ↔
      MonotoneOn w S ∧ ∀ θ ∈ S, θ * w θ - t θ = (lo * w lo - t lo) + ∫ x in lo..θ, w x := by
  have key : ∀ θ, MWG.MechanismDesign.LinearIC w (fun x => -t x) lo θ ↔
      MonotoneOn w (Set.Icc lo θ) ∧ ∀ x ∈ Set.Icc lo θ,
        x * w x + -t x = (lo * w lo + -t lo) + ∫ s in lo..x, w s :=
    fun θ => MWG.MechanismDesign.linearIC_iff
  constructor
  · intro h
    have h1 : ∀ θ ∈ S, MWG.MechanismDesign.LinearIC w (fun x => -t x) lo θ := by
      intro θ hθ x hx y hy
      have := h x (hS.Icc_subset hθ hx) y (hS.Icc_subset hθ hy)
      simp only
      linarith
    refine ⟨fun x hx y hy hxy => ?_, fun θ hθ => ?_⟩
    · exact ((key y).1 (h1 y hy)).1 ⟨hS.lo_le x hx, hxy⟩ ⟨hS.lo_le y hy, le_rfl⟩ hxy
    · have := ((key θ).1 (h1 θ hθ)).2 θ ⟨hS.lo_le θ hθ, le_rfl⟩
      linarith
  · rintro ⟨hm, hU⟩ θ hθ θ' hθ'
    have hM : max θ θ' ∈ S := by rcases max_choice θ θ' with h | h <;> rw [h] <;> assumption
    have := (key (max θ θ')).2 ⟨hm.mono (hS.Icc_subset hM), fun x hx => by
      have := hU x (hS.Icc_subset hM hx); linarith⟩ θ ⟨hS.lo_le θ hθ, le_max_left _ _⟩ θ'
      ⟨hS.lo_le θ' hθ', le_max_right _ _⟩
    linarith

/-- For nonnegative quantities, `q` is increasing exactly when `ν(q(·))` is. -/
theorem nonlinear_monotone_iff {S : Set ℝ} {ν q : ℝ → ℝ} (hν : StrictMonoOn ν (Set.Ici 0))
    (hq : ∀ θ ∈ S, 0 ≤ q θ) : MonotoneOn (fun θ => ν (q θ)) S ↔ MonotoneOn q S :=
  ⟨fun h x hx y hy hxy => (hν.le_iff_le (hq x hx) (hq y hy)).1 (h hx hy hxy),
    fun h x hx y hy hxy => (hν.le_iff_le (hq x hx) (hq y hy)).2 (h hx hy hxy)⟩

/-- **Equation (2.18)** (Börgers, p. 20, stated without proof). A direct mechanism is incentive
compatible if and only if (i) `q` is increasing and (ii) the transfer is
`t(θ) = t(lo) + (θ ν(q(θ)) - lo ν(q(lo))) - ∫_{lo}^{θ} ν(q(x)) dx`. Only strict monotonicity of `ν`
is needed, and no bound on the quantities is assumed. -/
theorem equation_2_18 {S : Set ℝ} {lo : ℝ} (hS : NonlinearTypeSet S lo) {ν : ℝ → ℝ}
    (hν : StrictMonoOn ν (Set.Ici 0)) (m : NonlinearMechanism S) :
    NonlinearIC ν m ↔ MonotoneOn m.q S ∧ ∀ θ ∈ S,
      m.t θ = m.t lo + (θ * ν (m.q θ) - lo * ν (m.q lo)) - ∫ x in lo..θ, ν (m.q x) := by
  have h := nonlinear_ic_iff_aux hS (fun θ => ν (m.q θ)) m.t
  rw [nonlinear_monotone_iff hν m.q_nonneg] at h
  refine h.trans (and_congr_right fun _ => forall₂_congr fun θ _ => ?_)
  constructor <;> intro h <;> linarith

/-- **Problem 2.6 (e)** (Börgers, p. 30): the conditions (i) and (ii) of (2.18) are sufficient for
incentive compatibility, on the type interval `[lo, hi]`. -/
theorem problem_2_e {lo hi : ℝ} (hlh : lo ≤ hi) {ν : ℝ → ℝ} (hν : StrictMonoOn ν (Set.Ici 0))
    (m : NonlinearMechanism (Set.Icc lo hi)) (hq : MonotoneOn m.q (Set.Icc lo hi))
    (ht : ∀ θ ∈ Set.Icc lo hi,
      m.t θ = m.t lo + (θ * ν (m.q θ) - lo * ν (m.q lo)) - ∫ x in lo..θ, ν (m.q x)) :
    NonlinearIC ν m :=
  (equation_2_18 (nonlinearTypeSet_Icc hlh) hν m).2 ⟨hq, ht⟩

/-- **Equation (2.19)** (Börgers, p. 20, stated without proof). An incentive-compatible direct
mechanism is individually rational if and only if `t(lo) ≤ lo ν(q(lo))`. -/
theorem equation_2_19 {S : Set ℝ} {lo : ℝ} (hS : NonlinearTypeSet S lo) {ν : ℝ → ℝ}
    (hν : NonlinearUtility ν) {m : NonlinearMechanism S} (hm : NonlinearIC ν m) :
    NonlinearIR ν m ↔ m.t lo ≤ lo * ν (m.q lo) := by
  constructor
  · intro h
    have := h lo hS.lo_mem
    linarith
  · intro h θ hθ
    have h1 := ((nonlinear_ic_iff_aux hS (fun θ => ν (m.q θ)) m.t).1 hm).2 θ hθ
    have h2 : 0 ≤ ∫ x in lo..θ, ν (m.q x) :=
      intervalIntegral.integral_nonneg (hS.lo_le θ hθ) fun x hx =>
        hν.nonneg (m.q_nonneg x (hS.Icc_subset hθ hx))
    linarith

end Borgers.Screening
