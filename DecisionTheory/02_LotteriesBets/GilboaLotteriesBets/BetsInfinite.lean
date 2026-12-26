/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaLotteriesBets.Bets
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# De Finetti's theorem for infinitely many states

Gilboa, p. 128, remarks that the extension of Theorem 4 to infinite state spaces is
straightforward. Here a bet is a bounded real function on an arbitrary set of states, and D2
refers to uniform convergence. The representation is by a positive normalised linear functional,
that is, by the expectation for a finitely additive probability; countable additivity does not
follow from the axioms and is not claimed.

Bounded functions are bounded continuous functions for the discrete topology on the states.
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty
open scoped BoundedContinuousFunction

variable {S : Type*} [TopologicalSpace S] [DiscreteTopology S]

/-- A finitely additive expectation: a linear functional on bounded functions that is positive and
gives the constant one the value one. -/
def IsExpectation (L : (S →ᵇ ℝ) →ₗ[ℝ] ℝ) : Prop :=
  (∀ x : S →ᵇ ℝ, (∀ s, 0 ≤ x s) → 0 ≤ L x) ∧ L (BoundedContinuousFunction.const S 1) = 1

/-- Axioms D1-D5 for bounded bets on an arbitrary set of states. -/
def BoundedBetAxioms (r : (S →ᵇ ℝ) → (S →ᵇ ℝ) → Prop) : Prop :=
  Rational r ∧ BetContinuity r ∧ Additivity r ∧ (∀ x y : S →ᵇ ℝ, (∀ s, y s ≤ x s) → r x y) ∧
    BetNontriviality r

omit [DiscreteTopology S] in
/-- A positive functional is monotone. -/
theorem infinite_expectation_mono {L : (S →ᵇ ℝ) →ₗ[ℝ] ℝ}
    (hL : ∀ x : S →ᵇ ℝ, (∀ s, 0 ≤ x s) → 0 ≤ L x) {x y : S →ᵇ ℝ} (h : ∀ s, y s ≤ x s) :
    L y ≤ L x := by
  have h1 := hL (x - y) fun s => sub_nonneg.mpr (h s)
  rw [map_sub] at h1
  linarith

omit [DiscreteTopology S] in
/-- A finitely additive expectation is at most the supremum norm in absolute value, so it is
continuous. -/
theorem infinite_expectation_bound {L : (S →ᵇ ℝ) →ₗ[ℝ] ℝ} (hL : IsExpectation L) (x : S →ᵇ ℝ) :
    ‖L x‖ ≤ 1 * ‖x‖ := by
  have h1 (a : ℝ) : L (BoundedContinuousFunction.const S a) = a := by
    have h2 : BoundedContinuousFunction.const S a = a • BoundedContinuousFunction.const S 1 := by
      ext s
      simp
    rw [h2, map_smul, hL.2, smul_eq_mul, mul_one]
  have h3 (s : S) := abs_le.mp ((Real.norm_eq_abs _).symm.trans_le (x.norm_coe_le_norm s))
  have h4 := infinite_expectation_mono hL.1 (x := BoundedContinuousFunction.const S ‖x‖) (y := x)
    fun s => (h3 s).2
  have h5 := infinite_expectation_mono hL.1 (x := x) (y := BoundedContinuousFunction.const S (-‖x‖))
    fun s => (h3 s).1
  rw [h1] at h4 h5
  rw [one_mul, Real.norm_eq_abs, abs_le]
  exact ⟨h5, h4⟩

omit [DiscreteTopology S] in
/-- **Theorem 4 for an arbitrary set of states** (Gilboa, p. 128). A relation on the bounded bets
satisfies D1-D5 if and only if a finitely additive expectation represents it. -/
theorem claim_10_2_infinite_states (r : (S →ᵇ ℝ) → (S →ᵇ ℝ) → Prop) :
    BoundedBetAxioms r ↔
      ∃ L : (S →ᵇ ℝ) →ₗ[ℝ] ℝ, IsExpectation L ∧ ∀ x y, r x y ↔ L x ≥ L y := by
  constructor
  · rintro ⟨h1, h2, h3, h4, x₀, y₀, h5⟩
    obtain ⟨f, hf⟩ := claim_10_3_linear.mp ⟨h1, h2, h3⟩
    have hpos (x : S →ᵇ ℝ) (hx : ∀ s, 0 ≤ x s) : 0 ≤ f x := by
      have h6 := (hf x 0).mp (h4 x 0 hx)
      rwa [map_zero] at h6
    let e : S →ᵇ ℝ := BoundedContinuousFunction.const S 1
    have he : 0 < f e := by
      refine lt_of_le_of_ne (hpos e fun _ => zero_le_one) fun h0 => h5.2 ?_
      have hz (x : S →ᵇ ℝ) : f x ≤ 0 := by
        have h6 := infinite_expectation_mono (L := (f : (S →ᵇ ℝ) →ₗ[ℝ] ℝ)) hpos
          (x := ‖x‖ • e) (y := x) fun s => by
            simpa [e] using (le_abs_self _).trans
              ((Real.norm_eq_abs _).symm.trans_le (x.norm_coe_le_norm s))
        rw [map_smul] at h6
        change f x ≤ ‖x‖ • f e at h6
        rwa [← h0, smul_zero] at h6
      have hz' (x : S →ᵇ ℝ) : f x = 0 := by
        refine le_antisymm (hz x) ?_
        have h7 := hz (-x)
        rw [map_neg] at h7
        linarith
      rw [hf, hz', hz']
    refine ⟨(f e)⁻¹ • (f : (S →ᵇ ℝ) →ₗ[ℝ] ℝ), ⟨fun x hx => ?_, ?_⟩, fun x y => ?_⟩
    · exact mul_nonneg (inv_nonneg.mpr he.le) (hpos x hx)
    · exact inv_mul_cancel₀ he.ne'
    · rw [hf]
      change _ ↔ (f e)⁻¹ * f x ≥ (f e)⁻¹ * f y
      rw [ge_iff_le, mul_le_mul_iff_right₀ (inv_pos.mpr he)]
  · rintro ⟨L, hL, hr⟩
    obtain ⟨h1, h2, h3⟩ := claim_10_3_linear.mpr
      ⟨L.mkContinuous 1 (infinite_expectation_bound hL), hr⟩
    refine ⟨h1, h2, h3, fun x y hxy => (hr x y).mpr (infinite_expectation_mono hL.1 hxy),
      BoundedContinuousFunction.const S 1, 0, ?_⟩
    rw [Strict, hr, hr, hL.2, map_zero]
    norm_num

omit [DiscreteTopology S] in
/-- The finitely additive expectation is unique (Gilboa, p. 128). -/
theorem claim_10_2_infinite_unique {r : (S →ᵇ ℝ) → (S →ᵇ ℝ) → Prop} {L M : (S →ᵇ ℝ) →ₗ[ℝ] ℝ}
    (hL : IsExpectation L) (hM : IsExpectation M) (h1 : ∀ x y, r x y ↔ L x ≥ L y)
    (h2 : ∀ x y, r x y ↔ M x ≥ M y) : L = M := by
  obtain ⟨a, _, h⟩ := claim_10_3_linear_unique h1 h2
  have h3 := h (BoundedContinuousFunction.const S 1)
  rw [hL.2, hM.2, mul_one] at h3
  ext x
  rw [h x, ← h3, one_mul]

/-- The indicator of an event as a bounded function. -/
noncomputable def EventBet (E : Set S) : S →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨E.indicator fun _ => 1, continuous_of_discreteTopology⟩ 1
    fun s t => by
      classical
      change dist (E.indicator (fun _ => (1 : ℝ)) s) (E.indicator (fun _ => 1) t) ≤ 1
      rw [Set.indicator_apply, Set.indicator_apply, Real.dist_eq]
      split_ifs <;> norm_num

/-- The price of an event is a finitely additive probability on all sets of states. -/
theorem claim_10_2_infinite_probability {L : (S →ᵇ ℝ) →ₗ[ℝ] ℝ} (hL : IsExpectation L) :
    (∀ E : Set S, 0 ≤ L (EventBet E)) ∧ L (EventBet Set.univ) = 1 ∧
      ∀ E F : Set S, Disjoint E F →
        L (EventBet (E ∪ F)) = L (EventBet E) + L (EventBet F) := by
  refine ⟨fun E => hL.1 _ fun s => ?_, ?_, fun E F h => ?_⟩
  · exact Set.indicator_nonneg (f := fun _ : S => (1 : ℝ)) (fun _ _ => zero_le_one) s
  · have h1 : EventBet (Set.univ : Set S) = BoundedContinuousFunction.const S 1 := by
      ext s
      exact Set.indicator_of_mem (Set.mem_univ s) fun _ => (1 : ℝ)
    rw [h1, hL.2]
  · rw [← map_add]
    congr 1
    ext s
    exact congrFun (Set.indicator_union_of_disjoint h fun _ => (1 : ℝ)) s

omit [DiscreteTopology S] in
/-- Evaluation at a state is a finitely additive expectation, so the axioms hold for some relation
on every non-empty set of states. -/
theorem claim_10_2_infinite_instance (s : S) :
    BoundedBetAxioms fun x y : S →ᵇ ℝ => x s ≥ y s := by
  let L : (S →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => x s
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (claim_10_2_infinite_states _).mpr ⟨L, ⟨fun x hx => hx s, rfl⟩, fun _ _ => Iff.rfl⟩

end Gilboa.LotteriesBets
