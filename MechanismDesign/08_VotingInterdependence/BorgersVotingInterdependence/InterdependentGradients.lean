/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersIncentiveCompatibility.LotteryOutcomes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Two linear agents with the same allocation

Tools for Section 9.3 of Börgers, *An Introduction to the Theory of Mechanism Design*
(pp. 158-161). The types are the points of the cube `[0, 1]^A`, and an allocation `Q x k` is the
probability of the alternative `k` for the type `x`. An agent with weights `c` has utility
`∑ k, c k * Q y k * x k - T y` if the type is `x` and the report is `y`.

The proof of Proposition 9.1 in the book differentiates the indirect utilities twice. Here it is
replaced by an argument with first derivatives only. Along a coordinate direction an indirect
utility is differentiable at all but countably many points (`interdependent_line_deriv`). If the
same allocation is incentive-compatible for two agents with weights `c` and `s`, a combination of
the two indirect utilities does not depend on one coordinate `b`, and therefore its derivative in
another direction `a` does not depend on this coordinate either (`interdependent_gradient`).
The result is that `Q x a` does not change with `x b`, except for countably many values of `x a`,
whenever `c a * s b ≠ c b * s a` (`interdependent_independence`). No regularity of `Q` is assumed.
-/

namespace Borgers.VotingInterdependence

open Function

/-- The signal space `[0, 1]^K` of one agent (Börgers, p. 158). The components of the signal are
indexed by the alternatives. -/
def interdependentCube (A : Type*) : Set (A → ℝ) := {x | ∀ k, x k ∈ Set.Icc (0 : ℝ) 1}

variable {A : Type*}

theorem interdependentCube_convex : Convex ℝ (interdependentCube A) := by
  intro x hx y hy a b ha hb hab k
  exact convex_Icc (0 : ℝ) 1 (hx k) (hy k) ha hb hab

theorem interdependentCube_update [DecidableEq A] {x : A → ℝ} (hx : x ∈ interdependentCube A)
    (a : A) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : update x a r ∈ interdependentCube A := by
  intro k
  rcases eq_or_ne k a with rfl | h
  · rwa [update_self]
  · rw [update_of_ne h]
    exact hx k

/-- If `p s` is a subgradient of `f` at every `s` in `[0, 1]`, then `f` is continuous on `[0, 1]`
and has the derivative `p s` at all but countably many `s`. -/
theorem interdependent_line_deriv {f p : ℝ → ℝ}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, f s + p s * (r - s) ≤ f r) :
    ContinuousOn f (Set.Icc 0 1) ∧
      ∃ C : Set ℝ, C.Countable ∧ ∀ s ∈ Set.Ioo (0 : ℝ) 1 \ C, HasDerivAt f (p s) s := by
  have hI : ∀ {s : ℝ}, s ∈ Set.Ioo (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 :=
    fun h => Set.Ioo_subset_Icc_self h
  have hmono : MonotoneOn p (Set.Icc 0 1) := by
    intro s hs r hr hsr
    rcases hsr.eq_or_lt with rfl | hlt
    · exact le_rfl
    have h1 := h s hs r hr
    have h2 := h r hr s hs
    by_contra h3
    nlinarith [mul_pos (sub_pos.2 (not_le.1 h3)) (sub_pos.2 hlt)]
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  constructor
  · have hb : ∀ s ∈ Set.Icc (0 : ℝ) 1, |p s| ≤ |p 0| + |p 1| := by
      intro s hs
      have e1 := hmono h0 hs hs.1
      have e2 := hmono hs h1 hs.2
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (p 0), abs_nonneg (p 1)]
      · linarith [le_abs_self (p 1), abs_nonneg (p 0)]
    refine (LipschitzOnWith.of_dist_le_mul (K := (|p 0| + |p 1|).toNNReal)
      fun s hs r hr => ?_).continuousOn
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
    have e1 := h s hs r hr
    have e2 := h r hr s hs
    have e3 : |p s * (r - s)| ≤ (|p 0| + |p 1|) * |s - r| := by
      rw [abs_mul, abs_sub_comm r s]
      exact mul_le_mul_of_nonneg_right (hb s hs) (abs_nonneg _)
    have e4 : |p r * (s - r)| ≤ (|p 0| + |p 1|) * |s - r| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hb r hr) (abs_nonneg _)
    rw [abs_le] at e3 e4 ⊢
    constructor <;> linarith [e3.1, e3.2, e4.1, e4.2]
  · have hm : MonotoneOn p (Set.Ioo 0 1) := hmono.mono Set.Ioo_subset_Icc_self
    refine ⟨{x ∈ Set.Ioo (0 : ℝ) 1 | ¬ ContinuousWithinAt p (Set.Ioo 0 1) x},
      hm.countable_not_continuousWithinAt, ?_⟩
    rintro s ⟨hs, hsC⟩
    have hc : ContinuousAt p s := by
      by_contra hc
      exact hsC ⟨hs, fun h' => hc (h'.continuousAt (Ioo_mem_nhds hs.1 hs.2))⟩
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have h2 := (Metric.continuousAt_iff.1 hc) ε hε
    obtain ⟨δ, hδ, h2⟩ := h2
    filter_upwards [Ioo_mem_nhds hs.1 hs.2, Metric.ball_mem_nhds s hδ] with r hr hrδ
    have e1 := h s (hI hs) r (hI hr)
    have e2 := h r (hI hr) s (hI hs)
    have e3 := (h2 hrδ).le
    rw [Real.dist_eq] at e3
    have e4 : |(p r - p s) * (r - s)| ≤ ε * |r - s| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right e3 (abs_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
    rw [abs_le] at e4
    rw [abs_le]
    constructor
    · have : 0 ≤ ε * |r - s| := by positivity
      linarith
    · linarith [e4.2]

variable [Fintype A] [DecidableEq A]

/-- The indirect utility of an agent with weights `c` when the allocation is `Q` and the payment
is `T`. -/
def interdependentIndirect (c : A → ℝ) (Q : (A → ℝ) → A → ℝ) (T : (A → ℝ) → ℝ) (x : A → ℝ) : ℝ :=
  ∑ k, c k * Q x k * x k - T x

/-- Truthful reports are optimal for every type in the cube for an agent with weights `c`, the
allocation `Q` and the payment `T`. -/
def IsInterdependentTruthful (c : A → ℝ) (Q : (A → ℝ) → A → ℝ) (T : (A → ℝ) → ℝ) : Prop :=
  ∀ x ∈ interdependentCube A, ∀ y ∈ interdependentCube A,
    ∑ k, c k * Q y k * x k - T y ≤ interdependentIndirect c Q T x

omit [DecidableEq A] in
/-- Truthfulness on the cube is incentive compatibility for linear utility as in Chapter 5. -/
theorem interdependentTruthful_iff (c : A → ℝ) (Q : (A → ℝ) → A → ℝ) (T : (A → ℝ) → ℝ) :
    IsInterdependentTruthful c Q T ↔ IncentiveCompatibility.IsIncentiveCompatible
      (IncentiveCompatibility.linearUtility (interdependentCube A))
      (fun y k => c k * Q y k) (fun y => T y) :=
  ⟨fun h x y => h x x.2 y y.2, fun h x hx y hy => h ⟨x, hx⟩ ⟨y, hy⟩⟩

/-- Along the coordinate `a` the number `c a * Q x a` is a subgradient of the indirect utility. -/
theorem interdependent_line_subgradient {c : A → ℝ} {Q : (A → ℝ) → A → ℝ} {T : (A → ℝ) → ℝ}
    (h : IsInterdependentTruthful c Q T) {x : A → ℝ} (hx : x ∈ interdependentCube A) (a : A) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      interdependentIndirect c Q T (update x a s) + c a * Q (update x a s) a * (r - s) ≤
        interdependentIndirect c Q T (update x a r) := by
  intro s hs r hr
  have h1 := h _ (interdependentCube_update hx a hr) _ (interdependentCube_update hx a hs)
  have h2 : ∑ k, c k * Q (update x a s) k * update x a r k =
      ∑ k, c k * Q (update x a s) k * update x a s k + c a * Q (update x a s) a * (r - s) := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
      Finset.sum_eq_single a (fun k _ hk => by rw [update_of_ne hk, update_of_ne hk, sub_self])
        (fun h => absurd (Finset.mem_univ a) h), update_self, update_self]
    ring
  rw [h2] at h1
  unfold interdependentIndirect at h1 ⊢
  linarith

/-- Two agents with weights `c` and `s` for whom the same allocation `Q` is incentive-compatible. If
`l * c b = m * s b`, then `(l * c a - m * s a) * Q x a` does not change with the coordinate `b` of
`x`, except for countably many values of the coordinate `a`. -/
theorem interdependent_gradient {c s : A → ℝ} {Q : (A → ℝ) → A → ℝ} {T T' : (A → ℝ) → ℝ}
    (hc : IsInterdependentTruthful c Q T) (hs : IsInterdependentTruthful s Q T') {a b : A}
    (hab : a ≠ b) {l m : ℝ} (hlm : l * c b = m * s b) {x : A → ℝ}
    (hx : x ∈ interdependentCube A) {β β' : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hβ' : β' ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C : Set ℝ, C.Countable ∧ ∀ σ ∈ Set.Ioo (0 : ℝ) 1 \ C,
      (l * c a - m * s a) * Q (update (update x b β) a σ) a =
        (l * c a - m * s a) * Q (update (update x b β') a σ) a := by
  let V : (A → ℝ) → ℝ := fun z =>
    l * interdependentIndirect c Q T z - m * interdependentIndirect s Q T' z
  have hV : ∀ z ∈ interdependentCube A, ∀ e : A,
      ContinuousOn (fun r => V (update z e r)) (Set.Icc 0 1) ∧ ∃ C : Set ℝ, C.Countable ∧
        ∀ r ∈ Set.Ioo (0 : ℝ) 1 \ C, HasDerivAt (fun r => V (update z e r))
          ((l * c e - m * s e) * Q (update z e r) e) r := by
    intro z hz e
    obtain ⟨h1, C1, hC1, h2⟩ := interdependent_line_deriv (interdependent_line_subgradient hc hz e)
    obtain ⟨h3, C2, hC2, h4⟩ := interdependent_line_deriv (interdependent_line_subgradient hs hz e)
    refine ⟨(h1.const_mul l).sub (h3.const_mul m), C1 ∪ C2, hC1.union hC2, fun r hr => ?_⟩
    have h5 := ((h2 r ⟨hr.1, fun h => hr.2 (Or.inl h)⟩).const_mul l).sub
      ((h4 r ⟨hr.1, fun h => hr.2 (Or.inr h)⟩).const_mul m)
    have e6 : (l * c e - m * s e) * Q (update z e r) e =
        l * (c e * Q (update z e r) e) - m * (s e * Q (update z e r) e) := by ring
    rw [e6]
    exact h5
  have hconst : ∀ z ∈ interdependentCube A, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      V (update z b r) = V (update z b 0) := by
    intro z hz r hr
    obtain ⟨h1, C, hC, h2⟩ := hV z hz b
    have h3 := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
      (fun r => V (update z b r)) (fun _ => (0 : ℝ)) hr.1 hC
      (h1.mono (Set.Icc_subset_Icc le_rfl hr.2))
      (fun y hy => by
        have := h2 y ⟨⟨hy.1.1, hy.1.2.trans_le hr.2⟩, hy.2⟩
        rwa [hlm, sub_self, zero_mul] at this)
      (intervalIntegrable_const)
    rw [intervalIntegral.integral_zero] at h3
    linarith
  obtain ⟨-, C1, hC1, h1⟩ := hV _ (interdependentCube_update hx b hβ) a
  obtain ⟨-, C2, hC2, h2⟩ := hV _ (interdependentCube_update hx b hβ') a
  refine ⟨C1 ∪ C2, hC1.union hC2, fun σ hσ => ?_⟩
  have h3 := h1 σ ⟨hσ.1, fun h => hσ.2 (Or.inl h)⟩
  have h4 := h2 σ ⟨hσ.1, fun h => hσ.2 (Or.inr h)⟩
  refine h3.unique (h4.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds hσ.1.1 hσ.1.2] with r hr
  have hz := interdependentCube_update hx a (Set.Ioo_subset_Icc_self hr)
  rw [update_comm hab.symm, update_comm hab.symm, hconst _ hz β hβ, hconst _ hz β' hβ']

/-- **The engine of Proposition 9.1.** If the same allocation is incentive-compatible for an agent
with weights `c` and for an agent with weights `s`, and `c a * s b ≠ c b * s a`, then the
probability of `a` does not change with the component `b` of the type, except for countably many
values of the component `a`. -/
theorem interdependent_independence {c s : A → ℝ} {Q : (A → ℝ) → A → ℝ} {T T' : (A → ℝ) → ℝ}
    (hc : IsInterdependentTruthful c Q T) (hs : IsInterdependentTruthful s Q T') {a b : A}
    (hcs : c a * s b ≠ c b * s a) {x : A → ℝ}
    (hx : x ∈ interdependentCube A) {β β' : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hβ' : β' ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C : Set ℝ, C.Countable ∧ ∀ σ ∈ Set.Ioo (0 : ℝ) 1 \ C,
      Q (update (update x b β) a σ) a = Q (update (update x b β') a σ) a := by
  have hab : a ≠ b := by
    rintro rfl
    exact hcs rfl
  obtain ⟨C, hC, h⟩ := interdependent_gradient hc hs hab (l := s b) (m := c b)
    (mul_comm _ _) hx hβ hβ'
  refine ⟨C, hC, fun σ hσ => mul_left_cancel₀ ?_ (h σ hσ)⟩
  intro h0
  exact hcs (by linarith)

omit [Fintype A] in
/-- If the probability of `a` does not change with the component `b` in the sense of
`interdependent_independence`, then at every type at which it is differentiable its derivative with
respect to the component `b` is zero. -/
theorem interdependent_deriv_zero [Finite A] {Q : (A → ℝ) → A → ℝ} {a b : A} (hab : a ≠ b)
    (h : ∀ x ∈ interdependentCube A, ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ β' ∈ Set.Icc (0 : ℝ) 1,
      ∃ C : Set ℝ, C.Countable ∧ ∀ σ ∈ Set.Ioo (0 : ℝ) 1 \ C,
        Q (update (update x b β) a σ) a = Q (update (update x b β') a σ) a)
    {x : A → ℝ} (hx : x ∈ interdependentCube A) {L : (A → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivWithinAt (fun y => Q y a) L (interdependentCube A) x) :
    L (Pi.single b 1) = 0 := by
  have := Fintype.ofFinite A
  by_contra hD
  have hD' : 0 < |L (Pi.single b 1)| := abs_pos.2 hD
  have h1 := (Asymptotics.isLittleO_iff.1 (hasFDerivWithinAt_iff_isLittleO.1 hL))
    (show 0 < |L (Pi.single b 1)| / 4 by positivity)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at h1
  obtain ⟨δ, hδ, h1⟩ := h1
  -- a second value of the component `b`
  obtain ⟨h0, hh0, hhδ, hhI⟩ : ∃ e : ℝ, e ≠ 0 ∧ |e| < δ ∧ x b + e ∈ Set.Icc (0 : ℝ) 1 := by
    have hb := hx b
    have hm : 0 < min (δ / 2) (1 / 2) := by positivity
    have m1 := min_le_left (δ / 2) (1 / 2)
    have m2 := min_le_right (δ / 2) (1 / 2)
    rcases le_total (x b) (1 / 2) with hb' | hb'
    · refine ⟨min (δ / 2) (1 / 2), hm.ne', ?_, ?_, ?_⟩
      · rw [abs_of_pos hm]
        linarith
      · linarith [hb.1]
      · linarith
    · refine ⟨-min (δ / 2) (1 / 2), neg_ne_zero.2 hm.ne', ?_, ?_, ?_⟩
      · rw [abs_neg, abs_of_pos hm]
        linarith
      · linarith
      · linarith [hb.2]
  have hpos : 0 < |h0| := abs_pos.2 hh0
  obtain ⟨C, hC, hE⟩ := h x hx (x b + h0) hhI (x b) (hx b)
  -- a value of the component `a` close to `x a` outside the exceptional set
  obtain ⟨σ, hσI, hσC, hσx⟩ : ∃ σ ∈ Set.Ioo (0 : ℝ) 1, σ ∉ C ∧ |σ - x a| ≤ |h0| := by
    have ha := hx a
    have hlt : max 0 (x a - |h0|) < min 1 (x a + |h0|) := by
      refine max_lt (lt_min one_pos ?_) (lt_min ?_ ?_) <;> linarith [ha.1, ha.2]
    have hnc : ¬ (Set.Ioo (max 0 (x a - |h0|)) (min 1 (x a + |h0|)) ⊆ C) :=
      fun h' => not_le.2 hlt (Cardinal.Real.Ioo_countable_iff.1 (hC.mono h'))
    obtain ⟨σ, hσ, hσC⟩ := Set.not_subset.1 hnc
    refine ⟨σ, ⟨(le_max_left _ _).trans_lt hσ.1, hσ.2.trans_le (min_le_left _ _)⟩, hσC, ?_⟩
    rw [abs_le]
    constructor
    · linarith [(le_max_right 0 (x a - |h0|)).trans_lt hσ.1]
    · linarith [hσ.2.trans_le (min_le_right 1 (x a + |h0|))]
  have hE1 := hE σ ⟨hσI, hσC⟩
  rw [update_eq_self] at hE1
  let y := update (update x b (x b + h0)) a σ
  let z := update x a σ
  have hσ' := Set.Ioo_subset_Icc_self hσI
  have hy : y ∈ interdependentCube A :=
    interdependentCube_update (interdependentCube_update hx b hhI) a hσ'
  have hz : z ∈ interdependentCube A := interdependentCube_update hx a hσ'
  have hyx : ‖y - x‖ ≤ |h0| := by
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro k
    rw [Real.norm_eq_abs, Pi.sub_apply]
    rcases eq_or_ne k a with rfl | hk
    · simpa only [y, update_self] using hσx
    rcases eq_or_ne k b with rfl | hk'
    · simp only [y, update_of_ne hk, update_self, add_sub_cancel_left, le_refl]
    · simp only [y, update_of_ne hk, update_of_ne hk', sub_self, abs_zero, abs_nonneg]
  have hzx : ‖z - x‖ ≤ |h0| := by
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro k
    rw [Real.norm_eq_abs, Pi.sub_apply]
    rcases eq_or_ne k a with rfl | hk
    · simpa only [z, update_self] using hσx
    · simp only [z, update_of_ne hk, sub_self, abs_zero, abs_nonneg]
  have hyz : y - x - (z - x) = h0 • (Pi.single b 1 : A → ℝ) := by
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne k a with rfl | hk
    · simp [y, z, hab]
    rcases eq_or_ne k b with rfl | hk'
    · simp [y, z, hk]
    · simp [y, z, hk, hk']
  have e1 := h1 ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hyx.trans_lt hhδ, hy⟩
  have e2 := h1 ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hzx.trans_lt hhδ, hz⟩
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at e1 e2
  have e3 : L (y - x) - L (z - x) = h0 * L (Pi.single b 1) := by
    rw [← map_sub, hyz, map_smul, smul_eq_mul]
  have e4 : |h0 * L (Pi.single b 1)| ≤ |L (Pi.single b 1)| / 4 * (|h0| + |h0|) := by
    have e5 : h0 * L (Pi.single b 1) =
        (Q z a - Q x a - L (z - x)) - (Q y a - Q x a - L (y - x)) := by
      rw [← e3, show Q y a = Q z a from hE1]
      ring
    rw [e5]
    refine (abs_sub _ _).trans ?_
    have e6 := mul_le_mul_of_nonneg_left hyx (show 0 ≤ |L (Pi.single b 1)| / 4 by positivity)
    have e7 := mul_le_mul_of_nonneg_left hzx (show 0 ≤ |L (Pi.single b 1)| / 4 by positivity)
    linarith
  rw [abs_mul] at e4
  nlinarith [mul_pos hpos hD']

end Borgers.VotingInterdependence
