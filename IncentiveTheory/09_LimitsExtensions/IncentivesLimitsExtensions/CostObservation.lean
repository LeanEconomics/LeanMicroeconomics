/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.BasicModel
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Contracting on costs instead of outputs (Section 9.7.2)

Laffont and Martimort, pp. 357-358. The principal observes the ex post cost `C` and not the output
`q`. The cost functions `C(·, θL)` and `C(·, θH)` are arbitrary increasing convex functions.

* `CostFn`, `CostFn.outputFor`: cost functions and the output `Q(θ, C)` obtained at a given cost.
* `CostModel.Feasible`: the constraints (9.74)-(9.77); `CostModel.claim_9_equal_rents`: they force
  equal rents.
* `CostModel.claim_9_cost_observation`: the first best is the only optimum, without any rent.
* `CostModel.equation_9_78_81`: the first-order conditions.
* `CostModel.claim_9_both_observed`: the case where outputs and costs are both observed.
* `claim_9_cost_beats_output`: comparison with contracts on outputs in the basic model of Chapter 2.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction

/-- A cost function with `C(0) = 0`, a positive nondecreasing marginal cost, and unbounded costs. -/
structure CostFn (C C' : ℝ → ℝ) : Prop where
  zero : C 0 = 0
  cont : ContinuousOn C (Set.Ici 0)
  deriv : ∀ q, 0 < q → HasDerivAt C (C' q) q
  pos : ∀ q, 0 < q → 0 < C' q
  mono : MonotoneOn C' (Set.Ioi 0)
  unbounded : ∀ x, ∃ b, 0 ≤ b ∧ x ≤ C b

/-- The output `Q(θ, C)` that costs `x` to a type with the cost function `C`. -/
noncomputable def outputFor (C : ℝ → ℝ) (x : ℝ) : ℝ := Function.invFunOn C (Set.Ici 0) x

namespace CostFn

variable {C C' : ℝ → ℝ}

theorem strictMonoOn (h : CostFn C C') : StrictMonoOn C (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) h.cont fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(h.deriv x hx).deriv]
  exact h.pos x hx

theorem outputFor_spec (h : CostFn C C') {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ outputFor C x ∧ C (outputFor C x) = x := by
  obtain ⟨b, hb, hxb⟩ := h.unbounded x
  obtain ⟨q, hq, hqx⟩ := intermediate_value_Icc hb (h.cont.mono fun y hy => Set.mem_Ici.2 hy.1)
    (show x ∈ Set.Icc (C 0) (C b) from ⟨by rwa [h.zero], hxb⟩)
  have he : ∃ q ∈ Set.Ici (0 : ℝ), C q = x := ⟨q, Set.mem_Ici.2 hq.1, hqx⟩
  exact ⟨Function.invFunOn_mem he, Function.invFunOn_eq he⟩

theorem outputFor_cost (h : CostFn C C') {q : ℝ} (hq : 0 ≤ q) : outputFor C (C q) = q :=
  h.strictMonoOn.injOn.leftInvOn_invFunOn (Set.mem_Ici.2 hq)

theorem cost_nonneg (h : CostFn C C') {q : ℝ} (hq : 0 ≤ q) : 0 ≤ C q := by
  have := h.strictMonoOn.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hq) hq
  rwa [h.zero] at this

/-- **`Q_C(θ, C) = 1/C_q(q, θ)`** (Laffont-Martimort, p. 358). -/
theorem outputFor_deriv (h : CostFn C C') {q : ℝ} (hq : 0 < q) :
    HasDerivAt (outputFor C) (1 / C' q) (C q) := by
  have h0 : 0 < C q := by
    have := h.strictMonoOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hq.le) hq
    rwa [h.zero] at this
  have hmono : StrictMonoOn (outputFor C) (Set.Ioi 0) := by
    intro x hx y hy hxy
    have h1 := h.outputFor_spec (le_of_lt hx)
    have h2 := h.outputFor_spec (le_of_lt hy)
    refine (h.strictMonoOn.lt_iff_lt (Set.mem_Ici.2 h1.1) (Set.mem_Ici.2 h2.1)).1 ?_
    rw [h1.2, h2.2]
    exact hxy
  have hcont : ContinuousAt (outputFor C) (C q) := by
    refine hmono.continuousAt_of_image_mem_nhds (Ioi_mem_nhds h0) ?_
    rw [h.outputFor_cost hq.le]
    refine Filter.mem_of_superset (Ioi_mem_nhds hq) fun y hy => ?_
    have h1 := h.strictMonoOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (le_of_lt hy)) hy
    rw [h.zero] at h1
    exact ⟨C y, h1, h.outputFor_cost (le_of_lt hy)⟩
  have h1 : HasDerivAt C (C' q) (outputFor C (C q)) := by
    rw [h.outputFor_cost hq.le]; exact h.deriv q hq
  rw [one_div]
  refine h1.of_local_left_inverse hcont (h.pos q hq).ne' ?_
  filter_upwards [Ioi_mem_nhds h0] with y hy
  exact (h.outputFor_spec (le_of_lt hy)).2

end CostFn

/-- **The model of Section 9.7.2** (Laffont-Martimort, pp. 357-358). -/
structure CostModel where
  /-- The surplus. -/
  S : ℝ → ℝ
  /-- The marginal surplus. -/
  S' : ℝ → ℝ
  /-- The cost function of the type `θL`. -/
  CL : ℝ → ℝ
  /-- The marginal cost of the type `θL`. -/
  CL' : ℝ → ℝ
  /-- The cost function of the type `θH`. -/
  CH : ℝ → ℝ
  /-- The marginal cost of the type `θH`. -/
  CH' : ℝ → ℝ
  /-- The probability of the type `θL`. -/
  ν : ℝ
  surplus : SurplusFn S S'
  costL : CostFn CL CL'
  costH : CostFn CH CH'
  cost_lt : ∀ q, 0 < q → CL q < CH q
  ν_pos : 0 < ν
  ν_lt : ν < 1
  attainL : ∃ b, 0 < b ∧ S' b < CL' b
  attainH : ∃ b, 0 < b ∧ S' b < CH' b

/-- A contract: a transfer and a cost target for each type. -/
structure CostContract where
  /-- The transfer of the type `θL`. -/
  tL : ℝ
  /-- The cost of the type `θL`. -/
  xL : ℝ
  /-- The transfer of the type `θH`. -/
  tH : ℝ
  /-- The cost of the type `θH`. -/
  xH : ℝ

namespace CostModel

variable (M : CostModel)

/-- The incentive and participation constraints **(9.74)-(9.77)** (Laffont-Martimort, p. 358). -/
structure Feasible (K : CostContract) : Prop where
  xL_nonneg : 0 ≤ K.xL
  xH_nonneg : 0 ≤ K.xH
  equation_9_74 : K.tL - K.xL ≥ K.tH - K.xH
  equation_9_75 : K.tH - K.xH ≥ K.tL - K.xL
  equation_9_76 : K.tL - K.xL ≥ 0
  equation_9_77 : K.tH - K.xH ≥ 0

/-- The principal's payoff in the problem (P) of p. 358. -/
noncomputable def payoff (K : CostContract) : ℝ :=
  M.ν * (M.S (outputFor M.CL K.xL) - K.tL) + (1 - M.ν) * (M.S (outputFor M.CH K.xH) - K.tH)

variable {M}

/-- **Equal rents** (Laffont-Martimort, p. 358): (9.74) and (9.75) hold iff both types have the same
rent. -/
theorem claim_9_equal_rents (K : CostContract) :
    (K.tL - K.xL ≥ K.tH - K.xH ∧ K.tH - K.xH ≥ K.tL - K.xL) ↔ K.tL - K.xL = K.tH - K.xH :=
  ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

theorem netL : ConcaveFn (fun q => M.S q - M.CL q) fun q => M.S' q - M.CL' q :=
  M.surplus.concaveFn.sub_mono M.costL.cont M.costL.deriv M.costL.mono

theorem netH : ConcaveFn (fun q => M.S q - M.CH q) fun q => M.S' q - M.CH' q :=
  M.surplus.concaveFn.sub_mono M.costH.cont M.costH.deriv M.costH.mono

/-- The first-best outputs exist and are unique. -/
theorem firstBest_exists : (∃! q, OutputMax (fun q => M.S q - M.CL q) q) ∧
    ∃! q, OutputMax (fun q => M.S q - M.CH q) q := by
  obtain ⟨a, ha, ha'⟩ := M.attainL
  obtain ⟨b, hb, hb'⟩ := M.attainH
  exact ⟨netL.existsUnique_max ⟨a, ha, by linarith⟩, netH.existsUnique_max ⟨b, hb, by linarith⟩⟩

/-- **Observing the cost gives the first best** (Laffont-Martimort, p. 358). Let `qL` and `qH` be
the first-best outputs. Among all contracts that satisfy (9.74)-(9.77) exactly one is optimal: each
type has the cost of his first-best output and is paid this cost, so that there is no rent; the
principal's payoff is the expected first-best surplus. -/
theorem claim_9_cost_observation {qL qH : ℝ} (hL : OutputMax (fun q => M.S q - M.CL q) qL)
    (hH : OutputMax (fun q => M.S q - M.CH q) qH) :
    (∀ K, IsBest Feasible M.payoff K ↔ K = ⟨M.CL qL, M.CL qL, M.CH qH, M.CH qH⟩) ∧
      M.payoff ⟨M.CL qL, M.CL qL, M.CH qH, M.CH qH⟩ =
        M.ν * (M.S qL - M.CL qL) + (1 - M.ν) * (M.S qH - M.CH qH) ∧
      outputFor M.CL (M.CL qL) = qL ∧ outputFor M.CH (M.CH qH) = qH := by
  have hν := M.ν_pos
  have hν' : 0 < 1 - M.ν := sub_pos.2 M.ν_lt
  have eL := M.costL.outputFor_cost hL.1
  have eH := M.costH.outputFor_cost hH.1
  have hv : M.payoff ⟨M.CL qL, M.CL qL, M.CH qH, M.CH qH⟩ =
      M.ν * (M.S qL - M.CL qL) + (1 - M.ν) * (M.S qH - M.CH qH) := by
    simp only [payoff, eL, eH]
  have hf : Feasible ⟨M.CL qL, M.CL qL, M.CH qH, M.CH qH⟩ := by
    refine ⟨M.costL.cost_nonneg hL.1, M.costH.cost_nonneg hH.1, ?_, ?_, ?_, ?_⟩ <;> simp
  have key : ∀ K, Feasible K →
      M.payoff K ≤ M.ν * (M.S qL - M.CL qL) + (1 - M.ν) * (M.S qH - M.CH qH) ∧
      (M.ν * (M.S qL - M.CL qL) + (1 - M.ν) * (M.S qH - M.CH qH) ≤ M.payoff K →
        K = ⟨M.CL qL, M.CL qL, M.CH qH, M.CH qH⟩) := by
    intro K h
    obtain ⟨a1, a2⟩ := M.costL.outputFor_spec h.xL_nonneg
    obtain ⟨b1, b2⟩ := M.costH.outputFor_spec h.xH_nonneg
    have a3 := hL.2 _ a1
    have b3 := hH.2 _ b1
    simp only at a3 b3
    rw [a2] at a3
    rw [b2] at b3
    have a4 : M.S (outputFor M.CL K.xL) - K.tL ≤ M.S qL - M.CL qL := by
      linarith [h.equation_9_76]
    have b4 : M.S (outputFor M.CH K.xH) - K.tH ≤ M.S qH - M.CH qH := by
      linarith [h.equation_9_77]
    have a5 := mul_le_mul_of_nonneg_left a4 hν.le
    have b5 := mul_le_mul_of_nonneg_left b4 hν'.le
    unfold payoff
    refine ⟨by linarith, fun h1 => ?_⟩
    have a6 : M.S (outputFor M.CL K.xL) - K.tL = M.S qL - M.CL qL := by
      by_contra hne
      linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne a4 hne) hν]
    have b6 : M.S (outputFor M.CH K.xH) - K.tH = M.S qH - M.CH qH := by
      by_contra hne
      linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne b4 hne) hν']
    have a7 : outputFor M.CL K.xL = qL := by
      by_contra hne
      have := netL.max_strict hL a1 hne
      rw [a2] at this
      linarith [h.equation_9_76]
    have b7 : outputFor M.CH K.xH = qH := by
      by_contra hne
      have := netH.max_strict hH b1 hne
      rw [b2] at this
      linarith [h.equation_9_77]
    rw [a7] at a2 a6
    rw [b7] at b2 b6
    obtain ⟨tL, xL, tH, xH⟩ := K
    simp only at a2 b2 a6 b6
    rw [CostContract.mk.injEq]
    exact ⟨by linarith, a2.symm, by linarith, b2.symm⟩
  refine ⟨fun K => ⟨fun h => (key K h.1).2 ?_, ?_⟩, hv, eL, eH⟩
  · have := h.2 _ hf
    rwa [hv] at this
  · rintro rfl
    exact ⟨hf, fun K hK => by rw [hv]; exact (key K hK).1⟩

/-- **(9.78)-(9.81)** (Laffont-Martimort, p. 358), for one type with the cost function `C`: at a
positive output `q` with the cost `x = C(q)`, the first-order condition `S'(q) Q_C(θ, x) = 1` holds
iff `S'(q) = C_q(q, θ)`, iff `q` is the first-best output. -/
theorem equation_9_78_81 {S S' C C' : ℝ → ℝ} (hS : SurplusFn S S') (hC : CostFn C C') {q : ℝ}
    (hq : 0 < q) : (S' q * deriv (outputFor C) (C q) = 1 ↔ S' q = C' q) ∧
      (S' q = C' q ↔ OutputMax (fun q => S q - C q) q) := by
  have h1 := hC.pos q hq
  refine ⟨?_, ?_⟩
  · rw [(hC.outputFor_deriv hq).deriv, mul_one_div, div_eq_one_iff_eq h1.ne']
  · rw [(hS.concaveFn.sub_mono hC.cont hC.deriv hC.mono).max_iff_foc hq, sub_eq_zero]

/-- **Both observables** (Laffont-Martimort, pp. 357-358). If the principal observes `q` and `C`, he
infers the type from any positive output, as `C(q, θL) ≠ C(q, θH)`. With positive first-best outputs
there is a transfer rule `T(q, C)` under which each type strictly prefers his first-best output to
every other output and has no rent. -/
theorem claim_9_both_observed {qL qH : ℝ} (hL : 0 < qL) (hH : 0 < qH) :
    (∀ q, 0 < q → M.CL q ≠ M.CH q) ∧ ∃ T : ℝ → ℝ → ℝ,
      T qL (M.CL qL) - M.CL qL = 0 ∧ (∀ q, q ≠ qL → T q (M.CL q) - M.CL q < 0) ∧
      T qH (M.CH qH) - M.CH qH = 0 ∧ ∀ q, q ≠ qH → T q (M.CH q) - M.CH q < 0 := by
  refine ⟨fun q hq => (M.cost_lt q hq).ne, ?_⟩
  refine ⟨fun q x => if (q = qL ∧ x = M.CL qL) ∨ (q = qH ∧ x = M.CH qH) then x else x - 1,
    ?_, fun q hq => ?_, ?_, fun q hq => ?_⟩
  · simp
  · have : ¬((q = qL ∧ M.CL q = M.CL qL) ∨ (q = qH ∧ M.CL q = M.CH qH)) := by
      rintro (h | h)
      · exact hq h.1
      · rw [h.1] at h
        exact (M.cost_lt qH hH).ne h.2
    simp only [this, ↓reduceIte]
    linarith
  · simp
  · have : ¬((q = qL ∧ M.CH q = M.CL qL) ∨ (q = qH ∧ M.CH q = M.CH qH)) := by
      rintro (h | h)
      · rw [h.1] at h
        exact (M.cost_lt qL hL).ne' h.2
      · exact hq h.1
    simp only [this, ↓reduceIte]
    linarith

end CostModel

theorem linear_costFn {θ : ℝ} (hθ : 0 < θ) : CostFn (fun q => θ * q) fun _ => θ where
  zero := mul_zero θ
  cont := by fun_prop
  deriv := fun q _ => ((hasDerivAt_id' q).const_mul θ).congr_deriv (mul_one θ)
  pos := fun _ _ => hθ
  mono := fun _ _ _ _ _ => le_rfl
  unbounded := fun x => ⟨max 0 (x / θ), le_max_left _ _, by
    have h := mul_le_mul_of_nonneg_left (le_max_right 0 (x / θ)) hθ.le
    rwa [mul_div_cancel₀ x hθ.ne'] at h⟩

/-- The basic model of Chapter 2, `C(q, θ) = θ q`, when the cost is observed instead of the output.
-/
def ofBasic (M : BasicModel) : CostModel where
  S := M.S
  S' := M.S'
  CL := fun q => M.θL * q
  CL' := fun _ => M.θL
  CH := fun q => M.θH * q
  CH' := fun _ => M.θH
  ν := M.ν
  surplus := M.surplus
  costL := linear_costFn M.θL_pos
  costH := linear_costFn M.θH_pos
  cost_lt := fun _ hq => mul_lt_mul_of_pos_right M.θ_lt hq
  ν_pos := M.ν_pos
  ν_lt := M.ν_lt
  attainL := M.attain
  attainH := M.attain_of_le M.θ_lt.le

/-- **The choice of the observable** (Laffont-Martimort, p. 358). In the basic model of Chapter 2
the principal gets at least as much when he observes the cost as with any incentive feasible menu
based on the output, and strictly more if the inefficient type's first-best output is positive. -/
theorem claim_9_cost_beats_output (M : BasicModel) {m : Menu ℝ} (hm : M.IncentiveFeasible m) :
    M.payoff m ≤ (ofBasic M).payoff
        ⟨M.θL * M.qL, M.θL * M.qL, M.θH * M.qH, M.θH * M.qH⟩ ∧
      (0 < M.qH → M.payoff m < (ofBasic M).payoff
        ⟨M.θL * M.qL, M.θL * M.qL, M.θH * M.qH, M.θH * M.qH⟩) := by
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  have hv := (CostModel.claim_9_cost_observation (M := ofBasic M) M.qL_spec M.qH_spec).2.1
  have hv' : (ofBasic M).payoff ⟨M.θL * M.qL, M.θL * M.qL, M.θH * M.qH, M.θH * M.qH⟩ =
      M.ν * (M.S M.qL - M.θL * M.qL) + (1 - M.ν) * (M.S M.qH - M.θH * M.qH) := hv
  obtain ⟨⟨h1, h2⟩, -, h3, h4⟩ := BasicModel.definition_2_2.1 hm
  have h5 := (BasicModel.equation_2_18 (M := M) (m := m)).2 hm
  have a1 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ h1) hν.le
  have a2 := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ h2) hν'.le
  have a3 := mul_nonneg hν.le h3
  have a4 := mul_nonneg hν'.le h4
  simp only at a1 a2
  rw [hv', BasicModel.equation_2_19]
  refine ⟨by linarith, fun h0 => ?_⟩
  rcases h2.eq_or_lt with h | h
  · have h6 := (M.surplus.net M.θH).max_strict M.qH_spec h2 (by rw [← h]; exact h0.ne)
    have := mul_lt_mul_of_pos_left h6 hν'
    linarith
  · linarith [mul_pos hν (h5.2 h)]

end Incentives.LimitsExtensions
