/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.Model
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two outcomes and a continuum of efforts

Laffont and Martimort, Section 5.2.2 (pp. 190-191). The effort `e ∈ [0, 1]` is the probability of
the high output. The agent is risk neutral with limited liability `t̄, t̲ ≥ 0`.

* `EffortCost`: the assumptions on the disutility `ψ`; instance `circleCost`,
  `ψ(e) = 1 - √(1 - e²)`.
* `EffortCost.equation_5_15`: the first-order condition of the agent is necessary and sufficient
  for efforts in `(0, 1)`; effort `1` is never chosen, and effort `0` is chosen exactly for a
  nonpositive spread of transfers.
* `EffortCost.second_best`: existence and uniqueness of the optimal effort and contract, among all
  contracts and all efforts that are best choices of the agent, with (5.16).
* `EffortCost.first_best`, `EffortCost.equation_5_16_5_17`: `e^SB < e*`, and a positive rent.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard

/-- The disutility of effort of p. 190 on `[0, 1]`, with its derivatives `ψ'` and `ψ''`: the Inada
conditions `ψ'(0) = 0` and `ψ'(1) = ∞`, `ψ'' > 0` and `ψ''` nondecreasing on `(0, 1)` (implied by
the assumption `ψ''' > 0` of p. 191). -/
structure EffortCost where
  /-- The disutility of effort. -/
  psi : ℝ → ℝ
  /-- Its derivative. -/
  d1 : ℝ → ℝ
  /-- Its second derivative. -/
  d2 : ℝ → ℝ
  psi_zero : psi 0 = 0
  psi_cont : ContinuousOn psi (Set.Icc 0 1)
  d1_zero : d1 0 = 0
  d1_cont : ContinuousOn d1 (Set.Ico 0 1)
  d1_top : Filter.Tendsto d1 (nhdsWithin 1 (Set.Iio 1)) Filter.atTop
  hasDeriv1 : ∀ e ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt psi (d1 e) e
  hasDeriv2 : ∀ e ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt d1 (d2 e) e
  d2_pos : ∀ e ∈ Set.Ioo (0 : ℝ) 1, 0 < d2 e
  d2_mono : MonotoneOn d2 (Set.Ioo 0 1)

namespace EffortCost

variable (C : EffortCost)

theorem d1_strictMono : StrictMonoOn C.d1 (Set.Ico 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) C.d1_cont fun e he => ?_
  rw [interior_Ico] at he
  rw [(C.hasDeriv2 e he).deriv]
  exact C.d2_pos e he

theorem d1_pos {e : ℝ} (he : e ∈ Set.Ioo (0 : ℝ) 1) : 0 < C.d1 e := by
  have := C.d1_strictMono ⟨le_rfl, one_pos⟩ (Set.Ioo_subset_Ico_self he) he.1
  rwa [C.d1_zero] at this

theorem psi_strictConvex : StrictConvexOn ℝ (Set.Icc 0 1) C.psi := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1) C.psi_cont ?_
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [(C.hasDeriv1 x hx).deriv, (C.hasDeriv1 y hy).deriv]
  exact C.d1_strictMono (Set.Ioo_subset_Ico_self hx) (Set.Ioo_subset_Ico_self hy) hxy

/-- The disutility lies strictly above its tangents. -/
theorem tangent_lt {e e' : ℝ} (he : e ∈ Set.Ioo (0 : ℝ) 1) (he' : e' ∈ Set.Icc (0 : ℝ) 1)
    (hne : e' ≠ e) : C.psi e + C.d1 e * (e' - e) < C.psi e' := by
  have hd := C.hasDeriv1 e he
  have heI := Set.Ioo_subset_Icc_self he
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 := C.psi_strictConvex.slope_lt_of_hasDerivAt he' heI h hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.2 h)] at h1
    linarith
  · have h1 := C.psi_strictConvex.lt_slope_of_hasDerivAt heI he' h hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.2 h)] at h1
    linarith

/-- `ψ'` takes every positive value at exactly one effort in `(0, 1)`. -/
theorem exists_d1_eq {x : ℝ} (hx : 0 < x) : ∃ e ∈ Set.Ioo (0 : ℝ) 1, C.d1 e = x := by
  obtain ⟨b, hb1, hb⟩ : ∃ b ∈ Set.Ioo (0 : ℝ) 1, x < C.d1 b := by
    have h1 := C.d1_top.eventually (Filter.eventually_gt_atTop x)
    have h2 : ∀ᶠ e in nhdsWithin (1 : ℝ) (Set.Iio 1), e ∈ Set.Ioo (0 : ℝ) 1 :=
      Ioo_mem_nhdsLT one_pos
    obtain ⟨b, h3, h4⟩ := (h2.and h1).exists
    exact ⟨b, h3, h4⟩
  have hc : ContinuousOn C.d1 (Set.Icc 0 b) :=
    C.d1_cont.mono fun e he => ⟨he.1, he.2.trans_lt hb1.2⟩
  obtain ⟨e, he, hex⟩ := intermediate_value_Icc hb1.1.le hc
    (show x ∈ Set.Icc (C.d1 0) (C.d1 b) by rw [C.d1_zero]; exact ⟨hx.le, hb.le⟩)
  refine ⟨e, ⟨lt_of_le_of_ne he.1 ?_, he.2.trans_lt hb1.2⟩, hex⟩
  rintro rfl
  rw [C.d1_zero] at hex; exact hx.ne hex

/-- The agent's expected utility `e t̄ + (1 - e) t̲ - ψ(e)`. -/
def agent (c : Pair) (e : ℝ) : ℝ := c.mean e - C.psi e

/-- **(5.12)-(5.14)** (p. 190): the transfers are nonnegative and `e` is a best choice of the agent
in `[0, 1]`. -/
def Feasible (c : Pair) (e : ℝ) : Prop :=
  (0 ≤ c.hi ∧ 0 ≤ c.lo) ∧ e ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ e' ∈ Set.Icc (0 : ℝ) 1, C.agent c e' ≤ C.agent c e

/-- The principal's expected profit. -/
def value (S c : Pair) (e : ℝ) : ℝ := S.mean e - c.mean e

/-- The solutions of program `(P)` of p. 191. -/
def IsSecondBest (S c : Pair) (e : ℝ) : Prop :=
  C.Feasible c e ∧ ∀ c' e', C.Feasible c' e' → value S c' e' ≤ value S c e

/-- The solutions with verifiable effort: the agent only has to participate. -/
def IsFirstBest (S c : Pair) (e : ℝ) : Prop :=
  ((0 ≤ c.hi ∧ 0 ≤ c.lo) ∧ e ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ C.agent c e) ∧
    ∀ c' e', (0 ≤ c'.hi ∧ 0 ≤ c'.lo) → e' ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ C.agent c' e' →
      value S c' e' ≤ value S c e

variable {C}

/-- Limited liability implies participation. -/
theorem Feasible.participation {c : Pair} {e : ℝ} (h : C.Feasible c e) : 0 ≤ C.agent c e := by
  have h1 := h.2.2 0 ⟨le_rfl, zero_le_one⟩
  have h2 : C.agent c 0 = c.lo := by simp [agent, Pair.mean, C.psi_zero]
  rw [h2] at h1; exact h.1.2.trans h1

/-- **Equation (5.15)** (Laffont-Martimort, p. 190). (i) An effort in `(0, 1)` is a best choice if
and only if `t̄ - t̲ = ψ'(e)`; (ii) effort `0` is a best choice if and only if `t̄ ≤ t̲`; (iii)
effort `1` is never a best choice; (iv) a best choice always exists and is unique. -/
theorem equation_5_15 (c : Pair) :
    (∀ e ∈ Set.Ioo (0 : ℝ) 1, (∀ e' ∈ Set.Icc (0 : ℝ) 1, C.agent c e' ≤ C.agent c e) ↔
      c.hi - c.lo = C.d1 e) ∧
    ((∀ e' ∈ Set.Icc (0 : ℝ) 1, C.agent c e' ≤ C.agent c 0) ↔ c.hi ≤ c.lo) ∧
    (¬ ∀ e' ∈ Set.Icc (0 : ℝ) 1, C.agent c e' ≤ C.agent c 1) ∧
    ∃! e, e ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ e' ∈ Set.Icc (0 : ℝ) 1, C.agent c e' ≤ C.agent c e := by
  have hA : ∀ e, C.agent c e = c.lo + (c.hi - c.lo) * e - C.psi e := fun e => by
    simp only [agent, Pair.mean]; ring
  have p1 : ∀ e ∈ Set.Ioo (0 : ℝ) 1, (∀ e' ∈ Set.Icc (0 : ℝ) 1, C.agent c e' ≤ C.agent c e) ↔
      c.hi - c.lo = C.d1 e := by
    intro e he
    constructor
    · intro h
      have hd : HasDerivAt (C.agent c) ((c.hi - c.lo) * 1 - C.d1 e) e := by
        have h1 := (((hasDerivAt_id' e).const_mul (c.hi - c.lo)).const_add c.lo).sub
          (C.hasDeriv1 e he)
        exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => hA x)
      have hloc : IsLocalMax (C.agent c) e := by
        filter_upwards [Icc_mem_nhds he.1 he.2] with x hx using h x hx
      have := hloc.hasDerivAt_eq_zero hd
      linarith
    · intro h e' he'
      rw [hA, hA, h]
      by_cases hne : e' = e
      · rw [hne]
      · linarith [C.tangent_lt he he' hne]
  have p2 : (∀ e' ∈ Set.Icc (0 : ℝ) 1, C.agent c e' ≤ C.agent c 0) ↔ c.hi ≤ c.lo := by
    constructor
    · intro h
      by_contra hcon
      obtain ⟨e, he, hed⟩ := C.exists_d1_eq (x := (c.hi - c.lo) / 2)
        (by have := not_le.1 hcon; linarith)
      have h1 := h e (Set.Ioo_subset_Icc_self he)
      have h2 := C.tangent_lt he ⟨le_rfl, zero_le_one⟩ he.1.ne
      rw [hA, hA, C.psi_zero] at h1
      rw [C.psi_zero, hed] at h2
      have := mul_pos (sub_pos.2 (not_le.1 hcon)) he.1
      linarith
    · intro h e' he'
      rw [hA, hA, C.psi_zero]
      have h1 : 0 ≤ C.psi e' := by
        rcases he'.1.eq_or_lt with h0 | h0
        · rw [← h0, C.psi_zero]
        · -- the disutility is above its tangent at every smaller effort
          have hhalf : e' / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [he'.2]⟩
          have h2 := C.tangent_lt hhalf he' (by linarith)
          have h5 := C.d1_pos hhalf
          have h6 : 0 ≤ C.psi (e' / 2) := by
            have hmono : MonotoneOn C.psi (Set.Icc 0 1) := by
              refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) C.psi_cont ?_ ?_
              · rw [interior_Icc]
                exact fun x hx => (C.hasDeriv1 x hx).differentiableAt.differentiableWithinAt
              · rw [interior_Icc]
                exact fun x hx => by rw [(C.hasDeriv1 x hx).deriv]; exact (C.d1_pos hx).le
            have := hmono ⟨le_rfl, zero_le_one⟩ (Set.Ioo_subset_Icc_self hhalf) hhalf.1.le
            rwa [C.psi_zero] at this
          have h7 := mul_pos h5 (by linarith : 0 < e' - e' / 2)
          linarith
      have := mul_nonneg (sub_nonneg.2 h) he'.1
      linarith
  have p3 : ¬ ∀ e' ∈ Set.Icc (0 : ℝ) 1, C.agent c e' ≤ C.agent c 1 := by
    intro h
    obtain ⟨e, he, hed⟩ := C.exists_d1_eq (x := max (c.hi - c.lo) 0 + 1)
      (by linarith [le_max_right (c.hi - c.lo) 0])
    have h1 := h e (Set.Ioo_subset_Icc_self he)
    have h2 := C.tangent_lt he ⟨zero_le_one, le_rfl⟩ he.2.ne'
    rw [hA, hA] at h1
    rw [hed] at h2
    have h3 := mul_le_mul_of_nonneg_right (le_max_left (c.hi - c.lo) 0) (sub_pos.2 he.2).le
    linarith [he.2]
  refine ⟨p1, p2, p3, ?_⟩
  rcases le_or_gt c.hi c.lo with h | h
  · refine ⟨0, ⟨⟨le_rfl, zero_le_one⟩, p2.2 h⟩, ?_⟩
    rintro e ⟨he, hopt⟩
    by_contra hne
    have he0 : 0 < e := lt_of_le_of_ne he.1 (Ne.symm hne)
    rcases he.2.eq_or_lt with h1 | h1
    · subst h1; exact p3 hopt
    · have := (p1 e ⟨he0, h1⟩).1 hopt
      linarith [C.d1_pos ⟨he0, h1⟩]
  · obtain ⟨e, he, hed⟩ := C.exists_d1_eq (sub_pos.2 h)
    refine ⟨e, ⟨Set.Ioo_subset_Icc_self he, (p1 e he).2 hed.symm⟩, ?_⟩
    rintro e' ⟨he', hopt⟩
    have h0 : e' ≠ 0 := by rintro rfl; exact absurd (p2.1 hopt) (not_le.2 h)
    have h1 : e' ≠ 1 := by rintro rfl; exact p3 hopt
    have hI : e' ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne he'.1 h0.symm, lt_of_le_of_ne he'.2 h1⟩
    have h2 := (p1 e' hI).1 hopt
    exact C.d1_strictMono.injOn (Set.Ioo_subset_Ico_self hI) (Set.Ioo_subset_Ico_self he)
      (by rw [← h2, hed])

/-- **Page 191**: limited liability binds after the low output. An effort `e` that is induced is
below `1` and costs at least `e ψ'(e)`, with equality only for the contract `(ψ'(e), 0)`; and that
contract induces it. -/
theorem cost_of_effort {e : ℝ} :
    (∀ c, C.Feasible c e → e < 1 ∧ e * C.d1 e ≤ c.mean e ∧
      (c.mean e ≤ e * C.d1 e → c = ⟨C.d1 e, 0⟩)) ∧
    (e ∈ Set.Ico (0 : ℝ) 1 → C.Feasible ⟨C.d1 e, 0⟩ e) := by
  constructor
  · intro c hc
    obtain ⟨p1, p2, p3, -⟩ := C.equation_5_15 c
    have h1 : e < 1 := lt_of_le_of_ne hc.2.1.2 (by rintro rfl; exact p3 hc.2.2)
    rcases hc.2.1.1.eq_or_lt with h0 | h0
    · subst h0
      have h2 := p2.1 hc.2.2
      have h3 : c.mean 0 = c.lo := by simp [Pair.mean]
      refine ⟨h1, by rw [zero_mul, h3]; exact hc.1.2, fun h => ?_⟩
      rw [zero_mul, h3] at h
      have hlo := le_antisymm h hc.1.2
      ext
      · rw [C.d1_zero]; exact le_antisymm (h2.trans h) hc.1.1
      · exact hlo
    · have h2 := (p1 e ⟨h0, h1⟩).1 hc.2.2
      have h3 : c.mean e = c.lo + e * C.d1 e := by rw [← h2]; simp only [Pair.mean]; ring
      refine ⟨h1, by rw [h3]; linarith [hc.1.2], fun h => ?_⟩
      have hlo : c.lo = 0 := le_antisymm (by linarith) hc.1.2
      ext
      · simp only; linarith
      · exact hlo
  · intro he
    obtain ⟨p1, p2, -, -⟩ := C.equation_5_15 ⟨C.d1 e, 0⟩
    rcases he.1.eq_or_lt with h0 | h0
    · subst h0
      exact ⟨⟨C.d1_zero.ge, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, p2.2 C.d1_zero.le⟩
    · have hI : e ∈ Set.Ioo (0 : ℝ) 1 := ⟨h0, he.2⟩
      exact ⟨⟨(C.d1_pos hI).le, le_rfl⟩, Set.Ioo_subset_Icc_self hI, (p1 e hI).2 (sub_zero _)⟩

theorem marginalCost_strictMono :
    StrictMonoOn (fun e => C.d1 e + e * C.d2 e) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  have h1 := C.d1_strictMono (Set.Ioo_subset_Ico_self hx) (Set.Ioo_subset_Ico_self hy) hxy
  have h2 := mul_le_mul hxy.le (C.d2_mono hx hy hxy.le) (C.d2_pos x hx).le hy.1.le
  exact add_lt_add_of_lt_of_le h1 h2

/-- **The second-best effort, (5.16)** (Laffont-Martimort, p. 191). When the high output is worth
more, there is exactly one effort `e^SB` in `(0, 1)` with
`ΔS = ψ'(e^SB) + e^SB ψ''(e^SB)`. The contract that pays `ψ'(e^SB)` after the high output and
nothing after the low one is optimal among all contracts and all efforts they induce, and it is the
only optimum. -/
theorem second_best {S : Pair} (hS : S.lo < S.hi) :
    ∃ e ∈ Set.Ioo (0 : ℝ) 1, S.hi - S.lo = C.d1 e + e * C.d2 e ∧
      (∀ e' ∈ Set.Ioo (0 : ℝ) 1, S.hi - S.lo = C.d1 e' + e' * C.d2 e' → e' = e) ∧
      C.IsSecondBest S ⟨C.d1 e, 0⟩ e ∧
      ∀ c e', C.IsSecondBest S c e' → c = ⟨C.d1 e, 0⟩ ∧ e' = e := by
  set D := S.hi - S.lo with hD
  have hDpos : 0 < D := sub_pos.2 hS
  set R : ℝ → ℝ := fun e => S.lo + D * e - e * C.d1 e with hR
  have hval : ∀ e, value S ⟨C.d1 e, 0⟩ e = R e := fun e => by
    simp only [value, Pair.mean, hR, hD]; ring
  -- beyond some effort the reduced profit is below that of no effort
  obtain ⟨a, ha, had⟩ := C.exists_d1_eq hDpos
  have hbeyond : ∀ e, a < e → e < 1 → R e < R 0 := fun e h1 h2 => by
    have h3 := C.d1_strictMono (Set.Ioo_subset_Ico_self ha) ⟨(ha.1.trans h1).le, h2⟩ h1
    rw [had] at h3
    have := mul_lt_mul_of_pos_left h3 (ha.1.trans h1)
    simp only [hR]; linarith
  have hcont : ContinuousOn R (Set.Icc 0 a) := by
    have h1 : ContinuousOn C.d1 (Set.Icc 0 a) :=
      C.d1_cont.mono fun e he => ⟨he.1, he.2.trans_lt ha.2⟩
    exact ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn).sub
      (continuousOn_id.mul h1)
  obtain ⟨e, heI, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, ha.1.le⟩ hcont
  have he1 : e < 1 := heI.2.trans_lt ha.2
  have hmax' : ∀ e' ∈ Set.Ico (0 : ℝ) 1, R e' ≤ R e := fun e' he' => by
    rcases le_or_gt e' a with h | h
    · exact hmax ⟨he'.1, h⟩
    · exact (hbeyond e' h he'.2).le.trans (hmax ⟨le_rfl, ha.1.le⟩)
  have hfoc : ∀ e' ∈ Set.Ico (0 : ℝ) 1, (∀ x ∈ Set.Ico (0 : ℝ) 1, R x ≤ R e') →
      e' ∈ Set.Ioo (0 : ℝ) 1 ∧ D = C.d1 e' + e' * C.d2 e' := by
    intro e' he' hopt
    have h0 : 0 < e' := by
      refine lt_of_le_of_ne he'.1 ?_
      rintro rfl
      obtain ⟨x, hx, hxd⟩ := C.exists_d1_eq (half_pos hDpos)
      have h1 := hopt x (Set.Ioo_subset_Ico_self hx)
      simp only [hR, hxd] at h1
      have := mul_pos hDpos hx.1
      linarith
    have hI : e' ∈ Set.Ioo (0 : ℝ) 1 := ⟨h0, he'.2⟩
    have hd : HasDerivAt R (D * 1 - (1 * C.d1 e' + e' * C.d2 e')) e' :=
      (((hasDerivAt_id' e').const_mul D).const_add S.lo).sub
        ((hasDerivAt_id' e').mul (C.hasDeriv2 e' hI))
    have hloc : IsLocalMax R e' := by
      filter_upwards [Ioo_mem_nhds hI.1 hI.2] with x hx using hopt x (Set.Ioo_subset_Ico_self hx)
    have := hloc.hasDerivAt_eq_zero hd
    exact ⟨hI, by linarith⟩
  obtain ⟨hI, hD2⟩ := hfoc e ⟨heI.1, he1⟩ hmax'
  have huniq : ∀ e' ∈ Set.Ioo (0 : ℝ) 1, D = C.d1 e' + e' * C.d2 e' → e' = e :=
    fun e' he' h => marginalCost_strictMono.injOn he' hI (h.symm.trans hD2)
  have hupper : ∀ c e', C.Feasible c e' → value S c e' ≤ R e' := fun c e' h => by
    have := (cost_of_effort.1 c h).2.1
    have h2 : S.mean e' = S.lo + D * e' := by simp only [Pair.mean, hD]; ring
    simp only [value, h2, hR]; linarith
  have hfeas := (cost_of_effort (C := C) (e := e)).2 ⟨heI.1, he1⟩
  refine ⟨e, hI, hD2, huniq, ⟨hfeas, fun c' e' h => ?_⟩, fun c e' h => ?_⟩
  · rw [hval]
    exact (hupper c' e' h).trans (hmax' e' ⟨h.2.1.1, (cost_of_effort.1 c' h).1⟩)
  · have h1 := h.2 _ _ hfeas
    rw [hval] at h1
    have h2 := hupper c e' h.1
    have h3 := cost_of_effort.1 c h.1
    have h4 := hfoc e' ⟨h.1.2.1.1, h3.1⟩ fun x hx => (hmax' x hx).trans (h1.trans h2)
    have h5 := huniq e' h4.1 h4.2
    subst h5
    refine ⟨h3.2.2 ?_, rfl⟩
    have h6 : S.mean e' = S.lo + D * e' := by simp only [Pair.mean, hD]; ring
    simp only [value, h6, hR] at h1
    linarith

/-- **The first-best effort, (5.17)** (Laffont-Martimort, p. 191): the only optimal effort when
effort is verifiable is the unique `e*` in `(0, 1)` with `ΔS = ψ'(e*)`. -/
theorem first_best {S : Pair} (hS : S.lo < S.hi) :
    ∃ e ∈ Set.Ioo (0 : ℝ) 1, S.hi - S.lo = C.d1 e ∧
      C.IsFirstBest S (Pair.const (C.psi e)) e ∧ ∀ c e', C.IsFirstBest S c e' → e' = e := by
  obtain ⟨e, he, hed⟩ := C.exists_d1_eq (sub_pos.2 hS)
  have hpsi : 0 ≤ C.psi e := by
    have h1 := (C.equation_5_15 ⟨0, 0⟩).2.1.2 le_rfl e (Set.Ioo_subset_Icc_self he)
    simp only [agent, Pair.mean, C.psi_zero] at h1
    linarith
  have hS' : ∀ x, S.mean x = S.lo + (S.hi - S.lo) * x := fun x => by
    simp only [Pair.mean]; ring
  have hle : ∀ c e', e' ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ C.agent c e' →
      value S c e' ≤ S.lo + (S.hi - S.lo) * e - C.psi e ∧
        (e' ≠ e → value S c e' < S.lo + (S.hi - S.lo) * e - C.psi e) := by
    intro c e' he' ha
    have h1 : value S c e' ≤ S.lo + (S.hi - S.lo) * e' - C.psi e' := by
      simp only [agent] at ha; simp only [value, hS']; linarith
    have h2 : e' ≠ e → value S c e' < S.lo + (S.hi - S.lo) * e - C.psi e := fun hne => by
      have := C.tangent_lt he he' hne
      rw [hed] at this; linarith
    refine ⟨?_, h2⟩
    by_cases hne : e' = e
    · subst hne; exact h1
    · exact (h2 hne).le
  have hv : value S (Pair.const (C.psi e)) e = S.lo + (S.hi - S.lo) * e - C.psi e := by
    simp only [value, hS', Pair.mean_const]
  have hfe : 0 ≤ C.agent (Pair.const (C.psi e)) e := by
    simp only [agent, Pair.mean_const, sub_self, le_refl]
  refine ⟨e, he, hed.symm, ⟨⟨⟨hpsi, hpsi⟩, Set.Ioo_subset_Icc_self he, hfe⟩,
    fun c' e' _ h2 h3 => ?_⟩, fun c e' h => ?_⟩
  · rw [hv]; exact (hle c' e' h2 h3).1
  · by_contra hne
    have h1 := (hle c e' h.1.2.1 h.1.2.2).2 hne
    have h2 := h.2 (Pair.const (C.psi e)) e ⟨hpsi, hpsi⟩ (Set.Ioo_subset_Icc_self he) hfe
    rw [hv] at h2; linarith

/-- **(5.16)-(5.17) and the rent** (Laffont-Martimort, p. 191): every second-best effort is strictly
below every first-best effort, and the agent's rent `e^SB ψ'(e^SB) - ψ(e^SB)` is strictly
positive. -/
theorem equation_5_16_5_17 {S c c' : Pair} (hS : S.lo < S.hi) {eSB eFB : ℝ}
    (h1 : C.IsSecondBest S c eSB) (h2 : C.IsFirstBest S c' eFB) :
    eSB < eFB ∧ C.agent c eSB = eSB * C.d1 eSB - C.psi eSB ∧ 0 < C.agent c eSB := by
  obtain ⟨e, he, hfoc, -, -, hu⟩ := C.second_best hS
  obtain ⟨e', he', hfoc', -, hu'⟩ := C.first_best hS
  obtain ⟨hc, rfl⟩ := hu c eSB h1
  have := hu' c' eFB h2
  subst this
  have hrent : C.agent c eSB = eSB * C.d1 eSB - C.psi eSB := by
    rw [hc]; simp only [agent, Pair.mean]; ring
  refine ⟨?_, hrent, ?_⟩
  · by_contra hcon
    have h3 := C.d1_strictMono.monotoneOn (Set.Ioo_subset_Ico_self he')
      (Set.Ioo_subset_Ico_self he) (not_lt.1 hcon)
    have := mul_pos he.1 (C.d2_pos eSB he)
    linarith
  · rw [hrent]
    have := C.tangent_lt he ⟨le_rfl, zero_le_one⟩ he.1.ne
    rw [C.psi_zero] at this; linarith

end EffortCost

/-- A disutility that satisfies all the assumptions: `ψ(e) = 1 - √(1 - e²)`. -/
noncomputable def circleCost : EffortCost where
  psi := fun e => 1 - Real.sqrt (1 - e ^ 2)
  d1 := fun e => e / Real.sqrt (1 - e ^ 2)
  d2 := fun e => 1 / Real.sqrt (1 - e ^ 2) ^ 3
  psi_zero := by simp
  psi_cont := by fun_prop
  d1_zero := by simp
  d1_cont := by
    refine continuousOn_id.div (by fun_prop) fun e he => ?_
    exact (Real.sqrt_pos.2 (by nlinarith [he.1, he.2])).ne'
  d1_top := by
    have h1 : Filter.Tendsto (fun e : ℝ => Real.sqrt (1 - e ^ 2)) (nhdsWithin 1 (Set.Iio 1))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun e : ℝ => Real.sqrt (1 - e ^ 2) := by fun_prop
        have h2 := this.tendsto 1
        norm_num at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (one_pos : (0 : ℝ) < 1)] with e he
        exact Real.sqrt_pos.2 (by nlinarith [he.1, he.2])
    have h2 : Filter.Tendsto (fun e : ℝ => e) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
      nhdsWithin_le_nhds
    exact h2.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp h1)
  hasDeriv1 := fun e he => by
    have h0 : 0 < 1 - e ^ 2 := by nlinarith [he.1, he.2]
    have h1 : HasDerivAt (fun e : ℝ => 1 - e ^ 2) (-(2 * e)) e := by
      simpa using ((hasDerivAt_id' e).pow 2).const_sub 1
    have h2 := (h1.sqrt h0.ne').const_sub 1
    have hs := (Real.sqrt_pos.2 h0).ne'
    convert h2 using 1
    field_simp
  hasDeriv2 := fun e he => by
    have h0 : 0 < 1 - e ^ 2 := by nlinarith [he.1, he.2]
    have h1 : HasDerivAt (fun e : ℝ => 1 - e ^ 2) (-(2 * e)) e := by
      simpa using ((hasDerivAt_id' e).pow 2).const_sub 1
    have hs := (Real.sqrt_pos.2 h0).ne'
    have h2 := (hasDerivAt_id' e).div (h1.sqrt h0.ne') hs
    have hsq := Real.sq_sqrt h0.le
    convert h2 using 1
    field_simp
    rw [hsq]; ring
  d2_pos := fun e he => by
    have : 0 < Real.sqrt (1 - e ^ 2) := Real.sqrt_pos.2 (by nlinarith [he.1, he.2])
    positivity
  d2_mono := fun x hx y hy hxy => by
    have h1 : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.2 (by nlinarith [hy.1, hy.2])
    have h2 : Real.sqrt (1 - y ^ 2) ≤ Real.sqrt (1 - x ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [hx.1])
    exact one_div_le_one_div_of_le (pow_pos h1 3) (pow_le_pow_left₀ h1.le h2 3)

end Incentives.MoralHazardConstraints
