/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesFullCommitment.TwoPeriodContract
import Mathlib.Topology.Order.OrderClosed

/-!
# Memory and the martingale property

Laffont and Martimort, Section 8.4.2 (pp. 305-306): Proposition 8.3. All statements are about the
full problem (P) of `TwoPeriodContract`.

* `foc_direction`: first-order conditions of the full problem, derived by feasible variations.
* `equation_8_36`: the martingale property of the marginal cost of utility.
* `proposition_8_3`: memory, the martingale property, the binding constraints.
* `equation_8_27_8_35`: the multipliers of (P'), their signs and the printed first-order conditions.
* `claim_8_33_printed_false`: the printed direction of the comparison of promises (p. 306).
* `claim_8_covary`: first-period utilities and promises covary positively.
* `claim_8_effort_valuable`: high effort in both periods is optimal when `S̄ - S̲` is large.
-/

namespace Incentives.FullCommitment

open Incentives.MoralHazard Incentives.MoralHazardConstraints

/-- The marginal cost `h'(v) = 1 / u'(h(v))` of the utility level `v`. -/
noncomputable def marginalCost (U : Utility) (du : ℝ → ℝ) (v : ℝ) : ℝ := 1 / du (U.h v)

/-- Move the utility levels `w` by `ε` in the direction `d`. -/
def Long.shift (w : Long) (ε : ℝ) (d : Long) : Long :=
  ⟨⟨w.one.hi + ε * d.one.hi, w.one.lo + ε * d.one.lo⟩,
    ⟨w.hi.hi + ε * d.hi.hi, w.hi.lo + ε * d.hi.lo⟩,
    ⟨w.lo.hi + ε * d.lo.hi, w.lo.lo + ε * d.lo.lo⟩⟩

variable {B : Binary} {U : Utility} {δ U0 : ℝ} {du : ℝ → ℝ}

/-- The derivative of the expected cost at `w` in the direction `d`. -/
noncomputable def costSlope (B : Binary) (U : Utility) (δ : ℝ) (du : ℝ → ℝ) (w d : Long) : ℝ :=
  pdv B δ .high ⟨⟨marginalCost U du w.one.hi * d.one.hi, marginalCost U du w.one.lo * d.one.lo⟩,
    ⟨marginalCost U du w.hi.hi * d.hi.hi, marginalCost U du w.hi.lo * d.hi.lo⟩,
    ⟨marginalCost U du w.lo.hi * d.lo.hi, marginalCost U du w.lo.lo * d.lo.lo⟩⟩

theorem hasDerivAt_h_line (hdu : U.HasMarginal du) {a : ℝ} (ha : a ∈ interior U.levels) (b : ℝ) :
    HasDerivAt (fun ε => U.h (a + ε * b)) (marginalCost U du a * b) 0 := by
  have h1 := U.hasDerivAt_h hdu ha
  have h2 : HasDerivAt (fun ε : ℝ => a + ε * b) b 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a
  have h1' : HasDerivAt U.h (marginalCost U du a) (a + 0 * b) := by
    rw [zero_mul, add_zero]; exact h1
  exact h1'.comp 0 h2

theorem hasDerivAt_cost (hdu : U.HasMarginal du) {w : Long} (hw : w.InSet (interior U.levels))
    (d : Long) : HasDerivAt (fun ε => pdv B δ .high ((w.shift ε d).map U.h))
      (costSlope B U δ du w d) 0 := by
  have a1 := hasDerivAt_h_line hdu hw.1.1 d.one.hi
  have a2 := hasDerivAt_h_line hdu hw.1.2 d.one.lo
  have a3 := hasDerivAt_h_line hdu hw.2.1.1 d.hi.hi
  have a4 := hasDerivAt_h_line hdu hw.2.1.2 d.hi.lo
  have a5 := hasDerivAt_h_line hdu hw.2.2.1 d.lo.hi
  have a6 := hasDerivAt_h_line hdu hw.2.2.2 d.lo.lo
  exact ((a1.const_mul B.p1).add (a2.const_mul (1 - B.p1))).add
    (((((a3.const_mul B.p1).add (a4.const_mul (1 - B.p1))).const_mul B.p1).add
      (((a5.const_mul B.p1).add (a6.const_mul (1 - B.p1))).const_mul (1 - B.p1))).const_mul δ)

/-- A function that does not fall to the right of `0` has a nonnegative derivative there. -/
theorem deriv_nonneg_of_right {g : ℝ → ℝ} {D : ℝ} (hg : HasDerivAt g D 0)
    (h : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), g 0 ≤ g ε) : 0 ≤ D := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi (0 : ℝ))
    (by simp)).1 hg.hasDerivWithinAt
  refine ge_of_tendsto h1 ?_
  filter_upwards [h, self_mem_nhdsWithin] with ε h2 h3
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (le_of_lt h3))

theorem shift_zero (w d : Long) : w.shift 0 d = w := by simp [Long.shift]

/-- **First-order conditions by feasible variations.** If `w` has least cost in a set `F` of utility
levels and moving a little from `w` in the direction `d` stays in `F`, then the cost does not fall
in the direction `d`. -/
theorem foc_direction (hdu : U.HasMarginal du) {F : Long → Prop} {w d : Long}
    (hw : w.InSet (interior U.levels))
    (hmin : ∀ v, F v → pdv B δ .high (w.map U.h) ≤ pdv B δ .high (v.map U.h))
    (hF : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), F (w.shift ε d)) : 0 ≤ costSlope B U δ du w d := by
  refine deriv_nonneg_of_right (hasDerivAt_cost hdu hw d) ?_
  filter_upwards [hF] with ε h
  rw [shift_zero]; exact hmin _ h

/-- Small moves keep interior levels available. -/
theorem eventually_levels {w : Long} (hw : w.InSet (interior U.levels)) (d : Long) :
    ∀ᶠ ε in nhds 0, (w.shift ε d).InSet U.levels := by
  have key : ∀ {a : ℝ}, a ∈ interior U.levels →
      ∀ b, ∀ᶠ ε in nhds (0 : ℝ), a + ε * b ∈ U.levels := by
    intro a ha b
    have hc : ContinuousAt (fun ε : ℝ => a + ε * b) 0 := by fun_prop
    refine hc.eventually_mem ?_
    simpa using mem_interior_iff_mem_nhds.1 ha
  filter_upwards [key hw.1.1 d.one.hi, key hw.1.2 d.one.lo, key hw.2.1.1 d.hi.hi,
    key hw.2.1.2 d.hi.lo, key hw.2.2.1 d.lo.hi, key hw.2.2.2 d.lo.lo] with ε h1 h2 h3 h4 h5 h6
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩

/-- Pay one unit of utility more after a high first output now, and `1/δ` less in the next period.
-/
noncomputable def delayHi (δ s : ℝ) : Long := ⟨⟨s, 0⟩, ⟨-(s / δ), -(s / δ)⟩, ⟨0, 0⟩⟩

/-- The same after a low first output. -/
noncomputable def delayLo (δ s : ℝ) : Long := ⟨⟨0, s⟩, ⟨0, 0⟩, ⟨-(s / δ), -(s / δ)⟩⟩

theorem delayHi_feasible (hδ : 0 < δ) {w : Long} (hw : LevelFeasible B U δ U0 w)
    (hi : w.InSet (interior U.levels)) (s : ℝ) :
    ∀ᶠ ε in nhds 0, LevelFeasible B U δ U0 (w.shift ε (delayHi δ s)) := by
  obtain ⟨-, ⟨h2, h3⟩, h4, h5⟩ := (levelFeasible_iff hδ).1 hw
  filter_upwards [eventually_levels hi (delayHi δ s)] with ε h
  have e : ∀ x y : ℝ, x + ε * s + δ * (y + ε * -(s / δ)) = x + δ * y := fun x y => by
    field_simp; ring
  refine (levelFeasible_iff hδ).2 ⟨h, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [Long.shift, delayHi, promise, Pair.mean, mul_zero, add_zero] at *
  · linarith
  · exact h3
  · have := e w.one.hi (B.p1 * w.hi.hi + (1 - B.p1) * w.hi.lo - B.psi); linarith
  · have := e w.one.hi (B.p1 * w.hi.hi + (1 - B.p1) * w.hi.lo - B.psi)
    refine h5.trans_eq ?_
    rw [← this]; ring

theorem delayLo_feasible (hδ : 0 < δ) {w : Long} (hw : LevelFeasible B U δ U0 w)
    (hi : w.InSet (interior U.levels)) (s : ℝ) :
    ∀ᶠ ε in nhds 0, LevelFeasible B U δ U0 (w.shift ε (delayLo δ s)) := by
  obtain ⟨-, ⟨h2, h3⟩, h4, h5⟩ := (levelFeasible_iff hδ).1 hw
  filter_upwards [eventually_levels hi (delayLo δ s)] with ε h
  have e : ∀ x y : ℝ, x + ε * s + δ * (y + ε * -(s / δ)) = x + δ * y := fun x y => by
    field_simp; ring
  refine (levelFeasible_iff hδ).2 ⟨h, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [Long.shift, delayLo, promise, Pair.mean, mul_zero, add_zero] at *
  · exact h2
  · linarith
  · have := e w.one.lo (B.p1 * w.lo.hi + (1 - B.p1) * w.lo.lo - B.psi); linarith
  · have := e w.one.lo (B.p1 * w.lo.hi + (1 - B.p1) * w.lo.lo - B.psi)
    refine h5.trans_eq ?_
    rw [← this]; ring

theorem costSlope_delayHi (hδ : 0 < δ) (w : Long) (s : ℝ) : costSlope B U δ du w (delayHi δ s) =
    s * B.p1 * (marginalCost U du w.one.hi - (w.hi.map (marginalCost U du)).mean B.p1) := by
  simp only [costSlope, pdv, Plan.high, Binary.prob, ↓reduceIte, delayHi, Pair.mean, Pair.map]
  field_simp; ring

theorem costSlope_delayLo (hδ : 0 < δ) (w : Long) (s : ℝ) : costSlope B U δ du w (delayLo δ s) =
    s * (1 - B.p1) *
      (marginalCost U du w.one.lo - (w.lo.map (marginalCost U du)).mean B.p1) := by
  simp only [costSlope, pdv, Plan.high, Binary.prob, ↓reduceIte, delayLo, Pair.mean, Pair.map]
  field_simp; ring

/-- **(8.36) and (8.34)-(8.35)** (Laffont-Martimort, pp. 305-306), the martingale property: at the
optimal long-term contract the marginal cost of the agent's utility of period 1 equals the expected
marginal cost of period 2, after each first output. -/
theorem equation_8_36 (hdu : U.HasMarginal du) (hδ : 0 < δ) {w : Long}
    (hw : IsLevelMin B U δ U0 w) (hi : w.InSet (interior U.levels)) :
    marginalCost U du w.one.hi = (w.hi.map (marginalCost U du)).mean B.p1 ∧
      marginalCost U du w.one.lo = (w.lo.map (marginalCost U du)).mean B.p1 := by
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have a := fun s => foc_direction (d := delayHi δ s) hdu hi hw.2
    ((delayHi_feasible hδ hw.1 hi s).filter_mono nhdsWithin_le_nhds)
  have b := fun s => foc_direction (d := delayLo δ s) hdu hi hw.2
    ((delayLo_feasible hδ hw.1 hi s).filter_mono nhdsWithin_le_nhds)
  simp only [costSlope_delayHi hδ, costSlope_delayLo hδ] at a b
  constructor <;> refine le_antisymm ?_ ?_
  · refine sub_nonpos.1 (le_of_mul_le_mul_left ?_ hp); linarith [a (-1)]
  · refine sub_nonneg.1 (le_of_mul_le_mul_left ?_ hp); linarith [a 1]
  · refine sub_nonpos.1 (le_of_mul_le_mul_left ?_ hq); linarith [b (-1)]
  · refine sub_nonneg.1 (le_of_mul_le_mul_left ?_ hq); linarith [b 1]

theorem marginalCost_lt_iff (hU : U.RiskAverse) (hdu : U.HasMarginal du) {v w : ℝ}
    (hv : v ∈ interior U.levels) (hw : w ∈ interior U.levels) :
    marginalCost U du v < marginalCost U du w ↔ v < w := Utility.inv_marginal_lt_iff hU hdu hv hw

theorem marginalCost_pos (hdu : U.HasMarginal du) {v : ℝ} (hv : v ∈ interior U.levels) :
    0 < marginalCost U du v := Utility.inv_marginal_pos hdu hv

/-- The marginal cost of a promise, `C₂'(x) = E[h'(ũ₂)]`, increases strictly in the promise
(footnote 7, p. 306). -/
theorem footnote_8_7 (hU : U.RiskAverse) (hdu : U.HasMarginal du) {x y : ℝ}
    (hx : (B.binding x).InSet (interior U.levels)) (hy : (B.binding y).InSet (interior U.levels)) :
    ((B.binding x).map (marginalCost U du)).mean B.p1 <
      ((B.binding y).map (marginalCost U du)).mean B.p1 ↔ x < y := by
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have key : ∀ {x y : ℝ}, (B.binding x).InSet (interior U.levels) →
      (B.binding y).InSet (interior U.levels) → x < y →
      ((B.binding x).map (marginalCost U du)).mean B.p1 <
        ((B.binding y).map (marginalCost U du)).mean B.p1 := by
    intro x y hx hy h
    have h1 := (marginalCost_lt_iff hU hdu hx.1 hy.1).2 (by simp only [Binary.binding]; linarith)
    have h2 := (marginalCost_lt_iff hU hdu hx.2 hy.2).2 (by simp only [Binary.binding]; linarith)
    exact add_lt_add (mul_lt_mul_of_pos_left h1 hp) (mul_lt_mul_of_pos_left h2 hq)
  refine ⟨fun h => ?_, key hx hy⟩
  by_contra hcon
  rcases (not_lt.1 hcon).eq_or_lt with h' | h'
  · rw [h'] at h; exact lt_irrefl _ h
  · exact lt_asymm h (key hy hx h')

/-- **Memory** (Laffont-Martimort, p. 306): at the optimal contract a high first output is rewarded
in both periods. -/
theorem claim_8_memory (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ) {w : Long}
    (hw : IsLevelMin B U δ U0 w) (hi : w.InSet (interior U.levels)) :
    w.one.lo < w.one.hi ∧ promise B w.lo < promise B w.hi := by
  obtain ⟨⟨e1, e2⟩, -, -⟩ := (claim_8_recursive hU hδ).1 hw
  obtain ⟨m1, m2⟩ := equation_8_36 hdu hδ hw hi
  obtain ⟨-, -, h4, -⟩ := (levelFeasible_iff hδ).1 hw.1
  have i1 := hi.2.1
  have i2 := hi.2.2
  rw [e1] at i1 m1
  rw [e2] at i2 m2
  have hiff : w.one.lo < w.one.hi ↔ promise B w.lo < promise B w.hi := by
    rw [← marginalCost_lt_iff hU hdu hi.1.2 hi.1.1, m1, m2, footnote_8_7 hU hdu i2 i1]
  have h : w.one.lo < w.one.hi := by
    by_contra hcon
    have h1 := not_lt.1 (fun h => hcon (hiff.2 h))
    have h2 := mul_le_mul_of_nonneg_left h1 hδ.le
    linarith [B.spread_pos, not_lt.1 hcon]
  exact ⟨h, hiff.1 h⟩

/-- If `w` has least cost in a set `F` that contains all feasible contracts with the same second
period, and rewards success in period 1, then (8.25) and (8.26) bind. -/
theorem binding_of_min (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ) {w : Long}
    {F : Long → Prop} (hw : LevelFeasible B U δ U0 w)
    (hF : ∀ v, LevelFeasible B U δ U0 v → promise B v.hi = promise B w.hi →
      promise B v.lo = promise B w.lo → F v)
    (hmin : ∀ v, F v → pdv B δ .high (w.map U.h) ≤ pdv B δ .high (v.map U.h))
    (hi : w.InSet (interior U.levels)) (hmem : w.one.lo < w.one.hi) :
    (w.one.hi + δ * promise B w.hi) - (w.one.lo + δ * promise B w.lo) = B.psi / B.dp ∧
      agentValue B δ w .high = U0 := by
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  obtain ⟨-, ⟨h2, h3⟩, h4, h5⟩ := (levelFeasible_iff hδ).1 hw
  have c1 := marginalCost_pos hdu hi.1.1
  have c2 := marginalCost_pos hdu hi.1.2
  have hc := (marginalCost_lt_iff hU hdu hi.1.2 hi.1.1).2 hmem
  have hsmall : ∀ {a b : ℝ} (s : ℝ), a < b → ∀ᶠ ε in nhds (0 : ℝ), a ≤ b + ε * s := by
    intro a b s hab
    have hc : ContinuousAt (fun ε : ℝ => b + ε * s) 0 := by fun_prop
    exact (hc.eventually (lt_mem_nhds (by simpa using hab))).mono fun _ h => h.le
  constructor
  · refine le_antisymm (not_lt.1 fun hlt => ?_) h4
    set d : Long := ⟨⟨-(1 - B.p1), B.p1⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ with hd
    have := foc_direction (d := d) (F := F) hdu hi hmin (by
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [eventually_levels hi d, hsmall (-1) hlt] with ε g1 g2
      refine hF _ ((levelFeasible_iff hδ).2 ⟨g1, ⟨?_, ?_⟩, ?_, ?_⟩)
        (by simp [hd, Long.shift]) (by simp [hd, Long.shift]) <;>
        simp only [hd, Long.shift, promise, Pair.mean, mul_zero, add_zero] at *
      · exact h2
      · exact h3
      · linarith
      · linarith)
    simp only [costSlope, pdv, Plan.high, Binary.prob, ↓reduceIte, hd, Pair.mean, mul_zero,
      add_zero] at this
    have h6 := mul_lt_mul_of_pos_left hc (mul_pos hp hq)
    linarith
  · have h5' := h5
    rw [agentValue_high]
    refine le_antisymm (not_lt.1 fun hlt => ?_) (by linarith)
    set d : Long := ⟨⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ with hd
    have := foc_direction (d := d) (F := F) hdu hi hmin (by
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [eventually_levels hi d, hsmall (-1) hlt] with ε g1 g2
      refine hF _ ((levelFeasible_iff hδ).2 ⟨g1, ⟨?_, ?_⟩, ?_, ?_⟩)
        (by simp [hd, Long.shift]) (by simp [hd, Long.shift]) <;>
        simp only [hd, Long.shift, promise, Pair.mean, mul_zero, add_zero] at *
      · exact h2
      · exact h3
      · linarith
      · linarith)
    simp only [costSlope, pdv, Plan.high, Binary.prob, ↓reduceIte, hd, Pair.mean, mul_zero,
      add_zero] at this
    have h6 := mul_pos hp c1
    have h7 := mul_pos hq c2
    linarith

/-- The first-period incentive constraint (8.25) and the participation constraint (8.26) bind at the
optimum (Laffont-Martimort, p. 305). -/
theorem claim_8_binding (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ) {w : Long}
    (hw : IsLevelMin B U δ U0 w) (hi : w.InSet (interior U.levels)) :
    (w.one.hi + δ * promise B w.hi) - (w.one.lo + δ * promise B w.lo) = B.psi / B.dp ∧
      agentValue B δ w .high = U0 :=
  binding_of_min hU hdu hδ hw.1 (fun _ h _ _ => h) hw.2 hi (claim_8_memory hU hdu hδ hw hi).1

/-- **Proposition 8.3** (Laffont-Martimort, p. 306). Let the agent be strictly risk averse and let
`c` be the optimal long-term contract of the full problem (P), with interior utility levels
`w = u(c)`. Then the contract has memory: after a high first output the utility of period 1, the
promised utility and both utility levels of period 2 are higher. The martingale property
`h'(u₁(q₁)) = E[h'(ũ₂(q₁))]` holds after both outputs. All incentive constraints and the
participation constraint bind. -/
theorem proposition_8_3 (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ) {S : Pair}
    {c : Long} (hc : IsOptimal B U δ U0 S c) (hi : (c.map U.u).InSet (interior U.levels)) :
    let w := c.map U.u
    (w.one.lo < w.one.hi ∧ promise B w.lo < promise B w.hi ∧ w.lo.hi < w.hi.hi ∧
      w.lo.lo < w.hi.lo) ∧
    (marginalCost U du w.one.hi = (w.hi.map (marginalCost U du)).mean B.p1 ∧
      marginalCost U du w.one.lo = (w.lo.map (marginalCost U du)).mean B.p1) ∧
    (w.hi.hi - w.hi.lo = B.psi / B.dp ∧ w.lo.hi - w.lo.lo = B.psi / B.dp ∧
      (w.one.hi + δ * promise B w.hi) - (w.one.lo + δ * promise B w.lo) = B.psi / B.dp ∧
      agentValue B δ w .high = U0) := by
  intro w
  have hw : IsLevelMin B U δ U0 w := (isOptimal_iff_level hc.1.1).1 hc
  obtain ⟨⟨e1, e2⟩, -, -⟩ := (claim_8_recursive hU hδ).1 hw
  obtain ⟨m1, m2⟩ := claim_8_memory hU hdu hδ hw hi
  obtain ⟨b1, b2⟩ := claim_8_binding hU hdu hδ hw hi
  refine ⟨⟨m1, m2, ?_, ?_⟩, equation_8_36 hdu hδ hw hi, ⟨?_, ?_, b1, b2⟩⟩
  · rw [e1, e2]; simp only [Binary.binding]; linarith
  · rw [e1, e2]; simp only [Binary.binding]; linarith
  · rw [e1]; exact B.binding_spread _
  · rw [e2]; exact B.binding_spread _

/-- For a utility function that takes every value, such as `log(1 + t)`, interiority is automatic
and the optimal contract exists: Proposition 8.3 has no hypothesis left. -/
theorem proposition_8_3_univ (hU : U.RiskAverse) (hcl : U.ClosedSublevels) (hdu : U.HasMarginal du)
    (hL : U.levels = Set.univ) (hδ : 0 < δ) (S : Pair) :
    ∃ c, IsOptimal B U δ U0 S c ∧ (∀ c', IsOptimal B U δ U0 S c' → c' = c) ∧
      (c.map U.u).one.lo < (c.map U.u).one.hi ∧
      promise B (c.map U.u).lo < promise B (c.map U.u).hi ∧
      marginalCost U du (c.map U.u).one.hi =
        ((c.map U.u).hi.map (marginalCost U du)).mean B.p1 ∧
      marginalCost U du (c.map U.u).one.lo =
        ((c.map U.u).lo.map (marginalCost U du)).mean B.p1 := by
  have hall : ∀ x : Long, x.InSet (interior U.levels) := fun x => by
    simp [Long.InSet, Pair.InSet, hL]
  -- repeating a static contract is feasible
  have hf : ∃ c, IncentiveFeasible B U δ U0 c := by
    refine ⟨_, ((recursive_feasible (B := B) (U := U) (U0 := U0) hδ (v := B.binding U0)
      (xH := 0) (xL := 0)).2 ⟨by simp [Pair.InSet, hL], ?_, ?_, ?_⟩).contract⟩
    · simp [SecondBest.promises, Pair.InSet, hL]
    · have := B.binding_spread U0; linarith
    · have := (B.binding_constraints U0).2; unfold Pair.mean at this; linarith
  obtain ⟨c, hc, huniq⟩ := existsUnique_optimal hU hcl hδ hf S
  obtain ⟨⟨m1, m2, -⟩, ⟨m3, m4⟩, -⟩ := proposition_8_3 hU hdu hδ hc (hall _)
  exact ⟨c, hc, huniq, m1, m2, m3, m4⟩

/-- **(8.27)-(8.35)** (Laffont-Martimort, p. 305). At the optimum the multipliers
`λ = π₁(1 - π₁)(h'(ū₁) - h'(u̲₁))` of (8.25) and `μ = E[h'(ũ₁)]` of (8.26) are positive and satisfy
the printed first-order conditions, where the marginal cost of a promise is
`C₂'(u₂(q₁)) = E[h'(ũ₂(q₁))]`. -/
theorem equation_8_27_8_35 (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ) {w : Long}
    (hw : IsLevelMin B U δ U0 w) (hi : w.InSet (interior U.levels)) :
    let h' := marginalCost U du
    let C' := fun x => ((B.binding x).map h').mean B.p1
    let lam := B.p1 * (1 - B.p1) * (h' w.one.hi - h' w.one.lo)
    let mu := B.p1 * h' w.one.hi + (1 - B.p1) * h' w.one.lo
    0 < lam ∧ 0 < mu ∧
      B.p1 * h' w.one.hi = lam + mu * B.p1 ∧ (1 - B.p1) * h' w.one.lo = -lam + mu * (1 - B.p1) ∧
      B.p1 * C' (promise B w.hi) = lam + mu * B.p1 ∧
      (1 - B.p1) * C' (promise B w.lo) = -lam + mu * (1 - B.p1) ∧
      lam = B.p1 * (1 - B.p1) * (C' (promise B w.hi) - C' (promise B w.lo)) ∧
      HasDerivAt (B.secondBestCost U) (C' (promise B w.hi)) (promise B w.hi) ∧
      HasDerivAt (B.secondBestCost U) (C' (promise B w.lo)) (promise B w.lo) := by
  intro h' C' lam mu
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  obtain ⟨⟨e1, e2⟩, -, -⟩ := (claim_8_recursive hU hδ).1 hw
  obtain ⟨m1, m2⟩ := equation_8_36 hdu hδ hw hi
  have hc := (marginalCost_lt_iff hU hdu hi.1.2 hi.1.1).2 (claim_8_memory hU hdu hδ hw hi).1
  have k1 : C' (promise B w.hi) = h' w.one.hi := by
    simp only [C', h']; rw [← e1]; exact m1.symm
  have k2 : C' (promise B w.lo) = h' w.one.lo := by
    simp only [C', h']; rw [← e2]; exact m2.symm
  have i1 := hi.2.1
  have i2 := hi.2.2
  rw [e1] at i1
  rw [e2] at i2
  refine ⟨mul_pos (mul_pos hp hq) (sub_pos.2 hc), add_pos (mul_pos hp (marginalCost_pos hdu hi.1.1))
    (mul_pos hq (marginalCost_pos hdu hi.1.2)), by ring, by ring, by rw [k1]; ring,
    by rw [k2]; ring,
    by rw [k1, k2], ?_, ?_⟩
  · exact (SecondBest.cost_hasDerivAt hdu i1).1
  · exact (SecondBest.cost_hasDerivAt hdu i2).1

/-- **The comparison printed on p. 306 is reversed** (Laffont-Martimort): the text deduces from
`λ ≥ 0` in (8.33) that the promise after a high first output is at most the one after a low output,
and then excludes equality. The opposite strict inequality holds, as the conclusion of the same
paragraph says. -/
theorem claim_8_33_printed_false (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ)
    {w : Long} (hw : IsLevelMin B U δ U0 w) (hi : w.InSet (interior U.levels)) :
    ¬ promise B w.hi ≤ promise B w.lo := not_le.2 (claim_8_memory hU hdu hδ hw hi).2

/-- **Page 306** (Laffont-Martimort): the first-period utilities and the promised utilities covary
positively over the first output. -/
theorem claim_8_covary (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ) {w : Long}
    (hw : IsLevelMin B U δ U0 w) (hi : w.InSet (interior U.levels)) :
    let x : Pair := ⟨promise B w.hi, promise B w.lo⟩
    let prod : Pair := ⟨w.one.hi * x.hi, w.one.lo * x.lo⟩
    0 < prod.mean B.p1 - w.one.mean B.p1 * x.mean B.p1 := by
  intro x prod
  obtain ⟨m1, m2⟩ := claim_8_memory hU hdu hδ hw hi
  have e : prod.mean B.p1 - w.one.mean B.p1 * x.mean B.p1 =
      B.p1 * (1 - B.p1) * ((w.one.hi - w.one.lo) * (x.hi - x.lo)) := by
    simp only [prod, Pair.mean]; ring
  rw [e]
  exact mul_pos (mul_pos B.p1_pos (sub_pos.2 B.p1_lt_one)) (mul_pos (sub_pos.2 m1) (sub_pos.2 m2))

/-! ### When high effort in both periods is optimal -/

/-- The agent's utility levels average at least the discounted effort cost per unit of time, so that
the expected payments of any accepted contract are at least `(1 + δ) h(0)`, whatever the effort
strategy, when the reservation utility is zero. -/
theorem payment_lower_bound (hδ : 0 < δ) (h0 : (0 : ℝ) ∈ U.levels) {c : Long} {e : Plan}
    (hc : c.InSet U.transfers) (hv : 0 ≤ agentValue B δ (c.map U.u) e) :
    (1 + δ) * U.h 0 ≤ pdv B δ e c := by
  have hd : (0 : ℝ) < 1 + δ := by positivity
  set E := longTable B δ hδ
  set v := (c.map U.u).toFun with hvdef
  have hvL : ∀ i, v i ∈ U.levels := by
    intro i
    have := hc.map_u
    rcases i with ⟨_ | (_ | _), b⟩ <;> cases b
    exacts [this.1.2, this.1.1, this.2.2.2, this.2.2.1, this.2.1.2, this.2.1.1]
  have h1 := InfoStructure.jensen (P := E.pair e e) hvL
  have e1 : ∑ i, (E.pair e e).p1 i * v i = pdv B δ e (c.map U.u) / (1 + δ) := longTable_mean hδ e _
  have e2 : (E.pair e e).levelCost U v = pdv B δ e c / (1 + δ) := by
    have : (fun i => U.h (v i)) = c.toFun := by
      rw [← Long.toFun_map, Long.map_h_map_u hc]
    unfold InfoStructure.levelCost
    calc ∑ i, (E.pair e e).p1 i * U.h (v i) = E.mean e fun i => U.h (v i) := rfl
      _ = _ := by rw [this]; exact longTable_mean hδ e _
  rw [e1, e2] at h1
  have hcost : 0 ≤ effortCost B δ e := by
    have hpr := B.prob_mem e.one
    have hd : ∀ b, 0 ≤ B.disutility b := fun b => by
      cases b <;> simp [Binary.disutility, B.psi_pos.le]
    exact add_nonneg (hd _) (mul_nonneg hδ.le (add_nonneg (mul_nonneg hpr.1 (hd _))
      (mul_nonneg (sub_nonneg.2 hpr.2.le) (hd _))))
  have h2 : 0 ≤ pdv B δ e (c.map U.u) / (1 + δ) := by
    refine div_nonneg ?_ hd.le
    unfold agentValue at hv; linarith
  have h3 := ((U.h_le_iff h0 h1.1).2 h2).trans h1.2
  rw [le_div_iff₀ hd] at h3
  linarith

/-- **"Effort is extremely valuable"** (Laffont-Martimort, p. 302), made precise: when the return
differential `S̄ - S̲` is large enough, the contract that is optimal among those inducing high
effort in both periods is optimal for the principal among **all** contracts, whatever effort
strategy each of them induces. -/
theorem claim_8_effort_valuable (hδ : 0 < δ) (h0 : (0 : ℝ) ∈ U.levels) {c : Long}
    (hc : IncentiveFeasible B U δ 0 c)
    (hmin : ∀ c', IncentiveFeasible B U δ 0 c' → pdv B δ .high c ≤ pdv B δ .high c') :
    ∃ K, ∀ S : Pair, K ≤ S.hi - S.lo → IsOptimal B U δ 0 S c ∧
      ∀ c' e, c'.InSet U.transfers →
        (∀ e', agentValue B δ (c'.map U.u) e' ≤ agentValue B δ (c'.map U.u) e) →
        0 ≤ agentValue B δ (c'.map U.u) e → profit B δ S c' e ≤ profit B δ S c .high := by
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have hd := B.dp_pos
  -- the least weight of an effort decision
  set k := min 1 (min (δ * B.p1) (δ * (1 - B.p1))) with hk
  have hk0 : 0 < k := lt_min one_pos (lt_min (mul_pos hδ hp) (mul_pos hδ hq))
  have hk1 : k ≤ 1 := min_le_left _ _
  have hk2 : k ≤ δ * B.p1 := (min_le_right _ _).trans (min_le_left _ _)
  have hk3 : k ≤ δ * (1 - B.p1) := (min_le_right _ _).trans (min_le_right _ _)
  set G := pdv B δ .high c - (1 + δ) * U.h 0 with hG
  have hG0 : 0 ≤ G := sub_nonneg.2 (payment_lower_bound hδ h0 hc.1 hc.2.2)
  refine ⟨G / (k * B.dp), fun S hS => ?_⟩
  have hD : 0 ≤ S.hi - S.lo := (div_nonneg hG0 (mul_pos hk0 hd).le).trans hS
  rw [div_le_iff₀ (mul_pos hk0 hd)] at hS
  set X := B.dp * (S.hi - S.lo) with hX
  have hX0 : 0 ≤ X := mul_nonneg hd.le hD
  have hS' : G ≤ k * X := by rw [hX]; linarith
  refine ⟨⟨hc, fun c' hc' => by unfold profit; linarith [hmin c' hc']⟩, fun c' e h1 h2 h3 => ?_⟩
  by_cases he : e = .high
  · subst he
    unfold profit; linarith [hmin c' ⟨h1, h2, h3⟩]
  have hlow := payment_lower_bound hδ h0 h1 h3
  -- the loss of expected returns
  have hpr := B.prob_mem e.one
  have key : ∀ b, S.mean (B.prob b) = S.mean B.p1 - if b then 0 else X := by
    intro b; cases b <;> simp [Binary.prob, hX, Binary.dp, Pair.mean]; ring
  have hloss : k * X ≤ (S.mean B.p1 + δ * S.mean B.p1) -
      (S.mean (B.prob e.one) + δ * (B.prob e.one * S.mean (B.prob e.hi) +
        (1 - B.prob e.one) * S.mean (B.prob e.lo))) := by
    have j1 := mul_le_mul_of_nonneg_right hk1 hX0
    have j2 := mul_le_mul_of_nonneg_right hk2 hX0
    have j3 := mul_le_mul_of_nonneg_right hk3 hX0
    have j4 := mul_nonneg (mul_nonneg hδ.le hp.le) hX0
    have j5 := mul_nonneg (mul_nonneg hδ.le hq.le) hX0
    have j6 := mul_nonneg (mul_nonneg hδ.le hpr.1) hX0
    have j7 := mul_nonneg (mul_nonneg hδ.le (sub_nonneg.2 hpr.2.le)) hX0
    rw [key, key, key]
    obtain ⟨a, b, d⟩ := e
    cases a <;> cases b <;> cases d <;>
      simp only [Binary.prob, Bool.false_eq_true, ↓reduceIte] at * <;>
      first
        | exact absurd rfl he
        | linarith
  have e0 : S.mean B.p1 + δ * S.mean B.p1 = S.mean (B.prob Plan.high.one) +
      δ * (B.prob Plan.high.one * S.mean (B.prob Plan.high.hi) +
        (1 - B.prob Plan.high.one) * S.mean (B.prob Plan.high.lo)) := by
    simp only [Plan.high, Binary.prob, ↓reduceIte]; ring
  rw [e0] at hloss
  unfold profit
  linarith

end Incentives.FullCommitment
