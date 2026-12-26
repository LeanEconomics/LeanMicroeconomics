import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import MWGPrincipalAgent.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import MWGPrincipalAgent.Signal
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The agent's utility of money and its inverse

Laffont and Martimort, Section 4.2.1 (p. 150). The agent's utility is `u(t) - ψ(e)` with `u`
increasing and concave; `h = u⁻¹` is increasing and convex. The book does not say on which transfers
`u` is defined nor what its range is, and the results of the chapter depend on both. `Utility`
therefore records an interval `transfers` of admissible transfers and the interval `levels` of
utility levels they give, with `u` and `h` inverse to each other. A limited liability constraint
`t ≥ a` is a utility with a smaller set of transfers (`Utility.restrict`).

* `Utility.ofConcave`: every continuous, strictly increasing, concave `u` on an interval gives a
  `Utility`; it is `RiskAverse` when `u` is strictly concave.
* `Utility.hasDerivAt_h`: `h'(u(t)) = 1 / u'(t)`; `Utility.inv_marginal_lt`: `1 / u'` increases.
* `Utility.DeepPunishment` (utility unbounded below), `Utility.Normalized` (`u(0) = 0`),
  `Utility.ClosedSublevels` (used for existence).
* Instances: `riskNeutral`, `logUtility`, `caraUtility`.
-/

namespace Incentives.MoralHazard

/-- **The agent's utility of money** (Laffont-Martimort, p. 150): `u` on the interval `transfers`,
with values in `levels`, and its inverse `h`, increasing and convex (that is, `u` is increasing and
concave). -/
structure Utility where
  /-- The admissible transfers. -/
  transfers : Set ℝ
  /-- The utility levels they give. -/
  levels : Set ℝ
  /-- The utility of money. -/
  u : ℝ → ℝ
  /-- The inverse of the utility of money. -/
  h : ℝ → ℝ
  transfers_convex : Convex ℝ transfers
  u_mem : ∀ t ∈ transfers, u t ∈ levels
  h_mem : ∀ v ∈ levels, h v ∈ transfers
  h_u : ∀ t ∈ transfers, h (u t) = t
  u_h : ∀ v ∈ levels, u (h v) = v
  h_strictMono : StrictMonoOn h levels
  h_convex : ConvexOn ℝ levels h

namespace Utility

/-- **Strict risk aversion** (p. 150, `u'' < 0`): the inverse utility is strictly convex. -/
def RiskAverse (U : Utility) : Prop := StrictConvexOn ℝ U.levels U.h

/-- The normalization `u(0) = 0`, used by the book when it says that a zero payment meets the zero
reservation utility (p. 153) and that `h(0) = 0` (p. 176). -/
def Normalized (U : Utility) : Prop := (0 : ℝ) ∈ U.transfers ∧ U.u 0 = 0

/-- Utility is unbounded below: arbitrarily severe punishments are available. -/
def DeepPunishment (U : Utility) : Prop := ∀ x : ℝ, ∃ v ∈ U.levels, v ≤ x

/-- The utility levels that cost at most `K` form a closed set, for every `K`. -/
def ClosedSublevels (U : Utility) : Prop := ∀ K : ℝ, IsClosed {v | v ∈ U.levels ∧ U.h v ≤ K}

/-- `du` is the marginal utility of money, positive on the interior of the transfers. -/
def HasMarginal (U : Utility) (du : ℝ → ℝ) : Prop :=
  ∀ t ∈ interior U.transfers, HasDerivAt U.u (du t) t ∧ 0 < du t

theorem levels_convex (U : Utility) : Convex ℝ U.levels := U.h_convex.1

theorem mem_of_between (U : Utility) {a b v : ℝ} (ha : a ∈ U.levels) (hb : b ∈ U.levels)
    (h1 : a ≤ v) (h2 : v ≤ b) : v ∈ U.levels :=
  U.levels_convex.ordConnected.out ha hb ⟨h1, h2⟩

theorem transfer_mem_of_between (U : Utility) {a b t : ℝ} (ha : a ∈ U.transfers)
    (hb : b ∈ U.transfers) (h1 : a ≤ t) (h2 : t ≤ b) : t ∈ U.transfers :=
  U.transfers_convex.ordConnected.out ha hb ⟨h1, h2⟩

/-- With unbounded punishments every level below an available one is available. -/
theorem DeepPunishment.mem {U : Utility} (hd : U.DeepPunishment) {v w : ℝ} (hv : v ∈ U.levels)
    (hwv : w ≤ v) : w ∈ U.levels := by
  obtain ⟨x, hx, hxw⟩ := hd w
  exact U.mem_of_between hx hv hxw hwv

/-- **Utility is increasing** (p. 150). -/
theorem u_strictMono (U : Utility) : StrictMonoOn U.u U.transfers := by
  intro s hs t ht hst
  by_contra hcon
  have := U.h_strictMono.monotoneOn (U.u_mem t ht) (U.u_mem s hs) (not_lt.1 hcon)
  rw [U.h_u t ht, U.h_u s hs] at this
  linarith

theorem h_le_iff (U : Utility) {v w : ℝ} (hv : v ∈ U.levels) (hw : w ∈ U.levels) :
    U.h v ≤ U.h w ↔ v ≤ w := U.h_strictMono.le_iff_le hv hw

theorem h_lt_iff (U : Utility) {v w : ℝ} (hv : v ∈ U.levels) (hw : w ∈ U.levels) :
    U.h v < U.h w ↔ v < w := U.h_strictMono.lt_iff_lt hv hw

/-- **Utility is concave** (p. 150), from the convexity of its inverse. -/
theorem u_concave (U : Utility) : ConcaveOn ℝ U.transfers U.u := by
  refine ⟨U.transfers_convex, fun s hs t ht a b ha hb hab => ?_⟩
  have hm := U.transfers_convex hs ht ha hb hab
  have hl := U.levels_convex (U.u_mem s hs) (U.u_mem t ht) ha hb hab
  rw [← U.h_le_iff hl (U.u_mem _ hm), U.h_u _ hm]
  have := U.h_convex.2 (U.u_mem s hs) (U.u_mem t ht) ha hb hab
  rwa [U.h_u s hs, U.h_u t ht] at this

/-- Under strict risk aversion the utility of money is strictly concave. -/
theorem RiskAverse.u_strictConcave {U : Utility} (hU : U.RiskAverse) :
    StrictConcaveOn ℝ U.transfers U.u := by
  refine ⟨U.transfers_convex, fun s hs t ht hst a b ha hb hab => ?_⟩
  have hm := U.transfers_convex hs ht ha.le hb.le hab
  have hl := U.levels_convex (U.u_mem s hs) (U.u_mem t ht) ha.le hb.le hab
  rw [← U.h_lt_iff hl (U.u_mem _ hm), U.h_u _ hm]
  have hne : U.u s ≠ U.u t := fun h => hst (by rw [← U.h_u s hs, h, U.h_u t ht])
  have := hU.2 (U.u_mem s hs) (U.u_mem t ht) hne ha hb hab
  rwa [U.h_u s hs, U.h_u t ht] at this

/-- The normalization gives `0 ∈ levels` and `h(0) = 0`. -/
theorem Normalized.zero_level {U : Utility} (hn : U.Normalized) : (0 : ℝ) ∈ U.levels := by
  have := U.u_mem 0 hn.1
  rwa [hn.2] at this

theorem Normalized.h_zero {U : Utility} (hn : U.Normalized) : U.h 0 = 0 := by
  have := U.h_u 0 hn.1
  rwa [hn.2] at this

/-- The inverse utility is continuous: it is an increasing bijection between two intervals. -/
theorem h_continuousOn (U : Utility) : ContinuousOn U.h U.levels := by
  have h1 := U.levels_convex.ordConnected
  have h2 := U.transfers_convex.ordConnected
  let e : U.levels ≃o U.transfers :=
    { toFun := fun v => ⟨U.h v, U.h_mem v v.2⟩
      invFun := fun t => ⟨U.u t, U.u_mem t t.2⟩
      left_inv := fun v => Subtype.ext (U.u_h v v.2)
      right_inv := fun t => Subtype.ext (U.h_u t t.2)
      map_rel_iff' := fun {a b} => U.h_le_iff a.2 b.2 }
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp e.continuous

/-- An interior utility level is given by an interior transfer. -/
theorem h_mem_interior (U : Utility) {v : ℝ} (hv : v ∈ interior U.levels) :
    U.h v ∈ interior U.transfers := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior v hv
  have hv0 := interior_subset hv
  have ha : v - ε / 2 ∈ U.levels := interior_subset (hb (by
    rw [Metric.mem_ball, Real.dist_eq, show v - ε / 2 - v = -(ε / 2) by ring, abs_neg,
      abs_of_pos (by linarith)]; linarith))
  have hb' : v + ε / 2 ∈ U.levels := interior_subset (hb (by
    rw [Metric.mem_ball, Real.dist_eq, show v + ε / 2 - v = ε / 2 by ring,
      abs_of_pos (by linarith)]; linarith))
  rw [mem_interior]
  refine ⟨Set.Ioo (U.h (v - ε / 2)) (U.h (v + ε / 2)), fun t ht => ?_, isOpen_Ioo, ?_, ?_⟩
  · exact U.transfer_mem_of_between (U.h_mem _ ha) (U.h_mem _ hb') ht.1.le ht.2.le
  · exact (U.h_lt_iff ha hv0).2 (by linarith)
  · exact (U.h_lt_iff hv0 hb').2 (by linarith)

/-- **The derivative of the inverse utility** (used in (4.26)-(4.29), p. 160): `h'(v) = 1 / u'(t)`
at `t = h(v)`. -/
theorem hasDerivAt_h (U : Utility) {du : ℝ → ℝ} (hdu : U.HasMarginal du) {v : ℝ}
    (hv : v ∈ interior U.levels) : HasDerivAt U.h (1 / du (U.h v)) v := by
  obtain ⟨hd, hpos⟩ := hdu _ (U.h_mem_interior hv)
  rw [one_div]
  refine HasDerivAt.of_local_left_inverse
    (U.h_continuousOn.continuousAt (mem_interior_iff_mem_nhds.1 hv)) hd hpos.ne' ?_
  filter_upwards [mem_interior_iff_mem_nhds.1 hv] with w hw
  exact U.u_h w hw

/-- The derivative of a strictly convex function on an interval increases strictly. -/
theorem deriv_lt_of_strictConvex {S : Set ℝ} {g : ℝ → ℝ} (hg : StrictConvexOn ℝ S g)
    {a b da db : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) (h1 : HasDerivAt g da a)
    (h2 : HasDerivAt g db b) : da < db := by
  have e1 := MWG.PrincipalAgent.tpa_tangent_gt_convex hg ha hb hab.ne' h1.hasDerivWithinAt
  have e2 := MWG.PrincipalAgent.tpa_tangent_gt_convex hg hb ha hab.ne h2.hasDerivWithinAt
  have hpos : 0 < b - a := sub_pos.2 hab
  by_contra hcon
  have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hpos.le
  nlinarith

/-- **`u'' < 0`** (p. 150): under strict risk aversion marginal utility decreases strictly, in
terms of utility levels. -/
theorem inv_marginal_lt {U : Utility} (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du)
    {v w : ℝ} (hv : v ∈ interior U.levels) (hw : w ∈ interior U.levels) (hvw : v < w) :
    1 / du (U.h v) < 1 / du (U.h w) :=
  deriv_lt_of_strictConvex hU (interior_subset hv) (interior_subset hw) hvw
    (U.hasDerivAt_h hdu hv) (U.hasDerivAt_h hdu hw)

theorem inv_marginal_lt_iff {U : Utility} (hU : U.RiskAverse) {du : ℝ → ℝ}
    (hdu : U.HasMarginal du) {v w : ℝ} (hv : v ∈ interior U.levels)
    (hw : w ∈ interior U.levels) : 1 / du (U.h v) < 1 / du (U.h w) ↔ v < w := by
  refine ⟨fun h => ?_, inv_marginal_lt hU hdu hv hw⟩
  by_contra hcon
  rcases (not_lt.1 hcon).lt_or_eq with h' | h'
  · exact absurd (inv_marginal_lt hU hdu hw hv h') (not_lt.2 h.le)
  · rw [h'] at h; exact lt_irrefl _ h

theorem inv_marginal_eq_iff {U : Utility} (hU : U.RiskAverse) {du : ℝ → ℝ}
    (hdu : U.HasMarginal du) {v w : ℝ} (hv : v ∈ interior U.levels)
    (hw : w ∈ interior U.levels) : 1 / du (U.h v) = 1 / du (U.h w) ↔ v = w := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  rcases lt_trichotomy v w with h' | h' | h'
  · exact absurd h (inv_marginal_lt hU hdu hv hw h').ne
  · exact h'
  · exact absurd h (inv_marginal_lt hU hdu hw hv h').ne'

theorem inv_marginal_pos {U : Utility} {du : ℝ → ℝ} (hdu : U.HasMarginal du) {v : ℝ}
    (hv : v ∈ interior U.levels) : 0 < 1 / du (U.h v) :=
  one_div_pos.2 (hdu _ (U.h_mem_interior hv)).2

/-- The sublevels are closed when punishments are unbounded and rewards are unbounded in money. -/
theorem closedSublevels_of_deep {U : Utility} (hd : U.DeepPunishment)
    (hup : ∀ K : ℝ, ∃ t ∈ U.transfers, K ≤ t) : U.ClosedSublevels := by
  intro K
  by_cases hK : ∃ v ∈ U.levels, U.h v ≤ K
  · obtain ⟨v, hv, hvK⟩ := hK
    obtain ⟨s, hs, hKs⟩ := hup K
    have hKT : K ∈ U.transfers := U.transfer_mem_of_between (U.h_mem v hv) hs hvK hKs
    have : {v | v ∈ U.levels ∧ U.h v ≤ K} = Set.Iic (U.u K) := by
      ext w
      constructor
      · rintro ⟨hw, hwK⟩
        rw [← U.h_u K hKT, U.h_le_iff hw (U.u_mem K hKT)] at hwK
        exact hwK
      · intro hw
        have hwL := hd.mem (U.u_mem K hKT) hw
        refine ⟨hwL, ?_⟩
        have := (U.h_le_iff hwL (U.u_mem K hKT)).2 hw
        rwa [U.h_u K hKT] at this
    rw [this]; exact isClosed_Iic
  · have : {v | v ∈ U.levels ∧ U.h v ≤ K} = ∅ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hK ⟨w, h.1, h.2⟩
    rw [this]; exact isClosed_empty

/-- The sublevels are closed when there is a lowest transfer and rewards are unbounded in money. -/
theorem closedSublevels_of_min {U : Utility} {a : ℝ} (ha : a ∈ U.transfers)
    (hmin : ∀ t ∈ U.transfers, a ≤ t) (hup : ∀ K : ℝ, ∃ t ∈ U.transfers, K ≤ t) :
    U.ClosedSublevels := by
  intro K
  have hua := U.u_mem a ha
  have hlow : ∀ v ∈ U.levels, U.u a ≤ v := fun v hv => by
    rw [← U.h_le_iff hua hv, U.h_u a ha]; exact hmin _ (U.h_mem v hv)
  by_cases hK : a ≤ K
  · obtain ⟨s, hs, hKs⟩ := hup K
    have hKT : K ∈ U.transfers := U.transfer_mem_of_between ha hs hK hKs
    have : {v | v ∈ U.levels ∧ U.h v ≤ K} = Set.Icc (U.u a) (U.u K) := by
      ext w
      constructor
      · rintro ⟨hw, hwK⟩
        rw [← U.h_u K hKT, U.h_le_iff hw (U.u_mem K hKT)] at hwK
        exact ⟨hlow w hw, hwK⟩
      · rintro ⟨hw1, hw2⟩
        have hwL := U.mem_of_between hua (U.u_mem K hKT) hw1 hw2
        refine ⟨hwL, ?_⟩
        have := (U.h_le_iff hwL (U.u_mem K hKT)).2 hw2
        rwa [U.h_u K hKT] at this
    rw [this]; exact isClosed_Icc
  · have : {v | v ∈ U.levels ∧ U.h v ≤ K} = ∅ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hK ((hmin _ (U.h_mem w h.1)).trans h.2)
    rw [this]; exact isClosed_empty

/-- **From the book's assumptions to a `Utility`**: a continuous, strictly increasing and concave
`u` on an interval, with `h` its inverse. -/
noncomputable def ofConcave (T : Set ℝ) (u : ℝ → ℝ) (hc : ConcaveOn ℝ T u)
    (hm : StrictMonoOn u T) (hcont : ContinuousOn u T) : Utility :=
  have hconv : Convex ℝ (u '' T) :=
    (hc.1.isPreconnected.image u hcont).ordConnected.convex
  have hinv : ∀ v ∈ u '' T, Function.invFunOn u T v ∈ T ∧ u (Function.invFunOn u T v) = v :=
    fun _ hv => ⟨Function.invFunOn_mem hv, Function.invFunOn_eq hv⟩
  { transfers := T
    levels := u '' T
    u := u
    h := Function.invFunOn u T
    transfers_convex := hc.1
    u_mem := fun _ ht => ⟨_, ht, rfl⟩
    h_mem := fun v hv => (hinv v hv).1
    h_u := fun t ht => hm.injOn (hinv _ ⟨t, ht, rfl⟩).1 ht (hinv _ ⟨t, ht, rfl⟩).2
    u_h := fun v hv => (hinv v hv).2
    h_strictMono := fun v hv w hw hvw => by
      rw [← hm.lt_iff_lt (hinv v hv).1 (hinv w hw).1, (hinv v hv).2, (hinv w hw).2]
      exact hvw
    h_convex := ⟨hconv, fun v hv w hw a b ha hb hab => by
      have h1 := hinv v hv
      have h2 := hinv w hw
      have h3 := hinv _ (hconv hv hw ha hb hab)
      have h4 := hc.1 h1.1 h2.1 ha hb hab
      rw [← hm.le_iff_le h3.1 h4, h3.2]
      have := hc.2 h1.1 h2.1 ha hb hab
      rwa [h1.2, h2.2] at this⟩ }

/-- A strictly concave `u` gives a risk-averse agent. -/
theorem ofConcave_riskAverse {T : Set ℝ} {u : ℝ → ℝ} (hc : StrictConcaveOn ℝ T u)
    (hm : StrictMonoOn u T) (hcont : ContinuousOn u T) :
    (ofConcave T u hc.concaveOn hm hcont).RiskAverse := by
  have hinv : ∀ v ∈ u '' T, Function.invFunOn u T v ∈ T ∧ u (Function.invFunOn u T v) = v :=
    fun _ hv => ⟨Function.invFunOn_mem hv, Function.invFunOn_eq hv⟩
  have hconv : Convex ℝ (u '' T) := (ofConcave T u hc.concaveOn hm hcont).levels_convex
  refine ⟨hconv, fun v hv w hw hvw a b ha hb hab => ?_⟩
  change Function.invFunOn u T _ < a • Function.invFunOn u T v + b • Function.invFunOn u T w
  have h1 := hinv v hv
  have h2 := hinv w hw
  have h3 := hinv _ (hconv hv hw ha.le hb.le hab)
  have h4 := hc.1 h1.1 h2.1 ha.le hb.le hab
  rw [← hm.lt_iff_lt h3.1 h4, h3.2]
  have hne : Function.invFunOn u T v ≠ Function.invFunOn u T w := fun h => hvw (by
    rw [← h1.2, h, h2.2])
  have := hc.2 h1.1 h2.1 hne ha hb hab
  rwa [h1.2, h2.2] at this

/-- **Limited liability** (p. 156): only transfers at least `a` are admissible. -/
def restrict (U : Utility) (a : ℝ) : Utility where
  transfers := U.transfers ∩ Set.Ici a
  levels := {v | v ∈ U.levels ∧ a ≤ U.h v}
  u := U.u
  h := U.h
  transfers_convex := U.transfers_convex.inter (convex_Ici a)
  u_mem := fun t ht => ⟨U.u_mem t ht.1, by rw [U.h_u t ht.1]; exact ht.2⟩
  h_mem := fun v hv => ⟨U.h_mem v hv.1, hv.2⟩
  h_u := fun t ht => U.h_u t ht.1
  u_h := fun v hv => U.u_h v hv.1
  h_strictMono := fun _ hv _ hw hvw => U.h_strictMono hv.1 hw.1 hvw
  h_convex := by
    refine ⟨?_, fun v hv w hw a b ha hb hab => U.h_convex.2 hv.1 hw.1 ha hb hab⟩
    rw [convex_iff_ordConnected]
    refine ⟨fun v hv w hw x hx => ?_⟩
    have hxL := U.mem_of_between hv.1 hw.1 hx.1 hx.2
    exact ⟨hxL, hv.2.trans ((U.h_le_iff hv.1 hxL).2 hx.1)⟩

theorem restrict_riskAverse {U : Utility} (hU : U.RiskAverse) (a : ℝ) :
    (U.restrict a).RiskAverse :=
  ⟨(U.restrict a).levels_convex, fun _ hv _ hw hvw _ _ ha hb hab =>
    hU.2 hv.1 hw.1 hvw ha hb hab⟩

end Utility

/-- **Risk neutrality** (p. 154): `u(t) = t` and `h(u) = u`, with all real transfers. -/
def riskNeutral : Utility where
  transfers := Set.univ
  levels := Set.univ
  u := id
  h := id
  transfers_convex := convex_univ
  u_mem := fun _ _ => Set.mem_univ _
  h_mem := fun _ _ => Set.mem_univ _
  h_u := fun _ _ => rfl
  u_h := fun _ _ => rfl
  h_strictMono := strictMono_id.strictMonoOn _
  h_convex := convexOn_id convex_univ

/-- The logarithmic agent `u(t) = log(1 + t)` on `t > -1`, with `h(v) = exp v - 1`; every utility
level is available. -/
noncomputable def logUtility : Utility where
  transfers := Set.Ioi (-1)
  levels := Set.univ
  u := fun t => Real.log (1 + t)
  h := fun v => Real.exp v - 1
  transfers_convex := convex_Ioi _
  u_mem := fun _ _ => Set.mem_univ _
  h_mem := fun v _ => by have := Real.exp_pos v; simp only [Set.mem_Ioi]; linarith
  h_u := fun t ht => by
    have : (0 : ℝ) < 1 + t := by have := Set.mem_Ioi.1 ht; linarith
    rw [Real.exp_log this]; ring
  u_h := fun v _ => by rw [show 1 + (Real.exp v - 1) = Real.exp v by ring, Real.log_exp]
  h_strictMono := fun v _ w _ hvw => by have := Real.exp_lt_exp.2 hvw; simp only; linarith
  h_convex := by
    exact (convexOn_exp.add_const (-1)).congr fun _ _ => (sub_eq_add_neg _ _).symm

theorem logUtility_riskAverse : logUtility.RiskAverse :=
  (strictConvexOn_exp.add_const (-1)).congr fun _ _ => (sub_eq_add_neg _ _).symm

theorem logUtility_normalized : logUtility.Normalized := by
  constructor <;> simp [logUtility]

theorem logUtility_deep : logUtility.DeepPunishment := fun x => ⟨x, Set.mem_univ _, le_rfl⟩

theorem logUtility_closed : logUtility.ClosedSublevels :=
  Utility.closedSublevels_of_deep logUtility_deep fun K =>
    ⟨max K 0, by simp only [logUtility, Set.mem_Ioi]; linarith [le_max_right K 0], le_max_left _ _⟩

theorem logUtility_marginal : logUtility.HasMarginal fun t => 1 / (1 + t) := by
  intro t ht
  have h1 : (0 : ℝ) < 1 + t := by
    have := Set.mem_Ioi.1 (interior_subset ht : t ∈ Set.Ioi (-1 : ℝ)); linarith
  refine ⟨?_, one_div_pos.2 h1⟩
  have := ((hasDerivAt_id t).const_add 1).log (by simpa using h1.ne')
  simpa [logUtility] using this

/-- Constant absolute risk aversion gives a strictly concave utility. -/
theorem cara_strictConcave {r : ℝ} (hr : 0 < r) :
    StrictConcaveOn ℝ Set.univ fun t => (1 - Real.exp (-(r * t))) / r := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have hne : -(r * x) ≠ -(r * y) := fun h => hxy (mul_left_cancel₀ hr.ne' (neg_injective h))
  have := strictConvexOn_exp.2 (Set.mem_univ (-(r * x))) (Set.mem_univ (-(r * y))) hne ha hb hab
  simp only [smul_eq_mul] at this ⊢
  rw [show a * ((1 - Real.exp (-(r * x))) / r) + b * ((1 - Real.exp (-(r * y))) / r) =
    ((a + b) - (a * Real.exp (-(r * x)) + b * Real.exp (-(r * y)))) / r by ring, hab,
    show -(r * (a * x + b * y)) = a * -(r * x) + b * -(r * y) by ring]
  exact (div_lt_div_iff_of_pos_right hr).2 (by linarith)

/-- The agent with constant absolute risk aversion `r`: `u(t) = (1 - exp(-rt)) / r` for every real
transfer; utility is unbounded below and bounded above by `1 / r`. -/
noncomputable def caraUtility (r : ℝ) (hr : 0 < r) : Utility :=
  Utility.ofConcave Set.univ (fun t => (1 - Real.exp (-(r * t))) / r)
    (cara_strictConcave hr).concaveOn
    (fun s _ t _ hst => by
      have : Real.exp (-(r * t)) < Real.exp (-(r * s)) :=
        Real.exp_lt_exp.2 (by nlinarith)
      exact (div_lt_div_iff_of_pos_right hr).2 (by linarith))
    (by fun_prop)

theorem caraUtility_riskAverse {r : ℝ} (hr : 0 < r) : (caraUtility r hr).RiskAverse :=
  Utility.ofConcave_riskAverse (cara_strictConcave hr) _ _

theorem caraUtility_normalized {r : ℝ} (hr : 0 < r) : (caraUtility r hr).Normalized := by
  refine ⟨Set.mem_univ _, ?_⟩
  change (1 - Real.exp (-(r * 0))) / r = 0
  simp

theorem caraUtility_marginal {r : ℝ} (hr : 0 < r) :
    (caraUtility r hr).HasMarginal fun t => Real.exp (-(r * t)) := by
  intro t _
  refine ⟨?_, Real.exp_pos _⟩
  change HasDerivAt (fun t => (1 - Real.exp (-(r * t))) / r) _ t
  have h1 : HasDerivAt (fun t : ℝ => -(r * t)) (-(r * 1)) t :=
    ((hasDerivAt_id' t).const_mul r).neg
  refine ((h1.exp.const_sub 1).div_const r).congr_deriv ?_
  field_simp

theorem caraUtility_deep {r : ℝ} (hr : 0 < r) : (caraUtility r hr).DeepPunishment := by
  intro x
  refine ⟨(1 - Real.exp (-(r * x))) / r, ⟨x, Set.mem_univ _, rfl⟩, ?_⟩
  rw [div_le_iff₀ hr]
  linarith [Real.add_one_le_exp (-(r * x))]

theorem caraUtility_closed {r : ℝ} (hr : 0 < r) : (caraUtility r hr).ClosedSublevels :=
  Utility.closedSublevels_of_deep (caraUtility_deep hr) fun K => ⟨K, Set.mem_univ _, le_rfl⟩

end Incentives.MoralHazard

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two efforts, two outcomes: contracts, constraints and the choice of effort

Laffont and Martimort, Section 4.2 (pp. 150-154). Effort is 0 or 1, effort 1 costs the agent
`ψ > 0`, and the high output has probability `π₀` or `π₁ > π₀` (`Binary`; fields `p0`, `p1`,
`psi`). A contract is a pair of transfers (`Pair`: `hi` after the high output, `lo` after the
low one).

* `Binary.IC` (4.3), `Binary.PC` (4.4), `Binary.IncentiveFeasible` (**Definition 4.1**), with an
  arbitrary reservation utility `U₀` (the book: `U₀ = 0`; the insurance section and later chapters
  need others), and `Binary.LevelFeasible` (4.24)-(4.25), the same in utility levels.
* `Binary.IsCostMin`: a contract inducing effort at least cost among all incentive-feasible ones.
* `Binary.IsSecondBest`, `Binary.IsFirstBest`: the principal chooses both the contract and the
  effort, with effort unobservable or verifiable. `Binary.effort_choice` compares the two efforts.
* `claim_4_first_best_contract`, `equation_4_9`: the first best costs `h(ψ)`, and effort is
  optimal exactly when `Δπ ΔS ≥ h(ψ)`.

Departures: `π₁ < 1` is assumed (with `π₁ = 1` the low output reveals no effort); `π₀ = 0` is
allowed.
-/

namespace Incentives.MoralHazard

/-- A pair of numbers contingent on the output: transfers, utility levels or returns. -/
@[ext]
structure Pair where
  /-- The value after the high output. -/
  hi : ℝ
  /-- The value after the low output. -/
  lo : ℝ

namespace Pair

/-- The expectation when the high output has probability `p`. -/
def mean (p : ℝ) (x : Pair) : ℝ := p * x.hi + (1 - p) * x.lo

/-- Apply a function in both states. -/
def map (f : ℝ → ℝ) (x : Pair) : Pair := ⟨f x.hi, f x.lo⟩

/-- The same value in both states. -/
def const (a : ℝ) : Pair := ⟨a, a⟩

/-- Both values lie in a set. -/
def InSet (s : Set ℝ) (x : Pair) : Prop := x.hi ∈ s ∧ x.lo ∈ s

@[simp] theorem mean_const (p a : ℝ) : (const a).mean p = a := by simp [mean, const]; ring

theorem mean_sub_mean (p q : ℝ) (x : Pair) :
    x.mean p - x.mean q = (p - q) * (x.hi - x.lo) := by simp [mean]; ring

end Pair

/-- **Jensen's inequality** for a two-point lottery and the inverse utility. -/
theorem Utility.jensen_pair (U : Utility) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {v : Pair}
    (hv : v.InSet U.levels) :
    v.mean p ∈ U.levels ∧ U.h (v.mean p) ≤ (v.map U.h).mean p :=
  ⟨U.levels_convex hv.1 hv.2 h0 (sub_nonneg.2 h1) (by ring),
    U.h_convex.2 hv.1 hv.2 h0 (sub_nonneg.2 h1) (by ring)⟩

/-- **Strict Jensen** for a two-point lottery: a risky payment costs more than its certainty
equivalent. -/
theorem Utility.RiskAverse.jensen_pair_lt {U : Utility} (hU : U.RiskAverse) {p : ℝ} (h0 : 0 < p)
    (h1 : p < 1) {v : Pair} (hv : v.InSet U.levels) (hne : v.hi ≠ v.lo) :
    U.h (v.mean p) < (v.map U.h).mean p :=
  hU.2 hv.1 hv.2 hne h0 (sub_pos.2 h1) (by ring)

/-- **The effort technology** (pp. 150-151): probabilities `p0 < p1` of the high output without
and with effort, and the disutility `psi` of effort. -/
structure Binary where
  /-- The probability of the high output without effort (the book's `π₀`). -/
  p0 : ℝ
  /-- The probability of the high output with effort (the book's `π₁`). -/
  p1 : ℝ
  /-- The disutility of effort (the book's `ψ`). -/
  psi : ℝ
  p0_nonneg : 0 ≤ p0
  p0_lt_p1 : p0 < p1
  p1_lt_one : p1 < 1
  psi_pos : 0 < psi

/-- A proved instance: `π₀ = 1/4`, `π₁ = 1/2`, `ψ = 1`. -/
noncomputable def Binary.instanceA : Binary where
  p0 := 1 / 4
  p1 := 1 / 2
  psi := 1
  p0_nonneg := by norm_num
  p0_lt_p1 := by norm_num
  p1_lt_one := by norm_num
  psi_pos := by norm_num

namespace Binary

variable (B : Binary) (U : Utility) (U0 : ℝ)

/-- `Δπ = π₁ - π₀` (p. 151). -/
def dp : ℝ := B.p1 - B.p0

theorem dp_pos : 0 < B.dp := sub_pos.2 B.p0_lt_p1

theorem p1_pos : 0 < B.p1 := B.p0_nonneg.trans_lt B.p0_lt_p1

theorem p0_lt_one : B.p0 < 1 := B.p0_lt_p1.trans B.p1_lt_one

/-- The probability `π(e)` of the high output (p. 151). -/
def prob (e : Bool) : ℝ := if e then B.p1 else B.p0

/-- The disutility `ψ(e)` of effort, with `ψ(0) = 0` (p. 150). -/
def disutility (e : Bool) : ℝ := if e then B.psi else 0

theorem prob_mem (e : Bool) : 0 ≤ B.prob e ∧ B.prob e < 1 := by
  cases e
  · exact ⟨B.p0_nonneg, B.p0_lt_one⟩
  · exact ⟨B.p1_pos.le, B.p1_lt_one⟩

/-- The agent's expected utility from the contract `c` and effort `e`. -/
def agentUtility (c : Pair) (e : Bool) : ℝ := (c.map U.u).mean (B.prob e) - B.disutility e

/-- **The incentive constraint (4.3)** (p. 152). -/
def IC (c : Pair) : Prop := (c.map U.u).mean B.p0 ≤ (c.map U.u).mean B.p1 - B.psi

/-- **The participation constraint (4.4)** (p. 152), with reservation utility `U0`. -/
def PC (c : Pair) : Prop := U0 ≤ (c.map U.u).mean B.p1 - B.psi

/-- **Definition 4.1** (Laffont-Martimort, p. 152). A contract is incentive feasible if it uses
admissible transfers and satisfies the incentive and participation constraints. -/
def IncentiveFeasible (c : Pair) : Prop := c.InSet U.transfers ∧ B.IC U c ∧ B.PC U U0 c

/-- The constraints **(4.24)-(4.25)** (p. 159) on the levels of ex post utility. -/
def LevelFeasible (v : Pair) : Prop :=
  v.InSet U.levels ∧ v.mean B.p0 ≤ v.mean B.p1 - B.psi ∧ U0 ≤ v.mean B.p1 - B.psi

/-- A contract that induces effort at least cost among **all** incentive-feasible contracts. -/
def IsCostMin (c : Pair) : Prop :=
  B.IncentiveFeasible U U0 c ∧ ∀ c', B.IncentiveFeasible U U0 c' → c.mean B.p1 ≤ c'.mean B.p1

/-- The principal's expected payoff **(4.1)-(4.2)** (p. 151) from returns `S`, contract `c` and
effort `e`. -/
def profit (S : Pair) (e : Bool) (c : Pair) : ℝ :=
  B.prob e * (S.hi - c.hi) + (1 - B.prob e) * (S.lo - c.lo)

theorem profit_eq (S : Pair) (e : Bool) (c : Pair) :
    B.profit S e c = S.mean (B.prob e) - c.mean (B.prob e) := by simp [profit, Pair.mean]; ring

/-- The benefit `B = Δπ ΔS` of effort (p. 154). -/
def benefit (S : Pair) : ℝ := B.dp * (S.hi - S.lo)

/-- The program of the principal who wants to induce effort: maximize (4.1) over the
incentive-feasible contracts (Sections 4.3-4.5). -/
def IsOptimalInducing (S c : Pair) : Prop :=
  B.IncentiveFeasible U U0 c ∧
    ∀ c', B.IncentiveFeasible U U0 c' → B.profit S true c' ≤ B.profit S true c

/-- Maximizing (4.1) is minimizing the expected payment, whatever the returns. -/
theorem isOptimalInducing_iff (S c : Pair) :
    B.IsOptimalInducing U U0 S c ↔ B.IsCostMin U U0 c := by
  simp only [IsOptimalInducing, IsCostMin, profit_eq, prob, ite_true]
  exact and_congr_right fun _ => forall₂_congr fun _ _ => ⟨fun h => by linarith,
    fun h => by linarith⟩

/-- With unobservable effort, contract `c` leads to effort `e`: the transfers are admissible, `e` is
a best effort for the agent, and the agent participates. -/
def Induces (e : Bool) (c : Pair) : Prop :=
  c.InSet U.transfers ∧ (∀ e', B.agentUtility U c e' ≤ B.agentUtility U c e) ∧
    U0 ≤ B.agentUtility U c e

/-- With verifiable effort only admissibility and participation matter (Section 4.2.3). -/
def Accepts (e : Bool) (c : Pair) : Prop :=
  c.InSet U.transfers ∧ U0 ≤ B.agentUtility U c e

/-- Inducing effort 1 is Definition 4.1. -/
theorem induces_true_iff (c : Pair) : B.Induces U U0 true c ↔ B.IncentiveFeasible U U0 c := by
  simp only [Induces, IncentiveFeasible, IC, PC, agentUtility, prob, disutility, Bool.forall_bool,
    ite_true, Bool.false_eq_true, ite_false, sub_zero, le_refl, and_true]

/-- An effort and a contract that do at least as well for the principal as every effort and
contract allowed by `F`. -/
def IsOptimalPolicy (F : Bool → Pair → Prop) (S : Pair) (e : Bool) (c : Pair) : Prop :=
  F e c ∧ ∀ e' c', F e' c' → B.profit S e' c' ≤ B.profit S e c

/-- **The second best**: the principal chooses contract and effort, effort being unobservable. -/
def IsSecondBest (S : Pair) (e : Bool) (c : Pair) : Prop :=
  B.IsOptimalPolicy (B.Induces U U0) S e c

/-- **The first best**: the principal chooses contract and effort, effort being verifiable. -/
def IsFirstBest (S : Pair) (e : Bool) (c : Pair) : Prop :=
  B.IsOptimalPolicy (B.Accepts U U0) S e c

variable {B U U0}

/-- The change of variables of p. 159, from transfers to utility levels. -/
theorem IncentiveFeasible.levels {c : Pair} (hc : B.IncentiveFeasible U U0 c) :
    B.LevelFeasible U U0 (c.map U.u) :=
  ⟨⟨U.u_mem _ hc.1.1, U.u_mem _ hc.1.2⟩, hc.2.1, hc.2.2⟩

/-- The change of variables of p. 159, from utility levels to transfers. -/
theorem LevelFeasible.contract {v : Pair} (hv : B.LevelFeasible U U0 v) :
    B.IncentiveFeasible U U0 (v.map U.h) := by
  have h : (v.map U.h).map U.u = v := by
    ext
    · exact U.u_h _ hv.1.1
    · exact U.u_h _ hv.1.2
  refine ⟨⟨U.h_mem _ hv.1.1, U.h_mem _ hv.1.2⟩, ?_, ?_⟩
  · unfold IC; rw [h]; exact hv.2.1
  · unfold PC; rw [h]; exact hv.2.2

theorem map_h_map_u {c : Pair} (hc : c.InSet U.transfers) : (c.map U.u).map U.h = c := by
  ext
  · exact U.h_u _ hc.1
  · exact U.h_u _ hc.2

theorem map_u_map_h {v : Pair} (hv : v.InSet U.levels) : (v.map U.h).map U.u = v := by
  ext
  · exact U.u_h _ hv.1
  · exact U.u_h _ hv.2

/-- **(P) and (P') are equivalent** (p. 159): a contract is cost-minimal among the
incentive-feasible ones exactly when its utility levels satisfy (4.24)-(4.25) and minimize
`π₁ h(ū) + (1 - π₁) h(u̲)` under them. -/
theorem claim_4_change_of_variables {c : Pair} (hc : c.InSet U.transfers) :
    B.IsCostMin U U0 c ↔ B.LevelFeasible U U0 (c.map U.u) ∧
      ∀ v, B.LevelFeasible U U0 v →
        ((c.map U.u).map U.h).mean B.p1 ≤ (v.map U.h).mean B.p1 := by
  rw [map_h_map_u hc]
  constructor
  · exact fun h => ⟨h.1.levels, fun v hv => h.2 _ hv.contract⟩
  · intro h
    refine ⟨⟨hc, h.1.2.1, h.1.2.2⟩, fun c' hc' => ?_⟩
    have := h.2 _ hc'.levels
    rwa [map_h_map_u hc'.1] at this

/-- (4.24) says that the utility spread is at least `ψ / Δπ` (p. 160 and (4.81)). -/
theorem level_ic_iff {v : Pair} :
    v.mean B.p0 ≤ v.mean B.p1 - B.psi ↔ B.psi / B.dp ≤ v.hi - v.lo := by
  rw [div_le_iff₀ B.dp_pos]
  have := v.mean_sub_mean B.p1 B.p0
  unfold dp
  constructor <;> intro h <;> linarith

/-- **Effort choice, abstractly**: with `c1` and `c0` the cheapest contracts that `F` allows for
effort 1 and 0, effort 1 is optimal exactly when the benefit `Δπ ΔS` is at least the extra cost, and
it is the only optimal effort when the inequality is strict; symmetrically for effort 0. -/
theorem effort_choice {F : Bool → Pair → Prop} {c1 c0 : Pair} (h1 : F true c1)
    (h1m : ∀ c, F true c → c1.mean B.p1 ≤ c.mean B.p1) (h0 : F false c0)
    (h0m : ∀ c, F false c → c0.mean B.p0 ≤ c.mean B.p0) (S : Pair) :
    (B.IsOptimalPolicy F S true c1 ↔ c1.mean B.p1 - c0.mean B.p0 ≤ B.benefit S) ∧
    (B.IsOptimalPolicy F S false c0 ↔ B.benefit S ≤ c1.mean B.p1 - c0.mean B.p0) ∧
    (c1.mean B.p1 - c0.mean B.p0 < B.benefit S →
      ∀ e c, B.IsOptimalPolicy F S e c → e = true) ∧
    (B.benefit S < c1.mean B.p1 - c0.mean B.p0 →
      ∀ e c, B.IsOptimalPolicy F S e c → e = false) := by
  have hS : S.mean B.p1 - S.mean B.p0 = B.benefit S := S.mean_sub_mean _ _
  have e1 : ∀ c, B.profit S true c = S.mean B.p1 - c.mean B.p1 := fun c => by
    rw [profit_eq]; rfl
  have e0 : ∀ c, B.profit S false c = S.mean B.p0 - c.mean B.p0 := fun c => by
    rw [profit_eq]; rfl
  refine ⟨⟨fun h => ?_, fun h => ⟨h1, fun e c hc => ?_⟩⟩,
    ⟨fun h => ?_, fun h => ⟨h0, fun e c hc => ?_⟩⟩, fun h e c hc => ?_, fun h e c hc => ?_⟩
  · have := h.2 false c0 h0
    rw [e1, e0] at this; linarith
  · cases e
    · rw [e1, e0]; linarith [h0m c hc]
    · rw [e1, e1]; linarith [h1m c hc]
  · have := h.2 true c1 h1
    rw [e1, e0] at this; linarith
  · cases e
    · rw [e0, e0]; linarith [h0m c hc]
    · rw [e1, e0]; linarith [h1m c hc]
  · cases e
    · have := hc.2 true c1 h1
      rw [e1, e0] at this; linarith [h0m c hc.1]
    · rfl
  · cases e
    · rfl
    · have := hc.2 false c0 h0
      rw [e1, e0] at this; linarith [h1m c hc.1]

/-- A payoff-maximizing effort and contract use the cheapest contract for that effort. -/
theorem IsOptimalPolicy.cost_min {F : Bool → Pair → Prop} {S : Pair} {e : Bool} {c : Pair}
    (h : B.IsOptimalPolicy F S e c) : ∀ c', F e c' → c.mean (B.prob e) ≤ c'.mean (B.prob e) := by
  intro c' hc'
  have := h.2 e c' hc'
  rw [profit_eq, profit_eq] at this
  linarith

/-- **The cheapest way to have a participating agent** with effort `e`: full insurance at utility
`U₀ + ψ(e)` (p. 153). -/
theorem accepts_cost {e : Bool} (hl : U0 + B.disutility e ∈ U.levels) :
    B.Accepts U U0 e (Pair.const (U.h (U0 + B.disutility e))) ∧
      ∀ c, B.Accepts U U0 e c → U.h (U0 + B.disutility e) ≤ c.mean (B.prob e) := by
  refine ⟨⟨⟨U.h_mem _ hl, U.h_mem _ hl⟩, ?_⟩, fun c hc => ?_⟩
  · have : (Pair.const (U.h (U0 + B.disutility e))).map U.u =
        Pair.const (U0 + B.disutility e) := by
      ext <;> exact U.u_h _ hl
    unfold agentUtility
    rw [this, Pair.mean_const]; linarith
  · have hv : (c.map U.u).InSet U.levels := ⟨U.u_mem _ hc.1.1, U.u_mem _ hc.1.2⟩
    obtain ⟨hm, hj⟩ := U.jensen_pair (B.prob_mem e).1 (B.prob_mem e).2.le hv
    rw [map_h_map_u hc.1] at hj
    refine le_trans ((U.h_le_iff hl hm).2 ?_) hj
    have := hc.2
    unfold agentUtility at this
    linarith

/-- For a strictly risk-averse agent full insurance is the only cheapest contract (p. 153),
provided both outputs are possible. -/
theorem accepts_unique (hU : U.RiskAverse) {e : Bool} (h0 : 0 < B.prob e)
    (hl : U0 + B.disutility e ∈ U.levels) {c : Pair} (hc : B.Accepts U U0 e c)
    (hmin : c.mean (B.prob e) ≤ U.h (U0 + B.disutility e)) :
    c = Pair.const (U.h (U0 + B.disutility e)) := by
  have hv : (c.map U.u).InSet U.levels := ⟨U.u_mem _ hc.1.1, U.u_mem _ hc.1.2⟩
  obtain ⟨hm, hj⟩ := U.jensen_pair (B.prob_mem e).1 (B.prob_mem e).2.le hv
  have hge : U0 + B.disutility e ≤ (c.map U.u).mean (B.prob e) := by
    have := hc.2; unfold agentUtility at this; linarith
  have hle := (U.h_le_iff hl hm).2 hge
  have heq : (c.map U.u).hi = (c.map U.u).lo := by
    by_contra hne
    have := hU.jensen_pair_lt h0 (B.prob_mem e).2 hv hne
    rw [map_h_map_u hc.1] at this
    linarith
  have hcc : c.hi = c.lo := by
    rw [← U.h_u _ hc.1.1, ← U.h_u _ hc.1.2]
    exact congrArg U.h heq
  rw [map_h_map_u hc.1] at hj
  have hmc : c.mean (B.prob e) = c.lo := by
    unfold Pair.mean; rw [hcc]; ring
  have hmv : (c.map U.u).mean (B.prob e) = U.u c.lo := by
    unfold Pair.mean; rw [heq]; simp only [Pair.map]; ring
  rw [hmv, U.h_u _ hc.1.2] at hj hle
  have : c.lo = U.h (U0 + B.disutility e) := le_antisymm (by rw [← hmc]; exact hmin) hle
  ext
  · exact hcc.trans this
  · exact this

/-- With no effort to induce, the constant payment `h(U₀)` is the cheapest contract, whether effort
is observable or not (pp. 153, 158 and footnote 14). -/
theorem induces_false_cost (hl : U0 ∈ U.levels) :
    B.Induces U U0 false (Pair.const (U.h U0)) ∧
      ∀ c, B.Induces U U0 false c → U.h U0 ≤ c.mean B.p0 := by
  have h := accepts_cost (B := B) (U := U) (U0 := U0) (e := false) (by simpa [disutility] using hl)
  simp only [disutility, Bool.false_eq_true, ite_false, add_zero, prob] at h
  refine ⟨⟨h.1.1, fun e' => ?_, h.1.2⟩, fun c hc => h.2 c ⟨hc.1, hc.2.2⟩⟩
  have : (Pair.const (U.h U0)).map U.u = Pair.const (U.u (U.h U0)) := rfl
  unfold agentUtility
  rw [this, Pair.mean_const, Pair.mean_const]
  have := B.psi_pos
  cases e' <;> simp [disutility]
  linarith

/-- **The first-best contract** (pp. 153-154): when effort is verifiable the cheapest contract with
effort is the full-insurance payment `t* = h(U₀ + ψ)`, whose expected cost is the first-best cost
`C^FB = h(U₀ + ψ)`; it is the only one if the agent is strictly risk averse. -/
theorem claim_4_first_best_contract (hl : U0 + B.psi ∈ U.levels) :
    B.Accepts U U0 true (Pair.const (U.h (U0 + B.psi))) ∧
    (∀ c, B.Accepts U U0 true c → U.h (U0 + B.psi) ≤ c.mean B.p1) ∧
    (U.RiskAverse → ∀ c, B.Accepts U U0 true c → c.mean B.p1 ≤ U.h (U0 + B.psi) →
      c = Pair.const (U.h (U0 + B.psi))) := by
  have h := accepts_cost (B := B) (U := U) (U0 := U0) (e := true) (by simpa [disutility] using hl)
  simp only [disutility, ite_true, prob] at h
  refine ⟨h.1, h.2, fun hU c hc hm => ?_⟩
  have := accepts_unique hU (e := true) (by simpa [prob] using B.p1_pos)
    (by simpa [disutility] using hl) hc (by simpa [prob, disutility] using hm)
  simpa [disutility] using this

/-- **The first-order conditions (4.5)-(4.6)** (p. 153) of the first-best program hold at every
optimal contract of a strictly risk-averse agent, with the multiplier `λ = 1 / u'(t*) > 0`; hence
the transfers are equal. -/
theorem equation_4_5_4_6 (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du)
    (hl : U0 + B.psi ∈ interior U.levels) {c : Pair} (hc : B.Accepts U U0 true c)
    (hopt : ∀ c', B.Accepts U U0 true c' → c.mean B.p1 ≤ c'.mean B.p1) :
    ∃ lam : ℝ, 0 < lam ∧ -B.p1 + lam * B.p1 * du c.hi = 0 ∧
      -(1 - B.p1) + lam * (1 - B.p1) * du c.lo = 0 ∧ lam = 1 / du c.hi ∧ lam = 1 / du c.lo ∧
      c.hi = c.lo ∧ c.lo = U.h (U0 + B.psi) := by
  obtain ⟨h1, -, h3⟩ := claim_4_first_best_contract (B := B) (U := U) (interior_subset hl)
  have := h3 hU c hc (by simpa using hopt _ h1)
  have hpos := (hdu _ (U.h_mem_interior hl)).2
  subst this
  refine ⟨1 / du (U.h (U0 + B.psi)), one_div_pos.2 hpos, ?_, ?_, rfl, rfl, rfl, rfl⟩ <;>
  · simp only [Pair.const]; field_simp; ring

/-- **(4.7)-(4.9) and Figure 4.2** (pp. 153-154), for a reservation utility `U₀` (the book:
`U₀ = 0`, `h(0) = 0`). With verifiable effort the principal gets
`π₁ S̄ + (1 - π₁) S̲ - h(U₀ + ψ)` with effort and `π₀ S̄ + (1 - π₀) S̲ - h(U₀)` without; effort 1
is optimal exactly when
`Δπ ΔS ≥ h(U₀ + ψ) - h(U₀)`, effort 0 exactly when `Δπ ΔS ≤ h(U₀ + ψ) - h(U₀)`. -/
theorem first_best_effort (hl0 : U0 ∈ U.levels) (hl : U0 + B.psi ∈ U.levels) (S : Pair) :
    B.profit S true (Pair.const (U.h (U0 + B.psi))) = S.mean B.p1 - U.h (U0 + B.psi) ∧
    B.profit S false (Pair.const (U.h U0)) = S.mean B.p0 - U.h U0 ∧
    ((∃ c, B.IsFirstBest U U0 S true c) ↔ U.h (U0 + B.psi) - U.h U0 ≤ B.benefit S) ∧
    ((∃ c, B.IsFirstBest U U0 S false c) ↔ B.benefit S ≤ U.h (U0 + B.psi) - U.h U0) := by
  obtain ⟨h1, h2, -⟩ := claim_4_first_best_contract (B := B) (U := U) hl
  have h := accepts_cost (B := B) (U := U) (U0 := U0) (e := false) (by simpa [disutility] using hl0)
  simp only [disutility, Bool.false_eq_true, ite_false, add_zero, prob] at h
  obtain ⟨k1, k2, k3, k4⟩ := effort_choice (B := B) (F := B.Accepts U U0) h1
    (by simpa using h2) h.1 (by simpa using h.2) S
  simp only [Pair.mean_const] at k1 k2 k3 k4
  refine ⟨by rw [profit_eq, Pair.mean_const]; rfl, by rw [profit_eq, Pair.mean_const]; rfl,
    ⟨fun ⟨c, hc⟩ => ?_, fun h => ⟨_, k1.2 h⟩⟩, ⟨fun ⟨c, hc⟩ => ?_, fun h => ⟨_, k2.2 h⟩⟩⟩
  · by_contra hcon
    exact absurd (k4 (not_le.1 hcon) _ _ hc) (by simp)
  · by_contra hcon
    exact absurd (k3 (not_le.1 hcon) _ _ hc) (by simp)

/-- **(4.9)** (p. 154), with the book's normalization `u(0) = 0` and zero reservation utility: the
first best has effort 1 if and only if `Δπ ΔS ≥ h(ψ)`. -/
theorem equation_4_9 (hn : U.Normalized) (hl : B.psi ∈ U.levels) (S : Pair) :
    (∃ c, B.IsFirstBest U 0 S true c) ↔ U.h B.psi ≤ B.benefit S := by
  have := (first_best_effort (B := B) hn.zero_level (by simpa using hl) S).2.2.1
  simpa [hn.h_zero] using this

/-- **The second-best choice of effort**: given a cheapest incentive-feasible contract `c`, effort 1
is second-best optimal exactly when `Δπ ΔS` is at least its cost minus `h(U₀)`. -/
theorem second_best_effort (hl0 : U0 ∈ U.levels) {c : Pair} (hc : B.IsCostMin U U0 c) (S : Pair) :
    ((∃ c', B.IsSecondBest U U0 S true c') ↔ c.mean B.p1 - U.h U0 ≤ B.benefit S) ∧
    ((∃ c', B.IsSecondBest U U0 S false c') ↔ B.benefit S ≤ c.mean B.p1 - U.h U0) ∧
    (c.mean B.p1 - U.h U0 ≤ B.benefit S → B.IsSecondBest U U0 S true c) ∧
    (B.benefit S ≤ c.mean B.p1 - U.h U0 →
      B.IsSecondBest U U0 S false (Pair.const (U.h U0))) := by
  have h := induces_false_cost (B := B) (U := U) hl0
  obtain ⟨k1, k2, k3, k4⟩ := effort_choice (B := B) (F := B.Induces U U0)
    ((B.induces_true_iff U U0 c).2 hc.1)
    (fun c' hc' => hc.2 c' ((B.induces_true_iff U U0 c').1 hc')) h.1 (by simpa using h.2) S
  simp only [Pair.mean_const] at k1 k2 k3 k4
  refine ⟨⟨fun ⟨c, hc⟩ => ?_, fun h => ⟨_, k1.2 h⟩⟩, ⟨fun ⟨c, hc⟩ => ?_, fun h => ⟨_, k2.2 h⟩⟩,
    k1.2, k2.2⟩
  · by_contra hcon
    exact absurd (k4 (not_le.1 hcon) _ _ hc) (by simp)
  · by_contra hcon
    exact absurd (k3 (not_le.1 hcon) _ _ hc) (by simp)

/-- When no contract induces effort, zero effort at the constant payment `h(U₀)` is second best for
all returns. -/
theorem second_best_of_infeasible (hl0 : U0 ∈ U.levels) (hno : ∀ c, ¬ B.IncentiveFeasible U U0 c)
    (S : Pair) : B.IsSecondBest U U0 S false (Pair.const (U.h U0)) := by
  have h := induces_false_cost (B := B) (U := U) hl0
  refine ⟨h.1, fun e c hc => ?_⟩
  cases e
  · rw [profit_eq, profit_eq, Pair.mean_const]
    have := h.2 c hc
    simp only [prob, Bool.false_eq_true, ite_false]
    linarith
  · exact absurd ((B.induces_true_iff U U0 c).1 hc) (hno c)

/-- The distribution function of output (p. 151): the probability that output is at most `x`. -/
noncomputable def outputCdf (p : ℝ) (q : Pair) (x : ℝ) : ℝ :=
  (if q.hi ≤ x then p else 0) + if q.lo ≤ x then 1 - p else 0

/-- **Effort raises output by first-order stochastic dominance** (p. 151): the probability of an
output of at most `x` is never larger with effort, and strictly smaller at `x = q̲`; every
increasing valuation `v` of output prefers effort. -/
theorem claim_4_fosd {q : Pair} (hq : q.lo < q.hi) :
    (∀ x, outputCdf B.p1 q x ≤ outputCdf B.p0 q x) ∧
    outputCdf B.p1 q q.lo < outputCdf B.p0 q q.lo ∧
    ∀ v : ℝ → ℝ, StrictMono v → (q.map v).mean B.p0 < (q.map v).mean B.p1 := by
  have hp := B.p0_lt_p1
  refine ⟨fun x => ?_, ?_, fun v hv => ?_⟩
  · unfold outputCdf
    split_ifs <;> linarith
  · unfold outputCdf
    simp only [not_le.2 hq, le_refl, ite_true, ite_false]; linarith
  · have h1 := (q.map v).mean_sub_mean B.p1 B.p0
    have h2 : 0 < (B.p1 - B.p0) * ((q.map v).hi - (q.map v).lo) :=
      mul_pos (sub_pos.2 hp) (sub_pos.2 (hv hq))
    linarith

end Binary

end Incentives.MoralHazard

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Risk neutrality and first-best implementation

Laffont and Martimort, Section 4.3 (pp. 154-156). With a risk-neutral agent and unrestricted
transfers moral hazard costs nothing.

* `Binary.binding`: the utility levels at which the incentive and participation constraints both
  bind; for a risk-neutral agent these are the transfers (4.12)-(4.13), and Section 4.5 uses the
  same levels.
* `rn_cost_min_iff`: **all** optimal contracts: expected payment `ψ` and spread at least `ψ / Δπ`.
* `proposition_4_1`: the first-best effort is implemented at the first-best payoff.
* `remark_4_2_residual_claimant`: selling the firm to the agent is optimal, with strict incentives.

Remark 1 (p. 155) compares with Section 2.12 and is verbal.
-/

namespace Incentives.MoralHazard

namespace Binary

variable {B : Binary}

/-- The pair of utility levels at which the incentive constraint and the participation constraint
(with reservation utility `U0`) both bind (pp. 154 and 160-161). -/
noncomputable def binding (B : Binary) (U0 : ℝ) : Pair :=
  ⟨U0 + B.psi + (1 - B.p1) * (B.psi / B.dp), U0 + B.psi - B.p1 * (B.psi / B.dp)⟩

/-- `ψ / Δπ > 0`: the utility spread needed to induce effort. -/
theorem spread_pos (B : Binary) : 0 < B.psi / B.dp := div_pos B.psi_pos B.dp_pos

theorem binding_mean (B : Binary) (U0 : ℝ) : (B.binding U0).mean B.p1 = U0 + B.psi := by
  simp only [binding, Pair.mean]; ring

theorem binding_spread (B : Binary) (U0 : ℝ) :
    (B.binding U0).hi - (B.binding U0).lo = B.psi / B.dp := by
  simp only [binding]; ring

theorem dp_mul_spread (B : Binary) : B.dp * (B.psi / B.dp) = B.psi :=
  mul_div_cancel₀ _ B.dp_pos.ne'

/-- **(4.12)-(4.13)** (pp. 154-155) in the book's form: `(1 - π₀) ψ / Δπ` after the high output
and `-π₀ ψ / Δπ` after the low one (plus `U₀`). -/
theorem binding_eq (B : Binary) (U0 : ℝ) :
    B.binding U0 = ⟨U0 + (1 - B.p0) / B.dp * B.psi, U0 + -(B.p0 / B.dp) * B.psi⟩ := by
  have h : (B.p1 - B.p0) * (B.psi / B.dp) = B.psi := B.dp_mul_spread
  have e1 : (1 - B.p0) / B.dp * B.psi = (1 - B.p0) * (B.psi / B.dp) := by ring
  have e2 : -(B.p0 / B.dp) * B.psi = -B.p0 * (B.psi / B.dp) := by ring
  rw [e1, e2]
  ext
  · simp only [binding]; linear_combination -h
  · simp only [binding]; linear_combination -h

/-- **The two constraints with equality have exactly one solution** (p. 154, "solving (4.10) and
(4.11) with equalities"). -/
theorem binding_unique {U0 : ℝ} {v : Pair} (h1 : v.mean B.p0 = v.mean B.p1 - B.psi)
    (h2 : v.mean B.p1 - B.psi = U0) : v = B.binding U0 := by
  have hs : B.dp * (v.hi - v.lo) = B.psi := by
    have := v.mean_sub_mean B.p1 B.p0; unfold dp; linarith
  have hsp : v.hi - v.lo = B.psi / B.dp := by
    rw [eq_div_iff B.dp_pos.ne']; linarith
  have hm : v.mean B.p1 = v.lo + B.p1 * (v.hi - v.lo) := by unfold Pair.mean; ring
  ext
  · simp only [binding]; rw [← hsp]; linarith
  · simp only [binding]; rw [← hsp]; linarith

/-- The binding levels satisfy both constraints with equality. -/
theorem binding_constraints (B : Binary) (U0 : ℝ) :
    (B.binding U0).mean B.p0 = (B.binding U0).mean B.p1 - B.psi ∧
      (B.binding U0).mean B.p1 - B.psi = U0 := by
  have h1 := (B.binding U0).mean_sub_mean B.p1 B.p0
  have h2 := B.dp_mul_spread
  rw [binding_spread] at h1
  unfold dp at h2
  refine ⟨by unfold dp at h1; linarith, by rw [binding_mean]; ring⟩

end Binary

open Binary in
/-- The constraints (4.10)-(4.11) (p. 154) of the risk-neutral agent: a spread of at least
`ψ / Δπ` and an expected payment of at least `U₀ + ψ`. -/
theorem rn_feasible_iff {B : Binary} {U0 : ℝ} {c : Pair} :
    B.IncentiveFeasible riskNeutral U0 c ↔
      B.psi / B.dp ≤ c.hi - c.lo ∧ U0 + B.psi ≤ c.mean B.p1 := by
  have h : c.map riskNeutral.u = c := rfl
  unfold IncentiveFeasible IC PC
  rw [h, level_ic_iff]
  exact ⟨fun hc => ⟨hc.2.1, by linarith [hc.2.2]⟩,
    fun hc => ⟨⟨Set.mem_univ _, Set.mem_univ _⟩, hc.1, by linarith [hc.2]⟩⟩

/-- **The transfers (4.12)-(4.13) are optimal** (p. 155): among all contracts inducing effort
from a risk-neutral agent they have the least expected payment, which is the disutility of effort
(plus `U₀`). -/
theorem rn_binding_cost_min (B : Binary) (U0 : ℝ) :
    B.IsCostMin riskNeutral U0 (B.binding U0) ∧ (B.binding U0).mean B.p1 = U0 + B.psi := by
  refine ⟨⟨rn_feasible_iff.2 ⟨(B.binding_spread U0).ge, (B.binding_mean U0).ge⟩, fun c' hc' => ?_⟩,
    B.binding_mean U0⟩
  rw [Binary.binding_mean]
  exact (rn_feasible_iff.1 hc').2

/-- **All optimal contracts with a risk-neutral agent** (pp. 154-156): the participation constraint
binds and the spread is at least `ψ / Δπ`. The optimum is not unique (Remark 2). -/
theorem rn_cost_min_iff {B : Binary} {U0 : ℝ} {c : Pair} :
    B.IsCostMin riskNeutral U0 c ↔
      B.psi / B.dp ≤ c.hi - c.lo ∧ c.mean B.p1 = U0 + B.psi := by
  obtain ⟨h1, h2⟩ := rn_binding_cost_min B U0
  constructor
  · intro h
    have hf := rn_feasible_iff.1 h.1
    exact ⟨hf.1, le_antisymm (h2 ▸ h.2 _ h1.1) hf.2⟩
  · intro h
    refine ⟨rn_feasible_iff.2 ⟨h.1, h.2.ge⟩, fun c' hc' => ?_⟩
    rw [h.2]; exact (rn_feasible_iff.1 hc').2

/-- **The transfers (4.12)-(4.13)** (pp. 154-155) and the net utilities of p. 155: the agent is
rewarded, `t̄* - ψ = (1 - π₁) ψ / Δπ > 0`, after the high output, and punished,
`t̲* - ψ = -π₁ ψ / Δπ < 0`, after the low one; the gain from effort `Δπ (t̄* - t̲*)` is `ψ`. -/
theorem equation_4_12_4_13 (B : Binary) :
    (B.binding 0).lo = -(B.p0 / B.dp) * B.psi ∧ (B.binding 0).hi = (1 - B.p0) / B.dp * B.psi ∧
    (B.binding 0).hi - B.psi = (1 - B.p1) / B.dp * B.psi ∧ 0 < (B.binding 0).hi - B.psi ∧
    (B.binding 0).lo - B.psi = -(B.p1 / B.dp) * B.psi ∧ (B.binding 0).lo - B.psi < 0 ∧
    B.dp * ((B.binding 0).hi - (B.binding 0).lo) = B.psi := by
  have h := B.binding_eq 0
  have hs := B.spread_pos
  have e1 : (B.binding 0).hi - B.psi = (1 - B.p1) / B.dp * B.psi := by
    simp only [Binary.binding]; ring
  have e2 : (B.binding 0).lo - B.psi = -(B.p1 / B.dp) * B.psi := by
    simp only [Binary.binding]; ring
  refine ⟨by rw [h]; simp, by rw [h]; simp, e1, ?_, e2, ?_, by
    rw [B.binding_spread, B.dp_mul_spread]⟩
  · rw [e1, show (1 - B.p1) / B.dp * B.psi = (1 - B.p1) * (B.psi / B.dp) by ring]
    exact mul_pos (sub_pos.2 B.p1_lt_one) hs
  · rw [e2, show -(B.p1 / B.dp) * B.psi = -(B.p1 * (B.psi / B.dp)) by ring]
    exact neg_neg_of_pos (mul_pos B.p1_pos hs)

/-- **Proposition 4.1** (Laffont-Martimort, p. 155). With a risk-neutral agent moral hazard has no
cost. For all returns `S`, an effort level is optimal when effort is unobservable exactly when it is
optimal when effort is verifiable; an optimal effort and contract exist; and the principal's payoff
is the same in the two cases. -/
theorem proposition_4_1 (B : Binary) (U0 : ℝ) (S : Pair) :
    (∀ e, (∃ c, B.IsSecondBest riskNeutral U0 S e c) ↔ ∃ c, B.IsFirstBest riskNeutral U0 S e c) ∧
    (∃ e c, B.IsSecondBest riskNeutral U0 S e c) ∧
    ∀ e c e' c', B.IsSecondBest riskNeutral U0 S e c → B.IsFirstBest riskNeutral U0 S e' c' →
      B.profit S e c = B.profit S e' c' := by
  have m0 : U0 ∈ riskNeutral.levels := Set.mem_univ _
  have m1 : U0 + B.psi ∈ riskNeutral.levels := Set.mem_univ _
  obtain ⟨hmin, hcost⟩ := rn_binding_cost_min B U0
  obtain ⟨s1, s2, s3, s4⟩ := Binary.second_best_effort m0 hmin S
  obtain ⟨-, -, f1, f2⟩ := Binary.first_best_effort (B := B) m0 m1 S
  rw [hcost] at s1 s2 s3 s4
  have key : ∀ e, (∃ c, B.IsSecondBest riskNeutral U0 S e c) ↔
      ∃ c, B.IsFirstBest riskNeutral U0 S e c := by
    intro e; cases e
    · exact s2.trans f2.symm
    · exact s1.trans f1.symm
  refine ⟨key, ?_, fun e c e' c' h h' => ?_⟩
  · rcases le_total (U0 + B.psi - riskNeutral.h U0) (B.benefit S) with h | h
    · exact ⟨true, _, s3 h⟩
    · exact ⟨false, _, s4 h⟩
  · refine le_antisymm (h'.2 e c ⟨h.1.1, h.1.2.2⟩) ?_
    obtain ⟨c'', hc''⟩ := (key e').2 ⟨c', h'⟩
    have e1 := hc''.cost_min
    refine le_trans ?_ (h.2 e' c'' hc''.1)
    -- the unobservable-effort contract for `e'` costs no more than the verifiable one
    rw [Binary.profit_eq, Binary.profit_eq]
    have h2 : c''.mean (B.prob e') ≤ U0 + B.disutility e' := by
      cases e'
      · have := e1 _ (Binary.induces_false_cost (B := B) m0).1
        simpa [Binary.disutility, riskNeutral] using this
      · have := e1 _ ((B.induces_true_iff _ _ _).2 hmin.1)
        change _ ≤ (B.binding U0).mean B.p1 at this
        rw [hcost] at this
        simpa [Binary.disutility] using this
    have h3 : U0 + B.disutility e' ≤ c'.mean (B.prob e') :=
      (Binary.accepts_cost (B := B) (U := riskNeutral) (Set.mem_univ _)).2 c' h'.1
    linarith

/-- The up-front payment `T* = π₁ S̄ + (1 - π₁) S̲ - ψ` of p. 156. -/
def Binary.salePrice (B : Binary) (S : Pair) : ℝ := S.mean B.p1 - B.psi

/-- **Remark 2 and (4.14)** (pp. 155-156). If effort is strictly valuable in the first best,
`Δπ ΔS > ψ`, the contract that makes the agent residual claimant, `t = S - T*`, gives strict
incentives, leaves the agent no rent, and is optimal among all contracts inducing effort. The
principal's payoff is the sale price `T*` whatever the output. -/
theorem remark_4_2_residual_claimant (B : Binary) (S : Pair) (hS : B.psi < B.benefit S) :
    let c : Pair := ⟨S.hi - B.salePrice S, S.lo - B.salePrice S⟩
    B.dp * (c.hi - c.lo) = B.benefit S ∧ c.mean B.p0 < c.mean B.p1 - B.psi ∧
      c.mean B.p1 - B.psi = 0 ∧ B.IsCostMin riskNeutral 0 c ∧
      B.IsSecondBest riskNeutral 0 S true c ∧
      S.hi - c.hi = B.salePrice S ∧ S.lo - c.lo = B.salePrice S := by
  intro c
  have hsp : c.hi - c.lo = S.hi - S.lo := by simp only [c]; ring
  have hd : B.dp * (c.hi - c.lo) = B.benefit S := by rw [hsp]; rfl
  have hm : c.mean B.p1 = B.psi := by
    simp only [c, Pair.mean, Binary.salePrice]; ring
  have hmin : B.IsCostMin riskNeutral 0 c := by
    refine rn_cost_min_iff.2 ⟨?_, by rw [hm]; ring⟩
    rw [div_le_iff₀ B.dp_pos]; linarith
  refine ⟨hd, ?_, by linarith, hmin, ?_, by simp only [c]; ring, by simp only [c]; ring⟩
  · have := c.mean_sub_mean B.p1 B.p0
    unfold Binary.dp at hd; linarith
  · refine (Binary.second_best_effort (Set.mem_univ _) hmin S).2.2.1 ?_
    rw [hm]; simp only [riskNeutral, id]; linarith

end Incentives.MoralHazard

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Limited liability rent against efficiency

Laffont and Martimort, Section 4.4 (pp. 156-159) and Appendix 4.1 (p. 181). The agent is risk
neutral and every transfer must be at least `-ℓ`, with `ℓ ≥ 0`.

* `proposition_4_2`: the optimal contract inducing effort. For `ℓ ≤ π₀ ψ / Δπ` it is unique,
  (4.19)-(4.20), and leaves the rent `π₀ ψ / Δπ - ℓ`; for larger `ℓ` the first-best cost is attained
  by (4.12)-(4.13) and by a continuum of other contracts (`proposition_4_2_all`).
* `proposition_4_2_rent_printed_false`: at `ℓ = π₀ ψ / Δπ` the rent is zero, not positive.
* `proposition_4_2_binding_printed_false`: for `ℓ > π₀ ψ / Δπ` the incentive constraint need not
  bind at an optimal contract.
* `equation_4_22_4_23`, `proposition_4_3`: effort is induced less often than in the first best.
-/

namespace Incentives.MoralHazard

/-- The risk-neutral agent with **limited liability** (4.17)-(4.18) (pp. 156-157): transfers are at
least `-ell`. -/
def limitedLiability (ell : ℝ) : Utility := riskNeutral.restrict (-ell)

/-- The program of p. 157: the constraints (4.15)-(4.18), with zero reservation utility. -/
theorem ll_feasible_iff {B : Binary} {ell : ℝ} {c : Pair} :
    B.IncentiveFeasible (limitedLiability ell) 0 c ↔
      c.mean B.p0 ≤ c.mean B.p1 - B.psi ∧ 0 ≤ c.mean B.p1 - B.psi ∧ -ell ≤ c.hi ∧
        -ell ≤ c.lo := by
  constructor
  · exact fun h => ⟨h.2.1, h.2.2, h.1.1.2, h.1.2.2⟩
  · exact fun h => ⟨⟨⟨Set.mem_univ _, h.2.2.1⟩, ⟨Set.mem_univ _, h.2.2.2⟩⟩, h.1, h.2.1⟩

/-- **(4.17) is implied by (4.18)** (p. 157): inducing effort needs a positive wedge between the
transfers. -/
theorem claim_4_17_redundant {B : Binary} {ell : ℝ} {c : Pair}
    (h1 : c.mean B.p0 ≤ c.mean B.p1 - B.psi) (h2 : -ell ≤ c.lo) : -ell < c.hi := by
  have := Binary.level_ic_iff.1 h1
  linarith [B.spread_pos]

/-- The optimal contract **(4.19)-(4.20)** when limited liability binds: `t̲ = -ℓ` and
`t̄ = -ℓ + ψ / Δπ`. -/
noncomputable def Binary.llContract (B : Binary) (ell : ℝ) : Pair := ⟨-ell + B.psi / B.dp, -ell⟩

/-- The threshold `π₀ ψ / Δπ` of Proposition 4.2. -/
noncomputable def Binary.llThreshold (B : Binary) : ℝ := B.p0 / B.dp * B.psi

theorem Binary.llContract_mean (B : Binary) (ell : ℝ) :
    (B.llContract ell).mean B.p1 = B.psi + (B.llThreshold - ell) := by
  have h : (B.p1 - B.p0) * (B.psi / B.dp) = B.psi := B.dp_mul_spread
  have e : B.llThreshold = B.p0 * (B.psi / B.dp) := by unfold Binary.llThreshold; ring
  rw [e]
  simp only [Binary.llContract, Pair.mean]
  linear_combination h

/-- Every incentive-feasible contract costs at least `ψ + (π₀ ψ / Δπ - ℓ)`. -/
theorem ll_cost_lower {B : Binary} {ell : ℝ} {c : Pair}
    (hc : B.IncentiveFeasible (limitedLiability ell) 0 c) :
    (B.llContract ell).mean B.p1 ≤ c.mean B.p1 := by
  obtain ⟨h1, -, -, h4⟩ := ll_feasible_iff.1 hc
  have h1' := Binary.level_ic_iff.1 h1
  have e : c.mean B.p1 = c.lo + B.p1 * (c.hi - c.lo) := by unfold Pair.mean; ring
  have e' : (B.llContract ell).mean B.p1 = -ell + B.p1 * (B.psi / B.dp) := by
    simp only [Binary.llContract, Pair.mean]; ring
  rw [e, e']
  have := mul_le_mul_of_nonneg_left h1' B.p1_pos.le
  linarith

/-- **Proposition 4.2** (Laffont-Martimort, p. 157; proof in Appendix 4.1, p. 181). A risk-neutral
agent protected by limited liability, `ℓ ≥ 0`.

(i) For `ℓ ≥ π₀ ψ / Δπ` the transfers (4.12)-(4.13) are optimal among all contracts satisfying
(4.15)-(4.18), and the agent has no rent.

(ii) For `ℓ ≤ π₀ ψ / Δπ` the contract (4.19)-(4.20) is the **unique** optimal contract; constraints
(4.15) and (4.18) bind; the agent's rent is `-ℓ + π₀ ψ / Δπ ≥ 0`, positive if and only if
`ℓ < π₀ ψ / Δπ`. -/
theorem proposition_4_2 (B : Binary) (ell : ℝ) :
    (B.llThreshold ≤ ell →
      B.IsCostMin (limitedLiability ell) 0 (B.binding 0) ∧
      (B.binding 0).mean B.p1 - B.psi = 0) ∧
    (ell ≤ B.llThreshold →
      B.IsCostMin (limitedLiability ell) 0 (B.llContract ell) ∧
      (∀ c, B.IsCostMin (limitedLiability ell) 0 c → c = B.llContract ell) ∧
      (B.llContract ell).mean B.p0 = (B.llContract ell).mean B.p1 - B.psi ∧
      (B.llContract ell).lo = -ell ∧
      (B.llContract ell).mean B.p1 - B.psi = -ell + B.p0 / B.dp * B.psi ∧
      (0 < (B.llContract ell).mean B.p1 - B.psi ↔ ell < B.llThreshold)) := by
  constructor
  · intro h
    obtain ⟨b1, b2⟩ := B.binding_constraints 0
    have hlo : (B.binding 0).lo = -B.llThreshold := by
      rw [(equation_4_12_4_13 B).1]; unfold Binary.llThreshold; ring
    refine ⟨⟨ll_feasible_iff.2 ⟨b1.le, b2.ge, ?_, by rw [hlo]; linarith⟩, fun c hc => ?_⟩, b2⟩
    · exact (claim_4_17_redundant b1.le (by rw [hlo]; linarith)).le
    · have := (ll_feasible_iff.1 hc).2.1
      linarith
  · intro h
    have hic : (B.llContract ell).mean B.p0 = (B.llContract ell).mean B.p1 - B.psi := by
      have h1 := (B.llContract ell).mean_sub_mean B.p1 B.p0
      have h2 := B.dp_mul_spread
      have h3 : (B.llContract ell).hi - (B.llContract ell).lo = B.psi / B.dp := by
        simp only [Binary.llContract]; ring
      rw [h3] at h1; unfold Binary.dp at h1 h2; linarith
    have hrent : (B.llContract ell).mean B.p1 - B.psi = B.llThreshold - ell := by
      rw [B.llContract_mean]; ring
    have hf : B.IncentiveFeasible (limitedLiability ell) 0 (B.llContract ell) :=
      ll_feasible_iff.2 ⟨hic.le, by rw [hrent]; linarith,
        (claim_4_17_redundant hic.le (le_refl _)).le, le_refl _⟩
    have hmin : B.IsCostMin (limitedLiability ell) 0 (B.llContract ell) :=
      ⟨hf, fun c hc => ll_cost_lower hc⟩
    refine ⟨hmin, fun c hc => ?_, hic, rfl, by rw [hrent]; unfold Binary.llThreshold; ring, ?_⟩
    · obtain ⟨h1, -, -, h4⟩ := ll_feasible_iff.1 hc.1
      have h1' := Binary.level_ic_iff.1 h1
      have hle := hc.2 _ hf
      have e : c.mean B.p1 = c.lo + B.p1 * (c.hi - c.lo) := by unfold Pair.mean; ring
      have e' : (B.llContract ell).mean B.p1 = -ell + B.p1 * (B.psi / B.dp) := by
        simp only [Binary.llContract, Pair.mean]; ring
      rw [e, e'] at hle
      have hp := B.p1_pos
      have hm := mul_le_mul_of_nonneg_left h1' hp.le
      have hlo : c.lo = -ell := le_antisymm (by linarith) h4
      have hsp : c.hi - c.lo = B.psi / B.dp :=
        le_antisymm (le_of_mul_le_mul_left (by linarith) hp) h1'
      ext
      · simp only [Binary.llContract]; linarith
      · exact hlo
    · rw [hrent]; exact sub_pos

/-- **All optimal contracts when `ℓ ≥ π₀ ψ / Δπ`** (p. 157): exactly those with expected payment
`ψ`, spread at least `ψ / Δπ` and low transfer at least `-ℓ`. -/
theorem proposition_4_2_all {B : Binary} {ell : ℝ} (h : B.llThreshold ≤ ell) (c : Pair) :
    B.IsCostMin (limitedLiability ell) 0 c ↔
      c.mean B.p1 = B.psi ∧ B.psi / B.dp ≤ c.hi - c.lo ∧ -ell ≤ c.lo := by
  obtain ⟨h1, h2⟩ := (proposition_4_2 B ell).1 h
  constructor
  · intro hc
    have hf := ll_feasible_iff.1 hc.1
    refine ⟨le_antisymm ?_ (by linarith [hf.2.1]), Binary.level_ic_iff.1 hf.1, hf.2.2.2⟩
    linarith [hc.2 _ h1.1]
  · rintro ⟨hm, hs, hl⟩
    have hic := Binary.level_ic_iff.2 hs
    refine ⟨ll_feasible_iff.2 ⟨hic, by linarith, (claim_4_17_redundant hic hl).le, hl⟩,
      fun c' hc' => ?_⟩
    linarith [(ll_feasible_iff.1 hc').2.1]

/-- **Proposition 4.2, first case, as printed, is false.** The book says that for
`ℓ > π₀ ψ / Δπ` the incentive constraint (4.15) binds. At every such `ℓ` there is also an optimal
contract at which it is slack. -/
theorem proposition_4_2_binding_printed_false {B : Binary} {ell : ℝ} (h : B.llThreshold < ell) :
    ∃ c, B.IsCostMin (limitedLiability ell) 0 c ∧ c.mean B.p0 < c.mean B.p1 - B.psi := by
  set d := ell - B.llThreshold with hd
  have hd0 : 0 < d := sub_pos.2 h
  have hp := B.p1_pos
  have hlo : (B.binding 0).lo = -B.llThreshold := by
    rw [(equation_4_12_4_13 B).1]; unfold Binary.llThreshold; ring
  have hq : 0 < (1 - B.p1) * d / B.p1 :=
    div_pos (mul_pos (sub_pos.2 B.p1_lt_one) hd0) hp
  have hsp := B.binding_spread 0
  let c : Pair := ⟨(B.binding 0).hi + (1 - B.p1) * d / B.p1, (B.binding 0).lo - d⟩
  have hs : B.psi / B.dp < c.hi - c.lo := by simp only [c]; linarith
  have hm : c.mean B.p1 = B.psi := by
    have := B.binding_mean 0
    have e : c.mean B.p1 = (B.binding 0).mean B.p1 := by
      simp only [c, Pair.mean]; field_simp; ring
    rw [e, this]; ring
  refine ⟨c, (proposition_4_2_all h.le c).2 ⟨hm, hs.le, ?_⟩, ?_⟩
  · simp only [c]; rw [hlo]; linarith
  · have h1 := c.mean_sub_mean B.p1 B.p0
    rw [div_lt_iff₀ B.dp_pos] at hs
    unfold Binary.dp at hs; linarith

/-- **Proposition 4.2, second case, as printed, is false at the boundary** (p. 157, (4.21)): the
rent is said to be strictly positive for all `0 ≤ ℓ ≤ π₀ ψ / Δπ`, but at `ℓ = π₀ ψ / Δπ` the unique
optimal contract leaves no rent. -/
theorem proposition_4_2_rent_printed_false (B : Binary) :
    0 ≤ B.llThreshold ∧ ∀ c, B.IsCostMin (limitedLiability B.llThreshold) 0 c →
      c.mean B.p1 - B.psi = 0 := by
  refine ⟨mul_nonneg (div_nonneg B.p0_nonneg B.dp_pos.le) B.psi_pos.le, fun c hc => ?_⟩
  rw [((proposition_4_2_all le_rfl c).1 hc).1, sub_self]

/-- The second-best cost of effort under limited liability,
`C^SB = ψ + max (π₀ ψ / Δπ - ℓ) 0` (pp. 157-158). -/
noncomputable def Binary.llCost (B : Binary) (ell : ℝ) : ℝ := B.psi + max (B.llThreshold - ell) 0

/-- An optimal contract exists for every `ℓ`, and every one costs `C^SB`. As `ℓ` rises the rent
falls, and it vanishes for large `ℓ` (p. 158). -/
theorem ll_cost_min {B : Binary} (ell : ℝ) :
    (∃ c, B.IsCostMin (limitedLiability ell) 0 c) ∧
    (∀ c, B.IsCostMin (limitedLiability ell) 0 c → c.mean B.p1 = B.llCost ell) ∧
    Antitone B.llCost := by
  have key : ∃ c, B.IsCostMin (limitedLiability ell) 0 c ∧ c.mean B.p1 = B.llCost ell := by
    rcases le_total B.llThreshold ell with h | h
    · obtain ⟨h1, h2⟩ := (proposition_4_2 B ell).1 h
      refine ⟨_, h1, ?_⟩
      unfold Binary.llCost
      rw [max_eq_right (by linarith)]; linarith
    · refine ⟨_, ((proposition_4_2 B ell).2 h).1, ?_⟩
      unfold Binary.llCost
      rw [max_eq_left (by linarith), B.llContract_mean]
  obtain ⟨c, hc, hcost⟩ := key
  refine ⟨⟨c, hc⟩, fun c' hc' => ?_, fun a b hab => ?_⟩
  · rw [← hcost]; exact le_antisymm (hc'.2 _ hc.1) (hc.2 _ hc'.1)
  · unfold Binary.llCost
    have := max_le_max (sub_le_sub_left hab B.llThreshold) (le_refl (0 : ℝ))
    linarith

/-- The zero payment is admissible under limited liability with `ℓ ≥ 0`. -/
theorem ll_zero_level {ell : ℝ} (h : 0 ≤ ell) : (0 : ℝ) ∈ (limitedLiability ell).levels :=
  ⟨Set.mem_univ _, by simpa [riskNeutral] using h⟩

/-- **(4.22)-(4.23)** (p. 158), with `ℓ = 0`. Inducing effort gives the principal
`π₁ S̄ + (1 - π₁) S̲ - π₁ ψ / Δπ`; effort is second-best optimal exactly when
`Δπ ΔS ≥ π₁ ψ / Δπ`. The second-best cost is the disutility `ψ` plus the rent `π₀ ψ / Δπ`. -/
theorem equation_4_22_4_23 (B : Binary) (S : Pair) :
    B.IsCostMin (limitedLiability 0) 0 (B.llContract 0) ∧
    B.profit S true (B.llContract 0) = S.mean B.p1 - B.p1 * B.psi / B.dp ∧
    ((∃ c, B.IsSecondBest (limitedLiability 0) 0 S true c) ↔
      B.p1 * B.psi / B.dp ≤ B.benefit S) ∧
    B.p1 * B.psi / B.dp = B.psi + B.p0 * B.psi / B.dp := by
  have h0 := (proposition_4_2_rent_printed_false B).1
  have hmin := ((proposition_4_2 B 0).2 h0).1
  have hd := B.dp_pos.ne'
  have e2 : B.p1 * B.psi / B.dp = B.psi + B.p0 * B.psi / B.dp := by
    rw [div_eq_iff hd, add_mul, div_mul_cancel₀ _ hd]; unfold Binary.dp; ring
  have e1 : (B.llContract 0).mean B.p1 = B.p1 * B.psi / B.dp := by
    rw [B.llContract_mean, e2]; unfold Binary.llThreshold; ring
  refine ⟨hmin, by rw [B.profit_eq]; change _ - (B.llContract 0).mean B.p1 = _; rw [e1]; rfl,
    ?_, e2⟩
  have := (Binary.second_best_effort (ll_zero_level le_rfl) hmin S).1
  rw [e1] at this
  simpa [limitedLiability, Utility.restrict, riskNeutral] using this

/-- **Proposition 4.3** (Laffont-Martimort, p. 159; Figure 4.3), made precise. Let `0 ≤ ℓ`.
(i) Whenever effort is induced at an optimum the agent keeps the expected rent
`max (π₀ ψ / Δπ - ℓ) 0`, positive exactly when `ℓ < π₀ ψ / Δπ`.
(ii) If effort is second-best optimal it is first-best optimal.
(iii) If the benefit of effort lies strictly between `ψ` and `C^SB = ψ + (π₀ ψ / Δπ - ℓ)`, then
effort 1 is the only first-best effort and effort 0 the only second-best effort; such benefits exist
when the rent is positive. The first best is that of a risk-neutral agent. -/
theorem proposition_4_3 {B : Binary} {ell : ℝ} (hell : 0 ≤ ell) :
    (∀ S c, B.IsSecondBest (limitedLiability ell) 0 S true c →
      c.mean B.p1 - B.psi = max (B.llThreshold - ell) 0) ∧
    (0 < max (B.llThreshold - ell) 0 ↔ ell < B.llThreshold) ∧
    (∀ S, (∃ c, B.IsSecondBest (limitedLiability ell) 0 S true c) →
      ∃ c, B.IsFirstBest riskNeutral 0 S true c) ∧
    (∀ S, B.psi < B.benefit S → B.benefit S < B.llCost ell →
      (∀ e c, B.IsFirstBest riskNeutral 0 S e c → e = true) ∧
      ∀ e c, B.IsSecondBest (limitedLiability ell) 0 S e c → e = false) ∧
    (ell < B.llThreshold → ∃ S, B.psi < B.benefit S ∧ B.benefit S < B.llCost ell) := by
  obtain ⟨⟨c0, hc0⟩, hcost, -⟩ := ll_cost_min (B := B) ell
  have hz : (limitedLiability ell).h 0 = 0 := rfl
  have hzr : riskNeutral.h 0 = 0 := rfl
  have hsb := fun S => Binary.second_best_effort (ll_zero_level hell) hc0 S
  have hfb := fun S => Binary.first_best_effort (B := B) (U := riskNeutral) (U0 := 0)
    (Set.mem_univ _) (Set.mem_univ _) S
  simp only [hcost c0 hc0, hz, sub_zero] at hsb
  have hfb1 : ∀ S, (∃ c, B.IsFirstBest riskNeutral 0 S true c) ↔ B.psi ≤ B.benefit S := by
    intro S; simpa [riskNeutral] using (hfb S).2.2.1
  have hfb0 : ∀ S, (∃ c, B.IsFirstBest riskNeutral 0 S false c) ↔ B.benefit S ≤ B.psi := by
    intro S; simpa [riskNeutral] using (hfb S).2.2.2
  refine ⟨fun S c hc => ?_, ?_, fun S h => ?_, fun S h1 h2 => ⟨fun e c hc => ?_, fun e c hc => ?_⟩,
    fun h => ?_⟩
  · have hmin : B.IsCostMin (limitedLiability ell) 0 c :=
      ⟨(B.induces_true_iff _ _ _).1 hc.1, fun c' hc' =>
        hc.cost_min c' ((B.induces_true_iff _ _ _).2 hc')⟩
    rw [hcost c hmin]; unfold Binary.llCost; ring
  · rw [lt_max_iff, sub_pos]; simp
  · rw [hfb1]
    refine le_trans ?_ ((hsb S).1.1 h)
    unfold Binary.llCost; linarith [le_max_right (B.llThreshold - ell) 0]
  · cases e
    · exact absurd ((hfb0 S).1 ⟨c, hc⟩) (not_le.2 h1)
    · rfl
  · cases e
    · rfl
    · exact absurd ((hsb S).1.1 ⟨c, hc⟩) (not_le.2 h2)
  · have hlt : B.psi < B.llCost ell := by
      unfold Binary.llCost; rw [max_eq_left (by linarith)]; linarith
    obtain ⟨x, hx1, hx2⟩ := exists_between hlt
    refine ⟨⟨x / B.dp, 0⟩, ?_⟩
    have : B.benefit ⟨x / B.dp, 0⟩ = x := by
      unfold Binary.benefit; rw [sub_zero, mul_div_cancel₀ _ B.dp_pos.ne']
    rw [this]; exact ⟨hx1, hx2⟩

/-- **Appendix 4.1, second case, as printed** (p. 181): the high transfer is written
`-ψ + (1 - π₁) ψ / Δπ`. With it the participation constraint fails; (4.13) is
`ψ + (1 - π₁) ψ / Δπ`. -/
theorem appendix_4_1_printed_false (B : Binary) :
    let c : Pair := ⟨-B.psi + (1 - B.p1) / B.dp * B.psi, -(B.p0 / B.dp) * B.psi⟩
    c.mean B.p1 - B.psi < 0 ∧
      (B.binding 0).hi = B.psi + (1 - B.p1) / B.dp * B.psi := by
  intro c
  have h := B.binding_mean 0
  have h2 : (B.binding 0).hi = B.psi + (1 - B.p1) / B.dp * B.psi := by
    simp only [Binary.binding]; ring
  refine ⟨?_, h2⟩
  have h1 : c.lo = (B.binding 0).lo := (equation_4_12_4_13 B).1.symm
  have h3 : c.hi = (B.binding 0).hi - 2 * B.psi := by rw [h2]; simp only [c]; ring
  have : c.mean B.p1 = (B.binding 0).mean B.p1 - B.p1 * (2 * B.psi) := by
    unfold Pair.mean; rw [h1, h3]; ring
  rw [this, h]
  have := mul_pos B.p1_pos B.psi_pos
  linarith

end Incentives.MoralHazard

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Insurance against efficiency

Laffont and Martimort, Section 4.5 (pp. 159-163) and Section 4.10 (p. 180). The agent is strictly
risk averse.

* `proposition_4_4`: if the utility levels (4.32)-(4.33) are available, they give the **unique**
  optimal contract inducing effort; both constraints bind and insurance is partial.
* `feasible_iff_of_deep`: with utility unbounded below effort can be induced exactly when the high
  level in (4.32) is available. `proposition_4_4_bounded_utility`: if utility is bounded below by an
  attained level above (4.33), the participation constraint is slack at the unique optimum;
  `no_optimum_of_open_levels`: if the bound is not attained there is no optimal contract.
* `equation_4_26_4_31`: the first-order conditions and the multipliers.
* `equation_4_36`, `proposition_4_5`: the second-best cost exceeds `h(ψ)`, so effort is induced
  less often. `proposition_4_5_risk_neutral`, `proposition_4_5_printed_false`: the comparison with a
  risk-neutral agent needs a normalization of `u`.
* `claim_4_10_reinsurance`: after effort is sunk the principal gains from full insurance.
-/

namespace Incentives.MoralHazard

/-- The chord of a convex function through `a < b`, prolonged, lies below the function. -/
theorem chord_le {L : Set ℝ} {h : ℝ → ℝ} (hc : ConvexOn ℝ L h) {a b x : ℝ} (ha : a ∈ L)
    (hb : b ∈ L) (hab : a < b) (hx : x ∈ L) (hout : x ≤ a ∨ b ≤ x) :
    h a + (h b - h a) / (b - a) * (x - a) ≤ h x := by
  have hba := sub_pos.2 hab
  rcases hout with hxa | hxb
  · rcases hxa.lt_or_eq with hlt | rfl
    · have := hc.slope_mono_adjacent hx hb hlt hab
      rw [div_le_iff₀ (sub_pos.2 hlt)] at this
      linarith
    · simp
  · rcases hxb.lt_or_eq with hlt | rfl
    · have := hc.slope_mono_adjacent ha hx hab hlt
      rw [le_div_iff₀ (sub_pos.2 hlt)] at this
      have e : (h b - h a) / (b - a) * (b - a) = h b - h a := div_mul_cancel₀ _ hba.ne'
      nlinarith
    · rw [div_mul_cancel₀ _ hba.ne']; linarith

/-- The strict version for a strictly convex function. -/
theorem chord_lt {L : Set ℝ} {h : ℝ → ℝ} (hc : StrictConvexOn ℝ L h) {a b x : ℝ} (ha : a ∈ L)
    (hb : b ∈ L) (hab : a < b) (hx : x ∈ L) (hout : x < a ∨ b < x) :
    h a + (h b - h a) / (b - a) * (x - a) < h x := by
  have hba := sub_pos.2 hab
  rcases hout with hlt | hlt
  · have := hc.slope_strict_mono_adjacent hx hb hlt hab
    rw [div_lt_iff₀ (sub_pos.2 hlt)] at this
    linarith
  · have := hc.slope_strict_mono_adjacent ha hx hab hlt
    rw [lt_div_iff₀ (sub_pos.2 hlt)] at this
    have e : (h b - h a) / (b - a) * (b - a) = h b - h a := div_mul_cancel₀ _ hba.ne'
    nlinarith

namespace Binary

variable {B : Binary} {U : Utility} {U0 : ℝ}

theorem binding_lt (B : Binary) (U0 : ℝ) : (B.binding U0).lo < (B.binding U0).hi := by
  linarith [B.binding_spread U0, B.spread_pos]

/-- The first-best utility level lies strictly between the two binding levels. -/
theorem binding_between (B : Binary) (U0 : ℝ) :
    (B.binding U0).lo < U0 + B.psi ∧ U0 + B.psi < (B.binding U0).hi := by
  have h1 := mul_pos B.p1_pos B.spread_pos
  have h2 := mul_pos (sub_pos.2 B.p1_lt_one) B.spread_pos
  constructor <;> simp only [binding] <;> linarith

/-- The utility level after the high output is at least the binding one, in every
incentive-feasible contract. -/
theorem binding_hi_le {v : Pair} (h1 : v.mean B.p0 ≤ v.mean B.p1 - B.psi)
    (h2 : U0 ≤ v.mean B.p1 - B.psi) : (B.binding U0).hi ≤ v.hi := by
  have h1' := mul_le_mul_of_nonneg_left (level_ic_iff.1 h1) (sub_pos.2 B.p1_lt_one).le
  have e : v.mean B.p1 = v.hi - (1 - B.p1) * (v.hi - v.lo) := by unfold Pair.mean; ring
  simp only [binding]; linarith

/-- The binding contract, in transfers: `t̄ = h(U₀ + ψ + (1 - π₁) ψ / Δπ)` and
`t̲ = h(U₀ + ψ - π₁ ψ / Δπ)`. -/
noncomputable def bindingContract (B : Binary) (U : Utility) (U0 : ℝ) : Pair :=
  (B.binding U0).map U.h

/-- **The second-best cost (4.35)** (p. 161; (4.78) for another reservation utility). -/
noncomputable def secondBestCost (B : Binary) (U : Utility) (U0 : ℝ) : ℝ :=
  B.p1 * U.h (U0 + B.psi + (1 - B.p1) * (B.psi / B.dp)) +
    (1 - B.p1) * U.h (U0 + B.psi - B.p1 * (B.psi / B.dp))

theorem secondBestCost_eq : B.secondBestCost U U0 = (B.bindingContract U U0).mean B.p1 := rfl

/-- The core inequality: among utility levels satisfying (4.24)-(4.25) the binding ones are the
cheapest, and strictly so for a strictly convex `h`. -/
theorem binding_cheapest (hb : (B.binding U0).InSet U.levels) {v : Pair}
    (hv : B.LevelFeasible U U0 v) :
    B.secondBestCost U U0 ≤ (v.map U.h).mean B.p1 ∧
      (U.RiskAverse → (v.map U.h).mean B.p1 ≤ B.secondBestCost U U0 → v = B.binding U0) := by
  obtain ⟨hvL, h1, h2⟩ := hv
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have hhi := binding_hi_le h1 h2
  have hab := B.binding_lt U0
  have hC : B.secondBestCost U U0 =
      B.p1 * U.h (B.binding U0).hi + (1 - B.p1) * U.h (B.binding U0).lo := rfl
  have hV : (v.map U.h).mean B.p1 = B.p1 * U.h v.hi + (1 - B.p1) * U.h v.lo := rfl
  set a := (B.binding U0).lo with ha
  set b := (B.binding U0).hi with hb'
  have hhb : U.h b ≤ U.h v.hi := (U.h_le_iff hb.1 hvL.1).2 hhi
  rcases lt_or_ge a v.lo with hlo | hlo
  · have hla : U.h a < U.h v.lo := (U.h_lt_iff hb.2 hvL.2).2 hlo
    have e1 := mul_le_mul_of_nonneg_left hhb hp.le
    have e2 := mul_lt_mul_of_pos_left hla hq
    rw [hC, hV]
    exact ⟨by linarith, fun _ h => absurd h (not_le.2 (by linarith))⟩
  · have hba := sub_pos.2 hab
    set s := (U.h b - U.h a) / (b - a) with hs
    have hspos : 0 < s := div_pos (sub_pos.2 ((U.h_lt_iff hb.2 hb.1).2 hab)) hba
    have hsm : s * (b - a) = U.h b - U.h a := div_mul_cancel₀ _ hba.ne'
    have hmean : a + B.p1 * (b - a) ≤ v.lo + B.p1 * (v.hi - v.lo) := by
      have e1 : a + B.p1 * (b - a) = U0 + B.psi := by
        have := B.binding_mean U0
        unfold Pair.mean at this; rw [← ha, ← hb'] at this; linarith
      have e2 : v.lo + B.p1 * (v.hi - v.lo) = v.mean B.p1 := by unfold Pair.mean; ring
      rw [e1, e2]; linarith
    have hsmean := mul_le_mul_of_nonneg_left hmean hspos.le
    have c1 := chord_le U.h_convex hb.2 hb.1 hab hvL.1 (Or.inr hhi)
    have c2 := chord_le U.h_convex hb.2 hb.1 hab hvL.2 (Or.inl hlo)
    rw [← hs] at c1 c2
    have hbase : B.p1 * U.h b + (1 - B.p1) * U.h a = U.h a + s * (B.p1 * (b - a)) := by
      linear_combination -B.p1 * hsm
    have m1 := mul_le_mul_of_nonneg_left c1 hp.le
    have m2 := mul_le_mul_of_nonneg_left c2 hq.le
    rw [hC, hV, hbase]
    refine ⟨by linarith, fun hU hle => ?_⟩
    have elo : v.lo = a := by
      by_contra hne
      have := chord_lt hU hb.2 hb.1 hab hvL.2 (Or.inl (lt_of_le_of_ne hlo hne))
      rw [← hs] at this
      have := mul_lt_mul_of_pos_left this hq
      linarith
    have ehi : v.hi = b := by
      by_contra hne
      have := chord_lt hU hb.2 hb.1 hab hvL.1 (Or.inr (lt_of_le_of_ne hhi (Ne.symm hne)))
      rw [← hs] at this
      have := mul_lt_mul_of_pos_left this hp
      linarith
    ext
    · exact ehi
    · exact elo

theorem binding_levelFeasible (hb : (B.binding U0).InSet U.levels) :
    B.LevelFeasible U U0 (B.binding U0) :=
  ⟨hb, (B.binding_constraints U0).1.le, (B.binding_constraints U0).2.ge⟩

/-- The binding contract is optimal for every agent, risk averse or not, whenever its utility
levels are available. -/
theorem binding_isCostMin (hb : (B.binding U0).InSet U.levels) :
    B.IsCostMin U U0 (B.bindingContract U U0) := by
  refine ⟨(binding_levelFeasible hb).contract, fun c hc => ?_⟩
  have := (binding_cheapest hb hc.levels).1
  rwa [map_h_map_u hc.1] at this

/-- **Proposition 4.4** (Laffont-Martimort, pp. 160-161). Let the agent be strictly risk averse,
with reservation utility `U₀`, and let the two utility levels in (4.32)-(4.33) be available. Then
among **all** incentive-feasible contracts there is exactly one that induces effort at least cost,
`t̄ = h(U₀ + ψ + (1 - π₁) ψ / Δπ)`, `t̲ = h(U₀ + ψ - π₁ ψ / Δπ)`. Both the incentive and the
participation constraint bind, and insurance is not full: `t̲ < h(U₀ + ψ) < t̄`. -/
theorem proposition_4_4 (hU : U.RiskAverse) (hb : (B.binding U0).InSet U.levels) :
    B.IsCostMin U U0 (B.bindingContract U U0) ∧
    (∀ c, B.IsCostMin U U0 c → c = B.bindingContract U U0) ∧
    ((B.bindingContract U U0).map U.u).mean B.p0 =
      ((B.bindingContract U U0).map U.u).mean B.p1 - B.psi ∧
    ((B.bindingContract U U0).map U.u).mean B.p1 - B.psi = U0 ∧
    (B.bindingContract U U0).lo < U.h (U0 + B.psi) ∧
    U.h (U0 + B.psi) < (B.bindingContract U U0).hi := by
  have hmin := binding_isCostMin hb
  obtain ⟨b1, b2⟩ := B.binding_between U0
  have hm : U0 + B.psi ∈ U.levels := U.mem_of_between hb.2 hb.1 b1.le b2.le
  have e : (B.bindingContract U U0).map U.u = B.binding U0 := map_u_map_h hb
  refine ⟨hmin, fun c hc => ?_, by rw [e]; exact (B.binding_constraints U0).1,
    by rw [e]; exact (B.binding_constraints U0).2, (U.h_lt_iff hb.2 hm).2 b1,
    (U.h_lt_iff hm hb.1).2 b2⟩
  have h1 := hc.2 _ hmin.1
  rw [← secondBestCost_eq] at h1
  have := (binding_cheapest hb hc.1.levels).2 hU (by rwa [map_h_map_u hc.1.1])
  rw [← map_h_map_u hc.1.1, this]; rfl

/-- **Full insurance is not incentive compatible** (p. 160): no constant payment induces effort. -/
theorem claim_4_full_insurance (t : ℝ) : ¬ B.IC U (Pair.const t) := by
  intro h
  have e : (Pair.const t).map U.u = Pair.const (U.u t) := rfl
  unfold IC at h
  rw [e, Pair.mean_const, Pair.mean_const] at h
  linarith [B.psi_pos]

/-- **When effort can be induced at all.** With utility unbounded below, an incentive-feasible
contract exists if and only if the high level `U₀ + ψ + (1 - π₁) ψ / Δπ` is available. For a utility
bounded above, such as `caraUtility`, this fails when `ψ / Δπ` is large. -/
theorem feasible_iff_of_deep (hd : U.DeepPunishment) :
    (∃ c, B.IncentiveFeasible U U0 c) ↔ (B.binding U0).hi ∈ U.levels := by
  constructor
  · rintro ⟨c, hc⟩
    have hv := hc.levels
    exact hd.mem hv.1.1 (binding_hi_le hv.2.1 hv.2.2)
  · intro h
    exact ⟨_, (binding_levelFeasible ⟨h, hd.mem h (B.binding_lt U0).le⟩).contract⟩

/-- **Proposition 4.4 with utility bounded below** (the hypothesis missing on p. 160). Suppose there
is a lowest utility level `l`, higher than the level (4.33), and `l + ψ / Δπ` is available. Then the
unique optimal contract pays `h(l)` after the low output and `h(l + ψ / Δπ)` after the high one.
The incentive constraint binds, but the participation constraint does **not**: the agent keeps the
rent `l + π₀ ψ / Δπ - U₀ > 0`, as under limited liability. -/
theorem proposition_4_4_bounded_utility {l : ℝ} (hl : l ∈ U.levels) (hmin : ∀ v ∈ U.levels, l ≤ v)
    (hhi : l + B.psi / B.dp ∈ U.levels) (hgt : (B.binding U0).lo < l) :
    let c : Pair := ⟨U.h (l + B.psi / B.dp), U.h l⟩
    B.IsCostMin U U0 c ∧ (∀ c', B.IsCostMin U U0 c' → c' = c) ∧
      (c.map U.u).mean B.p0 = (c.map U.u).mean B.p1 - B.psi ∧
      (c.map U.u).mean B.p1 - B.psi = l + B.p0 / B.dp * B.psi ∧
      U0 < (c.map U.u).mean B.p1 - B.psi := by
  intro c
  have hk : (B.p1 - B.p0) * (B.psi / B.dp) = B.psi := B.dp_mul_spread
  have hcu : c.map U.u = ⟨l + B.psi / B.dp, l⟩ := by
    ext
    · exact U.u_h _ hhi
    · exact U.u_h _ hl
  have e1 : (c.map U.u).mean B.p1 - B.psi = l + B.p0 / B.dp * B.psi := by
    rw [hcu]; simp only [Pair.mean]
    rw [show B.p0 / B.dp * B.psi = B.p0 * (B.psi / B.dp) by ring]
    linear_combination hk
  have e0 : (c.map U.u).mean B.p0 = (c.map U.u).mean B.p1 - B.psi := by
    rw [e1, hcu]; simp only [Pair.mean]; ring
  have hrent : U0 < (c.map U.u).mean B.p1 - B.psi := by
    rw [e1, show B.p0 / B.dp * B.psi = B.p0 * (B.psi / B.dp) by ring]
    simp only [binding] at hgt
    linarith
  have hf : B.IncentiveFeasible U U0 c := ⟨⟨U.h_mem _ hhi, U.h_mem _ hl⟩, e0.le, hrent.le⟩
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have hlow : ∀ c', B.IncentiveFeasible U U0 c' → c.lo ≤ c'.lo ∧ c.hi ≤ c'.hi := by
    intro c' hc'
    have hv := hc'.levels
    have h1 := hmin _ hv.1.2
    have h2 := level_ic_iff.1 hv.2.1
    rw [← U.h_u _ hc'.1.2, ← U.h_u _ hc'.1.1]
    exact ⟨(U.h_le_iff hl hv.1.2).2 h1, (U.h_le_iff hhi hv.1.1).2 (by linarith)⟩
  refine ⟨⟨hf, fun c' hc' => ?_⟩, fun c' hc' => ?_, e0, e1, hrent⟩
  · obtain ⟨h1, h2⟩ := hlow c' hc'
    unfold Pair.mean
    linarith [mul_le_mul_of_nonneg_left h1 hq.le, mul_le_mul_of_nonneg_left h2 hp.le]
  · obtain ⟨h1, h2⟩ := hlow c' hc'.1
    have h3 := hc'.2 c hf
    unfold Pair.mean at h3
    have m1 := mul_le_mul_of_nonneg_left h1 hq.le
    have m2 := mul_le_mul_of_nonneg_left h2 hp.le
    ext
    · exact le_antisymm (le_of_mul_le_mul_left (by linarith) hp) h2
    · exact le_antisymm (le_of_mul_le_mul_left (by linarith) hq) h1

/-- **Non-existence.** If the utility levels have no least element and the level (4.33) is not
available, no contract induces effort at least cost: every incentive-feasible contract can be made
cheaper. -/
theorem no_optimum_of_open_levels (hopen : ∀ v ∈ U.levels, ∃ w ∈ U.levels, w < v)
    (hlo : (B.binding U0).lo ∉ U.levels) (c : Pair) : ¬ B.IsCostMin U U0 c := by
  intro hc
  have hv := hc.1.levels
  set v := c.map U.u with hvdef
  have hhi := binding_hi_le hv.2.1 hv.2.2
  have hgt : (B.binding U0).lo < v.lo := by
    by_contra hcon
    exact hlo (U.mem_of_between hv.1.2 hv.1.1 (not_lt.1 hcon)
      ((B.binding_lt U0).le.trans hhi))
  have hsp := mul_le_mul_of_nonneg_left (level_ic_iff.1 hv.2.1) B.p1_pos.le
  have hslack : U0 < v.mean B.p1 - B.psi := by
    have e : v.mean B.p1 = v.lo + B.p1 * (v.hi - v.lo) := by unfold Pair.mean; ring
    simp only [binding] at hgt
    linarith
  obtain ⟨w, hw, hwv⟩ := hopen _ hv.1.2
  set ε := min (v.lo - w) (v.mean B.p1 - B.psi - U0) with hε
  have hε0 : 0 < ε := lt_min (sub_pos.2 hwv) (sub_pos.2 hslack)
  have hε1 : ε ≤ v.lo - w := min_le_left _ _
  have hε2 : ε ≤ v.mean B.p1 - B.psi - U0 := min_le_right _ _
  have hlohi : v.lo < v.hi := by linarith [level_ic_iff.1 hv.2.1, B.spread_pos]
  have m1 : v.hi - ε ∈ U.levels := U.mem_of_between hw hv.1.1 (by linarith) (by linarith)
  have m2 : v.lo - ε ∈ U.levels := U.mem_of_between hw hv.1.2 (by linarith) (by linarith)
  have hmean : ∀ p : ℝ, (⟨v.hi - ε, v.lo - ε⟩ : Pair).mean p = v.mean p - ε := by
    intro p; unfold Pair.mean; ring
  have hf : B.LevelFeasible U U0 ⟨v.hi - ε, v.lo - ε⟩ :=
    ⟨⟨m1, m2⟩, by rw [hmean, hmean]; linarith [hv.2.1], by rw [hmean]; linarith⟩
  have := hc.2 _ hf.contract
  rw [← map_h_map_u hc.1.1, ← hvdef] at this
  have l1 := (U.h_lt_iff m1 hv.1.1).2 (by linarith : v.hi - ε < v.hi)
  have l2 := (U.h_lt_iff m2 hv.1.2).2 (by linarith : v.lo - ε < v.lo)
  simp only [Pair.mean, Pair.map] at this
  linarith [mul_lt_mul_of_pos_left l1 B.p1_pos,
    mul_lt_mul_of_pos_left l2 (sub_pos.2 B.p1_lt_one)]

/-- **The first-order conditions (4.26)-(4.31)** (p. 160). At the optimal contract, with interior
utility levels, the multipliers `μ = π₁ / u'(t̄) + (1 - π₁) / u'(t̲)` (4.30) and
`λ = π₁ (1 - π₁) / Δπ (1 / u'(t̄) - 1 / u'(t̲))` (4.31) are strictly positive and satisfy
(4.26)-(4.29). -/
theorem equation_4_26_4_31 (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du)
    (hb : (B.binding U0).InSet (interior U.levels)) :
    let c := B.bindingContract U U0
    let mu := B.p1 / du c.hi + (1 - B.p1) / du c.lo
    let lam := B.p1 * (1 - B.p1) / B.dp * (1 / du c.hi - 1 / du c.lo)
    0 < mu ∧ 0 < lam ∧
      -B.p1 / du c.hi + lam * B.dp + mu * B.p1 = 0 ∧
      -(1 - B.p1) / du c.lo - lam * B.dp + mu * (1 - B.p1) = 0 ∧
      1 / du c.hi = mu + lam * (B.dp / B.p1) ∧
      1 / du c.lo = mu - lam * (B.dp / (1 - B.p1)) := by
  intro c mu lam
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have hd := B.dp_pos
  have h1 := Utility.inv_marginal_pos hdu hb.1
  have h2 := Utility.inv_marginal_pos hdu hb.2
  have h3 := Utility.inv_marginal_lt hU hdu hb.2 hb.1 (B.binding_lt U0)
  have hmu : mu = B.p1 * (1 / du c.hi) + (1 - B.p1) * (1 / du c.lo) := by simp only [mu]; ring
  have hla : lam * B.dp = B.p1 * (1 - B.p1) * (1 / du c.hi - 1 / du c.lo) := by
    simp only [lam]; field_simp
  change 0 < 1 / du c.hi at h1
  change 0 < 1 / du c.lo at h2
  change 1 / du c.lo < 1 / du c.hi at h3
  have e1 : lam * (B.dp / B.p1) = (1 - B.p1) * (1 / du c.hi - 1 / du c.lo) := by
    rw [← mul_div_assoc, hla]; field_simp
  have e2 : lam * (B.dp / (1 - B.p1)) = B.p1 * (1 / du c.hi - 1 / du c.lo) := by
    rw [← mul_div_assoc, hla]; field_simp
  refine ⟨by rw [hmu]; exact add_pos (mul_pos hp h1) (mul_pos hq h2),
    mul_pos (div_pos (mul_pos hp hq) hd) (sub_pos.2 h3), ?_, ?_, ?_, ?_⟩
  · rw [hla, hmu]; ring
  · rw [hla, hmu]; ring
  · rw [e1, hmu]; ring
  · rw [e2, hmu]; ring

/-- **(4.27) as printed** (p. 160) has `μ π₁` where `μ (1 - π₁)` is meant in its first expression.
With the multipliers of `equation_4_26_4_31` the printed expression equals `μ (2 π₁ - 1)`, which
is zero only if `π₁ = 1/2`. -/
theorem equation_4_27_printed_false (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du)
    (hb : (B.binding U0).InSet (interior U.levels)) (hp : B.p1 ≠ 1 / 2) :
    let c := B.bindingContract U U0
    let mu := B.p1 / du c.hi + (1 - B.p1) / du c.lo
    let lam := B.p1 * (1 - B.p1) / B.dp * (1 / du c.hi - 1 / du c.lo)
    0 ≠ -(1 - B.p1) / du c.lo - lam * B.dp + mu * B.p1 := by
  intro c mu lam h
  obtain ⟨h1, -, -, h4, -, -⟩ := equation_4_26_4_31 hU hdu hb
  have : mu * (2 * B.p1 - 1) = 0 := by
    change -(1 - B.p1) / du c.lo - lam * B.dp + mu * (1 - B.p1) = 0 at h4
    linarith
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd h' (show 0 < mu from h1).ne'
  · exact hp (by linarith)

/-- **(4.34)-(4.36)** (p. 161). The second-best cost strictly exceeds the first-best cost
`h(U₀ + ψ)`: the agent receives a risk premium. Equivalently the utility of the expected transfer
exceeds the expected utility `U₀ + ψ`. -/
theorem equation_4_34 (hU : U.RiskAverse) (hb : (B.binding U0).InSet U.levels) :
    U.h (U0 + B.psi) < B.secondBestCost U U0 ∧
      U0 + B.psi < U.u ((B.bindingContract U U0).mean B.p1) := by
  have h := hU.jensen_pair_lt B.p1_pos B.p1_lt_one hb (B.binding_lt U0).ne'
  rw [B.binding_mean] at h
  have hm : U0 + B.psi ∈ U.levels := by
    obtain ⟨b1, b2⟩ := B.binding_between U0
    exact U.mem_of_between hb.2 hb.1 b1.le b2.le
  have hT : (B.bindingContract U U0).mean B.p1 ∈ U.transfers :=
    U.transfers_convex (U.h_mem _ hb.1) (U.h_mem _ hb.2) B.p1_pos.le
      (sub_pos.2 B.p1_lt_one).le (by ring)
  refine ⟨h, ?_⟩
  rw [← U.h_lt_iff hm (U.u_mem _ hT), U.h_u _ hT]
  exact h

/-- **(4.36)** (p. 161), with reservation utility `U₀`: effort is second-best optimal exactly when
`Δπ ΔS ≥ C^SB - h(U₀)`; in the book `U₀ = 0` and `h(0) = 0`. -/
theorem equation_4_36 (hl0 : U0 ∈ U.levels) (hb : (B.binding U0).InSet U.levels) (S : Pair) :
    ((∃ c, B.IsSecondBest U U0 S true c) ↔ B.secondBestCost U U0 - U.h U0 ≤ B.benefit S) ∧
    ((∃ c, B.IsSecondBest U U0 S false c) ↔ B.benefit S ≤ B.secondBestCost U U0 - U.h U0) := by
  have := second_best_effort hl0 (binding_isCostMin hb) S
  exact ⟨this.1, this.2.1⟩

/-- **Proposition 4.5** (Laffont-Martimort, p. 162; Figure 4.4), made precise for one strictly
risk-averse agent with observable and with unobservable effort. Second-best optimal effort is
first-best optimal. If the benefit lies strictly between `C^FB - h(U₀)` and `C^SB - h(U₀)`, effort 1
is the only first-best effort and effort 0 the only second-best effort, and such benefits exist.
Whenever effort is induced the agent bears risk. -/
theorem proposition_4_5 (hU : U.RiskAverse) (hl0 : U0 ∈ U.levels)
    (hb : (B.binding U0).InSet U.levels) :
    (∀ S, (∃ c, B.IsSecondBest U U0 S true c) → ∃ c, B.IsFirstBest U U0 S true c) ∧
    (∀ S, U.h (U0 + B.psi) - U.h U0 < B.benefit S →
      B.benefit S < B.secondBestCost U U0 - U.h U0 →
      (∀ e c, B.IsFirstBest U U0 S e c → e = true) ∧
      ∀ e c, B.IsSecondBest U U0 S e c → e = false) ∧
    (∃ S, U.h (U0 + B.psi) - U.h U0 < B.benefit S ∧
      B.benefit S < B.secondBestCost U U0 - U.h U0) ∧
    (∀ S c, B.IsSecondBest U U0 S true c → c.lo < c.hi) := by
  have hm : U0 + B.psi ∈ U.levels := by
    obtain ⟨b1, b2⟩ := B.binding_between U0
    exact U.mem_of_between hb.2 hb.1 b1.le b2.le
  have hsb := fun S => equation_4_36 hl0 hb S
  have hfb := fun S => (first_best_effort (B := B) hl0 hm S).2.2
  have hgap := (equation_4_34 hU hb).1
  refine ⟨fun S h => ?_, fun S h1 h2 => ⟨fun e c hc => ?_, fun e c hc => ?_⟩, ?_, fun S c hc => ?_⟩
  · rw [(hfb S).1]; linarith [(hsb S).1.1 h]
  · cases e
    · exact absurd ((hfb S).2.1 ⟨c, hc⟩) (not_le.2 h1)
    · rfl
  · cases e
    · rfl
    · exact absurd ((hsb S).1.1 ⟨c, hc⟩) (not_le.2 h2)
  · obtain ⟨x, hx1, hx2⟩ := exists_between
      (show U.h (U0 + B.psi) - U.h U0 < B.secondBestCost U U0 - U.h U0 by linarith)
    refine ⟨⟨x / B.dp, 0⟩, ?_⟩
    have : B.benefit ⟨x / B.dp, 0⟩ = x := by
      unfold Binary.benefit; rw [sub_zero, mul_div_cancel₀ _ B.dp_pos.ne']
    rw [this]; exact ⟨hx1, hx2⟩
  · have hc' := (B.induces_true_iff U U0 c).1 hc.1
    have := level_ic_iff.1 hc'.levels.2.1
    have hsp := B.spread_pos
    exact (U.u_strictMono.lt_iff_lt hc'.1.2 hc'.1.1).1
      (show (c.map U.u).lo < (c.map U.u).hi by linarith)

/-- **Proposition 4.5, "than with risk neutrality"** (p. 162). With `U₀ = 0`, `u(0) = 0` and
`h(ψ) ≥ ψ` (true when `u'(0) = 1`, as for `logUtility`, `caraUtility` and the quadratic example),
the risk-averse agent is induced to work less often than a risk-neutral agent with the same
disutility. -/
theorem proposition_4_5_risk_neutral (hU : U.RiskAverse) (hn : U.Normalized)
    (hb : (B.binding 0).InSet U.levels) (hh : B.psi ≤ U.h B.psi) :
    B.psi < B.secondBestCost U 0 ∧
    ∀ S, (∃ c, B.IsSecondBest U 0 S true c) → ∃ c, B.IsSecondBest riskNeutral 0 S true c := by
  have hgap := (equation_4_34 hU hb).1
  rw [zero_add] at hgap
  refine ⟨by linarith, fun S h => ?_⟩
  have h1 := (equation_4_36 hn.zero_level hb S).1.1 h
  rw [hn.h_zero] at h1
  rw [(second_best_effort (Set.mem_univ _) (rn_binding_cost_min B 0).1 S).1, B.binding_mean]
  simp only [riskNeutral, id]; linarith

/-- **Renegotiation after effort** (Section 4.10, p. 180). Once effort is sunk, the principal can
replace the optimal contract by the constant payment `h(U₀ + ψ)`, which gives the agent the same
expected utility and costs strictly less. If the agent foresees this full insurance, effort is not
incentive compatible. -/
theorem claim_4_10_reinsurance (hU : U.RiskAverse) (hb : (B.binding U0).InSet U.levels) :
    U.u (U.h (U0 + B.psi)) = ((B.bindingContract U U0).map U.u).mean B.p1 ∧
      U.h (U0 + B.psi) < (B.bindingContract U U0).mean B.p1 ∧
      ¬ B.IC U (Pair.const (U.h (U0 + B.psi))) := by
  have hm : U0 + B.psi ∈ U.levels := by
    obtain ⟨b1, b2⟩ := B.binding_between U0
    exact U.mem_of_between hb.2 hb.1 b1.le b2.le
  have e : (B.bindingContract U U0).map U.u = B.binding U0 := map_u_map_h hb
  exact ⟨by rw [e, B.binding_mean, U.u_h _ hm], (equation_4_34 hU hb).1,
    claim_4_full_insurance _⟩

end Binary

/-- A change of units: `k u(t)` with `k > 0` represents the same preferences over money. -/
noncomputable def Utility.scale (U : Utility) (k : ℝ) (hk : 0 < k) : Utility where
  transfers := U.transfers
  levels := {v | v / k ∈ U.levels}
  u := fun t => k * U.u t
  h := fun v => U.h (v / k)
  transfers_convex := U.transfers_convex
  u_mem := fun t ht => by
    simpa [mul_div_cancel_left₀ _ hk.ne'] using U.u_mem t ht
  h_mem := fun v hv => U.h_mem _ hv
  h_u := fun t ht => by rw [mul_div_cancel_left₀ _ hk.ne', U.h_u t ht]
  u_h := fun v hv => by rw [U.u_h _ hv, mul_div_cancel₀ _ hk.ne']
  h_strictMono := fun _ hv _ hw hvw => U.h_strictMono hv hw (div_lt_div_of_pos_right hvw hk)
  h_convex := by
    refine ⟨fun v hv w hw a b ha hb hab => ?_, fun v hv w hw a b ha hb hab => ?_⟩
    · have := U.levels_convex hv hw ha hb hab
      simp only [smul_eq_mul, Set.mem_ofPred_eq] at this ⊢
      rwa [show (a * v + b * w) / k = a * (v / k) + b * (w / k) by ring]
    · have := U.h_convex.2 hv hw ha hb hab
      simp only [smul_eq_mul] at this ⊢
      rwa [show (a * v + b * w) / k = a * (v / k) + b * (w / k) by ring]

theorem Utility.scale_riskAverse {U : Utility} (hU : U.RiskAverse) {k : ℝ} (hk : 0 < k) :
    (U.scale k hk).RiskAverse := by
  refine ⟨(U.scale k hk).levels_convex, fun v hv w hw hvw a b ha hb hab => ?_⟩
  have hne : v / k ≠ w / k := fun h => hvw ((div_left_inj' hk.ne').1 h)
  have := hU.2 hv hw hne ha hb hab
  simp only [smul_eq_mul] at this ⊢
  change U.h ((a * v + b * w) / k) < _
  rwa [show (a * v + b * w) / k = a * (v / k) + b * (w / k) by ring]

/-- **Proposition 4.5, "than with risk neutrality", fails without a normalization of `u`**
(p. 162). With `u(t) = 10 log(1 + t)`, `π₀ = 1/4`, `π₁ = 1/2` and `ψ = 1`, there are returns for
which the risk-averse agent is optimally induced to work and a risk-neutral agent with the same
disutility is not. -/
theorem proposition_4_5_printed_false :
    let U := logUtility.scale 10 (by norm_num)
    let B := Binary.instanceA
    U.RiskAverse ∧ U.Normalized ∧ ∃ S, (∃ c, B.IsSecondBest U 0 S true c) ∧
      ¬ ∃ c, B.IsSecondBest riskNeutral 0 S true c := by
  intro U B
  have hn : U.Normalized := ⟨logUtility_normalized.1, by
    change 10 * logUtility.u 0 = 0; rw [logUtility_normalized.2, mul_zero]⟩
  have hb : (B.binding 0).InSet U.levels := ⟨Set.mem_univ _, Set.mem_univ _⟩
  have hdp : B.dp = 1 / 4 := by simp only [B, Binary.dp, Binary.instanceA]; norm_num
  have hC : B.secondBestCost U 0 < 1 := by
    have h1 : Real.exp (3 / 10) < 2.7182818286 :=
      (Real.exp_lt_exp.2 (by norm_num)).trans Real.exp_one_lt_d9
    have h2 : Real.exp (-1 / 10) < 1 := (Real.exp_lt_exp.2 (by norm_num)).trans_eq Real.exp_zero
    have : B.secondBestCost U 0 =
        1 / 2 * (Real.exp (3 / 10) - 1) + 1 / 2 * (Real.exp (-1 / 10) - 1) := by
      unfold Binary.secondBestCost
      rw [hdp]
      simp only [B, Binary.instanceA, U, Utility.scale, logUtility]
      norm_num
    rw [this]; linarith
  refine ⟨Utility.scale_riskAverse logUtility_riskAverse _, hn,
    ⟨B.secondBestCost U 0 / B.dp, 0⟩, ?_, ?_⟩
  · rw [(Binary.equation_4_36 hn.zero_level hb _).1, hn.h_zero]
    unfold Binary.benefit
    rw [sub_zero, sub_zero, mul_div_cancel₀ _ B.dp_pos.ne']
  · rw [(Binary.second_best_effort (Set.mem_univ _) (rn_binding_cost_min B 0).1 _).1,
      B.binding_mean]
    unfold Binary.benefit
    rw [sub_zero, mul_div_cancel₀ _ B.dp_pos.ne']
    simp only [riskNeutral, id, B, Binary.instanceA] at hC ⊢
    linarith

/-- **An instance of Proposition 4.4** with `u(t) = log(1 + t)`: every utility level is available,
so the hypotheses hold for every technology and every reservation utility. -/
theorem proposition_4_4_instance (B : Binary) (U0 : ℝ) :
    logUtility.RiskAverse ∧ (B.binding U0).InSet (interior logUtility.levels) ∧
      B.IsCostMin logUtility U0 (B.bindingContract logUtility U0) := by
  have h : ∀ x : ℝ, x ∈ interior logUtility.levels := fun x => by
    change x ∈ interior Set.univ; simp
  exact ⟨logUtility_riskAverse, ⟨h _, h _⟩,
    Binary.binding_isCostMin ⟨interior_subset (h _), interior_subset (h _)⟩⟩

/-- The cost (4.35) with `u(t) = log(1 + t)`. -/
theorem secondBestCost_log (B : Binary) (U0 : ℝ) : B.secondBestCost logUtility U0 =
    B.p1 * Real.exp (B.binding U0).hi + (1 - B.p1) * Real.exp (B.binding U0).lo - 1 := by
  simp only [Binary.secondBestCost, Binary.binding, logUtility]; ring

end Incentives.MoralHazard

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The quadratic example and the agency cost

Laffont and Martimort, pp. 162-163: `h(u) = u + r u² / 2`, that is
`u(x) = (-1 + √(1 + 2 r x)) / r`.

* `quadUtility`: `h` increases only on `u ≥ -1 / r`, the range of `u` on `x ≥ -1 / (2 r)`; the
  example is a utility with a lowest level. Hence (4.37) needs `π₀ ψ / Δπ ≤ 1 / r`
  (`equation_4_37`); otherwise `equation_4_37_outside_range` gives the true, larger, cost.
* `equation_4_38`, `equation_4_39`, `claim_4_agency_cost_monotone`: the agency cost and its
  comparative statics.
* `claim_4_eta_printed_false`: the agency cost is not an increasing function of the book's index
  `η = π₁ (1 - π₁) / Δπ`; the right index is `π₁ (1 - π₁) / (Δπ)²`.
* `claim_4_variance`, `footnote_4_6`.
-/

namespace Incentives.MoralHazard

/-- **The quadratic specification** (p. 162): `h(v) = v + r v² / 2` on `v ≥ -1/r` and
`u(x) = (-1 + √(1 + 2 r x)) / r` on `x ≥ -1/(2r)`, with `r > 0`. -/
noncomputable def quadUtility (r : ℝ) (hr : 0 < r) : Utility where
  transfers := Set.Ici (-(1 / (2 * r)))
  levels := Set.Ici (-(1 / r))
  u := fun x => (-1 + Real.sqrt (1 + 2 * r * x)) / r
  h := fun v => v + r * v ^ 2 / 2
  transfers_convex := convex_Ici _
  u_mem := fun x _ => by
    rw [Set.mem_Ici, neg_div' r 1, div_le_div_iff_of_pos_right hr]
    linarith [Real.sqrt_nonneg (1 + 2 * r * x)]
  h_mem := fun v _ => by
    have : v + r * v ^ 2 / 2 + 1 / (2 * r) = (r * v + 1) ^ 2 / (2 * r) := by field_simp; ring
    have h0 : 0 ≤ (r * v + 1) ^ 2 / (2 * r) := by positivity
    rw [Set.mem_Ici]; linarith
  h_u := fun x hx => by
    have h0 : 0 ≤ 1 + 2 * r * x := by
      have := mul_le_mul_of_nonneg_left (Set.mem_Ici.1 hx) (by linarith : 0 ≤ 2 * r)
      rw [mul_neg, mul_one_div_cancel (by positivity : 2 * r ≠ 0)] at this
      linarith
    have hs := Real.sq_sqrt h0
    set s := Real.sqrt (1 + 2 * r * x)
    field_simp
    linear_combination hs
  u_h := fun v hv => by
    have h0 : 0 ≤ 1 + r * v := by
      have := mul_le_mul_of_nonneg_left (Set.mem_Ici.1 hv) hr.le
      rw [mul_neg, mul_one_div_cancel hr.ne'] at this
      linarith
    rw [show 1 + 2 * r * (v + r * v ^ 2 / 2) = (1 + r * v) ^ 2 by ring, Real.sqrt_sq h0]
    field_simp; ring
  h_strictMono := fun v hv w hw hvw => by
    have h1 := mul_le_mul_of_nonneg_left (Set.mem_Ici.1 hv) hr.le
    rw [mul_neg, mul_one_div_cancel hr.ne'] at h1
    have h2 := mul_lt_mul_of_pos_left hvw hr
    have h3 : 0 < (w - v) * (1 + r * (v + w) / 2) :=
      mul_pos (sub_pos.2 hvw) (by linarith)
    simp only; nlinarith
  h_convex := ⟨convex_Ici _, fun v _ w _ a b ha hb hab => by
    have hb' : b = 1 - a := by linarith
    subst hb'
    have h0 : 0 ≤ r / 2 * (a * (1 - a)) * (v - w) ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (mul_nonneg ha hb)) (sq_nonneg _)
    simp only [smul_eq_mul]; nlinarith⟩

theorem quadUtility_riskAverse {r : ℝ} (hr : 0 < r) : (quadUtility r hr).RiskAverse := by
  refine ⟨convex_Ici _, fun v _ w _ hvw a b ha hb hab => ?_⟩
  have hb' : b = 1 - a := by linarith
  subst hb'
  have h0 : 0 < r / 2 * (a * (1 - a)) * (v - w) ^ 2 :=
    mul_pos (mul_pos (by linarith) (mul_pos ha hb)) (by have := sub_ne_zero.2 hvw; positivity)
  simp only [smul_eq_mul, quadUtility]; nlinarith

theorem quadUtility_normalized {r : ℝ} (hr : 0 < r) : (quadUtility r hr).Normalized := by
  refine ⟨?_, by simp [quadUtility]⟩
  have : 0 < 1 / (2 * r) := by positivity
  simp only [quadUtility, Set.mem_Ici]; linarith

theorem quadUtility_closed {r : ℝ} (hr : 0 < r) : (quadUtility r hr).ClosedSublevels :=
  Utility.closedSublevels_of_min (a := -(1 / (2 * r))) (Set.mem_Ici.2 le_rfl) (fun _ ht => ht)
    fun K => ⟨max K (-(1 / (2 * r))), Set.mem_Ici.2 (le_max_right _ _), le_max_left _ _⟩

/-- The marginal utility of the quadratic example is `1 / √(1 + 2 r x)`. -/
theorem quadUtility_marginal {r : ℝ} (hr : 0 < r) :
    (quadUtility r hr).HasMarginal fun x => 1 / Real.sqrt (1 + 2 * r * x) := by
  intro x hx
  have hx' : -(1 / (2 * r)) < x := by
    have : x ∈ interior (Set.Ici (-(1 / (2 * r)))) := hx
    rwa [interior_Ici] at this
  have h0 : 0 < 1 + 2 * r * x := by
    have := mul_lt_mul_of_pos_left hx' (by linarith : 0 < 2 * r)
    rw [mul_neg, mul_one_div_cancel (by positivity : 2 * r ≠ 0)] at this
    linarith
  refine ⟨?_, one_div_pos.2 (Real.sqrt_pos.2 h0)⟩
  have h1 : HasDerivAt (fun x : ℝ => 1 + 2 * r * x) (2 * r) x := by
    simpa using ((hasDerivAt_id' x).const_mul (2 * r)).const_add 1
  have h2 := ((h1.sqrt h0.ne').const_add (-1)).div_const r
  refine h2.congr_deriv ?_
  field_simp

/-- **Footnote 6** (p. 162): `r` is the agent's degree of absolute risk aversion at zero:
`u'(0) = 1` and `u''(0) = -r`. -/
theorem footnote_4_6 {r : ℝ} (hr : 0 < r) :
    HasDerivAt (quadUtility r hr).u 1 0 ∧
      HasDerivAt (fun x => 1 / Real.sqrt (1 + 2 * r * x)) (-r) 0 := by
  constructor
  · have h0 : (0 : ℝ) ∈ interior (quadUtility r hr).transfers := by
      change (0 : ℝ) ∈ interior (Set.Ici (-(1 / (2 * r))))
      have : 0 < 1 / (2 * r) := by positivity
      rw [interior_Ici, Set.mem_Ioi]; linarith
    simpa using (quadUtility_marginal hr 0 h0).1
  · have h1 : HasDerivAt (fun x : ℝ => 1 + 2 * r * x) (2 * r) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * r)).const_add 1
    have h2 := (h1.sqrt (by norm_num)).inv (by norm_num)
    simp only [one_div]
    refine h2.congr_deriv ?_
    norm_num

/-- The expected cost of a utility lottery with mean `m` and spread `d` in the quadratic example. -/
theorem quad_cost (r p m d : ℝ) :
    p * ((m + (1 - p) * d) + r * (m + (1 - p) * d) ^ 2 / 2) +
      (1 - p) * ((m - p * d) + r * (m - p * d) ^ 2 / 2) =
      m + r * m ^ 2 / 2 + r * (p * (1 - p) * d ^ 2) / 2 := by ring

/-- **(4.37)** (p. 162), with the condition it needs: if `π₀ ψ / Δπ ≤ 1 / r` the unique optimal
contract inducing effort costs `ψ + r ψ² / 2 + r ψ² π₁ (1 - π₁) / (2 (Δπ)²)`. -/
theorem equation_4_37 {r : ℝ} (hr : 0 < r) (B : Binary) (hrange : B.p0 / B.dp * B.psi ≤ 1 / r) :
    B.IsCostMin (quadUtility r hr) 0 (B.bindingContract (quadUtility r hr) 0) ∧
      B.secondBestCost (quadUtility r hr) 0 =
        B.psi + r * B.psi ^ 2 / 2 + r * B.psi ^ 2 * (B.p1 * (1 - B.p1)) / (2 * B.dp ^ 2) := by
  have hlo : -(1 / r) ≤ (B.binding 0).lo := by
    rw [(equation_4_12_4_13 B).1]; linarith
  constructor
  · exact Binary.binding_isCostMin ⟨Set.mem_Ici.2 (hlo.trans (B.binding_lt 0).le),
      Set.mem_Ici.2 hlo⟩
  · have hd := B.dp_pos.ne'
    simp only [Binary.secondBestCost, quadUtility]
    rw [zero_add, quad_cost]
    field_simp

/-- **(4.37) outside its range.** If `π₀ ψ / Δπ > 1 / r` the level (4.33) is below the lowest
utility level `-1/r`. The unique optimal contract then pays `-1/(2r)` after the low output, leaves
the agent a rent, and costs strictly more than the right side of (4.37). -/
theorem equation_4_37_outside_range {r : ℝ} (hr : 0 < r) (B : Binary)
    (hrange : 1 / r < B.p0 / B.dp * B.psi) {c : Pair}
    (hc : B.IsCostMin (quadUtility r hr) 0 c) :
    c.lo = -(1 / (2 * r)) ∧ 0 < (c.map (quadUtility r hr).u).mean B.p1 - B.psi ∧
      B.psi + r * B.psi ^ 2 / 2 + r * B.psi ^ 2 * (B.p1 * (1 - B.p1)) / (2 * B.dp ^ 2) <
        c.mean B.p1 := by
  have hl : -(1 / r) ∈ (quadUtility r hr).levels := Set.mem_Ici.2 le_rfl
  have hhi : -(1 / r) + B.psi / B.dp ∈ (quadUtility r hr).levels :=
    Set.mem_Ici.2 (by linarith [B.spread_pos])
  have hgt : (B.binding 0).lo < -(1 / r) := by
    rw [(equation_4_12_4_13 B).1]; linarith
  obtain ⟨-, h2, -, h4, h5⟩ :=
    Binary.proposition_4_4_bounded_utility hl (fun v hv => hv) hhi hgt
  have hcc := h2 c hc
  rw [← hcc] at h4 h5
  refine ⟨?_, h5, ?_⟩
  · rw [hcc]; simp only [quadUtility]; field_simp; norm_num
  · set d := B.psi / B.dp with hd
    have hdd : (B.p1 - B.p0) * d = B.psi := B.dp_mul_spread
    have hmgt : B.psi < -(1 / r) + B.p1 * d := by
      have : B.p0 / B.dp * B.psi = B.p0 * d := by rw [hd]; ring
      rw [this] at hrange; nlinarith
    have hcost : c.mean B.p1 = (-(1 / r) + B.p1 * d) + r * (-(1 / r) + B.p1 * d) ^ 2 / 2 +
        r * (B.p1 * (1 - B.p1) * d ^ 2) / 2 := by
      rw [← quad_cost, hcc]
      simp only [quadUtility, Pair.mean]
      ring
    have hform : B.psi + r * B.psi ^ 2 / 2 +
        r * B.psi ^ 2 * (B.p1 * (1 - B.p1)) / (2 * B.dp ^ 2) =
        B.psi + r * B.psi ^ 2 / 2 + r * (B.p1 * (1 - B.p1) * d ^ 2) / 2 := by
      have := B.dp_pos.ne'
      rw [hd]; field_simp
    rw [hcost, hform]
    have hpsi := B.psi_pos
    have hsq : B.psi ^ 2 < (-(1 / r) + B.p1 * d) ^ 2 := by nlinarith
    have := mul_lt_mul_of_pos_left hsq hr
    linarith

/-- **(4.38)** (p. 162): the first-best cost is `ψ + r ψ² / 2`. -/
theorem equation_4_38 {r : ℝ} (hr : 0 < r) (B : Binary) :
    (B.Accepts (quadUtility r hr) 0 true (Pair.const (B.psi + r * B.psi ^ 2 / 2))) ∧
      ∀ c, B.Accepts (quadUtility r hr) 0 true c → B.psi + r * B.psi ^ 2 / 2 ≤ c.mean B.p1 := by
  have hm : 0 + B.psi ∈ (quadUtility r hr).levels := by
    have : 0 < 1 / r := by positivity
    exact Set.mem_Ici.2 (by linarith [B.psi_pos])
  obtain ⟨h1, h2, -⟩ := Binary.claim_4_first_best_contract (B := B) hm
  rw [zero_add] at h1 h2
  exact ⟨h1, h2⟩

/-- The agency cost (4.39) as a function of the parameters. -/
noncomputable def quadAgencyCost (r psi p1 dp : ℝ) : ℝ :=
  r * psi ^ 2 * (p1 * (1 - p1)) / (2 * dp ^ 2)

/-- **(4.39)** (p. 162): `AC = C^SB - C^FB = r ψ² π₁ (1 - π₁) / (2 (Δπ)²)`. -/
theorem equation_4_39 {r : ℝ} (hr : 0 < r) (B : Binary)
    (hrange : B.p0 / B.dp * B.psi ≤ 1 / r) :
    B.secondBestCost (quadUtility r hr) 0 - (quadUtility r hr).h B.psi =
      quadAgencyCost r B.psi B.p1 B.dp := by
  rw [(equation_4_37 hr B hrange).2]
  simp only [quadUtility, quadAgencyCost]; ring

/-- **Comparative statics of the agency cost** (pp. 162-163): it increases strictly with `r`, with
`ψ` and with the index `π₁ (1 - π₁) / (Δπ)²`, whatever the probabilities that generate it. -/
theorem claim_4_agency_cost_monotone {r r' psi psi' p1 p1' dp dp' : ℝ} (hr : 0 < r)
    (hpsi : 0 < psi) (hp : 0 < p1) (hp' : p1 < 1) (hdp : 0 < dp) :
    (r < r' → quadAgencyCost r psi p1 dp < quadAgencyCost r' psi p1 dp) ∧
    (psi < psi' → quadAgencyCost r psi p1 dp < quadAgencyCost r psi' p1 dp) ∧
    (p1 * (1 - p1) / dp ^ 2 < p1' * (1 - p1') / dp' ^ 2 ↔
      quadAgencyCost r psi p1 dp < quadAgencyCost r psi p1' dp') := by
  have hq : 0 < p1 * (1 - p1) := mul_pos hp (sub_pos.2 hp')
  have e : ∀ a b p d : ℝ, quadAgencyCost a b p d = a * b ^ 2 / 2 * (p * (1 - p) / d ^ 2) := by
    intro a b p d; unfold quadAgencyCost
    rw [div_mul_div_comm]
  have hK : 0 < p1 * (1 - p1) / dp ^ 2 := by positivity
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · rw [e, e]
    have := mul_lt_mul_of_pos_right h (pow_pos hpsi 2)
    exact mul_lt_mul_of_pos_right (by linarith) hK
  · rw [e, e]
    have h2 : psi ^ 2 < psi' ^ 2 := pow_lt_pow_left₀ h hpsi.le two_ne_zero
    have := mul_lt_mul_of_pos_left h2 hr
    exact mul_lt_mul_of_pos_right (by linarith) hK
  · rw [e, e]
    exact (mul_lt_mul_iff_right₀ (by positivity)).symm

/-- **The index `η` as printed** (p. 162), `η = π₁ (1 - π₁) / Δπ`, does not order agency costs:
with `(π₀, π₁) = (1/4, 1/2)` it is larger than with `(1/100, 11/100)`, but the agency cost is
smaller, for all `r, ψ > 0`. -/
theorem claim_4_eta_printed_false {r psi : ℝ} (hr : 0 < r) (hpsi : 0 < psi) :
    (11 / 100 : ℝ) * (1 - 11 / 100) / (11 / 100 - 1 / 100) <
      (1 / 2 : ℝ) * (1 - 1 / 2) / (1 / 2 - 1 / 4) ∧
    quadAgencyCost r psi (1 / 2) (1 / 2 - 1 / 4) <
      quadAgencyCost r psi (11 / 100) (11 / 100 - 1 / 100) := by
  refine ⟨by norm_num, ?_⟩
  exact (claim_4_agency_cost_monotone (p1' := 11 / 100) (dp' := 11 / 100 - 1 / 100)
    (r' := r) (psi' := psi) hr hpsi (by norm_num) (by norm_num)
    (by norm_num)).2.2.1 (by norm_num)

/-- **The variance of measured performance** (p. 163) is `π₁ (1 - π₁) (Δq)²`; it is largest at
`π₁ = 1/2`, and only there when the outputs differ. With `Δπ` fixed the index of the agency cost is
largest at the same point; with `π₁` fixed it falls with `Δπ`. -/
theorem claim_4_variance (q : Pair) (hq : q.lo < q.hi) (p dp : ℝ) (hdp : 0 < dp) :
    (q.map fun x => x ^ 2).mean p - q.mean p ^ 2 = p * (1 - p) * (q.hi - q.lo) ^ 2 ∧
    p * (1 - p) * (q.hi - q.lo) ^ 2 ≤ 1 / 2 * (1 - 1 / 2) * (q.hi - q.lo) ^ 2 ∧
    (p * (1 - p) * (q.hi - q.lo) ^ 2 = 1 / 2 * (1 - 1 / 2) * (q.hi - q.lo) ^ 2 ↔ p = 1 / 2) ∧
    p * (1 - p) / dp ^ 2 ≤ 1 / 2 * (1 - 1 / 2) / dp ^ 2 ∧
    (0 < p → p < 1 → ∀ dp', dp < dp' → p * (1 - p) / dp' ^ 2 < p * (1 - p) / dp ^ 2) := by
  have h1 : p * (1 - p) ≤ 1 / 2 * (1 - 1 / 2) := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hD : 0 < (q.hi - q.lo) ^ 2 := pow_pos (sub_pos.2 hq) 2
  refine ⟨by simp only [Pair.mean, Pair.map]; ring, mul_le_mul_of_nonneg_right h1 hD.le,
    ⟨fun h => ?_, fun h => by rw [h]⟩, div_le_div_of_nonneg_right h1 (by positivity),
    fun h0 h2 dp' hdp' => ?_⟩
  · have h3 := mul_right_cancel₀ hD.ne' h
    have h4 : (p - 1 / 2) ^ 2 = 0 := by linear_combination -h3
    have := pow_eq_zero_iff two_ne_zero |>.1 h4
    linarith
  · exact div_lt_div_of_pos_left (mul_pos h0 (sub_pos.2 h2)) (pow_pos hdp 2)
      (pow_lt_pow_left₀ hdp' hdp.le two_ne_zero)

end Incentives.MoralHazard

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Finitely many outcomes: information structures, constraints and costs

Laffont and Martimort, Section 4.6 (p. 163) and Section 4.7.2 (p. 169). The verifiable outcome lies
in a finite set `ι`; its probabilities are `p1 i` with effort and `p0 i` without
(`InfoStructure`, the book's `π(e)`). Zero probabilities are allowed, as in Section 4.7.2;
Section 4.6 assumes `0 < p1 i`, which is stated where it is used.

* `InfoStructure.IncentiveFeasible` (4.44)-(4.45), `InfoStructure.LevelFeasible`,
  `InfoStructure.IsCostMin` (optimal among all incentive-feasible contracts), and
  `InfoStructure.implementationCost`, the book's `C^SB(π)`, an infimum that needs no existence.
* `Binary.toInfo`, `Binary.isCostMin_iff_info`: the two-outcome model of Section 4.2 as a case.
* `InfoStructure.effort_choice_iff`: inducing effort is worthwhile when `∑ Δπᵢ Sᵢ` covers the cost.
* `footnote_4_8`: with a shifting support the first-best cost is attained (Mirrlees).
-/

namespace Incentives.MoralHazard

/-- **An information structure** `π(e)` (p. 169; Section 4.6, p. 163): the probabilities of each
verifiable outcome without effort (`p0`) and with effort (`p1`). -/
@[ext]
structure InfoStructure (ι : Type*) [Fintype ι] where
  /-- The probabilities without effort (the book's `πᵢ₀`). -/
  p0 : ι → ℝ
  /-- The probabilities with effort (the book's `πᵢ₁`). -/
  p1 : ι → ℝ
  p0_nonneg : ∀ i, 0 ≤ p0 i
  p1_nonneg : ∀ i, 0 ≤ p1 i
  p0_sum : ∑ i, p0 i = 1
  p1_sum : ∑ i, p1 i = 1

namespace InfoStructure

variable {ι : Type*} [Fintype ι] (P : InfoStructure ι) (U : Utility) (U0 psi : ℝ)

/-- `Δπᵢ = πᵢ₁ - πᵢ₀` (p. 163). -/
def dp (i : ι) : ℝ := P.p1 i - P.p0 i

/-- The likelihood ratio `(πᵢ₁ - πᵢ₀) / πᵢ₁` (pp. 164-165). -/
noncomputable def lr (i : ι) : ℝ := (P.p1 i - P.p0 i) / P.p1 i

theorem dp_sum : ∑ i, P.dp i = 0 := by
  simp only [dp, Finset.sum_sub_distrib, P.p0_sum, P.p1_sum, sub_self]

theorem p1_mul_lr {i : ι} (h : 0 < P.p1 i) : P.p1 i * P.lr i = P.dp i :=
  mul_div_cancel₀ _ h.ne'

theorem sum_dp_mul (v : ι → ℝ) :
    ∑ i, P.dp i * v i = ∑ i, P.p1 i * v i - ∑ i, P.p0 i * v i := by
  simp only [dp, sub_mul, Finset.sum_sub_distrib]

theorem sum_p1_const (a : ℝ) : ∑ i, P.p1 i * a = a := by
  rw [← Finset.sum_mul, P.p1_sum, one_mul]

theorem sum_p0_const (a : ℝ) : ∑ i, P.p0 i * a = a := by
  rw [← Finset.sum_mul, P.p0_sum, one_mul]

theorem p1_le_one (i : ι) : P.p1 i ≤ 1 := by
  rw [← P.p1_sum]
  exact Finset.single_le_sum (fun j _ => P.p1_nonneg j) (Finset.mem_univ i)

/-- **The incentive and participation constraints (4.44)-(4.45)** (p. 166; (4.40)-(4.42) for a
risk-neutral agent with limited liability), with reservation utility `U0`. -/
def IncentiveFeasible (t : ι → ℝ) : Prop :=
  (∀ i, t i ∈ U.transfers) ∧ ∑ i, P.p0 i * U.u (t i) ≤ ∑ i, P.p1 i * U.u (t i) - psi ∧
    U0 ≤ ∑ i, P.p1 i * U.u (t i) - psi

/-- The same constraints on utility levels `uᵢ = u(tᵢ)` (p. 166). -/
def LevelFeasible (v : ι → ℝ) : Prop :=
  (∀ i, v i ∈ U.levels) ∧ ∑ i, P.p0 i * v i ≤ ∑ i, P.p1 i * v i - psi ∧
    U0 ≤ ∑ i, P.p1 i * v i - psi

/-- A contract inducing effort at least cost among **all** incentive-feasible contracts: the
solution of the program (P) of pp. 163 and 166. -/
def IsCostMin (t : ι → ℝ) : Prop :=
  P.IncentiveFeasible U U0 psi t ∧
    ∀ t', P.IncentiveFeasible U U0 psi t' → ∑ i, P.p1 i * t i ≤ ∑ i, P.p1 i * t' i

/-- The expected cost, with effort, of the utility levels `v`. -/
def levelCost (v : ι → ℝ) : ℝ := ∑ i, P.p1 i * U.h (v i)

/-- **The second-best cost `C^SB(π)`** (p. 170): the infimum of the expected payments of the
contracts that induce effort. -/
noncomputable def implementationCost : ℝ :=
  sInf {K | ∃ v, P.LevelFeasible U U0 psi v ∧ P.levelCost U v = K}

variable {P U U0 psi}

theorem IncentiveFeasible.levels {t : ι → ℝ} (h : P.IncentiveFeasible U U0 psi t) :
    P.LevelFeasible U U0 psi fun i => U.u (t i) := ⟨fun i => U.u_mem _ (h.1 i), h.2⟩

theorem levelCost_u {t : ι → ℝ} (h : ∀ i, t i ∈ U.transfers) :
    P.levelCost U (fun i => U.u (t i)) = ∑ i, P.p1 i * t i :=
  Finset.sum_congr rfl fun i _ => by rw [U.h_u _ (h i)]

theorem LevelFeasible.contract {v : ι → ℝ} (h : P.LevelFeasible U U0 psi v) :
    P.IncentiveFeasible U U0 psi fun i => U.h (v i) := by
  have e : ∀ i, U.u (U.h (v i)) = v i := fun i => U.u_h _ (h.1 i)
  refine ⟨fun i => U.h_mem _ (h.1 i), ?_, ?_⟩
  · simpa only [e] using h.2.1
  · simpa only [e] using h.2.2

/-- The change of variables of p. 166: a contract solves (P) exactly when its utility levels solve
the program with linear constraints and objective `∑ πᵢ₁ h(uᵢ)`. -/
theorem isCostMin_iff {t : ι → ℝ} (ht : ∀ i, t i ∈ U.transfers) :
    P.IsCostMin U U0 psi t ↔ P.LevelFeasible U U0 psi (fun i => U.u (t i)) ∧
      ∀ v, P.LevelFeasible U U0 psi v →
        P.levelCost U (fun i => U.u (t i)) ≤ P.levelCost U v := by
  rw [levelCost_u ht]
  constructor
  · exact fun h => ⟨h.1.levels, fun v hv => h.2 _ hv.contract⟩
  · refine fun h => ⟨⟨ht, h.1.2⟩, fun t' ht' => ?_⟩
    have := h.2 _ ht'.levels
    rwa [levelCost_u ht'.1] at this

/-- The utility levels `v` solve the program exactly when the transfers `h(vᵢ)` do. -/
theorem isCostMin_h_iff {v : ι → ℝ} (hv : ∀ i, v i ∈ U.levels) :
    P.IsCostMin U U0 psi (fun i => U.h (v i)) ↔ P.LevelFeasible U U0 psi v ∧
      ∀ w, P.LevelFeasible U U0 psi w → P.levelCost U v ≤ P.levelCost U w := by
  rw [isCostMin_iff fun i => U.h_mem _ (hv i)]
  have e : (fun i => U.u (U.h (v i))) = v := funext fun i => U.u_h _ (hv i)
  rw [e]

/-- **Jensen's inequality** for the outcome distribution with effort. -/
theorem jensen {v : ι → ℝ} (hv : ∀ i, v i ∈ U.levels) :
    ∑ i, P.p1 i * v i ∈ U.levels ∧ U.h (∑ i, P.p1 i * v i) ≤ P.levelCost U v := by
  have h1 := U.levels_convex.sum_mem (fun i _ => P.p1_nonneg i) P.p1_sum fun i _ => hv i
  have h2 := U.h_convex.map_sum_le (fun i _ => P.p1_nonneg i) P.p1_sum fun i _ => hv i
  simp only [smul_eq_mul] at h1 h2
  exact ⟨h1, h2⟩

/-- **Strict Jensen**: with every outcome possible, a cost equal to that of the certainty
equivalent forces a constant utility. -/
theorem jensen_eq (hU : U.RiskAverse) (hp : ∀ i, 0 < P.p1 i) {v : ι → ℝ}
    (hv : ∀ i, v i ∈ U.levels) (h : P.levelCost U v ≤ U.h (∑ i, P.p1 i * v i)) :
    ∀ i, v i = ∑ j, P.p1 j * v j := by
  have h1 := hU.map_sum_eq_iff (t := Finset.univ) (w := P.p1) (p := v)
    (fun i _ => hp i) P.p1_sum fun i _ => hv i
  simp only [smul_eq_mul] at h1
  have h2 := h1.1 (le_antisymm (jensen hv).2 h)
  exact fun i => h2 i (Finset.mem_univ i)

/-- The first-best cost `h(U₀ + ψ)` is a lower bound for every incentive-feasible contract. -/
theorem firstBest_le {v : ι → ℝ} (hv : P.LevelFeasible U U0 psi v)
    (hl : U0 + psi ∈ U.levels) : U.h (U0 + psi) ≤ P.levelCost U v := by
  obtain ⟨h1, h2⟩ := jensen (P := P) hv.1
  exact ((U.h_le_iff hl h1).2 (by linarith [hv.2.2])).trans h2

/-- The set of costs is bounded below, so `C^SB(π)` is a genuine infimum. -/
theorem costs_bddBelow (hl : U0 + psi ∈ U.levels) :
    BddBelow {K | ∃ v, P.LevelFeasible U U0 psi v ∧ P.levelCost U v = K} :=
  ⟨U.h (U0 + psi), by rintro K ⟨v, hv, rfl⟩; exact firstBest_le hv hl⟩

/-- When an optimal contract exists its expected payment is `C^SB(π)`. -/
theorem IsCostMin.cost_eq {t : ι → ℝ} (h : P.IsCostMin U U0 psi t) :
    P.implementationCost U U0 psi = ∑ i, P.p1 i * t i := by
  obtain ⟨h1, h2⟩ := (isCostMin_iff h.1.1).1 h
  have hle : IsLeast {K | ∃ v, P.LevelFeasible U U0 psi v ∧ P.levelCost U v = K}
      (∑ i, P.p1 i * t i) := by
    refine ⟨⟨_, h1, levelCost_u h.1.1⟩, ?_⟩
    rintro K ⟨v, hv, rfl⟩
    rw [← levelCost_u h.1.1]; exact h2 v hv
  exact hle.csInf_eq

/-- **When is effort worth inducing?** (pp. 161 and 165) With the constant payment `h(U₀)` when no
effort is wanted, the principal's payoff with effort is at least as high as without exactly when
the expected gain `∑ Δπᵢ Sᵢ` covers the extra cost. -/
theorem effort_choice_iff (S : ι → ℝ) (t : ι → ℝ) (t0 : ℝ) :
    ∑ i, P.p0 i * (S i - t0) ≤ ∑ i, P.p1 i * (S i - t i) ↔
      ∑ i, P.p1 i * t i - t0 ≤ ∑ i, P.dp i * S i := by
  rw [P.sum_dp_mul]
  simp only [mul_sub, Finset.sum_sub_distrib, P.sum_p0_const]
  constructor <;> intro h <;> linarith

/-- Without effort to induce, the constant payment `h(U₀)` is the cheapest that the agent accepts,
whatever the information system (footnote 14, p. 170), and it leads him to choose zero effort. -/
theorem footnote_4_14 (hpsi : 0 < psi) (hl : U0 ∈ U.levels) :
    (∑ i, P.p1 i * U.u (U.h U0) - psi < ∑ i, P.p0 i * U.u (U.h U0)) ∧
      ∑ i, P.p0 i * U.u (U.h U0) = U0 ∧
      ∀ t : ι → ℝ, (∀ i, t i ∈ U.transfers) → U0 ≤ ∑ i, P.p0 i * U.u (t i) →
        U.h U0 ≤ ∑ i, P.p0 i * t i := by
  rw [P.sum_p1_const, P.sum_p0_const, U.u_h _ hl]
  refine ⟨by linarith, rfl, fun t ht h => ?_⟩
  let Q : InfoStructure ι := ⟨P.p0, P.p0, P.p0_nonneg, P.p0_nonneg, P.p0_sum, P.p0_sum⟩
  obtain ⟨h1, h2⟩ := jensen (P := Q) (U := U) fun i => U.u_mem _ (ht i)
  rw [levelCost_u ht] at h2
  exact ((U.h_le_iff hl h1).2 h).trans h2

/-- **Footnote 8** (p. 163; Mirrlees). If some outcome is impossible with effort but possible
without, and utility is unbounded below, effort is induced at the first-best cost `h(U₀ + ψ)`:
full insurance, except for a severe punishment after that outcome. -/
theorem footnote_4_8 (hd : U.DeepPunishment) (hl : U0 + psi ∈ U.levels) {k : ι}
    (hk1 : P.p1 k = 0) (hk0 : 0 < P.p0 k) :
    ∃ t, P.IsCostMin U U0 psi t ∧ ∑ i, P.p1 i * t i = U.h (U0 + psi) ∧
      ∀ i, i ≠ k → t i = U.h (U0 + psi) := by
  classical
  obtain ⟨x, hx, hxle⟩ := hd (U0 + psi - psi / P.p0 k)
  let v : ι → ℝ := fun i => if i = k then x else U0 + psi
  have hv : ∀ i, v i ∈ U.levels := fun i => by
    by_cases h : i = k <;> simp [v, h, hx, hl]
  have hsum : ∀ (p f : ι → ℝ) (a : ℝ), (∀ i, i ≠ k → f i = a) →
      ∑ i, p i * f i = (∑ i, p i) * a + p k * (f k - a) := by
    intro p f a hf
    rw [Finset.sum_mul, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
      Finset.sum_eq_single k]
    · ring
    · intro i _ hi; rw [hf i hi, sub_self]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hvne : ∀ i, i ≠ k → v i = U0 + psi := fun i hi => by simp [v, hi]
  have e1 : ∑ i, P.p1 i * v i = U0 + psi := by
    rw [hsum _ _ _ hvne, P.p1_sum, hk1]; ring
  have e0 : ∑ i, P.p0 i * v i ≤ U0 := by
    rw [hsum _ _ _ hvne, P.p0_sum]
    have hvk : v k = x := by simp [v]
    have h2 : P.p0 k * (x - (U0 + psi)) ≤ P.p0 k * -(psi / P.p0 k) :=
      mul_le_mul_of_nonneg_left (by linarith) hk0.le
    rw [mul_neg, mul_div_cancel₀ _ hk0.ne'] at h2
    rw [hvk]; linarith
  have hf : P.LevelFeasible U U0 psi v := ⟨hv, by rw [e1]; linarith, by rw [e1]; linarith⟩
  have hcost : P.levelCost U v = U.h (U0 + psi) := by
    unfold levelCost
    rw [hsum P.p1 (fun i => U.h (v i)) (U.h (U0 + psi)) fun i hi => by rw [hvne i hi],
      P.p1_sum, hk1]; ring
  refine ⟨fun i => U.h (v i), (isCostMin_h_iff hv).2 ⟨hf, fun w hw => ?_⟩, hcost,
    fun i hi => congrArg U.h (hvne i hi)⟩
  rw [hcost]; exact firstBest_le hw hl

end InfoStructure

/-- The value of a `Pair` as a function of the outcome (`true` for the high output). -/
def Pair.toFun (x : Pair) (b : Bool) : ℝ := if b then x.hi else x.lo

namespace Binary

/-- The two-outcome technology of Section 4.2 as an information structure on two outcomes. -/
def toInfo (B : Binary) : InfoStructure Bool where
  p0 := fun b => if b then B.p0 else 1 - B.p0
  p1 := fun b => if b then B.p1 else 1 - B.p1
  p0_nonneg := by
    intro b; cases b
    · simpa using B.p0_lt_one.le
    · simpa using B.p0_nonneg
  p1_nonneg := by
    intro b; cases b
    · simpa using B.p1_lt_one.le
    · simpa using B.p1_pos.le
  p0_sum := by simp
  p1_sum := by simp

theorem toInfo_p1_pos (B : Binary) (b : Bool) : 0 < B.toInfo.p1 b := by
  cases b
  · simpa [toInfo] using B.p1_lt_one
  · simpa [toInfo] using B.p1_pos

theorem toInfo_sum1 (B : Binary) (x : Pair) : ∑ b, B.toInfo.p1 b * x.toFun b = x.mean B.p1 := by
  simp [toInfo, Pair.toFun, Pair.mean]

theorem toInfo_sum0 (B : Binary) (x : Pair) : ∑ b, B.toInfo.p0 b * x.toFun b = x.mean B.p0 := by
  simp [toInfo, Pair.toFun, Pair.mean]

/-- The constraints of the two models coincide. -/
theorem levelFeasible_iff_info {B : Binary} {U : Utility} {U0 : ℝ} {v : Pair} :
    B.LevelFeasible U U0 v ↔ B.toInfo.LevelFeasible U U0 B.psi v.toFun := by
  unfold LevelFeasible InfoStructure.LevelFeasible
  rw [B.toInfo_sum0, B.toInfo_sum1, Bool.forall_bool]
  exact and_congr_left fun _ => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem incentiveFeasible_iff_info {B : Binary} {U : Utility} {U0 : ℝ} {c : Pair} :
    B.IncentiveFeasible U U0 c ↔ B.toInfo.IncentiveFeasible U U0 B.psi c.toFun := by
  have e : (fun b => U.u (c.toFun b)) = (c.map U.u).toFun := by
    funext b; cases b <;> rfl
  have e1 := B.toInfo_sum1 (c.map U.u)
  have e0 := B.toInfo_sum0 (c.map U.u)
  rw [← e] at e0 e1
  unfold IncentiveFeasible InfoStructure.IncentiveFeasible IC PC
  rw [e0, e1, Bool.forall_bool]
  exact and_congr_left fun _ => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- The optimal contracts of the two models coincide. -/
theorem isCostMin_iff_info {B : Binary} {U : Utility} {U0 : ℝ} {c : Pair} :
    B.IsCostMin U U0 c ↔ B.toInfo.IsCostMin U U0 B.psi c.toFun := by
  unfold IsCostMin InfoStructure.IsCostMin
  rw [← incentiveFeasible_iff_info, B.toInfo_sum1]
  refine and_congr_right fun _ => ⟨fun h t' ht' => ?_, fun h c' hc' => ?_⟩
  · have e : t' = Pair.toFun ⟨t' true, t' false⟩ := by funext b; cases b <;> rfl
    rw [e] at ht' ⊢
    rw [B.toInfo_sum1]
    exact h _ (incentiveFeasible_iff_info.2 ht')
  · rw [← B.toInfo_sum1 c']
    exact h _ (incentiveFeasible_iff_info.1 hc')

/-- The likelihood ratios in the two-outcome model: `Δπ / π₁` and `-Δπ / (1 - π₁)`, as in
(4.28)-(4.29). -/
theorem toInfo_lr (B : Binary) :
    B.toInfo.lr true = B.dp / B.p1 ∧ B.toInfo.lr false = -(B.dp / (1 - B.p1)) := by
  constructor
  · simp [InfoStructure.lr, toInfo, dp]
  · simp only [InfoStructure.lr, toInfo, dp, Bool.false_eq_true, ite_false]; ring

end Binary

end Incentives.MoralHazard

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Many outcomes with limited liability

Laffont and Martimort, Section 4.6.1 (pp. 163-165) and Appendix 4.3 (p. 182). The agent is risk
neutral, transfers must be nonnegative and `n` outcomes are possible.

* `lln_participation`: participation is implied by the other constraints.
* `lln_isCostMin_iff`: **all** optimal contracts: positive payments only at outcomes with the
  highest likelihood ratio, and a binding incentive constraint. `lln_bang_bang` treats a unique such
  outcome; `equation_4_43` gives the multipliers.
* `MLRP` (**Definition 4.2**), `footnote_4_9`.
* `proposition_4_6`: under MLRP some optimal contract is nondecreasing, and every one is when the
  likelihood ratio has a unique maximum; `proposition_4_6_printed_false`: with ties an optimal
  contract can be non-monotone.
* `example_4_6_*`: the example of p. 165. Optimal payments at the two equally informative outputs
  need not be equal, and one optimal contract is monotone although MLRP fails.
-/

namespace Incentives.MoralHazard

namespace InfoStructure

variable {ι : Type*} [Fintype ι] {P : InfoStructure ι} {psi : ℝ}

/-- The constraints (4.40)-(4.42) (pp. 163-164). -/
theorem lln_feasible_iff {t : ι → ℝ} :
    P.IncentiveFeasible (limitedLiability 0) 0 psi t ↔
      0 ≤ ∑ i, P.p1 i * t i - psi ∧ psi ≤ ∑ i, P.dp i * t i ∧ ∀ i, 0 ≤ t i := by
  rw [P.sum_dp_mul]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h3, ?_, fun i => by simpa using (h1 i).2⟩
    change ∑ i, P.p0 i * t i ≤ ∑ i, P.p1 i * t i - psi at h2
    linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i => ⟨Set.mem_univ _, by simpa using h3 i⟩, ?_, h1⟩
    change ∑ i, P.p0 i * t i ≤ ∑ i, P.p1 i * t i - psi
    linarith

/-- **Participation (4.40) follows from (4.41) and (4.42)** (p. 164). -/
theorem lln_participation {t : ι → ℝ} (h1 : psi ≤ ∑ i, P.dp i * t i) (h2 : ∀ i, 0 ≤ t i) :
    0 ≤ ∑ i, P.p1 i * t i - psi := by
  rw [P.sum_dp_mul] at h1
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_nonneg (P.p0_nonneg i) (h2 i)
  linarith

/-- Effort can be induced only if it changes the distribution of outcomes; then some outcome has a
positive likelihood ratio. -/
theorem exists_dp_pos (h : P.p0 ≠ P.p1) : ∃ i, 0 < P.dp i := by
  by_contra hcon
  have h' : ∀ i, P.dp i ≤ 0 := fun i => not_lt.1 fun hi => hcon ⟨i, hi⟩
  have := (Finset.sum_eq_zero_iff_of_nonpos fun i _ => h' i).1 P.dp_sum
  apply h
  funext i
  have := this i (Finset.mem_univ i)
  unfold dp at this; linarith

/-- The likelihood ratio at `i` is positive exactly when effort makes `i` more likely. -/
theorem lr_pos_iff {i : ι} (h : 0 < P.p1 i) : 0 < P.lr i ↔ 0 < P.dp i := by
  rw [← P.p1_mul_lr h]; exact (mul_pos_iff_of_pos_left h).symm

/-- **All optimal contracts with limited liability** (p. 164 and Appendix 4.3, p. 182). Let every
outcome be possible with effort, let `j` have the highest likelihood ratio, and let it be positive.
A contract is optimal among all contracts satisfying (4.40)-(4.42) if and only if payments are
nonnegative, they are zero wherever the likelihood ratio is below the maximum, and the incentive
constraint binds. The least expected payment is `ψ` divided by the highest likelihood ratio. -/
theorem lln_isCostMin_iff (hp : ∀ i, 0 < P.p1 i) (hpsi : 0 < psi) {j : ι}
    (hj : ∀ i, P.lr i ≤ P.lr j) (hpos : 0 < P.dp j) (t : ι → ℝ) :
    (P.IsCostMin (limitedLiability 0) 0 psi t ↔
      (∀ i, 0 ≤ t i) ∧ (∀ i, P.lr i < P.lr j → t i = 0) ∧ ∑ i, P.dp i * t i = psi) ∧
    (P.IsCostMin (limitedLiability 0) 0 psi t → ∑ i, P.p1 i * t i = psi / P.lr j) := by
  classical
  have hM : 0 < P.lr j := (lr_pos_iff (hp j)).2 hpos
  set M := P.lr j with hMdef
  -- the weighted slack
  have key : ∀ s : ι → ℝ, M * ∑ i, P.p1 i * s i - ∑ i, P.dp i * s i =
      ∑ i, P.p1 i * (M - P.lr i) * s i := by
    intro s
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← P.p1_mul_lr (hp i)]; ring
  have hterm : ∀ s : ι → ℝ, (∀ i, 0 ≤ s i) → ∀ i, 0 ≤ P.p1 i * (M - P.lr i) * s i :=
    fun s hs i => mul_nonneg (mul_nonneg (hp i).le (sub_nonneg.2 (hj i))) (hs i)
  have lower : ∀ s : ι → ℝ, P.IncentiveFeasible (limitedLiability 0) 0 psi s →
      psi / M ≤ ∑ i, P.p1 i * s i := by
    intro s hs
    obtain ⟨-, h2, h3⟩ := lln_feasible_iff.1 hs
    rw [div_le_iff₀ hM]
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hterm s h3 i
    rw [← key] at this
    linarith
  -- the bang-bang contract attains the bound
  let b : ι → ℝ := fun i => if i = j then psi / P.dp j else 0
  have hb0 : ∀ i, 0 ≤ b i := fun i => by
    by_cases h : i = j <;> simp [b, h, (div_pos hpsi hpos).le]
  have hbic : ∑ i, P.dp i * b i = psi := by
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [b, hi])
      fun h => absurd (Finset.mem_univ j) h]
    simp only [b, ite_true]; exact mul_div_cancel₀ _ hpos.ne'
  have hbf : P.IncentiveFeasible (limitedLiability 0) 0 psi b :=
    lln_feasible_iff.2 ⟨lln_participation hbic.ge hb0, hbic.ge, hb0⟩
  have hbc : ∑ i, P.p1 i * b i = psi / M := by
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [b, hi])
      fun h => absurd (Finset.mem_univ j) h]
    simp only [b, ite_true]
    rw [hMdef, ← P.p1_mul_lr (hp j)]
    have := (hp j).ne'
    have := hM.ne'
    field_simp
  have cost : P.IsCostMin (limitedLiability 0) 0 psi t → ∑ i, P.p1 i * t i = psi / M :=
    fun h => le_antisymm (hbc ▸ h.2 b hbf) (lower t h.1)
  refine ⟨⟨fun h => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩, cost⟩
  · obtain ⟨-, h2, h3⟩ := lln_feasible_iff.1 h.1
    have hc := cost h
    have hs := key t
    rw [hc, mul_div_cancel₀ _ hM.ne'] at hs
    have hnn := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hterm t h3 i
    have hz : ∑ i, P.p1 i * (M - P.lr i) * t i = 0 := le_antisymm (by linarith) hnn
    refine ⟨h3, fun i hi => ?_, by linarith⟩
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm t h3 i).1 hz i (Finset.mem_univ i)
    exact (mul_eq_zero.1 this).resolve_left (mul_pos (hp i) (sub_pos.2 hi)).ne'
  · refine ⟨lln_feasible_iff.2 ⟨lln_participation h3.ge h1, h3.ge, h1⟩, fun s hs => ?_⟩
    refine le_trans (le_of_eq ?_) (lower s hs)
    have hz : ∑ i, P.p1 i * (M - P.lr i) * t i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases (hj i).lt_or_eq with hi | hi
      · rw [h2 i hi, mul_zero]
      · rw [hi, sub_self, mul_zero, zero_mul]
    have := key t
    rw [hz, h3] at this
    rw [eq_div_iff hM.ne']; linarith

/-- **Bang-bang payments** (p. 164). If one outcome `j` has the strictly highest likelihood ratio,
the unique optimal contract pays `ψ / (πⱼ₁ - πⱼ₀)` after `j` and nothing otherwise, and the
agent's rent is `πⱼ₀ ψ / (πⱼ₁ - πⱼ₀)`, positive when `πⱼ₀ > 0`. -/
theorem lln_bang_bang [DecidableEq ι] (hp : ∀ i, 0 < P.p1 i) (hpsi : 0 < psi) {j : ι}
    (hj : ∀ i, i ≠ j → P.lr i < P.lr j) (hpos : 0 < P.dp j) (t : ι → ℝ) :
    (P.IsCostMin (limitedLiability 0) 0 psi t ↔
      t = fun i => if i = j then psi / (P.p1 j - P.p0 j) else 0) ∧
    (P.IsCostMin (limitedLiability 0) 0 psi t →
      ∑ i, P.p1 i * t i - psi = P.p0 j * psi / (P.p1 j - P.p0 j)) := by
  have hj' : ∀ i, P.lr i ≤ P.lr j := fun i => by
    by_cases h : i = j
    · rw [h]
    · exact (hj i h).le
  obtain ⟨h1, h2⟩ := lln_isCostMin_iff hp hpsi hj' hpos t
  have hd : P.p1 j - P.p0 j ≠ 0 := hpos.ne'
  refine ⟨h1.trans ⟨fun ⟨_, a2, a3⟩ => ?_, fun h => ?_⟩, fun h => ?_⟩
  · have hz : ∀ i, i ≠ j → t i = 0 := fun i hi => a2 i (hj i hi)
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [hz i hi, mul_zero])
      fun h => absurd (Finset.mem_univ j) h] at a3
    funext i
    by_cases h : i = j
    · subst h
      simp only [ite_true]
      rw [eq_div_iff hd, mul_comm]; exact a3
    · simp only [h, ite_false]; exact hz i h
  · subst h
    refine ⟨fun i => ?_, fun i hi => ?_, ?_⟩
    · by_cases h : i = j
      · simp only [h, ite_true]; exact (div_pos hpsi hpos).le
      · simp only [h, ite_false, le_refl]
    · have : i ≠ j := fun h => by rw [h] at hi; exact lt_irrefl _ hi
      simp only [this, ite_false]
    · rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi])
        fun h => absurd (Finset.mem_univ j) h]
      simp only [ite_true]; exact mul_div_cancel₀ _ hd
  · rw [h2 h]
    unfold lr
    have := (hp j).ne'
    field_simp
    ring

/-- **The first-order conditions (4.43)** (p. 164): `λ = 1 / max ratio > 0` and
`ξᵢ = πᵢ₁ - λ Δπᵢ ≥ 0` satisfy `-πᵢ₁ + λ Δπᵢ + ξᵢ = 0` and `ξᵢ tᵢ = 0` at every optimal contract;
at an outcome with a positive payment `λ = πᵢ₁ / (πᵢ₁ - πᵢ₀)`. -/
theorem equation_4_43 (hp : ∀ i, 0 < P.p1 i) (hpsi : 0 < psi) {j : ι}
    (hj : ∀ i, P.lr i ≤ P.lr j) (hpos : 0 < P.dp j) {t : ι → ℝ}
    (ht : P.IsCostMin (limitedLiability 0) 0 psi t) :
    ∃ (lam : ℝ) (xi : ι → ℝ), 0 < lam ∧ (∀ i, 0 ≤ xi i) ∧
      (∀ i, -P.p1 i + lam * P.dp i + xi i = 0) ∧ (∀ i, xi i * t i = 0) ∧
      ∀ i, 0 < t i → lam = P.p1 i / (P.p1 i - P.p0 i) := by
  have hM : 0 < P.lr j := (lr_pos_iff (hp j)).2 hpos
  obtain ⟨-, h2, -⟩ := (lln_isCostMin_iff hp hpsi hj hpos t).1.1 ht
  have hx : ∀ i, P.p1 i - 1 / P.lr j * P.dp i = P.p1 i * (P.lr j - P.lr i) / P.lr j := by
    intro i
    rw [← P.p1_mul_lr (hp i)]
    field_simp
  refine ⟨1 / P.lr j, fun i => P.p1 i - 1 / P.lr j * P.dp i, one_div_pos.2 hM, fun i => ?_,
    fun i => by ring, fun i => ?_, fun i hi => ?_⟩
  · simp only; rw [hx]
    exact div_nonneg (mul_nonneg (hp i).le (sub_nonneg.2 (hj i))) hM.le
  · simp only
    rcases (hj i).lt_or_eq with h | h
    · rw [h2 i h, mul_zero]
    · rw [hx, h, sub_self, mul_zero, zero_div, zero_mul]
  · have h : P.lr i = P.lr j := by
      rcases (hj i).lt_or_eq with h | h
      · exact absurd (h2 i h) hi.ne'
      · exact h
    rw [← h]; unfold lr; rw [one_div_div]

/-- **Definition 4.2** (Laffont-Martimort, p. 165), the monotone likelihood ratio property:
`(πᵢ₁ - πᵢ₀) / πᵢ₁` is nondecreasing in `i`. -/
def MLRP {κ : Type*} [Fintype κ] [Preorder κ] (Q : InfoStructure κ) : Prop := Monotone Q.lr

/-- **Proposition 4.6** (Laffont-Martimort, p. 165; proof in Appendix 4.3, p. 182), made precise.
Outcomes are ordered, `q₁ < ... < qₙ`, all possible with effort, and effort changes their
distribution. Under MLRP:

(i) there is an optimal contract with nondecreasing payments; it pays only on the set `J` of
outcomes with the highest likelihood ratio, and there its payments are positive and strictly
increasing;

(ii) if the highest outcome alone has the highest likelihood ratio, the optimal contract is unique,
it pays `ψ / (πₙ₁ - πₙ₀)` at the top and nothing below, and is nondecreasing. -/
theorem proposition_4_6 {n : ℕ} {Q : InfoStructure (Fin (n + 1))} (hp : ∀ i, 0 < Q.p1 i)
    (hpsi : 0 < psi) (hne : Q.p0 ≠ Q.p1) (hmlr : Q.MLRP) :
    (∃ t, Q.IsCostMin (limitedLiability 0) 0 psi t ∧ Monotone t ∧
      (∀ i, 0 < t i ↔ Q.lr i = Q.lr (Fin.last n)) ∧
      StrictMonoOn t {i | Q.lr i = Q.lr (Fin.last n)}) ∧
    ((∀ i, i ≠ Fin.last n → Q.lr i < Q.lr (Fin.last n)) →
      ∀ t, Q.IsCostMin (limitedLiability 0) 0 psi t →
        (t = fun i => if i = Fin.last n then
          psi / (Q.p1 (Fin.last n) - Q.p0 (Fin.last n)) else 0) ∧ Monotone t) := by
  classical
  have hj : ∀ i, Q.lr i ≤ Q.lr (Fin.last n) := fun i => hmlr (Fin.le_last i)
  have hpos : 0 < Q.dp (Fin.last n) := by
    obtain ⟨i, hi⟩ := exists_dp_pos hne
    rw [← lr_pos_iff (hp _)] at hi ⊢
    exact hi.trans_le (hj i)
  have hMpos := (lr_pos_iff (hp _)).2 hpos
  constructor
  · let g : Fin (n + 1) → ℝ := fun i =>
      if Q.lr i = Q.lr (Fin.last n) then ((i : ℕ) : ℝ) + 1 else 0
    have hg0 : ∀ i, 0 ≤ g i := fun i => by
      by_cases h : Q.lr i = Q.lr (Fin.last n)
      · simp only [g, h, ite_true]; positivity
      · simp only [g, h, ite_false, le_refl]
    have hgl : 0 < Q.dp (Fin.last n) * g (Fin.last n) := by
      refine mul_pos hpos ?_
      simp only [g, ite_true]; positivity
    have hterm : ∀ i ∈ Finset.univ, 0 ≤ Q.dp i * g i := fun i _ => by
      by_cases h : Q.lr i = Q.lr (Fin.last n)
      · refine mul_nonneg ((lr_pos_iff (hp i)).1 ?_).le (hg0 i)
        rw [h]; exact hMpos
      · simp only [g, h, ite_false, mul_zero, le_refl]
    have hsum : 0 < ∑ i, Q.dp i * g i :=
      Finset.sum_pos' hterm ⟨_, Finset.mem_univ (Fin.last n), hgl⟩
    set K := psi / ∑ i, Q.dp i * g i with hK
    have hK0 : 0 < K := div_pos hpsi hsum
    refine ⟨fun i => K * g i, (lln_isCostMin_iff hp hpsi hj hpos _).1.2
      ⟨fun i => mul_nonneg hK0.le (hg0 i), fun i hi => ?_, ?_⟩, fun a b hab => ?_, fun i => ?_,
      fun a ha b hb hab => ?_⟩
    · simp only [g, hi.ne, ite_false, mul_zero]
    · have : ∀ i, Q.dp i * (K * g i) = K * (Q.dp i * g i) := fun i => by ring
      simp only [this]
      rw [← Finset.mul_sum, hK, div_mul_cancel₀ _ hsum.ne']
    · refine mul_le_mul_of_nonneg_left ?_ hK0.le
      by_cases h : Q.lr a = Q.lr (Fin.last n)
      · have h' : Q.lr b = Q.lr (Fin.last n) := le_antisymm (hj b) (h ▸ hmlr hab)
        simp only [g, h, h', ite_true]
        have : ((a : ℕ) : ℝ) ≤ ((b : ℕ) : ℝ) := Nat.cast_le.2 hab
        linarith
      · have : g a = 0 := by simp only [g, h, ite_false]
        rw [this]; exact hg0 b
    · constructor
      · intro h
        by_contra hcon
        simp only [g, hcon, ite_false, mul_zero, lt_irrefl] at h
      · intro h
        refine mul_pos hK0 ?_
        simp only [g, h, ite_true]; positivity
    · refine mul_lt_mul_of_pos_left ?_ hK0
      have ha' : Q.lr a = Q.lr (Fin.last n) := ha
      have hb' : Q.lr b = Q.lr (Fin.last n) := hb
      simp only [g, ha', hb', ite_true]
      have : ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) := Nat.cast_lt.2 hab
      linarith
  · intro hlt t ht
    have h := (lln_bang_bang hp hpsi hlt hpos t).1.1 ht
    refine ⟨h, fun a b hab => ?_⟩
    have hv : 0 ≤ psi / (Q.p1 (Fin.last n) - Q.p0 (Fin.last n)) := (div_pos hpsi hpos).le
    rw [h]; simp only
    by_cases ha : a = Fin.last n
    · have hb : b = Fin.last n := Fin.last_le_iff.1 (ha ▸ hab)
      rw [ha, hb]
    · by_cases hb : b = Fin.last n
      · simp only [ha, hb, ite_true, ite_false]; exact hv
      · simp only [ha, hb, ite_false, le_refl]

/-- **Footnote 9** (p. 165): with two outcomes MLRP is the assumption `π₁ ≥ π₀` of Section 4.2
(there with strict inequality). -/
theorem footnote_4_9 {Q : InfoStructure (Fin 2)} (hp : ∀ i, 0 < Q.p1 i) :
    Q.MLRP ↔ Q.p0 1 ≤ Q.p1 1 := by
  have h0 := Q.p0_sum
  have h1 := Q.p1_sum
  rw [Fin.sum_univ_two] at h0 h1
  have key : Q.lr 0 ≤ Q.lr 1 ↔ Q.p0 1 ≤ Q.p1 1 := by
    unfold lr
    rw [div_le_div_iff₀ (hp 0) (hp 1)]
    have e0 : Q.p1 0 = 1 - Q.p1 1 := by linarith
    have e1 : Q.p0 0 = 1 - Q.p0 1 := by linarith
    rw [e0, e1]
    constructor <;> intro h <;> nlinarith
  rw [← key]
  constructor
  · exact fun h => h (Fin.zero_le 1)
  · intro h a b hab
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · exact h
    · exact absurd hab (by decide)
    · exact le_rfl

/-- An information structure with three outcomes satisfying MLRP with a tie at the top:
`π(1) = (1/3, 1/3, 1/3)`, `π(0) = (1/2, 1/4, 1/4)`. -/
noncomputable def tieExample : InfoStructure (Fin 3) where
  p0 := ![1 / 2, 1 / 4, 1 / 4]
  p1 := ![1 / 3, 1 / 3, 1 / 3]
  p0_nonneg := by intro i; fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  p1_nonneg := by intro i; fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  p0_sum := by rw [Fin.sum_univ_three]; norm_num
  p1_sum := by rw [Fin.sum_univ_three]; norm_num

/-- **Proposition 4.6 as printed is false when the highest likelihood ratio is shared** (p. 165;
Appendix 4.3 concedes the indifference). In `tieExample` MLRP holds, and paying `12 ψ` after the
middle output and nothing after the highest one is optimal. -/
theorem proposition_4_6_printed_false (hpsi : 0 < psi) :
    tieExample.MLRP ∧ (∀ i, 0 < tieExample.p1 i) ∧
      tieExample.IsCostMin (limitedLiability 0) 0 psi ![0, 12 * psi, 0] ∧
      ¬ Monotone ![0, 12 * psi, 0] := by
  have hp : ∀ i, 0 < tieExample.p1 i := by
    intro i; fin_cases i <;> norm_num [tieExample]
  have l0 : tieExample.lr 0 = -1 / 2 := by norm_num [lr, tieExample]
  have l1 : tieExample.lr 1 = 1 / 4 := by norm_num [lr, tieExample]
  have l2 : tieExample.lr 2 = 1 / 4 := by norm_num [lr, tieExample]
  refine ⟨fun a b hab => ?_, hp, ?_, fun h => ?_⟩
  · fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, l0, l1, l2]; norm_num)
  · refine (lln_isCostMin_iff (j := 1) hp hpsi (fun i => ?_) ?_ _).1.2
      ⟨fun i => ?_, fun i => ?_, ?_⟩
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, l0, l1, l2] <;> norm_num
    · norm_num [dp, tieExample]
    · fin_cases i
      · simp
      · simp; linarith
      · simp
    · fin_cases i <;> simp [l1, l2]
    · rw [Fin.sum_univ_three]
      simp [dp, tieExample]; ring
  · have := h (show (1 : Fin 3) ≤ 2 by decide)
    simp at this; linarith

/-- The example of p. 165: `π(0) = (1/6, 2/3, 1/6)` and `π(1) = (1/3, 1/3, 1/3)`. -/
noncomputable def nonMonotoneExample : InfoStructure (Fin 3) where
  p0 := ![1 / 6, 2 / 3, 1 / 6]
  p1 := ![1 / 3, 1 / 3, 1 / 3]
  p0_nonneg := by intro i; fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  p1_nonneg := by intro i; fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  p0_sum := by rw [Fin.sum_univ_three]; norm_num
  p1_sum := by rw [Fin.sum_univ_three]; norm_num

theorem nonMonotoneExample_p1_pos (i : Fin 3) : 0 < nonMonotoneExample.p1 i := by
  fin_cases i <;> norm_num [nonMonotoneExample]

/-- The likelihood ratios of the example (p. 165) are `1/2, -1, 1/2`, so MLRP fails. -/
theorem example_4_6_not_mlrp :
    nonMonotoneExample.lr 0 = 1 / 2 ∧ nonMonotoneExample.lr 1 = -1 ∧
      nonMonotoneExample.lr 2 = 1 / 2 ∧ ¬ nonMonotoneExample.MLRP := by
  have l0 : nonMonotoneExample.lr 0 = 1 / 2 := by norm_num [lr, nonMonotoneExample]
  have l1 : nonMonotoneExample.lr 1 = -1 := by norm_num [lr, nonMonotoneExample]
  have l2 : nonMonotoneExample.lr 2 = 1 / 2 := by norm_num [lr, nonMonotoneExample]
  refine ⟨l0, l1, l2, fun h => ?_⟩
  have := h (show (0 : Fin 3) ≤ 1 by decide)
  rw [l0, l1] at this; norm_num at this

/-- **All optimal contracts of the example** (p. 165): nothing after the middle output, and
nonnegative payments after the other two outputs that add up to `6 ψ`. Effort is worth inducing
when `(S₁ + S₃) / 6 - S₂ / 3 ≥ 2 ψ`, in particular when `S₃` is large. -/
theorem example_4_6_optimal (hpsi : 0 < psi) (t S : Fin 3 → ℝ) :
    (nonMonotoneExample.IsCostMin (limitedLiability 0) 0 psi t ↔
      0 ≤ t 0 ∧ t 1 = 0 ∧ 0 ≤ t 2 ∧ t 0 + t 2 = 6 * psi) ∧
    (nonMonotoneExample.IsCostMin (limitedLiability 0) 0 psi t →
      (∑ i, nonMonotoneExample.p0 i * (S i - 0) ≤ ∑ i, nonMonotoneExample.p1 i * (S i - t i) ↔
        2 * psi ≤ (S 0 + S 2) / 6 - S 1 / 3)) := by
  obtain ⟨l0, l1, l2, -⟩ := example_4_6_not_mlrp
  have h := lln_isCostMin_iff (P := nonMonotoneExample) (j := 0) nonMonotoneExample_p1_pos hpsi
    (fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, l0, l1, l2] <;>
        norm_num)
    (by norm_num [dp, nonMonotoneExample]) t
  have hd : ∀ x : Fin 3 → ℝ, ∑ i, nonMonotoneExample.dp i * x i =
      (x 0 + x 2) / 6 - x 1 / 3 := by
    intro x
    rw [Fin.sum_univ_three]
    simp [dp, nonMonotoneExample]; ring
  constructor
  · rw [h.1, hd]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 := h2 1 (by rw [l0, l1]; norm_num)
      exact ⟨h1 0, h4, h1 2, by rw [h4] at h3; linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨fun i => ?_, fun i hi => ?_, by rw [h2]; linarith⟩
      · fin_cases i
        · exact h1
        · exact h2.ge
        · exact h3
      · fin_cases i
        · exact absurd hi (lt_irrefl _)
        · exact h2
        · exact absurd hi (by
            simp only [Fin.reduceFinMk, l0, l2]; norm_num)
  · intro ht
    rw [effort_choice_iff, h.2 ht, hd, l0, sub_zero, show psi / (1 / 2) = 2 * psi by ring]

/-- **"The agent must receive the same transfer in both states"** (p. 165) does not follow with a
risk-neutral agent: paying `6 ψ` after the highest output only is optimal too, and this contract is
nondecreasing although MLRP fails. (With a risk-averse agent the claim is true:
`InfoStructure.example_4_6_risk_averse`.) -/
theorem example_4_6_printed_false (hpsi : 0 < psi) :
    nonMonotoneExample.IsCostMin (limitedLiability 0) 0 psi ![0, 0, 6 * psi] ∧
      (![0, 0, 6 * psi] : Fin 3 → ℝ) 0 ≠ (![0, 0, 6 * psi] : Fin 3 → ℝ) 2 ∧
      Monotone ![0, 0, 6 * psi] := by
  refine ⟨(example_4_6_optimal hpsi _ 0).1.2 (by simp; linarith), by simp; linarith,
    fun a b hab => ?_⟩
  fin_cases a <;> fin_cases b <;> first
    | exact absurd hab (by decide)
    | (simp; try linarith)

end InfoStructure

end Incentives.MoralHazard

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Many outcomes with a risk-averse agent

Laffont and Martimort, Section 4.6.2 (pp. 165-166). The agent is strictly risk averse and every
outcome is possible with effort.

* `exists_isCostMin`, `isCostMin_unique`: the optimal contract exists (closed sublevels of the
  inverse utility suffice) and is unique.
* `ic_binds`, `pc_binds`: both constraints bind, proved without multipliers.
* `equation_4_46_4_48`: at an interior optimum the first-order conditions (4.46) hold with
  `μ = E[1/u'(t)] > 0`, `λ ψ = cov(u(t), 1/u'(t)) > 0`; `kt_sufficient` and `kt_iff`: the
  Kuhn-Tucker conditions characterize the optimum; `claim_4_kuhn_tucker`: two outcomes (p. 159).
* `claim_4_payment_order`, `claim_4_monotone_iff_mlrp`: payments follow the likelihood ratio, and
  are monotone if and only if MLRP holds.
* `section_4_6_2`: the summary for utilities such as `logUtility`; `example_4_6_risk_averse`.
-/

namespace Incentives.MoralHazard

/-- A linear functional that vanishes wherever two others do is a combination of the two. -/
theorem exists_multipliers {V : Type*} [AddCommGroup V] [Module ℝ V] (k f g : V →ₗ[ℝ] ℝ)
    (h : ∀ z, f z = 0 → g z = 0 → k z = 0) : ∃ a b : ℝ, ∀ z, k z = a * f z + b * g z := by
  have h1 : k ∈ Submodule.span ℝ (Set.range ![f, g]) := by
    refine mem_span_of_iInf_ker_le_ker fun z hz => ?_
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hz
    exact h z (hz 0) (hz 1)
  have h2 : Set.range ![f, g] = {f, g} := by simp [Matrix.range_cons, Set.pair_comm]
  rw [h2, Submodule.mem_span_pair] at h1
  obtain ⟨a, b, hab⟩ := h1
  exact ⟨a, b, fun z => by rw [← hab]; simp⟩

/-- A strictly convex increasing function lies above two lines of different positive slopes; hence
high utility levels are increasingly expensive. -/
theorem Utility.RiskAverse.two_slopes {U : Utility} (hU : U.RiskAverse) {a b : ℝ}
    (ha : a ∈ U.levels) (hb : b ∈ U.levels) (hab : a < b) :
    ∃ k1 k2 c : ℝ, 0 < k1 ∧ k1 < k2 ∧
      ∀ x ∈ U.levels, k1 * x - c ≤ U.h x ∧ k2 * x - c ≤ U.h x := by
  set m := (a + b) / 2 with hmdef
  have ham : a < m := by rw [hmdef]; linarith
  have hmb : m < b := by rw [hmdef]; linarith
  have hm := U.mem_of_between ha hb ham.le hmb.le
  have h1 : U.h a < U.h m := (U.h_lt_iff ha hm).2 ham
  have h2 : U.h m < U.h b := (U.h_lt_iff hm hb).2 hmb
  have bound : ∀ p q : ℝ, p ∈ U.levels → q ∈ U.levels → p < q → ∀ x ∈ U.levels,
      U.h p + (U.h q - U.h p) / (q - p) * (x - p) - (U.h q - U.h p) ≤ U.h x := by
    intro p q hp hq hpq x hx
    have hd := sub_pos.2 hpq
    have hh := (U.h_lt_iff hp hq).2 hpq
    by_cases hout : x ≤ p ∨ q ≤ x
    · linarith [chord_le U.h_convex hp hq hpq hx hout]
    · push Not at hout
      have e1 : U.h p < U.h x := (U.h_lt_iff hp hx).2 hout.1
      have e2 : (U.h q - U.h p) / (q - p) * (x - p) ≤ U.h q - U.h p := by
        calc (U.h q - U.h p) / (q - p) * (x - p) ≤ (U.h q - U.h p) / (q - p) * (q - p) :=
              mul_le_mul_of_nonneg_left (by linarith) (div_pos (sub_pos.2 hh) hd).le
          _ = _ := div_mul_cancel₀ _ hd.ne'
      linarith
  set k1 := (U.h m - U.h a) / (m - a)
  set k2 := (U.h b - U.h m) / (b - m)
  refine ⟨k1, k2, max (k1 * a - U.h a + (U.h m - U.h a)) (k2 * m - U.h m + (U.h b - U.h m)),
    div_pos (sub_pos.2 h1) (sub_pos.2 ham), hU.slope_strict_mono_adjacent ha hb ham hmb,
    fun x hx => ⟨?_, ?_⟩⟩
  · have e1 := bound a m ha hm ham x hx
    have e2 := le_max_left (k1 * a - U.h a + (U.h m - U.h a))
      (k2 * m - U.h m + (U.h b - U.h m))
    linarith
  · have e1 := bound m b hm hb hmb x hx
    have e2 := le_max_right (k1 * a - U.h a + (U.h m - U.h a))
      (k2 * m - U.h m + (U.h b - U.h m))
    linarith

namespace InfoStructure

variable {ι : Type*} [Fintype ι] {P : InfoStructure ι} {U : Utility} {U0 psi : ℝ}

/-- An optimal profile of utility levels: feasible, and cheapest among **all** feasible profiles. -/
def IsLevelMin (P : InfoStructure ι) (U : Utility) (U0 psi : ℝ) (v : ι → ℝ) : Prop :=
  P.LevelFeasible U U0 psi v ∧ ∀ w, P.LevelFeasible U U0 psi w → P.levelCost U v ≤ P.levelCost U w

theorem isCostMin_iff_levelMin {t : ι → ℝ} (ht : ∀ i, t i ∈ U.transfers) :
    P.IsCostMin U U0 psi t ↔ P.IsLevelMin U U0 psi fun i => U.u (t i) := isCostMin_iff ht

theorem isLevelMin_iff {v : ι → ℝ} (hv : ∀ i, v i ∈ U.levels) :
    P.IsCostMin U U0 psi (fun i => U.h (v i)) ↔ P.IsLevelMin U U0 psi v := isCostMin_h_iff hv

/-- Mixtures of feasible profiles are feasible: the constraints are linear in utility levels
(p. 159). -/
theorem LevelFeasible.mix {v w : ι → ℝ} (hv : P.LevelFeasible U U0 psi v)
    (hw : P.LevelFeasible U U0 psi w) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    P.LevelFeasible U U0 psi fun i => a * v i + b * w i := by
  have e : ∀ p : ι → ℝ, ∑ i, p i * (a * v i + b * w i) =
      a * ∑ i, p i * v i + b * ∑ i, p i * w i := by
    intro p
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hb' : b = 1 - a := by linarith
  refine ⟨fun i => U.levels_convex (hv.1 i) (hw.1 i) ha hb hab, ?_, ?_⟩
  · rw [e, e]
    have h1 := mul_le_mul_of_nonneg_left hv.2.1 ha
    have h2 := mul_le_mul_of_nonneg_left hw.2.1 hb
    have : a * psi + b * psi = psi := by rw [← add_mul, hab, one_mul]
    linarith
  · rw [e]
    have h1 := mul_le_mul_of_nonneg_left hv.2.2 ha
    have h2 := mul_le_mul_of_nonneg_left hw.2.2 hb
    have h3 : a * psi + b * psi = psi := by rw [← add_mul, hab, one_mul]
    have h4 : a * U0 + b * U0 = U0 := by rw [← add_mul, hab, one_mul]
    linarith

/-- **The optimal contract of a strictly risk-averse agent is unique** (in utility levels): the
objective of the transformed program is strictly convex (pp. 159 and 166). -/
theorem isLevelMin_unique (hU : U.RiskAverse) (hp : ∀ i, 0 < P.p1 i) {v w : ι → ℝ}
    (hv : P.IsLevelMin U U0 psi v) (hw : P.IsLevelMin U U0 psi w) : v = w := by
  by_contra hne
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
  have hf := hv.1.mix hw.1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have h1 := hv.2 _ hf
  have h2 := hw.2 _ hv.1
  have hlt : P.levelCost U (fun i => 1 / 2 * v i + 1 / 2 * w i) <
      ∑ i, P.p1 i * (1 / 2 * U.h (v i) + 1 / 2 * U.h (w i)) := by
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
    · exact mul_le_mul_of_nonneg_left (U.h_convex.2 (hv.1.1 i) (hw.1.1 i)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) (hp i).le
    · exact mul_lt_mul_of_pos_left (hU.2 (hv.1.1 k) (hw.1.1 k) hk
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)) (hp k)
  have e : ∑ i, P.p1 i * (1 / 2 * U.h (v i) + 1 / 2 * U.h (w i)) =
      1 / 2 * P.levelCost U v + 1 / 2 * P.levelCost U w := by
    unfold levelCost
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e] at hlt
  linarith

/-- **Uniqueness of the optimal contract**, in transfers. -/
theorem isCostMin_unique (hU : U.RiskAverse) (hp : ∀ i, 0 < P.p1 i) {s t : ι → ℝ}
    (hs : P.IsCostMin U U0 psi s) (ht : P.IsCostMin U U0 psi t) : s = t := by
  have h := isLevelMin_unique hU hp ((isCostMin_iff_levelMin hs.1.1).1 hs)
    ((isCostMin_iff_levelMin ht.1.1).1 ht)
  funext i
  rw [← U.h_u _ (hs.1.1 i), ← U.h_u _ (ht.1.1 i)]
  exact congrArg U.h (congrFun h i)

/-- A profile that induces effort is not constant (p. 166: "a constant wage does not satisfy the
incentive constraint"). -/
theorem LevelFeasible.not_const (hpsi : 0 < psi) {v : ι → ℝ} (hv : P.LevelFeasible U U0 psi v)
    (a : ℝ) : ∃ i, v i ≠ a := by
  by_contra hcon
  push Not at hcon
  have h := hv.2.1
  simp only [hcon, P.sum_p0_const, P.sum_p1_const] at h
  linarith

/-- **The incentive constraint binds** at the optimum (p. 166), with no assumption on
differentiability or on the range of `u`: otherwise a little more insurance would be cheaper. -/
theorem ic_binds (hU : U.RiskAverse) (hp : ∀ i, 0 < P.p1 i) (hpsi : 0 < psi) {v : ι → ℝ}
    (hv : P.IsLevelMin U U0 psi v) : ∑ i, P.dp i * v i = psi := by
  have hge : psi ≤ ∑ i, P.dp i * v i := by rw [P.sum_dp_mul]; linarith [hv.1.2.1]
  by_contra hne
  have hgt : psi < ∑ i, P.dp i * v i := lt_of_le_of_ne hge (Ne.symm hne)
  set D := ∑ i, P.dp i * v i with hD
  have hD0 : 0 < D := hpsi.trans hgt
  set m := ∑ i, P.p1 i * v i with hm
  obtain ⟨hmL, -⟩ := jensen (P := P) hv.1.1
  -- mix `v` with the constant `m`
  set a := psi / D with ha
  have ha0 : 0 < a := div_pos hpsi hD0
  have ha1 : a < 1 := (div_lt_one hD0).2 hgt
  have e : ∀ q : ι → ℝ, ∑ i, q i = 1 →
      ∑ i, q i * (a * v i + (1 - a) * m) = a * ∑ i, q i * v i + (1 - a) * m := by
    intro q hq
    have : ∀ i, q i * (a * v i + (1 - a) * m) = a * (q i * v i) + q i * ((1 - a) * m) :=
      fun i => by ring
    simp only [this]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hq, one_mul]
  have haD : a * D = psi := div_mul_cancel₀ _ hD0.ne'
  have hDe : D = m - ∑ i, P.p0 i * v i := by rw [hD, P.sum_dp_mul]
  have hf : P.LevelFeasible U U0 psi fun i => a * v i + (1 - a) * m := by
    refine ⟨fun i => U.levels_convex (hv.1.1 i) hmL ha0.le (sub_pos.2 ha1).le (by ring), ?_, ?_⟩
    · rw [e _ P.p0_sum, e _ P.p1_sum, ← hm]
      rw [hDe] at haD; linarith
    · rw [e _ P.p1_sum, ← hm]
      linarith [hv.1.2.2]
  obtain ⟨k, hk⟩ := hv.1.not_const hpsi m
  have hcost : P.levelCost U (fun i => a * v i + (1 - a) * m) <
      a * P.levelCost U v + (1 - a) * U.h m := by
    have : a * P.levelCost U v + (1 - a) * U.h m =
        ∑ i, P.p1 i * (a * U.h (v i) + (1 - a) * U.h m) := by
      have : ∀ i, P.p1 i * (a * U.h (v i) + (1 - a) * U.h m) =
          a * (P.p1 i * U.h (v i)) + P.p1 i * ((1 - a) * U.h m) := fun i => by ring
      simp only [this]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, P.p1_sum, one_mul]; rfl
    rw [this]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
    · exact mul_le_mul_of_nonneg_left (U.h_convex.2 (hv.1.1 i) hmL ha0.le
        (sub_pos.2 ha1).le (by ring)) (hp i).le
    · exact mul_lt_mul_of_pos_left (hU.2 (hv.1.1 k) hmL hk ha0 (sub_pos.2 ha1) (by ring)) (hp k)
  have h1 := hv.2 _ hf
  have h2 := mul_le_mul_of_nonneg_left (jensen (P := P) hv.1.1).2 (sub_pos.2 ha1).le
  rw [← hm] at h2
  linarith

/-- **The participation constraint binds** (pp. 160 and 166) if every utility level of the contract
can be lowered a little; otherwise see `Binary.proposition_4_4_bounded_utility`. -/
theorem pc_binds [Nonempty ι] (hp : ∀ i, 0 < P.p1 i) {v : ι → ℝ}
    (hv : P.IsLevelMin U U0 psi v) (hlow : ∀ i, ∃ w ∈ U.levels, w < v i) :
    ∑ i, P.p1 i * v i = U0 + psi := by
  by_contra hne
  have hgt : 0 < ∑ i, P.p1 i * v i - psi - U0 := by
    refine lt_of_le_of_ne (by linarith [hv.1.2.2]) fun h => hne (by linarith)
  choose w hw hwv using hlow
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun i => v i - w i)
    Finset.univ_nonempty
  set ε := min (v k - w k) (∑ i, P.p1 i * v i - psi - U0) with hε
  have hε0 : 0 < ε := lt_min (sub_pos.2 (hwv k)) hgt
  have hε1 : ∀ i, w i ≤ v i - ε := fun i => by
    have := hk i (Finset.mem_univ i)
    linarith [min_le_left (v k - w k) (∑ i, P.p1 i * v i - psi - U0)]
  have hmem : ∀ i, v i - ε ∈ U.levels := fun i =>
    U.mem_of_between (hw i) (hv.1.1 i) (hε1 i) (by linarith)
  have hf : P.LevelFeasible U U0 psi fun i => v i - ε := by
    refine ⟨hmem, ?_, ?_⟩
    · simp only [mul_sub, Finset.sum_sub_distrib, P.sum_p0_const, P.sum_p1_const]
      linarith [hv.1.2.1]
    · simp only [mul_sub, Finset.sum_sub_distrib, P.sum_p1_const]
      linarith [min_le_right (v k - w k) (∑ i, P.p1 i * v i - psi - U0)]
  have h1 := hv.2 _ hf
  have h2 : P.levelCost U (fun i => v i - ε) < P.levelCost U v :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
      mul_lt_mul_of_pos_left ((U.h_lt_iff (hmem i) (hv.1.1 i)).2 (by linarith)) (hp i)
  linarith

/-- An interior level can be lowered. -/
theorem exists_lower_of_interior {x : ℝ} (hx : x ∈ interior U.levels) : ∃ w ∈ U.levels, w < x := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  refine ⟨x - ε / 2, interior_subset (hb ?_), by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq, show x - ε / 2 - x = -(ε / 2) by ring, abs_neg,
    abs_of_pos (by linarith)]
  linarith

/-- **Existence of the optimal contract.** If some contract induces effort, every outcome is
possible with effort, the agent is strictly risk averse and the levels of bounded cost form closed
sets, then an optimal contract exists. -/
theorem exists_isLevelMin (hU : U.RiskAverse) (hcl : U.ClosedSublevels) (hp : ∀ i, 0 < P.p1 i)
    (hpsi : 0 < psi) (hf : ∃ v, P.LevelFeasible U U0 psi v) :
    ∃ v, P.IsLevelMin U U0 psi v := by
  obtain ⟨v0, hv0⟩ := hf
  -- two different levels exist
  have htwo : ∃ a ∈ U.levels, ∃ b ∈ U.levels, a < b := by
    obtain ⟨hmL, -⟩ := jensen (P := P) hv0.1
    obtain ⟨k, hk⟩ := hv0.not_const hpsi (∑ i, P.p1 i * v0 i)
    rcases lt_or_gt_of_ne hk with h | h
    · exact ⟨_, hv0.1 k, _, hmL, h⟩
    · exact ⟨_, hmL, _, hv0.1 k, h⟩
  obtain ⟨a, ha, b, hb, hab⟩ := htwo
  obtain ⟨k1, k2, c, hk1, hk12, hline⟩ := hU.two_slopes ha hb hab
  set K := P.levelCost U v0 with hK
  set R := (K + c - k1 * (U0 + psi)) / (k2 - k1) with hR
  have hk : 0 < k2 - k1 := sub_pos.2 hk12
  -- bounds on feasible profiles that cost at most `K`
  have hpos : ∀ v, P.LevelFeasible U U0 psi v → P.levelCost U v ≤ K →
      ∑ i, P.p1 i * max (v i) 0 ≤ R := by
    intro v hv hc
    rw [hR, le_div_iff₀ hk]
    have h1 : ∑ i, P.p1 i * (k1 * v i + (k2 - k1) * max (v i) 0 - c) ≤ P.levelCost U v := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i).le
      obtain ⟨h2, h3⟩ := hline _ (hv.1 i)
      rcases le_total (v i) 0 with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have h2 : ∑ i, P.p1 i * (k1 * v i + (k2 - k1) * max (v i) 0 - c) =
        k1 * ∑ i, P.p1 i * v i + (k2 - k1) * ∑ i, P.p1 i * max (v i) 0 - c := by
      have : ∀ i, P.p1 i * (k1 * v i + (k2 - k1) * max (v i) 0 - c) =
          k1 * (P.p1 i * v i) + (k2 - k1) * (P.p1 i * max (v i) 0) - P.p1 i * c :=
        fun i => by ring
      simp only [this]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        P.sum_p1_const]
    have h3 := mul_le_mul_of_nonneg_left
      (show U0 + psi ≤ ∑ i, P.p1 i * v i by linarith [hv.2.2]) hk1.le
    linarith
  set lo : ι → ℝ := fun i => (U0 + psi - R) / P.p1 i with hlo
  set hi : ι → ℝ := fun i => R / P.p1 i with hhi
  have hbox : ∀ v, P.LevelFeasible U U0 psi v → P.levelCost U v ≤ K →
      ∀ i, lo i ≤ v i ∧ v i ≤ hi i := by
    intro v hv hc i
    have h1 := hpos v hv hc
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ P.p1 j * max (v j) 0 :=
      fun j _ => mul_nonneg (hp j).le (le_max_right _ _)
    constructor
    · rw [hlo, div_le_iff₀ (hp i)]
      have h2 : ∑ j, P.p1 j * v j - P.p1 i * v i ≤ ∑ j, P.p1 j * max (v j) 0 := by
        have h3 : P.p1 i * max (v i) 0 - P.p1 i * v i ≤
            ∑ j, (P.p1 j * max (v j) 0 - P.p1 j * v j) :=
          Finset.single_le_sum (f := fun j => P.p1 j * max (v j) 0 - P.p1 j * v j)
            (fun j _ => sub_nonneg.2
              (mul_le_mul_of_nonneg_left (le_max_left _ _) (hp j).le)) (Finset.mem_univ i)
        rw [Finset.sum_sub_distrib] at h3
        linarith [hnn i (Finset.mem_univ i)]
      linarith [hv.2.2, mul_comm (v i) (P.p1 i)]
    · rw [hhi, le_div_iff₀ (hp i)]
      have h2 := Finset.single_le_sum hnn (Finset.mem_univ i)
      have h3 := mul_le_mul_of_nonneg_left (le_max_left (v i) 0) (hp i).le
      linarith [mul_comm (v i) (P.p1 i)]
  set g : ι → ℝ := fun i => k1 * lo i - c with hg
  set Kb : ι → ℝ := fun i => g i + (K - ∑ j, P.p1 j * g j) / P.p1 i with hKb
  have hcap : ∀ v, P.LevelFeasible U U0 psi v → P.levelCost U v ≤ K →
      ∀ i, U.h (v i) ≤ Kb i := by
    intro v hv hc i
    have h1 : ∀ j, g j ≤ U.h (v j) := fun j => by
      have h2 := (hline _ (hv.1 j)).1
      have h3 := mul_le_mul_of_nonneg_left (hbox v hv hc j).1 hk1.le
      simp only [hg]; linarith
    have h2 : P.p1 i * (U.h (v i) - g i) ≤ ∑ j, P.p1 j * (U.h (v j) - g j) :=
      Finset.single_le_sum (f := fun j => P.p1 j * (U.h (v j) - g j))
        (fun j _ => mul_nonneg (hp j).le (sub_nonneg.2 (h1 j))) (Finset.mem_univ i)
    simp only [mul_sub, Finset.sum_sub_distrib] at h2
    have h3 : U.h (v i) - g i ≤ (K - ∑ j, P.p1 j * g j) / P.p1 i := by
      rw [le_div_iff₀ (hp i)]
      unfold levelCost at hc
      linarith [mul_comm (U.h (v i) - g i) (P.p1 i), mul_sub (P.p1 i) (U.h (v i)) (g i)]
    simp only [hKb]; linarith
  -- the compact set
  let A : Set (ι → ℝ) := (Set.univ.pi fun i =>
      {x | x ∈ U.levels ∧ U.h x ≤ Kb i} ∩ Set.Icc (lo i) (hi i)) ∩
    {v | ∑ i, P.p0 i * v i ≤ ∑ i, P.p1 i * v i - psi ∧ U0 ≤ ∑ i, P.p1 i * v i - psi}
  have hAcomp : IsCompact A := by
    refine (isCompact_univ_pi fun i => ?_).inter_right ?_
    · exact isCompact_Icc.inter_left (hcl (Kb i))
    · have c0 : Continuous fun v : ι → ℝ => ∑ i, P.p0 i * v i := by fun_prop
      have c1 : Continuous fun v : ι → ℝ => ∑ i, P.p1 i * v i - psi := by fun_prop
      exact (isClosed_le c0 c1).inter (isClosed_le continuous_const c1)
  have hAmem : ∀ v, P.LevelFeasible U U0 psi v → P.levelCost U v ≤ K → v ∈ A :=
    fun v hv hc => ⟨fun i _ => ⟨⟨hv.1 i, hcap v hv hc i⟩, hbox v hv hc i⟩, hv.2⟩
  have hAfeas : ∀ v ∈ A, P.LevelFeasible U U0 psi v :=
    fun v hv => ⟨fun i => (hv.1 i (Set.mem_univ i)).1.1, hv.2⟩
  have hcont : ContinuousOn (P.levelCost U) A := by
    unfold levelCost
    refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_
    exact U.h_continuousOn.comp (continuous_apply i).continuousOn fun v hv => (hAfeas v hv).1 i
  obtain ⟨v, hvA, hvmin⟩ := hAcomp.exists_isMinOn ⟨v0, hAmem v0 hv0 le_rfl⟩ hcont
  refine ⟨v, hAfeas v hvA, fun w hw => ?_⟩
  rcases le_total (P.levelCost U w) K with h | h
  · exact hvmin (hAmem w hw h)
  · exact le_trans (hvmin (hAmem v0 hv0 le_rfl)) h

/-- **Existence and uniqueness** of the optimal contract, in transfers. -/
theorem exists_isCostMin (hU : U.RiskAverse) (hcl : U.ClosedSublevels) (hp : ∀ i, 0 < P.p1 i)
    (hpsi : 0 < psi) (hf : ∃ t, P.IncentiveFeasible U U0 psi t) :
    ∃! t, P.IsCostMin U U0 psi t := by
  obtain ⟨t0, ht0⟩ := hf
  obtain ⟨v, hv⟩ := exists_isLevelMin hU hcl hp hpsi ⟨_, ht0.levels⟩
  exact ⟨_, (isLevelMin_iff hv.1.1).2 hv, fun t ht =>
    isCostMin_unique hU hp ht ((isLevelMin_iff hv.1.1).2 hv)⟩

/-- When every utility level is available, effort can be induced if and only if it changes the
distribution of outcomes. -/
theorem feasible_iff_of_univ (hL : U.levels = Set.univ) (hpsi : 0 < psi) :
    (∃ v, P.LevelFeasible U U0 psi v) ↔ P.p0 ≠ P.p1 := by
  constructor
  · rintro ⟨v, hv⟩ h
    have := hv.2.1
    rw [h] at this; linarith
  · intro h
    have hsq : 0 < ∑ i, P.dp i * P.dp i := by
      obtain ⟨k, hk⟩ := exists_dp_pos h
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨k, Finset.mem_univ k, mul_pos hk hk⟩
    set a := psi / ∑ i, P.dp i * P.dp i with ha
    set m := ∑ i, P.p1 i * (a * P.dp i)
    have hsum : ∀ q : ι → ℝ, ∑ i, q i = 1 → ∑ i, q i * (a * P.dp i + (U0 + psi - m)) =
        ∑ i, q i * (a * P.dp i) + (U0 + psi - m) := by
      intro q hq
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hq, one_mul]
    have hd : ∑ i, P.p1 i * (a * P.dp i) - ∑ i, P.p0 i * (a * P.dp i) = psi := by
      rw [← P.sum_dp_mul]
      have : ∀ i, P.dp i * (a * P.dp i) = a * (P.dp i * P.dp i) := fun i => by ring
      simp only [this]
      rw [← Finset.mul_sum]; exact div_mul_cancel₀ _ hsq.ne'
    refine ⟨fun i => a * P.dp i + (U0 + psi - m), fun i => by rw [hL]; trivial, ?_, ?_⟩
    · rw [hsum _ P.p0_sum, hsum _ P.p1_sum]; linarith
    · rw [hsum _ P.p1_sum]; change U0 ≤ m + _ - psi; linarith

/-- **The first-order conditions (4.46)-(4.48)** (p. 166). Let `v` be an optimal profile of utility
levels, interior, for a strictly risk-averse agent with a differentiable utility. Then there are
multipliers with `1 / u'(tᵢ) = μ + λ (πᵢ₁ - πᵢ₀) / πᵢ₁` for all `i`, where
`μ = E[1 / u'(t)] > 0` and `λ ψ = cov(u(t), 1 / u'(t))`, and **`λ > 0`**. -/
theorem equation_4_46_4_48 [Nonempty ι] (hU : U.RiskAverse) {du : ℝ → ℝ}
    (hdu : U.HasMarginal du) (hp : ∀ i, 0 < P.p1 i) (hpsi : 0 < psi) {v : ι → ℝ}
    (hv : P.IsLevelMin U U0 psi v) (hint : ∀ i, v i ∈ interior U.levels) :
    ∃ lam mu : ℝ, 0 < lam ∧ 0 < mu ∧
      (∀ i, 1 / du (U.h (v i)) = mu + lam * P.lr i) ∧
      mu = ∑ i, P.p1 i * (1 / du (U.h (v i))) ∧
      lam * psi = ∑ i, P.p1 i * (v i * (1 / du (U.h (v i)))) -
        (∑ i, P.p1 i * v i) * ∑ i, P.p1 i * (1 / du (U.h (v i))) := by
  have hic := ic_binds hU hp hpsi hv
  set H : ι → ℝ := fun i => 1 / du (U.h (v i)) with hH
  have hder : ∀ i, HasDerivAt U.h (H i) (v i) := fun i => U.hasDerivAt_h hdu (hint i)
  -- directional derivatives vanish
  have hdir : ∀ z : ι → ℝ, ∑ i, P.p1 i * z i = 0 → ∑ i, P.dp i * z i = 0 →
      ∑ i, P.p1 i * H i * z i = 0 := by
    intro z hz1 hz2
    have hline : ∀ i, HasDerivAt (fun s : ℝ => v i + s * z i) (z i) 0 := fun i => by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)).const_add (v i)
    have hF : HasDerivAt (fun s : ℝ => P.levelCost U fun i => v i + s * z i)
        (∑ i, P.p1 i * (H i * z i)) 0 := by
      unfold levelCost
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_
      have h1 : HasDerivAt U.h (H i) (v i + 0 * z i) := by simpa using hder i
      exact h1.comp (0 : ℝ) (hline i)
    have hev : ∀ᶠ s : ℝ in nhds 0, ∀ i, v i + s * z i ∈ U.levels := by
      refine Filter.eventually_all.2 fun i => ?_
      have hc : Filter.Tendsto (fun s : ℝ => v i + s * z i) (nhds 0) (nhds (v i)) := by
        simpa using (hline i).continuousAt.tendsto
      exact hc.eventually (mem_interior_iff_mem_nhds.1 (hint i))
    have hmin : IsLocalMin (fun s : ℝ => P.levelCost U fun i => v i + s * z i) 0 := by
      filter_upwards [hev] with s hs
      have hz0 : ∑ i, P.p0 i * z i = 0 := by rw [P.sum_dp_mul] at hz2; linarith
      have e : ∀ q : ι → ℝ, ∑ i, q i * z i = 0 →
          ∑ i, q i * (v i + s * z i) = ∑ i, q i * v i := by
        intro q hq
        have : ∀ i, q i * (v i + s * z i) = q i * v i + s * (q i * z i) := fun i => by ring
        simp only [this]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hq, mul_zero, add_zero]
      have := hv.2 (fun i => v i + s * z i)
        ⟨hs, by rw [e _ hz0, e _ hz1]; exact hv.1.2.1, by rw [e _ hz1]; exact hv.1.2.2⟩
      simpa using this
    have := hmin.hasDerivAt_eq_zero hF
    simpa [mul_assoc] using this
  -- hence the gradient is a combination of the constraint gradients
  let L : (ι → ℝ) → ((ι → ℝ) →ₗ[ℝ] ℝ) := fun q => ∑ i, q i • LinearMap.proj i
  have hLa : ∀ q z, L q z = ∑ i, q i * z i := fun q z => by simp [L]
  obtain ⟨mu, lam, hml⟩ := exists_multipliers (L fun i => P.p1 i * H i) (L P.p1) (L P.dp)
    (fun z h1 h2 => by rw [hLa] at h1 h2 ⊢; exact hdir z h1 h2)
  simp only [hLa] at hml
  have hfoc : ∀ i, H i = mu + lam * P.lr i := by
    classical
    intro i
    have := hml (Pi.single i 1)
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at this
    have h2 : P.p1 i * H i = P.p1 i * (mu + lam * P.lr i) := by
      rw [this, mul_add, mul_left_comm (P.p1 i) lam, P.p1_mul_lr (hp i)]; ring
    exact mul_left_cancel₀ (hp i).ne' h2
  have hmu : mu = ∑ i, P.p1 i * H i := by
    have := hml fun _ => 1
    simp only [mul_one, P.p1_sum, P.dp_sum, mul_zero, add_zero] at this
    exact this.symm
  have hHpos : ∀ i, 0 < H i := fun i => Utility.inv_marginal_pos hdu (hint i)
  have hmupos : 0 < mu := by
    rw [hmu]
    exact Finset.sum_pos (fun i _ => mul_pos (hp i) (hHpos i)) Finset.univ_nonempty
  have hcov : lam * psi = ∑ i, P.p1 i * (v i * H i) -
      (∑ i, P.p1 i * v i) * ∑ i, P.p1 i * H i := by
    have := hml v
    rw [hic, ← hmu] at *
    have e : ∑ i, P.p1 i * (v i * H i) = ∑ i, P.p1 i * H i * v i :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [e, this]; ring
  refine ⟨lam, mu, ?_, hmupos, hfoc, hmu, hcov⟩
  -- the covariance is positive
  set m := ∑ i, P.p1 i * v i with hm
  have hmint : m ∈ interior U.levels := by
    have := U.levels_convex.interior.sum_mem (fun i (_ : i ∈ Finset.univ) => (hp i).le) P.p1_sum
      fun i _ => hint i
    simpa [smul_eq_mul] using this
  obtain ⟨k, hk⟩ := hv.1.not_const hpsi m
  have hprod : ∀ i, 0 ≤ (H i - 1 / du (U.h m)) * (v i - m) ∧
      (v i ≠ m → 0 < (H i - 1 / du (U.h m)) * (v i - m)) := by
    intro i
    rcases lt_trichotomy (v i) m with h | h | h
    · have := mul_pos_of_neg_of_neg
        (sub_neg.2 (Utility.inv_marginal_lt hU hdu (hint i) hmint h)) (sub_neg.2 h)
      exact ⟨this.le, fun _ => this⟩
    · rw [h]; simp
    · have := mul_pos (sub_pos.2 (Utility.inv_marginal_lt hU hdu hmint (hint i) h)) (sub_pos.2 h)
      exact ⟨this.le, fun _ => this⟩
  have hsum : 0 < ∑ i, P.p1 i * ((H i - 1 / du (U.h m)) * (v i - m)) :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hp i).le (hprod i).1)
      ⟨k, Finset.mem_univ k, mul_pos (hp k) ((hprod k).2 hk)⟩
  have hexp : ∑ i, P.p1 i * ((H i - 1 / du (U.h m)) * (v i - m)) = lam * psi := by
    have : ∀ i, P.p1 i * ((H i - 1 / du (U.h m)) * (v i - m)) =
        P.p1 i * (v i * H i) - m * (P.p1 i * H i) -
          (1 / du (U.h m) * (P.p1 i * v i) - P.p1 i * (1 / du (U.h m) * m)) := fun i => by ring
    simp only [this]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, P.sum_p1_const, ← hm, hcov]
    ring
  rw [hexp] at hsum
  exact (mul_pos_iff_of_pos_right hpsi).1 hsum

/-- **The Kuhn-Tucker conditions are sufficient** (p. 159): a feasible interior profile with
nonnegative multipliers, (4.46) and complementary slackness is optimal among all feasible
profiles. Risk aversion need not be strict. -/
theorem kt_sufficient {du : ℝ → ℝ} (hdu : U.HasMarginal du) (hp : ∀ i, 0 < P.p1 i) {v : ι → ℝ}
    (hf : P.LevelFeasible U U0 psi v) (hint : ∀ i, v i ∈ interior U.levels) {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hfoc : ∀ i, 1 / du (U.h (v i)) = mu + lam * P.lr i)
    (h1 : lam * (∑ i, P.dp i * v i - psi) = 0)
    (h2 : mu * (∑ i, P.p1 i * v i - psi - U0) = 0) : P.IsLevelMin U U0 psi v := by
  refine ⟨hf, fun w hw => ?_⟩
  have htan : P.levelCost U v + ∑ i, P.p1 i * ((mu + lam * P.lr i) * (w i - v i)) ≤
      P.levelCost U w := by
    unfold levelCost
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := MWG.PrincipalAgent.tpa_tangent_ge_convex U.h_convex (hf.1 i) (hw.1 i)
      (U.hasDerivAt_h hdu (hint i)).hasDerivWithinAt
    rw [hfoc] at this
    have := mul_le_mul_of_nonneg_left this (hp i).le
    linarith
  have e : ∑ i, P.p1 i * ((mu + lam * P.lr i) * (w i - v i)) =
      mu * (∑ i, P.p1 i * w i - ∑ i, P.p1 i * v i) +
        lam * (∑ i, P.dp i * w i - ∑ i, P.dp i * v i) := by
    have : ∀ i, P.p1 i * ((mu + lam * P.lr i) * (w i - v i)) =
        mu * (P.p1 i * w i - P.p1 i * v i) + lam * (P.dp i * w i - P.dp i * v i) := by
      intro i; rw [← P.p1_mul_lr (hp i)]; ring
    simp only [this]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib]
  have h3 : psi ≤ ∑ i, P.dp i * w i := by rw [P.sum_dp_mul]; linarith [hw.2.1]
  have h4 := mul_le_mul_of_nonneg_left h3 hlam
  have h5 := mul_le_mul_of_nonneg_left
    (show U0 + psi ≤ ∑ i, P.p1 i * w i by linarith [hw.2.2]) hmu
  rw [e] at htan
  linarith

/-- **Kuhn-Tucker conditions are necessary and sufficient** (pp. 159 and 166) at an interior
feasible profile. -/
theorem kt_iff [Nonempty ι] (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du)
    (hp : ∀ i, 0 < P.p1 i) (hpsi : 0 < psi) {v : ι → ℝ} (hf : P.LevelFeasible U U0 psi v)
    (hint : ∀ i, v i ∈ interior U.levels) :
    P.IsLevelMin U U0 psi v ↔ ∃ lam mu : ℝ, 0 ≤ lam ∧ 0 ≤ mu ∧
      (∀ i, 1 / du (U.h (v i)) = mu + lam * P.lr i) ∧
      lam * (∑ i, P.dp i * v i - psi) = 0 ∧ mu * (∑ i, P.p1 i * v i - psi - U0) = 0 := by
  constructor
  · intro h
    obtain ⟨lam, mu, h1, h2, h3, -, -⟩ := equation_4_46_4_48 hU hdu hp hpsi h hint
    refine ⟨lam, mu, h1.le, h2.le, h3, by rw [ic_binds hU hp hpsi h, sub_self, mul_zero], ?_⟩
    rw [pc_binds hp h fun i => exists_lower_of_interior (hint i)]; ring
  · rintro ⟨lam, mu, h1, h2, h3, h4, h5⟩
    exact kt_sufficient hdu hp hf hint h1 h2 h3 h4 h5

/-- **Payments are ordered as the likelihood ratios** (p. 166): at an interior optimum
`tᵢ < tⱼ` exactly when `(πᵢ₁ - πᵢ₀) / πᵢ₁ < (πⱼ₁ - πⱼ₀) / πⱼ₁`, with equal payments exactly at equal
ratios. -/
theorem claim_4_payment_order [Nonempty ι] (hU : U.RiskAverse) {du : ℝ → ℝ}
    (hdu : U.HasMarginal du) (hp : ∀ i, 0 < P.p1 i) (hpsi : 0 < psi) {t : ι → ℝ}
    (ht : P.IsCostMin U U0 psi t) (hint : ∀ i, U.u (t i) ∈ interior U.levels) (i j : ι) :
    (t i < t j ↔ P.lr i < P.lr j) ∧ (t i = t j ↔ P.lr i = P.lr j) := by
  obtain ⟨lam, mu, h1, -, h3, -, -⟩ := equation_4_46_4_48 hU hdu hp hpsi
    ((isCostMin_iff_levelMin ht.1.1).1 ht) hint
  have key : ∀ i j, t i < t j ↔ P.lr i < P.lr j := by
    intro i j
    rw [← U.u_strictMono.lt_iff_lt (ht.1.1 i) (ht.1.1 j),
      ← Utility.inv_marginal_lt_iff hU hdu (hint i) (hint j), h3, h3, add_lt_add_iff_left,
      mul_lt_mul_iff_right₀ h1]
  refine ⟨key i j, ?_⟩
  have a := key i j
  have b := key j i
  constructor
  · intro h
    exact le_antisymm (not_lt.1 fun h' => (b.2 h').ne h.symm) (not_lt.1 fun h' => (a.2 h').ne h)
  · intro h
    exact le_antisymm (not_lt.1 fun h' => (b.1 h').ne h.symm) (not_lt.1 fun h' => (a.1 h').ne h)

/-- **Payments are nondecreasing in output exactly under MLRP** (p. 166), at an interior optimum of
a strictly risk-averse agent; strictly increasing exactly when the likelihood ratio is. -/
theorem claim_4_monotone_iff_mlrp [Nonempty ι] [LinearOrder ι] (hU : U.RiskAverse) {du : ℝ → ℝ}
    (hdu : U.HasMarginal du) (hp : ∀ i, 0 < P.p1 i) (hpsi : 0 < psi) {t : ι → ℝ}
    (ht : P.IsCostMin U U0 psi t) (hint : ∀ i, U.u (t i) ∈ interior U.levels) :
    (Monotone t ↔ P.MLRP) ∧ (StrictMono t ↔ StrictMono P.lr) := by
  have key := fun i j => (claim_4_payment_order hU hdu hp hpsi ht hint i j).1
  constructor
  · constructor <;> intro h a b hab
    · exact not_lt.1 fun h' => absurd ((key b a).2 h') (not_lt.2 (h hab))
    · exact not_lt.1 fun h' => absurd ((key b a).1 h') (not_lt.2 (h hab))
  · constructor <;> intro h a b hab
    · exact (key a b).1 (h hab)
    · exact (key a b).2 (h hab)

/-- **Section 4.6.2, summary** (pp. 165-166) for a strictly risk-averse agent whose utility takes
all real values (for example `logUtility`). If every outcome is possible with effort and effort
changes the distribution, there is exactly one optimal contract; both constraints bind; (4.46) holds
with positive multipliers; and payments are nondecreasing exactly under MLRP. -/
theorem section_4_6_2 [Nonempty ι] [LinearOrder ι] (hU : U.RiskAverse) (hcl : U.ClosedSublevels)
    (hL : U.levels = Set.univ) {du : ℝ → ℝ} (hdu : U.HasMarginal du) (hp : ∀ i, 0 < P.p1 i)
    (hpsi : 0 < psi) (hne : P.p0 ≠ P.p1) :
    (∃! t, P.IsCostMin U U0 psi t) ∧ ∀ t, P.IsCostMin U U0 psi t →
      ∑ i, P.p1 i * U.u (t i) - psi = ∑ i, P.p0 i * U.u (t i) ∧
      ∑ i, P.p1 i * U.u (t i) - psi = U0 ∧
      (∃ lam mu : ℝ, 0 < lam ∧ 0 < mu ∧ ∀ i, 1 / du (t i) = mu + lam * P.lr i) ∧
      (Monotone t ↔ P.MLRP) := by
  have hint : ∀ x : ℝ, x ∈ interior U.levels := fun x => by rw [hL]; simp
  obtain ⟨v, hv⟩ := (feasible_iff_of_univ (P := P) (U0 := U0) hL hpsi).2 hne
  refine ⟨exists_isCostMin hU hcl hp hpsi ⟨_, hv.contract⟩, fun t ht => ?_⟩
  have hm := (isCostMin_iff_levelMin ht.1.1).1 ht
  have h1 := ic_binds hU hp hpsi hm
  have h2 := pc_binds hp hm fun i => exists_lower_of_interior (hint _)
  rw [P.sum_dp_mul] at h1
  obtain ⟨lam, mu, l1, l2, l3, -, -⟩ := equation_4_46_4_48 hU hdu hp hpsi hm fun i => hint _
  refine ⟨by linarith, by linarith, ⟨lam, mu, l1, l2, fun i => ?_⟩,
    (claim_4_monotone_iff_mlrp hU hdu hp hpsi ht fun i => hint _).1⟩
  have := l3 i
  rwa [U.h_u _ (ht.1.1 i)] at this

/-- **The example of p. 165 with a strictly risk-averse agent**, here `u(t) = log(1 + t)`: the
unique optimal contract pays the same after the equally informative outputs `q₁` and `q₃`, and
less after `q₂`. -/
theorem example_4_6_risk_averse (hpsi : 0 < psi) :
    (∃! t, nonMonotoneExample.IsCostMin logUtility U0 psi t) ∧
      ∀ t, nonMonotoneExample.IsCostMin logUtility U0 psi t → t 0 = t 2 ∧ t 1 < t 0 := by
  obtain ⟨l0, l1, l2, -⟩ := example_4_6_not_mlrp
  have hint : ∀ x : ℝ, x ∈ interior logUtility.levels := fun x => by
    change x ∈ interior Set.univ; simp
  have hne : nonMonotoneExample.p0 ≠ nonMonotoneExample.p1 := fun h => by
    have := congrFun h 0
    norm_num [nonMonotoneExample] at this
  refine ⟨(section_4_6_2 logUtility_riskAverse logUtility_closed rfl logUtility_marginal
    nonMonotoneExample_p1_pos hpsi hne).1, fun t ht => ?_⟩
  have key := claim_4_payment_order logUtility_riskAverse logUtility_marginal
    nonMonotoneExample_p1_pos hpsi ht fun i => hint _
  exact ⟨(key 0 2).2.2 (by rw [l0, l2]), (key 1 0).1.2 (by rw [l0, l1]; norm_num)⟩

end InfoStructure

/-- **Kuhn-Tucker conditions in the two-outcome model** (pp. 159-160): at an interior profile that
satisfies (4.24)-(4.25), the conditions (4.28)-(4.29) with nonnegative multipliers and
complementary slackness are necessary and sufficient for optimality. -/
theorem claim_4_kuhn_tucker {B : Binary} {U : Utility} {U0 : ℝ} (hU : U.RiskAverse) {du : ℝ → ℝ}
    (hdu : U.HasMarginal du) {v : Pair} (hf : B.LevelFeasible U U0 v)
    (hint : v.InSet (interior U.levels)) :
    B.IsCostMin U U0 (v.map U.h) ↔ ∃ lam mu : ℝ, 0 ≤ lam ∧ 0 ≤ mu ∧
      1 / du (U.h v.hi) = mu + lam * (B.dp / B.p1) ∧
      1 / du (U.h v.lo) = mu - lam * (B.dp / (1 - B.p1)) ∧
      lam * (v.mean B.p1 - v.mean B.p0 - B.psi) = 0 ∧
      mu * (v.mean B.p1 - B.psi - U0) = 0 := by
  have e : (v.map U.h).toFun = fun b => U.h (v.toFun b) := by funext b; cases b <;> rfl
  have hf' := Binary.levelFeasible_iff_info.1 hf
  have hint' : ∀ b, v.toFun b ∈ interior U.levels := fun b => by
    cases b
    · exact hint.2
    · exact hint.1
  rw [Binary.isCostMin_iff_info, e, InfoStructure.isLevelMin_iff hf'.1,
    InfoStructure.kt_iff hU hdu B.toInfo_p1_pos B.psi_pos hf' hint']
  refine exists_congr fun lam => exists_congr fun mu => ?_
  rw [Bool.forall_bool, B.toInfo_lr.1, B.toInfo_lr.2, InfoStructure.sum_dp_mul, B.toInfo_sum1,
    B.toInfo_sum0, mul_neg, ← sub_eq_add_neg]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => ⟨h.1.2, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩⟩

end Incentives.MoralHazard

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Informative signals

Laffont and Martimort, Section 4.7.1 (pp. 167-169). Besides output `i : ι` a signal `s : κ` is
verifiable; both sets are finite.

* `InfoStructure.withSignal` (the table of p. 168: a signal that depends only on effort),
  `InfoStructure.withNoise` (a signal that, given output, does not depend on effort),
  `InfoStructure.marginal` (output alone).
* `proposition_4_7_iff`: the optimal payment does not depend on the signal **if and only if** the
  likelihood ratio does not, if and only if output is a sufficient statistic.
* `proposition_4_7`: a signal depending only on effort is used exactly when it is informative.
* `proposition_4_7_value`: an informative signal strictly lowers the cost of effort;
  `equation_4_53`, `uninformative_no_value`: an uninformative one (or a random transfer) does not.
* `proposition_4_7_marginal_reading_false`: a signal correlated with effort need not be used when
  its information is already in output. `proposition_4_7_needs_risk_aversion`: with a risk-neutral
  agent no signal has value.
-/

namespace Incentives.MoralHazard

namespace InfoStructure

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Output and a signal that depends on effort only, independent of output given effort: the table
of p. 168. -/
def withSignal (P : InfoStructure ι) (N : InfoStructure κ) : InfoStructure (ι × κ) where
  p0 := fun y => P.p0 y.1 * N.p0 y.2
  p1 := fun y => P.p1 y.1 * N.p1 y.2
  p0_nonneg := fun y => mul_nonneg (P.p0_nonneg _) (N.p0_nonneg _)
  p1_nonneg := fun y => mul_nonneg (P.p1_nonneg _) (N.p1_nonneg _)
  p0_sum := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, N.p0_sum, mul_one, P.p0_sum]
  p1_sum := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, N.p1_sum, mul_one, P.p1_sum]

/-- Output and a signal whose distribution `g i` given output does not depend on effort. A contract
on this structure can be read as a contract with random transfers. -/
def withNoise (P : InfoStructure ι) (g : ι → κ → ℝ) (hg0 : ∀ i s, 0 ≤ g i s)
    (hg1 : ∀ i, ∑ s, g i s = 1) : InfoStructure (ι × κ) where
  p0 := fun y => P.p0 y.1 * g y.1 y.2
  p1 := fun y => P.p1 y.1 * g y.1 y.2
  p0_nonneg := fun y => mul_nonneg (P.p0_nonneg _) (hg0 _ _)
  p1_nonneg := fun y => mul_nonneg (P.p1_nonneg _) (hg0 _ _)
  p0_sum := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hg1, mul_one, P.p0_sum]
  p1_sum := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hg1, mul_one, P.p1_sum]

/-- The information structure in which only output is observed. -/
def marginal (Q : InfoStructure (ι × κ)) : InfoStructure ι where
  p0 := fun i => ∑ s, Q.p0 (i, s)
  p1 := fun i => ∑ s, Q.p1 (i, s)
  p0_nonneg := fun _ => Finset.sum_nonneg fun _ _ => Q.p0_nonneg _
  p1_nonneg := fun _ => Finset.sum_nonneg fun _ _ => Q.p1_nonneg _
  p0_sum := by rw [← Fintype.sum_prod_type' (f := fun i s => Q.p0 (i, s))]; exact Q.p0_sum
  p1_sum := by rw [← Fintype.sum_prod_type' (f := fun i s => Q.p1 (i, s))]; exact Q.p1_sum

variable {U : Utility} {U0 psi : ℝ}

theorem marginal_sum (Q : InfoStructure (ι × κ)) (x : ι → ℝ) :
    ∑ y, Q.p0 y * x y.1 = ∑ i, Q.marginal.p0 i * x i ∧
      ∑ y, Q.p1 y * x y.1 = ∑ i, Q.marginal.p1 i * x i := by
  constructor <;>
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [marginal]
    rw [Finset.sum_mul]

/-- A profile that ignores the signal is feasible with the signal exactly when it is without. -/
theorem levelFeasible_ignore_iff [Nonempty κ] (Q : InfoStructure (ι × κ)) {v : ι → ℝ} :
    Q.LevelFeasible U U0 psi (fun y => v y.1) ↔ Q.marginal.LevelFeasible U U0 psi v := by
  unfold LevelFeasible
  rw [(Q.marginal_sum v).1, (Q.marginal_sum v).2]
  refine and_congr_left fun _ => ⟨fun h i => ?_, fun h y => h y.1⟩
  obtain ⟨s⟩ := ‹Nonempty κ›
  exact h (i, s)

theorem levelCost_ignore (Q : InfoStructure (ι × κ)) (v : ι → ℝ) :
    Q.levelCost U (fun y => v y.1) = Q.marginal.levelCost U v :=
  (Q.marginal_sum fun i => U.h (v i)).2

/-- **Proposition 4.7, the exact equivalence** (Laffont-Martimort, p. 169; Holmstrom's sufficient
statistic theorem) for any signal, correlated with output or not. At an interior optimum of a
strictly risk-averse agent, the payment after output `i` does not depend on the signal if and only
if the likelihood ratio at `i` does not. -/
theorem proposition_4_7_iff [Nonempty ι] [Nonempty κ] {Q : InfoStructure (ι × κ)}
    (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du) (hp : ∀ y, 0 < Q.p1 y)
    (hpsi : 0 < psi) {t : ι × κ → ℝ} (ht : Q.IsCostMin U U0 psi t)
    (hint : ∀ y, U.u (t y) ∈ interior U.levels) (i : ι) :
    (∀ s s', t (i, s) = t (i, s')) ↔ ∀ s s', Q.lr (i, s) = Q.lr (i, s') :=
  forall₂_congr fun s s' => (claim_4_payment_order hU hdu hp hpsi ht hint (i, s) (i, s')).2

/-- **Sufficient statistics**: the likelihood ratio does not depend on the signal exactly when
output is sufficient, that is, when the distribution of the signal given output is the same with and
without effort: `π(i, s | e) = π(i | e) g(s | i)`. -/
theorem lr_indep_iff_sufficient {Q : InfoStructure (ι × κ)} [Nonempty κ]
    (hp : ∀ y, 0 < Q.p1 y) :
    (∀ i s s', Q.lr (i, s) = Q.lr (i, s')) ↔
      ∃ g : ι → κ → ℝ, (∀ i, ∑ s, g i s = 1) ∧
        ∀ i s, Q.p0 (i, s) = Q.marginal.p0 i * g i s ∧ Q.p1 (i, s) = Q.marginal.p1 i * g i s := by
  have hm : ∀ i, 0 < Q.marginal.p1 i := fun i =>
    Finset.sum_pos (fun s _ => hp (i, s)) Finset.univ_nonempty
  have hlr : ∀ y, Q.lr y = 1 - Q.p0 y / Q.p1 y := fun y => by
    unfold lr; rw [sub_div, div_self (hp y).ne']
  constructor
  · intro h
    refine ⟨fun i s => Q.p1 (i, s) / Q.marginal.p1 i, fun i => ?_, fun i s => ⟨?_, ?_⟩⟩
    · rw [← Finset.sum_div]; exact div_self (hm i).ne'
    · have h1 : ∀ s', Q.p0 (i, s') = Q.p0 (i, s) / Q.p1 (i, s) * Q.p1 (i, s') := by
        intro s'
        have h2 := h i s s'
        rw [hlr, hlr] at h2
        rw [show Q.p0 (i, s) / Q.p1 (i, s) = Q.p0 (i, s') / Q.p1 (i, s') by linarith,
          div_mul_cancel₀ _ (hp _).ne']
      have h2 : Q.marginal.p0 i = Q.p0 (i, s) / Q.p1 (i, s) * Q.marginal.p1 i := by
        change ∑ s', Q.p0 (i, s') = _ * ∑ s', Q.p1 (i, s')
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s' _ => h1 s'
      rw [h2]
      have := (hm i).ne'
      have := (hp (i, s)).ne'
      field_simp
    · exact (mul_div_cancel₀ _ (hm i).ne').symm
  · rintro ⟨g, -, hg⟩ i s s'
    have key : ∀ s, Q.p0 (i, s) / Q.p1 (i, s) = Q.marginal.p0 i / Q.marginal.p1 i := by
      intro s
      have hgs : g i s ≠ 0 := fun h0 => by
        have := hp (i, s)
        rw [(hg i s).2, h0, mul_zero] at this; exact lt_irrefl _ this
      rw [(hg i s).1, (hg i s).2]
      exact MWG.PrincipalAgent.signal_ratio_indep _ _ _ hgs
    rw [hlr, hlr, key, key]

/-- For a signal that depends on effort only, the likelihood ratio is independent of the signal at
an output possible without effort exactly when the signal is uninformative. -/
theorem withSignal_lr_iff {P : InfoStructure ι} {N : InfoStructure κ} (hP : ∀ i, 0 < P.p1 i)
    (hN : ∀ s, 0 < N.p1 s) {i : ι} (hi : 0 < P.p0 i) :
    (∀ s s', (P.withSignal N).lr (i, s) = (P.withSignal N).lr (i, s')) ↔ N.p0 = N.p1 := by
  have hlr : ∀ s, (P.withSignal N).lr (i, s) = 1 - P.p0 i / P.p1 i * (N.p0 s / N.p1 s) := by
    intro s
    have h1 := (hP i).ne'
    have h2 := (hN s).ne'
    simp only [lr, withSignal]
    field_simp
  have hr : 0 < P.p0 i / P.p1 i := div_pos hi (hP i)
  constructor
  · intro h
    funext s
    have hc : ∀ s', N.p0 s' = N.p0 s / N.p1 s * N.p1 s' := by
      intro s'
      have h1 := h s s'
      rw [hlr, hlr] at h1
      have h2 := mul_left_cancel₀ hr.ne' (by linarith : P.p0 i / P.p1 i * (N.p0 s / N.p1 s) =
        P.p0 i / P.p1 i * (N.p0 s' / N.p1 s'))
      rw [h2, div_mul_cancel₀ _ (hN s').ne']
    have h3 : (1 : ℝ) = N.p0 s / N.p1 s := by
      have := N.p0_sum
      rw [Finset.sum_congr rfl fun s' _ => hc s', ← Finset.mul_sum, N.p1_sum, mul_one] at this
      exact this.symm
    rw [eq_div_iff (hN s).ne', one_mul] at h3
    exact h3.symm
  · intro h s s'
    rw [hlr, hlr, h, div_self (hN s).ne', div_self (hN s').ne']

/-- **Proposition 4.7** (Laffont-Martimort, p. 169), in the model of pp. 167-168 (with any finite
numbers of outputs and signal values). Let the signal depend on effort only. At an interior optimum
the payment ignores the signal, at every output, if and only if the signal is uninformative
(`ν₀ = ν₁`); and an informative signal changes the payment after **every** output that is possible
without effort. -/
theorem proposition_4_7 [Nonempty ι] [Nonempty κ] {P : InfoStructure ι} {N : InfoStructure κ}
    (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du) (hP : ∀ i, 0 < P.p1 i)
    (hN : ∀ s, 0 < N.p1 s) (hpsi : 0 < psi) {t : ι × κ → ℝ}
    (ht : (P.withSignal N).IsCostMin U U0 psi t)
    (hint : ∀ y, U.u (t y) ∈ interior U.levels) :
    ((∀ i s s', t (i, s) = t (i, s')) ↔ N.p0 = N.p1) ∧
      (N.p0 ≠ N.p1 → ∀ i, 0 < P.p0 i → ∃ s s', t (i, s) ≠ t (i, s')) := by
  have hp : ∀ y, 0 < (P.withSignal N).p1 y := fun y => mul_pos (hP _) (hN _)
  have key := proposition_4_7_iff hU hdu hp hpsi ht hint
  have hex : ∃ i, 0 < P.p0 i := by
    by_contra hcon
    push Not at hcon
    have := P.p0_sum
    rw [Finset.sum_eq_zero fun i _ => le_antisymm (hcon i) (P.p0_nonneg i)] at this
    exact zero_ne_one this
  refine ⟨⟨fun h => ?_, fun h i => ?_⟩, fun hne i hi => ?_⟩
  · obtain ⟨i, hi⟩ := hex
    exact (withSignal_lr_iff hP hN hi).1 ((key i).1 (h i))
  · refine (key i).2 fun s s' => ?_
    have h1 : ∀ s, (P.withSignal N).lr (i, s) = P.lr i := fun s => by
      have := (hN s).ne'
      have := (hP i).ne'
      simp only [lr, withSignal, h]
      field_simp
    rw [h1, h1]
  · by_contra hcon
    push Not at hcon
    exact hne ((withSignal_lr_iff hP hN hi).1 ((key i).1 hcon))

/-- **The value of an informative signal** (p. 169: the principal strictly prefers `{q̃, σ̃}`
to `{q̃}`). If the likelihood ratio depends on the signal at some output, the optimal contract that
uses the signal costs strictly less than the optimal contract based on output alone. -/
theorem proposition_4_7_value [Nonempty ι] [Nonempty κ] {Q : InfoStructure (ι × κ)}
    (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du) (hp : ∀ y, 0 < Q.p1 y)
    (hpsi : 0 < psi) {t : ι × κ → ℝ} (ht : Q.IsCostMin U U0 psi t)
    (hint : ∀ y, U.u (t y) ∈ interior U.levels) {t1 : ι → ℝ}
    (ht1 : Q.marginal.IsCostMin U U0 psi t1) (hdep : ∃ i s s', Q.lr (i, s) ≠ Q.lr (i, s')) :
    ∑ y, Q.p1 y * t y < ∑ i, Q.marginal.p1 i * t1 i := by
  have hf : Q.IncentiveFeasible U U0 psi fun y => t1 y.1 := by
    have h1 := (levelFeasible_ignore_iff Q).2 ht1.1.levels
    exact ⟨fun y => ht1.1.1 y.1, h1.2⟩
  have hc := (Q.marginal_sum t1).2
  refine lt_of_le_of_ne (hc ▸ ht.2 _ hf) fun heq => ?_
  have hopt : Q.IsCostMin U U0 psi fun y => t1 y.1 :=
    ⟨hf, fun t' ht' => by rw [hc, ← heq]; exact ht.2 t' ht'⟩
  have he := isCostMin_unique hU hp ht hopt
  obtain ⟨i, s, s', hne⟩ := hdep
  exact hne ((claim_4_payment_order hU hdu hp hpsi ht hint (i, s) (i, s')).2.1 (by rw [he]))

/-- **(4.53)** (pp. 168-169), corrected. Let the signal, given output, not depend on effort. For any
contract `t(σ, q)` the payment `t̂(q) = h(E[u(t(σ, q)) | q])` gives the agent the same expected
utility under both efforts, so the constraints are unchanged, and costs no more; it costs
**strictly** less exactly when, after some possible output, `t` really varies with the signal. (The
book prints a strict inequality for every contract.) With `σ` a randomization device this shows
that random transfers are useless. -/
theorem equation_4_53 (P : InfoStructure ι) {g : ι → κ → ℝ} (hg0 : ∀ i s, 0 ≤ g i s)
    (hg1 : ∀ i, ∑ s, g i s = 1) {t : ι × κ → ℝ} (ht : ∀ y, t y ∈ U.transfers) :
    let th : ι → ℝ := fun i => U.h (∑ s, g i s * U.u (t (i, s)))
    (∀ i, th i ∈ U.transfers) ∧
    ∑ i, P.p0 i * U.u (th i) = ∑ y, (P.withNoise g hg0 hg1).p0 y * U.u (t y) ∧
    ∑ i, P.p1 i * U.u (th i) = ∑ y, (P.withNoise g hg0 hg1).p1 y * U.u (t y) ∧
    ∑ i, P.p1 i * th i ≤ ∑ y, (P.withNoise g hg0 hg1).p1 y * t y ∧
    (U.RiskAverse → (∀ i s, 0 < g i s) →
      ((∃ i s s', 0 < P.p1 i ∧ t (i, s) ≠ t (i, s')) ↔
        ∑ i, P.p1 i * th i < ∑ y, (P.withNoise g hg0 hg1).p1 y * t y)) := by
  intro th
  let G : ι → InfoStructure κ := fun i => ⟨g i, g i, hg0 i, hg0 i, hg1 i, hg1 i⟩
  have hv : ∀ i s, U.u (t (i, s)) ∈ U.levels := fun i s => U.u_mem _ (ht _)
  have hj : ∀ i, ∑ s, g i s * U.u (t (i, s)) ∈ U.levels ∧
      U.h (∑ s, g i s * U.u (t (i, s))) ≤ ∑ s, g i s * t (i, s) := by
    intro i
    have := jensen (P := G i) (hv i)
    rwa [levelCost_u fun s => ht (i, s)] at this
  have hsum : ∀ (p : ι → ℝ) (x : ι × κ → ℝ),
      ∑ y : ι × κ, p y.1 * g y.1 y.2 * x y = ∑ i, p i * ∑ s, g i s * x (i, s) := by
    intro p x
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  have hu : ∀ i, U.u (th i) = ∑ s, g i s * U.u (t (i, s)) := fun i => U.u_h _ (hj i).1
  have hterm : ∀ i ∈ Finset.univ, P.p1 i * th i ≤ P.p1 i * ∑ s, g i s * t (i, s) :=
    fun i _ => mul_le_mul_of_nonneg_left (hj i).2 (P.p1_nonneg i)
  refine ⟨fun i => U.h_mem _ (hj i).1, ?_, ?_, ?_, fun hU hg => ⟨?_, fun hlt => ?_⟩⟩
  · simp only [hu, withNoise]; exact (hsum P.p0 fun y => U.u (t y)).symm
  · simp only [hu, withNoise]; exact (hsum P.p1 fun y => U.u (t y)).symm
  · simp only [withNoise]; rw [hsum]; exact Finset.sum_le_sum hterm
  · rintro ⟨i, s, s', hi, hne⟩
    simp only [withNoise]; rw [hsum]
    refine Finset.sum_lt_sum hterm ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left ?_ hi⟩
    by_contra hcon
    have h1 := jensen_eq (P := G i) hU (hg i) (hv i)
      (by rw [levelCost_u fun s => ht (i, s)]; exact not_lt.1 hcon)
    apply hne
    rw [← U.h_u _ (ht (i, s)), ← U.h_u _ (ht (i, s')), h1 s, h1 s']
  · by_contra hcon
    push Not at hcon
    refine absurd hlt (not_lt.2 (le_of_eq ?_))
    simp only [withNoise]; rw [hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (P.p1_nonneg i).lt_or_eq with hi | hi
    · congr 1
      have hκ : Nonempty κ := by
        by_contra hemp
        rw [not_nonempty_iff] at hemp
        have := hg1 i
        rw [Finset.univ_eq_empty, Finset.sum_empty] at this
        exact zero_ne_one this
      obtain ⟨s0⟩ := hκ
      have e1 : ∑ s, g i s * t (i, s) = t (i, s0) := by
        rw [Finset.sum_congr rfl fun s _ => by rw [hcon i s s0 hi], ← Finset.sum_mul, hg1,
          one_mul]
      have e2 : ∑ s, g i s * U.u (t (i, s)) = U.u (t (i, s0)) := by
        rw [Finset.sum_congr rfl fun s _ => by rw [hcon i s s0 hi], ← Finset.sum_mul, hg1,
          one_mul]
      change ∑ s, g i s * t (i, s) = U.h (∑ s, g i s * U.u (t (i, s)))
      rw [e1, e2, U.h_u _ (ht _)]
    · rw [← hi, zero_mul, zero_mul]

/-- **An uninformative signal has no value** (p. 168), and neither have random transfers: if the
signal, given output, does not depend on effort, a contract that is optimal when only output is
used remains optimal among all contracts that may also use the signal. -/
theorem uninformative_no_value {P : InfoStructure ι} {g : ι → κ → ℝ} (hg0 : ∀ i s, 0 ≤ g i s)
    (hg1 : ∀ i, ∑ s, g i s = 1) {t : ι → ℝ} (ht : P.IsCostMin U U0 psi t) :
    (P.withNoise g hg0 hg1).IsCostMin U U0 psi (fun y => t y.1) ∧
      ∑ y, (P.withNoise g hg0 hg1).p1 y * t y.1 = ∑ i, P.p1 i * t i := by
  have hm0 : (P.withNoise g hg0 hg1).marginal.p0 = P.p0 := by
    funext i; simp only [marginal, withNoise]; rw [← Finset.mul_sum, hg1, mul_one]
  have hm1 : (P.withNoise g hg0 hg1).marginal.p1 = P.p1 := by
    funext i; simp only [marginal, withNoise]; rw [← Finset.mul_sum, hg1, mul_one]
  have hc : ∑ y, (P.withNoise g hg0 hg1).p1 y * t y.1 = ∑ i, P.p1 i * t i := by
    rw [(marginal_sum _ t).2, hm1]
  refine ⟨⟨⟨fun y => ht.1.1 y.1, ?_, ?_⟩, fun t' ht' => ?_⟩, hc⟩
  · rw [(marginal_sum _ fun i => U.u (t i)).1, (marginal_sum _ fun i => U.u (t i)).2, hm0, hm1]
    exact ht.1.2.1
  · rw [(marginal_sum _ fun i => U.u (t i)).2, hm1]; exact ht.1.2.2
  · obtain ⟨h1, h2, h3, h4, -⟩ := equation_4_53 P hg0 hg1 ht'.1
    rw [hc]
    refine (ht.2 _ ⟨h1, ?_, ?_⟩).trans h4
    · rw [h2, h3]; exact ht'.2.1
    · rw [h3]; exact ht'.2.2

/-- **Strict risk aversion is needed in Proposition 4.7.** With a risk-neutral agent and two
outputs, the contract (4.12)-(4.13), which ignores the signal, attains the first-best cost
`U₀ + ψ` and is optimal among all contracts that use the signal, informative or not. -/
theorem proposition_4_7_needs_risk_aversion (B : Binary) (N : InfoStructure κ) (U0 : ℝ) :
    (B.toInfo.withSignal N).IsCostMin riskNeutral U0 B.psi (fun y => (B.binding U0).toFun y.1) ∧
      ∑ y, (B.toInfo.withSignal N).p1 y * (B.binding U0).toFun y.1 = U0 + B.psi := by
  have hm0 : (B.toInfo.withSignal N).marginal.p0 = B.toInfo.p0 := by
    funext i; simp only [marginal, withSignal]; rw [← Finset.mul_sum, N.p0_sum, mul_one]
  have hm1 : (B.toInfo.withSignal N).marginal.p1 = B.toInfo.p1 := by
    funext i; simp only [marginal, withSignal]; rw [← Finset.mul_sum, N.p1_sum, mul_one]
  obtain ⟨b1, b2⟩ := B.binding_constraints U0
  have e1 : ∑ y, (B.toInfo.withSignal N).p1 y * (B.binding U0).toFun y.1 = U0 + B.psi := by
    rw [(marginal_sum _ _).2, hm1, B.toInfo_sum1, B.binding_mean]
  have e0 : ∑ y, (B.toInfo.withSignal N).p0 y * (B.binding U0).toFun y.1 = U0 := by
    rw [(marginal_sum _ _).1, hm0, B.toInfo_sum0, b1, b2]
  refine ⟨⟨⟨fun _ => Set.mem_univ _, ?_, ?_⟩, fun t' ht' => ?_⟩, e1⟩
  · change ∑ y : Bool × κ, _ * (B.binding U0).toFun y.1 ≤
      ∑ y : Bool × κ, _ * (B.binding U0).toFun y.1 - _
    rw [e1, e0]; linarith
  · change U0 ≤ ∑ y : Bool × κ, _ * (B.binding U0).toFun y.1 - _
    rw [e1]; linarith
  · rw [e1]
    have := ht'.2.2
    change U0 ≤ ∑ y : Bool × κ, _ * t' y - _ at this
    linarith

end InfoStructure

/-- The binary signal of p. 167: `σ₁` has probability `n0` without effort and `n1` with effort. -/
def binarySignal (n0 n1 : ℝ) (h0 : 0 ≤ n0) (h0' : n0 ≤ 1) (h1 : 0 ≤ n1) (h1' : n1 ≤ 1) :
    InfoStructure Bool where
  p0 := fun b => if b then n0 else 1 - n0
  p1 := fun b => if b then n1 else 1 - n1
  p0_nonneg := fun b => by cases b <;> simp [h0, h0']
  p1_nonneg := fun b => by cases b <;> simp [h1, h1']
  p0_sum := by simp
  p1_sum := by simp

open InfoStructure in
/-- **(4.49)-(4.52) and the discussion of p. 168**, for two outputs, the binary signal of p. 167
with `0 < ν₀`, `0 < ν₁ < 1`, `0 < π₀`, and `u(t) = log(1 + t)` (so `1/u'(t) = 1 + t`). The optimal
contract exists and is unique, the four first-order conditions hold with positive multipliers, the
payment depends on the signal exactly when `ν₀ ≠ ν₁`, and if `σ₁` is good news, `ν₀ < ν₁`, it is
rewarded after both outputs. -/
theorem equation_4_49_4_52 (B : Binary) (hp0 : 0 < B.p0) {n0 n1 : ℝ} (h0 : 0 < n0) (h0' : n0 ≤ 1)
    (h1 : 0 < n1) (h1' : n1 < 1) (U0 : ℝ) :
    let Q := B.toInfo.withSignal (binarySignal n0 n1 h0.le h0' h1.le h1'.le)
    (∃! t, Q.IsCostMin logUtility U0 B.psi t) ∧ ∀ t, Q.IsCostMin logUtility U0 B.psi t →
      (∃ lam mu : ℝ, 0 < lam ∧ 0 < mu ∧
        1 + t (true, true) = mu + lam * ((B.p1 * n1 - B.p0 * n0) / (B.p1 * n1)) ∧
        1 + t (true, false) =
          mu + lam * ((B.p1 * (1 - n1) - B.p0 * (1 - n0)) / (B.p1 * (1 - n1))) ∧
        1 + t (false, true) =
          mu + lam * (((1 - B.p1) * n1 - (1 - B.p0) * n0) / ((1 - B.p1) * n1)) ∧
        1 + t (false, false) = mu + lam *
          (((1 - B.p1) * (1 - n1) - (1 - B.p0) * (1 - n0)) / ((1 - B.p1) * (1 - n1)))) ∧
      ((t (true, true) = t (true, false) ∧ t (false, true) = t (false, false)) ↔ n0 = n1) ∧
      (n0 < n1 → t (true, false) < t (true, true) ∧ t (false, false) < t (false, true)) := by
  intro Q
  set N := binarySignal n0 n1 h0.le h0' h1.le h1'.le with hN
  have hN1 : ∀ s, 0 < N.p1 s := fun s => by
    cases s
    · simpa [hN, binarySignal] using h1'
    · simpa [hN, binarySignal] using h1
  have hQ : ∀ y, 0 < Q.p1 y := fun y => mul_pos (B.toInfo_p1_pos _) (hN1 _)
  have hint : ∀ x : ℝ, x ∈ interior logUtility.levels := fun x => by
    change x ∈ interior Set.univ; simp
  have hne : Q.p0 ≠ Q.p1 := fun h => by
    have h2 := congrFun h (true, true)
    have h3 := congrFun h (true, false)
    simp only [Q, withSignal, binarySignal, Binary.toInfo, ite_true, Bool.false_eq_true,
      ite_false] at h2 h3
    linarith [B.p0_lt_p1]
  have hfeas := (feasible_iff_of_univ (P := Q) (U := logUtility) (U0 := U0) rfl B.psi_pos).2 hne
  obtain ⟨v, hv⟩ := hfeas
  refine ⟨exists_isCostMin logUtility_riskAverse logUtility_closed hQ B.psi_pos
    ⟨_, hv.contract⟩, fun t ht => ?_⟩
  have hm := (isCostMin_iff_levelMin ht.1.1).1 ht
  obtain ⟨lam, mu, l1, l2, l3, -, -⟩ := equation_4_46_4_48 logUtility_riskAverse
    logUtility_marginal hQ B.psi_pos hm fun i => hint _
  have l4 : ∀ y, 1 + t y = mu + lam * Q.lr y := fun y => by
    have := l3 y
    rwa [logUtility.h_u _ (ht.1.1 y), one_div_one_div] at this
  have hord := claim_4_payment_order logUtility_riskAverse logUtility_marginal hQ B.psi_pos ht
    fun i => hint _
  have hq1 := sub_pos.2 B.p1_lt_one
  have hq0 := sub_pos.2 B.p0_lt_one
  have hp1 := B.p1_pos
  have hn1 := sub_pos.2 h1'
  refine ⟨⟨lam, mu, l1, l2, ?_, ?_, ?_, ?_⟩, ?_, fun hlt => ⟨?_, ?_⟩⟩
  · rw [l4]; simp [lr, Q, withSignal, binarySignal, Binary.toInfo]
  · rw [l4]; simp [lr, Q, withSignal, binarySignal, Binary.toInfo]
  · rw [l4]; simp [lr, Q, withSignal, binarySignal, Binary.toInfo]
  · rw [l4]; simp [lr, Q, withSignal, binarySignal, Binary.toInfo]
  · have h7 := (proposition_4_7 logUtility_riskAverse logUtility_marginal B.toInfo_p1_pos hN1
      B.psi_pos ht fun i => hint _).1
    have e1 : (N.p0 = N.p1) ↔ n0 = n1 := by
      constructor
      · intro h
        have := congrFun h true
        simpa [hN, binarySignal] using this
      · intro h
        funext s; cases s <;> simp [hN, binarySignal, h]
    rw [← e1, ← h7]
    constructor
    · rintro ⟨a1, a2⟩ i s s'
      cases i <;> cases s <;> cases s' <;> first | rfl | exact a1 | exact a1.symm | exact a2 |
        exact a2.symm
    · exact fun h => ⟨h _ _ _, h _ _ _⟩
  · refine (hord _ _).1.2 ?_
    simp only [lr, Q, withSignal, binarySignal, Binary.toInfo, ite_true, Bool.false_eq_true,
      ite_false]
    rw [div_lt_div_iff₀ (mul_pos hp1 hn1) (mul_pos hp1 h1)]
    have := mul_pos (mul_pos hp1 hp0) (sub_pos.2 hlt)
    nlinarith
  · refine (hord _ _).1.2 ?_
    simp only [lr, Q, withSignal, binarySignal, Binary.toInfo, ite_true, Bool.false_eq_true,
      ite_false]
    rw [div_lt_div_iff₀ (mul_pos hq1 hn1) (mul_pos hq1 h1)]
    have := mul_pos (mul_pos hq1 hq0) (sub_pos.2 hlt)
    nlinarith

open InfoStructure in
/-- **"Any signal informative on effort should be used" fails for signals correlated with output**
(p. 169, read outside the model of p. 167). With `(π₀, π₁) = (1/4, 1/2)`, let the signal be a noisy
copy of output, equal to it with probability `3/4`. The signal is informative: `σ₁` has probability
`1/2` with effort and `3/8` without. But the unique optimal contract ignores it, because the
likelihood ratio given output does not depend on it. -/
theorem proposition_4_7_marginal_reading_false (U0 : ℝ) :
    ∃ Q : InfoStructure (Bool × Bool), (∀ y, 0 < Q.p1 y) ∧ (∀ y, 0 < Q.p0 y) ∧
      ∑ i, Q.p1 (i, true) = 1 / 2 ∧ ∑ i, Q.p0 (i, true) = 3 / 8 ∧
      ∃ t, Q.IsCostMin logUtility U0 1 t ∧ (∀ t', Q.IsCostMin logUtility U0 1 t' → t' = t) ∧
        ∀ i s s', t (i, s) = t (i, s') := by
  let B := Binary.instanceA
  let g : Bool → Bool → ℝ := fun i s => if i = s then 3 / 4 else 1 / 4
  have hg : ∀ i s, 0 < g i s := fun i s => by cases i <;> cases s <;> norm_num [g]
  have hg1 : ∀ i, ∑ s, g i s = 1 := fun i => by cases i <;> norm_num [g]
  let Q := B.toInfo.withNoise g (fun i s => (hg i s).le) hg1
  have hQ : ∀ y, 0 < Q.p1 y := fun y => mul_pos (B.toInfo_p1_pos _) (hg _ _)
  have hQ0 : ∀ y, 0 < Q.p0 y := fun y => by
    refine mul_pos ?_ (hg _ _)
    obtain ⟨i, s⟩ := y
    cases i <;> norm_num [B, Binary.instanceA, Binary.toInfo]
  have h0 := (proposition_4_4_instance B U0).2.2
  have h1 := Binary.isCostMin_iff_info.1 h0
  have h2 := (uninformative_no_value (fun i s => (hg i s).le) hg1 h1).1
  refine ⟨Q, hQ, hQ0, ?_, ?_, _, h2, fun t' ht' =>
    isCostMin_unique logUtility_riskAverse hQ ht' h2, fun _ _ _ => rfl⟩
  · norm_num [Q, withNoise, g, B, Binary.instanceA, Binary.toInfo]
  · norm_num [Q, withNoise, g, B, Binary.instanceA, Binary.toInfo]

end Incentives.MoralHazard

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Comparison of information structures

Laffont and Martimort, Section 4.7.2 (pp. 169-171).

* `Blackwell` (**Definition 4.3**), `WeaklyMoreEfficient` (**Definition 4.4**),
  `proposition_4_8`: Blackwell sufficiency lowers the cost of effort, for every utility.
* `claim_4_blackwell_decision`: Blackwell's theorem for two states (p. 170): sufficiency is
  equivalent to a higher value in every finite decision problem.
* `kim_tfae`: with two effort levels and all outcomes possible with effort, Blackwell sufficiency is
  **equivalent** to the likelihood ratio being more dispersed, as a mean-preserving spread
  (`LRSpread`) or in the convex order (`LRConvexOrder`).
* `kim_ranking`: Kim's theorem with the correct direction: the structure whose likelihood ratio is
  *more* dispersed is more efficient. `kim_direction_printed_false`, `kim_formula_printed_false`:
  both the direction and the formula printed on p. 171 are wrong.
* `claim_4_8_converse_false`: a lower cost for one agent does not imply Blackwell sufficiency.
-/

namespace Incentives.MoralHazard

namespace InfoStructure

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Definition 4.3** (Laffont-Martimort, p. 169). `P` is sufficient for `Q` in the sense of
Blackwell: some transition matrix `k`, independent of effort, turns the outcomes of `P` into those
of `Q`. (`k i j` is the probability of moving from `i` to `j`; the sets may differ.) -/
def Blackwell (P : InfoStructure ι) (Q : InfoStructure κ) : Prop :=
  ∃ k : ι → κ → ℝ, (∀ i j, 0 ≤ k i j) ∧ (∀ i, ∑ j, k i j = 1) ∧
    (∀ j, Q.p0 j = ∑ i, P.p0 i * k i j) ∧ ∀ j, Q.p1 j = ∑ i, P.p1 i * k i j

/-- **Definition 4.4** (Laffont-Martimort, p. 170). `P` is weakly more efficient than `Q` for an
agent if `C^SB(P) ≤ C^SB(Q)`; the costs are infima (`implementationCost`). -/
def WeaklyMoreEfficient (P : InfoStructure ι) (Q : InfoStructure κ) (U : Utility)
    (U0 psi : ℝ) : Prop := P.implementationCost U U0 psi ≤ Q.implementationCost U U0 psi

variable {P : InfoStructure ι} {Q : InfoStructure κ} {U : Utility} {U0 psi : ℝ}

/-- Reversing the order of summation, as in (4.54)-(4.56). -/
theorem garble_sum {p : ι → ℝ} {q : κ → ℝ} {k : ι → κ → ℝ} (h : ∀ j, q j = ∑ i, p i * k i j)
    (x : κ → ℝ) : ∑ j, q j * x j = ∑ i, p i * ∑ j, k i j * x j := by
  simp only [h, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **(4.54)-(4.56)** (pp. 170-171). If `P` is sufficient for `Q`, every profile that induces effort
under `Q` gives a profile `ũₖ = ∑ pᵢₖ uᵢ` that induces effort under `P` at no higher cost. -/
theorem equation_4_54 (h : P.Blackwell Q) {v : κ → ℝ} (hv : Q.LevelFeasible U U0 psi v) :
    ∃ w, P.LevelFeasible U U0 psi w ∧ P.levelCost U w ≤ Q.levelCost U v := by
  obtain ⟨k, hk0, hk1, h0, h1⟩ := h
  refine ⟨fun i => ∑ j, k i j * v j, ⟨fun i => ?_, ?_, ?_⟩, ?_⟩
  · exact U.levels_convex.sum_mem (fun j _ => hk0 i j) (hk1 i) fun j _ => hv.1 j
  · rw [← garble_sum h0, ← garble_sum h1]; exact hv.2.1
  · rw [← garble_sum h1]; exact hv.2.2
  · unfold levelCost
    rw [garble_sum h1 fun j => U.h (v j)]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (P.p1_nonneg i)
    exact U.h_convex.map_sum_le (fun j _ => hk0 i j) (hk1 i) fun j _ => hv.1 j

/-- **Proposition 4.8** (Laffont-Martimort, p. 170; Gjesdal, Grossman and Hart). If `P` is
sufficient for `Q` in the sense of Blackwell and effort can be induced under `Q`, it can be induced
under `P` and `C^SB(P) ≤ C^SB(Q)`. Zero probabilities are allowed, and optimal contracts need not
exist; the only regularity is that `h(U₀ + ψ)` is defined. -/
theorem proposition_4_8 (h : P.Blackwell Q) (hl : U0 + psi ∈ U.levels)
    (hf : ∃ v, Q.LevelFeasible U U0 psi v) :
    (∃ v, P.LevelFeasible U U0 psi v) ∧ P.WeaklyMoreEfficient Q U U0 psi := by
  obtain ⟨v, hv⟩ := hf
  obtain ⟨w, hw, -⟩ := equation_4_54 h hv
  refine ⟨⟨w, hw⟩, le_csInf ⟨_, v, hv, rfl⟩ ?_⟩
  rintro K ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hyx⟩ := equation_4_54 h hx
  exact (csInf_le (costs_bddBelow hl) ⟨y, hy, rfl⟩).trans hyx

/-- **Proposition 4.8 for optimal contracts**: the optimal expected payment under `P` is at most
that under `Q`. -/
theorem proposition_4_8_optimal (h : P.Blackwell Q) {s : ι → ℝ} {t : κ → ℝ}
    (hs : P.IsCostMin U U0 psi s) (ht : Q.IsCostMin U U0 psi t) :
    ∑ i, P.p1 i * s i ≤ ∑ j, Q.p1 j * t j := by
  obtain ⟨w, hw, hle⟩ := equation_4_54 h ht.1.levels
  have := ((isCostMin_iff hs.1.1).1 hs).2 w hw
  rw [levelCost_u hs.1.1] at this
  rw [levelCost_u ht.1.1] at hle
  exact this.trans hle

/-- The value of an information structure in a decision problem with two states (effort or none) and
actions `a`: `w0 a`, `w1 a` are the payoffs in the two states, times their prior probabilities, and
the action is chosen after the outcome is observed. -/
noncomputable def decisionValue {α : Type*} [Fintype α] [Nonempty α] (P : InfoStructure ι)
    (w0 w1 : α → ℝ) : ℝ :=
  ∑ i, Finset.univ.sup' Finset.univ_nonempty fun a => w0 a * P.p0 i + w1 a * P.p1 i

/-- A sufficient structure has a higher value in every decision problem (p. 170). -/
theorem decisionValue_le (h : P.Blackwell Q) {α : Type*} [Fintype α] [Nonempty α]
    (w0 w1 : α → ℝ) : Q.decisionValue w0 w1 ≤ P.decisionValue w0 w1 := by
  obtain ⟨k, hk0, hk1, h0, h1⟩ := h
  set M : ι → ℝ := fun i =>
    Finset.univ.sup' Finset.univ_nonempty fun a => w0 a * P.p0 i + w1 a * P.p1 i with hM
  have h2 : Q.decisionValue w0 w1 ≤ ∑ j, ∑ i, k i j * M i := by
    refine Finset.sum_le_sum fun j _ => Finset.sup'_le _ _ fun a _ => ?_
    rw [h0, h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (Finset.le_sup'
      (fun a => w0 a * P.p0 i + w1 a * P.p1 i) (Finset.mem_univ a)) (hk0 i j)
    simp only [hM]; linarith
  refine h2.trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hk1, one_mul]

/-- The probability vectors on a finite set. -/
def probVectors (κ : Type*) [Fintype κ] : Set (κ → ℝ) := {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1}

theorem probVectors_convex (κ : Type*) [Fintype κ] : Convex ℝ (probVectors κ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j => add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2, mul_one, hab]

theorem probVectors_compact (κ : Type*) [Fintype κ] : IsCompact (probVectors κ) := by
  have h1 : IsClosed (probVectors κ) := by
    refine IsClosed.inter ?_ ?_
    · have : {x : κ → ℝ | ∀ j, 0 ≤ x j} = ⋂ j, {x | 0 ≤ x j} := by ext x; simp
      change IsClosed {x : κ → ℝ | ∀ j, 0 ≤ x j}
      rw [this]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    · have c : Continuous fun x : κ → ℝ => ∑ j, x j := by fun_prop
      exact isClosed_eq c continuous_const
  refine (isCompact_univ_pi fun _ : κ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    h1 fun x hx j _ => ⟨hx.1 j, ?_⟩
  rw [← hx.2]
  exact Finset.single_le_sum (fun l _ => hx.1 l) (Finset.mem_univ j)

/-- The outcome distributions that can be obtained from `P` by garbling form a compact convex
set. -/
theorem garblings_closed_convex (P : InfoStructure ι) (κ : Type*) [Fintype κ] :
    let T : (ι → κ → ℝ) → (κ → ℝ) × (κ → ℝ) := fun k =>
      (fun j => ∑ i, P.p0 i * k i j, fun j => ∑ i, P.p1 i * k i j)
    let A := T '' Set.univ.pi fun _ : ι => probVectors κ
    IsClosed A ∧ Convex ℝ A := by
  intro T A
  have hc : IsCompact (Set.univ.pi fun _ : ι => probVectors κ) :=
    isCompact_univ_pi fun _ => probVectors_compact κ
  have hT : Continuous T := by fun_prop
  refine ⟨(hc.image hT).isClosed, ?_⟩
  refine (convex_pi fun _ _ => probVectors_convex κ).is_linear_image ⟨fun x y => ?_, fun c x => ?_⟩
  · ext j <;> simp [T, mul_add, Finset.sum_add_distrib]
  · ext j <;> simp only [T, Pi.smul_apply, smul_eq_mul, Prod.smul_mk, Finset.mul_sum] <;>
      exact Finset.sum_congr rfl fun i _ => by ring

/-- **Blackwell's theorem for two states** (p. 170). `P` is sufficient for `Q` if and only if `P`
has at least the value of `Q` in every finite decision problem; decision problems with one action
per outcome of `Q` are enough. -/
theorem claim_4_blackwell_decision [Nonempty κ] :
    P.Blackwell Q ↔ ∀ w0 w1 : κ → ℝ, Q.decisionValue w0 w1 ≤ P.decisionValue w0 w1 := by
  classical
  refine ⟨fun h w0 w1 => decisionValue_le h w0 w1, fun h => ?_⟩
  obtain ⟨hclosed, hconv⟩ := garblings_closed_convex P κ
  set T : (ι → κ → ℝ) → (κ → ℝ) × (κ → ℝ) := fun k =>
    (fun j => ∑ i, P.p0 i * k i j, fun j => ∑ i, P.p1 i * k i j) with hTdef
  by_cases hmem : (Q.p0, Q.p1) ∈ T '' Set.univ.pi fun _ : ι => probVectors κ
  · obtain ⟨k, hk, hkT⟩ := hmem
    rw [Prod.ext_iff] at hkT
    exact ⟨k, fun i j => (hk i (Set.mem_univ i)).1 j, fun i => (hk i (Set.mem_univ i)).2,
      fun j => (congrFun hkT.1 j).symm, fun j => (congrFun hkT.2 j).symm⟩
  · exfalso
    obtain ⟨f, c, hfA, hfQ⟩ := geometric_hahn_banach_closed_point hconv hclosed hmem
    set w0 : κ → ℝ := fun j => f (fun l => if j = l then 1 else 0, 0) with hw0
    set w1 : κ → ℝ := fun j => f (0, fun l => if j = l then 1 else 0) with hw1
    have hf : ∀ q0 q1 : κ → ℝ, f (q0, q1) = ∑ j, (w0 j * q0 j + w1 j * q1 j) := by
      intro q0 q1
      have e : ((q0, q1) : (κ → ℝ) × (κ → ℝ)) = (q0, 0) + (0, q1) := by simp
      have e0 := ((f : (κ → ℝ) × (κ → ℝ) →ₗ[ℝ] ℝ) ∘ₗ
        LinearMap.inl ℝ (κ → ℝ) (κ → ℝ)).pi_apply_eq_sum_univ q0
      have e1 := ((f : (κ → ℝ) × (κ → ℝ) →ₗ[ℝ] ℝ) ∘ₗ
        LinearMap.inr ℝ (κ → ℝ) (κ → ℝ)).pi_apply_eq_sum_univ q1
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
        ContinuousLinearMap.coe_coe, smul_eq_mul] at e0 e1
      rw [e, map_add, e0, e1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [hw0, hw1]; ring
    -- the best garbling follows the best action
    have hbest : ∀ i, ∃ a, Finset.univ.sup' Finset.univ_nonempty
        (fun a => w0 a * P.p0 i + w1 a * P.p1 i) = w0 a * P.p0 i + w1 a * P.p1 i := by
      intro i
      obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun a => w0 a * P.p0 i + w1 a * P.p1 i)
      exact ⟨a, ha⟩
    choose a ha using hbest
    let k : ι → κ → ℝ := fun i j => if a i = j then 1 else 0
    have hk : k ∈ Set.univ.pi fun _ : ι => probVectors κ := fun i _ =>
      ⟨fun j => by by_cases hj : a i = j <;> simp [k, hj], by simp [k]⟩
    have h1 := hfA _ ⟨k, hk, rfl⟩
    have hval : f (T k) = P.decisionValue w0 w1 := by
      simp only [hTdef]
      rw [hf]
      unfold decisionValue
      simp only [ha, Finset.mul_sum]
      simp only [← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (a i)]
      · simp [k]
      · intro j _ hj; simp [k, hj.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : f (Q.p0, Q.p1) ≤ Q.decisionValue w0 w1 := by
      rw [hf]
      exact Finset.sum_le_sum fun j _ => Finset.le_sup'
        (fun a => w0 a * Q.p0 j + w1 a * Q.p1 j) (Finset.mem_univ j)
    have := h w0 w1
    linarith

/-- **The likelihood ratio of `P` is a mean-preserving spread of that of `Q`**, both distributed as
with effort: there is a joint distribution of the outcomes of `P` and `Q` under which the
likelihood ratio of `P` has conditional mean equal to that of `Q`. This is what
"`ratio of P = ratio of Q + z`, with `E[z | outcome of Q] = 0`" means (p. 171). -/
def LRSpread (P : InfoStructure ι) (Q : InfoStructure κ) : Prop :=
  ∃ m : ι → κ → ℝ, (∀ i j, 0 ≤ m i j) ∧ (∀ i, ∑ j, m i j = P.p1 i) ∧
    (∀ j, ∑ i, m i j = Q.p1 j) ∧ ∀ j, ∑ i, m i j * (P.lr i - Q.lr j) = 0

/-- The same ordering through expectations of convex functions. -/
def LRConvexOrder (P : InfoStructure ι) (Q : InfoStructure κ) : Prop :=
  ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ →
    ∑ j, Q.p1 j * φ (Q.lr j) ≤ ∑ i, P.p1 i * φ (P.lr i)

theorem p1_mul_one_sub_lr (P : InfoStructure ι) {i : ι} (h : 0 < P.p1 i) :
    P.p1 i * (1 - P.lr i) = P.p0 i := by
  rw [mul_sub, P.p1_mul_lr h]; unfold dp; ring

/-- The value of an information structure in terms of its likelihood ratio: the expectation of a
convex function of it. -/
theorem decisionValue_eq_lr {α : Type*} [Fintype α] [Nonempty α] (P : InfoStructure ι)
    (hP : ∀ i, 0 < P.p1 i) (w0 w1 : α → ℝ) :
    P.decisionValue w0 w1 = ∑ i, P.p1 i *
      Finset.univ.sup' Finset.univ_nonempty fun a => w0 a * (1 - P.lr i) + w1 a := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∀ a, w0 a * P.p0 i + w1 a * P.p1 i =
      P.p1 i * (w0 a * (1 - P.lr i) + w1 a) := fun a => by
    rw [← P.p1_mul_one_sub_lr (hP i)]; ring
  simp only [e]
  refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) ?_
  · exact mul_le_mul_of_nonneg_left (Finset.le_sup'
      (fun a => w0 a * (1 - P.lr i) + w1 a) (Finset.mem_univ a)) (hP i).le
  · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a => w0 a * (1 - P.lr i) + w1 a)
    rw [ha]
    exact Finset.le_sup' (fun a => P.p1 i * (w0 a * (1 - P.lr i) + w1 a)) (Finset.mem_univ a)

/-- **With two effort levels Kim's criterion is Blackwell's** (p. 171). When all outcomes are
possible with effort, the following are equivalent: `P` is sufficient for `Q`; the likelihood ratio
of `P` is a mean-preserving spread of that of `Q`; it is larger in the convex order. In particular
Blackwell sufficiency **does** imply the spread property, contrary to the remark on p. 171. -/
theorem kim_tfae (hP : ∀ i, 0 < P.p1 i) (hQ : ∀ j, 0 < Q.p1 j) :
    (P.Blackwell Q ↔ P.LRSpread Q) ∧ (P.LRSpread Q ↔ P.LRConvexOrder Q) := by
  have hκ : Nonempty κ := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have := Q.p1_sum
    rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  have h12 : P.Blackwell Q → P.LRSpread Q := by
    rintro ⟨k, hk0, hk1, h0, h1⟩
    refine ⟨fun i j => P.p1 i * k i j, fun i j => mul_nonneg (hP i).le (hk0 i j), fun i => ?_,
      fun j => (h1 j).symm, fun j => ?_⟩
    · rw [← Finset.mul_sum, hk1, mul_one]
    · have e : ∀ i, P.p1 i * k i j * (P.lr i - Q.lr j) =
          (1 - Q.lr j) * (P.p1 i * k i j) - P.p0 i * k i j := fun i => by
        rw [← P.p1_mul_one_sub_lr (hP i)]; ring
      simp only [e]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← h1, ← h0, mul_comm,
        Q.p1_mul_one_sub_lr (hQ j), sub_self]
  have h23 : P.LRSpread Q → P.LRConvexOrder Q := by
    rintro ⟨m, hm0, hm1, hm2, hm3⟩ φ hφ
    have h1 : ∀ j, Q.p1 j * φ (Q.lr j) ≤ ∑ i, m i j * φ (P.lr i) := by
      intro j
      have hw : ∑ i, m i j / Q.p1 j = 1 := by
        rw [← Finset.sum_div, hm2, div_self (hQ j).ne']
      have hmean : ∑ i, m i j / Q.p1 j * P.lr i = Q.lr j := by
        have := hm3 j
        simp only [mul_sub, Finset.sum_sub_distrib] at this
        rw [← Finset.sum_mul, hm2] at this
        have e : ∑ i, m i j / Q.p1 j * P.lr i = (∑ i, m i j * P.lr i) / Q.p1 j := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [e, div_eq_iff (hQ j).ne']; linarith
      have hj := hφ.map_sum_le (t := Finset.univ) (w := fun i => m i j / Q.p1 j)
        (p := fun i => P.lr i) (fun i _ => div_nonneg (hm0 i j) (hQ j).le) hw
        fun i _ => Set.mem_univ _
      simp only [smul_eq_mul] at hj
      rw [hmean] at hj
      have := mul_le_mul_of_nonneg_left hj (hQ j).le
      refine this.trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := (hQ j).ne'
      field_simp
    refine (Finset.sum_le_sum fun j _ => h1 j).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hm1]
  have h31 : P.LRConvexOrder Q → P.Blackwell Q := by
    intro h
    refine claim_4_blackwell_decision.2 fun w0 w1 => ?_
    let φ : ℝ → ℝ := fun x =>
      Finset.univ.sup' Finset.univ_nonempty fun a : κ => w0 a * (1 - x) + w1 a
    have hφ : ConvexOn ℝ Set.univ φ := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => Finset.sup'_le _ _ fun c _ => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (Finset.le_sup'
        (fun a : κ => w0 a * (1 - x) + w1 a) (Finset.mem_univ c)) ha
      have h2 := mul_le_mul_of_nonneg_left (Finset.le_sup'
        (fun a : κ => w0 a * (1 - y) + w1 a) (Finset.mem_univ c)) hb
      have hb' : b = 1 - a := by linarith
      simp only [smul_eq_mul, φ]
      refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
      rw [hb']; ring
    have h1 := h φ hφ
    rw [Q.decisionValue_eq_lr hQ, P.decisionValue_eq_lr hP]; exact h1
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩

/-- **Kim's ranking** (p. 171), in the correct direction. If the likelihood ratio of `P` is a
mean-preserving spread of that of `Q`, then `P` is weakly more efficient than `Q`, for every
utility function, reservation utility and disutility of effort. -/
theorem kim_ranking (hP : ∀ i, 0 < P.p1 i) (hQ : ∀ j, 0 < Q.p1 j) (h : P.LRSpread Q)
    (hl : U0 + psi ∈ U.levels) (hf : ∃ v, Q.LevelFeasible U U0 psi v) :
    P.WeaklyMoreEfficient Q U U0 psi :=
  (proposition_4_8 ((kim_tfae hP hQ).1.2 h) hl hf).2

end InfoStructure

/-- The cost of effort in the two-outcome model, as the cost of an information structure. -/
theorem Binary.implementationCost_eq {B : Binary} {U : Utility} {U0 : ℝ}
    (hb : (B.binding U0).InSet U.levels) :
    B.toInfo.implementationCost U U0 B.psi = B.secondBestCost U U0 := by
  rw [(Binary.isCostMin_iff_info.1 (Binary.binding_isCostMin hb)).cost_eq, B.toInfo_sum1]; rfl

/-- Two-outcome technologies used in the counterexamples: `(π₀, π₁, ψ)`. -/
def Binary.of (a b c : ℝ) (h0 : 0 ≤ a) (h1 : a < b) (h2 : b < 1) (h3 : 0 < c) : Binary :=
  ⟨a, b, c, h0, h1, h2, h3⟩

/-- `exp (n log x) = x ^ n`, for the numerical comparisons. -/
theorem exp_nat_mul_log {x : ℝ} (hx : 0 < x) (n : ℕ) : Real.exp (n * Real.log x) = x ^ n := by
  rw [Real.exp_nat_mul, Real.exp_log hx]

/-- **The direction of the comparison on p. 171 is wrong.** The book says that `π` is more
efficient than `π̂` if the likelihood ratio of `π̂` is a mean-preserving spread of that of `π`.
Here `π̂ = (1/4, 1/2)` and `π = (3/8, 1/2)`, a garbling of it: the ratio of `π̂` is a
mean-preserving spread of that of `π`, and `π` is strictly **less** efficient
(`u(t) = log(1 + t)`, `ψ = log 2`). -/
theorem kim_direction_printed_false :
    ∃ P Q : InfoStructure Bool, (∀ i, 0 < P.p1 i) ∧ (∀ i, 0 < Q.p1 i) ∧ Q.LRSpread P ∧
      Q.implementationCost logUtility 0 (Real.log 2) <
        P.implementationCost logUtility 0 (Real.log 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B := Binary.of (3 / 8) (1 / 2) (Real.log 2) (by norm_num) (by norm_num) (by norm_num) hl
  let B' := Binary.of (1 / 4) (1 / 2) (Real.log 2) (by norm_num) (by norm_num) (by norm_num) hl
  have hu : ∀ x : Pair, x.InSet logUtility.levels := fun x => ⟨Set.mem_univ _, Set.mem_univ _⟩
  refine ⟨B.toInfo, B'.toInfo, B.toInfo_p1_pos, B'.toInfo_p1_pos, ?_, ?_⟩
  · refine (InfoStructure.kim_tfae B'.toInfo_p1_pos B.toInfo_p1_pos).1.1
      ⟨fun i j => if i = j then 3 / 4 else 1 / 4, fun i j => ?_, fun i => ?_, fun j => ?_,
        fun j => ?_⟩
    · cases i <;> cases j <;> norm_num
    · cases i <;> norm_num
    · cases j <;> norm_num [B, B', Binary.of, Binary.toInfo]
    · cases j <;> norm_num [B, B', Binary.of, Binary.toInfo]
  · change B'.toInfo.implementationCost logUtility 0 B'.psi <
      B.toInfo.implementationCost logUtility 0 B.psi
    rw [Binary.implementationCost_eq (hu _), Binary.implementationCost_eq (hu _),
      secondBestCost_log, secondBestCost_log]
    have e1 : (B.binding 0).hi = (5 : ℕ) * Real.log 2 := by
      simp only [B, Binary.binding, Binary.of, Binary.dp]; push_cast; ring
    have e2 : (B'.binding 0).hi = (3 : ℕ) * Real.log 2 := by
      simp only [B', Binary.binding, Binary.of, Binary.dp]; push_cast; ring
    have e3 : (B'.binding 0).lo ≤ 0 := by
      have : (B'.binding 0).lo = -Real.log 2 := by
        simp only [B', Binary.binding, Binary.of, Binary.dp]; ring
      linarith
    rw [e1, e2, exp_nat_mul_log (by norm_num), exp_nat_mul_log (by norm_num)]
    have h1 := Real.exp_le_one_iff.2 e3
    have h2 := Real.exp_pos (B.binding 0).lo
    simp only [B, B', Binary.of] at h1 h2 ⊢
    norm_num
    linarith

/-- The two technologies `(1/2, 3/4)` and `(1/6, 1/2)` with `ψ = 2 log (11/10)`: the second is
cheaper when `u(t) = log(1 + t)`. -/
theorem cost_example (h : 0 < 2 * Real.log (11 / 10)) :
    (Binary.of (1 / 6) (1 / 2) _ (by norm_num) (by norm_num) (by norm_num) h).secondBestCost
        logUtility 0 <
      (Binary.of (1 / 2) (3 / 4) _ (by norm_num) (by norm_num) (by norm_num) h).secondBestCost
        logUtility 0 := by
  set B := Binary.of (1 / 2) (3 / 4) _ (by norm_num) (by norm_num) (by norm_num) h
  set B' := Binary.of (1 / 6) (1 / 2) _ (by norm_num) (by norm_num) (by norm_num) h
  have hx : (0 : ℝ) < 11 / 10 := by norm_num
  rw [secondBestCost_log, secondBestCost_log]
  have e1 : (B.binding 0).hi = (4 : ℕ) * Real.log (11 / 10) := by
    simp only [B, Binary.binding, Binary.of, Binary.dp]; push_cast; ring
  have e2 : (B.binding 0).lo = -((4 : ℕ) * Real.log (11 / 10)) := by
    simp only [B, Binary.binding, Binary.of, Binary.dp]; push_cast; ring
  have e3 : (B'.binding 0).hi = (5 : ℕ) * Real.log (11 / 10) := by
    simp only [B', Binary.binding, Binary.of, Binary.dp]; push_cast; ring
  have e4 : (B'.binding 0).lo = -((1 : ℕ) * Real.log (11 / 10)) := by
    simp only [B', Binary.binding, Binary.of, Binary.dp]; push_cast; ring
  rw [e1, e2, e3, e4, Real.exp_neg, Real.exp_neg, exp_nat_mul_log hx, exp_nat_mul_log hx,
    exp_nat_mul_log hx]
  simp only [B, B', Binary.of]
  norm_num

/-- **The formula on p. 171 is wrong as printed.** It asks that
`(π̂ᵢ₁ - π̂ᵢ₀) / π̂ᵢ₁ = (πᵢ₁ - πᵢ₀) / πᵢ₀ + zᵢ` with `∑ zᵢ = 0` (denominator `πᵢ₀`, and an
unweighted sum), and concludes that `π` is more efficient. With `π = (1/2, 3/4)` and
`π̂ = (1/6, 1/2)` the condition holds, but `π̂` is strictly more efficient. -/
theorem kim_formula_printed_false :
    ∃ (P Q : InfoStructure Bool) (z : Bool → ℝ) (psi : ℝ), 0 < psi ∧ (∀ i, 0 < P.p1 i) ∧
      (∀ i, 0 < P.p0 i) ∧ (∀ i, 0 < Q.p1 i) ∧
      (∀ i, Q.lr i = (P.p1 i - P.p0 i) / P.p0 i + z i) ∧ ∑ i, z i = 0 ∧
      Q.implementationCost logUtility 0 psi < P.implementationCost logUtility 0 psi := by
  have h : 0 < 2 * Real.log (11 / 10) := mul_pos two_pos (Real.log_pos (by norm_num))
  let B := Binary.of (1 / 2) (3 / 4) _ (by norm_num) (by norm_num) (by norm_num) h
  let B' := Binary.of (1 / 6) (1 / 2) _ (by norm_num) (by norm_num) (by norm_num) h
  have hu : ∀ x : Pair, x.InSet logUtility.levels := fun x => ⟨Set.mem_univ _, Set.mem_univ _⟩
  refine ⟨B.toInfo, B'.toInfo, fun i => B'.toInfo.lr i -
    (B.toInfo.p1 i - B.toInfo.p0 i) / B.toInfo.p0 i, _, h, B.toInfo_p1_pos, fun i => ?_,
    B'.toInfo_p1_pos, fun i => by ring, ?_, ?_⟩
  · cases i <;> norm_num [B, Binary.of, Binary.toInfo]
  · rw [Fintype.sum_bool]
    norm_num [B, B', InfoStructure.lr, Binary.of, Binary.toInfo]
  · change B'.toInfo.implementationCost logUtility 0 B'.psi <
      B.toInfo.implementationCost logUtility 0 B.psi
    rw [Binary.implementationCost_eq (hu _), Binary.implementationCost_eq (hu _)]
    exact cost_example h

/-- **The converse of Proposition 4.8 fails** (p. 171, "the reverse is not true"): for the agent
`u(t) = log(1 + t)` with `ψ = 2 log (11/10)`, `(1/6, 1/2)` is strictly more efficient than
`(1/2, 3/4)` but not sufficient for it. -/
theorem claim_4_8_converse_false :
    ∃ (P Q : InfoStructure Bool) (psi : ℝ), 0 < psi ∧ (∀ i, 0 < P.p1 i) ∧ (∀ i, 0 < Q.p1 i) ∧
      P.implementationCost logUtility 0 psi < Q.implementationCost logUtility 0 psi ∧
      ¬ P.Blackwell Q := by
  have h : 0 < 2 * Real.log (11 / 10) := mul_pos two_pos (Real.log_pos (by norm_num))
  let B := Binary.of (1 / 2) (3 / 4) _ (by norm_num) (by norm_num) (by norm_num) h
  let B' := Binary.of (1 / 6) (1 / 2) _ (by norm_num) (by norm_num) (by norm_num) h
  have hu : ∀ x : Pair, x.InSet logUtility.levels := fun x => ⟨Set.mem_univ _, Set.mem_univ _⟩
  refine ⟨B'.toInfo, B.toInfo, _, h, B'.toInfo_p1_pos, B.toInfo_p1_pos, ?_, ?_⟩
  · change B'.toInfo.implementationCost logUtility 0 B'.psi <
      B.toInfo.implementationCost logUtility 0 B.psi
    rw [Binary.implementationCost_eq (hu _), Binary.implementationCost_eq (hu _)]
    exact cost_example h
  · rintro ⟨k, hk0, -, h0, h1⟩
    have e0 := h0 false
    have e1 := h1 false
    rw [Fintype.sum_bool] at e0 e1
    norm_num [B, B', Binary.of, Binary.toInfo] at e0 e1
    linarith [hk0 true false, hk0 false false]

end Incentives.MoralHazard

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Efficiency wages, sharecropping and wholesale contracts

Laffont and Martimort, Sections 4.9.1-4.9.3 (pp. 171-174).

* `claim_4_efficiency_wage`: the efficiency wage `ψ / Δπ` is the unique optimal scheme, and effort
  is induced exactly when `Δπ ΔV ≥ π₁ ψ / Δπ`; `claim_4_efficiency_wage_printed_false` refutes the
  threshold `π₀ ψ / Δπ` printed on p. 172.
* `equation_4_60_4_61`, `equation_4_62_4_64`, `equation_4_65_4_66`: the second-best sharecropping
  contract, the optimal linear sharing rule and their comparison; `claim_4_sharecropping_fixed_fee`.
* `claim_4_wholesale`: transfers and retail prices separate; `claim_4_wholesale_foc`,
  `claim_4_wholesale_price_exists`: the pricing rule `p + D(p) / D'(p) = c`.
-/

namespace Incentives.MoralHazard

open Binary

/-- **The efficiency wage** (Section 4.9.1, pp. 171-172). For a risk-neutral agent protected by
limited liability, the scheme `t̲ = 0`, `t̄ = ψ / Δπ` is the unique optimal scheme subject to
(4.57)-(4.59); the limited-liability constraint (4.59) binds; the agent keeps the rent `π₀ ψ / Δπ`
out of the return `V`; and the firm induces effort if and only if `Δπ ΔV ≥ π₁ ψ / Δπ`. -/
theorem claim_4_efficiency_wage (B : Binary) (V : Pair) :
    B.IsOptimalInducing (limitedLiability 0) 0 V ⟨B.psi / B.dp, 0⟩ ∧
    (∀ c, B.IsOptimalInducing (limitedLiability 0) 0 V c → c = ⟨B.psi / B.dp, 0⟩) ∧
    0 < B.psi / B.dp ∧
    (⟨B.psi / B.dp, 0⟩ : Pair).mean B.p1 - B.psi = B.p0 * B.psi / B.dp ∧
    ((∃ c, B.IsSecondBest (limitedLiability 0) 0 V true c) ↔
      B.p1 * B.psi / B.dp ≤ B.benefit V) := by
  have hc : B.llContract 0 = ⟨B.psi / B.dp, 0⟩ := by simp [llContract]
  have h0 := (proposition_4_2_rent_printed_false B).1
  obtain ⟨h1, h2, -, -, h5, -⟩ := (proposition_4_2 B 0).2 h0
  obtain ⟨-, -, h6, -⟩ := equation_4_22_4_23 B V
  rw [hc] at h1 h2 h5
  refine ⟨(isOptimalInducing_iff _ _ _ _ _).2 h1, fun c hcc => h2 c
    ((isOptimalInducing_iff _ _ _ _ _).1 hcc), B.spread_pos, ?_, h6⟩
  rw [h5]; ring

/-- **The threshold printed on p. 172 is wrong.** It says that the firm induces effort when
`Δπ ΔV ≥ π₀ ψ / Δπ`; but between `π₀ ψ / Δπ` and `π₁ ψ / Δπ` the firm prefers no effort. -/
theorem claim_4_efficiency_wage_printed_false (B : Binary) :
    ∃ V : Pair, B.p0 * B.psi / B.dp ≤ B.benefit V ∧
      ¬ ∃ c, B.IsSecondBest (limitedLiability 0) 0 V true c := by
  have hd := B.dp_pos.ne'
  have hb : B.benefit ⟨B.p0 * B.psi / B.dp / B.dp, 0⟩ = B.p0 * B.psi / B.dp := by
    unfold benefit; rw [sub_zero, mul_div_cancel₀ _ hd]
  refine ⟨_, hb.ge, fun h => ?_⟩
  have := (claim_4_efficiency_wage B _).2.2.2.2.1 h
  rw [hb] at this
  exact absurd this (not_le.2 (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right B.p0_lt_p1 B.psi_pos) B.dp_pos))

/-- **(4.60)-(4.61)** (p. 172): the landlord's and the tenant's expected payoffs in the second-best
sharecropping contract `(ψ / Δπ, 0)`. -/
theorem equation_4_60_4_61 (B : Binary) (q : Pair) :
    let c : Pair := ⟨B.psi / B.dp, 0⟩
    B.IsOptimalInducing (limitedLiability 0) 0 q c ∧
      B.profit q true c = B.p1 * q.hi + (1 - B.p1) * q.lo - B.p1 * B.psi / B.dp ∧
      B.agentUtility riskNeutral c true = B.p0 * B.psi / B.dp := by
  intro c
  obtain ⟨h1, -, -, h4, -⟩ := claim_4_efficiency_wage B q
  refine ⟨h1, ?_, h4⟩
  simp only [profit, prob, ite_true, c]; ring

/-- The share contract `α q` (p. 173). -/
def shareContract (a : ℝ) (q : Pair) : Pair := q.map (a * ·)

/-- **(4.62)-(4.64)** (p. 173). Let `q̲ ≥ 0`. A share `α` satisfies the incentive and participation
constraints exactly when `α ≥ α^SB = ψ / (Δπ Δq)`; it then respects limited liability; `α^SB` is
the unique optimal share; the participation constraint (4.63) is slack at `α^SB` unless output is
zero without effort; and `α^SB < 1` exactly when `Δπ Δq > ψ`. -/
theorem equation_4_62_4_64 (B : Binary) {q : Pair} (hlo : 0 ≤ q.lo) (hq : q.lo < q.hi) :
    let aSB := B.psi / (B.dp * (q.hi - q.lo))
    (∀ a, (a * q.mean B.p0 ≤ a * q.mean B.p1 - B.psi ∧ 0 ≤ a * q.mean B.p1 - B.psi) ↔
      aSB ≤ a) ∧
    (∀ a, aSB ≤ a → B.IncentiveFeasible (limitedLiability 0) 0 (shareContract a q)) ∧
    (∀ a, aSB ≤ a → (1 - a) * q.mean B.p1 ≤ (1 - aSB) * q.mean B.p1 ∧
      ((1 - a) * q.mean B.p1 = (1 - aSB) * q.mean B.p1 → a = aSB)) ∧
    aSB * q.mean B.p1 - B.psi = aSB * q.mean B.p0 ∧
    (aSB < 1 ↔ B.psi < B.dp * (q.hi - q.lo)) := by
  intro aSB
  have hd := B.dp_pos
  have hD : 0 < B.dp * (q.hi - q.lo) := mul_pos hd (sub_pos.2 hq)
  have hdm : q.mean B.p1 - q.mean B.p0 = B.dp * (q.hi - q.lo) := q.mean_sub_mean _ _
  have hm0 : 0 ≤ q.mean B.p0 := add_nonneg (mul_nonneg B.p0_nonneg (hlo.trans hq.le))
    (mul_nonneg (sub_pos.2 B.p0_lt_one).le hlo)
  have hm1 : 0 < q.mean B.p1 := by linarith
  have ha0 : 0 < aSB := div_pos B.psi_pos hD
  have haD : aSB * (B.dp * (q.hi - q.lo)) = B.psi := div_mul_cancel₀ _ hD.ne'
  have key : ∀ a, (a * q.mean B.p0 ≤ a * q.mean B.p1 - B.psi ∧ 0 ≤ a * q.mean B.p1 - B.psi) ↔
      aSB ≤ a := by
    intro a
    have e : a * q.mean B.p1 - a * q.mean B.p0 = a * (B.dp * (q.hi - q.lo)) := by
      rw [← hdm]; ring
    constructor
    · rintro ⟨h1, -⟩
      rw [div_le_iff₀ hD]; linarith
    · intro h
      have h1 : B.psi ≤ a * (B.dp * (q.hi - q.lo)) := (div_le_iff₀ hD).1 h
      have h2 := mul_nonneg (ha0.le.trans h) hm0
      exact ⟨by linarith, by linarith⟩
  refine ⟨key, fun a ha => ?_, fun a ha => ⟨?_, fun h => ?_⟩, ?_, div_lt_one hD⟩
  · have ha' := ha0.le.trans ha
    obtain ⟨h1, h2⟩ := (key a).2 ha
    have e : ∀ p, (shareContract a q).mean p = a * q.mean p := fun p => by
      simp only [shareContract, Pair.map, Pair.mean]; ring
    refine ll_feasible_iff.2 ⟨by rw [e, e]; exact h1, by rw [e]; exact h2, ?_, ?_⟩
    · rw [neg_zero]; exact mul_nonneg ha' (hlo.trans hq.le)
    · rw [neg_zero]; exact mul_nonneg ha' hlo
  · exact mul_le_mul_of_nonneg_right (by linarith) hm1.le
  · linarith [mul_right_cancel₀ hm1.ne' h]
  · linarith [mul_sub aSB (q.mean B.p1) (q.mean B.p0), hdm ▸ haD]

/-- **"High-powered incentives"** (p. 173): the optimal share rises with the disutility of effort
and falls with the gain from effort `Δπ Δq`. -/
theorem claim_4_share_comparative_statics {psi psi' g g' : ℝ} (hpsi : 0 < psi) (hg : 0 < g) :
    (psi < psi' → psi / g < psi' / g) ∧ (g < g' → psi / g' < psi / g) :=
  ⟨fun h => div_lt_div_of_pos_right h hg, fun h => div_lt_div_of_pos_left hpsi hg h⟩

/-- **(4.65)-(4.66) and the comparison on p. 173.** With the optimal share the landlord gets
(4.65) and the tenant (4.66). Compared with the second best (4.60)-(4.61), the amount
`q̲ ψ / (Δq Δπ) ≥ 0` passes from the landlord to the tenant; it is positive exactly when `q̲ > 0`
(for `q̲ = 0` the linear contract **is** the second-best contract). -/
theorem equation_4_65_4_66 (B : Binary) {q : Pair} (hlo : 0 ≤ q.lo) (hq : q.lo < q.hi) :
    let aSB := B.psi / (B.dp * (q.hi - q.lo))
    let gain := q.lo * B.psi / ((q.hi - q.lo) * B.dp)
    B.profit q true (shareContract aSB q) =
      q.mean B.p1 - q.mean B.p1 / (q.hi - q.lo) * (B.psi / B.dp) ∧
    B.agentUtility riskNeutral (shareContract aSB q) true =
      q.mean B.p0 / (q.hi - q.lo) * (B.psi / B.dp) ∧
    B.profit q true (shareContract aSB q) = B.profit q true ⟨B.psi / B.dp, 0⟩ - gain ∧
    B.agentUtility riskNeutral (shareContract aSB q) true =
      B.agentUtility riskNeutral ⟨B.psi / B.dp, 0⟩ true + gain ∧
    0 ≤ gain ∧ (0 < gain ↔ 0 < q.lo) ∧
    (q.lo = 0 → shareContract aSB q = ⟨B.psi / B.dp, 0⟩) := by
  intro aSB gain
  have hd := B.dp_pos
  have hD := sub_pos.2 hq
  have hd' : B.p1 - B.p0 ≠ 0 := hd.ne'
  have hD' := hD.ne'
  have hpos : 0 < B.psi / ((q.hi - q.lo) * B.dp) := div_pos B.psi_pos (mul_pos hD hd)
  have eg : gain = q.lo * (B.psi / ((q.hi - q.lo) * B.dp)) := mul_div_assoc _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun h => ?_⟩
  · simp only [profit, prob, ite_true, shareContract, Pair.map, Pair.mean, aSB, dp]
    field_simp
  · simp only [agentUtility, disutility, prob, ite_true, shareContract, Pair.map, Pair.mean, aSB,
      dp, riskNeutral, id_eq]
    field_simp; ring
  · simp only [profit, prob, ite_true, shareContract, Pair.map, aSB, gain, dp]
    field_simp; ring
  · simp only [agentUtility, disutility, prob, ite_true, shareContract, Pair.map, Pair.mean, aSB,
      gain, dp, riskNeutral, id_eq]
    field_simp; ring
  · rw [eg]; exact mul_nonneg hlo hpos.le
  · rw [eg]; exact mul_pos_iff_of_pos_right hpos
  · ext
    · simp only [shareContract, Pair.map, aSB, dp]
      rw [h]
      rw [h, sub_zero] at hD'
      rw [sub_zero]; field_simp
    · simp only [shareContract, Pair.map]
      rw [h, mul_zero]

/-- **A linear contract with a fixed fee** (p. 174). With the fee
`β^SB = (π₀ q̄ + (1 - π₀) q̲) / Δq · ψ / Δπ` the contract `α^SB q - β^SB` is the first-best contract
(4.12)-(4.13): the tenant works and gets no rent. It pays `-π₀ ψ / Δπ` in the bad state, so when
`π₀ > 0` it **violates** the limited-liability constraint of this section: the claim on p. 174
needs the tenant to have resources of his own. -/
theorem claim_4_sharecropping_fixed_fee (B : Binary) {q : Pair} (hq : q.lo < q.hi) :
    let c : Pair := (shareContract (B.psi / (B.dp * (q.hi - q.lo))) q).map
      (· - q.mean B.p0 / (q.hi - q.lo) * (B.psi / B.dp))
    c = B.binding 0 ∧ B.IncentiveFeasible riskNeutral 0 c ∧
      B.agentUtility riskNeutral c true = 0 ∧ c.lo = -(B.p0 / B.dp * B.psi) ∧
      (0 < B.p0 → ¬ B.IncentiveFeasible (limitedLiability 0) 0 c) := by
  intro c
  have hd' : B.p1 - B.p0 ≠ 0 := B.dp_pos.ne'
  have hD' := (sub_pos.2 hq).ne'
  have hc : c = B.binding 0 := by
    ext
    · simp only [c, shareContract, Pair.map, Pair.mean, binding, dp]; field_simp; ring
    · simp only [c, shareContract, Pair.map, Pair.mean, binding, dp]; field_simp; ring
  have hlo : c.lo = -(B.p0 / B.dp * B.psi) := by
    rw [hc]; simp only [binding, dp]; field_simp; ring
  refine ⟨hc, ?_, ?_, hlo, fun h0 hf => ?_⟩
  · rw [hc]; exact (rn_binding_cost_min B 0).1.1
  · rw [hc]
    have := B.binding_mean 0
    change (B.binding 0).mean B.p1 - B.psi = 0
    linarith
  · have h1 := (ll_feasible_iff.1 hf).2.2.2
    have := mul_pos (div_pos h0 B.dp_pos) B.psi_pos
    rw [hlo] at h1
    linarith

/-- The manufacturer's expected profit (p. 174) from retail prices `p` and transfers `t`, when
demand is `Dhi` with probability `π₁` and `Dlo` otherwise and the unit cost is `c`. -/
def wholesaleProfit (B : Binary) (Dhi Dlo : ℝ → ℝ) (c : ℝ) (p t : Pair) : ℝ :=
  B.profit ⟨(p.hi - c) * Dhi p.hi, (p.lo - c) * Dlo p.lo⟩ true t

/-- **Wholesale contracts** (Section 4.9.3, p. 174). Prices range over a set `A`. A contract is
optimal among all incentive-feasible ones exactly when its transfers are second-best optimal
((4.32)-(4.33)) and each retail price maximizes the profit `(p - c) D(p)` in its state: moral hazard
does not distort retail prices. -/
theorem claim_4_wholesale {B : Binary} {U : Utility} {U0 : ℝ} (Dhi Dlo : ℝ → ℝ) (c : ℝ)
    {A : Set ℝ} {p t : Pair} (hp : p.InSet A) :
    (B.IncentiveFeasible U U0 t ∧ ∀ p' t' : Pair, p'.InSet A → B.IncentiveFeasible U U0 t' →
      wholesaleProfit B Dhi Dlo c p' t' ≤ wholesaleProfit B Dhi Dlo c p t) ↔
    B.IsCostMin U U0 t ∧ (∀ x ∈ A, (x - c) * Dhi x ≤ (p.hi - c) * Dhi p.hi) ∧
      ∀ x ∈ A, (x - c) * Dlo x ≤ (p.lo - c) * Dlo p.lo := by
  have e : ∀ p t : Pair, wholesaleProfit B Dhi Dlo c p t =
      B.p1 * ((p.hi - c) * Dhi p.hi) + (1 - B.p1) * ((p.lo - c) * Dlo p.lo) - t.mean B.p1 := by
    intro p t
    simp only [wholesaleProfit, profit, prob, ite_true, Pair.mean]; ring
  have h1 := B.p1_pos
  have h2 := sub_pos.2 B.p1_lt_one
  simp only [e]
  constructor
  · rintro ⟨hf, h⟩
    refine ⟨⟨hf, fun t' ht' => by linarith [h p t' hp ht']⟩, fun x hx => ?_, fun x hx => ?_⟩
    · have := h ⟨x, p.lo⟩ t ⟨hx, hp.2⟩ hf
      exact le_of_mul_le_mul_left (by simp only at this; linarith) h1
    · have := h ⟨p.hi, x⟩ t ⟨hp.1, hx⟩ hf
      exact le_of_mul_le_mul_left (by simp only at this; linarith) h2
  · rintro ⟨⟨hf, h⟩, h3, h4⟩
    refine ⟨hf, fun p' t' hp' ht' => ?_⟩
    have := h t' ht'
    have := mul_le_mul_of_nonneg_left (h3 _ hp'.1) h1.le
    have := mul_le_mul_of_nonneg_left (h4 _ hp'.2) h2.le
    linarith

/-- **The retail price** (p. 174): at an interior price that maximizes `(p - c) D(p)` with demand
`D` differentiable and `D'(p) ≠ 0`, `p + D(p) / D'(p) = c`, with `D = D̄` in the good state and
`D = D̲` in the bad one. -/
theorem claim_4_wholesale_foc {D : ℝ → ℝ} {c p dD : ℝ} {A : Set ℝ} (hp : p ∈ interior A)
    (hopt : ∀ x ∈ A, (x - c) * D x ≤ (p - c) * D p) (hD : HasDerivAt D dD p) (hne : dD ≠ 0) :
    p + D p / dD = c := by
  have h1 : HasDerivAt (fun x => (x - c) * D x) (1 * D p + (p - c) * dD) p :=
    ((hasDerivAt_id' p).sub_const c).mul hD
  have hmax : IsLocalMax (fun x => (x - c) * D x) p := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hp] with x hx using hopt x hx
  have h0 := hmax.hasDerivAt_eq_zero h1
  field_simp
  linarith

/-- **An optimal retail price exists** and is interior: suffices that demand is continuous and
nonnegative, vanishes above a choke price `P`, and is positive somewhere between `c` and `P`. -/
theorem claim_4_wholesale_price_exists {D : ℝ → ℝ} {c P : ℝ} (hc : 0 ≤ c) (hcont : Continuous D)
    (hnn : ∀ x, 0 ≤ D x) (hP : ∀ x, P ≤ x → D x = 0) (hpos : ∃ x, c < x ∧ x < P ∧ 0 < D x) :
    ∃ p ∈ interior (Set.Ici (0 : ℝ)), c < p ∧ p < P ∧
      ∀ x ∈ Set.Ici (0 : ℝ), (x - c) * D x ≤ (p - c) * D p := by
  obtain ⟨y, hy1, hy2, hy3⟩ := hpos
  obtain ⟨p, hpm, hpmax⟩ := (isCompact_Icc (a := c) (b := P)).exists_isMaxOn
    ⟨y, hy1.le, hy2.le⟩ (f := fun x => (x - c) * D x) (by fun_prop)
  have hval : 0 < (p - c) * D p :=
    (mul_pos (sub_pos.2 hy1) hy3).trans_le (hpmax ⟨hy1.le, hy2.le⟩)
  have h1 : c < p := lt_of_le_of_ne hpm.1 fun h => by
    rw [← h, sub_self, zero_mul] at hval; simp at hval
  have h2 : p < P := lt_of_le_of_ne hpm.2 fun h => by
    rw [h, hP P le_rfl, mul_zero] at hval; simp at hval
  refine ⟨p, by rw [interior_Ici]; exact hc.trans_lt h1, h1, h2, fun x _ => ?_⟩
  rcases le_total x c with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hnn x)).trans hval.le
  · rcases le_total x P with h' | h'
    · exact hpmax ⟨h, h'⟩
    · rw [hP x h', mul_zero]; exact hval.le

/-- An instance of the wholesale contract: linear demands `max (4 - p) 0` and `max (2 - p) 0`,
cost `1`, `u(t) = log(1 + t)`. The optimal prices are `5/2` and `3/2`, as the pricing rule says. -/
theorem claim_4_wholesale_instance (B : Binary) :
    B.IsCostMin logUtility 0 (B.bindingContract logUtility 0) ∧
    (∀ x ∈ Set.Ici (0 : ℝ), (x - 1) * max (4 - x) 0 ≤ (5 / 2 - 1) * max (4 - 5 / 2) 0) ∧
    ∀ x ∈ Set.Ici (0 : ℝ), (x - 1) * max (2 - x) 0 ≤ (3 / 2 - 1) * max (2 - 3 / 2) 0 := by
  refine ⟨(proposition_4_4_instance B 0).2.2, fun x _ => ?_, fun x _ => ?_⟩
  · rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 4 - 5 / 2)]
    rcases le_total x 4 with h | h
    · rw [max_eq_left (by linarith)]; nlinarith [sq_nonneg (x - 5 / 2)]
    · rw [max_eq_right (by linarith)]; norm_num
  · rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 2 - 3 / 2)]
    rcases le_total x 2 with h | h
    · rw [max_eq_left (by linarith)]; nlinarith [sq_nonneg (x - 3 / 2)]
    · rw [max_eq_right (by linarith)]; norm_num

end Incentives.MoralHazard

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Financial contracts

Laffont and Martimort, Section 4.9.4 (pp. 174-177). A cashless entrepreneur needs the investment
`I`; the project returns `V`, and the borrower repays `z`, keeping `t = V - z`.

* `claim_4_financial_change_of_variables`: the lender's program is that of Section 4.5.
* `equation_4_69_4_70`, `equation_4_71_corrected`, `claim_4_credit_rationing`: which investments
  are financed. The complete-information limit (4.71) must subtract the first-best cost `h(ψ)`:
  `equation_4_71_printed_false`.
* `claim_4_debt_contract`: the optimal contract with limited liability;
  `equation_4_72_reversed`: the inequality (4.72) goes the other way.
* `equation_4_73_4_75`: private benefits.
-/

namespace Incentives.MoralHazard

open Binary

/-- What the borrower keeps, state by state, after the repayments `z` (p. 175). -/
def netPayment (V z : Pair) : Pair := ⟨V.hi - z.hi, V.lo - z.lo⟩

/-- The program of the lender who induces effort (p. 175): repayments `z` that maximize the
expected repayment (net of `I`) subject to (4.67) and (4.68). `U0` is the reservation utility,
which is `0` in this section. -/
def IsOptimalLoan (B : Binary) (U : Utility) (U0 : ℝ) (V : Pair) (I : ℝ) (z : Pair) : Prop :=
  B.IncentiveFeasible U U0 (netPayment V z) ∧ ∀ z', B.IncentiveFeasible U U0 (netPayment V z') →
    z'.mean B.p1 - I ≤ z.mean B.p1 - I

/-- **The change of variables** `t = V - z` (p. 175): repayments are optimal for the lender exactly
when what they leave to the borrower solves the program of Section 4.5. -/
theorem claim_4_financial_change_of_variables {B : Binary} {U : Utility} {U0 : ℝ} {V : Pair}
    {I : ℝ} {z : Pair} : IsOptimalLoan B U U0 V I z ↔ B.IsCostMin U U0 (netPayment V z) := by
  have e : ∀ z : Pair, (netPayment V z).mean B.p1 = V.mean B.p1 - z.mean B.p1 := fun z => by
    simp only [netPayment, Pair.mean]; ring
  have inv : ∀ c : Pair, netPayment V (netPayment V c) = c := fun c => by
    ext <;> simp [netPayment]
  refine and_congr_right fun _ => ⟨fun h c hc => ?_, fun h z' hz' => ?_⟩
  · have h1 := h (netPayment V c) (by rwa [inv])
    have h2 := e (netPayment V c)
    rw [inv] at h2
    rw [e]; linarith
  · have h1 := h _ hz'
    rw [e, e] at h1; linarith

/-- **(4.69)-(4.70)** (p. 175). Suppose `Δπ ΔV ≥ C^SB`, so that the lender wants to induce effort.
The best loan gives the lender `V₁ = π₁ V̄ + (1 - π₁) V̲ - C^SB - I`, and some contract, with or
without effort, gives the lender a positive profit if and only if
`I < I^SB = π₁ V̄ + (1 - π₁) V̲ - C^SB`. -/
theorem equation_4_69_4_70 {B : Binary} {U : Utility} (hn : U.Normalized)
    (hb : (B.binding 0).InSet U.levels) {V : Pair} (hV : B.secondBestCost U 0 ≤ B.benefit V)
    (I : ℝ) :
    B.IsSecondBest U 0 V true (B.bindingContract U 0) ∧
    B.profit V true (B.bindingContract U 0) - I = V.mean B.p1 - B.secondBestCost U 0 - I ∧
    ((∃ e c, B.Induces U 0 e c ∧ 0 < B.profit V e c - I) ↔
      I < V.mean B.p1 - B.secondBestCost U 0) := by
  have h1 := (second_best_effort hn.zero_level (binding_isCostMin hb) V).2.2.1
    (by rw [← secondBestCost_eq, hn.h_zero, sub_zero]; exact hV)
  have h2 : B.profit V true (B.bindingContract U 0) = V.mean B.p1 - B.secondBestCost U 0 := by
    rw [profit_eq]; rfl
  refine ⟨h1, by rw [h2], fun ⟨e, c, hc, hpos⟩ => ?_, fun h => ⟨true, _, h1.1, ?_⟩⟩
  · have := h1.2 e c hc
    linarith
  · linarith

/-- **(4.71), corrected** (p. 175). With verifiable effort, and `Δπ ΔV ≥ h(ψ)`, some contract gives
the lender a positive profit if and only if `I < I* = π₁ V̄ + (1 - π₁) V̲ - h(ψ)`: the entrepreneur
must be compensated for the effort. The book omits `h(ψ)`. -/
theorem equation_4_71_corrected {B : Binary} {U : Utility} (hn : U.Normalized)
    (hl : B.psi ∈ U.levels) {V : Pair} (hV : U.h B.psi ≤ B.benefit V) (I : ℝ) :
    (∃ e c, B.Accepts U 0 e c ∧ 0 < B.profit V e c - I) ↔ I < V.mean B.p1 - U.h B.psi := by
  have hl' : 0 + B.psi ∈ U.levels := by rwa [zero_add]
  obtain ⟨h1, -, h3, -⟩ := first_best_effort (B := B) hn.zero_level hl' V
  obtain ⟨a1, a2, -⟩ := claim_4_first_best_contract (B := B) (U := U) hl'
  rw [hn.h_zero, sub_zero] at h3
  rw [zero_add] at h1 h3 a1 a2
  constructor
  · rintro ⟨e, c, hc, hpos⟩
    obtain ⟨c', hc'⟩ := h3.2 hV
    have k1 := hc'.2 e c hc
    have k2 := a2 c' hc'.1
    rw [profit_eq (e := true)] at k1
    simp only [prob, ite_true] at k1
    linarith
  · exact fun h => ⟨true, _, a1, by rw [h1]; linarith⟩

/-- **(4.71) is wrong as printed** (p. 175): it says that under complete information the project is
financed as soon as `I < π₁ V̄ + (1 - π₁) V̲`. For `I` between this value less `h(ψ)` and this value
no contract gives the lender a positive profit even when effort is verifiable. -/
theorem equation_4_71_printed_false {B : Binary} {U : Utility} (hn : U.Normalized)
    (hl : B.psi ∈ U.levels) {V : Pair} (hV : U.h B.psi ≤ B.benefit V) :
    ∃ I, I < V.mean B.p1 ∧ ¬ ∃ e c, B.Accepts U 0 e c ∧ 0 < B.profit V e c - I := by
  have hpos : 0 < U.h B.psi := by
    rw [← hn.h_zero]; exact (U.h_lt_iff hn.zero_level hl).2 B.psi_pos
  refine ⟨V.mean B.p1 - U.h B.psi, by linarith, fun h => ?_⟩
  exact lt_irrefl _ ((equation_4_71_corrected hn hl hV _).1 h)

/-- **Credit rationing** (p. 175). For a strictly risk-averse entrepreneur `I^SB < I*`; projects
with `I^SB ≤ I < I*` are financed when effort is verifiable but not under moral hazard, and those
are the only investments treated differently. -/
theorem claim_4_credit_rationing {B : Binary} {U : Utility} (hU : U.RiskAverse)
    (hn : U.Normalized) (hb : (B.binding 0).InSet U.levels) {V : Pair}
    (hV : B.secondBestCost U 0 ≤ B.benefit V) :
    V.mean B.p1 - B.secondBestCost U 0 < V.mean B.p1 - U.h B.psi ∧
    ∀ I, ((∃ e c, B.Accepts U 0 e c ∧ 0 < B.profit V e c - I) ∧
        ¬ ∃ e c, B.Induces U 0 e c ∧ 0 < B.profit V e c - I) ↔
      V.mean B.p1 - B.secondBestCost U 0 ≤ I ∧ I < V.mean B.p1 - U.h B.psi := by
  have h1 := (equation_4_34 hU hb).1
  rw [zero_add] at h1
  have hl : B.psi ∈ U.levels := by
    obtain ⟨b1, b2⟩ := B.binding_between 0
    rw [zero_add] at b1 b2
    exact U.mem_of_between hb.2 hb.1 b1.le b2.le
  refine ⟨by linarith, fun I => ?_⟩
  rw [equation_4_71_corrected hn hl (h1.le.trans hV), (equation_4_69_4_70 hn hb hV I).2.2, not_lt]
  exact and_comm

/-- The low payment of the second-best contract, `h(ψ - π₁ ψ / Δπ) = h(-π₀ ψ / Δπ)`, is negative
exactly when `π₀ > 0` (p. 175). -/
theorem claim_4_loan_violates_limited_liability {B : Binary} {U : Utility} (hn : U.Normalized)
    (hb : (B.binding 0).InSet U.levels) :
    (B.bindingContract U 0).lo = U.h (B.psi - B.p1 * B.psi / B.dp) ∧
      ((B.bindingContract U 0).lo < 0 ↔ 0 < B.p0) := by
  have hd := B.dp_pos.ne'
  have e : (B.binding 0).lo = B.psi - B.p1 * B.psi / B.dp := by simp only [binding]; ring
  have e' : B.psi - B.p1 * B.psi / B.dp = -(B.p0 * (B.psi / B.dp)) := by
    have : (B.p1 - B.p0) * (B.psi / B.dp) = B.psi := B.dp_mul_spread
    linear_combination -this
  have h1 : (B.bindingContract U 0).lo = U.h (B.binding 0).lo := rfl
  refine ⟨by rw [h1, e], ?_⟩
  have h2 := U.h_lt_iff hb.2 hn.zero_level
  rw [hn.h_zero] at h2
  rw [h1, h2, e, e', neg_lt_zero]
  exact mul_pos_iff_of_pos_right B.spread_pos

/-- **The debt contract** (pp. 175-176). Add the limited-liability constraint `t ≥ 0`, and let
`π₀ > 0`. The unique optimal contract pays the borrower `t̲ = 0` and `t̄ = h(ψ / Δπ)`; the borrower
keeps the rent `π₀ ψ / Δπ`. As a repayment this is a debt with face value `D = V̄ - h(ψ / Δπ)`: when
`V̲ ≤ D` the borrower gets `max (V - D) 0` in each state. -/
theorem claim_4_debt_contract {B : Binary} {U : Utility} (hn : U.Normalized)
    (hhi : B.psi / B.dp ∈ U.levels) (h0 : 0 < B.p0) (V : Pair) :
    let c : Pair := ⟨U.h (B.psi / B.dp), 0⟩
    let D := V.hi - U.h (B.psi / B.dp)
    B.IsCostMin (U.restrict 0) 0 c ∧ (∀ c', B.IsCostMin (U.restrict 0) 0 c' → c' = c) ∧
      (c.map U.u).mean B.p1 - B.psi = B.p0 / B.dp * B.psi ∧
      (V.lo ≤ D → c = V.map fun x => max (x - D) 0) := by
  intro c D
  have hz : U.h 0 = 0 := hn.h_zero
  have hpos : 0 ≤ U.h (B.psi / B.dp) := by
    rw [← hz]; exact (U.h_le_iff hn.zero_level hhi).2 B.spread_pos.le
  have l1 : (0 : ℝ) ∈ (U.restrict 0).levels := ⟨hn.zero_level, hz.ge⟩
  have l2 : ∀ v ∈ (U.restrict 0).levels, (0 : ℝ) ≤ v := fun v hv =>
    (U.h_le_iff hn.zero_level hv.1).1 (hz.le.trans hv.2)
  have l3 : (B.binding 0).lo < 0 := by
    have : (B.binding 0).lo = -(B.p0 * (B.psi / B.dp)) := by
      have : (B.p1 - B.p0) * (B.psi / B.dp) = B.psi := B.dp_mul_spread
      simp only [binding]; linear_combination -this
    rw [this, neg_lt_zero]; exact mul_pos h0 B.spread_pos
  obtain ⟨h1, h2, -, h4, -⟩ := proposition_4_4_bounded_utility (B := B) (U := U.restrict 0)
    (U0 := 0) l1 l2 (by rw [zero_add]; exact ⟨hhi, hpos⟩) l3
  have ec : (⟨(U.restrict 0).h (0 + B.psi / B.dp), (U.restrict 0).h 0⟩ : Pair) = c := by
    rw [zero_add]
    change (⟨U.h (B.psi / B.dp), U.h 0⟩ : Pair) = c
    rw [hz]
  rw [ec] at h1 h2 h4
  refine ⟨h1, h2, by rw [zero_add] at h4; exact h4, fun hV => ?_⟩
  ext
  · simp only [Pair.map, c, D]; rw [sub_sub_cancel, max_eq_left hpos]
  · simp only [Pair.map, c]; rw [max_eq_right (by linarith)]

/-- **The inequality (4.72) is reversed** (p. 176). For strictly convex `h` with `h(0) = 0` and
`π₀ > 0` the spread of payments is *larger* in the debt contract than in the second-best
contract, `h(ψ / Δπ) > t̄^SB - t̲^SB`, although both contracts have the same spread `ψ / Δπ` of
utilities: the debt contract does not have "less incentive power". -/
theorem equation_4_72_reversed {B : Binary} {U : Utility} (hU : U.RiskAverse)
    (hhi : B.psi / B.dp ∈ U.levels) (hb : (B.binding 0).InSet U.levels) (h0 : 0 < B.p0) :
    (B.bindingContract U 0).hi - (B.bindingContract U 0).lo < U.h (B.psi / B.dp) - U.h 0 ∧
      (B.binding 0).hi - (B.binding 0).lo = B.psi / B.dp - 0 := by
  have hsp := B.binding_spread 0
  have hs := B.spread_pos
  refine ⟨?_, by rw [hsp, sub_zero]⟩
  change U.h (B.binding 0).hi - U.h (B.binding 0).lo < _
  set a := (B.binding 0).lo with ha
  have hlo : a < 0 := by
    have : a = -(B.p0 * (B.psi / B.dp)) := by
      have : (B.p1 - B.p0) * (B.psi / B.dp) = B.psi := B.dp_mul_spread
      simp only [ha, binding]; linear_combination -this
    rw [this, neg_lt_zero]; exact mul_pos h0 hs
  set s := B.psi / B.dp with hsdef
  have hhi' : (B.binding 0).hi = a + s := by linarith
  rw [hhi']
  have hbm : a + s ∈ U.levels := hhi' ▸ hb.1
  -- both `0` and `a + s` lie strictly between `a` and `s`
  have hw : 0 < s - a := by linarith
  have k1 := hU.2 hb.2 hhi (by linarith : a ≠ s) (div_pos hs hw)
    (div_pos (neg_pos.2 hlo) hw) (by rw [← add_div]; exact div_self hw.ne')
  have k2 := hU.2 hb.2 hhi (by linarith : a ≠ s) (div_pos (neg_pos.2 hlo) hw)
    (div_pos hs hw) (by rw [← add_div, add_comm]; exact div_self hw.ne')
  simp only [smul_eq_mul] at k1 k2
  have e1 : s / (s - a) * a + -a / (s - a) * s = 0 := by field_simp; ring
  have e2 : -a / (s - a) * a + s / (s - a) * s = a + s := by field_simp; ring
  have e3 : s / (s - a) + -a / (s - a) = 1 := by
    rw [← add_div]; exact div_self hw.ne'
  rw [e1] at k1
  rw [e2] at k2
  have e4 : s / (s - a) = 1 - -a / (s - a) := by linarith
  rw [e4] at k1 k2
  linarith

/-- (4.72) as printed is false: `u(t) = log(1 + t)`, `π₀ = 1/4`, `π₁ = 1/2`, `ψ = 1`. -/
theorem equation_4_72_printed_false :
    ∃ (B : Binary) (U : Utility), U.RiskAverse ∧ U.Normalized ∧
      ¬ U.h (B.psi / B.dp) < (B.bindingContract U 0).hi - (B.bindingContract U 0).lo := by
  refine ⟨Binary.instanceA, logUtility, logUtility_riskAverse, logUtility_normalized, ?_⟩
  have := (equation_4_72_reversed (B := Binary.instanceA) logUtility_riskAverse
    (Set.mem_univ _) ⟨Set.mem_univ _, Set.mem_univ _⟩
    (by norm_num [Binary.instanceA])).1
  rw [logUtility_normalized.h_zero, sub_zero] at this
  exact not_lt.2 this.le

/-- **Private benefits, (4.73)-(4.75)** (pp. 176-177). The bad project gives the manager the private
benefit `b > 0`. With `t̲ = 0`, (4.73) is `t̄ ≥ b / Δπ` (4.74). Among **all** nonnegative payments
that make the manager choose the good project, `(b / Δπ, 0)` is the unique cheapest; the financier
then gets `π₁ (V̄ - b / Δπ) - I` (4.75); and the investments that are worth financing shrink from
`I < π₁ V̄` (complete information) to `I < π₁ (V̄ - b / Δπ)`. -/
theorem equation_4_73_4_75 {p0 p1 b : ℝ} (h0 : 0 ≤ p0) (h1 : p0 < p1) (hb : 0 < b) (Vhi I : ℝ) :
    (∀ t : ℝ, p0 * t + b ≤ p1 * t ↔ b / (p1 - p0) ≤ t) ∧
    (∀ c : Pair, 0 ≤ c.hi → 0 ≤ c.lo → c.mean p0 + b ≤ c.mean p1 →
      p1 * (b / (p1 - p0)) ≤ c.mean p1 ∧
        (c.mean p1 = p1 * (b / (p1 - p0)) → c = ⟨b / (p1 - p0), 0⟩)) ∧
    ((⟨Vhi, 0⟩ : Pair).mean p1 - (⟨b / (p1 - p0), 0⟩ : Pair).mean p1 - I =
      p1 * (Vhi - b / (p1 - p0)) - I) ∧
    ((∃ c : Pair, 0 ≤ c.hi ∧ 0 ≤ c.lo ∧ c.mean p0 + b ≤ c.mean p1 ∧
        0 < (⟨Vhi, 0⟩ : Pair).mean p1 - c.mean p1 - I) ↔ I < p1 * (Vhi - b / (p1 - p0))) ∧
    p1 * (Vhi - b / (p1 - p0)) < p1 * Vhi := by
  have hd := sub_pos.2 h1
  have hp1 := h0.trans_lt h1
  have hs : 0 < b / (p1 - p0) := div_pos hb hd
  have hk : (p1 - p0) * (b / (p1 - p0)) = b := mul_div_cancel₀ _ hd.ne'
  have key : ∀ c : Pair, 0 ≤ c.hi → 0 ≤ c.lo → c.mean p0 + b ≤ c.mean p1 →
      p1 * (b / (p1 - p0)) ≤ c.mean p1 ∧
        (c.mean p1 = p1 * (b / (p1 - p0)) → c = ⟨b / (p1 - p0), 0⟩) := by
    intro c _ hlo hic
    have h3 : b / (p1 - p0) ≤ c.hi - c.lo := by
      rw [div_le_iff₀ hd]
      have := c.mean_sub_mean p1 p0
      linarith
    have e : c.mean p1 = c.lo + p1 * (c.hi - c.lo) := by unfold Pair.mean; ring
    have h4 := mul_le_mul_of_nonneg_left h3 hp1.le
    refine ⟨by linarith, fun h => ?_⟩
    have h5 : c.lo = 0 := by linarith
    have h6 : c.hi - c.lo = b / (p1 - p0) := mul_left_cancel₀ hp1.ne' (by linarith)
    ext
    · change c.hi = b / (p1 - p0); linarith
    · exact h5
  refine ⟨fun t => ?_, key, by simp only [Pair.mean]; ring, ⟨?_, fun h => ?_⟩, ?_⟩
  · rw [div_le_iff₀ hd]; constructor <;> intro h <;> linarith
  · rintro ⟨c, h3, h4, h5, h6⟩
    have := (key c h3 h4 h5).1
    simp only [Pair.mean] at h6 this ⊢; linarith
  · refine ⟨⟨b / (p1 - p0), 0⟩, hs.le, le_rfl, ?_, ?_⟩
    · simp only [Pair.mean]; linarith
    · simp only [Pair.mean]; linarith
  · have := mul_pos hp1 hs
    linarith

end Incentives.MoralHazard

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Insurance contracts

Laffont and Martimort, Section 4.9.5 (pp. 177-179). The agent has wealth `w` and loses `d` with
probability `1 - π(e)`; the premiums are `z`, so the agent ends with `(w - z̄, w - d - z̲)`.

* Monopoly: `equation_4_76_4_79`, `equation_4_80` (the agency cost rises with the reservation
  wealth when `h'` is strictly convex; `equation_4_80_printed_false` for `h'` merely convex),
  `claim_4_prudence` (`pᵤ < 3 rᵤ` makes `h'` strictly convex), `footnote_4_16`, `footnote_4_17`.
* Competition: `equation_4_87` (the equilibrium contract exists, is unique and leaves the agent the
  utility `U^M` that solves (4.87)), `competitive_exists`, `equation_4_83_4_86`,
  `competitive_kt_sufficient`, `claim_4_competitive_loss` (`U^M < U*`),
  `claim_4_market_breakdown`, `claim_4_no_breakdown`, `claim_4_social_value_printed_false`.
-/

namespace Incentives.MoralHazard

open Binary

variable {B : Binary} {U : Utility}

/-- Wealth without insurance: `w` with no accident and `w - d` with one. -/
def uninsured (w d : ℝ) : Pair := ⟨w, w - d⟩

/-- The agent's utility without insurance, `Û = max_e {π(e) u(w) + (1 - π(e)) u(w - d) - ψ(e)}`
(p. 179). -/
noncomputable def noInsurance (B : Binary) (U : Utility) (w d : ℝ) : ℝ :=
  max (B.agentUtility U (uninsured w d) true) (B.agentUtility U (uninsured w d) false)

/-- **Footnote 16** (p. 177), corrected at equality: without insurance the agent (weakly) prefers
to exert effort exactly when `u(w) - u(w - d) ≥ ψ / Δπ`; the reservation utility is then
`π₁ u(w) + (1 - π₁) u(w - d) - ψ`, and otherwise `π₀ u(w) + (1 - π₀) u(w - d)`. -/
theorem footnote_4_16 (w d : ℝ) :
    (B.psi / B.dp ≤ U.u w - U.u (w - d) → noInsurance B U w d =
      B.p1 * U.u w + (1 - B.p1) * U.u (w - d) - B.psi) ∧
    (U.u w - U.u (w - d) ≤ B.psi / B.dp → noInsurance B U w d =
      B.p0 * U.u w + (1 - B.p0) * U.u (w - d)) := by
  have hd := B.dp_pos
  have e1 : B.agentUtility U (uninsured w d) true =
      B.p1 * U.u w + (1 - B.p1) * U.u (w - d) - B.psi := rfl
  have e0 : B.agentUtility U (uninsured w d) false =
      B.p0 * U.u w + (1 - B.p0) * U.u (w - d) := sub_zero _
  have e2 : B.agentUtility U (uninsured w d) true - B.agentUtility U (uninsured w d) false =
      (U.u w - U.u (w - d)) * B.dp - B.psi := by rw [e1, e0]; unfold dp; ring
  constructor
  · intro h
    rw [div_le_iff₀ hd] at h
    rw [← e1]; exact max_eq_left (by linarith)
  · intro h
    rw [le_div_iff₀ hd] at h
    rw [← e0]; exact max_eq_right (by linarith)

/-- **The monopolistic insurer, (4.76)-(4.79)** (pp. 177-178). Premiums maximize
`π₁ z̄ + (1 - π₁) z̲` subject to (4.76)-(4.77) exactly when the wealth they leave is the cheapest
way to induce effort with reservation utility `u(ŵ)`. The unique optimal contract makes both
constraints bind; its cost is (4.78), and the cost with verifiable effort is (4.79). -/
theorem equation_4_76_4_79 (hU : U.RiskAverse) {w d what : ℝ}
    (hb : (B.binding (U.u what)).InSet U.levels) :
    (∀ z, IsOptimalLoan B U (U.u what) (uninsured w d) 0 z ↔
      netPayment (uninsured w d) z = B.bindingContract U (U.u what)) ∧
    ((B.bindingContract U (U.u what)).map U.u).mean B.p0 =
      ((B.bindingContract U (U.u what)).map U.u).mean B.p1 - B.psi ∧
    ((B.bindingContract U (U.u what)).map U.u).mean B.p1 - B.psi = U.u what ∧
    (B.bindingContract U (U.u what)).mean B.p1 =
      B.p1 * U.h (U.u what + B.psi + (1 - B.p1) * (B.psi / B.dp)) +
        (1 - B.p1) * U.h (U.u what + B.psi - B.p1 * (B.psi / B.dp)) ∧
    (∀ c, B.Accepts U (U.u what) true c → U.h (U.u what + B.psi) ≤ c.mean B.p1) := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := proposition_4_4 hU hb
  have hl : U.u what + B.psi ∈ U.levels := by
    obtain ⟨b1, b2⟩ := B.binding_between (U.u what)
    exact U.mem_of_between hb.2 hb.1 b1.le b2.le
  refine ⟨fun z => ?_, h3, h4, rfl, (claim_4_first_best_contract hl).2.1⟩
  rw [claim_4_financial_change_of_variables]
  exact ⟨h2 _, fun h => by rw [h]; exact h1⟩

/-- **The agency cost** `AC = C^SB - C^FB` (p. 178), as a function of the reservation utility. -/
noncomputable def agencyCost (B : Binary) (U : Utility) (R : ℝ) : ℝ :=
  B.secondBestCost U R - U.h (R + B.psi)

/-- **(4.80)** (p. 178). The derivative of the agency cost with respect to the certainty equivalent
`ŵ` is `u'(ŵ) (π₁ h'(·) + (1 - π₁) h'(·) - h'(ψ + u(ŵ)))`, where `h' = 1 / u'(h)`. It is nonnegative
when `h'` is convex and positive when `h'` is strictly convex. -/
theorem equation_4_80 {du : ℝ → ℝ} (hdu : U.HasMarginal du) {what : ℝ}
    (hw : what ∈ interior U.transfers)
    (hb : (B.binding (U.u what)).InSet (interior U.levels)) :
    let h' : ℝ → ℝ := fun v => 1 / du (U.h v)
    let D := du what * (B.p1 * h' (B.binding (U.u what)).hi +
      (1 - B.p1) * h' (B.binding (U.u what)).lo - h' (B.psi + U.u what))
    HasDerivAt (fun x => agencyCost B U (U.u x)) D what ∧
      (ConvexOn ℝ (interior U.levels) h' → 0 ≤ D) ∧
      (StrictConvexOn ℝ (interior U.levels) h' → 0 < D) := by
  intro h' D
  obtain ⟨hd, hpos⟩ := hdu what hw
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  obtain ⟨b1, b2⟩ := B.binding_between (U.u what)
  have hm : B.psi + U.u what ∈ interior U.levels := by
    rw [add_comm]
    exact U.levels_convex.interior.ordConnected.out hb.2 hb.1 ⟨b1.le, b2.le⟩
  have hmean : B.p1 * (B.binding (U.u what)).hi + (1 - B.p1) * (B.binding (U.u what)).lo =
      B.psi + U.u what := by
    have := B.binding_mean (U.u what); unfold Pair.mean at this; linarith
  have hne := (B.binding_lt (U.u what)).ne'
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · have k1 : HasDerivAt (fun x => U.u x + B.psi + (1 - B.p1) * (B.psi / B.dp)) (du what) what :=
      (hd.add_const _).add_const _
    have k2 : HasDerivAt (fun x => U.u x + B.psi - B.p1 * (B.psi / B.dp)) (du what) what :=
      (hd.add_const _).sub_const _
    have k3 : HasDerivAt (fun x => U.u x + B.psi) (du what) what := hd.add_const _
    have j1 := (U.hasDerivAt_h hdu hb.1).comp what k1
    have j2 := (U.hasDerivAt_h hdu hb.2).comp what k2
    have hm' := hm
    rw [add_comm] at hm'
    have j3 := (U.hasDerivAt_h hdu hm').comp what k3
    refine (((j1.const_mul B.p1).add (j2.const_mul (1 - B.p1))).sub j3).congr_deriv ?_
    simp only [D, h', add_comm B.psi]; ring
  · have := h.2 hb.1 hb.2 hp.le hq.le (by ring)
    simp only [smul_eq_mul, hmean] at this
    exact mul_nonneg hpos.le (by linarith)
  · have := h.2 hb.1 hb.2 hne hp hq (by ring)
    simp only [smul_eq_mul, hmean] at this
    exact mul_pos hpos (by linarith)

/-- **The strict inequality (4.80) needs `h'` strictly convex.** For the quadratic
`h(v) = v + r v² / 2` of p. 162, `h'(v) = 1 + r v` is convex, but the agency cost does not depend on
the agent's reservation utility at all. -/
theorem equation_4_80_printed_false {r : ℝ} (hr : 0 < r) :
    (∀ v, HasDerivAt (quadUtility r hr).h (1 + r * v) v) ∧
      ConvexOn ℝ Set.univ (fun v => 1 + r * v) ∧
      ∀ R R', agencyCost B (quadUtility r hr) R = agencyCost B (quadUtility r hr) R' := by
  refine ⟨fun v => ?_, ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩, fun R R' => ?_⟩
  · have h1 := (hasDerivAt_id' v).add ((((hasDerivAt_id' v).pow 2).const_mul r).div_const 2)
    refine h1.congr_deriv ?_
    simp; ring
  · simp only [smul_eq_mul]; apply le_of_eq; linear_combination -hab
  · have e : ∀ R, agencyCost B (quadUtility r hr) R =
        r * (B.p1 * (1 - B.p1) * (B.psi / B.dp) ^ 2) / 2 := fun R => by
      simp only [agencyCost, secondBestCost, quadUtility]; ring
    rw [e, e]

/-- **Prudence and risk aversion** (p. 178). If `u' > 0`, `u'' < 0` and the degree of prudence
`-u''' / u''` is below three times the degree of risk aversion `-u'' / u'`, then `h' = 1 / u'(h)` is
strictly convex, so (4.80) applies. -/
theorem claim_4_prudence {du ddu dddu : ℝ → ℝ} (hdu : U.HasMarginal du)
    (h2 : ∀ x ∈ interior U.transfers, HasDerivAt du (ddu x) x ∧ ddu x < 0)
    (h3 : ∀ x ∈ interior U.transfers, HasDerivAt ddu (dddu x) x)
    (hpr : ∀ x ∈ interior U.transfers, -(dddu x / ddu x) < 3 * -(ddu x / du x)) :
    StrictConvexOn ℝ (interior U.levels) fun v => 1 / du (U.h v) := by
  have hconv := U.levels_convex.interior
  have hopen : IsOpen (interior U.levels) := isOpen_interior
  have hh := fun v hv => U.hasDerivAt_h hdu (v := v) hv
  -- the second derivative of `h`
  set g : ℝ → ℝ := fun v => -ddu (U.h v) / du (U.h v) ^ 3 with hg
  have d1 : ∀ v ∈ interior U.levels, HasDerivAt (fun v => 1 / du (U.h v)) (g v) v := by
    intro v hv
    have hx := U.h_mem_interior hv
    have hp := (hdu _ hx).2
    have := (((h2 _ hx).1.comp v (hh v hv)).inv hp.ne')
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    · simp only [hg, Function.comp]; field_simp
    · simp only [Function.comp, one_div, Pi.inv_apply]
  -- and its derivative, which is positive
  have d2 : ∀ v ∈ interior U.levels, HasDerivAt g
      ((3 * ddu (U.h v) ^ 2 - du (U.h v) * dddu (U.h v)) / du (U.h v) ^ 5) v := by
    intro v hv
    have hx := U.h_mem_interior hv
    have hp := (hdu _ hx).2
    have k1 := ((h3 _ hx).comp v (hh v hv)).neg
    have k2 := ((h2 _ hx).1.comp v (hh v hv)).pow 3
    have := k1.div k2 (pow_pos hp 3).ne'
    refine this.congr_deriv ?_
    simp only [Function.comp, Pi.neg_apply, Pi.pow_apply]
    field_simp
    push_cast
    ring
  have hpos : ∀ v ∈ interior U.levels,
      0 < (3 * ddu (U.h v) ^ 2 - du (U.h v) * dddu (U.h v)) / du (U.h v) ^ 5 := by
    intro v hv
    have hx := U.h_mem_interior hv
    have hp := (hdu _ hx).2
    have hn := (h2 _ hx).2
    refine div_pos ?_ (pow_pos hp 5)
    have := mul_lt_mul_of_pos_right (hpr _ hx) (mul_pos hp (neg_pos.2 hn))
    have e1 : -(dddu (U.h v) / ddu (U.h v)) * (du (U.h v) * -ddu (U.h v)) =
        du (U.h v) * dddu (U.h v) := by field_simp [hn.ne]
    have e2 : 3 * -(ddu (U.h v) / du (U.h v)) * (du (U.h v) * -ddu (U.h v)) =
        3 * ddu (U.h v) ^ 2 := by field_simp
    rw [e1, e2] at this
    linarith
  have hmono : StrictMonoOn g (interior U.levels) := by
    refine strictMonoOn_of_deriv_pos hconv (fun v hv => (d2 v hv).continuousAt.continuousWithinAt)
      fun v hv => ?_
    rw [interior_interior] at hv
    rw [(d2 v hv).deriv]; exact hpos v hv
  refine StrictMonoOn.strictConvexOn_of_deriv hconv
    (fun v hv => (d1 v hv).continuousAt.continuousWithinAt) ?_
  rw [interior_interior]
  intro a ha b hb hab
  rw [(d1 a ha).deriv, (d1 b hb).deriv]
  exact hmono ha hb hab

/-- **Footnote 17** (p. 178): with constant absolute risk aversion `r` the condition `pᵤ < 3 rᵤ`
holds (both degrees equal `r`), so `h'` is strictly convex and the agency cost strictly increases
with the agent's reservation wealth. -/
theorem footnote_4_17 {r : ℝ} (hr : 0 < r) :
    StrictConvexOn ℝ (interior (caraUtility r hr).levels)
      fun v => 1 / Real.exp (-(r * (caraUtility r hr).h v)) := by
  have d : ∀ (a x : ℝ), HasDerivAt (fun t => a * Real.exp (-(r * t)))
      (-(r * a) * Real.exp (-(r * x))) x := by
    intro a x
    have h1 : HasDerivAt (fun t : ℝ => -(r * t)) (-(r * 1)) x :=
      ((hasDerivAt_id' x).const_mul r).neg
    refine (h1.exp.const_mul a).congr_deriv ?_
    ring
  refine claim_4_prudence (ddu := fun x => -(r * 1) * Real.exp (-(r * x)))
    (dddu := fun x => -(r * -(r * 1)) * Real.exp (-(r * x))) (caraUtility_marginal hr)
    (fun x _ => ⟨by simpa using d 1 x, ?_⟩) (fun x _ => d _ x) fun x _ => ?_
  · have := mul_pos hr (Real.exp_pos (-(r * x)))
    linarith
  · have he := (Real.exp_pos (-(r * x))).ne'
    have hr' := hr.ne'
    have e1 : -(-(r * -(r * 1)) * Real.exp (-(r * x)) / (-(r * 1) * Real.exp (-(r * x)))) = r := by
      field_simp
    have e2 : -(-(r * 1) * Real.exp (-(r * x)) / Real.exp (-(r * x))) = r := by field_simp
    rw [e1, e2]; linarith

/-- The insurance contracts, in utility levels, that satisfy the incentive constraint (4.81) and the
nonnegative-profit constraint (4.82) (p. 178). -/
def CompetitiveFeasible (B : Binary) (U : Utility) (w d : ℝ) (v : Pair) : Prop :=
  v.InSet U.levels ∧ B.psi / B.dp ≤ v.hi - v.lo ∧
    0 ≤ B.p1 * (w - U.h v.hi) + (1 - B.p1) * (w - d - U.h v.lo)

/-- The competitive contract with effort (p. 178): it maximizes the agent's expected utility
`π₁ ū + (1 - π₁) u̲ - ψ` over **all** contracts that satisfy (4.81)-(4.82). -/
def IsCompetitive (B : Binary) (U : Utility) (w d : ℝ) (v : Pair) : Prop :=
  CompetitiveFeasible B U w d v ∧ ∀ v', CompetitiveFeasible B U w d v' →
    v'.mean B.p1 - B.psi ≤ v.mean B.p1 - B.psi

/-- (4.82) says that the contract costs at most the fair value `w - d (1 - π₁)` of wealth. -/
theorem profit_nonneg_iff {w d : ℝ} {v : Pair} :
    0 ≤ B.p1 * (w - U.h v.hi) + (1 - B.p1) * (w - d - U.h v.lo) ↔
      (v.map U.h).mean B.p1 ≤ w - d * (1 - B.p1) := by
  have : (v.map U.h).mean B.p1 = B.p1 * U.h v.hi + (1 - B.p1) * U.h v.lo := rfl
  rw [this]; constructor <;> intro h <;> linarith

/-- **The competitive contract and (4.87)** (pp. 178-179). If `U^M` solves (4.87), then the profile
where the incentive constraint binds and the agent gets `U^M` is a competitive contract, it is the
only one, and in it both the incentive constraint and the zero-profit constraint bind. -/
theorem equation_4_87 (hU : U.RiskAverse) {w d UM : ℝ} (hb : (B.binding UM).InSet U.levels)
    (hUM : B.p1 * U.h (UM + B.psi + (1 - B.p1) * (B.psi / B.dp)) +
      (1 - B.p1) * U.h (UM + B.psi - B.p1 * (B.psi / B.dp)) = w - d * (1 - B.p1)) :
    IsCompetitive B U w d (B.binding UM) ∧
    (∀ v, IsCompetitive B U w d v → v = B.binding UM) ∧
    (B.binding UM).mean B.p1 - B.psi = UM ∧
    (B.binding UM).hi - (B.binding UM).lo = B.psi / B.dp ∧
    B.p1 * (w - U.h (B.binding UM).hi) + (1 - B.p1) * (w - d - U.h (B.binding UM).lo) = 0 := by
  have hC : B.secondBestCost U UM = w - d * (1 - B.p1) := hUM
  have hval := (B.binding_constraints UM).2
  have hcost : ((B.binding UM).map U.h).mean B.p1 = w - d * (1 - B.p1) := hUM
  have hf : CompetitiveFeasible B U w d (B.binding UM) :=
    ⟨hb, (B.binding_spread UM).ge, profit_nonneg_iff.2 hcost.le⟩
  have key : ∀ v, CompetitiveFeasible B U w d v → UM ≤ v.mean B.p1 - B.psi →
      v = B.binding UM := by
    intro v hv hge
    refine (binding_cheapest hb ⟨hv.1, level_ic_iff.2 hv.2.1, hge⟩).2 hU ?_
    rw [hC]; exact profit_nonneg_iff.1 hv.2.2
  refine ⟨⟨hf, fun v hv => ?_⟩, fun v hv => key v hv.1 ?_, hval, B.binding_spread UM, ?_⟩
  · rw [hval]
    by_contra hcon
    have := key v hv (not_le.1 hcon).le
    rw [this, hval] at hcon
    exact hcon le_rfl
  · rw [← hval]; exact hv.2 _ hf
  · have : ((B.binding UM).map U.h).mean B.p1 =
        B.p1 * U.h (B.binding UM).hi + (1 - B.p1) * U.h (B.binding UM).lo := rfl
    linarith

/-- The cost of effort strictly increases with the utility left to the agent. -/
theorem secondBestCost_strictMono {R R' : ℝ} (h : R < R') (hb : (B.binding R).InSet U.levels)
    (hb' : (B.binding R').InSet U.levels) : B.secondBestCost U R < B.secondBestCost U R' := by
  have h1 := (U.h_lt_iff hb.1 hb'.1).2 (by simp only [binding]; linarith)
  have h2 := (U.h_lt_iff hb.2 hb'.2).2 (by simp only [binding]; linarith)
  have := mul_lt_mul_of_pos_left h1 B.p1_pos
  have := mul_lt_mul_of_pos_left h2 (sub_pos.2 B.p1_lt_one)
  change B.p1 * U.h (B.binding R).hi + (1 - B.p1) * U.h (B.binding R).lo <
    B.p1 * U.h (B.binding R').hi + (1 - B.p1) * U.h (B.binding R').lo
  linarith

/-- **Existence**: (4.87) has exactly one solution `U^M` if punishments are unbounded, the fair
wealth `W = w - d (1 - π₁)` is an admissible transfer, and the level `u(W) + (1 - π₁) ψ / Δπ` is
available (always, when `u` takes all real values). -/
theorem competitive_exists (hdeep : U.DeepPunishment) {w d : ℝ}
    (hW : w - d * (1 - B.p1) ∈ U.transfers)
    (hhi : U.u (w - d * (1 - B.p1)) + (1 - B.p1) * (B.psi / B.dp) ∈ U.levels) :
    ∃ UM, (B.binding UM).InSet U.levels ∧
      B.secondBestCost U UM = w - d * (1 - B.p1) ∧
      ∀ R, (B.binding R).InSet U.levels → B.secondBestCost U R = w - d * (1 - B.p1) → R = UM := by
  set W := w - d * (1 - B.p1) with hWdef
  have hq := sub_pos.2 B.p1_lt_one
  have hs := mul_pos hq B.spread_pos
  set b := U.u W - B.psi with hbdef
  set a := b - (1 - B.p1) * (B.psi / B.dp) with hadef
  have hab : a ≤ b := by linarith
  have hin : ∀ R ≤ b, (B.binding R).InSet U.levels := by
    intro R hR
    have h1 : (B.binding R).hi ∈ U.levels := hdeep.mem hhi (by simp only [binding]; linarith)
    exact ⟨h1, hdeep.mem h1 (B.binding_lt R).le⟩
  have hcont : ContinuousOn (B.secondBestCost U) (Set.Icc a b) := by
    have c1 : ContinuousOn (fun R => U.h (R + B.psi + (1 - B.p1) * (B.psi / B.dp)))
        (Set.Icc a b) := U.h_continuousOn.comp (by fun_prop) fun R hR => (hin R hR.2).1
    have c2 : ContinuousOn (fun R => U.h (R + B.psi - B.p1 * (B.psi / B.dp)))
        (Set.Icc a b) := U.h_continuousOn.comp (by fun_prop) fun R hR => (hin R hR.2).2
    exact (continuousOn_const.mul c1).add (continuousOn_const.mul c2)
  have hlow : B.secondBestCost U a ≤ W := by
    have e : (B.binding a).hi = U.u W := by simp only [binding]; linarith
    have h1 : U.h (B.binding a).hi = W := by rw [e]; exact U.h_u W hW
    have h2 : U.h (B.binding a).lo ≤ W := by
      rw [← h1]; exact (U.h_le_iff (hin a hab).2 (hin a hab).1).2 (B.binding_lt a).le
    change B.p1 * U.h (B.binding a).hi + (1 - B.p1) * U.h (B.binding a).lo ≤ W
    rw [h1]
    have := mul_le_mul_of_nonneg_left h2 hq.le
    linarith
  have hhigh : W ≤ B.secondBestCost U b := by
    have h1 := (U.jensen_pair B.p1_pos.le B.p1_lt_one.le (hin b le_rfl)).2
    rw [B.binding_mean, show b + B.psi = U.u W by linarith, U.h_u W hW] at h1
    exact h1
  obtain ⟨UM, hUM, hC⟩ := intermediate_value_Icc hab hcont ⟨hlow, hhigh⟩
  refine ⟨UM, hin UM hUM.2, hC, fun R hR hRC => ?_⟩
  rcases lt_trichotomy R UM with h | h | h
  · exact absurd (hRC.trans hC.symm) (secondBestCost_strictMono h hR (hin UM hUM.2)).ne
  · exact h
  · exact absurd (hC.trans hRC.symm) (secondBestCost_strictMono h (hin UM hUM.2) hR).ne

/-- **The multipliers (4.83)-(4.86)** (p. 179) of the competitive contract: with `h' = 1 / u'(h)`,
`μ̂ = 1 / (π₁ h'(ū) + (1 - π₁) h'(u̲)) > 0` and
`λ̂ = π₁ (1 - π₁) (h'(ū) - h'(u̲)) μ̂ > 0` are the only numbers that satisfy (4.83) and (4.84). -/
theorem equation_4_83_4_86 (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du) {UM : ℝ}
    (hb : (B.binding UM).InSet (interior U.levels)) :
    let a := 1 / du (U.h (B.binding UM).hi)
    let b := 1 / du (U.h (B.binding UM).lo)
    let m := 1 / (B.p1 * a + (1 - B.p1) * b)
    let l := B.p1 * (1 - B.p1) * ((a - b) / (B.p1 * a + (1 - B.p1) * b))
    0 < m ∧ 0 < l ∧ B.p1 + l = m * B.p1 * a ∧ 1 - B.p1 - l = m * (1 - B.p1) * b ∧
      ∀ l' m' : ℝ, B.p1 + l' = m' * B.p1 * a → 1 - B.p1 - l' = m' * (1 - B.p1) * b →
        l' = l ∧ m' = m := by
  intro a b m l
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have ha : 0 < a := Utility.inv_marginal_pos hdu hb.1
  have hb' : 0 < b := Utility.inv_marginal_pos hdu hb.2
  have hab : b < a := Utility.inv_marginal_lt hU hdu hb.2 hb.1 (B.binding_lt UM)
  have hS : 0 < B.p1 * a + (1 - B.p1) * b := add_pos (mul_pos hp ha) (mul_pos hq hb')
  have hS' := hS.ne'
  have e1 : B.p1 + l = m * B.p1 * a := by simp only [l, m]; field_simp; ring
  have e2 : 1 - B.p1 - l = m * (1 - B.p1) * b := by simp only [l, m]; field_simp; ring
  refine ⟨one_div_pos.2 hS, mul_pos (mul_pos hp hq) (div_pos (sub_pos.2 hab) hS), e1, e2,
    fun l' m' h1 h2 => ?_⟩
  have hm : m' = m := by
    simp only [m]; rw [eq_div_iff hS']; linarith
  exact ⟨by rw [hm] at h1; linarith, hm⟩

/-- **The Kuhn-Tucker conditions are sufficient** (p. 179): a feasible contract with nonnegative
multipliers, (4.83)-(4.84) and complementary slackness is a competitive contract. -/
theorem competitive_kt_sufficient {du : ℝ → ℝ} (hdu : U.HasMarginal du) {w d l m : ℝ} {v : Pair}
    (hv : CompetitiveFeasible B U w d v) (hint : v.InSet (interior U.levels)) (hl : 0 ≤ l)
    (hm : 0 ≤ m) (h1 : B.p1 + l = m * B.p1 * (1 / du (U.h v.hi)))
    (h2 : 1 - B.p1 - l = m * (1 - B.p1) * (1 / du (U.h v.lo)))
    (s1 : l * (v.hi - v.lo - B.psi / B.dp) = 0)
    (s2 : m * (B.p1 * (w - U.h v.hi) + (1 - B.p1) * (w - d - U.h v.lo)) = 0) :
    IsCompetitive B U w d v := by
  refine ⟨hv, fun v' hv' => ?_⟩
  have t1 := MWG.PrincipalAgent.tpa_tangent_ge_convex U.h_convex hv.1.1 hv'.1.1
    (U.hasDerivAt_h hdu hint.1).hasDerivWithinAt
  have t2 := MWG.PrincipalAgent.tpa_tangent_ge_convex U.h_convex hv.1.2 hv'.1.2
    (U.hasDerivAt_h hdu hint.2).hasDerivWithinAt
  have k1 := mul_le_mul_of_nonneg_left t1 (mul_nonneg hm B.p1_pos.le)
  have k2 := mul_le_mul_of_nonneg_left t2 (mul_nonneg hm (sub_pos.2 B.p1_lt_one).le)
  have k3 := mul_nonneg hm hv'.2.2
  have k4 := mul_le_mul_of_nonneg_left hv'.2.1 hl
  have e1 : m * B.p1 * (U.h v.hi + 1 / du (U.h v.hi) * (v'.hi - v.hi)) =
      m * B.p1 * U.h v.hi + (B.p1 + l) * (v'.hi - v.hi) := by rw [h1]; ring
  have e2 : m * (1 - B.p1) * (U.h v.lo + 1 / du (U.h v.lo) * (v'.lo - v.lo)) =
      m * (1 - B.p1) * U.h v.lo + (1 - B.p1 - l) * (v'.lo - v.lo) := by rw [h2]; ring
  rw [e1] at k1
  rw [e2] at k2
  simp only [Pair.mean]
  linarith

/-- **Complete information** (p. 179): when effort is verifiable, the best contract with effort and
nonnegative profit is full insurance at the fair wealth `W = w - d (1 - π₁)`; the agent gets
`U* = u(W) - ψ`, that is, `h(U* + ψ) = W`. -/
theorem claim_4_first_best_insurance {w d : ℝ} (hW : w - d * (1 - B.p1) ∈ U.transfers) :
    (Pair.const (w - d * (1 - B.p1))).mean B.p1 = w - d * (1 - B.p1) ∧
    B.agentUtility U (Pair.const (w - d * (1 - B.p1))) true =
      U.u (w - d * (1 - B.p1)) - B.psi ∧
    U.h (U.u (w - d * (1 - B.p1)) - B.psi + B.psi) = w - d * (1 - B.p1) ∧
    ∀ c : Pair, c.InSet U.transfers → c.mean B.p1 ≤ w - d * (1 - B.p1) →
      B.agentUtility U c true ≤ U.u (w - d * (1 - B.p1)) - B.psi := by
  refine ⟨Pair.mean_const _ _, ?_, by rw [sub_add_cancel, U.h_u _ hW], fun c hc hcost => ?_⟩
  · have : (Pair.const (w - d * (1 - B.p1))).map U.u = Pair.const (U.u (w - d * (1 - B.p1))) := rfl
    simp only [agentUtility, prob, disutility, ite_true]
    rw [this, Pair.mean_const]
  · have hv : (c.map U.u).InSet U.levels := ⟨U.u_mem _ hc.1, U.u_mem _ hc.2⟩
    obtain ⟨hm, hj⟩ := U.jensen_pair B.p1_pos.le B.p1_lt_one.le hv
    rw [map_h_map_u hc] at hj
    simp only [agentUtility, prob, disutility, ite_true]
    refine sub_le_sub_right ((U.h_le_iff hm (U.u_mem _ hW)).1 ?_) _
    rw [U.h_u _ hW]; exact hj.trans hcost

/-- **Moral hazard lowers the agent's utility** (p. 179): `U^M < U*`, by strict Jensen. -/
theorem claim_4_competitive_loss (hU : U.RiskAverse) {w d UM : ℝ}
    (hW : w - d * (1 - B.p1) ∈ U.transfers) (hb : (B.binding UM).InSet U.levels)
    (hUM : B.secondBestCost U UM = w - d * (1 - B.p1)) :
    U.h (UM + B.psi) < w - d * (1 - B.p1) ∧ UM < U.u (w - d * (1 - B.p1)) - B.psi := by
  have h := (equation_4_34 hU hb).1
  rw [hUM] at h
  refine ⟨h, ?_⟩
  have hl : UM + B.psi ∈ U.levels := by
    obtain ⟨b1, b2⟩ := B.binding_between UM
    exact U.mem_of_between hb.2 hb.1 b1.le b2.le
  have := (U.h_lt_iff hl (U.u_mem _ hW)).1 (by rw [U.h_u _ hW]; exact h)
  linarith

/-- **When the agent works even without insurance the market does not break down.** If
`u(w) - u(w - d) ≥ ψ / Δπ` (footnote 16), buying no insurance satisfies (4.81)-(4.82), so
`U^M ≥ Û`; the inequality is strict when `u(w) - u(w - d) > ψ / Δπ`. A breakdown therefore needs an
agent who would not take care without insurance. -/
theorem claim_4_no_breakdown (hU : U.RiskAverse) {w d UM : ℝ} (hw : w ∈ U.transfers)
    (hwd : w - d ∈ U.transfers) (hb : (B.binding UM).InSet U.levels)
    (hUM : B.secondBestCost U UM = w - d * (1 - B.p1))
    (hwork : B.psi / B.dp ≤ U.u w - U.u (w - d)) :
    noInsurance B U w d ≤ UM ∧
      (B.psi / B.dp < U.u w - U.u (w - d) → noInsurance B U w d < UM) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := equation_4_87 hU hb hUM
  let v : Pair := ⟨U.u w, U.u (w - d)⟩
  have hv : CompetitiveFeasible B U w d v := by
    refine ⟨⟨U.u_mem _ hw, U.u_mem _ hwd⟩, hwork, ?_⟩
    simp only [v]; rw [U.h_u _ hw, U.h_u _ hwd]; simp
  have hN : noInsurance B U w d = v.mean B.p1 - B.psi := (footnote_4_16 w d).1 hwork
  have hle := h1.2 v hv
  rw [h3] at hle
  refine ⟨by rw [hN]; exact hle, fun hs => ?_⟩
  rw [hN]
  refine lt_of_le_of_ne hle fun heq => ?_
  have := h2 v ⟨hv, fun v' hv' => by rw [heq, ← h3]; exact h1.2 v' hv'⟩
  rw [← this] at h4
  simp only [v] at h4
  linarith

/-- **The competitive market may break down** (p. 179): `U^M < Û < U*`. With `u(t) = log(1 + t)`,
`w = d = 7`, `(π₀, π₁) = (1/4, 1/2)` and `ψ = log 2`, effort is socially valuable, but the best
contract that induces effort without a loss leaves the agent `U^M = log (18/17)`, less than
`Û = (1/4) log 8 = (3/4) log 2`, the utility without insurance. -/
theorem claim_4_market_breakdown :
    ∃ (B : Binary) (w d UM : ℝ), w ∈ logUtility.transfers ∧ w - d ∈ logUtility.transfers ∧
      IsCompetitive B logUtility w d (B.binding UM) ∧
      (B.binding UM).mean B.p1 - B.psi = UM ∧
      UM < noInsurance B logUtility w d ∧
      noInsurance B logUtility w d < logUtility.u (w - d * (1 - B.p1)) - B.psi := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : Binary := ⟨1 / 4, 1 / 2, Real.log 2, by norm_num, by norm_num, by norm_num, hl⟩
  have e8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h18 : (0 : ℝ) < 18 / 17 := by norm_num
  have k1 : Real.exp (Real.log (18 / 17) + Real.log 2 +
      (1 - 1 / 2) * (Real.log 2 / (1 / 2 - 1 / 4))) = 18 / 17 * 8 := by
    rw [show Real.log (18 / 17) + Real.log 2 + (1 - 1 / 2) * (Real.log 2 / (1 / 2 - 1 / 4)) =
      Real.log (18 / 17) + Real.log 8 by rw [e8]; ring, Real.exp_add, Real.exp_log h18,
      Real.exp_log (by norm_num)]
  have k2 : Real.exp (Real.log (18 / 17) + Real.log 2 -
      1 / 2 * (Real.log 2 / (1 / 2 - 1 / 4))) = 18 / 17 / 2 := by
    rw [show Real.log (18 / 17) + Real.log 2 - 1 / 2 * (Real.log 2 / (1 / 2 - 1 / 4)) =
      Real.log (18 / 17) - Real.log 2 by ring, Real.exp_sub, Real.exp_log h18,
      Real.exp_log (by norm_num)]
  have hC : B.secondBestCost logUtility (Real.log (18 / 17)) = 7 - 7 * (1 - B.p1) := by
    rw [secondBestCost_log]
    change 1 / 2 * Real.exp (Real.log (18 / 17) + Real.log 2 +
      (1 - 1 / 2) * (Real.log 2 / (1 / 2 - 1 / 4))) + (1 - 1 / 2) * Real.exp
      (Real.log (18 / 17) + Real.log 2 - 1 / 2 * (Real.log 2 / (1 / 2 - 1 / 4))) - 1 =
      7 - 7 * (1 - 1 / 2)
    rw [k1, k2]; norm_num
  obtain ⟨h1, -, h3, -⟩ := equation_4_87 (B := B) (U := logUtility) (w := 7) (d := 7)
    logUtility_riskAverse ⟨Set.mem_univ _, Set.mem_univ _⟩ hC
  have u7 : logUtility.u 7 = 3 * Real.log 2 := by
    change Real.log (1 + 7) = _; rw [← e8]; norm_num
  have u0 : logUtility.u (7 - 7) = 0 := by
    change Real.log (1 + (7 - 7)) = 0; norm_num
  have hN : noInsurance B logUtility 7 7 = 3 / 4 * Real.log 2 := by
    rw [(footnote_4_16 (B := B) (U := logUtility) 7 7).2 (by
      rw [u7, u0]
      change _ ≤ Real.log 2 / (1 / 2 - 1 / 4)
      norm_num
      linarith), u7, u0]
    change 1 / 4 * (3 * Real.log 2) + (1 - 1 / 4) * 0 = _
    ring
  refine ⟨B, 7, 7, Real.log (18 / 17), ?_, ?_, h1, h3, ?_, ?_⟩
  · change (-1 : ℝ) < 7; norm_num
  · change (-1 : ℝ) < 7 - 7; norm_num
  · rw [hN]
    have h4 : 4 * Real.log (18 / 17) < 3 * Real.log 2 := by
      rw [← e8, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  · rw [hN]
    change _ < Real.log (1 + (7 - 7 * (1 - 1 / 2))) - Real.log 2
    have h5 : 2 * Real.log 2 < Real.log (1 + (7 - 7 * (1 - 1 / 2))) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    linarith

/-- **`U* > Û` is not the condition `w - d (1 - π₁) - h(ψ) > 0`** (p. 179). The latter says only
that `U* > 0`. With `u(t) = log(1 + t)`, `w = 7`, `d = 1`, `(π₀, π₁) = (1/4, 1/2)` and `ψ = log 2`
it holds, but the agent prefers no insurance and no effort even to the complete-information
contract. -/
theorem claim_4_social_value_printed_false :
    ∃ (B : Binary) (w d : ℝ), 0 < w - d * (1 - B.p1) - logUtility.h B.psi ∧
      logUtility.u (w - d * (1 - B.p1)) - B.psi < noInsurance B logUtility w d := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : Binary := ⟨1 / 4, 1 / 2, Real.log 2, by norm_num, by norm_num, by norm_num, hl⟩
  refine ⟨B, 7, 1, ?_, ?_⟩
  · change 0 < 7 - 1 * (1 - 1 / 2) - (Real.exp (Real.log 2) - 1)
    rw [Real.exp_log (by norm_num)]; norm_num
  · refine lt_of_lt_of_le ?_ (le_max_right _ _)
    change Real.log (1 + (7 - 1 * (1 - 1 / 2))) - Real.log 2 <
      1 / 4 * Real.log (1 + 7) + (1 - 1 / 4) * Real.log (1 + (7 - 1)) - 0
    have h1 : Real.log (1 + (7 - 1 * (1 - 1 / 2))) < Real.log (1 + 7) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have h2 : Real.log (1 + 7) < Real.log (1 + (7 - 1)) + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have h3 : Real.log (1 + (7 - 1)) < Real.log (1 + 7) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    generalize Real.log (1 + (7 - 1 * (1 - 1 / 2))) = x at *
    generalize Real.log (1 + 7) = y at *
    generalize Real.log (1 + (7 - 1)) = z at *
    linarith

/-- The first-best utility `U*` is positive exactly when `w - d (1 - π₁) - h(ψ) > 0`, for `u`
normalized (p. 179); so the printed condition is right when `Û = 0`. -/
theorem claim_4_social_value {w d : ℝ} (hW : w - d * (1 - B.p1) ∈ U.transfers)
    (hl : B.psi ∈ U.levels) :
    0 < U.u (w - d * (1 - B.p1)) - B.psi ↔ 0 < w - d * (1 - B.p1) - U.h B.psi := by
  have := U.h_lt_iff hl (U.u_mem _ hW)
  rw [U.h_u _ hW] at this
  rw [sub_pos, sub_pos, this]

end Incentives.MoralHazard

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A continuum of performances

Laffont and Martimort, Appendix 4.2 (pp. 181-182). Output has densities `f(·|0)`, `f(·|1)`. The
book's output lies in an interval; here the outcome space is any measure space, and
`Densities.ofInterval` gives the book's case. Contracts are measurable, with finite expected payment
and utilities.

* `Densities.IsCostMin` compares a contract with **all** incentive-feasible contracts;
  `continuum_change_of_variables` moves to utility levels.
* `continuum_sufficient`: the conditions (4.90) with complementary slackness are sufficient;
  `continuum_unique`: the optimal contract is unique almost everywhere.
* `appendix_4_2`: at an interior optimum both constraints bind and (4.90)-(4.92) hold almost
  everywhere, with `μ = E[1/u'(t)] > 0`, `λ ψ = cov(u(t), 1/u'(t))` and `λ > 0`; payments are
  ordered as the likelihood ratios. The multipliers are derived, not assumed.
* `appendix_4_2_instance`: a solved example with payments increasing in output.
-/

namespace Incentives.MoralHazard

open MeasureTheory

/-- The densities of the outcome without and with effort, with respect to a measure `m`; every
outcome is possible with effort. -/
structure Densities (Ω : Type*) [MeasurableSpace Ω] where
  /-- The reference measure. -/
  m : Measure Ω
  /-- The density without effort, `f(·|0)`. -/
  f0 : Ω → ℝ
  /-- The density with effort, `f(·|1)`. -/
  f1 : Ω → ℝ
  f0_meas : Measurable f0
  f1_meas : Measurable f1
  f0_nonneg : ∀ᵐ q ∂m, 0 ≤ f0 q
  f1_pos : ∀ᵐ q ∂m, 0 < f1 q
  f0_mass : ∫ q, f0 q ∂m = 1
  f1_mass : ∫ q, f1 q ∂m = 1

/-- The case of the book: output in the interval `[a, b]` with Lebesgue densities. -/
noncomputable def Densities.ofInterval (a b : ℝ) (f0 f1 : ℝ → ℝ) (h0 : Measurable f0)
    (h1 : Measurable f1) (n0 : ∀ q ∈ Set.Icc a b, 0 ≤ f0 q) (n1 : ∀ q ∈ Set.Icc a b, 0 < f1 q)
    (m0 : ∫ q in Set.Icc a b, f0 q = 1) (m1 : ∫ q in Set.Icc a b, f1 q = 1) : Densities ℝ where
  m := volume.restrict (Set.Icc a b)
  f0 := f0
  f1 := f1
  f0_meas := h0
  f1_meas := h1
  f0_nonneg := (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall n0)
  f1_pos := (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall n1)
  f0_mass := m0
  f1_mass := m1

theorem Utility.u_continuousOn (U : Utility) : ContinuousOn U.u U.transfers := by
  have h1 := U.levels_convex.ordConnected
  have h2 := U.transfers_convex.ordConnected
  let e : U.transfers ≃o U.levels :=
    { toFun := fun t => ⟨U.u t, U.u_mem t t.2⟩
      invFun := fun v => ⟨U.h v, U.h_mem v v.2⟩
      left_inv := fun t => Subtype.ext (U.h_u t t.2)
      right_inv := fun v => Subtype.ext (U.u_h v v.2)
      map_rel_iff' := fun {a b} => U.u_strictMono.le_iff_le a.2 b.2 }
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp e.continuous

/-- A function continuous on an interval has a measurable extension. -/
theorem exists_measurable_extension {L : Set ℝ} (hL : Convex ℝ L) {g : ℝ → ℝ}
    (hg : ContinuousOn g L) : ∃ g' : ℝ → ℝ, Measurable g' ∧ ∀ x ∈ L, g' x = g x := by
  classical
  exact ⟨L.piecewise g fun _ => 0, hg.measurable_piecewise continuousOn_const
    hL.ordConnected.measurableSet, fun x hx => Set.piecewise_eq_of_mem _ _ _ hx⟩

namespace Densities

variable {Ω : Type*} [MeasurableSpace Ω] {D : Densities Ω} {U : Utility} {U0 psi : ℝ}

/-- The likelihood ratio `(f(q|1) - f(q|0)) / f(q|1)`. -/
noncomputable def lr (D : Densities Ω) (q : Ω) : ℝ := (D.f1 q - D.f0 q) / D.f1 q

theorem f0_int (D : Densities Ω) : Integrable D.f0 D.m :=
  Integrable.of_integral_ne_zero (by rw [D.f0_mass]; exact one_ne_zero)

theorem f1_int (D : Densities Ω) : Integrable D.f1 D.m :=
  Integrable.of_integral_ne_zero (by rw [D.f1_mass]; exact one_ne_zero)

/-- **(4.88)-(4.89)** (p. 181): a contract that induces effort, with reservation utility `U0`. -/
def IncentiveFeasible (D : Densities Ω) (U : Utility) (U0 psi : ℝ) (t : Ω → ℝ) : Prop :=
  Measurable t ∧ (∀ᵐ q ∂D.m, t q ∈ U.transfers) ∧
    Integrable (fun q => U.u (t q) * D.f0 q) D.m ∧ Integrable (fun q => U.u (t q) * D.f1 q) D.m ∧
    Integrable (fun q => t q * D.f1 q) D.m ∧
    ∫ q, U.u (t q) * D.f0 q ∂D.m ≤ ∫ q, U.u (t q) * D.f1 q ∂D.m - psi ∧
    U0 ≤ ∫ q, U.u (t q) * D.f1 q ∂D.m - psi

/-- An optimal contract: feasible, and with the least expected payment among **all** feasible
contracts (equivalently, with the greatest expected profit, whatever `S(q)`). -/
def IsCostMin (D : Densities Ω) (U : Utility) (U0 psi : ℝ) (t : Ω → ℝ) : Prop :=
  D.IncentiveFeasible U U0 psi t ∧ ∀ s, D.IncentiveFeasible U U0 psi s →
    ∫ q, t q * D.f1 q ∂D.m ≤ ∫ q, s q * D.f1 q ∂D.m

/-- The constraints on a profile of utility levels. -/
def LevelFeasible (D : Densities Ω) (U : Utility) (U0 psi : ℝ) (v : Ω → ℝ) : Prop :=
  Measurable v ∧ (∀ᵐ q ∂D.m, v q ∈ U.levels) ∧
    Integrable (fun q => v q * D.f0 q) D.m ∧ Integrable (fun q => v q * D.f1 q) D.m ∧
    Integrable (fun q => U.h (v q) * D.f1 q) D.m ∧
    ∫ q, v q * D.f0 q ∂D.m ≤ ∫ q, v q * D.f1 q ∂D.m - psi ∧ U0 ≤ ∫ q, v q * D.f1 q ∂D.m - psi

/-- An optimal profile of utility levels. -/
def IsLevelMin (D : Densities Ω) (U : Utility) (U0 psi : ℝ) (v : Ω → ℝ) : Prop :=
  D.LevelFeasible U U0 psi v ∧ ∀ w, D.LevelFeasible U U0 psi w →
    ∫ q, U.h (v q) * D.f1 q ∂D.m ≤ ∫ q, U.h (w q) * D.f1 q ∂D.m

/-- Feasibility of a contract, through a measurable version of its utility profile. -/
theorem feasible_iff {t v : Ω → ℝ} (ht : Measurable t) (hv : Measurable v)
    (htT : ∀ᵐ q ∂D.m, t q ∈ U.transfers) (h : ∀ᵐ q ∂D.m, v q = U.u (t q)) :
    (D.IncentiveFeasible U U0 psi t ↔ D.LevelFeasible U U0 psi v) ∧
      ∫ q, U.h (v q) * D.f1 q ∂D.m = ∫ q, t q * D.f1 q ∂D.m := by
  have hvL : ∀ᵐ q ∂D.m, v q ∈ U.levels := by
    filter_upwards [htT, h] with q h1 h2; rw [h2]; exact U.u_mem _ h1
  have e0 : (fun q => v q * D.f0 q) =ᵐ[D.m] fun q => U.u (t q) * D.f0 q := by
    filter_upwards [h] with q h1; rw [h1]
  have e1 : (fun q => v q * D.f1 q) =ᵐ[D.m] fun q => U.u (t q) * D.f1 q := by
    filter_upwards [h] with q h1; rw [h1]
  have e2 : (fun q => U.h (v q) * D.f1 q) =ᵐ[D.m] fun q => t q * D.f1 q := by
    filter_upwards [htT, h] with q h1 h2; rw [h2, U.h_u _ h1]
  refine ⟨?_, integral_congr_ae e2⟩
  unfold IncentiveFeasible LevelFeasible
  rw [integrable_congr e0, integrable_congr e1, integrable_congr e2, integral_congr_ae e0,
    integral_congr_ae e1]
  constructor
  · rintro ⟨-, -, h3⟩; exact ⟨hv, hvL, h3⟩
  · rintro ⟨-, -, h3⟩; exact ⟨ht, htT, h3⟩

/-- **The change of variables** `v = u(t)`, for a continuum of outcomes. -/
theorem continuum_change_of_variables {t v : Ω → ℝ} (ht : Measurable t) (hv : Measurable v)
    (htT : ∀ᵐ q ∂D.m, t q ∈ U.transfers) (h : ∀ᵐ q ∂D.m, v q = U.u (t q)) :
    D.IsCostMin U U0 psi t ↔ D.IsLevelMin U U0 psi v := by
  obtain ⟨hu, hum, hue⟩ := exists_measurable_extension U.transfers_convex U.u_continuousOn
  obtain ⟨hh, hhm, hhe⟩ := exists_measurable_extension U.levels_convex U.h_continuousOn
  obtain ⟨k1, k2⟩ := feasible_iff (U0 := U0) (psi := psi) ht hv htT h
  unfold IsCostMin IsLevelMin
  rw [k1, k2]
  refine and_congr_right fun _ => ⟨fun hopt w hw => ?_, fun hopt s hs => ?_⟩
  · have hsT : ∀ᵐ q ∂D.m, hh (w q) ∈ U.transfers := by
      filter_upwards [hw.2.1] with q hq; rw [hhe _ hq]; exact U.h_mem _ hq
    have hsw : ∀ᵐ q ∂D.m, w q = U.u (hh (w q)) := by
      filter_upwards [hw.2.1] with q hq; rw [hhe _ hq, U.u_h _ hq]
    obtain ⟨j1, j2⟩ := feasible_iff (U0 := U0) (psi := psi) (hhm.comp hw.1) hw.1 hsT hsw
    rw [j2]; exact hopt _ (j1.2 hw)
  · have hsw : ∀ᵐ q ∂D.m, hu (s q) = U.u (s q) := by
      filter_upwards [hs.2.1] with q hq; exact hue _ hq
    obtain ⟨j1, j2⟩ := feasible_iff (U0 := U0) (psi := psi) hs.1 (hum.comp hs.1) hs.2.1 hsw
    rw [← j2]; exact hopt _ (j1.1 hs)

/-- `f(q|1) lr(q) = f(q|1) - f(q|0)`, almost everywhere. -/
theorem f1_mul_lr (D : Densities Ω) : ∀ᵐ q ∂D.m, D.lr q * D.f1 q = D.f1 q - D.f0 q := by
  filter_upwards [D.f1_pos] with q hq
  exact div_mul_cancel₀ _ hq.ne'

/-- **Sufficiency** (Appendix 4.2). A feasible profile, interior almost everywhere, that satisfies
(4.90) with nonnegative multipliers and complementary slackness is optimal among all feasible
profiles. -/
theorem continuum_sufficient {du : ℝ → ℝ} (hdu : U.HasMarginal du) {v : Ω → ℝ}
    (hv : D.LevelFeasible U U0 psi v) (hint : ∀ᵐ q ∂D.m, v q ∈ interior U.levels) {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hfoc : ∀ᵐ q ∂D.m, 1 / du (U.h (v q)) = mu + lam * D.lr q)
    (s1 : lam * (∫ q, v q * D.f1 q ∂D.m - ∫ q, v q * D.f0 q ∂D.m - psi) = 0)
    (s2 : mu * (∫ q, v q * D.f1 q ∂D.m - psi - U0) = 0) : D.IsLevelMin U U0 psi v := by
  refine ⟨hv, fun w hw => ?_⟩
  obtain ⟨-, -, v0, v1, vh, -, -⟩ := hv
  obtain ⟨-, wL, w0, w1, wh, wic, wpc⟩ := hw
  have hle : ∀ᵐ q ∂D.m, U.h (v q) * D.f1 q + ((mu + lam) * (w q * D.f1 q - v q * D.f1 q) -
      lam * (w q * D.f0 q - v q * D.f0 q)) ≤ U.h (w q) * D.f1 q := by
    filter_upwards [hint, wL, hfoc, D.f1_pos, D.f1_mul_lr] with q h1 h2 h3 h4 h5
    have h6 := MWG.PrincipalAgent.tpa_tangent_ge_convex U.h_convex (interior_subset h1) h2
      (U.hasDerivAt_h hdu h1).hasDerivWithinAt
    rw [h3] at h6
    have h7 := mul_le_mul_of_nonneg_right h6 h4.le
    have h8 : (U.h (v q) + (mu + lam * D.lr q) * (w q - v q)) * D.f1 q =
        U.h (v q) * D.f1 q + (mu * D.f1 q + lam * (D.lr q * D.f1 q)) * (w q - v q) := by ring
    rw [h8, h5] at h7
    linarith
  have i1 := (w1.sub v1).const_mul (mu + lam)
  have i2 := (w0.sub v0).const_mul lam
  have hI := integral_mono_ae (vh.add (i1.sub i2)) wh hle
  have e1 := integral_add vh (i1.sub i2)
  have e2 := integral_sub i1 i2
  have e3 := integral_sub w1 v1
  have e4 := integral_sub w0 v0
  simp only [Pi.sub_apply, Pi.add_apply, integral_const_mul] at hI e1 e2 e3 e4
  rw [e1, e2, e3, e4] at hI
  have k1 := mul_nonneg hlam (sub_nonneg.2 wic)
  have k2 := mul_nonneg hmu (sub_nonneg.2 wpc)
  linarith

/-- A nonnegative integrable function that is not almost everywhere zero has a positive
integral. -/
theorem integral_pos_of_nonneg_ne {m : Measure Ω} {g : Ω → ℝ} (h0 : ∀ᵐ q ∂m, 0 ≤ g q)
    (hi : Integrable g m) (hne : ¬ ∀ᵐ q ∂m, g q = 0) : 0 < ∫ q, g q ∂m :=
  lt_of_le_of_ne (integral_nonneg_of_ae h0) fun h =>
    hne ((integral_eq_zero_iff_of_nonneg_ae h0 hi).1 h.symm)

/-- The utility `h` of a point between two levels is bounded by the values at these levels. -/
theorem abs_h_le {x y z : ℝ} (hx : x ∈ U.levels) (hz : z ∈ U.levels) (hxy : x ≤ y) (hyz : y ≤ z) :
    y ∈ U.levels ∧ |U.h y| ≤ max |U.h x| |U.h z| := by
  have hy := U.mem_of_between hx hz hxy hyz
  exact ⟨hy, abs_le_max_abs_abs ((U.h_le_iff hx hy).2 hxy) ((U.h_le_iff hy hz).2 hyz)⟩

/-- **Uniqueness**: with a strictly risk-averse agent two optimal profiles agree almost
everywhere. -/
theorem continuum_unique (hU : U.RiskAverse) {v w : Ω → ℝ} (hv : D.IsLevelMin U U0 psi v)
    (hw : D.IsLevelMin U U0 psi w) : ∀ᵐ q ∂D.m, v q = w q := by
  obtain ⟨hh, hhm, hhe⟩ := exists_measurable_extension U.levels_convex U.h_continuousOn
  have hcost := le_antisymm (hv.2 w hw.1) (hw.2 v hv.1)
  obtain ⟨⟨vm, vL, v0, v1, vh, vic, vpc⟩, vopt⟩ := hv
  obtain ⟨⟨wm, wL, w0, w1, wh, wic, wpc⟩, -⟩ := hw
  set x : Ω → ℝ := fun q => 1 / 2 * v q + 1 / 2 * w q with hx
  have xm : Measurable x := (vm.const_mul _).add (wm.const_mul _)
  have xL : ∀ᵐ q ∂D.m, x q ∈ U.levels := by
    filter_upwards [vL, wL] with q h1 h2
    exact U.levels_convex h1 h2 (by norm_num) (by norm_num) (by norm_num)
  have e : ∀ f : Ω → ℝ, (fun q => x q * f q) =
      fun q => 1 / 2 * (v q * f q) + 1 / 2 * (w q * f q) := fun f => by
    funext q; simp only [hx]; ring
  have x0 : Integrable (fun q => x q * D.f0 q) D.m := by
    rw [e]; exact (v0.const_mul _).add (w0.const_mul _)
  have x1 : Integrable (fun q => x q * D.f1 q) D.m := by
    rw [e]; exact (v1.const_mul _).add (w1.const_mul _)
  have I0 : ∫ q, x q * D.f0 q ∂D.m =
      1 / 2 * ∫ q, v q * D.f0 q ∂D.m + 1 / 2 * ∫ q, w q * D.f0 q ∂D.m := by
    rw [e, integral_add (v0.const_mul _) (w0.const_mul _), integral_const_mul, integral_const_mul]
  have I1 : ∫ q, x q * D.f1 q ∂D.m =
      1 / 2 * ∫ q, v q * D.f1 q ∂D.m + 1 / 2 * ∫ q, w q * D.f1 q ∂D.m := by
    rw [e, integral_add (v1.const_mul _) (w1.const_mul _), integral_const_mul, integral_const_mul]
  have xh : Integrable (fun q => U.h (x q) * D.f1 q) D.m := by
    refine Integrable.mono' (vh.abs.add wh.abs) ?_ ?_
    · refine ((hhm.comp xm).mul D.f1_meas).aestronglyMeasurable.congr ?_
      filter_upwards [xL] with q hq
      simp only [Pi.mul_apply, Function.comp, hhe _ hq]
    · filter_upwards [vL, wL] with q h1 h2
      have hb : |U.h (x q)| ≤ max |U.h (v q)| |U.h (w q)| := by
        rcases le_total (v q) (w q) with h | h
        · exact (abs_h_le h1 h2 (by simp only [hx]; linarith) (by simp only [hx]; linarith)).2
        · rw [max_comm]
          exact (abs_h_le h2 h1 (by simp only [hx]; linarith) (by simp only [hx]; linarith)).2
      have hb' := hb.trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hb' (abs_nonneg _)
  have xf : D.LevelFeasible U U0 psi x :=
    ⟨xm, xL, x0, x1, xh, by rw [I0, I1]; linarith, by rw [I1]; linarith⟩
  have hopt := vopt x xf
  by_contra hne
  have i3 := (vh.const_mul (1 / 2)).add (wh.const_mul (1 / 2))
  have hpos := integral_pos_of_nonneg_ne (m := D.m)
    (g := fun q => (1 / 2 * (U.h (v q) * D.f1 q) + 1 / 2 * (U.h (w q) * D.f1 q)) -
      U.h (x q) * D.f1 q) ?_ (i3.sub xh) ?_
  · have e1 := integral_sub i3 xh
    have e2 := integral_add (vh.const_mul (1 / 2)) (wh.const_mul (1 / 2))
    simp only [Pi.add_apply, integral_const_mul] at e1 e2
    rw [e1, e2] at hpos
    linarith
  · filter_upwards [vL, wL, D.f1_pos] with q h1 h2 h3
    have := mul_le_mul_of_nonneg_right (U.h_convex.2 h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) h3.le
    simp only [smul_eq_mul] at this
    simp only [hx]; linarith
  · intro hz
    apply hne
    filter_upwards [hz, vL, wL, D.f1_pos] with q h0 h1 h2 h3
    by_contra hvw
    have := mul_lt_mul_of_pos_right (hU.2 h1 h2 hvw (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)) h3
    simp only [smul_eq_mul] at this
    simp only [hx] at h0; linarith

/-- The outcomes where the profile `v` can be moved by `1 / (n + 1)` in both directions, at a cost
of at most `n`. These sets increase to the set where `v` is interior. -/
def core (U : Utility) (v : Ω → ℝ) (n : ℕ) : Set Ω :=
  {q | v q + 1 / (n + 1 : ℝ) ∈ U.levels ∧ v q - 1 / (n + 1 : ℝ) ∈ U.levels ∧
    |U.h (v q + 1 / (n + 1 : ℝ))| ≤ n ∧ |U.h (v q - 1 / (n + 1 : ℝ))| ≤ n}

omit [MeasurableSpace Ω] in
theorem core_mono (v : Ω → ℝ) {n k : ℕ} (hnk : n ≤ k) : core U v n ⊆ core U v k := by
  rintro q ⟨h1, h2, h3, h4⟩
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hc : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hd : 1 / (k + 1 : ℝ) ≤ 1 / (n + 1 : ℝ) := one_div_le_one_div_of_le hn (by linarith)
  have hk : 0 < 1 / (k + 1 : ℝ) := by positivity
  have hm := max_le h4 h3
  have a1 := abs_h_le (y := v q + 1 / (k + 1 : ℝ)) h2 h1 (by linarith) (by linarith)
  have a2 := abs_h_le (y := v q - 1 / (k + 1 : ℝ)) h2 h1 (by linarith) (by linarith)
  exact ⟨a1.1, a2.1, (a1.2.trans hm).trans hc, (a2.2.trans hm).trans hc⟩

omit [MeasurableSpace Ω] in
theorem core_exhausts {v : Ω → ℝ} {q : Ω} (hq : v q ∈ interior U.levels) :
    ∃ n, q ∈ core U v n := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior _ hq
  have hmem : ∀ y, |y - v q| < ε → y ∈ U.levels := fun y hy =>
    interior_subset (hb (by rwa [Metric.mem_ball, Real.dist_eq]))
  have e1 : v q + ε / 2 ∈ U.levels := hmem _ (by
    rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
  have e2 : v q - ε / 2 ∈ U.levels := hmem _ (by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]; linarith)
  obtain ⟨n, hn⟩ := exists_nat_ge (max (2 / ε) (max |U.h (v q - ε / 2)| |U.h (v q + ε / 2)|))
  have n1 := (le_max_left _ _).trans hn
  have n2 := (le_max_right _ _).trans hn
  have hd : 1 / (n + 1 : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hε).1 n1
    linarith
  have hk : 0 < 1 / (n + 1 : ℝ) := by positivity
  have a1 := abs_h_le (y := v q + 1 / (n + 1 : ℝ)) e2 e1 (by linarith) (by linarith)
  have a2 := abs_h_le (y := v q - 1 / (n + 1 : ℝ)) e2 e1 (by linarith) (by linarith)
  exact ⟨n, a1.1, a2.1, a1.2.trans n2, a2.2.trans n2⟩

theorem core_measurable {v : Ω → ℝ} (hv : Measurable v) (n : ℕ) : MeasurableSet (core U v n) := by
  obtain ⟨hh, hhm, hhe⟩ := exists_measurable_extension U.levels_convex U.h_continuousOn
  have hL := U.levels_convex.ordConnected.measurableSet
  have m1 : Measurable fun q => v q + 1 / (n + 1 : ℝ) := hv.add_const _
  have m2 : Measurable fun q => v q - 1 / (n + 1 : ℝ) := hv.sub_const _
  have e : core U v n = ((fun q => v q + 1 / (n + 1 : ℝ)) ⁻¹' U.levels ∩
      (fun q => v q - 1 / (n + 1 : ℝ)) ⁻¹' U.levels) ∩
      ({q | |hh (v q + 1 / (n + 1 : ℝ))| ≤ n} ∩ {q | |hh (v q - 1 / (n + 1 : ℝ))| ≤ n}) := by
    ext q
    simp only [core, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rw [hhe _ h1, hhe _ h2]; exact ⟨⟨h1, h2⟩, h3, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      rw [hhe _ h1] at h3
      rw [hhe _ h2] at h4
      exact ⟨h1, h2, h3, h4⟩
  rw [e]
  refine ((m1 hL).inter (m2 hL)).inter (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_le (continuous_abs.measurable.comp (hhm.comp m1)) measurable_const
  · exact measurableSet_le (continuous_abs.measurable.comp (hhm.comp m2)) measurable_const

/-- The bounded variations of a profile that vanish outside one of the sets `core`. -/
def variations (U : Utility) (v : Ω → ℝ) : Submodule ℝ (Ω → ℝ) where
  carrier := {z | Measurable z ∧ ∃ (n : ℕ) (C : ℝ), (∀ q, |z q| ≤ C) ∧ ∀ q ∉ core U v n, z q = 0}
  zero_mem' := ⟨measurable_const, 0, 0, fun q => by simp, fun q _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx, n, C, h1, h2⟩ ⟨hy, k, C', h3, h4⟩
    refine ⟨hx.add hy, max n k, C + C', fun q => ?_, fun q hq => ?_⟩
    · exact (abs_add_le _ _).trans (add_le_add (h1 q) (h3 q))
    · have a1 := h2 q fun h => hq (core_mono v (le_max_left n k) h)
      have a2 := h4 q fun h => hq (core_mono v (le_max_right n k) h)
      simp [a1, a2]
  smul_mem' := by
    rintro c x ⟨hx, n, C, h1, h2⟩
    refine ⟨hx.const_smul c, n, |c| * C, fun q => ?_, fun q hq => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (h1 q) (abs_nonneg _)
    · simp [h2 q hq]

omit [MeasurableSpace Ω] in
/-- The interior points near a point of `core`: the utility `h` is bounded and has a bounded
derivative there. -/
theorem core_bounds {du : ℝ → ℝ} (hdu : U.HasMarginal du) {v : Ω → ℝ} {n : ℕ} {q : Ω}
    (hq : q ∈ core U v n) {y : ℝ} (hy : |y - v q| ≤ 1 / (n + 1 : ℝ) / 2) :
    y ∈ interior U.levels ∧ |U.h y| ≤ n ∧ HasDerivAt U.h (deriv U.h y) y ∧
      |deriv U.h y| ≤ 4 * n * (n + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have hk : 0 < 1 / (n + 1 : ℝ) := by positivity
  set δ := 1 / (n + 1 : ℝ) with hδ
  obtain ⟨l1, l2⟩ := abs_le.1 hy
  have hyint : y ∈ interior U.levels := by
    refine interior_maximal (s := U.levels) (t := Set.Ioo (v q - δ) (v q + δ)) (fun x hx => ?_)
      isOpen_Ioo ⟨by linarith, by linarith⟩
    exact U.mem_of_between h2 h1 hx.1.le hx.2.le
  have hb := (abs_h_le (y := y) h2 h1 (by linarith) (by linarith)).2.trans (max_le h4 h3)
  have hd := U.hasDerivAt_h hdu hyint
  have hpos := Utility.inv_marginal_pos hdu hyint
  rw [hd.deriv]
  refine ⟨hyint, hb, hd, ?_⟩
  rw [abs_of_pos hpos]
  have t := MWG.PrincipalAgent.tpa_tangent_ge_convex U.h_convex (interior_subset hyint) h1
    hd.hasDerivWithinAt
  have t2 : 1 / du (U.h y) * (δ / 2) ≤ 1 / du (U.h y) * (v q + δ - y) :=
    mul_le_mul_of_nonneg_left (by linarith) hpos.le
  have t3 : 1 / du (U.h y) * (δ / 2) ≤ 2 * n := by
    linarith [(abs_le.1 h3).2, (abs_le.1 hb).1]
  have t4 : δ * (n + 1 : ℝ) = 1 := by rw [hδ]; field_simp
  have t5 := mul_le_mul_of_nonneg_right t3 (by positivity : (0 : ℝ) ≤ 2 * (n + 1))
  have t6 : 1 / du (U.h y) * (δ / 2) * (2 * (n + 1 : ℝ)) =
      1 / du (U.h y) * (δ * (n + 1 : ℝ)) := by ring
  rw [t6, t4, mul_one] at t5
  linarith

/-- A bounded measurable function times an integrable one is integrable. -/
theorem bounded_mul_int {m : Measure Ω} {z f : Ω → ℝ} {C : ℝ} (hz : Measurable z)
    (hC : ∀ q, |z q| ≤ C) (hf : Integrable f m) : Integrable (fun q => z q * f q) m := by
  refine Integrable.mono' (hf.abs.const_mul C) (hz.aestronglyMeasurable.mul hf.1)
    (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hC q) (abs_nonneg _)

/-- **The first-order condition in the direction of a variation.** The expected payment has
derivative `∫ h'(v) z f(·|1)` along `z`, and this vanishes at an optimum if, for each constraint,
`z` leaves it unchanged or the constraint is slack. -/
theorem variation_foc {du : ℝ → ℝ} (hdu : U.HasMarginal du) {v : Ω → ℝ}
    (hv : D.IsLevelMin U U0 psi v) {z : Ω → ℝ} (hz : z ∈ variations U v) :
    Integrable (fun q => deriv U.h (v q) * z q * D.f1 q) D.m ∧
    ((∫ q, z q * D.f1 q ∂D.m = 0 ∨ U0 < ∫ q, v q * D.f1 q ∂D.m - psi) →
    (∫ q, z q * D.f0 q ∂D.m = ∫ q, z q * D.f1 q ∂D.m ∨
      ∫ q, v q * D.f0 q ∂D.m < ∫ q, v q * D.f1 q ∂D.m - psi) →
    ∫ q, deriv U.h (v q) * z q * D.f1 q ∂D.m = 0) := by
  obtain ⟨hh, hhm, hhe⟩ := exists_measurable_extension U.levels_convex U.h_continuousOn
  obtain ⟨zm, n, C, hC, hsupp⟩ := hz
  obtain ⟨⟨vm, vL, v0, v1, vh, vic, vpc⟩, vopt⟩ := hv
  set K := |C| + 1 with hK
  have hK0 : 0 < K := by positivity
  have hCK : ∀ q, |z q| ≤ K := fun q => by linarith [hC q, le_abs_self C]
  have hδ : 0 < 1 / (n + 1 : ℝ) := by positivity
  set ε := 1 / (n + 1 : ℝ) / (2 * K) with hε
  have hε0 : 0 < ε := by positivity
  have hsmall : ∀ x : ℝ, |x| < ε → ∀ q, |v q + x * z q - v q| ≤ 1 / (n + 1 : ℝ) / 2 := by
    intro x hx q
    rw [add_sub_cancel_left, abs_mul]
    calc |x| * |z q| ≤ ε * K := mul_le_mul hx.le (hCK q) (abs_nonneg _) hε0.le
      _ = 1 / (n + 1 : ℝ) / 2 := by rw [hε]; field_simp
  have hs : Metric.ball (0 : ℝ) ε ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds _ hε0
  have hball : ∀ x ∈ Metric.ball (0 : ℝ) ε, |x| < ε := fun x hx => by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  -- the moved profile
  have mL : ∀ x : ℝ, |x| < ε → ∀ᵐ q ∂D.m, v q + x * z q ∈ U.levels := by
    intro x hx
    filter_upwards [vL] with q hq
    by_cases hc : q ∈ core U v n
    · exact interior_subset (core_bounds hdu hc (hsmall x hx q)).1
    · rw [hsupp q hc, mul_zero, add_zero]; exact hq
  have mm : ∀ x : ℝ, Measurable fun q => v q + x * z q := fun x => vm.add (zm.const_mul x)
  have mhm : ∀ x : ℝ, |x| < ε →
      AEStronglyMeasurable (fun q => U.h (v q + x * z q) * D.f1 q) D.m := by
    intro x hx
    refine ((hhm.comp (mm x)).mul D.f1_meas).aestronglyMeasurable.congr ?_
    filter_upwards [mL x hx] with q hq
    simp only [Pi.mul_apply, Function.comp, hhe _ hq]
  have mh : ∀ x : ℝ, |x| < ε → Integrable (fun q => U.h (v q + x * z q) * D.f1 q) D.m := by
    intro x hx
    refine Integrable.mono' ((D.f1_int.abs.const_mul (n : ℝ)).add vh.abs) (mhm x hx)
      (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    simp only [Pi.add_apply, abs_mul]
    by_cases hc : q ∈ core U v n
    · have := mul_le_mul_of_nonneg_right (core_bounds hdu hc (hsmall x hx q)).2.1
        (abs_nonneg (D.f1 q))
      have h2 : 0 ≤ |U.h (v q)| * |D.f1 q| := by positivity
      linarith
    · rw [hsupp q hc, mul_zero, add_zero]
      have h2 : 0 ≤ (n : ℝ) * |D.f1 q| := by positivity
      linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := D.m) (x₀ := (0 : ℝ))
    (F := fun x q => U.h (v q + x * z q) * D.f1 q)
    (F' := fun x q => deriv U.h (v q + x * z q) * z q * D.f1 q)
    (bound := fun q => 4 * n * (n + 1) * K * |D.f1 q|) hs
    (by filter_upwards [hs] with x hx using mhm x (hball x hx))
    (mh 0 (by simpa using hε0))
    ((((measurable_deriv U.h).comp (mm 0)).mul zm).mul D.f1_meas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun q x hx => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      by_cases hc : q ∈ core U v n
      · exact mul_le_mul (core_bounds hdu hc (hsmall x (hball x hx) q)).2.2.2 (hCK q)
          (abs_nonneg _) (by positivity)
      · rw [hsupp q hc, abs_zero, mul_zero]; positivity)
    (D.f1_int.abs.const_mul _)
    (Filter.Eventually.of_forall fun q x hx => by
      by_cases hc : q ∈ core U v n
      · have h1 := (core_bounds hdu hc (hsmall x (hball x hx) q)).2.2.1
        have h2 : HasDerivAt (fun x : ℝ => v q + x * z q) (z q) x := by
          simpa using ((hasDerivAt_id' x).mul_const (z q)).const_add (v q)
        exact (h1.comp x h2).mul_const _
      · simp only [hsupp q hc, mul_zero, add_zero, zero_mul]
        exact hasDerivAt_const _ _)
  simp only [zero_mul, add_zero] at key
  refine ⟨key.1, fun c1 c2 => ?_⟩
  have z0 := bounded_mul_int zm hC D.f0_int
  have z1 := bounded_mul_int zm hC D.f1_int
  have hlin : ∀ (f : Ω → ℝ) (x : ℝ), Integrable (fun q => v q * f q) D.m →
      Integrable (fun q => z q * f q) D.m →
      Integrable (fun q => (v q + x * z q) * f q) D.m ∧ ∫ q, (v q + x * z q) * f q ∂D.m =
        ∫ q, v q * f q ∂D.m + x * ∫ q, z q * f q ∂D.m := by
    intro f x i1 i2
    have e : (fun q => (v q + x * z q) * f q) = fun q => v q * f q + x * (z q * f q) := by
      funext q; ring
    rw [e]
    exact ⟨i1.add (i2.const_mul x), by rw [integral_add i1 (i2.const_mul x), integral_const_mul]⟩
  set A := ∫ q, z q * D.f1 q ∂D.m
  set A0 := ∫ q, z q * D.f0 q ∂D.m
  have ev1 : ∀ᶠ x : ℝ in nhds 0, U0 ≤ ∫ q, v q * D.f1 q ∂D.m + x * A - psi := by
    rcases c1 with h | h
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [h, mul_zero, add_zero]; exact vpc
    · have hc : Filter.Tendsto (fun x : ℝ => ∫ q, v q * D.f1 q ∂D.m + x * A - psi) (nhds 0)
          (nhds (∫ q, v q * D.f1 q ∂D.m + 0 * A - psi)) :=
        Continuous.tendsto (by fun_prop) _
      rw [zero_mul, add_zero] at hc
      exact (hc.eventually (lt_mem_nhds h)).mono fun x hx => hx.le
  have ev2 : ∀ᶠ x : ℝ in nhds 0, ∫ q, v q * D.f0 q ∂D.m + x * A0 ≤
      ∫ q, v q * D.f1 q ∂D.m + x * A - psi := by
    rcases c2 with h | h
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [h]; linarith
    · have hc : Filter.Tendsto (fun x : ℝ => ∫ q, v q * D.f1 q ∂D.m + x * A - psi -
          (∫ q, v q * D.f0 q ∂D.m + x * A0)) (nhds 0) (nhds (∫ q, v q * D.f1 q ∂D.m + 0 * A -
          psi - (∫ q, v q * D.f0 q ∂D.m + 0 * A0))) := Continuous.tendsto (by fun_prop) _
      rw [zero_mul, zero_mul, add_zero, add_zero] at hc
      exact (hc.eventually (lt_mem_nhds (sub_pos.2 h))).mono fun x hx => by linarith
  have hmin : IsLocalMin (fun x : ℝ => ∫ q, U.h (v q + x * z q) * D.f1 q ∂D.m) 0 := by
    filter_upwards [ev1, ev2, hs] with x h1 h2 h3
    have hx := hball x h3
    obtain ⟨j0, k0⟩ := hlin D.f0 x v0 z0
    obtain ⟨j1, k1⟩ := hlin D.f1 x v1 z1
    have := vopt (fun q => v q + x * z q)
      ⟨mm x, mL x hx, j0, j1, mh x hx, by rw [k0, k1]; exact h2, by rw [k1]; exact h1⟩
    simpa using this
  exact hmin.hasDerivAt_eq_zero key.2

/-- **From variations to an equation at almost every outcome.** -/
theorem ae_of_variations {v : Ω → ℝ} (hvm : Measurable v)
    (hint : ∀ᵐ q ∂D.m, v q ∈ interior U.levels) {G : Ω → ℝ} (hG : Measurable G)
    (hi : ∀ z ∈ variations U v, Integrable (fun q => z q * G q) D.m)
    (h : ∀ z ∈ variations U v, ∫ q, z q * G q ∂D.m = 0) : ∀ᵐ q ∂D.m, G q = 0 := by
  classical
  have hn : ∀ n : ℕ, ∀ᵐ q ∂D.m, q ∈ core U v n → G q = 0 := by
    intro n
    set z : Ω → ℝ := fun q => if q ∈ core U v n then (if 0 ≤ G q then 1 else -1) else 0 with hz
    have hzm : Measurable z := Measurable.ite (core_measurable hvm n)
      (Measurable.ite (measurableSet_le measurable_const hG) measurable_const measurable_const)
      measurable_const
    have hzv : z ∈ variations U v := by
      refine ⟨hzm, n, 1, fun q => ?_, fun q hq => by simp only [hz, hq, ite_false]⟩
      simp only [hz]; split_ifs <;> simp
    have hnn : ∀ q, 0 ≤ z q * G q := fun q => by
      simp only [hz]
      split_ifs with h1 h2
      · rw [one_mul]; exact h2
      · linarith
      · rw [zero_mul]
    have := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hnn) (hi z hzv)).1
      (h z hzv)
    filter_upwards [this] with q hq hc
    simp only [hz, hc, ite_true, Pi.zero_apply] at hq
    split_ifs at hq <;> linarith
  filter_upwards [ae_all_iff.2 hn, hint] with q h1 h2
  obtain ⟨n, hq⟩ := core_exhausts h2
  exact h1 n hq

/-- The expectation functionals on variations. -/
theorem variations_linear {v g : Ω → ℝ}
    (hi : ∀ z ∈ variations U v, Integrable (fun q => z q * g q) D.m) :
    ∃ L : variations U v →ₗ[ℝ] ℝ, ∀ z, L z = ∫ q, (z : Ω → ℝ) q * g q ∂D.m := by
  refine ⟨{ toFun := fun z => ∫ q, (z : Ω → ℝ) q * g q ∂D.m
            map_add' := fun x y => ?_
            map_smul' := fun c x => ?_ }, fun z => rfl⟩
  · rw [← integral_add (hi x x.2) (hi y y.2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [Submodule.coe_add, Pi.add_apply]; ring
  · rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

theorem ae_m_neBot (D : Densities Ω) : (ae D.m).NeBot := by
  refine ae_neBot.2 fun h => ?_
  have := D.f1_mass
  rw [h, integral_zero_measure] at this
  exact zero_ne_one this

/-- A profile that induces effort is not almost everywhere constant. -/
theorem LevelFeasible.not_ae_const (hpsi : 0 < psi) {v : Ω → ℝ} (hv : D.LevelFeasible U U0 psi v)
    (x : ℝ) : ¬ ∀ᵐ q ∂D.m, v q = x := by
  intro h
  have e : ∀ f : Ω → ℝ, ∫ q, f q ∂D.m = 1 → ∫ q, v q * f q ∂D.m = x := by
    intro f hf
    have : (fun q => v q * f q) =ᵐ[D.m] fun q => x * f q := by
      filter_upwards [h] with q hq; rw [hq]
    rw [integral_congr_ae this, integral_const_mul, hf, mul_one]
  have := hv.2.2.2.2.2.1
  rw [e _ D.f0_mass, e _ D.f1_mass] at this
  linarith

/-- The mean of a profile with interior levels is an interior level. -/
theorem mean_mem_interior {v : Ω → ℝ} (hint : ∀ᵐ q ∂D.m, v q ∈ interior U.levels)
    (hi : Integrable (fun q => v q * D.f1 q) D.m) :
    ∫ q, v q * D.f1 q ∂D.m ∈ interior U.levels := by
  have hne := D.ae_m_neBot
  set x := ∫ q, v q * D.f1 q ∂D.m with hx
  have hzero : ∫ q, (v q * D.f1 q - x * D.f1 q) ∂D.m = 0 := by
    rw [integral_sub hi (D.f1_int.const_mul x), integral_const_mul, D.f1_mass, mul_one, ← hx,
      sub_self]
  have hint' := hi.sub (D.f1_int.const_mul x)
  by_contra hcon
  have hord := U.levels_convex.interior.ordConnected
  obtain ⟨q0, hq0⟩ := hint.exists
  rcases lt_trichotomy (v q0) x with h0 | h0 | h0
  · have hall : ∀ᵐ q ∂D.m, 0 < x * D.f1 q - v q * D.f1 q := by
      filter_upwards [hint, D.f1_pos] with q h1 h2
      have : v q < x := by
        by_contra h; exact hcon (hord.out hq0 h1 ⟨h0.le, not_lt.1 h⟩)
      rw [← sub_mul]; exact mul_pos (sub_pos.2 this) h2
    have hp := integral_pos_of_nonneg_ne (hall.mono fun _ h => h.le)
      ((D.f1_int.const_mul x).sub hi) fun h => by
        obtain ⟨q, h1, h2⟩ := (h.and hall).exists
        exact h2.ne' h1
    rw [integral_sub (D.f1_int.const_mul x) hi] at hp
    rw [integral_sub hi (D.f1_int.const_mul x)] at hzero
    linarith
  · exact hcon (h0 ▸ hq0)
  · have hall : ∀ᵐ q ∂D.m, 0 < v q * D.f1 q - x * D.f1 q := by
      filter_upwards [hint, D.f1_pos] with q h1 h2
      have : x < v q := by
        by_contra h; exact hcon (hord.out h1 hq0 ⟨not_lt.1 h, h0.le⟩)
      rw [← sub_mul]; exact mul_pos (sub_pos.2 this) h2
    have hp := integral_pos_of_nonneg_ne (hall.mono fun _ h => h.le) hint' fun h => by
      obtain ⟨q, h1, h2⟩ := (h.and hall).exists
      exact h2.ne' h1
    linarith

/-- **The necessary conditions of Appendix 4.2** (pp. 181-182), in utility levels. At an optimal
profile that is interior almost everywhere, both constraints bind, and there are multipliers
`λ > 0`, `μ > 0` with (4.90) almost everywhere, `μ = E[1/u'(t)]` (4.91) and
`λ ψ = cov(u(t), 1/u'(t))`. -/
theorem continuum_foc (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du) (hpsi : 0 < psi)
    {v : Ω → ℝ} (hv : D.IsLevelMin U U0 psi v) (hint : ∀ᵐ q ∂D.m, v q ∈ interior U.levels) :
    ∫ q, v q * D.f0 q ∂D.m = ∫ q, v q * D.f1 q ∂D.m - psi ∧
    ∫ q, v q * D.f1 q ∂D.m - psi = U0 ∧
    ∃ lam mu : ℝ, 0 < lam ∧ 0 < mu ∧
      (∀ᵐ q ∂D.m, 1 / du (U.h (v q)) = mu + lam * D.lr q) ∧
      Integrable (fun q => 1 / du (U.h (v q)) * D.f1 q) D.m ∧
      mu = ∫ q, 1 / du (U.h (v q)) * D.f1 q ∂D.m ∧
      lam * psi = ∫ q, v q * (1 / du (U.h (v q))) * D.f1 q ∂D.m -
        (∫ q, v q * D.f1 q ∂D.m) * ∫ q, 1 / du (U.h (v q)) * D.f1 q ∂D.m := by
  have hne := D.ae_m_neBot
  have hfeas := hv.1
  obtain ⟨vm, -, v0, v1, -, vic, vpc⟩ := hv.1
  set k : Ω → ℝ := fun q => deriv U.h (v q) with hk
  have hkm : Measurable k := (measurable_deriv U.h).comp vm
  have hkd : ∀ᵐ q ∂D.m, k q = 1 / du (U.h (v q)) := by
    filter_upwards [hint] with q hq; exact (U.hasDerivAt_h hdu hq).deriv
  have bz : ∀ {f : Ω → ℝ}, Integrable f D.m → ∀ z ∈ variations U v,
      Integrable (fun q => z q * f q) D.m := by
    rintro f hf z ⟨hz, n, C, hC, -⟩; exact bounded_mul_int hz hC hf
  have ek : ∀ z : Ω → ℝ, (fun q => deriv U.h (v q) * z q * D.f1 q) =
      fun q => z q * (k q * D.f1 q) := fun z => by funext q; simp only [hk]; ring
  have iK : ∀ z ∈ variations U v, Integrable (fun q => z q * (k q * D.f1 q)) D.m := by
    intro z hz; rw [← ek]; exact (variation_foc hdu hv hz).1
  have iB : ∀ z ∈ variations U v, Integrable (fun q => z q * (D.f1 q - D.f0 q)) D.m :=
    bz (D.f1_int.sub D.f0_int)
  obtain ⟨LK, hLK⟩ := variations_linear iK
  obtain ⟨LA, hLA⟩ := variations_linear (D := D) (U := U) (v := v) (bz D.f1_int)
  obtain ⟨LB, hLB⟩ := variations_linear iB
  have hBsplit : ∀ z : variations U v, LB z = 0 →
      ∫ q, (z : Ω → ℝ) q * D.f0 q ∂D.m = ∫ q, (z : Ω → ℝ) q * D.f1 q ∂D.m := by
    intro z hz
    rw [hLB] at hz
    have e : (fun q => (z : Ω → ℝ) q * (D.f1 q - D.f0 q)) =
        fun q => (z : Ω → ℝ) q * D.f1 q - (z : Ω → ℝ) q * D.f0 q := by funext q; ring
    rw [e, integral_sub (bz D.f1_int z z.2) (bz D.f0_int z z.2)] at hz
    linarith
  -- multipliers give (4.90)
  have repr : ∀ a b : ℝ, (∀ z, LK z = a * LA z + b * LB z) →
      ∀ᵐ q ∂D.m, k q * D.f1 q = a * D.f1 q + b * (D.f1 q - D.f0 q) := by
    intro a b hab
    have e : ∀ z : Ω → ℝ, (fun q => z q * (k q * D.f1 q - a * D.f1 q - b * (D.f1 q - D.f0 q))) =
        fun q => z q * (k q * D.f1 q) - a * (z q * D.f1 q) - b * (z q * (D.f1 q - D.f0 q)) :=
      fun z => by funext q; ring
    have := ae_of_variations (D := D) (U := U) vm hint
      (G := fun q => k q * D.f1 q - a * D.f1 q - b * (D.f1 q - D.f0 q))
      (((hkm.mul D.f1_meas).sub (D.f1_meas.const_mul a)).sub
        ((D.f1_meas.sub D.f0_meas).const_mul b))
      (fun z hz => by
        rw [e]; exact ((iK z hz).sub ((bz D.f1_int z hz).const_mul a)).sub ((iB z hz).const_mul b))
      (fun z hz => by
        have h1 := hab ⟨z, hz⟩
        rw [hLK, hLA, hLB] at h1
        have i1 := (iK z hz).sub ((bz D.f1_int z hz).const_mul a)
        have e1 := integral_sub i1 ((iB z hz).const_mul b)
        have e2 := integral_sub (iK z hz) ((bz D.f1_int z hz).const_mul a)
        simp only [Pi.sub_apply, integral_const_mul] at e1 e2
        rw [e, e1, e2]
        simp only at h1
        linarith)
    filter_upwards [this] with q hq
    linarith
  have hkpos : ∀ᵐ q ∂D.m, 0 < k q * D.f1 q := by
    filter_upwards [hkd, hint, D.f1_pos] with q h1 h2 h3
    rw [h1]; exact mul_pos (Utility.inv_marginal_pos hdu h2) h3
  have hBmass : ∫ q, (D.f1 q - D.f0 q) ∂D.m = 0 := by
    rw [integral_sub D.f1_int D.f0_int, D.f0_mass, D.f1_mass, sub_self]
  -- the incentive constraint binds
  have hic : ∫ q, v q * D.f0 q ∂D.m = ∫ q, v q * D.f1 q ∂D.m - psi := by
    by_contra hslack
    have hslack := lt_of_le_of_ne vic hslack
    obtain ⟨a, b, hab⟩ := exists_multipliers LK LA LA fun z h1 _ => by
      rw [hLK, ← ek]
      exact (variation_foc hdu hv z.2).2 (Or.inl (by rw [← hLA]; exact h1)) (Or.inr hslack)
    have h1 := repr (a + b) 0 fun z => by rw [hab]; ring
    have h2 : ∀ᵐ q ∂D.m, 1 / du (U.h (v q)) = a + b := by
      filter_upwards [h1, hkd, D.f1_pos] with q j1 j2 j3
      rw [← j2]; exact mul_right_cancel₀ j3.ne' (by linarith)
    obtain ⟨q0, h3, h4⟩ := (h2.and hint).exists
    refine hfeas.not_ae_const hpsi (v q0) ?_
    filter_upwards [h2, hint] with q j1 j2
    exact (Utility.inv_marginal_eq_iff hU hdu j2 h4).1 (j1.trans h3.symm)
  -- the participation constraint binds
  have hpc : ∫ q, v q * D.f1 q ∂D.m - psi = U0 := by
    by_contra hslack
    have hslack := lt_of_le_of_ne vpc (Ne.symm hslack)
    obtain ⟨a, b, hab⟩ := exists_multipliers LK LB LB fun z h1 _ => by
      rw [hLK, ← ek]
      exact (variation_foc hdu hv z.2).2 (Or.inr hslack) (Or.inl (hBsplit z h1))
    have h1 := repr 0 (a + b) fun z => by rw [hab]; ring
    have h2 : (fun q => k q * D.f1 q) =ᵐ[D.m] fun q => (a + b) * (D.f1 q - D.f0 q) := by
      filter_upwards [h1] with q j; rw [j]; ring
    have h3 : 0 < ∫ q, k q * D.f1 q ∂D.m := by
      refine integral_pos_of_nonneg_ne (hkpos.mono fun _ h => h.le)
        (((D.f1_int.sub D.f0_int).const_mul (a + b)).congr h2.symm) fun h => ?_
      obtain ⟨q, j1, j2⟩ := (h.and hkpos).exists
      exact j2.ne' j1
    rw [integral_congr_ae h2, integral_const_mul, hBmass, mul_zero] at h3
    exact lt_irrefl _ h3
  refine ⟨hic, hpc, ?_⟩
  obtain ⟨mu, lam, hml⟩ := exists_multipliers LK LA LB fun z h1 h2 => by
    rw [hLK, ← ek]
    exact (variation_foc hdu hv z.2).2 (Or.inl (by rw [← hLA]; exact h1))
      (Or.inl (hBsplit z h2))
  have hrep := repr mu lam hml
  have iKf : Integrable (fun q => k q * D.f1 q) D.m :=
    ((D.f1_int.const_mul mu).add ((D.f1_int.sub D.f0_int).const_mul lam)).congr
      (by filter_upwards [hrep] with q j; rw [j]; rfl)
  have hKe : (fun q => 1 / du (U.h (v q)) * D.f1 q) =ᵐ[D.m] fun q => k q * D.f1 q := by
    filter_upwards [hkd] with q j; rw [j]
  have hKv : (fun q => v q * (1 / du (U.h (v q))) * D.f1 q) =ᵐ[D.m]
      fun q => (mu + lam) * (v q * D.f1 q) - lam * (v q * D.f0 q) := by
    filter_upwards [hkd, hrep] with q j1 j2
    rw [← j1, mul_assoc, j2]; ring
  have hmu : mu = ∫ q, k q * D.f1 q ∂D.m := by
    have iD : Integrable (fun q => D.f1 q - D.f0 q) D.m := D.f1_int.sub D.f0_int
    rw [integral_congr_ae hrep, integral_add (D.f1_int.const_mul mu) (iD.const_mul lam),
      integral_const_mul, integral_const_mul, hBmass,
      D.f1_mass]
    ring
  have hmupos : 0 < mu := by
    rw [hmu]
    refine integral_pos_of_nonneg_ne (hkpos.mono fun _ h => h.le) iKf fun h => ?_
    obtain ⟨q, j1, j2⟩ := (h.and hkpos).exists
    exact j2.ne' j1
  have hfoc : ∀ᵐ q ∂D.m, 1 / du (U.h (v q)) = mu + lam * D.lr q := by
    filter_upwards [hkd, hrep, D.f1_pos, D.f1_mul_lr] with q j1 j2 j3 j4
    rw [← j1]
    refine mul_right_cancel₀ j3.ne' ?_
    rw [j2, ← j4]; ring
  set x := ∫ q, v q * D.f1 q ∂D.m with hx
  have iv := ((v1.const_mul (mu + lam)).sub (v0.const_mul lam))
  have hcov : ∫ q, v q * (1 / du (U.h (v q))) * D.f1 q ∂D.m = mu * x + lam * psi := by
    rw [integral_congr_ae hKv, integral_sub (v1.const_mul _) (v0.const_mul _), integral_const_mul,
      integral_const_mul, hic, ← hx]
    ring
  refine ⟨lam, mu, ?_, hmupos, hfoc, iKf.congr hKe.symm, by rw [integral_congr_ae hKe, ← hmu], ?_⟩
  · -- the covariance is positive
    have hxi : x ∈ interior U.levels := mean_mem_interior hint v1
    set c := 1 / du (U.h x) with hc
    have hfun : (fun q => (1 / du (U.h (v q)) - c) * (v q - x) * D.f1 q) =ᵐ[D.m]
        fun q => ((mu + lam) * (v q * D.f1 q) - lam * (v q * D.f0 q)) - x * (k q * D.f1 q) -
          (c * (v q * D.f1 q) - c * x * D.f1 q) := by
      filter_upwards [hkd, hKv] with q j1 j2
      rw [← j2, ← j1]; ring
    have i2 := (iv.sub (iKf.const_mul x))
    have i3 := ((v1.const_mul c).sub (D.f1_int.const_mul (c * x)))
    have hpos : 0 < ∫ q, (1 / du (U.h (v q)) - c) * (v q - x) * D.f1 q ∂D.m := by
      have hp : ∀ᵐ q ∂D.m, 0 ≤ (1 / du (U.h (v q)) - c) * (v q - x) ∧
          (v q ≠ x → 0 < (1 / du (U.h (v q)) - c) * (v q - x)) := by
        filter_upwards [hint] with q j
        rcases lt_trichotomy (v q) x with h | h | h
        · have := mul_pos_of_neg_of_neg
            (sub_neg.2 (Utility.inv_marginal_lt hU hdu j hxi h)) (sub_neg.2 h)
          exact ⟨this.le, fun _ => this⟩
        · rw [h]; simp
        · have := mul_pos (sub_pos.2 (Utility.inv_marginal_lt hU hdu hxi j h)) (sub_pos.2 h)
          exact ⟨this.le, fun _ => this⟩
      refine integral_pos_of_nonneg_ne ?_ ((i2.sub i3).congr hfun.symm) fun h => ?_
      · filter_upwards [hp, D.f1_pos] with q j1 j2 using mul_nonneg j1.1 j2.le
      · refine hfeas.not_ae_const hpsi x ?_
        filter_upwards [h, hp, D.f1_pos] with q j1 j2 j3
        by_contra hvx
        exact (mul_pos (j2.2 hvx) j3).ne' j1
    have e1 := integral_sub i2 i3
    have e2 := integral_sub iv (iKf.const_mul x)
    have e3 := integral_sub (v1.const_mul (mu + lam)) (v0.const_mul lam)
    have e4 := integral_sub (v1.const_mul c) (D.f1_int.const_mul (c * x))
    simp only [Pi.sub_apply, integral_const_mul] at e1 e2 e3 e4
    rw [integral_congr_ae hfun, e1, e2, e3, e4, ← hmu, D.f1_mass, hic, ← hx] at hpos
    have : 0 < lam * psi := by linarith
    exact (mul_pos_iff_of_pos_right hpsi).1 this
  · rw [hcov, integral_congr_ae hKe, ← hmu]; ring

/-- **Appendix 4.2** (Laffont-Martimort, pp. 181-182). Let `t` be an optimal contract, among all
measurable contracts that satisfy (4.88)-(4.89), for a strictly risk-averse agent with
differentiable utility, and let `t(q)` be an interior transfer for almost every `q`. Then both
constraints bind and there are `λ > 0`, `μ > 0` such that, for almost every `q`, (4.90)
`1 / u'(t(q)) = μ + λ (f(q|1) - f(q|0)) / f(q|1)` and (4.92) hold; `μ = E[1/u'(t)]` (4.91); and
`λ ψ = cov(u(t), 1/u'(t))`. Outside a null set, payments are ordered as the likelihood ratios. -/
theorem appendix_4_2 (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du) (hpsi : 0 < psi)
    {t : Ω → ℝ} (ht : D.IsCostMin U U0 psi t)
    (hint : ∀ᵐ q ∂D.m, U.u (t q) ∈ interior U.levels) :
    let E1 : (Ω → ℝ) → ℝ := fun x => ∫ q, x q * D.f1 q ∂D.m
    ∫ q, U.u (t q) * D.f0 q ∂D.m = E1 (fun q => U.u (t q)) - psi ∧
    E1 (fun q => U.u (t q)) - psi = U0 ∧
    ∃ lam mu : ℝ, 0 < lam ∧ 0 < mu ∧
      (∀ᵐ q ∂D.m, 1 / du (t q) = mu + lam * D.lr q) ∧
      mu = E1 (fun q => 1 / du (t q)) ∧
      (∀ᵐ q ∂D.m, lam * (D.f1 q - D.f0 q) * U.u (t q) =
        D.f1 q * U.u (t q) * (1 / du (t q) - E1 fun q => 1 / du (t q))) ∧
      lam * psi = E1 (fun q => U.u (t q) * (1 / du (t q))) -
        E1 (fun q => U.u (t q)) * E1 (fun q => 1 / du (t q)) ∧
      ∃ N : Set Ω, D.m N = 0 ∧ ∀ q ∉ N, ∀ q' ∉ N, (t q < t q' ↔ D.lr q < D.lr q') := by
  intro E1
  obtain ⟨hu, hum, hue⟩ := exists_measurable_extension U.transfers_convex U.u_continuousOn
  have htT := ht.1.2.1
  have hvt : ∀ᵐ q ∂D.m, hu (t q) = U.u (t q) := by
    filter_upwards [htT] with q hq; exact hue _ hq
  have hmin := (continuum_change_of_variables ht.1.1 (hum.comp ht.1.1) htT hvt).1 ht
  obtain ⟨h1, h2, lam, mu, l1, l2, l3, -, l5, l6⟩ := continuum_foc hU hdu hpsi hmin (by
    filter_upwards [hvt, hint] with q j1 j2
    simp only [Function.comp, j1]; exact j2)
  have ed : ∀ᵐ q ∂D.m, U.h (hu (t q)) = t q := by
    filter_upwards [hvt, htT] with q j1 j2; rw [j1, U.h_u _ j2]
  have c0 : ∫ q, (hu ∘ t) q * D.f0 q ∂D.m = ∫ q, U.u (t q) * D.f0 q ∂D.m :=
    integral_congr_ae (by filter_upwards [hvt] with q j; simp only [Function.comp, j])
  have c1 : ∫ q, (hu ∘ t) q * D.f1 q ∂D.m = ∫ q, U.u (t q) * D.f1 q ∂D.m :=
    integral_congr_ae (by filter_upwards [hvt] with q j; simp only [Function.comp, j])
  have c2 : ∫ q, 1 / du (U.h ((hu ∘ t) q)) * D.f1 q ∂D.m = ∫ q, 1 / du (t q) * D.f1 q ∂D.m :=
    integral_congr_ae (by filter_upwards [ed] with q j; simp only [Function.comp, j])
  have c3 : ∫ q, (hu ∘ t) q * (1 / du (U.h ((hu ∘ t) q))) * D.f1 q ∂D.m =
      ∫ q, U.u (t q) * (1 / du (t q)) * D.f1 q ∂D.m :=
    integral_congr_ae (by filter_upwards [ed, hvt] with q j j'
                          simp only [Function.comp]; rw [j, j'])
  rw [c0, c1] at h1
  rw [c1] at h2
  rw [c2] at l5
  rw [c1, c2, c3] at l6
  have l3' : ∀ᵐ q ∂D.m, 1 / du (t q) = mu + lam * D.lr q := by
    filter_upwards [l3, ed] with q j1 j2
    simp only [Function.comp, j2] at j1; exact j1
  refine ⟨h1, h2, lam, mu, l1, l2, l3', l5, ?_, l6, ?_⟩
  · filter_upwards [l3', D.f1_mul_lr] with q j1 j2
    have e : E1 (fun q => 1 / du (t q)) = mu := l5.symm
    rw [e, j1, ← j2]; ring
  · have hgood := l3'.and (hint.and htT)
    refine ⟨{q | ¬ (1 / du (t q) = mu + lam * D.lr q ∧ U.u (t q) ∈ interior U.levels ∧
      t q ∈ U.transfers)}, hgood, fun q hq q' hq' => ?_⟩
    simp only [Set.mem_ofPred_eq, not_not] at hq hq'
    obtain ⟨a1, a2, a3⟩ := hq
    obtain ⟨b1, b2, b3⟩ := hq'
    have := Utility.inv_marginal_lt_iff hU hdu a2 b2
    rw [U.h_u _ a3, U.h_u _ b3, a1, b1, add_lt_add_iff_left, mul_lt_mul_iff_right₀ l1] at this
    rw [this]
    exact (U.u_strictMono.lt_iff_lt a3 b3).symm

/-- **Monotone payments** (p. 182). If the likelihood ratio is strictly increasing in output
(MLRP), an interior optimal contract is strictly increasing outside a null set. -/
theorem claim_4_continuum_monotone [Preorder Ω] (hU : U.RiskAverse) {du : ℝ → ℝ}
    (hdu : U.HasMarginal du) (hpsi : 0 < psi) {t : Ω → ℝ} (ht : D.IsCostMin U U0 psi t)
    (hint : ∀ᵐ q ∂D.m, U.u (t q) ∈ interior U.levels) {S : Set Ω} (hS : D.m Sᶜ = 0)
    (hmlrp : StrictMonoOn D.lr S) :
    ∃ N : Set Ω, D.m N = 0 ∧ ∀ q ∉ N, ∀ q' ∉ N, q < q' → t q < t q' := by
  obtain ⟨-, -, lam, mu, -, -, -, -, -, -, N, hN, hord⟩ := appendix_4_2 hU hdu hpsi ht hint
  refine ⟨N ∪ Sᶜ, measure_union_null hN hS, fun q hq q' hq' hlt => ?_⟩
  simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hq hq'
  exact (hord q hq.1 q' hq'.1).2 (hmlrp hq.2 hq'.2 hlt)

/-- The example: output uniform on `[0, 1]` with effort, with density `2 (1 - q)` without. -/
noncomputable def uniformExample : Densities ℝ :=
  Densities.ofInterval 0 1 (fun q => 2 * (1 - q)) (fun _ => 1) (by fun_prop) (by fun_prop)
    (fun q hq => by linarith [hq.2]) (fun _ _ => one_pos)
    (by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        intervalIntegrable_const intervalIntegral.intervalIntegrable_id, integral_id]
      norm_num)
    (by simp)

/-- **A solved example for Appendix 4.2**, which shows that its hypotheses can be met. With the
uniform example, `h(v) = v + r v² / 2` and `2 ψ < 1 / r`, the contract `t(q) = h(3 ψ (2 q - 1) + ψ)`
is optimal among all contracts, every payment is interior, and payments strictly increase with
output. -/
theorem appendix_4_2_instance {r : ℝ} (hr : 0 < r) (hpsi : 0 < psi) (hsmall : 2 * psi < 1 / r) :
    let t : ℝ → ℝ := fun q => (quadUtility r hr).h (3 * psi * (2 * q - 1) + psi)
    uniformExample.IsCostMin (quadUtility r hr) 0 psi t ∧
      (∀ᵐ q ∂uniformExample.m, (quadUtility r hr).u (t q) ∈ interior (quadUtility r hr).levels) ∧
      StrictMonoOn t (Set.Icc 0 1) ∧ StrictMonoOn uniformExample.lr (Set.Icc 0 1) := by
  intro t
  set v : ℝ → ℝ := fun q => 3 * psi * (2 * q - 1) + psi with hv
  have hlev : interior (quadUtility r hr).levels = Set.Ioi (-(1 / r)) := interior_Ici
  have hvi : ∀ q ∈ Set.Icc (0 : ℝ) 1, v q ∈ interior (quadUtility r hr).levels := by
    intro q hq
    rw [hlev, Set.mem_Ioi]
    have := mul_nonneg hpsi.le hq.1
    simp only [hv]; linarith
  have hae : ∀ {p : ℝ → Prop}, (∀ q ∈ Set.Icc (0 : ℝ) 1, p q) → ∀ᵐ q ∂uniformExample.m, p q :=
    fun h => (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall h)
  have hut : ∀ q ∈ Set.Icc (0 : ℝ) 1, v q = (quadUtility r hr).u (t q) := fun q hq =>
    ((quadUtility r hr).u_h _ (interior_subset (hvi q hq))).symm
  have hci : ∀ {g : ℝ → ℝ}, Continuous g → Integrable g uniformExample.m := fun hg =>
    hg.continuousOn.integrableOn_Icc
  have hI : ∀ {g : ℝ → ℝ}, ∫ q, g q ∂uniformExample.m = ∫ q in (0 : ℝ)..1, g q := fun {g} => by
    change ∫ q in Set.Icc 0 1, g q = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have m1 : ∫ q, v q * uniformExample.f1 q ∂uniformExample.m = psi := by
    rw [hI, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun q => 3 * psi * (q ^ 2 - q) + psi * q) (fun q _ => ?_)
      (Continuous.intervalIntegrable (by
        change Continuous fun q => v q * 1; fun_prop) _ _)]
    · norm_num
    · refine ((((hasDerivAt_id' q).pow 2).sub (hasDerivAt_id' q)).const_mul (3 * psi)).add
        ((hasDerivAt_id' q).const_mul psi) |>.congr_deriv ?_
      change _ = v q * 1
      simp only [hv]; norm_num
  have m0 : ∫ q, v q * uniformExample.f0 q ∂uniformExample.m = 0 := by
    rw [hI, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun q => psi * (-4 * q ^ 3 + 8 * q ^ 2 - 4 * q)) (fun q _ => ?_)
      (Continuous.intervalIntegrable (by
        change Continuous fun q => v q * (2 * (1 - q)); fun_prop) _ _)]
    · norm_num
    · refine ((((hasDerivAt_id' q).pow 3).const_mul (-4)).add
        (((hasDerivAt_id' q).pow 2).const_mul 8) |>.sub
        ((hasDerivAt_id' q).const_mul 4)).const_mul psi |>.congr_deriv ?_
      change _ = v q * (2 * (1 - q))
      simp only [hv]; norm_num; ring
  have hlr : ∀ q, uniformExample.lr q = 2 * q - 1 := fun q => by
    change (1 - 2 * (1 - q)) / 1 = _; ring
  have hopt : uniformExample.IsLevelMin (quadUtility r hr) 0 psi v := by
    refine continuum_sufficient (du := fun x => 1 / Real.sqrt (1 + 2 * r * x))
      (quadUtility_marginal hr) (lam := 3 * r * psi) (mu := 1 + r * psi) ?_ (hae hvi)
      (by positivity) (by positivity) (hae fun q hq => ?_) (by rw [m1, m0]; ring)
      (by rw [m1]; ring)
    · refine ⟨by fun_prop, hae fun q hq => interior_subset (hvi q hq), ?_, ?_, ?_, ?_, ?_⟩
      · exact hci (g := fun q => v q * (2 * (1 - q))) (by fun_prop)
      · exact hci (g := fun q => v q * 1) (by fun_prop)
      · exact hci (g := fun q => (v q + r * v q ^ 2 / 2) * 1) (by fun_prop)
      · rw [m0, m1, sub_self]
      · rw [m1, sub_self]
    · rw [one_div_one_div, hlr]
      have hpos : 0 ≤ 1 + r * v q := by
        have := hvi q hq
        rw [hlev, Set.mem_Ioi] at this
        have h2 := mul_lt_mul_of_pos_left this hr
        have h3 : r * -(1 / r) = -1 := by field_simp
        linarith
      have e : 1 + 2 * r * (quadUtility r hr).h (v q) = (1 + r * v q) ^ 2 := by
        change 1 + 2 * r * (v q + r * v q ^ 2 / 2) = _; ring
      rw [e, Real.sqrt_sq hpos]
      simp only [hv]; ring
  refine ⟨?_, hae fun q hq => by rw [← hut q hq]; exact hvi q hq, fun a ha b hb hab => ?_,
    fun a _ b _ hab => by rw [hlr, hlr]; linarith⟩
  · refine (continuum_change_of_variables ?_ (v := v) (by fun_prop)
      (hae fun q hq => (quadUtility r hr).h_mem _ (interior_subset (hvi q hq))) (hae hut)).2 hopt
    change Measurable fun q => v q + r * v q ^ 2 / 2
    fun_prop
  · refine (quadUtility r hr).h_strictMono (interior_subset (hvi a ha))
      (interior_subset (hvi b hb)) ?_
    have := mul_lt_mul_of_pos_left hab hpsi
    change 3 * psi * (2 * a - 1) + psi < 3 * psi * (2 * b - 1) + psi
    linarith

end Densities

end Incentives.MoralHazard

set_option linter.style.longLine false
#print axioms Incentives.MoralHazard.Utility
#print axioms Incentives.MoralHazard.Utility.mk
#print axioms Incentives.MoralHazard.Utility.transfers
#print axioms Incentives.MoralHazard.Utility.levels
#print axioms Incentives.MoralHazard.Utility.u
#print axioms Incentives.MoralHazard.Utility.h
#print axioms Incentives.MoralHazard.Utility.transfers_convex
#print axioms Incentives.MoralHazard.Utility.u_mem
#print axioms Incentives.MoralHazard.Utility.h_mem
#print axioms Incentives.MoralHazard.Utility.h_u
#print axioms Incentives.MoralHazard.Utility.u_h
#print axioms Incentives.MoralHazard.Utility.h_strictMono
#print axioms Incentives.MoralHazard.Utility.h_convex
#print axioms Incentives.MoralHazard.Utility.RiskAverse
#print axioms Incentives.MoralHazard.Utility.Normalized
#print axioms Incentives.MoralHazard.Utility.DeepPunishment
#print axioms Incentives.MoralHazard.Utility.ClosedSublevels
#print axioms Incentives.MoralHazard.Utility.HasMarginal
#print axioms Incentives.MoralHazard.Utility.levels_convex
#print axioms Incentives.MoralHazard.Utility.mem_of_between
#print axioms Incentives.MoralHazard.Utility.transfer_mem_of_between
#print axioms Incentives.MoralHazard.Utility.DeepPunishment.mem
#print axioms Incentives.MoralHazard.Utility.u_strictMono
#print axioms Incentives.MoralHazard.Utility.h_le_iff
#print axioms Incentives.MoralHazard.Utility.h_lt_iff
#print axioms Incentives.MoralHazard.Utility.u_concave
#print axioms Incentives.MoralHazard.Utility.RiskAverse.u_strictConcave
#print axioms Incentives.MoralHazard.Utility.Normalized.zero_level
#print axioms Incentives.MoralHazard.Utility.Normalized.h_zero
#print axioms Incentives.MoralHazard.Utility.h_continuousOn
#print axioms Incentives.MoralHazard.Utility.h_mem_interior
#print axioms Incentives.MoralHazard.Utility.hasDerivAt_h
#print axioms Incentives.MoralHazard.Utility.deriv_lt_of_strictConvex
#print axioms Incentives.MoralHazard.Utility.inv_marginal_lt
#print axioms Incentives.MoralHazard.Utility.inv_marginal_lt_iff
#print axioms Incentives.MoralHazard.Utility.inv_marginal_eq_iff
#print axioms Incentives.MoralHazard.Utility.inv_marginal_pos
#print axioms Incentives.MoralHazard.Utility.closedSublevels_of_deep
#print axioms Incentives.MoralHazard.Utility.closedSublevels_of_min
#print axioms Incentives.MoralHazard.Utility.ofConcave
#print axioms Incentives.MoralHazard.Utility.ofConcave_riskAverse
#print axioms Incentives.MoralHazard.Utility.restrict
#print axioms Incentives.MoralHazard.Utility.restrict_riskAverse
#print axioms Incentives.MoralHazard.riskNeutral
#print axioms Incentives.MoralHazard.logUtility
#print axioms Incentives.MoralHazard.logUtility_riskAverse
#print axioms Incentives.MoralHazard.logUtility_normalized
#print axioms Incentives.MoralHazard.logUtility_deep
#print axioms Incentives.MoralHazard.logUtility_closed
#print axioms Incentives.MoralHazard.logUtility_marginal
#print axioms Incentives.MoralHazard.cara_strictConcave
#print axioms Incentives.MoralHazard.caraUtility
#print axioms Incentives.MoralHazard.caraUtility_riskAverse
#print axioms Incentives.MoralHazard.caraUtility_normalized
#print axioms Incentives.MoralHazard.caraUtility_marginal
#print axioms Incentives.MoralHazard.caraUtility_deep
#print axioms Incentives.MoralHazard.caraUtility_closed
#print axioms Incentives.MoralHazard.Pair
#print axioms Incentives.MoralHazard.Pair.mk
#print axioms Incentives.MoralHazard.Pair.hi
#print axioms Incentives.MoralHazard.Pair.lo
#print axioms Incentives.MoralHazard.Pair.mean
#print axioms Incentives.MoralHazard.Pair.map
#print axioms Incentives.MoralHazard.Pair.const
#print axioms Incentives.MoralHazard.Pair.InSet
#print axioms Incentives.MoralHazard.Pair.mean_const
#print axioms Incentives.MoralHazard.Pair.mean_sub_mean
#print axioms Incentives.MoralHazard.Utility.jensen_pair
#print axioms Incentives.MoralHazard.Utility.RiskAverse.jensen_pair_lt
#print axioms Incentives.MoralHazard.Binary
#print axioms Incentives.MoralHazard.Binary.mk
#print axioms Incentives.MoralHazard.Binary.p0
#print axioms Incentives.MoralHazard.Binary.p1
#print axioms Incentives.MoralHazard.Binary.psi
#print axioms Incentives.MoralHazard.Binary.p0_nonneg
#print axioms Incentives.MoralHazard.Binary.p0_lt_p1
#print axioms Incentives.MoralHazard.Binary.p1_lt_one
#print axioms Incentives.MoralHazard.Binary.psi_pos
#print axioms Incentives.MoralHazard.Binary.instanceA
#print axioms Incentives.MoralHazard.Binary.dp
#print axioms Incentives.MoralHazard.Binary.dp_pos
#print axioms Incentives.MoralHazard.Binary.p1_pos
#print axioms Incentives.MoralHazard.Binary.p0_lt_one
#print axioms Incentives.MoralHazard.Binary.prob
#print axioms Incentives.MoralHazard.Binary.disutility
#print axioms Incentives.MoralHazard.Binary.prob_mem
#print axioms Incentives.MoralHazard.Binary.agentUtility
#print axioms Incentives.MoralHazard.Binary.IC
#print axioms Incentives.MoralHazard.Binary.PC
#print axioms Incentives.MoralHazard.Binary.IncentiveFeasible
#print axioms Incentives.MoralHazard.Binary.LevelFeasible
#print axioms Incentives.MoralHazard.Binary.IsCostMin
#print axioms Incentives.MoralHazard.Binary.profit
#print axioms Incentives.MoralHazard.Binary.profit_eq
#print axioms Incentives.MoralHazard.Binary.benefit
#print axioms Incentives.MoralHazard.Binary.IsOptimalInducing
#print axioms Incentives.MoralHazard.Binary.isOptimalInducing_iff
#print axioms Incentives.MoralHazard.Binary.Induces
#print axioms Incentives.MoralHazard.Binary.Accepts
#print axioms Incentives.MoralHazard.Binary.induces_true_iff
#print axioms Incentives.MoralHazard.Binary.IsOptimalPolicy
#print axioms Incentives.MoralHazard.Binary.IsSecondBest
#print axioms Incentives.MoralHazard.Binary.IsFirstBest
#print axioms Incentives.MoralHazard.Binary.IncentiveFeasible.levels
#print axioms Incentives.MoralHazard.Binary.LevelFeasible.contract
#print axioms Incentives.MoralHazard.Binary.map_h_map_u
#print axioms Incentives.MoralHazard.Binary.map_u_map_h
#print axioms Incentives.MoralHazard.Binary.claim_4_change_of_variables
#print axioms Incentives.MoralHazard.Binary.level_ic_iff
#print axioms Incentives.MoralHazard.Binary.effort_choice
#print axioms Incentives.MoralHazard.Binary.IsOptimalPolicy.cost_min
#print axioms Incentives.MoralHazard.Binary.accepts_cost
#print axioms Incentives.MoralHazard.Binary.accepts_unique
#print axioms Incentives.MoralHazard.Binary.induces_false_cost
#print axioms Incentives.MoralHazard.Binary.claim_4_first_best_contract
#print axioms Incentives.MoralHazard.Binary.equation_4_5_4_6
#print axioms Incentives.MoralHazard.Binary.first_best_effort
#print axioms Incentives.MoralHazard.Binary.equation_4_9
#print axioms Incentives.MoralHazard.Binary.second_best_effort
#print axioms Incentives.MoralHazard.Binary.second_best_of_infeasible
#print axioms Incentives.MoralHazard.Binary.outputCdf
#print axioms Incentives.MoralHazard.Binary.claim_4_fosd
#print axioms Incentives.MoralHazard.Binary.binding
#print axioms Incentives.MoralHazard.Binary.spread_pos
#print axioms Incentives.MoralHazard.Binary.binding_mean
#print axioms Incentives.MoralHazard.Binary.binding_spread
#print axioms Incentives.MoralHazard.Binary.dp_mul_spread
#print axioms Incentives.MoralHazard.Binary.binding_eq
#print axioms Incentives.MoralHazard.Binary.binding_unique
#print axioms Incentives.MoralHazard.Binary.binding_constraints
#print axioms Incentives.MoralHazard.rn_feasible_iff
#print axioms Incentives.MoralHazard.rn_binding_cost_min
#print axioms Incentives.MoralHazard.rn_cost_min_iff
#print axioms Incentives.MoralHazard.equation_4_12_4_13
#print axioms Incentives.MoralHazard.proposition_4_1
#print axioms Incentives.MoralHazard.Binary.salePrice
#print axioms Incentives.MoralHazard.remark_4_2_residual_claimant
#print axioms Incentives.MoralHazard.limitedLiability
#print axioms Incentives.MoralHazard.ll_feasible_iff
#print axioms Incentives.MoralHazard.claim_4_17_redundant
#print axioms Incentives.MoralHazard.Binary.llContract
#print axioms Incentives.MoralHazard.Binary.llThreshold
#print axioms Incentives.MoralHazard.Binary.llContract_mean
#print axioms Incentives.MoralHazard.ll_cost_lower
#print axioms Incentives.MoralHazard.proposition_4_2
#print axioms Incentives.MoralHazard.proposition_4_2_all
#print axioms Incentives.MoralHazard.proposition_4_2_binding_printed_false
#print axioms Incentives.MoralHazard.proposition_4_2_rent_printed_false
#print axioms Incentives.MoralHazard.Binary.llCost
#print axioms Incentives.MoralHazard.ll_cost_min
#print axioms Incentives.MoralHazard.ll_zero_level
#print axioms Incentives.MoralHazard.equation_4_22_4_23
#print axioms Incentives.MoralHazard.proposition_4_3
#print axioms Incentives.MoralHazard.appendix_4_1_printed_false
#print axioms Incentives.MoralHazard.chord_le
#print axioms Incentives.MoralHazard.chord_lt
#print axioms Incentives.MoralHazard.Binary.binding_lt
#print axioms Incentives.MoralHazard.Binary.binding_between
#print axioms Incentives.MoralHazard.Binary.binding_hi_le
#print axioms Incentives.MoralHazard.Binary.bindingContract
#print axioms Incentives.MoralHazard.Binary.secondBestCost
#print axioms Incentives.MoralHazard.Binary.secondBestCost_eq
#print axioms Incentives.MoralHazard.Binary.binding_cheapest
#print axioms Incentives.MoralHazard.Binary.binding_levelFeasible
#print axioms Incentives.MoralHazard.Binary.binding_isCostMin
#print axioms Incentives.MoralHazard.Binary.proposition_4_4
#print axioms Incentives.MoralHazard.Binary.claim_4_full_insurance
#print axioms Incentives.MoralHazard.Binary.feasible_iff_of_deep
#print axioms Incentives.MoralHazard.Binary.proposition_4_4_bounded_utility
#print axioms Incentives.MoralHazard.Binary.no_optimum_of_open_levels
#print axioms Incentives.MoralHazard.Binary.equation_4_26_4_31
#print axioms Incentives.MoralHazard.Binary.equation_4_27_printed_false
#print axioms Incentives.MoralHazard.Binary.equation_4_34
#print axioms Incentives.MoralHazard.Binary.equation_4_36
#print axioms Incentives.MoralHazard.Binary.proposition_4_5
#print axioms Incentives.MoralHazard.Binary.proposition_4_5_risk_neutral
#print axioms Incentives.MoralHazard.Binary.claim_4_10_reinsurance
#print axioms Incentives.MoralHazard.Utility.scale
#print axioms Incentives.MoralHazard.Utility.scale_riskAverse
#print axioms Incentives.MoralHazard.proposition_4_5_printed_false
#print axioms Incentives.MoralHazard.proposition_4_4_instance
#print axioms Incentives.MoralHazard.secondBestCost_log
#print axioms Incentives.MoralHazard.quadUtility
#print axioms Incentives.MoralHazard.quadUtility_riskAverse
#print axioms Incentives.MoralHazard.quadUtility_normalized
#print axioms Incentives.MoralHazard.quadUtility_closed
#print axioms Incentives.MoralHazard.quadUtility_marginal
#print axioms Incentives.MoralHazard.footnote_4_6
#print axioms Incentives.MoralHazard.quad_cost
#print axioms Incentives.MoralHazard.equation_4_37
#print axioms Incentives.MoralHazard.equation_4_37_outside_range
#print axioms Incentives.MoralHazard.equation_4_38
#print axioms Incentives.MoralHazard.quadAgencyCost
#print axioms Incentives.MoralHazard.equation_4_39
#print axioms Incentives.MoralHazard.claim_4_agency_cost_monotone
#print axioms Incentives.MoralHazard.claim_4_eta_printed_false
#print axioms Incentives.MoralHazard.claim_4_variance
#print axioms Incentives.MoralHazard.InfoStructure
#print axioms Incentives.MoralHazard.InfoStructure.mk
#print axioms Incentives.MoralHazard.InfoStructure.p0
#print axioms Incentives.MoralHazard.InfoStructure.p1
#print axioms Incentives.MoralHazard.InfoStructure.p0_nonneg
#print axioms Incentives.MoralHazard.InfoStructure.p1_nonneg
#print axioms Incentives.MoralHazard.InfoStructure.p0_sum
#print axioms Incentives.MoralHazard.InfoStructure.p1_sum
#print axioms Incentives.MoralHazard.InfoStructure.dp
#print axioms Incentives.MoralHazard.InfoStructure.lr
#print axioms Incentives.MoralHazard.InfoStructure.dp_sum
#print axioms Incentives.MoralHazard.InfoStructure.p1_mul_lr
#print axioms Incentives.MoralHazard.InfoStructure.sum_dp_mul
#print axioms Incentives.MoralHazard.InfoStructure.sum_p1_const
#print axioms Incentives.MoralHazard.InfoStructure.sum_p0_const
#print axioms Incentives.MoralHazard.InfoStructure.p1_le_one
#print axioms Incentives.MoralHazard.InfoStructure.IncentiveFeasible
#print axioms Incentives.MoralHazard.InfoStructure.LevelFeasible
#print axioms Incentives.MoralHazard.InfoStructure.IsCostMin
#print axioms Incentives.MoralHazard.InfoStructure.levelCost
#print axioms Incentives.MoralHazard.InfoStructure.implementationCost
#print axioms Incentives.MoralHazard.InfoStructure.IncentiveFeasible.levels
#print axioms Incentives.MoralHazard.InfoStructure.levelCost_u
#print axioms Incentives.MoralHazard.InfoStructure.LevelFeasible.contract
#print axioms Incentives.MoralHazard.InfoStructure.isCostMin_iff
#print axioms Incentives.MoralHazard.InfoStructure.isCostMin_h_iff
#print axioms Incentives.MoralHazard.InfoStructure.jensen
#print axioms Incentives.MoralHazard.InfoStructure.jensen_eq
#print axioms Incentives.MoralHazard.InfoStructure.firstBest_le
#print axioms Incentives.MoralHazard.InfoStructure.costs_bddBelow
#print axioms Incentives.MoralHazard.InfoStructure.IsCostMin.cost_eq
#print axioms Incentives.MoralHazard.InfoStructure.effort_choice_iff
#print axioms Incentives.MoralHazard.InfoStructure.footnote_4_14
#print axioms Incentives.MoralHazard.InfoStructure.footnote_4_8
#print axioms Incentives.MoralHazard.Pair.toFun
#print axioms Incentives.MoralHazard.Binary.toInfo
#print axioms Incentives.MoralHazard.Binary.toInfo_p1_pos
#print axioms Incentives.MoralHazard.Binary.toInfo_sum1
#print axioms Incentives.MoralHazard.Binary.toInfo_sum0
#print axioms Incentives.MoralHazard.Binary.levelFeasible_iff_info
#print axioms Incentives.MoralHazard.Binary.incentiveFeasible_iff_info
#print axioms Incentives.MoralHazard.Binary.isCostMin_iff_info
#print axioms Incentives.MoralHazard.Binary.toInfo_lr
#print axioms Incentives.MoralHazard.InfoStructure.lln_feasible_iff
#print axioms Incentives.MoralHazard.InfoStructure.lln_participation
#print axioms Incentives.MoralHazard.InfoStructure.exists_dp_pos
#print axioms Incentives.MoralHazard.InfoStructure.lr_pos_iff
#print axioms Incentives.MoralHazard.InfoStructure.lln_isCostMin_iff
#print axioms Incentives.MoralHazard.InfoStructure.lln_bang_bang
#print axioms Incentives.MoralHazard.InfoStructure.equation_4_43
#print axioms Incentives.MoralHazard.InfoStructure.MLRP
#print axioms Incentives.MoralHazard.InfoStructure.proposition_4_6
#print axioms Incentives.MoralHazard.InfoStructure.footnote_4_9
#print axioms Incentives.MoralHazard.InfoStructure.tieExample
#print axioms Incentives.MoralHazard.InfoStructure.proposition_4_6_printed_false
#print axioms Incentives.MoralHazard.InfoStructure.nonMonotoneExample
#print axioms Incentives.MoralHazard.InfoStructure.nonMonotoneExample_p1_pos
#print axioms Incentives.MoralHazard.InfoStructure.example_4_6_not_mlrp
#print axioms Incentives.MoralHazard.InfoStructure.example_4_6_optimal
#print axioms Incentives.MoralHazard.InfoStructure.example_4_6_printed_false
#print axioms Incentives.MoralHazard.exists_multipliers
#print axioms Incentives.MoralHazard.Utility.RiskAverse.two_slopes
#print axioms Incentives.MoralHazard.InfoStructure.IsLevelMin
#print axioms Incentives.MoralHazard.InfoStructure.isCostMin_iff_levelMin
#print axioms Incentives.MoralHazard.InfoStructure.isLevelMin_iff
#print axioms Incentives.MoralHazard.InfoStructure.LevelFeasible.mix
#print axioms Incentives.MoralHazard.InfoStructure.isLevelMin_unique
#print axioms Incentives.MoralHazard.InfoStructure.isCostMin_unique
#print axioms Incentives.MoralHazard.InfoStructure.LevelFeasible.not_const
#print axioms Incentives.MoralHazard.InfoStructure.ic_binds
#print axioms Incentives.MoralHazard.InfoStructure.pc_binds
#print axioms Incentives.MoralHazard.InfoStructure.exists_lower_of_interior
#print axioms Incentives.MoralHazard.InfoStructure.exists_isLevelMin
#print axioms Incentives.MoralHazard.InfoStructure.exists_isCostMin
#print axioms Incentives.MoralHazard.InfoStructure.feasible_iff_of_univ
#print axioms Incentives.MoralHazard.InfoStructure.equation_4_46_4_48
#print axioms Incentives.MoralHazard.InfoStructure.kt_sufficient
#print axioms Incentives.MoralHazard.InfoStructure.kt_iff
#print axioms Incentives.MoralHazard.InfoStructure.claim_4_payment_order
#print axioms Incentives.MoralHazard.InfoStructure.claim_4_monotone_iff_mlrp
#print axioms Incentives.MoralHazard.InfoStructure.section_4_6_2
#print axioms Incentives.MoralHazard.InfoStructure.example_4_6_risk_averse
#print axioms Incentives.MoralHazard.claim_4_kuhn_tucker
#print axioms Incentives.MoralHazard.InfoStructure.withSignal
#print axioms Incentives.MoralHazard.InfoStructure.withNoise
#print axioms Incentives.MoralHazard.InfoStructure.marginal
#print axioms Incentives.MoralHazard.InfoStructure.marginal_sum
#print axioms Incentives.MoralHazard.InfoStructure.levelFeasible_ignore_iff
#print axioms Incentives.MoralHazard.InfoStructure.levelCost_ignore
#print axioms Incentives.MoralHazard.InfoStructure.proposition_4_7_iff
#print axioms Incentives.MoralHazard.InfoStructure.lr_indep_iff_sufficient
#print axioms Incentives.MoralHazard.InfoStructure.withSignal_lr_iff
#print axioms Incentives.MoralHazard.InfoStructure.proposition_4_7
#print axioms Incentives.MoralHazard.InfoStructure.proposition_4_7_value
#print axioms Incentives.MoralHazard.InfoStructure.equation_4_53
#print axioms Incentives.MoralHazard.InfoStructure.uninformative_no_value
#print axioms Incentives.MoralHazard.InfoStructure.proposition_4_7_needs_risk_aversion
#print axioms Incentives.MoralHazard.binarySignal
#print axioms Incentives.MoralHazard.equation_4_49_4_52
#print axioms Incentives.MoralHazard.proposition_4_7_marginal_reading_false
#print axioms Incentives.MoralHazard.InfoStructure.Blackwell
#print axioms Incentives.MoralHazard.InfoStructure.WeaklyMoreEfficient
#print axioms Incentives.MoralHazard.InfoStructure.garble_sum
#print axioms Incentives.MoralHazard.InfoStructure.equation_4_54
#print axioms Incentives.MoralHazard.InfoStructure.proposition_4_8
#print axioms Incentives.MoralHazard.InfoStructure.proposition_4_8_optimal
#print axioms Incentives.MoralHazard.InfoStructure.decisionValue
#print axioms Incentives.MoralHazard.InfoStructure.decisionValue_le
#print axioms Incentives.MoralHazard.InfoStructure.probVectors
#print axioms Incentives.MoralHazard.InfoStructure.probVectors_convex
#print axioms Incentives.MoralHazard.InfoStructure.probVectors_compact
#print axioms Incentives.MoralHazard.InfoStructure.garblings_closed_convex
#print axioms Incentives.MoralHazard.InfoStructure.claim_4_blackwell_decision
#print axioms Incentives.MoralHazard.InfoStructure.LRSpread
#print axioms Incentives.MoralHazard.InfoStructure.LRConvexOrder
#print axioms Incentives.MoralHazard.InfoStructure.p1_mul_one_sub_lr
#print axioms Incentives.MoralHazard.InfoStructure.decisionValue_eq_lr
#print axioms Incentives.MoralHazard.InfoStructure.kim_tfae
#print axioms Incentives.MoralHazard.InfoStructure.kim_ranking
#print axioms Incentives.MoralHazard.Binary.implementationCost_eq
#print axioms Incentives.MoralHazard.Binary.of
#print axioms Incentives.MoralHazard.exp_nat_mul_log
#print axioms Incentives.MoralHazard.kim_direction_printed_false
#print axioms Incentives.MoralHazard.cost_example
#print axioms Incentives.MoralHazard.kim_formula_printed_false
#print axioms Incentives.MoralHazard.claim_4_8_converse_false
#print axioms Incentives.MoralHazard.claim_4_efficiency_wage
#print axioms Incentives.MoralHazard.claim_4_efficiency_wage_printed_false
#print axioms Incentives.MoralHazard.equation_4_60_4_61
#print axioms Incentives.MoralHazard.shareContract
#print axioms Incentives.MoralHazard.equation_4_62_4_64
#print axioms Incentives.MoralHazard.claim_4_share_comparative_statics
#print axioms Incentives.MoralHazard.equation_4_65_4_66
#print axioms Incentives.MoralHazard.claim_4_sharecropping_fixed_fee
#print axioms Incentives.MoralHazard.wholesaleProfit
#print axioms Incentives.MoralHazard.claim_4_wholesale
#print axioms Incentives.MoralHazard.claim_4_wholesale_foc
#print axioms Incentives.MoralHazard.claim_4_wholesale_price_exists
#print axioms Incentives.MoralHazard.claim_4_wholesale_instance
#print axioms Incentives.MoralHazard.netPayment
#print axioms Incentives.MoralHazard.IsOptimalLoan
#print axioms Incentives.MoralHazard.claim_4_financial_change_of_variables
#print axioms Incentives.MoralHazard.equation_4_69_4_70
#print axioms Incentives.MoralHazard.equation_4_71_corrected
#print axioms Incentives.MoralHazard.equation_4_71_printed_false
#print axioms Incentives.MoralHazard.claim_4_credit_rationing
#print axioms Incentives.MoralHazard.claim_4_loan_violates_limited_liability
#print axioms Incentives.MoralHazard.claim_4_debt_contract
#print axioms Incentives.MoralHazard.equation_4_72_reversed
#print axioms Incentives.MoralHazard.equation_4_72_printed_false
#print axioms Incentives.MoralHazard.equation_4_73_4_75
#print axioms Incentives.MoralHazard.uninsured
#print axioms Incentives.MoralHazard.noInsurance
#print axioms Incentives.MoralHazard.footnote_4_16
#print axioms Incentives.MoralHazard.equation_4_76_4_79
#print axioms Incentives.MoralHazard.agencyCost
#print axioms Incentives.MoralHazard.equation_4_80
#print axioms Incentives.MoralHazard.equation_4_80_printed_false
#print axioms Incentives.MoralHazard.claim_4_prudence
#print axioms Incentives.MoralHazard.footnote_4_17
#print axioms Incentives.MoralHazard.CompetitiveFeasible
#print axioms Incentives.MoralHazard.IsCompetitive
#print axioms Incentives.MoralHazard.profit_nonneg_iff
#print axioms Incentives.MoralHazard.equation_4_87
#print axioms Incentives.MoralHazard.secondBestCost_strictMono
#print axioms Incentives.MoralHazard.competitive_exists
#print axioms Incentives.MoralHazard.equation_4_83_4_86
#print axioms Incentives.MoralHazard.competitive_kt_sufficient
#print axioms Incentives.MoralHazard.claim_4_first_best_insurance
#print axioms Incentives.MoralHazard.claim_4_competitive_loss
#print axioms Incentives.MoralHazard.claim_4_no_breakdown
#print axioms Incentives.MoralHazard.claim_4_market_breakdown
#print axioms Incentives.MoralHazard.claim_4_social_value_printed_false
#print axioms Incentives.MoralHazard.claim_4_social_value
#print axioms Incentives.MoralHazard.Densities
#print axioms Incentives.MoralHazard.Densities.mk
#print axioms Incentives.MoralHazard.Densities.m
#print axioms Incentives.MoralHazard.Densities.f0
#print axioms Incentives.MoralHazard.Densities.f1
#print axioms Incentives.MoralHazard.Densities.f0_meas
#print axioms Incentives.MoralHazard.Densities.f1_meas
#print axioms Incentives.MoralHazard.Densities.f0_nonneg
#print axioms Incentives.MoralHazard.Densities.f1_pos
#print axioms Incentives.MoralHazard.Densities.f0_mass
#print axioms Incentives.MoralHazard.Densities.f1_mass
#print axioms Incentives.MoralHazard.Densities.ofInterval
#print axioms Incentives.MoralHazard.Utility.u_continuousOn
#print axioms Incentives.MoralHazard.exists_measurable_extension
#print axioms Incentives.MoralHazard.Densities.lr
#print axioms Incentives.MoralHazard.Densities.f0_int
#print axioms Incentives.MoralHazard.Densities.f1_int
#print axioms Incentives.MoralHazard.Densities.IncentiveFeasible
#print axioms Incentives.MoralHazard.Densities.IsCostMin
#print axioms Incentives.MoralHazard.Densities.LevelFeasible
#print axioms Incentives.MoralHazard.Densities.IsLevelMin
#print axioms Incentives.MoralHazard.Densities.feasible_iff
#print axioms Incentives.MoralHazard.Densities.continuum_change_of_variables
#print axioms Incentives.MoralHazard.Densities.f1_mul_lr
#print axioms Incentives.MoralHazard.Densities.continuum_sufficient
#print axioms Incentives.MoralHazard.Densities.integral_pos_of_nonneg_ne
#print axioms Incentives.MoralHazard.Densities.abs_h_le
#print axioms Incentives.MoralHazard.Densities.continuum_unique
#print axioms Incentives.MoralHazard.Densities.core
#print axioms Incentives.MoralHazard.Densities.core_mono
#print axioms Incentives.MoralHazard.Densities.core_exhausts
#print axioms Incentives.MoralHazard.Densities.core_measurable
#print axioms Incentives.MoralHazard.Densities.variations
#print axioms Incentives.MoralHazard.Densities.core_bounds
#print axioms Incentives.MoralHazard.Densities.bounded_mul_int
#print axioms Incentives.MoralHazard.Densities.variation_foc
#print axioms Incentives.MoralHazard.Densities.ae_of_variations
#print axioms Incentives.MoralHazard.Densities.variations_linear
#print axioms Incentives.MoralHazard.Densities.ae_m_neBot
#print axioms Incentives.MoralHazard.Densities.LevelFeasible.not_ae_const
#print axioms Incentives.MoralHazard.Densities.mean_mem_interior
#print axioms Incentives.MoralHazard.Densities.continuum_foc
#print axioms Incentives.MoralHazard.Densities.appendix_4_2
#print axioms Incentives.MoralHazard.Densities.claim_4_continuum_monotone
#print axioms Incentives.MoralHazard.Densities.uniformExample
#print axioms Incentives.MoralHazard.Densities.appendix_4_2_instance
