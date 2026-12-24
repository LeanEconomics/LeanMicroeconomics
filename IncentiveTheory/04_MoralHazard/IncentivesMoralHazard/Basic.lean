/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import MWGPrincipalAgent.Basic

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
