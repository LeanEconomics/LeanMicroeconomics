/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesParticipationConstraints.Ironing

/-!
# Bunching intervals and the Pontryagin conditions

Laffont and Martimort, Appendix 3.1 (pp. 139-141): the conditions that the book derives from the
Pontryagin principle, proved here for every optimal contract of `Ironing`.

* `equation_3_128`: at a type where the schedule is not flat, the output is the pointwise second
  best.
* `claim_3_bunching_ends`, `equation_3_129`, `equation_3_130`, `equation_3_131`: the output of a
  bunching interval `(θ₀, θ₁)`; `claim_3_bunching_boundary`: `q̄ = qSB(θ₀) = qSB(θ₁)`.
* `ironMultiplier`: the multiplier `μ` of (3.124); `equation_3_127`: its derivative.
  `claim_3_multiplier`: at an optimal contract `μ ≥ 0`, with `μ = 0` at all types that are not
  interior to a bunching interval; `claim_3_pontryagin_iff`: for contracts with positive outputs
  these conditions are necessary and sufficient for optimality.
* `claim_3_bunching`, `claim_3_bunching_example`: a type distribution for which `qSB` is not
  monotone and every optimal contract has the bunching interval `(7/4, 17/8)`.

Corrections. (3.127) has the wrong sign: from (3.126), `μ̇ = -∂H/∂q = -(S'(q) - θ - F/f) f`. With
the printed sign the multiplier would be negative on bunching intervals. (3.128) at the ends of a
bunching interval requires a density that is continuous there and an upper end below `θ̄`.
-/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction
open MeasureTheory
open scoped Topology

variable {S S' : ℝ → ℝ} {D : MWG.MechanismDesign.TypeDensity} {q : ℝ → ℝ}

/-- The marginal type of the unit `c`, if the schedule exceeds `c` below `θ` but not above `θ`. -/
theorem levelCut_eq {θ c : ℝ} (hθ : θ ∈ Set.Icc D.lo D.hi)
    (h1 : ∀ x ∈ Set.Icc D.lo D.hi, x < θ → c < q x)
    (h2 : ∀ x ∈ Set.Icc D.lo D.hi, θ < x → q x ≤ c) : levelCut D.lo D.hi q c = θ := by
  obtain ⟨c1, c2, c3⟩ := levelCut_facts D.lo_lt_hi.le q c
  refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
  · obtain ⟨x, hx, h3, h4⟩ := c3 θ hθ.1 h
    exact absurd (h2 x hx h3) (not_le.2 h4)
  · obtain ⟨x, h3, h4⟩ := exists_between h
    have hx : x ∈ Set.Icc D.lo D.hi := ⟨c1.1.trans h3.le, h4.le.trans hθ.2⟩
    exact absurd (c2 x hx (h1 x hx h4)) (not_le.2 h3)

/-- If the schedule is at least `c > s` below `θ`, the marginal type of the unit `s` is at least
`θ`. -/
theorem levelCut_ge {θ s : ℝ} (hθ : θ ∈ Set.Icc D.lo D.hi)
    (h1 : ∀ x ∈ Set.Icc D.lo D.hi, x < θ → s < q x) : θ ≤ levelCut D.lo D.hi q s := by
  refine not_lt.1 fun h => ?_
  obtain ⟨c1, c2, -⟩ := levelCut_facts D.lo_lt_hi.le q s
  obtain ⟨x, h3, h4⟩ := exists_between h
  have hx : x ∈ Set.Icc D.lo D.hi := ⟨c1.1.trans h3.le, h4.le.trans hθ.2⟩
  exact absurd (c2 x hx (h1 x hx h4)) (not_le.2 h3)

/-- If the schedule is at least `c > 0` below `θ` and less than `c` above `θ`, and every unit has an
optimal marginal type, then `θ` is an optimal marginal type for the unit `c`. -/
theorem isCut_of_right (hS : SurplusFn S S') (hq : AntitoneOn q (Set.Icc D.lo D.hi))
    (hcut : ∀ s, 0 < s → IsCut D (S' s) (levelCut D.lo D.hi q s)) {θ c : ℝ} (hc : 0 < c)
    (hθ : θ ∈ Set.Icc D.lo D.hi) (h1 : ∀ x ∈ Set.Icc D.lo D.hi, x < θ → c ≤ q x)
    (h2 : ∀ x ∈ Set.Icc D.lo D.hi, θ < x → q x < c) : IsCut D (S' c) θ := by
  have hle := D.lo_lt_hi.le
  have hx : Filter.Tendsto (levelCut D.lo D.hi q) (𝓝[<] c) (𝓝 θ) := by
    refine tendsto_order.2 ⟨fun η hη => ?_, fun η hη => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact hη.trans_le (levelCut_ge hθ fun x hx h3 => lt_of_lt_of_le hs (h1 x hx h3))
    · rcases lt_or_ge D.hi η with h | h
      · exact Filter.Eventually.of_forall fun s => (levelCut_facts hle q s).1.2.trans_lt h
      · obtain ⟨y, h3, h4⟩ := exists_between hη
        have hyI : y ∈ Set.Icc D.lo D.hi := ⟨hθ.1.trans h3.le, h4.le.trans h⟩
        filter_upwards [Ioo_mem_nhdsLT (h2 y hyI h3)] with s hs
        refine lt_of_le_of_lt (not_lt.1 fun h5 => ?_) h4
        obtain ⟨x, hx, h6, h7⟩ := (levelCut_facts hle q s).2.2 y hyI.1 h5
        exact absurd h7 (not_lt.2 ((hq hyI hx h6.le).trans hs.1.le))
  have hk : Filter.Tendsto S' (𝓝[<] c) (𝓝 (S' c)) :=
    ((conc_deriv_continuous hS.concaveFn).continuousAt (Ioi_mem_nhds hc)).tendsto.mono_left
      nhdsWithin_le_nhds
  exact isCut_limit hk hx (by filter_upwards [Ioo_mem_nhdsLT hc] with s hs using hcut s hs.1)

/-- The distribution function is differentiable where the density is continuous. -/
theorem cdf_hasDerivAt {θ : ℝ} (hc : ContinuousAt D.dens θ) : HasDerivAt D.cdf (D.dens θ) θ :=
  intervalIntegral.integral_hasDerivAt_right D.integrable_dens.intervalIntegrable
    D.measurable_dens.stronglyMeasurable.stronglyMeasurableAtFilter hc

/-- The first-order condition of an interior optimal marginal type: its virtual cost is the marginal
surplus. -/
theorem isCut_foc {k θ : ℝ} (h : IsCut D k θ) (hθ : θ ∈ Set.Ioo D.lo D.hi)
    (hc : ContinuousAt D.dens θ) : k = virtualCost D θ := by
  have hl : IsLocalMax (fun x => (k - x) * D.cdf x) θ := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with y hy using h.2 y ⟨hy.1.le, hy.2.le⟩
  have h1 := hl.hasDerivAt_eq_zero (((hasDerivAt_id' θ).const_sub k).mul (cdf_hasDerivAt hc))
  have h2 := D.dens_pos θ ⟨hθ.1.le, hθ.2.le⟩
  unfold virtualCost
  field_simp
  linarith

/-- **(3.128)** (Laffont-Martimort, p. 140). Let `m` be an optimal contract and `θ` an interior type
with a positive output, at which the density is continuous, and which is not interior to a flat part
of the schedule: all lower types produce more, or all higher types produce less. Then
`S'(q(θ)) = θ + F(θ)/f(θ)`, so that `q(θ) = qSB(θ)`. -/
theorem equation_3_128 (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo)
    {m : (ℝ → ℝ) × (ℝ → ℝ)} (hm : IsBest (ScreenFeasible D) (screenPayoff S D) m) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo D.lo D.hi) (hq0 : 0 < m.1 θ) (hc : ContinuousAt D.dens θ)
    (hflat : (∀ x ∈ Set.Icc D.lo D.hi, x < θ → m.1 θ < m.1 x) ∨
      ∀ x ∈ Set.Icc D.lo D.hi, θ < x → m.1 x < m.1 θ) :
    S' (m.1 θ) = virtualCost D θ ∧ m.1 θ = sbOutput S D θ := by
  obtain ⟨f1, c1, -⟩ := (claim_3_ironing_optimal_iff hS hb).1 hm
  have hq := (equation_2_126 f1.2.1).2
  have hθ' := Set.Ioo_subset_Icc_self hθ
  have h : IsCut D (S' (m.1 θ)) θ := by
    rcases hflat with h | h
    · have := c1 _ hq0
      rwa [levelCut_eq hθ' h fun x hx hlt => hq hθ' hx hlt.le] at this
    · exact isCut_of_right hS hq c1 hq0 hθ' (fun x hx hlt => hq hx hθ' hlt.le) h
  have h2 := isCut_foc h hθ hc
  exact ⟨h2, (conc_eq_of_foc hS.concaveFn hq0 h2).symm⟩

/-- A bunching interval of a schedule: `q = c` on `(θ₀, θ₁)`, larger before and smaller after. -/
def Bunching (D : MWG.MechanismDesign.TypeDensity) (q : ℝ → ℝ) (θ₀ θ₁ c : ℝ) : Prop :=
  (D.lo ≤ θ₀ ∧ θ₀ < θ₁ ∧ θ₁ ≤ D.hi) ∧ (∀ x ∈ Set.Ioo θ₀ θ₁, q x = c) ∧
    (∀ x ∈ Set.Icc D.lo D.hi, x < θ₀ → c < q x) ∧ ∀ x ∈ Set.Icc D.lo D.hi, θ₁ < x → q x < c

/-- **The ends of a bunching interval** (Laffont-Martimort, p. 140). At an optimal contract with the
bunching interval `(θ₀, θ₁)` and the output `c > 0`, both ends are optimal marginal types for the
unit `c`; and the most efficient types are never bunched, `θ₀ > θ̲`. -/
theorem claim_3_bunching_ends (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo)
    {m : (ℝ → ℝ) × (ℝ → ℝ)} (hm : IsBest (ScreenFeasible D) (screenPayoff S D) m) {θ₀ θ₁ c : ℝ}
    (hc : 0 < c) (h : Bunching D m.1 θ₀ θ₁ c) :
    IsCut D (S' c) θ₀ ∧ IsCut D (S' c) θ₁ ∧ D.lo < θ₀ := by
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := h
  obtain ⟨f1, c1, -⟩ := (claim_3_ironing_optimal_iff hS hb).1 hm
  have hq := (equation_2_126 f1.2.1).2
  have h0 : θ₀ ∈ Set.Icc D.lo D.hi := ⟨a1, a2.le.trans a3⟩
  have h1 : θ₁ ∈ Set.Icc D.lo D.hi := ⟨a1.trans a2.le, a3⟩
  have k0 : IsCut D (S' c) θ₀ := by
    have := c1 _ hc
    rwa [levelCut_eq h0 b2 fun x hx hlt => by
      obtain ⟨y, h2, h3⟩ := exists_between (lt_min hlt a2)
      rw [← b1 y ⟨h2, h3.trans_le (min_le_right _ _)⟩]
      exact hq ⟨a1.trans h2.le, (h3.le.trans (min_le_left _ _)).trans hx.2⟩ hx
        (h3.le.trans (min_le_left _ _))] at this
  have k1 : IsCut D (S' c) θ₁ := by
    refine isCut_of_right hS hq c1 hc h1 (fun x hx hlt => ?_) b3
    obtain ⟨y, h2, h3⟩ := exists_between (max_lt hlt a2)
    rw [← b1 y ⟨(le_max_right _ _).trans_lt h2, h3⟩]
    exact hq hx ⟨hx.1.trans ((le_max_left _ _).trans h2.le), h3.le.trans a3⟩
      ((le_max_left _ _).trans h2.le)
  refine ⟨k0, k1, lt_of_le_of_ne a1 fun he => ?_⟩
  -- if `θ₀ = lo`, the value is zero, so `S'(c) = θ₁`, but then lower cuts are better
  have e1 := k0.2 θ₁ h1
  have e2 := k1.2 θ₀ h0
  rw [← he, (cdf_ends D).1, mul_zero] at e1 e2
  have hF := cdf_pos D (he ▸ a2) a3
  have e3 : S' c - θ₁ = 0 := (mul_eq_zero.1 (le_antisymm e1 e2)).resolve_right hF.ne'
  obtain ⟨y, h2, h3⟩ := exists_between a2
  have hyI : y ∈ Set.Icc D.lo D.hi := ⟨a1.trans h2.le, h3.le.trans a3⟩
  have e4 := k0.2 y hyI
  rw [← he, (cdf_ends D).1, mul_zero] at e4
  exact absurd e4 (not_le.2 (mul_pos (by linarith) (cdf_pos D (he ▸ h2) hyI.2)))

/-- **(3.131)** (Laffont-Martimort, p. 140): the output of a bunching interval of an optimal
contract satisfies `S'(q̄) = (θ₁ F(θ₁) - θ₀ F(θ₀))/(F(θ₁) - F(θ₀))`. -/
theorem equation_3_131 (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo)
    {m : (ℝ → ℝ) × (ℝ → ℝ)} (hm : IsBest (ScreenFeasible D) (screenPayoff S D) m) {θ₀ θ₁ c : ℝ}
    (hc : 0 < c) (h : Bunching D m.1 θ₀ θ₁ c) :
    S' c = (θ₁ * D.cdf θ₁ - θ₀ * D.cdf θ₀) / (D.cdf θ₁ - D.cdf θ₀) := by
  obtain ⟨k0, k1, -⟩ := claim_3_bunching_ends hS hb hm hc h
  have h1 := (cdf_strictMonoOn D).1 k0.1 k1.1 h.1.2.1
  rw [eq_div_iff (sub_pos.2 h1).ne']
  linarith [k0.2 θ₁ k1.1, k1.2 θ₀ k0.1]

/-- **(3.129)** (Laffont-Martimort, p. 140): on average over a bunching interval the marginal
surplus equals the virtual cost; and up to any type `θ` in the interval the average virtual cost is
at least the marginal surplus, which is the sign condition `μ ≥ 0`. -/
theorem equation_3_129 (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo)
    {m : (ℝ → ℝ) × (ℝ → ℝ)} (hm : IsBest (ScreenFeasible D) (screenPayoff S D) m) {θ₀ θ₁ c : ℝ}
    (hc : 0 < c) (h : Bunching D m.1 θ₀ θ₁ c) :
    ∫ u in θ₀..θ₁, (S' c - virtualCost D u) * D.dens u = 0 ∧
      ∀ θ ∈ Set.Icc θ₀ θ₁, ∫ u in θ₀..θ, (S' c - virtualCost D u) * D.dens u ≤ 0 := by
  obtain ⟨k0, k1, -⟩ := claim_3_bunching_ends hS hb hm hc h
  obtain ⟨i, hi⟩ := integral_virtual_eq D (S' c)
  have hle := D.lo_lt_hi.le
  have hlo : D.lo ∈ Set.Icc D.lo D.hi := ⟨le_rfl, hle⟩
  have e : ∀ θ ∈ Set.Icc D.lo D.hi, ∫ u in θ₀..θ, (S' c - virtualCost D u) * D.dens u =
      (S' c - θ) * D.cdf θ - (S' c - θ₀) * D.cdf θ₀ := fun θ hθ => by
    have sub : ∀ x ∈ Set.Icc D.lo D.hi, Set.uIcc D.lo x ⊆ Set.uIcc D.lo D.hi := fun x hx => by
      rw [Set.uIcc_of_le hle]; exact Set.uIcc_subset_Icc hlo hx
    rw [← hi θ hθ, ← hi θ₀ k0.1, intervalIntegral.integral_interval_sub_left
      (i.mono_set (sub θ hθ)) (i.mono_set (sub θ₀ k0.1))]
  refine ⟨?_, fun θ hθ => ?_⟩
  · rw [e θ₁ k1.1]; linarith [k0.2 θ₁ k1.1, k1.2 θ₀ k0.1]
  · have hθ' : θ ∈ Set.Icc D.lo D.hi := ⟨k0.1.1.trans hθ.1, hθ.2.trans k1.1.2⟩
    rw [e θ hθ']; linarith [k0.2 θ hθ']

/-- **(3.130)** (Laffont-Martimort, p. 140):
`S'(q̄) = (∫_{θ₀}^{θ₁} (u f(u) + F(u)) du)/(∫_{θ₀}^{θ₁} f(u) du)`. -/
theorem equation_3_130 (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo)
    {m : (ℝ → ℝ) × (ℝ → ℝ)} (hm : IsBest (ScreenFeasible D) (screenPayoff S D) m) {θ₀ θ₁ c : ℝ}
    (hc : 0 < c) (h : Bunching D m.1 θ₀ θ₁ c) :
    S' c = (∫ u in θ₀..θ₁, (u * D.dens u + D.cdf u)) / ∫ u in θ₀..θ₁, D.dens u := by
  obtain ⟨k0, k1, -⟩ := claim_3_bunching_ends hS hb hm hc h
  obtain ⟨i, hi⟩ := integral_cost_eq D
  have hle := D.lo_lt_hi.le
  have hlo : D.lo ∈ Set.Icc D.lo D.hi := ⟨le_rfl, hle⟩
  have sub : ∀ x ∈ Set.Icc D.lo D.hi, Set.uIcc D.lo x ⊆ Set.uIcc D.lo D.hi := fun x hx => by
    rw [Set.uIcc_of_le hle]; exact Set.uIcc_subset_Icc hlo hx
  rw [equation_3_131 hS hb hm hc h, (cdf_strictMonoOn D).2 θ₀ k0.1 θ₁ k1.1, ← hi θ₁ k1.1,
    ← hi θ₀ k0.1, intervalIntegral.integral_interval_sub_left (i.mono_set (sub θ₁ k1.1))
      (i.mono_set (sub θ₀ k0.1))]

/-- **The equations for `θ₀`, `θ₁`, `q̄`** (Laffont-Martimort, p. 140): if the density is continuous
at the ends of a bunching interval, `q̄ = qSB(θ₀)`, and `q̄ = qSB(θ₁)` if `θ₁ < θ̄`. -/
theorem claim_3_bunching_boundary (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo)
    {m : (ℝ → ℝ) × (ℝ → ℝ)} (hm : IsBest (ScreenFeasible D) (screenPayoff S D) m) {θ₀ θ₁ c : ℝ}
    (hc : 0 < c) (h : Bunching D m.1 θ₀ θ₁ c) :
    (ContinuousAt D.dens θ₀ → S' c = virtualCost D θ₀ ∧ c = sbOutput S D θ₀) ∧
      (θ₁ < D.hi → ContinuousAt D.dens θ₁ → S' c = virtualCost D θ₁ ∧ c = sbOutput S D θ₁) := by
  obtain ⟨k0, k1, h0⟩ := claim_3_bunching_ends hS hb hm hc h
  constructor
  · intro hd
    have := isCut_foc k0 ⟨h0, h.1.2.1.trans_le h.1.2.2⟩ hd
    exact ⟨this, (conc_eq_of_foc hS.concaveFn hc this).symm⟩
  · intro h1 hd
    have := isCut_foc k1 ⟨h0.trans h.1.2.1, h1⟩ hd
    exact ⟨this, (conc_eq_of_foc hS.concaveFn hc this).symm⟩

/-! ## The multiplier -/

/-- The multiplier `μ` of (3.124): `μ(θ) = -∫_{θ̲}^θ (S'(q(u)) - u - F(u)/f(u)) f(u) du`. -/
noncomputable def ironMultiplier (S' : ℝ → ℝ) (D : MWG.MechanismDesign.TypeDensity) (q : ℝ → ℝ)
    (θ : ℝ) : ℝ := ∫ u in D.lo..θ, (virtualCost D u - S' (q u)) * D.dens u

/-- `S' ∘ q` is nondecreasing, and the integrand of the multiplier is integrable. -/
theorem ironMultiplier_integrable (hS : SurplusFn S S') (hq : AntitoneOn q (Set.Icc D.lo D.hi))
    (hq0 : ∀ θ ∈ Set.Icc D.lo D.hi, 0 < q θ) :
    MonotoneOn (fun θ => S' (q θ)) (Set.Icc D.lo D.hi) ∧
      IntervalIntegrable (fun u => S' (q u) * D.dens u) volume D.lo D.hi ∧
      IntervalIntegrable (fun u => (virtualCost D u - S' (q u)) * D.dens u) volume D.lo D.hi := by
  have hm : MonotoneOn (fun θ => S' (q θ)) (Set.Icc D.lo D.hi) := fun x hx y hy hxy =>
    hS.anti.antitoneOn (hq0 y hy) (hq0 x hx) (hq hx hy hxy)
  have i1 : IntervalIntegrable (fun u => S' (q u) * D.dens u) volume D.lo D.hi := by
    refine (antitone_mul_dens D (g := fun θ => -S' (q θ)) hm.neg).neg.congr fun u _ => ?_
    simp
  refine ⟨hm, i1, ((integral_virtual_eq D 0).1.neg.sub i1).congr fun u _ => ?_⟩
  simp only [Pi.neg_apply]
  ring

/-- **(3.127) with the corrected sign** (Laffont-Martimort, p. 139): at a type where the density and
the output are continuous, `μ̇ = -(S'(q) - θ - F/f) f = -∂H/∂q`. -/
theorem equation_3_127 (hS : SurplusFn S S') (hq : AntitoneOn q (Set.Icc D.lo D.hi))
    (hq0 : ∀ θ ∈ Set.Icc D.lo D.hi, 0 < q θ) {θ : ℝ} (hθ : θ ∈ Set.Ioo D.lo D.hi)
    (hf : ContinuousAt D.dens θ) (hqc : ContinuousAt q θ) :
    HasDerivAt (ironMultiplier S' D q) (-((S' (q θ) - virtualCost D θ) * D.dens θ)) θ := by
  have hθ' := Set.Ioo_subset_Icc_self hθ
  obtain ⟨-, -, i⟩ := ironMultiplier_integrable hS hq hq0
  have hsub : Set.uIcc D.lo θ ⊆ Set.uIcc D.lo D.hi := by
    rw [Set.uIcc_of_le D.lo_lt_hi.le]; exact Set.uIcc_subset_Icc ⟨le_rfl, D.lo_lt_hi.le⟩ hθ'
  have hd0 := D.dens_pos θ hθ'
  have hc : ContinuousAt (fun u => (virtualCost D u - S' (q u)) * D.dens u) θ := by
    refine ContinuousAt.mul (ContinuousAt.sub ?_ ?_) hf
    · unfold virtualCost
      exact continuousAt_id.add ((cdf_hasDerivAt hf).continuousAt.div hf hd0.ne')
    · exact ContinuousAt.comp (f := q) ((conc_deriv_continuous hS.concaveFn).continuousAt
        (Ioi_mem_nhds (hq0 θ hθ'))) hqc
  have hmeas : StronglyMeasurableAtFilter (fun u => (virtualCost D u - S' (q u)) * D.dens u)
      (𝓝 θ) volume := ⟨Set.Ioc D.lo D.hi, Filter.mem_of_superset (Ioo_mem_nhds hθ.1 hθ.2)
        Set.Ioo_subset_Ioc_self,
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le D.lo_lt_hi.le).1 i).aestronglyMeasurable⟩
  exact (intervalIntegral.integral_hasDerivAt_right (i.mono_set hsub) hmeas hc).congr_deriv (by
    ring)

/-- **The multiplier of the monotonicity constraint** (Laffont-Martimort, pp. 139-140), necessity.
At an optimal contract with positive outputs, `μ(θ)` is the loss from cutting the unit `q(θ)` at `θ`
instead of at an optimal marginal type; so `μ ≥ 0`, and `μ(θ) = 0` iff `θ` is an optimal marginal
type for the unit `q(θ)`. This is so at `θ̲`, at `θ̄` and at every type that is not interior to a
flat part. -/
theorem claim_3_multiplier (hS : SurplusFn S S') (hq : AntitoneOn q (Set.Icc D.lo D.hi))
    (hq0 : ∀ θ ∈ Set.Icc D.lo D.hi, 0 < q θ)
    (hcut : ∀ s, 0 < s → IsCut D (S' s) (levelCut D.lo D.hi q s)) :
    (∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ ironMultiplier S' D q θ ∧
      (ironMultiplier S' D q θ = 0 ↔ IsCut D (S' (q θ)) θ)) ∧
    ∀ θ ∈ Set.Icc D.lo D.hi, ((∀ x ∈ Set.Icc D.lo D.hi, x < θ → q θ < q x) ∨
      ∀ x ∈ Set.Icc D.lo D.hi, θ < x → q x < q θ) → ironMultiplier S' D q θ = 0 := by
  have hle := D.lo_lt_hi.le
  have hlo : D.lo ∈ Set.Icc D.lo D.hi := ⟨le_rfl, hle⟩
  obtain ⟨hk, i1, i2⟩ := ironMultiplier_integrable hS hq hq0
  obtain ⟨hF, hdif⟩ := cdf_strictMonoOn D
  choose A hA using fun θ => isCut_exists D (S' (q θ))
  let M : ℝ → ℝ := fun θ => (S' (q θ) - A θ) * D.cdf (A θ)
  have hMle : ∀ θ, ∀ y ∈ Set.Icc D.lo D.hi, (S' (q θ) - y) * D.cdf y ≤ M θ := fun θ => (hA θ).2
  have hMeq : ∀ θ y, IsCut D (S' (q θ)) y → M θ = (S' (q θ) - y) * D.cdf y := fun θ y hy =>
    le_antisymm (hy.2 _ (hA θ).1) ((hA θ).2 y hy.1)
  have sub : ∀ x ∈ Set.Icc D.lo D.hi, ∀ y ∈ Set.Icc D.lo D.hi, Set.uIcc x y ⊆
      Set.uIcc D.lo D.hi := fun x hx y hy => by
    rw [Set.uIcc_of_le hle]; exact Set.uIcc_subset_Icc hx hy
  -- the multiplier in terms of `∫ S'(q) f`
  have eμ : ∀ θ ∈ Set.Icc D.lo D.hi, ironMultiplier S' D q θ =
      θ * D.cdf θ - ∫ u in D.lo..θ, S' (q u) * D.dens u := fun θ hθ => by
    obtain ⟨j1, j2⟩ := integral_virtual_eq D 0
    have e : ironMultiplier S' D q θ = ∫ u in D.lo..θ,
        (-((0 - virtualCost D u) * D.dens u) - S' (q u) * D.dens u) :=
      intervalIntegral.integral_congr fun u _ => by ring
    have jn : IntervalIntegrable (fun u => -((0 - virtualCost D u) * D.dens u)) volume
        D.lo D.hi := j1.neg
    rw [e, intervalIntegral.integral_sub (jn.mono_set (sub _ hlo θ hθ))
      (i1.mono_set (sub _ hlo θ hθ)), intervalIntegral.integral_neg, j2 θ hθ]
    ring
  have hconst := const_of_cross hle (G := fun θ => M θ - S' (q θ) * D.cdf θ +
    ∫ u in D.lo..θ, S' (q u) * D.dens u) hk (cdf_continuousOn D) (fun x hx y hy hxy => by
      have hkxy : S' (q x) ≤ S' (q y) := hk hx hy hxy
      -- bounds for the change of `M`
      have b1 : M y - M x ≤ (S' (q y) - S' (q x)) * D.cdf y := by
        have h1 := hcut (q y) (hq0 y hy)
        have h2 : levelCut D.lo D.hi q (q y) ≤ y := by
          refine not_lt.1 fun h => ?_
          obtain ⟨z, hz, h3, h4⟩ := (levelCut_facts hle q (q y)).2.2 y hy.1 h
          exact absurd (hq hy hz h3.le) (not_le.2 h4)
        have h3 := hMle x _ h1.1
        have h4 := mul_le_mul_of_nonneg_left (hF.monotoneOn h1.1 hy h2) (sub_nonneg.2 hkxy)
        rw [hMeq y _ h1]; linarith
      have b2 : (S' (q y) - S' (q x)) * D.cdf x ≤ M y - M x := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hct := (conc_deriv_continuous hS.concaveFn).continuousAt (Ioi_mem_nhds (hq0 x hx))
        have hev := (hct.eventually (gt_mem_nhds (show S' (q x) < S' (q x) + ε by linarith)))
        obtain ⟨s, h5, h6⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
          (Ioo_mem_nhdsLT (hq0 x hx))).exists
        have h1 := hcut s h6.1
        have h2 : x ≤ levelCut D.lo D.hi q s := (levelCut_facts hle q s).2.1 x hx h6.2
        have h3 := hMle y _ h1.1
        have h4 := mul_le_mul_of_nonneg_left (hF.monotoneOn hx h1.1 h2) (sub_nonneg.2 hkxy)
        have h7 := h1.2 _ (hA x).1
        have h8 : S' (q x) ≤ S' s := hS.anti.antitoneOn h6.1 (hq0 x hx) h6.2.le
        have f0 : 0 ≤ D.cdf (A x) := by
          rw [← (cdf_ends D).1]; exact hF.monotoneOn hlo (hA x).1 (hA x).1.1
        have f1 : D.cdf (levelCut D.lo D.hi q s) ≤ 1 := by
          rw [← (cdf_ends D).2]; exact hF.monotoneOn h1.1 ⟨hle, le_rfl⟩ h1.1.2
        have h9 := mul_le_mul_of_nonneg_left f1 (sub_nonneg.2 h8)
        have h10 := mul_nonneg (sub_nonneg.2 h8) f0
        have e : M x = (S' (q x) - A x) * D.cdf (A x) := rfl
        rw [e]
        linarith
      have j : IntervalIntegrable D.dens volume x y := D.integrable_dens.intervalIntegrable
      have b3 : S' (q x) * (D.cdf y - D.cdf x) ≤ ∫ u in x..y, S' (q u) * D.dens u := by
        rw [← hdif x hx y hy, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hxy (j.const_mul _) (i1.mono_set (sub x hx y hy))
          fun u hu => mul_le_mul_of_nonneg_right (hk hx ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩ hu.1)
            (D.dens_nonneg u)
      have b4 : ∫ u in x..y, S' (q u) * D.dens u ≤ S' (q y) * (D.cdf y - D.cdf x) := by
        rw [← hdif x hx y hy, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hxy (i1.mono_set (sub x hx y hy)) (j.const_mul _)
          fun u hu => mul_le_mul_of_nonneg_right (hk ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩ hy hu.2)
            (D.dens_nonneg u)
      rw [← intervalIntegral.integral_interval_sub_left (i1.mono_set (sub _ hlo y hy))
        (i1.mono_set (sub _ hlo x hx))] at b3 b4
      rw [abs_le]
      constructor <;> linarith)
  have hM0 : M D.lo = 0 := by
    have h1 := hcut (q D.lo) (hq0 _ hlo)
    rw [levelCut_top fun θ hθ => hq hlo hθ hθ.1] at h1
    rw [hMeq _ _ h1, (cdf_ends D).1, mul_zero]
  have main : ∀ θ ∈ Set.Icc D.lo D.hi, ironMultiplier S' D q θ =
      M θ - (S' (q θ) - θ) * D.cdf θ := fun θ hθ => by
    have h1 := hconst θ hθ
    simp only [hM0, (cdf_ends D).1, intervalIntegral.integral_same, mul_zero, sub_zero,
      add_zero] at h1
    rw [eμ θ hθ]; linarith
  have hiff : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ ironMultiplier S' D q θ ∧
      (ironMultiplier S' D q θ = 0 ↔ IsCut D (S' (q θ)) θ) := fun θ hθ => by
    rw [main θ hθ]
    refine ⟨sub_nonneg.2 (hMle θ θ hθ), fun h => ⟨hθ, fun y hy => ?_⟩, fun h => ?_⟩
    · rw [← sub_eq_zero.1 h]; exact hMle θ y hy
    · rw [hMeq θ θ h, sub_self]
  refine ⟨hiff, fun θ hθ hflat => (hiff θ hθ).2.2 ?_⟩
  rcases hflat with h | h
  · have := hcut _ (hq0 θ hθ)
    rwa [levelCut_eq hθ h fun x hx hlt => hq hθ hx hlt.le] at this
  · exact isCut_of_right hS hq hcut (hq0 θ hθ) hθ (fun x hx hlt => hq hx hθ hlt.le) h

/-- **Sufficiency of the Pontryagin conditions.** If `μ ≥ 0` and `μ = 0` at every type that is not
interior to a flat part, the schedule maximises the expected virtual surplus. -/
theorem multiplier_sufficient (hS : SurplusFn S S') (hq : AntitoneOn q (Set.Icc D.lo D.hi))
    (hq0 : ∀ θ ∈ Set.Icc D.lo D.hi, 0 < q θ)
    (h1 : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ ironMultiplier S' D q θ)
    (h2 : ∀ θ ∈ Set.Icc D.lo D.hi, ((∀ x ∈ Set.Icc D.lo D.hi, x < θ → q θ < q x) ∨
      ∀ x ∈ Set.Icc D.lo D.hi, θ < x → q x < q θ) → ironMultiplier S' D q θ = 0)
    {p : ℝ → ℝ} (hp : Schedule D p) : virtualValue S D p ≤ virtualValue S D q := by
  have hle := D.lo_lt_hi.le
  have hlo : D.lo ∈ Set.Icc D.lo D.hi := ⟨le_rfl, hle⟩
  obtain ⟨-, -, i⟩ := ironMultiplier_integrable hS hq hq0
  have hqs : Schedule D q := ⟨hq, fun θ hθ => (hq0 θ hθ).le⟩
  set Q := max (p D.lo) (q D.lo) with hQ
  have hQ0 : 0 ≤ Q := (hp.2 _ hlo).trans (le_max_left _ _)
  obtain ⟨a1, a2⟩ := layer_cake hle hQ0 hp.1 (fun θ hθ => ⟨hp.2 θ hθ, (hp.1 hlo hθ hθ.1).trans
    (le_max_left _ _)⟩) (intervalIntegrable_const (c := (1 : ℝ))) i
  obtain ⟨b1, b2⟩ := layer_cake hle hQ0 hq (fun θ hθ => ⟨(hq0 θ hθ).le, (hq hlo hθ hθ.1).trans
    (le_max_right _ _)⟩) (intervalIntegrable_const (c := (1 : ℝ))) i
  have hbz : ∀ s, 1 * ∫ θ in D.lo..levelCut D.lo D.hi q s,
      (virtualCost D θ - S' (q θ)) * D.dens θ = 0 := fun s => by
    obtain ⟨c1, c2, c3⟩ := levelCut_facts hle q s
    rw [one_mul]
    refine h2 _ c1 ?_
    rcases lt_or_ge s (q (levelCut D.lo D.hi q s)) with h | h
    · refine Or.inr fun x hx hlt => lt_of_le_of_lt (not_lt.1 fun h3 => ?_) h
      exact absurd (c2 x hx h3) (not_le.2 hlt)
    · exact Or.inl fun x hx hlt => h.trans_lt (levelCut_below hle hq hx.1 hlt)
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s _ => hbz s,
    intervalIntegral.integral_zero] at b2
  have ha : 0 ≤ ∫ θ in D.lo..D.hi, (∫ s in (0 : ℝ)..p θ, (1 : ℝ)) *
      ((virtualCost D θ - S' (q θ)) * D.dens θ) := by
    rw [a2]
    refine intervalIntegral.integral_nonneg hQ0 fun s _ => ?_
    rw [one_mul]
    exact h1 _ (levelCut_facts hle p s).1
  have ip := (virtual_integrable hS D hp.1 hp.2).2.2.2
  have iq := (virtual_integrable hS D hqs.1 hqs.2).2.2.2
  have hbd : ∀ r, Schedule D r → IntervalIntegrable (fun θ => (∫ s in (0 : ℝ)..r θ, (1 : ℝ)) *
      ((virtualCost D θ - S' (q θ)) * D.dens θ)) volume D.lo D.hi := fun r hr => by
    have hri : IntervalIntegrable r volume D.lo D.hi := by
      apply AntitoneOn.intervalIntegrable; rw [Set.uIcc_of_le hle]; exact hr.1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at i hri ⊢
    refine Integrable.bdd_mul (c := r D.lo) i ?_ ((ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun x hx => ?_))
    · refine hri.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun x => ?_)
      simp
    · have hx' := Set.Ioc_subset_Icc_self hx
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
      rw [Real.norm_eq_abs, abs_of_nonneg (hr.2 x hx')]
      exact hr.1 hlo hx' hx'.1
  have hmain : virtualValue S D p - virtualValue S D q ≤
      -(∫ θ in D.lo..D.hi, (∫ s in (0 : ℝ)..p θ, (1 : ℝ)) *
        ((virtualCost D θ - S' (q θ)) * D.dens θ)) +
      ∫ θ in D.lo..D.hi, (∫ s in (0 : ℝ)..q θ, (1 : ℝ)) *
        ((virtualCost D θ - S' (q θ)) * D.dens θ) := by
    have hn : IntervalIntegrable (fun θ => -((∫ s in (0 : ℝ)..p θ, (1 : ℝ)) *
        ((virtualCost D θ - S' (q θ)) * D.dens θ))) volume D.lo D.hi := (hbd p hp).neg
    unfold virtualValue
    rw [← intervalIntegral.integral_sub ip iq, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_add hn (hbd q hqs)]
    refine intervalIntegral.integral_mono_on hle (ip.sub iq) (hn.add (hbd q hqs))
      fun θ hθ => ?_
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    have h3 := mul_le_mul_of_nonneg_right (hS.concaveFn.le_tangent (hq0 θ hθ) (hp.2 θ hθ))
      (D.dens_nonneg θ)
    linarith
  rw [b2] at hmain
  linarith

/-- **Equivalence with the first-order conditions** (Laffont-Martimort, pp. 139-140). For a feasible
mechanism with positive outputs, optimality is equivalent to the Pontryagin conditions: `U(θ̄) = 0`,
the multiplier `μ` is nonnegative, and it vanishes at every type that is not interior to a flat part
of the schedule (so at `θ̲` and `θ̄`, the transversality conditions). -/
theorem claim_3_pontryagin_iff (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo)
    {m : (ℝ → ℝ) × (ℝ → ℝ)} (hm : ScreenFeasible D m)
    (hq0 : ∀ θ ∈ Set.Icc D.lo D.hi, 0 < m.1 θ) :
    IsBest (ScreenFeasible D) (screenPayoff S D) m ↔ m.2 D.hi - D.hi * m.1 D.hi = 0 ∧
      (∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ ironMultiplier S' D m.1 θ) ∧
      ∀ θ ∈ Set.Icc D.lo D.hi, ((∀ x ∈ Set.Icc D.lo D.hi, x < θ → m.1 θ < m.1 x) ∨
        ∀ x ∈ Set.Icc D.lo D.hi, θ < x → m.1 x < m.1 θ) → ironMultiplier S' D m.1 θ = 0 := by
  have hq := (equation_2_126 hm.2.1).2
  rw [claim_3_ironing_optimal_iff hS hb]
  constructor
  · rintro ⟨-, h1, h2⟩
    obtain ⟨a1, a2⟩ := claim_3_multiplier hS hq hq0 h1
    exact ⟨h2, fun θ hθ => (a1 θ hθ).1, a2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨hm, ironing_necessary hS hb ⟨hq, fun θ hθ => (hq0 θ hθ).le⟩ fun p hp =>
      multiplier_sufficient hS hq hq0 h2 h3 hp, h1⟩

/-! ## An example with bunching -/

/-- **When there is bunching.** If two types `θ₀ < θ₁` are both optimal marginal types for the unit
`c > 0`, every optimal contract gives the output `c` to all types between them. -/
theorem claim_3_bunching (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo)
    {m : (ℝ → ℝ) × (ℝ → ℝ)} (hm : IsBest (ScreenFeasible D) (screenPayoff S D) m) {θ₀ θ₁ c : ℝ}
    (hc : 0 < c) (h0 : IsCut D (S' c) θ₀) (h1 : IsCut D (S' c) θ₁) :
    ∀ θ ∈ Set.Ioo θ₀ θ₁, m.1 θ = c := by
  intro θ hθ
  obtain ⟨f1, c1, -⟩ := (claim_3_ironing_optimal_iff hS hb).1 hm
  have hq := (equation_2_126 f1.2.1).2
  have hle := D.lo_lt_hi.le
  have hθ' : θ ∈ Set.Icc D.lo D.hi := ⟨h0.1.1.trans hθ.1.le, hθ.2.le.trans h1.1.2⟩
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun s hs => ?_)
    (le_of_forall_lt_imp_le_of_dense fun s hs => ?_)
  · have hs0 := hc.trans hs
    have h2 := isCut_mono (hS.anti hc hs0 hs) (c1 s hs0) h0
    refine not_lt.1 fun h3 => ?_
    exact absurd ((levelCut_facts hle m.1 s).2.1 θ hθ' h3) (not_le.2 (h2.trans_lt hθ.1))
  · rcases le_or_gt s 0 with h | hs0
    · exact h.trans (f1.1 θ hθ')
    · have h2 := isCut_mono (hS.anti hs0 hc hs) h1 (c1 s hs0)
      exact (levelCut_below hle hq hθ'.1 (hθ.2.trans_le h2)).le

/-- A density on `[1, 3]`: `1/5` up to 2 and `4/5` above 2. -/
noncomputable def stepDens (x : ℝ) : ℝ :=
  (Set.Icc (1 : ℝ) 3).indicator (fun x => if x ≤ 2 then 1 / 5 else 4 / 5) x

theorem stepDens_integral : (∀ x, 1 ≤ x → x ≤ 2 → ∫ u in (1 : ℝ)..x, stepDens u = (x - 1) / 5) ∧
    ∀ x, 2 ≤ x → x ≤ 3 → ∫ u in (1 : ℝ)..x, stepDens u = 4 / 5 * (x - 7 / 4) := by
  have e1 : ∀ x, x ≤ 2 → ∀ u ∈ Set.Ioc 1 x, stepDens u = 1 / 5 := fun x hx u hu => by
    unfold stepDens
    rw [Set.indicator_of_mem (show u ∈ Set.Icc (1 : ℝ) 3 from ⟨hu.1.le, by linarith [hu.2]⟩),
      ite_eq_left (hu.2.trans hx)]
  have e2 : ∀ x, x ≤ 3 → ∀ u ∈ Set.Ioc 2 x, stepDens u = 4 / 5 := fun x hx u hu => by
    unfold stepDens
    rw [Set.indicator_of_mem (show u ∈ Set.Icc (1 : ℝ) 3 from
      ⟨by linarith [hu.1], hu.2.trans hx⟩), ite_eq_right (not_le.2 hu.1)]
  have c1 : ∀ x, 1 ≤ x → x ≤ 2 → IntervalIntegrable stepDens volume 1 x ∧
      ∫ u in (1 : ℝ)..x, stepDens u = (x - 1) / 5 := fun x h1 h2 => by
    constructor
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h1]
      exact (integrableOn_const (C := (1 / 5 : ℝ)) (by simp)).congr_fun
        (fun u hu => (e1 x h2 u hu).symm) measurableSet_Ioc
    · rw [intervalIntegral.integral_of_le h1, setIntegral_congr_fun measurableSet_Ioc (e1 x h2),
        ← intervalIntegral.integral_of_le h1, intervalIntegral.integral_const, smul_eq_mul]
      ring
  refine ⟨fun x h1 h2 => (c1 x h1 h2).2, fun x h1 h2 => ?_⟩
  have i2 : IntervalIntegrable stepDens volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h1]
    exact (integrableOn_const (C := (4 / 5 : ℝ)) (by simp)).congr_fun
      (fun u hu => (e2 x h2 u hu).symm) measurableSet_Ioc
  rw [← intervalIntegral.integral_add_adjacent_intervals (c1 2 one_le_two le_rfl).1 i2,
    (c1 2 one_le_two le_rfl).2, intervalIntegral.integral_of_le h1,
    setIntegral_congr_fun measurableSet_Ioc (e2 x h2), ← intervalIntegral.integral_of_le h1,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The type distribution with density `stepDens`. -/
noncomputable def stepDensity : MWG.MechanismDesign.TypeDensity where
  lo := 1
  hi := 3
  lo_lt_hi := by norm_num
  dens := stepDens
  measurable_dens := (Measurable.ite measurableSet_Iic measurable_const
    measurable_const).indicator measurableSet_Icc
  dens_pos := fun x hx => by
    unfold stepDens
    rw [Set.indicator_of_mem hx]
    split_ifs <;> norm_num
  dens_eq_zero := fun _ hx => Set.indicator_of_notMem hx _
  integral_dens := by
    rw [stepDens_integral.2 3 (by norm_num) le_rfl]; norm_num

/-- **Example of bunching** (Laffont-Martimort, Appendix 3.1, Figure 3.13). With `S(q) = 2√q` and
the density `1/5` on `[1, 2]`, `4/5` on `(2, 3]`, the pointwise second best `qSB` is not monotone.
An optimal contract exists, and every optimal contract gives the output `4/25` to all types in
`(7/4, 17/8)`; this is `qSB` at both ends of the interval. -/
theorem claim_3_bunching_example : let D := stepDensity
    let S : ℝ → ℝ := fun q => 2 * √q
    ¬ AntitoneOn (sbOutput S D) (Set.Icc D.lo D.hi) ∧
    (sbOutput S D (7 / 4) = 4 / 25 ∧ sbOutput S D (17 / 8) = 4 / 25) ∧
    (∃ m, IsBest (ScreenFeasible D) (screenPayoff S D) m) ∧
    ∀ m, IsBest (ScreenFeasible D) (screenPayoff S D) m →
      ∀ θ ∈ Set.Ioo (7 / 4 : ℝ) (17 / 8), m.1 θ = 4 / 25 := by
  intro D S
  have hS := sqrtSurplus.1
  have hb : ∃ b : ℝ, 0 < b ∧ 1 / √b < D.lo := by
    refine ⟨4, by norm_num, ?_⟩
    change 1 / √4 < (1 : ℝ)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have F1 : ∀ x, 1 ≤ x → x ≤ 2 → D.cdf x = (x - 1) / 5 := stepDens_integral.1
  have F2 : ∀ x, 2 ≤ x → x ≤ 3 → D.cdf x = 4 / 5 * (x - 7 / 4) := stepDens_integral.2
  have d1 : ∀ x, 1 ≤ x → x ≤ 2 → D.dens x = 1 / 5 := fun x h1 h2 => by
    change stepDens x = _
    unfold stepDens
    rw [Set.indicator_of_mem (show x ∈ Set.Icc (1 : ℝ) 3 from ⟨h1, by linarith⟩), ite_eq_left h2]
  have d2 : ∀ x, 2 < x → x ≤ 3 → D.dens x = 4 / 5 := fun x h1 h2 => by
    change stepDens x = _
    unfold stepDens
    rw [Set.indicator_of_mem (show x ∈ Set.Icc (1 : ℝ) 3 from ⟨by linarith, h2⟩),
      ite_eq_right (not_le.2 h1)]
  have sb : ∀ x c : ℝ, 0 < c → virtualCost D x = 1 / c → sbOutput S D x = c ^ 2 :=
    fun x c hc h => by
    unfold sbOutput
    refine conc_eq_of_foc hS.concaveFn (by positivity) ?_
    rw [h, Real.sqrt_sq hc.le]
  have s1 : sbOutput S D (7 / 4) = 4 / 25 := by
    rw [sb (7 / 4) (2 / 5) (by norm_num) (by
      unfold virtualCost
      rw [F1 _ (by norm_num) (by norm_num), d1 _ (by norm_num) (by norm_num)]; norm_num)]
    norm_num
  have s2 : sbOutput S D (17 / 8) = 4 / 25 := by
    rw [sb (17 / 8) (2 / 5) (by norm_num) (by
      unfold virtualCost
      rw [F2 _ (by norm_num) (by norm_num), d2 _ (by norm_num) (by norm_num)]; norm_num)]
    norm_num
  have s3 : sbOutput S D 2 = 1 / 9 := by
    rw [sb 2 (1 / 3) (by norm_num) (by
      unfold virtualCost
      rw [F1 _ (by norm_num) le_rfl, d1 _ (by norm_num) le_rfl]; norm_num)]
    norm_num
  refine ⟨fun h => ?_, ⟨s1, s2⟩, claim_3_ironing_exists hS hb, fun m hm => ?_⟩
  · have := h (show (2 : ℝ) ∈ Set.Icc (1 : ℝ) 3 by constructor <;> norm_num)
      (show (17 / 8 : ℝ) ∈ Set.Icc (1 : ℝ) 3 by constructor <;> norm_num) (by norm_num)
    rw [s2, s3] at this
    norm_num at this
  · have hk : 1 / √(4 / 25 : ℝ) = 5 / 2 := by
      rw [show (4 / 25 : ℝ) = (2 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    have bound : ∀ y ∈ Set.Icc (1 : ℝ) 3, (5 / 2 - y) * D.cdf y ≤ 9 / 80 := fun y hy => by
      rcases le_total y 2 with h | h
      · rw [F1 y hy.1 h]; nlinarith [sq_nonneg (y - 7 / 4)]
      · rw [F2 y h hy.2]; nlinarith [sq_nonneg (y - 17 / 8)]
    refine claim_3_bunching hS hb hm (by norm_num) (θ₀ := 7 / 4) (θ₁ := 17 / 8) ?_ ?_
    · refine ⟨show (7 / 4 : ℝ) ∈ Set.Icc (1 : ℝ) 3 by constructor <;> norm_num, fun y hy => ?_⟩
      rw [hk, F1 (7 / 4) (by norm_num) (by norm_num)]
      exact (bound y hy).trans (by norm_num)
    · refine ⟨show (17 / 8 : ℝ) ∈ Set.Icc (1 : ℝ) 3 by constructor <;> norm_num, fun y hy => ?_⟩
      rw [hk, F2 (17 / 8) (by norm_num) (by norm_num)]
      exact (bound y hy).trans (by norm_num)

end Incentives.ParticipationConstraints
