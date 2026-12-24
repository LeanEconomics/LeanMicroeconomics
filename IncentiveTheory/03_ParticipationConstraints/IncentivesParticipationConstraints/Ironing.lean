/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesParticipationConstraints.LayerCake

/-!
# Bunching with a continuum of types: the optimal contract without the hazard rate assumption

Laffont and Martimort, Appendix 3.1 (pp. 139-141), in the framework of Appendix 2.1. If `F/f` is not
monotone, the pointwise second best `qSB` may violate the monotonicity condition. The book uses the
Pontryagin principle under tacit regularity assumptions; here the program is solved completely, for
a measurable positive density and among all incentive-feasible mechanisms.

The surplus of a nonincreasing schedule is computed unit by unit: the `s`-th unit is produced by the
types up to `levelCut s`, and contributes `(S'(s) - x) F(x)` with `x = levelCut s`. So each unit
should have a marginal type that maximises `(S'(s) - x) F(x)` over the type set (`IsCut`).

* `claim_3_ironing_optimal_iff`: a mechanism is optimal iff it is feasible, every unit has an
  optimal marginal type and the least efficient type has no rent.
* `claim_3_ironing_exists`: an optimal mechanism exists. `claim_3_ironing_unique`: the outputs of
  two optimal mechanisms agree at almost every type, and their rents agree at every type.
* `claim_3_ironing_no_bunching`: with a monotone hazard rate this is the second best of Appendix
  2.1.

Correction: (3.122) should read `q̇(θ) ≤ 0`, as in (3.125).
-/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction
open MeasureTheory
open scoped Topology

/-- `x` is an optimal marginal type for a unit of marginal surplus `k`: it maximises
`(k - x) F(x)` over the type set. -/
def IsCut (D : MWG.MechanismDesign.TypeDensity) (k x : ℝ) : Prop :=
  x ∈ Set.Icc D.lo D.hi ∧ ∀ y ∈ Set.Icc D.lo D.hi, (k - y) * D.cdf y ≤ (k - x) * D.cdf x

/-- The nonnegative nonincreasing schedules, (3.122). -/
def Schedule (D : MWG.MechanismDesign.TypeDensity) (q : ℝ → ℝ) : Prop :=
  AntitoneOn q (Set.Icc D.lo D.hi) ∧ ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ q θ

/-- The objective of the program (P'), p. 139: the expected virtual surplus. -/
noncomputable def virtualValue (S : ℝ → ℝ) (D : MWG.MechanismDesign.TypeDensity) (q : ℝ → ℝ) : ℝ :=
  ∫ θ in D.lo..D.hi, (S (q θ) - virtualCost D θ * q θ) * D.dens θ

variable {S S' : ℝ → ℝ} {D : MWG.MechanismDesign.TypeDensity}

theorem isCut_exists (D : MWG.MechanismDesign.TypeDensity) (k : ℝ) : ∃ x, IsCut D k x := by
  obtain ⟨x, hx, h⟩ := isCompact_Icc.exists_isMaxOn (s := Set.Icc D.lo D.hi)
    ⟨D.lo, le_rfl, D.lo_lt_hi.le⟩ (f := fun x => (k - x) * D.cdf x)
    ((by fun_prop : ContinuousOn (fun x : ℝ => k - x) _).mul (cdf_continuousOn D))
  exact ⟨x, hx, fun y hy => h hy⟩

/-- Optimal marginal types increase with the marginal surplus. -/
theorem isCut_mono {k k' x x' : ℝ} (hk : k < k') (h : IsCut D k x) (h' : IsCut D k' x') :
    x ≤ x' := by
  by_contra hc
  rw [not_le] at hc
  have a := h.2 x' h'.1
  have b := h'.2 x h.1
  have c := mul_lt_mul_of_pos_left ((cdf_strictMonoOn D).1 h'.1 h.1 hc) (sub_pos.2 hk)
  linarith

/-- A unit of marginal surplus at most `lo` is not produced. -/
theorem isCut_low {k : ℝ} (hk : k ≤ D.lo) {x : ℝ} : IsCut D k x ↔ x = D.lo := by
  have hlo : D.lo ∈ Set.Icc D.lo D.hi := ⟨le_rfl, D.lo_lt_hi.le⟩
  have key : ∀ x, IsCut D k x → x = D.lo := fun x hx => by
    by_contra hne
    have h1 := lt_of_le_of_ne hx.1.1 (Ne.symm hne)
    have h2 := hx.2 D.lo hlo
    rw [(cdf_ends D).1, mul_zero] at h2
    exact absurd h2 (not_le.2 (mul_neg_of_neg_of_pos (by linarith) (cdf_pos D h1 hx.1.2)))
  refine ⟨key x, ?_⟩
  rintro rfl
  obtain ⟨y, hy⟩ := isCut_exists D k
  rwa [key y hy] at hy

/-- Optimal marginal types are stable under limits. -/
theorem isCut_limit {ι : Type*} {l : Filter ι} [l.NeBot] {k x : ι → ℝ} {k₀ x₀ : ℝ}
    (hk : Filter.Tendsto k l (𝓝 k₀)) (hx : Filter.Tendsto x l (𝓝 x₀))
    (h : ∀ᶠ i in l, IsCut D (k i) (x i)) : IsCut D k₀ x₀ := by
  have hmem : x₀ ∈ Set.Icc D.lo D.hi := isClosed_Icc.mem_of_tendsto hx (h.mono fun i hi => hi.1)
  refine ⟨hmem, fun y hy => ?_⟩
  have h1 : Filter.Tendsto (fun i => D.cdf (x i)) l (𝓝 (D.cdf x₀)) :=
    (cdf_continuousOn D x₀ hmem).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hx, h.mono fun i hi => hi.1⟩)
  exact le_of_tendsto_of_tendsto ((hk.sub_const y).mul_const _) ((hk.sub hx).mul h1)
    (h.mono fun i hi => hi.2 y hy)

/-- **The surplus unit by unit.** For a schedule `0 ≤ q ≤ Q` the expected virtual surplus is
`∫_0^Q (S'(s) - x(s)) F(x(s)) ds` with `x(s)` the marginal type of the `s`-th unit. -/
theorem virtualValue_units (hS : SurplusFn S S') {q : ℝ → ℝ} (hq : Schedule D q) {Q : ℝ}
    (hQ : q D.lo ≤ Q) :
    IntervalIntegrable (fun s => (S' s - levelCut D.lo D.hi q s) *
      D.cdf (levelCut D.lo D.hi q s)) volume 0 Q ∧
    virtualValue S D q = ∫ s in (0 : ℝ)..Q, (S' s - levelCut D.lo D.hi q s) *
      D.cdf (levelCut D.lo D.hi q s) := by
  have hle := D.lo_lt_hi.le
  have hlo : D.lo ∈ Set.Icc D.lo D.hi := ⟨le_rfl, hle⟩
  have hQ0 : 0 ≤ Q := (hq.2 _ hlo).trans hQ
  have hb : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ q θ ∧ q θ ≤ Q := fun θ hθ =>
    ⟨hq.2 θ hθ, (hq.1 hlo hθ hθ.1).trans hQ⟩
  obtain ⟨iS, -⟩ := integral_deriv_eq hS hQ0
  obtain ⟨iv, hv⟩ := integral_virtual_eq D 0
  obtain ⟨i1, e1⟩ := layer_cake hle hQ0 hq.1 hb iS D.intervalIntegrable_dens
  obtain ⟨i2, e2⟩ := layer_cake hle hQ0 hq.1 hb (intervalIntegrable_const (c := (1 : ℝ))) iv
  have hcut := fun s => (levelCut_facts hle q s).1
  have e3 : ∀ s, S' s * (∫ θ in D.lo..levelCut D.lo D.hi q s, D.dens θ) +
      1 * (∫ θ in D.lo..levelCut D.lo D.hi q s, (0 - virtualCost D θ) * D.dens θ) =
        (S' s - levelCut D.lo D.hi q s) * D.cdf (levelCut D.lo D.hi q s) := fun s => by
    rw [hv _ (hcut s)]
    change S' s * D.cdf _ + _ = _
    ring
  refine ⟨(i1.add i2).congr fun s _ => e3 s, ?_⟩
  have hSq : AntitoneOn (fun θ => S (q θ)) (Set.Icc D.lo D.hi) := fun x hx y hy hxy =>
    hS.strictMonoOn.monotoneOn (hq.2 y hy) (hq.2 x hx) (hq.1 hx hy hxy)
  have j1 := antitone_mul_dens D hSq
  have j2 := (virtual_integrable hS D hq.1 hq.2).2.2.2
  have f1 : ∫ θ in D.lo..D.hi, S (q θ) * D.dens θ =
      ∫ θ in D.lo..D.hi, (∫ s in (0 : ℝ)..q θ, S' s) * D.dens θ :=
    intervalIntegral.integral_congr fun θ hθ => by
      rw [Set.uIcc_of_le hle] at hθ
      rw [(integral_deriv_eq hS (hq.2 θ hθ)).2]
  have f2 : ∫ θ in D.lo..D.hi, ((S (q θ) - virtualCost D θ * q θ) * D.dens θ -
      S (q θ) * D.dens θ) =
        ∫ θ in D.lo..D.hi, (∫ s in (0 : ℝ)..q θ, (1 : ℝ)) * ((0 - virtualCost D θ) * D.dens θ) :=
    intervalIntegral.integral_congr fun θ _ => by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
  rw [intervalIntegral.integral_sub j2 j1] at f2
  rw [← intervalIntegral.integral_congr fun s _ => e3 s, intervalIntegral.integral_add i1 i2,
    ← e1, ← e2, ← f1, ← f2]
  unfold virtualValue
  ring

/-- If `q ≤ s` everywhere, the marginal type of the `s`-th unit is `lo`. -/
theorem levelCut_top {q : ℝ → ℝ} {s : ℝ} (h : ∀ θ ∈ Set.Icc D.lo D.hi, q θ ≤ s) :
    levelCut D.lo D.hi q s = D.lo := by
  obtain ⟨h1, -, h2⟩ := levelCut_facts D.lo_lt_hi.le q s
  by_contra hne
  obtain ⟨x, hx, -, h3⟩ := h2 D.lo le_rfl (lt_of_le_of_ne h1.1 (Ne.symm hne))
  exact absurd (h x hx) (not_le.2 h3)

/-- **Construction of the optimal schedule**: there is a nonincreasing schedule for which every unit
has an optimal marginal type. -/
theorem ironing_schedule (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo) :
    ∃ q, Schedule D q ∧ ∀ s, 0 < s → IsCut D (S' s) (levelCut D.lo D.hi q s) := by
  obtain ⟨b, b0, hbl⟩ := hb
  have hle := D.lo_lt_hi.le
  choose A hA using fun s => isCut_exists D (S' s)
  have hanti : ∀ s t, 0 < s → s < t → A t ≤ A s := fun s t hs hst =>
    isCut_mono (hS.anti hs (hs.trans hst) hst) (hA t) (hA s)
  have hhigh : ∀ s, b ≤ s → S' s < D.lo := fun s hs =>
    (hS.anti.antitoneOn b0 (b0.trans_le hs) hs).trans_lt hbl
  let E : ℝ → Set ℝ := fun θ => {s | 0 ≤ s ∧ s ≤ b ∧ (s = 0 ∨ θ ≤ A s)}
  have hne : ∀ θ, (0 : ℝ) ∈ E θ := fun θ => ⟨le_rfl, b0.le, Or.inl rfl⟩
  have hbd : ∀ θ, BddAbove (E θ) := fun θ => ⟨b, fun s hs => hs.2.1⟩
  let q : ℝ → ℝ := fun θ => sSup (E θ)
  have hq0 : ∀ θ, 0 ≤ q θ := fun θ => le_csSup (hbd θ) (hne θ)
  have hqb : ∀ θ, q θ ≤ b := fun θ => csSup_le ⟨0, hne θ⟩ fun s hs => hs.2.1
  refine ⟨q, ⟨fun x _ y _ hxy => csSup_le_csSup (hbd x) ⟨0, hne y⟩ fun s hs =>
    ⟨hs.1, hs.2.1, hs.2.2.imp_right hxy.trans⟩, fun θ _ => hq0 θ⟩, fun s hs => ?_⟩
  rcases le_or_gt b s with h | h
  · rw [levelCut_top fun θ _ => (hqb θ).trans h]
    exact (isCut_low (hhigh s h).le).2 rfl
  · obtain ⟨c1, c2, c3⟩ := levelCut_facts hle q s
    -- `A t ≤ levelCut s` for `s < t < b`, and `levelCut s ≤ sup A t`
    have low : ∀ t, s < t → t ≤ b → A t ≤ levelCut D.lo D.hi q s := fun t h1 h2 =>
      c2 _ (hA t).1 (h1.trans_le (le_csSup (hbd _) ⟨(hs.trans h1).le, h2, Or.inr le_rfl⟩))
    have up : ∀ η, η < levelCut D.lo D.hi q s → D.lo ≤ η → ∃ t, s < t ∧ t ≤ b ∧ η < A t := by
      intro η h1 h2
      obtain ⟨x, hx, h3, h4⟩ := c3 η h2 h1
      obtain ⟨t, ht, h5⟩ := exists_lt_of_lt_csSup ⟨0, hne x⟩ h4
      rcases ht.2.2 with h6 | h6
      · linarith
      · exact ⟨t, h5, ht.2.1, h3.trans_le h6⟩
    have hx : Filter.Tendsto A (𝓝[>] s) (𝓝 (levelCut D.lo D.hi q s)) := by
      refine tendsto_order.2 ⟨fun η hη => ?_, fun η hη => ?_⟩
      · rcases lt_or_ge η D.lo with h1 | h1
        · exact Filter.Eventually.of_forall fun t => h1.trans_le (hA t).1.1
        · obtain ⟨t, h2, h3, h4⟩ := up η hη h1
          filter_upwards [Ioo_mem_nhdsGT h2] with r hr
          exact h4.trans_le (hanti r t (hs.trans hr.1) hr.2)
      · filter_upwards [Ioo_mem_nhdsGT h] with r hr
        exact (low r hr.1 hr.2.le).trans_lt hη
    have hk : Filter.Tendsto S' (𝓝[>] s) (𝓝 (S' s)) :=
      ((conc_deriv_continuous hS.concaveFn).continuousAt (Ioi_mem_nhds hs)).tendsto.mono_left
        nhdsWithin_le_nhds
    exact isCut_limit hk hx (Filter.Eventually.of_forall hA)

/-- If every unit of `q` has an optimal marginal type, `q` maximises the expected virtual surplus.
-/
theorem ironing_sufficient (hS : SurplusFn S S') {q p : ℝ → ℝ} (hq : Schedule D q)
    (hcut : ∀ s, 0 < s → IsCut D (S' s) (levelCut D.lo D.hi q s)) (hp : Schedule D p) :
    virtualValue S D p ≤ virtualValue S D q := by
  have hlo : D.lo ∈ Set.Icc D.lo D.hi := ⟨le_rfl, D.lo_lt_hi.le⟩
  obtain ⟨i1, e1⟩ := virtualValue_units hS hp (le_max_left (p D.lo) (q D.lo))
  obtain ⟨i2, e2⟩ := virtualValue_units hS hq (le_max_right (p D.lo) (q D.lo))
  rw [e1, e2]
  exact intervalIntegral.integral_mono_on_of_le_Ioo ((hp.2 _ hlo).trans (le_max_left _ _)) i1 i2
    fun s hs => (hcut s hs.1).2 _ (levelCut_facts D.lo_lt_hi.le p s).1

/-- If `q` maximises the expected virtual surplus, every unit has an optimal marginal type. -/
theorem ironing_necessary (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo) {q : ℝ → ℝ}
    (hq : Schedule D q) (hopt : ∀ p, Schedule D p → virtualValue S D p ≤ virtualValue S D q) :
    ∀ s, 0 < s → IsCut D (S' s) (levelCut D.lo D.hi q s) := by
  have hle := D.lo_lt_hi.le
  have hlo : D.lo ∈ Set.Icc D.lo D.hi := ⟨le_rfl, hle⟩
  obtain ⟨p, hp, hpc⟩ := ironing_schedule hS hb
  obtain ⟨b, b0, hbl⟩ := hb
  set Q := max (max (p D.lo) (q D.lo)) b with hQ
  have hQ0 : 0 < Q := b0.trans_le (le_max_right _ _)
  obtain ⟨i1, e1⟩ := virtualValue_units hS hp ((le_max_left _ _).trans (le_max_left _ b) :
    p D.lo ≤ Q)
  obtain ⟨i2, e2⟩ := virtualValue_units hS hq ((le_max_right _ _).trans (le_max_left _ b) :
    q D.lo ≤ Q)
  have h0 := hopt p hp
  have hnn : ∀ s, 0 < s → 0 ≤ (S' s - levelCut D.lo D.hi p s) * D.cdf (levelCut D.lo D.hi p s) -
      (S' s - levelCut D.lo D.hi q s) * D.cdf (levelCut D.lo D.hi q s) := fun s hs =>
    sub_nonneg.2 ((hpc s hs).2 _ (levelCut_facts hle q s).1)
  have hz : ∫ s in (0 : ℝ)..Q, ((S' s - levelCut D.lo D.hi p s) *
      D.cdf (levelCut D.lo D.hi p s) -
        (S' s - levelCut D.lo D.hi q s) * D.cdf (levelCut D.lo D.hi q s)) = 0 := by
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..Q, ((S' s - levelCut D.lo D.hi p s) *
        D.cdf (levelCut D.lo D.hi p s) -
          (S' s - levelCut D.lo D.hi q s) * D.cdf (levelCut D.lo D.hi q s)) := by
      rw [intervalIntegral.integral_of_le hQ0.le]
      exact setIntegral_nonneg measurableSet_Ioc fun s hs => hnn s hs.1
    rw [intervalIntegral.integral_sub i1 i2] at h1 ⊢
    linarith
  rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hQ0.le ((ae_restrict_iff'
    measurableSet_Ioc).2 (Filter.Eventually.of_forall fun s hs => hnn s hs.1)) (i1.sub i2),
    Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hz
  have hgood : ∀ᵐ s : ℝ, s ∈ Set.Ioc 0 Q → IsCut D (S' s) (levelCut D.lo D.hi q s) := by
    filter_upwards [hz] with s hs hmem
    have h1 := sub_eq_zero.1 (hs hmem)
    exact ⟨(levelCut_facts hle q s).1, fun y hy => by rw [← h1]; exact (hpc s hmem.1).2 y hy⟩
  intro s hs
  rcases le_or_gt Q s with h | h
  · rw [levelCut_top fun θ hθ => ((hq.1 hlo hθ hθ.1).trans
      ((le_max_right _ _).trans (le_max_left _ b))).trans h]
    have hbs : b ≤ s := (le_max_right _ _).trans h
    exact (isCut_low ((hS.anti.antitoneOn b0 (b0.trans_le hbs) hbs).trans hbl.le)).2 rfl
  · obtain ⟨c1, c2, c3⟩ := levelCut_facts hle q s
    have hx : Filter.Tendsto (levelCut D.lo D.hi q) (𝓝[>] s) (𝓝 (levelCut D.lo D.hi q s)) := by
      refine tendsto_order.2 ⟨fun η hη => ?_, fun η hη => ?_⟩
      · rcases lt_or_ge η D.lo with h1 | h1
        · exact Filter.Eventually.of_forall fun t => h1.trans_le (levelCut_facts hle q t).1.1
        · obtain ⟨x, hx, h2, h3⟩ := c3 η h1 hη
          filter_upwards [Ioo_mem_nhdsGT h3] with r hr
          exact h2.trans_le ((levelCut_facts hle q r).2.1 x hx hr.2)
      · filter_upwards [self_mem_nhdsWithin] with r hr
        refine lt_of_le_of_lt ?_ hη
        by_contra hcon
        rw [not_le] at hcon
        obtain ⟨x, hx, h2, h3⟩ := (levelCut_facts hle q r).2.2 _ c1.1 hcon
        exact absurd (c2 x hx (lt_trans hr h3)) (not_le.2 h2)
    have hk : Filter.Tendsto S' (𝓝[>] s) (𝓝 (S' s)) :=
      ((conc_deriv_continuous hS.concaveFn).continuousAt (Ioi_mem_nhds hs)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hF : Filter.Tendsto (fun r => D.cdf (levelCut D.lo D.hi q r)) (𝓝[>] s)
        (𝓝 (D.cdf (levelCut D.lo D.hi q s))) :=
      (cdf_continuousOn D _ c1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hx,
        Filter.Eventually.of_forall fun r => (levelCut_facts hle q r).1⟩)
    refine ⟨c1, fun y hy => ?_⟩
    by_contra hcon
    rw [not_le] at hcon
    have hev := ((hk.sub hx).mul hF).eventually_lt ((hk.sub_const y).mul_const (D.cdf y)) hcon
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    have hu' : s < u := hu
    obtain ⟨r, hr, h1, h2⟩ := (Measure.dense_of_ae hgood).exists_between (lt_min hu' h)
    have h3 := (hr ⟨hs.trans h1, h2.le.trans (min_le_right _ _)⟩).2 y hy
    exact absurd (hsub ⟨h1, h2.trans_le (min_le_left _ _)⟩) (not_lt.2 h3)

/-- A schedule with the transfers that leave no rent to the least efficient type is feasible. -/
theorem schedule_mechanism (hS : SurplusFn S S') {q : ℝ → ℝ} (hq : Schedule D q) :
    ScreenFeasible D (q, rentTransfer q D.hi 0) ∧
      screenPayoff S D (q, rentTransfer q D.hi 0) = virtualValue S D q := by
  have hIC := rentTransfer_IC hq.1 0
  have hU : rentTransfer q D.hi 0 D.hi - D.hi * q D.hi = 0 := by
    unfold rentTransfer; rw [intervalIntegral.integral_same]; ring
  refine ⟨⟨hq.2, hIC, (equation_2_138 D.lo_lt_hi.le hq.2 hIC).2 hU.ge⟩, ?_⟩
  rw [equation_2_142 hS D (m := (q, rentTransfer q D.hi 0)) hq.2 hIC]
  simp only
  rw [hU, sub_zero]; rfl

/-- **The optimal contract with bunching** (Laffont-Martimort, Appendix 3.1), complete
characterisation. A mechanism is optimal among all incentive-feasible mechanisms iff it is feasible,
for every unit `s > 0` the marginal type `sup {θ : q(θ) > s}` maximises `(S'(s) - x) F(x)` over the
type set, and `U(θ̄) = 0`. -/
theorem claim_3_ironing_optimal_iff (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo)
    {m : (ℝ → ℝ) × (ℝ → ℝ)} : IsBest (ScreenFeasible D) (screenPayoff S D) m ↔
      ScreenFeasible D m ∧ (∀ s, 0 < s → IsCut D (S' s) (levelCut D.lo D.hi m.1 s)) ∧
        m.2 D.hi - D.hi * m.1 D.hi = 0 := by
  have hhi : D.hi ∈ Set.Icc D.lo D.hi := ⟨D.lo_lt_hi.le, le_rfl⟩
  have sched : ∀ m, ScreenFeasible D m → Schedule D m.1 := fun m hm =>
    ⟨(equation_2_126 hm.2.1).2, hm.1⟩
  have pay : ∀ m, ScreenFeasible D m → screenPayoff S D m =
      virtualValue S D m.1 - (m.2 D.hi - D.hi * m.1 D.hi) := fun m hm =>
    equation_2_142 hS D hm.1 hm.2.1
  constructor
  · intro h
    have hU := h.1.2.2 D.hi hhi
    have h1 : ∀ p, Schedule D p → virtualValue S D p ≤
        virtualValue S D m.1 - (m.2 D.hi - D.hi * m.1 D.hi) := fun p hp => by
      obtain ⟨h2, h3⟩ := schedule_mechanism hS hp
      rw [← h3, ← pay m h.1]; exact h.2 _ h2
    refine ⟨h.1, ironing_necessary hS hb (sched m h.1) fun p hp => (h1 p hp).trans (by linarith),
      ?_⟩
    linarith [h1 _ (sched m h.1)]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun m' hm' => ?_⟩
    rw [pay m h1, pay m' hm', h3]
    have := ironing_sufficient hS (sched m h1) h2 (sched m' hm')
    linarith [hm'.2.2 D.hi hhi]

/-- **Existence** of an optimal contract, without any assumption on the hazard rate or continuity of
the density (Laffont-Martimort, Appendix 3.1). -/
theorem claim_3_ironing_exists (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo) :
    ∃ m, IsBest (ScreenFeasible D) (screenPayoff S D) m := by
  obtain ⟨q, hq, hc⟩ := ironing_schedule hS hb
  refine ⟨(q, rentTransfer q D.hi 0), (claim_3_ironing_optimal_iff hS hb).2
    ⟨(schedule_mechanism hS hq).1, hc, ?_⟩⟩
  simp only [rentTransfer, intervalIntegral.integral_same]; ring

/-- **Uniqueness** (Laffont-Martimort, Appendix 3.1): two optimal contracts give the same output to
almost every type and the same rent to every type. -/
theorem claim_3_ironing_unique (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo)
    {m m' : (ℝ → ℝ) × (ℝ → ℝ)} (hm : IsBest (ScreenFeasible D) (screenPayoff S D) m)
    (hm' : IsBest (ScreenFeasible D) (screenPayoff S D) m') :
    (∀ᵐ θ, θ ∈ Set.Icc D.lo D.hi → m.1 θ = m'.1 θ) ∧
      ∀ θ ∈ Set.Icc D.lo D.hi, m.2 θ - θ * m.1 θ = m'.2 θ - θ * m'.1 θ := by
  have hle := D.lo_lt_hi.le
  obtain ⟨f1, c1, u1⟩ := (claim_3_ironing_optimal_iff hS hb).1 hm
  obtain ⟨f2, c2, u2⟩ := (claim_3_ironing_optimal_iff hS hb).1 hm'
  have s1 : Schedule D m.1 := ⟨(equation_2_126 f1.2.1).2, f1.1⟩
  have s2 : Schedule D m'.1 := ⟨(equation_2_126 f2.2.1).2, f2.1⟩
  set p : ℝ → ℝ := fun θ => 1 / 2 * m.1 θ + 1 / 2 * m'.1 θ with hp
  have sp : Schedule D p := ⟨fun x hx y hy hxy => by
    have a := s1.1 hx hy hxy
    have b := s2.1 hx hy hxy
    simp only [hp]; linarith, fun θ hθ => by
    have a := s1.2 θ hθ
    have b := s2.2 θ hθ
    simp only [hp]; linarith⟩
  have v1 := ironing_sufficient hS s1 c1 sp
  have v2 := ironing_sufficient hS s2 c2 sp
  have i0 := (virtual_integrable hS D sp.1 sp.2).2.2.2
  have i1 := (virtual_integrable hS D s1.1 s1.2).2.2.2
  have i2 := (virtual_integrable hS D s2.1 s2.2).2.2.2
  have i3 := i0.sub ((i1.const_mul (1 / 2)).add (i2.const_mul (1 / 2)))
  have gap : ∀ θ ∈ Set.Icc D.lo D.hi, (S (p θ) - virtualCost D θ * p θ) * D.dens θ -
      (1 / 2 * ((S (m.1 θ) - virtualCost D θ * m.1 θ) * D.dens θ) +
        1 / 2 * ((S (m'.1 θ) - virtualCost D θ * m'.1 θ) * D.dens θ)) =
      (S (p θ) - (1 / 2 * S (m.1 θ) + 1 / 2 * S (m'.1 θ))) * D.dens θ := fun θ _ => by
    simp only [hp]; ring
  have conc : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ S (p θ) - (1 / 2 * S (m.1 θ) + 1 / 2 * S (m'.1 θ)) ∧
      (m.1 θ ≠ m'.1 θ → 0 < S (p θ) - (1 / 2 * S (m.1 θ) + 1 / 2 * S (m'.1 θ))) := by
    intro θ hθ
    have h2 : m.1 θ ≠ m'.1 θ → 0 < S (p θ) - (1 / 2 * S (m.1 θ) + 1 / 2 * S (m'.1 θ)) := by
      intro hne
      have := hS.concaveFn.strictConcaveOn.2 (s1.2 θ hθ) (s2.2 θ hθ) hne
        (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
      simp only [smul_eq_mul] at this
      exact sub_pos.2 this
    refine ⟨?_, h2⟩
    rcases eq_or_ne (m.1 θ) (m'.1 θ) with h | h
    · simp only [hp]; rw [h, show 1 / 2 * m'.1 θ + 1 / 2 * m'.1 θ = m'.1 θ by ring]; linarith
    · exact (h2 h).le
  have nn : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ (S (p θ) - virtualCost D θ * p θ) * D.dens θ -
      (1 / 2 * ((S (m.1 θ) - virtualCost D θ * m.1 θ) * D.dens θ) +
        1 / 2 * ((S (m'.1 θ) - virtualCost D θ * m'.1 θ) * D.dens θ)) := fun θ hθ => by
    rw [gap θ hθ]; exact mul_nonneg (conc θ hθ).1 (D.dens_nonneg θ)
  have hz : ∫ θ in D.lo..D.hi, ((S (p θ) - virtualCost D θ * p θ) * D.dens θ -
      (1 / 2 * ((S (m.1 θ) - virtualCost D θ * m.1 θ) * D.dens θ) +
        1 / 2 * ((S (m'.1 θ) - virtualCost D θ * m'.1 θ) * D.dens θ))) = 0 := by
    have h1 := intervalIntegral.integral_nonneg (μ := volume) hle nn
    rw [intervalIntegral.integral_sub i0 ((i1.const_mul (1 / 2)).add (i2.const_mul (1 / 2))),
      intervalIntegral.integral_add (i1.const_mul (1 / 2)) (i2.const_mul (1 / 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1 ⊢
    unfold virtualValue at v1 v2
    linarith
  rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hle ((ae_restrict_iff'
    measurableSet_Ioc).2 (Filter.Eventually.of_forall fun θ hθ =>
      nn θ (Set.Ioc_subset_Icc_self hθ))) i3, Filter.EventuallyEq,
    ae_restrict_iff' measurableSet_Ioc] at hz
  have hae : ∀ᵐ θ, θ ∈ Set.Icc D.lo D.hi → m.1 θ = m'.1 θ := by
    have hne : ∀ᵐ θ : ℝ, θ ≠ D.lo := by rw [ae_iff]; simp
    filter_upwards [hz, hne] with θ h1 h2 hθ
    have h3 := h1 ⟨lt_of_le_of_ne hθ.1 (Ne.symm h2), hθ.2⟩
    rw [Pi.zero_apply, gap θ hθ] at h3
    by_contra hcon
    exact (mul_pos ((conc θ hθ).2 hcon) (D.dens_pos θ hθ)).ne' h3
  refine ⟨hae, fun θ hθ => ?_⟩
  rw [(typeIC_iff.1 f1.2.1).2 θ hθ, (typeIC_iff.1 f2.2.1).2 θ hθ, u1, u2]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hae] with x hx hmem
  rw [Set.uIoc_of_le hθ.2] at hmem
  exact hx ⟨hθ.1.trans hmem.1.le, hmem.2⟩

/-- With a monotone hazard rate there is no bunching: the optimal outputs are those of Appendix 2.1
at almost every type (Laffont-Martimort, p. 140). -/
theorem claim_3_ironing_no_bunching (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo)
    (hM : RentExtraction.MonotoneHazard D) {m : (ℝ → ℝ) × (ℝ → ℝ)}
    (hm : IsBest (ScreenFeasible D) (screenPayoff S D) m) :
    ∀ᵐ θ, θ ∈ Set.Icc D.lo D.hi → m.1 θ = sbOutput S D θ :=
  (((claim_2_continuum_optimal_iff hS hb hM).2 m).1 hm).2.1

end Incentives.ParticipationConstraints
