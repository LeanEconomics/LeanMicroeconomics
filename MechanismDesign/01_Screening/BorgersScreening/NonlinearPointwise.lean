/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersScreening.NonlinearMechanisms

/-!
# Nonlinear pricing: the pointwise problem

Börgers, Section 2.3, pp. 22-23, equations (2.25)-(2.32). For a fixed weight `w` the seller
maximises `w ν(q) - c q` over `q ≥ 0`. With `w = θ` this is the surplus of trade with type `θ`; with
`w` the virtual value of `θ` it is the virtual surplus.
-/

namespace Borgers.Screening

open MeasureTheory

/-- The surplus `w ν(q) - c q`; for `w` equal to the virtual value it is the virtual surplus. -/
def nonlinearSurplus (ν : ℝ → ℝ) (c w q : ℝ) : ℝ := w * ν q - c * q

/-- The first-order condition of the pointwise problem in a form that allows an infinite slope of
`ν` at zero: either `q = 0` and `w ν'(x) ≤ c` at all positive quantities `x`, or `q > 0` and
`w ν'(q) = c`. -/
def NonlinearFOC (ν : ℝ → ℝ) (c w q : ℝ) : Prop :=
  (q = 0 ∧ ∀ x, 0 < x → w * deriv ν x ≤ c) ∨ (0 < q ∧ w * deriv ν q = c)

/-- For a positive weight the surplus is strictly concave in the quantity. -/
theorem nonlinearSurplus_strictConcaveOn {ν : ℝ → ℝ} (hν : NonlinearUtility ν) {c w : ℝ}
    (hw : 0 < w) : StrictConcaveOn ℝ (Set.Ici 0) (nonlinearSurplus ν c w) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have h := mul_lt_mul_of_pos_left (hν.strictConcave.2 hx hy hxy ha hb hab) hw
  simp only [nonlinearSurplus, smul_eq_mul] at h ⊢
  linarith

/-- The surplus is differentiable at positive quantities. -/
theorem nonlinearSurplus_hasDerivAt {ν : ℝ → ℝ} (hν : NonlinearUtility ν) (c w : ℝ) {q : ℝ}
    (hq : 0 < q) : HasDerivAt (nonlinearSurplus ν c w) (w * deriv ν q - c) q := by
  have h := ((hν.diff q hq).hasDerivAt.const_mul w).sub ((hasDerivAt_id q).const_mul c)
  simp only [mul_one] at h
  exact h

/-- The surplus is continuous on `[0, ∞)`. -/
theorem nonlinearSurplus_continuousOn {ν : ℝ → ℝ} (hν : NonlinearUtility ν) (c w : ℝ) :
    ContinuousOn (nonlinearSurplus ν c w) (Set.Ici 0) :=
  (hν.cont.const_mul w).sub (by fun_prop)

/-- The derivative of `ν` at a positive quantity is nonnegative. -/
theorem nonlinear_deriv_nonneg {ν : ℝ → ℝ} (hν : NonlinearUtility ν) {q : ℝ} (hq : 0 < q) :
    0 ≤ deriv ν q := by
  have h := hν.strictConcave.concaveOn.slope_le_of_hasDerivAt (x := q) (y := q + 1)
    (Set.mem_Ici.2 hq.le)
    (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ q + 1)) (by linarith) (hν.diff q hq).hasDerivAt
  have h2 := hν.strictMono (Set.mem_Ici.2 hq.le)
    (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ q + 1)) (by linarith)
  rw [slope_def_field] at h
  refine le_trans ?_ h
  exact div_nonneg (by linarith) (by linarith)

/-- (Börgers, (2.27)-(2.28), p. 22.) If the weight `w` is not positive then `w ν'(q) = c` has no
solution. -/
theorem claim_2_3_no_solution {ν : ℝ → ℝ} (hν : NonlinearUtility ν) {c w : ℝ} (hc : 0 < c)
    (hw : w ≤ 0) {q : ℝ} (hq : 0 < q) : w * deriv ν q ≠ c := by
  have := mul_nonpos_of_nonpos_of_nonneg hw (nonlinear_deriv_nonneg hν hq)
  linarith

/-- (Börgers, (2.25)-(2.32), pp. 22-23.) The first-order condition characterises the quantities
that maximise the surplus `w ν(q) - c q` over `q ≥ 0`. -/
theorem claim_2_3_foc_iff_max {ν : ℝ → ℝ} (hν : NonlinearUtility ν) {c w : ℝ} (hc : 0 < c)
    {q : ℝ} (hq : 0 ≤ q) :
    NonlinearFOC ν c w q ↔ IsMaxOn (nonlinearSurplus ν c w) (Set.Ici 0) q := by
  rcases le_or_gt w 0 with hw | hw
  · have h0 : ∀ x, 0 < x → nonlinearSurplus ν c w x < nonlinearSurplus ν c w 0 := by
      intro x hx
      have := mul_nonpos_of_nonpos_of_nonneg hw (hν.nonneg hx.le)
      have := mul_pos hc hx
      simp only [nonlinearSurplus, hν.zero]
      linarith
    constructor
    · rintro (⟨rfl, -⟩ | ⟨hq0, h⟩)
      · intro x hx
        change nonlinearSurplus ν c w x ≤ nonlinearSurplus ν c w 0
        rcases (Set.mem_Ici.1 hx).eq_or_lt with rfl | hx
        · exact le_rfl
        · exact (h0 x hx).le
      · exact absurd h (claim_2_3_no_solution hν hc hw hq0)
    · intro h
      refine Or.inl ⟨?_, fun x hx => ?_⟩
      · by_contra hne
        have h1 := h0 q (lt_of_le_of_ne hq (Ne.symm hne))
        have h2 : nonlinearSurplus ν c w 0 ≤ nonlinearSurplus ν c w q := h (Set.mem_Ici.2 le_rfl)
        linarith
      · have := mul_nonpos_of_nonpos_of_nonneg hw (nonlinear_deriv_nonneg hν hx)
        linarith
  · have hcv := (nonlinearSurplus_strictConcaveOn hν (c := c) hw).concaveOn
    constructor
    · rintro (⟨rfl, h⟩ | ⟨hq0, h⟩) x hx <;>
        change nonlinearSurplus ν c w x ≤ nonlinearSurplus ν c w _
      · rcases (Set.mem_Ici.1 hx).eq_or_lt with rfl | hx
        · exact le_rfl
        · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope (nonlinearSurplus ν c w)
            (fun y => w * deriv ν y - c) hx
            ((nonlinearSurplus_continuousOn hν c w).mono Set.Icc_subset_Ici_self)
            fun y hy => nonlinearSurplus_hasDerivAt hν c w hy.1
          have h1 := h ξ hξ.1
          have h2 : (nonlinearSurplus ν c w x - nonlinearSurplus ν c w 0) / (x - 0) ≤ 0 := by
            rw [← he]; linarith
          rw [sub_zero, div_le_iff₀ hx] at h2
          linarith
      · have hd := nonlinearSurplus_hasDerivAt hν c w hq0
        rw [h, sub_self] at hd
        rcases lt_trichotomy x q with hlt | rfl | hlt
        · have h1 := hcv.le_slope_of_hasDerivAt hx (Set.mem_Ici.2 hq) hlt hd
          rw [slope_def_field, le_div_iff₀ (by linarith)] at h1
          linarith
        · exact le_rfl
        · have h1 := hcv.slope_le_of_hasDerivAt (Set.mem_Ici.2 hq) hx hlt hd
          rw [slope_def_field, div_le_iff₀ (by linarith)] at h1
          linarith
    · intro h
      rcases hq.eq_or_lt with rfl | hq0
      · refine Or.inl ⟨rfl, fun x hx => ?_⟩
        have h1 := hcv.le_slope_of_hasDerivAt (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx.le) hx
          (nonlinearSurplus_hasDerivAt hν c w hx)
        have h2 : nonlinearSurplus ν c w x ≤ nonlinearSurplus ν c w 0 := h (Set.mem_Ici.2 hx.le)
        rw [slope_def_field, le_div_iff₀ (by linarith), sub_zero] at h1
        by_contra hcon
        have := mul_pos (by linarith : 0 < w * deriv ν x - c) hx
        linarith
      · refine Or.inr ⟨hq0, ?_⟩
        have := (h.isLocalMax (Ici_mem_nhds hq0)).hasDerivAt_eq_zero
          (nonlinearSurplus_hasDerivAt hν c w hq0)
        linarith

/-- The maximiser of the surplus is unique: every other quantity gives strictly less. -/
theorem claim_2_3_max_strict {ν : ℝ → ℝ} (hν : NonlinearUtility ν) {c w : ℝ} (hc : 0 < c)
    {q x : ℝ} (hq : 0 ≤ q) (h : NonlinearFOC ν c w q) (hx : 0 ≤ x) (hxq : x ≠ q) :
    nonlinearSurplus ν c w x < nonlinearSurplus ν c w q := by
  have hmax := (claim_2_3_foc_iff_max hν hc hq).1 h
  have hle : nonlinearSurplus ν c w x ≤ nonlinearSurplus ν c w q := hmax (Set.mem_Ici.2 hx)
  refine lt_of_le_of_ne hle fun he => ?_
  rcases le_or_gt w 0 with hw | hw
  · have h0 : ∀ y, 0 ≤ y → NonlinearFOC ν c w y → y = 0 := by
      rintro y - (⟨h, -⟩ | ⟨hy, h⟩)
      · exact h
      · exact absurd h (claim_2_3_no_solution hν hc hw hy)
    have hx' : NonlinearFOC ν c w x := (claim_2_3_foc_iff_max hν hc hx).2 fun y hy =>
      (hmax hy).trans he.ge
    exact hxq ((h0 x hx hx').trans (h0 q hq h).symm)
  · exact hxq ((nonlinearSurplus_strictConcaveOn hν hw).eq_of_isMaxOn
      (fun y hy => (hmax hy).trans he.ge) hmax (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hq))

/-- Two solutions of the first-order condition with the same weight coincide. -/
theorem nonlinearFOC_unique {ν : ℝ → ℝ} (hν : NonlinearUtility ν) {c w : ℝ} (hc : 0 < c)
    {q x : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x) (h : NonlinearFOC ν c w q) (h' : NonlinearFOC ν c w x) :
    x = q := by
  by_contra hne
  have h1 := claim_2_3_max_strict hν hc hq h hx hne
  have h2 := claim_2_3_max_strict hν hc hx h' hq (Ne.symm hne)
  linarith

/-- (Börgers, p. 23.) The pointwise optimal quantity is increasing in the weight. This is why
Assumption 2.1 makes the quantity schedule increasing. -/
theorem claim_2_3_monotone_in_weight {ν : ℝ → ℝ} (hν : NonlinearUtility ν) {c w w' : ℝ}
    (hc : 0 < c) {q q' : ℝ} (hq : 0 ≤ q) (hq' : 0 ≤ q') (h : NonlinearFOC ν c w q)
    (h' : NonlinearFOC ν c w' q') (hw : w ≤ w') : q ≤ q' := by
  rcases hw.eq_or_lt with rfl | hw
  · exact (nonlinearFOC_unique hν hc hq' hq h' h).le
  · by_contra hlt
    push Not at hlt
    have h1 := claim_2_3_max_strict hν hc hq h hq' hlt.ne
    have h2 := claim_2_3_max_strict hν hc hq' h' hq hlt.ne'
    have h3 := hν.strictMono (Set.mem_Ici.2 hq') (Set.mem_Ici.2 hq) hlt
    simp only [nonlinearSurplus] at h1 h2
    nlinarith [mul_pos (sub_pos.2 hw) (sub_pos.2 h3)]

/-- (Börgers, p. 23.) If the marginal value `w̄ ν'` falls below `c` at some quantity, then for every
weight `w ≤ w̄` the pointwise problem has a solution, and it is unique. -/
theorem claim_2_3_foc_exists {ν : ℝ → ℝ} (hν : NonlinearUtility ν) {c wbar w : ℝ} (hc : 0 < c)
    (hlim : ∃ x, 0 < x ∧ wbar * deriv ν x < c) (hw : w ≤ wbar) :
    ∃! q, 0 ≤ q ∧ NonlinearFOC ν c w q := by
  obtain ⟨x, hx, hlt⟩ := hlim
  have hwx : w * deriv ν x < c :=
    (mul_le_mul_of_nonneg_right hw (nonlinear_deriv_nonneg hν hx)).trans_lt hlt
  obtain ⟨q, hq, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := x)).exists_isMaxOn
    ⟨0, ⟨le_rfl, hx.le⟩⟩
    ((nonlinearSurplus_continuousOn hν c w).mono Set.Icc_subset_Ici_self)
  have hglob : IsMaxOn (nonlinearSurplus ν c w) (Set.Ici 0) q := by
    intro y hy
    change nonlinearSurplus ν c w y ≤ nonlinearSurplus ν c w q
    rcases le_or_gt y x with hyx | hyx
    · exact hmax ⟨hy, hyx⟩
    · have hxq : nonlinearSurplus ν c w x ≤ nonlinearSurplus ν c w q := hmax ⟨hx.le, le_rfl⟩
      refine le_trans ?_ hxq
      rcases le_or_gt w 0 with hw0 | hw0
      · have h1 := hν.strictMono (Set.mem_Ici.2 hx.le) hy hyx
        have h2 := mul_le_mul_of_nonpos_left h1.le hw0
        have h3 := mul_lt_mul_of_pos_left hyx hc
        simp only [nonlinearSurplus]
        linarith
      · have hcv := (nonlinearSurplus_strictConcaveOn hν (c := c) hw0).concaveOn
        have h1 := hcv.slope_le_of_hasDerivAt (Set.mem_Ici.2 hx.le) hy hyx
          (nonlinearSurplus_hasDerivAt hν c w hx)
        rw [slope_def_field, div_le_iff₀ (by linarith)] at h1
        have := mul_neg_of_neg_of_pos (by linarith : w * deriv ν x - c < 0) (sub_pos.2 hyx)
        linarith
  exact ⟨q, ⟨hq.1, (claim_2_3_foc_iff_max hν hc hq.1).2 hglob⟩, fun y hy =>
    nonlinearFOC_unique hν hc hq.1 hy.1 ((claim_2_3_foc_iff_max hν hc hq.1).2 hglob) hy.2⟩

/-- (Börgers, (2.26)-(2.32), pp. 22-23, in the printed form.) Under the printed assumptions on `ν`,
the first-order condition says: `q = 0` if `ν'(0) w ≤ c`, and `ν'(q) w = c` otherwise. -/
theorem claim_2_3_foc_printed {ν ν₁ ν₂ : ℝ → ℝ} (hν : NonlinearSmoothUtility ν ν₁ ν₂) {c w q : ℝ}
    (hc : 0 < c) (hq : 0 ≤ q) :
    NonlinearFOC ν c w q ↔ (ν₁ 0 * w ≤ c → q = 0) ∧ (c < ν₁ 0 * w → ν₁ q * w = c) := by
  have h0 : (∀ x, 0 < x → w * deriv ν x ≤ c) ↔ ν₁ 0 * w ≤ c := by
    constructor
    · intro h
      have ht : Filter.Tendsto ν₁ (nhdsWithin 0 (Set.Ioi 0)) (nhds (ν₁ 0)) :=
        (hν.continuousOn₁ 0 (Set.mem_Ici.2 le_rfl)).mono Set.Ioi_subset_Ici_self
      refine le_of_tendsto (ht.mul_const w) ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have := h x hx
      rw [(hν.hasDerivAt hx).deriv] at this
      linarith
    · intro h x hx
      rw [(hν.hasDerivAt hx).deriv]
      rcases le_or_gt w 0 with hw | hw
      · have := mul_nonpos_of_nonpos_of_nonneg hw (hν.pos x hx.le).le
        linarith
      · have h1 := hν.strictAntiOn₁ (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx.le) hx
        nlinarith
  unfold NonlinearFOC
  rw [h0]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨fun _ => h1, fun h => absurd h (not_lt.2 h2)⟩
    · have h3 := h2
      rw [(hν.hasDerivAt h1).deriv] at h3
      refine ⟨fun h => ?_, fun _ => by linarith⟩
      have h4 := h0.2 h (q / 2) (by linarith)
      rw [(hν.hasDerivAt (by linarith : 0 < q / 2)).deriv] at h4
      have h5 := hν.strictAntiOn₁ (Set.mem_Ici.2 (by linarith : 0 ≤ q / 2)) (Set.mem_Ici.2 hq)
        (by linarith)
      have h6 := hν.pos q hq
      have h7 : 0 < w := by
        by_contra hw
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hw) h6.le
        linarith
      nlinarith
  · rintro ⟨h1, h2⟩
    rcases le_or_gt (ν₁ 0 * w) c with h | h
    · exact Or.inl ⟨h1 h, h⟩
    · have h3 := h2 h
      have h4 : 0 < q := lt_of_le_of_ne hq (by rintro rfl; linarith)
      refine Or.inr ⟨h4, ?_⟩
      rw [(hν.hasDerivAt h4).deriv]
      linarith

end Borgers.Screening
