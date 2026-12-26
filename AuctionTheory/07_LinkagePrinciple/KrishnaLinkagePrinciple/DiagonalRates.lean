/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaLinkagePrinciple.LinkagePrinciple
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The growth of G(z | x) at the diagonal without continuity

The first-order conditions of Krishna, *Auction Theory*, §7.1, use that `G(· | x)` has the
derivative `g(x | x)` at `x`. For a density without continuity this says nothing in general, since
the diagonal is a null set. For affiliated signals half of it is true at almost every point:

* `ae_diag_growth`: for almost every `z` in `(0, ω)` and `x ↓ z`, the increment
  `G(x | z) - G(z | z)` is at least `φ(x) (x - z)`, where `φ(x) → g(z | z)`.

The reason is that affiliation compares `g(· | z)` with `g(· | c)` for one fixed `c < z`, and almost
every `z` is a Lebesgue point of `g(· | c)`. With this lemma the linkage principle holds without
any continuity or differentiability for comparisons with the first-price auction
(`FirstPriceLowest`).
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

variable {k : ℕ} {M : SymmetricModel k}

/-- Exchanging the first two signals: for `s ≤ z` the event `Y₁ = s` given `X₁ = z` is contained in
the event `X₁ = s`, `X₂ = z`, `X₃, ..., X_N ≤ z`. -/
theorem pairE_swap_le {z s : ℝ} (h : s ≤ z) : M.pairE z s ≤ M.pairE s z := by
  have e : ∀ w : Fin k → ℝ, M.fE (Fin.cons z (Fin.cons s w : Fin (k + 1) → ℝ)) =
      M.fE (Fin.cons s (Fin.cons z w : Fin (k + 1) → ℝ)) := fun w => by
    refine congrArg ENNReal.ofReal ?_
    rw [← M.f_symm (Equiv.swap 0 1)]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · rw [Equiv.swap_apply_left]; rfl
    · change (Fin.cons z (Fin.cons s w : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) (Equiv.swap 0 1 1) = _
      rw [Equiv.swap_apply_right]; rfl
    · have h : i.succ.succ ≠ (1 : Fin (k + 2)) :=
        fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h]
      rfl
  unfold SymmetricModel.pairE
  simp only [e]
  exact lintegral_mono_set (Set.Iic_subset_Iic.2 fun _ => h)

theorem pairE_ne_zero_of_posDiag (hd : M.HasPosDiag) {y : ℝ} (hy : y ∈ openSupport M.ω) :
    M.pairE y y ≠ 0 := fun h => by
  have : 0 < M.pairMass y y := hd y hy
  rw [M.pairMass_eq_toReal, h] at this
  simp at this

theorem marg_eq_zero {t : ℝ} (h : ∀ᵐ s, M.pairE t s = 0) : M.marg t = 0 := by
  have h1 := M.lintegral_pairE t
  rw [lintegral_congr_ae h, lintegral_zero, mul_zero] at h1
  have h2 := integral_eq_lintegral_of_nonneg_ae
    (f := fun w : Fin (k + 1) → ℝ => M.f (Fin.cons t w)) (μ := volume)
    (.of_forall fun _ => M.f_nonneg _) (M.measurable_cons_f t).aestronglyMeasurable
  rw [show M.marg t = ∫ w : Fin (k + 1) → ℝ, M.f (Fin.cons t w) from rfl, h2]
  change (∫⁻ w : Fin (k + 1) → ℝ, M.fE (Fin.cons t w)).toReal = 0
  rw [← h1]; rfl

/-- For almost every `z` some lower rational signal `q` can occur together with `Y₁ = z`. -/
theorem ae_exists_lower (hR : M.FirstPriceRegular) :
    ∀ᵐ z, z ∈ openSupport M.ω → ∃ q : ℚ, (q : ℝ) ∈ openSupport M.ω ∧ (q : ℝ) < z ∧
      0 < M.pairMass q z := by
  have hd := hR.hasPosDiag
  set Z : Set ℝ := {z | z ∈ openSupport M.ω ∧ ∀ q : ℚ, (q : ℝ) ∈ openSupport M.ω → (q : ℝ) < z →
    M.pairE q z = 0} with hZ
  -- no lower signal at all can occur together with `Y₁ = z`, if no rational one can
  have h1 : ∀ z ∈ Z, ∀ c, 0 < c → c < z → M.pairE c z = 0 := fun z hz c hc0 hcz => by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hcz
    have hqo : (q : ℝ) ∈ openSupport M.ω :=
      ⟨hc0.trans hq1, lt_trans (by exact_mod_cast hq2) hz.1.2⟩
    have h := M.pairE_mul_le c z q q
    rw [sup_eq_right.2 hq1.le, sup_eq_left.2 hq2.le, hz.2 q hqo hq2, zero_mul] at h
    exact (mul_eq_zero.1 (le_antisymm h bot_le)).resolve_right (pairE_ne_zero_of_posDiag hd hqo)
  have h2 : Z.Countable := by
    have hiso : {x ∈ Z | nhdsWithin x (Z ∩ Set.Ioi x) = ⊥}.Countable :=
      countable_setOfPred_isolated_right_within
    refine hiso.mono fun z hz => ?_
    refine And.intro hz ?_
    by_contra hne
    have hnb : (nhdsWithin z (Z ∩ Set.Ioi z)).NeBot := ⟨hne⟩
    refine (show (0 : ℝ) < M.marg z from hR.types z hz.1).ne' (marg_eq_zero ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) (0 : ℝ)),
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) z)] with s hs0 hsz
    have hs0' : s ≠ 0 := hs0
    have hsz' : s ≠ z := hsz
    rcases lt_or_gt_of_ne hs0' with h0 | h0
    · refine (lintegral_congr fun w => ?_).trans lintegral_zero
      refine ENNReal.ofReal_eq_zero.2 (le_of_eq (M.f_zero _ fun h => ?_))
      exact absurd (cons_mem_cube.1 (cons_mem_cube.1 h).2).1.1 (not_le.2 h0)
    rcases lt_or_gt_of_ne hsz' with h | h
    · exact le_antisymm ((pairE_swap_le h.le).trans (h1 z hz s h0 h).le) bot_le
    · obtain ⟨z', hz', hz's⟩ : ∃ z' ∈ Z ∩ Set.Ioi z, z' < s :=
        ((eventually_mem_nhdsWithin (a := z) (s := Z ∩ Set.Ioi z)).and
          (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h))).exists
      have hzz' : z < z' := hz'.2
      have h3 := M.pairE_mul_le z' z' z s
      rw [sup_eq_left.2 hzz'.le, inf_eq_right.2 hzz'.le, inf_eq_left.2 hz's.le,
        h1 z' hz'.1 z hz.1.1 hzz', mul_zero] at h3
      exact (mul_eq_zero.1 (le_antisymm h3 bot_le)).resolve_left
        (pairE_ne_zero_of_posDiag hd hz'.1.1)
  have h3 : ∀ᵐ z, ∀ q : ℚ, (q : ℝ) ∈ openSupport M.ω → M.pairE q z ≠ ⊤ := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : (q : ℝ) ∈ openSupport M.ω
    · exact (SymmetricModel.ae_pairE_ne_top (hR.types q hq)).mono fun z hz _ => hz
    · exact .of_forall fun z h => absurd h hq
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h2.measure_zero volume), h3] with z hz hf hzo
  by_contra hcon
  push Not at hcon
  refine hz ⟨hzo, fun q hq hqz => ?_⟩
  have := hcon q hq hqz
  rw [M.pairMass_eq_toReal] at this
  exact ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm this ENNReal.toReal_nonneg)).resolve_right
    (hf q hq)

/-- **The growth of `G(x | z)` above the diagonal.** For almost every `z` in `(0, ω)` there is a
function `φ` with `φ(x) → g(z | z)` as `x ↓ z`, such that `φ(x) (x - z) ≤ G(x | z) - G(z | z)` for
all `x > z`. No continuity is assumed. -/
theorem ae_diag_growth (hR : M.FirstPriceRegular) :
    ∀ᵐ z, z ∈ openSupport M.ω → ∃ φ : ℝ → ℝ,
      Tendsto φ (nhdsWithin z (Set.Ioi z)) (nhds (M.highestDensity z z)) ∧
        ∀ x, z < x → φ x * (x - z) ≤ M.highestCdf z x - M.highestCdf z z := by
  have hL : ∀ᵐ z, ∀ q : ℚ, (q : ℝ) ∈ openSupport M.ω →
      HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, M.pairMass q s) (M.pairMass q z) z := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : (q : ℝ) ∈ openSupport M.ω
    · have := LocallyIntegrable.ae_hasDerivAt_integral
        (SymmetricModel.integrable_pairMass (hR.types q hq)).locallyIntegrable
      exact this.mono fun z hz _ => hz 0
    · exact .of_forall fun z h => absurd h hq
  filter_upwards [ae_exists_lower hR, hL] with z h1 h2 hz
  obtain ⟨q, hq, hqz, hpos⟩ := h1 hz
  have hzt := hR.types z hz
  have hm : 0 < M.marg z := hzt
  have hqi := SymmetricModel.integrable_pairMass (hR.types q hq)
  have hzi := SymmetricModel.integrable_pairMass hzt
  set F : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, M.pairMass q s
  refine ⟨fun x => M.highestDensity z z / M.pairMass q z * slope F z x, ?_, fun x hx => ?_⟩
  · have h3 := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi z) (fun h => lt_irrefl z h)).1
      (h2 q hq).hasDerivWithinAt
    have h4 := h3.const_mul (M.highestDensity z z / M.pairMass q z)
    rwa [div_mul_cancel₀ _ hpos.ne'] at h4
  · have hxz : 0 < x - z := sub_pos.2 hx
    have e1 : slope F z x * (x - z) = ∫ s in z..x, M.pairMass q s := by
      rw [slope_def_field, div_mul_cancel₀ _ hxz.ne']
      exact intervalIntegral.integral_interval_sub_left hqi.intervalIntegrable
        hqi.intervalIntegrable
    have hgi := SymmetricModel.integrable_highestDensity hzt
    have e2 : M.highestCdf z x - M.highestCdf z z = ∫ s in z..x, M.highestDensity z s := by
      rw [SymmetricModel.highestCdf_eq_interval hzt (hz.1.trans hx).le,
        SymmetricModel.highestCdf_eq_interval hzt hz.1.le]
      exact intervalIntegral.integral_interval_sub_left hgi.intervalIntegrable
        hgi.intervalIntegrable
    rw [mul_assoc, e1, e2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae_restrict hx.le (hqi.intervalIntegrable.const_mul _)
      hgi.intervalIntegrable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (SymmetricModel.ae_pairE_ne_top hzt)] with s hs hf
    have h3 := M.pairE_mul_le z z q s
    rw [sup_eq_left.2 hqz.le, sup_eq_right.2 hs.1, inf_eq_right.2 hqz.le, inf_eq_left.2 hs.1] at h3
    have hqf : M.pairE q z ≠ ⊤ := fun h => by
      rw [M.pairMass_eq_toReal, h] at hpos; simp at hpos
    have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top hf hqf) h3
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← M.pairMass_eq_toReal, ← M.pairMass_eq_toReal,
      ← M.pairMass_eq_toReal, ← M.pairMass_eq_toReal] at h4
    simp only [SymmetricModel.highestDensity]
    rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hm hpos) hm]
    have hk : (0 : ℝ) ≤ (k + 1) * M.marg z := by positivity
    calc _ = (k + 1) * M.marg z * (M.pairMass z z * M.pairMass q s) := by ring
      _ ≤ (k + 1) * M.marg z * (M.pairMass z s * M.pairMass q z) := mul_le_mul_of_nonneg_left h4 hk
      _ = _ := by ring

end Krishna.LinkagePrinciple
