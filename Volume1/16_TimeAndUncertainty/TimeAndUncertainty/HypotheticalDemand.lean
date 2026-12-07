/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.HypotheticalPreferences

/-!
# Conditional corn demand and unrealized consumption

Kreps I, pp. 401–402. At fixed positive spot prices and resources, conditional
optimization reduces to the compact interval of affordable corn quantities. A
maximizer exists, gives an actual optimal corn/wheat bundle, and its corn component
weakly decreases when the hypothetical corn plan increases. Weak comparison keeps
corner solutions, where demand need not change strictly.
-/

namespace Kreps.TimeAndUncertainty

/-- Conditional utility after using the remaining spot wealth to buy wheat. -/
noncomputable def hypotheticalSpotUtility (base cornPrice wheatPrice wealth corn : ℝ) : ℝ :=
  Real.sqrt (base + corn / 2) + (wealth - cornPrice * corn) / (2 * wheatPrice)

/-- A corn choice maximizes the literal conditional utility over its affordable interval. -/
def HypotheticalCornOptimal (base cornPrice wheatPrice wealth corn : ℝ) : Prop :=
  corn ∈ Set.Icc 0 (wealth / cornPrice) ∧
    ∀ c ∈ Set.Icc 0 (wealth / cornPrice),
      hypotheticalSpotUtility base cornPrice wheatPrice wealth c ≤
        hypotheticalSpotUtility base cornPrice wheatPrice wealth corn

/-- Conditional corn demand exists for positive prices and nonnegative spot wealth. -/
theorem hypotheticalCornOptimal_exists (base cornPrice wheatPrice wealth : ℝ)
    (hc : 0 < cornPrice) (hB : 0 ≤ wealth) :
    ∃ corn, HypotheticalCornOptimal base cornPrice wheatPrice wealth corn := by
  have hne : (Set.Icc (0 : ℝ) (wealth / cornPrice)).Nonempty :=
    ⟨0, le_rfl, div_nonneg hB hc.le⟩
  have hcont : Continuous (hypotheticalSpotUtility base cornPrice wheatPrice wealth) := by
    unfold hypotheticalSpotUtility
    fun_prop
  exact isCompact_Icc.exists_isMaxOn hne hcont.continuousOn

/-- Maximizing over corn and spending the remaining wealth gives an actual optimal spot bundle. -/
theorem hypotheticalCornOptimal_spot (base cornPrice wheatPrice wealth corn : ℝ)
    (hc : 0 < cornPrice) (hw : 0 < wheatPrice)
    (ho : HypotheticalCornOptimal base cornPrice wheatPrice wealth corn) :
    0 ≤ corn ∧ 0 ≤ (wealth - cornPrice * corn) / wheatPrice ∧
      cornPrice * corn + wheatPrice * ((wealth - cornPrice * corn) / wheatPrice) = wealth ∧
      ∀ c w : ℝ, 0 ≤ c → 0 ≤ w → cornPrice * c + wheatPrice * w ≤ wealth →
        Real.sqrt (base + c / 2) + w / 2 ≤
          hypotheticalSpotUtility base cornPrice wheatPrice wealth corn := by
  have hcap := (le_div_iff₀ hc).mp ho.1.2
  refine ⟨ho.1.1, div_nonneg (by nlinarith) hw.le, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ hw.ne']
    ring
  · intro c w hc0 hw0 hb
    have hcc : c ≤ wealth / cornPrice := by
      apply (le_div_iff₀ hc).mpr
      nlinarith
    have hwle : w ≤ (wealth - cornPrice * c) / wheatPrice := by
      apply (le_div_iff₀ hw).mpr
      nlinarith
    have hu := ho.2 c ⟨hc0, hcc⟩
    unfold hypotheticalSpotUtility at hu
    have hhalf : w / 2 ≤ (wealth - cornPrice * c) / (2 * wheatPrice) := by
      convert div_le_div_of_nonneg_right hwle (by norm_num : (0 : ℝ) ≤ 2) using 1; ring
    unfold hypotheticalSpotUtility
    linarith

/-- The reduced spot objective is exactly the literal utility, up to fixed wheat consumption. -/
theorem hypotheticalSpotUtility_literal (c₀ w₀ c₁₂ w₁₂ cornPrice wheatPrice wealth corn : ℝ) :
    hypotheticalUtility
      ![c₀, w₀, corn, (wealth - cornPrice * corn) / wheatPrice, c₁₂, w₁₂] =
      hypotheticalSpotUtility (c₀ + c₁₂ / 2) cornPrice wheatPrice wealth corn + w₀ + w₁₂ / 2 := by
  simp [hypotheticalUtility, hypotheticalCorn, hypotheticalWheat, hypotheticalSpotUtility,
    add_assoc, add_comm, add_left_comm, div_div]
  ring

/-- At zero wealth both hypothetical plans demand zero corn, so the comparative claim is weak. -/
theorem hypotheticalCornOptimal_zero_wealth (base cornPrice wheatPrice : ℝ) :
    HypotheticalCornOptimal base cornPrice wheatPrice 0 0 ∧
      ∀ c, HypotheticalCornOptimal base cornPrice wheatPrice 0 c → c = 0 := by
  constructor
  · simp [HypotheticalCornOptimal]
  · intro c hc
    have he := hc.1
    simp only [zero_div, Set.mem_Icc] at he
    exact le_antisymm he.2 he.1

/-- Square-root utility has strictly decreasing increments as the existing corn total increases. -/
theorem sqrt_increment_strictly_decreases {x y d : ℝ} (hx : 0 ≤ x)
    (hxy : x < y) (hd : 0 < d) :
    Real.sqrt (y + d) - Real.sqrt (x + d) < Real.sqrt y - Real.sqrt x := by
  have hy : 0 ≤ y := hx.trans hxy.le
  have hxd : 0 ≤ x + d := by linarith
  have hyd : 0 ≤ y + d := by linarith
  have hp := Real.sqrt_lt_sqrt hx hxy
  have hpd := Real.sqrt_lt_sqrt hxd (by linarith : x + d < y + d)
  have hxs := Real.sq_sqrt hx
  have hys := Real.sq_sqrt hy
  have hxds := Real.sq_sqrt hxd
  have hyds := Real.sq_sqrt hyd
  have hden : Real.sqrt y + Real.sqrt x < Real.sqrt (y + d) + Real.sqrt (x + d) := by
    exact add_lt_add (Real.sqrt_lt_sqrt hy (by linarith))
      (Real.sqrt_lt_sqrt hx (by linarith))
  have he : (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) = y - x := by
    nlinarith
  have hed : (Real.sqrt (y + d) - Real.sqrt (x + d)) *
      (Real.sqrt (y + d) + Real.sqrt (x + d)) = y - x := by nlinarith
  have hden0 : 0 < Real.sqrt y + Real.sqrt x := by
    nlinarith [Real.sqrt_nonneg x]
  have hstrict := mul_pos (sub_pos.mpr hpd) (sub_pos.mpr hden)
  by_contra hn
  have hcompare := mul_le_mul_of_nonneg_right (le_of_not_gt hn) hden0.le
  nlinarith

/-- A larger unrealized corn plan weakly lowers every optimal realized-state corn choice. -/
theorem hypotheticalCornOptimal_decreasing {a b cornPrice wheatPrice wealth ca cb : ℝ}
    (ha : 0 ≤ a) (hab : a < b)
    (hca : HypotheticalCornOptimal a cornPrice wheatPrice wealth ca)
    (hcb : HypotheticalCornOptimal b cornPrice wheatPrice wealth cb) : cb ≤ ca := by
  by_contra hn
  have hlt : ca < cb := lt_of_not_ge hn
  have hx : 0 ≤ a + ca / 2 := by linarith [hca.1.1]
  have hinc := sqrt_increment_strictly_decreases hx
    (by linarith : a + ca / 2 < a + cb / 2) (sub_pos.mpr hab)
  have h1 : a + cb / 2 + (b - a) = b + cb / 2 := by ring
  have h2 : a + ca / 2 + (b - a) = b + ca / 2 := by ring
  rw [h1, h2] at hinc
  have haopt := hca.2 cb hcb.1
  have hbopt := hcb.2 ca hca.1
  unfold hypotheticalSpotUtility at haopt hbopt
  linarith

end Kreps.TimeAndUncertainty
