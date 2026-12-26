/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.BestBids
import KrishnaMultiunitPrivate.CommonBidFunction
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Bids on the second unit are more aggressive

Krishna, *Auction Theory*, §13.5.1 (p. 198). `F₁` and `F₂` are the distribution functions of the
values of the two units, `H₁` and `H₂` those of the bids. The bid for the first unit has to defeat
the lower competing bid (`H₂`), the bid for the second unit the higher one (`H₁`).

* `reverseHazard_strictMonoOn`: dominance in terms of the reverse hazard rate makes `F₁/F₂` strictly
  increasing.
* `aggression_weak`, `aggression_core`: under inequalities which hold in an equilibrium, every best
  bid for a first unit of value `x` is lower than every best bid for a second unit of value `x`.
* `claim_13_second_unit_aggressive`: the case in which the constraint `b_1 ≥ b_2` is neglected. The
  book refers to Proposition 4.4; the proof here needs neither differentiable nor monotone
  strategies.
* `claim_13_multiuse_reverse_hazard`: the condition holds in the multiuse model.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Filter Topology

variable {ω : ℝ} {F₁ F₂ f₁ f₂ H₁ H₂ : ℝ → ℝ}

/-- The dominance of `F₁` over `F₂` in terms of the reverse hazard rate (Krishna, p. 198):
`f_1(x)/F_1(x) > f_2(x)/F_2(x)` for `0 < x < ω`, for distribution functions on `[0, ω]` with the
densities `f₁` and `f₂`. -/
structure ReverseHazardDominates (ω : ℝ) (F₁ F₂ f₁ f₂ : ℝ → ℝ) : Prop where
  deriv₁ : ∀ x ∈ Set.Ioo 0 ω, HasDerivAt F₁ (f₁ x) x
  deriv₂ : ∀ x ∈ Set.Ioo 0 ω, HasDerivAt F₂ (f₂ x) x
  cont₁ : ContinuousWithinAt F₁ (Set.Iic ω) ω
  cont₂ : ContinuousWithinAt F₂ (Set.Iic ω) ω
  pos₁ : ∀ x ∈ Set.Ioc 0 ω, 0 < F₁ x
  pos₂ : ∀ x ∈ Set.Ioc 0 ω, 0 < F₂ x
  top₁ : F₁ ω = 1
  top₂ : F₂ ω = 1
  dom : ∀ x ∈ Set.Ioo 0 ω, f₂ x / F₂ x < f₁ x / F₁ x

/-- `F₁/F₂` is strictly increasing. -/
theorem reverseHazard_strictMonoOn (h : ReverseHazardDominates ω F₁ F₂ f₁ f₂) :
    StrictMonoOn (fun x => F₁ x / F₂ x) (Set.Ioc 0 ω) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 ω) ?_ ?_
  · intro x hx
    rcases hx.2.eq_or_lt with h1 | h1
    · subst h1
      exact (h.cont₁.div h.cont₂ (h.pos₂ _ hx).ne').mono fun y hy => hy.2
    · exact ((h.deriv₁ x ⟨hx.1, h1⟩).continuousAt.div (h.deriv₂ x ⟨hx.1, h1⟩).continuousAt
        (h.pos₂ _ hx).ne').continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have p1 := h.pos₁ x ⟨hx.1, hx.2.le⟩
    have p2 := h.pos₂ x ⟨hx.1, hx.2.le⟩
    have hd := (h.deriv₁ x hx).div (h.deriv₂ x hx) p2.ne'
    have h3 := h.dom x hx
    rw [div_lt_div_iff₀ p2 p1] at h3
    change 0 < deriv (F₁ / F₂) x
    rw [hd.deriv]
    exact div_pos (by linarith) (by positivity)

/-! ### The comparison -/

variable (h₁ : IsBidCDF H₁) (h₂ : IsBidCDF H₂)

include h₁ h₂

/-- If the greatest best bid for the second unit is at most the one for the first unit at all values
in `[x, y)`, then the ratio of the maximal payoffs from the two units does not increase. -/
theorem bestValue_ratio_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (h : ∀ z ∈ Set.Ico x y, topBid H₁ z ≤ topBid H₂ z) :
    bestValue H₁ y / bestValue H₂ y ≤ bestValue H₁ x / bestValue H₂ x := by
  have hsub : Set.Icc x y ⊆ Set.Ioi 0 := fun z hz => hx.trans_le hz.1
  refine image_le_of_deriv_right_le_deriv_boundary
    (f := fun z => bestValue H₁ z / bestValue H₂ z)
    (f' := fun z => (H₁ (topBid H₁ z) * bestValue H₂ z - bestValue H₁ z * H₂ (topBid H₂ z)) /
      bestValue H₂ z ^ 2)
    (B := fun _ => bestValue H₁ x / bestValue H₂ x) (B' := fun _ => 0)
    (((bestValue_continuousOn h₁).mono hsub).div ((bestValue_continuousOn h₂).mono hsub)
      fun z hz => (bestValue_pos h₂ (hsub hz)).ne')
    (fun z hz => ?_) le_rfl continuousOn_const (fun z _ => hasDerivWithinAt_const _ _ _)
    (fun z hz => ?_) ⟨hxy, le_rfl⟩
  · have hz0 : 0 < z := hx.trans_le hz.1
    exact (bestValue_hasDerivWithinAt h₁ hz0).div (bestValue_hasDerivWithinAt h₂ hz0)
      (bestValue_pos h₂ hz0).ne'
  · have hz0 : 0 < z := hx.trans_le hz.1
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have h3 := h z hz
    have h4 := (((topBid_spec h₁ hz0).1.pos h₁ hz0).2.2.1)
    have h5 := (((topBid_spec h₂ hz0).1.pos h₂ hz0).2.2.1)
    change H₁ (topBid H₁ z) * (H₂ (topBid H₂ z) * (z - topBid H₂ z)) -
      H₁ (topBid H₁ z) * (z - topBid H₁ z) * H₂ (topBid H₂ z) ≤ 0
    have h6 := mul_nonneg (mul_pos h4 h5).le (sub_nonneg.2 h3)
    linarith

/-- The weak form of the comparison: the greatest best bid for the first unit is at most the least
best bid for the second unit. If they are equal at `x`, then the distribution functions of the bids
and of the values agree there. -/
theorem aggression_weak (hR : StrictMonoOn (fun x => F₁ x / F₂ x) (Set.Ioc 0 ω))
    (hF₁ : F₁ ω = 1) (hF₂ : F₂ ω = 1) (hpos : ∀ x ∈ Set.Ioc 0 ω, 0 < F₂ x)
    (ha : ∀ x ∈ Set.Ioo 0 ω, H₁ (topBid H₂ x) ≤ F₁ x)
    (hb : ∀ x ∈ Set.Ioo 0 ω, F₂ x ≤ H₂ (lowBid H₁ x))
    (hc : ∀ x ∈ Set.Ioo 0 ω, lowBid H₁ x ≤ topBid H₂ x → topBid H₂ x ≤ topBid H₁ x →
      F₁ x ≤ H₁ (topBid H₂ x) ∧ H₂ (topBid H₂ x) ≤ F₂ x)
    (hd : lowBid H₁ ω ≤ lowBid H₂ ω → 1 ≤ H₁ (lowBid H₂ ω)) {x : ℝ} (hx : x ∈ Set.Ioo 0 ω)
    (hz : lowBid H₁ x ≤ topBid H₂ x) :
    topBid H₂ x = lowBid H₁ x ∧ H₁ (topBid H₂ x) = F₁ x ∧ H₂ (topBid H₂ x) = F₂ x := by
  have hω : 0 < ω := hx.1.trans hx.2
  have hF2 := hpos x ⟨hx.1, hx.2.le⟩
  -- the ratio of the payoffs at `x`
  have hbase : bestValue H₁ x / bestValue H₂ x ≤ F₁ x / F₂ x := by
    rw [div_le_div_iff₀ (bestValue_pos h₂ hx.1) hF2]
    have hl := (lowBid_spec h₁ hx.1).1
    have e1 := hl.value h₁ hx.1
    have e2 := (topBid_spec h₂ hx.1).1.2 _ hl.1
    have hg : 0 < x - lowBid H₁ x := sub_pos.2 (hl.pos h₁ hx.1).2.1
    have e3 : H₁ (lowBid H₁ x) ≤ F₁ x := (h₁.mono hz).trans (ha x hx)
    have e4 := mul_le_mul_of_nonneg_right (hb x hx) hg.le
    have e5 : F₂ x * (x - lowBid H₁ x) ≤ bestValue H₂ x := e4.trans e2
    have e6 : bestValue H₁ x ≤ F₁ x * (x - lowBid H₁ x) := by
      rw [← e1]; exact mul_le_mul_of_nonneg_right e3 hg.le
    have e7 : 0 ≤ F₁ x := (h₁.nonneg _ hl.1).trans e3
    calc bestValue H₁ x * F₂ x ≤ F₁ x * (x - lowBid H₁ x) * F₂ x :=
          mul_le_mul_of_nonneg_right e6 hF2.le
      _ = F₁ x * (F₂ x * (x - lowBid H₁ x)) := by ring
      _ ≤ F₁ x * bestValue H₂ x := mul_le_mul_of_nonneg_left e5 e7
  -- limits from the right and from the left
  have hright : ∀ z, 0 < z → (∀ᶠ y in 𝓝[>] z, lowBid H₁ y ≤ topBid H₂ y) →
      topBid H₁ z ≤ topBid H₂ z := fun z hz0 hev =>
    le_of_tendsto_of_tendsto
      (tendsto_right h₁ hz0 fun y hy => (lowBid_spec h₁ (hz0.trans hy)).1)
      (tendsto_right h₂ hz0 fun y hy => (topBid_spec h₂ (hz0.trans hy)).1) hev
  have hleft : ∀ z, x < z → (∀ y ∈ Set.Ico x z, lowBid H₁ y ≤ topBid H₂ y) →
      lowBid H₁ z ≤ lowBid H₂ z := fun z hz0 hev =>
    le_of_tendsto_of_tendsto
      (tendsto_left h₁ (hx.1.trans hz0) fun y hy _ => (lowBid_spec h₁ hy).1)
      (tendsto_left h₂ (hx.1.trans hz0) fun y hy _ => (topBid_spec h₂ hy).1)
      (by filter_upwards [Ioo_mem_nhdsLT hz0] with y hy using hev y ⟨hy.1.le, hy.2⟩)
  have hratio : ∀ z, x ≤ z → (∀ y ∈ Set.Ico x z, lowBid H₁ y ≤ topBid H₂ y) →
      bestValue H₁ z / bestValue H₂ z ≤ F₁ x / F₂ x := fun z hxz hev => by
    refine (bestValue_ratio_anti h₁ h₂ hx.1 hxz fun y hy => ?_).trans hbase
    exact hright y (hx.1.trans_le hy.1) (by
      filter_upwards [Ioo_mem_nhdsGT hy.2] with u hu using hev u ⟨hy.1.trans hu.1.le, hu.2⟩)
  by_cases hall : ∀ y ∈ Set.Ico x ω, lowBid H₁ y ≤ topBid H₂ y
  · -- up to the highest value the bids would be ordered in the wrong way
    exfalso
    have e1 := hratio ω hx.2.le hall
    have e2 := hd (hleft ω hx.2 hall)
    have e3 := hR ⟨hx.1, hx.2.le⟩ ⟨hω, le_rfl⟩ hx.2
    simp only [hF₁, hF₂, div_one] at e3
    have hl := (lowBid_spec h₂ hω).1
    have e4 := hl.value h₂ hω
    have e5 := (topBid_spec h₁ hω).1.2 _ hl.1
    have hg : 0 < ω - lowBid H₂ ω := sub_pos.2 (hl.pos h₂ hω).2.1
    have e6 : 1 ≤ bestValue H₁ ω / bestValue H₂ ω := by
      rw [one_le_div (bestValue_pos h₂ hω), ← e4]
      exact (mul_le_mul_of_nonneg_right ((h₂.le_one _).trans e2) hg.le).trans e5
    linarith
  · push Not at hall
    obtain ⟨y₀, hy₀, hy₀'⟩ := hall
    set A : Set ℝ := {y | y ∈ Set.Ico x ω ∧ topBid H₂ y < lowBid H₁ y} with hA
    have hne : A.Nonempty := ⟨y₀, hy₀, hy₀'⟩
    have hbdd : BddBelow A := ⟨x, fun y hy => hy.1.1⟩
    set s := sInf A with hs
    have hxs : x ≤ s := le_csInf hne fun y hy => hy.1.1
    have hsω : s < ω := (csInf_le hbdd ⟨hy₀, hy₀'⟩).trans_lt hy₀.2
    have hs0 : 0 < s := hx.1.trans_le hxs
    have hbelow : ∀ y ∈ Set.Ico x s, lowBid H₁ y ≤ topBid H₂ y := fun y hy =>
      not_lt.1 fun h => absurd (csInf_le hbdd ⟨⟨hy.1, hy.2.trans hsω⟩, h⟩) (not_le.2 hy.2)
    have hzs : lowBid H₁ s ≤ topBid H₂ s := by
      rcases hxs.eq_or_lt with h | h
      · rw [← h]; exact hz
      · exact (hleft s h hbelow).trans (lowBid_le_topBid h₂ hs0)
    have htop : topBid H₂ s ≤ topBid H₁ s := by
      refine le_of_tendsto_of_tendsto_of_frequently
        (tendsto_right h₂ hs0 fun y hy => (topBid_spec h₂ (hs0.trans hy)).1)
        (tendsto_right h₁ hs0 fun y hy => (lowBid_spec h₁ (hs0.trans hy)).1) ?_
      rw [Filter.frequently_iff]
      intro U hU
      obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hU
      obtain ⟨y, hyA, hyu⟩ := exists_lt_of_csInf_lt hne (show sInf A < u from hu)
      have hsy : s < y := lt_of_le_of_ne (csInf_le hbdd hyA) fun h => by
        rw [← h] at hyA
        exact absurd hyA.2 (not_lt.2 hzs)
      exact ⟨y, hsub ⟨hsy, hyu⟩, hyA.2.le⟩
    have hsm : s ∈ Set.Ioo 0 ω := ⟨hs0, hsω⟩
    obtain ⟨c1, c2⟩ := hc s hsm hzs htop
    have hFs := hpos s ⟨hs0, hsω.le⟩
    -- so `s = x`
    have hsx : s = x := by
      refine le_antisymm (not_lt.1 fun hlt => ?_) hxs
      have e1 := hratio s hxs hbelow
      have e2 := hR ⟨hx.1, hx.2.le⟩ ⟨hs0, hsω.le⟩ hlt
      have hl := (topBid_spec h₂ hs0).1
      have e3 := (topBid_spec h₁ hs0).1.2 _ hl.1
      have hg : 0 < s - topBid H₂ s := sub_pos.2 (hl.pos h₂ hs0).2.1
      have e4 : F₁ s / F₂ s ≤ bestValue H₁ s / bestValue H₂ s := by
        rw [div_le_div_iff₀ hFs (bestValue_pos h₂ hs0)]
        have e5 := (mul_le_mul_of_nonneg_right c1 hg.le).trans e3
        have e6 := mul_le_mul_of_nonneg_right c2 hg.le
        have e7 : 0 ≤ F₁ s := (h₁.nonneg _ hl.1).trans (ha s hsm)
        calc F₁ s * bestValue H₂ s ≤ F₁ s * (F₂ s * (s - topBid H₂ s)) :=
              mul_le_mul_of_nonneg_left e6 e7
          _ = F₁ s * (s - topBid H₂ s) * F₂ s := by ring
          _ ≤ bestValue H₁ s * F₂ s := mul_le_mul_of_nonneg_right e5 hFs.le
      change F₁ x / F₂ x < F₁ s / F₂ s at e2
      linarith
    rw [hsx] at c1 c2
    have e1 : H₂ (topBid H₂ x) = F₂ x := le_antisymm c2 ((hb x hx).trans (h₂.mono hz))
    have e2 : H₂ (lowBid H₁ x) = F₂ x := le_antisymm ((h₂.mono hz).trans c2) (hb x hx)
    refine ⟨le_antisymm ?_ hz, le_antisymm (ha x hx) c1, e1⟩
    have e3 := (topBid_spec h₂ hx.1).1.2 _ (lowBid_spec h₁ hx.1).1.1
    rw [e1, e2] at e3
    linarith [le_of_mul_le_mul_left e3 hF2]

/-- The comparison: every best bid for a first unit of value `x` is lower than every best bid for a
second unit of value `x`. -/
theorem aggression_core (hR : ReverseHazardDominates ω F₁ F₂ f₁ f₂) {q : ℝ → ℝ → ℝ}
    (ha : ∀ x ∈ Set.Ioo 0 ω, H₁ (topBid H₂ x) ≤ F₁ x)
    (hb : ∀ x ∈ Set.Ioo 0 ω, F₂ x ≤ H₂ (lowBid H₁ x))
    (hc : ∀ x ∈ Set.Ioo 0 ω, lowBid H₁ x ≤ topBid H₂ x → topBid H₂ x ≤ topBid H₁ x →
      F₁ x ≤ H₁ (topBid H₂ x) ∧ H₂ (topBid H₂ x) ≤ F₂ x)
    (hd : lowBid H₁ ω ≤ lowBid H₂ ω → 1 ≤ H₁ (lowBid H₂ ω))
    (he : ∀ x ∈ Set.Ioo 0 ω, ∀ y ∈ Set.Ioo x ω, lowBid H₁ x ≤ topBid H₂ x →
      topBid H₂ y ≤ lowBid H₁ y → F₁ y - q x y ≤ H₁ (topBid H₂ y) ∧ H₂ (topBid H₂ y) ≤ F₂ y)
    (hq : ∀ x ∈ Set.Ioo 0 ω, Tendsto (fun y => q x y / (y - x)) (𝓝[>] x) (𝓝 0))
    {x : ℝ} (hx : x ∈ Set.Ioo 0 ω) : topBid H₂ x < lowBid H₁ x := by
  by_contra hz
  rw [not_lt] at hz
  have hw := fun {y : ℝ} (hy : y ∈ Set.Ioo 0 ω) (h : lowBid H₁ y ≤ topBid H₂ y) =>
    aggression_weak h₁ h₂ (reverseHazard_strictMonoOn hR) hR.top₁ hR.top₂ hR.pos₂ ha hb hc hd hy h
  obtain ⟨-, w1, w2⟩ := hw hx hz
  set p := topBid H₂ x with hp
  have hps := (topBid_spec h₂ hx.1).1
  have hpx : p < x := (hps.pos h₂ hx.1).2.1
  have hF1 := hR.pos₁ x ⟨hx.1, hx.2.le⟩
  have hF2 := hR.pos₂ x ⟨hx.1, hx.2.le⟩
  have hlim : Tendsto (topBid H₂) (𝓝[>] x) (𝓝 p) :=
    tendsto_right h₂ hx.1 fun y hy => (topBid_spec h₂ (hx.1.trans hy)).1
  -- `x` maximizes the payoff from the second unit at `p`
  have hpopt : ∀ b, 0 ≤ b → H₁ b * (x - b) ≤ H₁ p * (x - p) := by
    have h3 : p = lowBid H₁ x := (hw hx hz).1
    rw [h3]
    exact (lowBid_spec h₁ hx.1).1.2
  have hev : ∀ᶠ y in 𝓝[>] x, F₂ x * (((F₁ y - F₁ x) / (y - x) - q x y / (y - x)) *
      (x - topBid H₂ y)) ≤ F₁ x * ((F₂ y - F₂ x) / (y - x) * (y - topBid H₂ y)) := by
    filter_upwards [Ioo_mem_nhdsGT hx.2, hlim.eventually_lt_const hpx] with y hy hby
    have hy0 : 0 < y := hx.1.trans hy.1
    have hyx : 0 < y - x := sub_pos.2 hy.1
    have hyl : topBid H₂ y ≤ lowBid H₁ y := by
      rcases le_total (topBid H₂ y) (lowBid H₁ y) with h | h
      · exact h
      · exact (hw ⟨hy0, hy.2⟩ h).1.le
    obtain ⟨c1, c2⟩ := he x hx y hy hz hyl
    have hby0 := (topBid_spec h₂ hy0).1
    have e1 := hby0.2 p hps.1
    have e2 := hpopt _ hby0.1
    rw [w2] at e1
    rw [w1] at e2
    set b := topBid H₂ y with hb'
    have e3 : F₂ x * (b - p) ≤ (F₂ y - F₂ x) * (y - b) := by
      have := mul_le_mul_of_nonneg_right c2 (by linarith : 0 ≤ y - b)
      linarith
    have e4 : (F₁ y - F₁ x - q x y) * (x - b) ≤ F₁ x * (b - p) := by
      have := mul_le_mul_of_nonneg_right c1 (by linarith : 0 ≤ x - b)
      linarith
    have e5 := mul_le_mul_of_nonneg_left e3 hF1.le
    have e6 := mul_le_mul_of_nonneg_left e4 hF2.le
    rw [← sub_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_div_assoc, ← mul_div_assoc,
      div_le_div_iff_of_pos_right hyx]
    linarith
  have hs₁ : Tendsto (fun y => (F₁ y - F₁ x) / (y - x)) (𝓝[>] x) (𝓝 (f₁ x)) := by
    have := (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.2 le_rfl)).1
      ((hR.deriv₁ x hx).hasDerivWithinAt (s := Set.Ioi x))
    exact this.congr fun y => slope_def_field _ _ _
  have hs₂ : Tendsto (fun y => (F₂ y - F₂ x) / (y - x)) (𝓝[>] x) (𝓝 (f₂ x)) := by
    have := (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.2 le_rfl)).1
      ((hR.deriv₂ x hx).hasDerivWithinAt (s := Set.Ioi x))
    exact this.congr fun y => slope_def_field _ _ _
  have hid : Tendsto (fun y : ℝ => y) (𝓝[>] x) (𝓝 x) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h3 := le_of_tendsto_of_tendsto
    (((hs₁.sub (hq x hx)).mul (tendsto_const_nhds.sub hlim)).const_mul (F₂ x))
    ((hs₂.mul (hid.sub hlim)).const_mul (F₁ x)) hev
  have h4 := hR.dom x hx
  rw [div_lt_div_iff₀ hF2 hF1] at h4
  have h5 := mul_lt_mul_of_pos_right h4 (sub_pos.2 hpx)
  rw [sub_zero] at h3
  linarith

/-! ### Random values and bids -/

omit h₁ h₂

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The distribution function of nonnegative bids without mass points, if low bids have positive
probability. -/
theorem isBidCDF_of_noAtoms {b : Ω → ℝ} (hb : Measurable b) (h0 : ∀ w, 0 ≤ b w)
    (hatom : ∀ z, P {w | b w = z} = 0) (hpos : ∀ z > 0, 0 < P.real {w | b w ≤ z}) :
    IsBidCDF fun z => P.real {w | b w ≤ z} where
  cont := continuous_cdf hb hatom
  mono := fun _ _ h => measureReal_mono fun _ hx => le_trans hx h
  zero := (measureReal_eq_zero_iff).2
    (measure_mono_null (fun w (hw : b w ≤ 0) => le_antisymm hw (h0 w)) (hatom 0))
  pos := hpos
  le_one := fun _ => measureReal_le_one

/-- The comparison for random values `X₁`, `X₂` and random bids `b₁`, `b₂` with the distribution
functions `F₁`, `F₂`, `H₁`, `H₂`, in terms of inequalities between the bids. -/
theorem aggression_of_bids {X₁ X₂ b₁ b₂ : Ω → ℝ} (h₁ : IsBidCDF H₁) (h₂ : IsBidCDF H₂)
    (hF₁ : ∀ x, F₁ x = P.real {w | X₁ w ≤ x}) (hF₂ : ∀ x, F₂ x = P.real {w | X₂ w ≤ x})
    (hH₁ : ∀ x, H₁ x = P.real {w | b₁ w ≤ x}) (hH₂ : ∀ x, H₂ x = P.real {w | b₂ w ≤ x})
    (hX₁ : ∀ z, ∀ᵐ w ∂P, X₁ w ≠ z) (hX₂ : ∀ z, ∀ᵐ w ∂P, X₂ w ≠ z)
    (hb₁ : ∀ z, ∀ᵐ w ∂P, b₁ w ≠ z) (hb₂ : ∀ z, ∀ᵐ w ∂P, b₂ w ≠ z)
    (hR : ReverseHazardDominates ω F₁ F₂ f₁ f₂) {q : ℝ → ℝ → ℝ}
    (ha : ∀ x ∈ Set.Ioo 0 ω, ∀ᵐ w ∂P, x < X₁ w → topBid H₂ x ≤ b₁ w)
    (hb : ∀ x ∈ Set.Ioo 0 ω, ∀ᵐ w ∂P, X₂ w < x → b₂ w ≤ lowBid H₁ x)
    (hc₁ : ∀ x ∈ Set.Ioo 0 ω, lowBid H₁ x ≤ topBid H₂ x →
      ∀ᵐ w ∂P, X₁ w < x → b₁ w ≤ topBid H₂ x)
    (hc₂ : ∀ x ∈ Set.Ioo 0 ω, topBid H₂ x ≤ topBid H₁ x →
      ∀ᵐ w ∂P, x < X₂ w → topBid H₂ x ≤ b₂ w)
    (hd : lowBid H₁ ω ≤ lowBid H₂ ω → ∀ᵐ w ∂P, b₁ w ≤ lowBid H₂ ω)
    (he : ∀ x ∈ Set.Ioo 0 ω, ∀ y ∈ Set.Ioo x ω, lowBid H₁ x ≤ topBid H₂ x →
      topBid H₂ y ≤ lowBid H₁ y → F₁ y - q x y ≤ H₁ (topBid H₂ y))
    (hq : ∀ x ∈ Set.Ioo 0 ω, Tendsto (fun y => q x y / (y - x)) (𝓝[>] x) (𝓝 0))
    {x : ℝ} (hx : x ∈ Set.Ioo 0 ω) : topBid H₂ x < lowBid H₁ x := by
  have hmono : ∀ A B : Ω → Prop, (∀ᵐ w ∂P, A w → B w) → P.real {w | A w} ≤ P.real {w | B w} :=
    fun A B h => ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)
  have k2 : ∀ x ∈ Set.Ioo 0 ω, topBid H₂ x ≤ topBid H₁ x → H₂ (topBid H₂ x) ≤ F₂ x :=
    fun x hx hz => by
      rw [hH₂, hF₂]
      refine hmono _ _ ?_
      filter_upwards [hc₂ x hx hz, hb₂ (topBid H₂ x)] with w h3 h4 h5
      exact not_lt.1 fun h6 => h4 (le_antisymm h5 (h3 h6))
  refine aggression_core h₁ h₂ hR (fun x hx => ?_) (fun x hx => ?_) (fun x hx hz hz' => ⟨?_, ?_⟩)
    (fun hz => ?_) (fun x hx y hy hz hz' => ⟨he x hx y hy hz hz', ?_⟩) hq hx
  · rw [hH₁, hF₁]
    refine hmono _ _ ?_
    filter_upwards [ha x hx, hb₁ (topBid H₂ x)] with w h3 h4 h5
    exact not_lt.1 fun h6 => h4 (le_antisymm h5 (h3 h6))
  · rw [hH₂, hF₂]
    refine hmono _ _ ?_
    filter_upwards [hb x hx, hX₂ x] with w h3 h4 h5
    exact h3 (lt_of_le_of_ne h5 h4)
  · rw [hH₁, hF₁]
    refine hmono _ _ ?_
    filter_upwards [hc₁ x hx hz, hX₁ x] with w h3 h4 h5
    exact h3 (lt_of_le_of_ne h5 h4)
  · exact k2 x hx hz'
  · rw [hH₁, ← probReal_univ (μ := P)]
    refine hmono (fun _ => True) _ ?_
    filter_upwards [hd hz] with w h3 _ using h3
  · have hy' : y ∈ Set.Ioo 0 ω := ⟨hx.1.trans hy.1, hy.2⟩
    exact k2 y hy' (hz'.trans (lowBid_le_topBid h₁ hy'.1))

/-- **p. 198** (Krishna): suppose that `F_1` dominates `F_2` in terms of the reverse hazard rate and
that the bids for the two units are optimal if the constraint `b_1 ≥ b_2` is neglected. Then for
every `x ∈ (0, ω)` the bid for a second unit of value `x` is higher than the bid for a first unit of
value `x`: `β_2(x) > β_1(x)`. Here `b₁ w`, `b₂ w` are the bids of a type `w` with the values `X₁ w`,
`X₂ w`, and `H₁`, `H₂` are the distribution functions of these bids, without mass points. The book
applies Proposition 4.4 to the differential equations (13.8), (13.9). -/
theorem claim_13_second_unit_aggressive {X₁ X₂ b₁ b₂ : Ω → ℝ} (hb₁ : Measurable b₁)
    (hb₂ : Measurable b₂) (hF₁ : ∀ x, F₁ x = P.real {w | X₁ w ≤ x})
    (hF₂ : ∀ x, F₂ x = P.real {w | X₂ w ≤ x})
    (hX₁ : ∀ z, P {w | X₁ w = z} = 0) (hX₂ : ∀ z, P {w | X₂ w = z} = 0)
    (hX : ∀ w, X₁ w ∈ Set.Icc 0 ω ∧ X₂ w ∈ Set.Icc 0 ω)
    (ha₁ : ∀ z, P {w | b₁ w = z} = 0) (ha₂ : ∀ z, P {w | b₂ w = z} = 0)
    (hp₁ : ∀ z > 0, 0 < P.real {w | b₁ w ≤ z}) (hp₂ : ∀ z > 0, 0 < P.real {w | b₂ w ≤ z})
    (hR : ReverseHazardDominates ω F₁ F₂ f₁ f₂)
    (hopt₁ : ∀ w, IsBestBid (fun z => P.real {w | b₂ w ≤ z}) (X₁ w) (b₁ w))
    (hopt₂ : ∀ w, IsBestBid (fun z => P.real {w | b₁ w ≤ z}) (X₂ w) (b₂ w))
    {x β₁ β₂ : ℝ} (hx : x ∈ Set.Ioo 0 ω)
    (hβ₁ : IsBestBid (fun z => P.real {w | b₂ w ≤ z}) x β₁)
    (hβ₂ : IsBestBid (fun z => P.real {w | b₁ w ≤ z}) x β₂) : β₁ < β₂ := by
  have h₁ := isBidCDF_of_noAtoms (P := P) hb₁ (fun w => (hopt₁ w).1) ha₁ hp₁
  have h₂ := isBidCDF_of_noAtoms (P := P) hb₂ (fun w => (hopt₂ w).1) ha₂ hp₂
  have hω : 0 < ω := hx.1.trans hx.2
  have hae : ∀ {f : Ω → ℝ}, (∀ z, P {w | f w = z} = 0) → ∀ z, ∀ᵐ w ∂P, f w ≠ z := fun h z =>
    measure_eq_zero_iff_ae_notMem.1 (h z)
  have p₁ : ∀ᵐ w ∂P, 0 < X₁ w := (hae hX₁ 0).mono fun w h => lt_of_le_of_ne (hX w).1.1 h.symm
  have p₂ : ∀ᵐ w ∂P, 0 < X₂ w := (hae hX₂ 0).mono fun w h => lt_of_le_of_ne (hX w).2.1 h.symm
  have h3 : topBid (fun z => P.real {w | b₂ w ≤ z}) x <
      lowBid (fun z => P.real {w | b₁ w ≤ z}) x := by
    refine aggression_of_bids (q := fun _ _ => 0) h₁ h₂ hF₁ hF₂ (fun _ => rfl) (fun _ => rfl)
      (hae hX₁) (hae hX₂) (hae ha₁) (hae ha₂) hR (fun x hx => ?_) (fun x hx => ?_)
      (fun x hx _ => ?_) (fun x hx hz => ?_) (fun _ => ?_) (fun x hx y hy _ _ => ?_)
      (fun x _ => by simp) hx
    · exact ae_of_all _ fun w hw => (topBid_spec h₂ hx.1).1.mono h₂ (hopt₁ w) hx.1 hw
    · filter_upwards [p₂] with w hw0 hw
      exact (hopt₂ w).mono h₁ (lowBid_spec h₁ hx.1).1 hw0 hw
    · filter_upwards [p₁] with w hw0 hw
      exact (hopt₁ w).mono h₂ (topBid_spec h₂ hx.1).1 hw0 hw
    · exact ae_of_all _ fun w hw =>
        hz.trans ((topBid_spec h₁ hx.1).1.mono h₁ (hopt₂ w) hx.1 hw)
    · filter_upwards [p₁, hae hX₁ ω] with w hw0 hw
      exact (hopt₁ w).mono h₂ (lowBid_spec h₂ hω).1 hw0 (lt_of_le_of_ne (hX w).1.2 hw)
    · rw [sub_zero, hF₁]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [p₁, hae hX₁ y] with w hw0 hw (hw' : X₁ w ≤ y)
      exact (hopt₁ w).mono h₂ (topBid_spec h₂ (hx.1.trans hy.1)).1 hw0 (lt_of_le_of_ne hw' hw)
  exact ((topBid_spec h₂ hx.1).2 _ hβ₁).trans_lt (h3.trans_le ((lowBid_spec h₁ hx.1).2 _ hβ₂))

/-! ### The multiuse model -/

/-- **p. 199** (Krishna): "it is routine to verify that `F_1` dominates `F_2` in terms of the
reverse hazard rate" in the multiuse model, where `F_1 = F²` and `F_2 = 1 - (1 - F)²` are the
distribution functions of the higher and of the lower of two independent draws from a distribution
`F` on `[0, ω]` with a positive density `f`. -/
theorem claim_13_multiuse_reverse_hazard {F f : ℝ → ℝ}
    (hF : ∀ x ∈ Set.Ioo 0 ω, HasDerivAt F (f x) x) (hf : ∀ x ∈ Set.Ioo 0 ω, 0 < f x)
    (hcont : ContinuousWithinAt F (Set.Iic ω) ω) (hpos : ∀ x ∈ Set.Ioc 0 ω, 0 < F x)
    (hle : ∀ x, F x ≤ 1) (htop : F ω = 1) :
    ReverseHazardDominates ω (fun x => F x ^ 2) (fun x => 1 - (1 - F x) ^ 2)
      (fun x => 2 * F x * f x) (fun x => 2 * (1 - F x) * f x) where
  deriv₁ := fun x hx => ((hF x hx).pow 2).congr_deriv (by push_cast; ring)
  deriv₂ := fun x hx => ((((hF x hx).const_sub 1).pow 2).const_sub 1).congr_deriv
    (by push_cast; ring)
  cont₁ := hcont.pow 2
  cont₂ := continuousWithinAt_const.sub ((continuousWithinAt_const.sub hcont).pow 2)
  pos₁ := fun x hx => pow_pos (hpos x hx) 2
  pos₂ := fun x hx => by nlinarith [hpos x hx, hle x]
  top₁ := by simp [htop]
  top₂ := by simp [htop]
  dom := fun x hx => by
    have h1 := hpos x ⟨hx.1, hx.2.le⟩
    have h2 := hle x
    have h3 := hf x hx
    have h4 : 0 < 1 - (1 - F x) ^ 2 := by nlinarith
    rw [div_lt_div_iff₀ h4 (pow_pos h1 2)]
    have h5 : 0 < f x * F x ^ 2 := mul_pos h3 (pow_pos h1 2)
    nlinarith

/-- An instance: two independent draws from the uniform distribution on `[0, 1]`. -/
theorem multiuse_reverse_hazard_uniform :
    ReverseHazardDominates 1 (fun x => min x 1 ^ 2) (fun x => 1 - (1 - min x 1) ^ 2)
      (fun x => 2 * min x 1 * 1) (fun x => 2 * (1 - min x 1) * 1) :=
  claim_13_multiuse_reverse_hazard (F := fun x => min x 1) (f := fun _ => 1)
    (fun x hx => (hasDerivAt_id x).congr_of_eventuallyEq (by
      filter_upwards [gt_mem_nhds hx.2] with y hy using min_eq_left (le_of_lt hy)))
    (fun _ _ => one_pos) (by fun_prop) (fun x hx => lt_min hx.1 one_pos)
    (fun x => min_le_right _ _) (min_self _)

/-- **p. 199** (Krishna): in the multiuse model with `X_1 = max {Z_1, Z_2}` and
`X_2 = min {Z_1, Z_2}`, for independent draws `Z_1`, `Z_2` from the distribution function `F`, the
distribution functions are `F_1 = F²` and `F_2 = 1 - (1 - F)²`. -/
theorem claim_13_multiuse_marginals (Q : Measure ℝ) [IsProbabilityMeasure Q] (x : ℝ) :
    (Measure.pi fun _ : Fin 2 => Q).real {z | max (z 0) (z 1) ≤ x} = Q.real (Set.Iic x) ^ 2 ∧
      (Measure.pi fun _ : Fin 2 => Q).real {z | min (z 0) (z 1) ≤ x} =
        1 - (1 - Q.real (Set.Iic x)) ^ 2 := by
  have h1 : {z : Fin 2 → ℝ | max (z 0) (z 1) ≤ x} = Set.univ.pi fun _ => Set.Iic x := by
    ext z
    simp only [Set.mem_univ_pi, Fin.forall_fin_two]
    exact max_le_iff (a := z 0) (b := z 1) (c := x)
  have h2 : {z : Fin 2 → ℝ | min (z 0) (z 1) ≤ x} = (Set.univ.pi fun _ => Set.Ioi x)ᶜ := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_univ_pi, Fin.forall_fin_two]
    refine (min_le_iff (a := z 0) (b := z 1) (c := x)).trans ?_
    change _ ↔ ¬ (x < z 0 ∧ x < z 1)
    rw [not_and_or, not_lt, not_lt]
  have h3 : Q.real (Set.Ioi x) = 1 - Q.real (Set.Iic x) := by
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  constructor
  · rw [h1, measureReal_def, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul, sq]
    rfl
  · rw [h2, probReal_compl_eq_one_sub (MeasurableSet.univ_pi fun _ => measurableSet_Ioi),
      measureReal_def, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul, ← h3, sq]
    rfl

end Krishna.MultiunitPrivate
