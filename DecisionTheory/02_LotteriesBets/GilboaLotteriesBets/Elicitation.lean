/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaLotteriesBets.Lotteries

/-!
# Elicitation of the utility function

Gilboa, Section 9.4, pp. 124-126. A utility for a relation that satisfies V1-V3 can be normalised
at two outcomes. Comparisons of one sure outcome with lotteries on at most two outcomes then
determine it completely, and with it the ranking of all lotteries.
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty Convexity

variable {X : Type*} {r : SimpleLottery X → SimpleLottery X → Prop}

/-- Expected utility of a lottery with two outcomes. -/
theorem elicitation_two_outcomes (u : X → ℝ) (a : Weight) (x y : X) :
    ExpectedUtility u (Mix a (PureLottery x) (PureLottery y)) =
      a.val * u x + (1 - a.val) * u y := by
  rw [expectedUtility_affine, expectedUtility_pure, expectedUtility_pure]

/-- **Normalisation** (Gilboa, pp. 124-125). Under V1-V3, if `g` is strictly better than `b`, there
is exactly one representing utility with value zero at `b` and one at `g`. -/
theorem claim_9_4_normalised (h : VNMAxioms r) {g b : X}
    (hgb : Strict r (PureLottery g) (PureLottery b)) :
    ∃! u : X → ℝ, Represents (ExpectedUtility u) r ∧ u b = 0 ∧ u g = 1 := by
  obtain ⟨u, hu⟩ := proposition_5_3.mp (vnmAxioms_iff_mixtureAxioms.mp h)
  have h1 : u b < u g := by
    have h2 := hgb.2
    rw [hu, expectedUtility_pure, expectedUtility_pure] at h2
    exact not_le.mp h2
  have h2 : 0 < u g - u b := sub_pos.mpr h1
  refine ⟨fun x => (u g - u b)⁻¹ * u x + -((u g - u b)⁻¹ * u b),
    ⟨(theorem_3_unique hu _).mpr ⟨_, inv_pos.mpr h2, _, fun _ => rfl⟩, add_neg_cancel _, ?_⟩, ?_⟩
  · change (u g - u b)⁻¹ * u g + -((u g - u b)⁻¹ * u b) = 1
    rw [← sub_eq_add_neg, ← mul_sub, inv_mul_cancel₀ h2.ne']
  · rintro v ⟨hv, hb, hg⟩
    obtain ⟨A, _, B, hAB⟩ := (theorem_3_unique hu v).mp hv
    have h3 : A * u b + B = 0 := (hAB b).symm.trans hb
    have h4 : A * u g + B = 1 := (hAB g).symm.trans hg
    have h5 : A = (u g - u b)⁻¹ := eq_inv_of_mul_eq_one_left (by linarith)
    funext x
    rw [hAB x, ← h5]
    linarith

/-- **Reading off a utility value** (Gilboa, pp. 124-125). With `u b = 0` and `u g = 1`, an outcome
that is indifferent to a gamble with probability `p` of `g` and `1 - p` of `b` has utility `p`. -/
theorem claim_9_4_elicit_between {u : X → ℝ} (hu : Represents (ExpectedUtility u) r) {g b x : X}
    (hb : u b = 0) (hg : u g = 1) (p : Weight)
    (hx : Indifferent r (PureLottery x) (Mix p (PureLottery g) (PureLottery b))) :
    u x = p.val := by
  have h1 := le_antisymm ((hu _ _).mp hx.2) ((hu _ _).mp hx.1)
  rw [elicitation_two_outcomes, expectedUtility_pure, hb, hg] at h1
  linarith

/-- **The dollar example** (Gilboa, p. 125). If `$500` for sure is indifferent to `$1000` with
probability `.6` and `$0` otherwise, and `u($0) = 0`, `u($1000) = 1`, then `u($500) = .6`. -/
theorem claim_9_4_dollar_example {r : SimpleLottery ℝ → SimpleLottery ℝ → Prop} {u : ℝ → ℝ}
    (hu : Represents (ExpectedUtility u) r) (h0 : u 0 = 0) (h1 : u 1000 = 1)
    (hx : Indifferent r (PureLottery 500)
      (Mix ⟨0.6, by norm_num, by norm_num⟩ (PureLottery 1000) (PureLottery 0))) :
    u 500 = 0.6 :=
  claim_9_4_elicit_between hu h0 h1 _ hx

/-- **Outcomes better than the upper anchor** (Gilboa, p. 125, "continuing in this way"). If `g` is
indifferent to `x` with probability `p` and `b` otherwise, the utility of `x` is `1 / p`. -/
theorem claim_9_4_elicit_above {u : X → ℝ} (hu : Represents (ExpectedUtility u) r) {g b x : X}
    (hb : u b = 0) (hg : u g = 1) (p : Weight)
    (hx : Indifferent r (PureLottery g) (Mix p (PureLottery x) (PureLottery b))) :
    u x = 1 / p.val := by
  have h1 := le_antisymm ((hu _ _).mp hx.2) ((hu _ _).mp hx.1)
  rw [elicitation_two_outcomes, expectedUtility_pure, hb, hg, mul_zero, add_zero] at h1
  exact eq_one_div_of_mul_eq_one_right h1.symm

/-- **Outcomes worse than the lower anchor** (Gilboa, p. 125, "continuing in this way"). If `b` is
indifferent to `g` with probability `p` and `x` otherwise, the utility of `x` is `-p / (1 - p)`. -/
theorem claim_9_4_elicit_below {u : X → ℝ} (hu : Represents (ExpectedUtility u) r) {g b x : X}
    (hb : u b = 0) (hg : u g = 1) (p : Weight)
    (hx : Indifferent r (PureLottery b) (Mix p (PureLottery g) (PureLottery x))) :
    u x = -p.val / (1 - p.val) := by
  have h1 := le_antisymm ((hu _ _).mp hx.2) ((hu _ _).mp hx.1)
  rw [elicitation_two_outcomes, expectedUtility_pure, hb, hg] at h1
  have h2 : 1 - p.val ≠ 0 := by
    intro h2
    rw [h2] at h1
    linarith
  rw [eq_div_iff h2]
  linarith

/-- Two relations agree on every comparison between a sure outcome and a lottery with at most two
outcomes. -/
def AgreeOnBinary (r s : SimpleLottery X → SimpleLottery X → Prop) : Prop :=
  ∀ (a : Weight) (x y z : X),
    (r (Mix a (PureLottery x) (PureLottery y)) (PureLottery z) ↔
      s (Mix a (PureLottery x) (PureLottery y)) (PureLottery z)) ∧
    (r (PureLottery z) (Mix a (PureLottery x) (PureLottery y)) ↔
      s (PureLottery z) (Mix a (PureLottery x) (PureLottery y)))

/-- Three outcomes are placed in the same proportion by two utilities that agree on binary
comparisons. -/
theorem elicitation_segment {s : SimpleLottery X → SimpleLottery X → Prop} {u v : X → ℝ}
    (hu : Represents (ExpectedUtility u) r) (hv : Represents (ExpectedUtility v) s)
    (h : AgreeOnBinary r s) {l m g : X} (hl : u l ≤ u m) (hg : u m ≤ u g) (hlt : u l < u g) :
    (v m - v l) * (u g - u l) = (u m - u l) * (v g - v l) := by
  have hd := sub_pos.mpr hlt
  let a : Weight := ⟨(u m - u l) / (u g - u l),
    div_nonneg (sub_nonneg.mpr hl) hd.le, (div_le_one hd).mpr (by linarith)⟩
  have hw : a.val * (u g - u l) = u m - u l := div_mul_cancel₀ _ hd.ne'
  have he : a.val * u g + (1 - a.val) * u l = u m := by linarith
  have h1 : r (Mix a (PureLottery g) (PureLottery l)) (PureLottery m) := by
    rw [hu, elicitation_two_outcomes, expectedUtility_pure, he]
  have h2 : r (PureLottery m) (Mix a (PureLottery g) (PureLottery l)) := by
    rw [hu, elicitation_two_outcomes, expectedUtility_pure, he]
  have h3 := (hv _ _).mp ((h a g l m).1.mp h1)
  have h4 := (hv _ _).mp ((h a g l m).2.mp h2)
  rw [elicitation_two_outcomes, expectedUtility_pure] at h3 h4
  have h5 : v m - v l = a.val * (v g - v l) := by linarith
  rw [h5, ← hw]
  ring

/-- **Simple questions are enough** (Gilboa, p. 125). Two relations that satisfy V1-V3 and agree on
all comparisons of one sure outcome with a lottery on at most two outcomes agree on all
lotteries. -/
theorem claim_9_4_binary_comparisons_determine {s : SimpleLottery X → SimpleLottery X → Prop}
    (hr : VNMAxioms r) (hs : VNMAxioms s) (h : AgreeOnBinary r s) (P Q : SimpleLottery X) :
    r P Q ↔ s P Q := by
  obtain ⟨u, hu⟩ := proposition_5_3.mp (vnmAxioms_iff_mixtureAxioms.mp hr)
  obtain ⟨v, hv⟩ := proposition_5_3.mp (vnmAxioms_iff_mixtureAxioms.mp hs)
  have hpure (x y : X) : u y ≤ u x ↔ v y ≤ v x := by
    have h1 := (h 1 x x y).1
    rw [mix_one, hu, hv] at h1
    simpa only [expectedUtility_pure] using h1
  suffices hAB : ∃ A > 0, ∃ B : ℝ, ∀ x, v x = A * u x + B by
    exact ((theorem_3_unique hu v).mpr hAB P Q).trans (hv P Q).symm
  by_cases hex : ∃ l g, u l < u g
  · obtain ⟨l, g, hlg⟩ := hex
    have hd := sub_pos.mpr hlg
    have hvlt : v l < v g := lt_of_not_ge fun e => hlg.not_ge ((hpure l g).mpr e)
    have hA : (v g - v l) / (u g - u l) * (u g - u l) = v g - v l := div_mul_cancel₀ _ hd.ne'
    refine ⟨(v g - v l) / (u g - u l), div_pos (sub_pos.mpr hvlt) hd,
      v l - (v g - v l) / (u g - u l) * u l, fun x => ?_⟩
    have cross : (v x - v l) * (u g - u l) = (u x - u l) * (v g - v l) := by
      by_cases hb : u x < u l
      · have he := elicitation_segment hu hv h hb.le hlg.le (hb.trans hlg)
        linarith only [he]
      · by_cases ht : u g < u x
        · have he := elicitation_segment hu hv h hlg.le ht.le (hlg.trans ht)
          linarith only [he]
        · exact elicitation_segment hu hv h (le_of_not_gt hb) (le_of_not_gt ht) hlg
    rw [← hA] at cross
    apply (mul_left_inj' hd.ne').mp
    linarith only [cross]
  · obtain ⟨z, _⟩ := P.support_weights_nonempty
    have hall (x y : X) : u x ≤ u y := le_of_not_gt fun h => hex ⟨_, _, h⟩
    refine ⟨1, one_pos, v z - u z, fun x => ?_⟩
    have h1 := le_antisymm (hall x z) (hall z x)
    have h2 := le_antisymm ((hpure z x).mp (hall x z)) ((hpure x z).mp (hall z x))
    linarith

end Gilboa.LotteriesBets
