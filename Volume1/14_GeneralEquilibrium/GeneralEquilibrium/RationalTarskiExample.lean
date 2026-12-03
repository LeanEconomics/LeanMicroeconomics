/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.Appendix8
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IsLUB

/-!
# Tarski's theorem fails on the rational unit interval

Kreps I, Appendix 8, p. 540. Rational sequences starting at zero and one bracket `π/4`.
The literal step map moves to the next sequence point on the same side of the cut.
It is monotone and has no fixed point. Averaging this map with the identity makes it
strictly increasing without introducing a fixed point.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology

/-- The two rational bracketing sequences specified in the source. -/
structure RationalBracketing (a : ℝ) where
  /-- Increasing rational approximants. -/
  lower : ℕ → ℚ
  /-- Decreasing rational approximants. -/
  upper : ℕ → ℚ
  /-- The lower sequence starts at zero. -/
  lower_zero : lower 0 = 0
  /-- The upper sequence starts at one. -/
  upper_zero : upper 0 = 1
  /-- The lower sequence is strictly increasing. -/
  lower_strictMono : StrictMono lower
  /-- The upper sequence is strictly decreasing. -/
  upper_strictAnti : StrictAnti upper
  /-- Every lower approximant remains below the cut. -/
  lower_lt : ∀ n, (lower n : ℝ) < a
  /-- Every upper approximant remains above the cut. -/
  lt_upper : ∀ n, a < (upper n : ℝ)
  /-- The lower sequence converges to the cut. -/
  lower_tendsto : Tendsto (fun n => (lower n : ℝ)) atTop (𝓝 a)
  /-- The upper sequence converges to the cut. -/
  upper_tendsto : Tendsto (fun n => (upper n : ℝ)) atTop (𝓝 a)

/-- Density of the rationals supplies the source's sequences with their exact initial values. -/
theorem rationalBracketing_exists {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Nonempty (RationalBracketing a) := by
  have hm : Monotone ((↑) : ℚ → ℝ) := fun _ _ h => Rat.cast_le.mpr h
  obtain ⟨l, hl, hla, hllim⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto_of_lt hm ha0
  obtain ⟨u, hu, hau, hulim⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto_of_lt hm ha1
  let low : ℕ → ℚ := fun n => Nat.casesOn n 0 l
  let up : ℕ → ℚ := fun n => Nat.casesOn n 1 u
  refine ⟨⟨low, up, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    cases n with
    | zero => exact_mod_cast (hla 0).1
    | succ n => exact hl (Nat.lt_succ_self n)
  · apply strictAnti_nat_of_succ_lt
    intro n
    cases n with
    | zero => exact_mod_cast (hau 0).2
    | succ n => exact hu (Nat.lt_succ_self n)
  · intro n
    cases n with
    | zero => simpa [low] using ha0
    | succ n => exact (hla n).2
  · intro n
    cases n with
    | zero => simpa [up] using ha1
    | succ n => exact (hau n).1
  · apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [low, Function.comp_def] using hllim
  · apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [up, Function.comp_def] using hulim

/-- Rational numbers in the closed unit interval. -/
abbrev RationalUnitInterval := Set.Icc (0 : ℚ) 1

/-- Both bracketing sequences stay in the rational unit interval. -/
theorem RationalBracketing.mem_interval {a : ℝ} (b : RationalBracketing a) (n : ℕ) :
    b.lower n ∈ Set.Icc (0 : ℚ) 1 ∧ b.upper n ∈ Set.Icc (0 : ℚ) 1 := by
  have hl0 : 0 ≤ b.lower n := by
    simpa only [b.lower_zero] using b.lower_strictMono.monotone (Nat.zero_le n)
  have hu1 : b.upper n ≤ 1 := by
    simpa only [b.upper_zero] using b.upper_strictAnti.antitone (Nat.zero_le n)
  have hcross : b.lower n < b.upper n := by exact_mod_cast (b.lower_lt n).trans (b.lt_upper n)
  exact ⟨⟨hl0, hcross.le.trans hu1⟩, ⟨hl0.trans hcross.le, hu1⟩⟩

/-- Every rational below the cut is overtaken by a lower approximant. -/
theorem RationalBracketing.exists_lower_above {a : ℝ} (b : RationalBracketing a)
    (q : ℚ) (hq : (q : ℝ) < a) : ∃ n, q < b.lower n := by
  obtain ⟨n, hn⟩ := (b.lower_tendsto.eventually (eventually_gt_nhds hq)).exists
  exact ⟨n, Rat.cast_lt.mp hn⟩

/-- Every rational above the cut is passed by an upper approximant. -/
theorem RationalBracketing.exists_upper_below {a : ℝ} (b : RationalBracketing a)
    (q : ℚ) (hq : a < (q : ℝ)) : ∃ n, b.upper n < q := by
  obtain ⟨n, hn⟩ := (b.upper_tendsto.eventually (eventually_lt_nhds hq)).exists
  exact ⟨n, Rat.cast_lt.mp hn⟩

/-- The next point of the lower sequence, exactly as specified on p. 540. -/
noncomputable def RationalBracketing.nextLower {a : ℝ} (b : RationalBracketing a)
    (q : ℚ) (hq : (q : ℝ) < a) : ℚ := b.lower (Nat.find (b.exists_lower_above q hq))

/-- The next point of the upper sequence, exactly as specified on p. 540. -/
noncomputable def RationalBracketing.nextUpper {a : ℝ} (b : RationalBracketing a)
    (q : ℚ) (hq : a < (q : ℝ)) : ℚ := b.upper (Nat.find (b.exists_upper_below q hq))

/-- The lower step moves strictly to the right. -/
theorem RationalBracketing.lt_nextLower {a : ℝ} (b : RationalBracketing a)
    (q : ℚ) (hq : (q : ℝ) < a) : q < b.nextLower q hq :=
  Nat.find_spec (b.exists_lower_above q hq)

/-- The upper step moves strictly to the left. -/
theorem RationalBracketing.nextUpper_lt {a : ℝ} (b : RationalBracketing a)
    (q : ℚ) (hq : a < (q : ℝ)) : b.nextUpper q hq < q :=
  Nat.find_spec (b.exists_upper_below q hq)

/-- The least crossing index yields exactly the source's lower bracketing interval. -/
theorem RationalBracketing.nextLower_bracket {a : ℝ} (b : RationalBracketing a)
    (q : RationalUnitInterval) (hq : (q : ℚ) < a) :
    ∃ n, b.lower n ≤ q ∧ (q : ℚ) < b.lower (n + 1) ∧
      b.nextLower q hq = b.lower (n + 1) := by
  have hs := Nat.find_spec (b.exists_lower_above q hq)
  cases hi : Nat.find (b.exists_lower_above q hq) with
  | zero =>
    rw [hi, b.lower_zero] at hs
    exact (not_lt_of_ge q.property.1 hs).elim
  | succ n =>
    have hn : n < Nat.find (b.exists_lower_above q hq) := by rw [hi]; omega
    exact ⟨n, le_of_not_gt (Nat.find_min _ hn), hi ▸ hs, by simp only [nextLower, hi]⟩

/-- The least crossing index yields exactly the source's upper bracketing interval. -/
theorem RationalBracketing.nextUpper_bracket {a : ℝ} (b : RationalBracketing a)
    (q : RationalUnitInterval) (hq : a < (q : ℚ)) :
    ∃ n, (q : ℚ) ≤ b.upper n ∧ b.upper (n + 1) < q ∧
      b.nextUpper q hq = b.upper (n + 1) := by
  have hs := Nat.find_spec (b.exists_upper_below q hq)
  cases hi : Nat.find (b.exists_upper_below q hq) with
  | zero =>
    rw [hi, b.upper_zero] at hs
    exact (not_lt_of_ge q.property.2 hs).elim
  | succ n =>
    have hn : n < Nat.find (b.exists_upper_below q hq) := by rw [hi]; omega
    exact ⟨n, le_of_not_gt (Nat.find_min _ hn), hi ▸ hs, by simp only [nextUpper, hi]⟩

/-- An irrational cut cannot equal a rational input, so every nonlower input is above it. -/
theorem irrational_above_of_not_below {a : ℝ} (ha : Irrational a) (q : ℚ)
    (hq : ¬ (q : ℝ) < a) : a < (q : ℝ) :=
  lt_of_le_of_ne (le_of_not_gt hq) (fun he => ha ⟨q, he.symm⟩)

/-- The book's literal monotone step map on the rational unit interval. -/
noncomputable def irrationalStep {a : ℝ} (ha : Irrational a) (b : RationalBracketing a)
    (q : RationalUnitInterval) : RationalUnitInterval := by
  classical
  exact if hq : (q : ℚ) < a then
    ⟨b.nextLower q hq, (b.mem_interval _).1⟩
  else
    ⟨b.nextUpper q (irrational_above_of_not_below ha q hq), (b.mem_interval _).2⟩

/-- Larger inputs have weakly larger least lower crossing indices. -/
theorem RationalBracketing.nextLower_mono {a : ℝ} (b : RationalBracketing a)
    {q r : ℚ} (hq : (q : ℝ) < a) (hr : (r : ℝ) < a) (hqr : q ≤ r) :
    b.nextLower q hq ≤ b.nextLower r hr :=
  b.lower_strictMono.monotone (Nat.find_mono fun _ hn => hqr.trans_lt hn)

/-- Larger inputs have weakly larger upper step values. -/
theorem RationalBracketing.nextUpper_mono {a : ℝ} (b : RationalBracketing a)
    {q r : ℚ} (hq : a < (q : ℝ)) (hr : a < (r : ℝ)) (hqr : q ≤ r) :
    b.nextUpper q hq ≤ b.nextUpper r hr :=
  b.upper_strictAnti.antitone (Nat.find_mono fun _ hn => hn.trans_le hqr)

/-- The step map is nondecreasing across each branch and across the irrational cut. -/
theorem irrationalStep_monotone {a : ℝ} (ha : Irrational a) (b : RationalBracketing a) :
    Monotone (irrationalStep ha b) := by
  intro q r hqr
  change (q : ℚ) ≤ r at hqr
  unfold irrationalStep
  split_ifs with hq hr hr
  · exact b.nextLower_mono hq hr hqr
  · change b.nextLower q hq ≤ b.nextUpper r (irrational_above_of_not_below ha r hr)
    exact_mod_cast ((b.lower_lt _).trans (b.lt_upper _)).le
  · exact (hq ((Rat.cast_le.mpr hqr).trans_lt hr)).elim
  · exact b.nextUpper_mono (irrational_above_of_not_below ha q hq)
      (irrational_above_of_not_below ha r hr) hqr

/-- Neither branch of the step map can fix its input. -/
theorem irrationalStep_no_fixedPoint {a : ℝ} (ha : Irrational a) (b : RationalBracketing a)
    (q : RationalUnitInterval) : irrationalStep ha b q ≠ q := by
  intro hf
  have he := congrArg Subtype.val hf
  unfold irrationalStep at he
  split_ifs at he with hq
  · exact (ne_of_gt (b.lt_nextLower q hq)) he
  · exact (ne_of_lt (b.nextUpper_lt q (irrational_above_of_not_below ha q hq))) he

/-- The source's strictly increasing modification: average the step map with the identity. -/
noncomputable def strictIrrationalStep {a : ℝ} (ha : Irrational a) (b : RationalBracketing a)
    (q : RationalUnitInterval) : RationalUnitInterval :=
  ⟨((q : ℚ) + (irrationalStep ha b q : ℚ)) / 2, by
    constructor <;> linarith [q.property.1, q.property.2,
      (irrationalStep ha b q).property.1, (irrationalStep ha b q).property.2]⟩

/-- Averaging any monotone step map with the identity makes the result strictly increasing. -/
theorem strictIrrationalStep_strictMono {a : ℝ} (ha : Irrational a) (b : RationalBracketing a) :
    StrictMono (strictIrrationalStep ha b) := by
  intro q r hqr
  have hf := irrationalStep_monotone ha b hqr.le
  change (q : ℚ) < r at hqr
  change (irrationalStep ha b q : ℚ) ≤ irrationalStep ha b r at hf
  change ((q : ℚ) + (irrationalStep ha b q : ℚ)) / 2 <
    ((r : ℚ) + (irrationalStep ha b r : ℚ)) / 2
  linarith

/-- The strictly increasing modification still has no fixed point. -/
theorem strictIrrationalStep_no_fixedPoint {a : ℝ} (ha : Irrational a) (b : RationalBracketing a)
    (q : RationalUnitInterval) : strictIrrationalStep ha b q ≠ q := by
  intro hf
  have he := congrArg Subtype.val hf
  change ((q : ℚ) + (irrationalStep ha b q : ℚ)) / 2 = q at he
  apply irrationalStep_no_fixedPoint ha b q
  apply Subtype.ext
  linarith

/-- The rational cut explicitly used to demonstrate the missing supremum on p. 540. -/
def rationalIntervalCut (a : ℝ) : Set RationalUnitInterval := {q | ((q : ℚ) : ℝ) ≤ a}

/-- The cut below a positive number contains the interval's minimum. -/
theorem rationalIntervalCut_nonempty {a : ℝ} (ha : 0 < a) :
    (rationalIntervalCut a).Nonempty := by
  refine ⟨⟨0, by constructor <;> norm_num⟩, ?_⟩
  change ((0 : ℚ) : ℝ) ≤ a
  simpa only [Rat.cast_zero] using ha.le

/-- An irrational cut inside the rational unit interval has no least upper bound there. -/
theorem rationalIntervalCut_no_lub {a : ℝ} (ha : Irrational a) (ha0 : 0 < a) (ha1 : a < 1) :
    ¬ ∃ s : RationalUnitInterval, IsLUB (rationalIntervalCut a) s := by
  rintro ⟨s, hs⟩
  have hne : ((s : ℚ) : ℝ) ≠ a := fun he => ha ⟨s, he⟩
  rcases lt_or_gt_of_ne hne with hsa | has
  · obtain ⟨q, hsq, hqa⟩ := exists_rat_btwn hsa
    have hs0 : (0 : ℝ) ≤ (s : ℚ) := by exact_mod_cast s.property.1
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (hs0.trans hsq.le)
    have hq1 : q ≤ (1 : ℚ) := by exact_mod_cast (hqa.trans ha1).le
    let q' : RationalUnitInterval := ⟨q, hq0, hq1⟩
    have hqs : q' ≤ s := hs.1 (show q' ∈ rationalIntervalCut a from hqa.le)
    exact not_le_of_gt (Rat.cast_lt.mp hsq) hqs
  · obtain ⟨q, haq, hqs⟩ := exists_rat_btwn has
    have hs1 : ((s : ℚ) : ℝ) ≤ 1 := by exact_mod_cast s.property.2
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (ha0.trans haq).le
    have hq1 : q ≤ (1 : ℚ) := by exact_mod_cast (hqs.le.trans hs1)
    let q' : RationalUnitInterval := ⟨q, hq0, hq1⟩
    have hsq : s ≤ q' := hs.2 (by
      intro r hr
      change (r : ℚ) ≤ q
      exact Rat.cast_le.mp (hr.trans haq.le))
    exact not_le_of_gt (Rat.cast_lt.mp hqs) hsq

/-- The source's exact irrational cut lies strictly between zero and one. -/
theorem pi_quarter_properties : Irrational (Real.pi / 4) ∧
    0 < Real.pi / 4 ∧ Real.pi / 4 < 1 := by
  refine ⟨?_, by positivity, ?_⟩
  · simpa only [Nat.cast_ofNat] using
      (irrational_div_natCast_iff (x := Real.pi) (n := 4)).mpr ⟨by norm_num, irrational_pi⟩
  · linarith [Real.pi_lt_four]

/-- Fixed bracketing sequences for the literal `π/4` construction, derived from density. -/
noncomputable def piQuarterBracketing : RationalBracketing (Real.pi / 4) :=
  Classical.choice (rationalBracketing_exists pi_quarter_properties.2.1 pi_quarter_properties.2.2)

/-- The literal monotone fixed-point-free self-map requested in Appendix 8. -/
noncomputable def piQuarterStep : RationalUnitInterval → RationalUnitInterval :=
  irrationalStep pi_quarter_properties.1 piQuarterBracketing

/-- The `π/4` map is monotone and has no fixed point, despite the domain having both endpoints. -/
theorem piQuarterStep_properties : Monotone piQuarterStep ∧ ∀ q, piQuarterStep q ≠ q :=
  ⟨irrationalStep_monotone _ _, irrationalStep_no_fixedPoint _ _⟩

/-- The literal `π/4` cut is nonempty but has no supremum within the rational interval. -/
theorem piQuarterCut_no_supremum : (rationalIntervalCut (Real.pi / 4)).Nonempty ∧
    ¬ ∃ s : RationalUnitInterval, IsLUB (rationalIntervalCut (Real.pi / 4)) s :=
  ⟨rationalIntervalCut_nonempty pi_quarter_properties.2.1,
    rationalIntervalCut_no_lub pi_quarter_properties.1
      pi_quarter_properties.2.1 pi_quarter_properties.2.2⟩

/-- The strictly increasing modification suggested by the source, with no fixed point. -/
theorem piQuarter_strict_modification :
    ∃ f : RationalUnitInterval → RationalUnitInterval, StrictMono f ∧ ∀ q, f q ≠ q :=
  ⟨strictIrrationalStep pi_quarter_properties.1 piQuarterBracketing,
    strictIrrationalStep_strictMono _ _, strictIrrationalStep_no_fixedPoint _ _⟩

end Kreps.GeneralEquilibrium
