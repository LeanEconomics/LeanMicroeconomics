/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaLotteriesBets.SegmentFacts
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The St. Petersburg game and the thought experiments on continuity

Gilboa, Section 9.1, p. 112, with footnote 63, and Section 9.2, pp. 116-117. The expected prize
of the St. Petersburg game is infinite, its expected logarithm is finite, and every utility that
is unbounded above has a game of the same kind. A preference that never accepts a risk of death
satisfies V1 and V3 and violates V2. No finite set of observations can show a violation of V2.
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty Convexity
open scoped ENNReal

/-- The probability that the first Head comes at trial `n + 1` (Gilboa, p. 112). -/
noncomputable def petersburgProb (n : ℕ) : ℝ := (1 / 2) ^ (n + 1)

/-- The prize when the first Head comes at trial `n + 1` (Gilboa, p. 112). -/
noncomputable def petersburgPrize (n : ℕ) : ℝ := 2 ^ (n + 1)

/-- The probabilities of the St. Petersburg game sum to one. -/
theorem petersburg_total : HasSum petersburgProb 1 := by
  have h := hasSum_geometric_two.mul_right (1 / 2 : ℝ)
  convert h using 1
  · funext n
    rw [petersburgProb, pow_succ]
  · norm_num

/-- **St. Petersburg paradox** (Gilboa, p. 112). The expected prize is infinite. -/
theorem claim_9_1_expected_prize_infinite :
    ∑' n, ENNReal.ofReal (petersburgProb n * petersburgPrize n) = ⊤ := by
  have h (n : ℕ) : petersburgProb n * petersburgPrize n = 1 := by
    rw [petersburgProb, petersburgPrize, ← mul_pow]
    norm_num
  simp only [h, ENNReal.ofReal_one]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- **Bernoulli's resolution** (Gilboa, p. 112). The expected logarithm of the prize is finite;
it equals `2 log 2`. -/
theorem claim_9_1_expected_log_finite :
    HasSum (fun n => petersburgProb n * Real.log (petersburgPrize n)) (2 * Real.log 2) := by
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 2)
    (by norm_num)).mul_right (1 / 2 * Real.log 2)
  have h2 := hasSum_geometric_two.mul_right (1 / 2 * Real.log 2)
  have h3 := h1.add h2
  convert h3 using 1
  · funext n
    rw [petersburgProb, petersburgPrize, Real.log_pow]
    push_cast
    ring
  · norm_num
    ring

/-- With logarithmic utility the St. Petersburg game is worth as much as four dollars. -/
theorem claim_9_1_log_certainty_equivalent :
    ∑' n, petersburgProb n * Real.log (petersburgPrize n) = Real.log 4 := by
  rw [claim_9_1_expected_log_finite.tsum_eq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

/-- **Footnote 63** (Gilboa, p. 112). For every utility that is unbounded above, prizes can be
attached to the St. Petersburg probabilities so that all utilities are positive and the expected
utility is infinite. -/
theorem footnote_63 {X : Type*} (u : X → ℝ) (hu : ¬ BddAbove (Set.range u)) :
    ∃ x : ℕ → X, (∀ n, 0 < u (x n)) ∧
      ∑' n, ENNReal.ofReal (petersburgProb n * u (x n)) = ⊤ := by
  have h (n : ℕ) : ∃ z, petersburgPrize n < u z := by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := not_bddAbove_iff.mp hu (petersburgPrize n)
    exact ⟨z, hz⟩
  choose x hx using h
  refine ⟨x, fun n => lt_trans (by unfold petersburgPrize; positivity) (hx n), ?_⟩
  rw [eq_top_iff, ← claim_9_1_expected_prize_infinite]
  refine ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_
  exact mul_le_mul_of_nonneg_left (hx n).le (by unfold petersburgProb; positivity)

/-- The converse of footnote 63: with a bounded utility the expected utility of the
St. Petersburg game is finite for every choice of the prizes. -/
theorem footnote_63_bounded {X : Type*} (u : X → ℝ) (M : ℝ) (hu : ∀ z, |u z| ≤ M) (x : ℕ → X) :
    Summable fun n => petersburgProb n * u (x n) := by
  refine Summable.of_norm_bounded (petersburg_total.summable.mul_right M) fun n => ?_
  have h : 0 ≤ petersburgProb n := by unfold petersburgProb; positivity
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (hu _) h

/-- A preference over lotteries on `$1` (outcome `0`), `$0` (outcome `1`) and death (outcome `2`)
that first minimises the probability of death (Gilboa, p. 116). -/
def NeverRiskDeath (P Q : SimpleLottery (Fin 3)) : Prop :=
  P.weights 2 < Q.weights 2 ∨ P.weights 2 = Q.weights 2 ∧ Q.weights 0 ≤ P.weights 0

/-- **The thought experiment on continuity** (Gilboa, p. 116). The preference that never risks
death satisfies V1 and V3, ranks `$1` over `$0` over death, prefers `$0` for sure to every gamble
with a positive probability of death, and violates V2. -/
theorem claim_9_2_death_example :
    Rational NeverRiskDeath ∧ Independence NeverRiskDeath ∧
      Strict NeverRiskDeath (PureLottery 0) (PureLottery 1) ∧
      Strict NeverRiskDeath (PureLottery 1) (PureLottery 2) ∧
      (∀ a : Weight, a.val < 1 →
        Strict NeverRiskDeath (PureLottery 1) (Mix a (PureLottery 0) (PureLottery 2))) ∧
      ¬ ArchimedeanMix NeverRiskDeath := by
  have h01 : Strict NeverRiskDeath (PureLottery 0) (PureLottery 1) := by
    simp [Strict, NeverRiskDeath, PureLottery]
  have h12 : Strict NeverRiskDeath (PureLottery 1) (PureLottery 2) := by
    simp [Strict, NeverRiskDeath, PureLottery]
  have hd : ∀ a : Weight, a.val < 1 →
      Strict NeverRiskDeath (PureLottery 1) (Mix a (PureLottery 0) (PureLottery 2)) := by
    intro a ha
    have h1 : (PureLottery (1 : Fin 3)).weights 2 = 0 := by simp [PureLottery]
    have h2 : (Mix a (PureLottery (0 : Fin 3)) (PureLottery 2)).weights 2 = 1 - a.val := by
      rw [lottery_mix_weight]
      simp [PureLottery]
    rw [Strict, NeverRiskDeath, NeverRiskDeath, h1, h2]
    refine ⟨Or.inl (by linarith), ?_⟩
    rintro (h | ⟨h, _⟩) <;> linarith
  refine ⟨⟨fun P Q => ?_, fun P Q R h1 h2 => ?_⟩, ?_, h01, h12, hd, ?_⟩
  · unfold NeverRiskDeath
    rcases lt_trichotomy (P.weights 2) (Q.weights 2) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total (Q.weights 0) (P.weights 0) with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inr (Or.inl h)
  · unfold NeverRiskDeath at *
    rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h1.trans h2, h2'.trans h1'⟩
  · intro P Q R a h0 _
    simp only [NeverRiskDeath, lottery_mix_weight, add_lt_add_iff_right, add_left_inj,
      add_le_add_iff_right, mul_lt_mul_iff_right₀ h0, mul_le_mul_iff_right₀ h0,
      mul_right_inj' h0.ne']
  · intro h
    obtain ⟨a, _, ha, _, h1, _⟩ := h _ _ _ h01 h12
    exact h1.2 (hd a ha.2).1

/-- **Footnote 66** (Gilboa, p. 116). However small the finitely many risks of death that were
refused, the refusals are consistent with V1-V3: some expected-utility preference ranks `$1` over
`$0` over death and refuses all of them. -/
theorem footnote_66_refusals (s : Finset ℝ) (hs : ∀ a ∈ s, a < 1) :
    ∃ r : SimpleLottery (Fin 3) → SimpleLottery (Fin 3) → Prop, VNMAxioms r ∧
      Strict r (PureLottery 0) (PureLottery 1) ∧ Strict r (PureLottery 1) (PureLottery 2) ∧
      ∀ a : Weight, a.val ∈ s →
        Strict r (PureLottery 1) (Mix a (PureLottery 0) (PureLottery 2)) := by
  obtain ⟨M, hM0, hM⟩ : ∃ M > (0 : ℝ), ∀ a ∈ s, a - (1 - a) * M < 0 := by
    refine ⟨1 + ∑ a ∈ s, |a| / (1 - a), ?_, fun a ha => ?_⟩
    · have : 0 ≤ ∑ a ∈ s, |a| / (1 - a) :=
        Finset.sum_nonneg fun a ha => div_nonneg (abs_nonneg a) (by linarith [hs a ha])
      linarith
    · have h1 : 0 < 1 - a := by linarith [hs a ha]
      have h2 : |a| / (1 - a) ≤ ∑ a ∈ s, |a| / (1 - a) :=
        Finset.single_le_sum (f := fun a => |a| / (1 - a))
          (fun a ha => div_nonneg (abs_nonneg a) (by linarith [hs a ha])) ha
      have h3 := mul_le_mul_of_nonneg_left h2 h1.le
      rw [mul_div_cancel₀ _ h1.ne'] at h3
      nlinarith [le_abs_self a]
  refine ⟨_, theorem_3_necessity ![1, 0, -M], ?_, ?_, fun a ha => ?_⟩
  · simp [Strict, expectedUtility_pure]
  · simp [Strict, expectedUtility_pure, hM0, hM0.le]
  · have h := hM a.val ha
    simp only [Strict, expectedUtility_affine _ a, expectedUtility_pure]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · linarith
    · intro h'
      linarith

/-- **Footnote 66, the other half of V2** (Gilboa, p. 116). Finitely many gambles with a positive
probability of the best outcome that were all preferred to the middle one are also consistent
with V1-V3. -/
theorem footnote_66_acceptances (s : Finset ℝ) (hs : ∀ b ∈ s, 0 < b) :
    ∃ r : SimpleLottery (Fin 3) → SimpleLottery (Fin 3) → Prop, VNMAxioms r ∧
      Strict r (PureLottery 0) (PureLottery 1) ∧ Strict r (PureLottery 1) (PureLottery 2) ∧
      ∀ b : Weight, b.val ∈ s →
        Strict r (Mix b (PureLottery 0) (PureLottery 2)) (PureLottery 1) := by
  obtain ⟨M, hM0, hM⟩ : ∃ M > (0 : ℝ), ∀ b ∈ s, 0 < b * M - (1 - b) := by
    refine ⟨1 + ∑ b ∈ s, 1 / b, ?_, fun b hb => ?_⟩
    · have : 0 ≤ ∑ b ∈ s, 1 / b :=
        Finset.sum_nonneg fun b hb => (one_div_pos.mpr (hs b hb)).le
      linarith
    · have h1 := hs b hb
      have h2 : 1 / b ≤ ∑ b ∈ s, 1 / b :=
        Finset.single_le_sum (f := fun b => 1 / b)
          (fun b hb => (one_div_pos.mpr (hs b hb)).le) hb
      have h3 := mul_le_mul_of_nonneg_left h2 h1.le
      rw [mul_one_div_cancel h1.ne'] at h3
      nlinarith
  refine ⟨_, theorem_3_necessity ![M, 0, -1], ?_, ?_, fun b hb => ?_⟩
  · simp [Strict, expectedUtility_pure, hM0, hM0.le]
  · simp [Strict, expectedUtility_pure]
  · have h := hM b.val hb
    simp only [Strict, expectedUtility_affine _ b, expectedUtility_pure]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · linarith
    · intro h'
      linarith

end Gilboa.LotteriesBets
