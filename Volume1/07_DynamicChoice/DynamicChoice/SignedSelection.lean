/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.ExpectationTranslation
import Mathlib.Topology.Order.IsLUB
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Contingent selection for signed extended utility

Kreps I, Proposition A6.1, pp. 494–495. At every countable next-history state,
the continuation can be chosen independently. The upper-bounded case uses uniform
epsilon-optimal choices, because increasing convergence alone is insufficient when
negative expectations are infinite. Neither suprema nor optimal strategies need be attained.
-/

namespace Kreps.DynamicChoice

open MeasureTheory Filter
open scoped NNReal Topology

variable {H I : Type*} [Nonempty I]

/-- A bounded supremum admits an epsilon-optimal choice, including the all-minus-infinity case. -/
theorem exists_signed_epsilon_choice (f : I → EReal) (K ε : ℝ≥0)
    (hb : ∀ i, f i ≤ ((K : ℝ) : EReal)) (hε : 0 < (ε : ℝ)) :
    ∃ i, (⨆ j, f j) - ((ε : ℝ) : EReal) ≤ f i := by
  by_cases hbot : (⨆ j, f j) = ⊥
  · exact ⟨Classical.arbitrary I, by simp [hbot]⟩
  · have htop : (⨆ j, f j) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top (K : ℝ)) (iSup_le hb)
    have hlt : (⨆ j, f j) - ((ε : ℝ) : EReal) < ⨆ j, f j := by
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_sub]
      exact EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hε)
    obtain ⟨i, hi⟩ := lt_iSup_iff.mp hlt
    exact ⟨i, hi.le⟩

/-- Every family of extended-real values has a monotone sequence cofinal in its supremum. -/
theorem exists_signed_cofinal_sequence (f : I → EReal) :
    ∃ c : ℕ → I, Monotone (fun n => f (c n)) ∧
      Tendsto (fun n => f (c n)) atTop (𝓝 (⨆ i, f i)) := by
  obtain ⟨v, hv, ht, hm⟩ := exists_seq_tendsto_sSup (Set.range_nonempty f)
    (OrderTop.bddAbove (Set.range f))
  choose c hc using hm
  refine ⟨c, ?_, ?_⟩
  · simpa only [hc] using hv
  · simpa only [hc, sSup_range] using ht

variable [MeasurableSpace H] [Countable H] [MeasurableSingletonClass H]

/-- With a common finite lower bound, contingent signed expectation commutes with the supremum. -/
theorem signed_contingent_sup_lower (μ : Measure H) [IsProbabilityMeasure μ]
    (f : I → H → EReal) (K : ℝ≥0) (hb : ∀ i h, -((K : ℝ) : EReal) ≤ f i h) :
    extendedExpectation μ (fun h => ⨆ i, f i h) =
      ⨆ c : H → I, extendedExpectation μ (fun h => f (c h) h) := by
  classical
  choose c hm ht using (fun h => exists_signed_cofinal_sequence (fun i => f i h))
  have hl h : -((K : ℝ) : EReal) ≤ ⨆ i, f i h :=
    (hb (Classical.arbitrary I) h).trans (le_iSup (fun i => f i h) _)
  have hlim := extendedExpectation_tendsto_monotone μ
    (fun n => measurable_of_countable (fun h => f (c h n) h))
    (measurable_of_countable _) K (fun n h => hb (c h n) h) hl hm ht
  apply le_antisymm
  · apply le_of_tendsto hlim
    exact Eventually.of_forall fun n => le_iSup_of_le (fun h => c h n) le_rfl
  · exact iSup_le fun c => extendedExpectation_mono μ fun h => le_iSup (fun i => f i h) (c h)

/-- Uniform epsilon choices yield the supremum identity for upper-bounded signed utility. -/
theorem signed_contingent_sup_upper (μ : Measure H) [IsProbabilityMeasure μ]
    (f : I → H → EReal) (K : ℝ≥0) (hb : ∀ i h, f i h ≤ ((K : ℝ) : EReal)) :
    extendedExpectation μ (fun h => ⨆ i, f i h) =
      ⨆ c : H → I, extendedExpectation μ (fun h => f (c h) h) := by
  classical
  let ε (n : ℕ) : ℝ≥0 := ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hε (n : ℕ) : 0 < (ε n : ℝ) := by
    change 0 < 1 / ((n : ℝ) + 1)
    positivity
  choose c hc using (fun n h => exists_signed_epsilon_choice (fun i => f i h) K (ε n)
    (fun i => hb i h) (hε n))
  have hu h : (⨆ i, f i h) ≤ ((K : ℝ) : EReal) := iSup_le fun i => hb i h
  have hl n : extendedExpectation μ (fun h => ⨆ i, f i h) - ((ε n : ℝ) : EReal) ≤
      ⨆ d : H → I, extendedExpectation μ (fun h => f (d h) h) := by
    rw [← extendedExpectation_sub_upper μ (measurable_of_countable _) K (ε n) hu]
    exact (extendedExpectation_mono μ (hc n)).trans
      (le_iSup (fun d : H → I => extendedExpectation μ (fun h => f (d h) h)) (c n))
  have he : Tendsto (fun n => ((ε n : ℝ) : EReal)) atTop (𝓝 0) := by
    exact continuous_coe_real_ereal.tendsto 0 |>.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun n => extendedExpectation μ (fun h => ⨆ i, f i h) -
      ((ε n : ℝ) : EReal)) atTop (𝓝 (extendedExpectation μ (fun h => ⨆ i, f i h))) := by
    have h := (EReal.continuousAt_add (p :=
      (extendedExpectation μ (fun h => ⨆ i, f i h), 0))
      (Or.inr (by simp)) (Or.inr (by simp))).tendsto.comp
        (by rw [nhds_prod_eq]
            exact tendsto_const_nhds.prodMk (by simpa only [neg_zero] using he.neg))
    simpa only [Function.comp_def, sub_eq_add_neg, neg_zero, add_zero] using h
  apply le_antisymm (le_of_tendsto ht (Eventually.of_forall hl))
  exact iSup_le fun c => extendedExpectation_mono μ fun h => le_iSup (fun i => f i h) (c h)

end Kreps.DynamicChoice
