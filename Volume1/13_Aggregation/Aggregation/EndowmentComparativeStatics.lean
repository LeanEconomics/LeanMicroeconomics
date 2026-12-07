/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Aggregation.EndowmentDemand

/-!
# Comparative statics with endowment income

Kreps I, the paragraph after Proposition 13.4, p. 315. At a fixed endowment,
indirect utility is quasiconvex in positive prices. At fixed prices it is
nondecreasing in endowment, and strictly increasing under local insatiability.
The separate `EndowmentPriceCounterexample` disproves the paragraph's claimed
price antitonicity. These proofs use the actual CP-E value and demand definitions.
-/

namespace Kreps.Aggregation
open Consumer

/-- Increasing the value of the endowment expands the budget and weakly increases indirect
utility. -/
theorem endowmentValue_mono_wealth {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) (p : PositivePrices k) {e f : NonnegativeOrthant k}
    (hef : Expenditure p e ≤ Expenditure p f) : EndowmentValue u p e ≤ EndowmentValue u p f := by
  obtain ⟨x, hx⟩ := proposition_13_4_a hu p e
  obtain ⟨z, hz⟩ := proposition_13_4_a hu p f
  change IndirectUtility u p _ ≤ IndirectUtility u p _
  rw [indirectUtility_eq_of_mem hx, indirectUtility_eq_of_mem hz]
  exact hz.2 x (hx.1.trans hef)

/-- The p. 315 claim: indirect utility is nondecreasing in the endowment at fixed positive
prices. -/
theorem endowmentValue_monotone {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) (p : PositivePrices k) : Monotone (EndowmentValue u p) := by
  intro e f hef
  apply endowmentValue_mono_wealth hu p
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hef j) (p.property j).le)

/-- With continuous locally insatiable utility, a strict increase in endowment wealth strictly
raises value. -/
theorem endowmentValue_strict_wealth {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) (hl : LocallyInsatiable (UtilityPref u)) (p : PositivePrices k)
    {e f : NonnegativeOrthant k} (hef : Expenditure p e < Expenditure p f) :
    EndowmentValue u p e < EndowmentValue u p f := by
  obtain ⟨x, hx⟩ := proposition_13_4_a hu p e
  obtain ⟨z, hz⟩ := proposition_13_4_a hu p f
  change IndirectUtility u p _ < IndirectUtility u p _
  rw [indirectUtility_eq_of_mem hx, indirectUtility_eq_of_mem hz]
  by_contra hb
  have hbad : u z ≤ u x := le_of_not_gt hb
  have hxnew : x ∈ MarshallianDemand u p (endowmentWealth p f) :=
    ⟨hx.1.trans hef.le, fun y hy => (hz.2 y hy).trans hbad⟩
  have hspent := preferenceChoice_exhausts_budget hl p (endowmentWealth p f) hxnew
  change Expenditure p x = Expenditure p f at hspent
  have hslack : Expenditure p x < Expenditure p f := hx.1.trans_lt hef
  linarith

/-- The p. 315 strict version: a componentwise larger, distinct endowment strictly raises value
under local insatiability. -/
theorem endowmentValue_strictMono {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) (hl : LocallyInsatiable (UtilityPref u)) (p : PositivePrices k) :
    StrictMono (EndowmentValue u p) := by
  intro e f hef
  apply endowmentValue_strict_wealth hu hl p
  apply Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hef.le j) (p.property j).le)
  have hne : e.val ≠ f.val := fun h => hef.ne (Subtype.ext h)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  exact ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left
    (lt_of_le_of_ne (hef.le j) hj) (p.property j)⟩

/-- A convex combination of strictly positive prices remains a strictly positive price vector. -/
def mixPositivePrices {k : ℕ} (p q : PositivePrices k) (a : ℝ) (ha : a ∈ Set.Icc 0 1) :
    PositivePrices k := ⟨a • p.val + (1 - a) • q.val, by
  intro j
  change 0 < a * p.val j + (1 - a) * q.val j
  by_cases h0 : a = 0
  · simpa [h0] using q.property j
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha.1 (Ne.symm h0)) (p.property j))
      (mul_nonneg (sub_nonneg.mpr ha.2) (q.property j).le)⟩

/-- Expenditure is linear in a convex combination of prices. -/
theorem expenditure_mix_prices {k : ℕ} (p q : PositivePrices k)
    (a : ℝ) (ha : a ∈ Set.Icc 0 1) (x : NonnegativeOrthant k) :
    Expenditure (mixPositivePrices p q a ha) x =
      a * Expenditure p x + (1 - a) * Expenditure q x := by
  simp only [Expenditure, mixPositivePrices, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Every bundle affordable at mixed prices is affordable at at least one original price vector,
with the same endowment. -/
theorem mixed_endowment_budget_subset_union {k : ℕ} (p q : PositivePrices k)
    (a : ℝ) (ha : a ∈ Set.Icc 0 1) (e : NonnegativeOrthant k) :
    BudgetSet (mixPositivePrices p q a ha) (endowmentWealth (mixPositivePrices p q a ha) e) ⊆
      BudgetSet p (endowmentWealth p e) ∪ BudgetSet q (endowmentWealth q e) := by
  intro x hx
  change Expenditure (mixPositivePrices p q a ha) x ≤
    Expenditure (mixPositivePrices p q a ha) e at hx
  rw [expenditure_mix_prices, expenditure_mix_prices] at hx
  by_cases hp : Expenditure p x ≤ Expenditure p e
  · exact Or.inl hp
  · apply Or.inr
    change Expenditure q x ≤ Expenditure q e
    by_contra hq
    have hp' : 0 < Expenditure p x - Expenditure p e := sub_pos.mpr (lt_of_not_ge hp)
    have hq' : 0 < Expenditure q x - Expenditure q e := sub_pos.mpr (lt_of_not_ge hq)
    by_cases h0 : a = 0
    · subst a
      simp only [zero_mul, sub_zero, one_mul] at hx
      linarith
    · have hpos := mul_pos (lt_of_le_of_ne ha.1 (Ne.symm h0)) hp'
      have hnon := mul_nonneg (sub_nonneg.mpr ha.2) hq'.le
      nlinarith

/-- The p. 315 quasiconvexity claim: value at mixed prices is bounded by the maximum of the two
original values. -/
theorem endowmentValue_quasiconvex_prices {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) (p q : PositivePrices k) (a : ℝ) (ha : a ∈ Set.Icc 0 1)
    (e : NonnegativeOrthant k) :
    EndowmentValue u (mixPositivePrices p q a ha) e ≤
      max (EndowmentValue u p e) (EndowmentValue u q e) := by
  obtain ⟨x, hx⟩ := proposition_13_4_a hu (mixPositivePrices p q a ha) e
  obtain ⟨y, hy⟩ := proposition_13_4_a hu p e
  obtain ⟨z, hz⟩ := proposition_13_4_a hu q e
  change IndirectUtility u _ _ ≤ max (IndirectUtility u _ _) (IndirectUtility u _ _)
  rw [indirectUtility_eq_of_mem hx, indirectUtility_eq_of_mem hy, indirectUtility_eq_of_mem hz]
  rcases mixed_endowment_budget_subset_union p q a ha e hx.1 with h | h
  · exact (hy.2 x h).trans (le_max_left _ _)
  · exact (hz.2 x h).trans (le_max_right _ _)

end Kreps.Aggregation
