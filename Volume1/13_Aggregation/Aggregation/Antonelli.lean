/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Aggregation.Consumer.HomotheticDemand
import Mathlib.Analysis.Convex.Basic

/-!
# Antonelli aggregation

Proposition 13.2, Kreps pp. 311–312. Identical convex homothetic preferences yield
equality of the entire aggregate demand correspondence and demand at total income.
Individual incomes may be zero, all incomes may be zero, and demand need not be unique.
-/

namespace Kreps.Aggregation

open Consumer
open scoped NNReal Pointwise

/-- Marshallian demand in the ambient commodity vector space, for Minkowski addition. -/
def ambientDemand {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (y : ℝ≥0) : Set (Fin k → ℝ) :=
  Subtype.val '' MarshallianDemand u p y

/-- Internal menu convexity is exactly the usual ambient convexity of its image. -/
theorem convexMenu_image {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    (hS : Convex ℝ S) {A : Set S} (hA : ConvexMenu hS A) :
    Convex ℝ (Subtype.val '' A) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩ a b ha hb hab
  have ha' : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  refine ⟨Mix hS x z a ha', hA x hx z hz a ha', ?_⟩
  change a • x.val + (1 - a) • z.val = a • x.val + b • z.val
  congr 1
  congr 1
  linarith

/-- Convex preferences make the entire maximizing menu convex. -/
theorem marshallian_convex_of_preference {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hc : ConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref u))
    (p : PositivePrices k) (y : ℝ≥0) :
    ConvexMenu (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (MarshallianDemand u p y) := by
  intro x hx z hz a ha
  refine ⟨budgetSet_convex p y x hx.1 z hz.1 a ha, ?_⟩
  intro w hw
  exact (hz.2 w hw).trans (hc x z (hx.2 z hz.1) a ha)

/-- The demand image is convex under the source's preference hypothesis. -/
theorem ambientDemand_convex {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hc : ConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref u))
    (p : PositivePrices k) (y : ℝ≥0) : Convex ℝ (ambientDemand u p y) :=
  convexMenu_image _ (marshallian_convex_of_preference hc p y)

/-- Zero income has exactly the zero bundle as demand. -/
theorem ambientDemand_zero {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) : ambientDemand u p 0 = {0} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz0 : z = ZeroBundle k := by simpa only [budgetSet_zero, Set.mem_singleton_iff] using hz.1
    simp [hz0, ZeroBundle]
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    refine ⟨ZeroBundle k, ⟨?_, ?_⟩, rfl⟩
    · rw [budgetSet_zero]; exact Set.mem_singleton _
    · intro z hz
      rw [budgetSet_zero, Set.mem_singleton_iff] at hz
      subst z
      exact le_rfl

/-- Every nonnegative income scales the full unit-income demand set. -/
theorem ambientDemand_income_scale {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) (hh : HomotheticPreference (UtilityPref u))
    (p : PositivePrices k) (y : ℝ≥0) :
    ambientDemand u p y = (y : ℝ) • ambientDemand u p 1 := by
  by_cases hy : y = 0
  · subst y
    have hne : (ambientDemand u p 1).Nonempty := (proposition_3_1b hu p 1).image _
    rw [ambientDemand_zero, NNReal.coe_zero, Set.zero_smul_set hne]
    rfl
  · have hs := homothetic_choice_set_scale hh p 1 (pos_iff_ne_zero.mpr hy)
    simp only [mul_one] at hs
    change Subtype.val '' PrefChoice (UtilityPref u) (BudgetSet p y) = _
    rw [hs]
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x.val, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨ScaleBundle y x, ⟨x, hx, rfl⟩, rfl⟩

/-- Minkowski sums of nonnegative multiples of a nonempty convex set add their scalars. -/
theorem sum_smul_convex {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hc : Convex ℝ C) (hne : C.Nonempty) (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, w i • C = (∑ i ∈ s, w i) • C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Set.zero_smul_set hne]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      ih (fun j hj => hw j (Finset.mem_insert_of_mem hj))]
    exact (hc.add_smul (hw i (Finset.mem_insert_self i s))
      (Finset.sum_nonneg fun j hj => hw j (Finset.mem_insert_of_mem hj))).symm

/-- **Proposition 13.2 (Antonelli)**: identical convex homothetic preferences aggregate
exactly, as correspondences, at every nonnegative income distribution. -/
theorem proposition_13_2 {k : ℕ} {ι : Type*} [Fintype ι]
    {u : NonnegativeOrthant k → ℝ} (hu : Continuous u)
    (hc : ConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref u))
    (hh : HomotheticPreference (UtilityPref u)) (p : PositivePrices k) (w : ι → ℝ≥0) :
    ∑ i, ambientDemand u p (w i) = ambientDemand u p (∑ i, w i) := by
  calc
    ∑ i, ambientDemand u p (w i) = ∑ i, (w i : ℝ) • ambientDemand u p 1 :=
      Finset.sum_congr rfl fun i _ => ambientDemand_income_scale hu hh p (w i)
    _ = (∑ i, (w i : ℝ)) • ambientDemand u p 1 :=
      sum_smul_convex (ambientDemand_convex hc p 1)
        ((proposition_3_1b hu p 1).image _) Finset.univ (fun i => (w i : ℝ))
        (fun i _ => (w i).property)
    _ = ambientDemand u p (∑ i, w i) := by
      rw [ambientDemand_income_scale hu hh p (∑ i, w i), NNReal.coe_sum]

end Kreps.Aggregation
