/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Aggregation.IncomeAllocation
import Aggregation.Antonelli
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Eisenberg–Chipman–Moore aggregation

Kreps I, Proposition 13.3, p. 314, and Problem 13.4(b–e), pp. 327–328.
Representative utility is the book's maximum of weighted products over feasible
allocations. Compactness and continuity prove attainment. Unit-income demand,
homogeneous utility and the optimal income shares give the representative demand
conclusion. All nonnegative incomes and shares, boundary bundles and nonunique
individual demands are included. The final wrapper uses the original preference
assumptions and the specified continuous degree-one utility representations.
Homotheticity of the constructed representative preferences is also proved.

The definitions of consumption, scaling, budget sets, preferences and Marshallian
demand are the existing attributed foundations imported through `Antonelli`.
-/

namespace Kreps.Aggregation
open Consumer
open scoped NNReal Pointwise

/-- Proposition 13.3: nonnegative individual bundles whose sum is bounded by the aggregate
bundle. -/
def allocationBundles {ι : Type*} [Fintype ι] {k : ℕ} (x : NonnegativeOrthant k) :
    Set (ι → NonnegativeOrthant k) := {a | ∑ i, (a i).val ≤ x.val}

/-- The coordinatewise sum of a finite family of nonnegative consumption bundles. -/
def aggregateBundle {ι : Type*} [Fintype ι] {k : ℕ} (a : ι → NonnegativeOrthant k) :
    NonnegativeOrthant k := ⟨∑ i, (a i).val, Finset.sum_nonneg (fun i _ => (a i).property)⟩

/-- The book's weighted product of individual utilities at a feasible allocation. -/
noncomputable def allocationProduct {ι : Type*} [Fintype ι] {k : ℕ}
    (α : ι → ℝ) (u : ι → NonnegativeOrthant k → ℝ) (a : ι → NonnegativeOrthant k) : ℝ :=
  ∏ i, (u i (a i)) ^ α i

/-- Proposition 13.3, p. 314: the supremum of weighted utility products over feasible
allocations. Attainment is proved below. -/
noncomputable def representativeUtility {ι : Type*} [Fintype ι] {k : ℕ}
    (α : ι → ℝ) (u : ι → NonnegativeOrthant k → ℝ) (x : NonnegativeOrthant k) : ℝ :=
  sSup (allocationProduct α u '' allocationBundles x)

/-- Aggregate expenditure equals the sum of expenditures on individual bundles. -/
theorem allocation_expenditure_sum {ι : Type*} [Fintype ι] {k : ℕ}
    (p : PositivePrices k) (a : ι → NonnegativeOrthant k) :
    Expenditure p (aggregateBundle a) = ∑ i, Expenditure p (a i) := by
  simp only [Expenditure, aggregateBundle, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- A feasible allocation spends no more than the resource bundle at positive prices. -/
theorem allocation_expenditure_le {ι : Type*} [Fintype ι] {k : ℕ}
    (p : PositivePrices k) {x : NonnegativeOrthant k} {a : ι → NonnegativeOrthant k}
    (ha : a ∈ allocationBundles x) : ∑ i, Expenditure p (a i) ≤ Expenditure p x := by
  rw [← allocation_expenditure_sum]
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (ha j) (p.property j).le

/-- Giving every consumer zero is a feasible allocation of every nonnegative resource bundle. -/
theorem allocationBundles_nonempty {ι : Type*} [Fintype ι] {k : ℕ}
    (x : NonnegativeOrthant k) : (allocationBundles (ι := ι) x).Nonempty := by
  refine ⟨fun _ => ZeroBundle k, ?_⟩
  simpa only [allocationBundles, Set.mem_ofPred_eq, ZeroBundle, Finset.sum_const_zero]
    using x.property

/-- The allocation set is closed and lies in a finite product of compact individual budget sets. -/
theorem allocationBundles_compact {ι : Type*} [Fintype ι] {k : ℕ}
    (p : PositivePrices k) (x : NonnegativeOrthant k) :
    IsCompact (allocationBundles (ι := ι) x) := by
  have hc : IsClosed (allocationBundles (ι := ι) x) := by
    change IsClosed {a : ι → NonnegativeOrthant k | ∀ j, (∑ i, (a i).val) j ≤ x.val j}
    simp only [Finset.sum_apply]
    have h := isClosed_iInter (fun j : Fin k => isClosed_le
      (show Continuous (fun a : ι → NonnegativeOrthant k => ∑ i, (a i).val j) by
        apply continuous_finsetSum
        intro i _
        exact (continuous_apply j).comp (continuous_subtype_val.comp (continuous_apply i)))
      (continuous_const : Continuous (fun _ : ι → NonnegativeOrthant k => x.val j)))
    convert h using 1
    ext a
    simp
  let e : ℝ≥0 := ⟨Expenditure p x, expenditure_nonneg p x⟩
  apply (isCompact_pi_infinite (fun _ : ι => budgetSet_isCompact p e)).of_isClosed_subset hc
  intro a ha i
  exact (Finset.single_le_sum (fun j _ => expenditure_nonneg p (a j))
    (Finset.mem_univ i)).trans (allocation_expenditure_le p ha)

/-- Continuous individual utility and nonnegative weights make the allocation objective
continuous, also at zero utility. -/
theorem allocationProduct_continuous {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hu : ∀ i, Continuous (u i)) : Continuous (allocationProduct α u) := by
  apply continuous_finsetProd
  intro i _
  exact ((hu i).comp (continuous_apply i)).rpow_const (fun _ => Or.inr (hα i))

/-- The representative utility is an actual attained maximum, derived from compactness and
continuity. -/
theorem representativeUtility_attained {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hu : ∀ i, Continuous (u i)) (p : PositivePrices k) (x : NonnegativeOrthant k) :
    ∃ a ∈ allocationBundles x, representativeUtility α u x = allocationProduct α u a ∧
      ∀ b ∈ allocationBundles x, allocationProduct α u b ≤ allocationProduct α u a := by
  obtain ⟨a, ha, hm⟩ := (allocationBundles_compact p x).exists_isMaxOn
    (allocationBundles_nonempty x) (allocationProduct_continuous hα hu).continuousOn
  refine ⟨a, ha, ?_, hm⟩
  apply IsGreatest.csSup_eq
  exact ⟨⟨a, ha, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hm hb⟩

/-- Every feasible allocation supplies a lower bound for representative utility. -/
theorem allocationProduct_le_representative {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hu : ∀ i, Continuous (u i)) (p : PositivePrices k) {x : NonnegativeOrthant k}
    {a : ι → NonnegativeOrthant k} (ha : a ∈ allocationBundles x) :
    allocationProduct α u a ≤ representativeUtility α u x := by
  obtain ⟨b, hb, he, hm⟩ := representativeUtility_attained hα hu p x
  rw [he]
  exact hm a ha

/-- Problem 13.4(b): scaling a unit-income demand gives demand and its linear utility value at
every nonnegative income. -/
theorem problem_13_4b {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : ∀ a x, u (ScaleBundle a x) = (a : ℝ) * u x)
    {p : PositivePrices k} {x : NonnegativeOrthant k} (hx : x ∈ MarshallianDemand u p 1)
    (Y : ℝ≥0) : ScaleBundle Y x ∈ MarshallianDemand u p Y ∧
      u (ScaleBundle Y x) = (Y : ℝ) * u x := by
  refine ⟨?_, hu Y x⟩
  simpa only [div_one, MarshallianDemand] using problem_3_10b (homothetic_of_homogeneous hu) p 1 Y
    (by norm_num) hx

/-- Unit-income demand bounds utility at any bundle by its expenditure times unit-income value. -/
theorem homogeneous_utility_bound {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : ∀ a x, u (ScaleBundle a x) = (a : ℝ) * u x)
    {p : PositivePrices k} {x : NonnegativeOrthant k} (hx : x ∈ MarshallianDemand u p 1)
    (z : NonnegativeOrthant k) : u z ≤ u x * Expenditure p z := by
  let e : ℝ≥0 := ⟨Expenditure p z, expenditure_nonneg p z⟩
  have hm := (problem_13_4b hu hx e).1.2 z (by
    change Expenditure p z ≤ Expenditure p z
    exact le_rfl)
  change u z ≤ u (ScaleBundle e x) at hm
  rw [hu] at hm
  change u z ≤ Expenditure p z * u x at hm
  linarith

/-- A strictly preferred nonzero-utility bundle forces every unit-income demand to have positive
utility. -/
theorem unit_demand_utility_positive {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : ∀ a x, u (ScaleBundle a x) = (a : ℝ) * u x)
    (hn : ∃ z, 0 < u z) {p : PositivePrices k} {x : NonnegativeOrthant k}
    (hx : x ∈ MarshallianDemand u p 1) : 0 < u x := by
  obtain ⟨z, hz⟩ := hn
  have h := homogeneous_utility_bound hu hx z
  by_contra hb
  have hb' : u x ≤ 0 := le_of_not_gt hb
  have := mul_nonpos_of_nonpos_of_nonneg hb' (expenditure_nonneg p z)
  linarith

/-- Every demand at a given income has the same linearly scaled unit-income value, without
unique demand. -/
theorem homogeneous_demand_value {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : ∀ a x, u (ScaleBundle a x) = (a : ℝ) * u x)
    {p : PositivePrices k} {x : NonnegativeOrthant k} (hx : x ∈ MarshallianDemand u p 1)
    {Y : ℝ≥0} {z : NonnegativeOrthant k} (hz : z ∈ MarshallianDemand u p Y) :
    u z = u x * (Y : ℝ) := by
  have hs := (problem_13_4b hu hx Y).1
  have he : u z = u (ScaleBundle Y x) := le_antisymm (hs.2 z hz.1) (hz.2 _ hs.1)
  rw [he, hu, mul_comm]

/-- Replacing each allocation by its individual expenditure-optimal value weakly increases its
utility product. -/
theorem allocationProduct_bound {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hn : ∀ i x, 0 ≤ u i x)
    (hh : ∀ i a x, u i (ScaleBundle a x) = (a : ℝ) * u i x)
    {p : PositivePrices k} {xhat : ι → NonnegativeOrthant k}
    (hxhat : ∀ i, xhat i ∈ MarshallianDemand (u i) p 1)
    (a : ι → NonnegativeOrthant k) :
    allocationProduct α u a ≤ weightedIncomeProduct α (fun i => u i (xhat i))
      (fun i => Expenditure p (a i)) := by
  apply Finset.prod_le_prod₀
  · intro i _
    exact Real.rpow_nonneg (hn i (a i)) _
  · intro i _
    exact Real.rpow_le_rpow (hn i (a i))
      (homogeneous_utility_bound (hh i) (hxhat i) (a i)) (hα i)

/-- Every aggregate budget-feasible bundle has representative utility bounded by the optimal
fixed-share product. -/
theorem representativeUtility_bound {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1) (hu : ∀ i, Continuous (u i))
    (hn : ∀ i x, 0 ≤ u i x) (hpos : ∀ i, ∃ z, 0 < u i z)
    (hh : ∀ i a x, u i (ScaleBundle a x) = (a : ℝ) * u i x)
    {p : PositivePrices k} {xhat : ι → NonnegativeOrthant k}
    (hxhat : ∀ i, xhat i ∈ MarshallianDemand (u i) p 1)
    {Y : ℝ≥0} {x : NonnegativeOrthant k} (hx : x ∈ BudgetSet p Y) :
    representativeUtility α u x ≤
      weightedIncomeProduct α (fun i => u i (xhat i)) (fun i => α i * (Y : ℝ)) := by
  obtain ⟨a, ha, he, _⟩ := representativeUtility_attained hα hu p x
  rw [he]
  apply (allocationProduct_bound hα hn hh hxhat a).trans
  have hβ : ∀ i, 0 < u i (xhat i) :=
    fun i => unit_demand_utility_positive (hh i) (hpos i) (hxhat i)
  have hm := ((problem_13_4a hα hsα hβ Y.property).mpr rfl).2
  exact hm _ ⟨fun i => expenditure_nonneg p (a i),
    (allocation_expenditure_le p ha).trans hx⟩

/-- Problem 13.4(c): an attained allocation is weakly improved by unit-income demands scaled to
its individual expenditures. -/
theorem problem_13_4c {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hu : ∀ i, Continuous (u i)) (hn : ∀ i x, 0 ≤ u i x)
    (hh : ∀ i a x, u i (ScaleBundle a x) = (a : ℝ) * u i x)
    {p : PositivePrices k} {xhat : ι → NonnegativeOrthant k}
    (hxhat : ∀ i, xhat i ∈ MarshallianDemand (u i) p 1)
    (x : NonnegativeOrthant k) : ∃ a ∈ allocationBundles x,
      representativeUtility α u x = allocationProduct α u a ∧
      representativeUtility α u x ≤
        allocationProduct α u (fun i => ScaleBundle
          (⟨Expenditure p (a i), expenditure_nonneg p (a i)⟩ : ℝ≥0) (xhat i)) := by
  obtain ⟨a, ha, he, _⟩ := representativeUtility_attained hα hu p x
  refine ⟨a, ha, he, ?_⟩
  rw [he]
  apply (allocationProduct_bound hα hn hh hxhat a).trans_eq
  change weightedIncomeProduct α (fun i => u i (xhat i)) (fun i => Expenditure p (a i)) =
    ∏ i, (u i (ScaleBundle (⟨Expenditure p (a i), expenditure_nonneg p (a i)⟩ : ℝ≥0)
      (xhat i))) ^ α i
  unfold weightedIncomeProduct
  apply Finset.prod_congr rfl
  intro i _
  change (u i (xhat i) * Expenditure p (a i)) ^ α i =
    (u i (ScaleBundle (⟨Expenditure p (a i), expenditure_nonneg p (a i)⟩ : ℝ≥0)
      (xhat i))) ^ α i
  apply congrArg (fun r : ℝ => r ^ α i)
  calc
    u i (xhat i) * Expenditure p (a i) = Expenditure p (a i) * u i (xhat i) := mul_comm _ _
    _ = _ := (hh i (⟨Expenditure p (a i), expenditure_nonneg p (a i)⟩ : ℝ≥0) (xhat i)).symm

/-- The prescribed scaled unit-income allocation gives a lower bound for the utility of its
aggregate. -/
theorem scaledAllocation_le_representative {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hu : ∀ i, Continuous (u i)) (p : PositivePrices k)
    (Y : ℝ≥0) (xhat : ι → NonnegativeOrthant k) :
    allocationProduct α u (fun i => ScaleBundle (⟨α i, hα i⟩ * Y) (xhat i)) ≤
      representativeUtility α u
        (aggregateBundle (fun i => ScaleBundle (⟨α i, hα i⟩ * Y) (xhat i))) := by
  apply allocationProduct_le_representative hα hu p
  change (∑ i, (ScaleBundle (⟨α i, hα i⟩ * Y) (xhat i)).val) ≤
    ∑ i, (ScaleBundle (⟨α i, hα i⟩ * Y) (xhat i)).val
  exact le_rfl

/-- Proposition 13.3, p. 314: fixed-share demands aggregate to demand for the constructed
representative utility, from primitive utility assumptions. -/
theorem proposition_13_3 {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1) (hu : ∀ i, Continuous (u i))
    (hn : ∀ i x, 0 ≤ u i x) (hpos : ∀ i, ∃ z, 0 < u i z)
    (hh : ∀ i a x, u i (ScaleBundle a x) = (a : ℝ) * u i x)
    (p : PositivePrices k) (Y : ℝ≥0) {d : ι → NonnegativeOrthant k}
    (hd : ∀ i, d i ∈ MarshallianDemand (u i) p (⟨α i, hα i⟩ * Y)) :
    aggregateBundle d ∈ MarshallianDemand (representativeUtility α u) p Y := by
  choose xhat hxhat using fun i => proposition_3_1b (hu i) p 1
  have hfeas : aggregateBundle d ∈ BudgetSet p Y := by
    change Expenditure p (aggregateBundle d) ≤ (Y : ℝ)
    rw [allocation_expenditure_sum]
    calc
      _ ≤ ∑ i, α i * (Y : ℝ) := Finset.sum_le_sum (fun i _ => (hd i).1)
      _ = (Y : ℝ) := by rw [← Finset.sum_mul, hsα, one_mul]
  refine ⟨hfeas, fun x hx => ?_⟩
  apply (representativeUtility_bound hα hsα hu hn hpos hh hxhat hx).trans
  have he : weightedIncomeProduct α (fun i => u i (xhat i)) (fun i => α i * (Y : ℝ)) =
      allocationProduct α u d := by
    apply Finset.prod_congr rfl
    intro i _
    rw [homogeneous_demand_value (hh i) (hxhat i) (hd i)]
    rfl
  rw [he]
  exact allocationProduct_le_representative hα hu p (show d ∈ allocationBundles
    (aggregateBundle d) from (by change (∑ i, (d i).val) ≤ ∑ i, (d i).val; exact le_rfl))

/-- Problem 13.4(b): the entire ambient demand correspondence scales from unit income, including
the zero-income endpoint. -/
theorem problem_13_4b_correspondence {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hc : Continuous u) (hu : ∀ a x, u (ScaleBundle a x) = (a : ℝ) * u x)
    (p : PositivePrices k) (Y : ℝ≥0) :
    ambientDemand u p Y = (Y : ℝ) • ambientDemand u p 1 :=
  ambientDemand_income_scale hc (homothetic_of_homogeneous hu) p Y

/-- The aggregate of share-scaled unit-income budget-feasible bundles fits the aggregate budget. -/
theorem scaledAggregate_feasible {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1)
    {p : PositivePrices k} (Y : ℝ≥0) {xhat : ι → NonnegativeOrthant k}
    (hxhat : ∀ i, xhat i ∈ BudgetSet p 1) :
    aggregateBundle (fun i => ScaleBundle (⟨α i, hα i⟩ * Y) (xhat i)) ∈ BudgetSet p Y := by
  change Expenditure p _ ≤ (Y : ℝ)
  rw [allocation_expenditure_sum]
  calc
    _ ≤ ∑ i, α i * (Y : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [expenditure_scaleBundle]
      exact mul_le_of_le_one_right (mul_nonneg (hα i) Y.property) (hxhat i)
    _ = _ := by rw [← Finset.sum_mul, hsα, one_mul]

/-- Problem 13.4(d): compare the prescribed product, the utility of its aggregate, and the
utility of any representative maximizer. -/
theorem problem_13_4d {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1) (hu : ∀ i, Continuous (u i))
    {p : PositivePrices k} {Y : ℝ≥0} {xhat : ι → NonnegativeOrthant k}
    (hxhat : ∀ i, xhat i ∈ BudgetSet p 1) {x0 : NonnegativeOrthant k}
    (hx0 : x0 ∈ MarshallianDemand (representativeUtility α u) p Y) :
    representativeUtility α u
        (aggregateBundle (fun i => ScaleBundle (⟨α i, hα i⟩ * Y) (xhat i))) ≤
      representativeUtility α u x0 ∧
    allocationProduct α u (fun i => ScaleBundle (⟨α i, hα i⟩ * Y) (xhat i)) ≤
      representativeUtility α u
        (aggregateBundle (fun i => ScaleBundle (⟨α i, hα i⟩ * Y) (xhat i))) :=
  ⟨hx0.2 _ (scaledAggregate_feasible hα hsα Y hxhat),
    scaledAllocation_le_representative hα hu p Y xhat⟩

/-- Problem 13.4(e): the prescribed aggregate reaches the same representative utility as any
maximizing bundle. -/
theorem problem_13_4e {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1) (hu : ∀ i, Continuous (u i))
    (hn : ∀ i x, 0 ≤ u i x) (hpos : ∀ i, ∃ z, 0 < u i z)
    (hh : ∀ i a x, u i (ScaleBundle a x) = (a : ℝ) * u i x)
    {p : PositivePrices k} (Y : ℝ≥0) {xhat : ι → NonnegativeOrthant k}
    (hxhat : ∀ i, xhat i ∈ MarshallianDemand (u i) p 1) {x0 : NonnegativeOrthant k}
    (hx0 : x0 ∈ MarshallianDemand (representativeUtility α u) p Y) :
    representativeUtility α u x0 = representativeUtility α u
      (aggregateBundle (fun i => ScaleBundle (⟨α i, hα i⟩ * Y) (xhat i))) := by
  have hd := proposition_13_3 hα hsα hu hn hpos hh p Y
    (fun i => (problem_13_4b (hh i) (hxhat i) (⟨α i, hα i⟩ * Y)).1)
  exact le_antisymm (hd.2 x0 hx0.1) (hx0.2 _ hd.1)

/-- Degree-one individual utilities and weights summing to one make the allocation product
degree-one homogeneous. -/
theorem allocationProduct_scale {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1) (hn : ∀ i x, 0 ≤ u i x)
    (hh : ∀ i a x, u i (ScaleBundle a x) = (a : ℝ) * u i x)
    (c : ℝ≥0) (a : ι → NonnegativeOrthant k) :
    allocationProduct α u (fun i => ScaleBundle c (a i)) = (c : ℝ) * allocationProduct α u a := by
  unfold allocationProduct
  have hterm : ∀ i, (u i (ScaleBundle c (a i))) ^ α i =
      (c : ℝ) ^ α i * (u i (a i)) ^ α i := by
    intro i
    rw [hh]
    exact Real.mul_rpow (x := (c : ℝ)) c.property (hn i (a i))
  simp only [hterm]
  rw [Finset.prod_mul_distrib]
  have hp : ∏ i, (c : ℝ) ^ α i = (c : ℝ) := by
    calc
      _ = (c : ℝ) ^ (∑ i, α i) :=
        (Real.rpow_sum_of_nonneg (a := (c : ℝ)) c.property (fun i _ => hα i)).symm
      _ = _ := by rw [hsα, Real.rpow_one]
  exact congrArg (fun r : ℝ => r * ∏ i, (u i (a i)) ^ α i) hp

/-- Scaling all individual bundles and aggregate resources by the same nonnegative scalar
preserves feasibility. -/
theorem allocation_scale_feasible {ι : Type*} [Fintype ι] {k : ℕ}
    {x : NonnegativeOrthant k} {a : ι → NonnegativeOrthant k}
    (ha : a ∈ allocationBundles x) (c : ℝ≥0) :
    (fun i => ScaleBundle c (a i)) ∈ allocationBundles (ScaleBundle c x) := by
  intro j
  change (∑ i, (ScaleBundle c (a i)).val) j ≤ (c : ℝ) * x.val j
  simp only [Finset.sum_apply, ScaleBundle, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (by simpa only [Finset.sum_apply] using ha j) c.property

/-- The constructed representative utility is degree-one homogeneous at every positive scale. -/
theorem representativeUtility_scale_pos {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1) (hu : ∀ i, Continuous (u i))
    (hn : ∀ i x, 0 ≤ u i x)
    (hh : ∀ i a x, u i (ScaleBundle a x) = (a : ℝ) * u i x)
    (p : PositivePrices k) (x : NonnegativeOrthant k) {c : ℝ≥0} (hc : 0 < c) :
    representativeUtility α u (ScaleBundle c x) = (c : ℝ) * representativeUtility α u x := by
  obtain ⟨a, ha, he, _⟩ := representativeUtility_attained hα hu p x
  obtain ⟨b, hb, hf, _⟩ := representativeUtility_attained hα hu p (ScaleBundle c x)
  apply le_antisymm
  · have hbinv := allocation_scale_feasible hb c⁻¹
    rw [scaleBundle_inv hc.ne'] at hbinv
    have hle := allocationProduct_le_representative hα hu p hbinv
    have hscaled := mul_le_mul_of_nonneg_left hle c.property
    have hscale := allocationProduct_scale hα hsα hn hh c (fun i => ScaleBundle c⁻¹ (b i))
    have hid : (fun i => ScaleBundle c (ScaleBundle c⁻¹ (b i))) = b := by
      funext i
      rw [← scaleBundle_mul, mul_inv_cancel₀ hc.ne', scaleBundle_one]
    rw [hid] at hscale
    exact hf.trans_le (hscale.trans_le hscaled)
  · rw [he, ← allocationProduct_scale hα hsα hn hh]
    exact allocationProduct_le_representative hα hu p (allocation_scale_feasible ha c)

/-- The unnumbered consequence on p. 314: the constructed representative preferences are
homothetic, including zero scaling. -/
theorem representativeUtility_homothetic {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1) (hu : ∀ i, Continuous (u i))
    (hn : ∀ i x, 0 ≤ u i x)
    (hh : ∀ i a x, u i (ScaleBundle a x) = (a : ℝ) * u i x)
    (p : PositivePrices k) : HomotheticPreference (UtilityPref (representativeUtility α u)) := by
  intro x z c hxz
  change representativeUtility α u (ScaleBundle c z) ≤ representativeUtility α u (ScaleBundle c x)
  by_cases hc : c = 0
  · subst c
    simp only [scaleBundle_zero_scalar, le_refl]
  · rw [representativeUtility_scale_pos hα hsα hu hn hh p z (pos_iff_ne_zero.mpr hc),
      representativeUtility_scale_pos hα hsα hu hn hh p x (pos_iff_ne_zero.mpr hc)]
    exact mul_le_mul_of_nonneg_left hxz c.property

/-- A degree-one homogeneous utility is zero at the origin. -/
theorem homogeneous_utility_zero {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hh : ∀ a x, u (ScaleBundle a x) = (a : ℝ) * u x) : u (ZeroBundle k) = 0 := by
  have h := hh 0 (ZeroBundle k)
  simpa only [scaleBundle_zero_scalar, NNReal.coe_zero, zero_mul] using h

/-- Proposition 13.3 with the book's original preference assumptions: every bundle is weakly
above zero and some bundle is strictly above zero. -/
theorem proposition_13_3_preferences {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → ℝ} {u : ι → NonnegativeOrthant k → ℝ}
    {r : ι → NonnegativeOrthant k → NonnegativeOrthant k → Prop}
    (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1) (hu : ∀ i, Continuous (u i))
    (hr : ∀ i, Represents (u i) (r i)) (hzero : ∀ i x, r i x (ZeroBundle k))
    (hstrict : ∀ i, ∃ z, Strict (r i) z (ZeroBundle k))
    (hh : ∀ i a x, u i (ScaleBundle a x) = (a : ℝ) * u i x)
    (p : PositivePrices k) (Y : ℝ≥0) {d : ι → NonnegativeOrthant k}
    (hd : ∀ i, d i ∈ PrefChoice (r i) (BudgetSet p (⟨α i, hα i⟩ * Y))) :
    aggregateBundle d ∈ MarshallianDemand (representativeUtility α u) p Y := by
  have hz : ∀ i, u i (ZeroBundle k) = 0 := fun i => homogeneous_utility_zero (hh i)
  have hn : ∀ i x, 0 ≤ u i x := by
    intro i x
    have h := (hr i x (ZeroBundle k)).mp (hzero i x)
    rwa [hz i] at h
  have hp : ∀ i, ∃ z, 0 < u i z := by
    intro i
    obtain ⟨z, hweak, hnot⟩ := hstrict i
    refine ⟨z, ?_⟩
    have h := not_le.mp (fun h => hnot ((hr i (ZeroBundle k) z).mpr h))
    rwa [hz i] at h
  apply proposition_13_3 hα hsα hu hn hp hh p Y
  intro i
  exact ⟨(hd i).1, fun z hz => (hr i (d i) z).mp ((hd i).2 z hz)⟩

end Kreps.Aggregation
