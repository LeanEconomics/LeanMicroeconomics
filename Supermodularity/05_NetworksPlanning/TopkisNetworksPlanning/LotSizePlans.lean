/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The dynamic economic lot size model: feasible plans and their extreme points

Topkis, *Supermodularity and Complementarity*, Section 3.5.2, pp. 134-136: the feasible production
vectors of the `k` period problem and Theorem 3.5.2, parts (a) and (b).

Periods are the natural numbers `1, ..., k`, and a production vector of the `k` period problem is a
function `x : ℕ → ℝ` that is zero outside these periods. The problems with different numbers of
periods thus live in one space. The functions `g i` and `h i` are the production and holding costs.

* `inventory`, `feasiblePlans`, `planCost`, `IsOptimalPlan`: the model.
* `LotForm`: the condition in Theorem 3.5.2(a).
* `theorem_3_5_2_a`, `theorem_3_5_2_b`: the extreme points of the set of feasible plans, and an
  optimal plan among them.
* `claim_3_5_compact_convex_not_enough`: a concave function on a compact convex set need not have a
  minimum, so the last step uses that the set of feasible plans has finitely many extreme points.
-/

namespace Topkis.NetworksPlanning

/-! ### The model -/

/-- The **inventory** `z i` at the end of period `i` (Topkis, p. 134), for demands `d`, production
levels `x` and no inventory at the start. -/
def inventory (d x : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 i, (x j - d j)

/-- The set of **feasible production vectors** of the `k` period problem (Topkis, p. 134):
production levels are nonnegative, demand is met in each period, and no inventory remains after
period `k`. -/
def feasiblePlans (d : ℕ → ℝ) (k : ℕ) : Set (ℕ → ℝ) :=
  {x | (∀ t, t ∉ Set.Icc 1 k → x t = 0) ∧ (∀ t, 0 ≤ x t) ∧
    (∀ i ∈ Set.Icc 1 k, 0 ≤ inventory d x i) ∧ inventory d x k = 0}

/-- The **total cost** of a production vector in the `k` period problem (Topkis, p. 134). -/
def planCost (g h : ℕ → ℝ → ℝ) (d : ℕ → ℝ) (k : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 k, g i (x i) + ∑ i ∈ Finset.Icc 1 k, h i (inventory d x i)

/-- An **optimal production vector** of the `k` period problem. -/
def IsOptimalPlan (g h : ℕ → ℝ → ℝ) (d : ℕ → ℝ) (k : ℕ) (x : ℕ → ℝ) : Prop :=
  x ∈ feasiblePlans d k ∧ ∀ y ∈ feasiblePlans d k, planCost g h d k x ≤ planCost g h d k y

/-- The condition of Theorem 3.5.2(a) (Topkis, p. 135): if production is positive in period `i`,
then no inventory is on hand at the start of period `i`, and production in period `i` is the total
demand of the periods `i, ..., i'` for some `i' ≤ k`. -/
def LotForm (d : ℕ → ℝ) (k : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ i ∈ Set.Icc 1 k, 0 < x i →
    inventory d x (i - 1) = 0 ∧ ∃ i' ∈ Set.Icc i k, x i = ∑ j ∈ Finset.Icc i i', d j

/-! ### Inventories -/

/-- No inventory at the start. -/
theorem inventory_zero (d x : ℕ → ℝ) : inventory d x 0 = 0 := by simp [inventory]

/-- The inventory balance between the ends of the periods `a` and `b`. -/
theorem inventory_add (d x : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    inventory d x b = inventory d x a + ∑ j ∈ Finset.Ico (a + 1) (b + 1), (x j - d j) := by
  have h : ∀ i, Finset.Icc 1 i = Finset.Ico 1 (i + 1) := fun i => by
    ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [inventory, inventory, h, h, Finset.sum_Ico_consecutive _ (by omega) (by omega)]

/-- **Inventory balance** (Topkis, p. 134): `z i = z (i - 1) + x i - d i`. -/
theorem claim_3_5_inventory_balance (d x : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) :
    inventory d x i = inventory d x (i - 1) + x i - d i := by
  rw [inventory_add d x (show i - 1 ≤ i by omega), show i - 1 + 1 = i by omega]
  simp only [Nat.Ico_succ_singleton, Finset.sum_singleton]
  ring

/-- Inventories depend on production up to the period only. -/
theorem inventory_congr {d x y : ℕ → ℝ} {i : ℕ} (h : ∀ t ∈ Set.Icc 1 i, x t = y t) :
    inventory d x i = inventory d y i :=
  Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_Icc.1 hj)]

/-- Inventories of a weighted average of two plans. -/
theorem inventory_combo (d x y : ℕ → ℝ) {a b : ℝ} (hab : a + b = 1) (i : ℕ) :
    inventory d (a • x + b • y) i = a * inventory d x i + b * inventory d y i := by
  simp only [inventory, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (d j) * hab

/-- Production in a period between two ends of periods without inventory, if there is no production
in the later periods up to the second one. -/
theorem lot_eq_demand {d x : ℕ → ℝ} {i i' : ℕ} (hi : 1 ≤ i) (hii : i ≤ i')
    (h1 : inventory d x (i - 1) = 0) (h2 : inventory d x i' = 0)
    (h3 : ∀ t ∈ Set.Ioc i i', x t = 0) : x i = ∑ j ∈ Finset.Icc i i', d j := by
  have h := inventory_add d x (show i - 1 ≤ i' by omega)
  rw [h1, h2, show i - 1 + 1 = i by omega, Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_Ico.2 (by omega)) fun j hj hne =>
      h3 j (by have := Finset.mem_Ico.1 hj; exact ⟨by omega, by omega⟩)] at h
  have h4 : Finset.Icc i i' = Finset.Ico i (i' + 1) := by
    ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [h4]
  linarith

/-- A plan that produces only when there is no inventory produces, in each period `i` with positive
production, for the periods up to the next one with production. -/
theorem lot_block {d x : ℕ → ℝ} {k : ℕ} (hx : x ∈ feasiblePlans d k)
    (hz : ∀ i ∈ Set.Icc 1 k, 0 < x i → inventory d x (i - 1) = 0) {i : ℕ} (hi : i ∈ Set.Icc 1 k) :
    ∃ i' ∈ Set.Icc i k, inventory d x i' = 0 ∧ ∀ t ∈ Set.Ioc i i', x t = 0 := by
  classical
  by_cases hex : ∃ m, i < m ∧ m ≤ k ∧ 0 < x m
  · obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
    refine ⟨Nat.find hex - 1, ⟨by omega, by omega⟩, hz _ ⟨by omega, h2⟩ h3, fun t ht => ?_⟩
    have h4 := Nat.find_min hex (m := t) (by have := ht.2; omega)
    by_contra hne
    exact h4 ⟨ht.1, by have := ht.2; omega, (hx.2.1 t).lt_of_ne' hne⟩
  · refine ⟨k, ⟨hi.2, le_rfl⟩, hx.2.2.2, fun t ht => ?_⟩
    by_contra hne
    exact hex ⟨t, ht.1, ht.2, (hx.2.1 t).lt_of_ne' hne⟩

/-- The condition of Theorem 3.5.2(a) says only that production is positive only when no inventory
is on hand: the size of the lots then follows. -/
theorem lotForm_iff {d x : ℕ → ℝ} {k : ℕ} (hx : x ∈ feasiblePlans d k) :
    LotForm d k x ↔ ∀ i ∈ Set.Icc 1 k, 0 < x i → inventory d x (i - 1) = 0 := by
  refine ⟨fun h i hi hpos => (h i hi hpos).1, fun h i hi hpos => ⟨h i hi hpos, ?_⟩⟩
  obtain ⟨i', h1, h2, h3⟩ := lot_block hx h hi
  exact ⟨i', h1, lot_eq_demand hi.1 h1.1 (h i hi hpos) h2 h3⟩

/-- Inventories are nonnegative at the end of every period up to `k`, also at the start. -/
theorem inventory_nonneg {d x : ℕ → ℝ} {k : ℕ} (hx : x ∈ feasiblePlans d k) {m : ℕ} (hm : m ≤ k) :
    0 ≤ inventory d x m := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · rw [inventory_zero]
  · exact hx.2.2.1 m ⟨h, hm⟩

/-! ### The set of feasible plans -/

/-- The set of feasible production vectors is convex. -/
theorem feasiblePlans_convex (d : ℕ → ℝ) (k : ℕ) : Convex ℝ (feasiblePlans d k) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun t ht => ?_, fun t => ?_, fun i hi => ?_, ?_⟩
  · simp [hx.1 t ht, hy.1 t ht]
  · exact add_nonneg (mul_nonneg ha (hx.2.1 t)) (mul_nonneg hb (hy.2.1 t))
  · rw [inventory_combo d x y hab]
    exact add_nonneg (mul_nonneg ha (hx.2.2.1 i hi)) (mul_nonneg hb (hy.2.2.1 i hi))
  · rw [inventory_combo d x y hab, hx.2.2.2, hy.2.2.2]
    simp

/-- The set of feasible production vectors is nonempty: produce the demand of each period. -/
theorem feasiblePlans_nonempty {d : ℕ → ℝ} {k : ℕ} (hd : ∀ i ∈ Set.Icc 1 k, 0 < d i) :
    (feasiblePlans d k).Nonempty := by
  classical
  have h : ∀ i ≤ k, inventory d (fun t => if t ∈ Set.Icc 1 k then d t else 0) i = 0 :=
    fun i hi => Finset.sum_eq_zero fun j hj => by
      have hj' := Finset.mem_Icc.1 hj
      have : j ∈ Set.Icc 1 k := ⟨hj'.1, hj'.2.trans hi⟩
      simp only [this, ↓reduceIte, sub_self]
  refine ⟨fun t => if t ∈ Set.Icc 1 k then d t else 0, fun t ht => ?_, fun t => ?_,
    fun i hi => (h i hi.2).ge, h k le_rfl⟩
  · simp only [ht, ↓reduceIte]
  · dsimp only
    split_ifs with ht
    · exact (hd t ht).le
    · exact le_rfl

/-- Each production level of a feasible plan is at most the total demand. -/
theorem feasiblePlans_le {d x : ℕ → ℝ} {k : ℕ} (hx : x ∈ feasiblePlans d k) (t : ℕ) :
    x t ≤ ∑ j ∈ Finset.Icc 1 k, d j := by
  have h1 : ∑ j ∈ Finset.Icc 1 k, x j = ∑ j ∈ Finset.Icc 1 k, d j := by
    have h := hx.2.2.2
    rw [inventory, Finset.sum_sub_distrib] at h
    linarith
  rw [← h1]
  by_cases ht : t ∈ Set.Icc 1 k
  · exact Finset.single_le_sum (fun j _ => hx.2.1 j) (Finset.mem_Icc.2 ht)
  · rw [hx.1 t ht]
    exact Finset.sum_nonneg fun j _ => hx.2.1 j

/-- The set of feasible production vectors is compact. -/
theorem feasiblePlans_isCompact (d : ℕ → ℝ) (k : ℕ) : IsCompact (feasiblePlans d k) := by
  have hinv : ∀ i, Continuous fun x : ℕ → ℝ => inventory d x i := fun i =>
    continuous_finsetSum _ fun j _ => (continuous_apply j).sub continuous_const
  have hcl : IsClosed (feasiblePlans d k) := by
    have : feasiblePlans d k = (⋂ t, ⋂ _ : t ∉ Set.Icc 1 k, {x | x t = 0}) ∩
        ((⋂ t, {x | 0 ≤ x t}) ∩ ((⋂ i, ⋂ _ : i ∈ Set.Icc 1 k, {x | 0 ≤ inventory d x i}) ∩
          {x | inventory d x k = 0})) := by
      ext x
      simp only [feasiblePlans, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [this]
    refine (isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply t) continuous_const).inter
      ((isClosed_iInter fun t => isClosed_le continuous_const (continuous_apply t)).inter
      ((isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_le continuous_const (hinv i)).inter (isClosed_eq (hinv k) continuous_const)))
  refine (isCompact_univ_pi (X := fun _ : ℕ => ℝ) fun _ : ℕ =>
    isCompact_Icc (a := (0 : ℝ)) (b := ∑ j ∈ Finset.Icc 1 k, d j)).of_isClosed_subset hcl ?_
  exact fun x hx t _ => ⟨hx.2.1 t, feasiblePlans_le hx t⟩

/-! ### Extreme points -/

/-- **Extreme points** (Topkis, p. 135): the book's definition is Mathlib's `Set.extremePoints`. -/
theorem claim_3_5_extremePoint_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {x : E} :
    x ∈ X.extremePoints ℝ ↔ x ∈ X ∧ ¬∃ y ∈ X, ∃ z ∈ X, y ≠ z ∧
      ∃ α : ℝ, 0 < α ∧ α < 1 ∧ x = α • y + (1 - α) • z := by
  rw [mem_extremePoints]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro h ⟨y, hy, z, hz, hne, α, h0, h1, rfl⟩
    have h2 : α • y + (1 - α) • z ∈ openSegment ℝ y z :=
      ⟨α, 1 - α, h0, sub_pos.2 h1, by ring, rfl⟩
    have h3 := h y hy z hz h2
    exact hne (h3.1.trans h3.2.symm)
  · rintro h y hy z hz ⟨a, b, ha, hb, hab, rfl⟩
    have h1 : y = z := by
      by_contra hne
      exact h ⟨y, hy, z, hz, hne, a, ha, by linarith, by rw [← hab]; simp⟩
    subst h1
    rw [← add_smul, hab, one_smul]
    exact ⟨rfl, rfl⟩

/-- Shifting `δ` units of production from period `i₀` to a later period `i`. -/
def shiftPlan (x : ℕ → ℝ) (i₀ i : ℕ) (δ : ℝ) : ℕ → ℝ :=
  fun t => x t + δ * ((if t = i then 1 else 0) - if t = i₀ then 1 else 0)

/-- Inventories after a shift of production: they change between the two periods only. -/
theorem inventory_shiftPlan (d x : ℕ → ℝ) {i₀ i : ℕ} (δ : ℝ) (h0 : 1 ≤ i₀) (hi : i₀ < i) (m : ℕ) :
    inventory d (shiftPlan x i₀ i δ) m =
      inventory d x m - if i₀ ≤ m ∧ m < i then δ else 0 := by
  have h1 : inventory d (shiftPlan x i₀ i δ) m = inventory d x m +
      δ * ((∑ j ∈ Finset.Icc 1 m, if j = i then (1 : ℝ) else 0) -
        ∑ j ∈ Finset.Icc 1 m, if j = i₀ then (1 : ℝ) else 0) := by
    simp only [inventory, shiftPlan, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_Icc]
  split_ifs <;> first | (exfalso; omega) | ring

/-- A small shift of production from an earlier period keeps the plan feasible when inventory is
carried between the two periods. -/
theorem shiftPlan_mem {d x : ℕ → ℝ} {k i₀ i : ℕ} (hx : x ∈ feasiblePlans d k) (h0 : 1 ≤ i₀)
    (hi : i₀ < i) (hik : i ≤ k) {δ : ℝ} (h1 : -δ ≤ x i) (h2 : δ ≤ x i₀)
    (h3 : ∀ m, i₀ ≤ m → m < i → δ ≤ inventory d x m) : shiftPlan x i₀ i δ ∈ feasiblePlans d k := by
  refine ⟨fun t ht => ?_, fun t => ?_, fun m hm => ?_, ?_⟩
  · have h4 : t ≠ i := fun h => ht ⟨by omega, by omega⟩
    have h5 : t ≠ i₀ := fun h => ht ⟨by omega, by omega⟩
    simp [shiftPlan, h4, h5, hx.1 t ht]
  · have h4 := hx.2.1 t
    unfold shiftPlan
    rcases eq_or_ne t i with rfl | h5
    · simp only [↓reduceIte, hi.ne']
      linarith
    · rcases eq_or_ne t i₀ with rfl | h6
      · simp only [↓reduceIte, h5]
        linarith
      · simp only [h5, h6, ↓reduceIte]
        linarith
  · rw [inventory_shiftPlan d x δ h0 hi]
    split_ifs with h
    · linarith [h3 m h.1 h.2]
    · linarith [hx.2.2.1 m hm]
  · rw [inventory_shiftPlan d x δ h0 hi, hx.2.2.2]
    split_ifs with h
    · omega
    · simp

/-- An extreme point produces only when no inventory is on hand. -/
theorem lotForm_of_extreme {d x : ℕ → ℝ} {k : ℕ} (hd : ∀ i ∈ Set.Icc 1 k, 0 < d i)
    (hx : x ∈ (feasiblePlans d k).extremePoints ℝ) {i : ℕ} (hi : i ∈ Set.Icc 1 k)
    (hpos : 0 < x i) : inventory d x (i - 1) = 0 := by
  classical
  obtain ⟨hxf, hext⟩ := mem_extremePoints.1 hx
  by_contra hne
  obtain ⟨hi1, hik⟩ := hi
  have hz : 0 < inventory d x (i - 1) := (inventory_nonneg hxf (by omega)).lt_of_ne' hne
  have hdem : ∀ m, m ≤ i - 1 → (∀ t, m < t → t ≤ i - 1 → x t = 0) →
      inventory d x (i - 1) ≤ inventory d x m := fun m hm h0 => by
    rw [inventory_add d x hm]
    have : ∑ j ∈ Finset.Ico (m + 1) (i - 1 + 1), (x j - d j) ≤ 0 :=
      Finset.sum_nonpos fun j hj => by
        have hj' := Finset.mem_Ico.1 hj
        rw [h0 j (by omega) (by omega)]
        linarith [hd j ⟨by omega, by omega⟩]
    linarith
  obtain ⟨i₀, h1, h2⟩ : ∃ i₀, (1 ≤ i₀ ∧ i₀ ≤ i - 1 ∧ 0 < x i₀) ∧
      ∀ t, i₀ < t → t ≤ i - 1 → x t = 0 := by
    have hne' : ((Finset.Icc 1 (i - 1)).filter fun t => 0 < x t).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hem
      have := hdem 0 (Nat.zero_le _) fun t h1 h2 =>
        ((hxf.2.1 t).eq_of_not_lt (hem (Finset.mem_Icc.2 ⟨h1, h2⟩))).symm
      rw [inventory_zero] at this
      linarith
    obtain ⟨M, hM⟩ : ∃ M, M = Finset.max' _ hne' := ⟨_, rfl⟩
    have hmem := Finset.max'_mem _ hne'
    rw [← hM, Finset.mem_filter, Finset.mem_Icc] at hmem
    refine ⟨M, ⟨hmem.1.1, hmem.1.2, hmem.2⟩, fun t ht1 ht2 => ?_⟩
    by_contra hxt
    have hmt : t ∈ (Finset.Icc 1 (i - 1)).filter fun t => 0 < x t := Finset.mem_filter.2
      ⟨Finset.mem_Icc.2 ⟨by omega, ht2⟩, (hxf.2.1 t).lt_of_ne' hxt⟩
    have := Finset.le_max' _ t hmt
    omega
  obtain ⟨h1a, h1b, h1c⟩ := h1
  have hinv : ∀ m, i₀ ≤ m → m < i → inventory d x (i - 1) ≤ inventory d x m := fun m hm hm' =>
    hdem m (by omega) fun t ht => h2 t (by omega)
  obtain ⟨ε, hε, he1, he2, he3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ x i ∧ ε ≤ x i₀ ∧
      ε ≤ inventory d x (i - 1) :=
    ⟨min (min (x i) (x i₀)) (inventory d x (i - 1)), lt_min (lt_min hpos h1c) hz,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have hp := shiftPlan_mem (δ := ε) hxf h1a (show i₀ < i by omega) hik (by linarith) he2
    fun m hm hm' => he3.trans (hinv m hm hm')
  have hm := shiftPlan_mem (δ := -ε) hxf h1a (show i₀ < i by omega) hik (by linarith)
    (by linarith) fun m hm hm' => by linarith [hinv m hm hm']
  have hseg : x ∈ openSegment ℝ (shiftPlan x i₀ i ε) (shiftPlan x i₀ i (-ε)) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext t
    simp only [shiftPlan, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h := congrFun (hext _ hp _ hm hseg).1 i
  simp only [shiftPlan, ↓reduceIte, show i ≠ i₀ by omega] at h
  linarith

/-- **Theorem 3.5.2(a)** (Topkis, p. 135): a feasible production vector is an extreme point of the
set of feasible production vectors if and only if positive production in a period `i` implies that
no inventory is on hand at the start of `i` and that production in `i` is the total demand of the
periods `i, ..., i'` for some `i' ≤ k`. (The cost functions play no part.) -/
theorem theorem_3_5_2_a {d x : ℕ → ℝ} {k : ℕ} (hd : ∀ i ∈ Set.Icc 1 k, 0 < d i)
    (hx : x ∈ feasiblePlans d k) :
    x ∈ (feasiblePlans d k).extremePoints ℝ ↔ LotForm d k x := by
  rw [lotForm_iff hx]
  refine ⟨fun h i hi hpos => lotForm_of_extreme hd h hi hpos, fun hz => ?_⟩
  have key : ∀ y ∈ feasiblePlans d k, ∀ z ∈ feasiblePlans d k, ∀ a b : ℝ, 0 < a → 0 < b →
      a + b = 1 → a • y + b • z = x → y = x := by
    rintro y hy z hz' a b ha hb hab hxe
    have hzero : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → a * u + b * v = 0 → u = 0 := fun u v hu hv h => by
      have h1 := mul_nonneg ha.le hu
      have h2 := mul_nonneg hb.le hv
      exact (mul_eq_zero.1 (le_antisymm (by linarith) h1)).resolve_left ha.ne'
    have hx0 : ∀ t, x t = 0 → y t = 0 := fun t ht => by
      refine hzero _ _ (hy.2.1 t) (hz'.2.1 t) ?_
      rw [← ht, ← hxe]
      simp
    have hz0 : ∀ m ≤ k, inventory d x m = 0 → inventory d y m = 0 := fun m hm h => by
      refine hzero _ _ (inventory_nonneg hy hm) (inventory_nonneg hz' hm) ?_
      rw [← inventory_combo d y z hab, hxe, h]
    ext t
    by_cases ht : t ∈ Set.Icc 1 k
    · rcases (hx.2.1 t).eq_or_lt with h | hpos
      · rw [hx0 t h.symm, h]
      · obtain ⟨i', h1, h2, h3⟩ := lot_block hx hz ht
        have h4 := hz t ht hpos
        have htk := ht.2
        rw [lot_eq_demand ht.1 h1.1 h4 h2 h3, lot_eq_demand ht.1 h1.1
          (hz0 (t - 1) (by omega) h4) (hz0 i' h1.2 h2) fun s hs => hx0 s (h3 s hs)]
    · rw [hx.1 t ht, hy.1 t ht]
  refine mem_extremePoints.2 ⟨hx, ?_⟩
  rintro y hy z hz' ⟨a, b, ha, hb, hab, hxe⟩
  exact ⟨key y hy z hz' a b ha hb hab hxe,
    key z hz' y hy b a hb ha (by rw [add_comm, hab]) (by rw [add_comm, hxe])⟩

/-- An extreme point is determined by the periods with positive production, so there are finitely
many extreme points. -/
theorem extremePlans_finite {d : ℕ → ℝ} {k : ℕ} (hd : ∀ i ∈ Set.Icc 1 k, 0 < d i) :
    ((feasiblePlans d k).extremePoints ℝ).Finite := by
  classical
  refine Set.Finite.of_finite_image (f := fun x : ℕ → ℝ => (Finset.Icc 1 k).filter fun t => 0 < x t)
    ((Finset.Icc 1 k).powerset.finite_toSet.subset ?_) ?_
  · rintro _ ⟨x, -, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _))
  · intro x hx y hy hxy
    have hsupp : ∀ t ∈ Set.Icc 1 k, 0 < x t ↔ 0 < y t := fun t ht => by
      have h := Finset.ext_iff.1 hxy t
      simpa only [Finset.mem_filter, Finset.mem_Icc.2 ht, true_and] using h
    have hm := feasiblePlans_convex d k hx.1 hy.1 (a := 1 / 2) (b := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num)
    have hext := (theorem_3_5_2_a hd hm).2 ((lotForm_iff hm).2 fun i hi hpos => by
      have h1 : 0 < x i := by
        by_contra h
        have h2 := (hsupp i hi).not.1 h
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpos
        linarith
      rw [inventory_combo d x y (by norm_num), lotForm_of_extreme hd hx hi h1,
        lotForm_of_extreme hd hy hi ((hsupp i hi).1 h1)]
      simp)
    have h := (mem_extremePoints.1 hext).2 x hx.1 y hy.1
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    exact h.1.trans h.2.symm

/-- The set of feasible production vectors is the convex hull of its extreme points. -/
theorem feasiblePlans_eq_convexHull {d : ℕ → ℝ} {k : ℕ} (hd : ∀ i ∈ Set.Icc 1 k, 0 < d i) :
    convexHull ℝ ((feasiblePlans d k).extremePoints ℝ) = feasiblePlans d k := by
  have h := closure_convexHull_extremePoints (feasiblePlans_isCompact d k)
    (feasiblePlans_convex d k)
  rwa [((extremePlans_finite hd).isClosed_convexHull ℝ).closure_eq] at h

/-! ### Optimal plans -/

/-- The total cost is concave on the set of feasible production vectors. -/
theorem planCost_concaveOn {g h : ℕ → ℝ → ℝ} (d : ℕ → ℝ) {k : ℕ}
    (hg : ∀ i ∈ Set.Icc 1 k, ConcaveOn ℝ (Set.Ici 0) (g i))
    (hh : ∀ i ∈ Set.Icc 1 k, ConcaveOn ℝ (Set.Ici 0) (h i)) :
    ConcaveOn ℝ (feasiblePlans d k) (planCost g h d k) := by
  refine ⟨feasiblePlans_convex d k, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 : a * ∑ i ∈ Finset.Icc 1 k, g i (x i) + b * ∑ i ∈ Finset.Icc 1 k, g i (y i) ≤
      ∑ i ∈ Finset.Icc 1 k, g i ((a • x + b • y) i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi =>
      (hg i (Finset.mem_Icc.1 hi)).2 (hx.2.1 i) (hy.2.1 i) ha hb hab
  have h2 : a * ∑ i ∈ Finset.Icc 1 k, h i (inventory d x i) +
      b * ∑ i ∈ Finset.Icc 1 k, h i (inventory d y i) ≤
      ∑ i ∈ Finset.Icc 1 k, h i (inventory d (a • x + b • y) i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_Icc.1 hi
    rw [inventory_combo d x y hab]
    exact (hh i hi').2 (hx.2.2.1 i hi') (hy.2.2.1 i hi') ha hb hab
  simp only [planCost, smul_eq_mul]
  linarith

/-- **Theorem 3.5.2(b)** (Topkis, p. 135): with concave production and holding costs there is an
optimal production vector that is an extreme point of the set of feasible production vectors. -/
theorem theorem_3_5_2_b {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {k : ℕ} (hd : ∀ i ∈ Set.Icc 1 k, 0 < d i)
    (hg : ∀ i ∈ Set.Icc 1 k, ConcaveOn ℝ (Set.Ici 0) (g i))
    (hh : ∀ i ∈ Set.Icc 1 k, ConcaveOn ℝ (Set.Ici 0) (h i)) :
    ∃ x, IsOptimalPlan g h d k x ∧ x ∈ (feasiblePlans d k).extremePoints ℝ := by
  have hne : ((feasiblePlans d k).extremePoints ℝ).Nonempty :=
    (feasiblePlans_isCompact d k).extremePoints_nonempty (feasiblePlans_nonempty hd)
  obtain ⟨x, hx, hmin⟩ := Set.exists_min_image _ (planCost g h d k) (extremePlans_finite hd) hne
  refine ⟨x, ⟨hx.1, fun y hy => ?_⟩, hx⟩
  rw [← feasiblePlans_eq_convexHull hd] at hy
  obtain ⟨e, he, hle⟩ := (planCost_concaveOn d hg hh).exists_le_of_mem_convexHull
    extremePoints_subset hy
  exact (hmin e he).trans hle

/-- **Theorem 3.5.2(b)**, second statement (Topkis, p. 135): each optimal production vector that is
an extreme point satisfies the condition of part (a). -/
theorem theorem_3_5_2_b_form {d x : ℕ → ℝ} {k : ℕ} (hd : ∀ i ∈ Set.Icc 1 k, 0 < d i)
    (hx : x ∈ (feasiblePlans d k).extremePoints ℝ) : LotForm d k x :=
  (theorem_3_5_2_a hd hx.1).1 hx

/-- An optimal production vector is an average of optimal extreme points. So if its last period
with positive production is `m`, then the same holds for some optimal extreme point (Topkis,
p. 137, proof of Theorem 3.5.2(e)). -/
theorem optimal_extreme_last {g h : ℕ → ℝ → ℝ} {d y : ℕ → ℝ} {k m : ℕ}
    (hd : ∀ i ∈ Set.Icc 1 k, 0 < d i)
    (hg : ∀ i ∈ Set.Icc 1 k, ConcaveOn ℝ (Set.Ici 0) (g i))
    (hh : ∀ i ∈ Set.Icc 1 k, ConcaveOn ℝ (Set.Ici 0) (h i))
    (hy : IsOptimalPlan g h d k y) (hm : 0 < y m) (hlast : ∀ t, m < t → y t = 0) :
    ∃ x, IsOptimalPlan g h d k x ∧ x ∈ (feasiblePlans d k).extremePoints ℝ ∧ 0 < x m ∧
      ∀ t, m < t → x t = 0 := by
  classical
  obtain ⟨E, hE⟩ := (extremePlans_finite hd).exists_finset_coe
  have hmem : ∀ e ∈ E, e ∈ (feasiblePlans d k).extremePoints ℝ := fun e he => hE ▸ he
  have hyc : y ∈ convexHull ℝ (E : Set (ℕ → ℝ)) := by
    rw [hE, feasiblePlans_eq_convexHull hd]
    exact hy.1
  obtain ⟨w, hw0, hw1, hwy⟩ := Finset.mem_convexHull'.1 hyc
  have hJ := (planCost_concaveOn d hg hh).le_map_sum (t := E) (w := w) (p := fun e => e) hw0 hw1
    fun e he => (hmem e he).1
  rw [hwy] at hJ
  have hsum : ∑ e ∈ E, w e * (planCost g h d k e - planCost g h d k y) ≤ 0 := by
    have : ∑ e ∈ E, w e * (planCost g h d k e - planCost g h d k y) =
        ∑ e ∈ E, w e • planCost g h d k e - planCost g h d k y := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, smul_eq_mul]
    linarith
  have hnn : ∀ e ∈ E, 0 ≤ w e * (planCost g h d k e - planCost g h d k y) := fun e he =>
    mul_nonneg (hw0 e he) (sub_nonneg.2 (hy.2 e (hmem e he).1))
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hsum (Finset.sum_nonneg hnn))
  have hval : ∀ t, y t = ∑ e ∈ E, w e * e t := fun t => by
    rw [← hwy, Finset.sum_apply]
    rfl
  obtain ⟨e, he, hpos⟩ : ∃ e ∈ E, 0 < w e * e m := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_nonpos hcon
    rw [← hval m] at this
    linarith
  have hem := (hmem e he).1.2.1 m
  have hwe : 0 < w e := (hw0 e he).lt_of_ne' fun h0 => by simp [h0] at hpos
  have hcost : planCost g h d k e = planCost g h d k y := by
    have := (mul_eq_zero.1 (hz e he)).resolve_left hwe.ne'
    linarith
  refine ⟨e, ⟨(hmem e he).1, fun z hz' => hcost ▸ hy.2 z hz'⟩, hmem e he,
    hem.lt_of_ne' fun h0 => by simp [h0] at hpos, fun t ht => ?_⟩
  have h1 := hval t
  rw [hlast t ht] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun e' he' =>
    mul_nonneg (hw0 e' he') ((hmem e' he').1.2.1 t)).1 h1.symm e he
  exact (mul_eq_zero.1 h2).resolve_left hwe.ne'

/-! ### Concave functions on compact convex sets -/

/-- A concave function on a nonempty compact convex set need not have a minimum, not even over the
extreme points: the function is `0` inside the unit disc and `-1 / p₁` at the points `p` of the unit
circle with `p₁ > 0`. The existence of an optimal production vector (Topkis, p. 136) therefore
needs a property of the feasible set or of the cost functions beyond compactness, convexity and
concavity; here the set is the convex hull of finitely many points. -/
theorem claim_3_5_compact_convex_not_enough :
    ∃ (X : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ), IsCompact X ∧ Convex ℝ X ∧ X.Nonempty ∧
      ConcaveOn ℝ X f ∧ ¬∃ x ∈ X, ∀ y ∈ X, f x ≤ f y := by
  classical
  have hid : ∀ (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 →
      (a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 =
        a * (x.1 ^ 2 + x.2 ^ 2) + b * (y.1 ^ 2 + y.2 ^ 2) -
          a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := fun x y a b hab => by
    obtain rfl : b = 1 - a := by linarith
    ring
  have hconv : Convex ℝ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul]
    rw [hid x y a b hab]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg (x.1 - y.1))
      (sq_nonneg (x.2 - y.2))), mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  have hf0 : ∀ p : ℝ × ℝ,
      (if p.1 ^ 2 + p.2 ^ 2 = 1 ∧ 0 < p.1 then -(1 / p.1) else 0) ≤ (0 : ℝ) := fun p => by
    split_ifs with h
    · exact neg_nonpos.2 (one_div_nonneg.2 h.2.le)
    · exact le_rfl
  refine ⟨{p | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
    fun p => if p.1 ^ 2 + p.2 ^ 2 = 1 ∧ 0 < p.1 then -(1 / p.1) else 0, ?_, hconv,
    ⟨0, by simp⟩, ⟨hconv, fun x hx y hy a b ha hb hab => ?_⟩, ?_⟩
  · refine (isCompact_Icc (a := ((-1, -1) : ℝ × ℝ)) (b := (1, 1))).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun p hp => ?_
    simp only [Set.mem_ofPred_eq] at hp
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  · rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simp
    rcases hb.eq_or_lt with rfl | hb'
    · obtain rfl : a = 1 := by linarith
      simp
    by_cases h1 : (a • x + b • y).1 ^ 2 + (a • x + b • y).2 ^ 2 = 1
    · have h2 : (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 = 0 := by
        have h3 := hid x y a b hab
        simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h1
        simp only [Set.mem_ofPred_eq] at hx hy
        have h4 : a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) ≤ 0 := by
          nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
        have h5 := mul_pos ha' hb'
        nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
      have h3 : x = y := by
        ext <;> nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
      rw [← h3, ← add_smul, ← add_smul, hab, one_smul, one_smul]
    · simp only [h1, false_and, ↓reduceIte, smul_eq_mul]
      linarith [mul_nonpos_of_nonneg_of_nonpos ha (hf0 x),
        mul_nonpos_of_nonneg_of_nonpos hb (hf0 y)]
  · rintro ⟨x, -, hmin⟩
    obtain ⟨M, hM, hM0⟩ : ∃ M, M = -(if x.1 ^ 2 + x.2 ^ 2 = 1 ∧ 0 < x.1 then -(1 / x.1) else 0) ∧
        (0 : ℝ) ≤ M := ⟨_, rfl, neg_nonneg.2 (hf0 x)⟩
    have ht : (0 : ℝ) < 1 / (M + 1) := by positivity
    have ht1 : 1 / (M + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hs : (1 / (M + 1)) ^ 2 + √(1 - (1 / (M + 1)) ^ 2) ^ 2 = 1 := by
      rw [Real.sq_sqrt (by nlinarith)]
      ring
    have h := hmin (1 / (M + 1), √(1 - (1 / (M + 1)) ^ 2)) hs.le
    simp only [hs, ht, true_and, ↓reduceIte, one_div_one_div] at h
    linarith

end Topkis.NetworksPlanning
