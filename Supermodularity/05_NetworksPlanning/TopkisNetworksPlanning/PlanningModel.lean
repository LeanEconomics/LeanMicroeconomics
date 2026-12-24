/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.Semicontinuity.Basic
import TopkisComparativeStatics.IncreasingSolutions
import TopkisSupermodularFunctions.Algebra
import TopkisSupermodularFunctions.ConvexComposition
import TopkisSupermodularFunctions.Preservation

/-!
# Production planning: the model

Topkis, *Supermodularity and Complementarity*, Section 3.6, pp. 138-141: the multiproduct,
multiperiod production planning problem in terms of cumulative production and cumulative demand.

Periods are the elements of `Fin n` and products those of a finite type `J`. A matrix of cumulative
production levels is a function `X : Fin n → J → ℝ`, and `prevLevel X i` is `X_{i-1}`, with
`X_0 = 0`.

* `feasibleLevels K a b u v D` is the feasible set `S_{u,v,D}` and `planningCost c h X D` the total
  cost `f(X, D)`; `minPlanningCost` is the optimal cost.
* `claim_3_6_reformulation`: the problem in terms of production per period is the same problem.
* `planning_sublattice`, `planning_exists_min` and the lemmas on submodularity are used in the
  proofs of Theorems 3.6.1 and 3.6.2.
-/

namespace Topkis.NetworksPlanning

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

variable {n : ℕ} {J : Type*}

/-! ### The model -/

/-- The cumulative production levels at the end of the previous period, `X_{i-1}`, with `X_0 = 0`
(Topkis, p. 140). -/
def prevLevel (X : Fin n → J → ℝ) (i : Fin n) : J → ℝ :=
  if h : i.val = 0 then 0 else X ⟨i.val - 1, by omega⟩

/-- The **feasible set** `S_{u,v,D}` (Topkis, p. 140): cumulative production is in the constraint
sets `K`, net production in each period is between `a` and `b`, and net inventory `X - D` is between
`v` and `u`. -/
def feasibleLevels (K : Fin n → J → Set ℝ) (a b u v D : Fin n → J → ℝ) :
    Set (Fin n → J → ℝ) :=
  {X | (∀ i j, X i j ∈ K i j) ∧
    (∀ i j, a i j ≤ X i j - prevLevel X i j ∧ X i j - prevLevel X i j ≤ b i j) ∧
    v + D ≤ X ∧ X ≤ u + D}

/-- The **total cost** `f(X, D)` (Topkis, p. 140): production costs `c i j` and combined holding and
penalty costs `h i`. -/
def planningCost [Fintype J] (c : Fin n → J → ℝ → ℝ) (h : Fin n → (J → ℝ) → ℝ)
    (X D : Fin n → J → ℝ) : ℝ :=
  ∑ j, ∑ i, c i j (X i j - prevLevel X i j) + ∑ i, h i (X i - D i)

/-- The **optimal cost** of the firm, the minimum of `f(X, D)` over `S_{u,v,D}` (Topkis, p. 140). -/
noncomputable def minPlanningCost [Fintype J] (K : Fin n → J → Set ℝ) (a b : Fin n → J → ℝ)
    (c : Fin n → J → ℝ → ℝ) (h : Fin n → (J → ℝ) → ℝ) (u v D : Fin n → J → ℝ) : ℝ :=
  sInf ((fun X => planningCost c h X D) '' feasibleLevels K a b u v D)

/-- The set of **optimal cumulative production plans**, `argmin` of `f(X, D)` over `S_{u,v,D}`. -/
def optimalLevels [Fintype J] (K : Fin n → J → Set ℝ) (a b : Fin n → J → ℝ)
    (c : Fin n → J → ℝ → ℝ) (h : Fin n → (J → ℝ) → ℝ) (u v D : Fin n → J → ℝ) :
    Set (Fin n → J → ℝ) :=
  {X | X ∈ feasibleLevels K a b u v D ∧
    ∀ Y ∈ feasibleLevels K a b u v D, planningCost c h X D ≤ planningCost c h Y D}

/-! ### Production per period and cumulative production -/

/-- Cumulative levels: the sum over the first `i` periods (Topkis, p. 140). -/
def cumulative (x : Fin n → J → ℝ) (i : Fin n) (j : J) : ℝ := ∑ k ∈ Finset.Iic i, x k j

/-- Net production in a period is the increment of cumulative production (Topkis, p. 140). -/
theorem claim_3_6_increment (x : Fin n → J → ℝ) (i : Fin n) (j : J) :
    cumulative x i j - prevLevel (cumulative x) i j = x i j := by
  unfold prevLevel
  split_ifs with h
  · have : Finset.Iic i = {i} := by
      ext k
      simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
      omega
    simp [cumulative, this]
  · have : Finset.Iic i = insert i (Finset.Iic (⟨i.val - 1, by omega⟩ : Fin n)) := by
      ext k
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
      omega
    have hi : i ∉ Finset.Iic (⟨i.val - 1, by omega⟩ : Fin n) := by
      simp only [Finset.mem_Iic, Fin.le_def]
      omega
    rw [cumulative, cumulative, this, Finset.sum_insert hi]
    ring

/-- Each matrix is the cumulative production of exactly one production plan, that of its
increments. -/
theorem claim_3_6_cumulative_increment (X : Fin n → J → ℝ) :
    cumulative (fun i j => X i j - prevLevel X i j) = X := by
  have h : ∀ m (hm : m < n) j, cumulative (fun i j => X i j - prevLevel X i j) ⟨m, hm⟩ j =
      X ⟨m, hm⟩ j := by
    intro m
    induction m with
    | zero =>
      intro hm j
      have := claim_3_6_increment (fun i j => X i j - prevLevel X i j) ⟨0, hm⟩ j
      simpa [prevLevel] using this
    | succ m ih =>
      intro hm j
      have h1 := claim_3_6_increment (fun i j => X i j - prevLevel X i j) ⟨m + 1, hm⟩ j
      have h2 := ih (by omega) j
      simp only [prevLevel, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel] at h1 h2 ⊢
      linarith
  ext i j
  exact h i.val i.isLt j

/-- **The two formulations agree** (Topkis, pp. 139-140): for production levels `x` and demands `d`
in the separate periods, with net inventories `z i j = ∑_{k ≤ i} x k j - ∑_{k ≤ i} d k j`, the
constraints of the problem on p. 139 hold if and only if the cumulative production levels are in
`S_{u,v,D}` for the cumulative demands `D`, and the two costs are equal. -/
theorem claim_3_6_reformulation [Fintype J] (K : Fin n → J → Set ℝ) (a b u v x d : Fin n → J → ℝ)
    (c : Fin n → J → ℝ → ℝ) (h : Fin n → (J → ℝ) → ℝ) :
    (cumulative x ∈ feasibleLevels K a b u v (cumulative d) ↔
      (∀ i j, a i j ≤ x i j ∧ x i j ≤ b i j) ∧
      (∀ i j, v i j ≤ ∑ k ∈ Finset.Iic i, x k j - ∑ k ∈ Finset.Iic i, d k j ∧
        ∑ k ∈ Finset.Iic i, x k j - ∑ k ∈ Finset.Iic i, d k j ≤ u i j) ∧
      ∀ i j, ∑ k ∈ Finset.Iic i, x k j ∈ K i j) ∧
    planningCost c h (cumulative x) (cumulative d) = ∑ j, ∑ i, c i j (x i j) +
      ∑ i, h i fun j => ∑ k ∈ Finset.Iic i, x k j - ∑ k ∈ Finset.Iic i, d k j := by
  constructor
  · simp only [feasibleLevels, Set.mem_ofPred_eq, claim_3_6_increment, Pi.le_def, Pi.add_apply]
    simp only [cumulative]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h2, fun i j => ⟨by linarith [h3 i j], by linarith [h4 i j]⟩, h1⟩
    · rintro ⟨h2, h3, h1⟩
      exact ⟨h1, h2, fun i j => by linarith [(h3 i j).1], fun i j => by linarith [(h3 i j).2]⟩
  · simp only [planningCost, claim_3_6_increment]
    rfl

/-! ### Lattice operations -/

/-- `X_{i-1}` preserves joins. -/
theorem prevLevel_sup (X Y : Fin n → J → ℝ) (i : Fin n) :
    prevLevel (X ⊔ Y) i = prevLevel X i ⊔ prevLevel Y i := by
  unfold prevLevel
  split_ifs
  · simp
  · rfl

/-- `X_{i-1}` preserves meets. -/
theorem prevLevel_inf (X Y : Fin n → J → ℝ) (i : Fin n) :
    prevLevel (X ⊓ Y) i = prevLevel X i ⊓ prevLevel Y i := by
  unfold prevLevel
  split_ifs
  · simp
  · rfl

/-- Bounds on a difference of two real variables are preserved by joins and meets. -/
theorem planning_diff_bounds {l m x y x' y' : ℝ} (h : l ≤ x - y ∧ x - y ≤ m)
    (h' : l ≤ x' - y' ∧ x' - y' ≤ m) :
    (l ≤ max x x' - max y y' ∧ max x x' - max y y' ≤ m) ∧
      (l ≤ min x x' - min y y' ∧ min x x' - min y y' ≤ m) := by
  rcases le_total x x' with h1 | h1 <;> rcases le_total y y' with h2 | h2 <;>
    simp only [h1, h2, max_eq_left, max_eq_right, min_eq_left, min_eq_right] <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1, h.2, h'.1, h'.2]

/-- **The sublattice of plans and parameters**: let the parameters `U q`, `V q`, `Δ q` depend on a
point `q` of a lattice so that the bounds `U q + Δ q` and `V q + Δ q` on `X` preserve joins and
meets. Then the pairs `(X, q)` with `X` feasible for `q` form a sublattice. The proofs of Theorems
3.6.1 and 3.6.2 use Lemma 2.2.2 and Example 2.2.7(b) for this (Topkis, pp. 141-142). -/
theorem planning_sublattice {Q : Type*} [Lattice Q] (K : Fin n → J → Set ℝ) (a b : Fin n → J → ℝ)
    {U V Δ : Q → Fin n → J → ℝ}
    (hU : ∀ p q, U (p ⊔ q) + Δ (p ⊔ q) = (U p + Δ p) ⊔ (U q + Δ q) ∧
      U (p ⊓ q) + Δ (p ⊓ q) = (U p + Δ p) ⊓ (U q + Δ q))
    (hV : ∀ p q, V (p ⊔ q) + Δ (p ⊔ q) = (V p + Δ p) ⊔ (V q + Δ q) ∧
      V (p ⊓ q) + Δ (p ⊓ q) = (V p + Δ p) ⊓ (V q + Δ q)) :
    IsSublattice
      {z : (Fin n → J → ℝ) × Q | z.1 ∈ feasibleLevels K a b (U z.2) (V z.2) (Δ z.2)} := by
  constructor
  · rintro ⟨X, p⟩ ⟨h1, h2, h3, h4⟩ ⟨Y, q⟩ ⟨k1, k2, k3, k4⟩
    refine ⟨fun i j => ?_, fun i j => ?_, ?_, ?_⟩
    · change max (X i j) (Y i j) ∈ K i j
      rcases max_choice (X i j) (Y i j) with h | h <;> rw [h]
      exacts [h1 i j, k1 i j]
    · change a i j ≤ (X ⊔ Y) i j - prevLevel (X ⊔ Y) i j ∧
        (X ⊔ Y) i j - prevLevel (X ⊔ Y) i j ≤ b i j
      rw [prevLevel_sup]
      exact (planning_diff_bounds (h2 i j) (k2 i j)).1
    · change V (p ⊔ q) + Δ (p ⊔ q) ≤ X ⊔ Y
      rw [(hV p q).1]
      exact sup_le_sup h3 k3
    · change X ⊔ Y ≤ U (p ⊔ q) + Δ (p ⊔ q)
      rw [(hU p q).1]
      exact sup_le_sup h4 k4
  · rintro ⟨X, p⟩ ⟨h1, h2, h3, h4⟩ ⟨Y, q⟩ ⟨k1, k2, k3, k4⟩
    refine ⟨fun i j => ?_, fun i j => ?_, ?_, ?_⟩
    · change min (X i j) (Y i j) ∈ K i j
      rcases min_choice (X i j) (Y i j) with h | h <;> rw [h]
      exacts [h1 i j, k1 i j]
    · change a i j ≤ (X ⊓ Y) i j - prevLevel (X ⊓ Y) i j ∧
        (X ⊓ Y) i j - prevLevel (X ⊓ Y) i j ≤ b i j
      rw [prevLevel_inf]
      exact (planning_diff_bounds (h2 i j) (k2 i j)).2
    · change V (p ⊓ q) + Δ (p ⊓ q) ≤ X ⊓ Y
      rw [(hV p q).2]
      exact inf_le_inf h3 k3
    · change X ⊓ Y ≤ U (p ⊓ q) + Δ (p ⊓ q)
      rw [(hU p q).2]
      exact inf_le_inf h4 k4

/-! ### Submodularity of the cost -/

/-- Lemma 2.6.2(b) in the form used here: a convex function of a difference of two real variables is
submodular in the two variables. -/
theorem convex_diff_submodular {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (x y x' y' : ℝ) :
    φ (max x x' - max y y') + φ (min x x' - min y y') ≤ φ (x - y) + φ (x' - y') := by
  have h := lemma_2_6_2_b (a := ![1, -1]) (g := fun t => -φ t) (X := Set.univ) (Y := Set.univ)
    (fun _ _ => Set.mem_univ _) (by simp) (by simp) hφ.neg (x := ![x, y]) (Set.mem_univ _)
    (y := ![x', y']) (Set.mem_univ _)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul,
    Pi.sup_apply, Pi.inf_apply, ← sub_eq_add_neg] at h
  linarith

/-- The production cost is submodular in the cumulative production levels. -/
theorem productionCost_submodular [Fintype J] {c : Fin n → J → ℝ → ℝ}
    (hc : ∀ i j, ConvexOn ℝ Set.univ (c i j)) (X Y : Fin n → J → ℝ) :
    ∑ j, ∑ i, c i j ((X ⊔ Y) i j - prevLevel (X ⊔ Y) i j) +
      ∑ j, ∑ i, c i j ((X ⊓ Y) i j - prevLevel (X ⊓ Y) i j) ≤
    ∑ j, ∑ i, c i j (X i j - prevLevel X i j) + ∑ j, ∑ i, c i j (Y i j - prevLevel Y i j) := by
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  rw [prevLevel_sup, prevLevel_inf]
  exact convex_diff_submodular (hc i j) _ _ _ _

/-- With submodular holding and penalty costs the total cost is submodular in the cumulative
production levels, for fixed demands (Topkis, p. 141, proof of Theorem 3.6.1). -/
theorem planningCost_submodular [Fintype J] {c : Fin n → J → ℝ → ℝ} {h : Fin n → (J → ℝ) → ℝ}
    (hc : ∀ i j, ConvexOn ℝ Set.univ (c i j)) (hh : ∀ i, SubmodularOn (h i) Set.univ)
    (D : Fin n → J → ℝ) : SubmodularOn (fun X => planningCost c h X D) Set.univ := by
  rw [submodularOn_iff]
  intro X _ Y _
  have h1 := productionCost_submodular hc X Y
  have h2 : ∑ i, h i ((X ⊔ Y) i - D i) + ∑ i, h i ((X ⊓ Y) i - D i) ≤
      ∑ i, h i (X i - D i) + ∑ i, h i (Y i - D i) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 := submodularOn_iff.1 (hh i) (Set.mem_univ (X i - D i)) (Set.mem_univ (Y i - D i))
    rwa [← sup_sub, ← inf_sub] at h3
  simp only [planningCost]
  linarith

/-- With one product and convex holding and penalty costs the total cost is submodular in cumulative
production and cumulative demand together (Topkis, p. 142, proof of Theorem 3.6.2). -/
theorem planningCost_submodular_demand [Unique J] {c : Fin n → J → ℝ → ℝ}
    {h : Fin n → (J → ℝ) → ℝ} (hc : ∀ i j, ConvexOn ℝ Set.univ (c i j))
    (hh : ∀ i, ConvexOn ℝ Set.univ (h i)) :
    SubmodularOn (fun p : (Fin n → J → ℝ) × (Fin n → J → ℝ) => planningCost c h p.1 p.2)
      Set.univ := by
  rw [submodularOn_iff]
  rintro ⟨X, D⟩ - ⟨Y, E⟩ -
  have h1 := productionCost_submodular hc X Y
  have h2 : ∑ i, h i ((X ⊔ Y) i - (D ⊔ E) i) + ∑ i, h i ((X ⊓ Y) i - (D ⊓ E) i) ≤
      ∑ i, h i (X i - D i) + ∑ i, h i (Y i - E i) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 : ConvexOn ℝ Set.univ fun t : ℝ => h i fun _ => t :=
      ⟨convex_univ, fun s _ t _ a b ha hb hab =>
        (hh i).2 (Set.mem_univ fun _ => s) (Set.mem_univ fun _ => t) ha hb hab⟩
    have h4 := convex_diff_submodular h3 (X i default) (D i default) (Y i default) (E i default)
    have h5 : ∀ w : J → ℝ, (fun _ => w default) = w := fun w => funext fun j => by
      rw [Unique.eq_default j]
    have e1 := h5 ((X ⊔ Y) i - (D ⊔ E) i)
    have e2 := h5 ((X ⊓ Y) i - (D ⊓ E) i)
    have e3 := h5 (X i - D i)
    have e4 := h5 (Y i - E i)
    rw [← e1, ← e2, ← e3, ← e4]
    exact h4
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, planningCost]
  linarith

/-! ### Existence of optimal plans -/

/-- `X_{i-1}` depends continuously on `X`. -/
theorem prevLevel_continuous (i : Fin n) (j : J) :
    Continuous fun X : Fin n → J → ℝ => prevLevel X i j := by
  unfold prevLevel
  split_ifs
  · exact continuous_const
  · exact (continuous_apply j).comp (continuous_apply _)

/-- The feasible set is compact when the constraint sets are closed. -/
theorem feasibleLevels_isCompact {K : Fin n → J → Set ℝ} (hK : ∀ i j, IsClosed (K i j))
    (a b u v D : Fin n → J → ℝ) : IsCompact (feasibleLevels K a b u v D) := by
  have hx : ∀ i j, Continuous fun X : Fin n → J → ℝ => X i j := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  have hcl : IsClosed {X : Fin n → J → ℝ | (∀ i j, X i j ∈ K i j) ∧
      ∀ i j, a i j ≤ X i j - prevLevel X i j ∧ X i j - prevLevel X i j ≤ b i j} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_iInter fun j => (hK i j).preimage (hx i j)).inter
      (isClosed_iInter fun i => isClosed_iInter fun j =>
        (isClosed_le continuous_const ((hx i j).sub (prevLevel_continuous i j))).inter
          (isClosed_le ((hx i j).sub (prevLevel_continuous i j)) continuous_const))
  have h : feasibleLevels K a b u v D = Set.Icc (v + D) (u + D) ∩
      {X : Fin n → J → ℝ | (∀ i j, X i j ∈ K i j) ∧
        ∀ i j, a i j ≤ X i j - prevLevel X i j ∧ X i j - prevLevel X i j ≤ b i j} := by
    ext X
    exact ⟨fun h => ⟨⟨h.2.2.1, h.2.2.2⟩, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1.1, h.1.2⟩⟩
  rw [h]
  exact isCompact_Icc.inter_right hcl

/-- A convex function on the whole space `ℝ^J` is continuous. In Theorems 3.6.1 and 3.6.2 the
continuity of the convex cost functions is therefore not an extra assumption. -/
theorem planning_convex_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) : Continuous φ :=
  continuousOn_univ.1 (hφ.continuousOn isOpen_univ)

/-- The minimum cost is attained when the feasible set is nonempty. -/
theorem planning_exists_min [Fintype J] {K : Fin n → J → Set ℝ} {c : Fin n → J → ℝ → ℝ}
    {h : Fin n → (J → ℝ) → ℝ} (hK : ∀ i j, IsClosed (K i j))
    (hc : ∀ i j, ConvexOn ℝ Set.univ (c i j)) (hh : ∀ i, LowerSemicontinuous (h i))
    (a b : Fin n → J → ℝ) {u v D : Fin n → J → ℝ} (hne : (feasibleLevels K a b u v D).Nonempty) :
    (optimalLevels K a b c h u v D).Nonempty := by
  have hf : LowerSemicontinuous fun X : Fin n → J → ℝ => planningCost c h X D := by
    refine LowerSemicontinuous.add (Continuous.lowerSemicontinuous ?_)
      (lowerSemicontinuous_sum fun i _ => (hh i).comp ?_)
    · have hx : ∀ i j, Continuous fun X : Fin n → J → ℝ => X i j - prevLevel X i j :=
        fun i j => (continuous_apply_apply i j).sub (prevLevel_continuous i j)
      exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ =>
        (planning_convex_continuous (hc i j)).comp (hx i j)
    · exact (continuous_apply i).sub continuous_const
  obtain ⟨X, hX, hmin⟩ := (hf.lowerSemicontinuousOn _).exists_isMinOn hne
    (feasibleLevels_isCompact hK a b u v D)
  exact ⟨X, hX, fun Y hY => hmin hY⟩

/-- `minPlanningCost` is the attained minimum. -/
theorem minPlanningCost_isLeast [Fintype J] {K : Fin n → J → Set ℝ} {c : Fin n → J → ℝ → ℝ}
    {h : Fin n → (J → ℝ) → ℝ} {a b u v D : Fin n → J → ℝ}
    (hne : (optimalLevels K a b c h u v D).Nonempty) :
    IsLeast ((fun X => planningCost c h X D) '' feasibleLevels K a b u v D)
      (minPlanningCost K a b c h u v D) := by
  obtain ⟨X, hX, hmin⟩ := hne
  have h1 : IsLeast ((fun X => planningCost c h X D) '' feasibleLevels K a b u v D)
      (planningCost c h X D) :=
    ⟨⟨X, hX, rfl⟩, by rintro _ ⟨Y, hY, rfl⟩; exact hmin Y hY⟩
  rwa [← h1.csInf_eq] at h1

end Topkis.NetworksPlanning
