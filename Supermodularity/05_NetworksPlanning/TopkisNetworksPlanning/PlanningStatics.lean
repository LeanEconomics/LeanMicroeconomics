/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Mul
import TopkisNetworksPlanning.LotSizeRecursion
import TopkisNetworksPlanning.PlanningModel

/-!
# Production planning: monotone optimal plans and complementary parameters

Topkis, *Supermodularity and Complementarity*, Section 3.6, pp. 140-142.

* `theorem_3_6_1_a`, `theorem_3_6_1_b`: the inventory bounds `(u, v)` as parameters.
* `volumeCost`, `example_3_6_1`: Example 3.6.1.
* `theorem_3_6_2_a`, `theorem_3_6_2_b`, `theorem_3_6_2_b_bounds`: one product, with the cumulative
  demands as parameters. "One product" is `[Unique J]`.
* `claim_3_6_not_sublattice`: why the proof does not cover the bounds and the demand of the same
  period.
* `claim_3_6_convex`: the optimal cost is convex in all parameters.

The book assumes that the convex cost functions are continuous. That follows from convexity
(`planning_convex_continuous`) and is not listed as a hypothesis.
-/

namespace Topkis.NetworksPlanning

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

variable {n : ℕ} {J : Type*}

/-- Monotone optimal plans and submodular optimal cost, for parameters `q` in a lattice on which the
bounds of the problem preserve joins and meets and the cost is submodular in `(X, q)`. Theorems
3.6.1 and 3.6.2 are special cases; the proof is the one of the book, with Theorems 2.8.2 and
2.7.6. -/
theorem planning_statics [Fintype J] {Q : Type*} [Lattice Q] {K : Fin n → J → Set ℝ}
    {a b : Fin n → J → ℝ} {c : Fin n → J → ℝ → ℝ} {h : Fin n → (J → ℝ) → ℝ}
    (hK : ∀ i j, IsClosed (K i j)) (hc : ∀ i j, ConvexOn ℝ Set.univ (c i j))
    (hh : ∀ i, LowerSemicontinuous (h i)) {U V Δ : Q → Fin n → J → ℝ}
    (hU : ∀ p q, U (p ⊔ q) + Δ (p ⊔ q) = (U p + Δ p) ⊔ (U q + Δ q) ∧
      U (p ⊓ q) + Δ (p ⊓ q) = (U p + Δ p) ⊓ (U q + Δ q))
    (hV : ∀ p q, V (p ⊔ q) + Δ (p ⊔ q) = (V p + Δ p) ⊔ (V q + Δ q) ∧
      V (p ⊓ q) + Δ (p ⊓ q) = (V p + Δ p) ⊓ (V q + Δ q))
    (hf : SubmodularOn (fun z : (Fin n → J → ℝ) × Q => planningCost c h z.1 (Δ z.2)) Set.univ) :
    (∀ q ∈ {q | (feasibleLevels K a b (U q) (V q) (Δ q)).Nonempty},
        (optimalLevels K a b c h (U q) (V q) (Δ q)).Nonempty) ∧
      IncreasingCorrOn (fun q => optimalLevels K a b c h (U q) (V q) (Δ q))
        {q | (feasibleLevels K a b (U q) (V q) (Δ q)).Nonempty} ∧
      SubmodularOn (fun q => minPlanningCost K a b c h (U q) (V q) (Δ q))
        {q | (feasibleLevels K a b (U q) (V q) (Δ q)).Nonempty} := by
  have hS := planning_sublattice K a b hU hV
  have hne : ∀ q ∈ {q | (feasibleLevels K a b (U q) (V q) (Δ q)).Nonempty},
      (optimalLevels K a b c h (U q) (V q) (Δ q)).Nonempty := fun q hq =>
    planning_exists_min hK hc hh a b hq
  have hf' : SubmodularOn (fun z : (Fin n → J → ℝ) × Q => planningCost c h z.1 (Δ z.2))
      {z | z.1 ∈ feasibleLevels K a b (U z.2) (V z.2) (Δ z.2)} :=
    fun x _ y _ => hf (Set.mem_univ x) (Set.mem_univ y)
  refine ⟨hne, ?_, ?_⟩
  · intro p hp q hq hpq
    exact theorem_2_8_2_min (f := fun X q => planningCost c h X (Δ q)) hS hf' (hne p hp) (hne q hq)
      hpq
  · have hproj : Prod.snd '' {z : (Fin n → J → ℝ) × Q |
        z.1 ∈ feasibleLevels K a b (U z.2) (V z.2) (Δ z.2)} =
        {q | (feasibleLevels K a b (U q) (V q) (Δ q)).Nonempty} := by
      ext q
      constructor
      · rintro ⟨⟨X, _⟩, hX, rfl⟩
        exact ⟨X, hX⟩
      · rintro ⟨X, hX⟩
        exact ⟨(X, q), hX, rfl⟩
    have h1 := theorem_2_7_6_min_isGLB hS hf'
      (g := fun q => minPlanningCost K a b c h (U q) (V q) (Δ q)) (by
        rw [hproj]
        exact fun q hq => (minPlanningCost_isLeast (hne q hq)).isGLB)
    rwa [hproj] at h1

/-- **Complements from a submodular cost** (Theorem 2.6.1 as used on p. 140): if a parameter is
raised from `p` to `q₁` in some components and to `q₂` in other components, then the joint change
costs no more than the sum of the separate changes. -/
theorem planning_complements {Q : Type*} [Lattice Q] {F : Q → ℝ} {S : Set Q}
    (hF : SubmodularOn F S) {p q₁ q₂ : Q} (h1 : q₁ ∈ S) (h2 : q₂ ∈ S) (hp : q₁ ⊓ q₂ = p) :
    F (q₁ ⊔ q₂) - F q₁ ≤ F q₂ - F p := by
  have := submodularOn_iff.1 hF h1 h2
  rw [hp] at this
  linarith

/-! ### Theorem 3.6.1 -/

/-- **Theorem 3.6.1(a)** (Topkis, pp. 140-141): with convex production costs, submodular and lower
semicontinuous holding and penalty costs, closed constraint sets and fixed cumulative demands `D`,
optimal plans exist and the set of optimal cumulative production plans is increasing in the
inventory bounds `(u, v)` where the feasible set is nonempty. -/
theorem theorem_3_6_1_a [Fintype J] {K : Fin n → J → Set ℝ} (a b : Fin n → J → ℝ)
    {c : Fin n → J → ℝ → ℝ} {h : Fin n → (J → ℝ) → ℝ} (hK : ∀ i j, IsClosed (K i j))
    (hc : ∀ i j, ConvexOn ℝ Set.univ (c i j)) (hh : ∀ i, SubmodularOn (h i) Set.univ)
    (hh' : ∀ i, LowerSemicontinuous (h i)) (D : Fin n → J → ℝ) :
    (∀ p ∈ {p : (Fin n → J → ℝ) × (Fin n → J → ℝ) | (feasibleLevels K a b p.1 p.2 D).Nonempty},
        (optimalLevels K a b c h p.1 p.2 D).Nonempty) ∧
      IncreasingCorrOn (fun p : (Fin n → J → ℝ) × (Fin n → J → ℝ) =>
        optimalLevels K a b c h p.1 p.2 D)
        {p | (feasibleLevels K a b p.1 p.2 D).Nonempty} := by
  have H := planning_statics (a := a) (b := b) hK hc hh'
    (U := fun p : (Fin n → J → ℝ) × (Fin n → J → ℝ) => p.1) (V := fun p => p.2) (Δ := fun _ => D)
    (fun _ _ => ⟨sup_add _ _ _, inf_add _ _ _⟩) (fun _ _ => ⟨sup_add _ _ _, inf_add _ _ _⟩)
    (fun x _ y _ => planningCost_submodular hc hh D (Set.mem_univ x.1) (Set.mem_univ y.1))
  exact ⟨H.1, H.2.1⟩

/-- **Theorem 3.6.1(b)** (Topkis, pp. 140-141): the optimal cost is submodular in the inventory
bounds `(u, v)` where the feasible set is nonempty. -/
theorem theorem_3_6_1_b [Fintype J] {K : Fin n → J → Set ℝ} (a b : Fin n → J → ℝ)
    {c : Fin n → J → ℝ → ℝ} {h : Fin n → (J → ℝ) → ℝ} (hK : ∀ i j, IsClosed (K i j))
    (hc : ∀ i j, ConvexOn ℝ Set.univ (c i j)) (hh : ∀ i, SubmodularOn (h i) Set.univ)
    (hh' : ∀ i, LowerSemicontinuous (h i)) (D : Fin n → J → ℝ) :
    SubmodularOn (fun p : (Fin n → J → ℝ) × (Fin n → J → ℝ) =>
      minPlanningCost K a b c h p.1 p.2 D) {p | (feasibleLevels K a b p.1 p.2 D).Nonempty} :=
  (planning_statics (a := a) (b := b) hK hc hh'
    (U := fun p : (Fin n → J → ℝ) × (Fin n → J → ℝ) => p.1) (V := fun p => p.2) (Δ := fun _ => D)
    (fun _ _ => ⟨sup_add _ _ _, inf_add _ _ _⟩) (fun _ _ => ⟨sup_add _ _ _, inf_add _ _ _⟩)
    (fun x _ y _ => planningCost_submodular hc hh D (Set.mem_univ x.1) (Set.mem_univ y.1))).2.2

/-- **The inventory bounds are complements** (Topkis, p. 140): under the assumptions of Theorem
3.6.1, if some components of `(u, v)` are raised from `p` to `q₁` and other components to `q₂`, then
raising both groups together increases the optimal cost by at most the sum of the separate
increases. -/
theorem claim_3_6_bounds_complements [Fintype J] {K : Fin n → J → Set ℝ} (a b : Fin n → J → ℝ)
    {c : Fin n → J → ℝ → ℝ} {h : Fin n → (J → ℝ) → ℝ} (hK : ∀ i j, IsClosed (K i j))
    (hc : ∀ i j, ConvexOn ℝ Set.univ (c i j)) (hh : ∀ i, SubmodularOn (h i) Set.univ)
    (hh' : ∀ i, LowerSemicontinuous (h i)) (D : Fin n → J → ℝ)
    {p q₁ q₂ : (Fin n → J → ℝ) × (Fin n → J → ℝ)}
    (h1 : (feasibleLevels K a b q₁.1 q₁.2 D).Nonempty)
    (h2 : (feasibleLevels K a b q₂.1 q₂.2 D).Nonempty) (hp : q₁ ⊓ q₂ = p) :
    minPlanningCost K a b c h (q₁ ⊔ q₂).1 (q₁ ⊔ q₂).2 D - minPlanningCost K a b c h q₁.1 q₁.2 D ≤
      minPlanningCost K a b c h q₂.1 q₂.2 D - minPlanningCost K a b c h p.1 p.2 D :=
  planning_complements (theorem_3_6_1_b a b hK hc hh hh' D) h1 h2 hp

/-! ### Example 3.6.1 -/

/-- The holding and penalty cost of **Example 3.6.1** (Topkis, p. 141): a unit penalty `p j` for
backlogged demand of product `j`, and a holding cost `H y` of the total volume `y` of the inventory,
where a unit of product `j` has volume `w j`. -/
def volumeCost [Fintype J] (p w : J → ℝ) (H : ℝ → ℝ) (z : J → ℝ) : ℝ :=
  ∑ j, p j * max (-z j) 0 + H (∑ j, w j * max (z j) 0)

/-- A concave function on `[0, ∞)` is lower semicontinuous there. -/
theorem concave_lowerSemicontinuousOn {H : ℝ → ℝ} (hH : ConcaveOn ℝ (Set.Ici 0) H) :
    LowerSemicontinuousOn H (Set.Ici 0) := by
  intro y hy
  rcases (Set.mem_Ici.1 hy).eq_or_lt with rfl | hpos
  · intro r hr
    have h1 : Filter.Tendsto (fun y : ℝ => (1 - y) * H 0 + y * H 1) (nhds 0) (nhds (H 0)) := by
      have : Continuous fun y : ℝ => (1 - y) * H 0 + y * H 1 := by fun_prop
      simpa using this.tendsto 0
    have h2 : ∀ᶠ y : ℝ in nhdsWithin 0 (Set.Ici 0), r < (1 - y) * H 0 + y * H 1 :=
      nhdsWithin_le_nhds (h1.eventually (lt_mem_nhds hr))
    have h3 : ∀ᶠ y : ℝ in nhdsWithin 0 (Set.Ici 0), y < 1 :=
      nhdsWithin_le_nhds (gt_mem_nhds one_pos)
    filter_upwards [h2, h3, self_mem_nhdsWithin] with y h4 h5 h6
    have h7 := hH.2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 zero_le_one) (sub_nonneg.2 h5.le)
      (Set.mem_Ici.1 h6) (sub_add_cancel 1 y)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h7
    exact h4.trans_le h7
  · have h1 : ContinuousOn H (Set.Ioi 0) :=
      (hH.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)).continuousOn isOpen_Ioi
    exact ((h1.continuousAt (Ioi_mem_nhds hpos)).lowerSemicontinuousAt).lowerSemicontinuousWithinAt
      _

/-- **Example 3.6.1** (Topkis, p. 141): if the holding cost `H` is concave on `[0, ∞)` and the
volumes are nonnegative, then the combined holding and penalty cost is submodular in the net
inventory levels. It is also lower semicontinuous, so that it satisfies the assumptions of Theorem
3.6.1. -/
theorem example_3_6_1 [Fintype J] (p : J → ℝ) {w : J → ℝ} {H : ℝ → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hH : ConcaveOn ℝ (Set.Ici 0) H) :
    SubmodularOn (volumeCost p w H) Set.univ ∧ LowerSemicontinuous (volumeCost p w H) := by
  have hvol : ∀ z : J → ℝ, ∑ j, w j * max (z j) 0 ∈ Set.Ici (0 : ℝ) := fun z =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (le_max_right _ _)
  constructor
  · rw [submodularOn_iff]
    intro z _ z' _
    have h1 := submodularOn_iff.1 (lemma_2_6_2_a_concave (X := {z : J → ℝ | ∀ j, 0 ≤ z j})
      (Y := Set.Ici 0) (a := w) (g := H)
      ⟨fun x hx y _ j => (hx j).trans le_sup_left, fun x hx y hy j => le_inf (hx j) (hy j)⟩
      (fun x hx => Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hx j)) hw hH)
      (x := fun j => max (z j) 0) (fun j => le_max_right _ _) (y := fun j => max (z' j) 0)
      (fun j => le_max_right _ _)
    have h2 : ∀ j, max ((z ⊔ z') j) 0 = max (max (z j) 0) (max (z' j) 0) := fun j =>
      (max_max_max_comm (z j) 0 (z' j) 0).symm ▸ by simp
    have h3 : ∀ j, max ((z ⊓ z') j) 0 = min (max (z j) 0) (max (z' j) 0) := fun j =>
      max_min_distrib_right (z j) (z' j) 0
    have h4 : ∑ j, p j * max (-(z ⊔ z') j) 0 + ∑ j, p j * max (-(z ⊓ z') j) 0 =
        ∑ j, p j * max (-z j) 0 + ∑ j, p j * max (-z' j) 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.sup_apply, Pi.inf_apply]
      rcases le_total (z j) (z' j) with h | h
      · rw [sup_eq_right.2 h, inf_eq_left.2 h, add_comm]
      · rw [sup_eq_left.2 h, inf_eq_right.2 h]
    simp only [Pi.sup_apply, Pi.inf_apply] at h1 h2 h3 h4
    simp only [volumeCost, Pi.sup_apply, Pi.inf_apply, h2, h3]
    linarith
  · refine LowerSemicontinuous.add (Continuous.lowerSemicontinuous (by fun_prop)) fun z => ?_
    have hcont : Continuous fun z : J → ℝ => ∑ j, w j * max (z j) 0 := by fun_prop
    intro r hr
    have h1 := concave_lowerSemicontinuousOn hH _ (hvol z) r hr
    exact (tendsto_nhdsWithin_iff.2 ⟨hcont.tendsto z, Filter.Eventually.of_forall hvol⟩).eventually
      h1

/-- Example 3.6.1, the remark in parentheses (Topkis, p. 141): a fixed charge `k ≥ 0` for any
positive volume of inventory, with a constant unit cost `m`, is a concave holding cost. This also
gives a concrete cost function for Theorem 3.6.1. -/
theorem example_3_6_1_fixed_charge [Fintype J] (p : J → ℝ) {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {k : ℝ}
    (m : ℝ) (hk : 0 ≤ k) :
    SubmodularOn (volumeCost p w (setupCost k m)) Set.univ ∧
      LowerSemicontinuous (volumeCost p w (setupCost k m)) :=
  example_3_6_1 p hw (claim_3_5_setupCost_concave m hk)

/-! ### Theorem 3.6.2 -/

/-- **Theorem 3.6.2(a)** (Topkis, p. 141): with one product, convex production costs, convex holding
and penalty costs, and closed constraint sets, optimal plans exist and the set of optimal cumulative
production plans is increasing in the cumulative demands `D` where the feasible set is nonempty. -/
theorem theorem_3_6_2_a [Unique J] {K : Fin n → J → Set ℝ} (a b u v : Fin n → J → ℝ)
    {c : Fin n → J → ℝ → ℝ} {h : Fin n → (J → ℝ) → ℝ} (hK : ∀ i j, IsClosed (K i j))
    (hc : ∀ i j, ConvexOn ℝ Set.univ (c i j)) (hh : ∀ i, ConvexOn ℝ Set.univ (h i)) :
    (∀ D ∈ {D | (feasibleLevels K a b u v D).Nonempty},
        (optimalLevels K a b c h u v D).Nonempty) ∧
      IncreasingCorrOn (optimalLevels K a b c h u v)
        {D | (feasibleLevels K a b u v D).Nonempty} := by
  have H := planning_statics (a := a) (b := b) hK hc
    (fun i => (planning_convex_continuous (hh i)).lowerSemicontinuous)
    (U := fun _ : Fin n → J → ℝ => u) (V := fun _ => v) (Δ := fun D => D)
    (fun _ _ => ⟨add_sup _ _ _, add_inf _ _ _⟩) (fun _ _ => ⟨add_sup _ _ _, add_inf _ _ _⟩)
    (planningCost_submodular_demand hc hh)
  exact ⟨H.1, H.2.1⟩

/-- **Theorem 3.6.2(b)**, first part (Topkis, p. 141): the optimal cost is submodular in the
cumulative demands `D` where the feasible set is nonempty. -/
theorem theorem_3_6_2_b [Unique J] {K : Fin n → J → Set ℝ} (a b u v : Fin n → J → ℝ)
    {c : Fin n → J → ℝ → ℝ} {h : Fin n → (J → ℝ) → ℝ} (hK : ∀ i j, IsClosed (K i j))
    (hc : ∀ i j, ConvexOn ℝ Set.univ (c i j)) (hh : ∀ i, ConvexOn ℝ Set.univ (h i)) :
    SubmodularOn (minPlanningCost K a b c h u v) {D | (feasibleLevels K a b u v D).Nonempty} :=
  (planning_statics (a := a) (b := b) hK hc
    (fun i => (planning_convex_continuous (hh i)).lowerSemicontinuous)
    (U := fun _ : Fin n → J → ℝ => u) (V := fun _ => v) (Δ := fun D => D)
    (fun _ _ => ⟨add_sup _ _ _, add_inf _ _ _⟩) (fun _ _ => ⟨add_sup _ _ _, add_inf _ _ _⟩)
    (planningCost_submodular_demand hc hh)).2.2

/-- Changing one period of a sum of two matrices of levels, and joins and meets of the changes. -/
theorem planning_update_hom {i i' : Fin n} (hii : i ≠ i') (w D : Fin n → J → ℝ) (r s r' s' : ℝ) :
    (Function.update w i (fun _ => max r r') + Function.update D i' (fun _ => max s s') =
      (Function.update w i (fun _ => r) + Function.update D i' fun _ => s) ⊔
        (Function.update w i (fun _ => r') + Function.update D i' fun _ => s')) ∧
    (Function.update w i (fun _ => min r r') + Function.update D i' (fun _ => min s s') =
      (Function.update w i (fun _ => r) + Function.update D i' fun _ => s) ⊓
        (Function.update w i (fun _ => r') + Function.update D i' fun _ => s')) := by
  constructor <;> ext k j <;>
    simp only [Pi.add_apply, Pi.sup_apply, Pi.inf_apply] <;>
    rcases eq_or_ne k i with rfl | h1
  · simp only [Function.update_self, Function.update_of_ne hii]
    exact (max_add_add_right _ _ _).symm
  · rcases eq_or_ne k i' with rfl | h2
    · simp only [Function.update_self, Function.update_of_ne h1]
      exact (max_add_add_left _ _ _).symm
    · simp only [Function.update_of_ne h1, Function.update_of_ne h2, max_self]
  · simp only [Function.update_self, Function.update_of_ne hii]
    exact (min_add_add_right _ _ _).symm
  · rcases eq_or_ne k i' with rfl | h2
    · simp only [Function.update_self, Function.update_of_ne h1]
      exact (min_add_add_left _ _ _).symm
    · simp only [Function.update_of_ne h1, Function.update_of_ne h2, min_self]

/-- **Theorem 3.6.2(b)**, second part (Topkis, p. 141): for distinct periods `i'` and `i''` the
optimal cost is submodular in `(u_{i'}, v_{i'}, D_{i''})`, all other components of `(u, v, D)` being
fixed, where the feasible set is nonempty. The parameter `q` is `(u_{i'}, v_{i'}, D_{i''})`. -/
theorem theorem_3_6_2_b_bounds [Unique J] {K : Fin n → J → Set ℝ} (a b u v D : Fin n → J → ℝ)
    {c : Fin n → J → ℝ → ℝ} {h : Fin n → (J → ℝ) → ℝ} (hK : ∀ i j, IsClosed (K i j))
    (hc : ∀ i j, ConvexOn ℝ Set.univ (c i j)) (hh : ∀ i, ConvexOn ℝ Set.univ (h i))
    {i' i'' : Fin n} (hii : i' ≠ i'') :
    SubmodularOn (fun q : ℝ × ℝ × ℝ => minPlanningCost K a b c h
        (Function.update u i' fun _ => q.1) (Function.update v i' fun _ => q.2.1)
        (Function.update D i'' fun _ => q.2.2))
      {q | (feasibleLevels K a b (Function.update u i' fun _ => q.1)
        (Function.update v i' fun _ => q.2.1)
          (Function.update D i'' fun _ => q.2.2)).Nonempty} := by
  refine (planning_statics (a := a) (b := b) hK hc
    (fun i => (planning_convex_continuous (hh i)).lowerSemicontinuous)
    (U := fun q : ℝ × ℝ × ℝ => Function.update u i' fun _ => q.1)
    (V := fun q => Function.update v i' fun _ => q.2.1)
    (Δ := fun q => Function.update D i'' fun _ => q.2.2)
    (fun p q => planning_update_hom hii u D _ _ _ _)
    (fun p q => planning_update_hom hii v D _ _ _ _) ?_).2.2
  rw [submodularOn_iff]
  rintro ⟨X, p⟩ - ⟨Y, q⟩ -
  have h1 := submodularOn_iff.1 (planningCost_submodular_demand hc hh)
    (Set.mem_univ (X, Function.update D i'' fun _ => p.2.2))
    (Set.mem_univ (Y, Function.update D i'' fun _ => q.2.2))
  have h2 : ∀ r s : ℝ, (Function.update D i'' (fun _ => max r s) =
        Function.update D i'' (fun _ => r) ⊔ Function.update D i'' fun _ => s) ∧
      Function.update D i'' (fun _ => min r s) =
        Function.update D i'' (fun _ => r) ⊓ Function.update D i'' fun _ => s := fun r s => by
    constructor <;> ext k j <;> simp only [Pi.sup_apply, Pi.inf_apply] <;>
      rcases eq_or_ne k i'' with rfl | h3
    · simp only [Function.update_self]
    · simp only [Function.update_of_ne h3, max_self]
    · simp only [Function.update_self]
    · simp only [Function.update_of_ne h3, min_self]
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, ← (h2 _ _).1, ← (h2 _ _).2] at h1
  exact h1

/-- **Demands in different periods are complements** (Topkis, p. 141): with one product, raising the
cumulative demands of distinct periods `i'` and `i''` together costs no more than the sum of the two
separate increases. The same argument, with `planning_complements`, applies to `(u, v)` in Theorem
3.6.1 and to `(u_{i'}, v_{i'}, D_{i''})`. -/
theorem claim_3_6_demand_complements [Unique J] {K : Fin n → J → Set ℝ} (a b u v : Fin n → J → ℝ)
    {c : Fin n → J → ℝ → ℝ} {h : Fin n → (J → ℝ) → ℝ} (hK : ∀ i j, IsClosed (K i j))
    (hc : ∀ i j, ConvexOn ℝ Set.univ (c i j)) (hh : ∀ i, ConvexOn ℝ Set.univ (h i)) :
    DecreasingDiffPiOn (minPlanningCost K a b c h u v)
      {D | (feasibleLevels K a b u v D).Nonempty} :=
  theorem_2_6_1_submodular (theorem_3_6_2_b a b u v hK hc hh)

/-- **The bounds of one period and the demand of another are complements** (Topkis, p. 141): with
one product and `i' ≠ i''`, raising the bounds `(u_{i'}, v_{i'})` from `r` to `r'` increases the
optimal cost by less when the cumulative demand `D_{i''}` is higher. -/
theorem claim_3_6_bounds_demand_complements [Unique J] {K : Fin n → J → Set ℝ}
    (a b u v D : Fin n → J → ℝ) {c : Fin n → J → ℝ → ℝ} {h : Fin n → (J → ℝ) → ℝ}
    (hK : ∀ i j, IsClosed (K i j)) (hc : ∀ i j, ConvexOn ℝ Set.univ (c i j))
    (hh : ∀ i, ConvexOn ℝ Set.univ (h i)) {i' i'' : Fin n} (hii : i' ≠ i'') :
    ∀ F : ℝ × ℝ → ℝ → ℝ, (∀ r s, F r s = minPlanningCost K a b c h
        (Function.update u i' fun _ => r.1) (Function.update v i' fun _ => r.2)
        (Function.update D i'' fun _ => s)) →
      DecreasingDiffOn F {q | (feasibleLevels K a b (Function.update u i' fun _ => q.1.1)
        (Function.update v i' fun _ => q.1.2)
        (Function.update D i'' fun _ => q.2)).Nonempty} := by
  intro F hF r r' s s' hr hs _ h2 h3 _
  have h5 := planning_complements (theorem_3_6_2_b_bounds a b u v D hK hc hh hii)
    (q₁ := (r'.1, r'.2, s)) (q₂ := (r.1, r.2, s')) (p := (r.1, r.2, s)) h2 h3 (by
      simp only [Prod.mk_inf_mk, inf_eq_right.2 hr.1, inf_eq_right.2 hr.2, inf_eq_left.2 hs])
  simp only [Prod.mk_sup_mk, sup_eq_left.2 hr.1, sup_eq_left.2 hr.2, sup_eq_right.2 hs] at h5
  simp only [hF]
  linarith

/-! ### Bounds and demand of the same period -/

/-- **The bounds and the demand of the same period** (Topkis, p. 142): with one product and one
period, none of the four sets of pairs of a plan with `(u, D)`, `(v, D)`, `(u, -D)` or `(v, -D)` is
a sublattice in general, so Theorem 2.7.6 does not apply to them. -/
theorem claim_3_6_not_sublattice :
    ∃ (K : Fin 1 → Unit → Set ℝ) (a b w w' : Fin 1 → Unit → ℝ),
      ¬IsSublattice {z : (Fin 1 → Unit → ℝ) × ℝ × ℝ |
        z.1 ∈ feasibleLevels K a b (fun _ _ => z.2.1) w (fun _ _ => z.2.2)} ∧
      ¬IsSublattice {z : (Fin 1 → Unit → ℝ) × ℝ × ℝ |
        z.1 ∈ feasibleLevels K a b w' (fun _ _ => z.2.1) (fun _ _ => z.2.2)} ∧
      ¬IsSublattice {z : (Fin 1 → Unit → ℝ) × ℝ × ℝ |
        z.1 ∈ feasibleLevels K a b (fun _ _ => z.2.1) w (fun _ _ => -z.2.2)} ∧
      ¬IsSublattice {z : (Fin 1 → Unit → ℝ) × ℝ × ℝ |
        z.1 ∈ feasibleLevels K a b w' (fun _ _ => z.2.1) (fun _ _ => -z.2.2)} := by
  have hmem : ∀ x u v D : ℝ, (fun _ _ => x) ∈ feasibleLevels (n := 1) (J := Unit)
      (fun _ _ => Set.univ) (fun _ _ => -10) (fun _ _ => 10) (fun _ _ => u) (fun _ _ => v)
      (fun _ _ => D) ↔ (-10 ≤ x ∧ x ≤ 10) ∧ v + D ≤ x ∧ x ≤ u + D := fun x u v D => by
    simp [feasibleLevels, prevLevel, Pi.le_def]
  refine ⟨fun _ _ => Set.univ, fun _ _ => -10, fun _ _ => 10, fun _ _ => -5, fun _ _ => 5,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 := h.infClosed (a := (fun _ _ => 1, 1, 0)) ((hmem 1 1 (-5) 0).2 (by norm_num))
      (b := (fun _ _ => 1, 0, 1)) ((hmem 1 0 (-5) 1).2 (by norm_num))
    have h2 := (hmem (min 1 1) (min 1 0) (-5) (min 0 1)).1 h1
    norm_num at h2
  · have h1 := h.supClosed (a := (fun _ _ => 1, 1, 0)) ((hmem 1 5 1 0).2 (by norm_num))
      (b := (fun _ _ => 1, 0, 1)) ((hmem 1 5 0 1).2 (by norm_num))
    have h2 := (hmem (max 1 1) 5 (max 1 0) (max 0 1)).1 h1
    norm_num at h2
  · have h1 := h.supClosed (a := (fun _ _ => 1, 1, 0)) ((hmem 1 1 (-5) (-0)).2 (by norm_num))
      (b := (fun _ _ => 0, 1, 1)) ((hmem 0 1 (-5) (-1)).2 (by norm_num))
    have h2 := (hmem (max 1 0) (max 1 1) (-5) (-max 0 1)).1 h1
    norm_num at h2
  · have h1 := h.infClosed (a := (fun _ _ => 1, 1, 0)) ((hmem 1 5 1 (-0)).2 (by norm_num))
      (b := (fun _ _ => 0, 1, 1)) ((hmem 0 5 1 (-1)).2 (by norm_num))
    have h2 := (hmem (min 1 0) 5 (min 1 1) (-min 0 1)).1 h1
    norm_num at h2

/-! ### Convexity of the optimal cost -/

/-- `X_{i-1}` is linear in `X`. -/
theorem prevLevel_combo (X Y : Fin n → J → ℝ) (r s : ℝ) (i : Fin n) (j : J) :
    prevLevel (r • X + s • Y) i j = r * prevLevel X i j + s * prevLevel Y i j := by
  unfold prevLevel
  split_ifs
  · simp
  · rfl

/-- **Convexity of the optimal cost** (Topkis, p. 142): if all cost functions are convex and the
constraint sets are convex and closed, then the optimal cost is convex in `(u, v, D)` where the
feasible set is nonempty, for any number of products. -/
theorem claim_3_6_convex [Fintype J] {K : Fin n → J → Set ℝ} (a b : Fin n → J → ℝ)
    {c : Fin n → J → ℝ → ℝ} {h : Fin n → (J → ℝ) → ℝ} (hK : ∀ i j, IsClosed (K i j))
    (hK' : ∀ i j, Convex ℝ (K i j)) (hc : ∀ i j, ConvexOn ℝ Set.univ (c i j))
    (hh : ∀ i, ConvexOn ℝ Set.univ (h i)) :
    ConvexOn ℝ {p : (Fin n → J → ℝ) × (Fin n → J → ℝ) × (Fin n → J → ℝ) |
        (feasibleLevels K a b p.1 p.2.1 p.2.2).Nonempty}
      fun p => minPlanningCost K a b c h p.1 p.2.1 p.2.2 := by
  have hmin : ∀ p : (Fin n → J → ℝ) × (Fin n → J → ℝ) × (Fin n → J → ℝ),
      (feasibleLevels K a b p.1 p.2.1 p.2.2).Nonempty → _ := fun p hp =>
    planning_exists_min hK hc (fun i => (planning_convex_continuous (hh i)).lowerSemicontinuous)
      a b hp
  have hfeas : ∀ (p q : (Fin n → J → ℝ) × (Fin n → J → ℝ) × (Fin n → J → ℝ)) (X Y : Fin n → J → ℝ)
      (r s : ℝ), 0 ≤ r → 0 ≤ s → r + s = 1 → X ∈ feasibleLevels K a b p.1 p.2.1 p.2.2 →
      Y ∈ feasibleLevels K a b q.1 q.2.1 q.2.2 → r • X + s • Y ∈ feasibleLevels K a b
        (r • p + s • q).1 (r • p + s • q).2.1 (r • p + s • q).2.2 := by
    rintro p q X Y r s hr hs hrs ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩
    have e : ∀ t : ℝ, r * t + s * t = t := fun t => by rw [← add_mul, hrs, one_mul]
    refine ⟨fun i j => hK' i j (h1 i j) (k1 i j) hr hs hrs, fun i j => ?_, fun i j => ?_,
      fun i j => ?_⟩
    · rw [prevLevel_combo]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      constructor
      · linarith [mul_le_mul_of_nonneg_left (h2 i j).1 hr, mul_le_mul_of_nonneg_left (k2 i j).1 hs,
          e (a i j)]
      · linarith [mul_le_mul_of_nonneg_left (h2 i j).2 hr, mul_le_mul_of_nonneg_left (k2 i j).2 hs,
          e (b i j)]
    · have h5 := mul_le_mul_of_nonneg_left (h3 i j) hr
      have h6 := mul_le_mul_of_nonneg_left (k3 i j) hs
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd] at h5 h6 ⊢
      linarith
    · have h5 := mul_le_mul_of_nonneg_left (h4 i j) hr
      have h6 := mul_le_mul_of_nonneg_left (k4 i j) hs
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd] at h5 h6 ⊢
      linarith
  have hcost : ∀ (X Y D E : Fin n → J → ℝ) (r s : ℝ), 0 ≤ r → 0 ≤ s → r + s = 1 →
      planningCost c h (r • X + s • Y) (r • D + s • E) ≤
        r * planningCost c h X D + s * planningCost c h Y E := by
    intro X Y D E r s hr hs hrs
    have h1 : ∑ j, ∑ i, c i j ((r • X + s • Y) i j - prevLevel (r • X + s • Y) i j) ≤
        r * ∑ j, ∑ i, c i j (X i j - prevLevel X i j) +
          s * ∑ j, ∑ i, c i j (Y i j - prevLevel Y i j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
      have h2 := (hc i j).2 (Set.mem_univ (X i j - prevLevel X i j))
        (Set.mem_univ (Y i j - prevLevel Y i j)) hr hs hrs
      rw [prevLevel_combo]
      simp only [smul_eq_mul] at h2
      refine le_of_eq_of_le (congrArg _ ?_) h2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h3 : ∑ i, h i ((r • X + s • Y) i - (r • D + s • E) i) ≤
        r * ∑ i, h i (X i - D i) + s * ∑ i, h i (Y i - E i) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h2 := (hh i).2 (Set.mem_univ (X i - D i)) (Set.mem_univ (Y i - E i)) hr hs hrs
      simp only [smul_eq_mul] at h2
      refine le_of_eq_of_le (congrArg _ ?_) h2
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [planningCost]
    linarith
  refine ⟨fun p hp q hq r s hr hs hrs => ?_, fun p hp q hq r s hr hs hrs => ?_⟩
  · obtain ⟨X, hX⟩ := hp
    obtain ⟨Y, hY⟩ := hq
    exact ⟨_, hfeas p q X Y r s hr hs hrs hX hY⟩
  · obtain ⟨⟨X, hX, hXv⟩, -⟩ := minPlanningCost_isLeast (hmin p hp)
    obtain ⟨⟨Y, hY, hYv⟩, -⟩ := minPlanningCost_isLeast (hmin q hq)
    have h1 := hfeas p q X Y r s hr hs hrs hX hY
    have h2 := (minPlanningCost_isLeast (hmin _ ⟨_, h1⟩)).2 ⟨_, h1, rfl⟩
    simp only [smul_eq_mul]
    rw [← hXv, ← hYv]
    exact h2.trans (hcost X Y p.2.2 q.2.2 r s hr hs hrs)

/-- **Increasing marginal costs** (Topkis, p. 142): along any line through a parameter `p`, in
particular in each single component of `(u, v, D)`, the optimal cost is a convex function. -/
theorem claim_3_6_marginal_costs [Fintype J] {K : Fin n → J → Set ℝ} (a b : Fin n → J → ℝ)
    {c : Fin n → J → ℝ → ℝ} {h : Fin n → (J → ℝ) → ℝ} (hK : ∀ i j, IsClosed (K i j))
    (hK' : ∀ i j, Convex ℝ (K i j)) (hc : ∀ i j, ConvexOn ℝ Set.univ (c i j))
    (hh : ∀ i, ConvexOn ℝ Set.univ (h i))
    (p e : (Fin n → J → ℝ) × (Fin n → J → ℝ) × (Fin n → J → ℝ)) :
    ConvexOn ℝ {t : ℝ | (feasibleLevels K a b (p + t • e).1 (p + t • e).2.1
        (p + t • e).2.2).Nonempty}
      fun t => minPlanningCost K a b c h (p + t • e).1 (p + t • e).2.1 (p + t • e).2.2 := by
  have h1 := claim_3_6_convex a b hK hK' hc hh
  have h2 : ∀ s t r r' : ℝ, r + r' = 1 →
      p + (r • s + r' • t) • e = r • (p + s • e) + r' • (p + t • e) := fun s t r r' hr => by
    have h3 : p = r • p + r' • p := by rw [← add_smul, hr, one_smul]
    rw [add_smul, smul_add, smul_add, smul_smul, smul_smul, smul_eq_mul, smul_eq_mul]
    nth_rewrite 1 [h3]
    abel
  refine ⟨fun s hs t ht r r' hr hr' hrr => ?_, fun s hs t ht r r' hr hr' hrr => ?_⟩
  · simp only [Set.mem_ofPred_eq] at hs ht ⊢
    rw [h2 s t r r' hrr]
    exact h1.1 hs ht hr hr' hrr
  · dsimp only
    rw [h2 s t r r' hrr]
    exact h1.2 hs ht hr hr' hrr

/-- A concrete instance of the assumptions of Theorems 3.6.1 and 3.6.2, with a nonempty feasible
set: one product, quadratic costs, and bounds `-1`, `1` on net production and inventory. -/
theorem planning_instance (n : ℕ) :
    (∀ (i : Fin n) (j : Unit), IsClosed ((fun _ _ => Set.univ : Fin n → Unit → Set ℝ) i j)) ∧
      ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) ∧
      ConvexOn ℝ Set.univ (fun z : Unit → ℝ => z () ^ 2) ∧
      SubmodularOn (fun z : Unit → ℝ => z () ^ 2) Set.univ ∧
      (feasibleLevels (n := n) (J := Unit) (fun _ _ => Set.univ) (-1) 1 1 (-1) 0).Nonempty := by
  have h : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) := even_two.convexOn_pow
  refine ⟨fun _ _ => isClosed_univ, h, ⟨convex_univ, fun x _ y _ r s hr hs hrs =>
    h.2 (Set.mem_univ (x ())) (Set.mem_univ (y ())) hr hs hrs⟩, ?_, 0, fun _ _ => Set.mem_univ _,
    fun i j => ?_, ?_, ?_⟩
  · rw [submodularOn_iff]
    intro x _ y _
    simp only [Pi.sup_apply, Pi.inf_apply]
    rcases le_total (x ()) (y ()) with h1 | h1
    · rw [sup_eq_right.2 h1, inf_eq_left.2 h1, add_comm]
    · rw [sup_eq_left.2 h1, inf_eq_right.2 h1]
  · have h1 : prevLevel (0 : Fin n → Unit → ℝ) i j = 0 := by
      unfold prevLevel
      split_ifs <;> rfl
    rw [h1]
    norm_num
  · intro i j
    norm_num
  · intro i j
    norm_num

end Topkis.NetworksPlanning
