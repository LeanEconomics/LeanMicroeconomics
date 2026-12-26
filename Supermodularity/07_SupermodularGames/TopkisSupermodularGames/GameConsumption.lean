/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Slope
import TopkisSupermodularFunctions.IncreasingDifferences
import TopkisSupermodularGames.GameTools

/-!
# The optimal consumption game with multiple products

Topkis, *Supermodularity and Complementarity*, Section 4.4.6 (pp. 202-203).

Consumer `i` chooses a vector `xⁱ` in `Tᵢ ⊆ {0, 1}^J`, where `J` is the set of products, and `x i j`
is `xⁱⱼ`. A consumer of product `j` consumes the amount `a i j > 0` and pays `c i j z`, where `z` is
the total consumption of product `j`. The return is `r i xⁱ`.

* `consumptionCost c y z` is `bᵢⱼ(y, z)`, `consumptionPayoff` is the payoff.
* `claim_4_4_6_supermodular`, `claim_4_4_6_equilibria`, `claim_4_4_6_entry`: the game.
* `claim_4_4_6_average_cost`, `claim_4_4_6_allocated`: costs of production with increasing returns
  to scale that are allocated in proportion to use.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

variable {ι J : Type*} [DecidableEq ι] [Fintype ι]

/-- The cost `bᵢⱼ(y, z)` (Topkis, p. 202): `c z` if the product is consumed, `y = 1`, and `0` if
not. -/
noncomputable def consumptionCost (c : ℝ → ℝ) (y z : ℝ) : ℝ := if y = 1 then c z else 0

omit [DecidableEq ι] in
/-- The payoff functions of the optimal consumption game (Topkis, p. 202):
`rᵢ(xⁱ) - ∑ⱼ bᵢⱼ(xⁱⱼ, ∑ₖ aₖⱼ xᵏⱼ)`. -/
noncomputable def consumptionPayoff [Fintype J] (r : ι → (J → ℝ) → ℝ) (a : ι → J → ℝ)
    (c : ι → J → ℝ → ℝ) (i : ι) (x : ι → J → ℝ) : ℝ :=
  r i (x i) - ∑ j, consumptionCost (c i j) (x i j) (∑ k, a k j * x k j)

/-- The consumption of product `j` by the consumers except `i`. -/
def consumptionOthers (a : ι → J → ℝ) (i : ι) (j : J) (x : ι → J → ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, a k j * x k j

/-- The total consumption after a change of the strategy of consumer `i`. -/
theorem consumption_total_update (a : ι → J → ℝ) (i : ι) (j : J) (x : ι → J → ℝ) (y : J → ℝ) :
    ∑ k, a k j * Function.update x i y k j = a i j * y j + consumptionOthers a i j x := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, consumptionOthers]
  congr 1
  exact Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- The payoff after a change of the strategy of consumer `i`. -/
theorem consumptionPayoff_update [Fintype J] (r : ι → (J → ℝ) → ℝ) (a : ι → J → ℝ)
    (c : ι → J → ℝ → ℝ) (i : ι) (x : ι → J → ℝ) (y : J → ℝ) :
    consumptionPayoff r a c i (Function.update x i y) = r i y -
      ∑ j, consumptionCost (c i j) (y j) (a i j * y j + consumptionOthers a i j x) := by
  simp only [consumptionPayoff, Function.update_self, consumption_total_update]

/-- The consumption by the others is nonnegative and increases with their strategies. -/
theorem consumptionOthers_le {a : ι → J → ℝ} (ha : ∀ i j, 0 < a i j) {i : ι} {x z : ι → J → ℝ}
    (hx : ∀ k j, 0 ≤ x k j) (hxz : ∀ k, k ≠ i → x k ≤ z k) (j : J) :
    0 ≤ consumptionOthers a i j x ∧ consumptionOthers a i j x ≤ consumptionOthers a i j z :=
  ⟨Finset.sum_nonneg fun k _ => mul_nonneg (ha k j).le (hx k j),
    Finset.sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (hxz k (Finset.ne_of_mem_erase hk) j) (ha k j).le⟩

/-- The cost for one product: the increase of the cost from the choice of the product is smaller if
the others consume more. -/
theorem consumptionCost_step {c : ℝ → ℝ} {α : ℝ} (hc : AntitoneOn c (Set.Ici α)) {p q u v : ℝ}
    (hp : p = 0 ∨ p = 1) (hq : q = 0 ∨ q = 1) (hpq : p ≤ q) (hu : 0 ≤ u) (huv : u ≤ v) :
    consumptionCost c q (α * q + v) - consumptionCost c p (α * p + v) ≤
      consumptionCost c q (α * q + u) - consumptionCost c p (α * p + u) := by
  have key : c (α + v) ≤ c (α + u) := hc (Set.mem_Ici.2 (by linarith))
    (Set.mem_Ici.2 (by linarith)) (by linarith)
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · simp [consumptionCost]
  · simpa [consumptionCost] using key
  · norm_num at hpq
  · simp

/-- If `cᵢⱼ` is decreasing on `[aᵢⱼ, ∞)`, then the cost of consumer `i` for product `j` has
decreasing differences in `(xⁱⱼ, xᵏⱼ)` on `{0, 1} × {0, 1}` for each other consumer `k`
(Topkis, p. 202). -/
theorem claim_4_4_6_cost_differences {a : ι → J → ℝ} (ha : ∀ i j, 0 < a i j) {c : ℝ → ℝ} {i k : ι}
    (hki : k ≠ i) {j : J} (hc : AntitoneOn c (Set.Ici (a i j))) {w : ι → ℝ}
    (hw : ∀ l, w l = 0 ∨ w l = 1) :
    DecreasingDiffOn (fun p q => consumptionCost c p
      (∑ l, a l j * Function.update (Function.update w i p) k q l))
      (({0, 1} : Set ℝ) ×ˢ {0, 1}) := by
  intro p q s t hpq hst h1 h2 h3 h4
  have key : ∀ p s : ℝ, ∑ l, a l j * Function.update (Function.update w i p) k s l =
      a i j * p + ∑ l ∈ Finset.univ.erase i, a l j * Function.update w k s l := by
    intro p s
    rw [Function.update_comm hki.symm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun l hl => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have hs : s = 0 ∨ s = 1 := h1.2
  have hn : ∀ l, 0 ≤ Function.update w k s l := fun l => by
    by_cases hl : l = k
    · subst hl; rcases hs with h | h <;> simp [h]
    · rcases hw l with h | h <;> simp [hl, h]
  have hu : 0 ≤ ∑ l ∈ Finset.univ.erase i, a l j * Function.update w k s l :=
    Finset.sum_nonneg fun l _ => mul_nonneg (ha l j).le (hn l)
  have huv : ∑ l ∈ Finset.univ.erase i, a l j * Function.update w k s l ≤
      ∑ l ∈ Finset.univ.erase i, a l j * Function.update w k t l :=
    Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
      (update_le_update_iff.2 ⟨hst, fun _ _ => le_rfl⟩ l) (ha l j).le
  have := consumptionCost_step hc h1.1 h2.1 hpq hu huv
  simp only [key]
  linarith

variable [Fintype J]

/-- **Optimal consumption game** (Topkis, p. 202): if each `Tᵢ` is a sublattice, each `cᵢⱼ` is
decreasing on `[aᵢⱼ, ∞)`, and each `rᵢ` is supermodular on `Tᵢ`, then the game is supermodular. -/
theorem claim_4_4_6_supermodular {T : ι → Set (J → ℝ)} {r : ι → (J → ℝ) → ℝ} {a : ι → J → ℝ}
    {c : ι → J → ℝ → ℝ} (hT01 : ∀ i, ∀ y ∈ T i, ∀ j, y j = 0 ∨ y j = 1)
    (hT : ∀ i, IsSublattice (T i)) (ha : ∀ i j, 0 < a i j)
    (hc : ∀ i j, AntitoneOn (c i j) (Set.Ici (a i j))) (hr : ∀ i, SupermodularOn (r i) (T i)) :
    (Game.box T (consumptionPayoff r a c)).IsSupermodular := by
  refine box_supermodular hT (fun i x _ => ?_) fun i p hp q hq hpq x hx z hz hxz => ?_
  · have h1 := (valuationOn_sum_apply (fun j v => consumptionCost (c i j) v
      (a i j * v + consumptionOthers a i j x)) (T i)).2
    have h2 := lemma_2_6_1_b (hr i) h1
    simpa only [consumptionPayoff_update, sub_eq_add_neg] using h2
  · simp only [consumptionPayoff_update]
    have hx0 : ∀ k j, 0 ≤ x k j := fun k j => by
      rcases hT01 k _ (hx k trivial) j with h | h <;> simp [h]
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      consumptionCost_step (hc i j) (hT01 i p hp j) (hT01 i q hq j) (hpq j)
        (consumptionOthers_le ha hx0 hxz j).1 (consumptionOthers_le ha hx0 hxz j).2
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at this
    linarith

/-- The set of feasible joint strategies is finite. -/
theorem consumption_finite {ι J : Type*} [Finite ι] [Finite J] {T : ι → Set (J → ℝ)}
    (hT01 : ∀ i, ∀ y ∈ T i, ∀ j, y j = 0 ∨ y j = 1) : (Set.univ.pi T).Finite := by
  refine Set.Finite.pi fun i => Set.Finite.subset
    (Set.Finite.pi fun _ : J => (Set.finite_singleton (1 : ℝ)).insert 0) fun y hy j _ => ?_
  exact hT01 i y hy j

/-- The optimal consumption game has a greatest and a least equilibrium point if the sets `Tᵢ` are
nonempty (Topkis, p. 202 with Theorem 4.2.1). -/
theorem claim_4_4_6_equilibria {T : ι → Set (J → ℝ)} {r : ι → (J → ℝ) → ℝ} {a : ι → J → ℝ}
    {c : ι → J → ℝ → ℝ} (hT01 : ∀ i, ∀ y ∈ T i, ∀ j, y j = 0 ∨ y j = 1)
    (hT : ∀ i, IsSublattice (T i)) (hne : ∀ i, (T i).Nonempty) (ha : ∀ i j, 0 < a i j)
    (hc : ∀ i j, AntitoneOn (c i j) (Set.Ici (a i j))) (hr : ∀ i, SupermodularOn (r i) (T i)) :
    (Game.box T (consumptionPayoff r a c)).HasExtremeEquilibria :=
  (theorem_4_2_1_finite (claim_4_4_6_supermodular hT01 hT ha hc hr)
    (Set.univ_pi_nonempty_iff.2 hne) (consumption_finite hT01)).2.2

/-- Conditions for the consumption of each consumer of each product in the greatest (least)
equilibrium point to increase as consumers enter the market (Topkis, p. 203): a consumer who has not
entered has the least element of `Tᵢ`, for example no consumption. -/
theorem claim_4_4_6_entry {T : ι → Set (J → ℝ)} {r : ι → (J → ℝ) → ℝ} {a : ι → J → ℝ}
    {c : ι → J → ℝ → ℝ} (hT01 : ∀ i, ∀ y ∈ T i, ∀ j, y j = 0 ∨ y j = 1)
    (hT : ∀ i, IsSublattice (T i)) (hne : ∀ i, (T i).Nonempty) (ha : ∀ i j, 0 < a i j)
    (hc : ∀ i j, AntitoneOn (c i j) (Set.Ici (a i j))) (hr : ∀ i, SupermodularOn (r i) (T i)) :
    (Game.box T (consumptionPayoff r a c)).EntryMonotone :=
  entry_finite (claim_4_4_6_supermodular hT01 hT ha hc hr)
    (Set.univ_pi_nonempty_iff.2 hne) (consumption_finite hT01)

/-! ### The sets of strategies -/

omit [Fintype J] in
/-- The set `{0, 1}^J` is a sublattice, and so is the set of its elements that satisfy constraints
`xⱼ ≤ xₖ` for the pairs `(j, k)` in a set `R` (Topkis, p. 202, with Example 2.2.7(c)). -/
theorem claim_4_4_6_strategies (R : Set (J × J)) :
    IsSublattice {y : J → ℝ | ∀ j, y j = 0 ∨ y j = 1} ∧
    IsSublattice {y : J → ℝ | (∀ j, y j = 0 ∨ y j = 1) ∧ ∀ p ∈ R, y p.1 - y p.2 ≤ 0} ∧
    ∀ y : J → ℝ, (∀ j, y j = 0 ∨ y j = 1) → ∀ j k, y j - y k ≤ 0 ↔ (y j = 1 → y k = 1) := by
  have h1 : IsSublattice {y : J → ℝ | ∀ j, y j = 0 ∨ y j = 1} := by
    refine ⟨fun p hp q hq j => ?_, fun p hp q hq j => ?_⟩
    · rcases hp j with h | h <;> rcases hq j with k | k <;> simp [h, k]
    · rcases hp j with h | h <;> rcases hq j with k | k <;> simp [h, k]
  refine ⟨h1, ⟨fun p hp q hq => ⟨h1.supClosed hp.1 hq.1, fun e he => ?_⟩,
    fun p hp q hq => ⟨h1.infClosed hp.1 hq.1, fun e he => ?_⟩⟩, fun y hy j k => ?_⟩
  · exact sub_nonpos.2 (sup_le_sup (sub_nonpos.1 (hp.2 e he)) (sub_nonpos.1 (hq.2 e he)))
  · exact sub_nonpos.2 (inf_le_inf (sub_nonpos.1 (hp.2 e he)) (sub_nonpos.1 (hq.2 e he)))
  · rcases hy j with h | h <;> rcases hy k with h' | h' <;> norm_num [h, h']

/-! ### Allocation of the costs of production -/

/-- If `d(0) = 0` and `d` is concave on `[0, ∞)`, then the average cost `d(z) / z` is decreasing on
`(0, ∞)`, and the share `(a / z) d(z)` is decreasing on `[a, ∞)` for `a > 0` (Topkis, p. 203). -/
theorem claim_4_4_6_average_cost {d : ℝ → ℝ} (h0 : d 0 = 0) (hd : ConcaveOn ℝ (Set.Ici 0) d) :
    AntitoneOn (fun z => d z / z) (Set.Ioi 0) ∧
      ∀ a, 0 < a → AntitoneOn (fun z => a / z * d z) (Set.Ici a) := by
  have h1 : AntitoneOn (fun z => d z / z) (Set.Ioi 0) := by
    intro u hu v hv huv
    have hu' : (0 : ℝ) < u := hu
    have hv' : (0 : ℝ) < v := hv
    have h := hd.2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hv'.le)
      (sub_nonneg.2 ((div_le_one hv').2 huv)) (div_nonneg hu'.le hv'.le) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, h0, div_mul_cancel₀ u hv'.ne'] at h
    rw [div_le_div_iff₀ hv' hu']
    have h2 := mul_le_mul_of_nonneg_left h hv'.le
    rw [show v * (u / v * d v) = u * d v by field_simp] at h2
    linarith
  refine ⟨h1, fun a ha u hu v hv huv => ?_⟩
  have hu' : 0 < u := ha.trans_le hu
  have := mul_le_mul_of_nonneg_left (h1 hu' (hu'.trans_le huv) huv) ha.le
  simp only at this ⊢
  calc a / v * d v = a * (d v / v) := by ring
    _ ≤ a * (d u / u) := this
    _ = a / u * d u := by ring

omit [DecidableEq ι] [Fintype J] in
/-- The shares of the consumers add up to the cost of production of product `j`: if the total
consumption `z` is positive, then the sum of the costs of all consumers for product `j` is
`d z` (Topkis, pp. 202-203). -/
theorem claim_4_4_6_allocation (a : ι → J → ℝ) (d : ℝ → ℝ) (j : J) {x : ι → J → ℝ}
    (hx : ∀ i, x i j = 0 ∨ x i j = 1) (hz : 0 < ∑ k, a k j * x k j) :
    ∑ i, consumptionCost (fun z => a i j / z * d z) (x i j) (∑ k, a k j * x k j) =
      d (∑ k, a k j * x k j) := by
  set z := ∑ k, a k j * x k j with hz'
  have h1 : ∀ i, consumptionCost (fun z => a i j / z * d z) (x i j) z =
      a i j * x i j * (d z / z) := fun i => by
    rcases hx i with h | h
    · simp [consumptionCost, h]
    · simp only [consumptionCost, h, ↓reduceIte]; ring
  simp only [h1]
  rw [← Finset.sum_mul, ← hz']
  field_simp

/-- The optimal consumption game with increasing returns to scale in the production of each product
and costs allocated in proportion to use is a supermodular game (Topkis, pp. 202-203). -/
theorem claim_4_4_6_allocated {T : ι → Set (J → ℝ)} {r : ι → (J → ℝ) → ℝ} {a : ι → J → ℝ}
    {d : J → ℝ → ℝ} (hT01 : ∀ i, ∀ y ∈ T i, ∀ j, y j = 0 ∨ y j = 1)
    (hT : ∀ i, IsSublattice (T i)) (ha : ∀ i j, 0 < a i j) (h0 : ∀ j, d j 0 = 0)
    (hd : ∀ j, ConcaveOn ℝ (Set.Ici 0) (d j)) (hr : ∀ i, SupermodularOn (r i) (T i)) :
    (Game.box T (consumptionPayoff r a fun i j z => a i j / z * d j z)).IsSupermodular :=
  claim_4_4_6_supermodular hT01 hT ha
    (fun i j => (claim_4_4_6_average_cost (h0 j) (hd j)).2 (a i j) (ha i j)) hr

/-- An instance: two consumers and two products, each consumer can choose product `0` only together
with product `1`, amounts `1`, cost of production `min z 1`, and the return `y₀ y₁`. -/
theorem claim_4_4_6_instance :
    let T : Fin 2 → Set (Fin 2 → ℝ) := fun _ => {y | (∀ j, y j = 0 ∨ y j = 1) ∧ y 0 - y 1 ≤ 0}
    let G := Game.box T (consumptionPayoff (fun _ y => y 0 * y 1) (fun _ _ => 1)
      fun _ _ z => 1 / z * min z 1)
    G.IsSupermodular ∧ G.HasExtremeEquilibria ∧ G.EntryMonotone := by
  intro T G
  have hT01 : ∀ i, ∀ y ∈ T i, ∀ j, y j = 0 ∨ y j = 1 := fun _ y hy => hy.1
  have hT : ∀ i, IsSublattice (T i) := fun _ => by
    simpa [T] using (claim_4_4_6_strategies ({(0, 1)} : Set (Fin 2 × Fin 2))).2.1
  have hne : ∀ i, (T i).Nonempty := fun _ => ⟨0, by simp [T]⟩
  have hc : ∀ _ _ : Fin 2, AntitoneOn (fun z : ℝ => 1 / z * min z 1) (Set.Ici 1) := fun _ _ =>
    (claim_4_4_6_average_cost (d := fun z => min z 1) (by simp)
      ((concaveOn_id (convex_Ici 0)).inf (concaveOn_const 1 (convex_Ici 0)))).2 1 one_pos
  have hr : ∀ i, SupermodularOn (fun y : Fin 2 → ℝ => y 0 * y 1) (T i) := by
    intro i p hp q hq
    rcases hp.1 0 with h | h <;> rcases hp.1 1 with h' | h' <;> rcases hq.1 0 with k | k <;>
      rcases hq.1 1 with k' | k' <;> simp [h, h', k, k']
  exact ⟨claim_4_4_6_supermodular hT01 hT (fun _ _ => one_pos) hc hr,
    claim_4_4_6_equilibria hT01 hT hne (fun _ _ => one_pos) hc hr,
    claim_4_4_6_entry hT01 hT hne (fun _ _ => one_pos) hc hr⟩

end Topkis.SupermodularGames
