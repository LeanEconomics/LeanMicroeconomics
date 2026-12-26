/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import TopkisNetworksPlanning.TransshipmentProblem

/-!
# Examples 3.4.1, 3.4.2 and 3.4.3

Topkis, *Supermodularity and Complementarity*, pp. 130-131. In the two-stage transshipment problem
two warehouses need not be substitutes (`example_3_4_1`), a warehouse and a customer need not be
complements (`example_3_4_2`), and a factory and a warehouse need not be complements
(`example_3_4_3`).

Factories, warehouses and customers are numbered from `0`. The costs that the book takes to be
arbitrarily large are arbitrary numbers that are at least `1`; this is enough. Every optimal cost is
computed exactly, with a feasible plan and a feasible dual solution of the same value
(`transshipSetCost_certificate`).
-/

namespace Topkis.NetworksPlanning

open Topkis.SupermodularFunctions

variable {I J K : Type*}

/-- **Optimality certificate** for given sets of factories, warehouses and customers: a feasible
plan `(y, z)` and a feasible dual solution `(w, u, v)` with the same value `r`. -/
theorem transshipSetCost_certificate {a : I → J → ℝ} {b : J → K → ℝ} {S : I → ℝ} {D : K → ℝ}
    {A : Finset I} {C : Finset J} {B : Finset K} {r : ℝ} (y : I → J → ℝ) (z : J → K → ℝ)
    (w : I → ℝ) (u : J → ℝ) (v : K → ℝ) (h1 : ∀ i ∈ A, ∑ j ∈ C, y i j ≤ S i)
    (h2 : ∀ j ∈ C, ∑ i ∈ A, y i j = ∑ k ∈ B, z j k) (h3 : ∀ k ∈ B, D k ≤ ∑ j ∈ C, z j k)
    (h4 : ∀ i j, 0 ≤ y i j) (h5 : ∀ j k, 0 ≤ z j k)
    (hr : ∑ i ∈ A, ∑ j ∈ C, a i j * y i j + ∑ j ∈ C, ∑ k ∈ B, b j k * z j k = r)
    (d1 : ∀ i ∈ A, ∀ j ∈ C, u j - w i ≤ a i j) (d2 : ∀ j ∈ C, ∀ k ∈ B, v k - u j ≤ b j k)
    (d3 : ∀ i, 0 ≤ w i) (d4 : ∀ k, 0 ≤ v k)
    (hd : -∑ i ∈ A, S i * w i + ∑ k ∈ B, D k * v k = r) :
    transshipSetCost a b S D A C B = r := by
  have e1 : ∀ (c x : I → J → ℝ), ∑ i : A, ∑ j : C, c i j * x i j =
      ∑ i ∈ A, ∑ j ∈ C, c i j * x i j := fun c x => subCosts_shippingCost c x A C
  have e2 : ∀ (c x : J → K → ℝ), ∑ i : C, ∑ j : B, c i j * x i j =
      ∑ i ∈ C, ∑ j ∈ B, c i j * x i j := fun c x => subCosts_shippingCost c x C B
  refine IsLeast.csInf_eq ⟨⟨(subCosts A C y, subCosts C B z), ⟨fun i => ?_, fun j => ?_,
    fun k => ?_, fun i j => h4 i j, fun j k => h5 j k⟩, ?_⟩, ?_⟩
  · rw [neg_le_neg_iff, Finset.sum_coe_sort C fun j => y i j]
    exact h1 i i.2
  · rw [Finset.sum_coe_sort A fun i => y i j, Finset.sum_coe_sort B fun k => z j k, h2 j j.2,
      sub_self]
  · rw [Finset.sum_coe_sort C fun j => z j k]
    exact h3 k k.2
  · rw [← hr, transshipPlanCost, e1, e2]
  · rintro _ ⟨p, hp, rfl⟩
    have h := transship_weak_duality hp (a := subCosts A C a) (b := subCosts C B b)
      (q := (subVec A w, subVec C u, subVec B v))
      ⟨fun i j => d1 i i.2 j j.2, fun j k => d2 j j.2 k k.2, fun i => d3 i, fun k => d4 k⟩
    rw [Finset.sum_coe_sort A fun i => S i * w i, Finset.sum_coe_sort B fun k => D k * v k,
      hd] at h
    exact h

/-- Costs that are `0` on the listed pairs and given by `M` elsewhere. -/
def zeroCostOn [DecidableEq I] [DecidableEq J] (Z : Finset (I × J)) (M : I → J → ℝ) (i : I)
    (j : J) : ℝ :=
  if (i, j) ∈ Z then 0 else M i j

/-- A lower bound for costs that are `0` on the listed pairs. -/
theorem le_zeroCostOn [DecidableEq I] [DecidableEq J] {Z : Finset (I × J)} {M : I → J → ℝ}
    (hM : ∀ i j, 1 ≤ M i j) {r : ℝ} {i : I} {j : J} (h : r ≤ if (i, j) ∈ Z then 0 else 1) :
    r ≤ zeroCostOn Z M i j := by
  unfold zeroCostOn
  split_ifs at h ⊢ with hz
  · exact h
  · exact h.trans (hM i j)

/-! ### Example 3.4.1 -/

/-- The optimal cost `F(T)` of **Example 3.4.1** (Topkis, pp. 130-131) when the warehouses present
are `0`, `2` and those in `T ⊆ {1, 3}`. The unit costs are `0` on the listed pairs, `1` from
warehouse `0` to customer `0`, and given by `M` and `N` elsewhere. -/
noncomputable def example341Cost (M : Fin 3 → Fin 4 → ℝ) (N : Fin 4 → Fin 3 → ℝ)
    (T : Finset (Fin 4)) : ℝ :=
  transshipSetCost (zeroCostOn {(0, 0), (1, 1), (1, 2), (2, 3)} M)
    (zeroCostOn {(1, 0), (2, 1), (2, 2), (3, 2)} fun j k => if (j, k) = (0, 0) then 1 else N j k)
    ![1, 2, 1] ![1, 1, 1] Finset.univ ({0, 2} ∪ T) Finset.univ

/-- **Example 3.4.1** (Topkis, pp. 130-131): `F(∅) = F({j₂}) = F({j₄}) = 1` and `F({j₂, j₄}) = 0`,
so the warehouses `j₂` and `j₄` are not substitutes. In particular the optimal cost is not
supermodular in the set of warehouses. The numbers `M` and `N` only have to be at least `1`. -/
theorem example_3_4_1 {M : Fin 3 → Fin 4 → ℝ} {N : Fin 4 → Fin 3 → ℝ} (hM : ∀ i j, 1 ≤ M i j)
    (hN : ∀ j k, 1 ≤ N j k) :
    example341Cost M N ∅ = 1 ∧ example341Cost M N {1} = 1 ∧ example341Cost M N {3} = 1 ∧
      example341Cost M N {1, 3} = 0 ∧
      example341Cost M N {1, 3} + example341Cost M N ∅ <
        example341Cost M N {1} + example341Cost M N {3} ∧
      ¬ SupermodularOn (example341Cost M N) Set.univ := by
  have hN' : ∀ j k, 1 ≤ if (j, k) = (0, 0) then 1 else N j k := by
    intro j k
    split_ifs
    exacts [le_rfl, hN j k]
  have h0 : example341Cost M N ∅ = 1 := by
    unfold example341Cost
    refine transshipSetCost_certificate ![![1, 0, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 0]]
      ![![1, 0, 0], ![0, 0, 0], ![0, 1, 1], ![0, 0, 0]] ![0, 0, 0] ![0, 0, 0, 0] ![1, 0, 0]
      ?_ ?_ ?_ ?_ ?_ ?_ (fun i hi j hj => le_zeroCostOn hM ?_)
      (fun j hj k hk => le_zeroCostOn hN' ?_) ?_ ?_ ?_
    · intro i
      fin_cases i <;> norm_num [Fin.sum_univ_succ]
    · intro j
      fin_cases j <;> norm_num [Fin.sum_univ_succ]
    · intro k
      fin_cases k <;> norm_num [Fin.sum_univ_succ]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num
    · intro j k
      fin_cases j <;> fin_cases k <;> norm_num
    · norm_num [zeroCostOn, Fin.sum_univ_succ]
    · revert hi hj
      fin_cases i <;> fin_cases j <;> norm_num
    · revert hj hk
      fin_cases j <;> fin_cases k <;> norm_num
    · intro i
      fin_cases i <;> norm_num
    · intro k
      fin_cases k <;> norm_num
    · norm_num [Fin.sum_univ_succ]
  have h1 : example341Cost M N {1} = 1 := by
    unfold example341Cost
    refine transshipSetCost_certificate ![![1, 0, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 0]]
      ![![1, 0, 0], ![0, 0, 0], ![0, 1, 1], ![0, 0, 0]] ![0, 1, 0] ![0, 1, 1, 0] ![1, 1, 1]
      ?_ ?_ ?_ ?_ ?_ ?_ (fun i hi j hj => le_zeroCostOn hM ?_)
      (fun j hj k hk => le_zeroCostOn hN' ?_) ?_ ?_ ?_
    · intro i
      fin_cases i <;> norm_num [Fin.sum_univ_succ]
    · intro j
      fin_cases j <;> norm_num [Fin.sum_univ_succ]
    · intro k
      fin_cases k <;> norm_num [Fin.sum_univ_succ]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num
    · intro j k
      fin_cases j <;> fin_cases k <;> norm_num
    · norm_num [zeroCostOn, Fin.sum_univ_succ]
    · revert hi hj
      fin_cases i <;> fin_cases j <;> norm_num
    · revert hj hk
      fin_cases j <;> fin_cases k <;> norm_num
    · intro i
      fin_cases i <;> norm_num
    · intro k
      fin_cases k <;> norm_num
    · norm_num [Fin.sum_univ_succ]
  have h2 : example341Cost M N {3} = 1 := by
    unfold example341Cost
    refine transshipSetCost_certificate ![![1, 0, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 0]]
      ![![1, 0, 0], ![0, 0, 0], ![0, 1, 1], ![0, 0, 0]] ![0, 0, 0] ![0, 0, 0, 0] ![1, 0, 0]
      ?_ ?_ ?_ ?_ ?_ ?_ (fun i hi j hj => le_zeroCostOn hM ?_)
      (fun j hj k hk => le_zeroCostOn hN' ?_) ?_ ?_ ?_
    · intro i
      fin_cases i <;> norm_num [Fin.sum_univ_succ]
    · intro j
      fin_cases j <;> norm_num [Fin.sum_univ_succ]
    · intro k
      fin_cases k <;> norm_num [Fin.sum_univ_succ]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num
    · intro j k
      fin_cases j <;> fin_cases k <;> norm_num
    · norm_num [zeroCostOn, Fin.sum_univ_succ]
    · revert hi hj
      fin_cases i <;> fin_cases j <;> norm_num
    · revert hj hk
      fin_cases j <;> fin_cases k <;> norm_num
    · intro i
      fin_cases i <;> norm_num
    · intro k
      fin_cases k <;> norm_num
    · norm_num [Fin.sum_univ_succ]
  have h3 : example341Cost M N {1, 3} = 0 := by
    unfold example341Cost
    refine transshipSetCost_certificate ![![0, 0, 0, 0], ![0, 1, 1, 0], ![0, 0, 0, 1]]
      ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] ![0, 0, 0] ![0, 0, 0, 0] ![0, 0, 0]
      ?_ ?_ ?_ ?_ ?_ ?_ (fun i hi j hj => le_zeroCostOn hM ?_)
      (fun j hj k hk => le_zeroCostOn hN' ?_) ?_ ?_ ?_
    · intro i
      fin_cases i <;> norm_num [Fin.sum_univ_succ]
    · intro j
      fin_cases j <;> norm_num [Fin.sum_univ_succ]
    · intro k
      fin_cases k <;> norm_num [Fin.sum_univ_succ]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num
    · intro j k
      fin_cases j <;> fin_cases k <;> norm_num
    · norm_num [zeroCostOn, Fin.sum_univ_succ]
    · revert hi hj
      fin_cases i <;> fin_cases j <;> norm_num
    · revert hj hk
      fin_cases j <;> fin_cases k <;> norm_num
    · intro i
      fin_cases i <;> norm_num
    · intro k
      fin_cases k <;> norm_num
    · norm_num [Fin.sum_univ_succ]
  refine ⟨h0, h1, h2, h3, by rw [h0, h1, h2, h3]; norm_num, fun h => ?_⟩
  have h4 := h (Set.mem_univ {1}) (Set.mem_univ {3})
  rw [show ({1} ⊔ {3} : Finset (Fin 4)) = {1, 3} by decide,
    show ({1} ⊓ {3} : Finset (Fin 4)) = ∅ by decide, h0, h1, h2, h3] at h4
  norm_num at h4

/-! ### Example 3.4.2 -/

/-- The optimal cost `F(T)` of **Example 3.4.2** (Topkis, p. 131) when the warehouses present are
`0`, `2` and those in `C ⊆ {1}`, and the customers present are `0`, `1` and those in `B ⊆ {2}`; so
`T` is `C ∪ B` in the book. -/
noncomputable def example342Cost (M : Fin 2 → Fin 3 → ℝ) (N : Fin 3 → Fin 3 → ℝ)
    (C B : Finset (Fin 3)) : ℝ :=
  transshipSetCost (zeroCostOn {(0, 0), (1, 1), (1, 2)} M)
    (zeroCostOn {(1, 0), (2, 1), (2, 2)} fun j k => if (j, k) = (0, 0) then 1 else N j k)
    ![1, 2] ![1, 1, 1] Finset.univ ({0, 2} ∪ C) ({0, 1} ∪ B)

/-- **Example 3.4.2** (Topkis, p. 131): `F(∅) = F({k₃}) = F({j₂, k₃}) = 1` and `F({j₂}) = 0`, so the
warehouse `j₂` and the customer `k₃` are not complements. -/
theorem example_3_4_2 {M : Fin 2 → Fin 3 → ℝ} {N : Fin 3 → Fin 3 → ℝ} (hM : ∀ i j, 1 ≤ M i j)
    (hN : ∀ j k, 1 ≤ N j k) :
    example342Cost M N ∅ ∅ = 1 ∧ example342Cost M N {1} ∅ = 0 ∧ example342Cost M N ∅ {2} = 1 ∧
      example342Cost M N {1} {2} = 1 ∧
      example342Cost M N {1} ∅ + example342Cost M N ∅ {2} <
        example342Cost M N {1} {2} + example342Cost M N ∅ ∅ := by
  have hN' : ∀ j k, 1 ≤ if (j, k) = (0, 0) then 1 else N j k := by
    intro j k
    split_ifs
    exacts [le_rfl, hN j k]
  have h0 : example342Cost M N ∅ ∅ = 1 := by
    unfold example342Cost
    refine transshipSetCost_certificate ![![1, 0, 0], ![0, 0, 1]]
      ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0]] ![0, 0] ![0, 0, 0] ![1, 0, 0]
      ?_ ?_ ?_ ?_ ?_ ?_ (fun i hi j hj => le_zeroCostOn hM ?_)
      (fun j hj k hk => le_zeroCostOn hN' ?_) ?_ ?_ ?_
    · intro i
      fin_cases i <;> norm_num [Fin.sum_univ_succ]
    · intro j
      fin_cases j <;> norm_num [Fin.sum_univ_succ]
    · intro k
      fin_cases k <;> norm_num [Fin.sum_univ_succ]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num
    · intro j k
      fin_cases j <;> fin_cases k <;> norm_num
    · norm_num [zeroCostOn, Fin.sum_univ_succ]
    · revert hi hj
      fin_cases i <;> fin_cases j <;> norm_num
    · revert hj hk
      fin_cases j <;> fin_cases k <;> norm_num
    · intro i
      fin_cases i <;> norm_num
    · intro k
      fin_cases k <;> norm_num
    · norm_num [Fin.sum_univ_succ]
  have h1 : example342Cost M N {1} ∅ = 0 := by
    unfold example342Cost
    refine transshipSetCost_certificate ![![0, 0, 0], ![0, 1, 1]]
      ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0]] ![0, 0] ![0, 0, 0] ![0, 0, 0]
      ?_ ?_ ?_ ?_ ?_ ?_ (fun i hi j hj => le_zeroCostOn hM ?_)
      (fun j hj k hk => le_zeroCostOn hN' ?_) ?_ ?_ ?_
    · intro i
      fin_cases i <;> norm_num [Fin.sum_univ_succ]
    · intro j
      fin_cases j <;> norm_num [Fin.sum_univ_succ]
    · intro k
      fin_cases k <;> norm_num [Fin.sum_univ_succ]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num
    · intro j k
      fin_cases j <;> fin_cases k <;> norm_num
    · norm_num [zeroCostOn, Fin.sum_univ_succ]
    · revert hi hj
      fin_cases i <;> fin_cases j <;> norm_num
    · revert hj hk
      fin_cases j <;> fin_cases k <;> norm_num
    · intro i
      fin_cases i <;> norm_num
    · intro k
      fin_cases k <;> norm_num
    · norm_num [Fin.sum_univ_succ]
  have h2 : example342Cost M N ∅ {2} = 1 := by
    unfold example342Cost
    refine transshipSetCost_certificate ![![1, 0, 0], ![0, 0, 2]]
      ![![1, 0, 0], ![0, 0, 0], ![0, 1, 1]] ![0, 0] ![0, 0, 0] ![1, 0, 0]
      ?_ ?_ ?_ ?_ ?_ ?_ (fun i hi j hj => le_zeroCostOn hM ?_)
      (fun j hj k hk => le_zeroCostOn hN' ?_) ?_ ?_ ?_
    · intro i
      fin_cases i <;> norm_num [Fin.sum_univ_succ]
    · intro j
      fin_cases j <;> norm_num [Fin.sum_univ_succ]
    · intro k
      fin_cases k <;> norm_num [Fin.sum_univ_succ]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num
    · intro j k
      fin_cases j <;> fin_cases k <;> norm_num
    · norm_num [zeroCostOn, Fin.sum_univ_succ]
    · revert hi hj
      fin_cases i <;> fin_cases j <;> norm_num
    · revert hj hk
      fin_cases j <;> fin_cases k <;> norm_num
    · intro i
      fin_cases i <;> norm_num
    · intro k
      fin_cases k <;> norm_num
    · norm_num [Fin.sum_univ_succ]
  have h3 : example342Cost M N {1} {2} = 1 := by
    unfold example342Cost
    refine transshipSetCost_certificate ![![1, 0, 0], ![0, 0, 2]]
      ![![1, 0, 0], ![0, 0, 0], ![0, 1, 1]] ![0, 1] ![0, 1, 1] ![1, 1, 1]
      ?_ ?_ ?_ ?_ ?_ ?_ (fun i hi j hj => le_zeroCostOn hM ?_)
      (fun j hj k hk => le_zeroCostOn hN' ?_) ?_ ?_ ?_
    · intro i
      fin_cases i <;> norm_num [Fin.sum_univ_succ]
    · intro j
      fin_cases j <;> norm_num [Fin.sum_univ_succ]
    · intro k
      fin_cases k <;> norm_num [Fin.sum_univ_succ]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num
    · intro j k
      fin_cases j <;> fin_cases k <;> norm_num
    · norm_num [zeroCostOn, Fin.sum_univ_succ]
    · revert hi hj
      fin_cases i <;> fin_cases j <;> norm_num
    · revert hj hk
      fin_cases j <;> fin_cases k <;> norm_num
    · intro i
      fin_cases i <;> norm_num
    · intro k
      fin_cases k <;> norm_num
    · norm_num [Fin.sum_univ_succ]
  exact ⟨h0, h1, h2, h3, by rw [h0, h1, h2, h3]; norm_num⟩

/-! ### Example 3.4.3 -/

/-- The optimal cost `F(T)` of **Example 3.4.3** (Topkis, p. 131) when the factories present are
`0`, `1` and those in `A ⊆ {2}`, and the warehouses present are `0`, `2` and those in `C ⊆ {1}`; so
`T` is `A ∪ C` in the book. All costs `b` are given in this example. -/
noncomputable def example343Cost (M : Fin 3 → Fin 3 → ℝ) (A C : Finset (Fin 3)) : ℝ :=
  transshipSetCost (zeroCostOn {(0, 0), (1, 1), (2, 2)} M)
    (zeroCostOn {(1, 0), (2, 0)} fun (_ : Fin 3) (_ : Fin 1) => 1)
    ![1, 1, 1] ![1] ({0, 1} ∪ A) ({0, 2} ∪ C) Finset.univ

/-- **Example 3.4.3** (Topkis, p. 131): `F(∅) = 1` and `F({i₃}) = F({j₂}) = F({i₃, j₂}) = 0`, so the
factory `i₃` and the warehouse `j₂` are not complements. -/
theorem example_3_4_3 {M : Fin 3 → Fin 3 → ℝ} (hM : ∀ i j, 1 ≤ M i j) :
    example343Cost M ∅ ∅ = 1 ∧ example343Cost M {2} ∅ = 0 ∧ example343Cost M ∅ {1} = 0 ∧
      example343Cost M {2} {1} = 0 ∧
      example343Cost M {2} ∅ + example343Cost M ∅ {1} <
        example343Cost M {2} {1} + example343Cost M ∅ ∅ := by
  have hN' : ∀ (_ : Fin 3) (_ : Fin 1), (1 : ℝ) ≤ 1 := fun _ _ => le_rfl
  have h0 : example343Cost M ∅ ∅ = 1 := by
    unfold example343Cost
    refine transshipSetCost_certificate ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
      ![![1], ![0], ![0]] ![0, 0, 0] ![0, 0, 1] ![1]
      ?_ ?_ ?_ ?_ ?_ ?_ (fun i hi j hj => le_zeroCostOn hM ?_)
      (fun j hj k hk => le_zeroCostOn hN' ?_) ?_ ?_ ?_
    · intro i
      fin_cases i <;> norm_num [Fin.sum_univ_succ]
    · intro j
      fin_cases j <;> norm_num [Fin.sum_univ_succ]
    · intro k
      fin_cases k
      norm_num [Fin.sum_univ_succ]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num
    · intro j k
      fin_cases j <;> fin_cases k <;> norm_num
    · norm_num [zeroCostOn, Fin.sum_univ_succ]
    · revert hi hj
      fin_cases i <;> fin_cases j <;> norm_num
    · revert hj hk
      fin_cases j <;> fin_cases k <;> norm_num
    · intro i
      fin_cases i <;> norm_num
    · intro k
      fin_cases k
      norm_num
    · norm_num [Fin.sum_univ_succ]
  have h1 : example343Cost M {2} ∅ = 0 := by
    unfold example343Cost
    refine transshipSetCost_certificate ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]]
      ![![0], ![0], ![1]] ![0, 0, 0] ![0, 0, 0] ![0]
      ?_ ?_ ?_ ?_ ?_ ?_ (fun i hi j hj => le_zeroCostOn hM ?_)
      (fun j hj k hk => le_zeroCostOn hN' ?_) ?_ ?_ ?_
    · intro i
      fin_cases i <;> norm_num [Fin.sum_univ_succ]
    · intro j
      fin_cases j <;> norm_num [Fin.sum_univ_succ]
    · intro k
      fin_cases k
      norm_num [Fin.sum_univ_succ]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num
    · intro j k
      fin_cases j <;> fin_cases k <;> norm_num
    · norm_num [zeroCostOn, Fin.sum_univ_succ]
    · revert hi hj
      fin_cases i <;> fin_cases j <;> norm_num
    · revert hj hk
      fin_cases j <;> fin_cases k <;> norm_num
    · intro i
      fin_cases i <;> norm_num
    · intro k
      fin_cases k
      norm_num
    · norm_num [Fin.sum_univ_succ]
  have h2 : example343Cost M ∅ {1} = 0 := by
    unfold example343Cost
    refine transshipSetCost_certificate ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]]
      ![![0], ![1], ![0]] ![0, 0, 0] ![0, 0, 0] ![0]
      ?_ ?_ ?_ ?_ ?_ ?_ (fun i hi j hj => le_zeroCostOn hM ?_)
      (fun j hj k hk => le_zeroCostOn hN' ?_) ?_ ?_ ?_
    · intro i
      fin_cases i <;> norm_num [Fin.sum_univ_succ]
    · intro j
      fin_cases j <;> norm_num [Fin.sum_univ_succ]
    · intro k
      fin_cases k
      norm_num [Fin.sum_univ_succ]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num
    · intro j k
      fin_cases j <;> fin_cases k <;> norm_num
    · norm_num [zeroCostOn, Fin.sum_univ_succ]
    · revert hi hj
      fin_cases i <;> fin_cases j <;> norm_num
    · revert hj hk
      fin_cases j <;> fin_cases k <;> norm_num
    · intro i
      fin_cases i <;> norm_num
    · intro k
      fin_cases k
      norm_num
    · norm_num [Fin.sum_univ_succ]
  have h3 : example343Cost M {2} {1} = 0 := by
    unfold example343Cost
    refine transshipSetCost_certificate ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]]
      ![![0], ![1], ![0]] ![0, 0, 0] ![0, 0, 0] ![0]
      ?_ ?_ ?_ ?_ ?_ ?_ (fun i hi j hj => le_zeroCostOn hM ?_)
      (fun j hj k hk => le_zeroCostOn hN' ?_) ?_ ?_ ?_
    · intro i
      fin_cases i <;> norm_num [Fin.sum_univ_succ]
    · intro j
      fin_cases j <;> norm_num [Fin.sum_univ_succ]
    · intro k
      fin_cases k
      norm_num [Fin.sum_univ_succ]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num
    · intro j k
      fin_cases j <;> fin_cases k <;> norm_num
    · norm_num [zeroCostOn, Fin.sum_univ_succ]
    · revert hi hj
      fin_cases i <;> fin_cases j <;> norm_num
    · revert hj hk
      fin_cases j <;> fin_cases k <;> norm_num
    · intro i
      fin_cases i <;> norm_num
    · intro k
      fin_cases k
      norm_num
    · norm_num [Fin.sum_univ_succ]
  exact ⟨h0, h1, h2, h3, by rw [h0, h1, h2, h3]; norm_num⟩

end Topkis.NetworksPlanning
