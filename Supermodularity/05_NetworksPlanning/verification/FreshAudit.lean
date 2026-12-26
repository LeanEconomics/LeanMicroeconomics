import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Order.Compact
import MWGProduction.AppendixMM
import TopkisSupermodularFunctions.Definitions
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import TopkisLattices.InducedOrder
import TopkisSupermodularFunctions.Maximizers
import TopkisSupermodularFunctions.Preservation
import TopkisSupermodularFunctions.SupermodularExamples
import TopkisComparativeStatics.IncreasingSolutions
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.Chain
import TopkisComparativeStatics.IncreasingSelections
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.Semicontinuity.Basic
import TopkisSupermodularFunctions.Algebra
import TopkisSupermodularFunctions.ConvexComposition
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Fintype.Powerset
import TopkisSupermodularFunctions.IncreasingDifferences
import Mathlib.Data.Fintype.Sum
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The transportation problem and its dual

Topkis, *Supermodularity and Complementarity*, Section 3.4.1, pp. 125-129.

* Linear-programming duality and Farkas' lemma for constraints and variables indexed by any finite
  types, from the versions for `Fin` in MWG, Appendix M.M (`transport_lp_duality`,
  `transport_lp_farkas`).
* The transportation problem (`transportShipments`, `shippingCost`, `transportCost`) and its dual
  (`transportDualFeasible`, `transportDualObjective`, `transportDualSolutions`), and the generalized
  transportation problem of p. 129 with yields `γ i k` (`genShipments`, `genCost`, ...). The
  transportation problem is the case `γ = 1`.
* Feasibility, existence of optimal shipments and of optimal dual solutions, and equality of the two
  values (`transport_duality`, `genTransport_duality`).
* The optimal cost with values in `EReal`, which is `⊤` when the demands cannot be met, equals the
  supremum of the dual objective without any condition (`transport_duality_ereal`).

No sign is imposed on the unit costs `c i k`.
-/

namespace Topkis.NetworksPlanning

open Topkis.SupermodularFunctions

/-! ### Linear programming with finite index types -/

/-- **Linear-programming duality** (used on p. 128 with a reference to Dantzig) for finite index
types: if `x` maximizes `∑ f n * x n` subject to `∑ A r n * x n ≤ b r` and `x ≥ 0`, then there is a
feasible solution of the dual problem with the same value. -/
theorem transport_lp_duality {R N : Type*} [Fintype R] [Fintype N] (A : R → N → ℝ) (b : R → ℝ)
    (f : N → ℝ) {x : N → ℝ} (hx0 : ∀ n, 0 ≤ x n) (hx : ∀ r, ∑ n, A r n * x n ≤ b r)
    (hmax : ∀ y : N → ℝ, (∀ n, 0 ≤ y n) → (∀ r, ∑ n, A r n * y n ≤ b r) →
      ∑ n, f n * y n ≤ ∑ n, f n * x n) :
    ∃ l : R → ℝ, (∀ r, 0 ≤ l r) ∧ (∀ n, f n ≤ ∑ r, A r n * l r) ∧
      ∑ r, b r * l r = ∑ n, f n * x n := by
  classical
  let e := Fintype.equivFin R
  let d := Fintype.equivFin N
  have hsum : ∀ (g h : N → ℝ), ∑ j, g (d.symm j) * h (d.symm j) = ∑ n, g n * h n := fun g h =>
    Equiv.sum_comp d.symm fun n => g n * h n
  have hsumR : ∀ (g h : R → ℝ), ∑ j, g (e.symm j) * h (e.symm j) = ∑ n, g n * h n := fun g h =>
    Equiv.sum_comp e.symm fun n => g n * h n
  have hfeas : (fun j => x (d.symm j)) ∈ MWG.Production.primalFeasible
      (Matrix.of fun i j => A (e.symm i) (d.symm j)) (fun i => b (e.symm i)) := by
    refine ⟨fun j => hx0 _, fun i => ?_⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [hsum (A (e.symm i)) x]
    exact hx _
  obtain ⟨l, hl, hval, -⟩ := MWG.Production.theorem_M_M_1 (f := fun j => f (d.symm j)) hfeas (by
    intro y hy
    have hy1 := hy.1
    have hy2 := hy.2
    have h := hmax (fun n => y (d n)) (fun n => hy1 _) (fun r => by
      have h2 := hy2 (e r)
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.symm_apply_apply] at h2
      rw [← hsum]
      simpa using h2)
    simp only [dotProduct]
    rw [hsum f x]
    rw [← hsum] at h
    simpa using h)
  refine ⟨fun r => l (e r), fun r => hl.1 _, fun n => ?_, ?_⟩
  · have h2 := hl.2 (d n)
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.transpose_apply,
      Equiv.symm_apply_apply] at h2
    rw [← hsumR]
    simpa using h2
  · simp only [dotProduct] at hval
    rw [hsum f x] at hval
    rw [← hval, ← hsumR]
    simp

/-- **Farkas' lemma** for a system `∑ A r n * x n ≤ b r`, `x ≥ 0`, with finite index types: if it
has no solution, then some `l ≥ 0` has `∑ A r n * l r ≥ 0` for each `n` and `∑ b r * l r < 0`. -/
theorem transport_lp_farkas {R N : Type*} [Fintype R] [Fintype N] (A : R → N → ℝ) (b : R → ℝ)
    (hno : ¬ ∃ x : N → ℝ, (∀ n, 0 ≤ x n) ∧ ∀ r, ∑ n, A r n * x n ≤ b r) :
    ∃ l : R → ℝ, (∀ r, 0 ≤ l r) ∧ (∀ n, 0 ≤ ∑ r, A r n * l r) ∧ ∑ r, b r * l r < 0 := by
  classical
  let e := Fintype.equivFin R
  have hsumR : ∀ (g h : R → ℝ), ∑ j, g (e.symm j) * h (e.symm j) = ∑ n, g n * h n := fun g h =>
    Equiv.sum_comp e.symm fun n => g n * h n
  let a : N ⊕ R → Fin (Fintype.card R) → ℝ :=
    Sum.elim (fun n i => A (e.symm i) n) fun r i => if e.symm i = r then 1 else 0
  have hf := (MWG.Production.farkas a (fun i => b (e.symm i))).not
  rw [not_not] at hf
  obtain ⟨y, hy, hyb⟩ := hf.1 (by
    rintro ⟨lam, hlam, hb⟩
    refine hno ⟨fun n => lam (Sum.inl n), fun n => hlam _, fun r => ?_⟩
    have h := congrFun hb (e r)
    simp only [Equiv.symm_apply_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_sum_type, a, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
    rw [h]
    have h0 : 0 ≤ lam (Sum.inr r) := hlam _
    have h1 : ∑ n, A r n * lam (Sum.inl n) = ∑ n, lam (Sum.inl n) * A r n :=
      Finset.sum_congr rfl fun n _ => mul_comm _ _
    linarith)
  refine ⟨fun r => -y (e r), fun r => ?_, fun n => ?_, ?_⟩
  · have h := hy (Sum.inr r)
    have h2 : y ⬝ᵥ a (Sum.inr r) = y (e r) := by
      simp only [dotProduct, a, Sum.elim_inr, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (e r)]
      · simp
      · intro i _ hi
        have : e.symm i ≠ r := fun h => hi (by rw [← h, Equiv.apply_symm_apply])
        simp [this]
      · simp
    rw [h2] at h
    linarith
  · have h := hy (Sum.inl n)
    simp only [dotProduct, a, Sum.elim_inl] at h
    rw [← hsumR]
    simp only [Equiv.apply_symm_apply, mul_neg, Finset.sum_neg_distrib]
    have h1 : ∑ i, A (e.symm i) n * y i = ∑ i, y i * A (e.symm i) n :=
      Finset.sum_congr rfl fun n _ => mul_comm _ _
    linarith
  · simp only [dotProduct] at hyb
    rw [← hsumR]
    simp only [Equiv.apply_symm_apply, mul_neg, Finset.sum_neg_distrib]
    have h1 : ∑ i, b (e.symm i) * y i = ∑ i, y i * b (e.symm i) :=
      Finset.sum_congr rfl fun n _ => mul_comm _ _
    linarith

/-! ### The problems -/

variable {I K : Type*} [Fintype I] [Fintype K]

/-- The total shipping cost `∑ᵢ ∑ₖ c i k * x i k` (Topkis, p. 125). -/
def shippingCost (c x : I → K → ℝ) : ℝ := ∑ i, ∑ k, c i k * x i k

/-- The feasible shipments of the **transportation problem** with capacities `S` and demands `D`,
with the constraints written as in the book (Topkis, p. 125). -/
def transportShipments (S : I → ℝ) (D : K → ℝ) : Set (I → K → ℝ) :=
  {x | (∀ i, -S i ≤ -∑ k, x i k) ∧ (∀ k, D k ≤ ∑ i, x i k) ∧ ∀ i k, 0 ≤ x i k}

/-- The **optimal cost** `g(S, D)` of the transportation problem (Topkis, p. 126). By
`transport_optimal_exists` it is a minimum when the problem is feasible. -/
noncomputable def transportCost (c : I → K → ℝ) (S : I → ℝ) (D : K → ℝ) : ℝ :=
  sInf (shippingCost c '' transportShipments S D)

/-- The optimal cost with values in the extended reals: `⊤` if the demands cannot be met. -/
noncomputable def transportCostE (c : I → K → ℝ) (S : I → ℝ) (D : K → ℝ) : EReal :=
  sInf ((fun x => (shippingCost c x : EReal)) '' transportShipments S D)

omit [Fintype I] [Fintype K] in
/-- The feasible solutions `(w, v)` of the dual of the transportation problem
(Topkis, pp. 125-126). -/
def transportDualFeasible (c : I → K → ℝ) : Set ((I → ℝ) × (K → ℝ)) :=
  {p | (∀ i k, p.2 k - p.1 i ≤ c i k) ∧ (∀ i, 0 ≤ p.1 i) ∧ ∀ k, 0 ≤ p.2 k}

/-- The dual objective `∑ᵢ -S i * w i + ∑ₖ D k * v k` (Topkis, p. 125). -/
def transportDualObjective (S : I → ℝ) (D : K → ℝ) (p : (I → ℝ) × (K → ℝ)) : ℝ :=
  ∑ i, -S i * p.1 i + ∑ k, D k * p.2 k

/-- The set `Y(S, D)` of optimal solutions of the dual problem (Topkis, p. 126). -/
def transportDualSolutions (c : I → K → ℝ) (S : I → ℝ) (D : K → ℝ) : Set ((I → ℝ) × (K → ℝ)) :=
  argmaxOn (transportDualObjective S D) (transportDualFeasible c)

/-- The feasible shipments of the **generalized transportation problem** (Topkis, p. 129): of the
`x i k` units shipped, `γ i k * x i k` arrive. -/
def genShipments (γ : I → K → ℝ) (S : I → ℝ) (D : K → ℝ) : Set (I → K → ℝ) :=
  {x | (∀ i, -S i ≤ -∑ k, x i k) ∧ (∀ k, D k ≤ ∑ i, γ i k * x i k) ∧ ∀ i k, 0 ≤ x i k}

/-- The optimal cost of the generalized transportation problem (Topkis, p. 129). -/
noncomputable def genCost (c γ : I → K → ℝ) (S : I → ℝ) (D : K → ℝ) : ℝ :=
  sInf (shippingCost c '' genShipments γ S D)

/-- The optimal cost of the generalized transportation problem in the extended reals. -/
noncomputable def genCostE (c γ : I → K → ℝ) (S : I → ℝ) (D : K → ℝ) : EReal :=
  sInf ((fun x => (shippingCost c x : EReal)) '' genShipments γ S D)

omit [Fintype I] [Fintype K] in
/-- The feasible solutions of the dual of the generalized transportation problem. -/
def genDualFeasible (c γ : I → K → ℝ) : Set ((I → ℝ) × (K → ℝ)) :=
  {p | (∀ i k, γ i k * p.2 k - p.1 i ≤ c i k) ∧ (∀ i, 0 ≤ p.1 i) ∧ ∀ k, 0 ≤ p.2 k}

/-- The optimal solutions of the dual of the generalized transportation problem. -/
def genDualSolutions (c γ : I → K → ℝ) (S : I → ℝ) (D : K → ℝ) : Set ((I → ℝ) × (K → ℝ)) :=
  argmaxOn (transportDualObjective S D) (genDualFeasible c γ)

/-- The transportation problem is the generalized one with all yields equal to `1`. -/
theorem transportShipments_eq (S : I → ℝ) (D : K → ℝ) :
    transportShipments S D = genShipments (fun _ _ => 1) S D := by
  simp [transportShipments, genShipments]

/-- The optimal cost as a special case of the generalized problem. -/
theorem transportCost_eq (c : I → K → ℝ) (S : I → ℝ) (D : K → ℝ) :
    transportCost c S D = genCost c (fun _ _ => 1) S D := by
  rw [transportCost, genCost, transportShipments_eq]

/-- The extended optimal cost as a special case of the generalized problem. -/
theorem transportCostE_eq (c : I → K → ℝ) (S : I → ℝ) (D : K → ℝ) :
    transportCostE c S D = genCostE c (fun _ _ => 1) S D := by
  rw [transportCostE, genCostE, transportShipments_eq]

omit [Fintype I] [Fintype K] in
/-- The dual feasible set as a special case of the generalized problem. -/
theorem transportDualFeasible_eq (c : I → K → ℝ) :
    transportDualFeasible c = genDualFeasible c fun _ _ => 1 := by
  simp [transportDualFeasible, genDualFeasible]

/-- The dual solutions as a special case of the generalized problem. -/
theorem transportDualSolutions_eq (c : I → K → ℝ) (S : I → ℝ) (D : K → ℝ) :
    transportDualSolutions c S D = genDualSolutions c (fun _ _ => 1) S D := by
  rw [transportDualSolutions, genDualSolutions, transportDualFeasible_eq]

/-! ### Feasibility -/

/-- With `S ≥ 0` and `D ≥ 0`, the transportation problem is feasible exactly when total capacity is
at least total demand (Topkis, pp. 125, 128). -/
theorem claim_3_4_feasible_iff {S : I → ℝ} {D : K → ℝ} (hS : ∀ i, 0 ≤ S i) (hD : ∀ k, 0 ≤ D k) :
    (transportShipments S D).Nonempty ↔ ∑ k, D k ≤ ∑ i, S i := by
  constructor
  · rintro ⟨x, h1, h2, -⟩
    calc ∑ k, D k ≤ ∑ k, ∑ i, x i k := Finset.sum_le_sum fun k _ => h2 k
      _ = ∑ i, ∑ k, x i k := Finset.sum_comm
      _ ≤ ∑ i, S i := Finset.sum_le_sum fun i _ => neg_le_neg_iff.1 (h1 i)
  · intro h
    have hD0 : 0 ≤ ∑ k, D k := Finset.sum_nonneg fun k _ => hD k
    rcases (hD0.trans h).eq_or_lt with h0 | hpos
    · have hDz : ∀ k, D k = 0 := fun k =>
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hD k).1 (le_antisymm (h0 ▸ h) hD0) k
          (Finset.mem_univ k)
      exact ⟨fun _ _ => 0, fun i => by simpa using hS i, fun k => by simp [hDz k], by simp⟩
    · refine ⟨fun i k => S i * D k / ∑ i, S i, fun i => ?_, fun k => ?_, fun i k => ?_⟩
      · rw [← Finset.sum_div, ← Finset.mul_sum, neg_le_neg_iff, div_le_iff₀ hpos]
        exact mul_le_mul_of_nonneg_left h (hS i)
      · rw [← Finset.sum_div, ← Finset.sum_mul, mul_div_assoc, mul_div_cancel₀ _ hpos.ne']
      · exact div_nonneg (mul_nonneg (hS i) (hD k)) hpos.le

/-- The feasible region of the (generalized) transportation problem is compact: it is closed, and
bounded because `x i k ≤ S i` (Topkis, p. 128). -/
theorem genShipments_isCompact (γ : I → K → ℝ) (S : I → ℝ) (D : K → ℝ) :
    IsCompact (genShipments γ S D) := by
  have hsub : genShipments γ S D ⊆ Set.Icc (fun _ _ => 0) (fun i _ => S i) := by
    rintro x ⟨h1, -, h3⟩
    refine ⟨fun i k => h3 i k, fun i k => ?_⟩
    exact (Finset.single_le_sum (f := fun k => x i k) (fun k _ => h3 i k)
      (Finset.mem_univ k)).trans (neg_le_neg_iff.1 (h1 i))
  refine isCompact_Icc.of_isClosed_subset ?_ hsub
  have e : genShipments γ S D = (⋂ i, {x | -S i ≤ -∑ k, x i k}) ∩
      ((⋂ k, {x | D k ≤ ∑ i, γ i k * x i k}) ∩ ⋂ i, ⋂ k, {x | 0 ≤ x i k}) := by
    ext x
    simp [genShipments]
  rw [e]
  refine (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_iInter fun k => isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun i => isClosed_iInter fun k => isClosed_le (by fun_prop) (by fun_prop)))

/-- A feasible generalized transportation problem has an optimal solution, so that its optimal cost
is a minimum. -/
theorem genTransport_optimal_exists (c γ : I → K → ℝ) {S : I → ℝ} {D : K → ℝ}
    (h : (genShipments γ S D).Nonempty) :
    ∃ x ∈ genShipments γ S D, (∀ y ∈ genShipments γ S D, shippingCost c x ≤ shippingCost c y) ∧
      genCost c γ S D = shippingCost c x := by
  have hcont : Continuous (shippingCost c) := by
    unfold shippingCost
    fun_prop
  obtain ⟨x, hx, hmin⟩ := (genShipments_isCompact γ S D).exists_isMinOn h hcont.continuousOn
  refine ⟨x, hx, fun y hy => hmin hy, ?_⟩
  exact IsLeast.csInf_eq ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩

/-- **Existence of an optimal solution** (Topkis, pp. 125, 128): if `S ≥ 0`, `D ≥ 0` and total
capacity is at least total demand, then `g(S, D)` is the least cost of a feasible shipment. -/
theorem transport_optimal_exists (c : I → K → ℝ) {S : I → ℝ} {D : K → ℝ} (hS : ∀ i, 0 ≤ S i)
    (hD : ∀ k, 0 ≤ D k) (h : ∑ k, D k ≤ ∑ i, S i) :
    IsLeast (shippingCost c '' transportShipments S D) (transportCost c S D) := by
  have hne := (claim_3_4_feasible_iff hS hD).2 h
  rw [transportCost_eq]
  rw [transportShipments_eq] at hne ⊢
  obtain ⟨x, hx, hmin, hval⟩ := genTransport_optimal_exists c _ hne
  exact ⟨⟨x, hx, hval.symm⟩, by rintro _ ⟨y, hy, rfl⟩; exact hval ▸ hmin y hy⟩

/-! ### Duality -/

/-- **Weak duality**: the dual objective is at most the cost of any feasible shipment. -/
theorem genTransport_weak_duality {c γ : I → K → ℝ} {S : I → ℝ} {D : K → ℝ} {x : I → K → ℝ}
    (hx : x ∈ genShipments γ S D) {p : (I → ℝ) × (K → ℝ)} (hp : p ∈ genDualFeasible c γ) :
    transportDualObjective S D p ≤ shippingCost c x := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨p1, p2, p3⟩ := hp
  have a1 : ∑ i, -S i * p.1 i ≤ ∑ i, ∑ k, -(p.1 i * x i k) := Finset.sum_le_sum fun i _ => by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_right (h1 i) (p2 i)]
  have a2 : ∑ k, D k * p.2 k ≤ ∑ i, ∑ k, γ i k * p.2 k * x i k := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    refine (mul_le_mul_of_nonneg_right (h2 k) (p3 k)).trans (le_of_eq ?_)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have a3 : ∑ i, ∑ k, -(p.1 i * x i k) + ∑ i, ∑ k, γ i k * p.2 k * x i k ≤ shippingCost c x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    nlinarith [mul_le_mul_of_nonneg_right (p1 i k) (h3 i k)]
  exact (add_le_add a1 a2).trans a3

omit [Fintype I] [Fintype K] in
/-- The dual of the generalized transportation problem is always feasible. -/
theorem genDualFeasible_nonempty [Finite K] (c γ : I → K → ℝ) :
    (genDualFeasible c γ).Nonempty := by
  have := Fintype.ofFinite K
  refine ⟨(fun i => ∑ k, |c i k|, fun _ => 0), fun i k => ?_, fun i => ?_, fun _ => le_rfl⟩
  · have h := Finset.single_le_sum (f := fun k => |c i k|) (fun k _ => abs_nonneg _)
      (Finset.mem_univ k)
    have h2 := neg_abs_le (c i k)
    simp only [mul_zero, zero_sub] at h ⊢
    linarith
  · exact Finset.sum_nonneg fun k _ => abs_nonneg _

/-- The constraint matrix of the (generalized) transportation problem in the form `A x ≤ b`. -/
def transportMatrix [DecidableEq I] [DecidableEq K] (γ : I → K → ℝ) : I ⊕ K → I × K → ℝ :=
  Sum.elim (fun i n => if i = n.1 then 1 else 0) fun k n => if k = n.2 then -γ n.1 n.2 else 0

/-- The rows of the constraint matrix applied to a shipment. -/
theorem transportMatrix_mul [DecidableEq I] [DecidableEq K] (γ : I → K → ℝ) (x : I × K → ℝ) :
    (∀ i, ∑ n, transportMatrix γ (Sum.inl i) n * x n = ∑ k, x (i, k)) ∧
      ∀ k, ∑ n, transportMatrix γ (Sum.inr k) n * x n = -∑ i, γ i k * x (i, k) := by
  constructor
  · intro i
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp [transportMatrix]
    · intro j _ hj
      simp [transportMatrix, hj.symm]
    · simp
  · intro k
    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single k]
    · simp [transportMatrix]
    · intro j _ hj
      simp [transportMatrix, hj.symm]
    · simp

/-- The columns of the constraint matrix applied to dual variables. -/
theorem transportMatrix_transpose_mul [DecidableEq I] [DecidableEq K] (γ : I → K → ℝ)
    (l : I ⊕ K → ℝ) (i : I) (k : K) :
    ∑ r, transportMatrix γ r (i, k) * l r = l (Sum.inl i) - γ i k * l (Sum.inr k) := by
  simp [transportMatrix, Fintype.sum_sum_type]
  ring

/-- **Duality for the generalized transportation problem** (Topkis, pp. 125, 128-129): if the
primal problem is feasible, then the dual problem has an optimal solution, and the value of the
dual objective at any optimal solution is the optimal cost. -/
theorem genTransport_duality (c γ : I → K → ℝ) {S : I → ℝ} {D : K → ℝ}
    (h : (genShipments γ S D).Nonempty) :
    (genDualSolutions c γ S D).Nonempty ∧
      ∀ p ∈ genDualSolutions c γ S D, transportDualObjective S D p = genCost c γ S D := by
  classical
  obtain ⟨x, hx, hmin, hval⟩ := genTransport_optimal_exists c γ h
  have hA := transportMatrix_mul γ
  obtain ⟨l, hl0, hl, hlv⟩ := transport_lp_duality (transportMatrix γ) (Sum.elim S fun k => -D k)
    (fun n => -c n.1 n.2) (x := fun n => x n.1 n.2) (fun n => hx.2.2 _ _) (by
      rintro (i | k)
      · rw [(hA _).1]
        exact neg_le_neg_iff.1 (hx.1 i)
      · rw [(hA _).2]
        exact neg_le_neg (hx.2.1 k)) (by
      intro y hy0 hy
      have := hmin (fun i k => y (i, k)) ⟨fun i => ?_, fun k => ?_, fun i k => hy0 _⟩
      · simp only [shippingCost] at this
        simp only [neg_mul, Finset.sum_neg_distrib, Fintype.sum_prod_type]
        exact neg_le_neg this
      · have h1 := hy (Sum.inl i)
        rw [(hA _).1] at h1
        exact neg_le_neg h1
      · have h1 := hy (Sum.inr k)
        rw [(hA _).2] at h1
        exact neg_le_neg_iff.1 h1)
  set q : (I → ℝ) × (K → ℝ) := (fun i => l (Sum.inl i), fun k => l (Sum.inr k)) with hq
  have hqF : q ∈ genDualFeasible c γ := by
    refine ⟨fun i k => ?_, fun i => hl0 _, fun k => hl0 _⟩
    have h1 := hl (i, k)
    rw [transportMatrix_transpose_mul] at h1
    simp only [hq]
    linarith
  have hqv : transportDualObjective S D q = shippingCost c x := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib,
      Fintype.sum_prod_type] at hlv
    simp only [transportDualObjective, shippingCost, neg_mul, Finset.sum_neg_distrib, hq]
    linarith
  have hqO : q ∈ genDualSolutions c γ S D :=
    ⟨hqF, fun p hp => hqv ▸ genTransport_weak_duality hx hp⟩
  refine ⟨⟨q, hqO⟩, fun p hp => ?_⟩
  rw [hval, ← hqv]
  exact le_antisymm (hqO.2 p hp.1) (hp.2 q hqF)

/-- **Duality for the transportation problem** (Topkis, pp. 125, 128), for finite sets of factories
and customers: if `S ≥ 0`, `D ≥ 0` and total capacity is at least total demand, then the primal
and the dual problem have optimal solutions, with the same value `g(S, D)`. -/
theorem transport_duality (c : I → K → ℝ) {S : I → ℝ} {D : K → ℝ} (hS : ∀ i, 0 ≤ S i)
    (hD : ∀ k, 0 ≤ D k) (h : ∑ k, D k ≤ ∑ i, S i) :
    (∃ x ∈ transportShipments S D, shippingCost c x = transportCost c S D ∧
      ∀ y ∈ transportShipments S D, shippingCost c x ≤ shippingCost c y) ∧
    (transportDualSolutions c S D).Nonempty ∧
      ∀ p ∈ transportDualSolutions c S D, transportDualObjective S D p = transportCost c S D := by
  obtain ⟨⟨x, hx, hv⟩, hl⟩ := transport_optimal_exists c hS hD h
  refine ⟨⟨x, hx, hv, fun y hy => hv ▸ hl ⟨y, hy, rfl⟩⟩, ?_⟩
  have hne : (transportShipments S D).Nonempty := ⟨x, hx⟩
  rw [transportShipments_eq] at hne
  rw [transportCost_eq, transportDualSolutions_eq]
  exact genTransport_duality c _ hne

/-- **Optimality certificate**: a feasible shipment and a feasible dual solution with equal values
are both optimal. -/
theorem transport_certificate {c : I → K → ℝ} {S : I → ℝ} {D : K → ℝ} {x : I → K → ℝ}
    (hx : x ∈ transportShipments S D) {p : (I → ℝ) × (K → ℝ)} (hp : p ∈ transportDualFeasible c)
    (h : shippingCost c x = transportDualObjective S D p) :
    transportCost c S D = shippingCost c x ∧ p ∈ transportDualSolutions c S D := by
  rw [transportShipments_eq] at hx
  rw [transportDualFeasible_eq] at hp
  rw [transportCost_eq, transportDualSolutions_eq]
  refine ⟨IsLeast.csInf_eq ⟨⟨x, hx, rfl⟩, ?_⟩, hp, fun q hq => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact h ▸ genTransport_weak_duality hy hp
  · exact h ▸ genTransport_weak_duality hx hq

/-! ### Costs in the extended reals -/

/-- When the problem is feasible, the extended optimal cost is the real one. -/
theorem genCostE_eq_coe (c γ : I → K → ℝ) {S : I → ℝ} {D : K → ℝ}
    (h : (genShipments γ S D).Nonempty) : genCostE c γ S D = (genCost c γ S D : EReal) := by
  obtain ⟨x, hx, hmin, hval⟩ := genTransport_optimal_exists c γ h
  rw [hval]
  exact IsLeast.csInf_eq ⟨⟨x, hx, rfl⟩, by
    rintro _ ⟨y, hy, rfl⟩
    exact EReal.coe_le_coe_iff.2 (hmin y hy)⟩

/-- When the problem is infeasible, the extended optimal cost is `⊤`. -/
theorem genCostE_eq_top (c γ : I → K → ℝ) {S : I → ℝ} {D : K → ℝ}
    (h : ¬ (genShipments γ S D).Nonempty) : genCostE c γ S D = ⊤ := by
  rw [genCostE, Set.not_nonempty_iff_eq_empty.1 h, Set.image_empty, sInf_empty]

/-- The extended optimal cost is never `⊥`. -/
theorem genCostE_ne_bot (c γ : I → K → ℝ) (S : I → ℝ) (D : K → ℝ) : genCostE c γ S D ≠ ⊥ := by
  by_cases h : (genShipments γ S D).Nonempty
  · rw [genCostE_eq_coe c γ h]
    exact EReal.coe_ne_bot _
  · rw [genCostE_eq_top c γ h]
    exact top_ne_bot

/-- If the generalized transportation problem is infeasible, then its dual is unbounded. -/
theorem genTransport_dual_unbounded (c γ : I → K → ℝ) {S : I → ℝ} {D : K → ℝ}
    (h : ¬ (genShipments γ S D).Nonempty) (M : ℝ) :
    ∃ p ∈ genDualFeasible c γ, M < transportDualObjective S D p := by
  classical
  have hA := transportMatrix_mul γ
  obtain ⟨l, hl0, hl, hlv⟩ := transport_lp_farkas (transportMatrix γ) (Sum.elim S fun k => -D k) (by
    rintro ⟨y, hy0, hy⟩
    refine h ⟨fun i k => y (i, k), fun i => ?_, fun k => ?_, fun i k => hy0 _⟩
    · have h1 := hy (Sum.inl i)
      rw [(hA _).1] at h1
      exact neg_le_neg h1
    · have h1 := hy (Sum.inr k)
      rw [(hA _).2] at h1
      exact neg_le_neg_iff.1 h1)
  obtain ⟨p, hp⟩ := genDualFeasible_nonempty c γ
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul,
    Finset.sum_neg_distrib] at hlv
  set r := ∑ k, D k * l (Sum.inr k) - ∑ i, S i * l (Sum.inl i) with hr
  have hr0 : 0 < r := by linarith
  set t := (|M - transportDualObjective S D p| + 1) / r with ht
  have ht0 : 0 ≤ t := by positivity
  have htr : t * r = |M - transportDualObjective S D p| + 1 := div_mul_cancel₀ _ hr0.ne'
  refine ⟨(fun i => p.1 i + t * l (Sum.inl i), fun k => p.2 k + t * l (Sum.inr k)),
    ⟨fun i k => ?_, fun i => ?_, fun k => ?_⟩, ?_⟩
  · have h1 := hl (i, k)
    rw [transportMatrix_transpose_mul] at h1
    have h2 := hp.1 i k
    have h3 := mul_nonneg ht0 h1
    simp only
    linarith
  · exact add_nonneg (hp.2.1 i) (mul_nonneg ht0 (hl0 _))
  · exact add_nonneg (hp.2.2 k) (mul_nonneg ht0 (hl0 _))
  · have e : transportDualObjective S D
        (fun i => p.1 i + t * l (Sum.inl i), fun k => p.2 k + t * l (Sum.inr k)) =
        transportDualObjective S D p + t * r := by
      have e1 : ∑ i, -S i * (p.1 i + t * l (Sum.inl i)) =
          ∑ i, -S i * p.1 i - t * ∑ i, S i * l (Sum.inl i) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have e2 : ∑ k, D k * (p.2 k + t * l (Sum.inr k)) =
          ∑ k, D k * p.2 k + t * ∑ k, D k * l (Sum.inr k) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [transportDualObjective, e1, e2, hr]
      ring
    rw [e, htr]
    linarith [le_abs_self (M - transportDualObjective S D p)]

/-- **Duality in the extended reals** for the generalized transportation problem, with no condition
on `S` and `D`: the optimal cost, `⊤` if the problem is infeasible, is the supremum of the dual
objective. -/
theorem genTransport_duality_ereal (c γ : I → K → ℝ) (S : I → ℝ) (D : K → ℝ) :
    genCostE c γ S D =
      sSup ((fun p => (transportDualObjective S D p : EReal)) '' genDualFeasible c γ) := by
  by_cases h : (genShipments γ S D).Nonempty
  · obtain ⟨⟨p, hp⟩, hv⟩ := genTransport_duality c γ h
    rw [genCostE_eq_coe c γ h, ← hv p hp]
    refine Eq.symm (IsGreatest.csSup_eq ⟨⟨p, hp.1, rfl⟩, ?_⟩)
    rintro _ ⟨q, hq, rfl⟩
    exact EReal.coe_le_coe_iff.2 (hp.2 q hq)
  · rw [genCostE_eq_top c γ h]
    refine ((EReal.eq_top_iff_forall_lt _).2 fun M => ?_).symm
    obtain ⟨p, hp, hM⟩ := genTransport_dual_unbounded c γ h M
    exact (EReal.coe_lt_coe_iff.2 hM).trans_le (le_sSup ⟨p, hp, rfl⟩)

/-- **Duality in the extended reals** for the transportation problem. -/
theorem transport_duality_ereal (c : I → K → ℝ) (S : I → ℝ) (D : K → ℝ) :
    transportCostE c S D =
      sSup ((fun p => (transportDualObjective S D p : EReal)) '' transportDualFeasible c) := by
  rw [transportCostE_eq, transportDualFeasible_eq]
  exact genTransport_duality_ereal c _ S D

/-- For `S ≥ 0` and `D ≥ 0` the extended cost is `g(S, D)` if total capacity is at least total
demand, and `⊤` otherwise. -/
theorem transportCostE_cases (c : I → K → ℝ) {S : I → ℝ} {D : K → ℝ} (hS : ∀ i, 0 ≤ S i)
    (hD : ∀ k, 0 ≤ D k) :
    (∑ k, D k ≤ ∑ i, S i → transportCostE c S D = (transportCost c S D : EReal)) ∧
      (∑ i, S i < ∑ k, D k → transportCostE c S D = ⊤) := by
  have h := claim_3_4_feasible_iff hS hD
  rw [transportShipments_eq] at h
  rw [transportCostE_eq, transportCost_eq]
  exact ⟨fun h1 => genCostE_eq_coe c _ (h.2 h1),
    fun h1 => genCostE_eq_top c _ fun h2 => (h.1 h2).not_gt h1⟩

end Topkis.NetworksPlanning

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Theorem 3.4.1: capacities and demands as parameters

Topkis, *Supermodularity and Complementarity*, Section 3.4.1, pp. 126-129. The parameter is
`t = (-S, D)`, so the capacities are `-t.1` and the demands are `t.2`; `transportParams I K` is the
set of parameters with `S ≥ 0`, `D ≥ 0` and `∑ D ≤ ∑ S`.

* Part (a). `transportParams I K` is not a lattice, so that "supermodular in `(-S, D)`" has no
  meaning on it (`theorem_3_4_1_a_printed_false`). What is true: the inequality holds whenever the
  problem at the join is feasible, and then all four problems are (`theorem_3_4_1_a`); `g` is
  supermodular on every sublattice of the set of parameters (`theorem_3_4_1_a_sublattice`); and with
  cost `⊤` for infeasible problems the inequality has no exceptions (`theorem_3_4_1_a_ereal`).
* Parts (b) and (c) as printed (`theorem_3_4_1_b`, `theorem_3_4_1_c`).
* The same results for the generalized transportation problem, and the statements of the text about
  substitutes and complements, dual variables as marginal costs, and the role of the signs.
-/

namespace Topkis.NetworksPlanning

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

variable {I K : Type*} [Fintype I] [Fintype K]

/-! ### The structure of the dual problem -/

omit [Fintype I] [Fintype K] in
/-- The feasible set of the dual of the generalized transportation problem is a sublattice
(Topkis, p. 129), by the argument of Example 2.2.7(b). -/
theorem claim_3_4_generalized_dual_sublattice (c : I → K → ℝ) {γ : I → K → ℝ}
    (hγ : ∀ i k, 0 ≤ γ i k) : IsSublattice (genDualFeasible c γ) := by
  refine ⟨fun p hp q hq => ⟨fun i k => ?_, fun i => ?_, fun k => ?_⟩,
    fun p hp q hq => ⟨fun i k => ?_, fun i => ?_, fun k => ?_⟩⟩
  · have h1 := hp.1 i k
    have h2 := hq.1 i k
    change γ i k * (p.2 k ⊔ q.2 k) - (p.1 i ⊔ q.1 i) ≤ c i k
    rcases le_total (p.2 k) (q.2 k) with h | h
    · rw [sup_eq_right.2 h]
      linarith [le_sup_right (a := p.1 i) (b := q.1 i)]
    · rw [sup_eq_left.2 h]
      linarith [le_sup_left (a := p.1 i) (b := q.1 i)]
  · exact le_sup_of_le_left (hp.2.1 i)
  · exact le_sup_of_le_left (hp.2.2 k)
  · have h1 := hp.1 i k
    have h2 := hq.1 i k
    change γ i k * (p.2 k ⊓ q.2 k) - (p.1 i ⊓ q.1 i) ≤ c i k
    rcases le_total (p.1 i) (q.1 i) with h | h
    · rw [inf_eq_left.2 h]
      linarith [mul_le_mul_of_nonneg_left (inf_le_left (a := p.2 k) (b := q.2 k)) (hγ i k)]
    · rw [inf_eq_right.2 h]
      linarith [mul_le_mul_of_nonneg_left (inf_le_right (a := p.2 k) (b := q.2 k)) (hγ i k)]
  · exact le_inf (hp.2.1 i) (hq.2.1 i)
  · exact le_inf (hp.2.2 k) (hq.2.2 k)

omit [Fintype I] [Fintype K] in
/-- The feasible set of the dual of the transportation problem is a sublattice (Topkis, p. 128). -/
theorem claim_3_4_dual_sublattice (c : I → K → ℝ) : IsSublattice (transportDualFeasible c) := by
  rw [transportDualFeasible_eq]
  exact claim_3_4_generalized_dual_sublattice c fun _ _ => zero_le_one

/-- The dual objective is supermodular in `((w, v), (-S, D))` (Topkis, p. 128). -/
theorem claim_3_4_dual_objective_supermodular :
    SupermodularOn (fun q : ((I → ℝ) × (K → ℝ)) × ((I → ℝ) × (K → ℝ)) =>
      transportDualObjective (-q.2.1) q.2.2 q.1) Set.univ := by
  intro p _ q _
  have h1 : ∑ i, p.2.1 i * p.1.1 i + ∑ i, q.2.1 i * q.1.1 i ≤
      ∑ i, (p.2.1 i ⊔ q.2.1 i) * (p.1.1 i ⊔ q.1.1 i) +
        ∑ i, (p.2.1 i ⊓ q.2.1 i) * (p.1.1 i ⊓ q.1.1 i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => mul_add_mul_le_sup_inf _ _ _ _
  have h2 : ∑ i, p.2.2 i * p.1.2 i + ∑ i, q.2.2 i * q.1.2 i ≤
      ∑ i, (p.2.2 i ⊔ q.2.2 i) * (p.1.2 i ⊔ q.1.2 i) +
        ∑ i, (p.2.2 i ⊓ q.2.2 i) * (p.1.2 i ⊓ q.1.2 i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => mul_add_mul_le_sup_inf _ _ _ _
  simp only [transportDualObjective, Pi.neg_apply, neg_neg, Prod.snd_sup, Prod.fst_sup,
    Prod.snd_inf, Prod.fst_inf, Pi.sup_apply, Pi.inf_apply]
  linarith

/-! ### Part (a) -/

/-- Less demand and more capacity keep the problem feasible. -/
theorem genShipments_mono (γ : I → K → ℝ) {S S' : I → ℝ} {D D' : K → ℝ} (hS : S ≤ S')
    (hD : D' ≤ D) : genShipments γ S D ⊆ genShipments γ S' D' :=
  fun _ hx => ⟨fun i => (neg_le_neg (hS i)).trans (hx.1 i), fun k => (hD k).trans (hx.2.1 k),
    hx.2.2⟩

/-- **Theorem 3.4.1(a)** for the generalized transportation problem (Topkis, pp. 128-129): the
optimal cost is supermodular in `(-S, D)` on every sublattice of parameters at which the problem is
feasible. The proof applies Theorem 2.7.6 to the dual problem. -/
theorem claim_3_4_generalized_a (c : I → K → ℝ) {γ : I → K → ℝ} (hγ : ∀ i k, 0 ≤ γ i k)
    {P : Set ((I → ℝ) × (K → ℝ))} (hP : IsSublattice P)
    (hf : ∀ t ∈ P, (genShipments γ (-t.1) t.2).Nonempty) :
    SupermodularOn (fun t => genCost c γ (-t.1) t.2) P := by
  have hval : ∀ t ∈ P, IsGreatest ((fun p => transportDualObjective (-t.1) t.2 p) ''
      genDualFeasible c γ) (genCost c γ (-t.1) t.2) := by
    intro t ht
    obtain ⟨⟨p, hp⟩, hv⟩ := genTransport_duality c γ (hf t ht)
    exact ⟨⟨p, hp.1, hv p hp⟩, by rintro _ ⟨q, hq, rfl⟩; exact hv p hp ▸ hp.2 q hq⟩
  have h := theorem_2_7_6_prod (f := fun q : ((I → ℝ) × (K → ℝ)) × ((I → ℝ) × (K → ℝ)) =>
      transportDualObjective (-q.2.1) q.2.2 q.1) (claim_3_4_generalized_dual_sublattice c hγ) hP
    (genDualFeasible_nonempty c γ)
    (fun x _ y _ => claim_3_4_dual_objective_supermodular (Set.mem_univ x) (Set.mem_univ y))
    fun t ht => ⟨_, (hval t ht).2⟩
  intro t ht t' ht'
  have h1 := h ht ht'
  simp only at h1
  rw [(hval t ht).csSup_eq, (hval t' ht').csSup_eq, (hval _ (hP.supClosed ht ht')).csSup_eq,
    (hval _ (hP.infClosed ht ht')).csSup_eq] at h1
  exact h1

/-- The supermodularity inequality for the generalized transportation problem holds whenever the
problem with the smaller capacities and the larger demands is feasible. -/
theorem genCost_add_le (c : I → K → ℝ) {γ : I → K → ℝ} (hγ : ∀ i k, 0 ≤ γ i k)
    {S S' : I → ℝ} {D D' : K → ℝ} (h : (genShipments γ (S ⊓ S') (D ⊔ D')).Nonempty) :
    genCost c γ S D + genCost c γ S' D' ≤
      genCost c γ (S ⊓ S') (D ⊔ D') + genCost c γ (S ⊔ S') (D ⊓ D') := by
  have hP : IsSublattice (Set.Iic ((-(S ⊓ S'), D ⊔ D') : (I → ℝ) × (K → ℝ))) :=
    ⟨fun _ ha _ hb => Set.mem_Iic.2 (sup_le (Set.mem_Iic.1 ha) (Set.mem_Iic.1 hb)),
      fun _ ha _ _ => Set.mem_Iic.2 (le_trans inf_le_left (Set.mem_Iic.1 ha))⟩
  have h1 := claim_3_4_generalized_a c hγ hP (fun t ht =>
    h.mono (genShipments_mono γ (le_neg.1 ht.1) ht.2))
    (show ((-S, D) : (I → ℝ) × (K → ℝ)) ∈ _ from ⟨neg_le_neg inf_le_left, le_sup_left⟩)
    (show ((-S', D') : (I → ℝ) × (K → ℝ)) ∈ _ from ⟨neg_le_neg inf_le_right, le_sup_right⟩)
  simpa only [Prod.mk_sup_mk, Prod.mk_inf_mk, neg_neg, neg_sup, neg_inf] using h1

/-- The supermodularity inequality for the generalized transportation problem with cost `⊤` for
infeasible problems, without any condition on capacities and demands. -/
theorem claim_3_4_generalized_a_ereal (c : I → K → ℝ) {γ : I → K → ℝ} (hγ : ∀ i k, 0 ≤ γ i k)
    (S S' : I → ℝ) (D D' : K → ℝ) :
    genCostE c γ S D + genCostE c γ S' D' ≤
      genCostE c γ (S ⊓ S') (D ⊔ D') + genCostE c γ (S ⊔ S') (D ⊓ D') := by
  by_cases h : (genShipments γ (S ⊓ S') (D ⊔ D')).Nonempty
  · rw [genCostE_eq_coe c γ h,
      genCostE_eq_coe c γ (h.mono (genShipments_mono γ inf_le_left le_sup_left)),
      genCostE_eq_coe c γ (h.mono (genShipments_mono γ inf_le_right le_sup_right)),
      genCostE_eq_coe c γ (h.mono (genShipments_mono γ (inf_le_left.trans le_sup_left)
        (inf_le_left.trans le_sup_left)))]
    exact_mod_cast genCost_add_le c hγ h
  · rw [genCostE_eq_top c γ h, EReal.top_add_of_ne_bot (genCostE_ne_bot c γ _ _)]
    exact le_top

/-- The supermodularity inequality for the transportation problem holds whenever the problem with
the smaller capacities and the larger demands is feasible. -/
theorem transportCost_add_le (c : I → K → ℝ) {S S' : I → ℝ} {D D' : K → ℝ}
    (h : (transportShipments (S ⊓ S') (D ⊔ D')).Nonempty) :
    transportCost c S D + transportCost c S' D' ≤
      transportCost c (S ⊓ S') (D ⊔ D') + transportCost c (S ⊔ S') (D ⊓ D') := by
  simp only [transportCost_eq]
  rw [transportShipments_eq] at h
  exact genCost_add_le c (fun _ _ => zero_le_one) h

/-- The parameters `(-S, D)` of Theorem 3.4.1: `S ≥ 0`, `D ≥ 0` and `∑ D ≤ ∑ S`
(Topkis, p. 128). -/
def transportParams (I K : Type*) [Fintype I] [Fintype K] : Set ((I → ℝ) × (K → ℝ)) :=
  {t | (∀ i, 0 ≤ (-t.1) i) ∧ (∀ k, 0 ≤ t.2 k) ∧ ∑ k, t.2 k ≤ ∑ i, (-t.1) i}

/-- Every parameter of Theorem 3.4.1 gives a feasible problem. -/
theorem transportParams_feasible {t : (I → ℝ) × (K → ℝ)} (ht : t ∈ transportParams I K) :
    (transportShipments (-t.1) t.2).Nonempty :=
  (claim_3_4_feasible_iff ht.1 ht.2.1).2 ht.2.2

/-- **Theorem 3.4.1(a)** (Topkis, p. 128), on a lattice of parameters: `g(S, D)` is supermodular in
`(-S, D)` on every sublattice of the set of parameters with `S ≥ 0`, `D ≥ 0`, `∑ D ≤ ∑ S`. -/
theorem theorem_3_4_1_a_sublattice (c : I → K → ℝ) {P : Set ((I → ℝ) × (K → ℝ))}
    (hP : IsSublattice P) (hsub : P ⊆ transportParams I K) :
    SupermodularOn (fun t => transportCost c (-t.1) t.2) P := by
  simp only [transportCost_eq]
  refine claim_3_4_generalized_a c (fun _ _ => zero_le_one) hP fun t ht => ?_
  rw [← transportShipments_eq]
  exact transportParams_feasible (hsub ht)

/-- **Theorem 3.4.1(a)** (Topkis, p. 128), corrected: for parameters `t` and `t'` whose join is also
a parameter (total capacity still covers total demand), the meet is a parameter as well and `g`
satisfies the supermodularity inequality in `(-S, D)`. -/
theorem theorem_3_4_1_a (c : I → K → ℝ) {t t' : (I → ℝ) × (K → ℝ)}
    (ht : t ∈ transportParams I K) (ht' : t' ∈ transportParams I K)
    (h : t ⊔ t' ∈ transportParams I K) :
    t ⊓ t' ∈ transportParams I K ∧
      transportCost c (-t.1) t.2 + transportCost c (-t'.1) t'.2 ≤
        transportCost c (-(t ⊔ t').1) (t ⊔ t').2 + transportCost c (-(t ⊓ t').1) (t ⊓ t').2 := by
  refine ⟨⟨fun i => ?_, fun k => le_inf (ht.2.1 k) (ht'.2.1 k), ?_⟩, ?_⟩
  · exact (ht.1 i).trans (neg_le_neg (inf_le_left (a := t.1 i) (b := t'.1 i)))
  · calc ∑ k, (t ⊓ t').2 k ≤ ∑ k, t.2 k :=
          Finset.sum_le_sum fun k _ => inf_le_left (a := t.2 k) (b := t'.2 k)
      _ ≤ ∑ i, (-t.1) i := ht.2.2
      _ ≤ ∑ i, (-(t ⊓ t').1) i := Finset.sum_le_sum fun i _ =>
          neg_le_neg (inf_le_left (a := t.1 i) (b := t'.1 i))
  · have h1 := transportParams_feasible h
    simp only [Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, neg_sup, neg_inf] at h1 ⊢
    exact transportCost_add_le c h1

/-- **Theorem 3.4.1(a)** (Topkis, p. 128) with cost `⊤` for infeasible problems: the
supermodularity inequality in `(-S, D)` holds for all capacities and demands. -/
theorem theorem_3_4_1_a_ereal (c : I → K → ℝ) (t t' : (I → ℝ) × (K → ℝ)) :
    transportCostE c (-t.1) t.2 + transportCostE c (-t'.1) t'.2 ≤
      transportCostE c (-(t ⊔ t').1) (t ⊔ t').2 + transportCostE c (-(t ⊓ t').1) (t ⊓ t').2 := by
  simp only [Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, neg_sup, neg_inf,
    transportCostE_eq]
  exact claim_3_4_generalized_a_ereal c (fun _ _ => zero_le_one) _ _ _ _

/-- **Theorem 3.4.1(a) as printed** (Topkis, p. 128) takes the set of parameters to be a lattice. It
never is when there is at least one factory and one customer: capacities `1` and demand `1`, and
capacities `2` and demand `2`, at one factory and one customer, are feasible, but their join has
capacity `1` and demand `2`, where the cost is `⊤`. -/
theorem theorem_3_4_1_a_printed_false [Nonempty I] [Nonempty K] :
    ¬ IsSublattice (transportParams I K) ∧
      ∃ t ∈ transportParams I K, ∃ t' ∈ transportParams I K,
        ∀ c : I → K → ℝ, transportCostE c (-(t ⊔ t').1) (t ⊔ t').2 = ⊤ := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨k⟩ := ‹Nonempty K›
  have hmem : ∀ a : ℝ, 0 ≤ a →
      ((Pi.single i (-a), Pi.single k a) : (I → ℝ) × (K → ℝ)) ∈ transportParams I K := by
    intro a ha
    refine ⟨fun j => ?_, fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj; simpa using ha
      · simp [hj]
    · by_cases hj : j = k
      · subst hj; simpa using ha
      · simp [hj]
    · simp
  have hj : ((Pi.single i (-1), Pi.single k 1) : (I → ℝ) × (K → ℝ)) ⊔
      (Pi.single i (-2), Pi.single k 2) = (Pi.single i (-1), Pi.single k 2) := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · by_cases hj : j = i
      · subst hj; norm_num
      · simp [hj]
    · by_cases hj : j = k
      · subst hj; norm_num
      · simp [hj]
  have hno : ¬ ((Pi.single i (-1), Pi.single k 2) : (I → ℝ) × (K → ℝ)) ∈ transportParams I K := by
    rintro ⟨-, -, h⟩
    simp at h
  refine ⟨fun h => hno ?_, _, hmem 1 zero_le_one, _, hmem 2 zero_le_two, fun c => ?_⟩
  · rw [← hj]
    exact h.supClosed (hmem 1 zero_le_one) (hmem 2 zero_le_two)
  · rw [hj]
    refine (transportCostE_cases c (fun j => ?_) fun j => ?_).2 ?_
    · by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    · by_cases hj : j = k
      · subst hj; simp
      · simp [hj]
    · simp

/-! ### Parts (b) and (c) -/

/-- **Theorem 3.4.1(b)** for the generalized transportation problem (Topkis, pp. 128-129): the set
of optimal dual solutions is increasing in `(-S, D)` on the parameters for which it is nonempty. The
proof applies Theorem 2.8.2. -/
theorem claim_3_4_generalized_b (c : I → K → ℝ) {γ : I → K → ℝ} (hγ : ∀ i k, 0 ≤ γ i k) :
    IncreasingCorrOn (fun t : (I → ℝ) × (K → ℝ) => genDualSolutions c γ (-t.1) t.2)
      {t | (genShipments γ (-t.1) t.2).Nonempty} := by
  have hS : IsSublattice (genDualFeasible c γ ×ˢ (Set.univ : Set ((I → ℝ) × (K → ℝ)))) :=
    ⟨fun a ha b hb => ⟨(claim_3_4_generalized_dual_sublattice c hγ).supClosed ha.1 hb.1, trivial⟩,
      fun a ha b hb =>
        ⟨(claim_3_4_generalized_dual_sublattice c hγ).infClosed ha.1 hb.1, trivial⟩⟩
  have h := theorem_2_8_2 (f := fun p (t : (I → ℝ) × (K → ℝ)) =>
    transportDualObjective (-t.1) t.2 p) hS
    (fun x _ y _ => claim_3_4_dual_objective_supermodular (Set.mem_univ x) (Set.mem_univ y))
  have hsec : ∀ t : (I → ℝ) × (K → ℝ),
      sectionAt (genDualFeasible c γ ×ˢ (Set.univ : Set ((I → ℝ) × (K → ℝ)))) t =
        genDualFeasible c γ := fun t => Set.ext fun p => ⟨fun hp => hp.1, fun hp => ⟨hp, trivial⟩⟩
  have hopt : ∀ t, optimalSolutions (fun p (t : (I → ℝ) × (K → ℝ)) =>
      transportDualObjective (-t.1) t.2 p) (sectionAt (genDualFeasible c γ ×ˢ Set.univ)) t =
        genDualSolutions c γ (-t.1) t.2 := by
    intro t
    rw [optimalSolutions, hsec]
    rfl
  intro s hs t ht hst
  have h1 := h (s := s) (t := t) (by
    change (optimalSolutions _ _ _).Nonempty
    rw [hopt]
    exact (genTransport_duality c γ hs).1) (by
    change (optimalSolutions _ _ _).Nonempty
    rw [hopt]
    exact (genTransport_duality c γ ht).1) hst
  rwa [hopt, hopt] at h1

/-- The dual objective is continuous. -/
theorem transportDualObjective_continuous (S : I → ℝ) (D : K → ℝ) :
    Continuous (transportDualObjective S D) := by
  unfold transportDualObjective
  fun_prop

omit [Fintype I] [Fintype K] in
/-- The dual feasible set is closed. -/
theorem genDualFeasible_isClosed (c γ : I → K → ℝ) : IsClosed (genDualFeasible c γ) := by
  have e : genDualFeasible c γ = (⋂ i, ⋂ k, {p | γ i k * p.2 k - p.1 i ≤ c i k}) ∩
      ((⋂ i, {p | 0 ≤ p.1 i}) ∩ ⋂ k, {p | 0 ≤ p.2 k}) := by
    ext p
    simp [genDualFeasible]
  rw [e]
  refine (isClosed_iInter fun i => isClosed_iInter fun k =>
    isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)))

/-- The set of optimal dual solutions of the generalized transportation problem is a sublattice
(Topkis, p. 128, from Theorem 2.7.1). -/
theorem genDualSolutions_isSublattice (c : I → K → ℝ) {γ : I → K → ℝ} (hγ : ∀ i k, 0 ≤ γ i k)
    (S : I → ℝ) (D : K → ℝ) : IsSublattice (genDualSolutions c γ S D) := by
  refine theorem_2_7_1 (claim_3_4_generalized_dual_sublattice c hγ) fun p _ q _ => ?_
  have h := claim_3_4_dual_objective_supermodular (I := I) (K := K)
    (Set.mem_univ (p, (-S, D))) (Set.mem_univ (q, (-S, D)))
  simpa only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_idem, inf_idem, neg_neg] using h

/-- **Theorem 3.4.1(c)**, first statement, for the generalized transportation problem: the set of
optimal dual solutions has a least element. The proof applies Corollary 2.3.1. -/
theorem claim_3_4_generalized_c_least (c : I → K → ℝ) {γ : I → K → ℝ} (hγ : ∀ i k, 0 ≤ γ i k)
    {S : I → ℝ} {D : K → ℝ} (h : (genShipments γ S D).Nonempty) :
    ∃ p, IsLeast (genDualSolutions c γ S D) p := by
  set Y := genDualSolutions c γ S D with hY
  have hsub := genDualSolutions_isSublattice c hγ S D
  let F : (I ⊕ K → ℝ) → (I → ℝ) × (K → ℝ) := fun z => (z ∘ Sum.inl, z ∘ Sum.inr)
  have hF : Continuous F := by fun_prop
  have hcl : IsClosed Y := by
    have e : Y = genDualFeasible c γ ∩ ⋂ q ∈ genDualFeasible c γ,
        {p | transportDualObjective S D q ≤ transportDualObjective S D p} := by
      ext p
      simp [hY, genDualSolutions, mem_argmaxOn]
    rw [e]
    exact (genDualFeasible_isClosed c γ).inter (isClosed_biInter fun q _ =>
      isClosed_le continuous_const (transportDualObjective_continuous S D))
  obtain ⟨p₀, hp₀⟩ := (genTransport_duality c γ h).1
  obtain ⟨g, hg, hgl⟩ := corollary_2_3_1_least (S := F ⁻¹' Y)
    ⟨fun a ha b hb => hsub.supClosed (show F a ∈ Y from ha) (show F b ∈ Y from hb),
      fun a ha b hb => hsub.infClosed (show F a ∈ Y from ha) (show F b ∈ Y from hb)⟩
    ⟨Sum.elim p₀.1 p₀.2, hp₀⟩ (hcl.preimage hF)
    ⟨0, fun z hz => by
      have hz' : F z ∈ genDualFeasible c γ := hz.1
      rintro (i | k)
      · exact hz'.2.1 i
      · exact hz'.2.2 k⟩
  refine ⟨F g, hg, fun q hq => ?_⟩
  have hq' : Sum.elim q.1 q.2 ∈ F ⁻¹' Y := hq
  exact ⟨fun i => hgl hq' (Sum.inl i), fun k => hgl hq' (Sum.inr k)⟩

/-- **Theorem 3.4.1(c)** for the generalized transportation problem (Topkis, pp. 128-129): the least
optimal dual solutions exist and are increasing in `(-S, D)`. -/
theorem claim_3_4_generalized_c (c : I → K → ℝ) {γ : I → K → ℝ} (hγ : ∀ i k, 0 ≤ γ i k) :
    ∃ y : (I → ℝ) × (K → ℝ) → (I → ℝ) × (K → ℝ),
      (∀ t ∈ {t | (genShipments γ (-t.1) t.2).Nonempty},
        IsLeast (genDualSolutions c γ (-t.1) t.2) (y t)) ∧
      MonotoneOn y {t | (genShipments γ (-t.1) t.2).Nonempty} := by
  classical
  have h : ∀ t : (I → ℝ) × (K → ℝ), ∃ p, (genShipments γ (-t.1) t.2).Nonempty →
      IsLeast (genDualSolutions c γ (-t.1) t.2) p := by
    intro t
    by_cases ht : (genShipments γ (-t.1) t.2).Nonempty
    · obtain ⟨p, hp⟩ := claim_3_4_generalized_c_least c hγ ht
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose y hy using h
  exact ⟨y, fun t ht => hy t ht,
    (theorem_2_4_3_least (claim_3_4_generalized_b c hγ) fun t ht => hy t ht).2⟩

/-- **Theorem 3.4.1(b)** (Topkis, p. 128): the set `Y(S, D)` of optimal dual solutions is increasing
in `(-S, D)`, in the induced set order, for `S ≥ 0`, `D ≥ 0` and `∑ D ≤ ∑ S`. -/
theorem theorem_3_4_1_b (c : I → K → ℝ) :
    IncreasingCorrOn (fun t : (I → ℝ) × (K → ℝ) => transportDualSolutions c (-t.1) t.2)
      (transportParams I K) := by
  simp only [transportDualSolutions_eq]
  intro s hs t ht hst
  have h1 := transportParams_feasible hs
  have h2 := transportParams_feasible ht
  rw [transportShipments_eq] at h1 h2
  exact claim_3_4_generalized_b c (fun _ _ => zero_le_one) h1 h2 hst

/-- **Theorem 3.4.1(c)**, first statement (Topkis, p. 128): `Y(S, D)` has a least element. -/
theorem theorem_3_4_1_c_least (c : I → K → ℝ) {S : I → ℝ} {D : K → ℝ} (hS : ∀ i, 0 ≤ S i)
    (hD : ∀ k, 0 ≤ D k) (h : ∑ k, D k ≤ ∑ i, S i) :
    ∃ p, IsLeast (transportDualSolutions c S D) p := by
  have h1 := (claim_3_4_feasible_iff hS hD).2 h
  rw [transportShipments_eq] at h1
  rw [transportDualSolutions_eq]
  exact claim_3_4_generalized_c_least c (fun _ _ => zero_le_one) h1

/-- **Theorem 3.4.1(c)** (Topkis, p. 128): each `Y(S, D)` has a least element, and the least element
is increasing in `(-S, D)`. The book prints `Y(D, S)` in the second statement. -/
theorem theorem_3_4_1_c (c : I → K → ℝ) :
    ∃ y : (I → ℝ) × (K → ℝ) → (I → ℝ) × (K → ℝ),
      (∀ t ∈ transportParams I K, IsLeast (transportDualSolutions c (-t.1) t.2) (y t)) ∧
      MonotoneOn y (transportParams I K) := by
  obtain ⟨y, hy, hm⟩ := claim_3_4_generalized_c c (γ := fun _ _ => 1) fun _ _ => zero_le_one
  simp only [transportDualSolutions_eq]
  simp only [← transportShipments_eq] at hy hm
  exact ⟨y, fun t ht => hy t (transportParams_feasible ht),
    hm.mono fun t ht => transportParams_feasible ht⟩

/-- **Erlenkotter's version** of Theorem 3.4.1(b) (Topkis, p. 127): if `(-S', D') ≤ (-S'', D'')`,
then each optimal dual solution at `(S', D')` lies below one at `(S'', D'')`. It is the first half
of the weak induced set order; the second half holds as well. -/
theorem claim_3_4_erlenkotter (c : I → K → ℝ) {s t : (I → ℝ) × (K → ℝ)}
    (hs : s ∈ transportParams I K) (ht : t ∈ transportParams I K) (hst : s ≤ t) :
    (∀ p ∈ transportDualSolutions c (-s.1) s.2,
      ∃ q ∈ transportDualSolutions c (-t.1) t.2, p ≤ q) ∧
    ∀ q ∈ transportDualSolutions c (-t.1) t.2,
      ∃ p ∈ transportDualSolutions c (-s.1) s.2, p ≤ q :=
  claim_2_4_induced_weak (transport_duality c hs.1 hs.2.1 hs.2.2).2.1
    (transport_duality c ht.1 ht.2.1 ht.2.2).2.1 (theorem_3_4_1_b c hs ht hst)

/-- **Samuelson's version** of Theorem 3.4.1(b) (Topkis, p. 127), with only `-S` as the parameter:
less capacity raises the set of optimal dual solutions. -/
theorem claim_3_4_samuelson (c : I → K → ℝ) {S S' : I → ℝ} {D : K → ℝ} (hS : ∀ i, 0 ≤ S i)
    (hD : ∀ k, 0 ≤ D k) (h : ∑ k, D k ≤ ∑ i, S i) (hle : S ≤ S') :
    InducedLE (transportDualSolutions c S' D) (transportDualSolutions c S D) := by
  have h1 := theorem_3_4_1_b c (s := (-S', D)) (t := (-S, D))
    ⟨fun i => by simpa using (hS i).trans (hle i), hD, by
      simpa using h.trans (Finset.sum_le_sum fun i _ => hle i)⟩
    ⟨fun i => by simpa using hS i, hD, by simpa using h⟩ ⟨neg_le_neg hle, le_rfl⟩
  simpa only [neg_neg] using h1

/-! ### Substitutes and complements -/

/-- **Any two factories are substitutes** (Topkis, pp. 126-127): `g(S, D)` has increasing
differences in the capacities `a` and `b` of two factories `i` and `j`, on the capacities for which
the problem is feasible. -/
theorem claim_3_4_factories_substitutes [DecidableEq I] (c : I → K → ℝ) (S : I → ℝ) (D : K → ℝ)
    (i j : I) :
    IncreasingDiffOn (fun a b => transportCost c (Function.update (Function.update S i a) j b) D)
      {q | (transportShipments (Function.update (Function.update S i q.1) j q.2) D).Nonempty} := by
  intro x y s t hxy hst h _ _ _
  have h1 := transportCost_add_le c
    (S := Function.update (Function.update S i x) j t)
    (S' := Function.update (Function.update S i y) j s) (D := D) (D' := D) (by
      rw [update_update_inf, inf_eq_left.2 hxy, inf_eq_right.2 hst, sup_idem]
      exact h)
  rw [update_update_inf, update_update_sup, inf_eq_left.2 hxy, inf_eq_right.2 hst,
    sup_eq_right.2 hxy, sup_eq_left.2 hst, sup_idem, inf_idem] at h1
  linarith

/-- **Any two customers are substitutes** (Topkis, pp. 126-127): `g(S, D)` has increasing
differences in the demands of two customers. -/
theorem claim_3_4_customers_substitutes [DecidableEq K] (c : I → K → ℝ) (S : I → ℝ) (D : K → ℝ)
    (j k : K) :
    IncreasingDiffOn (fun a b => transportCost c S (Function.update (Function.update D j a) k b))
      {q | (transportShipments S (Function.update (Function.update D j q.1) k q.2)).Nonempty} := by
  intro x y s t hxy hst _ _ _ h
  have h1 := transportCost_add_le c (S := S) (S' := S)
    (D := Function.update (Function.update D j x) k t)
    (D' := Function.update (Function.update D j y) k s) (by
      rw [update_update_sup, sup_eq_right.2 hxy, sup_eq_left.2 hst, inf_idem]
      exact h)
  rw [update_update_inf, update_update_sup, inf_eq_left.2 hxy, inf_eq_right.2 hst,
    sup_eq_right.2 hxy, sup_eq_left.2 hst, sup_idem, inf_idem] at h1
  linarith

/-- **A factory and a customer are complements** (Topkis, pp. 126-127): `g(S, D)` has decreasing
differences in the capacity of a factory and the demand of a customer. -/
theorem claim_3_4_factory_customer_complements [DecidableEq I] [DecidableEq K] (c : I → K → ℝ)
    (S : I → ℝ) (D : K → ℝ) (i : I) (k : K) :
    DecreasingDiffOn
      (fun a b => transportCost c (Function.update S i a) (Function.update D k b))
      {q | (transportShipments (Function.update S i q.1) (Function.update D k q.2)).Nonempty} := by
  intro x y s t hxy hst _ _ h _
  have h1 := transportCost_add_le c
    (S := Function.update S i x) (S' := Function.update S i y)
    (D := Function.update D k s) (D' := Function.update D k t) (by
      rw [← Function.update_inf, ← Function.update_sup, inf_eq_left.2 hxy, sup_eq_right.2 hst]
      exact h)
  rw [← Function.update_inf, ← Function.update_sup, ← Function.update_inf, ← Function.update_sup,
    inf_eq_left.2 hxy, sup_eq_right.2 hst, sup_eq_right.2 hxy, inf_eq_left.2 hst] at h1
  simp only
  linarith

/-- On an order-convex subset of `ℝⁿ`, increasing differences in each pair of coordinates are
equivalent to the supermodularity inequality for all pairs of points whose join and meet are in the
subset. -/
theorem increasingDiffPiOn_iff_of_ordConnected {ι : Type*} [Finite ι] [DecidableEq ι]
    {P : Set (ι → ℝ)} (hP : P.OrdConnected) {f : (ι → ℝ) → ℝ} :
    IncreasingDiffPiOn f P ↔ ∀ z z', z ⊓ z' ∈ P → z ⊔ z' ∈ P →
      f z + f z' ≤ f (z ⊔ z') + f (z ⊓ z') := by
  constructor
  · intro h z z' h1 h2
    have hsub : Set.univ.pi (fun i => Set.Icc ((z ⊓ z') i) ((z ⊔ z') i)) ⊆ P := fun y hy =>
      hP.out h1 h2 ⟨fun i => (hy i trivial).1, fun i => (hy i trivial).2⟩
    have hbox : IncreasingDiffPiOn f
        (Set.univ.pi fun i => Set.Icc ((z ⊓ z') i) ((z ⊔ z') i)) :=
      fun i j hij y a a' b b' hab hbb' m1 m2 m3 m4 =>
        h hij y hab hbb' (hsub m1) (hsub m2) (hsub m3) (hsub m4)
    exact corollary_2_6_1_box.2 hbox (fun i _ => ⟨inf_le_left, le_sup_left⟩)
      fun i _ => ⟨inf_le_right, le_sup_right⟩
  · intro h i j _ z x y s t hxy hst h1 _ _ h4
    have h5 := h (Function.update (Function.update z i x) j t)
      (Function.update (Function.update z i y) j s)
    rw [update_update_inf, update_update_sup, inf_eq_left.2 hxy, inf_eq_right.2 hst,
      sup_eq_right.2 hxy, sup_eq_left.2 hst] at h5
    have h6 := h5 h1 h4
    linarith

/-- **Shapley's and Erlenkotter's differences are equivalent to part (a)** (Topkis, p. 127, from
Theorem 2.6.1 and Corollary 2.6.1): for any function of the parameters `z = (-S, D)` with `S ≥ 0`,
`D ≥ 0` and `∑ D ≤ ∑ S`, increasing differences in each pair of components of `z` are equivalent to
the supermodularity inequality for all pairs with a feasible join, the form of
`theorem_3_4_1_a`. -/
theorem claim_3_4_equivalent_differences [DecidableEq I] [DecidableEq K] (f : (I ⊕ K → ℝ) → ℝ) :
    IncreasingDiffPiOn f {z | (z ∘ Sum.inl, z ∘ Sum.inr) ∈ transportParams I K} ↔
      ∀ z z' : I ⊕ K → ℝ, (z ∘ Sum.inl, z ∘ Sum.inr) ∈ transportParams I K →
        (z' ∘ Sum.inl, z' ∘ Sum.inr) ∈ transportParams I K →
        ((z ⊔ z') ∘ Sum.inl, (z ⊔ z') ∘ Sum.inr) ∈ transportParams I K →
        f z + f z' ≤ f (z ⊔ z') + f (z ⊓ z') := by
  have hP : {z : I ⊕ K → ℝ | (z ∘ Sum.inl, z ∘ Sum.inr) ∈ transportParams I K}.OrdConnected := by
    refine ⟨fun z hz z' hz' y hy => ⟨fun i => ?_, fun k => ?_, ?_⟩⟩
    · exact (hz'.1 i).trans (neg_le_neg (hy.2 (Sum.inl i)))
    · exact (hz.2.1 k).trans (hy.1 (Sum.inr k))
    · calc ∑ k, y (Sum.inr k) ≤ ∑ k, z' (Sum.inr k) := Finset.sum_le_sum fun k _ => hy.2 _
        _ ≤ ∑ i, -z' (Sum.inl i) := hz'.2.2
        _ ≤ ∑ i, -y (Sum.inl i) := Finset.sum_le_sum fun i _ => neg_le_neg (hy.2 _)
  rw [increasingDiffPiOn_iff_of_ordConnected hP]
  refine forall₂_congr fun z z' => ⟨fun h hz hz' hj => h ?_ hj, fun h hm hj => h ?_ ?_ hj⟩
  · exact (theorem_3_4_1_a (fun _ _ => 0) hz hz' hj).1
  · exact hP.out hm hj ⟨inf_le_left, le_sup_left⟩
  · exact hP.out hm hj ⟨inf_le_right, le_sup_right⟩

/-- **The value of capacity** (Topkis, pp. 126-127): the cost decrease due to `δ` more capacity at
factory `i` decreases with the capacities of the other factories and increases with the demands. -/
theorem claim_3_4_capacity_value [DecidableEq I] (c : I → K → ℝ) {S S' : I → ℝ} {D D' : K → ℝ}
    (hS : S ≤ S') (hD : D' ≤ D) {i : I} (hi : S' i = S i) {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : (transportShipments S D).Nonempty) :
    transportCost c S' D' - transportCost c (S' + Pi.single i δ) D' ≤
      transportCost c S D - transportCost c (S + Pi.single i δ) D := by
  have e1 : S' ⊓ (S + Pi.single i δ) = S := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [hi, hδ]
    · simpa [hj] using hS j
  have e2 : S' ⊔ (S + Pi.single i δ) = S' + Pi.single i δ := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [hi, hδ]
    · simpa [hj] using hS j
  have h1 := transportCost_add_le c (S := S') (S' := S + Pi.single i δ) (D := D') (D' := D) (by
    rw [e1, sup_eq_right.2 hD]
    exact hf)
  rw [e1, e2, sup_eq_right.2 hD, inf_eq_left.2 hD] at h1
  linarith

/-- **The cost of demand** (Topkis, p. 127): the cost increase due to `δ` more demand by customer
`k` decreases with the capacities and increases with the demands of the other customers. -/
theorem claim_3_4_demand_cost [DecidableEq K] (c : I → K → ℝ) {S S' : I → ℝ} {D D' : K → ℝ}
    (hS : S ≤ S') (hD : D' ≤ D) {k : K} (hk : D' k = D k) {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : (transportShipments S (D + Pi.single k δ)).Nonempty) :
    transportCost c S' (D' + Pi.single k δ) - transportCost c S' D' ≤
      transportCost c S (D + Pi.single k δ) - transportCost c S D := by
  have e1 : (D' + Pi.single k δ) ⊓ D = D' := by
    funext j
    by_cases hj : j = k
    · subst hj; simp [hk, hδ]
    · simpa [hj] using hD j
  have e2 : (D' + Pi.single k δ) ⊔ D = D + Pi.single k δ := by
    funext j
    by_cases hj : j = k
    · subst hj; simp [hk, hδ]
    · simpa [hj] using hD j
  have h1 := transportCost_add_le c (S := S') (S' := S) (D := D' + Pi.single k δ) (D' := D) (by
    rw [e2, inf_eq_right.2 hS]
    exact hf)
  rw [e1, e2, inf_eq_right.2 hS, sup_eq_left.2 hS] at h1
  linarith

/-! ### Dual variables as marginal costs -/

/-- **Dual variables are marginal costs** (Topkis, p. 127): an optimal dual solution `(w, v)` at
`(S, D)` is a subgradient of the optimal cost: a change of capacities and demands changes the cost
by at least `-∑ w ΔS + ∑ v ΔD`. -/
theorem claim_3_4_dual_subgradient (c : I → K → ℝ) {S S' : I → ℝ} {D D' : K → ℝ}
    (hf : (transportShipments S D).Nonempty) (hf' : (transportShipments S' D').Nonempty)
    {p : (I → ℝ) × (K → ℝ)} (hp : p ∈ transportDualSolutions c S D) :
    transportCost c S D + (-∑ i, p.1 i * (S' i - S i) + ∑ k, p.2 k * (D' k - D k)) ≤
      transportCost c S' D' := by
  rw [transportShipments_eq] at hf hf'
  rw [transportDualSolutions_eq] at hp
  rw [transportCost_eq, transportCost_eq]
  obtain ⟨⟨q, hq⟩, hv⟩ := genTransport_duality c _ hf'
  rw [← hv q hq, ← (genTransport_duality c _ hf).2 p hp]
  refine le_trans (le_of_eq ?_) (hq.2 p hp.1)
  simp only [transportDualObjective, mul_sub, Finset.sum_sub_distrib, neg_mul,
    Finset.sum_neg_distrib]
  simp only [mul_comm]
  ring

/-- **The marginal cost of capacity** (Topkis, p. 127): if total capacity exceeds total demand,
`S i > 0`, and the optimal cost has a derivative in the capacity of factory `i`, then the
derivative is `-w i` for every optimal dual solution `(w, v)`. -/
theorem claim_3_4_dual_marginal_capacity [DecidableEq I] (c : I → K → ℝ) {S : I → ℝ} {D : K → ℝ}
    (hS : ∀ i, 0 ≤ S i) (hD : ∀ k, 0 ≤ D k) (h : ∑ k, D k < ∑ i, S i) {i : I} (hi : 0 < S i)
    {p : (I → ℝ) × (K → ℝ)} (hp : p ∈ transportDualSolutions c S D) {g' : ℝ}
    (hg : HasDerivAt (fun s => transportCost c (Function.update S i s) D) g' (S i)) :
    g' = -p.1 i := by
  have hsum : ∀ s, ∑ j, Function.update S i s j = ∑ j, S j + (s - S i) := by
    intro s
    rw [Finset.sum_update_of_mem (Finset.mem_univ i),
      ← Finset.add_sum_erase _ S (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
    ring
  have hloc : IsLocalMin (fun s => transportCost c (Function.update S i s) D + p.1 i * s)
      (S i) := by
    have hev : ∀ᶠ s in nhds (S i), 0 < s ∧ ∑ k, D k < ∑ j, S j + (s - S i) :=
      (lt_mem_nhds hi).and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa))
    refine hev.mono fun s hs => ?_
    have h1 := claim_3_4_dual_subgradient c (S' := Function.update S i s) (D' := D)
      ((claim_3_4_feasible_iff hS hD).2 h.le) ((claim_3_4_feasible_iff (fun j => by
        by_cases hj : j = i
        · subst hj; simpa using hs.1.le
        · simpa [hj] using hS j) hD).2 (by rw [hsum]; exact hs.2.le)) hp
    have h2 : ∑ j, p.1 j * (Function.update S i s j - S j) = p.1 i * (s - S i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    simp only [h2, sub_self, mul_zero, Finset.sum_const_zero, Function.update_eq_self] at h1 ⊢
    linarith
  have h0 := hloc.hasDerivAt_eq_zero (hg.add ((hasDerivAt_id (S i)).const_mul (p.1 i)))
  linarith

/-- **The marginal cost of demand** (Topkis, p. 127): if total capacity exceeds total demand,
`D k > 0`, and the optimal cost has a derivative in the demand of customer `k`, then the derivative
is `v k` for every optimal dual solution `(w, v)`. -/
theorem claim_3_4_dual_marginal_demand [DecidableEq K] (c : I → K → ℝ) {S : I → ℝ} {D : K → ℝ}
    (hS : ∀ i, 0 ≤ S i) (hD : ∀ k, 0 ≤ D k) (h : ∑ k, D k < ∑ i, S i) {k : K} (hk : 0 < D k)
    {p : (I → ℝ) × (K → ℝ)} (hp : p ∈ transportDualSolutions c S D) {g' : ℝ}
    (hg : HasDerivAt (fun d => transportCost c S (Function.update D k d)) g' (D k)) :
    g' = p.2 k := by
  have hsum : ∀ s, ∑ j, Function.update D k s j = ∑ j, D j + (s - D k) := by
    intro s
    rw [Finset.sum_update_of_mem (Finset.mem_univ k),
      ← Finset.add_sum_erase _ D (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase]
    ring
  have hloc : IsLocalMin (fun s => transportCost c S (Function.update D k s) + -p.2 k * s)
      (D k) := by
    have hev : ∀ᶠ s in nhds (D k), 0 < s ∧ ∑ j, D j + (s - D k) < ∑ i, S i :=
      (lt_mem_nhds hk).and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa))
    refine hev.mono fun s hs => ?_
    have h1 := claim_3_4_dual_subgradient c (S' := S) (D' := Function.update D k s)
      ((claim_3_4_feasible_iff hS hD).2 h.le) ((claim_3_4_feasible_iff hS (fun j => by
        by_cases hj : j = k
        · subst hj; simpa using hs.1.le
        · simpa [hj] using hD j)).2 (by rw [hsum]; exact hs.2.le)) hp
    have h2 : ∑ j, p.2 j * (Function.update D k s j - D j) = p.2 k * (s - D k) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    simp only [h2, sub_self, mul_zero, Finset.sum_const_zero, Function.update_eq_self] at h1 ⊢
    linarith
  have h0 := hloc.hasDerivAt_eq_zero (hg.add ((hasDerivAt_id (D k)).const_mul (-p.2 k)))
  linarith

/-- **Normalization of the dual variables.** When total capacity equals total demand, adding a
constant to all dual variables of an optimal solution gives another optimal solution, as long as
they stay nonnegative; so `Y(S, D)` has no greatest element when there is a factory. -/
theorem transport_dual_translate (c : I → K → ℝ) {S : I → ℝ} {D : K → ℝ}
    (h : ∑ k, D k = ∑ i, S i) {p : (I → ℝ) × (K → ℝ)} (hp : p ∈ transportDualSolutions c S D)
    {r : ℝ} (h1 : ∀ i, 0 ≤ p.1 i + r) (h2 : ∀ k, 0 ≤ p.2 k + r) :
    ((fun i => p.1 i + r, fun k => p.2 k + r) : (I → ℝ) × (K → ℝ)) ∈
      transportDualSolutions c S D := by
  refine ⟨⟨fun i k => ?_, h1, h2⟩, fun q hq => (hp.2 q hq).trans (le_of_eq ?_)⟩
  · have := hp.1.1 i k
    simp only
    linarith
  · simp only [transportDualObjective, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_neg_distrib, h]
    ring

/-- When total capacity equals total demand and there is a factory, `Y(S, D)` has no greatest
element. This is why Theorem 3.4.1(c) is about least elements only. -/
theorem transport_dual_no_greatest [Nonempty I] (c : I → K → ℝ) {S : I → ℝ} {D : K → ℝ}
    (h : ∑ k, D k = ∑ i, S i) : ¬ ∃ p, IsGreatest (transportDualSolutions c S D) p := by
  rintro ⟨p, hp, hgr⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  have h1 := (hgr (transport_dual_translate c h hp (r := 1)
    (fun i => add_nonneg (hp.1.2.1 i) zero_le_one)
    fun k => add_nonneg (hp.1.2.2 k) zero_le_one)).1 i
  simp only at h1
  linarith

/-! ### The two transformations -/

omit [Fintype I] [Fintype K] in
/-- **The sign of the capacity constraints matters** (Topkis, p. 128): if the capacity constraints
are kept as `∑ₖ x i k ≤ S i`, their dual variables are `u i = -w i ≤ 0`, and the feasible set of the
dual is not a sublattice, whatever the costs, when there is a factory and a customer. -/
theorem claim_3_4_sign_needed [Finite I] [Finite K] [Nonempty I] [Nonempty K] (c : I → K → ℝ) :
    ¬ IsSublattice {p : (I → ℝ) × (K → ℝ) |
      (∀ i k, p.2 k + p.1 i ≤ c i k) ∧ (∀ i, p.1 i ≤ 0) ∧ ∀ k, 0 ≤ p.2 k} := by
  have := Fintype.ofFinite I
  have := Fintype.ofFinite K
  intro h
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨k₀⟩ := ‹Nonempty K›
  set B := ∑ i, ∑ k, |c i k| with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _
  have hc : ∀ i k, |c i k| ≤ B := fun i k =>
    (Finset.single_le_sum (f := fun k => |c i k|) (fun k _ => abs_nonneg _)
      (Finset.mem_univ k)).trans (Finset.single_le_sum (f := fun i => ∑ k, |c i k|)
        (fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _) (Finset.mem_univ i))
  have hm := h.supClosed (a := (fun _ => -B, fun _ => 0))
    ⟨fun i k => by linarith [neg_abs_le (c i k), hc i k], fun i => by linarith, fun k => le_rfl⟩
    (b := (fun _ => -(3 * B + 1), fun _ => 2 * B + 1))
    ⟨fun i k => by linarith [neg_abs_le (c i k), hc i k], fun i => by linarith,
      fun k => by linarith⟩
  have h1 : (0 : ℝ) ⊔ (2 * B + 1) + (-B ⊔ -(3 * B + 1)) ≤ c i₀ k₀ := hm.1 i₀ k₀
  linarith [le_sup_right (a := (0 : ℝ)) (b := 2 * B + 1),
    le_sup_left (a := -B) (b := -(3 * B + 1)), le_abs_self (c i₀ k₀), hc i₀ k₀]

/-- **The primal problem is not of the form treated in Chapter 2** (Topkis, p. 128): its feasible
set need not be a sublattice. With one factory of capacity `1` and two customers without demand, the
join of the shipments `(1, 0)` and `(0, 1)` exceeds the capacity. -/
theorem claim_3_4_primal_not_sublattice :
    ¬ IsSublattice (transportShipments (fun _ : Fin 1 => (1 : ℝ)) fun _ : Fin 2 => 0) := by
  intro h
  have hm := h.supClosed (a := fun _ => ![1, 0])
    ⟨by simp, by simp [Fin.forall_fin_two], by simp [Fin.forall_fin_two]⟩ (b := fun _ => ![0, 1])
    ⟨by simp, by simp [Fin.forall_fin_two], by simp [Fin.forall_fin_two]⟩
  have h1 := hm.1 0
  norm_num [Fin.sum_univ_two] at h1

end Topkis.NetworksPlanning

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Theorem 3.4.1: the sets of factories and customers as parameters

Topkis, *Supermodularity and Complementarity*, Section 3.4.1, pp. 126-129. The finite types `I` and
`K` are the sets of potential factories and customers (`I'` and `K'` in the book), and the open
factories and the customers in the market form finite sets `A` and `B`. The optimal cost `h(A, B)`
is `transportSetCost` and the set `Z(A, B)` of optimal dual solutions is `transportSetDual`.

* Part (a) holds on lattices of pairs of sets, and without exceptions when infeasible problems have
  cost `⊤`; the set of all feasible pairs is not a lattice.
* Parts (b) and (c) compare dual solutions with different sets of coordinates. The statements here
  give a factory that is not open the price `⊤` and a customer that is not in the market the price
  `⊥` (`extendDual`). In that lattice, `(-∞, ∞]` for factories and `[-∞, ∞)` for customers, the
  sets `Z(A, B)` are increasing in `(I \ A, B)`. For the common factories and customers the
  comparison is the one of the real prices (`theorem_3_4_1_b_sets_real`).
* The proofs are direct, without a sign condition on the costs. The remark on p. 126 that a customer
  outside the market is the same as a customer with demand `0` needs nonnegative costs
  (`claim_3_4_zero_capacity`, `claim_3_4_zero_demand_printed_false`).
-/

namespace Topkis.NetworksPlanning

open Topkis.Lattices Topkis.SupermodularFunctions

variable {I K : Type*}

/-! ### Problems with some of the factories and customers -/

/-- The unit costs (or yields) for the factories in `A` and the customers in `B`. -/
abbrev subCosts (A : Finset I) (B : Finset K) (c : I → K → ℝ) : A → B → ℝ := fun i k => c i k

/-- The capacities (or demands) of the elements of `A`. -/
abbrev subVec (A : Finset I) (S : I → ℝ) : A → ℝ := fun i => S i

/-- The dual variables of the factories in `A` and the customers in `B`. -/
def subPair (A : Finset I) (B : Finset K) (w : I → ℝ) (v : K → ℝ) : (A → ℝ) × (B → ℝ) :=
  (subVec A w, subVec B v)

/-- The optimal cost `h(A, B)` of the transportation problem with the set `A` of factories and the
set `B` of customers (Topkis, p. 126). -/
noncomputable def transportSetCost (c : I → K → ℝ) (S : I → ℝ) (D : K → ℝ) (A : Finset I)
    (B : Finset K) : ℝ :=
  transportCost (subCosts A B c) (subVec A S) (subVec B D)

/-- The optimal cost `h(A, B)` with value `⊤` if the demands cannot be met. -/
noncomputable def transportSetCostE (c : I → K → ℝ) (S : I → ℝ) (D : K → ℝ) (A : Finset I)
    (B : Finset K) : EReal :=
  transportCostE (subCosts A B c) (subVec A S) (subVec B D)

/-- The set `Z(A, B)` of optimal dual solutions (Topkis, p. 126). -/
def transportSetDual (c : I → K → ℝ) (S : I → ℝ) (D : K → ℝ) (A : Finset I) (B : Finset K) :
    Set ((A → ℝ) × (B → ℝ)) :=
  transportDualSolutions (subCosts A B c) (subVec A S) (subVec B D)

/-- Every pair of dual variables for `A` and `B` comes from functions on all of `I` and `K`. -/
theorem exists_subPair (A : Finset I) (B : Finset K) (p : (A → ℝ) × (B → ℝ)) :
    ∃ w v, p = subPair A B w v := by
  classical
  exact ⟨fun i => if h : i ∈ A then p.1 ⟨i, h⟩ else 0, fun k => if h : k ∈ B then p.2 ⟨k, h⟩ else 0,
    Prod.ext (funext fun i => by simp [subPair]) (funext fun k => by simp [subPair])⟩

/-- Dual feasibility for the factories in `A` and the customers in `B`. -/
theorem subPair_mem_genDualFeasible {c γ : I → K → ℝ} {A : Finset I} {B : Finset K} {w : I → ℝ}
    {v : K → ℝ} : subPair A B w v ∈ genDualFeasible (subCosts A B c) (subCosts A B γ) ↔
      (∀ i ∈ A, ∀ k ∈ B, γ i k * v k - w i ≤ c i k) ∧ (∀ i ∈ A, 0 ≤ w i) ∧ ∀ k ∈ B, 0 ≤ v k := by
  simp only [genDualFeasible, subPair, Set.mem_ofPred_eq, Subtype.forall]

/-- The dual objective for the factories in `A` and the customers in `B`. -/
theorem subPair_objective (S : I → ℝ) (D : K → ℝ) (A : Finset I) (B : Finset K) (w : I → ℝ)
    (v : K → ℝ) : transportDualObjective (subVec A S) (subVec B D) (subPair A B w v) =
      ∑ i ∈ A, -S i * w i + ∑ k ∈ B, D k * v k := by
  simp only [transportDualObjective, subPair]
  rw [← Finset.sum_coe_sort A fun i => -S i * w i, ← Finset.sum_coe_sort B fun k => D k * v k]

/-- Shipments for the factories in `A` and the customers in `B` as functions on all pairs. -/
theorem subShipments_iff {γ : I → K → ℝ} {S : I → ℝ} {D : K → ℝ} {A : Finset I} {B : Finset K}
    {z : I → K → ℝ} :
    subCosts A B z ∈ genShipments (subCosts A B γ) (subVec A S) (subVec B D) ↔
      (∀ i ∈ A, ∑ k ∈ B, z i k ≤ S i) ∧ (∀ k ∈ B, D k ≤ ∑ i ∈ A, γ i k * z i k) ∧
        ∀ i ∈ A, ∀ k ∈ B, 0 ≤ z i k := by
  simp only [genShipments, Set.mem_ofPred_eq, Subtype.forall, neg_le_neg_iff]
  refine and_congr (forall₂_congr fun i _ => ?_) (and_congr (forall₂_congr fun k _ => ?_) Iff.rfl)
  · rw [Finset.sum_coe_sort B fun k => z i k]
  · rw [Finset.sum_coe_sort A fun i => γ i k * z i k]

/-- Every shipment for `A` and `B` extends to all pairs, with `0` for the other pairs. -/
theorem exists_subCosts (A : Finset I) (B : Finset K) (x : A → B → ℝ) :
    ∃ z : I → K → ℝ, x = subCosts A B z ∧ ∀ i k, (i ∉ A ∨ k ∉ B) → z i k = 0 := by
  classical
  refine ⟨fun i k => if h : i ∈ A ∧ k ∈ B then x ⟨i, h.1⟩ ⟨k, h.2⟩ else 0, ?_, fun i k h => ?_⟩
  · funext i k
    simp [subCosts]
  · have : ¬ (i ∈ A ∧ k ∈ B) := fun h' => h.elim (fun h => h h'.1) fun h => h h'.2
    simp [this]

/-- The cost of a shipment for the factories in `A` and the customers in `B`. -/
theorem subCosts_shippingCost (c z : I → K → ℝ) (A : Finset I) (B : Finset K) :
    shippingCost (subCosts A B c) (subCosts A B z) = ∑ i ∈ A, ∑ k ∈ B, c i k * z i k := by
  simp only [shippingCost]
  rw [← Finset.sum_coe_sort A fun i => ∑ k ∈ B, c i k * z i k]
  exact Finset.sum_congr rfl fun i _ => (Finset.sum_coe_sort B fun k => c i k * z i k)

/-- More factories with nonnegative capacity and fewer customers keep the problem feasible. -/
theorem subShipments_mono {γ : I → K → ℝ} (hγ : ∀ i k, 0 ≤ γ i k) {S : I → ℝ} (hS : ∀ i, 0 ≤ S i)
    {D : K → ℝ} {A A' : Finset I} {B B' : Finset K} (hA : A ⊆ A') (hB : B' ⊆ B)
    (h : (genShipments (subCosts A B γ) (subVec A S) (subVec B D)).Nonempty) :
    (genShipments (subCosts A' B' γ) (subVec A' S) (subVec B' D)).Nonempty := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨z, rfl, hz⟩ := exists_subCosts A B x
  obtain ⟨h1, h2, h3⟩ := subShipments_iff.1 hx
  have h0 : ∀ i k, 0 ≤ z i k := by
    intro i k
    by_cases h : i ∈ A ∧ k ∈ B
    · exact h3 i h.1 k h.2
    · exact (hz i k (not_and_or.1 h)).ge
  refine ⟨subCosts A' B' z, subShipments_iff.2 ⟨fun i _ => ?_, fun k hk => ?_,
    fun i _ k _ => h0 i k⟩⟩
  · by_cases hi : i ∈ A
    · exact (Finset.sum_le_sum_of_subset_of_nonneg hB fun k _ _ => h0 i k).trans (h1 i hi)
    · rw [Finset.sum_eq_zero fun k _ => hz i k (Or.inl hi)]
      exact hS i
  · exact (h2 k (hB hk)).trans (Finset.sum_le_sum_of_subset_of_nonneg hA fun i _ _ =>
      mul_nonneg (hγ i k) (h0 i k))

/-- With `S ≥ 0` and `D ≥ 0`, the problem for `A` and `B` is feasible exactly when the capacity of
the factories in `A` is at least the demand of the customers in `B`. -/
theorem claim_3_4_feasible_sets_iff {S : I → ℝ} {D : K → ℝ} (hS : ∀ i, 0 ≤ S i)
    (hD : ∀ k, 0 ≤ D k) (A : Finset I) (B : Finset K) :
    (transportShipments (subVec A S) (subVec B D)).Nonempty ↔ ∑ k ∈ B, D k ≤ ∑ i ∈ A, S i := by
  rw [claim_3_4_feasible_iff (S := subVec A S) (D := subVec B D) (fun i => hS i) fun k => hD k,
    Finset.sum_coe_sort B D,
    Finset.sum_coe_sort A S]

/-! ### Combining two dual solutions -/

variable [DecidableEq I] [DecidableEq K]

/-- The meet of the prices `w` on `A` and `w'` on `A'`, with a missing price counted as `⊤`. -/
def glueInf (A A' : Finset I) (w w' : I → ℝ) (i : I) : ℝ :=
  if i ∈ A then (if i ∈ A' then w i ⊓ w' i else w i) else w' i

/-- The join of the prices `v` on `B` and `v'` on `B'`, with a missing price counted as `⊥`. -/
def glueSup (B B' : Finset K) (v v' : K → ℝ) (k : K) : ℝ :=
  if k ∈ B then (if k ∈ B' then v k ⊔ v' k else v k) else v' k

/-- The meet and the join of dual feasible solutions for `(A, B)` and `(A', B')` are dual feasible
for `(A ∪ A', B ∩ B')` and for `(A ∩ A', B ∪ B')`. -/
theorem glue_feasible {c γ : I → K → ℝ} (hγ : ∀ i k, 0 ≤ γ i k) {A A' : Finset I} {B B' : Finset K}
    {w w' : I → ℝ} {v v' : K → ℝ}
    (h : subPair A B w v ∈ genDualFeasible (subCosts A B c) (subCosts A B γ))
    (h' : subPair A' B' w' v' ∈ genDualFeasible (subCosts A' B' c) (subCosts A' B' γ)) :
    subPair (A ∩ A') (B ∪ B') (w ⊔ w') (glueSup B B' v v') ∈
        genDualFeasible (subCosts (A ∩ A') (B ∪ B') c) (subCosts (A ∩ A') (B ∪ B') γ) ∧
      subPair (A ∪ A') (B ∩ B') (glueInf A A' w w') (v ⊓ v') ∈
        genDualFeasible (subCosts (A ∪ A') (B ∩ B') c) (subCosts (A ∪ A') (B ∩ B') γ) := by
  rw [subPair_mem_genDualFeasible] at h h' ⊢
  rw [subPair_mem_genDualFeasible]
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  refine ⟨⟨fun i hi k hk => ?_, fun i hi => ?_, fun k hk => ?_⟩,
    ⟨fun i hi k hk => ?_, fun i hi => ?_, fun k hk => ?_⟩⟩
  · obtain ⟨hi1, hi2⟩ := Finset.mem_inter.1 hi
    have e1 : w i ≤ (w ⊔ w') i := le_sup_left (a := w i) (b := w' i)
    have e2 : w' i ≤ (w ⊔ w') i := le_sup_right (a := w i) (b := w' i)
    by_cases hk1 : k ∈ B
    · have a1 := h1 i hi1 k hk1
      by_cases hk2 : k ∈ B'
      · have a2 := h1' i hi2 k hk2
        simp only [glueSup, hk1, hk2, ↓reduceIte]
        rcases le_total (v k) (v' k) with hv | hv
        · rw [sup_eq_right.2 hv]; linarith
        · rw [sup_eq_left.2 hv]; linarith
      · simp only [glueSup, hk1, hk2, ↓reduceIte]
        linarith
    · have hk2 : k ∈ B' := (Finset.mem_union.1 hk).resolve_left hk1
      have a2 := h1' i hi2 k hk2
      simp only [glueSup, hk1, ↓reduceIte]
      linarith
  · exact le_sup_of_le_left (h2 i (Finset.mem_inter.1 hi).1)
  · unfold glueSup
    split_ifs with hk1 hk2
    · exact le_sup_of_le_left (h3 k hk1)
    · exact h3 k hk1
    · exact h3' k ((Finset.mem_union.1 hk).resolve_left hk1)
  · obtain ⟨hk1, hk2⟩ := Finset.mem_inter.1 hk
    have e1 := mul_le_mul_of_nonneg_left (inf_le_left (a := v k) (b := v' k)) (hγ i k)
    have e2 := mul_le_mul_of_nonneg_left (inf_le_right (a := v k) (b := v' k)) (hγ i k)
    change γ i k * (v k ⊓ v' k) - _ ≤ _
    by_cases hi1 : i ∈ A
    · have a1 := h1 i hi1 k hk1
      by_cases hi2 : i ∈ A'
      · have a2 := h1' i hi2 k hk2
        simp only [glueInf, hi1, hi2, ↓reduceIte]
        rcases le_total (w i) (w' i) with hv | hv
        · rw [inf_eq_left.2 hv]; linarith
        · rw [inf_eq_right.2 hv]; linarith
      · simp only [glueInf, hi1, hi2, ↓reduceIte]
        linarith
    · have hi2 : i ∈ A' := (Finset.mem_union.1 hi).resolve_left hi1
      have a2 := h1' i hi2 k hk2
      simp only [glueInf, hi1, ↓reduceIte]
      linarith
  · unfold glueInf
    split_ifs with hk1 hk2
    · exact le_inf (h2 i hk1) (h2' i hk2)
    · exact h2 i hk1
    · exact h2' i ((Finset.mem_union.1 hi).resolve_left hk1)
  · obtain ⟨hk1, hk2⟩ := Finset.mem_inter.1 hk
    exact le_inf (h3 k hk1) (h3' k hk2)

omit [DecidableEq K] in
/-- Sums over `A` and `A'` rearranged over `A ∩ A'` and `A ∪ A'`. -/
theorem sum_glue (A A' : Finset I) (f f' g g' : I → ℝ)
    (h1 : ∀ i, i ∈ A → i ∈ A' → f i + f' i = g i + g' i) (h2 : ∀ i, i ∈ A → i ∉ A' → f i = g' i)
    (h3 : ∀ i, i ∉ A → i ∈ A' → f' i = g' i) :
    ∑ i ∈ A, f i + ∑ i ∈ A', f' i = ∑ i ∈ A ∩ A', g i + ∑ i ∈ A ∪ A', g' i := by
  have e : ∀ (C : Finset I) (q : I → ℝ), C ⊆ A ∪ A' →
      ∑ i ∈ C, q i = ∑ i ∈ A ∪ A', if i ∈ C then q i else 0 := fun C q hC => by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hC]
  rw [e A f Finset.subset_union_left, e A' f' Finset.subset_union_right,
    e (A ∩ A') g (Finset.inter_subset_left.trans Finset.subset_union_left),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases a1 : i ∈ A
  · by_cases a2 : i ∈ A'
    · simp [a1, a2, h1 i a1 a2]
    · simp [a1, a2, h2 i a1 a2]
  · have a2 := (Finset.mem_union.1 hi).resolve_left a1
    simp [a1, a2, h3 i a1 a2]

/-- The dual values of two dual solutions add up to those of their join and meet. -/
theorem glue_objective (S : I → ℝ) (D : K → ℝ) (A A' : Finset I) (B B' : Finset K)
    (w w' : I → ℝ) (v v' : K → ℝ) :
    transportDualObjective (subVec A S) (subVec B D) (subPair A B w v) +
        transportDualObjective (subVec A' S) (subVec B' D) (subPair A' B' w' v') =
      transportDualObjective (subVec (A ∩ A') S) (subVec (B ∪ B') D)
          (subPair (A ∩ A') (B ∪ B') (w ⊔ w') (glueSup B B' v v')) +
        transportDualObjective (subVec (A ∪ A') S) (subVec (B ∩ B') D)
          (subPair (A ∪ A') (B ∩ B') (glueInf A A' w w') (v ⊓ v')) := by
  simp only [subPair_objective]
  have h1 := sum_glue A A' (fun i => -S i * w i) (fun i => -S i * w' i)
    (fun i => -S i * (w ⊔ w') i) (fun i => -S i * glueInf A A' w w' i)
    (fun i a1 a2 => by
      simp only [glueInf, a1, a2, ↓reduceIte, Pi.sup_apply]
      linear_combination (S i) * (inf_add_sup (w i) (w' i)))
    (fun i a1 a2 => by simp [glueInf, a1, a2]) (fun i a1 a2 => by simp [glueInf, a1])
  have h2 := sum_glue B B' (fun i => D i * v i) (fun i => D i * v' i)
    (fun i => D i * (v ⊓ v') i) (fun i => D i * glueSup B B' v v' i)
    (fun i a1 a2 => by
      simp only [glueSup, a1, a2, ↓reduceIte, Pi.inf_apply]
      linear_combination -(D i) * (inf_add_sup (v i) (v' i)))
    (fun i a1 a2 => by simp [glueSup, a1, a2]) (fun i a1 a2 => by simp [glueSup, a1])
  linarith

/-! ### Part (a) -/

/-- The supermodularity inequality for the generalized transportation problem with sets of factories
and customers as parameters holds whenever the problem with the fewest factories and the most
customers is feasible. -/
theorem genSetCost_add_le (c : I → K → ℝ) {γ : I → K → ℝ} (hγ : ∀ i k, 0 ≤ γ i k) {S : I → ℝ}
    (hS : ∀ i, 0 ≤ S i) (D : K → ℝ) {A A' : Finset I} {B B' : Finset K}
    (h : (genShipments (subCosts (A ∩ A') (B ∪ B') γ) (subVec (A ∩ A') S)
      (subVec (B ∪ B') D)).Nonempty) :
    genCost (subCosts A B c) (subCosts A B γ) (subVec A S) (subVec B D) +
        genCost (subCosts A' B' c) (subCosts A' B' γ) (subVec A' S) (subVec B' D) ≤
      genCost (subCosts (A ∩ A') (B ∪ B') c) (subCosts (A ∩ A') (B ∪ B') γ) (subVec (A ∩ A') S)
          (subVec (B ∪ B') D) +
        genCost (subCosts (A ∪ A') (B ∩ B') c) (subCosts (A ∪ A') (B ∩ B') γ) (subVec (A ∪ A') S)
          (subVec (B ∩ B') D) := by
  have f1 := subShipments_mono hγ hS (Finset.inter_subset_left (s₁ := A) (s₂ := A'))
    (Finset.subset_union_left (s₁ := B) (s₂ := B')) h
  have f2 := subShipments_mono hγ hS (Finset.inter_subset_right (s₁ := A) (s₂ := A'))
    (Finset.subset_union_right (s₁ := B) (s₂ := B')) h
  have f3 := subShipments_mono hγ hS (Finset.subset_union_left (s₁ := A) (s₂ := A'))
    (Finset.inter_subset_left (s₁ := B) (s₂ := B')) f1
  obtain ⟨⟨p, hp⟩, v1⟩ := genTransport_duality (subCosts A B c) _ f1
  obtain ⟨⟨p', hp'⟩, v2⟩ := genTransport_duality (subCosts A' B' c) _ f2
  obtain ⟨⟨q, hq⟩, v3⟩ := genTransport_duality (subCosts (A ∩ A') (B ∪ B') c) _ h
  obtain ⟨⟨q', hq'⟩, v4⟩ := genTransport_duality (subCosts (A ∪ A') (B ∩ B') c) _ f3
  rw [← v1 p hp, ← v2 p' hp', ← v3 q hq, ← v4 q' hq']
  obtain ⟨w, v, rfl⟩ := exists_subPair A B p
  obtain ⟨w', v', rfl⟩ := exists_subPair A' B' p'
  have hg := glue_feasible hγ hp.1 hp'.1
  rw [glue_objective]
  exact add_le_add (hq.2 _ hg.1) (hq'.2 _ hg.2)

/-- **Theorem 3.4.1(a)** for the generalized transportation problem with sets of factories and
customers as parameters (Topkis, pp. 128-129), with cost `⊤` for infeasible problems. -/
theorem claim_3_4_generalized_a_sets (c : I → K → ℝ) {γ : I → K → ℝ} (hγ : ∀ i k, 0 ≤ γ i k)
    {S : I → ℝ} (hS : ∀ i, 0 ≤ S i) (D : K → ℝ) (A A' : Finset I) (B B' : Finset K) :
    genCostE (subCosts A B c) (subCosts A B γ) (subVec A S) (subVec B D) +
        genCostE (subCosts A' B' c) (subCosts A' B' γ) (subVec A' S) (subVec B' D) ≤
      genCostE (subCosts (A ∩ A') (B ∪ B') c) (subCosts (A ∩ A') (B ∪ B') γ) (subVec (A ∩ A') S)
          (subVec (B ∪ B') D) +
        genCostE (subCosts (A ∪ A') (B ∩ B') c) (subCosts (A ∪ A') (B ∩ B') γ) (subVec (A ∪ A') S)
          (subVec (B ∩ B') D) := by
  by_cases h : (genShipments (subCosts (A ∩ A') (B ∪ B') γ) (subVec (A ∩ A') S)
      (subVec (B ∪ B') D)).Nonempty
  · have f1 := subShipments_mono hγ hS (Finset.inter_subset_left (s₁ := A) (s₂ := A'))
      (Finset.subset_union_left (s₁ := B) (s₂ := B')) h
    have f2 := subShipments_mono hγ hS (Finset.inter_subset_right (s₁ := A) (s₂ := A'))
      (Finset.subset_union_right (s₁ := B) (s₂ := B')) h
    have f3 := subShipments_mono hγ hS (Finset.subset_union_left (s₁ := A) (s₂ := A'))
      (Finset.inter_subset_left (s₁ := B) (s₂ := B')) f1
    rw [genCostE_eq_coe _ _ h, genCostE_eq_coe _ _ f1, genCostE_eq_coe _ _ f2,
      genCostE_eq_coe _ _ f3]
    exact_mod_cast genSetCost_add_le c hγ hS D h
  · rw [genCostE_eq_top _ _ h, EReal.top_add_of_ne_bot (genCostE_ne_bot _ _ _ _)]
    exact le_top

/-- The supermodularity inequality for `h(A, B)` holds whenever the problem with the fewest
factories and the most customers is feasible. -/
theorem transportSetCost_add_le (c : I → K → ℝ) {S : I → ℝ} (hS : ∀ i, 0 ≤ S i) {D : K → ℝ}
    (hD : ∀ k, 0 ≤ D k) {A A' : Finset I} {B B' : Finset K}
    (h : ∑ k ∈ B ∪ B', D k ≤ ∑ i ∈ A ∩ A', S i) :
    transportSetCost c S D A B + transportSetCost c S D A' B' ≤
      transportSetCost c S D (A ∩ A') (B ∪ B') + transportSetCost c S D (A ∪ A') (B ∩ B') := by
  have h1 := (claim_3_4_feasible_sets_iff hS hD _ _).2 h
  rw [transportShipments_eq] at h1
  simp only [transportSetCost, transportCost_eq]
  exact genSetCost_add_le c (γ := fun _ _ => 1) (fun _ _ => zero_le_one) hS D h1

/-- **Theorem 3.4.1(a)** for `h` (Topkis, p. 128) with cost `⊤` for infeasible problems: `h(A, B)`
satisfies the supermodularity inequality in `(I \ A, B)` for all sets of factories and
customers. The parameter is `t = (I \ A, B)`. -/
theorem theorem_3_4_1_a_sets_ereal [Fintype I] (c : I → K → ℝ) {S : I → ℝ} (hS : ∀ i, 0 ≤ S i)
    (D : K → ℝ) (t t' : Finset I × Finset K) :
    transportSetCostE c S D t.1ᶜ t.2 + transportSetCostE c S D t'.1ᶜ t'.2 ≤
      transportSetCostE c S D (t ⊔ t').1ᶜ (t ⊔ t').2 +
        transportSetCostE c S D (t ⊓ t').1ᶜ (t ⊓ t').2 := by
  have h := claim_3_4_generalized_a_sets c (γ := fun _ _ => 1) (fun _ _ => zero_le_one) hS D
    t.1ᶜ t'.1ᶜ t.2 t'.2
  simp only [Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, Finset.sup_eq_union,
    Finset.inf_eq_inter, Finset.compl_union, Finset.compl_inter]
  simp only [transportSetCostE, transportCostE_eq]
  exact h

/-- The parameters `(I \ A, B)` of Theorem 3.4.1 for which the capacity of the open factories covers
the demand of the customers in the market. -/
def transportSetParams [Fintype I] (S : I → ℝ) (D : K → ℝ) : Set (Finset I × Finset K) :=
  {t | ∑ k ∈ t.2, D k ≤ ∑ i ∈ t.1ᶜ, S i}

/-- **Theorem 3.4.1(a)** for `h` (Topkis, p. 128), corrected: if the join of two parameters
`(I \ A, B)` is feasible, then `h` satisfies the supermodularity inequality. -/
theorem theorem_3_4_1_a_sets [Fintype I] (c : I → K → ℝ) {S : I → ℝ} (hS : ∀ i, 0 ≤ S i)
    {D : K → ℝ} (hD : ∀ k, 0 ≤ D k) {t t' : Finset I × Finset K}
    (h : t ⊔ t' ∈ transportSetParams S D) :
    transportSetCost c S D t.1ᶜ t.2 + transportSetCost c S D t'.1ᶜ t'.2 ≤
      transportSetCost c S D (t ⊔ t').1ᶜ (t ⊔ t').2 +
        transportSetCost c S D (t ⊓ t').1ᶜ (t ⊓ t').2 := by
  simp only [transportSetParams, Set.mem_ofPred_eq, Prod.fst_sup, Prod.snd_sup,
    Finset.sup_eq_union, Finset.compl_union] at h
  simp only [Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, Finset.sup_eq_union,
    Finset.inf_eq_inter, Finset.compl_union, Finset.compl_inter]
  exact transportSetCost_add_le c hS hD h

/-- **Theorem 3.4.1(a)** for `h` (Topkis, p. 128), on a lattice of parameters: `h(A, B)` is
supermodular in `(I \ A, B)` on every sublattice of the feasible parameters. -/
theorem theorem_3_4_1_a_sets_sublattice [Fintype I] (c : I → K → ℝ) {S : I → ℝ}
    (hS : ∀ i, 0 ≤ S i) {D : K → ℝ} (hD : ∀ k, 0 ≤ D k) {P : Set (Finset I × Finset K)}
    (hP : IsSublattice P) (hsub : P ⊆ transportSetParams S D) :
    SupermodularOn (fun t : Finset I × Finset K => transportSetCost c S D t.1ᶜ t.2) P :=
  fun _ ht _ ht' => theorem_3_4_1_a_sets c hS hD (hsub (hP.supClosed ht ht'))

omit [DecidableEq I] [DecidableEq K] in
/-- **Theorem 3.4.1(a) for `h` as printed** (Topkis, p. 128) takes the feasible pairs of sets to be
a lattice. With two factories of capacity `1` and two customers of demand `1` they are not: one
factory can serve one customer, but no factory cannot serve two. -/
theorem theorem_3_4_1_a_sets_printed_false :
    ¬ IsSublattice (transportSetParams (fun _ : Fin 2 => (1 : ℝ)) fun _ : Fin 2 => (1 : ℝ)) := by
  intro h
  have h1 := h.supClosed (a := (({0} : Finset (Fin 2)), ({0} : Finset (Fin 2))))
    (b := (({1} : Finset (Fin 2)), ({1} : Finset (Fin 2))))
    (by simp [transportSetParams, Finset.card_compl])
    (by simp [transportSetParams, Finset.card_compl])
  have e : ((({0} : Finset (Fin 2)), ({0} : Finset (Fin 2))) ⊔ ({1}, {1})) =
      (Finset.univ, Finset.univ) := by decide
  rw [e] at h1
  simp only [transportSetParams, Set.mem_ofPred_eq, Finset.compl_univ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h1
  norm_num at h1

/-! ### Parts (b) and (c) -/

/-- Dual variables for the factories in `A` and the customers in `B` as extended real prices for
all factories and customers: a factory that is not open has price `⊤`, and a customer who is not in
the market has price `⊥`. -/
noncomputable def extendDual (A : Finset I) (B : Finset K) (p : (A → ℝ) × (B → ℝ)) :
    (I → EReal) × (K → EReal) :=
  (fun i => if h : i ∈ A then (p.1 ⟨i, h⟩ : EReal) else ⊤,
    fun k => if h : k ∈ B then (p.2 ⟨k, h⟩ : EReal) else ⊥)

/-- Passing to extended prices preserves and reflects the order. -/
theorem extendDual_le_iff {A : Finset I} {B : Finset K} {p q : (A → ℝ) × (B → ℝ)} :
    extendDual A B p ≤ extendDual A B q ↔ p ≤ q := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun k => ?_⟩
    · have := h1 i
      simpa [extendDual] using this
    · have := h2 k
      simpa [extendDual] using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun k => ?_⟩
    · by_cases h : i ∈ A
      · simpa [extendDual, h] using h1 ⟨i, h⟩
      · simp [extendDual, h]
    · by_cases h : k ∈ B
      · simpa [extendDual, h] using h2 ⟨k, h⟩
      · simp [extendDual, h]

/-- The join of extended prices is given by `⊔` on the common factories and by `glueSup`. -/
theorem extendDual_sup (A A' : Finset I) (B B' : Finset K) (w w' : I → ℝ) (v v' : K → ℝ) :
    extendDual A B (subPair A B w v) ⊔ extendDual A' B' (subPair A' B' w' v') =
      extendDual (A ∩ A') (B ∪ B')
        (subPair (A ∩ A') (B ∪ B') (w ⊔ w') (glueSup B B' v v')) := by
  have hco := fun a b : ℝ => (EReal.coe_strictMono.monotone.map_sup a b).symm
  refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
  · by_cases h : i ∈ A <;> by_cases h' : i ∈ A' <;>
      simp [extendDual, subPair, subVec, hco, h, h']
  · by_cases h : k ∈ B <;> by_cases h' : k ∈ B' <;>
      simp [extendDual, subPair, subVec, hco, glueSup, h, h']

/-- The meet of extended prices is given by `glueInf` and by `⊓` on the common customers. -/
theorem extendDual_inf (A A' : Finset I) (B B' : Finset K) (w w' : I → ℝ) (v v' : K → ℝ) :
    extendDual A B (subPair A B w v) ⊓ extendDual A' B' (subPair A' B' w' v') =
      extendDual (A ∪ A') (B ∩ B')
        (subPair (A ∪ A') (B ∩ B') (glueInf A A' w w') (v ⊓ v')) := by
  have hco := fun a b : ℝ => (EReal.coe_strictMono.monotone.map_inf a b).symm
  refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
  · by_cases h : i ∈ A <;> by_cases h' : i ∈ A' <;>
      simp [extendDual, subPair, subVec, hco, glueInf, h, h']
  · by_cases h : k ∈ B <;> by_cases h' : k ∈ B' <;>
      simp [extendDual, subPair, subVec, hco, h, h']

/-- **Theorem 3.4.1(b)** for `Z(A, B)` and the generalized transportation problem, in terms of real
prices: let `A' ⊆ A` and `B ⊆ B'`, and let `(w, v)` and `(w', v')` be optimal dual solutions for
`(A, B)` and `(A', B')`. The prices `min w w'` on `A'` and `w` on `A \ A'`, `min v v'` on `B`, are
optimal for `(A, B)`; the prices `max w w'` on `A'`, `max v v'` on `B` and `v'` on `B' \ B`, are
optimal for `(A', B')`. -/
theorem claim_3_4_generalized_b_sets (c : I → K → ℝ) {γ : I → K → ℝ} (hγ : ∀ i k, 0 ≤ γ i k)
    (S : I → ℝ) (D : K → ℝ) {A A' : Finset I} {B B' : Finset K} (hA : A' ⊆ A) (hB : B ⊆ B')
    {w w' : I → ℝ} {v v' : K → ℝ}
    (h : subPair A B w v ∈
      genDualSolutions (subCosts A B c) (subCosts A B γ) (subVec A S) (subVec B D))
    (h' : subPair A' B' w' v' ∈
      genDualSolutions (subCosts A' B' c) (subCosts A' B' γ) (subVec A' S) (subVec B' D)) :
    subPair A B (glueInf A A' w w') (v ⊓ v') ∈
        genDualSolutions (subCosts A B c) (subCosts A B γ) (subVec A S) (subVec B D) ∧
      subPair A' B' (w ⊔ w') (glueSup B B' v v') ∈
        genDualSolutions (subCosts A' B' c) (subCosts A' B' γ) (subVec A' S) (subVec B' D) := by
  have hg := glue_feasible hγ h.1 h'.1
  have ho := glue_objective S D A A' B B' w w' v v'
  rw [Finset.inter_eq_right.2 hA, Finset.union_eq_right.2 hB, Finset.union_eq_left.2 hA,
    Finset.inter_eq_left.2 hB] at hg ho
  have h1 := h.2 _ hg.2
  have h2 := h'.2 _ hg.1
  exact ⟨⟨hg.2, fun q hq => (h.2 q hq).trans (by linarith)⟩,
    ⟨hg.1, fun q hq => (h'.2 q hq).trans (by linarith)⟩⟩

/-- **Theorem 3.4.1(b)** for `Z(A, B)` in terms of real prices (Topkis, p. 128): with fewer
factories `A' ⊆ A` and more customers `B' ⊇ B`, the smaller of the prices are optimal for `(A, B)`
and the larger ones are optimal for `(A', B')`, where each factory or customer that is present in
only one of the two problems keeps its price. -/
theorem theorem_3_4_1_b_sets_real (c : I → K → ℝ) (S : I → ℝ) (D : K → ℝ) {A A' : Finset I}
    {B B' : Finset K} (hA : A' ⊆ A) (hB : B ⊆ B') {w w' : I → ℝ} {v v' : K → ℝ}
    (h : subPair A B w v ∈ transportSetDual c S D A B)
    (h' : subPair A' B' w' v' ∈ transportSetDual c S D A' B') :
    subPair A B (glueInf A A' w w') (v ⊓ v') ∈ transportSetDual c S D A B ∧
      subPair A' B' (w ⊔ w') (glueSup B B' v v') ∈ transportSetDual c S D A' B' := by
  simp only [transportSetDual, transportDualSolutions_eq] at h h' ⊢
  exact claim_3_4_generalized_b_sets c (γ := fun _ _ => 1) (fun _ _ => zero_le_one) S D hA hB h h'

/-- **Theorem 3.4.1(b)** for `Z(A, B)` (Topkis, p. 128): the set of optimal dual solutions, with
price `⊤` for a factory that is not open and `⊥` for a customer who is not in the market, is
increasing in `(I \ A, B)` in the induced set order. No condition on the parameters is needed. -/
theorem theorem_3_4_1_b_sets [Fintype I] (c : I → K → ℝ) (S : I → ℝ) (D : K → ℝ) :
    IncreasingCorrOn (fun t : Finset I × Finset K =>
      extendDual t.1ᶜ t.2 '' transportSetDual c S D t.1ᶜ t.2) Set.univ := by
  rintro s - t - ⟨h1, h2⟩ _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  have hA : t.1ᶜ ⊆ s.1ᶜ := Finset.compl_subset_compl.2 h1
  have hB : s.2 ⊆ t.2 := h2
  obtain ⟨w, v, rfl⟩ := exists_subPair _ _ p
  obtain ⟨w', v', rfl⟩ := exists_subPair _ _ q
  have h := theorem_3_4_1_b_sets_real c S D hA hB hp hq
  rw [extendDual_inf, extendDual_sup, Finset.inter_eq_right.2 hA, Finset.union_eq_right.2 hB,
    Finset.union_eq_left.2 hA, Finset.inter_eq_left.2 hB]
  exact ⟨⟨_, h.1, rfl⟩, ⟨_, h.2, rfl⟩⟩

omit [DecidableEq I] [DecidableEq K] in
/-- **Theorem 3.4.1(c)**, first statement, for `Z(A, B)` (Topkis, p. 128): the set of optimal dual
solutions has a least element. -/
theorem theorem_3_4_1_c_sets_least (c : I → K → ℝ) {S : I → ℝ} (hS : ∀ i, 0 ≤ S i) {D : K → ℝ}
    (hD : ∀ k, 0 ≤ D k) {A : Finset I} {B : Finset K} (h : ∑ k ∈ B, D k ≤ ∑ i ∈ A, S i) :
    ∃ p, IsLeast (transportSetDual c S D A B) p :=
  theorem_3_4_1_c_least _ (fun i => hS i) (fun k => hD k) (by
    rw [Finset.sum_coe_sort B D, Finset.sum_coe_sort A S]
    exact h)

omit [DecidableEq I] [DecidableEq K] in
/-- **Theorem 3.4.1(c)** for `Z(A, B)` in terms of real prices (Topkis, p. 128): with fewer
factories and more customers, the least optimal price of each factory and each customer present in
both problems is larger. -/
theorem theorem_3_4_1_c_sets_real (c : I → K → ℝ) (S : I → ℝ) (D : K → ℝ) {A A' : Finset I}
    {B B' : Finset K} (hA : A' ⊆ A) (hB : B ⊆ B') {p : (A → ℝ) × (B → ℝ)}
    (hp : IsLeast (transportSetDual c S D A B) p) {q : (A' → ℝ) × (B' → ℝ)}
    (hq : IsLeast (transportSetDual c S D A' B') q) :
    (∀ i (hi : i ∈ A'), p.1 ⟨i, hA hi⟩ ≤ q.1 ⟨i, hi⟩) ∧
      ∀ k (hk : k ∈ B), p.2 ⟨k, hk⟩ ≤ q.2 ⟨k, hB hk⟩ := by
  classical
  obtain ⟨w, v, rfl⟩ := exists_subPair _ _ p
  obtain ⟨w', v', rfl⟩ := exists_subPair _ _ q
  have h := hp.2 (theorem_3_4_1_b_sets_real c S D hA hB hp.1 hq.1).1
  refine ⟨fun i hi => ?_, fun k hk => ?_⟩
  · have h1 := h.1 ⟨i, hA hi⟩
    simp only [subPair, glueInf, hA hi, hi, ↓reduceIte] at h1 ⊢
    exact h1.trans inf_le_right
  · exact (h.2 ⟨k, hk⟩).trans (inf_le_right (a := v k) (b := v' k))

/-- **Theorem 3.4.1(c)** for `Z(A, B)` (Topkis, p. 128): the sets of optimal dual solutions, as
extended prices, have least elements on the feasible parameters, and the least element is increasing
in `(I \ A, B)`. -/
theorem theorem_3_4_1_c_sets [Fintype I] (c : I → K → ℝ) {S : I → ℝ} (hS : ∀ i, 0 ≤ S i)
    {D : K → ℝ} (hD : ∀ k, 0 ≤ D k) :
    ∃ y : Finset I × Finset K → (I → EReal) × (K → EReal),
      (∀ t ∈ transportSetParams S D,
        IsLeast (extendDual t.1ᶜ t.2 '' transportSetDual c S D t.1ᶜ t.2) (y t)) ∧
      MonotoneOn y (transportSetParams S D) := by
  have h : ∀ t : Finset I × Finset K, ∃ y, t ∈ transportSetParams S D →
      IsLeast (extendDual t.1ᶜ t.2 '' transportSetDual c S D t.1ᶜ t.2) y := by
    intro t
    by_cases ht : t ∈ transportSetParams S D
    · obtain ⟨p, hp⟩ := theorem_3_4_1_c_sets_least c hS hD ht
      refine ⟨extendDual t.1ᶜ t.2 p, fun _ => ⟨⟨p, hp.1, rfl⟩, ?_⟩⟩
      rintro _ ⟨q, hq, rfl⟩
      exact extendDual_le_iff.2 (hp.2 hq)
    · exact ⟨⊥, fun h => absurd h ht⟩
  choose y hy using h
  exact ⟨y, hy, (theorem_2_4_3_least
    (fun s _ t _ hst => theorem_3_4_1_b_sets c S D trivial trivial hst) hy).2⟩

/-! ### Substitutes and complements -/

omit [DecidableEq K] in
/-- **The value of a new factory** (Topkis, p. 127): the cost decrease due to opening factory `i`
decreases with the set of other open factories and increases with the set of customers. -/
theorem claim_3_4_new_factory (c : I → K → ℝ) {S : I → ℝ} (hS : ∀ i, 0 ≤ S i) {D : K → ℝ}
    (hD : ∀ k, 0 ≤ D k) {A A' : Finset I} {B B' : Finset K} (hA : A ⊆ A') (hB : B' ⊆ B) {i : I}
    (hi : i ∉ A') (hf : ∑ k ∈ B, D k ≤ ∑ i ∈ A, S i) :
    transportSetCost c S D A' B' - transportSetCost c S D (insert i A') B' ≤
      transportSetCost c S D A B - transportSetCost c S D (insert i A) B := by
  classical
  have e1 : A' ∩ insert i A = A := by
    rw [Finset.inter_insert_of_notMem hi, Finset.inter_eq_right.2 hA]
  have e2 : A' ∪ insert i A = insert i A' := by
    rw [Finset.union_insert, Finset.union_eq_left.2 hA]
  have h := transportSetCost_add_le c hS hD (A := A') (A' := insert i A) (B := B') (B' := B) (by
    rw [e1, Finset.union_eq_right.2 hB]
    exact hf)
  rw [e1, e2, Finset.union_eq_right.2 hB, Finset.inter_eq_left.2 hB] at h
  linarith

omit [DecidableEq I] in
/-- **The cost of a new customer** (Topkis, p. 127): the cost increase due to an additional customer
decreases with the set of open factories and increases with the set of other customers. -/
theorem claim_3_4_new_customer (c : I → K → ℝ) {S : I → ℝ} (hS : ∀ i, 0 ≤ S i) {D : K → ℝ}
    (hD : ∀ k, 0 ≤ D k) {A A' : Finset I} {B B' : Finset K} (hA : A ⊆ A') (hB : B' ⊆ B) {k : K}
    (hk : k ∉ B) (hf : ∑ k ∈ insert k B, D k ≤ ∑ i ∈ A, S i) :
    transportSetCost c S D A' (insert k B') - transportSetCost c S D A' B' ≤
      transportSetCost c S D A (insert k B) - transportSetCost c S D A B := by
  classical
  have e1 : insert k B' ∩ B = B' := by
    rw [Finset.insert_inter_of_notMem hk, Finset.inter_eq_left.2 hB]
  have e2 : insert k B' ∪ B = insert k B := by
    rw [Finset.insert_union, Finset.union_eq_right.2 hB]
  have h := transportSetCost_add_le c hS hD (A := A') (A' := A) (B := insert k B') (B' := B) (by
    rw [e2, Finset.inter_eq_right.2 hA]
    exact hf)
  rw [e1, e2, Finset.inter_eq_right.2 hA, Finset.union_eq_left.2 hA] at h
  linarith

/-- **Substitutes and complements among factories and customers** (Topkis, p. 127): for the set
`A` of open factories and the set `B` of customers, two more factories `i`, `j` are substitutes, two
more customers `k`, `l` are substitutes, and a factory and a customer are complements. Each
inequality holds when its problem with the fewest factories and the most customers is feasible. -/
theorem claim_3_4_substitutes_complements_sets (c : I → K → ℝ) {S : I → ℝ} (hS : ∀ i, 0 ≤ S i)
    {D : K → ℝ} (hD : ∀ k, 0 ≤ D k) (A : Finset I) (B : Finset K) :
    (∀ i j, i ≠ j → i ∉ A → j ∉ A → ∑ k ∈ B, D k ≤ ∑ i ∈ A, S i →
      transportSetCost c S D (insert i A) B + transportSetCost c S D (insert j A) B ≤
        transportSetCost c S D A B + transportSetCost c S D (insert i (insert j A)) B) ∧
    (∀ k l, k ≠ l → k ∉ B → l ∉ B → ∑ k ∈ insert k (insert l B), D k ≤ ∑ i ∈ A, S i →
      transportSetCost c S D A (insert k B) + transportSetCost c S D A (insert l B) ≤
        transportSetCost c S D A B + transportSetCost c S D A (insert k (insert l B))) ∧
    ∀ i k, i ∉ A → k ∉ B → ∑ k ∈ insert k B, D k ≤ ∑ i ∈ A, S i →
      transportSetCost c S D A B + transportSetCost c S D (insert i A) (insert k B) ≤
        transportSetCost c S D (insert i A) B + transportSetCost c S D A (insert k B) := by
  refine ⟨fun i j hij hi hj hf => ?_, fun k l hkl hk hl hf => ?_, fun i k hi hk hf => ?_⟩
  · have := claim_3_4_new_factory c hS hD (Finset.subset_insert j A) (Finset.Subset.refl B)
      (i := i) (by simp [hij, hi]) hf
    linarith
  · have := claim_3_4_new_customer c hS hD (Finset.Subset.refl A) (Finset.subset_insert l B)
      (k := k) (by simp [hkl, hk]) hf
    linarith
  · have := claim_3_4_new_customer c hS hD (Finset.subset_insert i A) (Finset.Subset.refl B)
      (k := k) hk hf
    linarith

/-- **The assignment problem** (Shapley; Topkis, p. 127): the transportation problem in which every
capacity and every demand is `1`. The optimal cost has increasing differences for two factories and
for two customers and decreasing differences for a factory and a customer, as long as there are at
least as many factories as customers. -/
theorem claim_3_4_assignment (c : I → K → ℝ) (A : Finset I) (B : Finset K) :
    (∀ i j, i ≠ j → i ∉ A → j ∉ A → B.card ≤ A.card →
      transportSetCost c 1 1 (insert i A) B + transportSetCost c 1 1 (insert j A) B ≤
        transportSetCost c 1 1 A B + transportSetCost c 1 1 (insert i (insert j A)) B) ∧
    (∀ k l, k ≠ l → k ∉ B → l ∉ B → B.card + 2 ≤ A.card →
      transportSetCost c 1 1 A (insert k B) + transportSetCost c 1 1 A (insert l B) ≤
        transportSetCost c 1 1 A B + transportSetCost c 1 1 A (insert k (insert l B))) ∧
    ∀ i k, i ∉ A → k ∉ B → B.card + 1 ≤ A.card →
      transportSetCost c 1 1 A B + transportSetCost c 1 1 (insert i A) (insert k B) ≤
        transportSetCost c 1 1 (insert i A) B + transportSetCost c 1 1 A (insert k B) := by
  obtain ⟨h1, h2, h3⟩ := claim_3_4_substitutes_complements_sets c (S := 1) (fun _ => zero_le_one)
    (D := 1) (fun _ => zero_le_one) A B
  refine ⟨fun i j hij hi hj hc => h1 i j hij hi hj ?_, fun k l hkl hk hl hc => h2 k l hkl hk hl ?_,
    fun i k hi hk hc => h3 i k hi hk ?_⟩
  · simpa using hc
  · simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
    rw [Finset.card_insert_of_notMem (by simp [hkl, hk]), Finset.card_insert_of_notMem hl]
    exact hc
  · simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
    rw [Finset.card_insert_of_notMem hk]
    exact hc

/-! ### Factories without capacity and customers without demand -/

/-- The real optimal cost is the extended one, with `0` for infeasible problems. -/
theorem transportCost_eq_toReal {I K : Type*} [Fintype I] [Fintype K] (c : I → K → ℝ) (S : I → ℝ)
    (D : K → ℝ) : transportCost c S D = (transportCostE c S D).toReal := by
  rw [transportCostE_eq, transportCost_eq]
  by_cases h : (genShipments (fun _ _ => 1) S D).Nonempty
  · rw [genCostE_eq_coe c _ h, EReal.toReal_coe]
  · rw [genCostE_eq_top c _ h, EReal.toReal_top, genCost, Set.not_nonempty_iff_eq_empty.1 h,
      Set.image_empty, Real.sInf_empty]

/-- **Adding a factory or a customer corresponds to raising its capacity or demand from `0`**
(Topkis, p. 126): `h(A, B) = g(S, D)` with capacity `0` for the factories outside `A` and demand `0`
for the customers outside `B`, provided that the costs of shipping to the customers outside `B` are
nonnegative. The book does not state the proviso; it is not needed when `B` contains all
customers. -/
theorem claim_3_4_zero_capacity [Fintype I] [Fintype K] (c : I → K → ℝ) (S : I → ℝ)
    (D : K → ℝ) (A : Finset I) (B : Finset K) (hc : ∀ i ∈ A, ∀ k, k ∉ B → 0 ≤ c i k) :
    transportSetCostE c S D A B =
        transportCostE c (fun i => if i ∈ A then S i else 0) (fun k => if k ∈ B then D k else 0) ∧
      transportSetCost c S D A B =
        transportCost c (fun i => if i ∈ A then S i else 0) fun k => if k ∈ B then D k else 0 := by
  have h : transportSetCostE c S D A B = transportCostE c (fun i => if i ∈ A then S i else 0)
      (fun k => if k ∈ B then D k else 0) := by
    simp only [transportSetCostE, transportCostE]
    apply le_antisymm
    · refine le_sInf ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hx
      have hz : ∀ i, i ∉ A → ∀ k, x i k = 0 := by
        intro i hi k
        have h4 : ∑ k, x i k ≤ 0 := by simpa [hi] using h1 i
        exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => h3 i k).1
          (le_antisymm h4 (Finset.sum_nonneg fun k _ => h3 i k)) k (Finset.mem_univ k)
      refine sInf_le_of_le ⟨subCosts A B x, ?_, rfl⟩ (EReal.coe_le_coe_iff.2 ?_)
      · rw [transportShipments_eq]
        refine (subShipments_iff (γ := fun _ _ => 1)).2 ⟨fun i hi => ?_, fun k hk => ?_,
          fun i _ k _ => h3 i k⟩
        · have h4 : ∑ k, x i k ≤ S i := by simpa [hi] using h1 i
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
            fun k _ _ => h3 i k).trans h4
        · have h4 : D k ≤ ∑ i, x i k := by simpa [hk] using h2 k
          simp only [one_mul]
          rwa [Finset.sum_subset (Finset.subset_univ A) fun i _ hi => hz i hi k]
      · rw [subCosts_shippingCost, shippingCost]
        rw [← Finset.sum_subset (Finset.subset_univ A) fun i _ hi =>
          Finset.sum_eq_zero fun k _ => by rw [hz i hi k, mul_zero]]
        exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ B) fun k _ hk => mul_nonneg (hc i hi k hk) (h3 i k)
    · refine le_sInf ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, rfl, hz⟩ := exists_subCosts A B x
      rw [transportShipments_eq] at hx
      obtain ⟨h1, h2, h3⟩ := (subShipments_iff (γ := fun _ _ => 1)).1 hx
      have eB : ∀ i, ∑ k, z i k = ∑ k ∈ B, z i k := fun i =>
        (Finset.sum_subset (Finset.subset_univ B) fun k _ hk => hz i k (Or.inr hk)).symm
      refine sInf_le ⟨z, ⟨fun i => ?_, fun k => ?_, fun i k => ?_⟩, ?_⟩
      · rw [eB, neg_le_neg_iff]
        by_cases hi : i ∈ A
        · simpa [hi] using h1 i hi
        · simp only [hi, ↓reduceIte]
          exact (Finset.sum_eq_zero fun k _ => hz i k (Or.inl hi)).le
      · by_cases hk : k ∈ B
        · simp only [hk, ↓reduceIte]
          rw [← Finset.sum_subset (Finset.subset_univ A) fun i _ hi => hz i k (Or.inl hi)]
          simpa only [one_mul] using h2 k hk
        · simp only [hk, ↓reduceIte]
          exact Finset.sum_nonneg fun i _ => (hz i k (Or.inr hk)).ge
      · by_cases h : i ∈ A ∧ k ∈ B
        · exact h3 i h.1 k h.2
        · exact (hz i k (not_and_or.1 h)).ge
      · change ((shippingCost c z : ℝ) : EReal) =
          ((shippingCost (subCosts A B c) (subCosts A B z) : ℝ) : EReal)
        rw [subCosts_shippingCost, shippingCost]
        congr 1
        rw [← Finset.sum_subset (Finset.subset_univ A) fun i _ hi =>
          Finset.sum_eq_zero fun k _ => by rw [hz i k (Or.inl hi), mul_zero]]
        exact Finset.sum_congr rfl fun i _ => (Finset.sum_subset (Finset.subset_univ B)
          fun k _ hk => by rw [hz i k (Or.inr hk), mul_zero]).symm
  refine ⟨h, ?_⟩
  rw [transportCost_eq_toReal, ← h, transportSetCost, transportCost_eq_toReal, transportSetCostE]

/-- **Without nonnegative costs** a customer without demand is not the same as a customer who is not
in the market, contrary to p. 126: with one factory of capacity `1`, one customer, and unit cost
`-1`, the optimal cost is `0` without the customer and `-1` with the customer at demand `0`,
because more than the demand may be shipped. -/
theorem claim_3_4_zero_demand_printed_false :
    transportSetCost (fun _ _ : Unit => (-1 : ℝ)) (fun _ => 1) (fun _ => 0) Finset.univ ∅ = 0 ∧
      transportCost (fun _ _ : Unit => (-1 : ℝ)) (fun _ => 1) (fun _ => 0) = -1 := by
  constructor
  · refine IsLeast.csInf_eq ⟨⟨fun _ _ => 0, ⟨fun i => by simp, fun k => by simp, by simp⟩, ?_⟩, ?_⟩
    · simp [shippingCost]
    · rintro _ ⟨x, -, rfl⟩
      simp [shippingCost]
  · refine IsLeast.csInf_eq ⟨⟨fun _ _ => 1, ⟨by simp, by simp, by simp⟩, ?_⟩, ?_⟩
    · simp [shippingCost]
    · rintro _ ⟨x, hx, rfl⟩
      have := hx.1 ()
      simp only [Finset.univ_unique, Finset.sum_singleton, shippingCost] at this ⊢
      linarith

/-- **Theorem 3.4.1(b)** for sets of factories and customers in the other reading of p. 126, where
a factory that is not open has capacity `0` and a customer who is not in the market has demand `0`:
then all dual solutions have the same coordinates, and the statement is a special case of the one
for `Y(S, D)`. -/
theorem theorem_3_4_1_b_sets_zero [Fintype I] [Fintype K] (c : I → K → ℝ) {S : I → ℝ}
    (hS : ∀ i, 0 ≤ S i) {D : K → ℝ} (hD : ∀ k, 0 ≤ D k) :
    IncreasingCorrOn (fun t : Finset I × Finset K => transportDualSolutions c
      (fun i => if i ∈ t.1ᶜ then S i else 0) fun k => if k ∈ t.2 then D k else 0)
      (transportSetParams S D) := by
  intro s hs t ht hst
  have hmem : ∀ t ∈ transportSetParams S D, ((-(fun i => if i ∈ t.1ᶜ then S i else 0),
      fun k => if k ∈ t.2 then D k else 0) : (I → ℝ) × (K → ℝ)) ∈ transportParams I K := by
    intro t ht
    simp only [transportParams, neg_neg, Set.mem_ofPred_eq, Finset.sum_ite_mem, Finset.univ_inter]
    refine ⟨fun i => ?_, fun k => ?_, ht⟩
    · split_ifs
      exacts [hS i, le_rfl]
    · split_ifs
      exacts [hD k, le_rfl]
  have h := theorem_3_4_1_b c (hmem s hs) (hmem t ht) ⟨fun i => ?_, fun k => ?_⟩
  · simpa only [neg_neg] using h
  · refine neg_le_neg ?_
    by_cases h1 : i ∈ t.1ᶜ
    · have h2 : i ∈ s.1ᶜ := Finset.compl_subset_compl.2 hst.1 h1
      simp only [h1, h2, ↓reduceIte, le_refl]
    · simp only [h1, ↓reduceIte]
      split_ifs
      exacts [hS i, le_rfl]
  · by_cases h1 : k ∈ s.2
    · have h2 : k ∈ t.2 := hst.2 h1
      simp only [h1, h2, ↓reduceIte, le_refl]
    · simp only [h1, ↓reduceIte]
      split_ifs
      exacts [hD k, le_rfl]

end Topkis.NetworksPlanning

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The two-stage transshipment problem

Topkis, *Supermodularity and Complementarity*, Section 3.4.2, pp. 129-130.

* The problem (`transshipPlans`, `transshipPlanCost`, `transshipCost`), and the problem with given
  sets of factories, warehouses and customers (`transshipSetCost`).
* With a fixed nonempty set of warehouses it is equivalent to the transportation problem with unit
  costs `min_j (a i j + b j k)` (`claim_3_4_transshipment_equivalence`), so that part (a) of Theorem
  3.4.1 holds for factories and customers.
* In an optimal plan each path that is used is a cheapest one (`claim_3_4_transshipment_cheapest`).
* The dual feasible set is a sublattice, but it is not one after an upper bound on the flow through
  each warehouse is added (`claim_3_4_bounded_dual_not_sublattice`).
-/

namespace Topkis.NetworksPlanning

open Topkis.Lattices Topkis.SupermodularFunctions

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- The feasible plans `(y, z)` of the **two-stage transshipment problem** (Topkis, p. 129): `y i j`
goes from factory `i` to warehouse `j`, and `z j k` from warehouse `j` to customer `k`. -/
def transshipPlans (J : Type*) [Fintype J] (S : I → ℝ) (D : K → ℝ) :
    Set ((I → J → ℝ) × (J → K → ℝ)) :=
  {p | (∀ i, -S i ≤ -∑ j, p.1 i j) ∧ (∀ j, ∑ i, p.1 i j - ∑ k, p.2 j k = 0) ∧
    (∀ k, D k ≤ ∑ j, p.2 j k) ∧ (∀ i j, 0 ≤ p.1 i j) ∧ ∀ j k, 0 ≤ p.2 j k}

/-- The cost of a plan (Topkis, p. 129). -/
def transshipPlanCost (a : I → J → ℝ) (b : J → K → ℝ) (p : (I → J → ℝ) × (J → K → ℝ)) : ℝ :=
  ∑ i, ∑ j, a i j * p.1 i j + ∑ j, ∑ k, b j k * p.2 j k

/-- The optimal cost of the two-stage transshipment problem. -/
noncomputable def transshipCost (a : I → J → ℝ) (b : J → K → ℝ) (S : I → ℝ) (D : K → ℝ) : ℝ :=
  sInf (transshipPlanCost a b '' transshipPlans J S D)

/-- The optimal cost with value `⊤` if the demands cannot be met. -/
noncomputable def transshipCostE (a : I → J → ℝ) (b : J → K → ℝ) (S : I → ℝ) (D : K → ℝ) :
    EReal :=
  sInf ((fun p => (transshipPlanCost a b p : EReal)) '' transshipPlans J S D)

omit [Fintype I] [Fintype J] [Fintype K] in
/-- The cost of the cheapest path from factory `i` to customer `k` (Topkis, p. 129). -/
noncomputable def viaCost (a : I → J → ℝ) (b : J → K → ℝ) (i : I) (k : K) : ℝ :=
  ⨅ j, (a i j + b j k)

omit [Fintype I] [Fintype J] [Fintype K] in
/-- `viaCost` is the minimum over the warehouses. -/
theorem pathCost_spec [Finite J] [Nonempty J] (a : I → J → ℝ) (b : J → K → ℝ) (i : I) (k : K) :
    (∃ j, a i j + b j k = viaCost a b i k) ∧ ∀ j, viaCost a b i k ≤ a i j + b j k :=
  ⟨exists_eq_ciInf_of_finite, fun j => ciInf_le (Set.finite_range _).bddBelow j⟩

/-- **Decomposition into paths**: a feasible plan is a sum of flows `t i j k` along the paths from
factory `i` through warehouse `j` to customer `k`. -/
theorem transship_paths {S : I → ℝ} {D : K → ℝ} {p : (I → J → ℝ) × (J → K → ℝ)}
    (hp : p ∈ transshipPlans J S D) :
    ∃ t : I → J → K → ℝ, (∀ i j k, 0 ≤ t i j k) ∧ (∀ i j, ∑ k, t i j k = p.1 i j) ∧
      (∀ j k, ∑ i, t i j k = p.2 j k) ∧
      ∀ i j k, 0 < p.1 i j → 0 < p.2 j k → 0 < t i j k := by
  obtain ⟨-, h2, -, h4, h5⟩ := hp
  have hf : ∀ j, ∑ i, p.1 i j = ∑ k, p.2 j k := fun j => sub_eq_zero.1 (h2 j)
  have hf0 : ∀ j, 0 ≤ ∑ k, p.2 j k := fun j => Finset.sum_nonneg fun k _ => h5 j k
  refine ⟨fun i j k => p.1 i j * p.2 j k / ∑ k, p.2 j k,
    fun i j k => div_nonneg (mul_nonneg (h4 i j) (h5 j k)) (hf0 j), fun i j => ?_, fun j k => ?_,
    fun i j k h1 h3 => ?_⟩
  · rw [← Finset.sum_div, ← Finset.mul_sum]
    rcases (hf0 j).eq_or_lt with h0 | h0
    · have h1 : p.1 i j = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h4 i j).1
        ((hf j).trans h0.symm) i (Finset.mem_univ i)
      simp [h1]
    · exact mul_div_cancel_right₀ _ h0.ne'
  · rw [← Finset.sum_div, ← Finset.sum_mul, hf]
    rcases (hf0 j).eq_or_lt with h0 | h0
    · have h1 : p.2 j k = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => h5 j k).1
        h0.symm k (Finset.mem_univ k)
      simp [h1]
    · exact mul_div_cancel_left₀ _ h0.ne'
  · exact div_pos (mul_pos h1 h3) (h3.trans_le (Finset.single_le_sum
      (f := fun k => p.2 j k) (fun k _ => h5 j k) (Finset.mem_univ k)))

/-- The cost of a plan is the cost of its flows along paths. -/
theorem transshipPlanCost_paths (a : I → J → ℝ) (b : J → K → ℝ) {p : (I → J → ℝ) × (J → K → ℝ)}
    {t : I → J → K → ℝ} (h1 : ∀ i j, ∑ k, t i j k = p.1 i j)
    (h2 : ∀ j k, ∑ i, t i j k = p.2 j k) :
    transshipPlanCost a b p = ∑ i, ∑ k, ∑ j, (a i j + b j k) * t i j k := by
  have e1 : ∑ i, ∑ j, a i j * p.1 i j = ∑ i, ∑ k, ∑ j, a i j * t i j k := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [← h1, Finset.mul_sum]
  have e2 : ∑ j, ∑ k, b j k * p.2 j k = ∑ i, ∑ k, ∑ j, b j k * t i j k := by
    have e3 : ∀ j k, b j k * p.2 j k = ∑ i, b j k * t i j k := fun j k => by
      rw [← h2, Finset.mul_sum]
    simp only [e3]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := I))]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [transshipPlanCost, e1, e2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The flows along paths give a feasible shipment from factories to customers. -/
theorem transship_paths_shipment {S : I → ℝ} {D : K → ℝ} {p : (I → J → ℝ) × (J → K → ℝ)}
    (hp : p ∈ transshipPlans J S D) {t : I → J → K → ℝ} (h0 : ∀ i j k, 0 ≤ t i j k)
    (h1 : ∀ i j, ∑ k, t i j k = p.1 i j) (h2 : ∀ j k, ∑ i, t i j k = p.2 j k) :
    (fun i k => ∑ j, t i j k) ∈ transportShipments S D := by
  refine ⟨fun i => ?_, fun k => ?_, fun i k => Finset.sum_nonneg fun j _ => h0 i j k⟩
  · rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => h1 i j]
    exact hp.1 i
  · rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => h2 j k]
    exact hp.2.2.1 k

/-- Each plan is matched by a shipment that costs no more at the unit costs of cheapest paths. -/
theorem transship_to_shipment (a : I → J → ℝ) (b : J → K → ℝ) {S : I → ℝ} {D : K → ℝ}
    {p : (I → J → ℝ) × (J → K → ℝ)} (hp : p ∈ transshipPlans J S D) :
    ∃ x ∈ transportShipments S D, shippingCost (viaCost a b) x ≤ transshipPlanCost a b p := by
  obtain ⟨t, h0, h1, h2, -⟩ := transship_paths hp
  refine ⟨_, transship_paths_shipment hp h0 h1 h2, ?_⟩
  rw [transshipPlanCost_paths a b h1 h2, shippingCost]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (h0 i j k)
  have : Nonempty J := ⟨j⟩
  exact (pathCost_spec a b i k).2 j

/-- Each shipment is carried out by a plan that uses cheapest paths only, at the same cost. -/
theorem shipment_to_transship [Nonempty J] (a : I → J → ℝ) (b : J → K → ℝ) {S : I → ℝ}
    {D : K → ℝ} {x : I → K → ℝ} (hx : x ∈ transportShipments S D) :
    ∃ p ∈ transshipPlans J S D, transshipPlanCost a b p = shippingCost (viaCost a b) x := by
  classical
  choose m hm using fun i k => (pathCost_spec a b i k).1
  obtain ⟨h1, h2, h3⟩ := hx
  have hp : ((fun i j => ∑ k, if m i k = j then x i k else 0,
      fun j k => ∑ i, if m i k = j then x i k else 0) : (I → J → ℝ) × (J → K → ℝ)) ∈
        transshipPlans J S D := by
    refine ⟨fun i => ?_, fun j => ?_, fun k => ?_, fun i j => ?_, fun j k => ?_⟩
    · rw [Finset.sum_comm]
      simpa using h1 i
    · rw [Finset.sum_comm, sub_self]
    · rw [Finset.sum_comm]
      simpa using h2 k
    · exact Finset.sum_nonneg fun k _ => by split_ifs <;> simp [h3 i k]
    · exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp [h3 i k]
  refine ⟨_, hp, ?_⟩
  rw [transshipPlanCost_paths a b (t := fun i j k => if m i k = j then x i k else 0)
    (fun _ _ => rfl) fun _ _ => rfl, shippingCost]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (m i k)]
  · simp [hm]
  · intro j _ hj
    simp [hj.symm]
  · simp

/-- **The two-stage transshipment problem is a transportation problem** (Topkis, pp. 129-130) when
the nonempty set of warehouses is fixed: one is feasible exactly when the other is, and the optimal
costs agree, for the unit costs `min_j (a i j + b j k)`. -/
theorem claim_3_4_transshipment_equivalence [Nonempty J] (a : I → J → ℝ) (b : J → K → ℝ)
    (S : I → ℝ) (D : K → ℝ) :
    ((transshipPlans J S D).Nonempty ↔ (transportShipments S D).Nonempty) ∧
      transshipCost a b S D = transportCost (viaCost a b) S D ∧
      transshipCostE a b S D = transportCostE (viaCost a b) S D := by
  have h0 : (transshipPlans J S D).Nonempty ↔ (transportShipments S D).Nonempty :=
    ⟨fun ⟨_, hp⟩ => (transship_to_shipment a b hp).imp fun _ h => h.1,
      fun ⟨_, hx⟩ => (shipment_to_transship a b hx).imp fun _ h => h.1⟩
  refine ⟨h0, ?_⟩
  by_cases h : (transportShipments S D).Nonempty
  · have h' := h
    rw [transportShipments_eq] at h'
    obtain ⟨x, hx, hmin, hval⟩ := genTransport_optimal_exists (viaCost a b) _ h'
    rw [← transportShipments_eq] at hx hmin
    obtain ⟨p, hp, hpx⟩ := shipment_to_transship a b hx
    have hlow : ∀ q ∈ transshipPlans J S D,
        shippingCost (viaCost a b) x ≤ transshipPlanCost a b q := fun q hq => by
      obtain ⟨x', hx', hle⟩ := transship_to_shipment a b hq
      exact (hmin x' hx').trans hle
    constructor
    · rw [transportCost_eq, hval]
      exact IsLeast.csInf_eq ⟨⟨p, hp, hpx⟩, by rintro _ ⟨q, hq, rfl⟩; exact hlow q hq⟩
    · rw [transportCostE_eq, genCostE_eq_coe _ _ h', hval]
      refine IsLeast.csInf_eq ⟨⟨p, hp, congrArg _ hpx⟩, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact EReal.coe_le_coe_iff.2 (hlow q hq)
  · have e1 := Set.not_nonempty_iff_eq_empty.1 h
    have e2 := Set.not_nonempty_iff_eq_empty.1 (h0.not.2 h)
    simp only [transshipCost, transportCost, transshipCostE, transportCostE, e1, e2,
      Set.image_empty, and_self]

/-- **Cheapest paths** (Topkis, p. 130): in an optimal plan, if warehouse `j` receives something
from factory `i` and sends something to customer `k`, then `j` minimizes `a i j + b j k` over the
warehouses. -/
theorem claim_3_4_transshipment_cheapest (a : I → J → ℝ) (b : J → K → ℝ) {S : I → ℝ} {D : K → ℝ}
    {p : (I → J → ℝ) × (J → K → ℝ)} (hp : p ∈ transshipPlans J S D)
    (hopt : ∀ q ∈ transshipPlans J S D, transshipPlanCost a b p ≤ transshipPlanCost a b q)
    {i : I} {j : J} {k : K} (hy : 0 < p.1 i j) (hz : 0 < p.2 j k) (j' : J) :
    a i j + b j k ≤ a i j' + b j' k := by
  have : Nonempty J := ⟨j⟩
  obtain ⟨t, h0, h1, h2, h3⟩ := transship_paths hp
  obtain ⟨q, hq, hqx⟩ := shipment_to_transship a b (transship_paths_shipment hp h0 h1 h2)
  have hle := hopt q hq
  have hnn : ∀ i k j, 0 ≤ (a i j + b j k - viaCost a b i k) * t i j k := fun i k j =>
    mul_nonneg (sub_nonneg.2 ((pathCost_spec a b i k).2 j)) (h0 i j k)
  have hsum : ∑ i, ∑ k, ∑ j, (a i j + b j k - viaCost a b i k) * t i j k ≤ 0 := by
    have e : ∑ i, ∑ k, ∑ j, (a i j + b j k - viaCost a b i k) * t i j k =
        transshipPlanCost a b p - transshipPlanCost a b q := by
      rw [hqx, transshipPlanCost_paths a b h1 h2, shippingCost, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  have h4 : (a i j + b j k - viaCost a b i k) * t i j k ≤ 0 :=
    ((Finset.single_le_sum (f := fun j => (a i j + b j k - viaCost a b i k) * t i j k)
      (fun j _ => hnn i k j) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (f := fun k => ∑ j, (a i j + b j k - viaCost a b i k) * t i j k)
        (fun k _ => Finset.sum_nonneg fun j _ => hnn i k j) (Finset.mem_univ k)).trans
        (Finset.single_le_sum
          (f := fun i => ∑ k, ∑ j, (a i j + b j k - viaCost a b i k) * t i j k)
          (fun i _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => hnn i k j)
          (Finset.mem_univ i)))).trans hsum
  have h5 := h3 i j k hy hz
  have h6 : a i j + b j k - viaCost a b i k ≤ 0 := by
    by_contra hcon
    exact absurd h4 (not_le.2 (mul_pos (not_le.1 hcon) h5))
  linarith [(pathCost_spec a b i k).2 j']

/-- **Theorem 3.4.1(a) for the two-stage transshipment problem** (Topkis, p. 130), with capacities
and demands as parameters and a fixed nonempty set of warehouses: the optimal cost, `⊤` for
infeasible problems, satisfies the supermodularity inequality in `(-S, D)`. -/
theorem claim_3_4_transshipment_a [Nonempty J] (a : I → J → ℝ) (b : J → K → ℝ)
    (t t' : (I → ℝ) × (K → ℝ)) :
    transshipCostE a b (-t.1) t.2 + transshipCostE a b (-t'.1) t'.2 ≤
      transshipCostE a b (-(t ⊔ t').1) (t ⊔ t').2 +
        transshipCostE a b (-(t ⊓ t').1) (t ⊓ t').2 := by
  simp only [(claim_3_4_transshipment_equivalence a b _ _).2.2]
  exact theorem_3_4_1_a_ereal _ t t'

/-- The same inequality for the real optimal cost, when the join of the parameters is feasible. -/
theorem claim_3_4_transshipment_a_real [Nonempty J] (a : I → J → ℝ) (b : J → K → ℝ)
    {t t' : (I → ℝ) × (K → ℝ)} (ht : t ∈ transportParams I K) (ht' : t' ∈ transportParams I K)
    (h : t ⊔ t' ∈ transportParams I K) :
    transshipCost a b (-t.1) t.2 + transshipCost a b (-t'.1) t'.2 ≤
      transshipCost a b (-(t ⊔ t').1) (t ⊔ t').2 +
        transshipCost a b (-(t ⊓ t').1) (t ⊓ t').2 := by
  simp only [(claim_3_4_transshipment_equivalence a b _ _).2.1]
  exact (theorem_3_4_1_a _ ht ht' h).2

/-! ### Sets of factories, warehouses and customers -/

omit [Fintype I] [Fintype J] [Fintype K] in
/-- The optimal cost of the two-stage transshipment problem with the factories in `A`, the
warehouses in `C` and the customers in `B`. -/
noncomputable def transshipSetCost (a : I → J → ℝ) (b : J → K → ℝ) (S : I → ℝ) (D : K → ℝ)
    (A : Finset I) (C : Finset J) (B : Finset K) : ℝ :=
  transshipCost (subCosts A C a) (subCosts C B b) (subVec A S) (subVec B D)

omit [Fintype I] [Fintype J] [Fintype K] in
/-- With a fixed nonempty set `C` of warehouses, the optimal cost is that of the transportation
problem with the costs of the cheapest paths through `C`. -/
theorem transshipSetCost_eq_transport (a : I → J → ℝ) (b : J → K → ℝ) (S : I → ℝ) (D : K → ℝ)
    {C : Finset J} (hC : C.Nonempty) (A : Finset I) (B : Finset K) :
    transshipSetCost a b S D A C B =
      transportSetCost (viaCost (fun i (j : C) => a i j) fun (j : C) k => b j k) S D A B := by
  have : Nonempty C := hC.to_subtype
  exact (claim_3_4_transshipment_equivalence _ _ _ _).2.1

omit [Fintype I] [Fintype J] [Fintype K] in
/-- **Factories and customers in the transshipment problem** (Topkis, p. 130): with a fixed nonempty
set `C` of warehouses, any two factories are substitutes, any two customers are substitutes, and any
factory and any customer are complements. -/
theorem claim_3_4_transshipment_substitutes [DecidableEq I] [DecidableEq K] (a : I → J → ℝ)
    (b : J → K → ℝ) {S : I → ℝ} (hS : ∀ i, 0 ≤ S i) {D : K → ℝ} (hD : ∀ k, 0 ≤ D k) {C : Finset J}
    (hC : C.Nonempty) (A : Finset I) (B : Finset K) :
    (∀ i j, i ≠ j → i ∉ A → j ∉ A → ∑ k ∈ B, D k ≤ ∑ i ∈ A, S i →
      transshipSetCost a b S D (insert i A) C B + transshipSetCost a b S D (insert j A) C B ≤
        transshipSetCost a b S D A C B +
          transshipSetCost a b S D (insert i (insert j A)) C B) ∧
    (∀ k l, k ≠ l → k ∉ B → l ∉ B → ∑ k ∈ insert k (insert l B), D k ≤ ∑ i ∈ A, S i →
      transshipSetCost a b S D A C (insert k B) + transshipSetCost a b S D A C (insert l B) ≤
        transshipSetCost a b S D A C B +
          transshipSetCost a b S D A C (insert k (insert l B))) ∧
    ∀ i k, i ∉ A → k ∉ B → ∑ k ∈ insert k B, D k ≤ ∑ i ∈ A, S i →
      transshipSetCost a b S D A C B + transshipSetCost a b S D (insert i A) C (insert k B) ≤
        transshipSetCost a b S D (insert i A) C B +
          transshipSetCost a b S D A C (insert k B) := by
  simp only [transshipSetCost_eq_transport a b S D hC]
  exact claim_3_4_substitutes_complements_sets _ hS hD A B

/-! ### The dual of the transshipment problem -/

omit [Fintype I] [Fintype J] [Fintype K] in
/-- The feasible solutions `(w, u, v)` of the dual of the two-stage transshipment problem; the
variable `u j` of the balance equation of warehouse `j` has no sign restriction. -/
def transshipDualFeasible (a : I → J → ℝ) (b : J → K → ℝ) :
    Set ((I → ℝ) × (J → ℝ) × (K → ℝ)) :=
  {p | (∀ i j, p.2.1 j - p.1 i ≤ a i j) ∧ (∀ j k, p.2.2 k - p.2.1 j ≤ b j k) ∧
    (∀ i, 0 ≤ p.1 i) ∧ ∀ k, 0 ≤ p.2.2 k}

omit [Fintype I] [Fintype J] [Fintype K] in
/-- The feasible solutions `(w, u, v, s)` of the dual when the flow through each warehouse has an
upper bound; `s j` belongs to the bound for warehouse `j` (Topkis, p. 130). -/
def transshipBoundedDualFeasible (a : I → J → ℝ) (b : J → K → ℝ) :
    Set ((I → ℝ) × (J → ℝ) × (K → ℝ) × (J → ℝ)) :=
  {p | (∀ i j, p.2.1 j - p.1 i - p.2.2.2 j ≤ a i j) ∧ (∀ j k, p.2.2.1 k - p.2.1 j ≤ b j k) ∧
    (∀ i, 0 ≤ p.1 i) ∧ (∀ k, 0 ≤ p.2.2.1 k) ∧ ∀ j, 0 ≤ p.2.2.2 j}

/-- **Weak duality** for the transshipment problem in which at most `U j` goes through warehouse
`j`: this identifies `transshipBoundedDualFeasible` as the feasible set of its dual. -/
theorem transship_bounded_weak_duality {a : I → J → ℝ} {b : J → K → ℝ} {S : I → ℝ} {D : K → ℝ}
    {U : J → ℝ} {p : (I → J → ℝ) × (J → K → ℝ)} (hp : p ∈ transshipPlans J S D)
    (hU : ∀ j, ∑ i, p.1 i j ≤ U j) {q : (I → ℝ) × (J → ℝ) × (K → ℝ) × (J → ℝ)}
    (hq : q ∈ transshipBoundedDualFeasible a b) :
    -∑ i, S i * q.1 i - ∑ j, U j * q.2.2.2 j + ∑ k, D k * q.2.2.1 k ≤
      transshipPlanCost a b p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  obtain ⟨q1, q2, q3, q4, q5⟩ := hq
  have a1 : ∑ i, ∑ j, (q.2.1 j - q.1 i - q.2.2.2 j) * p.1 i j ≤ ∑ i, ∑ j, a i j * p.1 i j :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (q1 i j) (h4 i j)
  have a2 : ∑ j, ∑ k, (q.2.2.1 k - q.2.1 j) * p.2 j k ≤ ∑ j, ∑ k, b j k * p.2 j k :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (q2 i j) (h5 i j)
  have b1 : ∑ i, ∑ j, q.1 i * p.1 i j ≤ ∑ i, S i * q.1 i := Finset.sum_le_sum fun i _ => by
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (neg_le_neg_iff.1 (h1 i)) (q3 i)
  have b2 : ∑ i, ∑ j, q.2.2.2 j * p.1 i j ≤ ∑ j, U j * q.2.2.2 j := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (hU j) (q5 j)
  have b3 : ∑ k, D k * q.2.2.1 k ≤ ∑ j, ∑ k, q.2.2.1 k * p.2 j k := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.mul_sum, mul_comm (q.2.2.1 k)]
    exact mul_le_mul_of_nonneg_right (h3 k) (q4 k)
  have b4 : ∑ i, ∑ j, q.2.1 j * p.1 i j = ∑ j, ∑ k, q.2.1 j * p.2 j k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, sub_eq_zero.1 (h2 j)]
  simp only [sub_mul, Finset.sum_sub_distrib] at a1 a2
  rw [transshipPlanCost]
  linarith

/-- **Weak duality** for the two-stage transshipment problem. -/
theorem transship_weak_duality {a : I → J → ℝ} {b : J → K → ℝ} {S : I → ℝ} {D : K → ℝ}
    {p : (I → J → ℝ) × (J → K → ℝ)} (hp : p ∈ transshipPlans J S D)
    {q : (I → ℝ) × (J → ℝ) × (K → ℝ)} (hq : q ∈ transshipDualFeasible a b) :
    -∑ i, S i * q.1 i + ∑ k, D k * q.2.2 k ≤ transshipPlanCost a b p := by
  have h := transship_bounded_weak_duality hp (U := fun j => ∑ i, p.1 i j) (fun _ => le_rfl)
    (q := (q.1, q.2.1, q.2.2, 0))
    ⟨fun i j => by simpa using hq.1 i j, hq.2.1, hq.2.2.1, hq.2.2.2, fun _ => le_rfl⟩
  simpa using h

/-- A bound on a difference of two variables is preserved by joins and by meets. -/
theorem sub_le_sup_inf {x x' y y' r : ℝ} (h : x - y ≤ r) (h' : x' - y' ≤ r) :
    (x ⊔ x') - (y ⊔ y') ≤ r ∧ (x ⊓ x') - (y ⊓ y') ≤ r := by
  constructor
  · rcases le_total x x' with hx | hx
    · rw [sup_eq_right.2 hx]
      linarith [le_sup_right (a := y) (b := y')]
    · rw [sup_eq_left.2 hx]
      linarith [le_sup_left (a := y) (b := y')]
  · rcases le_total y y' with hy | hy
    · rw [inf_eq_left.2 hy]
      linarith [inf_le_left (a := x) (b := x')]
    · rw [inf_eq_right.2 hy]
      linarith [inf_le_right (a := x) (b := x')]

omit [Fintype I] [Fintype J] [Fintype K] in
/-- Without bounds on the flows through the warehouses, the feasible set of the dual of the
two-stage transshipment problem is a sublattice (compare Topkis, p. 130). -/
theorem claim_3_4_transship_dual_sublattice (a : I → J → ℝ) (b : J → K → ℝ) :
    IsSublattice (transshipDualFeasible a b) :=
  ⟨fun _ hp _ hq => ⟨fun i j => (sub_le_sup_inf (hp.1 i j) (hq.1 i j)).1,
      fun j k => (sub_le_sup_inf (hp.2.1 j k) (hq.2.1 j k)).1,
      fun i => le_sup_of_le_left (hp.2.2.1 i), fun k => le_sup_of_le_left (hp.2.2.2 k)⟩,
    fun _ hp _ hq => ⟨fun i j => (sub_le_sup_inf (hp.1 i j) (hq.1 i j)).2,
      fun j k => (sub_le_sup_inf (hp.2.1 j k) (hq.2.1 j k)).2,
      fun i => le_inf (hp.2.2.1 i) (hq.2.2.1 i), fun k => le_inf (hp.2.2.2 k) (hq.2.2.2 k)⟩⟩

omit [Fintype I] [Fintype J] [Fintype K] in
/-- **Upper bounds on the flows through the warehouses** (Topkis, p. 130): with them, the feasible
set of the dual is never a sublattice when there is a factory and a warehouse, because the
constraints for the flows from factories to warehouses have three variables. -/
theorem claim_3_4_bounded_dual_not_sublattice [Finite I] [Finite J] [Finite K] [Nonempty I]
    [Nonempty J] (a : I → J → ℝ) (b : J → K → ℝ) :
    ¬ IsSublattice (transshipBoundedDualFeasible a b) := by
  intro h
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨j₀⟩ := ‹Nonempty J›
  obtain ⟨M, hM⟩ := (Set.finite_range fun q : I × J => |a q.1 q.2|).bddAbove
  obtain ⟨N, hN⟩ := (Set.finite_range fun q : J × K => |b q.1 q.2|).bddAbove
  have ha : ∀ i j, |a i j| ≤ M := fun i j => hM ⟨(i, j), rfl⟩
  have hb : ∀ j k, |b j k| ≤ |N| := fun j k => (hN ⟨(j, k), rfl⟩).trans (le_abs_self N)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (ha i₀ j₀)
  have hN0 := abs_nonneg N
  have hm := h.infClosed
    (a := (fun _ => 2 * M + |N| + 1, fun _ => M + |N| + 1, fun _ => 0, fun _ => 0))
    ⟨fun i j => by simp only; linarith [neg_abs_le (a i j), ha i j],
      fun j k => by simp only; linarith [neg_abs_le (b j k), hb j k],
      fun i => by simp only; linarith, fun k => le_rfl, fun j => le_rfl⟩
    (b := (fun _ => 0, fun _ => M + |N| + 1, fun _ => 0, fun _ => 2 * M + |N| + 1))
    ⟨fun i j => by simp only; linarith [neg_abs_le (a i j), ha i j],
      fun j k => by simp only; linarith [neg_abs_le (b j k), hb j k],
      fun i => le_rfl, fun k => le_rfl, fun j => by simp only; linarith⟩
  have h1 : (M + |N| + 1) ⊓ (M + |N| + 1) - (2 * M + |N| + 1) ⊓ 0 - 0 ⊓ (2 * M + |N| + 1) ≤
      a i₀ j₀ := hm.1 i₀ j₀
  rw [inf_idem, inf_eq_right.2 (by linarith), inf_eq_left.2 (by linarith)] at h1
  linarith [le_abs_self (a i₀ j₀), ha i₀ j₀]

end Topkis.NetworksPlanning

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Minimum cost paths in an acyclic network

Topkis, *Supermodularity and Complementarity*, Section 3.5.1, pp. 132-134.

* `IsPath`, `pathCost`: directed paths, as lists of nodes, and their costs, for any set of nodes.
* `acyclicEdge n`: the acyclic network of the book, with nodes `1, ..., n` and an edge from `i`
  to `j` exactly when `i < j`. `minPathCost c n i` is the infimum of the costs of the paths from
  node `1` to node `i`; `claim_3_5_minPathCost` shows that it is attained.
* `PathRecursion c n f`: the dynamic programming recursion (3.5.1). It has the unique solution
  `minPathCost c n` (`claim_3_5_recursion`, `claim_3_5_recursion_unique`), so the theorems below
  are stated for any `f` with `PathRecursion c n f`.
* `optimalPredecessors c f i`: the set `J(i)`.
* `theorem_3_5_1_a` to `theorem_3_5_1_d`: Theorem 3.5.1.
-/

namespace Topkis.NetworksPlanning

open Topkis.Lattices Topkis.SupermodularFunctions

/-! ### Directed networks -/

/-- A **path** from node `a` to node `b` in the network with edge relation `E` (Topkis, p. 132): a
finite sequence of nodes from `a` to `b` in which consecutive nodes are joined by edges. -/
def IsPath {V : Type*} (E : V → V → Prop) (a b : V) (l : List V) : Prop :=
  l.IsChain E ∧ l.head? = some a ∧ l.getLast? = some b

/-- The **cost of a path** (Topkis, p. 132): the sum of the costs of its edges. -/
def pathCost {V : Type*} (c : V → V → ℝ) : List V → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: l => c a b + pathCost c (b :: l)

/-- Adding a last node to a path adds the cost of the last edge. -/
theorem pathCost_concat {V : Type*} (c : V → V → ℝ) {k : V} (i : V) :
    ∀ {l : List V}, l.getLast? = some k → pathCost c (l ++ [i]) = pathCost c l + c k i
  | [], h => by simp at h
  | [a], h => by
    have h1 : a = k := by simpa using h
    subst h1
    simp [pathCost]
  | a :: b :: l, h => by
    have h1 := pathCost_concat c i (l := b :: l) (by simpa using h)
    simp only [List.cons_append] at h1 ⊢
    simp only [pathCost, h1]
    ring

/-- A path followed by an edge is a path. -/
theorem IsPath.concat {V : Type*} {E : V → V → Prop} {a k i : V} {l : List V}
    (h : IsPath E a k l) (hE : E k i) : IsPath E a i (l ++ [i]) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨List.isChain_append.2 ⟨h1, List.isChain_singleton _, ?_⟩, ?_, by simp⟩
  · intro x hx y hy
    have hx' : k = x := by simpa [h3] using hx
    have hy' : i = y := by simpa using hy
    exact hx' ▸ hy' ▸ hE
  · cases l with
    | nil => simp at h2
    | cons b l => simpa using h2

/-- A path is a single node or a path followed by an edge. -/
theorem IsPath.eq_or_concat {V : Type*} {E : V → V → Prop} {a i : V} {l : List V}
    (h : IsPath E a i l) :
    (l = [a] ∧ a = i) ∨ ∃ l' k, l = l' ++ [i] ∧ IsPath E a k l' ∧ E k i := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases List.eq_nil_or_concat l with rfl | ⟨l', b, rfl⟩
  · simp at h2
  rw [List.concat_eq_append] at *
  have hb : b = i := by simpa using h3
  subst hb
  cases l' with
  | nil =>
    have : b = a := by simpa using h2
    subst this
    exact Or.inl ⟨rfl, rfl⟩
  | cons d l =>
    obtain ⟨k, hk⟩ : ∃ k, (d :: l).getLast? = some k :=
      ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil d l)⟩
    obtain ⟨h4, -, h5⟩ := List.isChain_append.1 h1
    exact Or.inr ⟨d :: l, k, rfl, ⟨h4, by simpa using h2, hk⟩, h5 k (by simp [hk]) b (by simp)⟩

/-! ### The acyclic network -/

/-- The edges of the **acyclic network** with nodes `1, ..., n` (Topkis, p. 132). -/
def acyclicEdge (n i j : ℕ) : Prop := 1 ≤ i ∧ i < j ∧ j ≤ n

/-- The set of edges of the acyclic network, as a set of ordered pairs. -/
def acyclicEdges (n : ℕ) : Set (ℕ × ℕ) := {p | 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n}

/-- The set of edges of the acyclic network is a sublattice (Topkis, p. 132). The corresponding
subset of the plane is treated in Example 2.2.7(d). -/
theorem claim_3_5_edges_sublattice (n : ℕ) : IsSublattice (acyclicEdges n) := by
  constructor
  · rintro ⟨i, j⟩ ⟨h1, h2, h3⟩ ⟨k, l⟩ ⟨h4, h5, h6⟩
    simp only [acyclicEdges, Set.mem_ofPred_eq, Prod.mk_sup_mk] at *
    omega
  · rintro ⟨i, j⟩ ⟨h1, h2, h3⟩ ⟨k, l⟩ ⟨h4, h5, h6⟩
    simp only [acyclicEdges, Set.mem_ofPred_eq, Prod.mk_inf_mk] at *
    omega

/-- The paths from node `1` to node `i` in the acyclic network. -/
def pathsTo (n i : ℕ) : Set (List ℕ) := {l | IsPath (acyclicEdge n) 1 i l}

/-- The cost of a minimum cost path from node `1` to node `i` (Topkis, p. 132). -/
noncomputable def minPathCost (c : ℕ → ℕ → ℝ) (n i : ℕ) : ℝ := sInf (pathCost c '' pathsTo n i)

/-- `l` is a **minimum cost path** from node `1` to node `i` (Topkis, p. 132). -/
def IsMinPath (c : ℕ → ℕ → ℝ) (n i : ℕ) (l : List ℕ) : Prop :=
  l ∈ pathsTo n i ∧ ∀ l' ∈ pathsTo n i, pathCost c l ≤ pathCost c l'

/-- The dynamic programming **recursion (3.5.1)** (Topkis, p. 132): `f 1 = 0`, and `f i` is the
minimum of `f k + c k i` over `1 ≤ k ≤ i - 1` for `1 < i ≤ n`. -/
def PathRecursion (c : ℕ → ℕ → ℝ) (n : ℕ) (f : ℕ → ℝ) : Prop :=
  f 1 = 0 ∧ ∀ i, 1 < i → i ≤ n → IsLeast ((fun k => f k + c k i) '' Set.Ico 1 i) (f i)

/-- The set `J(i)` of the nodes that are optimal in (3.5.1) given `i` (Topkis, p. 132). -/
def optimalPredecessors (c : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (i : ℕ) : Set ℕ :=
  {k | k ∈ Set.Ico 1 i ∧ ∀ m ∈ Set.Ico 1 i, f k + c k i ≤ f m + c m i}

/-- The end of a path that starts at node `1` is a node, and only the one-node path ends at `1`. -/
theorem path_end {n i : ℕ} {l : List ℕ} (h : l ∈ pathsTo n i) :
    (l = [1] ∧ i = 1) ∨ (1 < i ∧ i ≤ n ∧ ∃ l' k, l = l' ++ [i] ∧ l' ∈ pathsTo n k ∧
      k ∈ Set.Ico 1 i) := by
  rcases h.eq_or_concat with ⟨h1, h2⟩ | ⟨l', k, h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨h1, h2.symm⟩
  · exact Or.inr ⟨by omega, h5, l', k, h1, h2, h3, h4⟩

/-- The one-node path. -/
theorem path_one (n : ℕ) : [1] ∈ pathsTo n 1 := ⟨List.isChain_singleton _, rfl, rfl⟩

/-- A path to `k` followed by the edge from `k` to `i`. -/
theorem path_concat {n i k : ℕ} {l : List ℕ} (h : l ∈ pathsTo n k) (hk : k ∈ Set.Ico 1 i)
    (hi : i ≤ n) : l ++ [i] ∈ pathsTo n i := IsPath.concat h ⟨hk.1, hk.2, hi⟩

/-- The least of finitely many numbers is attained. -/
theorem path_exists_min (F : ℕ → ℝ) {i : ℕ} (hi : 1 < i) :
    ∃ k ∈ Set.Ico 1 i, ∀ m ∈ Set.Ico 1 i, F k ≤ F m := by
  obtain ⟨k, hk, h⟩ := Set.exists_min_image (Set.Ico 1 i) F (Set.finite_Ico 1 i) ⟨1, le_rfl, hi⟩
  exact ⟨k, hk, h⟩

/-- In a solution of (3.5.1) the values are the lengths of the shortest paths. -/
theorem path_isLeast {c : ℕ → ℕ → ℝ} {n : ℕ} {f : ℕ → ℝ} (hf : PathRecursion c n f) {i : ℕ}
    (h1 : 1 ≤ i) (hn : i ≤ n) : IsLeast (pathCost c '' pathsTo n i) (f i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases h1.eq_or_lt with rfl | h1
    · refine ⟨⟨[1], path_one n, by simp [pathCost, hf.1]⟩, ?_⟩
      rintro _ ⟨l, hl, rfl⟩
      rcases path_end hl with ⟨rfl, -⟩ | ⟨h, -⟩
      · simp [pathCost, hf.1]
      · omega
    · obtain ⟨⟨k, hk, hfk⟩, hle⟩ := hf.2 i h1 hn
      dsimp only at hfk
      refine ⟨?_, ?_⟩
      · obtain ⟨l, hl, hc⟩ := (ih k hk.2 hk.1 (by have := hk.2; omega)).1
        exact ⟨l ++ [i], path_concat hl hk hn, by rw [pathCost_concat c i hl.2.2, hc, hfk]⟩
      · rintro _ ⟨l, hl, rfl⟩
        rcases path_end hl with ⟨-, h⟩ | ⟨-, -, l', m, rfl, hl', hm⟩
        · omega
        · rw [pathCost_concat c i hl'.2.2]
          have h2 := (ih m hm.2 hm.1 (by have := hm.2; omega)).2 ⟨l', hl', rfl⟩
          have h3 := hle ⟨m, hm, rfl⟩
          dsimp only at h3
          linarith

/-- A solution of the recursion (3.5.1) is unique on the nodes (Topkis, p. 132: the values are
computed one after the other), and its values are the minimum costs of the paths from node `1`. -/
theorem claim_3_5_recursion_unique {c : ℕ → ℕ → ℝ} {n : ℕ} {f : ℕ → ℝ}
    (hf : PathRecursion c n f) {i : ℕ} (h1 : 1 ≤ i) (hn : i ≤ n) : f i = minPathCost c n i :=
  (path_isLeast hf h1 hn).csInf_eq.symm

/-- The recursion (3.5.1) has a solution. -/
theorem path_exists_recursion (c : ℕ → ℕ → ℝ) (n : ℕ) : ∃ f, PathRecursion c n f := by
  induction n with
  | zero => exact ⟨fun _ => 0, rfl, fun i h1 h2 => by omega⟩
  | succ n ih =>
    obtain ⟨f, hf1, hf⟩ := ih
    rcases Nat.lt_or_ge n 1 with hn | hn
    · exact ⟨f, hf1, fun i h1 h2 => by omega⟩
    obtain ⟨k, hk, hmin⟩ := path_exists_min (fun k => f k + c k (n + 1)) (i := n + 1) (by omega)
    have hne : ∀ m, m ∈ Set.Ico 1 (n + 1) → m ≠ n + 1 := fun m hm => hm.2.ne
    refine ⟨Function.update f (n + 1) (f k + c k (n + 1)), ?_, fun i h1 h2 => ?_⟩
    · rw [Function.update_of_ne (by omega), hf1]
    · rcases Nat.lt_or_ge n i with h3 | h3
      · obtain rfl : i = n + 1 := by omega
        rw [Function.update_self]
        refine ⟨⟨k, hk, by simp only [Function.update_of_ne (hne k hk)]⟩, ?_⟩
        rintro _ ⟨m, hm, rfl⟩
        simp only [Function.update_of_ne (hne m hm)]
        exact hmin m hm
      · rw [Function.update_of_ne (by omega)]
        have h4 := hf i h1 h3
        rwa [Set.image_congr (g := fun k => f k + c k i) fun m hm => by
          rw [Function.update_of_ne (by have := hm.2; omega)]]

/-- **Recursion (3.5.1)** (Topkis, p. 132): the costs of the minimum cost paths from node `1`
satisfy the dynamic programming recursion. -/
theorem claim_3_5_recursion (c : ℕ → ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    PathRecursion c n (minPathCost c n) := by
  obtain ⟨f, hf⟩ := path_exists_recursion c n
  have h := fun i h1 hi => claim_3_5_recursion_unique hf (i := i) h1 hi
  refine ⟨(h 1 le_rfl hn).symm.trans hf.1, fun i h1 hi => ?_⟩
  have h2 := hf.2 i h1 hi
  rw [← h i h1.le hi]
  rwa [Set.image_congr (g := fun k => f k + c k i) fun m hm => by
    rw [← h m hm.1 (by have := hm.2; omega)]]

/-- For each node there is a minimum cost path from node `1`, with cost `minPathCost c n i`. -/
theorem claim_3_5_minPathCost (c : ℕ → ℕ → ℝ) {n i : ℕ} (h1 : 1 ≤ i) (hn : i ≤ n) :
    IsLeast (pathCost c '' pathsTo n i) (minPathCost c n i) :=
  path_isLeast (claim_3_5_recursion c (h1.trans hn)) h1 hn

/-- A path is a minimum cost path exactly when its cost is the value of the recursion. -/
theorem isMinPath_iff {c : ℕ → ℕ → ℝ} {n : ℕ} {f : ℕ → ℝ} (hf : PathRecursion c n f) {i : ℕ}
    (h1 : 1 ≤ i) (hn : i ≤ n) {l : List ℕ} :
    IsMinPath c n i l ↔ l ∈ pathsTo n i ∧ pathCost c l = f i := by
  have h := path_isLeast hf h1 hn
  constructor
  · rintro ⟨hl, hmin⟩
    obtain ⟨l', hl', hc⟩ := h.1
    exact ⟨hl, le_antisymm (hc ▸ hmin l' hl') (h.2 ⟨l, hl, rfl⟩)⟩
  · rintro ⟨hl, hc⟩
    exact ⟨hl, fun l' hl' => hc ▸ h.2 ⟨l', hl', rfl⟩⟩

/-- `k` is in `J(i)` exactly when it attains the minimum in (3.5.1). -/
theorem mem_optimalPredecessors_iff {c : ℕ → ℕ → ℝ} {n : ℕ} {f : ℕ → ℝ}
    (hf : PathRecursion c n f) {i k : ℕ} (hn : i ≤ n) :
    k ∈ optimalPredecessors c f i ↔ k ∈ Set.Ico 1 i ∧ f k + c k i = f i := by
  constructor
  · rintro ⟨hk, h⟩
    obtain ⟨⟨m, hm, hfm⟩, hle⟩ := hf.2 i (hk.1.trans_lt hk.2) hn
    exact ⟨hk, le_antisymm (hfm ▸ h m hm) (hle ⟨k, hk, rfl⟩)⟩
  · rintro ⟨hk, h⟩
    exact ⟨hk, fun m hm => h ▸ (hf.2 i (hk.1.trans_lt hk.2) hn).2 ⟨m, hm, rfl⟩⟩

/-- `J(i)` is nonempty for `i ≥ 2`. -/
theorem optimalPredecessors_nonempty (c : ℕ → ℕ → ℝ) (f : ℕ → ℝ) {i : ℕ} (hi : 1 < i) :
    (optimalPredecessors c f i).Nonempty := path_exists_min (fun k => f k + c k i) hi

/-- **Construction of the minimum cost paths** (Topkis, p. 132): a minimum cost path to a node of
`J(i)` followed by the edge to `i` is a minimum cost path to `i`, and every minimum cost path to a
node `i > 1` arises in this way. -/
theorem claim_3_5_minPath_iff {c : ℕ → ℕ → ℝ} {n : ℕ} {f : ℕ → ℝ} (hf : PathRecursion c n f)
    {i : ℕ} (h1 : 1 < i) (hn : i ≤ n) (l : List ℕ) :
    IsMinPath c n i l ↔ ∃ k ∈ optimalPredecessors c f i, ∃ l', IsMinPath c n k l' ∧
      l = l' ++ [i] := by
  constructor
  · intro h
    obtain ⟨hl, hc⟩ := (isMinPath_iff hf h1.le hn).1 h
    rcases path_end hl with ⟨-, h2⟩ | ⟨-, -, l', k, rfl, hl', hk⟩
    · omega
    have hkn : k ≤ n := by have := hk.2; omega
    rw [pathCost_concat c i hl'.2.2] at hc
    have h2 := (path_isLeast hf hk.1 hkn).2 ⟨l', hl', rfl⟩
    have h3 := (hf.2 i h1 hn).2 ⟨k, hk, rfl⟩
    dsimp only at h3
    exact ⟨k, (mem_optimalPredecessors_iff hf hn).2 ⟨hk, by linarith⟩, l',
      (isMinPath_iff hf hk.1 hkn).2 ⟨hl', by linarith⟩, rfl⟩
  · rintro ⟨k, hk, l', hl', rfl⟩
    obtain ⟨hk1, hk2⟩ := (mem_optimalPredecessors_iff hf hn).1 hk
    have hkn : k ≤ n := by have := hk1.2; omega
    obtain ⟨h2, h3⟩ := (isMinPath_iff hf hk1.1 hkn).1 hl'
    exact (isMinPath_iff hf h1.le hn).2 ⟨path_concat h2 hk1 hn, by
      rw [pathCost_concat c i h2.2.2, h3, hk2]⟩

/-- The one-node path is a minimum cost path from node `1` to itself. -/
theorem isMinPath_one (c : ℕ → ℕ → ℝ) (n : ℕ) : IsMinPath c n 1 [1] := by
  refine ⟨path_one n, fun l hl => ?_⟩
  rcases path_end hl with ⟨rfl, -⟩ | ⟨h, -⟩
  · exact le_rfl
  · omega

/-- The path traced backwards from node `i` (Topkis, pp. 132-133): the node before `i` is `j i`,
the node before that is `j (j i)`, and so on until node `1` is reached. -/
def backwardPath (j : ℕ → ℕ) (i : ℕ) : List ℕ :=
  if _h : 1 ≤ j i ∧ j i < i then backwardPath j (j i) ++ [i] else [i]
termination_by i
decreasing_by omega

/-- **Tracing backwards** (Topkis, pp. 132-133): if `j k` is an element of `J(k)` for each node
`k > 1`, then the path traced backwards from node `i` is a minimum cost path from node `1`. -/
theorem claim_3_5_backwardPath {c : ℕ → ℕ → ℝ} {n : ℕ} {f : ℕ → ℝ} (hf : PathRecursion c n f)
    {j : ℕ → ℕ} (hj : ∀ k, 1 < k → k ≤ n → j k ∈ optimalPredecessors c f k) {i : ℕ}
    (h1 : 1 ≤ i) (hn : i ≤ n) : IsMinPath c n i (backwardPath j i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [backwardPath]
    rcases h1.eq_or_lt with rfl | h1
    · split_ifs
      · omega
      · exact isMinPath_one c n
    · have h2 := hj i h1 hn
      have h3 := h2.1.2
      split_ifs with h
      · exact (claim_3_5_minPath_iff hf h1 hn _).2
          ⟨j i, h2, _, ih (j i) h.2 h.1 (by omega), rfl⟩
      · exact absurd h2.1 h

/-! ### Theorem 3.5.1 -/

/-- **Theorem 3.5.1(a)** (Topkis, p. 133): if the edge cost is submodular on the set of edges, then
the set `J(i)` of optimal penultimate nodes is nonempty and increasing in `i` on `{2, ..., n}`. -/
theorem theorem_3_5_1_a {c : ℕ → ℕ → ℝ} {n : ℕ}
    (hc : SubmodularOn (fun p : ℕ × ℕ => c p.1 p.2) (acyclicEdges n)) (f : ℕ → ℝ) :
    (∀ i ∈ Set.Icc 2 n, (optimalPredecessors c f i).Nonempty) ∧
      IncreasingCorrOn (optimalPredecessors c f) (Set.Icc 2 n) := by
  refine ⟨fun i hi => optimalPredecessors_nonempty c f hi.1, ?_⟩
  rintro i hi i' hi' hii k ⟨hk, hkm⟩ k' ⟨hk', hkm'⟩
  rcases le_total k k' with h | h
  · rw [inf_eq_left.2 h, sup_eq_right.2 h]
    exact ⟨⟨hk, hkm⟩, hk', hkm'⟩
  · rw [inf_eq_right.2 h, sup_eq_left.2 h]
    have h1 : k' ∈ Set.Ico 1 i := ⟨hk'.1, h.trans_lt hk.2⟩
    have h2 : k ∈ Set.Ico 1 i' := ⟨hk.1, hk.2.trans_le hii⟩
    have h3 := hc (x := (k, i)) ⟨hk.1, hk.2, hi.2⟩ (y := (k', i')) ⟨hk'.1, hk'.2, hi'.2⟩
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 h, inf_eq_right.2 h,
      sup_eq_right.2 hii, inf_eq_left.2 hii] at h3
    have h4 := hkm k' h1
    have h5 := hkm' k h2
    exact ⟨⟨h1, fun m hm => by linarith [hkm m hm]⟩, h2, fun m hm => by linarith [hkm' m hm]⟩

/-- **Theorem 3.5.1(b)** (Topkis, p. 133): for `i` in `{3, ..., n}` and any `j` in `J(i - 1)`, the
minimum in (3.5.1) may be taken over `j ≤ k ≤ i - 1` only. -/
theorem theorem_3_5_1_b {c : ℕ → ℕ → ℝ} {n : ℕ}
    (hc : SubmodularOn (fun p : ℕ × ℕ => c p.1 p.2) (acyclicEdges n)) {f : ℕ → ℝ}
    (hf : PathRecursion c n f) {i j : ℕ} (hi : i ∈ Set.Icc 3 n)
    (hj : j ∈ optimalPredecessors c f (i - 1)) :
    IsLeast ((fun k => f k + c k i) '' Set.Icc j (i - 1)) (f i) := by
  obtain ⟨hi3, hin⟩ := hi
  obtain ⟨k, hk⟩ := optimalPredecessors_nonempty c f (i := i) (by omega)
  have h1 := ((theorem_3_5_1_a hc f).2 (s := i - 1) ⟨by omega, by omega⟩ (t := i) ⟨by omega, hin⟩
    (by omega) hj hk).2
  obtain ⟨h2, h3⟩ := (mem_optimalPredecessors_iff hf hin).1 h1
  refine ⟨⟨j ⊔ k, ⟨le_sup_left, by have := h2.2; omega⟩, h3⟩, ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  exact (hf.2 i (by omega) hin).2 ⟨m, ⟨hj.1.1.trans hm.1, by have := hm.2; omega⟩, rfl⟩

/-- **Theorem 3.5.1(b)** (Topkis, p. 133), "can replace (3.5.1)": the recursion with the reduced
ranges of minimization determines the same values. -/
theorem theorem_3_5_1_b_replaces {c : ℕ → ℕ → ℝ} {n : ℕ}
    (hc : SubmodularOn (fun p : ℕ × ℕ => c p.1 p.2) (acyclicEdges n)) {f g : ℕ → ℝ}
    (hf : PathRecursion c n f) {j : ℕ → ℕ}
    (hj : ∀ i ∈ Set.Icc 2 n, j i ∈ optimalPredecessors c f i) (hg1 : g 1 = 0)
    (hg2 : g 2 = g 1 + c 1 2)
    (hg : ∀ i ∈ Set.Icc 3 n,
      IsLeast ((fun k => g k + c k i) '' Set.Icc (j (i - 1)) (i - 1)) (g i)) :
    ∀ i ∈ Set.Icc 1 n, g i = f i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rintro ⟨h1, hn⟩
    rcases Nat.lt_or_ge i 3 with h3 | h3
    · obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
      · rw [hg1, hf.1]
      · obtain ⟨⟨k, hk, hfk⟩, -⟩ := hf.2 2 one_lt_two hn
        obtain rfl : k = 1 := by have := hk.1; have := hk.2; omega
        rw [hg2, hg1, ← hf.1]
        exact hfk
    · have h4 := hj (i - 1) ⟨by omega, by omega⟩
      have h5 := hg i ⟨h3, hn⟩
      rw [Set.image_congr (g := fun k => f k + c k i) fun m hm => by
        rw [ih m (by have := hm.2; omega) ⟨h4.1.1.trans hm.1, by have := hm.2; omega⟩]] at h5
      exact h5.unique (theorem_3_5_1_b hc hf ⟨h3, hn⟩ h4)

/-- **Theorem 3.5.1(c)** (Topkis, p. 133): the greatest element of `J(i)` is increasing in `i`. -/
theorem theorem_3_5_1_c_greatest {c : ℕ → ℕ → ℝ} {n : ℕ}
    (hc : SubmodularOn (fun p : ℕ × ℕ => c p.1 p.2) (acyclicEdges n)) (f : ℕ → ℝ) {j : ℕ → ℕ}
    (hj : ∀ i ∈ Set.Icc 2 n, IsGreatest (optimalPredecessors c f i) (j i)) :
    MonotoneOn j (Set.Icc 2 n) := fun i hi i' hi' h =>
  le_sup_left.trans
    ((hj i' hi').2 ((theorem_3_5_1_a hc f).2 hi hi' h (hj i hi).1 (hj i' hi').1).2)

/-- **Theorem 3.5.1(c)** (Topkis, p. 133): the least element of `J(i)` is increasing in `i`. -/
theorem theorem_3_5_1_c_least {c : ℕ → ℕ → ℝ} {n : ℕ}
    (hc : SubmodularOn (fun p : ℕ × ℕ => c p.1 p.2) (acyclicEdges n)) (f : ℕ → ℝ) {j : ℕ → ℕ}
    (hj : ∀ i ∈ Set.Icc 2 n, IsLeast (optimalPredecessors c f i) (j i)) :
    MonotoneOn j (Set.Icc 2 n) := fun i hi i' hi' h =>
  ((hj i hi).2 ((theorem_3_5_1_a hc f).2 hi hi' h (hj i hi).1 (hj i' hi').1).1).trans
    inf_le_right

/-- `J(i)` has a greatest and a least element for `i ≥ 2`. -/
theorem optimalPredecessors_extremes (c : ℕ → ℕ → ℝ) (f : ℕ → ℝ) {i : ℕ} (hi : 1 < i) :
    (∃ k, IsGreatest (optimalPredecessors c f i) k) ∧ ∃ k, IsLeast (optimalPredecessors c f i) k :=
  have hne := optimalPredecessors_nonempty c f hi
  have hfin : (optimalPredecessors c f i).Finite := (Set.finite_Ico 1 i).subset fun _ h => h.1
  ⟨⟨_, hne.csSup_mem hfin, fun _ h => le_csSup hfin.bddAbove h⟩,
    ⟨_, hne.csInf_mem hfin, fun _ h => csInf_le hfin.bddBelow h⟩⟩

/-- If `i - 1` is in `J(i)`, then each later node has an optimal penultimate node that is at least
`i - 1`. This drives the planning horizon results. -/
theorem horizon_exists_predecessor {c : ℕ → ℕ → ℝ} {n : ℕ}
    (hc : SubmodularOn (fun p : ℕ × ℕ => c p.1 p.2) (acyclicEdges n)) (f : ℕ → ℝ) {i i' : ℕ}
    (hi : i - 1 ∈ optimalPredecessors c f i) (hii : i ≤ i') (hn : i' ≤ n) :
    ∃ k ∈ optimalPredecessors c f i', i - 1 ≤ k := by
  have h1 : 1 < i := hi.1.1.trans_lt hi.1.2
  obtain ⟨k, hk⟩ := optimalPredecessors_nonempty c f (h1.trans_le hii)
  exact ⟨_, ((theorem_3_5_1_a hc f).2 ⟨h1, hii.trans hn⟩ ⟨h1.trans_le hii, hn⟩ hii hi hk).2,
    le_sup_left⟩

/-- **Planning horizon** (Topkis, p. 133): if `i - 1` is in `J(i)`, then any minimum cost path to
node `i - 1` is the initial part of a minimum cost path to each node `i' ≥ i`. The initial part
depends only on the costs of the edges between the nodes `1, ..., i`. -/
theorem claim_3_5_planning_horizon {c : ℕ → ℕ → ℝ} {n : ℕ}
    (hc : SubmodularOn (fun p : ℕ × ℕ => c p.1 p.2) (acyclicEdges n)) {f : ℕ → ℝ}
    (hf : PathRecursion c n f) {i : ℕ} (hi : i - 1 ∈ optimalPredecessors c f i) {l : List ℕ}
    (hl : IsMinPath c n (i - 1) l) {i' : ℕ} (hii : i ≤ i') (hn : i' ≤ n) :
    ∃ l', IsMinPath c n i' l' ∧ l <+: l' := by
  have h0 : 1 < i := hi.1.1.trans_lt hi.1.2
  induction i' using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨k, hk, hik⟩ := horizon_exists_predecessor hc f hi hii hn
    have hkm := hk.1.2
    have h : ∃ l', IsMinPath c n k l' ∧ l <+: l' := by
      rcases hik.eq_or_lt with rfl | h2
      · exact ⟨l, hl, List.prefix_rfl⟩
      · exact ih k hkm (by omega) (by omega)
    obtain ⟨l', h1, h2⟩ := h
    exact ⟨l' ++ [m], (claim_3_5_minPath_iff hf (by omega) hn _).2 ⟨k, hk, l', h1, rfl⟩,
      h2.trans (List.prefix_append l' [m])⟩

/-- **Theorem 3.5.1(d)** (Topkis, p. 133): if `i - 1` is in `J(i)` for some node `i`, then for each
`i'` with `i ≤ i' ≤ n` there is a minimum cost path from node `1` to node `i'` that passes through
node `i - 1`. -/
theorem theorem_3_5_1_d {c : ℕ → ℕ → ℝ} {n : ℕ}
    (hc : SubmodularOn (fun p : ℕ × ℕ => c p.1 p.2) (acyclicEdges n)) {f : ℕ → ℝ}
    (hf : PathRecursion c n f) {i : ℕ} (hi : i - 1 ∈ optimalPredecessors c f i) {i' : ℕ}
    (hii : i ≤ i') (hn : i' ≤ n) : ∃ l, IsMinPath c n i' l ∧ i - 1 ∈ l := by
  have h1 : i - 1 ≤ n := by omega
  obtain ⟨l, hl, hc'⟩ := (path_isLeast hf hi.1.1 h1).1
  obtain ⟨l', h2, h3⟩ := claim_3_5_planning_horizon hc hf hi
    ((isMinPath_iff hf hi.1.1 h1).2 ⟨hl, hc'⟩) hii hn
  exact ⟨l', h2, h3.subset (List.mem_of_getLast? hl.2.2)⟩

/-- A concrete cost function for Theorem 3.5.1: `c i j = (j - i)²` is submodular on the edges. -/
theorem network_instance (n : ℕ) :
    SubmodularOn (fun p : ℕ × ℕ => ((p.2 : ℝ) - p.1) ^ 2) (acyclicEdges n) := by
  rintro ⟨i, j⟩ - ⟨k, l⟩ -
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
  rcases le_total i k with h | h <;> rcases le_total j l with h' | h' <;>
    simp only [h, h', sup_of_le_left, sup_of_le_right, inf_of_le_left, inf_of_le_right] <;>
    have h1 : (_ : ℝ) ≤ _ := Nat.cast_le.2 h <;> have h2 : (_ : ℝ) ≤ _ := Nat.cast_le.2 h' <;>
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

end Topkis.NetworksPlanning

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The dynamic economic lot size model: recursion and planning horizons

Topkis, *Supermodularity and Complementarity*, Section 3.5.2, pp. 134-138: Theorem 3.5.2, parts (c),
(d) and (e), and Corollary 3.5.1.

* `lotCost g h d i i'` is the cost `c(i', i'')` of (3.5.2), and `lotValue g h d i` is the minimum
  cost `f(i)` of the problem with the periods `1, ..., i - 1`.
* `gluePlan d y i k` follows the plan `y` before period `i` and produces in period `i` the demand of
  the periods `i, ..., k`. The recursion comes from the cost of such plans.
* `buildPlan d j k` is the production vector that the book constructs from the recursion.
* `lastPeriods g h d k`: the periods that are the last one with positive production in some optimal
  plan of the `k` period problem.
* `claim_3_5_lotCost_submodular`: the text's sufficient conditions for a submodular `lotCost`.
-/

namespace Topkis.NetworksPlanning

open Topkis.Lattices Topkis.SupermodularFunctions

/-! ### Definitions -/

/-- The cost `c(i', i'')` of (3.5.2) (Topkis, p. 135): the total cost in the periods
`i', ..., i'' - 1` when the whole demand of these periods is produced in period `i'` and there is no
inventory at the start of `i'`. -/
def lotCost (g h : ℕ → ℝ → ℝ) (d : ℕ → ℝ) (i i' : ℕ) : ℝ :=
  g i (∑ j ∈ Finset.Ico i i', d j) + ∑ t ∈ Finset.Ico (i + 1) i', g t 0 +
    ∑ t ∈ Finset.Ico i i', h t (∑ j ∈ Finset.Ico (t + 1) i', d j)

/-- The minimum total cost `f(i)` of the problem with `i - 1` periods (Topkis, p. 134). -/
noncomputable def lotValue (g h : ℕ → ℝ → ℝ) (d : ℕ → ℝ) (i : ℕ) : ℝ :=
  sInf (planCost g h d (i - 1) '' feasiblePlans d (i - 1))

/-- The plan that follows `y` before period `i`, produces the demand of the periods `i, ..., k` in
period `i`, and nothing later. -/
def gluePlan (d y : ℕ → ℝ) (i k : ℕ) : ℕ → ℝ :=
  fun t => if t < i then y t else if t = i then ∑ j ∈ Finset.Ico i (k + 1), d j else 0

/-- The production vector for the `k` period problem that is **constructed from the recursion**
(Topkis, p. 135), when `j i` is the chosen element of `J(i)`. -/
def buildPlan (d : ℕ → ℝ) (j : ℕ → ℕ) (k : ℕ) : ℕ → ℝ :=
  if _h : 1 ≤ j (k + 1) ∧ j (k + 1) ≤ k then
    gluePlan d (buildPlan d j (j (k + 1) - 1)) (j (k + 1)) k
  else 0
termination_by k
decreasing_by omega

/-- The periods `i` such that `i` is the last period with positive production in some optimal
production vector of the `k` period problem (Topkis, p. 135). -/
def lastPeriods (g h : ℕ → ℝ → ℝ) (d : ℕ → ℝ) (k : ℕ) : Set ℕ :=
  {i | ∃ x, IsOptimalPlan g h d k x ∧ 0 < x i ∧ ∀ t, i < t → x t = 0}

/-! ### Extending a plan by one lot -/

/-- The inventory of the extended plan before period `i`. -/
theorem inventory_glue_lt (d y : ℕ → ℝ) {i k m : ℕ} (hm : m < i) :
    inventory d (gluePlan d y i k) m = inventory d y m :=
  inventory_congr fun t ht => by
    have : t < i := ht.2.trans_lt hm
    simp only [gluePlan, this, ↓reduceIte]

/-- The inventory of the extended plan from period `i` on: the demand still to come. -/
theorem inventory_glue_ge {d y : ℕ → ℝ} {i k m : ℕ} (hy : inventory d y (i - 1) = 0) (hi : 1 ≤ i)
    (him : i ≤ m) (hmk : m ≤ k) :
    inventory d (gluePlan d y i k) m = ∑ j ∈ Finset.Ico (m + 1) (k + 1), d j := by
  rw [inventory_add d _ (show i - 1 ≤ m by omega), inventory_glue_lt d y (by omega), hy,
    show i - 1 + 1 = i by omega, Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_Ico.2 (by omega)) fun j hj hne => by
      have := Finset.mem_Ico.1 hj
      simp only [gluePlan, show ¬j < i by omega, hne, ↓reduceIte]]
  have h := Finset.sum_Ico_consecutive d (show i ≤ m + 1 by omega) (show m + 1 ≤ k + 1 by omega)
  simp only [gluePlan, lt_irrefl, ↓reduceIte]
  linarith

/-- The extended plan is feasible. -/
theorem gluePlan_mem {d y : ℕ → ℝ} {i k : ℕ} (hd : ∀ t ∈ Set.Icc 1 k, 0 < d t)
    (hi : i ∈ Set.Icc 1 k) (hy : y ∈ feasiblePlans d (i - 1)) :
    gluePlan d y i k ∈ feasiblePlans d k := by
  obtain ⟨hi1, hik⟩ := hi
  have hsum : ∀ a b, 1 ≤ a → b ≤ k + 1 → 0 ≤ ∑ j ∈ Finset.Ico a b, d j := fun a b ha hb =>
    Finset.sum_nonneg fun j hj => by
      have := Finset.mem_Ico.1 hj
      exact (hd j ⟨by omega, by omega⟩).le
  refine ⟨fun t ht => ?_, fun t => ?_, fun m hm => ?_, ?_⟩
  · have ht' : ¬(1 ≤ t ∧ t ≤ k) := ht
    unfold gluePlan
    split_ifs with h1 h2
    · exact hy.1 t fun h => ht' ⟨h.1, by omega⟩
    · omega
    · rfl
  · unfold gluePlan
    split_ifs
    · exact hy.2.1 t
    · exact hsum _ _ hi1 le_rfl
    · exact le_rfl
  · rcases Nat.lt_or_ge m i with h | h
    · rw [inventory_glue_lt d y h]
      exact inventory_nonneg hy (by omega)
    · rw [inventory_glue_ge hy.2.2.2 hi1 h hm.2]
      exact hsum _ _ (by omega) le_rfl
  · rw [inventory_glue_ge hy.2.2.2 hi1 hik le_rfl, Finset.Ico_self, Finset.sum_empty]

/-- The cost of the extended plan. -/
theorem planCost_glue (g h : ℕ → ℝ → ℝ) {d y : ℕ → ℝ} {i k : ℕ} (hi : i ∈ Set.Icc 1 k)
    (hy : inventory d y (i - 1) = 0) :
    planCost g h d k (gluePlan d y i k) = planCost g h d (i - 1) y + lotCost g h d i (k + 1) := by
  obtain ⟨hi1, hik⟩ := hi
  have hI : ∀ m, Finset.Icc 1 m = Finset.Ico 1 (m + 1) := fun m => by
    ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hsplit : ∀ F : ℕ → ℝ, ∑ t ∈ Finset.Icc 1 k, F t =
      ∑ t ∈ Finset.Icc 1 (i - 1), F t + ∑ t ∈ Finset.Ico i (k + 1), F t := fun F => by
    rw [hI, hI, show i - 1 + 1 = i by omega, Finset.sum_Ico_consecutive F hi1 (by omega)]
  have h1 : ∑ t ∈ Finset.Icc 1 (i - 1), g t (gluePlan d y i k t) =
      ∑ t ∈ Finset.Icc 1 (i - 1), g t (y t) := Finset.sum_congr rfl fun t ht => by
    have := Finset.mem_Icc.1 ht
    simp only [gluePlan, show t < i by omega, ↓reduceIte]
  have h2 : ∑ t ∈ Finset.Icc 1 (i - 1), h t (inventory d (gluePlan d y i k) t) =
      ∑ t ∈ Finset.Icc 1 (i - 1), h t (inventory d y t) := Finset.sum_congr rfl fun t ht => by
    have := Finset.mem_Icc.1 ht
    rw [inventory_glue_lt d y (by omega)]
  have h3 : ∑ t ∈ Finset.Ico i (k + 1), h t (inventory d (gluePlan d y i k) t) =
      ∑ t ∈ Finset.Ico i (k + 1), h t (∑ j ∈ Finset.Ico (t + 1) (k + 1), d j) :=
    Finset.sum_congr rfl fun t ht => by
      have := Finset.mem_Ico.1 ht
      rw [inventory_glue_ge hy hi1 (by omega) (by omega)]
  have h4 : ∑ t ∈ Finset.Ico i (k + 1), g t (gluePlan d y i k t) =
      g i (∑ j ∈ Finset.Ico i (k + 1), d j) + ∑ t ∈ Finset.Ico (i + 1) (k + 1), g t 0 := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (show i < k + 1 by omega)]
    congr 1
    · simp only [gluePlan, lt_irrefl, ↓reduceIte]
    · refine Finset.sum_congr rfl fun t ht => ?_
      have := Finset.mem_Ico.1 ht
      simp only [gluePlan, show ¬t < i by omega, show t ≠ i by omega, ↓reduceIte]
  rw [planCost, hsplit, hsplit, h1, h2, h3, h4, planCost, lotCost]
  ring

/-- A plan whose last period with positive production is `i`, and which starts period `i` without
inventory, extends its own part before period `i`. -/
theorem eq_gluePlan {d x : ℕ → ℝ} {i k : ℕ} (hi : i ∈ Set.Icc 1 k) (hx : x ∈ feasiblePlans d k)
    (hz : inventory d x (i - 1) = 0) (hlast : ∀ t, i < t → x t = 0) :
    ∃ y ∈ feasiblePlans d (i - 1), x = gluePlan d y i k ∧ ∀ t < i, y t = x t := by
  obtain ⟨hi1, hik⟩ := hi
  have hy : ∀ t < i, (if t < i then x t else 0) = x t := fun t ht => by simp only [ht, ↓reduceIte]
  have hinv : ∀ m ≤ i - 1, inventory d (fun t => if t < i then x t else 0) m = inventory d x m :=
    fun m hm => inventory_congr fun t ht => hy t (by have := ht.2; omega)
  refine ⟨fun t => if t < i then x t else 0, ⟨fun t ht => ?_, fun t => ?_, fun m hm => ?_, ?_⟩,
    ?_, hy⟩
  · have ht' : ¬(1 ≤ t ∧ t ≤ i - 1) := ht
    dsimp only
    split_ifs with h
    · exact hx.1 t fun h' => ht' ⟨h'.1, by omega⟩
    · rfl
  · dsimp only
    split_ifs
    · exact hx.2.1 t
    · exact le_rfl
  · rw [hinv m hm.2]
    exact inventory_nonneg hx (by have := hm.2; omega)
  · rw [hinv _ le_rfl, hz]
  · ext t
    unfold gluePlan
    split_ifs with h1 h2
    · exact (hy t h1).symm
    · subst h2
      rw [lot_eq_demand hi1 hik hz hx.2.2.2 fun s hs => hlast s hs.1]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    · exact hlast t (by omega)

/-- A plan for at least one period has a last period with positive production. -/
theorem exists_lastPeriod {d x : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hd : ∀ t ∈ Set.Icc 1 k, 0 < d t)
    (hx : x ∈ feasiblePlans d k) :
    ∃ i ∈ Set.Icc 1 k, 0 < x i ∧ ∀ t, i < t → x t = 0 := by
  classical
  have hne : ((Finset.Icc 1 k).filter fun t => 0 < x t).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hem
    have h1 : inventory d x k < 0 := Finset.sum_neg (fun j hj => by
      have := (hx.2.1 j).eq_of_not_lt (hem hj)
      linarith [hd j (Finset.mem_Icc.1 hj)]) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hk⟩⟩
    linarith [hx.2.2.2]
  obtain ⟨M, hM⟩ : ∃ M, M = Finset.max' _ hne := ⟨_, rfl⟩
  have hmem := Finset.max'_mem _ hne
  rw [← hM, Finset.mem_filter, Finset.mem_Icc] at hmem
  refine ⟨M, hmem.1, hmem.2, fun t ht => ?_⟩
  by_cases htk : t ∈ Set.Icc 1 k
  · by_contra hxt
    have hmt : t ∈ (Finset.Icc 1 k).filter fun t => 0 < x t :=
      Finset.mem_filter.2 ⟨Finset.mem_Icc.2 htk, (hx.2.1 t).lt_of_ne' hxt⟩
    have := Finset.le_max' _ t hmt
    omega
  · exact hx.1 t htk

/-! ### Theorem 3.5.2, parts (c), (d) and (e)

The cost functions `g i`, `h i` and the demands `d i` concern the periods `1, ..., n`. -/

/-- The assumptions of Theorem 3.5.2 (Topkis, pp. 134-135): positive demands and concave cost
functions on `[0, ∞)`, in the periods `1, ..., n`. -/
structure LotModel (g h : ℕ → ℝ → ℝ) (d : ℕ → ℝ) (n : ℕ) : Prop where
  demand_pos : ∀ i ∈ Set.Icc 1 n, 0 < d i
  production_concave : ∀ i ∈ Set.Icc 1 n, ConcaveOn ℝ (Set.Ici 0) (g i)
  holding_concave : ∀ i ∈ Set.Icc 1 n, ConcaveOn ℝ (Set.Ici 0) (h i)

/-- The assumptions for fewer periods. -/
theorem LotModel.mono {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n k : ℕ} (H : LotModel g h d n)
    (hk : k ≤ n) : LotModel g h d k :=
  ⟨fun i hi => H.1 i ⟨hi.1, hi.2.trans hk⟩, fun i hi => H.2 i ⟨hi.1, hi.2.trans hk⟩,
    fun i hi => H.3 i ⟨hi.1, hi.2.trans hk⟩⟩

/-- `f(i)` is the cost of an optimal plan of the `i - 1` period problem. -/
theorem lotValue_eq {g h : ℕ → ℝ → ℝ} {d x : ℕ → ℝ} {k : ℕ} (hx : IsOptimalPlan g h d k x) :
    lotValue g h d (k + 1) = planCost g h d k x :=
  IsLeast.csInf_eq ⟨⟨x, hx.1, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hx.2 y hy⟩

/-- `f(i)` is attained by an optimal plan that is an extreme point. -/
theorem lotValue_attained {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n k : ℕ} (H : LotModel g h d n)
    (hk : k ≤ n) : ∃ x, IsOptimalPlan g h d k x ∧ x ∈ (feasiblePlans d k).extremePoints ℝ ∧
      lotValue g h d (k + 1) = planCost g h d k x := by
  obtain ⟨x, h1, h2⟩ := theorem_3_5_2_b (H.mono hk).1 (H.mono hk).2 (H.mono hk).3
  exact ⟨x, h1, h2, lotValue_eq h1⟩

/-- The minimum cost is at most the cost of an optimal plan extended by one lot. -/
theorem lotValue_le {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n i k : ℕ} (H : LotModel g h d n)
    (hk : k ≤ n) (hi : i ∈ Set.Icc 1 k) :
    lotValue g h d (k + 1) ≤ lotValue g h d i + lotCost g h d i (k + 1) := by
  have hi' := hi
  obtain ⟨hi1, hik⟩ := hi'
  obtain ⟨y, hy, -, hyv⟩ := lotValue_attained H (show i - 1 ≤ n by omega)
  obtain ⟨x, hx, -, hxv⟩ := lotValue_attained H hk
  rw [show i - 1 + 1 = i by omega] at hyv
  rw [hyv, hxv, ← planCost_glue g h hi hy.1.2.2.2]
  exact hx.2 _ (gluePlan_mem (H.mono hk).1 hi hy.1)

/-- Extending an optimal plan by one lot gives an optimal plan when the minimum is attained. -/
theorem gluePlan_optimal {g h : ℕ → ℝ → ℝ} {d y : ℕ → ℝ} {n i k : ℕ} (H : LotModel g h d n)
    (hk : k ≤ n) (hi : i ∈ Set.Icc 1 k) (hy : IsOptimalPlan g h d (i - 1) y)
    (hv : lotValue g h d i + lotCost g h d i (k + 1) = lotValue g h d (k + 1)) :
    IsOptimalPlan g h d k (gluePlan d y i k) := by
  refine ⟨gluePlan_mem (H.mono hk).1 hi hy.1, fun z hz => ?_⟩
  obtain ⟨x, hx, -, hxv⟩ := lotValue_attained H hk
  have h1 := lotValue_eq hy
  rw [show i - 1 + 1 = i by have := hi.1; omega] at h1
  rw [planCost_glue g h hi hy.1.2.2.2, ← h1, hv, hxv]
  exact hx.2 z hz

/-- In an optimal extreme plan the last lot attains the minimum in the recursion. -/
theorem lotValue_last {g h : ℕ → ℝ → ℝ} {d x : ℕ → ℝ} {n i k : ℕ} (H : LotModel g h d n)
    (hk : k ≤ n) (hx : IsOptimalPlan g h d k x)
    (hext : x ∈ (feasiblePlans d k).extremePoints ℝ) (hpos : 0 < x i)
    (hlast : ∀ t, i < t → x t = 0) :
    i ∈ Set.Icc 1 k ∧
      lotValue g h d i + lotCost g h d i (k + 1) = lotValue g h d (k + 1) := by
  have hi : i ∈ Set.Icc 1 k := by
    by_contra hcon
    exact hpos.ne' (hx.1.1 i hcon)
  have hz := lotForm_of_extreme (H.mono hk).1 hext hi hpos
  obtain ⟨y, hy, hxy, -⟩ := eq_gluePlan hi hx.1 hz hlast
  refine ⟨hi, le_antisymm ?_ (lotValue_le H hk hi)⟩
  have hi' := hi
  obtain ⟨hi1, hik⟩ := hi'
  obtain ⟨y', hy', -, hyv⟩ := lotValue_attained H (show i - 1 ≤ n by omega)
  rw [show i - 1 + 1 = i by omega] at hyv
  rw [lotValue_eq hx, hxy, planCost_glue g h hi hy.2.2.2, hyv]
  linarith [hy'.2 y hy]

/-- **Theorem 3.5.2(c)** (Topkis, p. 135): the minimum costs `f(i)` of the problems with `i - 1`
periods, `1 ≤ i ≤ n + 1`, satisfy the recursion (3.5.1) with the edge costs `c(i', i'')` of
(3.5.2). By `claim_3_5_recursion_unique` they are the values computed from (3.5.1). -/
theorem theorem_3_5_2_c {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n : ℕ} (H : LotModel g h d n) :
    PathRecursion (lotCost g h d) (n + 1) (lotValue g h d) := by
  constructor
  · obtain ⟨x, -, -, hv⟩ := lotValue_attained H (Nat.zero_le n)
    rw [zero_add] at hv
    rw [hv]
    simp [planCost]
  · intro i hi1 hin
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hk : k ≤ n := by omega
    constructor
    · obtain ⟨x, hx, hext, -⟩ := lotValue_attained H hk
      obtain ⟨m, hm, hpos, hlast⟩ := exists_lastPeriod (by omega) (H.mono hk).1 hx.1
      exact ⟨m, ⟨hm.1, by have := hm.2; omega⟩, (lotValue_last H hk hx hext hpos hlast).2⟩
    · rintro _ ⟨m, hm, rfl⟩
      exact lotValue_le H hk ⟨hm.1, by have := hm.2; omega⟩

/-- **Theorem 3.5.2(c)** (Topkis, p. 135) in terms of the network: `f(i)` is the cost of a minimum
cost path from node `1` to node `i` in the acyclic network with `n + 1` nodes. -/
theorem theorem_3_5_2_c_path {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n i : ℕ} (H : LotModel g h d n)
    (hi : i ∈ Set.Icc 1 (n + 1)) :
    lotValue g h d i = minPathCost (lotCost g h d) (n + 1) i :=
  claim_3_5_recursion_unique (theorem_3_5_2_c H) hi.1 hi.2

/-- Membership in `J(k + 1)` in terms of the minimum costs. -/
theorem mem_lotPredecessors {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n i k : ℕ} (H : LotModel g h d n)
    (hk : k ≤ n) :
    i ∈ optimalPredecessors (lotCost g h d) (lotValue g h d) (k + 1) ↔ i ∈ Set.Icc 1 k ∧
      lotValue g h d i + lotCost g h d i (k + 1) = lotValue g h d (k + 1) := by
  rw [mem_optimalPredecessors_iff (theorem_3_5_2_c H) (by omega)]
  simp only [Set.mem_Ico, Set.mem_Icc, Nat.lt_succ_iff]

/-- **Theorem 3.5.2(d)** (Topkis, p. 135): if `j i` is any element of `J(i)` for each `i ≥ 2`, then
the production vector constructed from the recursion is optimal for the `k` period problem. -/
theorem theorem_3_5_2_d {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n : ℕ} (H : LotModel g h d n) {j : ℕ → ℕ}
    (hj : ∀ i ∈ Set.Icc 2 (n + 1),
      j i ∈ optimalPredecessors (lotCost g h d) (lotValue g h d) i) {k : ℕ} (hk : k ≤ n) :
    IsOptimalPlan g h d k (buildPlan d j k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [buildPlan]
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · split_ifs with h1
      · omega
      · have h0 : (0 : ℕ → ℝ) ∈ feasiblePlans d 0 :=
          ⟨fun _ _ => rfl, fun _ => le_rfl, fun i hi => by have := hi.1; have := hi.2; omega,
            inventory_zero d 0⟩
        exact ⟨h0, fun y _ => by simp [planCost]⟩
    · obtain ⟨h1, h2⟩ := (mem_lotPredecessors H hk).1 (hj (k + 1) ⟨by omega, by omega⟩)
      have h3 : 1 ≤ j (k + 1) ∧ j (k + 1) ≤ k := h1
      split_ifs
      exact gluePlan_optimal H hk h1 (ih _ (by omega) (by omega)) h2

/-- **Theorem 3.5.2(e)** (Topkis, p. 135): for `1 ≤ k ≤ n`, the set `J(k + 1)` consists of the
periods `i` that are the last period with positive production in some optimal production vector of
the `k` period problem. -/
theorem theorem_3_5_2_e_extreme {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n k i : ℕ} (H : LotModel g h d n)
    (hk : k ≤ n) :
    i ∈ optimalPredecessors (lotCost g h d) (lotValue g h d) (k + 1) ↔
      ∃ x, IsOptimalPlan g h d k x ∧ x ∈ (feasiblePlans d k).extremePoints ℝ ∧ 0 < x i ∧
        ∀ t, i < t → x t = 0 := by
  rw [mem_lotPredecessors H hk]
  constructor
  · rintro ⟨hi, hv⟩
    have hi' := hi
    obtain ⟨hi1, hik⟩ := hi'
    obtain ⟨y, hy, hyext, -⟩ := lotValue_attained H (show i - 1 ≤ n by omega)
    have hopt := gluePlan_optimal H hk hi hy hv
    refine ⟨_, hopt, (theorem_3_5_2_a (H.mono hk).1 hopt.1).2 ((lotForm_iff hopt.1).2 ?_), ?_, ?_⟩
    · intro m hm hpos
      rw [inventory_glue_lt d y (by
        by_contra hcon
        simp only [gluePlan, show ¬m < i by omega, show m ≠ i by omega, ↓reduceIte,
          lt_irrefl] at hpos)]
      rcases Nat.lt_or_ge m i with h1 | h1
      · refine lotForm_of_extreme (H.mono (show i - 1 ≤ n by omega)).1 hyext ⟨hm.1, by omega⟩ ?_
        simpa only [gluePlan, h1, ↓reduceIte] using hpos
      · obtain rfl : m = i := by
          by_contra hcon
          simp only [gluePlan, show ¬m < i by omega, hcon, ↓reduceIte, lt_irrefl] at hpos
        exact hy.1.2.2.2
    · simp only [gluePlan, lt_irrefl, ↓reduceIte]
      exact Finset.sum_pos (fun j hj => by
        have := Finset.mem_Ico.1 hj
        exact (H.mono hk).1 j ⟨by omega, by omega⟩) ⟨i, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩
    · intro t ht
      simp only [gluePlan, show ¬t < i by omega, show t ≠ i by omega, ↓reduceIte]
  · rintro ⟨x, hx, hext, hpos, hlast⟩
    exact lotValue_last H hk hx hext hpos hlast

/-- **Theorem 3.5.2(e)** (Topkis, p. 135): `J(k + 1)` is the set of the last periods with positive
production in the optimal production vectors of the `k` period problem, extreme points or not. -/
theorem theorem_3_5_2_e {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n k : ℕ} (H : LotModel g h d n)
    (hk : k ≤ n) :
    optimalPredecessors (lotCost g h d) (lotValue g h d) (k + 1) = lastPeriods g h d k := by
  ext i
  rw [theorem_3_5_2_e_extreme H hk]
  constructor
  · rintro ⟨x, hx, -, h1, h2⟩
    exact ⟨x, hx, h1, h2⟩
  · rintro ⟨x, hx, h1, h2⟩
    exact optimal_extreme_last (H.mono hk).1 (H.mono hk).2 (H.mono hk).3 hx h1 h2

/-! ### Corollary 3.5.1 -/

/-- **Corollary 3.5.1(a)** (Topkis, p. 138): if moreover `c(i', i'')` is submodular, then the set of
the last periods with positive production in the optimal plans of the `k` period problem is nonempty
and increasing in `k` on `{1, ..., n}`. -/
theorem corollary_3_5_1_a {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n : ℕ} (H : LotModel g h d n)
    (hc : SubmodularOn (fun p : ℕ × ℕ => lotCost g h d p.1 p.2) (acyclicEdges (n + 1))) :
    (∀ k ∈ Set.Icc 1 n, (lastPeriods g h d k).Nonempty) ∧
      IncreasingCorrOn (lastPeriods g h d) (Set.Icc 1 n) := by
  obtain ⟨h1, h2⟩ := theorem_3_5_1_a hc (lotValue g h d)
  constructor
  · intro k hk
    rw [← theorem_3_5_2_e H hk.2]
    exact h1 _ ⟨Nat.succ_le_succ hk.1, Nat.succ_le_succ hk.2⟩
  · intro k hk k' hk' hkk
    rw [← theorem_3_5_2_e H hk.2, ← theorem_3_5_2_e H hk'.2]
    exact h2 ⟨Nat.succ_le_succ hk.1, Nat.succ_le_succ hk.2⟩
      ⟨Nat.succ_le_succ hk'.1, Nat.succ_le_succ hk'.2⟩ (Nat.succ_le_succ hkk)

/-- **Corollary 3.5.1(b)** (Topkis, p. 138): if `j` is the last period with positive production in
an optimal plan of the `i - 2` period problem, then in the recursion for the `i - 1` period problem
it is enough to minimize over `j ≤ k ≤ i - 1`, and some element of `J(i)` is at least `j`. -/
theorem corollary_3_5_1_b {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n i j : ℕ} (H : LotModel g h d n)
    (hc : SubmodularOn (fun p : ℕ × ℕ => lotCost g h d p.1 p.2) (acyclicEdges (n + 1)))
    (hi : i ∈ Set.Icc 3 (n + 1)) (hj : j ∈ lastPeriods g h d (i - 2)) :
    IsLeast ((fun k => lotValue g h d k + lotCost g h d k i) '' Set.Icc j (i - 1))
      (lotValue g h d i) ∧
      ∃ j' ∈ optimalPredecessors (lotCost g h d) (lotValue g h d) i, j ≤ j' := by
  have hi' := hi
  obtain ⟨hi3, hin⟩ := hi'
  rw [← theorem_3_5_2_e H (show i - 2 ≤ n by omega), show i - 2 + 1 = i - 1 by omega] at hj
  have h1 := theorem_3_5_1_b hc (theorem_3_5_2_c H) hi hj
  refine ⟨h1, ?_⟩
  obtain ⟨k, hk, hkv⟩ := h1.1
  exact ⟨k, (mem_optimalPredecessors_iff (theorem_3_5_2_c H) hin).2
    ⟨⟨hj.1.1.trans hk.1, by have := hk.2; omega⟩, hkv⟩, hk.1⟩

/-- **Corollary 3.5.1(c)** (Topkis, p. 138): the latest period in which it is ever optimal to
produce for the last time in the `k` period problem is increasing in `k`. -/
theorem corollary_3_5_1_c_latest {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n : ℕ} (H : LotModel g h d n)
    (hc : SubmodularOn (fun p : ℕ × ℕ => lotCost g h d p.1 p.2) (acyclicEdges (n + 1)))
    {j : ℕ → ℕ} (hj : ∀ k ∈ Set.Icc 1 n, IsGreatest (lastPeriods g h d k) (j k)) :
    MonotoneOn j (Set.Icc 1 n) := fun k hk k' hk' hkk =>
  le_sup_left.trans
    ((hj k' hk').2 ((corollary_3_5_1_a H hc).2 hk hk' hkk (hj k hk).1 (hj k' hk').1).2)

/-- **Corollary 3.5.1(c)** (Topkis, p. 138): the earliest period in which it is ever optimal to
produce for the last time in the `k` period problem is increasing in `k`. -/
theorem corollary_3_5_1_c_earliest {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n : ℕ} (H : LotModel g h d n)
    (hc : SubmodularOn (fun p : ℕ × ℕ => lotCost g h d p.1 p.2) (acyclicEdges (n + 1)))
    {j : ℕ → ℕ} (hj : ∀ k ∈ Set.Icc 1 n, IsLeast (lastPeriods g h d k) (j k)) :
    MonotoneOn j (Set.Icc 1 n) := fun k hk k' hk' hkk =>
  ((hj k hk).2 ((corollary_3_5_1_a H hc).2 hk hk' hkk (hj k hk).1 (hj k' hk').1).1).trans
    inf_le_right

/-- **Corollary 3.5.1(d)** (Topkis, p. 138), the planning horizon: suppose some optimal plan of the
`i` period problem has positive production in period `i`. Then for each `i'` with `i < i' ≤ n` and
each optimal plan `y` of the `i - 1` period problem there is an optimal plan of the `i'` period
problem with the same production levels as `y` in the periods `1, ..., i - 1`. -/
theorem corollary_3_5_1_d {g h : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {n i i' : ℕ} (H : LotModel g h d n)
    (hc : SubmodularOn (fun p : ℕ × ℕ => lotCost g h d p.1 p.2) (acyclicEdges (n + 1)))
    (hi : ∃ x, IsOptimalPlan g h d i x ∧ 0 < x i) (hii : i < i') (hn : i' ≤ n) {y : ℕ → ℝ}
    (hy : IsOptimalPlan g h d (i - 1) y) :
    ∃ x, IsOptimalPlan g h d i' x ∧ ∀ t ∈ Set.Icc 1 (i - 1), x t = y t := by
  obtain ⟨x, hx, hpos⟩ := hi
  have hmem : i ∈ optimalPredecessors (lotCost g h d) (lotValue g h d) (i + 1) := by
    rw [theorem_3_5_2_e H (by omega)]
    exact ⟨x, hx, hpos, fun t ht => hx.1.1 t fun h => by have := h.2; omega⟩
  have hi1 : 1 ≤ i := hmem.1.1
  have key : ∀ m, i ≤ m → m ≤ n →
      ∃ x, IsOptimalPlan g h d m x ∧ ∀ t ∈ Set.Icc 1 (i - 1), x t = y t := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro him hmn
      obtain ⟨k, hk, hik⟩ := horizon_exists_predecessor (i := i + 1) (i' := m + 1) hc
        (lotValue g h d) (by simpa using hmem) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hik
      obtain ⟨hk1, hkv⟩ := (mem_lotPredecessors H hmn).1 hk
      have hkm := hk1.2
      have hz : ∃ z, IsOptimalPlan g h d (k - 1) z ∧ ∀ t ∈ Set.Icc 1 (i - 1), z t = y t := by
        rcases hik.eq_or_lt with rfl | hlt
        · exact ⟨y, hy, fun _ _ => rfl⟩
        · exact ih (k - 1) (by omega) (by omega) (by omega)
      obtain ⟨z, hz1, hz2⟩ := hz
      refine ⟨_, gluePlan_optimal H hmn hk1 hz1 hkv, fun t ht => ?_⟩
      have := ht.2
      have := ht.1
      rw [← hz2 t ht]
      simp only [gluePlan, show t < k by omega, ↓reduceIte]
  exact key i' hii.le hn

/-! ### Costs that satisfy the assumptions -/

/-- A production cost with a fixed set-up cost `a` and a unit cost `b` (Topkis, p. 137). -/
noncomputable def setupCost (a b x : ℝ) : ℝ := if 0 < x then a + b * x else 0

/-- With a nonnegative set-up cost this production cost is concave on `[0, ∞)`. -/
theorem claim_3_5_setupCost_concave {a : ℝ} (b : ℝ) (ha : 0 ≤ a) :
    ConcaveOn ℝ (Set.Ici 0) (setupCost a b) := by
  refine ⟨convex_Ici 0, fun x hx y hy s t hs ht hst => ?_⟩
  have hx' : (0 : ℝ) ≤ x := hx
  have hy' : (0 : ℝ) ≤ y := hy
  have h1 : ∀ z : ℝ, 0 ≤ z → setupCost a b z ≤ a + b * z := fun z hz => by
    unfold setupCost
    split_ifs with h
    · exact le_rfl
    · obtain rfl : z = 0 := le_antisymm (not_lt.1 h) hz
      simpa using ha
  simp only [smul_eq_mul]
  by_cases hpos : 0 < s * x + t * y
  · have h2 : setupCost a b (s * x + t * y) = a + b * (s * x + t * y) := by
      simp only [setupCost, hpos, ↓reduceIte]
    have h3 : a = s * a + t * a := by rw [← add_mul, hst, one_mul]
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_left (h1 x hx') hs, mul_le_mul_of_nonneg_left (h1 y hy') ht]
  · have hsx := mul_nonneg hs hx'
    have hty := mul_nonneg ht hy'
    have h2 : ∀ r z : ℝ, r * z = 0 → 0 ≤ z → r * setupCost a b z = 0 := fun r z h hz => by
      rcases mul_eq_zero.1 h with rfl | rfl
      · simp
      · simp [setupCost]
    rw [h2 s x (by linarith) hx', h2 t y (by linarith) hy']
    simp only [setupCost, hpos, ↓reduceIte, add_zero, le_refl]

/-- The inequality behind `claim_3_5_lotCost_submodular`, for nodes `i ≤ k < l ≤ j`. -/
theorem lotCost_exchange {h : ℕ → ℝ → ℝ} {a b d : ℕ → ℝ} {n : ℕ}
    (hd : ∀ i ∈ Set.Icc 1 n, 0 < d i) (hh : ∀ i ∈ Set.Icc 1 n, MonotoneOn (h i) (Set.Ici 0))
    (hb : AntitoneOn b (Set.Icc 1 n)) {i k l j : ℕ} (h1 : 1 ≤ i) (hik : i ≤ k) (hkl : k < l)
    (hlj : l ≤ j) (hjn : j ≤ n + 1) :
    lotCost (fun t => setupCost (a t) (b t)) h d k j +
      lotCost (fun t => setupCost (a t) (b t)) h d i l ≤
    lotCost (fun t => setupCost (a t) (b t)) h d i j +
      lotCost (fun t => setupCost (a t) (b t)) h d k l := by
  have hpos : ∀ u v, 1 ≤ u → u < v → v ≤ n + 1 → 0 < ∑ t ∈ Finset.Ico u v, d t :=
      fun u v hu huv _ =>
    Finset.sum_pos (fun t ht => by
      have := Finset.mem_Ico.1 ht
      exact hd t ⟨by omega, by omega⟩) ⟨u, Finset.mem_Ico.2 ⟨le_rfl, huv⟩⟩
  have hnn : ∀ u v, 1 ≤ u → v ≤ n + 1 → 0 ≤ ∑ t ∈ Finset.Ico u v, d t := fun u v hu hv =>
    Finset.sum_nonneg fun t ht => by
      have := Finset.mem_Ico.1 ht
      exact (hd t ⟨by omega, by omega⟩).le
  have hcost : ∀ u v, 1 ≤ u → u < v → v ≤ n + 1 →
      lotCost (fun t => setupCost (a t) (b t)) h d u v = a u + b u * ∑ t ∈ Finset.Ico u v, d t +
        ∑ t ∈ Finset.Ico u v, h t (∑ s ∈ Finset.Ico (t + 1) v, d s) := fun u v hu huv hv => by
    simp only [lotCost, setupCost, hpos u v hu huv hv, ↓reduceIte, lt_irrefl,
      Finset.sum_const_zero, add_zero]
  rw [hcost k j (by omega) (by omega) hjn, hcost i l h1 (by omega) (by omega),
    hcost i j h1 (by omega) hjn, hcost k l (by omega) hkl (by omega)]
  have e1 := Finset.sum_Ico_consecutive d (show i ≤ l by omega) hlj
  have e2 := Finset.sum_Ico_consecutive d hkl.le hlj
  have e3 := Finset.sum_Ico_consecutive (fun t => h t (∑ s ∈ Finset.Ico (t + 1) j, d s)) hik
    (show k ≤ j by omega)
  have e4 := Finset.sum_Ico_consecutive (fun t => h t (∑ s ∈ Finset.Ico (t + 1) l, d s)) hik hkl.le
  have e5 : ∑ t ∈ Finset.Ico i k, h t (∑ s ∈ Finset.Ico (t + 1) l, d s) ≤
      ∑ t ∈ Finset.Ico i k, h t (∑ s ∈ Finset.Ico (t + 1) j, d s) :=
    Finset.sum_le_sum fun t ht => by
      have ht' := Finset.mem_Ico.1 ht
      refine hh t ⟨by omega, by omega⟩ (hnn _ _ (by omega) (by omega))
        (hnn _ _ (by omega) hjn) ?_
      rw [← Finset.sum_Ico_consecutive d (show t + 1 ≤ l by omega) hlj]
      linarith [hnn l j (by omega) hjn]
  have e6 : b k ≤ b i := hb ⟨h1, by omega⟩ ⟨by omega, by omega⟩ hik
  have e7 := mul_le_mul_of_nonneg_right e6 (hnn l j (by omega) hjn)
  rw [← e1, ← e2, ← e3, ← e4]
  linarith

/-- **Sufficient conditions for Corollary 3.5.1** (Topkis, p. 137): if the holding costs are
increasing and the production cost consists of a fixed set-up cost `a i` and a linear term `b i * x`
with `b i` decreasing in `i`, then `c(i', i'')` is submodular on the set of edges. (Concave holding
costs and `a i ≥ 0` are needed for Theorem 3.5.2, not for this statement.) -/
theorem claim_3_5_lotCost_submodular {h : ℕ → ℝ → ℝ} {a b d : ℕ → ℝ} {n : ℕ}
    (hd : ∀ i ∈ Set.Icc 1 n, 0 < d i) (hh : ∀ i ∈ Set.Icc 1 n, MonotoneOn (h i) (Set.Ici 0))
    (hb : AntitoneOn b (Set.Icc 1 n)) :
    SubmodularOn (fun p : ℕ × ℕ => lotCost (fun t => setupCost (a t) (b t)) h d p.1 p.2)
      (acyclicEdges (n + 1)) := by
  rintro ⟨i, j⟩ ⟨h1, h2, h3⟩ ⟨k, l⟩ ⟨h4, h5, h6⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk] at *
  rcases le_total i k with h | h <;> rcases le_total j l with h' | h' <;>
    simp only [h, h', sup_of_le_left, sup_of_le_right, inf_of_le_left, inf_of_le_right]
  · linarith
  · linarith [lotCost_exchange (a := a) hd hh hb h1 h h5 h' h3]
  · linarith [lotCost_exchange (a := a) hd hh hb h4 h h2 h' h6]
  · linarith

/-- The two sets of conditions together (Topkis, p. 137): with nonnegative set-up costs, decreasing
unit costs, and concave increasing holding costs, all assumptions of Corollary 3.5.1 hold. -/
theorem claim_3_5_corollary_conditions {h : ℕ → ℝ → ℝ} {a b d : ℕ → ℝ} {n : ℕ}
    (hd : ∀ i ∈ Set.Icc 1 n, 0 < d i) (hh : ∀ i ∈ Set.Icc 1 n, MonotoneOn (h i) (Set.Ici 0))
    (hhc : ∀ i ∈ Set.Icc 1 n, ConcaveOn ℝ (Set.Ici 0) (h i)) (ha : ∀ i ∈ Set.Icc 1 n, 0 ≤ a i)
    (hb : AntitoneOn b (Set.Icc 1 n)) :
    LotModel (fun t => setupCost (a t) (b t)) h d n ∧
      SubmodularOn (fun p : ℕ × ℕ => lotCost (fun t => setupCost (a t) (b t)) h d p.1 p.2)
        (acyclicEdges (n + 1)) :=
  ⟨⟨hd, fun i hi => claim_3_5_setupCost_concave (b i) (ha i hi), hhc⟩,
    claim_3_5_lotCost_submodular hd hh hb⟩

/-- A concrete model: unit demands, set-up cost `3`, unit production cost `1` and unit holding cost
`1`. -/
theorem lotModel_instance (n : ℕ) :
    LotModel (fun _ => setupCost 3 1) (fun _ z => z) (fun _ => 1) n ∧
      SubmodularOn (fun p : ℕ × ℕ =>
        lotCost (fun _ => setupCost 3 1) (fun _ z => z) (fun _ => 1) p.1 p.2)
        (acyclicEdges (n + 1)) :=
  claim_3_5_corollary_conditions (a := fun _ => 3) (b := fun _ => 1) (fun _ _ => one_pos)
    (fun _ _ => monotoneOn_id) (fun _ _ => concaveOn_id (convex_Ici 0)) (fun _ _ => by norm_num)
    fun _ _ _ _ _ => le_rfl

end Topkis.NetworksPlanning

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Minimum cuts in a capacitated network

Topkis, *Supermodularity and Complementarity*, Section 3.7.1, pp. 143-146.

A capacitated network is a finite type `N` of nodes, a function `c : N → N → ℝ` of nonnegative
capacities, a source `s` and a sink `t`. A cut is a finite set of nodes with `s` and without `t`.

* `edgeCapacity c X Y`, `cutCapacity c X`, `IsCut s t X`, `minCuts c s t`, `minCutValue c s t`: the
  model.
* `lemma_3_7_1`: the cut capacity function is submodular; `claim_3_7_cut_identity` is the identity
  in its proof.
* `paramCapacity c s t a b`: the network with capacities `a` on the edges that leave `s` and `b` on
  the edges that enter `t`. `lemma_3_7_2`, `theorem_3_7_1` and `theorem_3_7_2` concern this
  parametrized network. The edge from `s` to `t` belongs to both groups; its capacity is taken from
  `a`, as in the book's formula on p. 145.
* `minCutsIn M c s t`: minimum cuts after deleting the nodes outside `M`; `corollary_3_7_1_a`,
  `corollary_3_7_1_b`.
-/

namespace Topkis.NetworksPlanning

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

variable {N : Type*}

/-! ### The model -/

/-- The total capacity `c(X', X'')` of the edges from `X'` to `X''` (Topkis, p. 143). -/
def edgeCapacity (c : N → N → ℝ) (X Y : Finset N) : ℝ := ∑ x ∈ X, ∑ y ∈ Y, c x y

/-- A **cut**: a set of nodes that contains the source and not the sink (Topkis, p. 143). -/
def IsCut (s t : N) (X : Finset N) : Prop := s ∈ X ∧ t ∉ X

/-- The **cut capacity function** `f(X) = c(X, N \ X)` (Topkis, p. 143), defined for every set of
nodes. -/
def cutCapacity [Fintype N] [DecidableEq N] (c : N → N → ℝ) (X : Finset N) : ℝ :=
  edgeCapacity c X Xᶜ

/-- The collection of **minimum cuts** (Topkis, p. 143). -/
def minCuts [Fintype N] [DecidableEq N] (c : N → N → ℝ) (s t : N) : Set (Finset N) :=
  {X | IsCut s t X ∧ ∀ Y, IsCut s t Y → cutCapacity c X ≤ cutCapacity c Y}

/-- The minimum of the cut capacity function over all cuts. -/
noncomputable def minCutValue [Fintype N] [DecidableEq N] (c : N → N → ℝ) (s t : N) : ℝ :=
  sInf (cutCapacity c '' {X | IsCut s t X})

/-- The union and the intersection of two cuts are cuts: the cuts form a sublattice of the power
set (Topkis, p. 143). -/
theorem claim_3_7_cuts_sublattice [DecidableEq N] (s t : N) : IsSublattice {X | IsCut s t X} :=
  ⟨fun _ hX _ hY => ⟨Finset.mem_union_left _ hX.1, fun h =>
      (Finset.mem_union.1 h).elim hX.2 hY.2⟩,
    fun _ hX _ hY => ⟨Finset.mem_inter.2 ⟨hX.1, hY.1⟩, fun h => hX.2 (Finset.mem_inter.1 h).1⟩⟩

/-- There is a cut when the source and the sink are distinct. -/
theorem cuts_nonempty {s t : N} (hst : s ≠ t) : {X : Finset N | IsCut s t X}.Nonempty :=
  ⟨{s}, Finset.mem_singleton_self s, fun h => hst (Finset.mem_singleton.1 h).symm⟩

/-- The cut capacity as a sum over all edges. -/
theorem cutCapacity_eq_sum [Fintype N] [DecidableEq N] (c : N → N → ℝ) (X : Finset N) :
    cutCapacity c X = ∑ x, ∑ y, if x ∈ X ∧ y ∉ X then c x y else 0 := by
  have h : ∀ x, (∑ y, if x ∈ X ∧ y ∉ X then c x y else 0) =
      if x ∈ X then ∑ y ∈ Xᶜ, c x y else 0 := fun x => by
    by_cases hx : x ∈ X
    · simp only [hx, true_and, ↓reduceIte]
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
    · simp only [hx, false_and, ↓reduceIte, Finset.sum_const_zero]
  simp only [h]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rfl

/-- The capacity between two sets as a sum over all edges. -/
theorem edgeCapacity_eq_sum [Fintype N] [DecidableEq N] (c : N → N → ℝ) (X Y : Finset N) :
    edgeCapacity c X Y = ∑ x, ∑ y, if x ∈ X ∧ y ∈ Y then c x y else 0 := by
  have h : ∀ x, (∑ y, if x ∈ X ∧ y ∈ Y then c x y else 0) =
      if x ∈ X then ∑ y ∈ Y, c x y else 0 := fun x => by
    by_cases hx : x ∈ X
    · simp only [hx, true_and, ↓reduceIte]
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
    · simp only [hx, false_and, ↓reduceIte, Finset.sum_const_zero]
  simp only [h]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rfl

/-- The capacity between two sets is nonnegative. -/
theorem edgeCapacity_nonneg {c : N → N → ℝ} (hc : ∀ x y, 0 ≤ c x y) (X Y : Finset N) :
    0 ≤ edgeCapacity c X Y := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hc x y

/-- The set of minimum cuts as a set of maximizers. -/
theorem minCuts_eq_argmaxOn [Fintype N] [DecidableEq N] (c : N → N → ℝ) (s t : N) :
    minCuts c s t = argmaxOn (fun X => -cutCapacity c X) {X | IsCut s t X} :=
  Set.ext fun _ => and_congr_right fun _ => forall₂_congr fun _ _ => neg_le_neg_iff.symm

/-- There is a minimum cut. -/
theorem minCuts_nonempty [Fintype N] [DecidableEq N] (c : N → N → ℝ) {s t : N} (hst : s ≠ t) :
    (minCuts c s t).Nonempty := by
  obtain ⟨X, hX, h⟩ := Set.exists_min_image _ (cutCapacity c) (Set.toFinite _) (cuts_nonempty hst)
  exact ⟨X, hX, h⟩

/-- The minimum cut capacity is the capacity of each minimum cut. -/
theorem minCutValue_eq [Fintype N] [DecidableEq N] {c : N → N → ℝ} {s t : N} {X : Finset N}
    (hX : X ∈ minCuts c s t) : minCutValue c s t = cutCapacity c X :=
  IsLeast.csInf_eq ⟨⟨X, hX.1, rfl⟩, by rintro _ ⟨Y, hY, rfl⟩; exact hX.2 Y hY⟩

/-- The minimum cut capacity is the least capacity of a cut. -/
theorem minCutValue_isLeast [Fintype N] [DecidableEq N] (c : N → N → ℝ) {s t : N} (hst : s ≠ t) :
    IsLeast (cutCapacity c '' {X | IsCut s t X}) (minCutValue c s t) := by
  obtain ⟨X, hX⟩ := minCuts_nonempty c hst
  rw [minCutValue_eq hX]
  exact ⟨⟨X, hX.1, rfl⟩, by rintro _ ⟨Y, hY, rfl⟩; exact hX.2 Y hY⟩

/-! ### Lemma 3.7.1 -/

/-- The identity in the proof of Lemma 3.7.1 (Topkis, p. 144): for all sets of nodes `X`, `Y`,
`f(X) + f(Y) - f(X ∪ Y) - f(X ∩ Y) = c(X \ Y, Y \ X) + c(Y \ X, X \ Y)`. -/
theorem claim_3_7_cut_identity [Fintype N] [DecidableEq N] (c : N → N → ℝ) (X Y : Finset N) :
    cutCapacity c X + cutCapacity c Y - cutCapacity c (X ∪ Y) - cutCapacity c (X ∩ Y) =
      edgeCapacity c (X \ Y) (Y \ X) + edgeCapacity c (Y \ X) (X \ Y) := by
  simp only [cutCapacity_eq_sum, edgeCapacity_eq_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h1 : x ∈ X <;> by_cases h2 : x ∈ Y <;> by_cases h3 : y ∈ X <;> by_cases h4 : y ∈ Y <;>
    simp [h1, h2, h3, h4]

/-- **Lemma 3.7.1** (Topkis, p. 144): the cut capacity function is submodular. As noted on p. 143,
this holds on the collection of all subsets of nodes, not only on the cuts. -/
theorem lemma_3_7_1_univ [Fintype N] [DecidableEq N] {c : N → N → ℝ} (hc : ∀ x y, 0 ≤ c x y) :
    SubmodularOn (cutCapacity c) Set.univ := by
  rw [submodularOn_iff]
  intro X _ Y _
  have h := claim_3_7_cut_identity c X Y
  have h1 := edgeCapacity_nonneg hc (X \ Y) (Y \ X)
  have h2 := edgeCapacity_nonneg hc (Y \ X) (X \ Y)
  simp only [Finset.sup_eq_union, Finset.inf_eq_inter]
  linarith

/-- **Lemma 3.7.1** (Topkis, p. 144): the cut capacity function is submodular on the cuts. -/
theorem lemma_3_7_1 [Fintype N] [DecidableEq N] {c : N → N → ℝ} (hc : ∀ x y, 0 ≤ c x y)
    (s t : N) : SubmodularOn (cutCapacity c) {X | IsCut s t X} :=
  fun X _ Y _ => lemma_3_7_1_univ hc (Set.mem_univ X) (Set.mem_univ Y)

/-- The union and the intersection of two minimum cuts are minimum cuts (Ford and Fulkerson,
Shapley; Topkis, p. 144). -/
theorem claim_3_7_minCuts_sublattice [Fintype N] [DecidableEq N] {c : N → N → ℝ}
    (hc : ∀ x y, 0 ≤ c x y) (s t : N) : IsSublattice (minCuts c s t) := by
  rw [minCuts_eq_argmaxOn]
  exact theorem_2_7_1 (claim_3_7_cuts_sublattice s t) (lemma_3_7_1 hc s t)

/-- There are a greatest minimum cut and a least minimum cut (Topkis, p. 144). -/
theorem claim_3_7_minCuts_extremes [Fintype N] [DecidableEq N] {c : N → N → ℝ}
    (hc : ∀ x y, 0 ≤ c x y) {s t : N} (hst : s ≠ t) :
    (∃ X, IsGreatest (minCuts c s t) X) ∧ ∃ X, IsLeast (minCuts c s t) X := by
  rw [minCuts_eq_argmaxOn]
  exact corollary_2_7_1_a_greatest_least (claim_3_7_cuts_sublattice s t) (lemma_3_7_1 hc s t)
    (Set.toFinite _) (cuts_nonempty hst)

/-! ### Capacities at the source and at the sink as parameters -/

/-- The network with capacity `a y` on the edge from `s` to `y`, capacity `b x` on the edge from
`x ≠ s` to `t`, and the capacities `c` on all other edges (Topkis, p. 144: `a = c(s)`,
`b = c(t)`). -/
def paramCapacity [DecidableEq N] (c : N → N → ℝ) (s t : N) (a b : N → ℝ) (x y : N) : ℝ :=
  if x = s then a y else if y = t then b x else c x y

/-- The capacities of the parametrized network are nonnegative. -/
theorem paramCapacity_nonneg [DecidableEq N] {c : N → N → ℝ} (hc : ∀ x y, 0 ≤ c x y) (s t : N)
    {a b : N → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : N) : 0 ≤ paramCapacity c s t a b x y := by
  unfold paramCapacity
  split_ifs
  exacts [ha y, hb x, hc x y]

/-- Every network is of the parametrized form. -/
theorem paramCapacity_self [DecidableEq N] (c : N → N → ℝ) (s t : N) :
    paramCapacity c s t (c s) (fun x => c x t) = c := by
  ext x y
  unfold paramCapacity
  split_ifs with h1 h2
  · rw [h1]
  · rw [h2]
  · rfl

/-- The decomposition of the parametrized cut capacity in the proof of Lemma 3.7.2 (Topkis, p. 145):
`f(X, c(s), c(t)) = c({s}, N) - c({s}, X) + c(X \ {s}, N \ (X ∪ {t})) + c(X \ {s}, {t})`. -/
theorem claim_3_7_param_formula [Fintype N] [DecidableEq N] (c : N → N → ℝ) {s t : N}
    (a b : N → ℝ) {X : Finset N} (hX : IsCut s t X) :
    cutCapacity (paramCapacity c s t a b) X = ∑ y, a y - ∑ y ∈ X, a y +
      edgeCapacity c (X.erase s) (insert t X)ᶜ + ∑ x ∈ X.erase s, b x := by
  have h1 : cutCapacity (paramCapacity c s t a b) X = ∑ y ∈ Xᶜ, a y +
      ∑ x ∈ X.erase s, ∑ y ∈ Xᶜ, paramCapacity c s t a b x y := by
    rw [cutCapacity, edgeCapacity, ← Finset.add_sum_erase X _ hX.1]
    simp only [paramCapacity, ↓reduceIte]
  have h2 : ∀ x ∈ X.erase s, ∑ y ∈ Xᶜ, paramCapacity c s t a b x y =
      b x + ∑ y ∈ (insert t X)ᶜ, c x y := fun x hx => by
    have hxs := Finset.ne_of_mem_erase hx
    rw [Finset.compl_insert, ← Finset.add_sum_erase Xᶜ _ (Finset.mem_compl.2 hX.2)]
    simp only [paramCapacity, hxs, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [Finset.ne_of_mem_erase hy, ↓reduceIte]
  have h3 := Finset.sum_add_sum_compl X a
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib, edgeCapacity]
  linarith

/-- **Lemma 3.7.2** (Topkis, p. 144): the parametrized cut capacity `f(X, c(s), c(t))` is submodular
in `(X, c(s), -c(t))` for `X` a cut. The variable is `p = (X, a, m)` with `c(s) = a` and
`c(t) = -m`. The signs of `a` and `m` are not needed. -/
theorem lemma_3_7_2 [Fintype N] [DecidableEq N] {c : N → N → ℝ} (hc : ∀ x y, 0 ≤ c x y)
    (s t : N) : SubmodularOn (fun p : Finset N × (N → ℝ) × (N → ℝ) =>
      cutCapacity (paramCapacity c s t p.2.1 (-p.2.2)) p.1) {p | IsCut s t p.1} := by
  rw [submodularOn_iff]
  rintro ⟨X, a, m⟩ hX ⟨Y, a', m'⟩ hY
  have hXs : s ∈ X := hX.1
  have hYs : s ∈ Y := hY.1
  have hXt : t ∉ X := hX.2
  have hYt : t ∉ Y := hY.2
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, cutCapacity_eq_sum, ← Finset.sum_add_distrib,
    Finset.sup_eq_union, Finset.inf_eq_inter]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  rcases eq_or_ne x s with rfl | hx
  · simp only [paramCapacity, ↓reduceIte, Finset.mem_union, Finset.mem_inter, hXs, hYs, true_or,
      true_and, Pi.sup_apply, Pi.inf_apply]
    by_cases h1 : y ∈ X <;> by_cases h2 : y ∈ Y <;>
      simp only [h1, h2, or_self, or_true, true_or, and_self, and_true, and_false,
        not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero, zero_add, le_refl,
        inf_le_left, inf_le_right]
    exact (max_add_min (a y) (a' y)).le
  · rcases eq_or_ne y t with rfl | hy
    · simp only [paramCapacity, hx, ↓reduceIte, Finset.mem_union, Finset.mem_inter, hXt, hYt,
        or_self, and_self, not_false_eq_true, and_true, Pi.neg_apply, Pi.sup_apply, Pi.inf_apply]
      by_cases h1 : x ∈ X <;> by_cases h2 : x ∈ Y <;>
        simp only [h1, h2, or_self, or_true, true_or, and_self, and_true, and_false, ↓reduceIte,
          add_zero, zero_add, le_refl, neg_le_neg_iff, le_sup_left, le_sup_right]
      have := max_add_min (m x) (m' x)
      linarith
    · simp only [paramCapacity, hx, hy, ↓reduceIte, Finset.mem_union, Finset.mem_inter]
      have := hc x y
      by_cases h1 : x ∈ X <;> by_cases h2 : x ∈ Y <;> by_cases h3 : y ∈ X <;>
        by_cases h4 : y ∈ Y <;> simp [h1, h2, h3, h4, this]

/-- The pairs of a cut and a parameter form a sublattice. -/
theorem cuts_param_sublattice [DecidableEq N] {Q : Type*} [Lattice Q] (s t : N) :
    IsSublattice {p : Finset N × Q | IsCut s t p.1} :=
  ⟨fun _ hp _ hq => (claim_3_7_cuts_sublattice s t).supClosed hp hq,
    fun _ hp _ hq => (claim_3_7_cuts_sublattice s t).infClosed hp hq⟩

/-- **Theorem 3.7.1** (Topkis, p. 145): the minimum cut capacity is submodular in `(c(s), -c(t))`.
The variable is `q = (a, m)` with `c(s) = a` and `c(t) = -m`. -/
theorem theorem_3_7_1 [Fintype N] [DecidableEq N] {c : N → N → ℝ} (hc : ∀ x y, 0 ≤ c x y)
    {s t : N} (hst : s ≠ t) : SubmodularOn (fun q : (N → ℝ) × (N → ℝ) =>
      minCutValue (paramCapacity c s t q.1 (-q.2)) s t) Set.univ := by
  rw [submodularOn_iff]
  rintro ⟨a, m⟩ - ⟨a', m'⟩ -
  obtain ⟨X, hX⟩ := minCuts_nonempty (paramCapacity c s t a (-m)) hst
  obtain ⟨Y, hY⟩ := minCuts_nonempty (paramCapacity c s t a' (-m')) hst
  have h := submodularOn_iff.1 (lemma_3_7_2 hc s t) (x := (X, a, m)) hX.1 (y := (Y, a', m')) hY.1
  have h1 := (minCutValue_isLeast (paramCapacity c s t (a ⊔ a') (-(m ⊔ m'))) hst).2
    ⟨X ⊔ Y, (claim_3_7_cuts_sublattice s t).supClosed hX.1 hY.1, rfl⟩
  have h2 := (minCutValue_isLeast (paramCapacity c s t (a ⊓ a') (-(m ⊓ m'))) hst).2
    ⟨X ⊓ Y, (claim_3_7_cuts_sublattice s t).infClosed hX.1 hY.1, rfl⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk] at h ⊢
  rw [minCutValue_eq hX, minCutValue_eq hY]
  linarith

/-- Two edges that leave the source are substitutes (Topkis, p. 145): the minimum cut capacity,
which is the value of a maximum flow (`claim_3_7_max_flow_min_cut`), has decreasing differences in
each pair of distinct components of `c(s)`. -/
theorem claim_3_7_source_substitutes [Fintype N] [DecidableEq N] {c : N → N → ℝ}
    (hc : ∀ x y, 0 ≤ c x y) {s t : N} (hst : s ≠ t) (b : N → ℝ) :
    DecreasingDiffPiOn (fun a : N → ℝ => minCutValue (paramCapacity c s t a b) s t) Set.univ := by
  have h0 : SubmodularOn (fun a : N → ℝ => minCutValue (paramCapacity c s t a b) s t)
      Set.univ := by
    refine submodularOn_iff.2 fun a _ a' _ => ?_
    have h := submodularOn_iff.1 (theorem_3_7_1 hc hst) (Set.mem_univ (a, -b))
      (Set.mem_univ (a', -b))
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_idem, inf_idem, neg_neg] at h
    exact h
  exact theorem_2_6_1_submodular h0

/-- Two edges that enter the sink are substitutes (Topkis, p. 145): the minimum cut capacity has
decreasing differences in each pair of distinct components of `c(t)`. -/
theorem claim_3_7_sink_substitutes [Fintype N] [DecidableEq N] {c : N → N → ℝ}
    (hc : ∀ x y, 0 ≤ c x y) {s t : N} (hst : s ≠ t) (a : N → ℝ) :
    DecreasingDiffPiOn (fun b : N → ℝ => minCutValue (paramCapacity c s t a b) s t) Set.univ := by
  have h0 : SubmodularOn (fun b : N → ℝ => minCutValue (paramCapacity c s t a b) s t)
      Set.univ := by
    refine submodularOn_iff.2 fun b _ b' _ => ?_
    have h := submodularOn_iff.1 (theorem_3_7_1 hc hst) (Set.mem_univ (a, -b))
      (Set.mem_univ (a, -b'))
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_idem, inf_idem, neg_neg, neg_sup, neg_inf] at h
    linarith
  exact theorem_2_6_1_submodular h0

/-- An edge that leaves the source and an edge that enters the sink are complements (Topkis,
p. 145): the minimum cut capacity has increasing differences in `(c(s), c(t))`. -/
theorem claim_3_7_source_sink_complements [Fintype N] [DecidableEq N] {c : N → N → ℝ}
    (hc : ∀ x y, 0 ≤ c x y) {s t : N} (hst : s ≠ t) :
    IncreasingDiffOn (fun a b : N → ℝ => minCutValue (paramCapacity c s t a b) s t) Set.univ := by
  intro a a' b b' ha hb _ _ _ _
  have h := submodularOn_iff.1 (theorem_3_7_1 hc hst) (Set.mem_univ (a, -b))
    (Set.mem_univ (a', -b'))
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 ha, inf_eq_left.2 ha,
    sup_eq_left.2 (neg_le_neg hb), inf_eq_right.2 (neg_le_neg hb), neg_neg] at h
  linarith

/-- **Theorem 3.7.2** (Topkis, p. 145): the collection of minimum cuts is nonempty, increasing in
`c(s)` and decreasing in `c(t)`. The variable is `q = (a, m)` with `c(s) = a` and `c(t) = -m`. -/
theorem theorem_3_7_2 [Fintype N] [DecidableEq N] {c : N → N → ℝ} (hc : ∀ x y, 0 ≤ c x y)
    {s t : N} (hst : s ≠ t) :
    (∀ a b : N → ℝ, (minCuts (paramCapacity c s t a b) s t).Nonempty) ∧
      IncreasingCorrOn (fun q : (N → ℝ) × (N → ℝ) =>
        minCuts (paramCapacity c s t q.1 (-q.2)) s t) Set.univ := by
  refine ⟨fun a b => minCuts_nonempty _ hst, fun q _ q' _ hq => ?_⟩
  have h := theorem_2_8_2_min (f := fun (X : Finset N) (q : (N → ℝ) × (N → ℝ)) =>
    cutCapacity (paramCapacity c s t q.1 (-q.2)) X)
    (cuts_param_sublattice (Q := (N → ℝ) × (N → ℝ)) s t) (lemma_3_7_2 hc s t)
  exact h (minCuts_nonempty _ hst) (minCuts_nonempty _ hst) hq

/-- **Theorem 3.7.2** (Topkis, p. 145) for each group of capacities on its own. -/
theorem theorem_3_7_2_separate [Fintype N] [DecidableEq N] {c : N → N → ℝ}
    (hc : ∀ x y, 0 ≤ c x y) {s t : N} (hst : s ≠ t) (a b : N → ℝ) :
    IncreasingCorrOn (fun a' => minCuts (paramCapacity c s t a' b) s t) Set.univ ∧
      DecreasingCorrOn (fun b' => minCuts (paramCapacity c s t a b') s t) Set.univ := by
  constructor
  · intro a₁ _ a₂ _ h
    have := (theorem_3_7_2 hc hst).2 (Set.mem_univ (a₁, -b)) (Set.mem_univ (a₂, -b)) ⟨h, le_rfl⟩
    simpa only [neg_neg] using this
  · intro b₁ _ b₂ _ h
    have := (theorem_3_7_2 hc hst).2 (Set.mem_univ (a, -b₂)) (Set.mem_univ (a, -b₁))
      ⟨le_rfl, neg_le_neg h⟩
    simpa only [neg_neg] using this

/-- **Theorem 3.7.2** (Topkis, p. 145) for two networks: if the capacities of the edges that leave
the source are larger in the second network, those of the other edges that enter the sink are
smaller, and all other capacities agree, then the minimum cuts are larger. -/
theorem theorem_3_7_2_networks [Fintype N] [DecidableEq N] {c c' : N → N → ℝ}
    (hc : ∀ x y, 0 ≤ c x y) {s t : N} (hst : s ≠ t) (h1 : ∀ y, c s y ≤ c' s y)
    (h2 : ∀ x, x ≠ s → c' x t ≤ c x t) (h3 : ∀ x y, x ≠ s → y ≠ t → c' x y = c x y) :
    InducedLE (minCuts c s t) (minCuts c' s t) := by
  have e1 : paramCapacity c s t (c s) (- -fun x => if x = s then 0 else c x t) = c := by
    ext x y
    simp only [paramCapacity, neg_neg]
    split_ifs with h4 h5
    · rw [h4]
    · rw [h5]
    · rfl
  have e2 : paramCapacity c s t (c' s) (- -fun x => if x = s then 0 else c' x t) = c' := by
    ext x y
    simp only [paramCapacity, neg_neg]
    split_ifs with h4 h5
    · rw [h4]
    · rw [h5]
    · exact (h3 x y h4 h5).symm
  have h := (theorem_3_7_2 hc hst).2
    (Set.mem_univ (c s, -fun x => if x = s then 0 else c x t))
    (Set.mem_univ (c' s, -fun x => if x = s then 0 else c' x t)) ⟨h1, neg_le_neg fun x => by
      dsimp only
      split_ifs with h4
      · exact le_rfl
      · exact h2 x h4⟩
  dsimp only at h
  rwa [e1, e2] at h

/-! ### Deleting a node -/

/-- The minimum cuts of the network that is left when the nodes outside `M` are deleted (Topkis,
p. 146): the cuts `X ⊆ M` that minimize `c(X, M \ X)`. -/
def minCutsIn [DecidableEq N] (M : Finset N) (c : N → N → ℝ) (s t : N) : Set (Finset N) :=
  {X | (X ⊆ M ∧ IsCut s t X) ∧
    ∀ Y, Y ⊆ M → IsCut s t Y → edgeCapacity c X (M \ X) ≤ edgeCapacity c Y (M \ Y)}

/-- `minCutsIn M` describes the network whose set of nodes is the subtype `M`. -/
theorem claim_3_7_deleted_network [DecidableEq N] {M : Finset N} (c : N → N → ℝ) {s t : N}
    (hs : s ∈ M) (ht : t ∈ M) (X : Finset M) :
    X ∈ minCuts (fun x y : M => c x y) ⟨s, hs⟩ ⟨t, ht⟩ ↔
      X.map (Function.Embedding.subtype _) ∈ minCutsIn M c s t := by
  have hcap : ∀ X : Finset M, cutCapacity (fun x y : M => c x y) X =
      edgeCapacity c (X.map (Function.Embedding.subtype _))
        (M \ X.map (Function.Embedding.subtype _)) := fun X => by
    have h1 : M \ X.map (Function.Embedding.subtype _) =
        Xᶜ.map (Function.Embedding.subtype _) := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_compl,
        Function.Embedding.subtype_apply, Subtype.exists, exists_and_right, exists_eq_right]
      constructor
      · rintro ⟨h2, h3⟩
        exact ⟨h2, fun h4 => h3 ⟨h2, h4⟩⟩
      · rintro ⟨h2, h3⟩
        exact ⟨h2, fun ⟨_, h4⟩ => h3 h4⟩
    rw [h1]
    simp only [cutCapacity, edgeCapacity, Finset.sum_map, Function.Embedding.subtype_apply]
  have hcut : ∀ X : Finset M, IsCut (⟨s, hs⟩ : M) ⟨t, ht⟩ X ↔
      IsCut s t (X.map (Function.Embedding.subtype _)) := fun X => by
    simp [IsCut, hs, ht]
  have hsub : ∀ X : Finset M, X.map (Function.Embedding.subtype _) ⊆ M := fun X y hy => by
    obtain ⟨z, -, rfl⟩ := Finset.mem_map.1 hy
    exact z.2
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨hsub X, (hcut X).1 h1⟩, fun Y hY hYc => ?_⟩
    obtain ⟨Z, rfl⟩ : ∃ Z : Finset M, Z.map (Function.Embedding.subtype _) = Y :=
      ⟨Y.subtype _, by
        rw [Finset.subtype_map]
        exact Finset.filter_true_of_mem fun y hy => hY hy⟩
    rw [← hcap, ← hcap]
    exact h2 Z ((hcut Z).2 hYc)
  · rintro ⟨⟨-, h1⟩, h2⟩
    refine ⟨(hcut X).2 h1, fun Y hY => ?_⟩
    rw [hcap, hcap]
    exact h2 _ (hsub Y) ((hcut Y).1 hY)

/-- With all nodes present there is no change. -/
theorem minCutsIn_univ [Fintype N] [DecidableEq N] (c : N → N → ℝ) (s t : N) :
    minCutsIn Finset.univ c s t = minCuts c s t := by
  ext X
  simp only [minCutsIn, minCuts, cutCapacity, Finset.subset_univ, true_and, true_implies,
    Set.mem_ofPred_eq, Finset.compl_eq_univ_sdiff]

/-- The capacity of a set without the node `z` before and after deleting `z`. -/
theorem cutCapacity_erase_notMem [Fintype N] [DecidableEq N] (c : N → N → ℝ) {z : N}
    {X : Finset N} (hz : z ∉ X) :
    cutCapacity c X = edgeCapacity c X (Finset.univ.erase z \ X) + ∑ x ∈ X, c x z := by
  have h : Xᶜ = insert z (Finset.univ.erase z \ X) := by
    ext y
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · intro h
      rcases eq_or_ne y z with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h⟩
    · rintro (rfl | h)
      · exact hz
      · exact h.2
  rw [cutCapacity, edgeCapacity, h, edgeCapacity, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_insert (by simp), add_comm]

/-- The capacity of a set with the node `z` added, and of the set after deleting `z`. -/
theorem cutCapacity_insert [Fintype N] [DecidableEq N] (c : N → N → ℝ) {z : N} {X : Finset N}
    (hz : z ∉ X) :
    cutCapacity c (insert z X) =
      edgeCapacity c X (Finset.univ.erase z \ X) + ∑ y ∈ (insert z X)ᶜ, c z y := by
  have h : (insert z X)ᶜ = Finset.univ.erase z \ X := by
    ext y
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase,
      Finset.mem_univ, and_true, not_or]
  rw [cutCapacity, edgeCapacity, Finset.sum_insert hz, h, edgeCapacity, add_comm]

/-- **Corollary 3.7.1(a)** (Topkis, p. 146): if `z` is a node other than the source and the sink
into which only edges from the source have positive capacity, then the collection of minimum cuts
decreases as `z` is deleted from the network. -/
theorem corollary_3_7_1_a [Fintype N] [DecidableEq N] {c : N → N → ℝ} (hc : ∀ x y, 0 ≤ c x y)
    {s t z : N} (hz : ∀ x, x ≠ s → c x z = 0) :
    InducedLE (minCutsIn (Finset.univ.erase z) c s t) (minCuts c s t) := by
  have hcap : ∀ X, IsCut s t X → z ∉ X →
      cutCapacity c X = edgeCapacity c X (Finset.univ.erase z \ X) + c s z := fun X hX hzX => by
    rw [cutCapacity_erase_notMem c hzX,
      Finset.sum_eq_single_of_mem s hX.1 fun x _ hx => hz x hx]
  have hsub : ∀ X : Finset N, X ⊆ Finset.univ.erase z ↔ z ∉ X := fun X => by
    rw [Finset.subset_erase]
    exact and_iff_right (Finset.subset_univ X)
  rintro X ⟨⟨hXM, hX⟩, hXmin⟩ Y ⟨hY, hYmin⟩
  have hzX := (hsub X).1 hXM
  have hzI : z ∉ X ∩ Y := fun h => hzX (Finset.mem_inter.1 h).1
  have hI := (claim_3_7_cuts_sublattice s t).infClosed hX hY
  have hU := (claim_3_7_cuts_sublattice s t).supClosed hX hY
  have h1 := submodularOn_iff.1 (lemma_3_7_1_univ hc) (Set.mem_univ X) (Set.mem_univ Y)
  have h2 := hXmin _ ((hsub _).2 hzI) hI
  have h3 := hYmin _ hU
  have h4 := hcap X hX hzX
  have h5 := hcap _ hI hzI
  simp only [Finset.sup_eq_union, Finset.inf_eq_inter] at h1 h2 h3 h5 hI hU ⊢
  exact ⟨⟨⟨(hsub _).2 hzI, hI⟩, fun Z hZ hZc => by linarith [hXmin Z hZ hZc]⟩,
    hU, fun Z hZ => by linarith [hYmin Z hZ]⟩

/-- The comparison behind Corollary 3.7.1(b): if only the edge from `z` to the sink has positive
capacity among the edges that leave `z`, then the minimum cuts lie below the minimum cuts of the
network without `z` with the node `z` added to them. -/
theorem corollary_3_7_1_b_added [Fintype N] [DecidableEq N] {c : N → N → ℝ}
    (hc : ∀ x y, 0 ≤ c x y) {s t z : N} (hzs : z ≠ s) (hzt : z ≠ t)
    (hz : ∀ x, x ≠ t → c z x = 0) :
    InducedLE (minCuts c s t) (insert z '' minCutsIn (Finset.univ.erase z) c s t) := by
  have hcap : ∀ X, IsCut s t X → z ∉ X →
      cutCapacity c (insert z X) = edgeCapacity c X (Finset.univ.erase z \ X) + c z t :=
    fun X hX hzX => by
      rw [cutCapacity_insert c hzX, Finset.sum_eq_single_of_mem t (by
        simp only [Finset.mem_compl, Finset.mem_insert, not_or]
        exact ⟨hzt.symm, hX.2⟩) fun x _ hx => hz x hx]
  have hsub : ∀ X : Finset N, X ⊆ Finset.univ.erase z ↔ z ∉ X := fun X => by
    rw [Finset.subset_erase]
    exact and_iff_right (Finset.subset_univ X)
  have hins : ∀ X, IsCut s t X → IsCut s t (insert z X) := fun X hX =>
    ⟨Finset.mem_insert_of_mem hX.1, fun h => (Finset.mem_insert.1 h).elim hzt.symm hX.2⟩
  rintro Y ⟨hY, hYmin⟩ _ ⟨X, ⟨⟨hXM, hX⟩, hXmin⟩, rfl⟩
  have hzX := (hsub X).1 hXM
  have hI := (claim_3_7_cuts_sublattice s t).infClosed hY (hins X hX)
  have hU := (claim_3_7_cuts_sublattice s t).supClosed hY (hins X hX)
  have h1 := submodularOn_iff.1 (lemma_3_7_1_univ hc) (Set.mem_univ Y) (Set.mem_univ (insert z X))
  simp only [Finset.sup_eq_union, Finset.inf_eq_inter] at h1 hI hU ⊢
  have hzU : z ∈ Y ∪ insert z X := Finset.mem_union_right _ (Finset.mem_insert_self z X)
  have hE : IsCut s t ((Y ∪ insert z X).erase z) :=
    ⟨Finset.mem_erase.2 ⟨hzs.symm, hU.1⟩, fun h => hU.2 (Finset.mem_of_mem_erase h)⟩
  have h2 := hcap X hX hzX
  have h3 := hcap _ hE (Finset.notMem_erase z _)
  rw [Finset.insert_erase hzU] at h3
  have h4 := hXmin _ ((hsub _).2 (Finset.notMem_erase z _)) hE
  have h5 := hYmin _ hI
  exact ⟨⟨hI, fun Z hZ => by linarith [hYmin Z hZ]⟩, _, ⟨⟨(hsub _).2 (Finset.notMem_erase z _), hE⟩,
    fun Z hZ hZc => by linarith [hXmin Z hZ hZc]⟩, Finset.insert_erase hzU⟩

/-- **Corollary 3.7.1(b)** (Topkis, p. 146), corrected: if `z` is a node other than the source and
the sink such that only the edge from `z` to the sink has positive capacity among the edges that
leave `z`, then the collection of minimum cuts, with `z` removed from each, increases as `z` is
deleted from the network. Without the removal of `z` the statement is false:
`corollary_3_7_1_b_printed_false`. -/
theorem corollary_3_7_1_b [Fintype N] [DecidableEq N] {c : N → N → ℝ} (hc : ∀ x y, 0 ≤ c x y)
    {s t z : N} (hzs : z ≠ s) (hzt : z ≠ t) (hz : ∀ x, x ≠ t → c z x = 0) :
    InducedLE ((fun X => X.erase z) '' minCuts c s t)
      (minCutsIn (Finset.univ.erase z) c s t) := by
  rintro _ ⟨Y, hY, rfl⟩ X hX
  have hzX : z ∉ X := fun h => Finset.notMem_erase z _ (hX.1.1 h)
  obtain ⟨h1, Z, hZ, hZe⟩ := corollary_3_7_1_b_added hc hzs hzt hz hY ⟨X, hX, rfl⟩
  have hzZ : z ∉ Z := fun h => Finset.notMem_erase z _ (hZ.1.1 h)
  constructor
  · refine ⟨_, h1, ?_⟩
    ext y
    simp only [Finset.inf_eq_inter, Finset.mem_erase, Finset.mem_inter, Finset.mem_insert]
    tauto
  · have : Y.erase z ⊔ X = Z := by
      rw [← Finset.erase_insert hzZ, hZe]
      ext y
      simp only [Finset.sup_eq_union, Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact ⟨h.1, Or.inl h.2⟩
        · exact ⟨fun e => hzX (e ▸ h), Or.inr (Or.inr h)⟩
      · rintro ⟨h, h' | h' | h'⟩
        · exact Or.inl ⟨h, h'⟩
        · exact absurd h' h
        · exact Or.inr h'
    rwa [this]

/-- **Corollary 3.7.1(b) is false as printed** (Topkis, p. 146). In the network with nodes `0` (the
source), `1` and `2` (the sink) whose only edge of positive capacity goes from `0` to `1`, the only
minimum cut is `{0, 1}`. After node `1` is deleted the only cut is `{0}`, which is smaller. -/
theorem corollary_3_7_1_b_printed_false :
    ¬∀ (c : Fin 3 → Fin 3 → ℝ), (∀ x y, 0 ≤ c x y) → (∀ x, x ≠ 2 → c 1 x = 0) →
      InducedLE (minCuts c 0 2) (minCutsIn (Finset.univ.erase 1) c 0 2) := by
  intro h
  have h1 := h (fun x y => if x = 0 ∧ y = 1 then 1 else 0)
    (fun x y => by split_ifs <;> norm_num) (fun x _ => by simp)
  have hA : ({0, 1} : Finset (Fin 3)) ∈
      minCuts (fun x y : Fin 3 => if x = 0 ∧ y = 1 then (1 : ℝ) else 0) 0 2 := by
    refine ⟨⟨by decide, by decide⟩, fun Y _ => ?_⟩
    have : cutCapacity (fun x y : Fin 3 => if x = 0 ∧ y = 1 then (1 : ℝ) else 0) {0, 1} = 0 := by
      rw [cutCapacity_eq_sum]
      simp [Fin.sum_univ_three]
    rw [this]
    exact edgeCapacity_nonneg (fun x y => by split_ifs <;> norm_num) _ _
  have hB : ({0} : Finset (Fin 3)) ∈ minCutsIn (Finset.univ.erase 1)
      (fun x y : Fin 3 => if x = 0 ∧ y = 1 then (1 : ℝ) else 0) 0 2 := by
    refine ⟨⟨by decide, by decide, by decide⟩, fun Y hY hYc => ?_⟩
    have : Y = {0} := by
      ext y
      have h2 : (1 : Fin 3) ∉ Y := fun h => Finset.notMem_erase 1 _ (hY h)
      have h3 := hYc.1
      have h4 := hYc.2
      fin_cases y <;> simp_all
    rw [this]
  have h2 := (h1 hA hB).2.1.1 (Finset.mem_union_left _
    (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))))
  exact Finset.notMem_erase 1 _ h2

end Topkis.NetworksPlanning

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Maximum flows and minimum cuts

Topkis, *Supermodularity and Complementarity*, p. 143 (the minimum cut problem is the dual of the
maximum flow problem) and p. 145 (complements and substitutes are to be read in terms of the maximum
flow problem).

* `IsFlow c s t φ` and `netOutflow φ x`: feasible flows and the net flow out of a node.
* `claim_3_7_max_flow_min_cut`: the maximum value of a flow exists and equals the minimum cut
  capacity.
* `claim_3_7_flow_source_substitutes`, `claim_3_7_flow_sink_substitutes` and
  `claim_3_7_flow_complements`: the statements of p. 145 for the maximum flow value.

The proof of the theorem does not cancel cycles or decompose flows into paths. If the sink can be
reached from the source in the residual network of a maximum flow, then the steps of a residual path
add up to a direction in which the flow can be changed (`flow_direction`), and a small change
increases its value.
-/

namespace Topkis.NetworksPlanning

open Topkis.Lattices Topkis.SupermodularFunctions

variable {N : Type*}

/-! ### Flows -/

/-- The net flow out of a node. -/
def netOutflow [Fintype N] (φ : N → N → ℝ) (x : N) : ℝ := ∑ y, φ x y - ∑ y, φ y x

/-- A **flow** from `s` to `t`: it is nonnegative, respects the capacities, and is conserved at each
other node. Its value is `netOutflow φ s`. -/
def IsFlow [Fintype N] (c : N → N → ℝ) (s t : N) (φ : N → N → ℝ) : Prop :=
  (∀ x y, 0 ≤ φ x y ∧ φ x y ≤ c x y) ∧ ∀ x, x ≠ s → x ≠ t → netOutflow φ x = 0

/-- The **maximum flow value**. -/
noncomputable def maxFlowValue [Fintype N] (c : N → N → ℝ) (s t : N) : ℝ :=
  sSup ((fun φ => netOutflow φ s) '' {φ | IsFlow c s t φ})

/-- The net flow out of a set of nodes. -/
theorem sum_netOutflow [Fintype N] [DecidableEq N] (φ : N → N → ℝ) (X : Finset N) :
    ∑ x ∈ X, netOutflow φ x = edgeCapacity φ X Xᶜ - edgeCapacity φ Xᶜ X := by
  have h1 : ∑ x ∈ X, ∑ y, φ x y = ∑ x ∈ X, ∑ y ∈ X, φ x y + edgeCapacity φ X Xᶜ := by
    rw [edgeCapacity, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => (Finset.sum_add_sum_compl X _).symm
  have h2 : ∑ x ∈ X, ∑ y, φ y x = ∑ x ∈ X, ∑ y ∈ X, φ x y + edgeCapacity φ Xᶜ X := by
    rw [edgeCapacity, Finset.sum_comm (s := X) (t := X), Finset.sum_comm (s := Xᶜ) (t := X),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => (Finset.sum_add_sum_compl X _).symm
  simp only [netOutflow, Finset.sum_sub_distrib]
  rw [h1, h2]
  ring

/-- The value of a flow is the net flow across any cut. -/
theorem flow_value_eq [Fintype N] [DecidableEq N] {c φ : N → N → ℝ} {s t : N} (h : IsFlow c s t φ)
    {X : Finset N} (hX : IsCut s t X) :
    netOutflow φ s = edgeCapacity φ X Xᶜ - edgeCapacity φ Xᶜ X := by
  rw [← sum_netOutflow]
  refine (Finset.sum_eq_single_of_mem s hX.1 fun x hx hxs => h.2 x hxs fun hxt => ?_).symm
  exact hX.2 (hxt ▸ hx)

/-- The value of a flow is at most the capacity of any cut. -/
theorem flow_value_le_cut [Fintype N] [DecidableEq N] {c φ : N → N → ℝ} {s t : N}
    (h : IsFlow c s t φ) {X : Finset N} (hX : IsCut s t X) : netOutflow φ s ≤ cutCapacity c X := by
  rw [flow_value_eq h hX]
  have h1 : edgeCapacity φ X Xᶜ ≤ cutCapacity c X :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => (h.1 x y).2
  have h2 := edgeCapacity_nonneg (fun x y => (h.1 x y).1) Xᶜ X
  linarith

/-! ### Augmentation -/

/-- One unit of flow on the edge from `y` to `z`. -/
def unitFlow [DecidableEq N] (y z a b : N) : ℝ := if a = y ∧ b = z then 1 else 0

/-- The net outflow of a unit of flow. -/
theorem netOutflow_unitFlow [Fintype N] [DecidableEq N] (y z x : N) :
    netOutflow (unitFlow y z) x = (if x = y then 1 else 0) - if x = z then 1 else 0 := by
  unfold netOutflow unitFlow
  congr 1
  · by_cases h : x = y <;> simp [h]
  · by_cases h : x = z <;> simp [h]

/-- The net outflow is linear in the flow. -/
theorem netOutflow_add_mul [Fintype N] (φ ψ : N → N → ℝ) (r : ℝ) (x : N) :
    netOutflow (fun a b => φ a b + r * ψ a b) x = netOutflow φ x + r * netOutflow ψ x := by
  simp only [netOutflow, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- A step in the **residual network** of the flow `φ`: the flow from `x` to `y` can be increased or
the flow from `y` to `x` can be reduced. -/
def residualStep (c φ : N → N → ℝ) (x y : N) : Prop := φ x y < c x y ∨ 0 < φ y x

/-- If `x` can be reached from `s` in the residual network, then there is a direction in which the
flow can be changed, and which moves one unit from `s` to `x`. -/
theorem flow_direction [Fintype N] [DecidableEq N] {c φ : N → N → ℝ} {s x : N}
    (h : Relation.ReflTransGen (residualStep c φ) s x) :
    ∃ d : N → N → ℝ, (∀ a b, φ a b = 0 → 0 ≤ d a b) ∧ (∀ a b, φ a b = c a b → d a b ≤ 0) ∧
      ∀ z, netOutflow d z = (if z = s then 1 else 0) - if z = x then 1 else 0 := by
  induction h with
  | refl =>
    exact ⟨fun _ _ => 0, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl, fun z => by simp [netOutflow]⟩
  | @tail y z _ hyz ih =>
    obtain ⟨d, h1, h2, h3⟩ := ih
    rcases hyz with hyz | hyz
    · refine ⟨fun a b => d a b + 1 * unitFlow y z a b, fun a b hab => ?_, fun a b hab => ?_,
        fun w => ?_⟩
      · have := h1 a b hab
        simp only [unitFlow]
        split_ifs <;> linarith
      · simp only [unitFlow]
        split_ifs with h
        · rw [h.1, h.2] at hab
          exact absurd hab hyz.ne
        · linarith [h2 a b hab]
      · rw [netOutflow_add_mul, h3, netOutflow_unitFlow]
        ring
    · refine ⟨fun a b => d a b + -1 * unitFlow z y a b, fun a b hab => ?_, fun a b hab => ?_,
        fun w => ?_⟩
      · simp only [unitFlow]
        split_ifs with h
        · rw [h.1, h.2] at hab
          exact absurd hab hyz.ne'
        · linarith [h1 a b hab]
      · have := h2 a b hab
        simp only [unitFlow]
        split_ifs <;> linarith
      · rw [netOutflow_add_mul, h3, netOutflow_unitFlow]
        ring

/-- If the sink can be reached from the source in the residual network, then the value of the flow
can be increased. -/
theorem flow_augment [Fintype N] {c φ : N → N → ℝ} {s t : N} (hst : s ≠ t)
    (hφ : IsFlow c s t φ) (h : Relation.ReflTransGen (residualStep c φ) s t) :
    ∃ ψ, IsFlow c s t ψ ∧ netOutflow φ s < netOutflow ψ s := by
  classical
  obtain ⟨d, h1, h2, h3⟩ := flow_direction h
  have hcont : ∀ a b, Filter.Tendsto (fun ε : ℝ => φ a b + ε * d a b)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ a b)) := fun a b => by
    have : Continuous fun ε : ℝ => φ a b + ε * d a b := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ a b, 0 ≤ φ a b + ε * d a b ∧ φ a b + ε * d a b ≤ c a b := by
    refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b =>
      Filter.Eventually.and ?_ ?_
    · rcases (hφ.1 a b).1.eq_or_lt with h4 | h4
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [← h4, zero_add]
        exact mul_nonneg (Set.mem_Ioi.1 hε).le (h1 a b h4.symm)
      · exact ((hcont a b).eventually (lt_mem_nhds h4)).mono fun _ h => h.le
    · rcases (hφ.1 a b).2.eq_or_lt with h4 | h4
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have := mul_nonpos_of_nonneg_of_nonpos (Set.mem_Ioi.1 hε).le (h2 a b h4)
        linarith
      · exact ((hcont a b).eventually (gt_mem_nhds h4)).mono fun _ h => h.le
  obtain ⟨ε, h4, h5⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨fun a b => φ a b + ε * d a b, ⟨h4, fun x hxs hxt => ?_⟩, ?_⟩
  · rw [netOutflow_add_mul, hφ.2 x hxs hxt, h3]
    simp [hxs, hxt]
  · rw [netOutflow_add_mul, h3]
    simp only [hst, ↓reduceIte, sub_zero, mul_one]
    linarith [show (0 : ℝ) < ε from h5]

/-! ### The theorem -/

/-- There is a flow of maximum value. -/
theorem exists_max_flow [Fintype N] {c : N → N → ℝ} (hc : ∀ x y, 0 ≤ c x y) (s t : N) :
    ∃ φ, IsFlow c s t φ ∧ ∀ ψ, IsFlow c s t ψ → netOutflow ψ s ≤ netOutflow φ s := by
  have hcont : ∀ x, Continuous fun φ : N → N → ℝ => netOutflow φ x := fun x => by
    unfold netOutflow
    fun_prop
  have hK : IsCompact {φ | IsFlow c s t φ} := by
    have h : {φ | IsFlow c s t φ} = Set.Icc 0 c ∩
        ⋂ x, ⋂ _ : x ≠ s, ⋂ _ : x ≠ t, {φ | netOutflow φ x = 0} := by
      ext φ
      simp only [IsFlow, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_Icc]
      exact and_congr_left fun _ =>
        ⟨fun h => ⟨fun x y => (h x y).1, fun x y => (h x y).2⟩, fun h x y => ⟨h.1 x y, h.2 x y⟩⟩
    rw [h]
    exact isCompact_Icc.inter_right (isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_eq (hcont x) continuous_const)
  obtain ⟨φ, hφ, hmax⟩ := hK.exists_isMaxOn
    ⟨0, fun x y => ⟨le_rfl, hc x y⟩, fun x _ _ => by simp [netOutflow]⟩ (hcont s).continuousOn
  exact ⟨φ, hφ, fun ψ hψ => hmax hψ⟩

/-- **Maximum flow and minimum cut** (Topkis, p. 143: the minimum cut problem is the dual of the
maximum flow problem): the maximum value of a flow is attained and equals the minimum capacity of a
cut. -/
theorem claim_3_7_max_flow_min_cut [Fintype N] [DecidableEq N] {c : N → N → ℝ}
    (hc : ∀ x y, 0 ≤ c x y) {s t : N} (hst : s ≠ t) :
    IsGreatest ((fun φ => netOutflow φ s) '' {φ | IsFlow c s t φ}) (minCutValue c s t) := by
  classical
  obtain ⟨φ, hφ, hmax⟩ := exists_max_flow hc s t
  have hnr : ¬Relation.ReflTransGen (residualStep c φ) s t := fun h => by
    obtain ⟨ψ, hψ, hlt⟩ := flow_augment hst hφ h
    exact absurd (hmax ψ hψ) (not_le.2 hlt)
  obtain ⟨X, hXdef⟩ : ∃ X : Finset N,
      ∀ x, x ∈ X ↔ Relation.ReflTransGen (residualStep c φ) s x :=
    ⟨Finset.univ.filter fun x => Relation.ReflTransGen (residualStep c φ) s x, fun x => by simp⟩
  have hX : IsCut s t X := ⟨(hXdef s).2 .refl, fun h => hnr ((hXdef t).1 h)⟩
  have hstep : ∀ x ∈ X, ∀ y ∈ Xᶜ, φ x y = c x y ∧ φ y x = 0 := fun x hx y hy => by
    have h1 : ¬residualStep c φ x y := fun h =>
      Finset.mem_compl.1 hy ((hXdef y).2 (((hXdef x).1 hx).tail h))
    rw [residualStep, not_or, not_lt, not_lt] at h1
    exact ⟨le_antisymm (hφ.1 x y).2 h1.1, le_antisymm h1.2 (hφ.1 y x).1⟩
  have hval : netOutflow φ s = cutCapacity c X := by
    have h1 : edgeCapacity φ X Xᶜ = cutCapacity c X :=
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => (hstep x hx y hy).1
    have h2 : edgeCapacity φ Xᶜ X = 0 :=
      Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun x hx => (hstep x hx y hy).2
    rw [flow_value_eq hφ hX, h1, h2, sub_zero]
  have hXmin : X ∈ minCuts c s t := ⟨hX, fun Y hY => hval ▸ flow_value_le_cut hφ hY⟩
  rw [minCutValue_eq hXmin, ← hval]
  exact ⟨⟨φ, hφ, rfl⟩, by rintro _ ⟨ψ, hψ, rfl⟩; exact hmax ψ hψ⟩

/-- The maximum flow value is the minimum cut capacity. -/
theorem maxFlowValue_eq [Fintype N] [DecidableEq N] {c : N → N → ℝ} (hc : ∀ x y, 0 ≤ c x y)
    {s t : N} (hst : s ≠ t) : maxFlowValue c s t = minCutValue c s t :=
  (claim_3_7_max_flow_min_cut hc hst).csSup_eq

/-! ### Complements and substitutes in the maximum flow problem -/

/-- **Two edges leaving the source are substitutes** (Topkis, p. 145): the maximum flow value has
decreasing differences in each pair of distinct capacities of edges that leave the source. -/
theorem claim_3_7_flow_source_substitutes [Fintype N] [DecidableEq N] {c : N → N → ℝ}
    (hc : ∀ x y, 0 ≤ c x y) {s t : N} (hst : s ≠ t) {b : N → ℝ} (hb : 0 ≤ b) :
    DecreasingDiffPiOn (fun a : N → ℝ => maxFlowValue (paramCapacity c s t a b) s t)
      {a | 0 ≤ a} := by
  intro i j hij z x y u v hxy huv h1 h2 h3 h4
  have h := claim_3_7_source_substitutes hc hst b hij z hxy huv trivial trivial trivial trivial
  dsimp only at h ⊢
  rwa [maxFlowValue_eq (paramCapacity_nonneg hc s t h1 hb) hst,
    maxFlowValue_eq (paramCapacity_nonneg hc s t h2 hb) hst,
    maxFlowValue_eq (paramCapacity_nonneg hc s t h3 hb) hst,
    maxFlowValue_eq (paramCapacity_nonneg hc s t h4 hb) hst]

/-- **Two edges entering the sink are substitutes** (Topkis, p. 145): the maximum flow value has
decreasing differences in each pair of distinct capacities of edges that enter the sink. -/
theorem claim_3_7_flow_sink_substitutes [Fintype N] [DecidableEq N] {c : N → N → ℝ}
    (hc : ∀ x y, 0 ≤ c x y) {s t : N} (hst : s ≠ t) {a : N → ℝ} (ha : 0 ≤ a) :
    DecreasingDiffPiOn (fun b : N → ℝ => maxFlowValue (paramCapacity c s t a b) s t)
      {b | 0 ≤ b} := by
  intro i j hij z x y u v hxy huv h1 h2 h3 h4
  have h := claim_3_7_sink_substitutes hc hst a hij z hxy huv trivial trivial trivial trivial
  dsimp only at h ⊢
  rwa [maxFlowValue_eq (paramCapacity_nonneg hc s t ha h1) hst,
    maxFlowValue_eq (paramCapacity_nonneg hc s t ha h2) hst,
    maxFlowValue_eq (paramCapacity_nonneg hc s t ha h3) hst,
    maxFlowValue_eq (paramCapacity_nonneg hc s t ha h4) hst]

/-- **An edge leaving the source and an edge entering the sink are complements** (Topkis, p. 145):
the maximum flow value has increasing differences in the two groups of capacities. -/
theorem claim_3_7_flow_complements [Fintype N] [DecidableEq N] {c : N → N → ℝ}
    (hc : ∀ x y, 0 ≤ c x y) {s t : N} (hst : s ≠ t) :
    IncreasingDiffOn (fun a b : N → ℝ => maxFlowValue (paramCapacity c s t a b) s t)
      ({a | 0 ≤ a} ×ˢ {b | 0 ≤ b}) := by
  intro a a' b b' ha hb h1 h2 h3 h4
  have h := claim_3_7_source_sink_complements hc hst ha hb trivial trivial trivial trivial
  dsimp only at h ⊢
  rwa [maxFlowValue_eq (paramCapacity_nonneg hc s t h1.1 h1.2) hst,
    maxFlowValue_eq (paramCapacity_nonneg hc s t h2.1 h2.2) hst,
    maxFlowValue_eq (paramCapacity_nonneg hc s t h3.1 h3.2) hst,
    maxFlowValue_eq (paramCapacity_nonneg hc s t h4.1 h4.2) hst]

end Topkis.NetworksPlanning

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Maximum closures and the selection network

Topkis, *Supermodularity and Complementarity*, Section 3.7.2, pp. 146-148.

* `IsClosure A X`, `closureWeight w X`, `maxClosures A w`, `maxClosureWeight A w`: the maximum
  closure problem in a network with nodes `V`, edge relation `A` and node weights `w`.
* `addSource X`, `selectionNetwork r b`: the capacitated network on `V` with an additional source
  and an additional sink, used for closures (with `b = closureCost A γ`) and for the selection
  problem of Section 3.7.3 (with the costs `b` of that problem). The nodes are `V ⊕ Bool`; the
  source is `Sum.inr false` and the sink `Sum.inr true`.
* `selectionProfit r b X`: the profit `F(X)` of the selection problem; `selection_cut_capacity` is
  equation (3.7.1).
* `lemma_3_7_3_a`, `lemma_3_7_3_b`, `lemma_3_7_3_c`, `theorem_3_7_3`, `theorem_3_7_4`.
-/

namespace Topkis.NetworksPlanning

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

variable {V : Type*}

/-! ### Closures -/

/-- A **closure** in the network with edge relation `A`: a set of nodes that contains the end of
each edge that starts in it (Topkis, p. 146). -/
def IsClosure (A : V → V → Prop) (X : Finset V) : Prop := ∀ x ∈ X, ∀ y, A x y → y ∈ X

/-- The weight `w(X)` of a set of nodes (Topkis, p. 146). -/
def closureWeight (w : V → ℝ) (X : Finset V) : ℝ := ∑ x ∈ X, w x

/-- The collection of **maximum closures** (Topkis, p. 146). -/
def maxClosures (A : V → V → Prop) (w : V → ℝ) : Set (Finset V) :=
  argmaxOn (closureWeight w) {X | IsClosure A X}

/-- The maximum weight of a closure. -/
noncomputable def maxClosureWeight (A : V → V → Prop) (w : V → ℝ) : ℝ :=
  sSup (closureWeight w '' {X | IsClosure A X})

/-- The empty set is a closure. -/
theorem isClosure_empty (A : V → V → Prop) : IsClosure A ∅ := fun _ h =>
  absurd h (Finset.notMem_empty _)

/-- The union and the intersection of two closures are closures (Topkis, p. 146). -/
theorem claim_3_7_closures_sublattice [DecidableEq V] (A : V → V → Prop) :
    IsSublattice {X | IsClosure A X} := by
  constructor
  · intro X hX Y hY x hx y hxy
    rcases Finset.mem_union.1 hx with h | h
    · exact Finset.mem_union_left _ (hX x h y hxy)
    · exact Finset.mem_union_right _ (hY x h y hxy)
  · intro X hX Y hY x hx y hxy
    have h := Finset.mem_inter.1 hx
    exact Finset.mem_inter.2 ⟨hX x h.1 y hxy, hY x h.2 y hxy⟩

/-- There is a maximum closure. -/
theorem maxClosures_nonempty [Finite V] (A : V → V → Prop) (w : V → ℝ) :
    (maxClosures A w).Nonempty := by
  have := Fintype.ofFinite V
  obtain ⟨X, hX, h⟩ := Set.exists_max_image {X | IsClosure A X} (closureWeight w) (Set.toFinite _)
    ⟨∅, isClosure_empty A⟩
  exact ⟨X, hX, h⟩

/-- The maximum weight is the weight of each maximum closure. -/
theorem maxClosureWeight_eq {A : V → V → Prop} {w : V → ℝ} {X : Finset V}
    (hX : X ∈ maxClosures A w) : maxClosureWeight A w = closureWeight w X :=
  IsGreatest.csSup_eq ⟨⟨X, hX.1, rfl⟩, by rintro _ ⟨Y, hY, rfl⟩; exact hX.2 Y hY⟩

/-- The maximum weight of a closure is attained. -/
theorem maxClosureWeight_isGreatest [Finite V] (A : V → V → Prop) (w : V → ℝ) :
    IsGreatest (closureWeight w '' {X | IsClosure A X}) (maxClosureWeight A w) := by
  obtain ⟨X, hX⟩ := maxClosures_nonempty A w
  rw [maxClosureWeight_eq hX]
  exact ⟨⟨X, hX.1, rfl⟩, by rintro _ ⟨Y, hY, rfl⟩; exact hX.2 Y hY⟩

/-! ### The selection problem and its network -/

/-- The **profit** `F(X)` of the selection problem (Topkis, p. 148): the returns `r` of the selected
activities minus the costs `b x y` for `x` selected and `y` not selected. -/
def selectionProfit [Fintype V] [DecidableEq V] (r : V → ℝ) (b : V → V → ℝ) (X : Finset V) : ℝ :=
  ∑ x ∈ X, r x - edgeCapacity b X Xᶜ

/-- The **corresponding capacitated network** (Topkis, pp. 147-148): capacity `r x` from the source
to `x` if `r x > 0`, capacity `-r x` from `x` to the sink if `r x < 0`, capacity `b x y` between the
nodes of `V`, and capacity `0` on the other edges. -/
noncomputable def selectionNetwork (r : V → ℝ) (b : V → V → ℝ) : V ⊕ Bool → V ⊕ Bool → ℝ
  | Sum.inr false, Sum.inl x => if 0 < r x then r x else 0
  | Sum.inl x, Sum.inr true => if r x < 0 then -r x else 0
  | Sum.inl x, Sum.inl y => b x y
  | _, _ => 0

/-- The set `X ∪ {s}` of nodes of the corresponding network. -/
def addSource [DecidableEq V] (X : Finset V) : Finset (V ⊕ Bool) :=
  insert (Sum.inr false) (X.map Function.Embedding.inl)

/-- The nodes of `V` in `X ∪ {s}`. -/
theorem inl_mem_addSource [DecidableEq V] {X : Finset V} {x : V} :
    (Sum.inl x : V ⊕ Bool) ∈ addSource X ↔ x ∈ X := by
  simp [addSource]

/-- The source is in `X ∪ {s}`. -/
theorem source_mem_addSource [DecidableEq V] (X : Finset V) :
    (Sum.inr false : V ⊕ Bool) ∈ addSource X := Finset.mem_insert_self _ _

/-- The sink is not in `X ∪ {s}`. -/
theorem sink_notMem_addSource [DecidableEq V] (X : Finset V) :
    (Sum.inr true : V ⊕ Bool) ∉ addSource X := by
  simp [addSource]

/-- `X ∪ {s}` is a cut. -/
theorem addSource_isCut [DecidableEq V] (X : Finset V) :
    IsCut (Sum.inr false : V ⊕ Bool) (Sum.inr true) (addSource X) :=
  ⟨source_mem_addSource X, sink_notMem_addSource X⟩

/-- Each cut is `X ∪ {s}` for some set `X` of nodes of `V`. -/
theorem cut_eq_addSource [Finite V] [DecidableEq V] {Z : Finset (V ⊕ Bool)}
    (hZ : IsCut (Sum.inr false) (Sum.inr true) Z) : ∃ X : Finset V, Z = addSource X := by
  have := Fintype.ofFinite V
  refine ⟨Finset.univ.filter fun x => Sum.inl x ∈ Z, ?_⟩
  ext z
  rcases z with x | (_ | _)
  · rw [inl_mem_addSource, Finset.mem_filter]
    exact (and_iff_right (Finset.mem_univ x)).symm
  · exact iff_of_true hZ.1 (source_mem_addSource _)
  · exact iff_of_false hZ.2 (sink_notMem_addSource _)

/-- The capacities of the corresponding network are nonnegative. -/
theorem selectionNetwork_nonneg {r : V → ℝ} {b : V → V → ℝ} (hb : ∀ x y, 0 ≤ b x y) :
    ∀ x y, 0 ≤ selectionNetwork r b x y := by
  rintro (x | (_ | _)) (y | (_ | _)) <;> simp only [selectionNetwork, le_refl]
  · exact hb x y
  · split_ifs with h
    · linarith
    · exact le_rfl
  · split_ifs with h
    · exact h.le
    · exact le_rfl

/-- **Equation (3.7.1)** (Topkis, p. 148), first expression: the capacity of the cut `X ∪ {s}`. -/
theorem claim_3_7_equation_1_sums [Fintype V] [DecidableEq V] (r : V → ℝ) (b : V → V → ℝ)
    (X : Finset V) : cutCapacity (selectionNetwork r b) (addSource X) =
      ∑ x ∈ Xᶜ with 0 < r x, r x + ∑ x ∈ X with r x < 0, -r x + edgeCapacity b X Xᶜ := by
  have h1 : ∑ x ∈ Xᶜ with 0 < r x, r x = ∑ x, if x ∉ X then if 0 < r x then r x else 0 else 0 := by
    simp only [← Finset.mem_compl]
    rw [Finset.sum_filter, Finset.sum_ite_mem, Finset.univ_inter]
  have h2 : ∑ x ∈ X with r x < 0, -r x = ∑ x, if x ∈ X then if r x < 0 then -r x else 0 else 0 := by
    rw [Finset.sum_filter, Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, h2, edgeCapacity_eq_sum, cutCapacity_eq_sum, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, inl_mem_addSource, source_mem_addSource,
    sink_notMem_addSource, selectionNetwork, Finset.mem_compl, not_true_eq_false, not_false_eq_true,
    and_true, true_and, and_false, false_and, ↓reduceIte, Finset.sum_add_distrib,
    Finset.sum_const_zero, add_zero, zero_add, ite_self]
  ring

/-- **Equation (3.7.1)** (Topkis, p. 148): the capacity of the cut `X ∪ {s}` is the sum of the
positive returns minus the profit `F(X)`. -/
theorem claim_3_7_equation_1 [Fintype V] [DecidableEq V] (r : V → ℝ) (b : V → V → ℝ)
    (X : Finset V) : cutCapacity (selectionNetwork r b) (addSource X) =
      ∑ x with 0 < r x, r x - selectionProfit r b X := by
  rw [claim_3_7_equation_1_sums, selectionProfit]
  have h1 : ∑ x with 0 < r x, r x = ∑ x ∈ X with 0 < r x, r x + ∑ x ∈ Xᶜ with 0 < r x, r x := by
    simp only [Finset.sum_filter]
    exact (Finset.sum_add_sum_compl X _).symm
  have h2 : ∑ x ∈ X, r x = ∑ x ∈ X with 0 < r x, r x - ∑ x ∈ X with r x < 0, -r x := by
    simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases lt_trichotomy (r x) 0 with h | h | h
    · simp [h, h.le]
    · simp [h]
    · simp [h, not_lt.2 h.le]
  rw [h1, h2]
  ring

/-! ### Lemma 3.7.3 -/

open Classical in
/-- The capacities between the nodes of `V` in Picard's construction (Topkis, p. 147): `γ` on the
edges in `A` and `0` on the others. -/
noncomputable def closureCost (A : V → V → Prop) (γ : ℝ) (x y : V) : ℝ := if A x y then γ else 0

/-- The capacities `closureCost A γ` are nonnegative. -/
theorem closureCost_nonneg (A : V → V → Prop) {γ : ℝ} (hγ : 0 ≤ γ) (x y : V) :
    0 ≤ closureCost A γ x y := by
  unfold closureCost
  split_ifs
  exacts [hγ, le_rfl]

/-- No edge leaves a closure. -/
theorem closureCost_closure [Fintype V] [DecidableEq V] {A : V → V → Prop} (γ : ℝ) {X : Finset V}
    (hX : IsClosure A X) : edgeCapacity (closureCost A γ) X Xᶜ = 0 :=
  Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => by
    have : ¬A x y := fun h => Finset.mem_compl.1 hy (hX x hx y h)
    simp only [closureCost, this, ↓reduceIte]

/-- **Lemma 3.7.3(b)** (Topkis, p. 147): if `X` is a closure, then the capacity of the cut `X ∪ {s}`
in the corresponding network is the sum of the positive weights minus `w(X)`. -/
theorem lemma_3_7_3_b [Fintype V] [DecidableEq V] {A : V → V → Prop} (w : V → ℝ) (γ : ℝ)
    {X : Finset V} (hX : IsClosure A X) :
    cutCapacity (selectionNetwork w (closureCost A γ)) (addSource X) =
      ∑ x with 0 < w x, w x - closureWeight w X := by
  rw [claim_3_7_equation_1, selectionProfit, closureCost_closure γ hX, sub_zero, closureWeight]

/-- **Lemma 3.7.3(a)** (Topkis, p. 147): for `γ > ∑ abs (w x)`, a set `X` of nodes is a closure if
and only if the capacity of the cut `X ∪ {s}` in the corresponding network is less than `γ`. -/
theorem lemma_3_7_3_a [Fintype V] [DecidableEq V] (A : V → V → Prop) {w : V → ℝ} {γ : ℝ}
    (hγ : ∑ x, |w x| < γ) (X : Finset V) :
    IsClosure A X ↔ cutCapacity (selectionNetwork w (closureCost A γ)) (addSource X) < γ := by
  have hγ0 : 0 ≤ γ := (Finset.sum_nonneg fun x _ => abs_nonneg (w x)).trans hγ.le
  rw [claim_3_7_equation_1_sums]
  constructor
  · intro hX
    rw [closureCost_closure γ hX, add_zero]
    refine lt_of_le_of_lt ?_ hγ
    rw [← Finset.sum_add_sum_compl X, add_comm]
    refine add_le_add ?_ ?_
    · rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs
      exacts [neg_le_abs (w x), abs_nonneg _]
    · rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs
      exacts [le_abs_self (w x), abs_nonneg _]
  · intro h x hx y hxy
    by_contra hy
    have h1 : γ ≤ edgeCapacity (closureCost A γ) X Xᶜ := by
      have h2 : closureCost A γ x y = γ := by simp only [closureCost, hxy, ↓reduceIte]
      calc γ = closureCost A γ x y := h2.symm
        _ ≤ ∑ y ∈ Xᶜ, closureCost A γ x y :=
          Finset.single_le_sum (fun z _ => closureCost_nonneg A hγ0 x z) (Finset.mem_compl.2 hy)
        _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y ∈ Xᶜ, closureCost A γ x y)
          (fun z _ => Finset.sum_nonneg fun y _ => closureCost_nonneg A hγ0 z y) hx
    have h3 : 0 ≤ ∑ x ∈ Xᶜ with 0 < w x, w x :=
      Finset.sum_nonneg fun x hx => (Finset.mem_filter.1 hx).2.le
    have h4 : 0 ≤ ∑ x ∈ X with w x < 0, -w x :=
      Finset.sum_nonneg fun x hx => (neg_pos.2 (Finset.mem_filter.1 hx).2).le
    linarith

/-- **Lemma 3.7.3(c)** (Topkis, p. 147): for `γ > ∑ abs (w x)`, a set `X` is a maximum closure if
and only if `X ∪ {s}` is a minimum cut in the corresponding network. -/
theorem lemma_3_7_3_c [Fintype V] [DecidableEq V] (A : V → V → Prop) {w : V → ℝ} {γ : ℝ}
    (hγ : ∑ x, |w x| < γ) (X : Finset V) :
    X ∈ maxClosures A w ↔ addSource X ∈
      minCuts (selectionNetwork w (closureCost A γ)) (Sum.inr false) (Sum.inr true) := by
  constructor
  · rintro ⟨hX, hmax⟩
    refine ⟨addSource_isCut X, fun Z hZ => ?_⟩
    obtain ⟨Y, rfl⟩ := cut_eq_addSource hZ
    by_cases hY : IsClosure A Y
    · rw [lemma_3_7_3_b w γ hX, lemma_3_7_3_b w γ hY]
      linarith [hmax Y hY]
    · have h1 := (lemma_3_7_3_a A hγ X).1 hX
      have h2 := not_lt.1 ((lemma_3_7_3_a A hγ Y).not.1 hY)
      exact h1.le.trans h2
  · rintro ⟨-, hmin⟩
    have h1 := (lemma_3_7_3_a A hγ ∅).1 (isClosure_empty A)
    have hX : IsClosure A X :=
      (lemma_3_7_3_a A hγ X).2 ((hmin _ (addSource_isCut ∅)).trans_lt h1)
    refine ⟨hX, fun Y hY => ?_⟩
    have h2 := hmin _ (addSource_isCut Y)
    rw [lemma_3_7_3_b w γ hX, lemma_3_7_3_b w γ hY] at h2
    linarith

/-! ### Theorems 3.7.3 and 3.7.4 -/

/-- A sum of returns over a set is supermodular in the set and the vector of returns together. -/
theorem closureWeight_supermodular [Finite V] [DecidableEq V] (X Y : Finset V) (w w' : V → ℝ) :
    closureWeight w X + closureWeight w' Y ≤
      closureWeight (w ⊔ w') (X ∪ Y) + closureWeight (w ⊓ w') (X ∩ Y) := by
  have := Fintype.ofFinite V
  have h : ∀ (Z : Finset V) (u : V → ℝ), closureWeight u Z = ∑ x, if x ∈ Z then u x else 0 :=
    fun Z u => by rw [Finset.sum_ite_mem, Finset.univ_inter, closureWeight]
  simp only [h, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hX : x ∈ X <;> by_cases hY : x ∈ Y <;> simp [hX, hY]

/-- **Theorem 3.7.3** (Topkis, p. 148): the maximum weight of a closure is supermodular in the
vector of weights. -/
theorem theorem_3_7_3 [Finite V] (A : V → V → Prop) :
    SupermodularOn (maxClosureWeight A) Set.univ := by
  classical
  intro w _ w' _
  obtain ⟨X, hX⟩ := maxClosures_nonempty A w
  obtain ⟨Y, hY⟩ := maxClosures_nonempty A w'
  have h1 := (maxClosureWeight_isGreatest A (w ⊔ w')).2
    ⟨X ∪ Y, (claim_3_7_closures_sublattice A).supClosed hX.1 hY.1, rfl⟩
  have h2 := (maxClosureWeight_isGreatest A (w ⊓ w')).2
    ⟨X ∩ Y, (claim_3_7_closures_sublattice A).infClosed hX.1 hY.1, rfl⟩
  rw [maxClosureWeight_eq hX, maxClosureWeight_eq hY]
  linarith [closureWeight_supermodular X Y w w']

/-- The weights of the nodes are complements (Topkis, p. 147): the increase of the maximum weight of
a closure due to an increase of one weight is increasing in the other weights. -/
theorem claim_3_7_weights_complements [Finite V] [DecidableEq V] (A : V → V → Prop) :
    IncreasingDiffPiOn (maxClosureWeight A) Set.univ := theorem_2_6_1 (theorem_3_7_3 A)

/-- **Theorem 3.7.4** (Topkis, p. 148): the collection of maximum closures is nonempty and
increasing in the vector of weights. -/
theorem theorem_3_7_4 [Finite V] [DecidableEq V] (A : V → V → Prop) :
    (∀ w, (maxClosures A w).Nonempty) ∧ IncreasingCorrOn (maxClosures A) Set.univ := by
  refine ⟨maxClosures_nonempty A, fun w _ w' _ hw X hX Y hY => ?_⟩
  have h0 := closureWeight_supermodular Y X w' w
  rw [sup_eq_left.2 hw, inf_eq_right.2 hw, Finset.union_comm, Finset.inter_comm] at h0
  have hU := (claim_3_7_closures_sublattice A).supClosed hX.1 hY.1
  have hI := (claim_3_7_closures_sublattice A).infClosed hX.1 hY.1
  have h1 := hX.2 _ hI
  have h2 := hY.2 _ hU
  simp only [Finset.sup_eq_union, Finset.inf_eq_inter] at h1 h2 hU hI ⊢
  exact ⟨⟨hI, fun Z hZ => by linarith [hX.2 Z hZ]⟩, hU, fun Z hZ => by linarith [hY.2 Z hZ]⟩

end Topkis.NetworksPlanning

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The selection problem

Topkis, *Supermodularity and Complementarity*, Section 3.7.3, pp. 148-150: a firm selects a set of
activities with returns `r x` and pays `b x y ≥ 0` if it selects `x` but not `y`.

* `optimalSelections r b M` and `maxProfit r b M`: optimal selections from the set `M` of available
  activities, and their profit; `M = Finset.univ` is the problem of the book.
* `lemma_3_7_4`, `lemma_3_7_5`, `theorem_3_7_5`, `theorem_3_7_6` and the statements on the set of
  available activities.
* `claim_3_7_requirements`: requirements "`x` only with `y`" as large costs.
* `facilityValue`: the problem of Balinski and Rhys with projects and facilities;
  `claim_3_7_facilities` and `claim_3_7_facilities_closure` relate it to maximum closures.
-/

namespace Topkis.NetworksPlanning

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

variable {V : Type*}

/-! ### Lemmas 3.7.4 and 3.7.5 -/

/-- The collection of **optimal selections** from the available activities `M` (Topkis, pp. 148-149:
`M` is the whole set `N'`, or a subset `N''` of it). -/
def optimalSelections [Fintype V] [DecidableEq V] (r : V → ℝ) (b : V → V → ℝ) (M : Finset V) :
    Set (Finset V) := argmaxOn (selectionProfit r b) {X | X ⊆ M}

/-- The **maximum profit** when the activities in `M` are available. -/
noncomputable def maxProfit [Fintype V] [DecidableEq V] (r : V → ℝ) (b : V → V → ℝ)
    (M : Finset V) : ℝ := sSup (selectionProfit r b '' {X | X ⊆ M})

/-- The profit is supermodular in the selection and the returns together. -/
theorem selectionProfit_supermodular [Fintype V] [DecidableEq V] {b : V → V → ℝ}
    (hb : ∀ x y, 0 ≤ b x y) (X Y : Finset V) (r r' : V → ℝ) :
    selectionProfit r b X + selectionProfit r' b Y ≤
      selectionProfit (r ⊔ r') b (X ∪ Y) + selectionProfit (r ⊓ r') b (X ∩ Y) := by
  have h1 := closureWeight_supermodular X Y r r'
  have h2 := submodularOn_iff.1 (lemma_3_7_1_univ hb) (Set.mem_univ X) (Set.mem_univ Y)
  simp only [closureWeight, cutCapacity, Finset.sup_eq_union, Finset.inf_eq_inter] at h1 h2
  simp only [selectionProfit]
  linarith

/-- **Lemma 3.7.4** (Topkis, p. 149): the profit `F(X)` is supermodular in the set `X` of selected
activities. -/
theorem lemma_3_7_4 [Fintype V] [DecidableEq V] (r : V → ℝ) {b : V → V → ℝ}
    (hb : ∀ x y, 0 ≤ b x y) : SupermodularOn (selectionProfit r b) Set.univ := fun X _ Y _ => by
  have h := selectionProfit_supermodular hb X Y r r
  rwa [sup_idem, inf_idem] at h

/-- The activities are complementary (Topkis, p. 149): adding the activity `x` raises the profit by
more if another activity `y` has been added before. -/
theorem claim_3_7_activities_complements [Fintype V] [DecidableEq V] (r : V → ℝ) {b : V → V → ℝ}
    (hb : ∀ x y, 0 ≤ b x y) {X : Finset V} {x y : V} (hxy : x ≠ y) (hx : x ∉ X) :
    selectionProfit r b (insert x X) - selectionProfit r b X ≤
      selectionProfit r b (insert x (insert y X)) - selectionProfit r b (insert y X) := by
  have h := lemma_3_7_4 r hb (Set.mem_univ (insert x X)) (Set.mem_univ (insert y X))
  have h1 : insert x X ⊔ insert y X = insert x (insert y X) := by
    ext z
    simp only [Finset.sup_eq_union, Finset.mem_union, Finset.mem_insert]
    tauto
  have h2 : insert x X ⊓ insert y X = X := by
    ext z
    simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | h1, h2 | h2⟩
      · exact absurd h2 hxy
      · exact h2
      · exact h1
      · exact h1
    · exact fun h => ⟨Or.inr h, Or.inr h⟩
  rw [h1, h2] at h
  linarith

/-- There is an optimal selection. -/
theorem optimalSelections_nonempty [Fintype V] [DecidableEq V] (r : V → ℝ) (b : V → V → ℝ)
    (M : Finset V) : (optimalSelections r b M).Nonempty := by
  obtain ⟨X, hX, h⟩ := Set.exists_max_image {X | X ⊆ M} (selectionProfit r b) (Set.toFinite _)
    ⟨∅, Finset.empty_subset M⟩
  exact ⟨X, hX, h⟩

/-- The maximum profit is the profit of each optimal selection. -/
theorem maxProfit_eq [Fintype V] [DecidableEq V] {r : V → ℝ} {b : V → V → ℝ} {M X : Finset V}
    (hX : X ∈ optimalSelections r b M) : maxProfit r b M = selectionProfit r b X :=
  IsGreatest.csSup_eq ⟨⟨X, hX.1, rfl⟩, by rintro _ ⟨Y, hY, rfl⟩; exact hX.2 Y hY⟩

/-- No selection has a higher profit than `maxProfit`. -/
theorem le_maxProfit [Fintype V] [DecidableEq V] (r : V → ℝ) (b : V → V → ℝ) {M X : Finset V}
    (hX : X ⊆ M) : selectionProfit r b X ≤ maxProfit r b M := by
  obtain ⟨Y, hY⟩ := optimalSelections_nonempty r b M
  exact maxProfit_eq hY ▸ hY.2 X hX

/-- **Lemma 3.7.5** (Topkis, p. 149), first part: a set `X` of activities is an optimal selection if
and only if `X ∪ {s}` is a minimum cut in the corresponding capacitated network. -/
theorem lemma_3_7_5 [Fintype V] [DecidableEq V] (r : V → ℝ) (b : V → V → ℝ) (X : Finset V) :
    X ∈ optimalSelections r b Finset.univ ↔
      addSource X ∈ minCuts (selectionNetwork r b) (Sum.inr false) (Sum.inr true) := by
  constructor
  · rintro ⟨-, hmax⟩
    refine ⟨addSource_isCut X, fun Z hZ => ?_⟩
    obtain ⟨Y, rfl⟩ := cut_eq_addSource hZ
    rw [claim_3_7_equation_1, claim_3_7_equation_1]
    linarith [hmax Y (Finset.subset_univ Y)]
  · rintro ⟨-, hmin⟩
    refine ⟨Finset.subset_univ X, fun Y _ => ?_⟩
    have h := hmin _ (addSource_isCut Y)
    rw [claim_3_7_equation_1, claim_3_7_equation_1] at h
    linarith

/-- **Lemma 3.7.5** (Topkis, p. 149), second part: the maximum profit is the sum of the positive
returns minus the minimum cut capacity in the corresponding network. -/
theorem lemma_3_7_5_value [Fintype V] [DecidableEq V] (r : V → ℝ) (b : V → V → ℝ) :
    maxProfit r b Finset.univ = ∑ x with 0 < r x, r x -
      minCutValue (selectionNetwork r b) (Sum.inr false) (Sum.inr true) := by
  obtain ⟨X, hX⟩ := optimalSelections_nonempty r b Finset.univ
  rw [maxProfit_eq hX, minCutValue_eq ((lemma_3_7_5 r b X).1 hX), claim_3_7_equation_1]
  ring

/-! ### Theorems 3.7.5 and 3.7.6 -/

/-- The maximum profit is supermodular in the returns and the available activities together. -/
theorem maxProfit_supermodular [Fintype V] [DecidableEq V] {b : V → V → ℝ}
    (hb : ∀ x y, 0 ≤ b x y) (r r' : V → ℝ) (M M' : Finset V) :
    maxProfit r b M + maxProfit r' b M' ≤
      maxProfit (r ⊔ r') b (M ∪ M') + maxProfit (r ⊓ r') b (M ∩ M') := by
  obtain ⟨X, hX⟩ := optimalSelections_nonempty r b M
  obtain ⟨Y, hY⟩ := optimalSelections_nonempty r' b M'
  have h1 := le_maxProfit (r ⊔ r') b (Finset.union_subset_union hX.1 hY.1)
  have h2 := le_maxProfit (r ⊓ r') b (Finset.inter_subset_inter hX.1 hY.1)
  rw [maxProfit_eq hX, maxProfit_eq hY]
  linarith [selectionProfit_supermodular hb X Y r r']

/-- The optimal selections increase with the returns and the available activities together. -/
theorem optimalSelections_inducedLE [Fintype V] [DecidableEq V] {b : V → V → ℝ}
    (hb : ∀ x y, 0 ≤ b x y) {r r' : V → ℝ} (hr : r ≤ r') {M M' : Finset V} (hM : M ⊆ M') :
    InducedLE (optimalSelections r b M) (optimalSelections r' b M') := by
  intro X hX Y hY
  have h0 := selectionProfit_supermodular hb Y X r' r
  rw [sup_eq_left.2 hr, inf_eq_right.2 hr, Finset.union_comm, Finset.inter_comm] at h0
  have hU : X ∪ Y ⊆ M' := Finset.union_subset (hX.1.trans hM) hY.1
  have hI : X ∩ Y ⊆ M := Finset.inter_subset_left.trans hX.1
  have h1 := hX.2 _ hI
  have h2 := hY.2 _ hU
  simp only [Finset.sup_eq_union, Finset.inf_eq_inter]
  exact ⟨⟨hI, fun Z hZ => by linarith [hX.2 Z hZ]⟩, hU, fun Z hZ => by linarith [hY.2 Z hZ]⟩

/-- **Theorem 3.7.5** (Topkis, p. 149): the maximum profit is a supermodular function of the vector
of returns. -/
theorem theorem_3_7_5 [Fintype V] [DecidableEq V] {b : V → V → ℝ} (hb : ∀ x y, 0 ≤ b x y) :
    SupermodularOn (fun r => maxProfit r b Finset.univ) Set.univ := fun r _ r' _ => by
  have h := maxProfit_supermodular hb r r' Finset.univ Finset.univ
  rwa [Finset.union_self, Finset.inter_self] at h

/-- The returns of the activities are complements (Topkis, p. 149): the increase of the maximum
profit due to an increase of one return is increasing in the other returns. -/
theorem claim_3_7_returns_complements [Fintype V] [DecidableEq V] {b : V → V → ℝ}
    (hb : ∀ x y, 0 ≤ b x y) :
    IncreasingDiffPiOn (fun r : V → ℝ => maxProfit r b Finset.univ) Set.univ :=
  theorem_2_6_1 (theorem_3_7_5 hb)

/-- **Theorem 3.7.6** (Topkis, p. 149): the collection of optimal selections is nonempty and
increasing in the vector of returns. -/
theorem theorem_3_7_6 [Fintype V] [DecidableEq V] {b : V → V → ℝ} (hb : ∀ x y, 0 ≤ b x y) :
    (∀ r, (optimalSelections r b Finset.univ).Nonempty) ∧
      IncreasingCorrOn (fun r => optimalSelections r b Finset.univ) Set.univ :=
  ⟨fun r => optimalSelections_nonempty r b _,
    fun _ _ _ _ h => optimalSelections_inducedLE hb h subset_rfl⟩

/-- **Available activities** (Topkis, p. 149): the maximum profit is a supermodular function of the
set of available activities, and the collection of optimal selections is increasing in this set. -/
theorem claim_3_7_available_activities [Fintype V] [DecidableEq V] (r : V → ℝ) {b : V → V → ℝ}
    (hb : ∀ x y, 0 ≤ b x y) :
    SupermodularOn (maxProfit r b) Set.univ ∧
      IncreasingCorrOn (optimalSelections r b) Set.univ := by
  refine ⟨fun M _ M' _ => ?_, fun _ _ _ _ h => optimalSelections_inducedLE hb le_rfl h⟩
  have h := maxProfit_supermodular hb r r M M'
  rwa [sup_idem, inf_idem] at h

/-! ### Requirements -/

/-- **Requirements** (Topkis, pp. 149-150): suppose that activity `x` may be selected only together
with activity `y` for each pair in `W`. If `b'` agrees with `b` outside `W` and exceeds the sum of
the positive returns on `W`, then the selection problem with the costs `b'` and without the
requirement has the same optimal selections, with the same profits, as the problem with the costs
`b` and with the requirement. -/
theorem claim_3_7_requirements [Fintype V] [DecidableEq V] {r : V → ℝ} {b b' : V → V → ℝ}
    (hb : ∀ x y, 0 ≤ b x y) {W : V → V → Prop} (h1 : ∀ x y, ¬W x y → b' x y = b x y)
    (h2 : ∀ x y, W x y → ∑ z with 0 < r z, r z < b' x y) :
    optimalSelections r b' Finset.univ = argmaxOn (selectionProfit r b) {X | IsClosure W X} ∧
      ∀ X, IsClosure W X → selectionProfit r b' X = selectionProfit r b X := by
  have hpos : 0 ≤ ∑ z with 0 < r z, r z :=
    Finset.sum_nonneg fun z hz => (Finset.mem_filter.1 hz).2.le
  have hb' : ∀ x y, 0 ≤ b' x y := fun x y => by
    by_cases h : W x y
    · exact hpos.trans (h2 x y h).le
    · rw [h1 x y h]
      exact hb x y
  have hsame : ∀ X, IsClosure W X → selectionProfit r b' X = selectionProfit r b X := fun X hX => by
    have : edgeCapacity b' X Xᶜ = edgeCapacity b X Xᶜ :=
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy =>
        h1 x y fun h => Finset.mem_compl.1 hy (hX x hx y h)
    rw [selectionProfit, selectionProfit, this]
  have hneg : ∀ X, ¬IsClosure W X → selectionProfit r b' X < 0 := fun X hX => by
    unfold IsClosure at hX
    push Not at hX
    obtain ⟨x, hx, y, hxy, hy⟩ := hX
    have h3 : b' x y ≤ edgeCapacity b' X Xᶜ := calc
      b' x y ≤ ∑ y ∈ Xᶜ, b' x y :=
        Finset.single_le_sum (fun z _ => hb' x z) (Finset.mem_compl.2 hy)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y ∈ Xᶜ, b' x y)
        (fun z _ => Finset.sum_nonneg fun y _ => hb' z y) hx
    have h4 : ∑ x ∈ X, r x ≤ ∑ z with 0 < r z, r z := by
      rw [Finset.sum_filter]
      calc ∑ x ∈ X, r x ≤ ∑ x ∈ X, if 0 < r x then r x else 0 :=
            Finset.sum_le_sum fun x _ => by
              split_ifs with h
              · exact le_rfl
              · exact not_lt.1 h
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X) fun x _ _ => by
              split_ifs with h
              · exact h.le
              · exact le_rfl
    have h5 := h2 x y hxy
    rw [selectionProfit]
    linarith
  have hempty : selectionProfit r b' ∅ = 0 := by simp [selectionProfit, edgeCapacity]
  refine ⟨Set.ext fun X => ⟨?_, ?_⟩, hsame⟩
  · rintro ⟨-, hmax⟩
    have hX : IsClosure W X := by
      by_contra h
      have := hmax ∅ (Finset.empty_subset _)
      rw [hempty] at this
      exact absurd (hneg X h) (not_lt.2 this)
    refine ⟨hX, fun Y hY => ?_⟩
    rw [← hsame X hX, ← hsame Y hY]
    exact hmax Y (Finset.subset_univ Y)
  · rintro ⟨hX, hmax⟩
    refine ⟨Finset.subset_univ X, fun Y _ => ?_⟩
    rw [hsame X hX]
    by_cases hY : IsClosure W Y
    · rw [hsame Y hY]
      exact hmax Y hY
    · have h3 := hmax ∅ (isClosure_empty W)
      rw [← hsame ∅ (isClosure_empty W), hempty] at h3
      exact (hneg Y hY).le.trans h3

/-- The selection problem with requirements and without other costs is a maximum closure problem
(Picard; Topkis, p. 150). -/
theorem claim_3_7_requirements_closure [Fintype V] [DecidableEq V] (r : V → ℝ)
    (W : V → V → Prop) :
    argmaxOn (selectionProfit r fun _ _ => 0) {X | IsClosure W X} = maxClosures W r := by
  have h : selectionProfit r (fun _ _ => 0) = closureWeight r := by
    ext X
    simp [selectionProfit, closureWeight, edgeCapacity]
  rw [h, maxClosures]

/-! ### Projects and facilities -/

variable {P F : Type*}

/-- The requirement relation for projects `P` and facilities `F` (Balinski, Rhys; Topkis, p. 150):
project `p` needs facility `f` if `req p f`, and there are no other requirements. -/
def facilityRequirement (req : P → F → Prop) : P ⊕ F → P ⊕ F → Prop
  | Sum.inl p, Sum.inr f => req p f
  | _, _ => False

open Classical in
/-- The projects that can be carried out with the facilities in `Y`. -/
noncomputable def realizableProjects [Fintype P] (req : P → F → Prop) (Y : Finset F) : Finset P :=
  Finset.univ.filter fun p => ∀ f, req p f → f ∈ Y

/-- Membership in the set of projects that can be carried out. -/
theorem mem_realizableProjects [Fintype P] {req : P → F → Prop} {Y : Finset F} {p : P} :
    p ∈ realizableProjects req Y ↔ ∀ f, req p f → f ∈ Y := by
  simp [realizableProjects]

/-- The value of the projects that can be carried out with the facilities in `Y`, minus the costs of
these facilities (Topkis, p. 150). -/
noncomputable def facilityValue [Fintype P] (req : P → F → Prop) (v : P → ℝ) (k : F → ℝ)
    (Y : Finset F) : ℝ := ∑ p ∈ realizableProjects req Y, v p - ∑ f ∈ Y, k f

/-- The network of the special case is **bipartite** (Topkis, p. 150): in the network for the
requirements, without the source and the sink, each edge of positive capacity goes from a project to
a facility. -/
theorem claim_3_7_bipartite (req : P → F → Prop) (γ : ℝ) {x y : P ⊕ F}
    (h : 0 < closureCost (facilityRequirement req) γ x y) :
    ∃ p f, x = Sum.inl p ∧ y = Sum.inr f ∧ req p f := by
  have hA : facilityRequirement req x y := by
    by_contra hcon
    simp only [closureCost, hcon, ↓reduceIte, lt_irrefl] at h
  rcases x with p | f <;> rcases y with p' | f'
  · exact hA.elim
  · exact ⟨p, f', rfl, rfl, hA⟩
  · exact hA.elim
  · exact hA.elim

/-- The facilities in `Y` with the projects that they make possible form a closure, whose weight is
the value of `Y`. -/
theorem facility_closure [Fintype P] (req : P → F → Prop) (v : P → ℝ) (k : F → ℝ) (Y : Finset F) :
    IsClosure (facilityRequirement req) ((realizableProjects req Y).disjSum Y) ∧
      closureWeight (Sum.elim v fun f => -k f) ((realizableProjects req Y).disjSum Y) =
        facilityValue req v k Y := by
  constructor
  · rintro (p | f) hx (p' | f') hxy
    · exact hxy.elim
    · have h1 := Finset.inl_mem_disjSum.1 hx
      exact Finset.inr_mem_disjSum.2 (mem_realizableProjects.1 h1 f' hxy)
    · exact hxy.elim
    · exact hxy.elim
  · rw [closureWeight, Finset.sum_disjSum, facilityValue]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- With nonnegative project values the weight of a closure is at most the value of its facilities:
nothing is lost by carrying out all possible projects. -/
theorem facility_closure_le [Fintype P] {req : P → F → Prop} {v : P → ℝ} (hv : ∀ p, 0 ≤ v p)
    (k : F → ℝ) {X : Finset (P ⊕ F)} (hX : IsClosure (facilityRequirement req) X) :
    closureWeight (Sum.elim v fun f => -k f) X ≤ facilityValue req v k X.toRight := by
  have h1 : X = X.toLeft.disjSum X.toRight := Finset.toLeft_disjSum_toRight.symm
  have h2 : X.toLeft ⊆ realizableProjects req X.toRight := fun p hp =>
    mem_realizableProjects.2 fun f hf =>
      Finset.mem_toRight.2 (hX _ (Finset.mem_toLeft.1 hp) (Sum.inr f) hf)
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg (f := v) h2 fun p _ _ => hv p
  have h4 : closureWeight (Sum.elim v fun f => -k f) X =
      ∑ p ∈ X.toLeft, v p - ∑ f ∈ X.toRight, k f := by
    rw [closureWeight]
    conv_lhs => rw [h1]
    rw [Finset.sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [h4, facilityValue]
  linarith

/-- **Projects and facilities as a maximum closure problem** (Balinski, Rhys, Picard; Topkis,
p. 150): with nonnegative project values, a set `Y` of facilities maximizes the value of the
projects that it makes possible minus its cost if and only if `Y` with these projects is a maximum
closure for the requirements. -/
theorem claim_3_7_facilities [Fintype P] {req : P → F → Prop} {v : P → ℝ} (hv : ∀ p, 0 ≤ v p)
    (k : F → ℝ) (Y : Finset F) :
    (∀ Y', facilityValue req v k Y' ≤ facilityValue req v k Y) ↔
      (realizableProjects req Y).disjSum Y ∈
        maxClosures (facilityRequirement req) (Sum.elim v fun f => -k f) := by
  obtain ⟨h1, h2⟩ := facility_closure req v k Y
  constructor
  · intro h
    refine ⟨h1, fun X hX => ?_⟩
    rw [h2]
    exact (facility_closure_le hv k hX).trans (h _)
  · rintro ⟨-, h⟩ Y'
    obtain ⟨h3, h4⟩ := facility_closure req v k Y'
    rw [← h2, ← h4]
    exact h _ h3

/-- The facilities in any maximum closure are an optimal set of facilities, and the maximum weight
of a closure is the maximum value (Topkis, p. 150). With Lemma 3.7.3 the problem is also a minimum
cut problem, as shown by Balinski and Rhys. -/
theorem claim_3_7_facilities_closure [Fintype P] {req : P → F → Prop} {v : P → ℝ}
    (hv : ∀ p, 0 ≤ v p) (k : F → ℝ) {X : Finset (P ⊕ F)}
    (hX : X ∈ maxClosures (facilityRequirement req) (Sum.elim v fun f => -k f)) :
    (∀ Y, facilityValue req v k Y ≤ facilityValue req v k X.toRight) ∧
      facilityValue req v k X.toRight =
        maxClosureWeight (facilityRequirement req) (Sum.elim v fun f => -k f) := by
  have h1 := facility_closure_le hv k hX.1
  have h2 : ∀ Y, facilityValue req v k Y ≤ closureWeight (Sum.elim v fun f => -k f) X :=
      fun Y => by
    obtain ⟨h3, h4⟩ := facility_closure req v k Y
    exact h4 ▸ hX.2 _ h3
  exact ⟨fun Y => (h2 Y).trans h1, by
    rw [maxClosureWeight_eq hX]
    exact le_antisymm (h2 _) h1⟩

end Topkis.NetworksPlanning

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Equivalent combinatorial structures

Topkis, *Supermodularity and Complementarity*, Section 3.7.4, pp. 150-151 (Monma and Topkis):
`theorem_3_7_7`. Nonempty sublattices of the power set of a finite set, sets of maximizers of
supermodular functions, collections of minimum cuts and collections of maximum closures are the same
collections of sets.
-/

namespace Topkis.NetworksPlanning

open Topkis.Lattices Topkis.SupermodularFunctions

variable {V : Type*}

/-- `X ↦ X ∪ {s}` preserves unions. -/
theorem addSource_union [DecidableEq V] (X Y : Finset V) :
    addSource (X ∪ Y) = addSource X ∪ addSource Y := by
  ext z
  rcases z with x | (_ | _)
  · simp only [Finset.mem_union, inl_mem_addSource]
  · simp only [Finset.mem_union, source_mem_addSource, or_self]
  · simp only [Finset.mem_union, sink_notMem_addSource, or_self]

/-- `X ↦ X ∪ {s}` preserves intersections. -/
theorem addSource_inter [DecidableEq V] (X Y : Finset V) :
    addSource (X ∩ Y) = addSource X ∩ addSource Y := by
  ext z
  rcases z with x | (_ | _)
  · simp only [Finset.mem_inter, inl_mem_addSource]
  · simp only [Finset.mem_inter, source_mem_addSource, and_self]
  · simp only [Finset.mem_inter, sink_notMem_addSource, and_self]

/-- A nonempty collection of subsets of a finite set that contains the intersection of any two of
its members has a least member. -/
theorem exists_least_member [Finite V] [DecidableEq V] {L : Set (Finset V)} (hne : L.Nonempty)
    (hL : InfClosed L) : ∃ m ∈ L, ∀ X ∈ L, m ⊆ X := by
  have := Fintype.ofFinite V
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image L Finset.card (Set.toFinite L) hne
  refine ⟨m, hm, fun X hX => ?_⟩
  have h1 : m ∩ X ∈ L := hL hm hX
  exact Finset.inter_eq_left.1 (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hmin _ h1))

/-- A nonempty collection of subsets of a finite set that contains the union of any two of its
members has a greatest member. -/
theorem exists_greatest_member [Finite V] [DecidableEq V] {L : Set (Finset V)} (hne : L.Nonempty)
    (hL : SupClosed L) : ∃ m ∈ L, ∀ X ∈ L, X ⊆ m := by
  have := Fintype.ofFinite V
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image L Finset.card (Set.toFinite L) hne
  refine ⟨m, hm, fun X hX => ?_⟩
  have h1 : m ∪ X ∈ L := hL hm hX
  exact Finset.union_eq_left.1
    (Finset.eq_of_subset_of_card_le Finset.subset_union_left (hmax _ h1)).symm

/-- **Theorem 3.7.7, (a) implies (d)** (Topkis, p. 151): the closure problem that represents a
nonempty sublattice `L`. There is an edge from `x` to `y ≠ x` if some member of `L` contains `x` and
each member that contains `x` contains `y`. The weight is `1` on the intersection of all members,
`-1` outside their union, and `0` elsewhere. -/
theorem sublattice_eq_maxClosures [Finite V] [DecidableEq V] {L : Set (Finset V)}
    (hne : L.Nonempty) (hL : IsSublattice L) :
    ∃ (A : V → V → Prop) (w : V → ℝ), L = maxClosures A w := by
  obtain ⟨m, hm, hmle⟩ := exists_least_member hne hL.infClosed
  obtain ⟨M, hM, hleM⟩ := exists_greatest_member hne hL.supClosed
  have hw : ∀ X : Finset V, closureWeight
      (fun x => (if x ∈ m then 1 else 0) - if x ∈ M then (0 : ℝ) else 1) X =
        ((X ∩ m).card : ℝ) - ((X \ M).card : ℝ) := fun X => by
    rw [closureWeight, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
    · have : ∀ x, (if x ∈ M then (0 : ℝ) else 1) = if x ∉ M then 1 else 0 := fun x => by
        by_cases h : x ∈ M <;> simp [h]
      simp only [this]
      rw [Finset.sum_boole, Finset.sdiff_eq_filter]
  have hle : ∀ X : Finset V, closureWeight
      (fun x => (if x ∈ m then 1 else 0) - if x ∈ M then (0 : ℝ) else 1) X ≤ m.card := fun X => by
    rw [hw]
    have h1 : ((X ∩ m).card : ℝ) ≤ m.card :=
      Nat.cast_le.2 (Finset.card_le_card Finset.inter_subset_right)
    have h2 : (0 : ℝ) ≤ (X \ M).card := Nat.cast_nonneg _
    linarith
  have heq : ∀ X ∈ L, closureWeight
      (fun x => (if x ∈ m then 1 else 0) - if x ∈ M then (0 : ℝ) else 1) X = m.card :=
    fun X hX => by
      rw [hw, Finset.inter_eq_right.2 (hmle X hX), Finset.sdiff_eq_empty_iff_subset.2 (hleM X hX)]
      simp
  have hcl : ∀ X ∈ L, IsClosure
      (fun x y => y ≠ x ∧ (∃ Z ∈ L, x ∈ Z) ∧ ∀ Z ∈ L, x ∈ Z → y ∈ Z) X :=
    fun X hX x hx y hxy => hxy.2.2 X hX hx
  refine ⟨fun x y => y ≠ x ∧ (∃ Z ∈ L, x ∈ Z) ∧ ∀ Z ∈ L, x ∈ Z → y ∈ Z,
    fun x => (if x ∈ m then 1 else 0) - if x ∈ M then (0 : ℝ) else 1, Set.ext fun X => ⟨?_, ?_⟩⟩
  · exact fun hX => ⟨hcl X hX, fun Y _ => (hle Y).trans (heq X hX).ge⟩
  · rintro ⟨hX, hmax⟩
    have h1 := hmax m (hcl m hm)
    rw [heq m hm, hw] at h1
    have h2 : ((X ∩ m).card : ℝ) ≤ m.card :=
      Nat.cast_le.2 (Finset.card_le_card Finset.inter_subset_right)
    have h3 : (0 : ℝ) ≤ (X \ M).card := Nat.cast_nonneg _
    have h4 : X \ M = ∅ := Finset.card_eq_zero.1 (Nat.cast_eq_zero.1 (le_antisymm (by linarith) h3))
    have hXM : X ⊆ M := Finset.sdiff_eq_empty_iff_subset.1 h4
    have hmX : m ⊆ X := by
      have h5 : m.card ≤ (X ∩ m).card := Nat.cast_le.1 (by linarith : (m.card : ℝ) ≤ _)
      exact Finset.inter_eq_right.1 (Finset.eq_of_subset_of_card_le Finset.inter_subset_right h5)
    have key : ∀ S : Finset V, S ⊆ X → ∃ Z ∈ L, S ⊆ Z ∧ Z ⊆ X := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact fun _ => ⟨m, hm, Finset.empty_subset _, hmX⟩
      | insert x S _ ih =>
        intro hS
        obtain ⟨Z, hZ, h5, h6⟩ := ih ((Finset.subset_insert x S).trans hS)
        have hxX := hS (Finset.mem_insert_self x S)
        obtain ⟨B, ⟨hB, hxB⟩, hBle⟩ := exists_least_member (L := {Z | Z ∈ L ∧ x ∈ Z})
          ⟨M, hM, hXM hxX⟩ fun Y hY Y' hY' =>
            ⟨hL.infClosed hY.1 hY'.1, Finset.mem_inter.2 ⟨hY.2, hY'.2⟩⟩
        refine ⟨Z ∪ B, hL.supClosed hZ hB, ?_, Finset.union_subset h6 fun y hy => ?_⟩
        · exact Finset.insert_subset (Finset.mem_union_right _ hxB)
            (h5.trans Finset.subset_union_left)
        · rcases eq_or_ne y x with rfl | hyx
          · exact hxX
          · exact hX x hxX y ⟨hyx, ⟨M, hM, hXM hxX⟩, fun Z' hZ' hxZ' => hBle Z' ⟨hZ', hxZ'⟩ hy⟩
    obtain ⟨Z, hZ, h5, h6⟩ := key X subset_rfl
    exact Finset.Subset.antisymm h5 h6 ▸ hZ

/-- **Theorem 3.7.7** (Monma and Topkis; Topkis, pp. 150-151): for a collection `L` of subsets of a
finite set, the following are equivalent.
(a) `L` is a nonempty sublattice of the power set.
(b) `L` is the set of maximizers of a supermodular function on the power set.
(c) `L` is the collection of all minimum cuts, with the source deleted from each, in a capacitated
network whose nodes are the elements of the set, a source and a sink.
(d) `L` is the collection of maximum closures of a network whose nodes are the elements of the set.
The book assumes that the set has at least two elements, which is not needed. -/
theorem theorem_3_7_7 [Fintype V] [DecidableEq V] (L : Set (Finset V)) :
    List.TFAE [L.Nonempty ∧ IsSublattice L,
      ∃ f : Finset V → ℝ, SupermodularOn f Set.univ ∧ L = argmaxOn f Set.univ,
      ∃ c : V ⊕ Bool → V ⊕ Bool → ℝ, (∀ x y, 0 ≤ c x y) ∧
        L = {X | addSource X ∈ minCuts c (Sum.inr false) (Sum.inr true)},
      ∃ (A : V → V → Prop) (w : V → ℝ), L = maxClosures A w] := by
  tfae_have 1 → 4 := fun h => sublattice_eq_maxClosures h.1 h.2
  tfae_have 4 → 3 := by
    rintro ⟨A, w, rfl⟩
    have hγ : ∑ x, |w x| < ∑ x, |w x| + 1 := lt_add_one _
    have hγ0 : (0 : ℝ) ≤ ∑ x, |w x| + 1 :=
      add_nonneg (Finset.sum_nonneg fun x _ => abs_nonneg (w x)) zero_le_one
    exact ⟨_, selectionNetwork_nonneg (r := w) (closureCost_nonneg A hγ0),
      Set.ext fun X => lemma_3_7_3_c A hγ X⟩
  tfae_have 3 → 2 := by
    rintro ⟨c, hc, rfl⟩
    refine ⟨fun X => -cutCapacity c (addSource X), fun X _ Y _ => ?_, Set.ext fun X => ?_⟩
    · have h := submodularOn_iff.1 (lemma_3_7_1_univ hc) (Set.mem_univ (addSource X))
        (Set.mem_univ (addSource Y))
      simp only [Finset.sup_eq_union, Finset.inf_eq_inter, addSource_union, addSource_inter] at h ⊢
      linarith
    · constructor
      · exact fun h => ⟨Set.mem_univ X, fun Y _ => neg_le_neg (h.2 _ (addSource_isCut Y))⟩
      · rintro ⟨-, h⟩
        refine ⟨addSource_isCut X, fun Z hZ => ?_⟩
        obtain ⟨Y, rfl⟩ := cut_eq_addSource hZ
        exact neg_le_neg_iff.1 (h Y (Set.mem_univ Y))
  tfae_have 2 → 1 := by
    rintro ⟨f, hf, rfl⟩
    refine ⟨?_, theorem_2_7_1_univ hf⟩
    obtain ⟨X, hX, h⟩ := Set.exists_max_image Set.univ f (Set.toFinite _) ⟨∅, Set.mem_univ _⟩
    exact ⟨X, hX, h⟩
  tfae_finish

/-- Maximizers on a sublattice (Topkis, pp. 143 and 150): nothing new arises if the supermodular
function in part (b) of Theorem 3.7.7 is maximized on a nonempty sublattice of the power set
instead of the whole power set. -/
theorem claim_3_7_maximizers_on_sublattice [Finite V] [DecidableEq V] (L : Set (Finset V)) :
    (∃ (S : Set (Finset V)) (f : Finset V → ℝ), S.Nonempty ∧ IsSublattice S ∧
      SupermodularOn f S ∧ L = argmaxOn f S) ↔ L.Nonempty ∧ IsSublattice L := by
  have := Fintype.ofFinite V
  constructor
  · rintro ⟨S, f, hne, hS, hf, rfl⟩
    refine ⟨?_, theorem_2_7_1 hS hf⟩
    obtain ⟨X, hX, h⟩ := Set.exists_max_image S f (Set.toFinite _) hne
    exact ⟨X, hX, h⟩
  · intro h
    obtain ⟨f, hf, hL⟩ := ((theorem_3_7_7 L).out 1 2).1 h
    exact ⟨Set.univ, f, ⟨∅, Set.mem_univ _⟩, ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩,
      hf, hL⟩

end Topkis.NetworksPlanning

set_option linter.style.longLine false
#print axioms Topkis.NetworksPlanning.transport_lp_duality
#print axioms Topkis.NetworksPlanning.transport_lp_farkas
#print axioms Topkis.NetworksPlanning.shippingCost
#print axioms Topkis.NetworksPlanning.transportShipments
#print axioms Topkis.NetworksPlanning.transportCost
#print axioms Topkis.NetworksPlanning.transportCostE
#print axioms Topkis.NetworksPlanning.transportDualFeasible
#print axioms Topkis.NetworksPlanning.transportDualObjective
#print axioms Topkis.NetworksPlanning.transportDualSolutions
#print axioms Topkis.NetworksPlanning.genShipments
#print axioms Topkis.NetworksPlanning.genCost
#print axioms Topkis.NetworksPlanning.genCostE
#print axioms Topkis.NetworksPlanning.genDualFeasible
#print axioms Topkis.NetworksPlanning.genDualSolutions
#print axioms Topkis.NetworksPlanning.transportShipments_eq
#print axioms Topkis.NetworksPlanning.transportCost_eq
#print axioms Topkis.NetworksPlanning.transportCostE_eq
#print axioms Topkis.NetworksPlanning.transportDualFeasible_eq
#print axioms Topkis.NetworksPlanning.transportDualSolutions_eq
#print axioms Topkis.NetworksPlanning.claim_3_4_feasible_iff
#print axioms Topkis.NetworksPlanning.genShipments_isCompact
#print axioms Topkis.NetworksPlanning.genTransport_optimal_exists
#print axioms Topkis.NetworksPlanning.transport_optimal_exists
#print axioms Topkis.NetworksPlanning.genTransport_weak_duality
#print axioms Topkis.NetworksPlanning.genDualFeasible_nonempty
#print axioms Topkis.NetworksPlanning.transportMatrix
#print axioms Topkis.NetworksPlanning.transportMatrix_mul
#print axioms Topkis.NetworksPlanning.transportMatrix_transpose_mul
#print axioms Topkis.NetworksPlanning.genTransport_duality
#print axioms Topkis.NetworksPlanning.transport_duality
#print axioms Topkis.NetworksPlanning.transport_certificate
#print axioms Topkis.NetworksPlanning.genCostE_eq_coe
#print axioms Topkis.NetworksPlanning.genCostE_eq_top
#print axioms Topkis.NetworksPlanning.genCostE_ne_bot
#print axioms Topkis.NetworksPlanning.genTransport_dual_unbounded
#print axioms Topkis.NetworksPlanning.genTransport_duality_ereal
#print axioms Topkis.NetworksPlanning.transport_duality_ereal
#print axioms Topkis.NetworksPlanning.transportCostE_cases
#print axioms Topkis.NetworksPlanning.claim_3_4_generalized_dual_sublattice
#print axioms Topkis.NetworksPlanning.claim_3_4_dual_sublattice
#print axioms Topkis.NetworksPlanning.claim_3_4_dual_objective_supermodular
#print axioms Topkis.NetworksPlanning.genShipments_mono
#print axioms Topkis.NetworksPlanning.claim_3_4_generalized_a
#print axioms Topkis.NetworksPlanning.genCost_add_le
#print axioms Topkis.NetworksPlanning.claim_3_4_generalized_a_ereal
#print axioms Topkis.NetworksPlanning.transportCost_add_le
#print axioms Topkis.NetworksPlanning.transportParams
#print axioms Topkis.NetworksPlanning.transportParams_feasible
#print axioms Topkis.NetworksPlanning.theorem_3_4_1_a_sublattice
#print axioms Topkis.NetworksPlanning.theorem_3_4_1_a
#print axioms Topkis.NetworksPlanning.theorem_3_4_1_a_ereal
#print axioms Topkis.NetworksPlanning.theorem_3_4_1_a_printed_false
#print axioms Topkis.NetworksPlanning.claim_3_4_generalized_b
#print axioms Topkis.NetworksPlanning.transportDualObjective_continuous
#print axioms Topkis.NetworksPlanning.genDualFeasible_isClosed
#print axioms Topkis.NetworksPlanning.genDualSolutions_isSublattice
#print axioms Topkis.NetworksPlanning.claim_3_4_generalized_c_least
#print axioms Topkis.NetworksPlanning.claim_3_4_generalized_c
#print axioms Topkis.NetworksPlanning.theorem_3_4_1_b
#print axioms Topkis.NetworksPlanning.theorem_3_4_1_c_least
#print axioms Topkis.NetworksPlanning.theorem_3_4_1_c
#print axioms Topkis.NetworksPlanning.claim_3_4_erlenkotter
#print axioms Topkis.NetworksPlanning.claim_3_4_samuelson
#print axioms Topkis.NetworksPlanning.claim_3_4_factories_substitutes
#print axioms Topkis.NetworksPlanning.claim_3_4_customers_substitutes
#print axioms Topkis.NetworksPlanning.claim_3_4_factory_customer_complements
#print axioms Topkis.NetworksPlanning.increasingDiffPiOn_iff_of_ordConnected
#print axioms Topkis.NetworksPlanning.claim_3_4_equivalent_differences
#print axioms Topkis.NetworksPlanning.claim_3_4_capacity_value
#print axioms Topkis.NetworksPlanning.claim_3_4_demand_cost
#print axioms Topkis.NetworksPlanning.claim_3_4_dual_subgradient
#print axioms Topkis.NetworksPlanning.claim_3_4_dual_marginal_capacity
#print axioms Topkis.NetworksPlanning.claim_3_4_dual_marginal_demand
#print axioms Topkis.NetworksPlanning.transport_dual_translate
#print axioms Topkis.NetworksPlanning.transport_dual_no_greatest
#print axioms Topkis.NetworksPlanning.claim_3_4_sign_needed
#print axioms Topkis.NetworksPlanning.claim_3_4_primal_not_sublattice
#print axioms Topkis.NetworksPlanning.subCosts
#print axioms Topkis.NetworksPlanning.subVec
#print axioms Topkis.NetworksPlanning.subPair
#print axioms Topkis.NetworksPlanning.transportSetCost
#print axioms Topkis.NetworksPlanning.transportSetCostE
#print axioms Topkis.NetworksPlanning.transportSetDual
#print axioms Topkis.NetworksPlanning.exists_subPair
#print axioms Topkis.NetworksPlanning.subPair_mem_genDualFeasible
#print axioms Topkis.NetworksPlanning.subPair_objective
#print axioms Topkis.NetworksPlanning.subShipments_iff
#print axioms Topkis.NetworksPlanning.exists_subCosts
#print axioms Topkis.NetworksPlanning.subCosts_shippingCost
#print axioms Topkis.NetworksPlanning.subShipments_mono
#print axioms Topkis.NetworksPlanning.claim_3_4_feasible_sets_iff
#print axioms Topkis.NetworksPlanning.glueInf
#print axioms Topkis.NetworksPlanning.glueSup
#print axioms Topkis.NetworksPlanning.glue_feasible
#print axioms Topkis.NetworksPlanning.sum_glue
#print axioms Topkis.NetworksPlanning.glue_objective
#print axioms Topkis.NetworksPlanning.genSetCost_add_le
#print axioms Topkis.NetworksPlanning.claim_3_4_generalized_a_sets
#print axioms Topkis.NetworksPlanning.transportSetCost_add_le
#print axioms Topkis.NetworksPlanning.theorem_3_4_1_a_sets_ereal
#print axioms Topkis.NetworksPlanning.transportSetParams
#print axioms Topkis.NetworksPlanning.theorem_3_4_1_a_sets
#print axioms Topkis.NetworksPlanning.theorem_3_4_1_a_sets_sublattice
#print axioms Topkis.NetworksPlanning.theorem_3_4_1_a_sets_printed_false
#print axioms Topkis.NetworksPlanning.extendDual
#print axioms Topkis.NetworksPlanning.extendDual_le_iff
#print axioms Topkis.NetworksPlanning.extendDual_sup
#print axioms Topkis.NetworksPlanning.extendDual_inf
#print axioms Topkis.NetworksPlanning.claim_3_4_generalized_b_sets
#print axioms Topkis.NetworksPlanning.theorem_3_4_1_b_sets_real
#print axioms Topkis.NetworksPlanning.theorem_3_4_1_b_sets
#print axioms Topkis.NetworksPlanning.theorem_3_4_1_c_sets_least
#print axioms Topkis.NetworksPlanning.theorem_3_4_1_c_sets_real
#print axioms Topkis.NetworksPlanning.theorem_3_4_1_c_sets
#print axioms Topkis.NetworksPlanning.claim_3_4_new_factory
#print axioms Topkis.NetworksPlanning.claim_3_4_new_customer
#print axioms Topkis.NetworksPlanning.claim_3_4_substitutes_complements_sets
#print axioms Topkis.NetworksPlanning.claim_3_4_assignment
#print axioms Topkis.NetworksPlanning.transportCost_eq_toReal
#print axioms Topkis.NetworksPlanning.claim_3_4_zero_capacity
#print axioms Topkis.NetworksPlanning.claim_3_4_zero_demand_printed_false
#print axioms Topkis.NetworksPlanning.theorem_3_4_1_b_sets_zero
#print axioms Topkis.NetworksPlanning.transshipPlans
#print axioms Topkis.NetworksPlanning.transshipPlanCost
#print axioms Topkis.NetworksPlanning.transshipCost
#print axioms Topkis.NetworksPlanning.transshipCostE
#print axioms Topkis.NetworksPlanning.viaCost
#print axioms Topkis.NetworksPlanning.pathCost_spec
#print axioms Topkis.NetworksPlanning.transship_paths
#print axioms Topkis.NetworksPlanning.transshipPlanCost_paths
#print axioms Topkis.NetworksPlanning.transship_paths_shipment
#print axioms Topkis.NetworksPlanning.transship_to_shipment
#print axioms Topkis.NetworksPlanning.shipment_to_transship
#print axioms Topkis.NetworksPlanning.claim_3_4_transshipment_equivalence
#print axioms Topkis.NetworksPlanning.claim_3_4_transshipment_cheapest
#print axioms Topkis.NetworksPlanning.claim_3_4_transshipment_a
#print axioms Topkis.NetworksPlanning.claim_3_4_transshipment_a_real
#print axioms Topkis.NetworksPlanning.transshipSetCost
#print axioms Topkis.NetworksPlanning.transshipSetCost_eq_transport
#print axioms Topkis.NetworksPlanning.claim_3_4_transshipment_substitutes
#print axioms Topkis.NetworksPlanning.transshipDualFeasible
#print axioms Topkis.NetworksPlanning.transshipBoundedDualFeasible
#print axioms Topkis.NetworksPlanning.transship_bounded_weak_duality
#print axioms Topkis.NetworksPlanning.transship_weak_duality
#print axioms Topkis.NetworksPlanning.sub_le_sup_inf
#print axioms Topkis.NetworksPlanning.claim_3_4_transship_dual_sublattice
#print axioms Topkis.NetworksPlanning.claim_3_4_bounded_dual_not_sublattice
#print axioms Topkis.NetworksPlanning.transshipSetCost_certificate
#print axioms Topkis.NetworksPlanning.zeroCostOn
#print axioms Topkis.NetworksPlanning.le_zeroCostOn
#print axioms Topkis.NetworksPlanning.example341Cost
#print axioms Topkis.NetworksPlanning.example_3_4_1
#print axioms Topkis.NetworksPlanning.example342Cost
#print axioms Topkis.NetworksPlanning.example_3_4_2
#print axioms Topkis.NetworksPlanning.example343Cost
#print axioms Topkis.NetworksPlanning.example_3_4_3
#print axioms Topkis.NetworksPlanning.IsPath
#print axioms Topkis.NetworksPlanning.pathCost
#print axioms Topkis.NetworksPlanning.pathCost_concat
#print axioms Topkis.NetworksPlanning.IsPath.concat
#print axioms Topkis.NetworksPlanning.IsPath.eq_or_concat
#print axioms Topkis.NetworksPlanning.acyclicEdge
#print axioms Topkis.NetworksPlanning.acyclicEdges
#print axioms Topkis.NetworksPlanning.claim_3_5_edges_sublattice
#print axioms Topkis.NetworksPlanning.pathsTo
#print axioms Topkis.NetworksPlanning.minPathCost
#print axioms Topkis.NetworksPlanning.IsMinPath
#print axioms Topkis.NetworksPlanning.PathRecursion
#print axioms Topkis.NetworksPlanning.optimalPredecessors
#print axioms Topkis.NetworksPlanning.path_end
#print axioms Topkis.NetworksPlanning.path_one
#print axioms Topkis.NetworksPlanning.path_concat
#print axioms Topkis.NetworksPlanning.path_exists_min
#print axioms Topkis.NetworksPlanning.path_isLeast
#print axioms Topkis.NetworksPlanning.claim_3_5_recursion_unique
#print axioms Topkis.NetworksPlanning.path_exists_recursion
#print axioms Topkis.NetworksPlanning.claim_3_5_recursion
#print axioms Topkis.NetworksPlanning.claim_3_5_minPathCost
#print axioms Topkis.NetworksPlanning.isMinPath_iff
#print axioms Topkis.NetworksPlanning.mem_optimalPredecessors_iff
#print axioms Topkis.NetworksPlanning.optimalPredecessors_nonempty
#print axioms Topkis.NetworksPlanning.claim_3_5_minPath_iff
#print axioms Topkis.NetworksPlanning.isMinPath_one
#print axioms Topkis.NetworksPlanning.backwardPath
#print axioms Topkis.NetworksPlanning.claim_3_5_backwardPath
#print axioms Topkis.NetworksPlanning.theorem_3_5_1_a
#print axioms Topkis.NetworksPlanning.theorem_3_5_1_b
#print axioms Topkis.NetworksPlanning.theorem_3_5_1_b_replaces
#print axioms Topkis.NetworksPlanning.theorem_3_5_1_c_greatest
#print axioms Topkis.NetworksPlanning.theorem_3_5_1_c_least
#print axioms Topkis.NetworksPlanning.optimalPredecessors_extremes
#print axioms Topkis.NetworksPlanning.horizon_exists_predecessor
#print axioms Topkis.NetworksPlanning.claim_3_5_planning_horizon
#print axioms Topkis.NetworksPlanning.theorem_3_5_1_d
#print axioms Topkis.NetworksPlanning.network_instance
#print axioms Topkis.NetworksPlanning.inventory
#print axioms Topkis.NetworksPlanning.feasiblePlans
#print axioms Topkis.NetworksPlanning.planCost
#print axioms Topkis.NetworksPlanning.IsOptimalPlan
#print axioms Topkis.NetworksPlanning.LotForm
#print axioms Topkis.NetworksPlanning.inventory_zero
#print axioms Topkis.NetworksPlanning.inventory_add
#print axioms Topkis.NetworksPlanning.claim_3_5_inventory_balance
#print axioms Topkis.NetworksPlanning.inventory_congr
#print axioms Topkis.NetworksPlanning.inventory_combo
#print axioms Topkis.NetworksPlanning.lot_eq_demand
#print axioms Topkis.NetworksPlanning.lot_block
#print axioms Topkis.NetworksPlanning.lotForm_iff
#print axioms Topkis.NetworksPlanning.inventory_nonneg
#print axioms Topkis.NetworksPlanning.feasiblePlans_convex
#print axioms Topkis.NetworksPlanning.feasiblePlans_nonempty
#print axioms Topkis.NetworksPlanning.feasiblePlans_le
#print axioms Topkis.NetworksPlanning.feasiblePlans_isCompact
#print axioms Topkis.NetworksPlanning.claim_3_5_extremePoint_iff
#print axioms Topkis.NetworksPlanning.shiftPlan
#print axioms Topkis.NetworksPlanning.inventory_shiftPlan
#print axioms Topkis.NetworksPlanning.shiftPlan_mem
#print axioms Topkis.NetworksPlanning.lotForm_of_extreme
#print axioms Topkis.NetworksPlanning.theorem_3_5_2_a
#print axioms Topkis.NetworksPlanning.extremePlans_finite
#print axioms Topkis.NetworksPlanning.feasiblePlans_eq_convexHull
#print axioms Topkis.NetworksPlanning.planCost_concaveOn
#print axioms Topkis.NetworksPlanning.theorem_3_5_2_b
#print axioms Topkis.NetworksPlanning.theorem_3_5_2_b_form
#print axioms Topkis.NetworksPlanning.optimal_extreme_last
#print axioms Topkis.NetworksPlanning.claim_3_5_compact_convex_not_enough
#print axioms Topkis.NetworksPlanning.lotCost
#print axioms Topkis.NetworksPlanning.lotValue
#print axioms Topkis.NetworksPlanning.gluePlan
#print axioms Topkis.NetworksPlanning.buildPlan
#print axioms Topkis.NetworksPlanning.lastPeriods
#print axioms Topkis.NetworksPlanning.inventory_glue_lt
#print axioms Topkis.NetworksPlanning.inventory_glue_ge
#print axioms Topkis.NetworksPlanning.gluePlan_mem
#print axioms Topkis.NetworksPlanning.planCost_glue
#print axioms Topkis.NetworksPlanning.eq_gluePlan
#print axioms Topkis.NetworksPlanning.exists_lastPeriod
#print axioms Topkis.NetworksPlanning.LotModel
#print axioms Topkis.NetworksPlanning.LotModel.mk
#print axioms Topkis.NetworksPlanning.LotModel.demand_pos
#print axioms Topkis.NetworksPlanning.LotModel.production_concave
#print axioms Topkis.NetworksPlanning.LotModel.holding_concave
#print axioms Topkis.NetworksPlanning.LotModel.mono
#print axioms Topkis.NetworksPlanning.lotValue_eq
#print axioms Topkis.NetworksPlanning.lotValue_attained
#print axioms Topkis.NetworksPlanning.lotValue_le
#print axioms Topkis.NetworksPlanning.gluePlan_optimal
#print axioms Topkis.NetworksPlanning.lotValue_last
#print axioms Topkis.NetworksPlanning.theorem_3_5_2_c
#print axioms Topkis.NetworksPlanning.theorem_3_5_2_c_path
#print axioms Topkis.NetworksPlanning.mem_lotPredecessors
#print axioms Topkis.NetworksPlanning.theorem_3_5_2_d
#print axioms Topkis.NetworksPlanning.theorem_3_5_2_e_extreme
#print axioms Topkis.NetworksPlanning.theorem_3_5_2_e
#print axioms Topkis.NetworksPlanning.corollary_3_5_1_a
#print axioms Topkis.NetworksPlanning.corollary_3_5_1_b
#print axioms Topkis.NetworksPlanning.corollary_3_5_1_c_latest
#print axioms Topkis.NetworksPlanning.corollary_3_5_1_c_earliest
#print axioms Topkis.NetworksPlanning.corollary_3_5_1_d
#print axioms Topkis.NetworksPlanning.setupCost
#print axioms Topkis.NetworksPlanning.claim_3_5_setupCost_concave
#print axioms Topkis.NetworksPlanning.lotCost_exchange
#print axioms Topkis.NetworksPlanning.claim_3_5_lotCost_submodular
#print axioms Topkis.NetworksPlanning.claim_3_5_corollary_conditions
#print axioms Topkis.NetworksPlanning.lotModel_instance
#print axioms Topkis.NetworksPlanning.prevLevel
#print axioms Topkis.NetworksPlanning.feasibleLevels
#print axioms Topkis.NetworksPlanning.planningCost
#print axioms Topkis.NetworksPlanning.minPlanningCost
#print axioms Topkis.NetworksPlanning.optimalLevels
#print axioms Topkis.NetworksPlanning.cumulative
#print axioms Topkis.NetworksPlanning.claim_3_6_increment
#print axioms Topkis.NetworksPlanning.claim_3_6_cumulative_increment
#print axioms Topkis.NetworksPlanning.claim_3_6_reformulation
#print axioms Topkis.NetworksPlanning.prevLevel_sup
#print axioms Topkis.NetworksPlanning.prevLevel_inf
#print axioms Topkis.NetworksPlanning.planning_diff_bounds
#print axioms Topkis.NetworksPlanning.planning_sublattice
#print axioms Topkis.NetworksPlanning.convex_diff_submodular
#print axioms Topkis.NetworksPlanning.productionCost_submodular
#print axioms Topkis.NetworksPlanning.planningCost_submodular
#print axioms Topkis.NetworksPlanning.planningCost_submodular_demand
#print axioms Topkis.NetworksPlanning.prevLevel_continuous
#print axioms Topkis.NetworksPlanning.feasibleLevels_isCompact
#print axioms Topkis.NetworksPlanning.planning_convex_continuous
#print axioms Topkis.NetworksPlanning.planning_exists_min
#print axioms Topkis.NetworksPlanning.minPlanningCost_isLeast
#print axioms Topkis.NetworksPlanning.planning_statics
#print axioms Topkis.NetworksPlanning.planning_complements
#print axioms Topkis.NetworksPlanning.theorem_3_6_1_a
#print axioms Topkis.NetworksPlanning.theorem_3_6_1_b
#print axioms Topkis.NetworksPlanning.claim_3_6_bounds_complements
#print axioms Topkis.NetworksPlanning.volumeCost
#print axioms Topkis.NetworksPlanning.concave_lowerSemicontinuousOn
#print axioms Topkis.NetworksPlanning.example_3_6_1
#print axioms Topkis.NetworksPlanning.example_3_6_1_fixed_charge
#print axioms Topkis.NetworksPlanning.theorem_3_6_2_a
#print axioms Topkis.NetworksPlanning.theorem_3_6_2_b
#print axioms Topkis.NetworksPlanning.planning_update_hom
#print axioms Topkis.NetworksPlanning.theorem_3_6_2_b_bounds
#print axioms Topkis.NetworksPlanning.claim_3_6_demand_complements
#print axioms Topkis.NetworksPlanning.claim_3_6_bounds_demand_complements
#print axioms Topkis.NetworksPlanning.claim_3_6_not_sublattice
#print axioms Topkis.NetworksPlanning.prevLevel_combo
#print axioms Topkis.NetworksPlanning.claim_3_6_convex
#print axioms Topkis.NetworksPlanning.claim_3_6_marginal_costs
#print axioms Topkis.NetworksPlanning.planning_instance
#print axioms Topkis.NetworksPlanning.edgeCapacity
#print axioms Topkis.NetworksPlanning.IsCut
#print axioms Topkis.NetworksPlanning.cutCapacity
#print axioms Topkis.NetworksPlanning.minCuts
#print axioms Topkis.NetworksPlanning.minCutValue
#print axioms Topkis.NetworksPlanning.claim_3_7_cuts_sublattice
#print axioms Topkis.NetworksPlanning.cuts_nonempty
#print axioms Topkis.NetworksPlanning.cutCapacity_eq_sum
#print axioms Topkis.NetworksPlanning.edgeCapacity_eq_sum
#print axioms Topkis.NetworksPlanning.edgeCapacity_nonneg
#print axioms Topkis.NetworksPlanning.minCuts_eq_argmaxOn
#print axioms Topkis.NetworksPlanning.minCuts_nonempty
#print axioms Topkis.NetworksPlanning.minCutValue_eq
#print axioms Topkis.NetworksPlanning.minCutValue_isLeast
#print axioms Topkis.NetworksPlanning.claim_3_7_cut_identity
#print axioms Topkis.NetworksPlanning.lemma_3_7_1_univ
#print axioms Topkis.NetworksPlanning.lemma_3_7_1
#print axioms Topkis.NetworksPlanning.claim_3_7_minCuts_sublattice
#print axioms Topkis.NetworksPlanning.claim_3_7_minCuts_extremes
#print axioms Topkis.NetworksPlanning.paramCapacity
#print axioms Topkis.NetworksPlanning.paramCapacity_nonneg
#print axioms Topkis.NetworksPlanning.paramCapacity_self
#print axioms Topkis.NetworksPlanning.claim_3_7_param_formula
#print axioms Topkis.NetworksPlanning.lemma_3_7_2
#print axioms Topkis.NetworksPlanning.cuts_param_sublattice
#print axioms Topkis.NetworksPlanning.theorem_3_7_1
#print axioms Topkis.NetworksPlanning.claim_3_7_source_substitutes
#print axioms Topkis.NetworksPlanning.claim_3_7_sink_substitutes
#print axioms Topkis.NetworksPlanning.claim_3_7_source_sink_complements
#print axioms Topkis.NetworksPlanning.theorem_3_7_2
#print axioms Topkis.NetworksPlanning.theorem_3_7_2_separate
#print axioms Topkis.NetworksPlanning.theorem_3_7_2_networks
#print axioms Topkis.NetworksPlanning.minCutsIn
#print axioms Topkis.NetworksPlanning.claim_3_7_deleted_network
#print axioms Topkis.NetworksPlanning.minCutsIn_univ
#print axioms Topkis.NetworksPlanning.cutCapacity_erase_notMem
#print axioms Topkis.NetworksPlanning.cutCapacity_insert
#print axioms Topkis.NetworksPlanning.corollary_3_7_1_a
#print axioms Topkis.NetworksPlanning.corollary_3_7_1_b_added
#print axioms Topkis.NetworksPlanning.corollary_3_7_1_b
#print axioms Topkis.NetworksPlanning.corollary_3_7_1_b_printed_false
#print axioms Topkis.NetworksPlanning.netOutflow
#print axioms Topkis.NetworksPlanning.IsFlow
#print axioms Topkis.NetworksPlanning.maxFlowValue
#print axioms Topkis.NetworksPlanning.sum_netOutflow
#print axioms Topkis.NetworksPlanning.flow_value_eq
#print axioms Topkis.NetworksPlanning.flow_value_le_cut
#print axioms Topkis.NetworksPlanning.unitFlow
#print axioms Topkis.NetworksPlanning.netOutflow_unitFlow
#print axioms Topkis.NetworksPlanning.netOutflow_add_mul
#print axioms Topkis.NetworksPlanning.residualStep
#print axioms Topkis.NetworksPlanning.flow_direction
#print axioms Topkis.NetworksPlanning.flow_augment
#print axioms Topkis.NetworksPlanning.exists_max_flow
#print axioms Topkis.NetworksPlanning.claim_3_7_max_flow_min_cut
#print axioms Topkis.NetworksPlanning.maxFlowValue_eq
#print axioms Topkis.NetworksPlanning.claim_3_7_flow_source_substitutes
#print axioms Topkis.NetworksPlanning.claim_3_7_flow_sink_substitutes
#print axioms Topkis.NetworksPlanning.claim_3_7_flow_complements
#print axioms Topkis.NetworksPlanning.IsClosure
#print axioms Topkis.NetworksPlanning.closureWeight
#print axioms Topkis.NetworksPlanning.maxClosures
#print axioms Topkis.NetworksPlanning.maxClosureWeight
#print axioms Topkis.NetworksPlanning.isClosure_empty
#print axioms Topkis.NetworksPlanning.claim_3_7_closures_sublattice
#print axioms Topkis.NetworksPlanning.maxClosures_nonempty
#print axioms Topkis.NetworksPlanning.maxClosureWeight_eq
#print axioms Topkis.NetworksPlanning.maxClosureWeight_isGreatest
#print axioms Topkis.NetworksPlanning.selectionProfit
#print axioms Topkis.NetworksPlanning.selectionNetwork
#print axioms Topkis.NetworksPlanning.addSource
#print axioms Topkis.NetworksPlanning.inl_mem_addSource
#print axioms Topkis.NetworksPlanning.source_mem_addSource
#print axioms Topkis.NetworksPlanning.sink_notMem_addSource
#print axioms Topkis.NetworksPlanning.addSource_isCut
#print axioms Topkis.NetworksPlanning.cut_eq_addSource
#print axioms Topkis.NetworksPlanning.selectionNetwork_nonneg
#print axioms Topkis.NetworksPlanning.claim_3_7_equation_1_sums
#print axioms Topkis.NetworksPlanning.claim_3_7_equation_1
#print axioms Topkis.NetworksPlanning.closureCost
#print axioms Topkis.NetworksPlanning.closureCost_nonneg
#print axioms Topkis.NetworksPlanning.closureCost_closure
#print axioms Topkis.NetworksPlanning.lemma_3_7_3_b
#print axioms Topkis.NetworksPlanning.lemma_3_7_3_a
#print axioms Topkis.NetworksPlanning.lemma_3_7_3_c
#print axioms Topkis.NetworksPlanning.closureWeight_supermodular
#print axioms Topkis.NetworksPlanning.theorem_3_7_3
#print axioms Topkis.NetworksPlanning.claim_3_7_weights_complements
#print axioms Topkis.NetworksPlanning.theorem_3_7_4
#print axioms Topkis.NetworksPlanning.optimalSelections
#print axioms Topkis.NetworksPlanning.maxProfit
#print axioms Topkis.NetworksPlanning.selectionProfit_supermodular
#print axioms Topkis.NetworksPlanning.lemma_3_7_4
#print axioms Topkis.NetworksPlanning.claim_3_7_activities_complements
#print axioms Topkis.NetworksPlanning.optimalSelections_nonempty
#print axioms Topkis.NetworksPlanning.maxProfit_eq
#print axioms Topkis.NetworksPlanning.le_maxProfit
#print axioms Topkis.NetworksPlanning.lemma_3_7_5
#print axioms Topkis.NetworksPlanning.lemma_3_7_5_value
#print axioms Topkis.NetworksPlanning.maxProfit_supermodular
#print axioms Topkis.NetworksPlanning.optimalSelections_inducedLE
#print axioms Topkis.NetworksPlanning.theorem_3_7_5
#print axioms Topkis.NetworksPlanning.claim_3_7_returns_complements
#print axioms Topkis.NetworksPlanning.theorem_3_7_6
#print axioms Topkis.NetworksPlanning.claim_3_7_available_activities
#print axioms Topkis.NetworksPlanning.claim_3_7_requirements
#print axioms Topkis.NetworksPlanning.claim_3_7_requirements_closure
#print axioms Topkis.NetworksPlanning.facilityRequirement
#print axioms Topkis.NetworksPlanning.realizableProjects
#print axioms Topkis.NetworksPlanning.mem_realizableProjects
#print axioms Topkis.NetworksPlanning.facilityValue
#print axioms Topkis.NetworksPlanning.claim_3_7_bipartite
#print axioms Topkis.NetworksPlanning.facility_closure
#print axioms Topkis.NetworksPlanning.facility_closure_le
#print axioms Topkis.NetworksPlanning.claim_3_7_facilities
#print axioms Topkis.NetworksPlanning.claim_3_7_facilities_closure
#print axioms Topkis.NetworksPlanning.addSource_union
#print axioms Topkis.NetworksPlanning.addSource_inter
#print axioms Topkis.NetworksPlanning.exists_least_member
#print axioms Topkis.NetworksPlanning.exists_greatest_member
#print axioms Topkis.NetworksPlanning.sublattice_eq_maxClosures
#print axioms Topkis.NetworksPlanning.theorem_3_7_7
#print axioms Topkis.NetworksPlanning.claim_3_7_maximizers_on_sublattice
