/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Order.Compact
import MWGProduction.AppendixMM
import TopkisSupermodularFunctions.Definitions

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
