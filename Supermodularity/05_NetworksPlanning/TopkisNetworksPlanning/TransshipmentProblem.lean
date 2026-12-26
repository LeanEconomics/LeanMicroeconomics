/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import TopkisNetworksPlanning.TransportSets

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
