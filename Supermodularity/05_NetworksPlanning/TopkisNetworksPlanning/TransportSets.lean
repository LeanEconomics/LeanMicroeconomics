/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.Finset.BooleanAlgebra
import TopkisNetworksPlanning.TransportTheorem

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
