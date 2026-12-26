/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import TopkisLattices.InducedOrder
import TopkisSupermodularFunctions.Maximizers
import TopkisSupermodularFunctions.Preservation
import TopkisSupermodularFunctions.SupermodularExamples
import TopkisComparativeStatics.IncreasingSolutions
import TopkisNetworksPlanning.TransportDuality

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
