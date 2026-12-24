/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Topology.Order.Compact
import TopkisNetworksPlanning.CutCapacity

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
