/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Topology.Order.OrderClosed
import TopkisSupermodularGames.EquilibriumExistence

/-!
# Tools for the algorithms of Section 4.3

Topkis, *Supermodularity and Complementarity*, pp. 186-189 and 195.

* `leastOf`: the least element of a set, if there is one. "Otherwise, stop" is the value `none`.
* `Game.reversed`: the same game with the reversed order on the strategies, used for the algorithms
  that start at the greatest element of `S`.
* `algorithm_monotone_limit`: an increasing sequence in a compact set converges.
* The remark on p. 188 that `Sᵢ(x₋ᵢ)` and `S(x)` are lower semicontinuous if `S` is finite or a
  product.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

/-! ### Least elements -/

open Classical in
/-- The least element of `A`, or `none` if `A` has no least element. -/
noncomputable def leastOf {α : Type*} [LE α] (A : Set α) : Option α :=
  if h : ∃ a, IsLeast A a then some h.choose else none

/-- The value of `leastOf` is the least element. -/
theorem leastOf_eq_some {α : Type*} [PartialOrder α] {A : Set α} {a : α} :
    leastOf A = some a ↔ IsLeast A a := by
  unfold leastOf
  split_ifs with h
  · rw [Option.some_inj]
    exact ⟨fun h1 => h1 ▸ h.choose_spec, fun h1 => h.choose_spec.unique h1⟩
  · exact ⟨fun h1 => by simp at h1, fun h1 => (h ⟨a, h1⟩).elim⟩

/-- `leastOf` is `none` exactly when there is no least element. -/
theorem leastOf_eq_none {α : Type*} [LE α] {A : Set α} :
    leastOf A = none ↔ ¬ ∃ a, IsLeast A a := by
  unfold leastOf
  split_ifs with h <;> simp [h]

/-- If `a` is the only maximizer of `f` on `A`, then it is the least maximizer. -/
theorem isLeast_argmaxOn_of_greatest {α : Type*} [PartialOrder α] {f : α → ℝ} {A : Set α} {a : α}
    (ha : a ∈ A) (h : ∀ y ∈ A, y ≠ a → f y < f a) : IsLeast (argmaxOn f A) a := by
  refine ⟨⟨ha, fun y hy => ?_⟩, fun y hy => ?_⟩
  · by_cases hya : y = a
    · rw [hya]
    · exact (h y hy hya).le
  · by_cases hya : y = a
    · exact hya.ge
    · exact absurd (hy.2 a ha) (not_le.2 (h y hy.1 hya))

/-! ### The game with the reversed order -/

/-- The game with the reversed order on the strategies of each player. -/
def Game.reversed {ι : Type*} {X : ι → Type*} (G : Game ι X) : Game ι fun i => (X i)ᵒᵈ :=
  ⟨G.S, G.f⟩

/-- The ordinal condition at feasible points is preserved when the order is reversed. -/
theorem Game.IsCrossQuasisupermodular.reversed {ι : Type*} {X : ι → Type*}
    [∀ i, Lattice (X i)] {G : Game ι X} (h : G.IsCrossQuasisupermodular G) :
    G.reversed.IsCrossQuasisupermodular G.reversed := by
  refine ⟨fun a ha b hb => ⟨(h.inducedLE ha hb).2, (h.inducedLE ha hb).1⟩,
    fun i (p : ∀ i, X i) hp (q : ∀ i, X i) hq hpq => ?_⟩
  have h1 := h.payoff i q hq p hp hpq
  have e1 : (q ⊓ p : ∀ i, X i) = p ⊓ q := inf_comm _ _
  have e2 : (q ⊔ p : ∀ i, X i) = p ⊔ q := sup_comm _ _
  rw [e1, e2] at h1
  change (G.f i (p ⊔ q : ∀ i, X i) ≤ G.f i p → G.f i q ≤ G.f i (p ⊓ q : ∀ i, X i)) ∧
    (G.f i (p ⊔ q : ∀ i, X i) < G.f i p → G.f i q < G.f i (p ⊓ q : ∀ i, X i))
  exact ⟨fun h2 => not_lt.1 fun h3 => absurd h2 (not_le.2 (h1.2 h3)),
    fun h2 => not_le.1 fun h3 => absurd h2 (not_lt.2 (h1.1 h3))⟩

/-- The condition of a supermodular game at feasible points is preserved when the order is
reversed. -/
theorem Game.IsCrossSupermodular.reversed {ι : Type*} {X : ι → Type*}
    [∀ i, Lattice (X i)] {G : Game ι X} (h : G.IsCrossSupermodular G) :
    G.reversed.IsCrossSupermodular G.reversed := by
  refine ⟨fun a ha b hb => ⟨(h.inducedLE ha hb).2, (h.inducedLE ha hb).1⟩,
    fun i (p : ∀ i, X i) hp (q : ∀ i, X i) hq hpq => ?_⟩
  have h1 := h.payoff i q hq p hp hpq
  have e1 : (q ⊓ p : ∀ i, X i) = p ⊓ q := inf_comm _ _
  have e2 : (q ⊔ p : ∀ i, X i) = p ⊔ q := sup_comm _ _
  rw [e1, e2] at h1
  change G.f i p + G.f i q ≤ G.f i (p ⊔ q : ∀ i, X i) + G.f i (p ⊓ q : ∀ i, X i)
  linarith

/-! ### Limits and semicontinuity -/

/-- An increasing sequence in a compact set converges to a point of the set, which is its least
upper bound (Topkis, p. 187). -/
theorem algorithm_monotone_limit {α : Type*} [PartialOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] {S : Set α} (hS : IsCompact S) {u : ℕ → α} (hu : Monotone u)
    (huS : ∀ k, u k ∈ S) :
    ∃ x ∈ S, Filter.Tendsto u Filter.atTop (nhds x) ∧ IsLUB (Set.range u) x := by
  have key : ∀ x, MapClusterPt x Filter.atTop u → IsLUB (Set.range u) x := by
    intro x hx
    refine ⟨?_, fun b hb => ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact isClosed_Ici.mem_of_mapClusterPt hx
        ((Filter.eventually_ge_atTop k).mono fun m hm => hu hm)
    · exact isClosed_Iic.mem_of_mapClusterPt hx (Filter.Eventually.of_forall fun m => hb ⟨m, rfl⟩)
  obtain ⟨x, hx, hxc⟩ := hS.exists_mapClusterPt (f := Filter.atTop) (u := u)
    (Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.Eventually.of_forall huS)))
  exact ⟨x, hx, hS.tendsto_nhds_of_unique_mapClusterPt (Filter.Eventually.of_forall huS)
    fun y _ hy => (key y hy).unique (key x hxc), key x hxc⟩

/-- Continuity of `fᵢ` on `S` gives upper semicontinuity in the own strategy, so the hypotheses of
Theorems 4.3.2 and 4.3.4 are stronger than those of Theorems 4.2.1, 4.3.1 and 4.3.3
(Topkis, pp. 189 and 193). -/
theorem claim_4_3_continuous_usc {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {G : Game ι X} (hf : ∀ i, ContinuousOn (G.f i) G.S) (i : ι)
    (x : ∀ i, X i) :
    UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x) :=
  ((hf i).comp (continuous_const.update i continuous_id).continuousOn
    fun _ hy => hy).upperSemicontinuousOn

/-- If `S` is finite, then each `Sᵢ(x₋ᵢ)` is a lower semicontinuous correspondence on `S₋ᵢ` and
`S(x)` is a lower semicontinuous correspondence on `S` (Topkis, pp. 188-189). -/
theorem claim_4_3_finite_lsc {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, T1Space (X i)] {G : Game ι X} (hfin : G.S.Finite) :
    (∀ i, IsLscCorrOn (G.feasible i) (G.others i)) ∧ IsLscCorrOn G.responses G.S := by
  classical
  refine ⟨fun i u hu x hx hux z hz => ?_, fun u hu x hx hux z hz => ?_⟩
  · let r : (∀ i, X i) → ∀ j : {j // j ≠ i}, X j := fun y j => y j
    have hr : Continuous r := continuous_pi fun j => continuous_apply _
    have hF : (r '' G.S).Finite := hfin.image r
    have hmem : ∀ k, r (u k) ∈ r '' G.S := fun k => by
      obtain ⟨y, hy, h⟩ := (claim_4_1_others_projection G i (u k)).1 (hu k)
      exact ⟨y, hy, funext fun j => h j j.2⟩
    have h1 : ∀ᶠ k in Filter.atTop, r (u k) ∉ r '' G.S \ {r x} :=
      ((hr.tendsto x).comp hux).eventually
        ((hF.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds
          fun h => h.2 (Set.mem_singleton _))
    have h2 : ∀ᶠ k in Filter.atTop, G.feasible i (u k) = G.feasible i x := h1.mono fun k hk => by
      have h3 : r (u k) = r x := by
        by_contra h
        exact hk ⟨hmem k, h⟩
      exact Game.feasible_congr G fun j hj => congrFun h3 ⟨j, hj⟩
    choose c hc using hu
    refine ⟨fun k => if G.feasible i (u k) = G.feasible i x then z else c k, fun k => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · rw [h]; exact hz
      · exact hc k
    · refine tendsto_const_nhds.congr' (h2.mono fun k hk => ?_)
      simp [hk]
  · have h1 : ∀ᶠ k in Filter.atTop, u k ∉ G.S \ {x} := hux.eventually
      ((hfin.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds
        fun h => h.2 (Set.mem_singleton _))
    refine ⟨fun k => if u k = x then z else u k, fun k => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · rw [h]; exact hz
      · exact Game.self_mem_responses (hu k)
    · refine tendsto_const_nhds.congr' (h1.mono fun k hk => ?_)
      have : u k = x := by
        by_contra h
        exact hk ⟨hu k, h⟩
      simp [this]

/-- If `S = ×ᵢ Sᵢ`, then `S(x)` is a lower semicontinuous correspondence on `S`
(Topkis, pp. 188-189). For `Sᵢ(x₋ᵢ)` see `claim_4_2_product_lsc`. -/
theorem claim_4_3_product_responses_lsc {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {G : Game ι X} (hP : G.IsProduct) :
    IsLscCorrOn G.responses G.S := by
  intro u hu x hx _ z hz
  refine ⟨fun _ => z, fun k => ?_, tendsto_const_nhds⟩
  rw [hP.responses_eq (hu k)]
  rwa [hP.responses_eq hx] at hz

/-- A continuous function on a finite set: the payoff functions are continuous on a finite `S`. -/
theorem claim_4_3_finite_continuous {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, T1Space (X i)] {G : Game ι X} (hfin : G.S.Finite) (i : ι) :
    ContinuousOn (G.f i) G.S := hfin.continuousOn _

end Topkis.SupermodularGames
