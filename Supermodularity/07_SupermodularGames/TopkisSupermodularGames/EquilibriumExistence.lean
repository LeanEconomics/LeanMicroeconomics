/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Topology.Sequences
import TopkisLattices.FixedPoints
import TopkisSupermodularGames.BestResponses

/-!
# Existence of equilibrium points: Theorem 4.2.1

Topkis, *Supermodularity and Complementarity*, pp. 181-182 and 184.

The equilibrium points of a supermodular game form a nonempty complete lattice (`theorem_4_2_1`;
`theorem_4_2_1_euclidean` for strategies in `ℝ^{mᵢ}`), also under conditions at feasible points only
(`theorem_4_2_1_feasible`), for finite `S` without topology (`theorem_4_2_1_finite`), and for
quasisupermodular games with an arbitrary set of players when `S` is a product
(`theorem_4_2_1_quasi`).

The module starts with a comparison of the fixed points of two increasing correspondences with
different domains (`fixedPoint_above`, `fixedPoint_below`). The book uses Theorem 2.5.2 for
parameterized games, but that theorem has one domain for all parameters, while the sets `S^t` vary.

The last part has the case of one player and the claim that the set of equilibrium points is compact
if the payoffs are continuous and `Sᵢ(x₋ᵢ)` is lower semicontinuous.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-! ### Fixed points on two domains -/

/-- If `S` has an element above `a`, and the values of `Y` at the points of `S` above `a` are closed
under join with `a`, then `Y` has a fixed point above `a`. The point `a` need not be in `S`. -/
theorem fixedPoint_above {α : Type*} [Lattice α] {S : Set α} {Y : α → Set α}
    (hS : IsSubcomplete S) (hY : IncreasingCorrOn Y S) (hYS : ∀ x ∈ S, Y x ⊆ S)
    (hYne : ∀ x ∈ S, (Y x).Nonempty) (hYc : ∀ x ∈ S, IsSubcomplete (Y x)) {a : α}
    (hne : (S ∩ Set.Ici a).Nonempty) (ha : ∀ x ∈ S, a ≤ x → ∀ y ∈ Y x, a ⊔ y ∈ Y x) :
    ∃ b, a ≤ b ∧ b ∈ S ∧ b ∈ Y b := by
  have h := theorem_2_5_1_a_greatest_on (S := S ∩ Set.Ici a) (Y := fun x => Y x ∩ Set.Ici a)
    (claim_2_5_inter_Ici hS a) hne
    (fun x hx z hz hxz => induced_inter (hY hx.1 hz.1 hxz)
      (claim_2_4_Ici_increasing (Set.mem_univ a) (Set.mem_univ a) le_rfl))
    (fun x hx y hy => ⟨hYS x hx.1 hy.1, hy.2⟩)
    (fun x hx => (hYne x hx.1).elim fun y hy => ⟨a ⊔ y, ha x hx.1 hx.2 y hy, le_sup_left⟩)
    (fun x hx => claim_2_5_inter_Ici (hYc x hx.1) a)
  obtain ⟨b, -, hb, -⟩ := h
  exact ⟨b, hb.1.2, hb.1.1, hb.2.1⟩

/-- The dual of `fixedPoint_above`. -/
theorem fixedPoint_below {α : Type*} [Lattice α] {S : Set α} {Y : α → Set α}
    (hS : IsSubcomplete S) (hY : IncreasingCorrOn Y S) (hYS : ∀ x ∈ S, Y x ⊆ S)
    (hYne : ∀ x ∈ S, (Y x).Nonempty) (hYc : ∀ x ∈ S, IsSubcomplete (Y x)) {a : α}
    (hne : (S ∩ Set.Iic a).Nonempty) (ha : ∀ x ∈ S, x ≤ a → ∀ y ∈ Y x, y ⊓ a ∈ Y x) :
    ∃ b, b ≤ a ∧ b ∈ S ∧ b ∈ Y b := by
  have h := theorem_2_5_1_a_least_on (S := S ∩ Set.Iic a) (Y := fun x => Y x ∩ Set.Iic a)
    (claim_2_5_inter_Iic hS a) hne
    (fun x hx z hz hxz => induced_inter (hY hx.1 hz.1 hxz)
      (claim_2_4_Iic_increasing (Set.mem_univ a) (Set.mem_univ a) le_rfl))
    (fun x hx y hy => ⟨hYS x hx.1 hy.1, hy.2⟩)
    (fun x hx => (hYne x hx.1).elim fun y hy => ⟨y ⊓ a, ha x hx.1 hx.2 y hy, inf_le_right⟩)
    (fun x hx => claim_2_5_inter_Iic (hYc x hx.1) a)
  obtain ⟨b, -, hb, -⟩ := h
  exact ⟨b, hb.1.2, hb.1.1, hb.2.1⟩

/-- **Theorem 2.5.2(a), (b)** (Topkis, p. 41) with a domain `S t` that varies with the parameter.
Let `S t` be nonempty, subcomplete and increasing in `t`, and let `Y t x` be a nonempty subcomplete
subset of `S t` that is increasing in `(x, t)` for `x` in `S t`. Then the fixed points for each `t`
form a nonempty complete lattice, and for `s ≤ t` each fixed point for `s` is below some fixed point
for `t` and each fixed point for `t` is above some fixed point for `s`. -/
theorem fixedPoint_family {α τ : Type*} [Lattice α] [Preorder τ] {S : τ → Set α}
    {Y : τ → α → Set α} (hS : ∀ t, IsSubcomplete (S t)) (hne : ∀ t, (S t).Nonempty)
    (hST : ∀ ⦃s t⦄, s ≤ t → InducedLE (S s) (S t)) (hYS : ∀ t, ∀ x ∈ S t, Y t x ⊆ S t)
    (hYne : ∀ t, ∀ x ∈ S t, (Y t x).Nonempty) (hYc : ∀ t, ∀ x ∈ S t, IsSubcomplete (Y t x))
    (hY : ∀ ⦃s t⦄, s ≤ t → ∀ x ∈ S s, ∀ z ∈ S t, x ≤ z → InducedLE (Y s x) (Y t z)) :
    (∀ t, {x | x ∈ S t ∧ x ∈ Y t x}.Nonempty ∧ IsCompleteLatticeOn {x | x ∈ S t ∧ x ∈ Y t x}) ∧
      ∀ ⦃s t⦄, s ≤ t →
        WeakInducedLE {x | x ∈ S s ∧ x ∈ Y s x} {x | x ∈ S t ∧ x ∈ Y t x} := by
  have hY' : ∀ t, IncreasingCorrOn (Y t) (S t) := fun t x hx z hz hxz => hY le_rfl x hx z hz hxz
  refine ⟨fun t => theorem_2_5_1_b_on (hS t) (hne t) (hY' t) (hYS t) (hYne t) (hYc t), ?_⟩
  refine fun s t hst => ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨b, hab, hb, hb'⟩ := fixedPoint_above (hS t) (hY' t) (hYS t) (hYne t) (hYc t) (a := a)
      ((hne t).elim fun z hz => ⟨a ⊔ z, (hST hst ha.1 hz).2, le_sup_left⟩)
      fun x hx hax y hy => (hY hst a ha.1 x hx hax ha.2 hy).2
    exact ⟨b, ⟨hb, hb'⟩, hab⟩
  · obtain ⟨b, hab, hb, hb'⟩ := fixedPoint_below (hS s) (hY' s) (hYS s) (hYne s) (hYc s) (a := a)
      ((hne s).elim fun z hz => ⟨z ⊓ a, (hST hst hz ha.1).1, inf_le_right⟩)
      fun x hx hax y hy => (hY hst x hx a ha.1 hax hy ha.2).1
    exact ⟨b, ⟨hb, hb'⟩, hab⟩

/-- Greatest elements, and least elements, of sets in the weak order are ordered. -/
theorem weakInducedLE_extremes {α : Type*} [Preorder α] {E F : Set α} (h : WeakInducedLE E F)
    {a b : α} : (IsGreatest E a → IsGreatest F b → a ≤ b) ∧
      (IsLeast E a → IsLeast F b → a ≤ b) := by
  refine ⟨fun ha hb => ?_, fun ha hb => ?_⟩
  · obtain ⟨c, hc, hac⟩ := h.1 a ha.1
    exact hac.trans (hb.2 hc)
  · obtain ⟨c, hc, hcb⟩ := h.2 b hb.1
    exact (ha.2 hc).trans hcb

/-! ### Families of games -/

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Lattice (X i)]
  [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)]

/-- Theorem 4.2.1 and the core of Theorem 4.2.2: a family of games with conditions at feasible
points only. For `s ≤ t` the equilibrium points of game `s` are below those of game `t` in the weak
order. -/
theorem equilibria_family [Finite ι] {τ : Type*} [Preorder τ] {G : τ → Game ι X}
    (hG : ∀ ⦃s t⦄, s ≤ t → (G s).IsCrossSupermodular (G t)) (hne : ∀ t, (G t).S.Nonempty)
    (hc : ∀ t, IsCompact (G t).S)
    (husc : ∀ t i, ∀ x ∈ (G t).others i, UpperSemicontinuousOn
      (fun y => (G t).f i (Function.update x i y)) ((G t).feasible i x)) :
    (∀ t, {x | (G t).IsEquilibrium x}.Nonempty ∧
        IsCompleteLatticeOn {x | (G t).IsEquilibrium x}) ∧
      ∀ ⦃s t⦄, s ≤ t →
        WeakInducedLE {x | (G s).IsEquilibrium x} {x | (G t).IsEquilibrium x} := by
  cases nonempty_fintype ι
  simp only [lemma_4_2_1]
  have hb := fun t x (hx : x ∈ (G t).S) => lemma_4_2_2_b_feasible (hG (le_refl t)) (hc t) hx
    fun i => husc t i x (Game.mem_others hx i)
  exact fixedPoint_family (S := fun t => (G t).S) (Y := fun t => (G t).bestJointResponse)
    (fun t => topology_isSubcomplete_of_isCompact
      (inducedLE_self_iff.1 (hG (le_refl t)).inducedLE) (hc t)) hne
    (fun s t hst => (hG hst).inducedLE) (fun t x _ y hy => hy.1.1) (fun t x hx => (hb t x hx).1)
    (fun t x hx => (hb t x hx).2.2.2) fun s t hst x _ z _ hxz =>
      lemma_4_2_2_f_feasible (hG hst) hxz

/-- The ordinal form of `equilibria_family`: quasisupermodular conditions, an arbitrary set of
players, and feasible sets that are products. -/
theorem equilibria_family_quasi {τ : Type*} [Preorder τ] {G : τ → Game ι X}
    (hG : ∀ ⦃s t⦄, s ≤ t → (G s).IsCrossQuasisupermodular (G t)) (hP : ∀ t, (G t).IsProduct)
    (hne : ∀ t, (G t).S.Nonempty) (hc : ∀ t, IsCompact (G t).S)
    (husc : ∀ t i, ∀ x ∈ (G t).others i, UpperSemicontinuousOn
      (fun y => (G t).f i (Function.update x i y)) ((G t).feasible i x)) :
    (∀ t, {x | (G t).IsEquilibrium x}.Nonempty ∧
        IsCompleteLatticeOn {x | (G t).IsEquilibrium x}) ∧
      ∀ ⦃s t⦄, s ≤ t →
        WeakInducedLE {x | (G s).IsEquilibrium x} {x | (G t).IsEquilibrium x} := by
  simp only [lemma_4_2_1_product]
  have hb := fun t x (hx : x ∈ (G t).S) => lemma_4_2_2_b_product (hG (le_refl t)) (hc t) hx
    fun i => husc t i x (Game.mem_others hx i)
  exact fixedPoint_family (S := fun t => (G t).S)
    (Y := fun t x => Set.univ.pi fun i => (G t).bestResponse i x)
    (fun t => topology_isSubcomplete_of_isCompact
      (inducedLE_self_iff.1 (hG (le_refl t)).inducedLE) (hc t)) hne
    (fun s t hst => (hG hst).inducedLE) (fun t x _ => productResponse_subset (hP t) x)
    (fun t x hx => (hb t x hx).1)
    (fun t x hx => (hb t x hx).2.2.2) fun s t hst x _ z _ hxz =>
      lemma_4_2_2_f_product (hG hst) hxz

/-! ### Theorem 4.2.1 -/

/-- **Theorem 4.2.1** with conditions at feasible joint strategies only. -/
theorem theorem_4_2_1_feasible [Finite ι] {G : Game ι X} (hG : G.IsCrossSupermodular G)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    {x | G.IsEquilibrium x}.Nonempty ∧ IsCompleteLatticeOn {x | G.IsEquilibrium x} ∧
      (∃ g, IsGreatest {x | G.IsEquilibrium x} g) ∧ ∃ l, IsLeast {x | G.IsEquilibrium x} l := by
  have h := (equilibria_family (τ := Unit) (G := fun _ => G) (fun _ _ _ => hG) (fun _ => hne)
    (fun _ => hc) (fun _ => husc)).1 ()
  exact ⟨h.1, h.2, h.2.exists_isGreatest h.1, h.2.exists_isLeast h.1⟩

/-- **Theorem 4.2.1** (Topkis, p. 181). In a supermodular game with `S` nonempty and compact and
each payoff function upper semicontinuous in the own strategy, the set of equilibrium points is a
nonempty complete lattice, and a greatest and a least equilibrium point exist. The strategy spaces
are lattices with a topology for which the order is closed. -/
theorem theorem_4_2_1 [Finite ι] {G : Game ι X} (hG : G.IsSupermodular)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    {x | G.IsEquilibrium x}.Nonempty ∧ IsCompleteLatticeOn {x | G.IsEquilibrium x} ∧
      (∃ g, IsGreatest {x | G.IsEquilibrium x} g) ∧ ∃ l, IsLeast {x | G.IsEquilibrium x} l :=
  theorem_4_2_1_feasible hG.cross hne hc husc

/-- **Theorem 4.2.1** for quasisupermodular games with an arbitrary set of players, where `S` is a
product (Topkis, p. 184; Milgrom and Roberts 1990, Milgrom and Shannon 1994). -/
theorem theorem_4_2_1_quasi {G : Game ι X} (hG : G.IsQuasisupermodular) (hP : G.IsProduct)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    {x | G.IsEquilibrium x}.Nonempty ∧ IsCompleteLatticeOn {x | G.IsEquilibrium x} ∧
      (∃ g, IsGreatest {x | G.IsEquilibrium x} g) ∧ ∃ l, IsLeast {x | G.IsEquilibrium x} l := by
  have h := (equilibria_family_quasi (τ := Unit) (G := fun _ => G) (fun _ _ _ => hG.cross)
    (fun _ => hP) (fun _ => hne) (fun _ => hc) (fun _ => husc)).1 ()
  exact ⟨h.1, h.2, h.2.exists_isGreatest h.1, h.2.exists_isLeast h.1⟩

/-- **Theorem 4.2.1** in the book's setting: strategies in `ℝ^{mᵢ}` (Topkis, p. 181). -/
theorem theorem_4_2_1_euclidean {ι : Type*} [DecidableEq ι] [Finite ι] {κ : ι → Type*}
    {G : Game ι fun i => κ i → ℝ} (hG : G.IsSupermodular) (hne : G.S.Nonempty)
    (hc : IsCompact G.S) (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    {x | G.IsEquilibrium x}.Nonempty ∧ IsCompleteLatticeOn {x | G.IsEquilibrium x} ∧
      (∃ g, IsGreatest {x | G.IsEquilibrium x} g) ∧ ∃ l, IsLeast {x | G.IsEquilibrium x} l :=
  theorem_4_2_1 hG hne hc husc

/-- **Theorem 4.2.1** for a finite set `S`, without topology or semicontinuity. -/
theorem theorem_4_2_1_finite {ι : Type*} [DecidableEq ι] [Finite ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {G : Game ι X} (hG : G.IsSupermodular) (hne : G.S.Nonempty)
    (hfin : G.S.Finite) :
    {x | G.IsEquilibrium x}.Nonempty ∧ IsCompleteLatticeOn {x | G.IsEquilibrium x} ∧
      (∃ g, IsGreatest {x | G.IsEquilibrium x} g) ∧ ∃ l, IsLeast {x | G.IsEquilibrium x} l := by
  let _ : ∀ i, TopologicalSpace (X i) := fun _ => ⊥
  have _ : ∀ i, DiscreteTopology (X i) := fun _ => ⟨rfl⟩
  have _ : ∀ i, OrderClosedTopology (X i) := fun _ => ⟨isClosed_discrete _⟩
  exact theorem_4_2_1 hG hne hfin.isCompact fun i x _ =>
    (continuous_of_discreteTopology.continuousOn).upperSemicontinuousOn

/-! ### One player -/

omit [∀ i, Lattice (X i)] [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- With one player the equilibrium points are the maxima of `f₁` on `S` (Topkis, p. 182). -/
theorem claim_4_2_one_player [Unique ι] (G : Game ι X) :
    {x | G.IsEquilibrium x} = argmaxOn (G.f default) G.S := by
  have hu : ∀ x y : ∀ i, X i, Function.update x default (y default) = y := fun x y => by
    funext j
    obtain rfl := Unique.eq_default j
    simp
  ext x
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y hy => ?_⟩
    have := h default (y default) (by simpa [Game.feasible, hu] using hy)
    rwa [hu] at this
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun i y hy => ?_⟩
    obtain rfl := Unique.eq_default i
    exact h _ hy

/-- With one player and the hypotheses of Theorem 4.2.1 the set of equilibrium points is a compact
sublattice (Topkis, p. 182). -/
theorem claim_4_2_one_player_compact_sublattice [Unique ι] {G : Game ι X}
    (hG : G.IsSupermodular) (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    {x | G.IsEquilibrium x}.Nonempty ∧ IsCompact {x | G.IsEquilibrium x} ∧
      IsSublattice {x | G.IsEquilibrium x} := by
  obtain ⟨x, hx⟩ := hne
  have hu : ∀ x y : ∀ i, X i, Function.update x default (y default) = y := fun x y => by
    funext j
    obtain rfl := Unique.eq_default j
    simp
  have h1 : {x | G.IsEquilibrium x} = G.bestJointResponse x := by
    rw [claim_4_2_one_player]
    have h2 : G.responses x = G.S := by
      refine (Game.responses_subset G x).antisymm fun y hy => ⟨hy, fun i => ?_⟩
      obtain rfl := Unique.eq_default i
      simpa [Game.feasible, hu] using hy
    have h3 : (fun y => G.jointPayoff y x) = G.f default := by
      funext y
      simp [Game.jointPayoff, hu]
    rw [Game.bestJointResponse, h2, h3]
  rw [h1]
  exact lemma_4_2_2_b hG hc hx fun i => husc i x (Game.mem_others hx i)

/-! ### Compactness of the set of equilibrium points -/

/-- A correspondence `Z` on a set `D` is **lower semicontinuous** (Topkis, p. 188) if for each
sequence `u k` in `D` with limit `x` in `D` and each `z` in `Z x` there are `w k` in `Z (u k)` with
limit `z`. -/
def IsLscCorrOn {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] (Z : α → Set β)
    (D : Set α) : Prop :=
  ∀ u : ℕ → α, (∀ k, u k ∈ D) → ∀ x ∈ D, Filter.Tendsto u Filter.atTop (nhds x) →
    ∀ z ∈ Z x, ∃ w : ℕ → β, (∀ k, w k ∈ Z (u k)) ∧ Filter.Tendsto w Filter.atTop (nhds z)

/-- The set of equilibrium points is compact if `S` is compact, the payoff functions are continuous
on `S` and each correspondence `Sᵢ(x₋ᵢ)` is lower semicontinuous on `S₋ᵢ`; the game need not be
supermodular (Topkis, p. 182). -/
theorem claim_4_2_equilibria_compact {ι : Type*} [DecidableEq ι] [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)] [∀ i, FirstCountableTopology (X i)]
    {G : Game ι X} (hc : IsCompact G.S) (hlsc : ∀ i, IsLscCorrOn (G.feasible i) (G.others i))
    (hf : ∀ i, ContinuousOn (G.f i) G.S) : IsCompact {x | G.IsEquilibrium x} := by
  refine hc.of_isClosed_subset (IsSeqClosed.isClosed fun u x hu hux => ?_) fun x hx => hx.1
  have hx : x ∈ G.S := hc.isClosed.isSeqClosed (fun k => (hu k).1) hux
  refine ⟨hx, fun i y hy => ?_⟩
  obtain ⟨w, hw, hwy⟩ := hlsc i u (fun k => Game.mem_others (hu k).1 i) x (Game.mem_others hx i)
    hux y hy
  have h1 : Filter.Tendsto (fun k => Function.update (u k) i (w k)) Filter.atTop
      (nhds (Function.update x i y)) := hux.update i hwy
  have h2 : Filter.Tendsto (fun k => G.f i (Function.update (u k) i (w k))) Filter.atTop
      (nhds (G.f i (Function.update x i y))) :=
    (hf i _ hy).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, Filter.Eventually.of_forall hw⟩)
  have h3 : Filter.Tendsto (fun k => G.f i (u k)) Filter.atTop (nhds (G.f i x)) :=
    (hf i _ hx).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hux, Filter.Eventually.of_forall fun k => (hu k).1⟩)
  exact le_of_tendsto_of_tendsto' h2 h3 fun k => (hu k).2 i _ (hw k)

/-- If `S` is a product, then each correspondence `Sᵢ(x₋ᵢ) = Sᵢ` is lower semicontinuous
(Topkis, p. 188). -/
theorem claim_4_2_product_lsc {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {G : Game ι X} (hP : G.IsProduct) (i : ι) :
    IsLscCorrOn (G.feasible i) (G.others i) := by
  intro u hu x hx _ z hz
  refine ⟨fun _ => z, fun k => ?_, tendsto_const_nhds⟩
  rw [hP.feasible_eq (hu k)]
  rwa [hP.feasible_eq hx] at hz

end Topkis.SupermodularGames
