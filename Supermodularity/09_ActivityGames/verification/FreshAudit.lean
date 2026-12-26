import Mathlib.Data.Fintype.Powerset
import TopkisComparativeStatics.IncreasingSelections
import TopkisConvexGames.CoreExtremePoints
import TopkisConvexGames.ParameterGames
import TopkisSupermodularFunctions.IncreasingDifferences
import TopkisSupermodularFunctions.Preservation
import TopkisSupermodularFunctions.ConvexComposition
import TopkisSupermodularFunctions.CostFunctions
import TopkisNetworksPlanning.SelectionProblem
import Mathlib.Data.Finset.Sum
import TopkisConvexGames.CoreBasics
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Fintype.List
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sion
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Activity optimization games

Topkis, *Supermodularity and Complementarity*, Section 5.4 (pp. 244-248).

The players are a type `ι` and all activities, private and public, are a type `A`. The function
`o : A → Option ι` gives the owner of an activity: `o a = some i` for a private activity of player
`i` and `o a = none` for a public activity. A player may have no activity, and there may be no
public activity. `L` is the set of feasible vectors of activity levels and `g x S` is the return of
coalition `S` with levels `x`.

* `coalitionSet o L S`: the book's `X(S)`; `charFn o g L`: the characteristic function (5.4.1).
* `IsActivityGame`, `IsPlayable`, `IsComplementaryActivityGame`: the three classes of games.
* `theorem_5_4_1`: an activity optimization game with complementarity is a convex game.
* `theorem_5_4_2`: optimal activity levels increase with the coalition.
* `IsActivityParameter`, `IsSupermodularParameter`, `theorem_5_4_3`, `theorem_5_4_4`,
  `corollary_5_4_1`, `theorem_5_4_5`: games with a parameter.
* `claim_5_4_superadditive_printed_false`: without complementarity the characteristic function need
  not be superadditive, so the game need not be a cooperative game as defined on p. 208.
-/

namespace Topkis.ActivityGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics Topkis.ConvexGames

variable {ι A T : Type*}

/-! ### The model -/

/-- The set `X(S)` of the vectors of activity levels that are feasible for coalition `S` (Topkis,
p. 245): the private activities of the players outside `S` have level `0`. -/
def coalitionSet (o : A → Option ι) (L : Set (A → ℝ)) (S : Finset ι) : Set (A → ℝ) :=
  {x | x ∈ L ∧ ∀ a i, o a = some i → i ∉ S → x a = 0}

/-- The set of the pairs `(x, S)` with `x ∈ X(S)` (Topkis, p. 245). -/
def activityGraph (o : A → Option ι) (L : Set (A → ℝ)) : Set ((A → ℝ) × Finset ι) :=
  {p | p.1 ∈ coalitionSet o L p.2}

/-- The **characteristic function** `f(S) = sup {g(x, S) : x ∈ X(S)}` of an activity optimization
game, (5.4.1) (Topkis, p. 245). -/
noncomputable def charFn (o : A → Option ι) (g : (A → ℝ) → Finset ι → ℝ) (L : Set (A → ℝ))
    (S : Finset ι) : ℝ :=
  sSup ((fun x => g x S) '' coalitionSet o L S)

/-- The set of **optimal activity levels** of coalition `S`. -/
abbrev optimalLevels (o : A → Option ι) (g : (A → ℝ) → Finset ι → ℝ) (L : Set (A → ℝ))
    (S : Finset ι) : Set (A → ℝ) :=
  argmaxOn (fun x => g x S) (coalitionSet o L S)

variable {o : A → Option ι} {g : (A → ℝ) → Finset ι → ℝ} {L : Set (A → ℝ)}

variable (o g L)

/-- The triple `(N, g, L)` is an **activity optimization game** (Topkis, p. 245). The last field is
the assumption that the public activities alone give no positive return; with `g 0 ∅ = 0` it says
that the supremum of `g x ∅` over `X(∅)` is `0`, see `claim_5_4_empty_iff`. -/
structure IsActivityGame : Prop where
  zero_mem : (0 : A → ℝ) ∈ L
  nonneg : ∀ x ∈ L, 0 ≤ x
  bddAbove : ∀ S, BddAbove ((fun x => g x S) '' coalitionSet o L S)
  zero_return : g 0 ∅ = 0
  public_return : ∀ x ∈ coalitionSet o L ∅, g x ∅ ≤ 0

/-- An activity optimization game is **playable** (Topkis, p. 245) when `L` is compact and `g x S`
is upper semicontinuous in `x` on `X(S)`. -/
structure IsPlayable : Prop where
  compact : IsCompact L
  usc : ∀ S, UpperSemicontinuousOn (fun x => g x S) (coalitionSet o L S)

/-- An activity optimization game **with complementarity** (Topkis, p. 245): `L` is a sublattice
and `g x S` is supermodular in `(x, S)` on the set of the pairs with `x ∈ X(S)`. -/
structure IsComplementaryActivityGame [DecidableEq ι] : Prop where
  game : IsActivityGame o g L
  sublattice : IsSublattice L
  supermodular : SupermodularOn (fun p : (A → ℝ) × Finset ι => g p.1 p.2) (activityGraph o L)

variable {o g L}

/-! ### First properties -/

/-- The zero vector is feasible for each coalition (Topkis, p. 245). -/
theorem claim_5_4_zero_feasible (h : (0 : A → ℝ) ∈ L) (S : Finset ι) :
    (0 : A → ℝ) ∈ coalitionSet o L S := ⟨h, fun _ _ _ _ => rfl⟩

/-- Each `X(S)` is nonempty (Topkis, p. 245). -/
theorem claim_5_4_nonempty (h : (0 : A → ℝ) ∈ L) (S : Finset ι) :
    (coalitionSet o L S).Nonempty := ⟨0, claim_5_4_zero_feasible h S⟩

/-- The feasible set grows with the coalition. -/
theorem coalitionSet_mono {S S' : Finset ι} (h : S ⊆ S') :
    coalitionSet o L S ⊆ coalitionSet o L S' :=
  fun _ hx => ⟨hx.1, fun a i ha hi => hx.2 a i ha fun hS => hi (h hS)⟩

/-- All players together may choose each vector in `L`. -/
theorem coalitionSet_univ [Fintype ι] : coalitionSet o L Finset.univ = L :=
  Set.Subset.antisymm (fun _ hx => hx.1) fun _ hx =>
    ⟨hx, fun _ i _ hi => absurd (Finset.mem_univ i) hi⟩

/-- A coalition without private activities, such as the empty one if there are no public
activities, can choose only the zero vector. -/
theorem coalitionSet_eq_zero (h0 : (0 : A → ℝ) ∈ L) {S : Finset ι}
    (h : ∀ a, ∃ i, o a = some i ∧ i ∉ S) : coalitionSet o L S = {0} := by
  ext x
  refine ⟨fun hx => funext fun a => ?_, fun hx => ?_⟩
  · obtain ⟨i, hi, hS⟩ := h a
    exact hx.2 a i hi hS
  · rw [Set.mem_singleton_iff.1 hx]
    exact claim_5_4_zero_feasible h0 S

/-- The join and the meet of levels that are feasible for `S` and for `S'` are feasible for `S ∪ S'`
and for `S ∩ S'`. -/
theorem coalitionSet_sup_inf [DecidableEq ι] (hL : IsSublattice L) (h0 : ∀ x ∈ L, 0 ≤ x)
    {S S' : Finset ι} {x y : A → ℝ} (hx : x ∈ coalitionSet o L S)
    (hy : y ∈ coalitionSet o L S') :
    x ⊔ y ∈ coalitionSet o L (S ∪ S') ∧ x ⊓ y ∈ coalitionSet o L (S ∩ S') := by
  refine ⟨⟨hL.supClosed hx.1 hy.1, fun a i ha hi => ?_⟩, hL.infClosed hx.1 hy.1,
    fun a i ha hi => ?_⟩
  · rw [Finset.mem_union, not_or] at hi
    rw [Pi.sup_apply, hx.2 a i ha hi.1, hy.2 a i ha hi.2, sup_idem]
  · rw [Finset.mem_inter, not_and_or] at hi
    rw [Pi.inf_apply]
    rcases hi with hi | hi
    · rw [hx.2 a i ha hi]
      exact inf_eq_left.2 (h0 y hy.1 a)
    · rw [hy.2 a i ha hi]
      exact inf_eq_right.2 (h0 x hx.1 a)

/-- The pairs `(x, S)` with `x ∈ X(S)` are a sublattice (Topkis, p. 245). -/
theorem claim_5_4_graph_sublattice [DecidableEq ι] (hL : IsSublattice L)
    (h0 : ∀ x ∈ L, 0 ≤ x) : IsSublattice (activityGraph o L) :=
  ⟨fun _ hp _ hq => (coalitionSet_sup_inf hL h0 hp hq).1,
    fun _ hp _ hq => (coalitionSet_sup_inf hL h0 hp hq).2⟩

/-- Each `X(S)` is a sublattice. -/
theorem coalitionSet_isSublattice (hL : IsSublattice L) (S : Finset ι) :
    IsSublattice (coalitionSet o L S) := by
  refine ⟨fun x hx y hy => ⟨hL.supClosed hx.1 hy.1, fun a i ha hi => ?_⟩,
    fun x hx y hy => ⟨hL.infClosed hx.1 hy.1, fun a i ha hi => ?_⟩⟩
  · rw [Pi.sup_apply, hx.2 a i ha hi, hy.2 a i ha hi, sup_idem]
  · rw [Pi.inf_apply, hx.2 a i ha hi, hy.2 a i ha hi, inf_idem]

/-- `X(S)` is increasing in `S` in the induced set order (Topkis, p. 245). -/
theorem claim_5_4_feasible_increasing (hL : IsSublattice L) (h0 : ∀ x ∈ L, 0 ≤ x) :
    IncreasingCorrOn (coalitionSet o L) Set.univ := by
  classical
  intro S _ S' _ hS x hx y hy
  have h := coalitionSet_sup_inf hL h0 hx hy
  rw [Finset.union_eq_right.2 hS, Finset.inter_eq_left.2 hS] at h
  exact ⟨h.2, h.1⟩

/-- The characteristic function is the least upper bound in (5.4.1); in particular it is finite
(Topkis, p. 245). -/
theorem claim_5_4_finite (h : IsActivityGame o g L) (S : Finset ι) :
    IsLUB ((fun x => g x S) '' coalitionSet o L S) (charFn o g L S) :=
  isLUB_csSup ((claim_5_4_nonempty h.zero_mem S).image _) (h.bddAbove S)

/-- With finitely many players the return is bounded for each coalition if and only if it has one
bound for all coalitions, as the book states the assumption (Topkis, p. 245). -/
theorem claim_5_4_bounded_iff [Finite ι] :
    (∀ S, BddAbove ((fun x => g x S) '' coalitionSet o L S)) ↔
      BddAbove ((fun p : (A → ℝ) × Finset ι => g p.1 p.2) '' activityGraph o L) := by
  constructor
  · intro h
    cases nonempty_fintype ι
    choose B hB using h
    obtain ⟨M, hM⟩ := (Set.finite_range B).bddAbove
    refine ⟨M, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact (hB p.2 ⟨p.1, hp, rfl⟩).trans (hM ⟨p.2, rfl⟩)
  · rintro ⟨M, hM⟩ S
    refine ⟨M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hM ⟨(x, S), hx, rfl⟩

/-- No feasible return exceeds the value of the characteristic function. -/
theorem le_charFn (h : IsActivityGame o g L) {S : Finset ι} {x : A → ℝ}
    (hx : x ∈ coalitionSet o L S) : g x S ≤ charFn o g L S :=
  (claim_5_4_finite h S).1 ⟨x, hx, rfl⟩

/-- The value of the empty coalition is `0` (Topkis, p. 245). -/
theorem claim_5_4_empty (h : IsActivityGame o g L) : charFn o g L ∅ = 0 := by
  refine le_antisymm ((claim_5_4_finite h ∅).2 ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact h.public_return x hx
  · rw [← h.zero_return]
    exact le_charFn h (claim_5_4_zero_feasible h.zero_mem ∅)

/-- The field `public_return` is the book's assumption `sup {g(x, ∅) : x ∈ X(∅)} = 0` (Topkis,
p. 245), given that `g 0 ∅ = 0` and that the return is bounded above. -/
theorem claim_5_4_empty_iff (h0 : (0 : A → ℝ) ∈ L) (hg : g 0 ∅ = 0)
    (hb : BddAbove ((fun x => g x ∅) '' coalitionSet o L ∅)) :
    (∀ x ∈ coalitionSet o L ∅, g x ∅ ≤ 0) ↔ charFn o g L ∅ = 0 := by
  constructor
  · intro h
    refine IsGreatest.csSup_eq ⟨⟨0, claim_5_4_zero_feasible h0 ∅, hg⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  · intro h x hx
    rw [← h]
    exact le_csSup hb ⟨x, hx, rfl⟩

/-- If `L` is compact then each `X(S)` is compact. -/
theorem coalitionSet_isCompact (hL : IsCompact L) (S : Finset ι) :
    IsCompact (coalitionSet o L S) := by
  have : coalitionSet o L S = L ∩ {x | ∀ a i, o a = some i → i ∉ S → x a = 0} := rfl
  rw [this]
  refine hL.inter_right ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_eq (continuous_apply a) continuous_const

/-- In a playable game the boundedness of the returns is automatic. -/
theorem IsPlayable.bddAbove (h : IsPlayable o g L) (S : Finset ι) :
    BddAbove ((fun x => g x S) '' coalitionSet o L S) :=
  (h.usc S).bddAbove_of_isCompact (coalitionSet_isCompact h.compact S)

/-- In a playable game each coalition has optimal activity levels (Topkis, p. 245). -/
theorem claim_5_4_optimal_exists (hp : IsPlayable o g L) (h0 : (0 : A → ℝ) ∈ L)
    (S : Finset ι) : (optimalLevels o g L S).Nonempty := by
  obtain ⟨x, hx, h⟩ := (hp.usc S).exists_isMaxOn (claim_5_4_nonempty h0 S)
    (coalitionSet_isCompact hp.compact S)
  exact ⟨x, hx, fun y hy => h hy⟩

/-- Optimal activity levels attain the value of the characteristic function. -/
theorem charFn_eq_of_optimal {S : Finset ι} {x : A → ℝ} (hx : x ∈ optimalLevels o g L S) :
    charFn o g L S = g x S :=
  IsGreatest.csSup_eq ⟨⟨x, hx.1, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hx.2 y hy⟩

/-- In a playable game the supremum in (5.4.1) is attained (Topkis, p. 245). -/
theorem claim_5_4_attained (hp : IsPlayable o g L) (h0 : (0 : A → ℝ) ∈ L) (S : Finset ι) :
    IsGreatest ((fun x => g x S) '' coalitionSet o L S) (charFn o g L S) := by
  obtain ⟨x, hx⟩ := claim_5_4_optimal_exists hp h0 S
  rw [charFn_eq_of_optimal hx]
  exact ⟨⟨x, hx.1, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hx.2 y hy⟩

/-- **Complementarity** (Topkis, p. 245): in an activity optimization game with complementarity, for
a fixed coalition the return is supermodular in the activity levels, for fixed levels it is
supermodular in the coalition, and higher activity levels raise the return more for a larger
coalition. -/
theorem claim_5_4_complementarity [DecidableEq ι] (h : IsComplementaryActivityGame o g L) :
    (∀ S, SupermodularOn (fun x => g x S) (coalitionSet o L S)) ∧
      (∀ x, SupermodularOn (fun S => g x S) {S | x ∈ coalitionSet o L S}) ∧
        IncreasingDiffOn g (activityGraph o L) := by
  refine ⟨fun S x hx y hy => ?_, fun x S hS S' hS' => ?_, theorem_2_6_1_prod h.supermodular⟩
  · have h1 := h.supermodular (x := (x, S)) hx (y := (y, S)) hy
    simpa using h1
  · have h1 := h.supermodular (x := (x, S)) hS (y := (x, S')) hS'
    simpa using h1

/-- The model of Topkis [1987] is a special case (Topkis, p. 245): if `g(x, S) = g₁(x) + g₂(S)`
with supermodular `g₁` and `g₂`, then `g` is supermodular in `(x, S)`. -/
theorem claim_5_4_separable [DecidableEq ι] {g₁ : (A → ℝ) → ℝ} {g₂ : Finset ι → ℝ}
    (h1 : SupermodularOn g₁ L) (h2 : SupermodularOn g₂ Set.univ) :
    SupermodularOn (fun p : (A → ℝ) × Finset ι => g₁ p.1 + g₂ p.2) (activityGraph o L) := by
  intro p hp q hq
  have h3 := h1 hp.1 hq.1
  have h4 := h2 (Set.mem_univ p.2) (Set.mem_univ q.2)
  simp only [Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf]
  linarith

/-! ### Theorems 5.4.1 and 5.4.2 -/

/-- Two suprema: if `u x + v y ≤ C` for all feasible `x` and `y`, the sum of the suprema is at most
`C`. -/
theorem charFn_add_le {g₁ g₂ : (A → ℝ) → Finset ι → ℝ} (h0 : (0 : A → ℝ) ∈ L)
    {S S' : Finset ι} {C : ℝ}
    (h : ∀ x ∈ coalitionSet o L S, ∀ y ∈ coalitionSet o L S', g₁ x S + g₂ y S' ≤ C) :
    charFn o g₁ L S + charFn o g₂ L S' ≤ C := by
  have h1 : ∀ y ∈ coalitionSet o L S', charFn o g₁ L S ≤ C - g₂ y S' := fun y hy =>
    csSup_le ((claim_5_4_nonempty h0 S).image _) (by
      rintro _ ⟨x, hx, rfl⟩
      exact le_sub_iff_add_le.2 (h x hx y hy))
  have h2 : charFn o g₂ L S' ≤ C - charFn o g₁ L S :=
    csSup_le ((claim_5_4_nonempty h0 S').image _) (by
      rintro _ ⟨y, hy, rfl⟩
      linarith [h1 y hy])
  linarith

/-- **Theorem 5.4.1** (Topkis, p. 246): an activity optimization game with complementarity is a
convex game. -/
theorem theorem_5_4_1 [DecidableEq ι] (h : IsComplementaryActivityGame o g L) :
    IsConvexGame (charFn o g L) := by
  refine ⟨claim_5_4_empty h.game, ?_⟩
  have hn : ∀ S : Finset ι, S ∈ Prod.snd '' activityGraph o L := fun S =>
    ⟨(0, S), claim_5_4_zero_feasible h.game.zero_mem S, rfl⟩
  have h1 := theorem_2_7_6 (claim_5_4_graph_sublattice h.sublattice h.game.nonneg)
    h.supermodular fun S _ => h.game.bddAbove S
  exact fun S _ S' _ => h1 (hn S) (hn S')

/-- An activity optimization game with complementarity is a cooperative game as defined on p. 208:
its characteristic function is superadditive. -/
theorem claim_5_4_superadditive [DecidableEq ι] (h : IsComplementaryActivityGame o g L) :
    IsCooperativeGame (charFn o g L) := by
  refine ⟨claim_5_4_empty h.game, fun S S' hS => ?_⟩
  have h1 := (theorem_5_4_1 h).supermodular (Set.mem_univ S) (Set.mem_univ S')
  rw [Finset.inf_eq_inter, Finset.disjoint_iff_inter_eq_empty.1 hS, claim_5_4_empty h.game,
    add_zero] at h1
  exact h1

/-- The optimal activity levels increase with the coalition. -/
theorem optimalLevels_inducedLE [DecidableEq ι] (h : IsComplementaryActivityGame o g L)
    {S S' : Finset ι} (hS : S ⊆ S') :
    InducedLE (optimalLevels o g L S) (optimalLevels o g L S') := by
  intro x hx y hy
  obtain ⟨h1, h2⟩ := claim_5_4_feasible_increasing h.sublattice h.game.nonneg
    (Set.mem_univ S) (Set.mem_univ S') hS hx.1 hy.1
  have h3 := h.supermodular (x := (x, S)) hx.1 (y := (y, S')) hy.1
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hS, inf_eq_left.2 hS] at h3
  have h4 := hx.2 _ h1
  have h5 := hy.2 _ h2
  exact ⟨⟨h1, fun z hz => (hx.2 z hz).trans (by linarith)⟩,
    h2, fun z hz => (hy.2 z hz).trans (by linarith)⟩

/-- **Theorem 5.4.2**, first statement (Topkis, p. 246): the set of optimal activity levels of a
coalition is increasing in the coalition. -/
theorem theorem_5_4_2 [DecidableEq ι] (h : IsComplementaryActivityGame o g L) :
    IncreasingCorrOn (optimalLevels o g L) Set.univ :=
  fun _ _ _ _ hS => optimalLevels_inducedLE h hS

/-- **Theorem 5.4.2**, second statement (Topkis, p. 246): in a playable game each coalition has a
greatest and a least vector of optimal activity levels, and both are increasing in the coalition. -/
theorem theorem_5_4_2_playable [DecidableEq ι] (h : IsComplementaryActivityGame o g L)
    (hp : IsPlayable o g L) : IncreasingExtremes (optimalLevels o g L) Set.univ := by
  have h1 := (theorem_2_8_3_a_compact_sublattice (f := g)
    (claim_5_4_graph_sublattice h.sublattice h.game.nonneg) h.supermodular
    (fun S => coalitionSet_isCompact hp.compact S) fun S => hp.usc S).2
  have h2 : {S | (sectionAt (activityGraph o L) S).Nonempty} = Set.univ :=
    Set.eq_univ_of_forall fun S => claim_5_4_nonempty h.game.zero_mem S
  rwa [h2] at h1

/-- **Smaller optimization problems** (Topkis, p. 246): if the coalition grows from `S` to `S'` and
`x'` is optimal for `S`, then some optimal vector for `S'` is at least `x'`, provided `S'` has an
optimal vector at all. -/
theorem claim_5_4_reduced_domain [DecidableEq ι] (h : IsComplementaryActivityGame o g L)
    {S S' : Finset ι} (hS : S ⊆ S') {x' : A → ℝ} (hx : x' ∈ optimalLevels o g L S)
    (hne : (optimalLevels o g L S').Nonempty) :
    (optimalLevels o g L S' ∩ Set.Ici x').Nonempty := by
  obtain ⟨y, hy⟩ := hne
  exact ⟨x' ⊔ y, (optimalLevels_inducedLE h hS hx hy).2, Set.mem_Ici.2 le_sup_left⟩

/-- **Smaller optimization problems** (Topkis, p. 246): the value of `S'` is the maximum of the
return over the feasible vectors that are at least `x'`. With `S = S(π, j - 1)` and `S' = S(π, j)`
this is the step of the greedy algorithm described in the book. -/
theorem claim_5_4_reduced_value [DecidableEq ι] (h : IsComplementaryActivityGame o g L)
    (hp : IsPlayable o g L) {S S' : Finset ι} (hS : S ⊆ S') {x' : A → ℝ}
    (hx : x' ∈ optimalLevels o g L S) :
    IsGreatest ((fun x => g x S') '' (coalitionSet o L S' ∩ Set.Ici x')) (charFn o g L S') := by
  obtain ⟨y, hy, hy'⟩ := claim_5_4_reduced_domain h hS hx
    (claim_5_4_optimal_exists hp h.game.zero_mem S')
  rw [charFn_eq_of_optimal hy]
  exact ⟨⟨y, ⟨hy.1, hy'⟩, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hy.2 z hz.1⟩

/-- The step of the greedy algorithm (Topkis, p. 246), with the coalitions `S(π, j) ⊆ S(π, k)`. -/
theorem claim_5_4_greedy_step [Fintype ι] [DecidableEq ι]
    (h : IsComplementaryActivityGame o g L) (hp : IsPlayable o g L)
    (π : Fin (Fintype.card ι) ≃ ι) {j k : ℕ} (hjk : j ≤ k) {x' : A → ℝ}
    (hx : x' ∈ optimalLevels o g L (ahead π j)) :
    (optimalLevels o g L (ahead π k) ∩ Set.Ici x').Nonempty ∧
      IsGreatest ((fun x => g x (ahead π k)) '' (coalitionSet o L (ahead π k) ∩ Set.Ici x'))
        (charFn o g L (ahead π k)) :=
  ⟨claim_5_4_reduced_domain h (ahead_mono π hjk) hx
      (claim_5_4_optimal_exists hp h.game.zero_mem _),
    claim_5_4_reduced_value h hp (ahead_mono π hjk) hx⟩

/-- The subgames of an activity optimization game with complementarity have population monotonic
allocation schemes (Theorem 5.2.8, applied as announced on p. 246): the greedy payoffs of the
subgames for each permutation, and the Shapley values of the subgames. -/
theorem claim_5_4_population_monotonic [Fintype ι] [DecidableEq ι]
    (h : IsComplementaryActivityGame o g L) :
    (∀ π : Fin (Fintype.card ι) ≃ ι, IsPopulationMonotonic (charFn o g L)
      fun N => greedy (restrictGame (charFn o g L) N) π) ∧
      IsPopulationMonotonic (charFn o g L) (shapleyOn (charFn o g L)) :=
  ⟨fun π => (theorem_5_2_8_a (theorem_5_4_1 h) π).2, theorem_5_2_8_b (theorem_5_4_1 h)⟩

/-- An activity optimization game with two players and no activities, with return `-|S|²`. -/
noncomputable def crowdingReturn : (Empty → ℝ) → Finset (Fin 2) → ℝ :=
  fun _ S => -(S.card : ℝ) ^ 2

/-- **The characteristic function need not be superadditive.** The book calls every activity
optimization game a cooperative game (Topkis, p. 245), and a cooperative game has a superadditive
characteristic function (p. 208). Without complementarity this can fail, also in a playable game. -/
theorem claim_5_4_superadditive_printed_false :
    IsActivityGame (ι := Fin 2) (fun a : Empty => a.elim) crowdingReturn Set.univ ∧
      IsPlayable (ι := Fin 2) (fun a : Empty => a.elim) crowdingReturn Set.univ ∧
        ¬IsCooperativeGame (charFn (fun a : Empty => a.elim) crowdingReturn Set.univ) := by
  have hv : ∀ S : Finset (Fin 2), charFn (fun a : Empty => a.elim) crowdingReturn Set.univ S =
      -(S.card : ℝ) ^ 2 := fun S =>
    charFn_eq_of_optimal (x := 0) ⟨⟨trivial, fun a => a.elim⟩, fun _ _ => le_rfl⟩
  refine ⟨⟨trivial, fun x _ a => a.elim, fun S => ⟨-(S.card : ℝ) ^ 2, ?_⟩, by
    simp [crowdingReturn], fun x _ => by simp [crowdingReturn]⟩, ⟨?_, fun S => ?_⟩, fun h => ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact le_rfl
  · exact Set.subsingleton_univ.isCompact
  · exact upperSemicontinuousOn_const
  · have h1 := h.superadditive {0} {1} (by decide)
    have h2 : (({0} : Finset (Fin 2)) ∪ {1}).card = 2 := rfl
    rw [hv, hv, hv, h2] at h1
    norm_num at h1

end Topkis.ActivityGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Activity optimization games with a parameter

Topkis, *Supermodularity and Complementarity*, Section 5.4 (pp. 246-248). The return `G t x S`
depends on a parameter `t`; the feasible set `L` does not.

* `IsActivityParameter`, `IsSupermodularParameter`: complementary and supermodular parameters.
* `theorem_5_4_3`: optimal activity levels increase with a complementary parameter.
* `theorem_5_4_4`: the parameter is complementary for the games in characteristic function form.
* `corollary_5_4_1`: greedy payoffs, extreme points of the core and the Shapley value increase.
* `theorem_5_4_5`: with a supermodular parameter the characteristic function is supermodular in it.
* `claim_5_4_statics`, `claim_5_4_parameter_statics`: the results of the section in one statement,
  as they are used for the examples of Section 5.5.
-/

namespace Topkis.ActivityGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics Topkis.ConvexGames

variable {ι A T : Type*} {o : A → Option ι} {L : Set (A → ℝ)}

/-- `t` is a **complementary parameter** for the activity optimization games with the returns `G t`
(Topkis, p. 246): `G t x S` has increasing differences in `((x, S), t)` for `x ∈ X(S)`. -/
def IsActivityParameter [Preorder T] (o : A → Option ι) (G : T → (A → ℝ) → Finset ι → ℝ)
    (L : Set (A → ℝ)) : Prop :=
  IncreasingDiffOn (fun (p : (A → ℝ) × Finset ι) t => G t p.1 p.2)
    (activityGraph o L ×ˢ Set.univ)

/-- `t` is a **supermodular parameter** (Topkis, p. 248): `G t x S` is supermodular in `t` for each
coalition `S` and each `x ∈ X(S)`. -/
def IsSupermodularParameter [Lattice T] (o : A → Option ι) (G : T → (A → ℝ) → Finset ι → ℝ)
    (L : Set (A → ℝ)) : Prop :=
  ∀ S, ∀ x ∈ coalitionSet o L S, SupermodularOn (fun t => G t x S) Set.univ

variable {G : T → (A → ℝ) → Finset ι → ℝ}

/-- The definition of a complementary parameter without pairs. -/
theorem activityParameter_iff [Preorder T] : IsActivityParameter o G L ↔
    ∀ (S S' : Finset ι) (x y : A → ℝ) (t t' : T), S ⊆ S' → x ≤ y → t ≤ t' →
      x ∈ coalitionSet o L S → y ∈ coalitionSet o L S' →
        G t' x S - G t x S ≤ G t' y S' - G t y S' := by
  constructor
  · intro h S S' x y t t' hS hx ht h1 h2
    exact h (x := (x, S)) (y := (y, S')) ⟨hx, hS⟩ ht ⟨h1, trivial⟩ ⟨h2, trivial⟩ ⟨h1, trivial⟩
      ⟨h2, trivial⟩
  · rintro h ⟨x, S⟩ ⟨y, S'⟩ t t' hxy ht h1 h2 _ _
    exact h S S' x y t t' hxy.2 hxy.1 ht h1.1 h2.1

/-- **Meaning of a complementary parameter** (Topkis, pp. 246-247): the advantage of higher activity
levels and of a larger coalition, in terms of the return, increases with the parameter. -/
theorem claim_5_4_parameter_meaning [Preorder T] : IsActivityParameter o G L ↔
    ∀ (S S' : Finset ι) (x y : A → ℝ), S ⊆ S' → x ≤ y → x ∈ coalitionSet o L S →
      y ∈ coalitionSet o L S' → Monotone fun t => G t y S' - G t x S := by
  rw [activityParameter_iff]
  constructor
  · intro h S S' x y hS hxy h1 h2 t t' ht
    have := h S S' x y t t' hS hxy ht h1 h2
    simp only
    linarith
  · intro h S S' x y t t' hS hxy ht h1 h2
    have := h S S' x y hS hxy h1 h2 ht
    simp only at this
    linarith

/-- The optimal activity levels increase with the coalition and the parameter together. -/
theorem claim_5_4_joint_increasing [Preorder T] [DecidableEq ι]
    (h : ∀ t, IsComplementaryActivityGame o (G t) L) (hG : IsActivityParameter o G L)
    {t t' : T} (ht : t ≤ t') {S S' : Finset ι} (hS : S ⊆ S') :
    InducedLE (optimalLevels o (G t) L S) (optimalLevels o (G t') L S') := by
  intro x hx y hy
  obtain ⟨h1, h2⟩ := claim_5_4_feasible_increasing (h t).sublattice (h t).game.nonneg
    (Set.mem_univ S) (Set.mem_univ S') hS hx.1 hy.1
  have h3 := (h t').supermodular (x := (x, S)) hx.1 (y := (y, S')) hy.1
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hS, inf_eq_left.2 hS] at h3
  have h4 := activityParameter_iff.1 hG S S (x ⊓ y) x t t' subset_rfl inf_le_left ht h1 hx.1
  have h5 := hx.2 _ h1
  have h6 := hy.2 _ h2
  simp only at h5 h6
  exact ⟨⟨h1, fun z hz => (hx.2 z hz).trans (by simp only; linarith)⟩,
    h2, fun z hz => (hy.2 z hz).trans (by simp only; linarith)⟩

/-- **Theorem 5.4.3**, first statement (Topkis, p. 247): with a complementary parameter the set of
optimal activity levels of a coalition is increasing in the parameter. -/
theorem theorem_5_4_3 [Preorder T] [DecidableEq ι]
    (h : ∀ t, IsComplementaryActivityGame o (G t) L) (hG : IsActivityParameter o G L)
    (S : Finset ι) : IncreasingCorrOn (fun t => optimalLevels o (G t) L S) Set.univ :=
  fun _ _ _ _ ht => claim_5_4_joint_increasing h hG ht subset_rfl

/-- **Theorem 5.4.3**, second statement (Topkis, p. 247): in playable games each coalition has a
greatest and a least vector of optimal activity levels for each parameter, and both are increasing
in the parameter. -/
theorem theorem_5_4_3_playable [Preorder T] [DecidableEq ι]
    (h : ∀ t, IsComplementaryActivityGame o (G t) L) (hG : IsActivityParameter o G L)
    (hp : ∀ t, IsPlayable o (G t) L) (S : Finset ι) :
    IncreasingExtremes (fun t => optimalLevels o (G t) L S) Set.univ := by
  by_cases hT : Nonempty T
  · obtain ⟨t₀⟩ := hT
    have hX := coalitionSet_isSublattice (o := o) (h t₀).sublattice S
    refine (theorem_2_8_3_a_compact (f := fun x t => G t x S) (S := fun _ => coalitionSet o L S)
      (X := coalitionSet o L S) (D := Set.univ) (fun _ _ _ _ _ => inducedLE_self_iff.2 hX)
      (fun _ _ => subset_rfl) (fun t _ => (claim_5_4_complementarity (h t)).1 S) ?_
      (fun t _ => claim_5_4_nonempty (h t).game.zero_mem S)
      (fun t _ => coalitionSet_isCompact (hp t).compact S) fun t _ => (hp t).usc S).2
    intro x y t t' hxy ht h1 h2 _ _
    exact activityParameter_iff.1 hG S S x y t t' subset_rfl hxy ht h1.1 h2.1
  · have hE : ∀ t : T, False := fun t => hT ⟨t⟩
    exact ⟨fun t => (hE t).elim, fun t => (hE t).elim, fun t => (hE t).elim,
      fun t => (hE t).elim, fun _ _ t => (hE t).elim, fun _ _ t => (hE t).elim⟩

/-- **Theorem 5.4.4** (Topkis, p. 247): a complementary parameter of activity optimization games
with complementarity is a complementary parameter of the games in characteristic function form. -/
theorem theorem_5_4_4 [Preorder T] [DecidableEq ι]
    (h : ∀ t, IsComplementaryActivityGame o (G t) L) (hG : IsActivityParameter o G L) :
    IsComplementaryParameter fun t => charFn o (G t) L := by
  rw [claim_5_2_complementary_iff]
  intro S S' hS t t' ht
  have h1 : charFn o (G t) L S' + charFn o (G t') L S ≤
      charFn o (G t') L S' + charFn o (G t) L S := by
    refine charFn_add_le (h t).game.zero_mem fun x hx y hy => ?_
    obtain ⟨h1, h2⟩ := coalitionSet_sup_inf (h t).sublattice (h t).game.nonneg hy hx
    rw [Finset.union_eq_right.2 hS] at h1
    rw [Finset.inter_eq_left.2 hS] at h2
    have h3 := (h t).supermodular (x := (y, S)) hy (y := (x, S')) hx
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hS, inf_eq_left.2 hS] at h3
    have h4 := activityParameter_iff.1 hG S S' y (y ⊔ x) t t' hS le_sup_left ht hy h1
    have h5 := le_charFn (h t').game h1
    have h6 := le_charFn (h t).game h2
    linarith
  simp only
  linarith

/-- **Corollary 5.4.1** (Topkis, p. 248): with a complementary parameter the greedy payoff vector of
each permutation of the players and the Shapley value are increasing in the parameter. -/
theorem corollary_5_4_1 [Preorder T] [Fintype ι] [DecidableEq ι]
    (h : ∀ t, IsComplementaryActivityGame o (G t) L) (hG : IsActivityParameter o G L) :
    (∀ π : Fin (Fintype.card ι) ≃ ι, Monotone fun t => greedy (charFn o (G t) L) π) ∧
      Monotone fun t => shapley (charFn o (G t) L) :=
  ⟨theorem_5_2_7_a (theorem_5_4_4 h hG), theorem_5_2_7_b (theorem_5_4_4 h hG)⟩

/-- **The extreme points of the core increase with the parameter** (Topkis, p. 250 and the other
examples of Section 5.5, from Corollary 5.4.1 and Theorem 5.2.4(a)): the extreme points of the core
are the greedy payoff vectors, one for each permutation, and each of them increases with `t`. -/
theorem corollary_5_4_1_extremePoints [Preorder T] [Fintype ι] [DecidableEq ι]
    (h : ∀ t, IsComplementaryActivityGame o (G t) L) (hG : IsActivityParameter o G L) :
    ∃ Y : (Fin (Fintype.card ι) ≃ ι) → T → ι → ℝ, (∀ π, Monotone (Y π)) ∧
      ∀ t, (core (charFn o (G t) L)).extremePoints ℝ = Set.range fun π => Y π t :=
  ⟨fun π t => greedy (charFn o (G t) L) π, (corollary_5_4_1 h hG).1,
    fun t => theorem_5_2_4_a (theorem_5_4_1 (h t))⟩

/-- **Theorem 5.4.5** (Topkis, p. 248): with a parameter that is both complementary and
supermodular, the characteristic function is supermodular in the parameter for each coalition. -/
theorem theorem_5_4_5 [Lattice T] [DecidableEq ι]
    (h : ∀ t, IsComplementaryActivityGame o (G t) L) (hG : IsActivityParameter o G L)
    (hs : IsSupermodularParameter o G L) (S : Finset ι) :
    SupermodularOn (fun t => charFn o (G t) L S) Set.univ := by
  by_cases hT : Nonempty T
  · obtain ⟨t₀⟩ := hT
    have hX := coalitionSet_isSublattice (o := o) (h t₀).sublattice S
    refine theorem_2_7_6_prod (f := fun p : (A → ℝ) × T => G p.2 p.1 S) hX isSublattice_univ
      (claim_5_4_nonempty (h t₀).game.zero_mem S) ?_ fun t _ => (h t).game.bddAbove S
    refine theorem_2_6_2_prod (f := fun x t => G t x S) hX isSublattice_univ ?_
      (fun t _ => (claim_5_4_complementarity (h t)).1 S) fun x hx => hs S x hx
    intro x y t t' hxy ht h1 h2 _ _
    exact activityParameter_iff.1 hG S S x y t t' subset_rfl hxy ht h1.1 h2.1
  · exact fun t => (hT ⟨t⟩).elim

/-! ### The results in one statement -/

/-- **The results of Section 5.4 for one game** (Topkis, pp. 245-246): in a playable activity
optimization game with complementarity the characteristic function is an attained maximum and gives
a convex game, the sets of optimal activity levels increase with the coalition, and there are a
greatest and a least optimal vector, which increase with the coalition. -/
theorem claim_5_4_statics [DecidableEq ι] {g : (A → ℝ) → Finset ι → ℝ}
    (h : IsComplementaryActivityGame o g L) (hp : IsPlayable o g L) :
    IsConvexGame (charFn o g L) ∧
      (∀ S, IsGreatest ((fun x => g x S) '' coalitionSet o L S) (charFn o g L S)) ∧
        IncreasingCorrOn (optimalLevels o g L) Set.univ ∧
          IncreasingExtremes (optimalLevels o g L) Set.univ :=
  ⟨theorem_5_4_1 h, claim_5_4_attained hp h.game.zero_mem, theorem_5_4_2 h,
    theorem_5_4_2_playable h hp⟩

/-- **The results of Section 5.4 for a complementary parameter** (Topkis, pp. 247-248): the optimal
activity levels, the greedy payoff vectors, which are the extreme points of the core, and the
Shapley value increase with the parameter. -/
theorem claim_5_4_parameter_statics [Preorder T] [Fintype ι] [DecidableEq ι]
    (h : ∀ t, IsComplementaryActivityGame o (G t) L) (hG : IsActivityParameter o G L) :
    (∀ S, IncreasingCorrOn (fun t => optimalLevels o (G t) L S) Set.univ) ∧
      (∀ π : Fin (Fintype.card ι) ≃ ι, Monotone fun t => greedy (charFn o (G t) L) π) ∧
        (∀ t, (core (charFn o (G t) L)).extremePoints ℝ =
          Set.range fun π : Fin (Fintype.card ι) ≃ ι => greedy (charFn o (G t) L) π) ∧
            Monotone fun t => shapley (charFn o (G t) L) :=
  ⟨theorem_5_4_3 h hG, (corollary_5_4_1 h hG).1,
    fun t => theorem_5_2_4_a (theorem_5_4_1 (h t)), (corollary_5_4_1 h hG).2⟩

end Topkis.ActivityGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The production game with common procurement of inputs

Topkis, *Supermodularity and Complementarity*, Section 5.5.2 (pp. 250-252), after some lemmas that
all examples of Section 5.5 use.

Firm `i` produces `x i ∈ Λ i` and has the return `r i (x i)`; each unit of its product needs
`a i j` units of input `j`, and `z` units of input `j` cost `c j z`. The activities are the
production levels, so the activities are the firms, and each firm owns its activity.

* `procurementReturn`, `IsProcurementModel`: the model; `claim_5_5_2_game`, `claim_5_5_2_charFn`.
* `claim_5_5_2_playable`, `claim_5_5_2_complementarity`, `claim_5_5_2_statics`: with concave costs
  the game is convex and optimal production levels increase with the coalition.
* `claim_5_5_2_parameter`, `claim_5_5_2_parameter_statics`, `claim_5_5_2_supermodular`,
  `claim_5_5_2_separate_components`: games with a parameter.
* `procurementInstance_model` and the theorems after it: a concrete game.
-/

namespace Topkis.ActivityGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics Topkis.ConvexGames

variable {ι κ T : Type*}

/-! ### Lemmas for the examples -/

/-- The negative of a lower semicontinuous function is upper semicontinuous. -/
theorem tool_usc_neg {α : Type*} [TopologicalSpace α] {f : α → ℝ} {s : Set α}
    (h : LowerSemicontinuousOn f s) : UpperSemicontinuousOn (fun x => -f x) s := by
  intro x hx r hr
  filter_upwards [h x hx (-r) (by linarith)] with y hy
  linarith

/-- A function of one real variable is a valuation. -/
theorem tool_chain (f : ℝ → ℝ) (u v : ℝ) : f (u ⊔ v) + f (u ⊓ v) = f u + f v := by
  rcases le_total u v with h | h
  · rw [sup_eq_right.2 h, inf_eq_left.2 h, add_comm]
  · rw [sup_eq_left.2 h, inf_eq_right.2 h]

/-- A sum over the players outside the coalition is a valuation of the coalition. -/
theorem tool_sum_compl [Fintype ι] [DecidableEq ι] (F : ι → ℝ) (S S' : Finset ι) :
    ∑ i ∈ (S ∪ S')ᶜ, F i + ∑ i ∈ (S ∩ S')ᶜ, F i = ∑ i ∈ Sᶜ, F i + ∑ i ∈ S'ᶜ, F i := by
  have h1 := Finset.sum_add_sum_compl (S ∪ S') F
  have h2 := Finset.sum_add_sum_compl (S ∩ S') F
  have h3 := Finset.sum_add_sum_compl S F
  have h4 := Finset.sum_add_sum_compl S' F
  have h5 := Finset.sum_union_inter (s₁ := S) (s₂ := S') (f := F)
  linarith

/-- A sum of nonnegative terms over the players outside the coalition falls when the coalition
grows. -/
theorem tool_sum_compl_anti [Fintype ι] [DecidableEq ι] {F : ι → ℝ} (hF : ∀ i, 0 ≤ F i)
    {S S' : Finset ι} (h : S ⊆ S') : ∑ i ∈ S'ᶜ, F i ≤ ∑ i ∈ Sᶜ, F i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.compl_subset_compl.2 h) fun i _ _ => hF i

/-- Terms outside the coalition cancel. -/
theorem tool_sum_cancel [Fintype ι] [DecidableEq ι] {F G : ι → ℝ} {S : Finset ι}
    (h : ∀ i, i ∉ S → F i = G i) : ∑ i, F i - ∑ i ∈ Sᶜ, G i = ∑ i ∈ S, F i := by
  rw [← Finset.sum_add_sum_compl S F,
    Finset.sum_congr rfl fun i hi => h i (Finset.mem_compl.1 hi)]
  ring

/-- Terms outside the coalition that are zero can be left out. -/
theorem tool_sum_zero {M : Type*} [AddCommMonoid M] [Fintype ι] {F : ι → M} {S : Finset ι}
    (h : ∀ i, i ∉ S → F i = 0) : ∑ i, F i = ∑ i ∈ S, F i :=
  (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => h i hi).symm

/-- Two optimization problems with the same attainable returns have the same value. -/
theorem tool_sSup_image_eq {α β : Type*} {X : Set α} {Y : Set β} {u : α → ℝ} {v : β → ℝ}
    (h1 : ∀ x ∈ X, ∃ y ∈ Y, v y = u x) (h2 : ∀ y ∈ Y, ∃ x ∈ X, u x = v y) :
    sSup (u '' X) = sSup (v '' Y) := by
  congr 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact h1 x hx
  · rintro ⟨y, hy, rfl⟩
    exact h2 y hy

/-- A box in `ℝ^ι` is a sublattice. -/
theorem tool_box_sublattice (Λ : ι → Set ℝ) : IsSublattice (Set.univ.pi Λ) := by
  refine ⟨fun x hx y hy i hi => ?_, fun x hx y hy i hi => ?_⟩
  · rcases le_total (x i) (y i) with h | h
    · rw [Pi.sup_apply, sup_eq_right.2 h]
      exact hy i hi
    · rw [Pi.sup_apply, sup_eq_left.2 h]
      exact hx i hi
  · rcases le_total (x i) (y i) with h | h
    · rw [Pi.inf_apply, inf_eq_left.2 h]
      exact hx i hi
    · rw [Pi.inf_apply, inf_eq_right.2 h]
      exact hy i hi

/-! ### The model -/

/-- The return `g(x, S)` in the production game with common procurement (Topkis, p. 251). -/
noncomputable def procurementReturn [Fintype ι] [DecidableEq ι] [Fintype κ] (a : ι → κ → ℝ)
    (r : ι → ℝ → ℝ) (c : κ → ℝ → ℝ) (x : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ i, r i (x i) - ∑ i ∈ Sᶜ, r i 0 - ∑ j, c j (∑ i, a i j * x i)

variable (a : ι → κ → ℝ) (r : ι → ℝ → ℝ) (c : κ → ℝ → ℝ) (Λ : ι → Set ℝ)

/-- The assumptions on the **production game with common procurement** (Topkis, pp. 250-251). -/
structure IsProcurementModel [Fintype ι] [DecidableEq ι] [Fintype κ] : Prop where
  zero_mem : ∀ i, 0 ∈ Λ i
  nonneg : ∀ i, ∀ u ∈ Λ i, 0 ≤ u
  input_nonneg : ∀ i j, 0 ≤ a i j
  cost_zero : ∀ j, c j 0 = 0
  bddAbove : ∀ S, BddAbove ((fun x => procurementReturn a r c x S) '' Set.univ.pi Λ)

variable {a r c Λ} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The return of a coalition with levels in `X(S)` contains only its members. -/
theorem procurementReturn_eq {x : ι → ℝ} {S : Finset ι} (hx : ∀ i, i ∉ S → x i = 0) :
    procurementReturn a r c x S =
      ∑ i ∈ S, r i (x i) - ∑ j, c j (∑ i ∈ S, a i j * x i) := by
  have h1 : ∑ i, r i (x i) - ∑ i ∈ Sᶜ, r i 0 = ∑ i ∈ S, r i (x i) :=
    tool_sum_cancel fun i hi => by rw [hx i hi]
  have h2 : ∀ j, ∑ i, a i j * x i = ∑ i ∈ S, a i j * x i := fun j =>
    tool_sum_zero fun i hi => by rw [hx i hi, mul_zero]
  simp only [procurementReturn, h1, h2]

omit [Fintype ι] [DecidableEq ι] in
/-- The levels of the firms outside the coalition are zero. -/
theorem coalitionSet_some_apply {L : Set (ι → ℝ)} {S : Finset ι} {x : ι → ℝ}
    (hx : x ∈ coalitionSet some L S) (i : ι) (hi : i ∉ S) : x i = 0 :=
  hx.2 i i rfl hi

/-- **The production game with common procurement is an activity optimization game** (Topkis,
p. 251). -/
theorem claim_5_5_2_game (h : IsProcurementModel a r c Λ) :
    IsActivityGame some (procurementReturn a r c) (Set.univ.pi Λ) where
  zero_mem := fun i _ => h.zero_mem i
  nonneg := fun x hx i => h.nonneg i _ (hx i trivial)
  bddAbove := fun S => (h.bddAbove S).mono (Set.image_mono fun _ hx => hx.1)
  zero_return := by
    rw [procurementReturn_eq (x := 0) fun _ _ => rfl]
    simp [h.cost_zero]
  public_return := fun x hx => by
    rw [procurementReturn_eq (coalitionSet_some_apply hx)]
    simp [h.cost_zero]

/-- The characteristic function in terms of the members of the coalition only (Topkis, p. 251). -/
theorem claim_5_5_2_charFn (h : IsProcurementModel a r c Λ) (S : Finset ι) :
    charFn some (procurementReturn a r c) (Set.univ.pi Λ) S =
      sSup ((fun x : ι → ℝ => ∑ i ∈ S, r i (x i) - ∑ j, c j (∑ i ∈ S, a i j * x i)) ''
        {x | ∀ i ∈ S, x i ∈ Λ i}) := by
  refine tool_sSup_image_eq (fun x hx => ⟨x, fun i _ => hx.1 i trivial,
    (procurementReturn_eq (coalitionSet_some_apply hx)).symm⟩) fun y hy => ?_
  have h0 : ∀ i, i ∉ S → S.piecewise y 0 i = 0 := fun i hi => by simp [hi]
  refine ⟨S.piecewise y 0, ⟨fun i _ => ?_, fun i k hk hi => ?_⟩, ?_⟩
  · by_cases hi : i ∈ S
    · simpa [hi] using hy i hi
    · simpa [hi] using h.zero_mem i
  · obtain rfl : i = k := Option.some.inj hk
    exact h0 i hi
  · rw [procurementReturn_eq h0]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by simp [hi]
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      exact Finset.sum_congr rfl fun i hi => by simp [hi]

/-- The game is **playable** if the sets `Λ i` are compact, the returns are upper semicontinuous and
the input costs are lower semicontinuous (Topkis, p. 251). Boundedness of the return is then
automatic, see `IsPlayable.bddAbove`. -/
theorem claim_5_5_2_playable (h0 : ∀ i, ∀ u ∈ Λ i, 0 ≤ u) (ha : ∀ i j, 0 ≤ a i j)
    (hΛ : ∀ i, IsCompact (Λ i)) (hr : ∀ i, UpperSemicontinuousOn (r i) (Λ i))
    (hc : ∀ j, LowerSemicontinuousOn (c j) (Set.Ici 0)) :
    IsPlayable some (procurementReturn a r c) (Set.univ.pi Λ) := by
  refine ⟨isCompact_univ_pi hΛ, fun S => ?_⟩
  have h1 : UpperSemicontinuousOn (fun x : ι → ℝ => ∑ i, r i (x i)) (coalitionSet some
      (Set.univ.pi Λ) S) := upperSemicontinuousOn_sum fun i _ =>
    (hr i).comp (g := fun x : ι → ℝ => x i) (continuous_apply i).continuousOn
      fun x hx => hx.1 i trivial
  have h2 : LowerSemicontinuousOn (fun x : ι → ℝ => ∑ j, c j (∑ i, a i j * x i))
      (coalitionSet some (Set.univ.pi Λ) S) := lowerSemicontinuousOn_sum fun j _ =>
    (hc j).comp (g := fun x : ι → ℝ => ∑ i, a i j * x i)
      (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).continuousOn
      fun x hx => Finset.sum_nonneg fun i _ => mul_nonneg (ha i j) (h0 i _ (hx.1 i trivial))
  have h3 := (h1.add (upperSemicontinuousOn_const (z := -∑ i ∈ Sᶜ, r i 0))).add (tool_usc_neg h2)
  have h4 : (fun x => procurementReturn a r c x S) = fun x => ∑ i, r i (x i) +
      -∑ i ∈ Sᶜ, r i 0 + -∑ j, c j (∑ i, a i j * x i) :=
    funext fun x => by simp only [procurementReturn]; ring
  rw [h4]
  exact h3

/-- **Complementarity** (Topkis, p. 251): with concave input costs the production game with common
procurement is an activity optimization game with complementarity. -/
theorem claim_5_5_2_complementarity (h : IsProcurementModel a r c Λ)
    (hc : ∀ j, ConcaveOn ℝ (Set.Ici 0) (c j)) :
    IsComplementaryActivityGame some (procurementReturn a r c) (Set.univ.pi Λ) := by
  refine ⟨claim_5_5_2_game h, tool_box_sublattice Λ, ?_⟩
  rintro ⟨x, S⟩ hx ⟨y, S'⟩ hy
  have h1 : ∑ i, r i ((x ⊔ y) i) + ∑ i, r i ((x ⊓ y) i) = ∑ i, r i (x i) + ∑ i, r i (y i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => tool_chain (r i) (x i) (y i)
  have h2 := tool_sum_compl (fun i => r i 0) S S'
  have h3 := submodularOn_iff.1 (submodularOn_sum Finset.univ fun j _ =>
    lemma_2_6_2_a_concave (a := fun i => a i j) (tool_box_sublattice Λ)
      (fun x hx => Finset.sum_nonneg fun i _ =>
        mul_nonneg (h.input_nonneg i j) (h.nonneg i _ (hx i trivial)))
      (fun i => h.input_nonneg i j) (hc j)) hx.1 hy.1
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, procurementReturn, Finset.sup_eq_union,
    Finset.inf_eq_inter]
  linarith

/-- **Consequences** (Topkis, p. 251): with concave costs and the conditions for a playable game,
the game is convex, the values are attained, and optimal production levels increase with the
coalition, as do the greatest and the least optimal levels. -/
theorem claim_5_5_2_statics (h : IsProcurementModel a r c Λ)
    (hc : ∀ j, ConcaveOn ℝ (Set.Ici 0) (c j)) (hΛ : ∀ i, IsCompact (Λ i))
    (hr : ∀ i, UpperSemicontinuousOn (r i) (Λ i))
    (hl : ∀ j, LowerSemicontinuousOn (c j) (Set.Ici 0)) :
    IsConvexGame (charFn some (procurementReturn a r c) (Set.univ.pi Λ)) ∧
      (∀ S, IsGreatest ((fun x => procurementReturn a r c x S) ''
        coalitionSet some (Set.univ.pi Λ) S)
          (charFn some (procurementReturn a r c) (Set.univ.pi Λ) S)) ∧
        IncreasingCorrOn (optimalLevels some (procurementReturn a r c) (Set.univ.pi Λ)) Set.univ ∧
          IncreasingExtremes (optimalLevels some (procurementReturn a r c) (Set.univ.pi Λ))
            Set.univ :=
  claim_5_4_statics (claim_5_5_2_complementarity h hc)
    (claim_5_5_2_playable h.nonneg h.input_nonneg hΛ hr hl)

/-! ### Games with a parameter -/

variable {R : T → ι → ℝ → ℝ} {C : T → κ → ℝ → ℝ}

/-- **Complementary parameter** (Topkis, p. 251): the parameter is complementary if the returns have
increasing differences in the production level and the parameter, the input costs have decreasing
differences in the quantity and the parameter, and the returns at level `0` increase with the
parameter. -/
theorem claim_5_5_2_parameter [Preorder T] (h0 : ∀ i, ∀ u ∈ Λ i, 0 ≤ u) (ha : ∀ i j, 0 ≤ a i j)
    (hR : ∀ i, IncreasingDiffOn (fun u t => R t i u) (Λ i ×ˢ Set.univ))
    (hC : ∀ j, DecreasingDiffOn (fun z t => C t j z) (Set.Ici 0 ×ˢ Set.univ))
    (hz : ∀ i, Monotone fun t => R t i 0) :
    IsActivityParameter some (fun t => procurementReturn a (R t) (C t)) (Set.univ.pi Λ) := by
  rw [activityParameter_iff]
  intro S S' x y t t' hS hxy ht hx hy
  have h1 : ∑ i, (R t' i (x i) - R t i (x i)) ≤ ∑ i, (R t' i (y i) - R t i (y i)) :=
    Finset.sum_le_sum fun i _ => hR i (hxy i) ht ⟨hx.1 i trivial, trivial⟩
      ⟨hy.1 i trivial, trivial⟩ ⟨hx.1 i trivial, trivial⟩ ⟨hy.1 i trivial, trivial⟩
  have h2 : ∑ i ∈ S'ᶜ, (R t' i 0 - R t i 0) ≤ ∑ i ∈ Sᶜ, (R t' i 0 - R t i 0) :=
    tool_sum_compl_anti (fun i => sub_nonneg.2 (hz i ht)) hS
  have hn : ∀ z ∈ Set.univ.pi Λ, ∀ j, 0 ≤ ∑ i, a i j * z i := fun z hz j =>
    Finset.sum_nonneg fun i _ => mul_nonneg (ha i j) (h0 i _ (hz i trivial))
  have h3 : ∑ j, (-C t' j (∑ i, a i j * x i) - -C t j (∑ i, a i j * x i)) ≤
      ∑ j, (-C t' j (∑ i, a i j * y i) - -C t j (∑ i, a i j * y i)) :=
    Finset.sum_le_sum fun j _ => hC j
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxy i) (ha i j)) ht
      ⟨hn x hx.1 j, trivial⟩ ⟨hn y hy.1 j, trivial⟩ ⟨hn x hx.1 j, trivial⟩ ⟨hn y hy.1 j, trivial⟩
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at h1 h2 h3
  simp only [procurementReturn]
  linarith

/-- **Consequences for the parameter** (Topkis, pp. 251-252): optimal production levels, the extreme
points of the core and the Shapley value increase with the parameter. -/
theorem claim_5_5_2_parameter_statics [Preorder T]
    (h : ∀ t, IsProcurementModel a (R t) (C t) Λ)
    (hc : ∀ t j, ConcaveOn ℝ (Set.Ici 0) (C t j))
    (hR : ∀ i, IncreasingDiffOn (fun u t => R t i u) (Λ i ×ˢ Set.univ))
    (hC : ∀ j, DecreasingDiffOn (fun z t => C t j z) (Set.Ici 0 ×ˢ Set.univ))
    (hz : ∀ i, Monotone fun t => R t i 0) (f : T → Finset ι → ℝ)
    (hf : f = fun t => charFn some (procurementReturn a (R t) (C t)) (Set.univ.pi Λ)) :
    (∀ S, IncreasingCorrOn (fun t => optimalLevels some (procurementReturn a (R t) (C t))
      (Set.univ.pi Λ) S) Set.univ) ∧
      (∀ π : Fin (Fintype.card ι) ≃ ι, Monotone fun t => greedy (f t) π) ∧
        (∀ t, (core (f t)).extremePoints ℝ =
          Set.range fun π : Fin (Fintype.card ι) ≃ ι => greedy (f t) π) ∧
            Monotone fun t => shapley (f t) := by
  subst hf
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  · exact ⟨fun S t => hT.elim t, fun π t => hT.elim t, fun t => hT.elim t, fun t => hT.elim t⟩
  · exact claim_5_4_parameter_statics (fun t => claim_5_5_2_complementarity (h t) (hc t))
      (claim_5_5_2_parameter (h t₀).nonneg (h t₀).input_nonneg hR hC hz)

/-- **Supermodular parameter** (Topkis, p. 252): if moreover the returns are supermodular and the
input costs submodular in the parameter, and the returns at level `0` are submodular in it (the book
assumes that they do not depend on it), then the parameter is supermodular. -/
theorem claim_5_5_2_supermodular [Lattice T] (h0 : ∀ i, ∀ u ∈ Λ i, 0 ≤ u)
    (ha : ∀ i j, 0 ≤ a i j)
    (hR : ∀ i, ∀ u ∈ Λ i, SupermodularOn (fun t => R t i u) Set.univ)
    (hC : ∀ j, ∀ z, 0 ≤ z → SubmodularOn (fun t => C t j z) Set.univ)
    (hz : ∀ i, SubmodularOn (fun t => R t i 0) Set.univ) :
    IsSupermodularParameter some (fun t => procurementReturn a (R t) (C t)) (Set.univ.pi Λ) := by
  intro S x hx t _ t' _
  have h1 := supermodularOn_sum Finset.univ (fun i _ => hR i (x i) (hx.1 i trivial))
    (Set.mem_univ t) (Set.mem_univ t')
  have h2 := submodularOn_iff.1 (submodularOn_sum Sᶜ fun i _ => hz i)
    (Set.mem_univ t) (Set.mem_univ t')
  have h3 := submodularOn_iff.1 (submodularOn_sum Finset.univ fun j _ =>
    hC j (∑ i, a i j * x i) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (ha i j) (h0 i _ (hx.1 i trivial)))) (Set.mem_univ t) (Set.mem_univ t')
  simp only [procurementReturn]
  linarith

/-- **The characteristic function is supermodular in the parameter** (Topkis, p. 252). -/
theorem claim_5_5_2_supermodular_charFn [Lattice T]
    (h : ∀ t, IsProcurementModel a (R t) (C t) Λ)
    (hc : ∀ t j, ConcaveOn ℝ (Set.Ici 0) (C t j))
    (hR : ∀ i, IncreasingDiffOn (fun u t => R t i u) (Λ i ×ˢ Set.univ))
    (hC : ∀ j, DecreasingDiffOn (fun z t => C t j z) (Set.Ici 0 ×ˢ Set.univ))
    (hR' : ∀ i, ∀ u ∈ Λ i, SupermodularOn (fun t => R t i u) Set.univ)
    (hC' : ∀ j, ∀ z, 0 ≤ z → SubmodularOn (fun t => C t j z) Set.univ)
    (hz : ∀ i t t', R t i 0 = R t' i 0) (S : Finset ι) :
    SupermodularOn (fun t => charFn some (procurementReturn a (R t) (C t)) (Set.univ.pi Λ) S)
      Set.univ := by
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  · exact fun t => hT.elim t
  · refine theorem_5_4_5 (fun t => claim_5_5_2_complementarity (h t) (hc t))
      (claim_5_5_2_parameter (h t₀).nonneg (h t₀).input_nonneg hR hC fun i t t' _ =>
        (hz i t t').le) (claim_5_5_2_supermodular (h t₀).nonneg (h t₀).input_nonneg hR' hC'
          fun i => submodularOn_iff.2 fun t _ t' _ => ?_) S
    simp only [hz i _ t₀, le_refl]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
/-- A function of one component of a vector parameter is a valuation. -/
theorem tool_component (F : ℝ → ℝ) (P : Sublattice (ι → ℝ)) (i : ι) :
    SupermodularOn (fun t : P => F (t.1 i)) Set.univ ∧
      SubmodularOn (fun t : P => F (t.1 i)) Set.univ :=
  ⟨fun t _ t' _ => (tool_chain F (t.1 i) (t'.1 i)).ge,
    submodularOn_iff.2 fun t _ t' _ => (tool_chain F (t.1 i) (t'.1 i)).le⟩

/-- **Parameters with separate components** (Topkis, p. 252): the conditions for a supermodular
parameter hold if `T` is a sublattice of `ℝ^{n+k}`, the return of firm `i` depends only on the
component `i` and the cost of input `j` only on the component `n + j` of the parameter. The returns
at level `0` may depend on the parameter here. -/
theorem claim_5_5_2_separate_components (P : Sublattice (ι ⊕ κ → ℝ)) (ρ : ι → ℝ → ℝ → ℝ)
    (γ : κ → ℝ → ℝ → ℝ) (h0 : ∀ i, ∀ u ∈ Λ i, 0 ≤ u) (ha : ∀ i j, 0 ≤ a i j) :
    IsSupermodularParameter some (fun t : P => procurementReturn a
      (fun i u => ρ i (t.1 (Sum.inl i)) u) fun j z => γ j (t.1 (Sum.inr j)) z)
        (Set.univ.pi Λ) :=
  claim_5_5_2_supermodular h0 ha
    (fun i u _ => (tool_component (fun s => ρ i s u) P (Sum.inl i)).1)
    (fun j z _ => (tool_component (fun s => γ j s z) P (Sum.inr j)).2)
    fun i => (tool_component (fun s => ρ i s 0) P (Sum.inl i)).2

/-! ### An instance -/

/-- The cost `2 z` for `z ≤ 1` and `1 + z` for more: a concave cost function. -/
noncomputable def discountCost (z : ℝ) : ℝ := min (2 * z) (1 + z)

/-- The cost function `discountCost` is concave. -/
theorem discountCost_concave : ConcaveOn ℝ (Set.Ici 0) discountCost := by
  have h1 : ConcaveOn ℝ (Set.Ici (0 : ℝ)) fun z => 2 * z :=
    ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => le_of_eq (by simp only [smul_eq_mul]; ring)⟩
  have h2 : ConcaveOn ℝ (Set.Ici (0 : ℝ)) fun z => 1 + z :=
    ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => le_of_eq (by
      simp only [smul_eq_mul]; linear_combination hab)⟩
  exact h1.inf h2

/-- An instance of the model with a parameter: production levels in `[0, 1]`, one unit of one input
for each unit of output, returns `(t + 1) u` for `t ≥ 0`, and the input cost `discountCost`. -/
theorem procurementInstance_model (t : NNReal) :
    IsProcurementModel (ι := ι) (κ := Unit) (fun _ _ => 1) (fun _ u => ((t : ℝ) + 1) * u)
      (fun _ => discountCost) fun _ => Set.Icc 0 1 where
  zero_mem := fun _ => ⟨le_rfl, zero_le_one⟩
  nonneg := fun _ _ hu => hu.1
  input_nonneg := fun _ _ => zero_le_one
  cost_zero := fun _ => by simp [discountCost]
  bddAbove := fun S => by
    refine (isCompact_univ_pi fun _ : ι => isCompact_Icc).bddAbove_image ?_
    unfold procurementReturn discountCost
    fun_prop

/-- The instance satisfies all conditions of Section 5.5.2, so that all consequences hold for it. -/
theorem procurementInstance_statics :
    (∀ t : NNReal, IsConvexGame (charFn some (procurementReturn (ι := ι) (κ := Unit)
      (fun _ _ => 1) (fun _ u => ((t : ℝ) + 1) * u) fun _ => discountCost)
        (Set.univ.pi fun _ => Set.Icc 0 1))) ∧
      Monotone fun t : NNReal => shapley (charFn some (procurementReturn (ι := ι) (κ := Unit)
        (fun _ _ => 1) (fun _ u => ((t : ℝ) + 1) * u) fun _ => discountCost)
          (Set.univ.pi fun _ => Set.Icc 0 1)) := by
  refine ⟨fun t => theorem_5_4_1 (claim_5_5_2_complementarity (procurementInstance_model t)
    fun _ => discountCost_concave), (claim_5_5_2_parameter_statics procurementInstance_model
      (fun _ _ => discountCost_concave) (fun i u v s t huv hst _ _ _ _ => ?_)
      (fun j u v s t _ _ _ _ _ _ => by simp) (fun i s t _ => by simp) _ rfl).2.2.2⟩
  have : (s : ℝ) ≤ t := hst
  nlinarith

/-- In the instance with `t = 1` a nonempty coalition earns the number of its members minus `1`: a
firm alone earns nothing, and joint procurement pays. -/
theorem procurementInstance_values {S : Finset ι} (hS : S.Nonempty) :
    charFn some (procurementReturn (ι := ι) (κ := Unit) (fun _ _ => 1)
      (fun _ u => (((1 : NNReal) : ℝ) + 1) * u) fun _ => discountCost)
        (Set.univ.pi fun _ => Set.Icc 0 1) S = (S.card : ℝ) - 1 := by
  have hc : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  have h0 : ∀ i, i ∉ S → S.piecewise (1 : ι → ℝ) 0 i = 0 := fun i hi => by simp [hi]
  have h1 : ∑ i ∈ S, S.piecewise (1 : ι → ℝ) 0 i = S.card := by
    have h : ∀ i ∈ S, S.piecewise (1 : ι → ℝ) 0 i = 1 := fun i hi => by simp [hi]
    rw [Finset.sum_congr rfl h]
    simp
  have h2 : procurementReturn (ι := ι) (κ := Unit) (fun _ _ => 1)
      (fun _ u => (((1 : NNReal) : ℝ) + 1) * u) (fun _ => discountCost)
        (S.piecewise 1 0) S = S.card - 1 := by
    rw [procurementReturn_eq h0]
    simp only [← Finset.mul_sum, h1, Finset.univ_unique, Finset.sum_singleton, discountCost,
      NNReal.coe_one, one_mul]
    rw [min_eq_right (by linarith)]
    ring
  rw [← h2]
  refine charFn_eq_of_optimal ⟨⟨fun i _ => ?_, fun i k hk hi => ?_⟩, fun y hy => ?_⟩
  · by_cases hi : i ∈ S <;> simp [hi]
  · obtain rfl : i = k := Option.some.inj hk
    exact h0 i hi
  · simp only [h2]
    rw [procurementReturn_eq (coalitionSet_some_apply hy)]
    have h3 : ∑ i ∈ S, y i ≤ S.card := by
      simpa using Finset.sum_le_card_nsmul S y 1 fun i _ => (hy.1 i trivial).2
    simp only [← Finset.mul_sum, Finset.univ_unique, Finset.sum_singleton, discountCost,
      NNReal.coe_one, one_mul]
    rcases min_choice (2 * ∑ i ∈ S, y i) (1 + ∑ i ∈ S, y i) with h | h <;> rw [h] <;> linarith

end Topkis.ActivityGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The general welfare game

Topkis, *Supermodularity and Complementarity*, Section 5.5.1 (pp. 249-250).

Consumers `i` consume a vector `z ∈ L₀` of public goods, the same for all members of a coalition,
and vectors `u i ∈ Λ i` of private goods, with utility `r i z (u i)`. The public goods cost `c z`
and the production of the vector `v` of private goods costs `b v`. The activities are
`κ₀ ⊕ ι × κ`: public goods, and private goods for each consumer.

* `welfareReturn`, `IsWelfareModel`: the model; `claim_5_5_1_game`, `claim_5_5_1_charFn`.
* `claim_5_5_1_playable`, `claim_5_5_1_complementarity`, `claim_5_5_1_statics`: with supermodular
  utilities, a submodular cost of public goods and cost complementarity for private goods the game
  is convex and optimal consumption increases with the coalition. The book states cost
  complementarity as concavity in each component together with submodularity;
  `claim_5_5_1_cost_condition` derives it from these.
* `claim_5_5_1_consumption_bounds`, `claim_5_5_1_marginal_cost`, `claim_5_5_1_scope`,
  `claim_5_5_1_returns_to_scale`, `claim_5_5_1_marginal_utility`: the remarks on p. 250.
* `claim_5_5_1_parameter`, `claim_5_5_1_parameter_statics`, `claim_5_5_1_supermodular`: games with
  a parameter.
* `welfareInstance_model` and the theorems after it: a concrete game.
-/

namespace Topkis.ActivityGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics Topkis.ConvexGames

variable {ι κ₀ κ T : Type*}

/-- The owner of an activity in the general welfare game: no owner for a public good, and consumer
`i` for the private goods that `i` consumes. -/
def welfareOwner : κ₀ ⊕ ι × κ → Option ι
  | Sum.inl _ => none
  | Sum.inr p => some p.1

/-- The vector of public goods. -/
def publicGoods (x : κ₀ ⊕ ι × κ → ℝ) : κ₀ → ℝ := fun l => x (Sum.inl l)

/-- The vector of private goods of consumer `i`. -/
def privateGoods (x : κ₀ ⊕ ι × κ → ℝ) (i : ι) : κ → ℝ := fun l => x (Sum.inr (i, l))

/-- The set `L` of the feasible consumption vectors (Topkis, p. 249). -/
def welfareSet (L₀ : Set (κ₀ → ℝ)) (Λ : ι → Set (κ → ℝ)) : Set (κ₀ ⊕ ι × κ → ℝ) :=
  {x | publicGoods x ∈ L₀ ∧ ∀ i, privateGoods x i ∈ Λ i}

/-- The return `g(x, S)` in the general welfare game (Topkis, p. 249). -/
noncomputable def welfareReturn [Fintype ι] [DecidableEq ι] (r : ι → (κ₀ → ℝ) → (κ → ℝ) → ℝ)
    (c : (κ₀ → ℝ) → ℝ) (b : (κ → ℝ) → ℝ) (x : κ₀ ⊕ ι × κ → ℝ) (S : Finset ι) : ℝ :=
  ∑ i, r i (publicGoods x) (privateGoods x i) - ∑ i ∈ Sᶜ, r i 0 0 - c (publicGoods x) -
    b (∑ i, privateGoods x i)

variable [Fintype ι] [DecidableEq ι]

variable (r : ι → (κ₀ → ℝ) → (κ → ℝ) → ℝ) (c : (κ₀ → ℝ) → ℝ) (b : (κ → ℝ) → ℝ)
  (L₀ : Set (κ₀ → ℝ)) (Λ : ι → Set (κ → ℝ))

/-- The assumptions on the **general welfare game** (Topkis, p. 249). -/
structure IsWelfareModel : Prop where
  zero_mem_public : 0 ∈ L₀
  zero_mem : ∀ i, 0 ∈ Λ i
  nonneg_public : ∀ z ∈ L₀, 0 ≤ z
  nonneg : ∀ i, ∀ u ∈ Λ i, 0 ≤ u
  public_cost_nonneg : ∀ z ∈ L₀, 0 ≤ c z
  public_cost_zero : c 0 = 0
  private_cost_zero : b 0 = 0
  utility_zero : ∀ i, ∀ z ∈ L₀, r i z 0 = 0
  bddAbove : ∀ S, BddAbove ((fun x => welfareReturn r c b x S) '' welfareSet L₀ Λ)

variable {r c b L₀ Λ}

omit [Fintype ι] [DecidableEq ι] in
/-- The consumers outside the coalition consume no private goods. -/
theorem coalitionSet_welfare_apply {L : Set (κ₀ ⊕ ι × κ → ℝ)} {S : Finset ι}
    {x : κ₀ ⊕ ι × κ → ℝ} (hx : x ∈ coalitionSet welfareOwner L S) (i : ι) (hi : i ∉ S) :
    privateGoods x i = 0 :=
  funext fun l => hx.2 (Sum.inr (i, l)) i rfl hi

/-- The return of a coalition with levels in `X(S)` contains only its members. -/
theorem welfareReturn_eq {x : κ₀ ⊕ ι × κ → ℝ} {S : Finset ι}
    (hx : ∀ i, i ∉ S → privateGoods x i = 0) (h0 : ∀ i, r i 0 0 = 0)
    (hr : ∀ i, r i (publicGoods x) 0 = 0) : welfareReturn r c b x S =
      ∑ i ∈ S, r i (publicGoods x) (privateGoods x i) - c (publicGoods x) -
        b (∑ i ∈ S, privateGoods x i) := by
  have h1 : ∑ i, r i (publicGoods x) (privateGoods x i) =
      ∑ i ∈ S, r i (publicGoods x) (privateGoods x i) :=
    tool_sum_zero fun i hi => by rw [hx i hi, hr]
  have h2 : ∑ i, privateGoods x i = ∑ i ∈ S, privateGoods x i := tool_sum_zero hx
  have h3 : ∑ i ∈ Sᶜ, r i 0 0 = 0 := Finset.sum_eq_zero fun i _ => h0 i
  rw [welfareReturn, h1, h2, h3, sub_zero]

/-- **The general welfare game is an activity optimization game** (Topkis, p. 249). -/
theorem claim_5_5_1_game (h : IsWelfareModel r c b L₀ Λ) :
    IsActivityGame welfareOwner (welfareReturn r c b) (welfareSet L₀ Λ) where
  zero_mem := ⟨h.zero_mem_public, h.zero_mem⟩
  nonneg := fun x hx k => by
    cases k with
    | inl l => exact h.nonneg_public _ hx.1 l
    | inr p => exact h.nonneg p.1 _ (hx.2 p.1) p.2
  bddAbove := fun S => (h.bddAbove S).mono (Set.image_mono fun _ hx => hx.1)
  zero_return := by
    have h0 := fun i => h.utility_zero i 0 h.zero_mem_public
    rw [welfareReturn_eq (x := 0) (fun _ _ => rfl) h0 h0]
    have h1 : publicGoods (0 : κ₀ ⊕ ι × κ → ℝ) = 0 := rfl
    simp [h1, h.public_cost_zero, h.private_cost_zero]
  public_return := fun x hx => by
    rw [welfareReturn_eq (coalitionSet_welfare_apply hx)
      (fun i => h.utility_zero i 0 h.zero_mem_public) fun i => h.utility_zero i _ hx.1.1]
    simpa [h.private_cost_zero] using h.public_cost_nonneg _ hx.1.1

/-- The characteristic function in terms of the members of the coalition only (Topkis, p. 249). -/
theorem claim_5_5_1_charFn (h : IsWelfareModel r c b L₀ Λ) (S : Finset ι) :
    charFn welfareOwner (welfareReturn r c b) (welfareSet L₀ Λ) S =
      sSup ((fun p : (κ₀ → ℝ) × (ι → κ → ℝ) => ∑ i ∈ S, r i p.1 (p.2 i) - c p.1 -
        b (∑ i ∈ S, p.2 i)) '' {p | p.1 ∈ L₀ ∧ ∀ i ∈ S, p.2 i ∈ Λ i}) := by
  have h0 := fun i => h.utility_zero i 0 h.zero_mem_public
  refine tool_sSup_image_eq (fun x hx => ⟨(publicGoods x, privateGoods x),
    ⟨hx.1.1, fun i _ => hx.1.2 i⟩, (welfareReturn_eq (coalitionSet_welfare_apply hx) h0
      fun i => h.utility_zero i _ hx.1.1).symm⟩) ?_
  rintro ⟨z, y⟩ ⟨hz, hy⟩
  simp only at hz hy
  let x : κ₀ ⊕ ι × κ → ℝ := Sum.elim z fun p => S.piecewise y 0 p.1 p.2
  have hx0 : publicGoods x = z := rfl
  have hx1 : ∀ i, privateGoods x i = S.piecewise y 0 i := fun _ => rfl
  have hi0 : ∀ i, i ∉ S → privateGoods x i = 0 := fun i hi => by simp [hx1, hi]
  have hi1 : ∀ i ∈ S, privateGoods x i = y i := fun i hi => by simp [hx1, hi]
  refine ⟨x, ⟨⟨hz, fun i => ?_⟩, fun k i hk hi => ?_⟩, ?_⟩
  · by_cases hi : i ∈ S
    · rw [hi1 i hi]
      exact hy i hi
    · rw [hi0 i hi]
      exact h.zero_mem i
  · cases k with
    | inl l => exact absurd hk (by simp [welfareOwner])
    | inr p =>
      obtain rfl : p.1 = i := Option.some.inj hk
      exact congrFun (hi0 p.1 hi) p.2
  · rw [welfareReturn_eq hi0 h0 fun i => h.utility_zero i _ hz, hx0, Finset.sum_congr rfl hi1,
      Finset.sum_congr rfl fun i hi => by rw [hi1 i hi]]

omit [Fintype ι] [DecidableEq ι] in
/-- The set of the feasible consumption vectors is compact if the sets for the public goods and for
each consumer are compact. -/
theorem welfareSet_isCompact (h0 : IsCompact L₀) (hΛ : ∀ i, IsCompact (Λ i)) :
    IsCompact (welfareSet L₀ Λ) := by
  have h1 := (h0.prod (isCompact_univ_pi hΛ)).image
    (f := fun p : (κ₀ → ℝ) × (ι → κ → ℝ) =>
      (Sum.elim p.1 fun q => p.2 q.1 q.2 : κ₀ ⊕ ι × κ → ℝ)) (by
        refine continuous_pi fun k => ?_
        cases k with
        | inl l => exact (continuous_apply l).comp continuous_fst
        | inr q =>
          exact (continuous_apply q.2).comp ((continuous_apply q.1).comp continuous_snd))
  refine (congrArg IsCompact ?_).mp h1
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hp.1, fun i => hp.2 i trivial⟩
  · intro hx
    refine ⟨(publicGoods x, privateGoods x), ⟨hx.1, fun i _ => hx.2 i⟩, funext fun k => ?_⟩
    cases k <;> rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The vector of public goods depends continuously on the activity levels. -/
theorem publicGoods_continuous :
    Continuous (publicGoods : (κ₀ ⊕ ι × κ → ℝ) → κ₀ → ℝ) :=
  continuous_pi fun _ => continuous_apply _

omit [Fintype ι] [DecidableEq ι] in
/-- The private goods of a consumer depend continuously on the activity levels. -/
theorem privateGoods_continuous (i : ι) :
    Continuous fun x : κ₀ ⊕ ι × κ → ℝ => privateGoods x i :=
  continuous_pi fun _ => continuous_apply _

omit [DecidableEq ι] in
/-- The total production of private goods is nonnegative. -/
theorem privateGoods_sum_nonneg (h : ∀ i, ∀ u ∈ Λ i, 0 ≤ u) {x : κ₀ ⊕ ι × κ → ℝ}
    (hx : x ∈ welfareSet L₀ Λ) : 0 ≤ ∑ i, privateGoods x i :=
  Finset.sum_nonneg fun i _ => h i _ (hx.2 i)

/-- The game is **playable** if `L₀` and the sets `Λ i` are compact, the costs are lower
semicontinuous, and the utilities are upper semicontinuous (Topkis, p. 249). -/
theorem claim_5_5_1_playable (h : ∀ i, ∀ u ∈ Λ i, 0 ≤ u) (h0 : IsCompact L₀)
    (hΛ : ∀ i, IsCompact (Λ i)) (hc : LowerSemicontinuousOn c L₀)
    (hb : LowerSemicontinuousOn b {v | 0 ≤ v}) (hr : ∀ i, UpperSemicontinuousOn
      (fun p : (κ₀ → ℝ) × (κ → ℝ) => r i p.1 p.2) (L₀ ×ˢ Λ i)) :
    IsPlayable welfareOwner (welfareReturn r c b) (welfareSet L₀ Λ) := by
  refine ⟨welfareSet_isCompact h0 hΛ, fun S => ?_⟩
  have h1 : UpperSemicontinuousOn (fun x : κ₀ ⊕ ι × κ → ℝ =>
      ∑ i, r i (publicGoods x) (privateGoods x i))
      (coalitionSet welfareOwner (welfareSet L₀ Λ) S) := upperSemicontinuousOn_sum fun i _ =>
    (hr i).comp (g := fun x : κ₀ ⊕ ι × κ → ℝ => (publicGoods x, privateGoods x i))
      (publicGoods_continuous.prodMk (privateGoods_continuous i)).continuousOn
      fun x hx => ⟨hx.1.1, hx.1.2 i⟩
  have h2 : LowerSemicontinuousOn (fun x : κ₀ ⊕ ι × κ → ℝ => c (publicGoods x))
      (coalitionSet welfareOwner (welfareSet L₀ Λ) S) :=
    hc.comp publicGoods_continuous.continuousOn fun x hx => hx.1.1
  have h3 : LowerSemicontinuousOn (fun x : κ₀ ⊕ ι × κ → ℝ => b (∑ i, privateGoods x i))
      (coalitionSet welfareOwner (welfareSet L₀ Λ) S) :=
    hb.comp (g := fun x : κ₀ ⊕ ι × κ → ℝ => ∑ i, privateGoods x i)
      (continuous_finsetSum _ fun i _ => privateGoods_continuous i).continuousOn
      fun x hx => privateGoods_sum_nonneg h hx.1
  have h4 := ((h1.add (upperSemicontinuousOn_const (z := -∑ i ∈ Sᶜ, r i 0 0))).add
    (tool_usc_neg h2)).add (tool_usc_neg h3)
  have h5 : (fun x => welfareReturn r c b x S) = fun x =>
      ∑ i, r i (publicGoods x) (privateGoods x i) + -∑ i ∈ Sᶜ, r i 0 0 +
        -c (publicGoods x) + -b (∑ i, privateGoods x i) :=
    funext fun x => by simp only [welfareReturn]; ring
  rw [h5]
  exact h4

omit [Fintype ι] [DecidableEq ι] in
/-- The condition on the cost of private goods in the form of the book (Topkis, p. 250):
submodularity and concavity in each component imply cost complementarity. -/
theorem claim_5_5_1_cost_condition [Finite κ] [DecidableEq κ] (h1 : SubmodularOn b {v | 0 ≤ v})
    (h2 : ∀ v : κ → ℝ, 0 ≤ v → ∀ l,
      ConcaveOn ℝ (Set.Ici 0) fun s => b (Function.update v l s)) : CostComplementarity b :=
  claim_2_6_costComplementarity_of_concave h1 h2

omit [DecidableEq ι] in
/-- With cost complementarity the cost of the total production of private goods is submodular in the
consumption vectors of all consumers. -/
theorem cost_of_sum_submodular (hb : CostComplementarity b) {u v : ι → κ → ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    b (∑ i, (u ⊔ v) i) + b (∑ i, (u ⊓ v) i) ≤ b (∑ i, u i) + b (∑ i, v i) := by
  have h1 := hb (∑ i, (u ⊓ v) i) (∑ i, (u i - (u ⊓ v) i)) (∑ i, (v i - (u ⊓ v) i))
    (Finset.sum_nonneg fun i _ => le_inf (hu i) (hv i))
    (Finset.sum_nonneg fun i _ => sub_nonneg.2 inf_le_left)
    (Finset.sum_nonneg fun i _ => sub_nonneg.2 inf_le_right)
  have h2 : ∑ i, (u ⊔ v) i + ∑ i, (u ⊓ v) i = ∑ i, u i + ∑ i, v i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Pi.sup_apply, Pi.inf_apply, add_comm]
      exact inf_add_sup _ _
  simp only [Finset.sum_sub_distrib] at h1
  rw [add_sub_cancel, add_sub_cancel, show ∑ i, u i + (∑ i, v i - ∑ i, (u ⊓ v) i) =
    ∑ i, (u ⊔ v) i by rw [← add_sub_assoc, ← h2, add_sub_cancel_right]] at h1
  linarith

/-- **Complementarity** (Topkis, p. 250): if `L₀` and the sets `Λ i` are sublattices, the cost of
the public goods is submodular, the cost of the private goods has cost complementarity, and the
utilities are supermodular, then the general welfare game is an activity optimization game with
complementarity. -/
theorem claim_5_5_1_complementarity (h : IsWelfareModel r c b L₀ Λ) (h0 : IsSublattice L₀)
    (hΛ : ∀ i, IsSublattice (Λ i)) (hc : SubmodularOn c L₀) (hb : CostComplementarity b)
    (hr : ∀ i, SupermodularOn (fun p : (κ₀ → ℝ) × (κ → ℝ) => r i p.1 p.2) (L₀ ×ˢ Λ i)) :
    IsComplementaryActivityGame welfareOwner (welfareReturn r c b) (welfareSet L₀ Λ) := by
  refine ⟨claim_5_5_1_game h, ⟨fun x hx y hy => ⟨h0.supClosed hx.1 hy.1,
    fun i => (hΛ i).supClosed (hx.2 i) (hy.2 i)⟩, fun x hx y hy => ⟨h0.infClosed hx.1 hy.1,
      fun i => (hΛ i).infClosed (hx.2 i) (hy.2 i)⟩⟩, ?_⟩
  rintro ⟨x, S⟩ hx ⟨y, S'⟩ hy
  have h1 : ∑ i, r i (publicGoods x) (privateGoods x i) +
      ∑ i, r i (publicGoods y) (privateGoods y i) ≤
        ∑ i, r i (publicGoods (x ⊔ y)) (privateGoods (x ⊔ y) i) +
          ∑ i, r i (publicGoods (x ⊓ y)) (privateGoods (x ⊓ y) i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hr i (x := (publicGoods x, privateGoods x i))
      ⟨hx.1.1, hx.1.2 i⟩ (y := (publicGoods y, privateGoods y i)) ⟨hy.1.1, hy.1.2 i⟩
  have h2 := tool_sum_compl (fun i => r i 0 0) S S'
  have h3 : c (publicGoods (x ⊔ y)) + c (publicGoods (x ⊓ y)) ≤
      c (publicGoods x) + c (publicGoods y) := submodularOn_iff.1 hc hx.1.1 hy.1.1
  have h4 : b (∑ i, privateGoods (x ⊔ y) i) + b (∑ i, privateGoods (x ⊓ y) i) ≤
      b (∑ i, privateGoods x i) + b (∑ i, privateGoods y i) :=
    cost_of_sum_submodular hb (fun i => h.nonneg i _ (hx.1.2 i)) fun i => h.nonneg i _ (hy.1.2 i)
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, welfareReturn, Finset.sup_eq_union,
    Finset.inf_eq_inter]
  linarith

/-- **Consequences** (Topkis, p. 250): the game is convex, the values are attained, and the optimal
levels of public and private goods increase with the coalition, as do the greatest and the least
optimal levels. -/
theorem claim_5_5_1_statics (h : IsWelfareModel r c b L₀ Λ) (h0 : IsSublattice L₀)
    (hΛ : ∀ i, IsSublattice (Λ i)) (hc : SubmodularOn c L₀) (hb : CostComplementarity b)
    (hr : ∀ i, SupermodularOn (fun p : (κ₀ → ℝ) × (κ → ℝ) => r i p.1 p.2) (L₀ ×ˢ Λ i))
    (k0 : IsCompact L₀) (kΛ : ∀ i, IsCompact (Λ i)) (lc : LowerSemicontinuousOn c L₀)
    (lb : LowerSemicontinuousOn b {v | 0 ≤ v}) (ur : ∀ i, UpperSemicontinuousOn
      (fun p : (κ₀ → ℝ) × (κ → ℝ) => r i p.1 p.2) (L₀ ×ˢ Λ i)) :
    IsConvexGame (charFn welfareOwner (welfareReturn r c b) (welfareSet L₀ Λ)) ∧
      (∀ S, IsGreatest ((fun x => welfareReturn r c b x S) ''
        coalitionSet welfareOwner (welfareSet L₀ Λ) S)
          (charFn welfareOwner (welfareReturn r c b) (welfareSet L₀ Λ) S)) ∧
        IncreasingCorrOn (optimalLevels welfareOwner (welfareReturn r c b) (welfareSet L₀ Λ))
          Set.univ ∧
          IncreasingExtremes (optimalLevels welfareOwner (welfareReturn r c b)
            (welfareSet L₀ Λ)) Set.univ :=
  claim_5_4_statics (claim_5_5_1_complementarity h h0 hΛ hc hb hr)
    (claim_5_5_1_playable h.nonneg k0 kΛ lc lb ur)

/-! ### Remarks on p. 250 -/

omit [Fintype ι] [DecidableEq ι] in
/-- **Restrictions on consumption** (Topkis, p. 250): bounds on the difference between the
consumption of one good and a nonnegative multiple of the consumption of another good define a
sublattice. -/
theorem claim_5_5_1_consumption_bounds (j k : κ) {a : ℝ} (ha : 0 ≤ a) (d d' : ℝ) :
    IsSublattice {v : κ → ℝ | d ≤ v j - a * v k ∧ v j - a * v k ≤ d'} := by
  refine ⟨fun u hu v hv => ?_, fun u hu v hv => ?_⟩ <;>
    simp only [Set.mem_ofPred_eq, Pi.sup_apply, Pi.inf_apply] at hu hv ⊢ <;>
    rcases le_total (u j) (v j) with h | h <;> rcases le_total (u k) (v k) with h' | h' <;>
    simp only [h, h', sup_of_le_left, sup_of_le_right, inf_of_le_left, inf_of_le_right] <;>
    have := mul_le_mul_of_nonneg_left h' ha <;> constructor <;> linarith

omit [Fintype ι] [DecidableEq ι] in
/-- **Marginal cost** (Topkis, p. 250): the cost of an additional production `e` of private goods
decreases with the existing levels of production. -/
theorem claim_5_5_1_marginal_cost (hb : CostComplementarity b) {e : κ → ℝ} (he : 0 ≤ e) :
    AntitoneOn (fun v => b (v + e) - b v) {v | 0 ≤ v} := by
  intro v hv v' _ hvv
  have h1 := hb v e (v' - v) hv he (sub_nonneg.2 hvv)
  rw [add_sub_cancel, show v + e + (v' - v) = v' + e by abel] at h1
  exact h1

omit [Fintype ι] [DecidableEq ι] in
/-- **Economies of scope** for public and private goods (Topkis, p. 250), if the cost of public
goods is submodular for all nonnegative vectors. -/
theorem claim_5_5_1_scope (hc : SubmodularOn c {z | 0 ≤ z}) (c0 : c 0 = 0)
    (hb : CostComplementarity b) (b0 : b 0 = 0) : EconomiesOfScope c ∧ EconomiesOfScope b :=
  ⟨claim_2_6_weakCostComplementarity_economiesOfScope
      (claim_2_6_weakCostComplementarity_iff_submodular.2 hc) c0.ge,
    claim_2_6_weakCostComplementarity_economiesOfScope hb.weak b0.ge⟩

omit [Fintype ι] [DecidableEq ι] in
/-- **Increasing returns to scale** in the production of private goods (Topkis, p. 250): if all
quantities are multiplied by `s ≤ 1`, the cost falls by less, `s b(v) ≤ b(s v)`; so the cost per
unit falls as the scale grows. -/
theorem claim_5_5_1_returns_to_scale [Finite κ] [DecidableEq κ]
    (h1 : SubmodularOn b {v | 0 ≤ v}) (h2 : ∀ v : κ → ℝ, 0 ≤ v → ∀ l,
      ConcaveOn ℝ (Set.Ici 0) fun s => b (Function.update v l s)) (b0 : b 0 = 0)
    {v : κ → ℝ} (hv : 0 ≤ v) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : s * b v ≤ b (s • v) := by
  cases nonempty_fintype κ
  have hb := claim_5_5_1_cost_condition h1 h2
  have key : ∀ A : Finset κ, s * b (A.piecewise v 0) ≤ b (s • A.piecewise v 0) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp [b0]
    | insert l A hl ih =>
      set p : κ → ℝ := A.piecewise v 0 with hp
      have hpl : p l = 0 := by simp [hp, hl]
      have hp0 : 0 ≤ p := fun k => by
        by_cases hk : k ∈ A
        · simpa [hp, hk] using hv k
        · simp [hp, hk]
      have hq : (insert l A).piecewise v 0 = p + Pi.single l (v l) := by
        funext k
        by_cases hk : k = l
        · subst hk
          simp [hpl]
        · simp [hp, hk, Finset.piecewise]
      have hu : ∀ e : ℝ, Function.update p l e = p + Pi.single l e := fun e => by
        funext k
        by_cases hk : k = l
        · subst hk
          simp [hpl]
        · simp [hk]
      have h3 := (h2 p hp0 l).2 (x := v l) (hv l) (y := 0) (Set.mem_Ici.2 le_rfl) hs0
        (sub_nonneg.2 hs1) (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, hu, Pi.single_zero] at h3
      have h4 := hb (s • p) (Pi.single l (s * v l)) ((1 - s) • p) (smul_nonneg hs0 hp0)
        (Pi.single_nonneg.2 (mul_nonneg hs0 (hv l))) (smul_nonneg (sub_nonneg.2 hs1) hp0)
      have h5 : s • p + (1 - s) • p = p := by rw [← add_smul]; simp
      rw [add_right_comm, h5] at h4
      have h6 : s • (p + Pi.single l (v l)) = s • p + Pi.single l (s * v l) := by
        rw [smul_add, ← Pi.single_smul, smul_eq_mul]
      rw [hq, h6]
      linarith
  simpa using key Finset.univ

omit [Fintype ι] [DecidableEq ι] in
/-- **Complementary goods** (Topkis, p. 250): if the utility of a consumer is supermodular, then the
marginal utility of each good increases with the consumption of each of the other goods, public or
private. -/
theorem claim_5_5_1_marginal_utility [DecidableEq κ₀] [DecidableEq κ]
    {ρ : (κ₀ → ℝ) → (κ → ℝ) → ℝ} {D : Set (κ → ℝ)}
    (h : SupermodularOn (fun p : (κ₀ → ℝ) × (κ → ℝ) => ρ p.1 p.2) (L₀ ×ˢ D)) :
    IncreasingDiffOn ρ (L₀ ×ˢ D) ∧ (∀ z ∈ L₀, IncreasingDiffPiOn (ρ z) D) ∧
      ∀ u ∈ D, IncreasingDiffPiOn (fun z => ρ z u) L₀ := by
  refine ⟨theorem_2_6_1_prod h, fun z hz => theorem_2_6_1 fun u hu v hv => ?_,
    fun u hu => theorem_2_6_1 fun z hz z' hz' => ?_⟩
  · simpa using h (x := (z, u)) ⟨hz, hu⟩ (y := (z, v)) ⟨hz, hv⟩
  · simpa using h (x := (z, u)) ⟨hz, hu⟩ (y := (z', u)) ⟨hz', hu⟩

/-! ### Games with a parameter -/

variable {R : T → ι → (κ₀ → ℝ) → (κ → ℝ) → ℝ} {C : T → (κ₀ → ℝ) → ℝ} {B : T → (κ → ℝ) → ℝ}

/-- **Complementary parameter** (Topkis, p. 250): the parameter is complementary if the costs have
decreasing differences in the quantities and the parameter, and the utilities have increasing
differences in the consumption and the parameter and increase with the parameter at zero
consumption. -/
theorem claim_5_5_1_parameter [Preorder T] (h : ∀ i, ∀ u ∈ Λ i, 0 ≤ u)
    (hC : DecreasingDiffOn (fun z t => C t z) (L₀ ×ˢ Set.univ))
    (hB : DecreasingDiffOn (fun v t => B t v) ({v | 0 ≤ v} ×ˢ Set.univ))
    (hR : ∀ i, IncreasingDiffOn (fun (p : (κ₀ → ℝ) × (κ → ℝ)) t => R t i p.1 p.2)
      ((L₀ ×ˢ Λ i) ×ˢ Set.univ)) (hz : ∀ i, Monotone fun t => R t i 0 0) :
    IsActivityParameter welfareOwner (fun t => welfareReturn (R t) (C t) (B t))
      (welfareSet L₀ Λ) := by
  rw [activityParameter_iff]
  intro S S' x y t t' hS hxy ht hx hy
  have h0 : publicGoods x ≤ publicGoods y := fun l => hxy _
  have hi : ∀ i, privateGoods x i ≤ privateGoods y i := fun i l => hxy _
  have h1 : ∑ i, (R t' i (publicGoods x) (privateGoods x i) -
      R t i (publicGoods x) (privateGoods x i)) ≤
        ∑ i, (R t' i (publicGoods y) (privateGoods y i) -
          R t i (publicGoods y) (privateGoods y i)) :=
    Finset.sum_le_sum fun i _ => hR i (x := (publicGoods x, privateGoods x i))
      (y := (publicGoods y, privateGoods y i)) ⟨h0, hi i⟩ ht ⟨⟨hx.1.1, hx.1.2 i⟩, trivial⟩
      ⟨⟨hy.1.1, hy.1.2 i⟩, trivial⟩ ⟨⟨hx.1.1, hx.1.2 i⟩, trivial⟩ ⟨⟨hy.1.1, hy.1.2 i⟩, trivial⟩
  have h2 : ∑ i ∈ S'ᶜ, (R t' i 0 0 - R t i 0 0) ≤ ∑ i ∈ Sᶜ, (R t' i 0 0 - R t i 0 0) :=
    tool_sum_compl_anti (fun i => sub_nonneg.2 (hz i ht)) hS
  have h3 := hC h0 ht ⟨hx.1.1, trivial⟩ ⟨hy.1.1, trivial⟩ ⟨hx.1.1, trivial⟩ ⟨hy.1.1, trivial⟩
  have mx := privateGoods_sum_nonneg h hx.1
  have my := privateGoods_sum_nonneg h hy.1
  have h4 := hB (Finset.sum_le_sum fun i _ => hi i) ht ⟨mx, trivial⟩ ⟨my, trivial⟩ ⟨mx, trivial⟩
    ⟨my, trivial⟩
  simp only [Finset.sum_sub_distrib] at h1 h2 h3 h4
  simp only [welfareReturn]
  linarith

/-- **Consequences for the parameter** (Topkis, p. 250): the optimal levels of public and private
goods, the extreme points of the core and the Shapley value increase with the parameter. The
condition on the utilities at zero consumption follows from the model, where they are `0`. -/
theorem claim_5_5_1_parameter_statics [Preorder T]
    (h : ∀ t, IsWelfareModel (R t) (C t) (B t) L₀ Λ) (h0 : IsSublattice L₀)
    (hΛ : ∀ i, IsSublattice (Λ i)) (hc : ∀ t, SubmodularOn (C t) L₀)
    (hb : ∀ t, CostComplementarity (B t))
    (hr : ∀ t i, SupermodularOn (fun p : (κ₀ → ℝ) × (κ → ℝ) => R t i p.1 p.2) (L₀ ×ˢ Λ i))
    (hC : DecreasingDiffOn (fun z t => C t z) (L₀ ×ˢ Set.univ))
    (hB : DecreasingDiffOn (fun v t => B t v) ({v | 0 ≤ v} ×ˢ Set.univ))
    (hR : ∀ i, IncreasingDiffOn (fun (p : (κ₀ → ℝ) × (κ → ℝ)) t => R t i p.1 p.2)
      ((L₀ ×ˢ Λ i) ×ˢ Set.univ)) (f : T → Finset ι → ℝ)
    (hf : f = fun t => charFn welfareOwner (welfareReturn (R t) (C t) (B t)) (welfareSet L₀ Λ)) :
    (∀ S, IncreasingCorrOn (fun t => optimalLevels welfareOwner
      (welfareReturn (R t) (C t) (B t)) (welfareSet L₀ Λ) S) Set.univ) ∧
      (∀ π : Fin (Fintype.card ι) ≃ ι, Monotone fun t => greedy (f t) π) ∧
        (∀ t, (core (f t)).extremePoints ℝ =
          Set.range fun π : Fin (Fintype.card ι) ≃ ι => greedy (f t) π) ∧
            Monotone fun t => shapley (f t) := by
  subst hf
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  · exact ⟨fun S t => hT.elim t, fun π t => hT.elim t, fun t => hT.elim t, fun t => hT.elim t⟩
  · exact claim_5_4_parameter_statics
      (fun t => claim_5_5_1_complementarity (h t) h0 hΛ (hc t) (hb t) (hr t))
      (claim_5_5_1_parameter (h t₀).nonneg hC hB hR fun i t t' _ => by
        simp only [(h _).utility_zero i 0 (h t₀).zero_mem_public, le_refl])

/-- **Supermodular parameter** (Topkis, p. 250): if moreover the costs are submodular and the
utilities supermodular in the parameter, and the utilities at zero consumption are submodular in it
(the book assumes that they do not depend on it), then the parameter is supermodular. -/
theorem claim_5_5_1_supermodular [Lattice T] (h : ∀ i, ∀ u ∈ Λ i, 0 ≤ u)
    (hC : ∀ z ∈ L₀, SubmodularOn (fun t => C t z) Set.univ)
    (hB : ∀ v, 0 ≤ v → SubmodularOn (fun t => B t v) Set.univ)
    (hR : ∀ i, ∀ z ∈ L₀, ∀ u ∈ Λ i, SupermodularOn (fun t => R t i z u) Set.univ)
    (hz : ∀ i, SubmodularOn (fun t => R t i 0 0) Set.univ) :
    IsSupermodularParameter welfareOwner (fun t => welfareReturn (R t) (C t) (B t))
      (welfareSet L₀ Λ) := by
  intro S x hx t _ t' _
  have h1 := supermodularOn_sum Finset.univ (fun i _ => hR i _ hx.1.1 _ (hx.1.2 i))
    (Set.mem_univ t) (Set.mem_univ t')
  have h2 := submodularOn_iff.1 (submodularOn_sum Sᶜ fun i _ => hz i)
    (Set.mem_univ t) (Set.mem_univ t')
  have h3 := submodularOn_iff.1 (hC _ hx.1.1) (Set.mem_univ t) (Set.mem_univ t')
  have h4 := submodularOn_iff.1 (hB _ (privateGoods_sum_nonneg h hx.1))
    (Set.mem_univ t) (Set.mem_univ t')
  simp only [welfareReturn]
  linarith

/-- **The characteristic function is supermodular in the parameter** (Topkis, p. 250). -/
theorem claim_5_5_1_supermodular_charFn [Lattice T]
    (h : ∀ t, IsWelfareModel (R t) (C t) (B t) L₀ Λ) (h0 : IsSublattice L₀)
    (hΛ : ∀ i, IsSublattice (Λ i)) (hc : ∀ t, SubmodularOn (C t) L₀)
    (hb : ∀ t, CostComplementarity (B t))
    (hr : ∀ t i, SupermodularOn (fun p : (κ₀ → ℝ) × (κ → ℝ) => R t i p.1 p.2) (L₀ ×ˢ Λ i))
    (hC : DecreasingDiffOn (fun z t => C t z) (L₀ ×ˢ Set.univ))
    (hB : DecreasingDiffOn (fun v t => B t v) ({v | 0 ≤ v} ×ˢ Set.univ))
    (hR : ∀ i, IncreasingDiffOn (fun (p : (κ₀ → ℝ) × (κ → ℝ)) t => R t i p.1 p.2)
      ((L₀ ×ˢ Λ i) ×ˢ Set.univ))
    (hC' : ∀ z ∈ L₀, SubmodularOn (fun t => C t z) Set.univ)
    (hB' : ∀ v, 0 ≤ v → SubmodularOn (fun t => B t v) Set.univ)
    (hR' : ∀ i, ∀ z ∈ L₀, ∀ u ∈ Λ i, SupermodularOn (fun t => R t i z u) Set.univ)
    (S : Finset ι) :
    SupermodularOn (fun t => charFn welfareOwner (welfareReturn (R t) (C t) (B t))
      (welfareSet L₀ Λ) S) Set.univ := by
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  · exact fun t => hT.elim t
  · have hu : ∀ i t, R t i 0 0 = 0 := fun i t => (h t).utility_zero i 0 (h t).zero_mem_public
    exact theorem_5_4_5
      (fun t => claim_5_5_1_complementarity (h t) h0 hΛ (hc t) (hb t) (hr t))
      (claim_5_5_1_parameter (h t₀).nonneg hC hB hR fun i t t' _ => by simp only [hu, le_refl])
      (claim_5_5_1_supermodular (h t₀).nonneg hC' hB' hR' fun i =>
        submodularOn_iff.2 fun t _ t' _ => by simp only [hu, le_refl]) S

/-! ### An instance -/

/-- An instance of the model with a parameter: one public good and one private good with levels in
`[0, 1]` and unit costs `1`, and utility `(t + 2) z u` for `t ≥ 0`. -/
theorem welfareInstance_model (t : NNReal) :
    IsWelfareModel (ι := ι) (κ₀ := Unit) (κ := Unit) (fun _ z u => ((t : ℝ) + 2) * (z () * u ()))
      (fun z => z ()) (fun v => v ()) (Set.univ.pi fun _ => Set.Icc 0 1)
        fun _ => Set.univ.pi fun _ => Set.Icc 0 1 where
  zero_mem_public := fun _ _ => ⟨le_rfl, zero_le_one⟩
  zero_mem := fun _ _ _ => ⟨le_rfl, zero_le_one⟩
  nonneg_public := fun _ hz l => (hz l trivial).1
  nonneg := fun _ _ hu l => (hu l trivial).1
  public_cost_nonneg := fun _ hz => (hz () trivial).1
  public_cost_zero := rfl
  private_cost_zero := rfl
  utility_zero := fun _ _ _ => by simp
  bddAbove := fun S => by
    refine (welfareSet_isCompact (isCompact_univ_pi fun _ => isCompact_Icc)
      fun _ => isCompact_univ_pi fun _ => isCompact_Icc).bddAbove_image ?_
    unfold welfareReturn publicGoods privateGoods
    simp only [Finset.sum_apply]
    fun_prop

omit [Fintype ι] [DecidableEq ι] in
/-- The utilities of the instance are supermodular. -/
theorem welfareInstance_supermodular (t : NNReal) (D : Set ((Unit → ℝ) × (Unit → ℝ))) :
    SupermodularOn (fun p : (Unit → ℝ) × (Unit → ℝ) => ((t : ℝ) + 2) * (p.1 () * p.2 ())) D := by
  rintro ⟨z, u⟩ - ⟨z', u'⟩ -
  have h2 : (0 : ℝ) ≤ (t : ℝ) + 2 := by positivity
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, Pi.sup_apply, Pi.inf_apply]
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ h2
  rcases le_total (z ()) (z' ()) with h | h <;> rcases le_total (u ()) (u' ()) with h' | h' <;>
    simp only [h, h', sup_of_le_left, sup_of_le_right, inf_of_le_left, inf_of_le_right] <;>
    nlinarith

/-- The instance satisfies the conditions of Section 5.5.1: the games are convex and the Shapley
value increases with the parameter. -/
theorem welfareInstance_statics :
    (∀ t : NNReal, IsConvexGame (charFn welfareOwner (welfareReturn (ι := ι) (κ₀ := Unit)
      (κ := Unit) (fun _ z u => ((t : ℝ) + 2) * (z () * u ())) (fun z => z ()) fun v => v ())
        (welfareSet (Set.univ.pi fun _ => Set.Icc 0 1)
          fun _ => Set.univ.pi fun _ => Set.Icc 0 1))) ∧
      Monotone fun t : NNReal => shapley (charFn welfareOwner (welfareReturn (ι := ι)
        (κ₀ := Unit) (κ := Unit) (fun _ z u => ((t : ℝ) + 2) * (z () * u ())) (fun z => z ())
          fun v => v ()) (welfareSet (Set.univ.pi fun _ => Set.Icc 0 1)
            fun _ => Set.univ.pi fun _ => Set.Icc 0 1)) := by
  have hb : CostComplementarity fun v : Unit → ℝ => v () := fun x y z _ _ _ => by
    simp only [Pi.add_apply]
    linarith
  have hc : SubmodularOn (fun z : Unit → ℝ => z ()) (Set.univ.pi fun _ => Set.Icc 0 1) :=
    submodularOn_iff.2 fun z _ z' _ => (tool_chain id (z ()) (z' ())).le
  refine ⟨fun t => theorem_5_4_1 (claim_5_5_1_complementarity (welfareInstance_model t)
    (tool_box_sublattice _) (fun _ => tool_box_sublattice _) hc hb
      fun _ => welfareInstance_supermodular t _),
    (claim_5_5_1_parameter_statics welfareInstance_model
      (tool_box_sublattice _) (fun _ => tool_box_sublattice _) (fun _ => hc) (fun _ => hb)
      (fun t _ => welfareInstance_supermodular t _) (fun z z' s t _ _ _ _ _ _ => by simp)
      (fun z z' s t _ _ _ _ _ _ => by simp) (fun i p q s t hpq hst hp hq _ _ => ?_)
      _ rfl).2.2.2⟩
  have h1 : (s : ℝ) ≤ t := hst
  have h2 : p.1 () * p.2 () ≤ q.1 () * q.2 () :=
    mul_le_mul (hpq.1 ()) (hpq.2 ()) (hp.1.2 () trivial).1 (hq.1.1 () trivial).1
  nlinarith

/-- In the instance with `t = 0` a nonempty coalition earns the number of its members minus `1`: the
public good pays only if at least two consumers share its cost. -/
theorem welfareInstance_values {S : Finset ι} (hS : S.Nonempty) :
    charFn welfareOwner (welfareReturn (ι := ι) (κ₀ := Unit) (κ := Unit)
      (fun _ z u => (((0 : NNReal) : ℝ) + 2) * (z () * u ())) (fun z => z ()) fun v => v ())
        (welfareSet (Set.univ.pi fun _ => Set.Icc 0 1)
          fun _ => Set.univ.pi fun _ => Set.Icc 0 1) S = (S.card : ℝ) - 1 := by
  have hc : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  have h2 : ∀ x ∈ coalitionSet welfareOwner (welfareSet (Set.univ.pi fun _ : Unit =>
      Set.Icc (0 : ℝ) 1) fun _ : ι => Set.univ.pi fun _ : Unit => Set.Icc (0 : ℝ) 1) S,
      welfareReturn (ι := ι) (κ₀ := Unit) (κ := Unit)
        (fun _ z u => (((0 : NNReal) : ℝ) + 2) * (z () * u ())) (fun z => z ()) (fun v => v ()) x S
          = 2 * (x (Sum.inl ()) * ∑ i ∈ S, x (Sum.inr (i, ()))) - x (Sum.inl ()) -
            ∑ i ∈ S, x (Sum.inr (i, ())) := fun x hx => by
    rw [welfareReturn_eq (r := fun _ z u => (((0 : NNReal) : ℝ) + 2) * (z () * u ()))
      (coalitionSet_welfare_apply hx) (fun i => by simp) fun i => by simp]
    simp only [NNReal.coe_zero, zero_add, ← Finset.mul_sum, publicGoods, privateGoods,
      Finset.sum_apply]
  let z : Unit ⊕ ι × Unit → ℝ := Sum.elim (fun _ => 1) fun p => if p.1 ∈ S then 1 else 0
  have hz : z ∈ coalitionSet welfareOwner (welfareSet (Set.univ.pi fun _ : Unit =>
      Set.Icc (0 : ℝ) 1) fun _ : ι => Set.univ.pi fun _ : Unit => Set.Icc (0 : ℝ) 1) S := by
    refine ⟨⟨fun _ _ => ⟨zero_le_one, le_rfl⟩, fun i _ _ => ?_⟩, fun k i hk hi => ?_⟩
    · by_cases hi : i ∈ S <;> simp [z, hi, privateGoods]
    · cases k with
      | inl l => exact absurd hk (by simp [welfareOwner])
      | inr p =>
        obtain rfl : p.1 = i := Option.some.inj hk
        simp [z, hi]
  have h3 : 2 * (z (Sum.inl ()) * ∑ i ∈ S, z (Sum.inr (i, ()))) - z (Sum.inl ()) -
      ∑ i ∈ S, z (Sum.inr (i, ())) = S.card - 1 := by
    simp [z]
    ring
  rw [charFn_eq_of_optimal (x := z) ⟨hz, fun y hy => ?_⟩, h2 z hz, h3]
  simp only
  rw [h2 z hz, h3, h2 y hy]
  have h4 : ∑ i ∈ S, y (Sum.inr (i, ())) ≤ S.card := by
    simpa using Finset.sum_le_card_nsmul S (fun i => y (Sum.inr (i, ()))) 1
      fun i _ => (hy.1.2 i () trivial).2
  have h5 : 0 ≤ ∑ i ∈ S, y (Sum.inr (i, ())) :=
    Finset.sum_nonneg fun i _ => (hy.1.2 i () trivial).1
  have h6 : 0 ≤ y (Sum.inl ()) := (hy.1.1 () trivial).1
  have h7 : y (Sum.inl ()) ≤ 1 := (hy.1.1 () trivial).2
  nlinarith [mul_nonneg (sub_nonneg.2 h7) h5, mul_nonneg h6 (sub_nonneg.2 h4)]

end Topkis.ActivityGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The investment and production game

Topkis, *Supermodularity and Complementarity*, Section 5.5.3 (pp. 252-253).

A coalition invests `x none ∈ Λ₀` in shared production facilities, and firm `i` produces
`x (some i) ∈ Λ i` with return `r i (x (some i))` and production cost `c i (x (some i)) (x none)`.
The activities are `Option ι`: the investment is a public activity and the owner of the activity
`some i` is firm `i`, so the owner function is the identity.

* `investmentReturn`, `IsInvestmentModel`: the model; `claim_5_5_3_game`, `claim_5_5_3_charFn`.
* `claim_5_5_3_playable`, `claim_5_5_3_complementarity`, `claim_5_5_3_statics`: with submodular
  production costs the game is convex, and investment and production increase with the coalition.
* `claim_5_5_3_parameter`, `claim_5_5_3_parameter_statics`, `claim_5_5_3_supermodular`: games with
  a parameter.
* `investmentInstance_model` and the theorems after it: a concrete game.
-/

namespace Topkis.ActivityGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics Topkis.ConvexGames

variable {ι T : Type*}

/-- The set `L` of the feasible investment and production levels (Topkis, p. 252). -/
def investmentSet (Λ₀ : Set ℝ) (Λ : ι → Set ℝ) : Set (Option ι → ℝ) :=
  Set.univ.pi fun k => k.elim Λ₀ Λ

/-- The return `g(x, S)` in the investment and production game (Topkis, p. 252). -/
noncomputable def investmentReturn [Fintype ι] [DecidableEq ι] (r : ι → ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ)
    (x : Option ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ i, r i (x (some i)) - ∑ i ∈ Sᶜ, r i 0 - ∑ i, c i (x (some i)) (x none) - x none

variable (r : ι → ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ) (Λ₀ : Set ℝ) (Λ : ι → Set ℝ)

/-- The assumptions on the **investment and production game** (Topkis, p. 252). -/
structure IsInvestmentModel [Fintype ι] [DecidableEq ι] : Prop where
  zero_mem_investment : 0 ∈ Λ₀
  zero_mem : ∀ i, 0 ∈ Λ i
  nonneg_investment : ∀ z ∈ Λ₀, 0 ≤ z
  nonneg : ∀ i, ∀ u ∈ Λ i, 0 ≤ u
  cost_nonneg : ∀ i, ∀ u ∈ Λ i, ∀ z ∈ Λ₀, 0 ≤ c i u z
  cost_zero : ∀ i, ∀ z ∈ Λ₀, c i 0 z = 0
  bddAbove : ∀ S, BddAbove ((fun x => investmentReturn r c x S) '' investmentSet Λ₀ Λ)

variable {r c Λ₀ Λ}

/-- The production levels of the firms outside the coalition are zero. -/
theorem coalitionSet_id_apply {L : Set (Option ι → ℝ)} {S : Finset ι} {x : Option ι → ℝ}
    (hx : x ∈ coalitionSet id L S) (i : ι) (hi : i ∉ S) : x (some i) = 0 :=
  hx.2 (some i) i rfl hi

/-- The feasible investment. -/
theorem investmentSet_none {x : Option ι → ℝ} (hx : x ∈ investmentSet Λ₀ Λ) : x none ∈ Λ₀ :=
  hx none trivial

/-- The feasible production levels. -/
theorem investmentSet_some {x : Option ι → ℝ} (hx : x ∈ investmentSet Λ₀ Λ) (i : ι) :
    x (some i) ∈ Λ i :=
  hx (some i) trivial

variable [Fintype ι] [DecidableEq ι]

/-- The return of a coalition with levels in `X(S)` contains only its members. -/
theorem investmentReturn_eq {x : Option ι → ℝ} {S : Finset ι}
    (hx : ∀ i, i ∉ S → x (some i) = 0) (hc : ∀ i, c i 0 (x none) = 0) :
    investmentReturn r c x S =
      ∑ i ∈ S, r i (x (some i)) - ∑ i ∈ S, c i (x (some i)) (x none) - x none := by
  have h1 : ∑ i, r i (x (some i)) - ∑ i ∈ Sᶜ, r i 0 = ∑ i ∈ S, r i (x (some i)) :=
    tool_sum_cancel fun i hi => by rw [hx i hi]
  have h2 : ∑ i, c i (x (some i)) (x none) = ∑ i ∈ S, c i (x (some i)) (x none) :=
    tool_sum_zero fun i hi => by rw [hx i hi, hc]
  rw [investmentReturn, h1, h2]

/-- **The investment and production game is an activity optimization game** (Topkis, p. 253). -/
theorem claim_5_5_3_game (h : IsInvestmentModel r c Λ₀ Λ) :
    IsActivityGame id (investmentReturn r c) (investmentSet Λ₀ Λ) where
  zero_mem := fun k _ => by
    cases k with
    | none => exact h.zero_mem_investment
    | some i => exact h.zero_mem i
  nonneg := fun x hx k => by
    cases k with
    | none => exact h.nonneg_investment _ (investmentSet_none hx)
    | some i => exact h.nonneg i _ (investmentSet_some hx i)
  bddAbove := fun S => (h.bddAbove S).mono (Set.image_mono fun _ hx => hx.1)
  zero_return := by
    rw [investmentReturn_eq (x := 0) (fun _ _ => rfl)
      fun i => h.cost_zero i _ h.zero_mem_investment]
    simp
  public_return := fun x hx => by
    rw [investmentReturn_eq (coalitionSet_id_apply hx)
      fun i => h.cost_zero i _ (investmentSet_none hx.1)]
    simpa using h.nonneg_investment _ (investmentSet_none hx.1)

/-- The characteristic function in terms of the members of the coalition only (Topkis, p. 252). -/
theorem claim_5_5_3_charFn (h : IsInvestmentModel r c Λ₀ Λ) (S : Finset ι) :
    charFn id (investmentReturn r c) (investmentSet Λ₀ Λ) S =
      sSup ((fun p : ℝ × (ι → ℝ) => ∑ i ∈ S, r i (p.2 i) - ∑ i ∈ S, c i (p.2 i) p.1 - p.1) ''
        {p | p.1 ∈ Λ₀ ∧ ∀ i ∈ S, p.2 i ∈ Λ i}) := by
  refine tool_sSup_image_eq (fun x hx => ⟨(x none, fun i => x (some i)),
    ⟨investmentSet_none hx.1, fun i _ => investmentSet_some hx.1 i⟩,
    (investmentReturn_eq (coalitionSet_id_apply hx)
      fun i => h.cost_zero i _ (investmentSet_none hx.1)).symm⟩) ?_
  rintro ⟨z, y⟩ ⟨hz, hy⟩
  simp only at hz hy
  have h0 : ∀ i, i ∉ S → S.piecewise y 0 i = 0 := fun i hi => by simp [hi]
  refine ⟨fun k => k.elim z (S.piecewise y 0), ⟨fun k _ => ?_, fun k i hk hi => ?_⟩, ?_⟩
  · cases k with
    | none => exact hz
    | some i =>
      by_cases hi : i ∈ S
      · simpa [hi] using hy i hi
      · simpa [hi] using h.zero_mem i
  · obtain rfl : k = some i := hk
    exact h0 i hi
  · rw [investmentReturn_eq h0 fun i => h.cost_zero i _ hz]
    simp only [Option.elim]
    congr 2
    · exact Finset.sum_congr rfl fun i hi => by simp [hi]
    · exact Finset.sum_congr rfl fun i hi => by simp [hi]

/-- The game is **playable** if the sets `Λ₀` and `Λ i` are compact, the returns are upper
semicontinuous and the production costs are lower semicontinuous (Topkis, p. 253). -/
theorem claim_5_5_3_playable (hΛ₀ : IsCompact Λ₀) (hΛ : ∀ i, IsCompact (Λ i))
    (hr : ∀ i, UpperSemicontinuousOn (r i) (Λ i))
    (hc : ∀ i, LowerSemicontinuousOn (fun p : ℝ × ℝ => c i p.1 p.2) (Λ i ×ˢ Λ₀)) :
    IsPlayable id (investmentReturn r c) (investmentSet Λ₀ Λ) := by
  refine ⟨isCompact_univ_pi fun k => ?_, fun S => ?_⟩
  · cases k with
    | none => exact hΛ₀
    | some i => exact hΛ i
  have h1 : UpperSemicontinuousOn (fun x : Option ι → ℝ => ∑ i, r i (x (some i)))
      (coalitionSet id (investmentSet Λ₀ Λ) S) := upperSemicontinuousOn_sum fun i _ =>
    (hr i).comp (g := fun x : Option ι → ℝ => x (some i)) (continuous_apply _).continuousOn
      fun x hx => investmentSet_some hx.1 i
  have h2 : LowerSemicontinuousOn (fun x : Option ι → ℝ => ∑ i, c i (x (some i)) (x none))
      (coalitionSet id (investmentSet Λ₀ Λ) S) := lowerSemicontinuousOn_sum fun i _ =>
    (hc i).comp (g := fun x : Option ι → ℝ => (x (some i), x none))
      ((continuous_apply _).prodMk (continuous_apply _)).continuousOn
      fun x hx => ⟨investmentSet_some hx.1 i, investmentSet_none hx.1⟩
  have h3 : UpperSemicontinuousOn (fun x : Option ι → ℝ => -x none)
      (coalitionSet id (investmentSet Λ₀ Λ) S) :=
    (continuous_apply _).neg.continuousOn.upperSemicontinuousOn
  have h4 := ((h1.add (upperSemicontinuousOn_const (z := -∑ i ∈ Sᶜ, r i 0))).add
    (tool_usc_neg h2)).add h3
  have h5 : (fun x => investmentReturn r c x S) = fun x => ∑ i, r i (x (some i)) +
      -∑ i ∈ Sᶜ, r i 0 + -∑ i, c i (x (some i)) (x none) + -x none :=
    funext fun x => by simp only [investmentReturn]; ring
  rw [h5]
  exact h4

/-- **Complementarity** (Topkis, p. 253): with production costs that are submodular in the
production level and the investment, the game is an activity optimization game with
complementarity. -/
theorem claim_5_5_3_complementarity (h : IsInvestmentModel r c Λ₀ Λ)
    (hc : ∀ i, SubmodularOn (fun p : ℝ × ℝ => c i p.1 p.2) (Λ i ×ˢ Λ₀)) :
    IsComplementaryActivityGame id (investmentReturn r c) (investmentSet Λ₀ Λ) := by
  refine ⟨claim_5_5_3_game h, tool_box_sublattice _, ?_⟩
  rintro ⟨x, S⟩ hx ⟨y, S'⟩ hy
  have h1 : ∑ i, r i ((x ⊔ y) (some i)) + ∑ i, r i ((x ⊓ y) (some i)) =
      ∑ i, r i (x (some i)) + ∑ i, r i (y (some i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => tool_chain (r i) (x (some i)) (y (some i))
  have h2 := tool_sum_compl (fun i => r i 0) S S'
  have h3 : ∑ i, c i ((x ⊔ y) (some i)) ((x ⊔ y) none) +
      ∑ i, c i ((x ⊓ y) (some i)) ((x ⊓ y) none) ≤
        ∑ i, c i (x (some i)) (x none) + ∑ i, c i (y (some i)) (y none) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => submodularOn_iff.1 (hc i)
      (x := (x (some i), x none)) ⟨investmentSet_some hx.1 i, investmentSet_none hx.1⟩
      (y := (y (some i), y none)) ⟨investmentSet_some hy.1 i, investmentSet_none hy.1⟩
  have h4 := tool_chain id (x none) (y none)
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, investmentReturn, Finset.sup_eq_union,
    Finset.inf_eq_inter]
  simp only [id, ← Pi.sup_apply, ← Pi.inf_apply] at h4
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- **Marginal production cost** (Topkis, p. 253): with submodular production costs the cost of an
increase of the production level decreases with the investment in shared facilities. -/
theorem claim_5_5_3_marginal_cost
    (hc : ∀ i, SubmodularOn (fun p : ℝ × ℝ => c i p.1 p.2) (Λ i ×ˢ Λ₀)) (i : ι) {u v : ℝ}
    (hu : u ∈ Λ i) (hv : v ∈ Λ i) (huv : u ≤ v) :
    AntitoneOn (fun z => c i v z - c i u z) Λ₀ := by
  intro z hz z' hz' hzz
  have h1 := theorem_2_6_1_prod (f := fun u z => -c i u z) (hc i) huv hzz ⟨hu, hz⟩ ⟨hv, hz⟩
    ⟨hu, hz'⟩ ⟨hv, hz'⟩
  simp only at h1 ⊢
  linarith

/-- **Consequences** (Topkis, p. 253): the game is convex, the values are attained, and optimal
investment and production levels increase with the coalition, as do the greatest and the least
optimal levels. -/
theorem claim_5_5_3_statics (h : IsInvestmentModel r c Λ₀ Λ)
    (hc : ∀ i, SubmodularOn (fun p : ℝ × ℝ => c i p.1 p.2) (Λ i ×ˢ Λ₀)) (hΛ₀ : IsCompact Λ₀)
    (hΛ : ∀ i, IsCompact (Λ i)) (hr : ∀ i, UpperSemicontinuousOn (r i) (Λ i))
    (hl : ∀ i, LowerSemicontinuousOn (fun p : ℝ × ℝ => c i p.1 p.2) (Λ i ×ˢ Λ₀)) :
    IsConvexGame (charFn id (investmentReturn r c) (investmentSet Λ₀ Λ)) ∧
      (∀ S, IsGreatest ((fun x => investmentReturn r c x S) ''
        coalitionSet id (investmentSet Λ₀ Λ) S)
          (charFn id (investmentReturn r c) (investmentSet Λ₀ Λ) S)) ∧
        IncreasingCorrOn (optimalLevels id (investmentReturn r c) (investmentSet Λ₀ Λ)) Set.univ ∧
          IncreasingExtremes (optimalLevels id (investmentReturn r c) (investmentSet Λ₀ Λ))
            Set.univ :=
  claim_5_4_statics (claim_5_5_3_complementarity h hc) (claim_5_5_3_playable hΛ₀ hΛ hr hl)

/-! ### Games with a parameter -/

variable {R : T → ι → ℝ → ℝ} {C : T → ι → ℝ → ℝ → ℝ}

/-- **Complementary parameter** (Topkis, p. 253): the parameter is complementary if the returns have
increasing differences in the production level and the parameter, the production costs have
decreasing differences in the levels and the parameter, and the returns at level `0` increase with
the parameter. -/
theorem claim_5_5_3_parameter [Preorder T]
    (hR : ∀ i, IncreasingDiffOn (fun u t => R t i u) (Λ i ×ˢ Set.univ))
    (hC : ∀ i, DecreasingDiffOn (fun (p : ℝ × ℝ) t => C t i p.1 p.2) ((Λ i ×ˢ Λ₀) ×ˢ Set.univ))
    (hz : ∀ i, Monotone fun t => R t i 0) :
    IsActivityParameter id (fun t => investmentReturn (R t) (C t)) (investmentSet Λ₀ Λ) := by
  rw [activityParameter_iff]
  intro S S' x y t t' hS hxy ht hx hy
  have mx := fun i => investmentSet_some hx.1 i
  have my := fun i => investmentSet_some hy.1 i
  have nx := investmentSet_none hx.1
  have ny := investmentSet_none hy.1
  have h1 : ∑ i, (R t' i (x (some i)) - R t i (x (some i))) ≤
      ∑ i, (R t' i (y (some i)) - R t i (y (some i))) :=
    Finset.sum_le_sum fun i _ => hR i (hxy _) ht ⟨mx i, trivial⟩ ⟨my i, trivial⟩ ⟨mx i, trivial⟩
      ⟨my i, trivial⟩
  have h2 : ∑ i ∈ S'ᶜ, (R t' i 0 - R t i 0) ≤ ∑ i ∈ Sᶜ, (R t' i 0 - R t i 0) :=
    tool_sum_compl_anti (fun i => sub_nonneg.2 (hz i ht)) hS
  have h3 : ∑ i, (-C t' i (x (some i)) (x none) - -C t i (x (some i)) (x none)) ≤
      ∑ i, (-C t' i (y (some i)) (y none) - -C t i (y (some i)) (y none)) :=
    Finset.sum_le_sum fun i _ => hC i (x := (x (some i), x none)) (y := (y (some i), y none))
      ⟨hxy _, hxy _⟩ ht ⟨⟨mx i, nx⟩, trivial⟩ ⟨⟨my i, ny⟩, trivial⟩ ⟨⟨mx i, nx⟩, trivial⟩
      ⟨⟨my i, ny⟩, trivial⟩
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at h1 h2 h3
  simp only [investmentReturn]
  linarith

/-- **Consequences for the parameter** (Topkis, p. 253): optimal investment and production levels,
the extreme points of the core and the Shapley value increase with the parameter. -/
theorem claim_5_5_3_parameter_statics [Preorder T]
    (h : ∀ t, IsInvestmentModel (R t) (C t) Λ₀ Λ)
    (hc : ∀ t i, SubmodularOn (fun p : ℝ × ℝ => C t i p.1 p.2) (Λ i ×ˢ Λ₀))
    (hR : ∀ i, IncreasingDiffOn (fun u t => R t i u) (Λ i ×ˢ Set.univ))
    (hC : ∀ i, DecreasingDiffOn (fun (p : ℝ × ℝ) t => C t i p.1 p.2) ((Λ i ×ˢ Λ₀) ×ˢ Set.univ))
    (hz : ∀ i, Monotone fun t => R t i 0) (f : T → Finset ι → ℝ)
    (hf : f = fun t => charFn id (investmentReturn (R t) (C t)) (investmentSet Λ₀ Λ)) :
    (∀ S, IncreasingCorrOn (fun t => optimalLevels id (investmentReturn (R t) (C t))
      (investmentSet Λ₀ Λ) S) Set.univ) ∧
      (∀ π : Fin (Fintype.card ι) ≃ ι, Monotone fun t => greedy (f t) π) ∧
        (∀ t, (core (f t)).extremePoints ℝ =
          Set.range fun π : Fin (Fintype.card ι) ≃ ι => greedy (f t) π) ∧
            Monotone fun t => shapley (f t) := by
  subst hf
  exact claim_5_4_parameter_statics (fun t => claim_5_5_3_complementarity (h t) (hc t))
    (claim_5_5_3_parameter hR hC hz)

/-- **Supermodular parameter** (Topkis, p. 253): if moreover the returns are supermodular and the
production costs submodular in the parameter, and the returns at level `0` are submodular in it (the
book assumes that they do not depend on it), then the parameter is supermodular. -/
theorem claim_5_5_3_supermodular [Lattice T]
    (hR : ∀ i, ∀ u ∈ Λ i, SupermodularOn (fun t => R t i u) Set.univ)
    (hC : ∀ i, ∀ u ∈ Λ i, ∀ z ∈ Λ₀, SubmodularOn (fun t => C t i u z) Set.univ)
    (hz : ∀ i, SubmodularOn (fun t => R t i 0) Set.univ) :
    IsSupermodularParameter id (fun t => investmentReturn (R t) (C t))
      (investmentSet Λ₀ Λ) := by
  intro S x hx t _ t' _
  have h1 := supermodularOn_sum Finset.univ
    (fun i _ => hR i (x (some i)) (investmentSet_some hx.1 i)) (Set.mem_univ t) (Set.mem_univ t')
  have h2 := submodularOn_iff.1 (submodularOn_sum Sᶜ fun i _ => hz i)
    (Set.mem_univ t) (Set.mem_univ t')
  have h3 := submodularOn_iff.1 (submodularOn_sum Finset.univ fun i _ =>
    hC i (x (some i)) (investmentSet_some hx.1 i) (x none) (investmentSet_none hx.1))
      (Set.mem_univ t) (Set.mem_univ t')
  simp only [investmentReturn]
  linarith

/-- **The characteristic function is supermodular in the parameter** (Topkis, p. 253). -/
theorem claim_5_5_3_supermodular_charFn [Lattice T]
    (h : ∀ t, IsInvestmentModel (R t) (C t) Λ₀ Λ)
    (hc : ∀ t i, SubmodularOn (fun p : ℝ × ℝ => C t i p.1 p.2) (Λ i ×ˢ Λ₀))
    (hR : ∀ i, IncreasingDiffOn (fun u t => R t i u) (Λ i ×ˢ Set.univ))
    (hC : ∀ i, DecreasingDiffOn (fun (p : ℝ × ℝ) t => C t i p.1 p.2) ((Λ i ×ˢ Λ₀) ×ˢ Set.univ))
    (hR' : ∀ i, ∀ u ∈ Λ i, SupermodularOn (fun t => R t i u) Set.univ)
    (hC' : ∀ i, ∀ u ∈ Λ i, ∀ z ∈ Λ₀, SubmodularOn (fun t => C t i u z) Set.univ)
    (hz : ∀ i t t', R t i 0 = R t' i 0) (S : Finset ι) :
    SupermodularOn (fun t => charFn id (investmentReturn (R t) (C t)) (investmentSet Λ₀ Λ) S)
      Set.univ := by
  refine theorem_5_4_5 (fun t => claim_5_5_3_complementarity (h t) (hc t))
    (claim_5_5_3_parameter hR hC fun i t t' _ => (hz i t t').le)
      (claim_5_5_3_supermodular hR' hC' fun i => submodularOn_iff.2 fun t _ t' _ => ?_) S
  simp only [hz i _ t, le_refl]

/-! ### An instance -/

/-- An instance of the model with a parameter: investment and production levels in `[0, 1]`, returns
`(t + 1) u` for `t ≥ 0`, and production costs `u (1 - z)`, which the investment `z` reduces. -/
theorem investmentInstance_model (t : NNReal) :
    IsInvestmentModel (ι := ι) (fun _ u => ((t : ℝ) + 1) * u) (fun _ u z => u * (1 - z))
      (Set.Icc 0 1) fun _ => Set.Icc 0 1 where
  zero_mem_investment := ⟨le_rfl, zero_le_one⟩
  zero_mem := fun _ => ⟨le_rfl, zero_le_one⟩
  nonneg_investment := fun _ hz => hz.1
  nonneg := fun _ _ hu => hu.1
  cost_nonneg := fun _ _ hu _ hz => mul_nonneg hu.1 (sub_nonneg.2 hz.2)
  cost_zero := fun _ _ _ => zero_mul _
  bddAbove := fun S => by
    refine (isCompact_univ_pi fun k : Option ι => ?_).bddAbove_image ?_
    · cases k <;> exact isCompact_Icc
    · unfold investmentReturn
      fun_prop

omit [Fintype ι] [DecidableEq ι] in
/-- The production costs of the instance are submodular. -/
theorem investmentInstance_submodular :
    SubmodularOn (fun p : ℝ × ℝ => p.1 * (1 - p.2)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  rw [submodularOn_iff]
  rintro ⟨u, z⟩ - ⟨u', z'⟩ -
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
  rcases le_total u u' with h | h <;> rcases le_total z z' with h' | h' <;>
    simp only [h, h', sup_eq_left.2, sup_eq_right.2, inf_eq_left.2, inf_eq_right.2] <;> nlinarith

/-- The instance satisfies the conditions of Section 5.5.3: the games are convex and the Shapley
value increases with the parameter. -/
theorem investmentInstance_statics :
    (∀ t : NNReal, IsConvexGame (charFn id (investmentReturn (ι := ι)
      (fun _ u => ((t : ℝ) + 1) * u) fun _ u z => u * (1 - z))
        (investmentSet (Set.Icc 0 1) fun _ => Set.Icc 0 1))) ∧
      Monotone fun t : NNReal => shapley (charFn id (investmentReturn (ι := ι)
        (fun _ u => ((t : ℝ) + 1) * u) fun _ u z => u * (1 - z))
          (investmentSet (Set.Icc 0 1) fun _ => Set.Icc 0 1)) := by
  refine ⟨fun t => theorem_5_4_1 (claim_5_5_3_complementarity (investmentInstance_model t)
    fun _ => investmentInstance_submodular), (claim_5_5_3_parameter_statics
      investmentInstance_model (fun _ _ => investmentInstance_submodular)
      (fun i u v s t huv hst _ _ _ _ => ?_) (fun j u v s t _ _ _ _ _ _ => by simp)
      (fun i s t _ => by simp) _ rfl).2.2.2⟩
  have : (s : ℝ) ≤ t := hst
  nlinarith

/-- In the instance with `t = 0` a nonempty coalition earns the number of its members minus `1`: the
investment pays only if at least two firms share it. -/
theorem investmentInstance_values {S : Finset ι} (hS : S.Nonempty) :
    charFn id (investmentReturn (ι := ι) (fun _ u => (((0 : NNReal) : ℝ) + 1) * u)
      fun _ u z => u * (1 - z)) (investmentSet (Set.Icc 0 1) fun _ => Set.Icc 0 1) S =
        (S.card : ℝ) - 1 := by
  have hc : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  have h2 : ∀ x ∈ coalitionSet id (investmentSet (Set.Icc (0 : ℝ) 1) fun _ : ι => Set.Icc 0 1) S,
      investmentReturn (ι := ι) (fun _ u => (((0 : NNReal) : ℝ) + 1) * u)
        (fun _ u z => u * (1 - z)) x S = x none * (∑ i ∈ S, x (some i) - 1) := fun x hx => by
    rw [investmentReturn_eq (c := fun _ u z => u * (1 - z)) (coalitionSet_id_apply hx)
      fun i => zero_mul _]
    simp only [NNReal.coe_zero, zero_add, one_mul, ← Finset.sum_mul]
    ring
  let z : Option ι → ℝ := fun k => k.elim 1 fun i => if i ∈ S then 1 else 0
  have hz : z ∈ coalitionSet id (investmentSet (Set.Icc 0 1) fun _ => Set.Icc 0 1) S := by
    refine ⟨fun k _ => ?_, fun k i hk hi => ?_⟩
    · cases k with
      | none => exact ⟨zero_le_one, le_rfl⟩
      | some i => by_cases hi : i ∈ S <;> simp [z, hi]
    · obtain rfl : k = some i := hk
      simp [z, hi]
  have h3 : z none * (∑ i ∈ S, z (some i) - 1) = S.card - 1 := by
    simp [z]
  rw [charFn_eq_of_optimal (x := z) ⟨hz, fun y hy => ?_⟩, h2 z hz, h3]
  simp only
  rw [h2 z hz, h3, h2 y hy]
  have h4 : ∑ i ∈ S, y (some i) ≤ S.card := by
    simpa using Finset.sum_le_card_nsmul S (fun i => y (some i)) 1
      fun i _ => (investmentSet_some hy.1 i).2
  have h5 := investmentSet_none hy.1
  nlinarith [h5.1, h5.2]

end Topkis.ActivityGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The activity selection game

Topkis, *Supermodularity and Complementarity*, Section 5.5.4 (pp. 253-255); the membership problem
of the same section is in `CoreMembership`.

A coalition selects activities among the public ones and those of its members. Activity `j` has the
return `r j`, of any sign, and `b j k ≥ 0` is paid if `j` is selected and `k` is not. Activity
levels are vectors of zeros and ones; `levels X` is the vector of the selection `X`. The costs
`b j j` play no role. With the notation of project 05, the return is `selectionProfit r b X`.

* `selectionLevels`, `selectionReturn`, `IsSelectionModel`: the model. `claim_5_5_4_selections` is
  the correspondence of vectors and selections, `claim_5_5_4_charFn` and `claim_5_5_4_optimal` the
  relation to the selection problem of Section 3.7.3.
* `claim_5_5_4_game`, `claim_5_5_4_playable`, `claim_5_5_4_complementarity`, `claim_5_5_4_statics`.
* `claim_5_5_4_min_cut`: the selection problem of a coalition as a minimum cut problem.
* `claim_5_5_4_parameter` and later theorems: returns that depend on a parameter. The vectors of
  returns that satisfy the assumptions need not be a lattice, `claim_5_5_4_returns_not_lattice`;
  `claim_5_5_4_returns` has the conclusions for all vectors of returns.
* `claim_5_5_4_trading`: the trading game of Section 5.3.4 is an activity selection game.
-/

namespace Topkis.ActivityGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics Topkis.ConvexGames
open Topkis.NetworksPlanning

variable {ι A T : Type*}

/-! ### Selections and vectors of zeros and ones -/

/-- The vectors of zeros and ones, the set `L` of the activity selection game (Topkis, p. 254). -/
def selectionLevels (A : Type*) : Set (A → ℝ) := Set.univ.pi fun _ => {0, 1}

/-- The vector of activity levels of a selection `X`: `1` for the selected activities. -/
def levels [DecidableEq A] (X : Finset A) (a : A) : ℝ := if a ∈ X then 1 else 0

/-- The activities that are available to coalition `S` (Topkis, p. 254). -/
def available [Fintype A] [DecidableEq ι] (o : A → Option ι) (S : Finset ι) : Finset A :=
  Finset.univ.filter fun a => ∀ i ∈ o a, i ∈ S

/-- The profit `g(x)` in the activity selection game (Topkis, p. 254). It does not depend on the
coalition. -/
def selectionReturn [Fintype A] (r : A → ℝ) (b : A → A → ℝ) (x : A → ℝ) (_S : Finset ι) : ℝ :=
  ∑ j, r j * x j - ∑ j, ∑ k, b j k * x j * (1 - x k)

/-- The assumptions on the **activity selection game** (Topkis, p. 254): the costs are nonnegative,
and the public activities alone earn no positive profit. -/
structure IsSelectionModel [Fintype A] (o : A → Option ι) (r : A → ℝ) (b : A → A → ℝ) : Prop where
  cost_nonneg : ∀ j k, 0 ≤ b j k
  public_profit : ∀ x ∈ coalitionSet o (selectionLevels A) ∅,
    selectionReturn r b x (∅ : Finset ι) ≤ 0

variable {o : A → Option ι} {r : A → ℝ} {b : A → A → ℝ}

/-- Membership in the set of available activities. -/
theorem mem_available [Fintype A] [DecidableEq ι] {S : Finset ι} {a : A} :
    a ∈ available o S ↔ ∀ i, o a = some i → i ∈ S := by
  simp [available]

/-- More activities are available to a larger coalition. -/
theorem available_mono [Fintype A] [DecidableEq ι] {S S' : Finset ι} (h : S ⊆ S') :
    available o S ⊆ available o S' :=
  fun _ ha => mem_available.2 fun i hi => h (mem_available.1 ha i hi)

/-- The activities available to `S ∩ S'` are those available to both coalitions. -/
theorem available_inter [Fintype A] [DecidableEq A] [DecidableEq ι] (S S' : Finset ι) :
    available o (S ∩ S') = available o S ∩ available o S' := by
  ext a
  simp only [Finset.mem_inter, mem_available]
  exact ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
    fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩

/-- The activities available to `S ∪ S'` are those available to one of the coalitions, since each
activity has at most one owner. -/
theorem available_union [Fintype A] [DecidableEq A] [DecidableEq ι] (S S' : Finset ι) :
    available o (S ∪ S') = available o S ∪ available o S' := by
  ext a
  simp only [Finset.mem_union, mem_available]
  cases h : o a with
  | none => simp
  | some i => simp

variable [DecidableEq A]

/-- The vector of the empty selection. -/
theorem levels_empty : levels (∅ : Finset A) = 0 := funext fun a => by simp [levels]

/-- The vector of a selection consists of zeros and ones. -/
theorem levels_mem (X : Finset A) : levels X ∈ selectionLevels A := fun a _ => by
  by_cases h : a ∈ X <;> simp [levels, h]

/-- The join of the vectors of two selections. -/
theorem levels_sup (X Y : Finset A) : levels X ⊔ levels Y = levels (X ∪ Y) := funext fun a => by
  by_cases h : a ∈ X <;> by_cases h' : a ∈ Y <;> simp [levels, h, h']

/-- The meet of the vectors of two selections. -/
theorem levels_inf (X Y : Finset A) : levels X ⊓ levels Y = levels (X ∩ Y) := funext fun a => by
  by_cases h : a ∈ X <;> by_cases h' : a ∈ Y <;> simp [levels, h, h']

/-- The vectors of selections are ordered as the selections. -/
theorem levels_le {X Y : Finset A} : levels X ≤ levels Y ↔ X ⊆ Y := by
  constructor
  · intro h a ha
    by_contra h'
    have := h a
    simp only [levels, ha, h', ↓reduceIte] at this
    linarith
  · intro h a
    by_cases ha : a ∈ X
    · simp [levels, ha, h ha]
    · simp only [levels, ha, ↓reduceIte]
      split_ifs <;> norm_num

variable [Fintype A]

omit [Fintype A] in
/-- Each vector of zeros and ones belongs to a selection. -/
theorem exists_levels [Finite A] {x : A → ℝ} (hx : x ∈ selectionLevels A) :
    ∃ X : Finset A, x = levels X := by
  classical
  cases nonempty_fintype A
  refine ⟨Finset.univ.filter fun a => x a = 1, funext fun a => ?_⟩
  rcases hx a trivial with h | h
  · simp [levels, h]
  · simp only [Set.mem_singleton_iff] at h
    simp [levels, h]

omit [Fintype A] in
/-- **Vectors and selections** (Topkis, p. 254): the vectors in `L` correspond one-to-one to the
selections of activities. -/
theorem claim_5_5_4_selections [Finite A] :
    Set.BijOn (levels : Finset A → A → ℝ) Set.univ (selectionLevels A) :=
  ⟨fun X _ => levels_mem X, fun _ _ _ _ h => subset_antisymm (levels_le.1 h.le) (levels_le.1 h.ge),
    fun _ hx => (exists_levels hx).imp fun _ h => ⟨trivial, h.symm⟩⟩

/-- A selection is feasible for a coalition when all selected activities are available to it. -/
theorem levels_mem_coalitionSet [DecidableEq ι] {S : Finset ι} {X : Finset A} :
    levels X ∈ coalitionSet o (selectionLevels A) S ↔ X ⊆ available o S := by
  constructor
  · intro h a ha
    rw [mem_available]
    intro i hi
    by_contra hS
    have := h.2 a i hi hS
    simp [levels, ha] at this
  · refine fun h => ⟨levels_mem X, fun a i ha hi => ?_⟩
    have : a ∉ X := fun hX => hi (mem_available.1 (h hX) i ha)
    simp [levels, this]

/-- The profit of the vector of a selection is the profit in the selection problem of Section
3.7.3. -/
theorem selectionReturn_levels (r : A → ℝ) (b : A → A → ℝ) (X : Finset A) (S : Finset ι) :
    selectionReturn r b (levels X) S = selectionProfit r b X := by
  have h1 : ∑ j, r j * levels X j = ∑ j ∈ X, r j := by
    simp [levels]
  have h2 : ∀ j, ∑ k, b j k * levels X j * (1 - levels X k) =
      if j ∈ X then ∑ k ∈ Xᶜ, b j k else 0 := fun j => by
    by_cases hj : j ∈ X
    · rw [← Finset.sum_add_sum_compl X]
      have h3 : ∑ k ∈ X, b j k * levels X j * (1 - levels X k) = 0 :=
        Finset.sum_eq_zero fun k hk => by simp [levels, hk]
      have h4 : ∑ k ∈ Xᶜ, b j k * levels X j * (1 - levels X k) = ∑ k ∈ Xᶜ, b j k :=
        Finset.sum_congr rfl fun k hk => by simp [levels, hj, Finset.mem_compl.1 hk]
      rw [h3, h4, zero_add]
      simp [hj]
    · simp [levels, hj]
  rw [selectionReturn, h1, Finset.sum_congr rfl fun j _ => h2 j, selectionProfit, edgeCapacity]
  simp

variable [DecidableEq ι]

/-! ### The game -/

/-- **The optimal activity levels of a coalition are the optimal selections** from its available
activities (Topkis, p. 254). -/
theorem claim_5_5_4_optimal (S : Finset ι) (X : Finset A) :
    levels X ∈ optimalLevels o (selectionReturn r b) (selectionLevels A) S ↔
      X ∈ optimalSelections r b (available o S) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨levels_mem_coalitionSet.1 h1, fun Y hY => ?_⟩
    have := h2 _ (levels_mem_coalitionSet.2 hY)
    simpa only [selectionReturn_levels] using this
  · rintro ⟨h1, h2⟩
    refine ⟨levels_mem_coalitionSet.2 h1, fun y hy => ?_⟩
    obtain ⟨Y, rfl⟩ := exists_levels hy.1
    simpa only [selectionReturn_levels] using h2 Y (levels_mem_coalitionSet.1 hy)

/-- **The value of a coalition is the maximum profit** in the selection problem with its available
activities (Topkis, p. 254). -/
theorem claim_5_5_4_charFn (S : Finset ι) :
    charFn o (selectionReturn r b) (selectionLevels A) S = maxProfit r b (available o S) := by
  obtain ⟨X, hX⟩ := optimalSelections_nonempty r b (available o S)
  rw [maxProfit_eq hX, charFn_eq_of_optimal ((claim_5_5_4_optimal S X).2 hX),
    selectionReturn_levels]

omit [Fintype A] [DecidableEq A] [DecidableEq ι] in
/-- The set of the vectors of zeros and ones is compact. -/
theorem selectionLevels_isCompact : IsCompact (selectionLevels A) :=
  isCompact_univ_pi fun _ => (Set.toFinite _).isCompact

omit [DecidableEq A] [DecidableEq ι] in
/-- **The activity selection game is playable** (Topkis, p. 254). -/
theorem claim_5_5_4_playable : IsPlayable o (selectionReturn r b) (selectionLevels A) := by
  refine ⟨selectionLevels_isCompact, fun S => ContinuousOn.upperSemicontinuousOn ?_⟩
  unfold selectionReturn
  fun_prop

omit [DecidableEq A] [DecidableEq ι] in
/-- **The activity selection game is an activity optimization game** (Topkis, p. 254). -/
theorem claim_5_5_4_game (h : IsSelectionModel o r b) :
    IsActivityGame o (selectionReturn r b) (selectionLevels A) where
  zero_mem := fun _ _ => Or.inl rfl
  nonneg := fun x hx a => by
    rcases hx a trivial with h | h
    · exact h.ge
    · exact (h : x a = 1) ▸ zero_le_one
  bddAbove := claim_5_5_4_playable.bddAbove
  zero_return := by simp [selectionReturn]
  public_return := h.public_profit

omit [DecidableEq A] [DecidableEq ι] in
/-- **The profit is supermodular** in the vector of activity levels, so the activities are
complementary (Topkis, p. 254). -/
theorem claim_5_5_4_profit_supermodular (hb : ∀ j k, 0 ≤ b j k) (S : Finset ι) :
    SupermodularOn (fun x => selectionReturn r b x S) (selectionLevels A) := by
  classical
  intro x hx y hy
  obtain ⟨X, rfl⟩ := exists_levels hx
  obtain ⟨Y, rfl⟩ := exists_levels hy
  simp only [levels_sup, levels_inf, selectionReturn_levels]
  exact lemma_3_7_4 r hb (Set.mem_univ X) (Set.mem_univ Y)

omit [DecidableEq A] in
/-- **Complementarity** (Topkis, p. 254): the activity selection game is an activity optimization
game with complementarity. -/
theorem claim_5_5_4_complementarity (h : IsSelectionModel o r b) :
    IsComplementaryActivityGame o (selectionReturn r b) (selectionLevels A) :=
  ⟨claim_5_5_4_game h, tool_box_sublattice _, fun _ hp _ hq =>
    claim_5_5_4_profit_supermodular h.cost_nonneg (∅ : Finset ι) hp.1 hq.1⟩

omit [DecidableEq A] in
/-- **Consequences** (Topkis, p. 254): the game is convex, the values are attained, and the optimal
selections increase with the coalition, as do the greatest and the least one. -/
theorem claim_5_5_4_statics (h : IsSelectionModel o r b) :
    IsConvexGame (charFn o (selectionReturn r b) (selectionLevels A)) ∧
      (∀ S, IsGreatest ((fun x => selectionReturn r b x S) ''
        coalitionSet o (selectionLevels A) S)
          (charFn o (selectionReturn r b) (selectionLevels A) S)) ∧
        IncreasingCorrOn (optimalLevels o (selectionReturn r b) (selectionLevels A)) Set.univ ∧
          IncreasingExtremes (optimalLevels o (selectionReturn r b) (selectionLevels A))
            Set.univ :=
  claim_5_4_statics (claim_5_5_4_complementarity h) claim_5_5_4_playable

/-! ### Minimum cuts for the selection problems of the coalitions -/

omit [DecidableEq A] in
/-- The sum of the returns of a selection is at most the sum of all positive returns. -/
theorem sum_le_positive (r : A → ℝ) (X : Finset A) : ∑ j ∈ X, r j ≤ ∑ j with 0 < r j, r j := by
  classical
  rw [Finset.sum_filter]
  calc ∑ j ∈ X, r j ≤ ∑ j ∈ X, if 0 < r j then r j else 0 := Finset.sum_le_sum fun j _ => by
        split_ifs with h
        · exact le_rfl
        · exact not_lt.1 h
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X) fun j _ _ => by
        split_ifs with h
        · exact h.le
        · exact le_rfl

omit [DecidableEq A] [Fintype A] in
/-- The total cost of a selection is nonnegative. -/
theorem edgeCapacity_nonneg (hb : ∀ j k, 0 ≤ b j k) (X Y : Finset A) : 0 ≤ edgeCapacity b X Y :=
  Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hb j k

/-- The returns in which the activities outside `M` are given the return `-K`. -/
def penalizedReturns (r : A → ℝ) (M : Finset A) (K : ℝ) (a : A) : ℝ := if a ∈ M then r a else -K

/-- If `K` exceeds the sum of the positive returns, the selection problem with all activities and
the returns `-K` outside `M` has the optimal selections and the maximum profit of the problem with
the activities in `M` only. -/
theorem penalized_optimal (hb : ∀ j k, 0 ≤ b j k) {M : Finset A} {K : ℝ}
    (hK : ∑ j with 0 < r j, r j < K) :
    optimalSelections (penalizedReturns r M K) b Finset.univ = optimalSelections r b M ∧
      maxProfit (penalizedReturns r M K) b Finset.univ = maxProfit r b M := by
  have h1 : ∀ X ⊆ M, selectionProfit (penalizedReturns r M K) b X = selectionProfit r b X :=
    fun X hX => by
      have h : ∀ j ∈ X, penalizedReturns r M K j = r j := fun j hj => by
        simp only [penalizedReturns, hX hj, ↓reduceIte]
      rw [selectionProfit, selectionProfit, Finset.sum_congr rfl h]
  have h2 : ∀ X, ¬X ⊆ M → selectionProfit (penalizedReturns r M K) b X < 0 := fun X hX => by
    obtain ⟨a, ha, haM⟩ := Finset.not_subset.1 hX
    have hpos : 0 ≤ ∑ j with 0 < r j, r j :=
      Finset.sum_nonneg fun j hj => (Finset.mem_filter.1 hj).2.le
    have h3 : ∑ j ∈ X.erase a, penalizedReturns r M K j ≤
        ∑ j ∈ (X.erase a).filter (· ∈ M), r j := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j ∈ M <;> simp only [penalizedReturns, hj, ↓reduceIte, le_refl]
      linarith
    have h4 := sum_le_positive r ((X.erase a).filter (· ∈ M))
    have h5 := Finset.add_sum_erase X (penalizedReturns r M K) ha
    have h6 := edgeCapacity_nonneg hb X Xᶜ
    have h7 : penalizedReturns r M K a = -K := by simp [penalizedReturns, haM]
    rw [selectionProfit]
    linarith
  have h0 : ∀ ρ : A → ℝ, selectionProfit ρ b ∅ = 0 := fun ρ => by
    simp [selectionProfit, edgeCapacity]
  have hopt : optimalSelections (penalizedReturns r M K) b Finset.univ =
      optimalSelections r b M := by
    ext X
    constructor
    · rintro ⟨-, hX⟩
      have hXM : X ⊆ M := by
        by_contra h
        have h8 := hX ∅ (Finset.empty_subset _)
        rw [h0] at h8
        exact absurd (h2 X h) (not_lt.2 h8)
      refine ⟨hXM, fun Y hY => ?_⟩
      have := hX Y (Finset.subset_univ Y)
      rwa [h1 X hXM, h1 Y hY] at this
    · rintro ⟨hXM, hX⟩
      refine ⟨Finset.subset_univ X, fun Y _ => ?_⟩
      rw [h1 X hXM]
      by_cases hY : Y ⊆ M
      · rw [h1 Y hY]
        exact hX Y hY
      · refine (h2 Y hY).le.trans ?_
        rw [← h0 r]
        exact hX ∅ (Finset.empty_subset _)
  refine ⟨hopt, ?_⟩
  obtain ⟨X, hX⟩ := optimalSelections_nonempty r b M
  rw [maxProfit_eq hX, maxProfit_eq (hopt ▸ hX), h1 X hX.1]

/-- **Minimum cut problems for the coalitions** (Topkis, p. 254): for each coalition `S` the optimal
selections and the value of the characteristic function are found from a minimum cut problem as in
Lemma 3.7.5. Here the activities that are not available to `S` stay in the network with the return
`-K`, where `K` exceeds the sum of the positive returns. For the greedy algorithm with `n` players
the values of `n` nonempty coalitions are needed, hence `n` such problems. -/
theorem claim_5_5_4_min_cut (hb : ∀ j k, 0 ≤ b j k) {K : ℝ} (hK : ∑ j with 0 < r j, r j < K)
    (S : Finset ι) :
    (∀ X : Finset A, levels X ∈ optimalLevels o (selectionReturn r b) (selectionLevels A) S ↔
      addSource X ∈ minCuts (selectionNetwork (penalizedReturns r (available o S) K) b)
        (Sum.inr false) (Sum.inr true)) ∧
      charFn o (selectionReturn r b) (selectionLevels A) S =
        ∑ j with 0 < penalizedReturns r (available o S) K j,
          penalizedReturns r (available o S) K j -
            minCutValue (selectionNetwork (penalizedReturns r (available o S) K) b)
              (Sum.inr false) (Sum.inr true) := by
  obtain ⟨h1, h2⟩ := penalized_optimal (M := available o S) hb hK
  refine ⟨fun X => ?_, ?_⟩
  · rw [claim_5_5_4_optimal, ← h1, lemma_3_7_5]
  · rw [claim_5_5_4_charFn, ← h2, lemma_3_7_5_value]

/-! ### Returns with a parameter -/

variable {R : T → A → ℝ}

omit [DecidableEq A] [DecidableEq ι] in
/-- **Complementary parameter** (Topkis, p. 254): the parameter is complementary if each return
increases with it. -/
theorem claim_5_5_4_parameter [Preorder T] (hR : ∀ j, Monotone fun t => R t j) :
    IsActivityParameter o (fun t => selectionReturn (R t) b) (selectionLevels A) := by
  rw [activityParameter_iff]
  intro S S' x y t t' _ hxy ht _ _
  have h1 : ∑ j, (R t' j - R t j) * x j ≤ ∑ j, (R t' j - R t j) * y j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxy j) (sub_nonneg.2 (hR j ht))
  simp only [sub_mul, Finset.sum_sub_distrib] at h1
  simp only [selectionReturn]
  linarith

omit [DecidableEq A] in
/-- **Consequences for the parameter** (Topkis, pp. 254-255): optimal selections, the extreme points
of the core and the Shapley value increase with the parameter. -/
theorem claim_5_5_4_parameter_statics [Preorder T] [Fintype ι]
    (h : ∀ t, IsSelectionModel o (R t) b) (hR : ∀ j, Monotone fun t => R t j)
    (f : T → Finset ι → ℝ)
    (hf : f = fun t => charFn o (selectionReturn (R t) b) (selectionLevels A)) :
    (∀ S, IncreasingCorrOn (fun t => optimalLevels o (selectionReturn (R t) b)
      (selectionLevels A) S) Set.univ) ∧
      (∀ π : Fin (Fintype.card ι) ≃ ι, Monotone fun t => greedy (f t) π) ∧
        (∀ t, (core (f t)).extremePoints ℝ =
          Set.range fun π : Fin (Fintype.card ι) ≃ ι => greedy (f t) π) ∧
            Monotone fun t => shapley (f t) := by
  subst hf
  exact claim_5_4_parameter_statics (fun t => claim_5_5_4_complementarity (h t))
    (claim_5_5_4_parameter hR)

omit [DecidableEq ι] [DecidableEq A] in
/-- **Supermodular parameter** (Topkis, p. 255): the parameter is supermodular if each return is
supermodular in it. -/
theorem claim_5_5_4_supermodular [Lattice T]
    (hR : ∀ j, SupermodularOn (fun t => R t j) Set.univ) :
    IsSupermodularParameter o (fun t => selectionReturn (R t) b) (selectionLevels A) := by
  intro S x hx t _ t' _
  have h1 : ∑ j, (R t j + R t' j) * x j ≤ ∑ j, (R (t ⊔ t') j + R (t ⊓ t') j) * x j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (hR j (Set.mem_univ t) (Set.mem_univ t')) (by
        rcases hx.1 j trivial with h | h
        · exact h.ge
        · exact (h : x j = 1) ▸ zero_le_one)
  simp only [add_mul, Finset.sum_add_distrib] at h1
  simp only [selectionReturn]
  linarith

omit [DecidableEq A] [DecidableEq ι] in
/-- **The characteristic function is supermodular in the parameter** (Topkis, p. 255). -/
theorem claim_5_5_4_supermodular_charFn [Lattice T] (h : ∀ t, IsSelectionModel o (R t) b)
    (hR : ∀ j, Monotone fun t => R t j) (hR' : ∀ j, SupermodularOn (fun t => R t j) Set.univ)
    (S : Finset ι) :
    SupermodularOn (fun t => charFn o (selectionReturn (R t) b) (selectionLevels A) S)
      Set.univ := by
  classical
  exact theorem_5_4_5 (fun t => claim_5_5_4_complementarity (h t)) (claim_5_5_4_parameter hR)
    (claim_5_5_4_supermodular hR') S

omit [DecidableEq ι] [DecidableEq A] in
/-- **Parameters with one component for each activity** (Topkis, p. 255): the parameter is
supermodular if `T` is a sublattice of `ℝ^m` and the return of activity `j` depends only on the
component `j`. If each return increases with its component, the parameter is also complementary. -/
theorem claim_5_5_4_separate_components (P : Sublattice (A → ℝ)) (ρ : A → ℝ → ℝ) :
    IsSupermodularParameter o (fun t : P => selectionReturn (fun j => ρ j (t.1 j)) b)
      (selectionLevels A) ∧ ((∀ j, Monotone (ρ j)) → IsActivityParameter o
        (fun t : P => selectionReturn (fun j => ρ j (t.1 j)) b) (selectionLevels A)) :=
  ⟨claim_5_5_4_supermodular fun j => (tool_component (ρ j) P j).1,
    fun h => claim_5_5_4_parameter fun j _ _ ht => h j (ht j)⟩

omit [DecidableEq A] in
/-- **The vector of returns as the parameter** (Topkis, p. 255). For all vectors `r` of returns,
also those for which the public activities alone earn a profit, the optimal selections of each
coalition increase with `r`, the parameter `r` is complementary for the characteristic function, so
the greedy payoffs and the Shapley value increase with `r`, and the characteristic function is
supermodular in `r`. -/
theorem claim_5_5_4_returns [Fintype ι] (o : A → Option ι) (hb : ∀ j k, 0 ≤ b j k)
    (f : (A → ℝ) → Finset ι → ℝ)
    (hf : f = fun r => charFn o (selectionReturn r b) (selectionLevels A)) :
    (∀ S, IncreasingCorrOn (fun r => optimalLevels o (selectionReturn r b)
      (selectionLevels A) S) Set.univ) ∧ IsComplementaryParameter f ∧
        (∀ π : Fin (Fintype.card ι) ≃ ι, Monotone fun r => greedy (f r) π) ∧
          (Monotone fun r => shapley (f r)) ∧
            ∀ S, SupermodularOn (fun r => f r S) Set.univ := by
  classical
  have hfv : ∀ r S, f r S = maxProfit r b (available o S) := fun r S => by
    rw [hf]
    exact claim_5_5_4_charFn S
  have hc : IsComplementaryParameter f := by
    rw [claim_5_2_complementary_iff]
    intro S S' hS r r' hr
    have h1 := maxProfit_supermodular hb r r' (available o S') (available o S)
    rw [sup_eq_right.2 hr, inf_eq_left.2 hr, Finset.union_eq_left.2 (available_mono hS),
      Finset.inter_eq_right.2 (available_mono hS)] at h1
    simp only [hfv]
    linarith
  refine ⟨fun S r _ r' _ hr x hx y hy => ?_, hc, theorem_5_2_7_a hc, theorem_5_2_7_b hc,
    fun S r _ r' _ => ?_⟩
  · obtain ⟨X, rfl⟩ := exists_levels hx.1.1
    obtain ⟨Y, rfl⟩ := exists_levels hy.1.1
    have h1 := optimalSelections_inducedLE hb hr (subset_refl (available o S))
      ((claim_5_5_4_optimal S X).1 hx) ((claim_5_5_4_optimal S Y).1 hy)
    rw [levels_inf, levels_sup]
    exact ⟨(claim_5_5_4_optimal S _).2 h1.1, (claim_5_5_4_optimal S _).2 h1.2⟩
  · have h1 := maxProfit_supermodular hb r r' (available o S) (available o S)
    rw [Finset.union_self, Finset.inter_self] at h1
    simpa only [hfv] using h1

omit [DecidableEq ι] in
/-- **The admissible vectors of returns need not be a lattice.** The book takes the vector of all
returns as a complementary and supermodular parameter (Topkis, p. 255). The parameter set of a
family of activity selection games contains only vectors for which the public activities alone earn
no positive profit. With two public activities and all costs `1`, the returns `(1, -1)` and
`(-1, 1)` have this property, but their join `(1, 1)` does not. Hence Theorem 5.4.5 applies to
sublattices of the set of admissible vectors, and `claim_5_5_4_returns` does without this set. -/
theorem claim_5_5_4_returns_not_lattice :
    ¬IsSublattice {r : Fin 2 → ℝ |
      IsSelectionModel (fun _ => (none : Option ι)) r fun _ _ => 1} := by
  intro h
  have hval : ∀ (r : Fin 2 → ℝ) (x : Fin 2 → ℝ), selectionReturn r (fun _ _ => 1) x
      (∅ : Finset ι) = r 0 * x 0 + r 1 * x 1 - (x 0 * (1 - x 0) + x 0 * (1 - x 1) +
        (x 1 * (1 - x 0) + x 1 * (1 - x 1))) := fun r x => by
    simp [selectionReturn, Fin.sum_univ_two]
  have h1 : ∀ s : ℝ, s = 1 ∨ s = -1 → IsSelectionModel (fun _ => (none : Option ι))
      ![s, -s] fun _ _ => 1 := fun s hs => by
    refine ⟨fun _ _ => zero_le_one, fun x hx => ?_⟩
    have h0 : x 0 = 0 ∨ x 0 = 1 := hx.1 0 trivial
    have h0' : x 1 = 0 ∨ x 1 = 1 := hx.1 1 trivial
    rw [hval]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases h0 with h0 | h0 <;> rcases h0' with h0' | h0' <;> rw [h0, h0'] <;>
      rcases hs with rfl | rfl <;> norm_num
  have h2 := (h.supClosed (h1 1 (Or.inl rfl)) (h1 (-1) (Or.inr rfl))).public_profit
    (levels Finset.univ) ⟨levels_mem _, fun _ _ hi => absurd hi (by simp)⟩
  rw [hval] at h2
  simp [levels] at h2
  norm_num at h2

/-! ### The trading game -/

/-- The activities of the trading game: a public activity for each set `Q k` of countries with a
joint return, and one private activity for each country. -/
def tradingOwner {κ : Type*} : κ ⊕ ι → Option ι
  | Sum.inl _ => none
  | Sum.inr i => some i

/-- The returns: `ρ k` for the trade of the countries in `Q k`, and `0` for the participation of a
country. -/
def tradingReturns {κ : Type*} (ρ : κ → ℝ) : κ ⊕ ι → ℝ
  | Sum.inl k => ρ k
  | Sum.inr _ => 0

/-- The costs: `ρ k` is lost for each country of `Q k` that does not participate. -/
def tradingCosts {κ : Type*} (Q : κ → Finset ι) (ρ : κ → ℝ) : κ ⊕ ι → κ ⊕ ι → ℝ
  | Sum.inl k, Sum.inr i => if i ∈ Q k then ρ k else 0
  | _, _ => 0

omit [DecidableEq A] in
/-- The profit in the trading game as an activity selection game. -/
theorem tradingReturn_eq {κ : Type*} [Fintype κ] [Fintype ι] (Q : κ → Finset ι) (ρ : κ → ℝ)
    (x : κ ⊕ ι → ℝ) (S : Finset ι) :
    selectionReturn (tradingReturns ρ) (tradingCosts Q ρ) x S = ∑ k, (ρ k * x (Sum.inl k) -
      ∑ i ∈ Q k, ρ k * x (Sum.inl k) * (1 - x (Sum.inr i))) := by
  simp only [selectionReturn, Fintype.sum_sum_type, tradingReturns, tradingCosts, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- One term of the profit in the trading game: trade among the countries of `Q k` earns at most
`ρ k`, and nothing if a country of `Q k` does not participate. -/
theorem trading_term_le {κ : Type*} {Q : κ → Finset ι} {ρ : κ → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    {S : Finset ι} {x : κ ⊕ ι → ℝ}
    (hx : x ∈ coalitionSet tradingOwner (selectionLevels (κ ⊕ ι)) S) (k : κ) :
    ρ k * x (Sum.inl k) - ∑ i ∈ Q k, ρ k * x (Sum.inl k) * (1 - x (Sum.inr i)) ≤
      if Q k ⊆ S then ρ k else 0 := by
  have h01 : ∀ a, 0 ≤ x a ∧ x a ≤ 1 := fun a => by
    rcases hx.1 a trivial with h | h
    · rw [show x a = 0 from h]
      exact ⟨le_rfl, zero_le_one⟩
    · rw [show x a = 1 from h]
      exact ⟨zero_le_one, le_rfl⟩
  have h1 : 0 ≤ ρ k * x (Sum.inl k) := mul_nonneg (hρ k) (h01 _).1
  have h2 : ∀ i ∈ Q k, 0 ≤ ρ k * x (Sum.inl k) * (1 - x (Sum.inr i)) := fun i _ =>
    mul_nonneg h1 (sub_nonneg.2 (h01 _).2)
  split_ifs with h
  · have h3 := Finset.sum_nonneg h2
    have h4 := mul_le_mul_of_nonneg_left (h01 (Sum.inl k)).2 (hρ k)
    linarith
  · obtain ⟨i, hi, hiS⟩ := Finset.not_subset.1 h
    have h3 := Finset.single_le_sum h2 hi
    rw [hx.2 (Sum.inr i) i rfl hiS, sub_zero, mul_one] at h3
    linarith

/-- **The trading game is an activity selection game** (Topkis, pp. 244 and 253). In the trading
game of Section 5.3.4 (p. 243) the countries in each nonempty set `Q k` earn `ρ k ≥ 0` together if
all of them belong to the coalition. This is the characteristic function of the activity selection
game with a public activity for each `k`, a private activity for each country, and a cost `ρ k` for
each country of `Q k` that does not take part. In particular it is an instance of the model. -/
theorem claim_5_5_4_trading {κ : Type*} [Fintype κ] [Fintype ι]
    {Q : κ → Finset ι} (hQ : ∀ k, (Q k).Nonempty) {ρ : κ → ℝ} (hρ : ∀ k, 0 ≤ ρ k) :
    IsSelectionModel tradingOwner (tradingReturns ρ) (tradingCosts Q ρ) ∧
      ∀ S, charFn tradingOwner (selectionReturn (tradingReturns ρ) (tradingCosts Q ρ))
        (selectionLevels (κ ⊕ ι)) S = ∑ k with Q k ⊆ S, ρ k := by
  refine ⟨⟨fun j k => ?_, fun x hx => ?_⟩, fun S => ?_⟩
  · rcases j with j | j <;> rcases k with k | k <;> simp only [tradingCosts, le_refl]
    split_ifs
    · exact hρ j
    · exact le_rfl
  · rw [tradingReturn_eq]
    refine Finset.sum_nonpos fun k _ => (trading_term_le hρ hx k).trans ?_
    have h : ¬Q k ⊆ ∅ := fun h => (hQ k).ne_empty (Finset.subset_empty.1 h)
    simp only [h, ↓reduceIte, le_refl]
  · let z : κ ⊕ ι → ℝ := Sum.elim (fun k => if Q k ⊆ S then 1 else 0) fun i =>
      if i ∈ S then 1 else 0
    have hz : z ∈ coalitionSet tradingOwner (selectionLevels (κ ⊕ ι)) S := by
      refine ⟨fun a _ => ?_, fun a i ha hi => ?_⟩
      · rcases a with k | i
        · by_cases h : Q k ⊆ S <;> simp [z, h]
        · by_cases h : i ∈ S <;> simp [z, h]
      · rcases a with k | j
        · exact absurd ha (by simp [tradingOwner])
        · obtain rfl : j = i := Option.some.inj ha
          simp [z, hi]
    have h2 : selectionReturn (tradingReturns ρ) (tradingCosts Q ρ) z S =
        ∑ k with Q k ⊆ S, ρ k := by
      rw [tradingReturn_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : Q k ⊆ S
      · have h3 : ∑ i ∈ Q k, ρ k * z (Sum.inl k) * (1 - z (Sum.inr i)) = 0 :=
          Finset.sum_eq_zero fun i hi => by simp [z, h hi]
        rw [h3]
        simp [z, h]
      · simp [z, h]
    rw [charFn_eq_of_optimal (x := z) ⟨hz, fun y hy => ?_⟩, h2]
    simp only
    rw [h2, tradingReturn_eq, Finset.sum_filter]
    exact Finset.sum_le_sum fun k _ => trading_term_le hρ hy k

end Topkis.ActivityGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Membership in the core of an activity selection game

Topkis, *Supermodularity and Complementarity*, Section 5.5.4 (pp. 255-256): a minimum cut decides
whether a feasible payoff vector `y` is in the core of an activity selection game.

The nodes of the network are the players, the activities, a source and a sink. The network is the
one of the selection problem of Section 3.7.3 (project 05) with the set `ι ⊕ A` of players and
activities, the return `-y i` for "selecting" player `i`, the return `r j` for activity `j`, and
the cost `M` if a private activity is selected without its owner. The capacities are those of the
book, `claim_5_5_4_network`; an edge from a node to itself, where the book has no edge, is never in
a cut.

* `coreGap`: the book's `h(y, S, X)`; `claim_5_5_4_gap_value`: `f(S)` is the payoff of `S` plus the
  maximum of `h(y, S, X)` over `X`.
* `claim_5_5_4_core_iff`: `y` is in the core if and only if `h ≤ 0` everywhere.
* `claim_5_5_4_cut_capacity`, `claim_5_5_4_cut_iff`: the capacity of a cut, and minimum cuts as
  maximizers of `h`.
* `theorem_5_5_1`, `theorem_5_5_1_iff`: the membership theorem.
* `claim_5_5_4_trading_membership`: the test for the trading game.
-/

namespace Topkis.ActivityGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics Topkis.ConvexGames
open Topkis.NetworksPlanning

variable {ι A : Type*}

/-- The returns in the network of p. 255 as a selection problem: `-y i` for player `i` and `r j` for
activity `j`. -/
def memberReturns (y : ι → ℝ) (r : A → ℝ) : ι ⊕ A → ℝ := Sum.elim (fun i => -y i) r

/-- The costs in the network of p. 255 as a selection problem: `b j k` for two activities, and `M`
for a private activity without its owner. -/
def memberCosts [DecidableEq ι] (o : A → Option ι) (b : A → A → ℝ) (M : ℝ) : ι ⊕ A → ι ⊕ A → ℝ
  | Sum.inr j, Sum.inr k => b j k
  | Sum.inr j, Sum.inl i => if o j = some i then M else 0
  | Sum.inl _, _ => 0

/-- The **network for the membership problem** (Topkis, p. 255); the source is `Sum.inr false` and
the sink is `Sum.inr true`. -/
noncomputable def membershipNetwork [DecidableEq ι] (o : A → Option ι) (y : ι → ℝ) (r : A → ℝ)
    (b : A → A → ℝ) (M : ℝ) : (ι ⊕ A) ⊕ Bool → (ι ⊕ A) ⊕ Bool → ℝ :=
  selectionNetwork (memberReturns y r) (memberCosts o b M)

/-- The set `S ∪ X ∪ {s}` of nodes. -/
def memberCut [DecidableEq ι] [DecidableEq A] (S : Finset ι) (X : Finset A) :
    Finset ((ι ⊕ A) ⊕ Bool) := addSource (S.disjSum X)

variable [DecidableEq ι]

/-- **The capacities of the network** (Topkis, p. 255), for a player `i` and activities `j`, `k`. -/
theorem claim_5_5_4_network (o : A → Option ι) (y : ι → ℝ) (r : A → ℝ) (b : A → A → ℝ) (M : ℝ)
    (i i' : ι) (j k : A) :
    (y i < 0 → membershipNetwork o y r b M (Sum.inr false) (Sum.inl (Sum.inl i)) = -y i) ∧
    (0 ≤ y i → membershipNetwork o y r b M (Sum.inr false) (Sum.inl (Sum.inl i)) = 0) ∧
    (0 < y i → membershipNetwork o y r b M (Sum.inl (Sum.inl i)) (Sum.inr true) = y i) ∧
    (y i ≤ 0 → membershipNetwork o y r b M (Sum.inl (Sum.inl i)) (Sum.inr true) = 0) ∧
    (0 < r j → membershipNetwork o y r b M (Sum.inr false) (Sum.inl (Sum.inr j)) = r j) ∧
    (r j ≤ 0 → membershipNetwork o y r b M (Sum.inr false) (Sum.inl (Sum.inr j)) = 0) ∧
    (r j < 0 → membershipNetwork o y r b M (Sum.inl (Sum.inr j)) (Sum.inr true) = -r j) ∧
    (0 ≤ r j → membershipNetwork o y r b M (Sum.inl (Sum.inr j)) (Sum.inr true) = 0) ∧
    membershipNetwork o y r b M (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inr k)) = b j k ∧
    (o j = some i → membershipNetwork o y r b M (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inl i)) = M) ∧
    (o j ≠ some i → membershipNetwork o y r b M (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inl i)) = 0) ∧
    membershipNetwork o y r b M (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl i')) = 0 ∧
    membershipNetwork o y r b M (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) = 0 := by
  simp only [membershipNetwork, selectionNetwork, memberReturns, memberCosts, Sum.elim_inl,
    Sum.elim_inr, neg_neg, and_true, true_and]
  exact ⟨fun h => by simp [h], fun h => by simp [not_lt.2 h], fun h => by simp [h],
    fun h => by simp [not_lt.2 h], fun h => by simp [h], fun h => by simp [not_lt.2 h],
    fun h => by simp [h], fun h => by simp [not_lt.2 h], fun h => by simp [h],
    fun h => by simp [h]⟩

variable [Fintype A]

/-- The number of selected private activities whose owners are outside `S`, times `M`; the function
`h(y, S, X)` of p. 255 is the profit of the selection `X` minus the payoff of `S` minus this
penalty. -/
def coreGap [DecidableEq A] (o : A → Option ι) (r : A → ℝ) (b : A → A → ℝ) (M : ℝ) (y : ι → ℝ)
    (S : Finset ι) (X : Finset A) : ℝ :=
  -∑ i ∈ S, y i + ∑ j ∈ X, r j - ∑ j ∈ X, ∑ k ∈ Xᶜ, b j k - (X \ available o S).card * M

variable [DecidableEq A] {o : A → Option ι} {r : A → ℝ} {b : A → A → ℝ} {M : ℝ} {y : ι → ℝ}

/-- `h(y, S, X)` in terms of the profit in the selection problem. -/
theorem coreGap_eq (S : Finset ι) (X : Finset A) : coreGap o r b M y S X =
    selectionProfit r b X - ∑ i ∈ S, y i - (X \ available o S).card * M := by
  rw [coreGap, selectionProfit, edgeCapacity]
  ring

/-- For selections from the available activities there is no penalty. -/
theorem coreGap_available {S : Finset ι} {X : Finset A} (hX : X ⊆ available o S) :
    coreGap o r b M y S X = selectionProfit r b X - ∑ i ∈ S, y i := by
  rw [coreGap_eq, Finset.sdiff_eq_empty_iff_subset.2 hX]
  simp

/-- `h(y, ∅, ∅) = 0` (Topkis, p. 256). -/
theorem coreGap_empty : coreGap o r b M y ∅ ∅ = 0 := by
  simp [coreGap]

/-- `h(y, S, X)` is at most the value of `S` minus its payoff. -/
theorem coreGap_le (hb : ∀ j k, 0 ≤ b j k) (hM : ∑ j with 0 < r j, r j < M) (S : Finset ι)
    (X : Finset A) : coreGap o r b M y S X ≤
      charFn o (selectionReturn r b) (selectionLevels A) S - ∑ i ∈ S, y i := by
  rw [claim_5_5_4_charFn]
  by_cases hX : X ⊆ available o S
  · rw [coreGap_available hX]
    exact sub_le_sub_right (le_maxProfit r b hX) _
  · have h1 : (1 : ℝ) ≤ (X \ available o S).card := by
      exact_mod_cast Finset.card_pos.2 (Finset.sdiff_nonempty.2 hX)
    have h2 := sum_le_positive r X
    have h3 := edgeCapacity_nonneg hb X Xᶜ
    have h4 := le_maxProfit r b (Finset.empty_subset (available o S))
    have h5 : selectionProfit r b ∅ = 0 := by simp [selectionProfit, edgeCapacity]
    have h6 : 0 ≤ ∑ j with 0 < r j, r j :=
      Finset.sum_nonneg fun j hj => (Finset.mem_filter.1 hj).2.le
    have h7 : M ≤ (X \ available o S).card * M := le_mul_of_one_le_left (h6.trans hM.le) h1
    rw [coreGap_eq, selectionProfit]
    linarith

/-- **The value of a coalition from `h`** (Topkis, p. 256): `f(S)` is the payoff of `S` plus the
maximum of `h(y, S, X)` over all selections `X`, available to `S` or not. -/
theorem claim_5_5_4_gap_value (hb : ∀ j k, 0 ≤ b j k) (hM : ∑ j with 0 < r j, r j < M)
    (S : Finset ι) : IsGreatest (Set.range (coreGap o r b M y S))
      (charFn o (selectionReturn r b) (selectionLevels A) S - ∑ i ∈ S, y i) := by
  refine ⟨?_, by rintro _ ⟨X, rfl⟩; exact coreGap_le hb hM S X⟩
  obtain ⟨X, hX⟩ := optimalSelections_nonempty r b (available o S)
  exact ⟨X, by rw [coreGap_available hX.1, claim_5_5_4_charFn, maxProfit_eq hX]⟩

/-- A coalition accepts the payoff vector if and only if `h(y, S, X) ≤ 0` for each selection `X`
(Topkis, p. 256). -/
theorem claim_5_5_4_accept_iff (hb : ∀ j k, 0 ≤ b j k) (hM : ∑ j with 0 < r j, r j < M)
    (S : Finset ι) : charFn o (selectionReturn r b) (selectionLevels A) S ≤ ∑ i ∈ S, y i ↔
      ∀ X, coreGap o r b M y S X ≤ 0 := by
  have h := claim_5_5_4_gap_value (o := o) (y := y) hb hM S
  constructor
  · intro h1 X
    linarith [h.2 ⟨X, rfl⟩]
  · intro h1
    obtain ⟨X, hX⟩ := h.1
    linarith [h1 X]

variable [Fintype ι]

/-- **The core from `h`** (Topkis, p. 256): a feasible payoff vector is in the core if and only if
`h(y, S, X) ≤ 0` for all coalitions `S` and all selections `X`. -/
theorem claim_5_5_4_core_iff (hb : ∀ j k, 0 ≤ b j k) (hM : ∑ j with 0 < r j, r j < M)
    (hy : ∑ i, y i = charFn o (selectionReturn r b) (selectionLevels A) Finset.univ) :
    y ∈ core (charFn o (selectionReturn r b) (selectionLevels A)) ↔
      ∀ S X, coreGap o r b M y S X ≤ 0 := by
  constructor
  · exact fun h S => (claim_5_5_4_accept_iff hb hM S).1 (h.2 S (Finset.subset_univ S))
  · exact fun h => ⟨hy, fun S _ => (claim_5_5_4_accept_iff hb hM S).2 (h S)⟩

/-- `h(y, S, X)` is the profit of the selection `S ∪ X` in the selection problem of the network. -/
theorem memberProfit_eq (S : Finset ι) (X : Finset A) :
    selectionProfit (memberReturns y r) (memberCosts o b M) (S.disjSum X) =
      coreGap o r b M y S X := by
  have hcompl : (S.disjSum X)ᶜ = Sᶜ.disjSum Xᶜ := by
    ext a
    rcases a with i | j <;> simp
  have h1 : ∑ j ∈ X, ∑ i ∈ Sᶜ, (if o j = some i then M else 0) =
      (X \ available o S).card * M := by
    have h2 : ∀ j ∈ X, ∑ i ∈ Sᶜ, (if o j = some i then M else 0) =
        if j ∈ available o S then 0 else M := fun j _ => by
      cases ho : o j with
      | none =>
        have : j ∈ available o S := mem_available.2 fun i hi => by simp [ho] at hi
        simp [this]
      | some k =>
        have : j ∈ available o S ↔ k ∈ S := by simp [mem_available, ho]
        by_cases hk : k ∈ S <;> simp [this, hk]
    rw [Finset.sum_congr rfl h2, Finset.sdiff_eq_filter, ← nsmul_eq_mul, ← Finset.sum_const,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by by_cases hj : j ∈ available o S <;> simp [hj]
  rw [selectionProfit, edgeCapacity, hcompl]
  simp only [Finset.sum_disjSum, memberReturns, memberCosts, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_neg_distrib, Finset.sum_const_zero, zero_add, Finset.sum_add_distrib, h1,
    coreGap]
  ring

/-- **The capacity of a cut** (Topkis, p. 256): a constant minus `h(y, S, X)`. -/
theorem claim_5_5_4_cut_capacity (S : Finset ι) (X : Finset A) :
    cutCapacity (membershipNetwork o y r b M) (memberCut S X) =
      ∑ i with y i < 0, -y i + ∑ j with 0 < r j, r j - coreGap o r b M y S X := by
  rw [membershipNetwork, memberCut, claim_3_7_equation_1, memberProfit_eq]
  congr 1
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  simp only [Finset.sum_filter, memberReturns, Sum.elim_inl, Sum.elim_inr, neg_pos]
  congr!

omit [Fintype A] [Fintype ι] in
/-- **Each cut** in the network is `S ∪ X ∪ {s}` for a coalition `S` and a selection `X`. -/
theorem claim_5_5_4_cuts [Finite A] [Finite ι] {Z : Finset ((ι ⊕ A) ⊕ Bool)} :
    IsCut (Sum.inr false) (Sum.inr true) Z ↔ ∃ S X, Z = memberCut S X := by
  constructor
  · intro h
    obtain ⟨W, rfl⟩ := cut_eq_addSource h
    exact ⟨W.toLeft, W.toRight, by rw [memberCut, Finset.toLeft_disjSum_toRight]⟩
  · rintro ⟨S, X, rfl⟩
    exact addSource_isCut _

/-- **Minimum cuts** (Topkis, p. 256): `S ∪ X ∪ {s}` is a minimum cut if and only if `(S, X)`
maximizes `h(y, S, X)` over all coalitions and all selections. -/
theorem claim_5_5_4_cut_iff (S : Finset ι) (X : Finset A) :
    memberCut S X ∈ minCuts (membershipNetwork o y r b M) (Sum.inr false) (Sum.inr true) ↔
      ∀ S' X', coreGap o r b M y S' X' ≤ coreGap o r b M y S X := by
  constructor
  · rintro ⟨-, h⟩ S' X'
    have h1 := h _ (claim_5_5_4_cuts.2 ⟨S', X', rfl⟩)
    rw [claim_5_5_4_cut_capacity, claim_5_5_4_cut_capacity] at h1
    linarith
  · intro h
    refine ⟨claim_5_5_4_cuts.2 ⟨S, X, rfl⟩, fun Z hZ => ?_⟩
    obtain ⟨S', X', rfl⟩ := claim_5_5_4_cuts.1 hZ
    rw [claim_5_5_4_cut_capacity, claim_5_5_4_cut_capacity]
    linarith [h S' X']

/-- At a minimum cut `h(y, S', X') ≥ 0` (Topkis, p. 256). -/
theorem claim_5_5_4_gap_nonneg {S : Finset ι} {X : Finset A}
    (h : memberCut S X ∈ minCuts (membershipNetwork o y r b M) (Sum.inr false) (Sum.inr true)) :
    0 ≤ coreGap o r b M y S X := by
  rw [← coreGap_empty (o := o) (r := r) (b := b) (M := M) (y := y)]
  exact (claim_5_5_4_cut_iff S X).1 h ∅ ∅

/-- **Theorem 5.5.1** (Topkis, p. 256): let `y` be a feasible payoff vector and `S' ∪ X' ∪ {s}` a
minimum cut in the network of p. 255, where `M` exceeds the sum of the positive returns. If
`h(y, S', X') = 0` then `y` is in the core. If `h(y, S', X') > 0` then the coalition `S'` receives
less than `f(S')`, and `y` is not in the core. -/
theorem theorem_5_5_1 (hb : ∀ j k, 0 ≤ b j k) (hM : ∑ j with 0 < r j, r j < M)
    (hy : ∑ i, y i = charFn o (selectionReturn r b) (selectionLevels A) Finset.univ)
    {S' : Finset ι} {X' : Finset A} (hcut : memberCut S' X' ∈
      minCuts (membershipNetwork o y r b M) (Sum.inr false) (Sum.inr true)) :
    (coreGap o r b M y S' X' = 0 →
      y ∈ core (charFn o (selectionReturn r b) (selectionLevels A))) ∧
      (0 < coreGap o r b M y S' X' →
        ∑ i ∈ S', y i < charFn o (selectionReturn r b) (selectionLevels A) S' ∧
          y ∉ core (charFn o (selectionReturn r b) (selectionLevels A))) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [claim_5_5_4_core_iff hb hM hy]
    exact fun S X => h ▸ (claim_5_5_4_cut_iff S' X').1 hcut S X
  · refine ⟨by linarith [coreGap_le (o := o) (y := y) hb hM S' X'], fun hc => ?_⟩
    exact absurd h (not_lt.2 ((claim_5_5_4_core_iff hb hM hy).1 hc S' X'))

/-- **Theorem 5.5.1** as an equivalence, with the size of the violation (Topkis, p. 256): the payoff
vector is in the core if and only if `h(y, S', X') = 0` at the minimum cut, and in all cases
`f(S')` is the payoff of `S'` plus `h(y, S', X')`. -/
theorem theorem_5_5_1_iff (hb : ∀ j k, 0 ≤ b j k) (hM : ∑ j with 0 < r j, r j < M)
    (hy : ∑ i, y i = charFn o (selectionReturn r b) (selectionLevels A) Finset.univ)
    {S' : Finset ι} {X' : Finset A} (hcut : memberCut S' X' ∈
      minCuts (membershipNetwork o y r b M) (Sum.inr false) (Sum.inr true)) :
    (y ∈ core (charFn o (selectionReturn r b) (selectionLevels A)) ↔
      coreGap o r b M y S' X' = 0) ∧
      charFn o (selectionReturn r b) (selectionLevels A) S' =
        ∑ i ∈ S', y i + coreGap o r b M y S' X' := by
  obtain ⟨h1, h2⟩ := theorem_5_5_1 hb hM hy hcut
  refine ⟨⟨fun h => ?_, h1⟩, ?_⟩
  · by_contra h0
    exact (h2 (lt_of_le_of_ne (claim_5_5_4_gap_nonneg hcut) (Ne.symm h0))).2 h
  · obtain ⟨X, hX⟩ := (claim_5_5_4_gap_value (o := o) (y := y) hb hM S').1
    have h3 := (claim_5_5_4_cut_iff S' X').1 hcut S' X
    have h4 := coreGap_le (o := o) (y := y) hb hM S' X'
    linarith

/-- The network has a minimum cut of the form `S' ∪ X' ∪ {s}`, so Theorem 5.5.1 decides the
membership problem for each feasible payoff vector. -/
theorem claim_5_5_4_cut_exists (o : A → Option ι) (y : ι → ℝ) (r : A → ℝ) (b : A → A → ℝ)
    (M : ℝ) : ∃ (S' : Finset ι) (X' : Finset A), memberCut S' X' ∈
      minCuts (membershipNetwork o y r b M) (Sum.inr false) (Sum.inr true) := by
  obtain ⟨Z, hZ⟩ := minCuts_nonempty (membershipNetwork o y r b M)
    (s := Sum.inr false) (t := Sum.inr true) (by simp)
  obtain ⟨S, X, rfl⟩ := claim_5_5_4_cuts.1 hZ.1
  exact ⟨S, X, hZ⟩

omit [Fintype A] [DecidableEq A] in
/-- **The membership problem for the trading game** (Topkis, p. 244, on the construction of Deng
and Papadimitriou): the test of Theorem 5.5.1 for the trading game of Section 5.3.4 as an activity
selection game. If the total return is distributed by `y`, then `y` is in the core of the trading
game if and only if `h(y, S', X') = 0` at a minimum cut. -/
theorem claim_5_5_4_trading_membership {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : κ → Finset ι} (hQ : ∀ k, (Q k).Nonempty) {ρ : κ → ℝ} (hρ : ∀ k, 0 ≤ ρ k) {M : ℝ}
    (hM : ∑ k, ρ k < M) {y : ι → ℝ} (hy : ∑ i, y i = ∑ k, ρ k) {S' : Finset ι}
    {X' : Finset (κ ⊕ ι)} (hcut : memberCut S' X' ∈ minCuts
      (membershipNetwork tradingOwner y (tradingReturns ρ) (tradingCosts Q ρ) M)
        (Sum.inr false) (Sum.inr true)) :
    y ∈ core (fun S : Finset ι => ∑ k with Q k ⊆ S, ρ k) ↔
      coreGap tradingOwner (tradingReturns ρ) (tradingCosts Q ρ) M y S' X' = 0 := by
  obtain ⟨h1, h2⟩ := claim_5_5_4_trading hQ hρ
  have hf := funext h2
  have hM' : ∑ a with 0 < tradingReturns (ι := ι) ρ a, tradingReturns ρ a < M := by
    refine lt_of_le_of_lt (le_of_eq ?_) hM
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp only [tradingReturns, lt_self_iff_false, ↓reduceIte, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases (hρ k).eq_or_lt with h | h
    · simp [← h]
    · simp [h]
  have hy' : ∑ i, y i = charFn tradingOwner (selectionReturn (tradingReturns ρ)
      (tradingCosts Q ρ)) (selectionLevels (κ ⊕ ι)) Finset.univ := by
    rw [h2, hy]
    simp
  rw [← hf]
  exact (theorem_5_5_1_iff h1.cost_nonneg hM' hy' hcut).1

end Topkis.ActivityGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The waste disposal game

Topkis, *Supermodularity and Complementarity*, Section 5.5.5 (pp. 256-258).

Firm `i` generates `w i` units of waste, treats `x i ∈ [0, w i]` of them at the cost `b i (x i)`,
and pays `c i z` for the purification of its water if `z` units of untreated waste are in the lake.
The activities are the treatment levels, and each firm owns its activity.

* `wasteReturn`, `IsWasteModel`: the model; `claim_5_5_5_game`, `claim_5_5_5_charFn`.
* `claim_5_5_5_playable`, `claim_5_5_5_complementarity`, `claim_5_5_5_statics`: if the purification
  costs are increasing and concave the game is convex and optimal treatment levels increase with the
  coalition.
* `claim_5_5_5_parameter`, `claim_5_5_5_parameter_statics`, `claim_5_5_5_supermodular`: games with
  a parameter.
* `claim_5_5_5_linear`, `claim_5_5_5_linear_values`: the linear model of Shapley and Shubik, which
  is the instance of the model given here.
-/

namespace Topkis.ActivityGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics Topkis.ConvexGames

variable {ι T : Type*} [Fintype ι] [DecidableEq ι]

/-- The set `L` of the feasible treatment levels (Topkis, p. 257). -/
def wasteSet (w : ι → ℝ) : Set (ι → ℝ) := Set.univ.pi fun i => Set.Icc 0 (w i)

/-- The return `g(x, S)` in the waste disposal game (Topkis, p. 257). -/
noncomputable def wasteReturn (r : ι → ℝ) (b c : ι → ℝ → ℝ) (w : ι → ℝ) (x : ι → ℝ)
    (S : Finset ι) : ℝ :=
  ∑ i ∈ S, r i - ∑ i, b i (x i) + ∑ i ∈ Sᶜ, b i 0 - ∑ i ∈ S, c i (∑ k, w k - ∑ k, x k)

/-- The assumptions on the **waste disposal game** (Topkis, pp. 256-257). -/
structure IsWasteModel (r : ι → ℝ) (b c : ι → ℝ → ℝ) (w : ι → ℝ) : Prop where
  waste_nonneg : ∀ i, 0 ≤ w i
  treatment_zero : ∀ i, b i 0 = 0
  bddAbove : ∀ S, BddAbove ((fun x => wasteReturn r b c w x S) '' wasteSet w)

variable {r : ι → ℝ} {b c : ι → ℝ → ℝ} {w : ι → ℝ}

omit [DecidableEq ι] in
/-- The untreated waste lies between `0` and the total waste. -/
theorem untreated_mem {x : ι → ℝ} (hx : x ∈ wasteSet w) :
    ∑ k, w k - ∑ k, x k ∈ Set.Icc 0 (∑ k, w k) :=
  ⟨sub_nonneg.2 (Finset.sum_le_sum fun i _ => (hx i trivial).2),
    sub_le_self _ (Finset.sum_nonneg fun i _ => (hx i trivial).1)⟩

/-- The return of a coalition with levels in `X(S)` contains only its members. -/
theorem wasteReturn_eq (hb : ∀ i, b i 0 = 0) {x : ι → ℝ} {S : Finset ι}
    (hx : ∀ i, i ∉ S → x i = 0) : wasteReturn r b c w x S =
      ∑ i ∈ S, r i - ∑ i ∈ S, b i (x i) - ∑ i ∈ S, c i (∑ k, w k - ∑ k ∈ S, x k) := by
  have h1 : ∑ i, b i (x i) = ∑ i ∈ S, b i (x i) :=
    tool_sum_zero fun i hi => by rw [hx i hi, hb]
  have h2 : ∑ i, x i = ∑ i ∈ S, x i := tool_sum_zero hx
  have h3 : ∑ i ∈ Sᶜ, b i 0 = 0 := Finset.sum_eq_zero fun i _ => hb i
  rw [wasteReturn, h1, h2, h3, add_zero]

/-- **The waste disposal game is an activity optimization game** (Topkis, p. 257). -/
theorem claim_5_5_5_game (h : IsWasteModel r b c w) :
    IsActivityGame some (wasteReturn r b c w) (wasteSet w) where
  zero_mem := fun i _ => ⟨le_rfl, h.waste_nonneg i⟩
  nonneg := fun _ hx i => (hx i trivial).1
  bddAbove := fun S => (h.bddAbove S).mono (Set.image_mono fun _ hx => hx.1)
  zero_return := by
    rw [wasteReturn_eq h.treatment_zero (x := 0) fun _ _ => rfl]
    simp
  public_return := fun x hx => by
    rw [wasteReturn_eq h.treatment_zero (coalitionSet_some_apply hx)]
    simp

/-- The characteristic function in terms of the members of the coalition only (Topkis, p. 257). -/
theorem claim_5_5_5_charFn (h : IsWasteModel r b c w) (S : Finset ι) :
    charFn some (wasteReturn r b c w) (wasteSet w) S =
      sSup ((fun x : ι → ℝ => ∑ i ∈ S, r i - ∑ i ∈ S, b i (x i) -
        ∑ i ∈ S, c i (∑ k, w k - ∑ k ∈ S, x k)) '' {x | ∀ i ∈ S, x i ∈ Set.Icc 0 (w i)}) := by
  refine tool_sSup_image_eq (fun x hx => ⟨x, fun i _ => hx.1 i trivial,
    (wasteReturn_eq h.treatment_zero (coalitionSet_some_apply hx)).symm⟩) fun y hy => ?_
  have h0 : ∀ i, i ∉ S → S.piecewise y 0 i = 0 := fun i hi => by simp [hi]
  refine ⟨S.piecewise y 0, ⟨fun i _ => ?_, fun i k hk hi => ?_⟩, ?_⟩
  · by_cases hi : i ∈ S
    · simpa [hi] using hy i hi
    · simpa [hi] using h.waste_nonneg i
  · obtain rfl : i = k := Option.some.inj hk
    exact h0 i hi
  · have h1 : ∑ i ∈ S, S.piecewise y 0 i = ∑ i ∈ S, y i :=
      Finset.sum_congr rfl fun i hi => by simp [hi]
    have h2 : ∑ i ∈ S, b i (S.piecewise y 0 i) = ∑ i ∈ S, b i (y i) :=
      Finset.sum_congr rfl fun i hi => by simp [hi]
    rw [wasteReturn_eq h.treatment_zero h0, h1, h2]

/-- The game is **playable** if the treatment costs and the purification costs are lower
semicontinuous (Topkis, p. 257). -/
theorem claim_5_5_5_playable (hb : ∀ i, LowerSemicontinuousOn (b i) (Set.Icc 0 (w i)))
    (hc : ∀ i, LowerSemicontinuousOn (c i) (Set.Icc 0 (∑ k, w k))) :
    IsPlayable some (wasteReturn r b c w) (wasteSet w) := by
  refine ⟨isCompact_univ_pi fun _ => isCompact_Icc, fun S => ?_⟩
  have h1 : LowerSemicontinuousOn (fun x : ι → ℝ => ∑ i, b i (x i))
      (coalitionSet some (wasteSet w) S) := lowerSemicontinuousOn_sum fun i _ =>
    (hb i).comp (g := fun x : ι → ℝ => x i) (continuous_apply i).continuousOn
      fun x hx => hx.1 i trivial
  have h2 : LowerSemicontinuousOn (fun x : ι → ℝ => ∑ i ∈ S, c i (∑ k, w k - ∑ k, x k))
      (coalitionSet some (wasteSet w) S) := lowerSemicontinuousOn_sum fun i _ =>
    (hc i).comp (g := fun x : ι → ℝ => ∑ k, w k - ∑ k, x k)
      (continuous_const.sub (continuous_finsetSum _ fun k _ => continuous_apply k)).continuousOn
      fun x hx => untreated_mem hx.1
  have h3 := ((tool_usc_neg h1).add (tool_usc_neg h2)).add
    (upperSemicontinuousOn_const (z := ∑ i ∈ S, r i + ∑ i ∈ Sᶜ, b i 0))
  have h4 : (fun x => wasteReturn r b c w x S) = fun x => -∑ i, b i (x i) +
      -∑ i ∈ S, c i (∑ k, w k - ∑ k, x k) + (∑ i ∈ S, r i + ∑ i ∈ Sᶜ, b i 0) :=
    funext fun x => by simp only [wasteReturn]; ring
  rw [h4]
  exact h3

/-- **Complementarity** (Topkis, pp. 257-258): if each purification cost is increasing and concave
in the amount of untreated waste, the waste disposal game is an activity optimization game with
complementarity. -/
theorem claim_5_5_5_complementarity (h : IsWasteModel r b c w)
    (hm : ∀ i, MonotoneOn (c i) (Set.Icc 0 (∑ k, w k)))
    (hc : ∀ i, ConcaveOn ℝ (Set.Icc 0 (∑ k, w k)) (c i)) :
    IsComplementaryActivityGame some (wasteReturn r b c w) (wasteSet w) := by
  refine ⟨claim_5_5_5_game h, tool_box_sublattice _, ?_⟩
  rintro ⟨x, S⟩ hx ⟨y, S'⟩ hy
  have h1 : ∑ i, b i ((x ⊔ y) i) + ∑ i, b i ((x ⊓ y) i) = ∑ i, b i (x i) + ∑ i, b i (y i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => tool_chain (b i) (x i) (y i)
  have h2 := tool_sum_compl (fun i => b i 0) S S'
  have h3 := Finset.sum_union_inter (s₁ := S) (s₂ := S') (f := r)
  have h4 : ∑ i, (x ⊔ y) i + ∑ i, (x ⊓ y) i = ∑ i, x i + ∑ i, y i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => tool_chain id (x i) (y i)
  have mj := untreated_mem ((tool_box_sublattice _).supClosed hx.1 hy.1)
  have mm := untreated_mem ((tool_box_sublattice _).infClosed hx.1 hy.1)
  have mx := untreated_mem hx.1
  have my := untreated_mem hy.1
  have l1 : ∑ i, x i ≤ ∑ i, (x ⊔ y) i := Finset.sum_le_sum fun i _ => le_sup_left
  have l2 : ∑ i, y i ≤ ∑ i, (x ⊔ y) i := Finset.sum_le_sum fun i _ => le_sup_right
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, wasteReturn, Finset.sup_eq_union,
    Finset.inf_eq_inter]
  set W := ∑ k, w k
  set p := W - ∑ i, (x ⊔ y) i
  set q := W - ∑ i, (x ⊓ y) i
  set u := W - ∑ i, x i
  set v := W - ∑ i, y i
  have hpq : p + q = u + v := by simp only [p, q, u, v]; linarith
  have hpu : p ≤ u := by simp only [p, u]; linarith
  have hpv : p ≤ v := by simp only [p, v]; linarith
  have h5 : ∑ i ∈ S ∪ S', c i p + ∑ i ∈ S ∩ S', c i q ≤ ∑ i ∈ S, c i u + ∑ i ∈ S', c i v := by
    rw [← Finset.univ_inter (S ∪ S'), ← Finset.univ_inter (S ∩ S'), ← Finset.univ_inter S,
      ← Finset.univ_inter S', ← Finset.sum_ite_mem, ← Finset.sum_ite_mem, ← Finset.sum_ite_mem,
      ← Finset.sum_ite_mem, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have e1 := hm i mj mx hpu
    have e2 := hm i mj my hpv
    have e3 := convexOn_increment (hc i).neg (p := p) (q := v) (d := u - p) mj
      (by rwa [show v + (u - p) = q by linarith]) hpv (sub_nonneg.2 hpu)
    rw [show p + (u - p) = u by ring, show v + (u - p) = q by linarith] at e3
    simp only [Pi.neg_apply] at e3
    by_cases hi : i ∈ S <;> by_cases hi' : i ∈ S' <;> simp [hi, hi'] <;> linarith
  linarith

/-- **Consequences** (Topkis, p. 258): the game is convex, the values are attained, and the optimal
treatment levels of all firms increase with the coalition, as do the greatest and the least optimal
levels. -/
theorem claim_5_5_5_statics (h : IsWasteModel r b c w)
    (hm : ∀ i, MonotoneOn (c i) (Set.Icc 0 (∑ k, w k)))
    (hc : ∀ i, ConcaveOn ℝ (Set.Icc 0 (∑ k, w k)) (c i))
    (hlb : ∀ i, LowerSemicontinuousOn (b i) (Set.Icc 0 (w i)))
    (hlc : ∀ i, LowerSemicontinuousOn (c i) (Set.Icc 0 (∑ k, w k))) :
    IsConvexGame (charFn some (wasteReturn r b c w) (wasteSet w)) ∧
      (∀ S, IsGreatest ((fun x => wasteReturn r b c w x S) '' coalitionSet some (wasteSet w) S)
        (charFn some (wasteReturn r b c w) (wasteSet w) S)) ∧
        IncreasingCorrOn (optimalLevels some (wasteReturn r b c w) (wasteSet w)) Set.univ ∧
          IncreasingExtremes (optimalLevels some (wasteReturn r b c w) (wasteSet w)) Set.univ :=
  claim_5_4_statics (claim_5_5_5_complementarity h hm hc) (claim_5_5_5_playable hlb hlc)

/-! ### Games with a parameter -/

variable {R : T → ι → ℝ} {B C : T → ι → ℝ → ℝ}

/-- **Complementary parameter** (Topkis, p. 258): the parameter is complementary if the net returns
increase with it, the treatment costs have decreasing differences in the parameter and the level and
fall with the parameter at level `0`, and the purification costs fall with the parameter and have
increasing differences in the parameter and the amount of waste. -/
theorem claim_5_5_5_parameter [Preorder T] (hR : ∀ i, Monotone fun t => R t i)
    (hB : ∀ i, DecreasingDiffOn (fun t u => B t i u) (Set.univ ×ˢ Set.Icc 0 (w i)))
    (hz : ∀ i, Antitone fun t => B t i 0)
    (hC : ∀ i, ∀ z ∈ Set.Icc 0 (∑ k, w k), Antitone fun t => C t i z)
    (hC' : ∀ i, IncreasingDiffOn (fun t z => C t i z) (Set.univ ×ˢ Set.Icc 0 (∑ k, w k))) :
    IsActivityParameter some (fun t => wasteReturn (R t) (B t) (C t) w) (wasteSet w) := by
  rw [activityParameter_iff]
  intro S S' x y t t' hS hxy ht hx hy
  have mx := untreated_mem hx.1
  have my := untreated_mem hy.1
  have hle : ∑ k, w k - ∑ k, y k ≤ ∑ k, w k - ∑ k, x k :=
    sub_le_sub_left (Finset.sum_le_sum fun i _ => hxy i) _
  have h1 : ∑ i ∈ S, (R t' i - R t i) ≤ ∑ i ∈ S', (R t' i - R t i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hS fun i _ _ => sub_nonneg.2 (hR i ht)
  have h2 : ∑ i, (B t' i (y i) - B t i (y i)) ≤ ∑ i, (B t' i (x i) - B t i (x i)) :=
    Finset.sum_le_sum fun i _ => by
      have := hB i ht (hxy i) ⟨trivial, hx.1 i trivial⟩ ⟨trivial, hx.1 i trivial⟩
        ⟨trivial, hy.1 i trivial⟩ ⟨trivial, hy.1 i trivial⟩
      simp only at this
      linarith
  have h3 : ∑ i ∈ S'ᶜ, (B t i 0 - B t' i 0) ≤ ∑ i ∈ Sᶜ, (B t i 0 - B t' i 0) :=
    tool_sum_compl_anti (fun i => sub_nonneg.2 (hz i ht)) hS
  have h4 : ∑ i ∈ S, (C t i (∑ k, w k - ∑ k, y k) - C t' i (∑ k, w k - ∑ k, y k)) ≤
      ∑ i ∈ S', (C t i (∑ k, w k - ∑ k, y k) - C t' i (∑ k, w k - ∑ k, y k)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hS fun i _ _ => sub_nonneg.2 (hC i _ my ht)
  have h5 : ∑ i ∈ S, (C t i (∑ k, w k - ∑ k, x k) - C t' i (∑ k, w k - ∑ k, x k)) ≤
      ∑ i ∈ S, (C t i (∑ k, w k - ∑ k, y k) - C t' i (∑ k, w k - ∑ k, y k)) :=
    Finset.sum_le_sum fun i _ => by
      have := hC' i ht hle ⟨trivial, my⟩ ⟨trivial, my⟩ ⟨trivial, mx⟩ ⟨trivial, mx⟩
      simp only at this
      linarith
  simp only [Finset.sum_sub_distrib] at h1 h2 h3 h4 h5
  simp only [wasteReturn]
  linarith

/-- **Consequences for the parameter** (Topkis, p. 258): optimal treatment levels, the extreme
points of the core and the Shapley value increase with the parameter. -/
theorem claim_5_5_5_parameter_statics [Preorder T]
    (h : ∀ t, IsWasteModel (R t) (B t) (C t) w)
    (hm : ∀ t i, MonotoneOn (C t i) (Set.Icc 0 (∑ k, w k)))
    (hc : ∀ t i, ConcaveOn ℝ (Set.Icc 0 (∑ k, w k)) (C t i))
    (hR : ∀ i, Monotone fun t => R t i)
    (hB : ∀ i, DecreasingDiffOn (fun t u => B t i u) (Set.univ ×ˢ Set.Icc 0 (w i)))
    (hC : ∀ i, ∀ z ∈ Set.Icc 0 (∑ k, w k), Antitone fun t => C t i z)
    (hC' : ∀ i, IncreasingDiffOn (fun t z => C t i z) (Set.univ ×ˢ Set.Icc 0 (∑ k, w k)))
    (f : T → Finset ι → ℝ)
    (hf : f = fun t => charFn some (wasteReturn (R t) (B t) (C t) w) (wasteSet w)) :
    (∀ S, IncreasingCorrOn (fun t => optimalLevels some (wasteReturn (R t) (B t) (C t) w)
      (wasteSet w) S) Set.univ) ∧
      (∀ π : Fin (Fintype.card ι) ≃ ι, Monotone fun t => greedy (f t) π) ∧
        (∀ t, (core (f t)).extremePoints ℝ =
          Set.range fun π : Fin (Fintype.card ι) ≃ ι => greedy (f t) π) ∧
            Monotone fun t => shapley (f t) := by
  subst hf
  exact claim_5_4_parameter_statics (fun t => claim_5_5_5_complementarity (h t) (hm t) (hc t))
    (claim_5_5_5_parameter hR hB (fun i t t' _ => by
      simp only [(h t).treatment_zero, (h t').treatment_zero, le_refl]) hC hC')

/-- **Supermodular parameter** (Topkis, p. 258): if moreover the net returns are supermodular, and
the treatment and the purification costs submodular in the parameter, and the treatment costs at
level `0` are supermodular in it (the book assumes that they do not depend on it), then the
parameter is supermodular. -/
theorem claim_5_5_5_supermodular [Lattice T]
    (hR : ∀ i, SupermodularOn (fun t => R t i) Set.univ)
    (hB : ∀ i, ∀ u ∈ Set.Icc 0 (w i), SubmodularOn (fun t => B t i u) Set.univ)
    (hz : ∀ i, SupermodularOn (fun t => B t i 0) Set.univ)
    (hC : ∀ i, ∀ z ∈ Set.Icc 0 (∑ k, w k), SubmodularOn (fun t => C t i z) Set.univ) :
    IsSupermodularParameter some (fun t => wasteReturn (R t) (B t) (C t) w) (wasteSet w) := by
  intro S x hx t _ t' _
  have h1 := supermodularOn_sum S (fun i _ => hR i) (Set.mem_univ t) (Set.mem_univ t')
  have h2 := submodularOn_iff.1 (submodularOn_sum Finset.univ fun i _ =>
    hB i (x i) (hx.1 i trivial)) (Set.mem_univ t) (Set.mem_univ t')
  have h3 := supermodularOn_sum Sᶜ (fun i _ => hz i) (Set.mem_univ t) (Set.mem_univ t')
  have h4 := submodularOn_iff.1 (submodularOn_sum S fun i _ => hC i _ (untreated_mem hx.1))
    (Set.mem_univ t) (Set.mem_univ t')
  simp only [wasteReturn]
  linarith

/-- **The characteristic function is supermodular in the parameter** (Topkis, p. 258). -/
theorem claim_5_5_5_supermodular_charFn [Lattice T]
    (h : ∀ t, IsWasteModel (R t) (B t) (C t) w)
    (hm : ∀ t i, MonotoneOn (C t i) (Set.Icc 0 (∑ k, w k)))
    (hc : ∀ t i, ConcaveOn ℝ (Set.Icc 0 (∑ k, w k)) (C t i))
    (hR : ∀ i, Monotone fun t => R t i)
    (hB : ∀ i, DecreasingDiffOn (fun t u => B t i u) (Set.univ ×ˢ Set.Icc 0 (w i)))
    (hC : ∀ i, ∀ z ∈ Set.Icc 0 (∑ k, w k), Antitone fun t => C t i z)
    (hC' : ∀ i, IncreasingDiffOn (fun t z => C t i z) (Set.univ ×ˢ Set.Icc 0 (∑ k, w k)))
    (hR' : ∀ i, SupermodularOn (fun t => R t i) Set.univ)
    (hB' : ∀ i, ∀ u ∈ Set.Icc 0 (w i), SubmodularOn (fun t => B t i u) Set.univ)
    (hC'' : ∀ i, ∀ z ∈ Set.Icc 0 (∑ k, w k), SubmodularOn (fun t => C t i z) Set.univ)
    (S : Finset ι) :
    SupermodularOn (fun t => charFn some (wasteReturn (R t) (B t) (C t) w) (wasteSet w) S)
      Set.univ :=
  theorem_5_4_5 (fun t => claim_5_5_5_complementarity (h t) (hm t) (hc t))
    (claim_5_5_5_parameter hR hB (fun i t t' _ => by
      simp only [(h t).treatment_zero, (h t').treatment_zero, le_refl]) hC hC')
    (claim_5_5_5_supermodular hR' hB' (fun i t _ t' _ => by
      simp only [(h _).treatment_zero, le_refl]) hC'') S

omit [DecidableEq ι] in
/-- **How far the conditions on the purification costs reach.** The book assumes that `c i z` falls
with the parameter for each `z` and has increasing differences in the parameter and `z` (Topkis,
p. 258). If the cost of clean water, `z = 0`, does not depend on the parameter, then these two
conditions hold only if the cost does not depend on the parameter for any `z`. -/
theorem claim_5_5_5_parameter_constant [Preorder T] (hw : ∀ i, 0 ≤ w i)
    (hC : ∀ i, ∀ z ∈ Set.Icc 0 (∑ k, w k), Antitone fun t => C t i z)
    (hC' : ∀ i, IncreasingDiffOn (fun t z => C t i z) (Set.univ ×ˢ Set.Icc 0 (∑ k, w k)))
    (h0 : ∀ i t t', C t i 0 = C t' i 0) (i : ι) {z : ℝ} (hz : z ∈ Set.Icc 0 (∑ k, w k)) {t t' : T}
    (ht : t ≤ t') : C t' i z = C t i z := by
  have m0 : (0 : ℝ) ∈ Set.Icc 0 (∑ k, w k) := ⟨le_rfl, Finset.sum_nonneg fun k _ => hw k⟩
  have h1 := hC i z hz ht
  have h2 := hC' i ht hz.1 ⟨trivial, m0⟩ ⟨trivial, m0⟩ ⟨trivial, hz⟩ ⟨trivial, hz⟩
  simp only [h0 i t t'] at h1 h2
  linarith

/-! ### The linear model -/

/-- With linear costs the return is bounded, so the assumptions of the model hold. -/
theorem wasteLinear_model (r β γ : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    IsWasteModel r (fun i u => β i * u) (fun i z => γ i * z) w where
  waste_nonneg := hw
  treatment_zero := fun _ => mul_zero _
  bddAbove := fun S => by
    refine (isCompact_univ_pi fun i : ι => isCompact_Icc).bddAbove_image ?_
    unfold wasteReturn
    fun_prop

/-- **The model of Shapley and Shubik** (Topkis, p. 257) has linear treatment costs `β i u` and
linear purification costs `γ i z` with `γ i ≥ 0`. It is a special case, hence a convex game with the
monotonicity properties of `claim_5_5_5_statics`; no inequality between the slopes is needed. -/
theorem claim_5_5_5_linear (r β : ι → ℝ) {γ : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hγ : ∀ i, 0 ≤ γ i) :
    IsConvexGame (charFn some (wasteReturn r (fun i u => β i * u) (fun i z => γ i * z) w)
      (wasteSet w)) ∧
      IncreasingExtremes (optimalLevels some
        (wasteReturn r (fun i u => β i * u) (fun i z => γ i * z) w) (wasteSet w)) Set.univ := by
  have h := claim_5_5_5_statics (wasteLinear_model r β γ hw)
    (fun i u _ v _ huv => mul_le_mul_of_nonneg_left huv (hγ i))
    (fun i => ⟨convex_Icc _ _, fun x _ y _ a b _ _ _ => le_of_eq (by
      simp only [smul_eq_mul]; ring)⟩)
    (fun i => (continuous_const.mul continuous_id).continuousOn.lowerSemicontinuousOn)
    fun i => (continuous_const.mul continuous_id).continuousOn.lowerSemicontinuousOn
  exact ⟨h.1, h.2.2.2⟩

/-- The characteristic function of the linear model: with `Γ` the sum of the purification slopes of
the members, a coalition treats all waste of the members with `β i < Γ` and no other waste. The
value is not additive in the coalition. -/
theorem claim_5_5_5_linear_values (r β γ : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (S : Finset ι) :
    charFn some (wasteReturn r (fun i u => β i * u) (fun i z => γ i * z) w) (wasteSet w) S =
      ∑ i ∈ S, r i - (∑ i ∈ S, γ i) * ∑ i, w i +
        ∑ i ∈ S, w i * max 0 (∑ k ∈ S, γ k - β i) := by
  have h2 : ∀ x ∈ coalitionSet some (wasteSet w) S,
      wasteReturn r (fun i u => β i * u) (fun i z => γ i * z) w x S =
        ∑ i ∈ S, r i - (∑ i ∈ S, γ i) * ∑ i, w i +
          ∑ i ∈ S, x i * (∑ k ∈ S, γ k - β i) := fun x hx => by
    rw [wasteReturn_eq (fun _ => mul_zero _) (coalitionSet_some_apply hx), ← Finset.sum_mul]
    have : ∑ i ∈ S, x i * (∑ k ∈ S, γ k - β i) =
        (∑ i ∈ S, x i) * ∑ k ∈ S, γ k - ∑ i ∈ S, β i * x i := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    ring
  let z : ι → ℝ := fun i => if i ∈ S ∧ 0 < ∑ k ∈ S, γ k - β i then w i else 0
  have hz : z ∈ coalitionSet some (wasteSet w) S := by
    refine ⟨fun i _ => ?_, fun i k hk hi => ?_⟩
    · simp only [z]
      split_ifs
      · exact ⟨hw i, le_rfl⟩
      · exact ⟨le_rfl, hw i⟩
    · obtain rfl : i = k := Option.some.inj hk
      simp [z, hi]
  have h3 : ∑ i ∈ S, z i * (∑ k ∈ S, γ k - β i) =
      ∑ i ∈ S, w i * max 0 (∑ k ∈ S, γ k - β i) := Finset.sum_congr rfl fun i hi => by
    by_cases h : 0 < ∑ k ∈ S, γ k - β i
    · rw [max_eq_right h.le]
      simp only [z, hi, h, and_self, ↓reduceIte]
    · rw [max_eq_left (not_lt.1 h)]
      simp only [z, h, and_false, ↓reduceIte, zero_mul, mul_zero]
  rw [charFn_eq_of_optimal (x := z) ⟨hz, fun y hy => ?_⟩, h2 z hz, h3]
  simp only
  rw [h2 z hz, h3, h2 y hy]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  have h5 := hy.1 i trivial
  calc y i * (∑ k ∈ S, γ k - β i) ≤ y i * max 0 (∑ k ∈ S, γ k - β i) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) h5.1
    _ ≤ _ := mul_le_mul_of_nonneg_right h5.2 (le_max_left _ _)

/-- An instance with a parameter `t ≥ 0` in which each condition is used: net returns `t`, treatment
costs `(1 - t) u`, and purification costs `z + t (z - W)` with `W` the total waste. All games are
convex and the Shapley value increases with `t`. -/
theorem wasteInstance_statics (hw : ∀ i, 0 ≤ w i) :
    (∀ t : NNReal, IsConvexGame (charFn some (wasteReturn (fun _ : ι => (t : ℝ))
      (fun _ u => (1 - t) * u) (fun _ z => z + t * (z - ∑ k, w k)) w) (wasteSet w))) ∧
      Monotone fun t : NNReal => shapley (charFn some (wasteReturn (fun _ : ι => (t : ℝ))
        (fun _ u => (1 - t) * u) (fun _ z => z + t * (z - ∑ k, w k)) w) (wasteSet w)) := by
  have h : ∀ t : NNReal, IsWasteModel (fun _ : ι => (t : ℝ))
      (fun _ u => (1 - t) * u) (fun _ z => z + t * (z - ∑ k, w k)) w := fun t =>
    ⟨hw, fun _ => mul_zero _, fun S => by
      refine (isCompact_univ_pi fun i : ι => isCompact_Icc).bddAbove_image ?_
      unfold wasteReturn
      fun_prop⟩
  have hm : ∀ (t : NNReal) (_ : ι), MonotoneOn (fun z : ℝ => z + t * (z - ∑ k, w k))
      (Set.Icc 0 (∑ k, w k)) := fun t _ z _ z' _ hz =>
    add_le_add hz (mul_le_mul_of_nonneg_left (sub_le_sub_right hz _) t.2)
  have hc : ∀ (t : NNReal) (_ : ι), ConcaveOn ℝ (Set.Icc 0 (∑ k, w k))
      (fun z : ℝ => z + t * (z - ∑ k, w k)) := fun t _ =>
    ⟨convex_Icc _ _, fun x _ y _ a b _ _ hab => le_of_eq (by
      simp only [smul_eq_mul]; linear_combination (-(t : ℝ) * ∑ k, w k) * hab)⟩
  refine ⟨fun t => theorem_5_4_1 (claim_5_5_5_complementarity (h t) (hm t) (hc t)),
    (claim_5_5_5_parameter_statics h hm hc (fun i s t hst => hst) (fun i s t u v hst huv _ _ _ _ =>
      ?_) (fun i z hz s t hst => ?_) (fun i s t z z' hst hz _ _ _ _ => ?_) _ rfl).2.2.2⟩ <;>
    have hst' : (s : ℝ) ≤ t := hst
  · nlinarith
  · have := mul_le_mul_of_nonneg_right hst' (sub_nonneg.2 hz.2)
    simp only
    linarith
  · nlinarith

end Topkis.ActivityGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Games that are not activity optimization games with complementarity

Topkis, *Supermodularity and Complementarity*, Section 5.6, introduction (p. 258).

The book says that the games of Section 5.6 do not satisfy the formal conditions of an activity
optimization game with complementarity. In such a game (p. 245) the characteristic function is
`f(S) = sup {g(x, S) : x ∈ X(S)}`, where the pairs `(x, S)` with `x ∈ X(S)` are a sublattice and
`g` is supermodular on it. This module needs no further property of that class of games:

* `design_convex_of_supremum`: each function of this form with `f ∅ = 0` is a convex game.
* `claim_5_6_no_activity_form`: a function that is not supermodular has no such form, for any
  lattice of activity vectors. The two examples of the section use it.
-/

namespace Topkis.ActivityGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ConvexGames

variable {ι : Type*}

variable {α : Type*} [Lattice α] [DecidableEq ι] (f : Finset ι → ℝ) (g : α × Finset ι → ℝ)
  (D : Set (α × Finset ι)) in
/-- `f` is the optimal value of a problem **with complementarity** over activity vectors in the
lattice `α`: the set `D` of the feasible pairs `(x, S)` is a sublattice, `g` is supermodular on `D`,
each coalition has a feasible vector, and `f S` is the supremum of `g (x, S)`. The activity
optimization games with complementarity of Topkis, p. 245, have this form. -/
structure HasComplementaryForm : Prop where
  sublattice : IsSublattice D
  supermodular : SupermodularOn g D
  feasible : ∀ S, ∃ x, (x, S) ∈ D
  value : ∀ S, IsLUB ((fun x => g (x, S)) '' sectionAt D S) (f S)

/-- A game whose coalitions solve a problem with complementarity is a convex game (the argument of
Theorem 5.4.1, Topkis, p. 246). -/
theorem design_convex_of_supremum {α : Type*} [Lattice α] [DecidableEq ι] {f : Finset ι → ℝ}
    {g : α × Finset ι → ℝ} {D : Set (α × Finset ι)} (h : HasComplementaryForm f g D)
    (h0 : f ∅ = 0) : IsConvexGame f where
  empty := h0
  supermodular := by
    have h1 := theorem_2_7_6_isLUB h.sublattice h.supermodular fun t _ => h.value t
    refine h1.mono fun S _ => ?_
    obtain ⟨x, hx⟩ := h.feasible S
    exact ⟨(x, S), hx, rfl⟩

/-- **Topkis, p. 258**: a game that is not convex is not an activity optimization game with
complementarity, whatever the lattice of activity vectors, the feasible sets and the return
function. -/
theorem claim_5_6_no_activity_form {α : Type*} [Lattice α] [DecidableEq ι] {f : Finset ι → ℝ}
    (h0 : f ∅ = 0) (hf : ¬ SupermodularOn f Set.univ) (g : α × Finset ι → ℝ)
    (D : Set (α × Finset ι)) : ¬ HasComplementaryForm f g D :=
  fun h => hf (design_convex_of_supremum h h0).supermodular

/-- An instance of `HasComplementaryForm`: each of two players has one activity with levels in
`[0, 1]`, and the return is the product of the two levels. The value is `1` for both players
together and `0` otherwise. -/
theorem hasComplementaryForm_instance :
    HasComplementaryForm (ι := Fin 2) (fun S => if S = Finset.univ then 1 else 0)
      (fun p : (Fin 2 → ℝ) × Finset (Fin 2) => p.1 0 * p.1 1)
      {p | ∀ i, 0 ≤ p.1 i ∧ p.1 i ≤ 1 ∧ (i ∉ p.2 → p.1 i = 0)} where
  sublattice := by
    constructor
    · intro p hp q hq i
      refine ⟨le_sup_of_le_left (hp i).1, sup_le (hp i).2.1 (hq i).2.1, fun hi => ?_⟩
      have h1 : i ∉ p.2 ∪ q.2 := hi
      rw [Finset.mem_union, not_or] at h1
      change p.1 i ⊔ q.1 i = 0
      rw [(hp i).2.2 h1.1, (hq i).2.2 h1.2, sup_idem]
    · intro p hp q hq i
      refine ⟨le_inf (hp i).1 (hq i).1, inf_le_of_left_le (hp i).2.1, fun hi => ?_⟩
      have h1 : i ∉ p.2 ∩ q.2 := hi
      rw [Finset.mem_inter, not_and_or] at h1
      change p.1 i ⊓ q.1 i = 0
      rcases h1 with h1 | h1
      · rw [(hp i).2.2 h1, inf_eq_left.2 (hq i).1]
      · rw [(hq i).2.2 h1, inf_eq_right.2 (hp i).1]
  supermodular := by
    intro p hp q hq
    change p.1 0 * p.1 1 + q.1 0 * q.1 1 ≤
      (p.1 0 ⊔ q.1 0) * (p.1 1 ⊔ q.1 1) + (p.1 0 ⊓ q.1 0) * (p.1 1 ⊓ q.1 1)
    rcases le_total (p.1 0) (q.1 0) with h1 | h1 <;>
      rcases le_total (p.1 1) (q.1 1) with h2 | h2 <;>
      simp only [h1, h2, sup_of_le_left, sup_of_le_right, inf_of_le_left, inf_of_le_right] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  feasible S := ⟨0, fun i => ⟨le_rfl, zero_le_one, fun _ => rfl⟩⟩
  value S := by
    by_cases hS : S = Finset.univ
    · simp only [hS, ↓reduceIte]
      refine IsGreatest.isLUB ⟨⟨1, fun i => ⟨zero_le_one, le_rfl, fun hi => ?_⟩, by simp⟩, ?_⟩
      · exact absurd (Finset.mem_univ i) hi
      · rintro _ ⟨x, hx, rfl⟩
        change x 0 * x 1 ≤ 1
        nlinarith [(hx 0).1, (hx 0).2.1, (hx 1).1, (hx 1).2.1]
    · simp only [hS, ↓reduceIte]
      refine IsGreatest.isLUB ⟨⟨0, fun i => ⟨le_rfl, zero_le_one, fun _ => rfl⟩, by simp⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have h1 : ∃ i, i ∉ S := by
        by_contra h
        push Not at h
        exact hS (Finset.eq_univ_iff_forall.2 h)
      obtain ⟨i, hi⟩ := h1
      have h2 := (hx i).2.2 hi
      change x 0 * x 1 ≤ 0
      fin_cases i
      · simp_all
      · simp_all

end Topkis.ActivityGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The network design game

Topkis, *Supermodularity and Complementarity*, Section 5.6.1 (pp. 258-261).

`V` is the set of nodes and `E` the finite set of directed edges; edge `j` goes from `tail j` to
`head j`. Player `i` ships `demand i` units of commodity `i` from `origin i` to `dest i` and
receives `ret i`. Installing `x` units of capacity on edge `j` costs `cost j x`.

A path is the list of its edges (`IsRoute`), and `D.paths i` is the book's `P_i`: the paths for
commodity `i` that visit no node twice. The book's `Q_j` is the set of the paths `p` with `j ∈ p`.

* `minCost D P S`: the book's `C(S)`, for paths restricted to the sets `P i`. The game of p. 259 has
  `P = D.paths`, and the extension of p. 261 has any nonempty subsets `P i` of `D.paths i`.
* `claim_5_6_design_attained`: the minimum is attained.
* `claim_5_6_design_cooperative`: the game is a cooperative game, that is, superadditive.
* `claim_5_6_design_marginal_cost`: the marginal cost of capacity decreases.
* `claim_5_6_design_single_path`: with a single path for each player the game is convex.
-/

namespace Topkis.ActivityGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ConvexGames

variable {ι V E : Type*}

variable (ι V E) in
/-- The data of the **network design game** (Topkis, p. 259). -/
structure NetworkDesign where
  tail : E → V
  head : E → V
  origin : ι → V
  dest : ι → V
  demand : ι → ℝ
  ret : ι → ℝ
  cost : E → ℝ → ℝ

/-- The edges in the list `l`, in this order, lead from node `s` to node `t`. -/
def IsRoute (tail head : E → V) : V → List E → V → Prop
  | s, [], t => s = t
  | s, e :: l, t => tail e = s ∧ IsRoute tail head (head e) l t

/-- The set `P_i` of the paths for commodity `i` (Topkis, p. 259): the routes from its origin to its
destination without repeated nodes. -/
def NetworkDesign.paths (D : NetworkDesign ι V E) (i : ι) : Set (List E) :=
  {l | IsRoute D.tail D.head (D.origin i) l (D.dest i) ∧ (D.origin i :: l.map D.head).Nodup}

/-- The assumptions of the network design game (Topkis, p. 259): positive shipments, capacity costs
that are concave and increasing on `[0, ∞)` with value `0` at `0`, and a path for each player. -/
structure IsNetworkDesign (D : NetworkDesign ι V E) : Prop where
  demand_pos : ∀ i, 0 < D.demand i
  cost_concave : ∀ j, ConcaveOn ℝ (Set.Ici 0) (D.cost j)
  cost_mono : ∀ j, MonotoneOn (D.cost j) (Set.Ici 0)
  cost_zero : ∀ j, D.cost j 0 = 0
  paths_nonempty : ∀ i, (D.paths i).Nonempty

variable [DecidableEq E]

/-- The units shipped on edge `j` when each player `i` in `S` uses the path `p i`. -/
def edgeLoad (D : NetworkDesign ι V E) (S : Finset ι) (p : ι → List E) (j : E) : ℝ :=
  ∑ i ∈ S with j ∈ p i, D.demand i

variable [Fintype E]

/-- The cost of the capacities when each player `i` in `S` uses the path `p i` (Topkis, p. 259). -/
def pathCost (D : NetworkDesign ι V E) (S : Finset ι) (p : ι → List E) : ℝ :=
  ∑ j, D.cost j (edgeLoad D S p j)

/-- The choices of paths for the players in `S` from the sets `P i`. -/
def pathChoices (P : ι → Set (List E)) (S : Finset ι) : Set (ι → List E) :=
  {p | ∀ i ∈ S, p i ∈ P i}

/-- The minimum cost `C(S)` of coalition `S` with paths from the sets `P i` (Topkis, pp. 259, 261);
it is a minimum by `claim_5_6_design_attained`. -/
noncomputable def minCost (D : NetworkDesign ι V E) (P : ι → Set (List E)) (S : Finset ι) : ℝ :=
  sInf (pathCost D S '' pathChoices P S)

/-- The characteristic function `f(S) = ∑_{i ∈ S} r_i - C(S)` (Topkis, pp. 259, 261). -/
noncomputable def designGame (D : NetworkDesign ι V E) (P : ι → Set (List E)) (S : Finset ι) : ℝ :=
  ∑ i ∈ S, D.ret i - minCost D P S

variable {D : NetworkDesign ι V E} {P : ι → Set (List E)}

omit [DecidableEq E] [Fintype E] in
/-- A network with finitely many edges has finitely many paths for each commodity. -/
theorem design_paths_finite [Finite E] (D : NetworkDesign ι V E) (i : ι) : (D.paths i).Finite := by
  classical
  have := Fintype.ofFinite E
  have h : {l : List E | l.Nodup}.Finite :=
    Set.finite_coe_iff.1 (inferInstanceAs (Finite {l : List E // l.Nodup}))
  exact h.subset fun l hl => (List.nodup_cons.1 hl.2).2.of_map _

omit [DecidableEq E] [Fintype E] in
/-- The path cost depends only on the paths of the players in the coalition. -/
theorem edgeLoad_congr [DecidableEq E] {S : Finset ι} {p q : ι → List E} (h : ∀ i ∈ S, p i = q i)
    (j : E) : edgeLoad D S p j = edgeLoad D S q j := by
  unfold edgeLoad
  congr 1
  exact Finset.filter_congr fun i hi => by rw [h i hi]

/-- The path cost depends only on the paths of the players in the coalition. -/
theorem pathCost_congr {S : Finset ι} {p q : ι → List E} (h : ∀ i ∈ S, p i = q i) :
    pathCost D S p = pathCost D S q :=
  Finset.sum_congr rfl fun j _ => by rw [edgeLoad_congr h]

/-- **Topkis, pp. 259, 261**: the minimum in the definition of `C(S)` is attained, for any nonempty
sets of paths. -/
theorem claim_5_6_design_attained [Finite ι] (hP : ∀ i, P i ⊆ D.paths i)
    (hne : ∀ i, (P i).Nonempty) (S : Finset ι) :
    IsLeast (pathCost D S '' pathChoices P S) (minCost D P S) := by
  classical
  have hfin : (pathCost D S '' pathChoices P S).Finite := by
    have h1 : (Set.univ.pi P).Finite :=
      Set.Finite.pi fun i => (design_paths_finite D i).subset (hP i)
    refine (h1.image (pathCost D S)).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    choose q hq using hne
    refine ⟨fun i => if i ∈ S then p i else q i, fun i _ => ?_, pathCost_congr fun i hi => ?_⟩
    · by_cases hi : i ∈ S
      · simpa only [hi, ↓reduceIte] using hp i hi
      · simpa only [hi, ↓reduceIte] using hq i
    · simp only [hi, ↓reduceIte]
  choose q hq using hne
  have h2 : (pathCost D S '' pathChoices P S).Nonempty := ⟨_, q, fun i _ => hq i, rfl⟩
  exact ⟨h2.csInf_mem hfin, fun _ hx => csInf_le hfin.bddBelow hx⟩

/-! ### Concave costs -/

/-- A concave function on `[0, ∞)` has decreasing increments. -/
theorem design_concave_increment {c : ℝ → ℝ} (hc : ConcaveOn ℝ (Set.Ici 0) c) {a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) : c a + c (a + b + d) ≤ c (a + b) + c (a + d) := by
  rcases (add_nonneg hb hd).eq_or_lt with h | h
  · have h1 : b = 0 := by linarith
    have h2 : d = 0 := by linarith
    simp [h1, h2]
  · have hs : a + b + d ∈ Set.Ici (0 : ℝ) := by
      simp only [Set.mem_Ici]
      linarith
    have h3 := hc.2 (show a ∈ Set.Ici (0 : ℝ) from ha) hs (div_nonneg hd h.le) (div_nonneg hb h.le)
      (by rw [← add_div, add_comm d b, div_self h.ne'])
    have h4 := hc.2 (show a ∈ Set.Ici (0 : ℝ) from ha) hs (div_nonneg hb h.le) (div_nonneg hd h.le)
      (by rw [← add_div, div_self h.ne'])
    have e1 : (d / (b + d)) • a + (b / (b + d)) • (a + b + d) = a + b := by
      simp only [smul_eq_mul]
      field_simp
      ring
    have e2 : (b / (b + d)) • a + (d / (b + d)) • (a + b + d) = a + d := by
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [e1] at h3
    rw [e2] at h4
    simp only [smul_eq_mul] at h3 h4
    have e3 : d / (b + d) = 1 - b / (b + d) := by
      field_simp
      ring
    rw [e3] at h3 h4
    linarith

omit [DecidableEq E] [Fintype E] in
/-- **Topkis, p. 259**: the marginal cost of capacity on each edge decreases, a kind of increasing
returns to scale. -/
theorem claim_5_6_design_marginal_cost (hD : IsNetworkDesign D) (j : E) {x y d : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hd : 0 ≤ d) :
    D.cost j (y + d) - D.cost j y ≤ D.cost j (x + d) - D.cost j x := by
  have h := design_concave_increment (hD.cost_concave j) hx (sub_nonneg.2 hxy) hd
  rw [add_sub_cancel] at h
  linarith

/-- For a concave function `c` and weights `w ≥ 0` the function `S ↦ c (∑_{i ∈ S} w i)` is
submodular. -/
theorem design_concave_submodular [DecidableEq ι] {c : ℝ → ℝ} (hc : ConcaveOn ℝ (Set.Ici 0) c)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (S T : Finset ι) :
    c (∑ i ∈ S ∪ T, w i) + c (∑ i ∈ S ∩ T, w i) ≤ c (∑ i ∈ S, w i) + c (∑ i ∈ T, w i) := by
  have hn : ∀ R : Finset ι, 0 ≤ ∑ i ∈ R, w i := fun R => Finset.sum_nonneg fun i _ => hw i
  have h := design_concave_increment hc (hn (S ∩ T)) (hn (S \ T)) (hn (T \ S))
  have h1 : ∑ i ∈ S ∩ T, w i + ∑ i ∈ S \ T, w i = ∑ i ∈ S, w i :=
    Finset.sum_inter_add_sum_sdiff S T w
  have h2 : ∑ i ∈ S ∩ T, w i + ∑ i ∈ T \ S, w i = ∑ i ∈ T, w i := by
    rw [Finset.inter_comm]
    exact Finset.sum_inter_add_sum_sdiff T S w
  have h3 : ∑ i ∈ S ∪ T, w i = ∑ i ∈ S, w i + ∑ i ∈ T \ S, w i := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
  rw [h1, h2, ← h3] at h
  linarith

/-- With fixed paths the cost is submodular in the coalition. -/
theorem pathCost_submodular [DecidableEq ι] (hD : IsNetworkDesign D) (p : ι → List E)
    (S T : Finset ι) :
    pathCost D (S ∪ T) p + pathCost D (S ∩ T) p ≤ pathCost D S p + pathCost D T p := by
  unfold pathCost
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [edgeLoad, Finset.sum_filter]
  refine design_concave_submodular (hD.cost_concave j) (fun i => ?_) S T
  split_ifs
  exacts [(hD.demand_pos i).le, le_rfl]

/-- The empty coalition has cost `0` with any paths. -/
theorem pathCost_empty (hD : IsNetworkDesign D) (p : ι → List E) : pathCost D ∅ p = 0 := by
  simp [pathCost, edgeLoad, hD.cost_zero]

/-- The cost of the empty coalition is `0`. -/
theorem minCost_empty (hD : IsNetworkDesign D) : minCost D P ∅ = 0 := by
  have h : pathCost D ∅ '' pathChoices P ∅ = {0} := by
    ext x
    refine ⟨?_, fun hx => ⟨fun _ => [], by simp [pathChoices], ?_⟩⟩
    · rintro ⟨p, _, rfl⟩
      exact pathCost_empty hD p
    · rw [pathCost_empty hD]
      exact (Set.mem_singleton_iff.1 hx).symm
  rw [minCost, h, csInf_singleton]

/-- Two disjoint coalitions together need not pay more than separately. -/
theorem minCost_union_le [Finite ι] [DecidableEq ι] (hD : IsNetworkDesign D)
    (hP : ∀ i, P i ⊆ D.paths i) (hne : ∀ i, (P i).Nonempty) {S T : Finset ι} (hST : Disjoint S T) :
    minCost D P (S ∪ T) ≤ minCost D P S + minCost D P T := by
  obtain ⟨p, hp, hpS⟩ := (claim_5_6_design_attained hP hne S).1
  obtain ⟨q, hq, hqT⟩ := (claim_5_6_design_attained hP hne T).1
  let u : ι → List E := fun i => if i ∈ S then p i else q i
  have h1 : ∀ i ∈ S, u i = p i := fun i hi => by simp only [u, hi, ↓reduceIte]
  have h2 : ∀ i ∈ T, u i = q i := fun i hi => by
    have hi' : i ∉ S := fun h => Finset.disjoint_left.1 hST h hi
    simp only [u, hi', ↓reduceIte]
  have h3 : u ∈ pathChoices P (S ∪ T) := fun i hi => by
    rcases Finset.mem_union.1 hi with hi | hi
    · rw [h1 i hi]
      exact hp i hi
    · rw [h2 i hi]
      exact hq i hi
  have h4 := (claim_5_6_design_attained (D := D) hP hne (S ∪ T)).2 ⟨u, h3, rfl⟩
  have h5 := pathCost_submodular hD u S T
  rw [Finset.disjoint_iff_inter_eq_empty.1 hST, pathCost_empty hD, pathCost_congr h1,
    pathCost_congr h2, hpS, hqT] at h5
  linarith

/-- **Topkis, pp. 259, 261**: the network design game is a cooperative game: `f ∅ = 0` and `f` is
superadditive. The sets of paths may be restricted. -/
theorem claim_5_6_design_cooperative [Finite ι] [DecidableEq ι] (hD : IsNetworkDesign D)
    (hP : ∀ i, P i ⊆ D.paths i) (hne : ∀ i, (P i).Nonempty) :
    IsCooperativeGame (designGame D P) where
  empty := by simp [designGame, minCost_empty hD]
  superadditive S T hST := by
    have h := minCost_union_le hD hP hne hST
    simp only [designGame, Finset.sum_union hST]
    linarith

/-- With a single path for each player the minimum cost is the cost of these paths (Topkis,
p. 261). -/
theorem minCost_single (D : NetworkDesign ι V E) (p : ι → List E) (S : Finset ι) :
    minCost D (fun i => {p i}) S = pathCost D S p := by
  have h : pathCost D S '' pathChoices (fun i => {p i}) S = {pathCost D S p} := by
    ext x
    refine ⟨?_, fun hx => ⟨p, fun i _ => rfl, (Set.mem_singleton_iff.1 hx).symm⟩⟩
    rintro ⟨q, hq, rfl⟩
    exact pathCost_congr hq
  rw [minCost, h, csInf_singleton]

/-- The characteristic function with a single path for each player (Topkis, p. 261). -/
theorem claim_5_6_design_single_formula (D : NetworkDesign ι V E) (p : ι → List E)
    (S : Finset ι) : designGame D (fun i => {p i}) S =
      ∑ i ∈ S, D.ret i - ∑ j, D.cost j (∑ i ∈ S with j ∈ p i, D.demand i) := by
  rw [designGame, minCost_single]
  rfl

/-- **Topkis, p. 261**: if the set of paths of each player consists of a single path, then the
network design game is a convex game. -/
theorem claim_5_6_design_single_path [DecidableEq ι] (hD : IsNetworkDesign D) (p : ι → List E) :
    IsConvexGame (designGame D fun i => {p i}) where
  empty := by simp [designGame, minCost_empty hD]
  supermodular := by
    intro S _ T _
    have h := pathCost_submodular hD p S T
    have h1 : ∑ i ∈ S ∪ T, D.ret i + ∑ i ∈ S ∩ T, D.ret i = ∑ i ∈ S, D.ret i + ∑ i ∈ T, D.ret i :=
      Finset.sum_union_inter
    simp only [designGame, minCost_single, Finset.sup_eq_union, Finset.inf_eq_inter]
    linarith

end Topkis.ActivityGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The network design game: capacities, flows and paths

Topkis, *Supermodularity and Complementarity*, Section 5.6.1 (p. 259).

A coalition builds capacities so that all shipments of its members can be sent at the same time.
The book argues that this multicommodity flow problem has an optimal solution that is an extreme
point flow, so that each player ships all units on one path. This module proves it.

* `IsShipment D i y`: the flow `y` ships the units of player `i` from its origin to its destination.
* `Accommodates D S x`: the capacities `x` allow the shipments of all members of `S` at once.
* `claim_5_6_design_problem`: the minimum cost of such capacities is `C(S)`, and it is attained.
* `claim_5_6_design_extreme`: the extreme points of the set of the multicommodity flows are the
  flows with a single path for each player.
* `claim_5_6_design_extreme_optimal`: some optimal flow is an extreme point.
-/

namespace Topkis.ActivityGames

variable {ι V E : Type*}

/-! ### Routes -/

/-- A simple route contains a simple route from each of its nodes. -/
theorem route_suffix {tail head : E → V} {t s : V} (p : List E) : ∀ {a : V},
    IsRoute tail head a p t → (a :: p.map head).Nodup → s ∈ a :: p.map head →
      ∃ q, q ⊆ p ∧ IsRoute tail head s q t ∧ (s :: q.map head).Nodup := by
  induction p with
  | nil =>
    intro a h1 h2 h3
    have h4 : s = a := by simpa using h3
    subst h4
    exact ⟨[], List.Subset.refl _, h1, h2⟩
  | cons e p ih =>
    intro a h1 h2 h3
    rcases List.mem_cons.1 h3 with h4 | h4
    · subst h4
      exact ⟨e :: p, List.Subset.refl _, h1, h2⟩
    · obtain ⟨q, hq, hr⟩ := ih h1.2 (List.nodup_cons.1 h2).2 h4
      exact ⟨q, fun x hx => List.mem_cons_of_mem _ (hq hx), hr⟩

/-- Each route contains a simple route with the same ends. -/
theorem route_simple {tail head : E → V} {t : V} (l : List E) : ∀ {s : V},
    IsRoute tail head s l t →
      ∃ p, p ⊆ l ∧ IsRoute tail head s p t ∧ (s :: p.map head).Nodup := by
  induction l with
  | nil => exact fun h => ⟨[], List.Subset.refl _, h, by simp⟩
  | cons e l ih =>
    intro s h
    obtain ⟨p, hp, hr, hn⟩ := ih h.2
    by_cases hs : s ∈ head e :: p.map head
    · obtain ⟨q, hq, hq'⟩ := route_suffix p hr hn hs
      exact ⟨q, fun x hx => List.mem_cons_of_mem _ (hp (hq hx)), hq'⟩
    · refine ⟨e :: p, fun x hx => ?_, ⟨h.1, hr⟩, List.nodup_cons.2 ⟨hs, hn⟩⟩
      rcases List.mem_cons.1 hx with hx | hx
      · exact hx ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hp hx)

/-- A route may be extended by an edge at its end. -/
theorem route_concat {tail head : E → V} (e : E) (l : List E) : ∀ {s : V},
    IsRoute tail head s l (tail e) → IsRoute tail head s (l ++ [e]) (head e) := by
  induction l with
  | nil => exact fun h => ⟨Eq.symm h, rfl⟩
  | cons f l ih => exact fun h => ⟨h.1, ih h.2⟩

/-- In a simple route the first edge does not appear again. -/
theorem route_head_notMem {head : E → V} {s : V} {e : E} {l : List E}
    (h : (s :: (e :: l).map head).Nodup) : e ∉ l := fun he => by
  have h1 := (List.nodup_cons.1 h).2
  exact (List.nodup_cons.1 h1).1 (List.mem_map_of_mem he)

/-! ### Net outflow -/

variable [Fintype E] [DecidableEq V]

/-- The net outflow of `y` at node `v`: the units on edges out of `v` less the units on edges into
`v`. -/
def netOut (tail head : E → V) (y : E → ℝ) (v : V) : ℝ :=
  ∑ j, ((if tail j = v then y j else 0) - if head j = v then y j else 0)

theorem netOut_add (tail head : E → V) (y z : E → ℝ) (v : V) :
    netOut tail head (y + z) v = netOut tail head y v + netOut tail head z v := by
  unfold netOut
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]
  split_ifs <;> ring

theorem netOut_smul (tail head : E → V) (a : ℝ) (y : E → ℝ) (v : V) :
    netOut tail head (a • y) v = a * netOut tail head y v := by
  unfold netOut
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem netOut_sub (tail head : E → V) (y z : E → ℝ) (v : V) :
    netOut tail head (y - z) v = netOut tail head y v - netOut tail head z v := by
  have h := netOut_add tail head (y - z) z v
  rw [sub_add_cancel] at h
  linarith

variable [DecidableEq E]

/-- The vector with entry `1` for the edges of the path `l` and `0` for the others. -/
def pathVector (l : List E) (j : E) : ℝ := if j ∈ l then 1 else 0

omit [Fintype E] in
theorem pathVector_nonneg (l : List E) (j : E) : 0 ≤ pathVector l j := by
  unfold pathVector
  split_ifs
  exacts [zero_le_one, le_rfl]

theorem netOut_single (tail head : E → V) (e : E) (v : V) :
    netOut tail head (Pi.single e 1) v =
      (if tail e = v then 1 else 0) - if head e = v then 1 else 0 := by
  unfold netOut
  rw [Finset.sum_eq_single e]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · exact fun h => absurd (Finset.mem_univ e) h

/-- One unit on a simple route leaves the first node and arrives at the last one. -/
theorem netOut_pathVector {tail head : E → V} {t : V} (l : List E) : ∀ {s : V},
    IsRoute tail head s l t → (s :: l.map head).Nodup → ∀ v,
      netOut tail head (pathVector l) v = (if s = v then 1 else 0) - if t = v then 1 else 0 := by
  induction l with
  | nil =>
    intro s h _ v
    have h1 : s = t := h
    subst h1
    simp [netOut, pathVector]
  | cons e l ih =>
    intro s h hn v
    have h1 : pathVector (e :: l) = Pi.single e 1 + pathVector l := by
      funext j
      have he := route_head_notMem hn
      by_cases hj : j = e
      · subst hj
        simp [pathVector, he]
      · simp [pathVector, hj]
    rw [h1, netOut_add, netOut_single, ih h.2 (List.nodup_cons.1 hn).2, h.1]
    ring

omit [DecidableEq E] in
/-- A circulation that vanishes outside a simple route is zero. -/
theorem circulation_eq_zero {tail head : E → V} {t : V} (l : List E) : ∀ {s : V} {d : E → ℝ},
    IsRoute tail head s l t → (s :: l.map head).Nodup → (∀ j, j ∉ l → d j = 0) →
      (∀ v, netOut tail head d v = 0) → d = 0 := by
  induction l with
  | nil => exact fun _ _ h _ => funext fun j => h j (by simp)
  | cons e l ih =>
    intro s d h hn hd hv
    have hs : ∀ (l' : List E) (a : V), IsRoute tail head a l' t → s ∉ a :: l'.map head →
        ∀ j ∈ l', tail j ≠ s := by
      intro l'
      induction l' with
      | nil => exact fun _ _ _ j hj => absurd hj (by simp)
      | cons f l' ih' =>
        intro a hr ha j hj
        rcases List.mem_cons.1 hj with hj | hj
        · rw [hj, hr.1]
          exact fun h' => ha (h' ▸ List.mem_cons_self)
        · exact ih' (head f) hr.2 (fun h' => ha (List.mem_cons_of_mem _ h')) j hj
    have hn' := List.nodup_cons.1 hn
    have h1 : d e = 0 := by
      have h2 := hv s
      unfold netOut at h2
      rw [Finset.sum_eq_single e] at h2
      · have h3 : head e ≠ s := fun h' => hn'.1 (h' ▸ List.mem_cons_self)
        simpa [h.1, h3] using h2
      · intro j _ hj
        by_cases hjl : j ∈ l
        · have h3 : head j ≠ s := fun h' =>
            hn'.1 (h' ▸ List.mem_map_of_mem (List.mem_cons_of_mem _ hjl))
          simp [hs l (head e) h.2 hn'.1 j hjl, h3]
        · have h3 : j ∉ e :: l := by simp [hj, hjl]
          simp [hd j h3]
      · exact fun h' => absurd (Finset.mem_univ e) h'
    refine ih h.2 hn'.2 (fun j hj => ?_) hv
    by_cases hje : j = e
    · rw [hje, h1]
    · exact hd j (by simp [hje, hj])

/-! ### Decomposition of a flow -/

omit [DecidableEq E] in
/-- A flow of a positive amount from `s` to `t` uses only edges with positive flow on some simple
route from `s` to `t`. -/
theorem flow_support_route [Finite V] {tail head : E → V} {s t : V} {y : E → ℝ} {a : ℝ}
    (hy : ∀ j, 0 ≤ y j) (ha : 0 < a)
    (hn : ∀ v, netOut tail head y v = a * ((if s = v then 1 else 0) - if t = v then 1 else 0)) :
    ∃ p, IsRoute tail head s p t ∧ (s :: p.map head).Nodup ∧ ∀ j ∈ p, 0 < y j := by
  classical
  have := Fintype.ofFinite V
  let R : Finset V :=
    Finset.univ.filter fun v => ∃ l, IsRoute tail head s l v ∧ ∀ j ∈ l, 0 < y j
  have hR : ∀ v, v ∈ R ↔ ∃ l, IsRoute tail head s l v ∧ ∀ j ∈ l, 0 < y j := fun v => by simp [R]
  by_cases ht : t ∈ R
  · obtain ⟨l, hl, hpos⟩ := (hR t).1 ht
    obtain ⟨p, hp, hr, hd⟩ := route_simple l hl
    exact ⟨p, hr, hd, fun j hj => hpos j (hp hj)⟩
  · exfalso
    have hs : s ∈ R := (hR s).2 ⟨[], rfl, by simp⟩
    have h1 : ∑ v ∈ R, netOut tail head y v = a := by
      simp only [hn]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
      simp [hs, ht]
    have h2 : ∑ v ∈ R, netOut tail head y v ≤ 0 := by
      unfold netOut
      rw [Finset.sum_comm]
      refine Finset.sum_nonpos fun j _ => ?_
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
      by_cases h3 : tail j ∈ R
      · rcases (hy j).eq_or_lt with h4 | h4
        · simp [← h4]
        · obtain ⟨l, hl, hpos⟩ := (hR _).1 h3
          have h5 : head j ∈ R := (hR _).2 ⟨l ++ [j], route_concat j l hl, fun i hi => by
            rcases List.mem_append.1 hi with hi | hi
            · exact hpos i hi
            · rw [List.mem_singleton.1 hi]
              exact h4⟩
          simp [h3, h5]
      · simp only [h3, ↓reduceIte, zero_sub, neg_nonpos]
        split_ifs
        exacts [hy j, le_rfl]
    linarith

/-- **Decomposition**: a flow of the amount `a > 0` from `s` to `t` is at least `a` times a convex
combination of the vectors of the simple routes from `s` to `t`. -/
theorem flow_decomposition [Finite V] {tail head : E → V} {s t : V} (n : ℕ) :
    ∀ {y : E → ℝ} {a : ℝ}, (∀ j, 0 ≤ y j) → 0 < a →
    (∀ v, netOut tail head y v = a * ((if s = v then 1 else 0) - if t = v then 1 else 0)) →
    (Finset.univ.filter fun j => 0 < y j).card ≤ n →
    ∃ z ∈ convexHull ℝ (pathVector '' {l | IsRoute tail head s l t ∧ (s :: l.map head).Nodup}),
      ∀ j, a * z j ≤ y j := by
  induction n with
  | zero =>
    intro y a hy ha hv hc
    obtain ⟨p, hr, hd, hp⟩ := flow_support_route hy ha hv
    refine ⟨pathVector p, subset_convexHull _ _ ⟨p, ⟨hr, hd⟩, rfl⟩, fun j => ?_⟩
    have h1 : j ∉ p := fun hj => by
      have h2 := Finset.card_eq_zero.1 (Nat.le_zero.1 hc)
      exact Finset.notMem_empty j (h2 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, hp j hj⟩)
    simpa [pathVector, h1] using hy j
  | succ n ih =>
    intro y a hy ha hv hc
    obtain ⟨p, hr, hd, hp⟩ := flow_support_route hy ha hv
    have hmem : pathVector p ∈ convexHull ℝ
        (pathVector '' {l | IsRoute tail head s l t ∧ (s :: l.map head).Nodup}) :=
      subset_convexHull _ _ ⟨p, ⟨hr, hd⟩, rfl⟩
    by_cases hall : ∀ j ∈ p, a ≤ y j
    · refine ⟨pathVector p, hmem, fun j => ?_⟩
      by_cases hj : j ∈ p
      · simpa [pathVector, hj] using hall j hj
      · simpa [pathVector, hj] using hy j
    · push Not at hall
      obtain ⟨j₁, hj₁, hlt⟩ := hall
      obtain ⟨k, hk, hmin⟩ := p.toFinset.exists_min_image y ⟨j₁, List.mem_toFinset.2 hj₁⟩
      have hk' := List.mem_toFinset.1 hk
      have hka : y k < a := (hmin j₁ (List.mem_toFinset.2 hj₁)).trans_lt hlt
      have hy' : ∀ j, 0 ≤ (y - y k • pathVector p) j := fun j => by
        by_cases hj : j ∈ p
        · simpa [pathVector, hj] using hmin j (List.mem_toFinset.2 hj)
        · simpa [pathVector, hj] using hy j
      have hv' : ∀ v, netOut tail head (y - y k • pathVector p) v =
          (a - y k) * ((if s = v then 1 else 0) - if t = v then 1 else 0) := fun v => by
        rw [netOut_sub, netOut_smul, hv, netOut_pathVector p hr hd]
        ring
      have hc' : (Finset.univ.filter fun j => 0 < (y - y k • pathVector p) j).card ≤ n := by
        refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hc)
        refine Finset.ssubset_iff_of_subset (fun j hj => ?_) |>.2 ⟨k, ?_, ?_⟩
        · have h1 := (Finset.mem_filter.1 hj).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ j, h1.trans_le ?_⟩
          have h2 := mul_nonneg (hy k) (pathVector_nonneg p j)
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          linarith
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ k, hp k hk'⟩
        · simp [pathVector, hk']
      obtain ⟨z, hz, hle⟩ := ih hy' (sub_pos.2 hka) hv' hc'
      refine ⟨(y k / a) • pathVector p + ((a - y k) / a) • z,
        convex_convexHull ℝ _ hmem hz (div_nonneg (hy k) ha.le)
          (div_nonneg (sub_pos.2 hka).le ha.le) ?_, fun j => ?_⟩
      · rw [← add_div, add_sub_cancel, div_self ha.ne']
      · have h1 := hle j
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
        have h2 : a * (y k / a * pathVector p j + (a - y k) / a * z j) =
            y k * pathVector p j + (a - y k) * z j := by
          field_simp
        rw [h2]
        linarith

/-! ### Shipments -/

/-- The flow `y` **ships the commodity of player `i`** (Topkis, p. 259): it is nonnegative,
`demand i` units leave the origin and arrive at the destination, and inflow equals outflow at other
nodes. -/
structure IsShipment (D : NetworkDesign ι V E) (i : ι) (y : E → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ y j
  balance : ∀ v, netOut D.tail D.head y v =
    D.demand i * ((if D.origin i = v then 1 else 0) - if D.dest i = v then 1 else 0)

/-- The capacities `x` **accommodate** coalition `S` (Topkis, p. 259): all shipments of the members
are possible at the same time. -/
def Accommodates (D : NetworkDesign ι V E) (S : Finset ι) (x : E → ℝ) : Prop :=
  ∃ y : ι → E → ℝ, (∀ i ∈ S, IsShipment D i (y i)) ∧ ∀ j, ∑ i ∈ S, y i j ≤ x j

/-- The multicommodity flows of coalition `S`; players outside `S` ship nothing. -/
def coalitionFlows (D : NetworkDesign ι V E) (S : Finset ι) : Set (ι → E → ℝ) :=
  {y | (∀ i ∈ S, IsShipment D i (y i)) ∧ ∀ i ∉ S, y i = 0}

/-- The cost of the capacities that a multicommodity flow of coalition `S` needs. -/
def flowCost (D : NetworkDesign ι V E) (S : Finset ι) (y : ι → E → ℝ) : ℝ :=
  ∑ j, D.cost j (∑ i ∈ S, y i j)

variable {D : NetworkDesign ι V E}

/-- All units of player `i` on one path are a shipment. -/
theorem isShipment_path (hD : IsNetworkDesign D) {i : ι} {l : List E} (hl : l ∈ D.paths i) :
    IsShipment D i (D.demand i • pathVector l) where
  nonneg j := mul_nonneg (hD.demand_pos i).le (pathVector_nonneg l j)
  balance v := by rw [netOut_smul, netOut_pathVector l hl.1 hl.2]

omit [DecidableEq E] in
/-- The shipments of a player are a convex set. -/
theorem isShipment_convex (D : NetworkDesign ι V E) (i : ι) :
    Convex ℝ {y | IsShipment D i y} := by
  intro y hy z hz a b ha hb hab
  refine ⟨fun j => add_nonneg (mul_nonneg ha (hy.nonneg j)) (mul_nonneg hb (hz.nonneg j)),
    fun v => ?_⟩
  rw [netOut_add, netOut_smul, netOut_smul, hy.balance, hz.balance, ← add_mul, hab, one_mul]

/-- Each shipment is at least a convex combination of shipments on single paths. -/
theorem isShipment_decomposition [Finite V] (hD : IsNetworkDesign D) {i : ι} {y : E → ℝ}
    (hy : IsShipment D i y) :
    ∃ z ∈ convexHull ℝ (pathVector '' D.paths i), ∀ j, D.demand i * z j ≤ y j :=
  flow_decomposition _ hy.nonneg (hD.demand_pos i) hy.balance le_rfl

omit [DecidableEq V] in
/-- The path cost is the cost of the flow with these paths. -/
theorem pathCost_eq_flowCost (D : NetworkDesign ι V E) (S : Finset ι) (p : ι → List E) :
    pathCost D S p = flowCost D S fun i => D.demand i • pathVector (p i) := by
  unfold pathCost flowCost edgeLoad
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_filter]
  simp [pathVector]

omit [DecidableEq V] [DecidableEq E] in
/-- The cost of a flow is a concave function of the flow. -/
theorem flowCost_concaveOn (hD : IsNetworkDesign D) (S : Finset ι) :
    ConcaveOn ℝ {z : ι → E → ℝ | ∀ i j, 0 ≤ z i j}
      fun z => flowCost D S fun i => D.demand i • z i := by
  have hn : ∀ z : ι → E → ℝ, (∀ i j, 0 ≤ z i j) → ∀ j,
      ∑ i ∈ S, (D.demand i • z i) j ∈ Set.Ici (0 : ℝ) := fun z hz j =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hD.demand_pos i).le (hz i j)
  refine ⟨fun y hy z hz a b ha hb _ i j =>
    add_nonneg (mul_nonneg ha (hy i j)) (mul_nonneg hb (hz i j)), fun y hy z hz a b ha hb hab => ?_⟩
  simp only [flowCost, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := (hD.cost_concave j).2 (hn y hy j) (hn z hz j) ha hb hab
  simp only [smul_eq_mul] at h
  refine h.trans (le_of_eq (congrArg _ ?_))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- For each multicommodity flow some choice of a single path for each player is not more
expensive. -/
theorem exists_paths_le_flow [Finite V] [Finite ι] (hD : IsNetworkDesign D) {S : Finset ι}
    {y : ι → E → ℝ} (hy : ∀ i ∈ S, IsShipment D i (y i)) :
    ∃ p ∈ pathChoices D.paths S, pathCost D S p ≤ flowCost D S y := by
  classical
  have h1 : ∀ i, ∃ z ∈ convexHull ℝ (pathVector '' D.paths i),
      i ∈ S → ∀ j, D.demand i * z j ≤ y i j := fun i => by
    by_cases hi : i ∈ S
    · obtain ⟨z, hz, hle⟩ := isShipment_decomposition hD (hy i hi)
      exact ⟨z, hz, fun _ => hle⟩
    · obtain ⟨l, hl⟩ := hD.paths_nonempty i
      exact ⟨_, subset_convexHull _ _ ⟨l, hl, rfl⟩, fun h => absurd h hi⟩
  choose z hz hle using h1
  have h2 : z ∈ convexHull ℝ (Set.univ.pi fun i => pathVector '' D.paths i) :=
    mem_convexHull_pi fun i _ => hz i
  have h3 : (Set.univ.pi fun i => (pathVector '' D.paths i : Set (E → ℝ))) ⊆
      {z : ι → E → ℝ | ∀ i j, 0 ≤ z i j} := fun w hw i j => by
    obtain ⟨l, _, hl⟩ := hw i (Set.mem_univ i)
    rw [← hl]
    exact pathVector_nonneg l j
  have hz0 : ∀ i j, 0 ≤ z i j :=
    convexHull_min h3 (flowCost_concaveOn hD S).1 h2
  obtain ⟨w, hw, hwz⟩ := (flowCost_concaveOn hD S).exists_le_of_mem_convexHull h3 h2
  choose p hp hpw using fun i => hw i (Set.mem_univ i)
  refine ⟨p, fun i _ => hp i, ?_⟩
  rw [pathCost_eq_flowCost]
  simp only [hpw]
  refine hwz.trans (Finset.sum_le_sum fun j _ => ?_)
  have h4 : 0 ≤ ∑ i ∈ S, (D.demand i • z i) j :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hD.demand_pos i).le (hz0 i j)
  have h5 : ∑ i ∈ S, (D.demand i • z i) j ≤ ∑ i ∈ S, y i j :=
    Finset.sum_le_sum fun i hi => hle i hi j
  exact hD.cost_mono j h4 (h4.trans h5) h5

/-- **Topkis, p. 259**: `C(S)` is the minimum cost of capacities that accommodate coalition `S`, and
some capacities attain it. So it is enough to choose a single path for each player. -/
theorem claim_5_6_design_problem [Finite V] [Finite ι] (hD : IsNetworkDesign D) (S : Finset ι) :
    IsLeast ((fun x : E → ℝ => ∑ j, D.cost j (x j)) '' {x | Accommodates D S x})
      (minCost D D.paths S) := by
  have h := claim_5_6_design_attained (D := D) (fun i => subset_rfl) hD.paths_nonempty S
  constructor
  · obtain ⟨p, hp, hpS⟩ := h.1
    refine ⟨fun j => ∑ i ∈ S, (D.demand i • pathVector (p i)) j,
      ⟨fun i => D.demand i • pathVector (p i), fun i hi => isShipment_path hD (hp i hi),
        fun j => le_rfl⟩, ?_⟩
    rw [← hpS, pathCost_eq_flowCost]
    rfl
  · rintro _ ⟨x, ⟨y, hy, hx⟩, rfl⟩
    obtain ⟨p, hp, hle⟩ := exists_paths_le_flow hD hy
    refine (h.2 ⟨p, hp, rfl⟩).trans (hle.trans (Finset.sum_le_sum fun j _ => ?_))
    have h4 : 0 ≤ ∑ i ∈ S, y i j := Finset.sum_nonneg fun i hi => (hy i hi).nonneg j
    exact hD.cost_mono j h4 (h4.trans (hx j)) (hx j)

/-! ### Extreme point flows -/

/-- The extreme points of the set of the shipments of one player are the shipments of all units on
one path (Topkis, p. 259). -/
theorem isShipment_extremePoints [Finite V] (hD : IsNetworkDesign D) (i : ι) :
    Set.extremePoints ℝ {y | IsShipment D i y} =
      (fun l => D.demand i • pathVector l) '' D.paths i := by
  have hsub : (fun l => D.demand i • pathVector l) '' D.paths i ⊆ {y | IsShipment D i y} := by
    rintro _ ⟨l, hl, rfl⟩
    exact isShipment_path hD hl
  apply Set.Subset.antisymm
  · intro y hy
    have hyS : IsShipment D i y := hy.1
    obtain ⟨z, hz, hle⟩ := isShipment_decomposition hD hyS
    have h1 : D.demand i • z ∈
        convexHull ℝ ((fun l => D.demand i • pathVector l) '' D.paths i) := by
      have h2 := convexHull_smul (D.demand i) (pathVector '' D.paths i)
      rw [← Set.image_smul, ← Set.image_smul, Set.image_image] at h2
      rw [h2]
      exact ⟨z, hz, rfl⟩
    have h3 : IsShipment D i (D.demand i • z) :=
      convexHull_min hsub (isShipment_convex D i) h1
    have h4 : IsShipment D i ((2 : ℝ) • y - D.demand i • z) := by
      refine ⟨fun j => ?_, fun v => ?_⟩
      · have h5 := hle j
        have h6 := hyS.nonneg j
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      · rw [netOut_sub, netOut_smul, hyS.balance, h3.balance]
        ring
    have h5 : D.demand i • z = y := by
      refine (mem_extremePoints_iff_left.1 hy).2 _ h3 _ h4
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      funext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h5] at h1
    exact extremePoints_convexHull_subset
      (inter_extremePoints_subset_extremePoints_of_subset
        (convexHull_min hsub (isShipment_convex D i)) ⟨h1, hy⟩)
  · rintro _ ⟨l, hl, rfl⟩
    refine mem_extremePoints_iff_left.2 ⟨isShipment_path hD hl, fun x hx z hz hseg => ?_⟩
    obtain ⟨a, b, ha, hb, hab, h1⟩ := hseg
    refine sub_eq_zero.1 (circulation_eq_zero l hl.1 hl.2 (fun j hj => ?_) fun v => ?_)
    · have h2 := congrFun h1 j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pathVector, hj, ↓reduceIte,
        mul_zero] at h2
      have h3 := mul_nonneg ha.le (hx.nonneg j)
      have h4 := mul_nonneg hb.le (hz.nonneg j)
      have h5 : a * x j = 0 := by linarith
      simpa [pathVector, hj, ha.ne'] using h5
    · rw [netOut_sub, hx.balance, (isShipment_path hD hl).balance, sub_self]

/-- **Topkis, p. 259**: the extreme points of the set of the multicommodity flows of coalition `S`
are the flows for which all units of each player in `S` travel on the same path. -/
theorem claim_5_6_design_extreme [Finite V] (hD : IsNetworkDesign D) (S : Finset ι)
    (y : ι → E → ℝ) : y ∈ Set.extremePoints ℝ (coalitionFlows D S) ↔
      (∀ i ∈ S, ∃ l ∈ D.paths i, y i = D.demand i • pathVector l) ∧ ∀ i ∉ S, y i = 0 := by
  classical
  have h1 : coalitionFlows D S =
      Set.univ.pi fun i => if i ∈ S then {z | IsShipment D i z} else {0} := by
    ext z
    simp only [coalitionFlows, Set.mem_ofPred_eq, Set.mem_univ_pi]
    refine ⟨fun h i => ?_, fun h => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
    · split_ifs with hi
      exacts [h.1 i hi, h.2 i hi]
    · have h2 := h i
      simp only [hi, ↓reduceIte] at h2
      exact h2
    · have h2 := h i
      simp only [hi, ↓reduceIte] at h2
      exact h2
  rw [h1, extremePoints_pi, Set.mem_univ_pi]
  refine ⟨fun h => ⟨fun i hi => ?_, fun i hi => ?_⟩, fun h i => ?_⟩
  · have h2 := h i
    simp only [hi, ↓reduceIte] at h2
    rw [isShipment_extremePoints hD i] at h2
    obtain ⟨l, hl, hl'⟩ := h2
    exact ⟨l, hl, hl'.symm⟩
  · have h2 := h i
    simp only [hi, ↓reduceIte] at h2
    exact h2.1
  · split_ifs with hi
    · rw [isShipment_extremePoints hD i]
      obtain ⟨l, hl, hl'⟩ := h.1 i hi
      exact ⟨l, hl, hl'.symm⟩
    · rw [extremePoints_singleton, h.2 i hi]
      rfl

/-- **Topkis, p. 259**: among the multicommodity flows of coalition `S` with minimum cost there is
an extreme point, and its cost is `C(S)`. -/
theorem claim_5_6_design_extreme_optimal [Finite V] [Finite ι] (hD : IsNetworkDesign D)
    (S : Finset ι) : ∃ y ∈ Set.extremePoints ℝ (coalitionFlows D S),
      flowCost D S y = minCost D D.paths S ∧
        ∀ z ∈ coalitionFlows D S, flowCost D S y ≤ flowCost D S z := by
  classical
  have h := claim_5_6_design_attained (D := D) (fun i => subset_rfl) hD.paths_nonempty S
  obtain ⟨p, hp, hpS⟩ := h.1
  have h1 : flowCost D S (fun i => if i ∈ S then D.demand i • pathVector (p i) else 0) =
      minCost D D.paths S := by
    rw [← hpS, pathCost_eq_flowCost]
    unfold flowCost
    refine Finset.sum_congr rfl fun j _ => congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
    simp only [hi, ↓reduceIte]
  refine ⟨_, (claim_5_6_design_extreme hD S _).2 ⟨fun i hi => ⟨p i, hp i hi, ?_⟩, fun i hi => ?_⟩,
    h1, fun z hz => ?_⟩
  · simp only [hi, ↓reduceIte]
  · simp only [hi, ↓reduceIte]
  · obtain ⟨q, hq, hle⟩ := exists_paths_le_flow hD hz.1
    rw [h1]
    exact (h.2 ⟨q, hq, rfl⟩).trans hle

end Topkis.ActivityGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The network design game need not be convex and its core may be empty

Topkis, *Supermodularity and Complementarity*, Example 5.6.1 (pp. 260-261).

The nodes `1, …, 7` of the book are `0, …, 6 : Fin 7`, and the players `1, 2, 3` are
`0, 1, 2 : Fin 3`. The outer nodes form a ring; the hub (node `7`) is joined with nodes `2`, `4` and
`6`. The returns `r_i` are arbitrary.

* `hubNetwork_isNetworkDesign`: the example satisfies the assumptions of the model.
* `example_5_6_1_costs`: the eight values of `C(S)`. The lower bounds hold since each path uses an
  edge out of each set of nodes that contains its origin but not the hub.
* `example_5_6_1_not_convex`, `example_5_6_1_core_empty`: the conclusions of the example.
* `example_5_6_1_no_activity_form`: the game is not an activity optimization game with
  complementarity.
-/

namespace Topkis.ActivityGames

open Topkis.SupermodularFunctions Topkis.ConvexGames

/-- The directed edges of Example 5.6.1: both directions of the nine pairs of nodes. -/
def hubEdges : Finset (Fin 7 × Fin 7) :=
  {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3), (4, 5), (5, 4), (5, 0), (0, 5),
    (1, 6), (6, 1), (3, 6), (6, 3), (5, 6), (6, 5)}

/-- The type of the edges of Example 5.6.1. -/
abbrev HubEdge : Type := {e : Fin 7 × Fin 7 // e ∈ hubEdges}

/-- The origins of the three shipments: nodes `1`, `3` and `5` of the book. -/
def hubOrigin : Fin 3 → Fin 7 := ![0, 2, 4]

/-- The network design game of **Example 5.6.1** (Topkis, p. 260), with returns `r`. -/
noncomputable def hubNetwork (α : ℝ) (r : Fin 3 → ℝ) : NetworkDesign (Fin 3) (Fin 7) HubEdge where
  tail e := e.1.1
  head e := e.1.2
  origin := hubOrigin
  dest _ := 6
  demand _ := 1
  ret := r
  cost _ x := x ^ α

/-- The path of player `i` through node `2`, `4` or `6` of the book, for the two such nodes that
are next to its origin; the entry `false` is the next node and `true` the one before. -/
def hubPath : Fin 3 → Bool → List HubEdge
  | 0, false => [⟨(0, 1), by decide⟩, ⟨(1, 6), by decide⟩]
  | 0, true => [⟨(0, 5), by decide⟩, ⟨(5, 6), by decide⟩]
  | 1, false => [⟨(2, 3), by decide⟩, ⟨(3, 6), by decide⟩]
  | 1, true => [⟨(2, 1), by decide⟩, ⟨(1, 6), by decide⟩]
  | 2, false => [⟨(4, 5), by decide⟩, ⟨(5, 6), by decide⟩]
  | 2, true => [⟨(4, 3), by decide⟩, ⟨(3, 6), by decide⟩]

variable {α : ℝ} {r : Fin 3 → ℝ}

/-- The paths through one node next to the origin are paths of the network. -/
theorem hubPath_mem (α : ℝ) (r : Fin 3 → ℝ) (i : Fin 3) (b : Bool) :
    hubPath i b ∈ (hubNetwork α r).paths i := by
  refine ⟨?_, ?_⟩
  · fin_cases i <;> cases b <;> exact ⟨rfl, rfl, rfl⟩
  · change (hubOrigin i :: (hubPath i b).map fun e => e.1.2).Nodup
    revert i b
    decide

/-- Example 5.6.1 satisfies the assumptions of the network design game, for `0 < α < 1`. -/
theorem hubNetwork_isNetworkDesign (h0 : 0 < α) (h1 : α < 1) (r : Fin 3 → ℝ) :
    IsNetworkDesign (hubNetwork α r) where
  demand_pos _ := one_pos
  cost_concave _ := Real.concaveOn_rpow h0.le h1.le
  cost_mono _ := fun _ hx _ _ hxy => Real.rpow_le_rpow hx hxy h0.le
  cost_zero _ := Real.zero_rpow h0.ne'
  paths_nonempty i := ⟨_, hubPath_mem α r i false⟩

/-! ### Lower bounds -/

/-- A route uses an edge out of each set of nodes that contains its first and not its last node. -/
theorem route_cut {V E : Type*} {tail head : E → V} {t : V} (W : V → Prop) (l : List E) :
    ∀ {s : V}, IsRoute tail head s l t → W s → ¬ W t →
      ∃ e ∈ l, W (tail e) ∧ ¬ W (head e) := by
  induction l with
  | nil =>
    intro s h hs ht
    have h1 : s = t := h
    exact absurd (h1 ▸ hs) ht
  | cons e l ih =>
    intro s h hs ht
    by_cases he : W (head e)
    · obtain ⟨f, hf, hf'⟩ := ih h.2 he ht
      exact ⟨f, List.mem_cons_of_mem _ hf, hf'⟩
    · exact ⟨e, List.mem_cons_self, h.1 ▸ hs, he⟩

/-- An edge used by the players in `T` has load at least the number of these players. -/
theorem hub_cost_ge (h0 : 0 < α) {S T : Finset (Fin 3)} (hT : T ⊆ S) {p : Fin 3 → List HubEdge}
    {j : HubEdge} (hj : ∀ i ∈ T, j ∈ p i) :
    (T.card : ℝ) ^ α ≤ (hubNetwork α r).cost j (edgeLoad (hubNetwork α r) S p j) := by
  refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ h0.le
  have h1 : edgeLoad (hubNetwork α r) S p j = ((S.filter fun i => j ∈ p i).card : ℝ) := by
    simp only [edgeLoad, hubNetwork, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr!
  rw [h1]
  exact_mod_cast Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨hT hi, hj i hi⟩

/-- The cost of the paths is at least the cost of the edges in a set `K`. -/
theorem hub_pathCost_ge (h0 : 0 < α) {S : Finset (Fin 3)} {p : Fin 3 → List HubEdge}
    (K : Finset HubEdge) :
    ∑ j ∈ K, (hubNetwork α r).cost j (edgeLoad (hubNetwork α r) S p j) ≤
      pathCost (hubNetwork α r) S p :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K) fun j _ _ => by
    have h := hub_cost_ge (r := r) (S := S) (p := p) (j := j) h0 (Finset.empty_subset S)
      (fun i hi => absurd hi (Finset.notMem_empty i))
    rw [Finset.card_empty, Nat.cast_zero, Real.zero_rpow h0.ne'] at h
    exact h

/-- An edge used by one player of the coalition costs at least `1`. -/
theorem hub_cost_one (h0 : 0 < α) {S : Finset (Fin 3)} {p : Fin 3 → List HubEdge}
    {j : HubEdge} {i : Fin 3} (hi : i ∈ S) (hj : j ∈ p i) :
    1 ≤ (hubNetwork α r).cost j (edgeLoad (hubNetwork α r) S p j) := by
  have h := hub_cost_ge (r := r) (p := p) (j := j) h0 (Finset.singleton_subset_iff.2 hi)
    (fun k hk => (Finset.mem_singleton.1 hk) ▸ hj)
  simpa using h

/-- An edge used by two players of the coalition costs at least `2 ^ α`. -/
theorem hub_cost_two (h0 : 0 < α) {S : Finset (Fin 3)} {p : Fin 3 → List HubEdge}
    {j : HubEdge} {i k : Fin 3} (hik : i ≠ k) (hi : i ∈ S) (hk : k ∈ S) (hj : j ∈ p i)
    (hj' : j ∈ p k) :
    (2 : ℝ) ^ α ≤ (hubNetwork α r).cost j (edgeLoad (hubNetwork α r) S p j) := by
  have h := hub_cost_ge (r := r) (S := S) (T := {i, k}) (p := p) (j := j) h0
    (Finset.insert_subset hi (Finset.singleton_subset_iff.2 hk)) (fun m hm => by
      rcases Finset.mem_insert.1 hm with hm | hm
      · exact hm ▸ hj
      · exact Finset.mem_singleton.1 hm ▸ hj')
  rw [Finset.card_pair hik] at h
  exact_mod_cast h

/-- Each path uses an edge out of its origin and an edge into the hub. -/
theorem hub_path_edges {i : Fin 3} {l : List HubEdge} (hl : l ∈ (hubNetwork α r).paths i) :
    ∃ e ∈ l, ∃ b ∈ l, e.1.1 = hubOrigin i ∧ b.1.2 = 6 := by
  have h6 : (6 : Fin 7) ≠ hubOrigin i := by
    exact (show ∀ i, (6 : Fin 7) ≠ hubOrigin i by decide) i
  obtain ⟨e, he, he', _⟩ := route_cut (fun v => v = hubOrigin i) l hl.1 rfl h6
  obtain ⟨b, hb, _, hb'⟩ := route_cut (fun v => v ≠ 6) l hl.1 h6.symm (by simp [hubNetwork])
  exact ⟨e, he, b, hb, he', not_not.1 hb'⟩

/-- An edge out of an origin is not an edge into the hub. -/
theorem hub_edge_ne : ∀ (i : Fin 3) (e b : HubEdge), e.1.1 = hubOrigin i → b.1.2 = 6 → e ≠ b := by
  decide

/-- Edges out of different origins are different. -/
theorem hub_origin_ne {i k : Fin 3} (hik : i ≠ k) {e f : HubEdge} (he : e.1.1 = hubOrigin i)
    (hf : f.1.1 = hubOrigin k) : e ≠ f := fun h => by
  have h1 : hubOrigin i = hubOrigin k := by rw [← he, ← hf, h]
  exact (show ∀ i k, i ≠ k → hubOrigin i ≠ hubOrigin k by decide) i k hik h1

/-- `2 ^ α < 2` for `α < 1`. -/
theorem hub_two_le (h1 : α < 1) : (2 : ℝ) ^ α < 2 := by
  have h := Real.rpow_lt_rpow_of_exponent_lt (x := 2) one_lt_two h1
  rwa [Real.rpow_one] at h

/-- A coalition of one player pays at least `2`. -/
theorem hub_cost_single_ge (h0 : 0 < α) {i : Fin 3} {p : Fin 3 → List HubEdge}
    (hp : p i ∈ (hubNetwork α r).paths i) : 2 ≤ pathCost (hubNetwork α r) {i} p := by
  obtain ⟨e, he, b, hb, he', hb'⟩ := hub_path_edges hp
  have h1 := hub_pathCost_ge (r := r) (S := {i}) (p := p) h0 {e, b}
  rw [Finset.sum_pair (hub_edge_ne i e b he' hb')] at h1
  have h2 := hub_cost_one (r := r) h0 (Finset.mem_singleton_self i) he
  have h3 := hub_cost_one (r := r) h0 (Finset.mem_singleton_self i) hb
  linarith

/-- A coalition of two players pays at least `2 + 2 ^ α`. -/
theorem hub_cost_pair_ge (h0 : 0 < α) (h1 : α < 1) {i k : Fin 3} (hik : i ≠ k)
    {p : Fin 3 → List HubEdge} (hp : ∀ m ∈ ({i, k} : Finset (Fin 3)),
      p m ∈ (hubNetwork α r).paths m) :
    2 + (2 : ℝ) ^ α ≤ pathCost (hubNetwork α r) {i, k} p := by
  have hi : i ∈ ({i, k} : Finset (Fin 3)) := Finset.mem_insert_self _ _
  have hk : k ∈ ({i, k} : Finset (Fin 3)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
  obtain ⟨e, he, b, hb, he', hb'⟩ := hub_path_edges (hp i hi)
  obtain ⟨f, hf, d, hd, hf', hd'⟩ := hub_path_edges (hp k hk)
  have h2 := hub_cost_one (r := r) h0 hi he
  have h3 := hub_cost_one (r := r) h0 hk hf
  by_cases hbd : b = d
  · subst hbd
    have h4 := hub_pathCost_ge (r := r) (S := {i, k}) (p := p) h0 {e, f, b}
    rw [Finset.sum_insert (by simp [hub_origin_ne hik he' hf', hub_edge_ne i e b he' hb']),
      Finset.sum_pair (hub_edge_ne k f b hf' hb')] at h4
    have h5 := hub_cost_two (r := r) h0 hik hi hk hb hd
    linarith
  · have h4 := hub_pathCost_ge (r := r) (S := {i, k}) (p := p) h0 {e, f, b, d}
    rw [Finset.sum_insert (by simp [hub_origin_ne hik he' hf', hub_edge_ne i e b he' hb',
        hub_edge_ne i e d he' hd']),
      Finset.sum_insert (by simp [hub_edge_ne k f b hf' hb', hub_edge_ne k f d hf' hd']),
      Finset.sum_pair hbd] at h4
    have h5 := hub_cost_one (r := r) h0 hi hb
    have h6 := hub_cost_one (r := r) h0 hk hd
    have h7 := hub_two_le h1
    linarith

/-- If all players enter the hub by the same edge `b`, some player uses another edge that does not
leave an origin. -/
theorem hub_extra_edge {p : Fin 3 → List HubEdge} (hp : ∀ i, p i ∈ (hubNetwork α r).paths i)
    {b : HubEdge} (hb : b.1.2 = 6) :
    ∃ i, ∃ d ∈ p i, d ≠ b ∧ ∀ k, d.1.1 ≠ hubOrigin k := by
  have key : ∀ b : HubEdge, b.1.2 = 6 → ∃ i : Fin 3, ∃ W : Finset (Fin 7), hubOrigin i ∈ W ∧
      6 ∉ W ∧ ∀ d : HubEdge, d.1.1 ∈ W → d.1.2 ∉ W → d ≠ b ∧ ∀ k, d.1.1 ≠ hubOrigin k := by
    have h1 : ∀ b : HubEdge, b.1.2 = 6 → b.1.1 = 1 ∨ b.1.1 = 3 ∨ b.1.1 = 5 := by decide
    intro b hb
    rcases h1 b hb with h | h | h
    · refine ⟨2, {3, 4, 5}, by decide, by decide, fun d hd hd' => ⟨fun h' => ?_, ?_⟩⟩
      · rw [h', h] at hd
        revert hd
        decide
      · revert d
        decide
    · refine ⟨0, {5, 0, 1}, by decide, by decide, fun d hd hd' => ⟨fun h' => ?_, ?_⟩⟩
      · rw [h', h] at hd
        revert hd
        decide
      · revert d
        decide
    · refine ⟨1, {1, 2, 3}, by decide, by decide, fun d hd hd' => ⟨fun h' => ?_, ?_⟩⟩
      · rw [h', h] at hd
        revert hd
        decide
      · revert d
        decide
  obtain ⟨i, W, hi, h6, hW⟩ := key b hb
  obtain ⟨d, hd, hd1, hd2⟩ := route_cut (fun v => v ∈ W) (p i) (hp i).1 hi h6
  exact ⟨i, d, hd, hW d hd1 hd2⟩

/-- The coalition of all players pays at least `4 + 2 ^ α`. -/
theorem hub_cost_all_ge (h0 : 0 < α) (h1 : α < 1) {p : Fin 3 → List HubEdge}
    (hp : ∀ i, p i ∈ (hubNetwork α r).paths i) :
    4 + (2 : ℝ) ^ α ≤ pathCost (hubNetwork α r) Finset.univ p := by
  choose e he b hb he' hb' using fun i => hub_path_edges (hp i)
  have hu : ∀ i : Fin 3, i ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ
  have h01 : e 0 ≠ e 1 := hub_origin_ne (by decide) (he' 0) (he' 1)
  have h02 : e 0 ≠ e 2 := hub_origin_ne (by decide) (he' 0) (he' 2)
  have h12 : e 1 ≠ e 2 := hub_origin_ne (by decide) (he' 1) (he' 2)
  have heb : ∀ i k, e i ≠ b k := fun i k => hub_edge_ne i _ _ (he' i) (hb' k)
  have hc : ∀ i, 1 ≤ (hubNetwork α r).cost (e i) (edgeLoad (hubNetwork α r) Finset.univ p (e i)) :=
    fun i => hub_cost_one h0 (hu i) (he i)
  have h2 := hub_two_le h1
  have key : ∀ c d : HubEdge, c ≠ d → (∀ i, e i ≠ c) → (∀ i, e i ≠ d) → ∀ i k m : Fin 3, i ≠ k →
      c ∈ p i → c ∈ p k → d ∈ p m →
      4 + (2 : ℝ) ^ α ≤ pathCost (hubNetwork α r) Finset.univ p := by
    intro c d hcd hec hed i k m hik hci hck hdm
    have h4 := hub_pathCost_ge (r := r) (S := Finset.univ) (p := p) h0 {e 0, e 1, e 2, c, d}
    rw [Finset.sum_insert (by simp [h01, h02, hec, hed]),
      Finset.sum_insert (by simp [h12, hec, hed]), Finset.sum_insert (by simp [hec, hed]),
      Finset.sum_pair hcd] at h4
    have h5 := hub_cost_two (r := r) h0 hik (hu i) (hu k) hci hck
    have h6 := hub_cost_one (r := r) h0 (hu m) hdm
    linarith [hc 0, hc 1, hc 2]
  by_cases hb01 : b 0 = b 1
  · by_cases hb02 : b 0 = b 2
    · obtain ⟨m, d, hd, hdb, hdo⟩ := hub_extra_edge hp (hb' 0)
      refine key (b 0) d hdb.symm (fun i => heb i 0) (fun i h => hdo i ?_) 0 1 m (by decide)
        (hb 0) (hb01 ▸ hb 1) hd
      rw [← h, he' i]
    · exact key (b 0) (b 2) hb02 (fun i => heb i 0) (fun i => heb i 2) 0 1 2 (by decide)
        (hb 0) (hb01 ▸ hb 1) (hb 2)
  · by_cases hb02 : b 0 = b 2
    · exact key (b 0) (b 1) hb01 (fun i => heb i 0) (fun i => heb i 1) 0 2 1 (by decide)
        (hb 0) (hb02 ▸ hb 2) (hb 1)
    · by_cases hb12 : b 1 = b 2
      · exact key (b 1) (b 0) (Ne.symm hb01) (fun i => heb i 1) (fun i => heb i 0) 1 2 0
          (by decide) (hb 1) (hb12 ▸ hb 2) (hb 0)
      · have h4 := hub_pathCost_ge (r := r) (S := Finset.univ) (p := p) h0
          {e 0, e 1, e 2, b 0, b 1, b 2}
        rw [Finset.sum_insert (by simp [h01, h02, heb]), Finset.sum_insert (by simp [h12, heb]),
          Finset.sum_insert (by simp [heb]), Finset.sum_insert (by simp [hb01, hb02]),
          Finset.sum_pair hb12] at h4
        have h5 := fun i => hub_cost_one (r := r) h0 (hu i) (hb i)
        linarith [hc 0, hc 1, hc 2, h5 0, h5 1, h5 2]

/-! ### The minimum costs -/

/-- The cost of a choice of paths, by the number of the edges with load `1`, `2` and `3`. -/
theorem hub_pathCost_eq (h0 : 0 < α) (S : Finset (Fin 3)) (p : Fin 3 → List HubEdge) :
    pathCost (hubNetwork α r) S p =
      ((Finset.univ.filter fun j => (S.filter fun i => j ∈ p i).card = 1).card : ℝ) +
      ((Finset.univ.filter fun j => (S.filter fun i => j ∈ p i).card = 2).card : ℝ) * 2 ^ α +
      ((Finset.univ.filter fun j => (S.filter fun i => j ∈ p i).card = 3).card : ℝ) * 3 ^ α := by
  have h1 : ∀ j ∈ (Finset.univ : Finset HubEdge),
      (S.filter fun i => j ∈ p i).card ∈ Finset.range 4 := fun j _ => by
    have h2 := (S.filter fun i => j ∈ p i).card_le_univ
    rw [Fintype.card_fin] at h2
    exact Finset.mem_range.2 (by omega)
  have h3 : ∀ j, (hubNetwork α r).cost j (edgeLoad (hubNetwork α r) S p j) =
      ((S.filter fun i => j ∈ p i).card : ℝ) ^ α := fun j => by
    simp only [edgeLoad, hubNetwork, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr!
  unfold pathCost
  simp only [h3]
  rw [← Finset.sum_fiberwise_of_maps_to h1]
  have h4 : ∀ k : ℕ, ∑ j with (S.filter fun i => j ∈ p i).card = k,
      ((S.filter fun i => j ∈ p i).card : ℝ) ^ α =
      ((Finset.univ.filter fun j => (S.filter fun i => j ∈ p i).card = k).card : ℝ) *
        (k : ℝ) ^ α := fun k => by
    rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2], Finset.sum_const,
      nsmul_eq_mul]
  simp only [h4, Finset.sum_range_succ, Finset.sum_range_zero]
  simp [Real.zero_rpow h0.ne']

/-- The minimum cost equals `c` if some choice of paths costs `c` and none costs less. -/
theorem hub_minCost_eq {S : Finset (Fin 3)} {c : ℝ} (q : Fin 3 → Bool)
    (hq : pathCost (hubNetwork α r) S (fun i => hubPath i (q i)) = c)
    (hc : ∀ p ∈ pathChoices (hubNetwork α r).paths S, c ≤ pathCost (hubNetwork α r) S p) :
    minCost (hubNetwork α r) (hubNetwork α r).paths S = c := by
  refine IsLeast.csInf_eq ⟨⟨_, fun i _ => hubPath_mem α r i (q i), hq⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact hc p hp

/-- **Example 5.6.1** (Topkis, p. 260): the minimum costs of all coalitions. -/
theorem example_5_6_1_costs (h0 : 0 < α) (h1 : α < 1) (r : Fin 3 → ℝ) :
    let C := minCost (hubNetwork α r) (hubNetwork α r).paths
    C ∅ = 0 ∧ C {0} = 2 ∧ C {1} = 2 ∧ C {2} = 2 ∧ C {0, 1} = 2 + 2 ^ α ∧ C {0, 2} = 2 + 2 ^ α ∧
      C {1, 2} = 2 + 2 ^ α ∧ C {0, 1, 2} = 4 + 2 ^ α := by
  have hs : ∀ i : Fin 3, minCost (hubNetwork α r) (hubNetwork α r).paths {i} = 2 := fun i => by
    refine hub_minCost_eq (fun _ => false) ?_ fun p hp =>
      hub_cost_single_ge h0 (hp i (Finset.mem_singleton_self i))
    have e1 : (Finset.univ.filter fun j => (({i} : Finset (Fin 3)).filter fun i =>
        j ∈ hubPath i false).card = 1).card = 2 := by revert i; decide
    have e2 : (Finset.univ.filter fun j => (({i} : Finset (Fin 3)).filter fun i =>
        j ∈ hubPath i false).card = 2).card = 0 := by revert i; decide
    have e3 : (Finset.univ.filter fun j => (({i} : Finset (Fin 3)).filter fun i =>
        j ∈ hubPath i false).card = 3).card = 0 := by revert i; decide
    rw [hub_pathCost_eq h0, e1, e2, e3]
    norm_num
  have hd : ∀ (i k : Fin 3) (q : Fin 3 → Bool), i ≠ k →
      (Finset.univ.filter fun j => (({i, k} : Finset (Fin 3)).filter fun i =>
        j ∈ hubPath i (q i)).card = 1).card = 2 →
      (Finset.univ.filter fun j => (({i, k} : Finset (Fin 3)).filter fun i =>
        j ∈ hubPath i (q i)).card = 2).card = 1 →
      (Finset.univ.filter fun j => (({i, k} : Finset (Fin 3)).filter fun i =>
        j ∈ hubPath i (q i)).card = 3).card = 0 →
      minCost (hubNetwork α r) (hubNetwork α r).paths {i, k} = 2 + 2 ^ α := by
    intro i k q hik e1 e2 e3
    refine hub_minCost_eq q ?_ fun p hp => hub_cost_pair_ge h0 h1 hik hp
    rw [hub_pathCost_eq h0, e1, e2, e3]
    norm_num
  refine ⟨minCost_empty (hubNetwork_isNetworkDesign h0 h1 r), hs 0, hs 1, hs 2,
    hd 0 1 ![false, true, false] (by decide) (by decide) (by decide) (by decide),
    hd 0 2 ![true, false, false] (by decide) (by decide) (by decide) (by decide),
    hd 1 2 ![false, false, true] (by decide) (by decide) (by decide) (by decide), ?_⟩
  refine hub_minCost_eq ![false, true, false] ?_ fun p hp =>
    hub_cost_all_ge h0 h1 fun i => hp i (by revert i; decide)
  have e1 : (Finset.univ.filter fun j => (({0, 1, 2} : Finset (Fin 3)).filter fun i =>
      j ∈ hubPath i ((![false, true, false] : Fin 3 → Bool) i)).card = 1).card = 4 := by decide
  have e2 : (Finset.univ.filter fun j => (({0, 1, 2} : Finset (Fin 3)).filter fun i =>
      j ∈ hubPath i ((![false, true, false] : Fin 3 → Bool) i)).card = 2).card = 1 := by decide
  have e3 : (Finset.univ.filter fun j => (({0, 1, 2} : Finset (Fin 3)).filter fun i =>
      j ∈ hubPath i ((![false, true, false] : Fin 3 → Bool) i)).card = 3).card = 0 := by decide
  rw [hub_pathCost_eq h0, e1, e2, e3]
  norm_num

/-! ### The conclusions of the example -/

/-- The characteristic function of Example 5.6.1. -/
noncomputable abbrev hubGame (α : ℝ) (r : Fin 3 → ℝ) : Finset (Fin 3) → ℝ :=
  designGame (hubNetwork α r) (hubNetwork α r).paths

/-- **Example 5.6.1** (Topkis, p. 260):
`f({1, 2, 3}) + f({1}) - f({1, 2}) - f({1, 3}) = 2 ^ α - 2 < 0`. -/
theorem example_5_6_1_difference (h0 : 0 < α) (h1 : α < 1) (r : Fin 3 → ℝ) :
    hubGame α r {0, 1, 2} + hubGame α r {0} - hubGame α r {0, 1} - hubGame α r {0, 2} = 2 ^ α - 2 ∧
      (2 : ℝ) ^ α - 2 < 0 := by
  obtain ⟨_, c0, _, _, c01, c02, _, c⟩ := example_5_6_1_costs h0 h1 r
  refine ⟨?_, by linarith [hub_two_le h1]⟩
  simp only [designGame, c0, c01, c02, c]
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), Finset.sum_singleton]
  ring

/-- **Example 5.6.1** (Topkis, p. 260): the characteristic function is not supermodular. -/
theorem example_5_6_1_not_supermodular (h0 : 0 < α) (h1 : α < 1) (r : Fin 3 → ℝ) :
    ¬ SupermodularOn (hubGame α r) Set.univ := fun h => by
  have h2 := h (Set.mem_univ {0, 1}) (Set.mem_univ {0, 2})
  have e1 : (({0, 1} : Finset (Fin 3)) ⊔ {0, 2}) = {0, 1, 2} := by decide
  have e2 : (({0, 1} : Finset (Fin 3)) ⊓ {0, 2}) = {0} := by decide
  rw [e1, e2] at h2
  obtain ⟨h3, h4⟩ := example_5_6_1_difference h0 h1 r
  linarith

/-- **Example 5.6.1** (Topkis, p. 260): the network design game need not be a convex game. It is a
cooperative game. -/
theorem example_5_6_1_not_convex (h0 : 0 < α) (h1 : α < 1) (r : Fin 3 → ℝ) :
    IsCooperativeGame (hubGame α r) ∧ ¬ IsConvexGame (hubGame α r) :=
  ⟨claim_5_6_design_cooperative (hubNetwork_isNetworkDesign h0 h1 r) (fun _ => subset_rfl)
    (hubNetwork_isNetworkDesign h0 h1 r).paths_nonempty,
    fun h => example_5_6_1_not_supermodular h0 h1 r h.supermodular⟩

/-- **Example 5.6.1** (Topkis, pp. 260-261): the core is empty. -/
theorem example_5_6_1_core_empty (h0 : 0 < α) (h1 : α < 1) (r : Fin 3 → ℝ) :
    core (hubGame α r) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
  obtain ⟨_, _, _, _, c01, c02, c12, c⟩ := example_5_6_1_costs h0 h1 r
  have h2 := hy.2 {0, 1} (Finset.subset_univ _)
  have h3 := hy.2 {0, 2} (Finset.subset_univ _)
  have h4 := hy.2 {1, 2} (Finset.subset_univ _)
  have h5 := hy.1
  have e : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have s3 : ∀ u : Fin 3 → ℝ, ∑ i ∈ ({0, 1, 2} : Finset (Fin 3)), u i = u 0 + (u 1 + u 2) :=
    fun u => by rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  rw [e] at h5
  simp only [designGame, c01, c02, c12, c] at h2 h3 h4 h5
  rw [s3, s3] at h5
  rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at h2 h3 h4
  linarith [hub_two_le h1]

/-- **Topkis, p. 258**, for Example 5.6.1: the network design game is not an activity optimization
game with complementarity, for any lattice of activity vectors. -/
theorem example_5_6_1_no_activity_form (h0 : 0 < α) (h1 : α < 1) (r : Fin 3 → ℝ)
    {A : Type*} [Lattice A] (g : A × Finset (Fin 3) → ℝ) (X : Set (A × Finset (Fin 3))) :
    ¬ HasComplementaryForm (hubGame α r) g X :=
  claim_5_6_no_activity_form (example_5_6_1_not_convex h0 h1 r).1.empty
    (example_5_6_1_not_supermodular h0 h1 r) g X

/-- An instance of the extension of p. 261 on the same network: if each player may use only its path
through the next node, the game is convex. -/
theorem claim_5_6_design_single_instance (h0 : 0 < α) (h1 : α < 1) (r : Fin 3 → ℝ) :
    IsConvexGame (designGame (hubNetwork α r) fun i => {hubPath i false}) :=
  claim_5_6_design_single_path (hubNetwork_isNetworkDesign h0 h1 r) _

end Topkis.ActivityGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The max-min game

Topkis, *Supermodularity and Complementarity*, Section 5.6.2 (pp. 261-262).

Player `i` has the strategies `X i` and the return `g i x` from the joint strategy `x`, and the
returns sum to zero. Coalition `S` (player I) chooses the strategies of its members, and the other
players (player II) then choose theirs to minimize the return of `S`.

* `coalitionReturn g S a b`: the return of player I; `claim_5_6_maxmin_opponent`: player II receives
  its negative.
* `securityLevel g S a`: the minimum over the strategies of player II; `maxMinGame g S`: its maximum
  over the strategies of player I, the book's `f(S)`.
* `claim_5_6_maxmin_attained`: for finite sets of strategies both are attained.
* `claim_5_6_maxmin_cooperative`: `f ∅ = 0` and `f` is superadditive (Von Neumann and Morgenstern).

The book takes finite sets `X i`. The theorems need only bounded returns, so they apply also to the
strategies in `[0, 1]` and to the mixed strategies of p. 262.
-/

namespace Topkis.ActivityGames

open Topkis.ConvexGames

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*}

/-- The joint strategy with the strategies `a` of the players in `S` and the strategies `b` of the
other players (Topkis, p. 262). -/
def joinStrategies (S : Finset ι) (a : ∀ i : {i // i ∈ S}, X i) (b : ∀ i : {i // i ∉ S}, X i) :
    ∀ i, X i :=
  fun i => if h : i ∈ S then a ⟨i, h⟩ else b ⟨i, h⟩

/-- The return of coalition `S`, player I (Topkis, p. 262). -/
def coalitionReturn (g : ι → (∀ i, X i) → ℝ) (S : Finset ι) (a : ∀ i : {i // i ∈ S}, X i)
    (b : ∀ i : {i // i ∉ S}, X i) : ℝ :=
  ∑ i ∈ S, g i (joinStrategies S a b)

/-- The least return of coalition `S` with the strategies `a`, over the strategies of the other
players. -/
noncomputable def securityLevel (g : ι → (∀ i, X i) → ℝ) (S : Finset ι)
    (a : ∀ i : {i // i ∈ S}, X i) : ℝ :=
  ⨅ b, coalitionReturn g S a b

/-- The characteristic function `f(S)` of the **max-min game** (Topkis, pp. 261-262). -/
noncomputable def maxMinGame (g : ι → (∀ i, X i) → ℝ) (S : Finset ι) : ℝ :=
  ⨆ a, securityLevel g S a

omit [DecidableEq ι] in
/-- The assumptions of the max-min game (Topkis, p. 261): the returns sum to zero, and they are
bounded, which holds if the sets of strategies are finite. -/
structure IsZeroSumGame [Fintype ι] (g : ι → (∀ i, X i) → ℝ) : Prop where
  bounded : ∀ i, ∃ M, ∀ x, |g i x| ≤ M
  zero_sum : ∀ x, ∑ i, g i x = 0

omit [DecidableEq ι] in
/-- With finite sets of strategies only the zero-sum condition is needed. -/
theorem isZeroSumGame_of_finite [Fintype ι] [∀ i, Finite (X i)] {g : ι → (∀ i, X i) → ℝ}
    (h : ∀ x, ∑ i, g i x = 0) : IsZeroSumGame g where
  bounded i := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun x => |g i x|).bddAbove
    exact ⟨M, fun x => hM ⟨x, rfl⟩⟩
  zero_sum := h

variable {g : ι → (∀ i, X i) → ℝ} {S T : Finset ι}

/-- The players in `S` use `a`. -/
theorem joinStrategies_mem (a : ∀ i : {i // i ∈ S}, X i) (b : ∀ i : {i // i ∉ S}, X i) {i : ι}
    (h : i ∈ S) : joinStrategies S a b i = a ⟨i, h⟩ := by
  simp only [joinStrategies, h, ↓reduceDIte]

/-- The players outside `S` use `b`. -/
theorem joinStrategies_notMem (a : ∀ i : {i // i ∈ S}, X i) (b : ∀ i : {i // i ∉ S}, X i) {i : ι}
    (h : i ∉ S) : joinStrategies S a b i = b ⟨i, h⟩ := by
  simp only [joinStrategies, h, ↓reduceDIte]

/-- Each joint strategy `x` comes from strategies of the two players. -/
theorem joinStrategies_restrict (S : Finset ι) (x : ∀ i, X i) :
    joinStrategies S (fun i => x i) (fun i => x i) = x := by
  funext i
  by_cases h : i ∈ S
  · rw [joinStrategies_mem _ _ h]
  · rw [joinStrategies_notMem _ _ h]

/-- **Topkis, p. 262**: the return of player II is the negative of the return of player I. -/
theorem claim_5_6_maxmin_opponent [Fintype ι] (hg : IsZeroSumGame g) (S : Finset ι)
    (a : ∀ i : {i // i ∈ S}, X i) (b : ∀ i : {i // i ∉ S}, X i) :
    ∑ i ∈ Finset.univ \ S, g i (joinStrategies S a b) = -coalitionReturn g S a b := by
  have h := Finset.sum_sdiff (f := fun i => g i (joinStrategies S a b)) (Finset.subset_univ S)
  rw [hg.zero_sum] at h
  unfold coalitionReturn
  linarith

/-- The returns of a coalition are bounded. -/
theorem coalitionReturn_bounded [Fintype ι] (hg : IsZeroSumGame g) (S : Finset ι) :
    ∃ M, ∀ a b, |coalitionReturn g S a b| ≤ M := by
  choose M hM using hg.bounded
  exact ⟨∑ i ∈ S, M i, fun a b => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hM i _)⟩

/-- Against any strategies of the other players the coalition receives at least its level. -/
theorem securityLevel_le [Fintype ι] (hg : IsZeroSumGame g) (a : ∀ i : {i // i ∈ S}, X i)
    (b : ∀ i : {i // i ∉ S}, X i) : securityLevel g S a ≤ coalitionReturn g S a b := by
  obtain ⟨M, hM⟩ := coalitionReturn_bounded hg S
  exact ciInf_le ⟨-M, by rintro _ ⟨b, rfl⟩; exact (abs_le.1 (hM a b)).1⟩ b

/-- A lower bound for the returns against all strategies is a lower bound for the level. -/
theorem le_securityLevel [∀ i, Nonempty (X i)] {a : ∀ i : {i // i ∈ S}, X i} {c : ℝ}
    (h : ∀ b, c ≤ coalitionReturn g S a b) : c ≤ securityLevel g S a :=
  le_ciInf h

/-- The value is at least the level of each choice of the coalition. -/
theorem securityLevel_le_maxMinGame [Fintype ι] [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g)
    (a : ∀ i : {i // i ∈ S}, X i) : securityLevel g S a ≤ maxMinGame g S := by
  obtain ⟨M, hM⟩ := coalitionReturn_bounded hg S
  refine le_ciSup (f := securityLevel g S) ⟨M, ?_⟩ a
  rintro _ ⟨a', rfl⟩
  have b : ∀ i : {i // i ∉ S}, X i := fun i => Classical.arbitrary _
  exact (securityLevel_le hg a' b).trans (abs_le.1 (hM a' b)).2

/-- The value of the game for `S` is `c` if some choice of `S` guarantees `c` and the other players
can hold each choice of `S` down to `c`. -/
theorem maxMinGame_eq [Fintype ι] [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g) {c : ℝ}
    (h1 : ∃ a, ∀ b, c ≤ coalitionReturn g S a b) (h2 : ∀ a, ∃ b, coalitionReturn g S a b ≤ c) :
    maxMinGame g S = c := by
  apply le_antisymm
  · refine ciSup_le fun a => ?_
    obtain ⟨b, hb⟩ := h2 a
    exact (securityLevel_le hg a b).trans hb
  · obtain ⟨a, ha⟩ := h1
    exact (le_securityLevel ha).trans (securityLevel_le_maxMinGame hg a)

/-- **Topkis, p. 262**: with finite sets of strategies player II has a best reply to each choice of
player I, and player I has a choice that maximizes the resulting return. -/
theorem claim_5_6_maxmin_attained [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (g : ι → (∀ i, X i) → ℝ) (S : Finset ι) [Finite ι] :
    (∀ a, IsLeast (Set.range (coalitionReturn g S a)) (securityLevel g S a)) ∧
      IsGreatest (Set.range (securityLevel g S)) (maxMinGame g S) := by
  refine ⟨fun a => ?_, ?_⟩
  · have h := Set.finite_range (coalitionReturn g S a)
    exact ⟨(Set.range_nonempty _).csInf_mem h, fun _ hx => csInf_le h.bddBelow hx⟩
  · have h := Set.finite_range (securityLevel g S)
    exact ⟨(Set.range_nonempty _).csSup_mem h, fun _ hx => le_csSup h.bddAbove hx⟩

/-- The empty coalition has value `0`. -/
theorem maxMinGame_empty [∀ i, Nonempty (X i)] (g : ι → (∀ i, X i) → ℝ) :
    maxMinGame g ∅ = 0 := by
  simp [maxMinGame, securityLevel, coalitionReturn]

/-- The coalition of all players has value `0`, since the returns sum to zero. -/
theorem claim_5_6_maxmin_univ [Fintype ι] [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g) :
    maxMinGame g Finset.univ = 0 :=
  maxMinGame_eq hg ⟨fun _ => Classical.arbitrary _, fun _ => (hg.zero_sum _).ge⟩
    fun _ => ⟨fun _ => Classical.arbitrary _, (hg.zero_sum _).le⟩

/-- The joint strategy of `S ∪ T` made of strategies `a` of `S` and `a'` of `T`. -/
def unionStrategies (a : ∀ i : {i // i ∈ S}, X i) (a' : ∀ i : {i // i ∈ T}, X i) :
    ∀ i : {i // i ∈ S ∪ T}, X i :=
  fun i => if h : i.1 ∈ S then a ⟨i, h⟩ else a' ⟨i, (Finset.mem_union.1 i.2).resolve_left h⟩

/-- The strategies of the players outside `S` do not depend on the choice of `S`. -/
theorem joinUnion_congr_left (a₀ a : ∀ i : {i // i ∈ S}, X i) (a' : ∀ i : {i // i ∈ T}, X i)
    (b : ∀ i : {i // i ∉ S ∪ T}, X i) {i : ι} (hi : i ∉ S) :
    joinStrategies (S ∪ T) (unionStrategies a₀ a') b i =
      joinStrategies (S ∪ T) (unionStrategies a a') b i := by
  simp only [joinStrategies, unionStrategies, hi, ↓reduceDIte]

/-- The strategies of the players outside `T` do not depend on the choice of `T`. -/
theorem joinUnion_congr_right (a : ∀ i : {i // i ∈ S}, X i)
    (a₀ a' : ∀ i : {i // i ∈ T}, X i) (b : ∀ i : {i // i ∉ S ∪ T}, X i) {i : ι} (hi : i ∉ T) :
    joinStrategies (S ∪ T) (unionStrategies a a₀) b i =
      joinStrategies (S ∪ T) (unionStrategies a a') b i := by
  by_cases h : i ∈ S
  · simp only [joinStrategies, unionStrategies, h, ↓reduceDIte]
  · have h' : i ∉ S ∪ T := by simp [h, hi]
    simp only [joinStrategies, h', ↓reduceDIte]

/-- The return of the union of two disjoint coalitions is the sum of the returns of the two, each
against the choices of the other one and of the players outside. -/
theorem coalitionReturn_union (hST : Disjoint S T) (a : ∀ i : {i // i ∈ S}, X i)
    (a' : ∀ i : {i // i ∈ T}, X i) (b : ∀ i : {i // i ∉ S ∪ T}, X i) :
    coalitionReturn g (S ∪ T) (unionStrategies a a') b =
      coalitionReturn g S a (fun i => joinStrategies (S ∪ T) (unionStrategies a a') b i) +
        coalitionReturn g T a' (fun i => joinStrategies (S ∪ T) (unionStrategies a a') b i) := by
  have h1 : joinStrategies S a (fun i => joinStrategies (S ∪ T) (unionStrategies a a') b i) =
      joinStrategies (S ∪ T) (unionStrategies a a') b := by
    funext i
    by_cases h : i ∈ S
    · rw [joinStrategies_mem _ _ h, joinStrategies_mem _ _ (Finset.mem_union_left T h)]
      simp only [unionStrategies, h, ↓reduceDIte]
    · rw [joinStrategies_notMem _ _ h]
  have h2 : joinStrategies T a' (fun i => joinStrategies (S ∪ T) (unionStrategies a a') b i) =
      joinStrategies (S ∪ T) (unionStrategies a a') b := by
    funext i
    by_cases h : i ∈ T
    · have h' : i ∉ S := fun hi => Finset.disjoint_left.1 hST hi h
      rw [joinStrategies_mem _ _ h, joinStrategies_mem _ _ (Finset.mem_union_right S h)]
      simp only [unionStrategies, h', ↓reduceDIte]
    · rw [joinStrategies_notMem _ _ h]
  unfold coalitionReturn
  rw [h1, h2, Finset.sum_union hST]

/-- **Topkis, p. 262** (Von Neumann and Morgenstern): the characteristic function of the max-min
game is superadditive, and `f ∅ = 0`; so the max-min game is a cooperative game. -/
theorem claim_5_6_maxmin_cooperative [Fintype ι] [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g) :
    IsCooperativeGame (maxMinGame g) where
  empty := maxMinGame_empty g
  superadditive S T hST := by
    rw [← le_sub_iff_add_le]
    refine ciSup_le fun a => ?_
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    refine ciSup_le fun a' => ?_
    rw [le_sub_iff_add_le']
    refine le_trans (le_securityLevel fun b => ?_)
      (securityLevel_le_maxMinGame hg (unionStrategies a a'))
    rw [coalitionReturn_union hST]
    exact add_le_add (securityLevel_le hg a _) (securityLevel_le hg a' _)

/-- A coalition and its complement together cannot have more than `0`. -/
theorem maxMinGame_add_compl_le [Fintype ι] {f : Finset ι → ℝ} (hf : IsCooperativeGame f)
    (h0 : f Finset.univ = 0) (S : Finset ι) : f S + f Sᶜ ≤ 0 := by
  have h := hf.superadditive S Sᶜ disjoint_compl_right
  rwa [Finset.union_compl, h0] at h

/-- If `f(S) + f(N \ S) = 0` for all `S`, then no superadditive function that is `0` for all players
is larger than `f`. It is used for the mixed strategies. -/
theorem maxMinGame_eq_of_ge [Fintype ι] {f h : Finset ι → ℝ} (hf : ∀ S, f S + f Sᶜ = 0)
    (hh : IsCooperativeGame h) (h0 : h Finset.univ = 0) (hle : ∀ S, f S ≤ h S) : h = f := by
  funext S
  have h1 := maxMinGame_add_compl_le hh h0 S
  linarith [hf S, hle S, hle Sᶜ]

end Topkis.ActivityGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The max-min game with mixed strategies

Topkis, *Supermodularity and Complementarity*, Section 5.6.2 (p. 262, last paragraph).

The book remarks that its example does not change if the players may use mixed strategies. There are
two readings, and this module treats both, for finite sets of strategies.

* `mixedReturn g`: each player randomizes independently, and `maxMinGame (mixedReturn g)` is the
  max-min game with the expected returns.
* `jointMixedGame g`: player I uses a probability distribution on the joint strategies of the
  coalition, and player II one on the joint strategies of the others, as in the theory of
  two-player zero-sum games.

Both games are cooperative games (`claim_5_6_mixed_cooperative`, `claim_5_6_jointMixed_cooperative`)
and give each coalition at least as much as the game with pure strategies. They are equal to it if
`f(S) + f(N \ S) = 0` for all `S` (`claim_5_6_mixed_eq`, `claim_5_6_jointMixed_eq`), which is the
case in the example. `claim_5_6_jointMixed_value`: for the second game the max-min problem has a
saddle point, so its value is also the min-max value.
-/

namespace Topkis.ActivityGames

open Topkis.ConvexGames

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*}

/-! ### Expectations -/

/-- The probability distributions on a finite set `A`, the mixed strategies if `A` is the set of the
pure ones. -/
def mixedSimplex (A : Type*) [Fintype A] : Set (A → ℝ) :=
  {p | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1}

/-- A pure strategy as a mixed strategy. -/
theorem single_mem_mixedSimplex {A : Type*} [Fintype A] [DecidableEq A] (a : A) :
    Pi.single a 1 ∈ mixedSimplex A := by
  refine ⟨fun b => ?_, by simp⟩
  by_cases h : b = a
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

/-- There are mixed strategies. -/
theorem mixedSimplex_nonempty (A : Type*) [Fintype A] [Nonempty A] : Nonempty (mixedSimplex A) := by
  classical
  exact ⟨⟨Pi.single (Classical.arbitrary A) 1, single_mem_mixedSimplex _⟩⟩

/-- The mixed strategies are a convex set. -/
theorem mixedSimplex_convex (A : Type*) [Fintype A] : Convex ℝ (mixedSimplex A) := by
  intro p hp q hq s t hs ht hst
  refine ⟨fun a => add_nonneg (mul_nonneg hs (hp.1 a)) (mul_nonneg ht (hq.1 a)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hp.2, hq.2, mul_one, mul_one, hst]

/-- The mixed strategies are a compact set. -/
theorem mixedSimplex_isCompact (A : Type*) [Fintype A] : IsCompact (mixedSimplex A) := by
  have h1 : IsCompact (Set.univ.pi fun _ : A => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine h1.of_isClosed_subset ?_ fun p hp a _ => ⟨hp.1 a, ?_⟩
  · have h2 : mixedSimplex A = (⋂ a, {p | 0 ≤ p a}) ∩ {p | ∑ a, p a = 1} := by
      ext p
      simp [mixedSimplex]
    rw [h2]
    exact (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)).inter
      (isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const)
  · rw [← hp.2]
    exact Finset.single_le_sum (fun b _ => hp.1 b) (Finset.mem_univ a)

/-- An average of numbers that are at least `c` where the weight is positive is at least `c`. -/
theorem le_average {A : Type*} [Fintype A] {p : A → ℝ} (hp : p ∈ mixedSimplex A) {F : A → ℝ}
    {c : ℝ} (h : ∀ a, p a ≠ 0 → c ≤ F a) : c ≤ ∑ a, p a * F a := by
  calc c = ∑ a, p a * c := by rw [← Finset.sum_mul, hp.2, one_mul]
    _ ≤ ∑ a, p a * F a := Finset.sum_le_sum fun a _ => by
      by_cases ha : p a = 0
      · simp [ha]
      · exact mul_le_mul_of_nonneg_left (h a ha) (hp.1 a)

/-- An average of numbers with absolute value at most `M` has absolute value at most `M`. -/
theorem abs_average_le {A : Type*} [Fintype A] {p : A → ℝ} (hp : p ∈ mixedSimplex A) {F : A → ℝ}
    {M : ℝ} (h : ∀ a, |F a| ≤ M) : |∑ a, p a * F a| ≤ M := by
  have h1 := le_average hp (F := F) (c := -M) fun a _ => (abs_le.1 (h a)).1
  have h2 := le_average hp (F := fun a => -F a) (c := -M) fun a _ =>
    neg_le_neg (abs_le.1 (h a)).2
  simp only [mul_neg, Finset.sum_neg_distrib] at h2
  exact abs_le.2 ⟨h1, by linarith⟩

/-! ### Independent mixed strategies -/

variable [Fintype ι] [∀ i, Fintype (X i)]

/-- The expected return of player `i` if each player `k` uses the mixed strategy `m k`,
independently of the others. -/
noncomputable def mixedReturn (g : ι → (∀ i, X i) → ℝ) (i : ι) (m : ∀ k, mixedSimplex (X k)) : ℝ :=
  ∑ x : ∀ k, X k, (∏ k, (m k).1 (x k)) * g i x

/-- The probabilities of the joint strategies. -/
theorem mixed_weights (m : ∀ k, mixedSimplex (X k)) :
    (fun x : ∀ k, X k => ∏ k, (m k).1 (x k)) ∈ mixedSimplex (∀ k, X k) := by
  refine ⟨fun x => Finset.prod_nonneg fun k _ => (m k).2.1 _, ?_⟩
  have h := Finset.prod_univ_sum (fun k => (Finset.univ : Finset (X k))) fun k a => (m k).1 a
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  exact Finset.prod_eq_one fun k _ => (m k).2.2

variable {g : ι → (∀ i, X i) → ℝ}

/-- The game with mixed strategies is again a zero-sum game. -/
theorem claim_5_6_mixed_zeroSum (hg : IsZeroSumGame g) : IsZeroSumGame (mixedReturn g) where
  bounded i := by
    obtain ⟨M, hM⟩ := hg.bounded i
    exact ⟨M, fun m => abs_average_le (mixed_weights m) hM⟩
  zero_sum m := by
    unfold mixedReturn
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [← Finset.mul_sum, hg.zero_sum, mul_zero]

/-- The max-min game with mixed strategies is a cooperative game. -/
theorem claim_5_6_mixed_cooperative [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g) :
    IsCooperativeGame (maxMinGame (mixedReturn g)) := by
  have := fun i => mixedSimplex_nonempty (X i)
  exact claim_5_6_maxmin_cooperative (claim_5_6_mixed_zeroSum hg)

/-- With mixed strategies each coalition has at least its value with pure strategies. -/
theorem claim_5_6_mixed_ge [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g) (S : Finset ι) :
    maxMinGame g S ≤ maxMinGame (mixedReturn g) S := by
  classical
  have := fun i => mixedSimplex_nonempty (X i)
  refine ciSup_le fun a => ?_
  refine le_trans (le_securityLevel fun b => ?_) (securityLevel_le_maxMinGame
    (claim_5_6_mixed_zeroSum hg) fun i => ⟨Pi.single (a i) 1, single_mem_mixedSimplex _⟩)
  unfold coalitionReturn mixedReturn
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  refine le_average (mixed_weights _) fun x hx => ?_
  have h1 : joinStrategies S a (fun i => x i) = x := by
    funext i
    by_cases hi : i ∈ S
    · rw [joinStrategies_mem _ _ hi]
      by_contra hne
      refine hx (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
      rw [joinStrategies_mem _ _ hi]
      exact Pi.single_eq_of_ne (Ne.symm hne) _
    · rw [joinStrategies_notMem _ _ hi]
  have h2 := securityLevel_le hg a (fun i => x i)
  unfold coalitionReturn at h2
  rwa [h1] at h2

/-- If the values of each coalition and of its complement sum to zero with pure strategies, then
mixed strategies do not change the characteristic function. -/
theorem claim_5_6_mixed_eq [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g)
    (h : ∀ S, maxMinGame g S + maxMinGame g Sᶜ = 0) :
    maxMinGame (mixedReturn g) = maxMinGame g := by
  have := fun i => mixedSimplex_nonempty (X i)
  exact maxMinGame_eq_of_ge h (claim_5_6_mixed_cooperative hg)
    (claim_5_6_maxmin_univ (claim_5_6_mixed_zeroSum hg)) (claim_5_6_mixed_ge hg)

/-! ### Joint mixed strategies of the coalitions -/

omit [Fintype ι] [∀ i, Fintype (X i)] in
/-- The expected return of player I if player I uses the distribution `p` on the joint strategies of
`S` and player II the distribution `q` on those of the other players. -/
noncomputable def jointReturn (g : ι → (∀ i, X i) → ℝ) (S : Finset ι)
    [Fintype (∀ i : {i // i ∈ S}, X i)] [Fintype (∀ i : {i // i ∉ S}, X i)]
    (p : (∀ i : {i // i ∈ S}, X i) → ℝ) (q : (∀ i : {i // i ∉ S}, X i) → ℝ) : ℝ :=
  ∑ a, p a * ∑ b, q b * coalitionReturn g S a b

/-- The characteristic function of the max-min game if players I and II use mixed strategies. -/
noncomputable def jointMixedGame (g : ι → (∀ i, X i) → ℝ) (S : Finset ι) : ℝ :=
  ⨆ p : mixedSimplex (∀ i : {i // i ∈ S}, X i),
    ⨅ q : mixedSimplex (∀ i : {i // i ∉ S}, X i), jointReturn g S p.1 q.1

variable {S T : Finset ι}

/-- The expected returns of a coalition are bounded. -/
theorem jointReturn_bounded (hg : IsZeroSumGame g) (S : Finset ι) :
    ∃ M, ∀ (p : mixedSimplex (∀ i : {i // i ∈ S}, X i))
      (q : mixedSimplex (∀ i : {i // i ∉ S}, X i)), |jointReturn g S p.1 q.1| ≤ M := by
  obtain ⟨M, hM⟩ := coalitionReturn_bounded hg S
  exact ⟨M, fun p q => abs_average_le p.2 fun a => abs_average_le q.2 fun b => hM a b⟩

/-- A mixed strategy of player I that guarantees `c` shows that the value is at least `c`. -/
theorem le_jointMixedGame [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g)
    (p : mixedSimplex (∀ i : {i // i ∈ S}, X i)) {c : ℝ}
    (h : ∀ q : mixedSimplex (∀ i : {i // i ∉ S}, X i), c ≤ jointReturn g S p.1 q.1) :
    c ≤ jointMixedGame g S := by
  have := mixedSimplex_nonempty (∀ i : {i // i ∉ S}, X i)
  obtain ⟨M, hM⟩ := jointReturn_bounded hg S
  refine (le_ciInf h).trans (le_ciSup (f := fun p : mixedSimplex (∀ i : {i // i ∈ S}, X i) =>
    ⨅ q : mixedSimplex (∀ i : {i // i ∉ S}, X i), jointReturn g S p.1 q.1) ⟨M, ?_⟩ p)
  rintro _ ⟨p', rfl⟩
  obtain ⟨q⟩ := this
  refine (ciInf_le ⟨-M, ?_⟩ q).trans (abs_le.1 (hM p' q)).2
  rintro _ ⟨q', rfl⟩
  exact (abs_le.1 (hM p' q')).1

/-- A mixed strategy of player II that holds player I down to `c` shows that the value is at most
`c`. -/
theorem jointMixedGame_le [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g)
    (q : mixedSimplex (∀ i : {i // i ∉ S}, X i)) {c : ℝ}
    (h : ∀ p : mixedSimplex (∀ i : {i // i ∈ S}, X i), jointReturn g S p.1 q.1 ≤ c) :
    jointMixedGame g S ≤ c := by
  have := mixedSimplex_nonempty (∀ i : {i // i ∈ S}, X i)
  obtain ⟨M, hM⟩ := jointReturn_bounded hg S
  refine ciSup_le fun p => (ciInf_le ⟨-M, ?_⟩ q).trans (h p)
  rintro _ ⟨q', rfl⟩
  exact (abs_le.1 (hM p q')).1

/-- The least expected return of a mixed strategy of player I is attained at pure strategies. -/
theorem iInf_jointReturn_le (hg : IsZeroSumGame g) (p : mixedSimplex (∀ i : {i // i ∈ S}, X i))
    (b : ∀ i : {i // i ∉ S}, X i) :
    ⨅ q : mixedSimplex (∀ i : {i // i ∉ S}, X i), jointReturn g S p.1 q.1 ≤
      ∑ a, p.1 a * coalitionReturn g S a b := by
  classical
  obtain ⟨M, hM⟩ := jointReturn_bounded hg S
  refine (ciInf_le ⟨-M, ?_⟩ ⟨Pi.single b 1, single_mem_mixedSimplex b⟩).trans (le_of_eq ?_)
  · rintro _ ⟨q', rfl⟩
    exact (abs_le.1 (hM p q')).1
  · unfold jointReturn
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb
      simp [Pi.single_eq_of_ne hb]
    · exact fun h => absurd (Finset.mem_univ b) h

/-- The expected return may be computed first over the strategies of player I. -/
theorem jointReturn_comm (g : ι → (∀ i, X i) → ℝ) (S : Finset ι)
    (p : (∀ i : {i // i ∈ S}, X i) → ℝ) (q : (∀ i : {i // i ∉ S}, X i) → ℝ) :
    jointReturn g S p q = ∑ b, q b * ∑ a, p a * coalitionReturn g S a b := by
  unfold jointReturn
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- With mixed strategies of the coalitions each coalition has at least its value with pure
strategies. -/
theorem claim_5_6_jointMixed_ge [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g) (S : Finset ι) :
    maxMinGame g S ≤ jointMixedGame g S := by
  classical
  refine ciSup_le fun a => ?_
  refine le_jointMixedGame hg ⟨Pi.single a 1, single_mem_mixedSimplex a⟩ fun q => ?_
  refine le_average (single_mem_mixedSimplex a) fun a' ha' => ?_
  have h1 : a' = a := by
    by_contra h
    exact ha' (Pi.single_eq_of_ne h _)
  rw [h1]
  exact le_average q.2 fun b _ => securityLevel_le hg a b

omit [Fintype ι] in
/-- The mixed strategy of `S ∪ T` if `S` uses `p` and `T` uses `p'` independently. -/
theorem union_mixed (p : mixedSimplex (∀ i : {i // i ∈ S}, X i))
    (p' : mixedSimplex (∀ i : {i // i ∈ T}, X i)) :
    ∃ P ∈ mixedSimplex (∀ i : {i // i ∈ S ∪ T}, X i), ∀ F : (∀ i : {i // i ∈ S ∪ T}, X i) → ℝ,
      ∑ c, P c * F c = ∑ a, p.1 a * ∑ a', p'.1 a' * F (unionStrategies a a') := by
  classical
  let P : (∀ i : {i // i ∈ S ∪ T}, X i) → ℝ := fun c =>
    ∑ a, p.1 a * ∑ a', p'.1 a' * if unionStrategies a a' = c then 1 else 0
  have hF : ∀ F : (∀ i : {i // i ∈ S ∪ T}, X i) → ℝ,
      ∑ c, P c * F c = ∑ a, p.1 a * ∑ a', p'.1 a' * F (unionStrategies a a') := fun F => by
    simp only [P, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single (unionStrategies a a')]
    · simp [mul_assoc]
    · intro c _ hc
      simp [Ne.symm hc]
    · exact fun h => absurd (Finset.mem_univ _) h
  refine ⟨P, ⟨fun c => ?_, ?_⟩, hF⟩
  · refine Finset.sum_nonneg fun a _ => mul_nonneg (p.2.1 a) (Finset.sum_nonneg fun a' _ =>
      mul_nonneg (p'.2.1 a') ?_)
    split_ifs
    exacts [zero_le_one, le_rfl]
  · have h := hF fun _ => 1
    simp only [mul_one, p'.2.2, p.2.2] at h
    exact h

/-- The max-min game with mixed strategies of the coalitions is a cooperative game: `f ∅ = 0` and
`f` is superadditive (Von Neumann and Morgenstern; Topkis, p. 262). -/
theorem claim_5_6_jointMixed_cooperative [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g) :
    IsCooperativeGame (jointMixedGame g) where
  empty := by
    have h1 := mixedSimplex_nonempty (∀ i : {i // i ∈ (∅ : Finset ι)}, X i)
    have h2 := mixedSimplex_nonempty (∀ i : {i // i ∉ (∅ : Finset ι)}, X i)
    simp [jointMixedGame, jointReturn, coalitionReturn]
  superadditive S T hST := by
    have h1 := mixedSimplex_nonempty (∀ i : {i // i ∈ S}, X i)
    have h2 := mixedSimplex_nonempty (∀ i : {i // i ∈ T}, X i)
    rw [← le_sub_iff_add_le]
    refine ciSup_le fun p => ?_
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    refine ciSup_le fun p' => ?_
    rw [le_sub_iff_add_le']
    obtain ⟨P, hP, hF⟩ := union_mixed (S := S) (T := T) p p'
    refine le_jointMixedGame hg ⟨P, hP⟩ fun q => ?_
    rw [jointReturn_comm]
    refine le_average q.2 fun b _ => ?_
    rw [hF]
    simp only [coalitionReturn_union hST, mul_add, Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      have h3 : ∀ a' : ∀ i : {i // i ∈ T}, X i, ∑ a, p.1 a * (p'.1 a' * coalitionReturn g S a
          fun i => joinStrategies (S ∪ T) (unionStrategies a a') b i) =
          p'.1 a' * ∑ a, p.1 a * coalitionReturn g S a
            fun i => joinStrategies (S ∪ T) (unionStrategies a a') b i := fun a' => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [h3]
      refine le_average p'.2 fun a' _ => ?_
      obtain ⟨a₀⟩ : Nonempty (∀ i : {i // i ∈ S}, X i) := inferInstance
      refine (iInf_jointReturn_le hg p fun i =>
        joinStrategies (S ∪ T) (unionStrategies a₀ a') b i).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 2
      funext i
      exact joinUnion_congr_left a₀ a a' b i.2
    · refine le_average p.2 fun a _ => ?_
      obtain ⟨a₀⟩ : Nonempty (∀ i : {i // i ∈ T}, X i) := inferInstance
      refine (iInf_jointReturn_le hg p' fun i =>
        joinStrategies (S ∪ T) (unionStrategies a a₀) b i).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun a' _ => ?_
      congr 2
      funext i
      exact joinUnion_congr_right a a₀ a' b i.2

/-- The coalition of all players has value `0`. -/
theorem jointMixedGame_univ [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g) :
    jointMixedGame g Finset.univ = 0 := by
  have h1 := mixedSimplex_nonempty (∀ i : {i // i ∈ (Finset.univ : Finset ι)}, X i)
  have h2 := mixedSimplex_nonempty (∀ i : {i // i ∉ (Finset.univ : Finset ι)}, X i)
  have h3 : ∀ a b, coalitionReturn g Finset.univ a b = 0 := fun a b => hg.zero_sum _
  simp [jointMixedGame, jointReturn, h3]

/-- If the values of each coalition and of its complement sum to zero with pure strategies, then
mixed strategies of the coalitions do not change the characteristic function. -/
theorem claim_5_6_jointMixed_eq [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g)
    (h : ∀ S, maxMinGame g S + maxMinGame g Sᶜ = 0) : jointMixedGame g = maxMinGame g :=
  maxMinGame_eq_of_ge h (claim_5_6_jointMixed_cooperative hg) (jointMixedGame_univ hg)
    (claim_5_6_jointMixed_ge hg)

/-- **The value of the two-player zero-sum game** (Topkis, pp. 261-262): with mixed strategies the
max-min problem has a saddle point `(p, q)`, and `f(S)` is the expected return there. So `p`
guarantees `f(S)` to player I, and `q` holds player I down to `f(S)`. -/
theorem claim_5_6_jointMixed_value [∀ i, Nonempty (X i)] (hg : IsZeroSumGame g) (S : Finset ι) :
    ∃ p ∈ mixedSimplex (∀ i : {i // i ∈ S}, X i), ∃ q ∈ mixedSimplex (∀ i : {i // i ∉ S}, X i),
      jointReturn g S p q = jointMixedGame g S ∧
      (∀ q' ∈ mixedSimplex (∀ i : {i // i ∉ S}, X i),
        jointMixedGame g S ≤ jointReturn g S p q') ∧
      ∀ p' ∈ mixedSimplex (∀ i : {i // i ∈ S}, X i),
        jointReturn g S p' q ≤ jointMixedGame g S := by
  obtain ⟨⟨p₀, hp₀⟩⟩ := mixedSimplex_nonempty (∀ i : {i // i ∈ S}, X i)
  obtain ⟨⟨q₀, hq₀⟩⟩ := mixedSimplex_nonempty (∀ i : {i // i ∉ S}, X i)
  have hlin1 : ∀ q, IsLinearMap ℝ fun p => jointReturn g S p q := fun q =>
    ⟨fun x y => by simp only [jointReturn, Pi.add_apply, add_mul, Finset.sum_add_distrib],
      fun c x => by
        simp only [jointReturn, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]⟩
  have hlin2 : ∀ p, IsLinearMap ℝ fun q => jointReturn g S p q := fun p => by
    simp only [jointReturn_comm]
    exact ⟨fun x y => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib],
      fun c x => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]⟩
  have hc1 : ∀ q, Continuous fun p => jointReturn g S p q := fun q => by
    unfold jointReturn
    fun_prop
  have hc2 : ∀ p, Continuous fun q => jointReturn g S p q := fun p => by
    unfold jointReturn
    fun_prop
  have hs1 := mixedSimplex_convex (∀ i : {i // i ∈ S}, X i)
  have hs2 := mixedSimplex_convex (∀ i : {i // i ∉ S}, X i)
  obtain ⟨q, hq, p, hp, hpq⟩ := Sion.exists_isSaddlePointOn (f := fun q p => jointReturn g S p q)
    ⟨q₀, hq₀⟩ hs2 (mixedSimplex_isCompact _)
    (fun p _ => (hc2 p).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun p _ => ((hlin2 p).mk' _).convexOn hs2 |>.quasiconvexOn)
    hs1 ⟨p₀, hp₀⟩ (mixedSimplex_isCompact _)
    (fun q _ => (hc1 q).upperSemicontinuous.upperSemicontinuousOn _)
    (fun q _ => ((hlin1 q).mk' _).concaveOn hs1 |>.quasiconcaveOn)
  have h1 : jointMixedGame g S = jointReturn g S p q := by
    apply le_antisymm
    · exact jointMixedGame_le hg ⟨q, hq⟩ fun p' => hpq q hq p'.1 p'.2
    · exact le_jointMixedGame hg ⟨p, hp⟩ fun q' => hpq q'.1 q'.2 p hp
  refine ⟨p, hp, q, hq, h1.symm, fun q' hq' => ?_, fun p' hp' => ?_⟩
  · rw [h1]
    exact hpq q' hq' p hp
  · rw [h1]
    exact hpq q hq p' hp'

end Topkis.ActivityGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The max-min game need not be convex and its core may be empty

Topkis, *Supermodularity and Complementarity*, Example 5.6.2 (p. 262).

The players `1, 2, 3` of the book are `0, 1, 2 : Fin 3`, and the returns are `0`, `x₁` and `-x₁`.

* `exampleValue`: the characteristic function, computed for all coalitions.
* `exampleGame_eq`: it is the same for all sets of strategies such that the strategies of the first
  player are in `[0, 1]` and include `0` and `1`. The book's finite sets (`example_5_6_2_values`)
  and the sets `[0, 1]` (`claim_5_6_example_interval`) are special cases.
* `example_5_6_2_not_convex`, `example_5_6_2_core_empty`: the conclusions of the example.
* `claim_5_6_example_mixed`, `claim_5_6_example_jointMixed`: mixed strategies change nothing.
-/

namespace Topkis.ActivityGames

open Topkis.SupermodularFunctions Topkis.ConvexGames

/-- The returns of **Example 5.6.2** (Topkis, p. 262), as functions on `ℝ³`: `g₁ = 0`, `g₂ = x₁`
and `g₃ = -x₁`. -/
def exampleReturn (i : Fin 3) (x : Fin 3 → ℝ) : ℝ := (![0, 1, -1] : Fin 3 → ℝ) i * x 0

/-- The three returns in the form of the book. -/
theorem exampleReturn_apply (x : Fin 3 → ℝ) :
    exampleReturn 0 x = 0 ∧ exampleReturn 1 x = x 0 ∧ exampleReturn 2 x = -x 0 := by
  simp [exampleReturn]

/-- **Example 5.6.2** (Topkis, p. 262): each `g i` and each `-g i` is concave, convex, supermodular
and submodular on `ℝ³`. -/
theorem example_5_6_2_well_behaved (i : Fin 3) :
    (ConcaveOn ℝ Set.univ (exampleReturn i) ∧ ConvexOn ℝ Set.univ (exampleReturn i) ∧
      SupermodularOn (exampleReturn i) Set.univ ∧ SubmodularOn (exampleReturn i) Set.univ) ∧
    ConcaveOn ℝ Set.univ (fun x => -exampleReturn i x) ∧
      ConvexOn ℝ Set.univ (fun x => -exampleReturn i x) ∧
      SupermodularOn (fun x => -exampleReturn i x) Set.univ ∧
      SubmodularOn (fun x => -exampleReturn i x) Set.univ := by
  have h1 : ConcaveOn ℝ Set.univ (exampleReturn i) :=
    ⟨convex_univ, fun x _ y _ a b _ _ _ => le_of_eq (by simp [exampleReturn]; ring)⟩
  have h2 : ConvexOn ℝ Set.univ (exampleReturn i) :=
    ⟨convex_univ, fun x _ y _ a b _ _ _ => le_of_eq (by simp [exampleReturn]; ring)⟩
  have h3 : ∀ x y, exampleReturn i x + exampleReturn i y =
      exampleReturn i (x ⊔ y) + exampleReturn i (x ⊓ y) := fun x y => by
    simp only [exampleReturn, Pi.sup_apply, Pi.inf_apply, ← mul_add, max_add_min]
  have h4 : SupermodularOn (exampleReturn i) Set.univ := fun x _ y _ => (h3 x y).le
  have h5 : SubmodularOn (exampleReturn i) Set.univ := fun x _ y _ => by
    linarith [h3 x y]
  refine ⟨⟨h1, h2, h4, h5⟩, h2.neg, h1.neg, h5, fun x _ y _ => ?_⟩
  linarith [h3 x y]

/-- The max-min game of Example 5.6.2 with the sets of strategies `A i`. -/
def exampleGame (A : Fin 3 → Set ℝ) (i : Fin 3) (x : ∀ k, A k) : ℝ :=
  exampleReturn i fun k => (x k : ℝ)

/-- The characteristic function of Example 5.6.2: `1` for `{1, 2}`, `-1` for `{3}`, and `0` for the
other coalitions. -/
def exampleValue (S : Finset (Fin 3)) : ℝ :=
  if S = {0, 1} then 1 else if S = {2} then -1 else 0

/-- The assumptions on the sets of strategies in the example: they are nonempty, and those of the
first player are in `[0, 1]` and include `0` and `1`. -/
structure IsExampleStrategies (A : Fin 3 → Set ℝ) : Prop where
  nonempty : ∀ i, (A i).Nonempty
  zero_mem : (0 : ℝ) ∈ A 0
  one_mem : (1 : ℝ) ∈ A 0
  bounds : ∀ x ∈ A 0, 0 ≤ x ∧ x ≤ 1

variable {A : Fin 3 → Set ℝ}

/-- The example is a zero-sum game with bounded returns. -/
theorem exampleGame_isZeroSumGame (hA : IsExampleStrategies A) :
    IsZeroSumGame (exampleGame A) where
  bounded i := by
    refine ⟨1, fun x => ?_⟩
    obtain ⟨h1, h2⟩ := hA.bounds _ (x 0).2
    unfold exampleGame exampleReturn
    fin_cases i
    · simp
    · simpa [abs_of_nonneg h1] using h2
    · simpa [abs_of_nonneg h1] using h2
  zero_sum x := by
    simp [exampleGame, exampleReturn, Fin.sum_univ_three]

/-- The return of a coalition is a multiple of the strategy of the first player. -/
theorem exampleGame_return (S : Finset (Fin 3)) (a : ∀ i : {i // i ∈ S}, A i)
    (b : ∀ i : {i // i ∉ S}, A i) : coalitionReturn (exampleGame A) S a b =
      ((if 1 ∈ S then 1 else 0) - if 2 ∈ S then 1 else 0) *
        (joinStrategies (X := fun i => A i) S a b 0 : ℝ) := by
  unfold coalitionReturn exampleGame exampleReturn
  rw [← Finset.sum_mul]
  congr 1
  have h : ∀ T : Finset (Fin 3), ∑ i ∈ T, (![0, 1, -1] : Fin 3 → ℝ) i =
      ∑ i, if i ∈ T then (![0, 1, -1] : Fin 3 → ℝ) i else 0 := fun T => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h, Fin.sum_univ_three]
  by_cases h1 : (1 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S <;> simp [h1, h2]

/-- The value of a coalition with the first player: the best multiple. -/
theorem exampleValue_mem {S : Finset (Fin 3)} (h : 0 ∈ S) : exampleValue S =
    max ((if 1 ∈ S then (1 : ℝ) else 0) - if 2 ∈ S then 1 else 0) 0 := by
  have h0 : S ≠ {2} := fun h' => by
    rw [h'] at h
    revert h
    decide
  have h3 : S = {0, 1} ↔ 1 ∈ S ∧ 2 ∉ S := by
    revert S
    decide
  unfold exampleValue
  by_cases h1 : (1 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S <;> simp [h3, h1, h2, h0]

/-- The value of a coalition without the first player: the worst multiple. -/
theorem exampleValue_notMem {S : Finset (Fin 3)} (h : 0 ∉ S) : exampleValue S =
    min ((if 1 ∈ S then (1 : ℝ) else 0) - if 2 ∈ S then 1 else 0) 0 := by
  have h0 : S ≠ {0, 1} := fun h' => by
    rw [h'] at h
    revert h
    decide
  have h3 : S = {2} ↔ 1 ∉ S ∧ 2 ∈ S := by
    revert S
    decide
  unfold exampleValue
  by_cases h1 : (1 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S <;> simp [h3, h1, h2, h0]

/-- **Example 5.6.2** (Topkis, p. 262), general form: the characteristic function is the same for
all sets of strategies that satisfy `IsExampleStrategies`. -/
theorem exampleGame_eq (hA : IsExampleStrategies A) :
    maxMinGame (exampleGame A) = exampleValue := by
  have : ∀ i, Nonempty (A i) := fun i => (hA.nonempty i).to_subtype
  have hmax : ∀ c : ℝ, ∃ z : A 0, c * (z : ℝ) = max c 0 := fun c => by
    rcases le_total 0 c with h | h
    · exact ⟨⟨1, hA.one_mem⟩, by simp [h]⟩
    · exact ⟨⟨0, hA.zero_mem⟩, by simp [h]⟩
  have hmin : ∀ c : ℝ, ∃ z : A 0, c * (z : ℝ) = min c 0 := fun c => by
    rcases le_total 0 c with h | h
    · exact ⟨⟨0, hA.zero_mem⟩, by simp [h]⟩
    · exact ⟨⟨1, hA.one_mem⟩, by simp [h]⟩
  have hle : ∀ (c : ℝ) (z : A 0), min c 0 ≤ c * (z : ℝ) ∧ c * (z : ℝ) ≤ max c 0 := fun c z => by
    obtain ⟨h1, h2⟩ := hA.bounds _ z.2
    rcases le_total 0 c with h | h
    · rw [min_eq_right h, max_eq_left h]
      exact ⟨mul_nonneg h h1, mul_le_of_le_one_right h h2⟩
    · rw [min_eq_left h, max_eq_right h]
      exact ⟨by nlinarith, mul_nonpos_of_nonpos_of_nonneg h h1⟩
  have hx : ∀ z : A 0, ∃ x : ∀ i, A i, x 0 = z := fun z =>
    ⟨Function.update (fun i => Classical.arbitrary (A i)) 0 z, Function.update_self ..⟩
  funext S
  refine maxMinGame_eq (exampleGame_isZeroSumGame hA) ?_ ?_
  · by_cases h : 0 ∈ S
    · obtain ⟨z, hz⟩ := hmax ((if 1 ∈ S then (1 : ℝ) else 0) - if 2 ∈ S then 1 else 0)
      obtain ⟨x, hxz⟩ := hx z
      refine ⟨fun i => x i, fun b => ?_⟩
      rw [exampleGame_return, joinStrategies_mem _ _ h, exampleValue_mem h, hxz, hz]
    · refine ⟨fun i => Classical.arbitrary _, fun b => ?_⟩
      rw [exampleGame_return, exampleValue_notMem h]
      exact (hle _ _).1
  · intro a
    by_cases h : 0 ∈ S
    · refine ⟨fun i => Classical.arbitrary _, ?_⟩
      rw [exampleGame_return, exampleValue_mem h]
      exact (hle _ _).2
    · obtain ⟨z, hz⟩ := hmin ((if 1 ∈ S then (1 : ℝ) else 0) - if 2 ∈ S then 1 else 0)
      obtain ⟨x, hxz⟩ := hx z
      refine ⟨fun i => x i, ?_⟩
      rw [exampleGame_return, joinStrategies_notMem _ _ h, exampleValue_notMem h, hxz, hz]

/-- The values of a coalition and of its complement sum to zero. -/
theorem exampleValue_compl (S : Finset (Fin 3)) : exampleValue S + exampleValue Sᶜ = 0 := by
  have h1 : Sᶜ = {0, 1} ↔ S = {2} := by
    revert S
    decide
  have h2 : Sᶜ = {2} ↔ S = {0, 1} := by
    revert S
    decide
  have h3 : ({2} : Finset (Fin 3)) ≠ {0, 1} := by decide
  unfold exampleValue
  simp only [h1, h2]
  by_cases h4 : S = {0, 1}
  · simp [h4, h3.symm]
  · by_cases h5 : S = {2}
    · simp [h5, h3]
    · simp [h4, h5]

/-! ### The finite sets of the book -/

/-- The finite sets of strategies of Example 5.6.2: `X₁ = {0, 1}` and `X₂ = X₃ = {0}`. -/
noncomputable def exampleFinite : Fin 3 → Finset ℝ := ![{0, 1}, {0}, {0}]

/-- The sets of the book satisfy the assumptions of the general form. -/
theorem exampleFinite_isExampleStrategies : IsExampleStrategies fun i => ↑(exampleFinite i) where
  nonempty i := by fin_cases i <;> simp [exampleFinite]
  zero_mem := by simp [exampleFinite]
  one_mem := by simp [exampleFinite]
  bounds x hx := by
    have h : x = 0 ∨ x = 1 := by simpa [exampleFinite] using hx
    rcases h with h | h <;> simp [h]

/-- The characteristic function of Example 5.6.2, with the finite sets of strategies. -/
noncomputable abbrev exampleFiniteGame : Finset (Fin 3) → ℝ :=
  maxMinGame (exampleGame fun i => ↑(exampleFinite i))

/-- **Example 5.6.2** (Topkis, p. 262): `f({1}) = 0`, `f({1, 2}) = 1`, `f({1, 3}) = 0`,
`f({2, 3}) = 0` and `f({1, 2, 3}) = 0`; also `f({2}) = 0` and `f({3}) = -1`. -/
theorem example_5_6_2_values :
    exampleFiniteGame {0} = 0 ∧ exampleFiniteGame {1} = 0 ∧ exampleFiniteGame {2} = -1 ∧
      exampleFiniteGame {0, 1} = 1 ∧ exampleFiniteGame {0, 2} = 0 ∧
      exampleFiniteGame {1, 2} = 0 ∧ exampleFiniteGame {0, 1, 2} = 0 := by
  have h : exampleFiniteGame = exampleValue := exampleGame_eq exampleFinite_isExampleStrategies
  have e1 : ({0} : Finset (Fin 3)) ≠ {0, 1} ∧ ({0} : Finset (Fin 3)) ≠ {2} := by decide
  have e2 : ({1} : Finset (Fin 3)) ≠ {0, 1} ∧ ({1} : Finset (Fin 3)) ≠ {2} := by decide
  have e3 : ({2} : Finset (Fin 3)) ≠ {0, 1} := by decide
  have e4 : ({0, 2} : Finset (Fin 3)) ≠ {0, 1} ∧ ({0, 2} : Finset (Fin 3)) ≠ {2} := by decide
  have e5 : ({1, 2} : Finset (Fin 3)) ≠ {0, 1} ∧ ({1, 2} : Finset (Fin 3)) ≠ {2} := by decide
  have e6 : ({0, 1, 2} : Finset (Fin 3)) ≠ {0, 1} ∧ ({0, 1, 2} : Finset (Fin 3)) ≠ {2} := by
    decide
  rw [h]
  unfold exampleValue
  simp only [e1.1, e1.2, e2.1, e2.2, e3, e4.1, e4.2, e5.1, e5.2, e6.1, e6.2, ↓reduceIte, and_self]

/-- **Example 5.6.2** (Topkis, p. 262):
`f({1, 2, 3}) + f({1}) - f({1, 2}) - f({1, 3}) = -1 < 0`. -/
theorem example_5_6_2_difference : exampleFiniteGame {0, 1, 2} + exampleFiniteGame {0} -
    exampleFiniteGame {0, 1} - exampleFiniteGame {0, 2} = -1 := by
  obtain ⟨h1, _, _, h2, h3, _, h4⟩ := example_5_6_2_values
  rw [h1, h2, h3, h4]
  norm_num

/-- **Example 5.6.2** (Topkis, p. 262): the characteristic function is not supermodular. -/
theorem example_5_6_2_not_supermodular : ¬ SupermodularOn exampleFiniteGame Set.univ := fun h => by
  have h2 := h (Set.mem_univ {0, 1}) (Set.mem_univ {0, 2})
  have e1 : (({0, 1} : Finset (Fin 3)) ⊔ {0, 2}) = {0, 1, 2} := by decide
  have e2 : (({0, 1} : Finset (Fin 3)) ⊓ {0, 2}) = {0} := by decide
  rw [e1, e2] at h2
  linarith [example_5_6_2_difference]

/-- **Example 5.6.2** (Topkis, p. 262): the max-min game is a cooperative game but need not be a
convex game. -/
theorem example_5_6_2_not_convex :
    IsCooperativeGame exampleFiniteGame ∧ ¬ IsConvexGame exampleFiniteGame := by
  have : ∀ i, Nonempty ((fun i => ↑(exampleFinite i) : Fin 3 → Set ℝ) i) := fun i =>
    (exampleFinite_isExampleStrategies.nonempty i).to_subtype
  exact ⟨claim_5_6_maxmin_cooperative
    (exampleGame_isZeroSumGame exampleFinite_isExampleStrategies),
    fun h => example_5_6_2_not_supermodular h.supermodular⟩

/-- **Example 5.6.2** (Topkis, p. 262): the core is empty. -/
theorem example_5_6_2_core_empty : core exampleFiniteGame = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
  obtain ⟨_, _, _, h01, h02, h12, h⟩ := example_5_6_2_values
  have h2 := hy.2 {0, 1} (Finset.subset_univ _)
  have h3 := hy.2 {0, 2} (Finset.subset_univ _)
  have h4 := hy.2 {1, 2} (Finset.subset_univ _)
  have h5 := hy.1
  have e : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [Fin.sum_univ_three, e, h] at h5
  rw [h01, Finset.sum_pair (by decide)] at h2
  rw [h02, Finset.sum_pair (by decide)] at h3
  rw [h12, Finset.sum_pair (by decide)] at h4
  linarith

/-- **Topkis, p. 258**, for Example 5.6.2: the max-min game is not an activity optimization game
with complementarity, for any lattice of activity vectors. -/
theorem example_5_6_2_no_activity_form {B : Type*} [Lattice B] (g : B × Finset (Fin 3) → ℝ)
    (D : Set (B × Finset (Fin 3))) : ¬ HasComplementaryForm exampleFiniteGame g D :=
  claim_5_6_no_activity_form example_5_6_2_not_convex.1.empty example_5_6_2_not_supermodular g D

/-! ### Other sets of strategies -/

/-- **Topkis, p. 262**: the characteristic function is the same if `X₁ = X₂ = X₃ = [0, 1]`. -/
theorem claim_5_6_example_interval :
    maxMinGame (exampleGame fun _ => Set.Icc 0 1) = exampleFiniteGame := by
  have h : IsExampleStrategies fun _ => Set.Icc (0 : ℝ) 1 :=
    ⟨fun _ => ⟨0, by simp⟩, by simp, by simp, fun _ hx => hx⟩
  exact (exampleGame_eq h).trans (exampleGame_eq exampleFinite_isExampleStrategies).symm

/-- **Topkis, p. 262**: the characteristic function is the same if each player may use a mixed
strategy, independently of the others. -/
theorem claim_5_6_example_mixed :
    maxMinGame (mixedReturn (exampleGame fun i => ↑(exampleFinite i))) = exampleFiniteGame := by
  have : ∀ i, Nonempty ((fun i => ↑(exampleFinite i) : Fin 3 → Set ℝ) i) := fun i =>
    (exampleFinite_isExampleStrategies.nonempty i).to_subtype
  refine claim_5_6_mixed_eq (exampleGame_isZeroSumGame exampleFinite_isExampleStrategies)
    fun S => ?_
  rw [exampleGame_eq exampleFinite_isExampleStrategies]
  exact exampleValue_compl S

/-- **Topkis, p. 262**: the characteristic function is the same if players I and II may use mixed
strategies, that is, distributions on the joint strategies of their members. -/
theorem claim_5_6_example_jointMixed :
    jointMixedGame (exampleGame fun i => ↑(exampleFinite i)) = exampleFiniteGame := by
  have : ∀ i, Nonempty ((fun i => ↑(exampleFinite i) : Fin 3 → Set ℝ) i) := fun i =>
    (exampleFinite_isExampleStrategies.nonempty i).to_subtype
  refine claim_5_6_jointMixed_eq (exampleGame_isZeroSumGame exampleFinite_isExampleStrategies)
    fun S => ?_
  rw [exampleGame_eq exampleFinite_isExampleStrategies]
  exact exampleValue_compl S

end Topkis.ActivityGames

set_option linter.style.longLine false
#print axioms Topkis.ActivityGames.coalitionSet
#print axioms Topkis.ActivityGames.activityGraph
#print axioms Topkis.ActivityGames.charFn
#print axioms Topkis.ActivityGames.optimalLevels
#print axioms Topkis.ActivityGames.IsActivityGame
#print axioms Topkis.ActivityGames.IsActivityGame.mk
#print axioms Topkis.ActivityGames.IsActivityGame.zero_mem
#print axioms Topkis.ActivityGames.IsActivityGame.nonneg
#print axioms Topkis.ActivityGames.IsActivityGame.bddAbove
#print axioms Topkis.ActivityGames.IsActivityGame.zero_return
#print axioms Topkis.ActivityGames.IsActivityGame.public_return
#print axioms Topkis.ActivityGames.IsPlayable
#print axioms Topkis.ActivityGames.IsPlayable.mk
#print axioms Topkis.ActivityGames.IsPlayable.compact
#print axioms Topkis.ActivityGames.IsPlayable.usc
#print axioms Topkis.ActivityGames.IsComplementaryActivityGame
#print axioms Topkis.ActivityGames.IsComplementaryActivityGame.mk
#print axioms Topkis.ActivityGames.IsComplementaryActivityGame.game
#print axioms Topkis.ActivityGames.IsComplementaryActivityGame.sublattice
#print axioms Topkis.ActivityGames.IsComplementaryActivityGame.supermodular
#print axioms Topkis.ActivityGames.claim_5_4_zero_feasible
#print axioms Topkis.ActivityGames.claim_5_4_nonempty
#print axioms Topkis.ActivityGames.coalitionSet_mono
#print axioms Topkis.ActivityGames.coalitionSet_univ
#print axioms Topkis.ActivityGames.coalitionSet_eq_zero
#print axioms Topkis.ActivityGames.coalitionSet_sup_inf
#print axioms Topkis.ActivityGames.claim_5_4_graph_sublattice
#print axioms Topkis.ActivityGames.coalitionSet_isSublattice
#print axioms Topkis.ActivityGames.claim_5_4_feasible_increasing
#print axioms Topkis.ActivityGames.claim_5_4_finite
#print axioms Topkis.ActivityGames.claim_5_4_bounded_iff
#print axioms Topkis.ActivityGames.le_charFn
#print axioms Topkis.ActivityGames.claim_5_4_empty
#print axioms Topkis.ActivityGames.claim_5_4_empty_iff
#print axioms Topkis.ActivityGames.coalitionSet_isCompact
#print axioms Topkis.ActivityGames.IsPlayable.bddAbove
#print axioms Topkis.ActivityGames.claim_5_4_optimal_exists
#print axioms Topkis.ActivityGames.charFn_eq_of_optimal
#print axioms Topkis.ActivityGames.claim_5_4_attained
#print axioms Topkis.ActivityGames.claim_5_4_complementarity
#print axioms Topkis.ActivityGames.claim_5_4_separable
#print axioms Topkis.ActivityGames.charFn_add_le
#print axioms Topkis.ActivityGames.theorem_5_4_1
#print axioms Topkis.ActivityGames.claim_5_4_superadditive
#print axioms Topkis.ActivityGames.optimalLevels_inducedLE
#print axioms Topkis.ActivityGames.theorem_5_4_2
#print axioms Topkis.ActivityGames.theorem_5_4_2_playable
#print axioms Topkis.ActivityGames.claim_5_4_reduced_domain
#print axioms Topkis.ActivityGames.claim_5_4_reduced_value
#print axioms Topkis.ActivityGames.claim_5_4_greedy_step
#print axioms Topkis.ActivityGames.claim_5_4_population_monotonic
#print axioms Topkis.ActivityGames.crowdingReturn
#print axioms Topkis.ActivityGames.claim_5_4_superadditive_printed_false
#print axioms Topkis.ActivityGames.IsActivityParameter
#print axioms Topkis.ActivityGames.IsSupermodularParameter
#print axioms Topkis.ActivityGames.activityParameter_iff
#print axioms Topkis.ActivityGames.claim_5_4_parameter_meaning
#print axioms Topkis.ActivityGames.claim_5_4_joint_increasing
#print axioms Topkis.ActivityGames.theorem_5_4_3
#print axioms Topkis.ActivityGames.theorem_5_4_3_playable
#print axioms Topkis.ActivityGames.theorem_5_4_4
#print axioms Topkis.ActivityGames.corollary_5_4_1
#print axioms Topkis.ActivityGames.corollary_5_4_1_extremePoints
#print axioms Topkis.ActivityGames.theorem_5_4_5
#print axioms Topkis.ActivityGames.claim_5_4_statics
#print axioms Topkis.ActivityGames.claim_5_4_parameter_statics
#print axioms Topkis.ActivityGames.tool_usc_neg
#print axioms Topkis.ActivityGames.tool_chain
#print axioms Topkis.ActivityGames.tool_sum_compl
#print axioms Topkis.ActivityGames.tool_sum_compl_anti
#print axioms Topkis.ActivityGames.tool_sum_cancel
#print axioms Topkis.ActivityGames.tool_sum_zero
#print axioms Topkis.ActivityGames.tool_sSup_image_eq
#print axioms Topkis.ActivityGames.tool_box_sublattice
#print axioms Topkis.ActivityGames.procurementReturn
#print axioms Topkis.ActivityGames.IsProcurementModel
#print axioms Topkis.ActivityGames.IsProcurementModel.mk
#print axioms Topkis.ActivityGames.IsProcurementModel.zero_mem
#print axioms Topkis.ActivityGames.IsProcurementModel.nonneg
#print axioms Topkis.ActivityGames.IsProcurementModel.input_nonneg
#print axioms Topkis.ActivityGames.IsProcurementModel.cost_zero
#print axioms Topkis.ActivityGames.IsProcurementModel.bddAbove
#print axioms Topkis.ActivityGames.procurementReturn_eq
#print axioms Topkis.ActivityGames.coalitionSet_some_apply
#print axioms Topkis.ActivityGames.claim_5_5_2_game
#print axioms Topkis.ActivityGames.claim_5_5_2_charFn
#print axioms Topkis.ActivityGames.claim_5_5_2_playable
#print axioms Topkis.ActivityGames.claim_5_5_2_complementarity
#print axioms Topkis.ActivityGames.claim_5_5_2_statics
#print axioms Topkis.ActivityGames.claim_5_5_2_parameter
#print axioms Topkis.ActivityGames.claim_5_5_2_parameter_statics
#print axioms Topkis.ActivityGames.claim_5_5_2_supermodular
#print axioms Topkis.ActivityGames.claim_5_5_2_supermodular_charFn
#print axioms Topkis.ActivityGames.tool_component
#print axioms Topkis.ActivityGames.claim_5_5_2_separate_components
#print axioms Topkis.ActivityGames.discountCost
#print axioms Topkis.ActivityGames.discountCost_concave
#print axioms Topkis.ActivityGames.procurementInstance_model
#print axioms Topkis.ActivityGames.procurementInstance_statics
#print axioms Topkis.ActivityGames.procurementInstance_values
#print axioms Topkis.ActivityGames.welfareOwner
#print axioms Topkis.ActivityGames.publicGoods
#print axioms Topkis.ActivityGames.privateGoods
#print axioms Topkis.ActivityGames.welfareSet
#print axioms Topkis.ActivityGames.welfareReturn
#print axioms Topkis.ActivityGames.IsWelfareModel
#print axioms Topkis.ActivityGames.IsWelfareModel.mk
#print axioms Topkis.ActivityGames.IsWelfareModel.zero_mem_public
#print axioms Topkis.ActivityGames.IsWelfareModel.zero_mem
#print axioms Topkis.ActivityGames.IsWelfareModel.nonneg_public
#print axioms Topkis.ActivityGames.IsWelfareModel.nonneg
#print axioms Topkis.ActivityGames.IsWelfareModel.public_cost_nonneg
#print axioms Topkis.ActivityGames.IsWelfareModel.public_cost_zero
#print axioms Topkis.ActivityGames.IsWelfareModel.private_cost_zero
#print axioms Topkis.ActivityGames.IsWelfareModel.utility_zero
#print axioms Topkis.ActivityGames.IsWelfareModel.bddAbove
#print axioms Topkis.ActivityGames.coalitionSet_welfare_apply
#print axioms Topkis.ActivityGames.welfareReturn_eq
#print axioms Topkis.ActivityGames.claim_5_5_1_game
#print axioms Topkis.ActivityGames.claim_5_5_1_charFn
#print axioms Topkis.ActivityGames.welfareSet_isCompact
#print axioms Topkis.ActivityGames.publicGoods_continuous
#print axioms Topkis.ActivityGames.privateGoods_continuous
#print axioms Topkis.ActivityGames.privateGoods_sum_nonneg
#print axioms Topkis.ActivityGames.claim_5_5_1_playable
#print axioms Topkis.ActivityGames.claim_5_5_1_cost_condition
#print axioms Topkis.ActivityGames.cost_of_sum_submodular
#print axioms Topkis.ActivityGames.claim_5_5_1_complementarity
#print axioms Topkis.ActivityGames.claim_5_5_1_statics
#print axioms Topkis.ActivityGames.claim_5_5_1_consumption_bounds
#print axioms Topkis.ActivityGames.claim_5_5_1_marginal_cost
#print axioms Topkis.ActivityGames.claim_5_5_1_scope
#print axioms Topkis.ActivityGames.claim_5_5_1_returns_to_scale
#print axioms Topkis.ActivityGames.claim_5_5_1_marginal_utility
#print axioms Topkis.ActivityGames.claim_5_5_1_parameter
#print axioms Topkis.ActivityGames.claim_5_5_1_parameter_statics
#print axioms Topkis.ActivityGames.claim_5_5_1_supermodular
#print axioms Topkis.ActivityGames.claim_5_5_1_supermodular_charFn
#print axioms Topkis.ActivityGames.welfareInstance_model
#print axioms Topkis.ActivityGames.welfareInstance_supermodular
#print axioms Topkis.ActivityGames.welfareInstance_statics
#print axioms Topkis.ActivityGames.welfareInstance_values
#print axioms Topkis.ActivityGames.investmentSet
#print axioms Topkis.ActivityGames.investmentReturn
#print axioms Topkis.ActivityGames.IsInvestmentModel
#print axioms Topkis.ActivityGames.IsInvestmentModel.mk
#print axioms Topkis.ActivityGames.IsInvestmentModel.zero_mem_investment
#print axioms Topkis.ActivityGames.IsInvestmentModel.zero_mem
#print axioms Topkis.ActivityGames.IsInvestmentModel.nonneg_investment
#print axioms Topkis.ActivityGames.IsInvestmentModel.nonneg
#print axioms Topkis.ActivityGames.IsInvestmentModel.cost_nonneg
#print axioms Topkis.ActivityGames.IsInvestmentModel.cost_zero
#print axioms Topkis.ActivityGames.IsInvestmentModel.bddAbove
#print axioms Topkis.ActivityGames.coalitionSet_id_apply
#print axioms Topkis.ActivityGames.investmentSet_none
#print axioms Topkis.ActivityGames.investmentSet_some
#print axioms Topkis.ActivityGames.investmentReturn_eq
#print axioms Topkis.ActivityGames.claim_5_5_3_game
#print axioms Topkis.ActivityGames.claim_5_5_3_charFn
#print axioms Topkis.ActivityGames.claim_5_5_3_playable
#print axioms Topkis.ActivityGames.claim_5_5_3_complementarity
#print axioms Topkis.ActivityGames.claim_5_5_3_marginal_cost
#print axioms Topkis.ActivityGames.claim_5_5_3_statics
#print axioms Topkis.ActivityGames.claim_5_5_3_parameter
#print axioms Topkis.ActivityGames.claim_5_5_3_parameter_statics
#print axioms Topkis.ActivityGames.claim_5_5_3_supermodular
#print axioms Topkis.ActivityGames.claim_5_5_3_supermodular_charFn
#print axioms Topkis.ActivityGames.investmentInstance_model
#print axioms Topkis.ActivityGames.investmentInstance_submodular
#print axioms Topkis.ActivityGames.investmentInstance_statics
#print axioms Topkis.ActivityGames.investmentInstance_values
#print axioms Topkis.ActivityGames.selectionLevels
#print axioms Topkis.ActivityGames.levels
#print axioms Topkis.ActivityGames.available
#print axioms Topkis.ActivityGames.selectionReturn
#print axioms Topkis.ActivityGames.IsSelectionModel
#print axioms Topkis.ActivityGames.IsSelectionModel.mk
#print axioms Topkis.ActivityGames.IsSelectionModel.cost_nonneg
#print axioms Topkis.ActivityGames.IsSelectionModel.public_profit
#print axioms Topkis.ActivityGames.mem_available
#print axioms Topkis.ActivityGames.available_mono
#print axioms Topkis.ActivityGames.available_inter
#print axioms Topkis.ActivityGames.available_union
#print axioms Topkis.ActivityGames.levels_empty
#print axioms Topkis.ActivityGames.levels_mem
#print axioms Topkis.ActivityGames.levels_sup
#print axioms Topkis.ActivityGames.levels_inf
#print axioms Topkis.ActivityGames.levels_le
#print axioms Topkis.ActivityGames.exists_levels
#print axioms Topkis.ActivityGames.claim_5_5_4_selections
#print axioms Topkis.ActivityGames.levels_mem_coalitionSet
#print axioms Topkis.ActivityGames.selectionReturn_levels
#print axioms Topkis.ActivityGames.claim_5_5_4_optimal
#print axioms Topkis.ActivityGames.claim_5_5_4_charFn
#print axioms Topkis.ActivityGames.selectionLevels_isCompact
#print axioms Topkis.ActivityGames.claim_5_5_4_playable
#print axioms Topkis.ActivityGames.claim_5_5_4_game
#print axioms Topkis.ActivityGames.claim_5_5_4_profit_supermodular
#print axioms Topkis.ActivityGames.claim_5_5_4_complementarity
#print axioms Topkis.ActivityGames.claim_5_5_4_statics
#print axioms Topkis.ActivityGames.sum_le_positive
#print axioms Topkis.ActivityGames.edgeCapacity_nonneg
#print axioms Topkis.ActivityGames.penalizedReturns
#print axioms Topkis.ActivityGames.penalized_optimal
#print axioms Topkis.ActivityGames.claim_5_5_4_min_cut
#print axioms Topkis.ActivityGames.claim_5_5_4_parameter
#print axioms Topkis.ActivityGames.claim_5_5_4_parameter_statics
#print axioms Topkis.ActivityGames.claim_5_5_4_supermodular
#print axioms Topkis.ActivityGames.claim_5_5_4_supermodular_charFn
#print axioms Topkis.ActivityGames.claim_5_5_4_separate_components
#print axioms Topkis.ActivityGames.claim_5_5_4_returns
#print axioms Topkis.ActivityGames.claim_5_5_4_returns_not_lattice
#print axioms Topkis.ActivityGames.tradingOwner
#print axioms Topkis.ActivityGames.tradingReturns
#print axioms Topkis.ActivityGames.tradingCosts
#print axioms Topkis.ActivityGames.tradingReturn_eq
#print axioms Topkis.ActivityGames.trading_term_le
#print axioms Topkis.ActivityGames.claim_5_5_4_trading
#print axioms Topkis.ActivityGames.memberReturns
#print axioms Topkis.ActivityGames.memberCosts
#print axioms Topkis.ActivityGames.membershipNetwork
#print axioms Topkis.ActivityGames.memberCut
#print axioms Topkis.ActivityGames.claim_5_5_4_network
#print axioms Topkis.ActivityGames.coreGap
#print axioms Topkis.ActivityGames.coreGap_eq
#print axioms Topkis.ActivityGames.coreGap_available
#print axioms Topkis.ActivityGames.coreGap_empty
#print axioms Topkis.ActivityGames.coreGap_le
#print axioms Topkis.ActivityGames.claim_5_5_4_gap_value
#print axioms Topkis.ActivityGames.claim_5_5_4_accept_iff
#print axioms Topkis.ActivityGames.claim_5_5_4_core_iff
#print axioms Topkis.ActivityGames.memberProfit_eq
#print axioms Topkis.ActivityGames.claim_5_5_4_cut_capacity
#print axioms Topkis.ActivityGames.claim_5_5_4_cuts
#print axioms Topkis.ActivityGames.claim_5_5_4_cut_iff
#print axioms Topkis.ActivityGames.claim_5_5_4_gap_nonneg
#print axioms Topkis.ActivityGames.theorem_5_5_1
#print axioms Topkis.ActivityGames.theorem_5_5_1_iff
#print axioms Topkis.ActivityGames.claim_5_5_4_cut_exists
#print axioms Topkis.ActivityGames.claim_5_5_4_trading_membership
#print axioms Topkis.ActivityGames.wasteSet
#print axioms Topkis.ActivityGames.wasteReturn
#print axioms Topkis.ActivityGames.IsWasteModel
#print axioms Topkis.ActivityGames.IsWasteModel.mk
#print axioms Topkis.ActivityGames.IsWasteModel.waste_nonneg
#print axioms Topkis.ActivityGames.IsWasteModel.treatment_zero
#print axioms Topkis.ActivityGames.IsWasteModel.bddAbove
#print axioms Topkis.ActivityGames.untreated_mem
#print axioms Topkis.ActivityGames.wasteReturn_eq
#print axioms Topkis.ActivityGames.claim_5_5_5_game
#print axioms Topkis.ActivityGames.claim_5_5_5_charFn
#print axioms Topkis.ActivityGames.claim_5_5_5_playable
#print axioms Topkis.ActivityGames.claim_5_5_5_complementarity
#print axioms Topkis.ActivityGames.claim_5_5_5_statics
#print axioms Topkis.ActivityGames.claim_5_5_5_parameter
#print axioms Topkis.ActivityGames.claim_5_5_5_parameter_statics
#print axioms Topkis.ActivityGames.claim_5_5_5_supermodular
#print axioms Topkis.ActivityGames.claim_5_5_5_supermodular_charFn
#print axioms Topkis.ActivityGames.claim_5_5_5_parameter_constant
#print axioms Topkis.ActivityGames.wasteLinear_model
#print axioms Topkis.ActivityGames.claim_5_5_5_linear
#print axioms Topkis.ActivityGames.claim_5_5_5_linear_values
#print axioms Topkis.ActivityGames.wasteInstance_statics
#print axioms Topkis.ActivityGames.HasComplementaryForm
#print axioms Topkis.ActivityGames.HasComplementaryForm.mk
#print axioms Topkis.ActivityGames.HasComplementaryForm.sublattice
#print axioms Topkis.ActivityGames.HasComplementaryForm.supermodular
#print axioms Topkis.ActivityGames.HasComplementaryForm.feasible
#print axioms Topkis.ActivityGames.HasComplementaryForm.value
#print axioms Topkis.ActivityGames.design_convex_of_supremum
#print axioms Topkis.ActivityGames.claim_5_6_no_activity_form
#print axioms Topkis.ActivityGames.hasComplementaryForm_instance
#print axioms Topkis.ActivityGames.NetworkDesign
#print axioms Topkis.ActivityGames.NetworkDesign.mk
#print axioms Topkis.ActivityGames.NetworkDesign.tail
#print axioms Topkis.ActivityGames.NetworkDesign.head
#print axioms Topkis.ActivityGames.NetworkDesign.origin
#print axioms Topkis.ActivityGames.NetworkDesign.dest
#print axioms Topkis.ActivityGames.NetworkDesign.demand
#print axioms Topkis.ActivityGames.NetworkDesign.ret
#print axioms Topkis.ActivityGames.NetworkDesign.cost
#print axioms Topkis.ActivityGames.IsRoute
#print axioms Topkis.ActivityGames.NetworkDesign.paths
#print axioms Topkis.ActivityGames.IsNetworkDesign
#print axioms Topkis.ActivityGames.IsNetworkDesign.mk
#print axioms Topkis.ActivityGames.IsNetworkDesign.demand_pos
#print axioms Topkis.ActivityGames.IsNetworkDesign.cost_concave
#print axioms Topkis.ActivityGames.IsNetworkDesign.cost_mono
#print axioms Topkis.ActivityGames.IsNetworkDesign.cost_zero
#print axioms Topkis.ActivityGames.IsNetworkDesign.paths_nonempty
#print axioms Topkis.ActivityGames.edgeLoad
#print axioms Topkis.ActivityGames.pathCost
#print axioms Topkis.ActivityGames.pathChoices
#print axioms Topkis.ActivityGames.minCost
#print axioms Topkis.ActivityGames.designGame
#print axioms Topkis.ActivityGames.design_paths_finite
#print axioms Topkis.ActivityGames.edgeLoad_congr
#print axioms Topkis.ActivityGames.pathCost_congr
#print axioms Topkis.ActivityGames.claim_5_6_design_attained
#print axioms Topkis.ActivityGames.design_concave_increment
#print axioms Topkis.ActivityGames.claim_5_6_design_marginal_cost
#print axioms Topkis.ActivityGames.design_concave_submodular
#print axioms Topkis.ActivityGames.pathCost_submodular
#print axioms Topkis.ActivityGames.pathCost_empty
#print axioms Topkis.ActivityGames.minCost_empty
#print axioms Topkis.ActivityGames.minCost_union_le
#print axioms Topkis.ActivityGames.claim_5_6_design_cooperative
#print axioms Topkis.ActivityGames.minCost_single
#print axioms Topkis.ActivityGames.claim_5_6_design_single_formula
#print axioms Topkis.ActivityGames.claim_5_6_design_single_path
#print axioms Topkis.ActivityGames.route_suffix
#print axioms Topkis.ActivityGames.route_simple
#print axioms Topkis.ActivityGames.route_concat
#print axioms Topkis.ActivityGames.route_head_notMem
#print axioms Topkis.ActivityGames.netOut
#print axioms Topkis.ActivityGames.netOut_add
#print axioms Topkis.ActivityGames.netOut_smul
#print axioms Topkis.ActivityGames.netOut_sub
#print axioms Topkis.ActivityGames.pathVector
#print axioms Topkis.ActivityGames.pathVector_nonneg
#print axioms Topkis.ActivityGames.netOut_single
#print axioms Topkis.ActivityGames.netOut_pathVector
#print axioms Topkis.ActivityGames.circulation_eq_zero
#print axioms Topkis.ActivityGames.flow_support_route
#print axioms Topkis.ActivityGames.flow_decomposition
#print axioms Topkis.ActivityGames.IsShipment
#print axioms Topkis.ActivityGames.IsShipment.mk
#print axioms Topkis.ActivityGames.IsShipment.nonneg
#print axioms Topkis.ActivityGames.IsShipment.balance
#print axioms Topkis.ActivityGames.Accommodates
#print axioms Topkis.ActivityGames.coalitionFlows
#print axioms Topkis.ActivityGames.flowCost
#print axioms Topkis.ActivityGames.isShipment_path
#print axioms Topkis.ActivityGames.isShipment_convex
#print axioms Topkis.ActivityGames.isShipment_decomposition
#print axioms Topkis.ActivityGames.pathCost_eq_flowCost
#print axioms Topkis.ActivityGames.flowCost_concaveOn
#print axioms Topkis.ActivityGames.exists_paths_le_flow
#print axioms Topkis.ActivityGames.claim_5_6_design_problem
#print axioms Topkis.ActivityGames.isShipment_extremePoints
#print axioms Topkis.ActivityGames.claim_5_6_design_extreme
#print axioms Topkis.ActivityGames.claim_5_6_design_extreme_optimal
#print axioms Topkis.ActivityGames.hubEdges
#print axioms Topkis.ActivityGames.HubEdge
#print axioms Topkis.ActivityGames.hubOrigin
#print axioms Topkis.ActivityGames.hubNetwork
#print axioms Topkis.ActivityGames.hubPath
#print axioms Topkis.ActivityGames.hubPath_mem
#print axioms Topkis.ActivityGames.hubNetwork_isNetworkDesign
#print axioms Topkis.ActivityGames.route_cut
#print axioms Topkis.ActivityGames.hub_cost_ge
#print axioms Topkis.ActivityGames.hub_pathCost_ge
#print axioms Topkis.ActivityGames.hub_cost_one
#print axioms Topkis.ActivityGames.hub_cost_two
#print axioms Topkis.ActivityGames.hub_path_edges
#print axioms Topkis.ActivityGames.hub_edge_ne
#print axioms Topkis.ActivityGames.hub_origin_ne
#print axioms Topkis.ActivityGames.hub_two_le
#print axioms Topkis.ActivityGames.hub_cost_single_ge
#print axioms Topkis.ActivityGames.hub_cost_pair_ge
#print axioms Topkis.ActivityGames.hub_extra_edge
#print axioms Topkis.ActivityGames.hub_cost_all_ge
#print axioms Topkis.ActivityGames.hub_pathCost_eq
#print axioms Topkis.ActivityGames.hub_minCost_eq
#print axioms Topkis.ActivityGames.example_5_6_1_costs
#print axioms Topkis.ActivityGames.hubGame
#print axioms Topkis.ActivityGames.example_5_6_1_difference
#print axioms Topkis.ActivityGames.example_5_6_1_not_supermodular
#print axioms Topkis.ActivityGames.example_5_6_1_not_convex
#print axioms Topkis.ActivityGames.example_5_6_1_core_empty
#print axioms Topkis.ActivityGames.example_5_6_1_no_activity_form
#print axioms Topkis.ActivityGames.claim_5_6_design_single_instance
#print axioms Topkis.ActivityGames.joinStrategies
#print axioms Topkis.ActivityGames.coalitionReturn
#print axioms Topkis.ActivityGames.securityLevel
#print axioms Topkis.ActivityGames.maxMinGame
#print axioms Topkis.ActivityGames.IsZeroSumGame
#print axioms Topkis.ActivityGames.IsZeroSumGame.mk
#print axioms Topkis.ActivityGames.IsZeroSumGame.bounded
#print axioms Topkis.ActivityGames.IsZeroSumGame.zero_sum
#print axioms Topkis.ActivityGames.isZeroSumGame_of_finite
#print axioms Topkis.ActivityGames.joinStrategies_mem
#print axioms Topkis.ActivityGames.joinStrategies_notMem
#print axioms Topkis.ActivityGames.joinStrategies_restrict
#print axioms Topkis.ActivityGames.claim_5_6_maxmin_opponent
#print axioms Topkis.ActivityGames.coalitionReturn_bounded
#print axioms Topkis.ActivityGames.securityLevel_le
#print axioms Topkis.ActivityGames.le_securityLevel
#print axioms Topkis.ActivityGames.securityLevel_le_maxMinGame
#print axioms Topkis.ActivityGames.maxMinGame_eq
#print axioms Topkis.ActivityGames.claim_5_6_maxmin_attained
#print axioms Topkis.ActivityGames.maxMinGame_empty
#print axioms Topkis.ActivityGames.claim_5_6_maxmin_univ
#print axioms Topkis.ActivityGames.unionStrategies
#print axioms Topkis.ActivityGames.joinUnion_congr_left
#print axioms Topkis.ActivityGames.joinUnion_congr_right
#print axioms Topkis.ActivityGames.coalitionReturn_union
#print axioms Topkis.ActivityGames.claim_5_6_maxmin_cooperative
#print axioms Topkis.ActivityGames.maxMinGame_add_compl_le
#print axioms Topkis.ActivityGames.maxMinGame_eq_of_ge
#print axioms Topkis.ActivityGames.mixedSimplex
#print axioms Topkis.ActivityGames.single_mem_mixedSimplex
#print axioms Topkis.ActivityGames.mixedSimplex_nonempty
#print axioms Topkis.ActivityGames.mixedSimplex_convex
#print axioms Topkis.ActivityGames.mixedSimplex_isCompact
#print axioms Topkis.ActivityGames.le_average
#print axioms Topkis.ActivityGames.abs_average_le
#print axioms Topkis.ActivityGames.mixedReturn
#print axioms Topkis.ActivityGames.mixed_weights
#print axioms Topkis.ActivityGames.claim_5_6_mixed_zeroSum
#print axioms Topkis.ActivityGames.claim_5_6_mixed_cooperative
#print axioms Topkis.ActivityGames.claim_5_6_mixed_ge
#print axioms Topkis.ActivityGames.claim_5_6_mixed_eq
#print axioms Topkis.ActivityGames.jointReturn
#print axioms Topkis.ActivityGames.jointMixedGame
#print axioms Topkis.ActivityGames.jointReturn_bounded
#print axioms Topkis.ActivityGames.le_jointMixedGame
#print axioms Topkis.ActivityGames.jointMixedGame_le
#print axioms Topkis.ActivityGames.iInf_jointReturn_le
#print axioms Topkis.ActivityGames.jointReturn_comm
#print axioms Topkis.ActivityGames.claim_5_6_jointMixed_ge
#print axioms Topkis.ActivityGames.union_mixed
#print axioms Topkis.ActivityGames.claim_5_6_jointMixed_cooperative
#print axioms Topkis.ActivityGames.jointMixedGame_univ
#print axioms Topkis.ActivityGames.claim_5_6_jointMixed_eq
#print axioms Topkis.ActivityGames.claim_5_6_jointMixed_value
#print axioms Topkis.ActivityGames.exampleReturn
#print axioms Topkis.ActivityGames.exampleReturn_apply
#print axioms Topkis.ActivityGames.example_5_6_2_well_behaved
#print axioms Topkis.ActivityGames.exampleGame
#print axioms Topkis.ActivityGames.exampleValue
#print axioms Topkis.ActivityGames.IsExampleStrategies
#print axioms Topkis.ActivityGames.IsExampleStrategies.mk
#print axioms Topkis.ActivityGames.IsExampleStrategies.nonempty
#print axioms Topkis.ActivityGames.IsExampleStrategies.zero_mem
#print axioms Topkis.ActivityGames.IsExampleStrategies.one_mem
#print axioms Topkis.ActivityGames.IsExampleStrategies.bounds
#print axioms Topkis.ActivityGames.exampleGame_isZeroSumGame
#print axioms Topkis.ActivityGames.exampleGame_return
#print axioms Topkis.ActivityGames.exampleValue_mem
#print axioms Topkis.ActivityGames.exampleValue_notMem
#print axioms Topkis.ActivityGames.exampleGame_eq
#print axioms Topkis.ActivityGames.exampleValue_compl
#print axioms Topkis.ActivityGames.exampleFinite
#print axioms Topkis.ActivityGames.exampleFinite_isExampleStrategies
#print axioms Topkis.ActivityGames.exampleFiniteGame
#print axioms Topkis.ActivityGames.example_5_6_2_values
#print axioms Topkis.ActivityGames.example_5_6_2_difference
#print axioms Topkis.ActivityGames.example_5_6_2_not_supermodular
#print axioms Topkis.ActivityGames.example_5_6_2_not_convex
#print axioms Topkis.ActivityGames.example_5_6_2_core_empty
#print axioms Topkis.ActivityGames.example_5_6_2_no_activity_form
#print axioms Topkis.ActivityGames.claim_5_6_example_interval
#print axioms Topkis.ActivityGames.claim_5_6_example_mixed
#print axioms Topkis.ActivityGames.claim_5_6_example_jointMixed
