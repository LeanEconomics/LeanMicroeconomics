/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.Fintype.Powerset
import TopkisComparativeStatics.IncreasingSelections
import TopkisConvexGames.CoreExtremePoints
import TopkisConvexGames.ParameterGames
import TopkisSupermodularFunctions.IncreasingDifferences
import TopkisSupermodularFunctions.Preservation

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
