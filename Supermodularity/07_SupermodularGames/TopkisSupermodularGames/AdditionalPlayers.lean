/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisSupermodularGames.EquilibriumExistence

/-!
# Games with additional players: Theorem 4.2.3

Topkis, *Supermodularity and Complementarity*, p. 184. In the game `N'` the players of `N \ N'` keep
their strategies in the least element `x'` of `S`. If more players are included, then the greatest
and the least equilibrium points increase, for the players of the smaller game.

* `Game.subgame G M x'` is the game `(N', S^{N'}, {fᵢ^{N'}})` with the set of players `N' = M`.
* `Game.frozen G M x'` is the game of the book's proof with all players of `N`, in which the players
  outside `M` have the single strategy `x'ᵢ`.

The theorem holds as printed, also under conditions at feasible points only
(`theorem_4_2_3_feasible`), and for quasisupermodular games with an arbitrary set of players when
`S` is a product (`theorem_4_2_3_quasi`). The set `N'` may be empty.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

namespace Game

variable {ι : Type*} {X : ι → Type*}

open Classical in
/-- The joint strategy `(x_{N'}, x'_{N \ N'})`. -/
noncomputable def extend (M : Set ι) (x' : ∀ i, X i) (x : ∀ i : M, X i) : ∀ i, X i :=
  fun i => if h : i ∈ M then x ⟨i, h⟩ else x' i

/-- The components of `extend M x' x` in `M`. -/
theorem extend_mem (M : Set ι) (x' : ∀ i, X i) (x : ∀ i : M, X i) (i : M) :
    extend M x' x i = x i := by simp [extend]

/-- The components of `extend M x' x` outside `M`. -/
theorem extend_notMem (M : Set ι) (x' : ∀ i, X i) (x : ∀ i : M, X i) {i : ι} (h : i ∉ M) :
    extend M x' x i = x' i := by simp [extend, h]

/-- A joint strategy that agrees with `x'` outside `M` is the extension of its restriction. -/
theorem extend_restrict {M : Set ι} {x' x : ∀ i, X i} (h : ∀ i, i ∉ M → x i = x' i) :
    extend M x' (fun i : M => x i) = x := by
  funext i
  by_cases hi : i ∈ M
  · exact extend_mem M x' _ ⟨i, hi⟩
  · rw [extend_notMem M x' _ hi, h i hi]

/-- Extension commutes with a change of the strategy of one player. -/
theorem extend_update [DecidableEq ι] (M : Set ι) (x' : ∀ i, X i) (x : ∀ i : M, X i) (i : M)
    (y : X i) : extend M x' (Function.update x i y) =
      Function.update (extend M x' x) (i : ι) y := by
  funext j
  by_cases hj : j ∈ M
  · by_cases hji : (⟨j, hj⟩ : M) = i
    · subst hji
      rw [extend_mem M x' _ ⟨j, hj⟩]
      simp
    · have hji' : j ≠ i := fun h => hji (Subtype.ext h)
      rw [extend_mem M x' _ ⟨j, hj⟩, Function.update_of_ne hji, Function.update_of_ne hji',
        extend_mem M x' _ ⟨j, hj⟩]
  · have hji' : j ≠ i := fun h => hj (h ▸ i.2)
    rw [extend_notMem M x' _ hj, Function.update_of_ne hji', extend_notMem M x' _ hj]

/-- The game `(N', S^{N'}, {fᵢ^{N'} : i ∈ N'})` with the players in `N' = M` (Topkis, p. 184): the
other players have the strategies `x'`. -/
noncomputable def subgame (G : Game ι X) (M : Set ι) (x' : ∀ i, X i) : Game M fun i => X i where
  S := {x | extend M x' x ∈ G.S}
  f i x := G.f i (extend M x' x)

/-- The game with all players in which the players outside `M` can only use `x'`: the set of
feasible joint strategies is `{x ∈ S : x_{N \ N'} = x'_{N \ N'}}` (Topkis, p. 184, proof). -/
def frozen (G : Game ι X) (M : Set ι) (x' : ∀ i, X i) : Game ι X where
  S := {x | x ∈ G.S ∧ ∀ i, i ∉ M → x i = x' i}
  f := G.f

variable [DecidableEq ι]

/-- The feasible strategies in the game `N'` are those in `G` given the extension. -/
theorem subgame_feasible (G : Game ι X) (M : Set ι) (x' : ∀ i, X i) (i : M) (x : ∀ i : M, X i) :
    (G.subgame M x').feasible i x = G.feasible (i : ι) (extend M x' x) := by
  ext y
  simp only [feasible, subgame, Set.mem_ofPred_eq, extend_update]

/-- The payoff in the game `N'` after a change of one strategy. -/
theorem subgame_payoff (G : Game ι X) (M : Set ι) (x' : ∀ i, X i) (i : M) (x : ∀ i : M, X i)
    (y : X i) : (G.subgame M x').f i (Function.update x i y) =
      G.f i (Function.update (extend M x' x) (i : ι) y) := by
  simp only [subgame, extend_update]

/-- `S₋ᵢ` in the game `N'`. -/
theorem subgame_others {G : Game ι X} {M : Set ι} {x' : ∀ i, X i} {i : M} {x : ∀ i : M, X i}
    (hx : x ∈ (G.subgame M x').others i) : extend M x' x ∈ G.others (i : ι) := by
  rw [others, Set.mem_ofPred_eq, subgame_feasible] at hx
  exact hx

omit [DecidableEq ι] in
/-- `Sᵢ` in the game `N'`. -/
theorem subgame_strategies {G : Game ι X} {M : Set ι} {x' : ∀ i, X i} (i : M) :
    (G.subgame M x').strategies i ⊆ G.strategies (i : ι) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, hx, extend_mem M x' x i⟩

/-- For the players in `M` the feasible strategies in the frozen game are those in `G`. -/
theorem frozen_feasible_subset (G : Game ι X) (M : Set ι) (x' : ∀ i, X i) (i : ι)
    (x : ∀ i, X i) : (G.frozen M x').feasible i x ⊆ G.feasible i x := fun _ hy => hy.1

/-- A joint strategy is an equilibrium point of the game `N'` if and only if its extension is an
equilibrium point of the game in which the players outside `N'` are frozen (Topkis, p. 184,
proof). -/
theorem subgame_equilibrium_iff (G : Game ι X) (M : Set ι) (x' : ∀ i, X i) (x : ∀ i : M, X i) :
    (G.subgame M x').IsEquilibrium x ↔ (G.frozen M x').IsEquilibrium (extend M x' x) := by
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨⟨hx, fun i hi => extend_notMem M x' x hi⟩, fun i y hy => ?_⟩
    by_cases hi : i ∈ M
    · have h1 := h ⟨i, hi⟩ y (by rw [subgame_feasible]; exact hy.1)
      rwa [subgame_payoff] at h1
    · have h1 : y = x' i := by simpa using hy.2 i hi
      have h2 : y = extend M x' x i := by rw [h1, extend_notMem M x' x hi]
      rw [h2, Function.update_eq_self]
  · rintro ⟨⟨hx, -⟩, h⟩
    refine ⟨hx, fun i y hy => ?_⟩
    rw [subgame_feasible] at hy
    rw [subgame_payoff]
    refine h i y ⟨hy, fun j hj => ?_⟩
    have hji : j ≠ i := fun h => hj (h ▸ i.2)
    rw [Function.update_of_ne hji, extend_notMem M x' x hj]

variable [∀ i, Lattice (X i)]

/-- The greatest (least) equilibrium point of the game `N'` extends to the greatest (least)
equilibrium point of the frozen game. -/
theorem subgame_extremes (G : Game ι X) (M : Set ι) (x' : ∀ i, X i) (g : ∀ i : M, X i) :
    (IsGreatest {x | (G.subgame M x').IsEquilibrium x} g →
      IsGreatest {x | (G.frozen M x').IsEquilibrium x} (extend M x' g)) ∧
    (IsLeast {x | (G.subgame M x').IsEquilibrium x} g →
      IsLeast {x | (G.frozen M x').IsEquilibrium x} (extend M x' g)) := by
  have key : ∀ z, (G.frozen M x').IsEquilibrium z →
      (G.subgame M x').IsEquilibrium fun i : M => z i := fun z hz => by
    rw [subgame_equilibrium_iff, extend_restrict hz.1.2]
    exact hz
  refine ⟨fun hg => ⟨(subgame_equilibrium_iff G M x' g).1 hg.1, fun z hz i => ?_⟩,
    fun hg => ⟨(subgame_equilibrium_iff G M x' g).1 hg.1, fun z hz i => ?_⟩⟩
  · by_cases hi : i ∈ M
    · rw [extend_mem M x' g ⟨i, hi⟩]
      exact hg.2 (key z hz) ⟨i, hi⟩
    · rw [extend_notMem M x' g hi, hz.1.2 i hi]
  · by_cases hi : i ∈ M
    · rw [extend_mem M x' g ⟨i, hi⟩]
      exact hg.2 (key z hz) ⟨i, hi⟩
    · rw [extend_notMem M x' g hi, hz.1.2 i hi]

omit [DecidableEq ι] in
/-- The feasible set of the game `N'` is a sublattice. -/
theorem subgame_sublattice {G : Game ι X} (hS : IsSublattice G.S) (M : Set ι) (x' : ∀ i, X i) :
    IsSublattice (G.subgame M x').S := by
  have hsup : ∀ p q : ∀ i : M, X i, extend M x' (p ⊔ q) = extend M x' p ⊔ extend M x' q := by
    intro p q
    funext i
    by_cases hi : i ∈ M <;> simp [extend, hi]
  have hinf : ∀ p q : ∀ i : M, X i, extend M x' (p ⊓ q) = extend M x' p ⊓ extend M x' q := by
    intro p q
    funext i
    by_cases hi : i ∈ M <;> simp [extend, hi]
  refine ⟨fun p hp q hq => ?_, fun p hp q hq => ?_⟩
  · change extend M x' (p ⊔ q) ∈ G.S
    rw [hsup]; exact hS.supClosed hp hq
  · change extend M x' (p ⊓ q) ∈ G.S
    rw [hinf]; exact hS.infClosed hp hq

omit [DecidableEq ι] in
/-- Extensions of joint strategies that are ordered except for player `i`. -/
theorem extend_le_extend {M : Set ι} (x' : ∀ i, X i) {i : M} {x z : ∀ i : M, X i}
    (h : ∀ j, j ≠ i → x j ≤ z j) : ∀ j, j ≠ (i : ι) → extend M x' x j ≤ extend M x' z j := by
  intro j hj
  by_cases hjM : j ∈ M
  · rw [extend_mem M x' x ⟨j, hjM⟩, extend_mem M x' z ⟨j, hjM⟩]
    exact h ⟨j, hjM⟩ fun h' => hj (congrArg Subtype.val h')
  · rw [extend_notMem M x' x hjM, extend_notMem M x' z hjM]

end Game

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Lattice (X i)]

/-- **Theorem 4.2.3**, first claim (Topkis, p. 184): the games `(N', S^{N'}, {fᵢ^{N'}})` are
supermodular games. The strategies `x'` of the other players are arbitrary here. -/
theorem claim_4_2_3_supermodular {G : Game ι X} (hG : G.IsSupermodular) (M : Set ι)
    (x' : ∀ i, X i) : (G.subgame M x').IsSupermodular := by
  refine ⟨Game.subgame_sublattice hG.sublattice M x', fun i x hx a ha b hb => ?_,
    fun i a ha b hb hab x hx z hz hxz => ?_⟩
  · simp only [Game.subgame_payoff]
    exact hG.supermodular i _ (Game.subgame_others hx) (Game.subgame_strategies i ha)
      (Game.subgame_strategies i hb)
  · simp only [Game.subgame_payoff]
    exact hG.increasingDiff i a (Game.subgame_strategies i ha) b (Game.subgame_strategies i hb) hab
      _ (Game.subgame_others hx) _ (Game.subgame_others hz) (Game.extend_le_extend x' hxz)

/-- The first claim of Theorem 4.2.3 for quasisupermodular games (Topkis, p. 184). -/
theorem claim_4_2_3_quasisupermodular {G : Game ι X} (hG : G.IsQuasisupermodular) (M : Set ι)
    (x' : ∀ i, X i) : (G.subgame M x').IsQuasisupermodular := by
  refine ⟨Game.subgame_sublattice hG.sublattice M x', fun i x hx a ha b hb => ?_,
    fun i a ha b hb hab x hx z hz hxz => ?_⟩
  · simp only [Game.subgame_payoff]
    exact hG.quasisupermodular i _ (Game.subgame_others hx) (Game.subgame_strategies i ha)
      (Game.subgame_strategies i hb)
  · simp only [Game.subgame_payoff]
    exact hG.singleCrossing i a (Game.subgame_strategies i ha) b (Game.subgame_strategies i hb) hab
      _ (Game.subgame_others hx) _ (Game.subgame_others hz) (Game.extend_le_extend x' hxz)

omit [DecidableEq ι] in
/-- The set `{x ∈ S : x_{N \ N'} = x'_{N \ N'}}` increases with `N'` if `x'` is the least element of
`S` (Topkis, p. 184, proof). -/
theorem claim_4_2_3_feasible_increasing {G : Game ι X} (hS : IsSublattice G.S) {x' : ∀ i, X i}
    (hx' : IsLeast G.S x') : IncreasingCorrOn (fun M : Set ι => (G.frozen M x').S) Set.univ := by
  rintro M - M' - hM p ⟨hp, hp'⟩ q ⟨hq, hq'⟩
  refine ⟨⟨hS.infClosed hp hq, fun i hi => ?_⟩, hS.supClosed hp hq, fun i hi => ?_⟩
  · rw [Pi.inf_apply, hp' i hi]
    exact inf_eq_left.2 (hx'.2 hq i)
  · rw [Pi.sup_apply, hp' i fun h => hi (hM h), hq' i hi, sup_idem]

omit [DecidableEq ι] in
/-- The frozen games form a family as in Theorem 4.2.2, with one payoff function for all `N'`. -/
theorem frozen_cross {G : Game ι X} (hG : G.IsCrossSupermodular G) {x' : ∀ i, X i}
    (hx' : IsLeast G.S x') ⦃M M' : Set ι⦄ (hM : M ≤ M') :
    (G.frozen M x').IsCrossSupermodular (G.frozen M' x') :=
  ⟨claim_4_2_3_feasible_increasing (inducedLE_self_iff.1 hG.inducedLE) hx' trivial trivial hM,
    fun i p hp q hq hpq => hG.payoff i p hp.1 q hq.1 hpq⟩

omit [DecidableEq ι] in
/-- The ordinal form of `frozen_cross`. -/
theorem frozen_cross_quasi {G : Game ι X} (hG : G.IsCrossQuasisupermodular G) {x' : ∀ i, X i}
    (hx' : IsLeast G.S x') ⦃M M' : Set ι⦄ (hM : M ≤ M') :
    (G.frozen M x').IsCrossQuasisupermodular (G.frozen M' x') :=
  ⟨claim_4_2_3_feasible_increasing (inducedLE_self_iff.1 hG.inducedLE) hx' trivial trivial hM,
    fun i p hp q hq hpq => hG.payoff i p hp.1 q hq.1 hpq⟩

/-- If `S` is a product, then the feasible set of the frozen game is a product. -/
theorem frozen_product {ι : Type*} {X : ι → Type*} {G : Game ι X} (hP : G.IsProduct) (M : Set ι)
    (x' : ∀ i, X i) : (G.frozen M x').IsProduct := by
  refine Set.Subset.antisymm (fun x hx i _ => ⟨x, hx, rfl⟩) fun x hx => ⟨?_, fun i hi => ?_⟩
  · rw [hP]
    intro i _
    obtain ⟨w, hw, hwi⟩ := hx i trivial
    exact ⟨w, hw.1, hwi⟩
  · obtain ⟨w, hw, hwi⟩ := hx i trivial
    exact hwi.symm.trans (hw.2 i hi)

/-- From the frozen games to the games `N'`: the conclusion of Theorem 4.2.3. -/
theorem additionalPlayers_transfer {G : Game ι X} {x' : ∀ i, X i}
    (h : (∀ M : Set ι, {x | (G.frozen M x').IsEquilibrium x}.Nonempty ∧
        IsCompleteLatticeOn {x | (G.frozen M x').IsEquilibrium x}) ∧
      ∀ ⦃M M' : Set ι⦄, M ≤ M' →
        WeakInducedLE {x | (G.frozen M x').IsEquilibrium x}
          {x | (G.frozen M' x').IsEquilibrium x}) :
    (∀ M : Set ι, (∃ g, IsGreatest {x | (G.subgame M x').IsEquilibrium x} g) ∧
      ∃ l, IsLeast {x | (G.subgame M x').IsEquilibrium x} l) ∧
    ∀ (M M' : Set ι) (hM : M ⊆ M') (g : ∀ i : M, X i) (g' : ∀ i : M', X i),
      (IsGreatest {x | (G.subgame M x').IsEquilibrium x} g →
        IsGreatest {x | (G.subgame M' x').IsEquilibrium x} g' →
        ∀ (i : ι) (hi : i ∈ M), g ⟨i, hi⟩ ≤ g' ⟨i, hM hi⟩) ∧
      (IsLeast {x | (G.subgame M x').IsEquilibrium x} g →
        IsLeast {x | (G.subgame M' x').IsEquilibrium x} g' →
        ∀ (i : ι) (hi : i ∈ M), g ⟨i, hi⟩ ≤ g' ⟨i, hM hi⟩) := by
  have key : ∀ M z, (G.frozen M x').IsEquilibrium z →
      (G.subgame M x').IsEquilibrium fun i : M => z i := fun M z hz => by
    rw [Game.subgame_equilibrium_iff, Game.extend_restrict hz.1.2]
    exact hz
  refine ⟨fun M => ⟨?_, ?_⟩, fun M M' hM g g' => ⟨fun hg hg' i hi => ?_, fun hg hg' i hi => ?_⟩⟩
  · obtain ⟨g, hg⟩ := (h.1 M).2.exists_isGreatest (h.1 M).1
    refine ⟨_, key M g hg.1, fun x hx i => ?_⟩
    have := hg.2 ((Game.subgame_equilibrium_iff G M x' x).1 hx) i
    rwa [Game.extend_mem M x' x i] at this
  · obtain ⟨g, hg⟩ := (h.1 M).2.exists_isLeast (h.1 M).1
    refine ⟨_, key M g hg.1, fun x hx i => ?_⟩
    have := hg.2 ((Game.subgame_equilibrium_iff G M x' x).1 hx) i
    rwa [Game.extend_mem M x' x i] at this
  · have := (weakInducedLE_extremes (h.2 hM)).1 ((G.subgame_extremes M x' g).1 hg)
      ((G.subgame_extremes M' x' g').1 hg') i
    rwa [Game.extend_mem M x' g ⟨i, hi⟩, Game.extend_mem M' x' g' ⟨i, hM hi⟩] at this
  · have := (weakInducedLE_extremes (h.2 hM)).2 ((G.subgame_extremes M x' g).2 hg)
      ((G.subgame_extremes M' x' g').2 hg') i
    rwa [Game.extend_mem M x' g ⟨i, hi⟩, Game.extend_mem M' x' g' ⟨i, hM hi⟩] at this

variable [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)]

omit [DecidableEq ι] in
/-- The feasible set of the frozen game is compact if `S` is. -/
theorem frozen_compact {G : Game ι X} (hc : IsCompact G.S) (M : Set ι) (x' : ∀ i, X i) :
    IsCompact (G.frozen M x').S := by
  refine hc.inter_right (t := {x : ∀ i, X i | ∀ i, i ∉ M → x i = x' i}) ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const

/-- **Theorem 4.2.3** with conditions at feasible joint strategies only. -/
theorem theorem_4_2_3_feasible [Finite ι] {G : Game ι X} (hG : G.IsCrossSupermodular G)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x', IsLeast G.S x' ∧
    (∀ M : Set ι, (∃ g, IsGreatest {x | (G.subgame M x').IsEquilibrium x} g) ∧
      ∃ l, IsLeast {x | (G.subgame M x').IsEquilibrium x} l) ∧
    ∀ (M M' : Set ι) (hM : M ⊆ M') (g : ∀ i : M, X i) (g' : ∀ i : M', X i),
      (IsGreatest {x | (G.subgame M x').IsEquilibrium x} g →
        IsGreatest {x | (G.subgame M' x').IsEquilibrium x} g' →
        ∀ (i : ι) (hi : i ∈ M), g ⟨i, hi⟩ ≤ g' ⟨i, hM hi⟩) ∧
      (IsLeast {x | (G.subgame M x').IsEquilibrium x} g →
        IsLeast {x | (G.subgame M' x').IsEquilibrium x} g' →
        ∀ (i : ι) (hi : i ∈ M), g ⟨i, hi⟩ ≤ g' ⟨i, hM hi⟩) := by
  obtain ⟨x', hx'⟩ := (topology_isSubcomplete_of_isCompact
    (inducedLE_self_iff.1 hG.inducedLE) hc).exists_isLeast hne
  refine ⟨x', hx', additionalPlayers_transfer (equilibria_family
    (G := fun M : Set ι => G.frozen M x') (frozen_cross hG hx')
    (fun M => ⟨x', hx'.1, fun _ _ => rfl⟩)
    (fun M => frozen_compact hc M x') fun M i x hx => ?_)⟩
  exact (husc i x (hx.mono (Game.frozen_feasible_subset G M x' i x))).mono
    (Game.frozen_feasible_subset G M x' i x)

/-- **Theorem 4.2.3** (Topkis, p. 184). Let the game be supermodular with `S` nonempty and compact
and each payoff function upper semicontinuous in the own strategy, and let `x'` be the least element
of `S`, which exists. For each set `N'` of players the game with players `N'`, in which the others
have the strategies of `x'`, is a supermodular game with a greatest and a least equilibrium point,
and for each player `i` the strategy of player `i` in the greatest (least) equilibrium point
increases with `N'`, for the sets `N'` that contain `i`. -/
theorem theorem_4_2_3 [Finite ι] {G : Game ι X} (hG : G.IsSupermodular)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x', IsLeast G.S x' ∧ (∀ M : Set ι, (G.subgame M x').IsSupermodular) ∧
    (∀ M : Set ι, (∃ g, IsGreatest {x | (G.subgame M x').IsEquilibrium x} g) ∧
      ∃ l, IsLeast {x | (G.subgame M x').IsEquilibrium x} l) ∧
    ∀ (M M' : Set ι) (hM : M ⊆ M') (g : ∀ i : M, X i) (g' : ∀ i : M', X i),
      (IsGreatest {x | (G.subgame M x').IsEquilibrium x} g →
        IsGreatest {x | (G.subgame M' x').IsEquilibrium x} g' →
        ∀ (i : ι) (hi : i ∈ M), g ⟨i, hi⟩ ≤ g' ⟨i, hM hi⟩) ∧
      (IsLeast {x | (G.subgame M x').IsEquilibrium x} g →
        IsLeast {x | (G.subgame M' x').IsEquilibrium x} g' →
        ∀ (i : ι) (hi : i ∈ M), g ⟨i, hi⟩ ≤ g' ⟨i, hM hi⟩) := by
  obtain ⟨x', hx', h⟩ := theorem_4_2_3_feasible hG.cross hne hc husc
  exact ⟨x', hx', fun M => claim_4_2_3_supermodular hG M x', h⟩

/-- **Theorem 4.2.3** for quasisupermodular games with an arbitrary set of players, where `S` is a
product (Topkis, p. 184). -/
theorem theorem_4_2_3_quasi {G : Game ι X} (hG : G.IsQuasisupermodular) (hP : G.IsProduct)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x', IsLeast G.S x' ∧ (∀ M : Set ι, (G.subgame M x').IsQuasisupermodular) ∧
    (∀ M : Set ι, (∃ g, IsGreatest {x | (G.subgame M x').IsEquilibrium x} g) ∧
      ∃ l, IsLeast {x | (G.subgame M x').IsEquilibrium x} l) ∧
    ∀ (M M' : Set ι) (hM : M ⊆ M') (g : ∀ i : M, X i) (g' : ∀ i : M', X i),
      (IsGreatest {x | (G.subgame M x').IsEquilibrium x} g →
        IsGreatest {x | (G.subgame M' x').IsEquilibrium x} g' →
        ∀ (i : ι) (hi : i ∈ M), g ⟨i, hi⟩ ≤ g' ⟨i, hM hi⟩) ∧
      (IsLeast {x | (G.subgame M x').IsEquilibrium x} g →
        IsLeast {x | (G.subgame M' x').IsEquilibrium x} g' →
        ∀ (i : ι) (hi : i ∈ M), g ⟨i, hi⟩ ≤ g' ⟨i, hM hi⟩) := by
  obtain ⟨x', hx'⟩ := (topology_isSubcomplete_of_isCompact hG.sublattice hc).exists_isLeast hne
  refine ⟨x', hx', fun M => claim_4_2_3_quasisupermodular hG M x',
    additionalPlayers_transfer (equilibria_family_quasi
      (G := fun M : Set ι => G.frozen M x') (frozen_cross_quasi hG.cross hx')
      (fun M => frozen_product hP M x') (fun M => ⟨x', hx'.1, fun _ _ => rfl⟩)
      (fun M => frozen_compact hc M x') fun M i x hx => ?_)⟩
  exact (husc i x (hx.mono (Game.frozen_feasible_subset G M x' i x))).mono
    (Game.frozen_feasible_subset G M x' i x)

/-- **Theorem 4.2.3** in the book's setting: strategies in `ℝ^{mᵢ}` (Topkis, p. 184). -/
theorem theorem_4_2_3_euclidean {ι : Type*} [DecidableEq ι] [Finite ι] {κ : ι → Type*}
    {G : Game ι fun i => κ i → ℝ} (hG : G.IsSupermodular) (hne : G.S.Nonempty)
    (hc : IsCompact G.S) (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x', IsLeast G.S x' ∧ (∀ M : Set ι, (G.subgame M x').IsSupermodular) ∧
    (∀ M : Set ι, (∃ g, IsGreatest {x | (G.subgame M x').IsEquilibrium x} g) ∧
      ∃ l, IsLeast {x | (G.subgame M x').IsEquilibrium x} l) ∧
    ∀ (M M' : Set ι) (hM : M ⊆ M') (g : ∀ i : M, κ i → ℝ) (g' : ∀ i : M', κ i → ℝ),
      (IsGreatest {x | (G.subgame M x').IsEquilibrium x} g →
        IsGreatest {x | (G.subgame M' x').IsEquilibrium x} g' →
        ∀ (i : ι) (hi : i ∈ M), g ⟨i, hi⟩ ≤ g' ⟨i, hM hi⟩) ∧
      (IsLeast {x | (G.subgame M x').IsEquilibrium x} g →
        IsLeast {x | (G.subgame M' x').IsEquilibrium x} g' →
        ∀ (i : ι) (hi : i ∈ M), g ⟨i, hi⟩ ≤ g' ⟨i, hM hi⟩) :=
  theorem_4_2_3 hG hne hc husc

end Topkis.SupermodularGames
