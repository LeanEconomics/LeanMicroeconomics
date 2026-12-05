/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGCoreFoundations.CoopGames
import Mathlib.Order.Partition.Finpartition
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Coalitional games and the core (O&R, §13.1–13.2, pp. 257–259; §13.5, pp. 268–269)

**Games with transferable payoff.** A `TUGame U` (Definition 257.1) is a finite set of players
`N : Finset U` in a universe `U` together with a worth `v : Finset U → ℝ` with `v ∅ = 0`
(O&R define `v` on nonempty coalitions only; the value at `∅` and at sets that are not subsets
of `N` are never used). A coalition is a nonempty subset of `N` (`IsCoalition`). Payoff
profiles are `x : U → ℝ` (values outside `N` are irrelevant); `x(S) = ∑ i ∈ S, x i`
(`coalitionSum`).

* Definition 258.1 (cohesiveness, partitions as Mathlib `Finpartition`s) and the remark that
  superadditivity implies it (`claim_13_1_a`).
* Definition 258.2: S-feasible payoff vectors, feasible payoff profiles, blocking by a
  coalition (`TUGame.Blocks`) and the core (`TUGame.core`); the "obviously equivalent"
  description by weak inequalities (`claim_13_2_a`) and closedness and convexity
  (`claim_13_2_b`).
* Bridge to MWG 18: relabelling `N ≃ Fin |N|` (`Finset.equivFin`) turns a `TUGame` into an
  MWG `WelfareBargaining.Game |N|` (`TUGame.toMWG`); the O&R core corresponds to MWG's
  `tuCore` (`core_iff_mem_tuCore`, `tuCore_toMWG_eq_image`).

**Games without transferable payoff.** A `CoalitionalGame U X` (Definition 268.2) has players
`N`, consequences `X`, feasible sets `V : Finset U → Set X` and complete, transitive preference
relations `pref i` on `X`; its core is Definition 268.3. Every TU game is such a game
(`TUGame.toNTU`, claims 13.5 a–c: well defined, injective on the data of a TU game, cores
coincide). With utility representations of the preferences the core corresponds to MWG's
`ntuCore` of the utility-possibility game `CoalitionalGame.toMWG` (`core_iff_mem_ntuCore`).
The nonemptiness results cited on pp. 268–269 (Scarf 1967) are OPEN (claim 13.5 d).
-/

namespace OR.Core

universe u w

open MWG.CoreFoundations

/-! ### Definition 257.1: coalitional games with transferable payoff -/

/-- **Definition 257.1** (O&R, p. 257). A coalitional game with transferable payoff `⟨N, v⟩`:
a finite set `N` of players (a `Finset` of the universe `U`) and the worth `v(S)` of each
coalition; `v` is extended to all finite sets with `v ∅ = 0`. -/
structure TUGame (U : Type u) where
  /-- The (finite) set of players. -/
  N : Finset U
  /-- The worth of each coalition. -/
  v : Finset U → ℝ
  /-- The empty set has worth `0` (a normalisation; O&R define `v` on coalitions only). -/
  v_empty : v ∅ = 0

/-- **Definition 257.1** (O&R, p. 257), name of the book item: a TU game is given by its
players `N` and worths `v` (normalised by `v ∅ = 0`). -/
theorem definition_257_1 {U : Type u} (N : Finset U) (v : Finset U → ℝ) (h : v ∅ = 0) :
    (TUGame.mk N v h).N = N ∧ (TUGame.mk N v h).v = v := ⟨rfl, rfl⟩

/-- **Definition 257.1** (O&R, p. 257). A coalition of the player set `N`: a nonempty subset. -/
def IsCoalition {U : Type u} (N S : Finset U) : Prop :=
  S.Nonempty ∧ S ⊆ N

/-- **Notation** (O&R, p. 258). `x(S) = ∑_{i∈S} xᵢ`. -/
def coalitionSum {U : Type u} (x : U → ℝ) (S : Finset U) : ℝ :=
  ∑ i ∈ S, x i

/-- `x(S)` unfolds to the sum over `S`. -/
theorem coalitionSum_eq {U : Type u} (x : U → ℝ) (S : Finset U) :
    coalitionSum x S = ∑ i ∈ S, x i := rfl

/-- `x(∅) = 0`. -/
theorem coalitionSum_empty {U : Type u} (x : U → ℝ) : coalitionSum x ∅ = 0 := by
  simp [coalitionSum]

/-- `x(S ∪ T) = x(S) + x(T)` for disjoint `S`, `T`. -/
theorem coalitionSum_union {U : Type u} [DecidableEq U] (x : U → ℝ) {S T : Finset U}
    (h : Disjoint S T) : coalitionSum x (S ∪ T) = coalitionSum x S + coalitionSum x T :=
  Finset.sum_union h

/-- The player set `N` is a coalition when it is nonempty. -/
theorem isCoalition_self {U : Type u} {N : Finset U} (h : N.Nonempty) : IsCoalition N N :=
  ⟨h, subset_rfl⟩

/-! ### Definition 258.1: cohesive games; superadditivity -/

/-- **Definition 258.1** (O&R, p. 258). The game is cohesive: `v(N) ≥ ∑_k v(S_k)` for every
partition `{S₁, …, S_K}` of `N` into (nonempty) coalitions. -/
def TUGame.IsCohesive {U : Type u} [DecidableEq U] (G : TUGame U) : Prop :=
  ∀ P : Finpartition G.N, ∑ S ∈ P.parts, G.v S ≤ G.v G.N

/-- **Definition 258.1** (O&R, p. 258), name of the book item. -/
theorem definition_258_1 {U : Type u} [DecidableEq U] (G : TUGame U) :
    G.IsCohesive ↔ ∀ P : Finpartition G.N, ∑ S ∈ P.parts, G.v S ≤ G.v G.N := Iff.rfl

/-- **Remark** (O&R, p. 258). Superadditivity: `v(S ∪ T) ≥ v(S) + v(T)` for all disjoint
coalitions `S` and `T`. -/
def TUGame.IsSuperadditive {U : Type u} [DecidableEq U] (G : TUGame U) : Prop :=
  ∀ S T : Finset U, IsCoalition G.N S → IsCoalition G.N T → Disjoint S T →
    G.v S + G.v T ≤ G.v (S ∪ T)

/-- Superadditivity extended to finitely many pairwise disjoint coalitions. -/
theorem TUGame.sum_le_of_superadditive {U : Type u} [DecidableEq U] {G : TUGame U}
    (hG : G.IsSuperadditive) (P : Finset (Finset U))
    (hP : (P : Set (Finset U)).PairwiseDisjoint id) (hc : ∀ S ∈ P, IsCoalition G.N S) :
    ∑ S ∈ P, G.v S ≤ G.v (P.sup id) := by
  induction P using Finset.induction_on with
  | empty => simp [G.v_empty]
  | insert S P hSP ih =>
    have hP' : (P : Set (Finset U)).PairwiseDisjoint id :=
      hP.subset (by simp [Finset.coe_insert])
    have ih' := ih hP' fun T hT => hc T (Finset.mem_insert_of_mem hT)
    have hS := hc S (Finset.mem_insert_self S P)
    rw [Finset.sum_insert hSP, Finset.sup_insert]
    have hdisj : Disjoint S (P.sup id) := by
      rw [Finset.disjoint_sup_right]
      intro T hT
      have hne : S ≠ T := fun h => hSP (h ▸ hT)
      exact hP (by simp) (by simp [hT]) hne
    rcases (P.sup id).eq_empty_or_nonempty with h0 | hne
    · rw [h0] at ih' ⊢
      simp only [id, Finset.sup_eq_union, Finset.union_empty]
      rw [G.v_empty] at ih'
      linarith
    · have hsub : P.sup id ⊆ G.N := Finset.sup_le fun T hT => (hc T (by simp [hT])).2
      have := hG S (P.sup id) hS ⟨hne, hsub⟩ hdisj
      simp only [id, Finset.sup_eq_union] at this ⊢
      linarith

/-- **Claim** (O&R, §13.1, p. 258). Cohesiveness is a special case of superadditivity: a
superadditive game is cohesive. -/
theorem claim_13_1_a {U : Type u} [DecidableEq U] {G : TUGame U} (hG : G.IsSuperadditive) :
    G.IsCohesive := by
  intro P
  have h := G.sum_le_of_superadditive hG P.parts P.disjoint
    fun S hS => ⟨P.nonempty_of_mem_parts hS, P.le hS⟩
  rwa [P.sup_parts] at h

/-- The additive game of the weights `a`: `v(S) = ∑_{i∈S} aᵢ` (a concrete game for the
hypotheses above). -/
def TUGame.ofWeights {U : Type u} (N : Finset U) (a : U → ℝ) : TUGame U where
  N := N
  v := fun S => ∑ i ∈ S, a i
  v_empty := Finset.sum_empty

/-- The additive game is superadditive (with equality), hence cohesive by `claim_13_1_a`. -/
theorem TUGame.ofWeights_isSuperadditive {U : Type u} [DecidableEq U] (N : Finset U)
    (a : U → ℝ) : (TUGame.ofWeights N a).IsSuperadditive := by
  intro S T _ _ hST
  simp only [TUGame.ofWeights, Finset.sum_union hST, le_refl]

/-! ### Definition 258.2: the core -/

/-- **Definition 258.2** (O&R, p. 258). `(yᵢ)_{i∈S}` is an `S`-feasible payoff vector:
`y(S) = v(S)` (the values of `y` outside `S` are irrelevant). -/
def TUGame.IsSFeasible {U : Type u} (G : TUGame U) (S : Finset U) (y : U → ℝ) : Prop :=
  ∑ i ∈ S, y i = G.v S

/-- **Definition 258.2** (O&R, p. 258). A feasible payoff profile: an `N`-feasible vector. -/
def TUGame.IsFeasible {U : Type u} (G : TUGame U) (x : U → ℝ) : Prop :=
  G.IsSFeasible G.N x

/-- **Definition 258.2** (O&R, pp. 258–259). The coalition `S` can improve on `x`: some
`S`-feasible `y` has `yᵢ > xᵢ` for all `i ∈ S`. -/
def TUGame.Blocks {U : Type u} (G : TUGame U) (S : Finset U) (x : U → ℝ) : Prop :=
  IsCoalition G.N S ∧ ∃ y : U → ℝ, G.IsSFeasible S y ∧ ∀ i ∈ S, x i < y i

/-- **Definition 258.2** (O&R, pp. 258–259). The core: the feasible payoff profiles on which
no coalition can improve. -/
def TUGame.core {U : Type u} (G : TUGame U) : Set (U → ℝ) :=
  {x | G.IsFeasible x ∧ ∀ S, ¬ G.Blocks S x}

/-- **Definition 258.2** (O&R, pp. 258–259), name of the book item. -/
theorem definition_258_2 {U : Type u} (G : TUGame U) (x : U → ℝ) :
    x ∈ G.core ↔ ∑ i ∈ G.N, x i = G.v G.N ∧ ¬ ∃ S, IsCoalition G.N S ∧
      ∃ y : U → ℝ, ∑ i ∈ S, y i = G.v S ∧ ∀ i ∈ S, x i < y i := by
  simp only [TUGame.core, TUGame.IsFeasible, TUGame.IsSFeasible, TUGame.Blocks,
    Set.mem_ofPred_eq, not_exists]

/-- A coalition can improve on `x` iff `x(S) < v(S)`. -/
theorem TUGame.blocks_iff {U : Type u} (G : TUGame U) (S : Finset U)
    (x : U → ℝ) : G.Blocks S x ↔ IsCoalition G.N S ∧ ∑ i ∈ S, x i < G.v S := by
  constructor
  · rintro ⟨hS, y, hy, hlt⟩
    exact ⟨hS, (Finset.sum_lt_sum_of_nonempty hS.1 hlt).trans_eq hy⟩
  · rintro ⟨hS, hlt⟩
    have hc : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.1.card_pos
    set δ := (G.v S - ∑ i ∈ S, x i) / S.card with hδ
    have hδpos : 0 < δ := div_pos (by linarith) hc
    refine ⟨hS, fun i => x i + δ, ?_, fun i _ => by linarith⟩
    simp only [TUGame.IsSFeasible, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hδ]
    rw [mul_div_cancel₀ _ hc.ne']
    ring

/-- **Claim** (O&R, §13.2, p. 259). "A definition that is obviously equivalent": the core is
the set of feasible payoff profiles `x` with `v(S) ≤ x(S)` for every coalition `S`. -/
theorem claim_13_2_a {U : Type u} (G : TUGame U) :
    G.core = {x | ∑ i ∈ G.N, x i = G.v G.N ∧
      ∀ S, IsCoalition G.N S → G.v S ≤ ∑ i ∈ S, x i} := by
  ext x
  simp only [TUGame.core, TUGame.IsFeasible, TUGame.IsSFeasible, Set.mem_ofPred_eq,
    G.blocks_iff, not_and, not_lt]

/-- Core membership unfolded (`claim_13_2_a` pointwise). -/
theorem TUGame.mem_core_iff {U : Type u} (G : TUGame U) (x : U → ℝ) :
    x ∈ G.core ↔ ∑ i ∈ G.N, x i = G.v G.N ∧
      ∀ S, IsCoalition G.N S → G.v S ≤ ∑ i ∈ S, x i := by
  rw [claim_13_2_a]; rfl

/-- **Claim** (O&R, §13.2, p. 259). The core is defined by a system of weak linear
inequalities, hence it is closed and convex. -/
theorem claim_13_2_b {U : Type u} (G : TUGame U) :
    IsClosed G.core ∧ Convex ℝ G.core := by
  have hsum : ∀ S : Finset U, Continuous fun x : U → ℝ => ∑ i ∈ S, x i :=
    fun S => continuous_finsetSum _ fun i _ => continuous_apply i
  rw [claim_13_2_a]
  refine ⟨?_, ?_⟩
  · have hset : {x : U → ℝ | ∀ S, IsCoalition G.N S → G.v S ≤ ∑ i ∈ S, x i} =
        ⋂ S, ⋂ (_ : IsCoalition G.N S), {x : U → ℝ | G.v S ≤ ∑ i ∈ S, x i} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    have hcl : IsClosed {x : U → ℝ | ∀ S, IsCoalition G.N S → G.v S ≤ ∑ i ∈ S, x i} := by
      rw [hset]
      exact isClosed_iInter fun S => isClosed_iInter fun _ =>
        isClosed_le continuous_const (hsum S)
    exact (isClosed_eq (hsum G.N) continuous_const).inter hcl
  · rintro x ⟨hxN, hxS⟩ y ⟨hyN, hyS⟩ a b ha hb hab
    have hlin : ∀ S : Finset U, ∑ i ∈ S, (a • x + b • y) i =
        a * ∑ i ∈ S, x i + b * ∑ i ∈ S, y i := by
      intro S
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
    refine ⟨?_, fun S hS => ?_⟩
    · rw [hlin, hxN, hyN]
      calc a * G.v G.N + b * G.v G.N = (a + b) * G.v G.N := by ring
        _ = G.v G.N := by rw [hab, one_mul]
    · rw [hlin]
      have h1 := mul_le_mul_of_nonneg_left (hxS S hS) ha
      have h2 := mul_le_mul_of_nonneg_left (hyS S hS) hb
      calc G.v S = (a + b) * G.v S := by rw [hab, one_mul]
        _ ≤ a * ∑ i ∈ S, x i + b * ∑ i ∈ S, y i := by linarith

/-- The weights `a` are a core payoff profile of the additive game `v(S) = a(S)`. -/
theorem TUGame.ofWeights_mem_core {U : Type u} (N : Finset U) (a : U → ℝ) :
    a ∈ (TUGame.ofWeights N a).core := by
  rw [TUGame.mem_core_iff]
  exact ⟨rfl, fun _ _ => le_rfl⟩

/-! ### Bridge to MWG 18's `tuCore` (players `Fin |N|`) -/

/-- The relabelling `Fin |N| ↪ U` of a finite player set (inverse of `Finset.equivFin`). -/
noncomputable def labelEmb {U : Type u} (N : Finset U) : Fin N.card ↪ U :=
  N.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

/-- A relabelled player belongs to `N`. -/
theorem labelEmb_mem {U : Type u} (N : Finset U) (k : Fin N.card) : labelEmb N k ∈ N := by
  simp [labelEmb]

/-- The image of a set of labels is a subset of `N`. -/
theorem map_labelEmb_subset {U : Type u} (N : Finset U) (T : Finset (Fin N.card)) :
    T.map (labelEmb N) ⊆ N := by
  intro i hi
  obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hi
  exact labelEmb_mem N k

/-- Every subset `S ⊆ N` is the image of a set of labels. -/
theorem exists_map_labelEmb {U : Type u} (N : Finset U) {S : Finset U} (hS : S ⊆ N) :
    ∃ T : Finset (Fin N.card), T.map (labelEmb N) = S := by
  classical
  refine ⟨Finset.univ.filter fun k => labelEmb N k ∈ S, ?_⟩
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact hk
  · intro hi
    exact ⟨N.equivFin ⟨i, hS hi⟩, by simpa [labelEmb] using hi, by simp [labelEmb]⟩

/-- All labels map onto `N`. -/
theorem univ_map_labelEmb {U : Type u} (N : Finset U) :
    Finset.univ.map (labelEmb N) = N := by
  refine le_antisymm (map_labelEmb_subset N _) fun i hi => ?_
  exact Finset.mem_map.2 ⟨N.equivFin ⟨i, hi⟩, Finset.mem_univ _, by simp [labelEmb]⟩

/-- **Bridge** (O&R Definition 257.1 ↔ MWG Appendix A). The MWG game on `Fin |N|` of a TU
game: `v'(T) = v(image of T)`. -/
noncomputable def TUGame.toMWG {U : Type u} (G : TUGame U) :
    MWG.WelfareBargaining.Game G.N.card :=
  fun T => G.v (T.map (labelEmb G.N))

/-- **Bridge.** A payoff profile relabelled to `Fin |N|`. -/
noncomputable def TUGame.toMWGPayoff {U : Type u} (G : TUGame U) (x : U → ℝ) :
    Fin G.N.card → ℝ :=
  fun k => x (labelEmb G.N k)

/-- **Bridge** (O&R Definition 258.2 ↔ MWG `tuCore`). `x` is in the O&R core iff its
relabelling is in MWG's TU core of the relabelled game. -/
theorem TUGame.core_iff_mem_tuCore {U : Type u} (G : TUGame U) (x : U → ℝ) :
    x ∈ G.core ↔ G.toMWGPayoff x ∈ tuCore G.toMWG := by
  have hsum : ∀ T : Finset (Fin G.N.card),
      ∑ k ∈ T, G.toMWGPayoff x k = ∑ i ∈ T.map (labelEmb G.N), x i := fun T => by
    rw [Finset.sum_map]; rfl
  rw [G.mem_core_iff]
  simp only [tuCore, Set.mem_ofPred_eq, TUGame.toMWG, hsum, univ_map_labelEmb]
  constructor
  · rintro ⟨hN, hS⟩
    exact ⟨fun T hT => hS _ ⟨hT.map, map_labelEmb_subset G.N T⟩, hN.le⟩
  · rintro ⟨hS, hN⟩
    have hcoal : ∀ S, IsCoalition G.N S → G.v S ≤ ∑ i ∈ S, x i := by
      rintro S ⟨hne, hsub⟩
      obtain ⟨T, rfl⟩ := exists_map_labelEmb G.N hsub
      exact hS T (Finset.map_nonempty.1 hne)
    refine ⟨le_antisymm hN ?_, hcoal⟩
    rcases G.N.eq_empty_or_nonempty with h0 | hne
    · simp [h0, G.v_empty]
    · exact hcoal G.N (isCoalition_self hne)

/-- Every payoff vector on `Fin |N|` is the relabelling of a profile on `U`. -/
theorem TUGame.toMWGPayoff_surjective {U : Type u} (G : TUGame U) :
    Function.Surjective G.toMWGPayoff := by
  classical
  intro w
  refine ⟨fun i => if h : i ∈ G.N then w (G.N.equivFin ⟨i, h⟩) else 0, ?_⟩
  funext k
  simp [TUGame.toMWGPayoff, labelEmb]

/-- **Bridge** (O&R Definition 258.2 ↔ MWG `tuCore`). MWG's TU core of the relabelled game is
the image of the O&R core. -/
theorem TUGame.tuCore_toMWG_eq_image {U : Type u} (G : TUGame U) :
    tuCore G.toMWG = G.toMWGPayoff '' G.core := by
  ext w
  constructor
  · intro hw
    obtain ⟨x, rfl⟩ := G.toMWGPayoff_surjective w
    exact ⟨x, (G.core_iff_mem_tuCore x).2 hw, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (G.core_iff_mem_tuCore x).1 hx

/-! ### Definitions 268.2 and 268.3: games without transferable payoff -/

/-- **Definition 268.2** (O&R, p. 268). A coalitional game (without transferable payoff)
`⟨N, X, V, (≿ᵢ)⟩`: a finite set `N` of players, a set `X` of consequences, a set `V(S) ⊆ X`
for each coalition `S` (given for every finite set; only coalitions matter) and for each
player a preference relation `≿ᵢ` on `X` (`pref i x y` means `x ≿ᵢ y`), complete and
transitive. -/
structure CoalitionalGame (U : Type u) (X : Type w) where
  /-- The (finite) set of players. -/
  N : Finset U
  /-- The consequences available to each coalition. -/
  V : Finset U → Set X
  /-- The preference relations: `pref i x y` is `x ≿ᵢ y`. -/
  pref : U → X → X → Prop
  /-- Each preference relation is complete. -/
  pref_total : ∀ i, ∀ x y : X, pref i x y ∨ pref i y x
  /-- Each preference relation is transitive. -/
  pref_trans : ∀ i, ∀ x y z : X, pref i x y → pref i y z → pref i x z

/-- **Definition 268.3** (O&R, p. 268). Strict preference: `x ≻ᵢ y`. -/
def CoalitionalGame.StrictPref {U : Type u} {X : Type w} (G : CoalitionalGame U X) (i : U)
    (x y : X) : Prop :=
  G.pref i x y ∧ ¬ G.pref i y x

/-- **Definition 268.3** (O&R, p. 268). The coalition `S` can improve on `x`: some
`y ∈ V(S)` has `y ≻ᵢ x` for all `i ∈ S`. -/
def CoalitionalGame.Blocks {U : Type u} {X : Type w} (G : CoalitionalGame U X)
    (S : Finset U) (x : X) : Prop :=
  IsCoalition G.N S ∧ ∃ y ∈ G.V S, ∀ i ∈ S, G.StrictPref i y x

/-- **Definition 268.3** (O&R, p. 268). The core: all `x ∈ V(N)` on which no coalition can
improve. -/
def CoalitionalGame.core {U : Type u} {X : Type w} (G : CoalitionalGame U X) : Set X :=
  {x | x ∈ G.V G.N ∧ ∀ S, ¬ G.Blocks S x}

/-- **Definition 268.2** (O&R, p. 268), name of the book item: the data and the two axioms
of the preference relations. -/
theorem definition_268_2 {U : Type u} {X : Type w} (G : CoalitionalGame U X) :
    (∀ i, ∀ x y : X, G.pref i x y ∨ G.pref i y x) ∧
      ∀ i, ∀ x y z : X, G.pref i x y → G.pref i y z → G.pref i x z :=
  ⟨G.pref_total, G.pref_trans⟩

/-- **Definition 268.3** (O&R, p. 268), name of the book item. -/
theorem definition_268_3 {U : Type u} {X : Type w} (G : CoalitionalGame U X) (x : X) :
    x ∈ G.core ↔ x ∈ G.V G.N ∧ ¬ ∃ S, IsCoalition G.N S ∧
      ∃ y ∈ G.V S, ∀ i ∈ S, G.pref i y x ∧ ¬ G.pref i x y := by
  simp only [CoalitionalGame.core, CoalitionalGame.Blocks, CoalitionalGame.StrictPref,
    Set.mem_ofPred_eq, not_exists]

/-- **Definition 268.2** (O&R, p. 268). The coalitional game associated with a TU game:
`X = ℝ^N` (as `U → ℝ`), `V(S) = {x : x(S) = v(S), xⱼ = 0 for j ∈ N \ S}` and
`x ≿ᵢ y ⟺ xᵢ ≥ yᵢ`. -/
def TUGame.toNTU {U : Type u} [DecidableEq U] (G : TUGame U) : CoalitionalGame U (U → ℝ) where
  N := G.N
  V := fun S => {x | ∑ i ∈ S, x i = G.v S ∧ ∀ j ∈ G.N \ S, x j = 0}
  pref := fun i x y => y i ≤ x i
  pref_total := fun i x y => le_total (y i) (x i)
  pref_trans := fun _ _ _ _ h1 h2 => h2.trans h1

/-- Strict preference in the associated game is `yᵢ > xᵢ`. -/
theorem TUGame.toNTU_strictPref {U : Type u} [DecidableEq U] (G : TUGame U) (i : U)
    (x y : U → ℝ) : G.toNTU.StrictPref i y x ↔ x i < y i := by
  simp only [CoalitionalGame.StrictPref, TUGame.toNTU, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- **Claim** (O&R, §13.5, p. 268). The association of Definition 268.2 is well defined: the
relations `x ≿ᵢ y ⟺ xᵢ ≥ yᵢ` are complete and transitive (so `TUGame.toNTU` is a coalitional
game), every coalition's set `V(S)` is nonempty, and strict preference is `xᵢ > yᵢ`. -/
theorem claim_13_5_a {U : Type u} [DecidableEq U] (G : TUGame U) :
    (∀ i, ∀ x y : U → ℝ, G.toNTU.pref i x y ↔ y i ≤ x i) ∧
      (∀ i, ∀ x y : U → ℝ, G.toNTU.StrictPref i x y ↔ y i < x i) ∧
      ∀ S, IsCoalition G.N S → (G.toNTU.V S).Nonempty := by
  refine ⟨fun _ _ _ => Iff.rfl, fun i x y => G.toNTU_strictPref i y x, ?_⟩
  rintro S ⟨⟨s, hs⟩, -⟩
  refine ⟨Pi.single s (G.v S), ?_, fun j hj => ?_⟩
  · simp [Finset.sum_pi_single', hs]
  · have hjs : j ≠ s := fun h => (Finset.mem_sdiff.1 hj).2 (h ▸ hs)
    simp [hjs]

/-- **Claim** (O&R, §13.5, p. 268). "Under this association the set of coalitional games with
transferable payoff is a subset of the set of all coalitional games": the association is
injective. Two TU games with the same players have the same associated sets `V(S)` for all
coalitions iff they have the same worths (the preferences never depend on `v`). -/
theorem claim_13_5_b {U : Type u} [DecidableEq U] (G H : TUGame U) (hN : G.N = H.N) :
    (∀ S, IsCoalition G.N S → G.toNTU.V S = H.toNTU.V S) ↔
      ∀ S, IsCoalition G.N S → G.v S = H.v S := by
  constructor
  · rintro h S ⟨⟨s, hs⟩, hsub⟩
    have hmem : Pi.single s (G.v S) ∈ G.toNTU.V S := by
      refine ⟨by simp [Finset.sum_pi_single', hs], fun j hj => ?_⟩
      have hjs : j ≠ s := fun h => (Finset.mem_sdiff.1 hj).2 (h ▸ hs)
      simp [hjs]
    rw [h S ⟨⟨s, hs⟩, hsub⟩] at hmem
    have h1 := hmem.1
    simp only [Finset.sum_pi_single', hs, ite_true] at h1
    exact h1
  · intro h S hS
    ext x
    simp only [TUGame.toNTU, Set.mem_ofPred_eq, h S hS, hN]

/-- The players of the associated game. -/
theorem TUGame.toNTU_N {U : Type u} [DecidableEq U] (G : TUGame U) : G.toNTU.N = G.N := rfl

/-- **Claim** (O&R, §13.5, p. 268). The core of the associated coalitional game
(Definition 268.3) is the core of the TU game (Definition 258.2). -/
theorem claim_13_5_c {U : Type u} [DecidableEq U] (G : TUGame U) :
    G.toNTU.core = G.core := by
  ext x
  simp only [CoalitionalGame.core, TUGame.core, CoalitionalGame.Blocks, TUGame.Blocks,
    TUGame.IsFeasible, TUGame.IsSFeasible, G.toNTU_strictPref, TUGame.toNTU_N,
    Set.mem_ofPred_eq]
  have hV : x ∈ G.toNTU.V G.N ↔ ∑ i ∈ G.N, x i = G.v G.N := by
    simp only [TUGame.toNTU, Set.mem_ofPred_eq, Finset.sdiff_self, Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true, and_true]
  rw [hV]
  refine and_congr_right fun _ => forall_congr' fun S => not_congr (and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨y, hy, hlt⟩
    exact ⟨y, hy.1, hlt⟩
  · rintro ⟨y, hy, hlt⟩
    refine ⟨fun j => if j ∈ S then y j else 0, ⟨?_, fun j hj => ?_⟩, fun i hi => ?_⟩
    · rw [← hy]
      exact Finset.sum_congr rfl fun j hj => by simp [hj]
    · simp [(Finset.mem_sdiff.1 hj).2]
    · simpa [hi] using hlt i hi

/-! ### Bridge to MWG 18's `ntuCore` (utility-possibility sets) -/

/-- **Bridge** (O&R Definition 268.2 ↔ MWG Definition 18.AA.2). The preferences `≿ᵢ` of the
players are represented by the utilities `uᵢ`. -/
def CoalitionalGame.IsRepresentedBy {U : Type u} {X : Type w} (G : CoalitionalGame U X)
    (util : U → X → ℝ) : Prop :=
  ∀ i ∈ G.N, ∀ x y : X, G.pref i x y ↔ util i y ≤ util i x

/-- The TU coordinates represent the preferences of the associated game. -/
theorem TUGame.toNTU_isRepresentedBy {U : Type u} [DecidableEq U] (G : TUGame U) :
    G.toNTU.IsRepresentedBy fun i x => x i :=
  fun _ _ _ _ => Iff.rfl

/-- **Bridge** (O&R Definition 268.2 ↔ MWG Definition 18.AA.2). The utility-possibility game
on `Fin |N|`: `V'(T) = {w : ∃ y ∈ V(image of T), wₖ ≤ u_k(y) for k ∈ T}`. -/
noncomputable def CoalitionalGame.toMWG {U : Type u} {X : Type w} (G : CoalitionalGame U X)
    (util : U → X → ℝ) : NTUGame G.N.card :=
  fun T => {w | ∃ y ∈ G.V (T.map (labelEmb G.N)), ∀ k ∈ T, w k ≤ util ((labelEmb G.N) k) y}

/-- **Bridge.** The utility vector of a consequence, relabelled to `Fin |N|`. -/
noncomputable def CoalitionalGame.utilVec {U : Type u} {X : Type w} (G : CoalitionalGame U X)
    (util : U → X → ℝ) (x : X) : Fin G.N.card → ℝ :=
  fun k => util ((labelEmb G.N) k) x

/-- **Bridge** (O&R Definition 268.3 ↔ MWG Definition 18.AA.6). When utilities represent the
preferences, `x` is in the O&R core iff `x ∈ V(N)` and its utility vector is in MWG's core
`ntuCore` of the utility-possibility game. -/
theorem CoalitionalGame.core_iff_mem_ntuCore {U : Type u} {X : Type w}
    (G : CoalitionalGame U X) {util : U → X → ℝ} (hu : G.IsRepresentedBy util) (x : X) :
    x ∈ G.core ↔ x ∈ G.V G.N ∧ G.utilVec util x ∈ ntuCore (G.toMWG util) := by
  have hstrict : ∀ i ∈ G.N, ∀ y, G.StrictPref i y x ↔ util i x < util i y := by
    intro i hi y
    simp only [CoalitionalGame.StrictPref, hu i hi, not_le]
    exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
  constructor
  · rintro ⟨hxV, hnb⟩
    refine ⟨hxV, ⟨?_, ?_⟩⟩
    · exact ⟨x, by rw [univ_map_labelEmb]; exact hxV, fun k _ => le_rfl⟩
    · rintro T ⟨hT, w', ⟨y, hyV, hwy⟩, hlt⟩
      refine hnb (T.map (labelEmb G.N)) ⟨⟨hT.map, map_labelEmb_subset G.N T⟩, y, hyV, ?_⟩
      intro i hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hi
      exact (hstrict _ (map_labelEmb_subset G.N T hi) y).2 ((hlt k hk).trans_le (hwy k hk))
  · rintro ⟨hxV, -, hnb⟩
    refine ⟨hxV, ?_⟩
    rintro S ⟨⟨hne, hsub⟩, y, hyV, hpref⟩
    obtain ⟨T, rfl⟩ := exists_map_labelEmb G.N hsub
    refine hnb T ⟨Finset.map_nonempty.1 hne, G.utilVec util y, ⟨y, hyV, fun k _ => le_rfl⟩,
      fun k hk => ?_⟩
    have hi : (labelEmb G.N) k ∈ T.map (labelEmb G.N) := Finset.mem_map_of_mem _ hk
    exact (hstrict _ (hsub hi) y).1 (hpref _ hi)

end OR.Core
