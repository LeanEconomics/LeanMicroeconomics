import MWGCoreFoundations.CoopGames
import Mathlib.Order.Partition.Finpartition
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Monoid
import MWGCoreFoundations.ShapleyExamples
import MWGCoreFoundations.Balanced
import MWGWelfareTheorems.Appendix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Topology.Order.MonotoneConvergence
import MWGCoreFoundations.EqualTreatment
import MWGPositiveEquilibriumTheory.ExistenceGeneral
import MWGPositiveEquilibriumTheory.Existence
import MWGCoreFoundations.DebreuScarf
import MWGPositiveEquilibriumTheory.Exercises17BB
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Examples of the core (O&R, §13.2, pp. 259–260)

The examples of §13.2 with their cores computed exactly (as explicit sets of payoff profiles;
a profile is `x : U → ℝ` and only its values on `N` matter).

* Example 259.1 (three-player majority game with pair worth `α`): the core is described by
  nonnegativity, efficiency and the pair constraints (`example_259_1_a`); it is nonempty iff
  `α ≤ 2/3` (`example_259_1_b`). Both hold for every real `α` (the book takes `α ∈ [0,1]`).
* Example 259.2 (treasure): `|N| ≥ 4` even gives the single profile `(1/2, …, 1/2)`
  (`example_259_2_a`); `|N| ≥ 3` odd gives an empty core (`example_259_2_b`).
* Exercise 259.3 (production economy), in a reusable form: output `f : ℕ → ℝ` of `m` workers
  with nonincreasing increments (discrete concavity) — monotonicity and `f(0) = 0` are not
  needed (`exercise_259_3`); the book's statement for a concave `f : ℝ → ℝ`
  (`exercise_259_3_concave`). The interpretation is verbal.
* Example 260.1 (market for an indivisible good): `|B| > |L|` gives the single profile
  "sellers 1, buyers 0" (`example_260_1`); the book's proof picks a worst-off seller, so the
  case `L = ∅` is treated separately. Instance: MWG's glove game (`example_260_1_glove`,
  through `TUGame.core_eq_tuCore_of_N_univ` and MWG's `example_18_AA_7_core`).
* Exercise 260.2: `|B| = |L|` gives the profiles "every seller `t`, every buyer `1 - t`",
  `t ∈ [0,1]` (`exercise_260_2`); the interpretation (any common price) is verbal.
* Example 260.3 (majority game): the core is empty (`example_260_3`); the argument needs only
  `|N| ≥ 2` (`majorityGame_core_eq_empty`).
-/

namespace OR.Core

open MWG.CoreFoundations

/-! ### Generic facts about the core used below -/

/-- In the core every subset `S ⊆ N` (empty or not) receives at least its worth. -/
theorem TUGame.worth_le_sum_of_mem_core {U : Type*} {G : TUGame U} {x : U → ℝ}
    (hx : x ∈ G.core) {S : Finset U} (hS : S ⊆ G.N) : G.v S ≤ ∑ i ∈ S, x i := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [G.v_empty]
  · exact ((G.mem_core_iff x).1 hx).2 S ⟨hne, hS⟩

/-- Core membership depends only on the payoffs of the players in `N`. -/
theorem TUGame.mem_core_congr {U : Type*} (G : TUGame U) {x y : U → ℝ}
    (h : ∀ i ∈ G.N, x i = y i) : x ∈ G.core ↔ y ∈ G.core := by
  have hs : ∀ S, S ⊆ G.N → ∑ i ∈ S, x i = ∑ i ∈ S, y i :=
    fun S hS => Finset.sum_congr rfl fun i hi => h i (hS hi)
  rw [G.mem_core_iff, G.mem_core_iff, hs G.N subset_rfl]
  exact and_congr Iff.rfl (forall_congr' fun S => imp_congr_right fun hS => by rw [hs S hS.2])

/-- **Bridge** (O&R Definition 258.2 ↔ MWG `tuCore`), without relabelling: for a game whose
player set is all of `Fin n`, the O&R core is MWG's `tuCore` of the worth function. -/
theorem TUGame.core_eq_tuCore_of_N_univ {n : ℕ} (G : TUGame (Fin n))
    (hN : G.N = Finset.univ) : G.core = tuCore G.v := by
  ext x
  rw [G.mem_core_iff, hN]
  simp only [tuCore, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨he, hS⟩
    exact ⟨fun S hS' => hS S ⟨hS', Finset.subset_univ _⟩, he.le⟩
  · rintro ⟨hS, he⟩
    refine ⟨le_antisymm he ?_, fun S hS' => hS S hS'.1⟩
    rcases (Finset.univ : Finset (Fin n)).eq_empty_or_nonempty with h0 | hne
    · simp [h0, G.v_empty]
    · exact hS _ hne

/-! ### Example 259.1: a three-player majority game -/

/-- **Example 259.1** (O&R, p. 259). The three-player majority game: `N = {0, 1, 2}`,
`v(N) = 1`, `v(S) = α` for `|S| = 2`, `v({i}) = 0`. -/
def majority3Game (α : ℝ) : TUGame (Fin 3) where
  N := Finset.univ
  v S := if S.card = 3 then 1 else if S.card = 2 then α else 0
  v_empty := by simp

/-- **Example 259.1** (O&R, p. 259). The core of the three-player majority game is the set of
nonnegative profiles with `x(N) = 1` and `x(S) ≥ α` for every two-player coalition `S` (for
every real `α`). -/
theorem example_259_1_a (α : ℝ) :
    (majority3Game α).core = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧
      ∀ S : Finset (Fin 3), S.card = 2 → α ≤ ∑ i ∈ S, x i} := by
  ext x
  rw [TUGame.mem_core_iff]
  simp only [majority3Game, Set.mem_ofPred_eq, Finset.card_univ, Fintype.card_fin,
    ↓reduceIte]
  constructor
  · rintro ⟨hN, hS⟩
    refine ⟨fun i => ?_, hN, fun S hS2 => ?_⟩
    · have h := hS {i} ⟨Finset.singleton_nonempty i, Finset.subset_univ _⟩
      simpa using h
    · have hne : S.Nonempty := by
        rw [← Finset.card_pos, hS2]
        norm_num
      have h := hS S ⟨hne, Finset.subset_univ _⟩
      simpa [hS2] using h
  · rintro ⟨h0, hN, h2⟩
    refine ⟨hN, fun S hS => ?_⟩
    have hle : S.card ≤ 3 := by simpa using Finset.card_le_univ S
    have hpos := hS.1.card_pos
    obtain hc | hc | hc : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hc
      simpa using h0 i
    · simpa [hc] using h2 S hc
    · have hU : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hc)
      subst hU
      simp [hN]

/-- **Example 259.1** (O&R, p. 259). The core of the three-player majority game is nonempty if
and only if `α ≤ 2/3`. -/
theorem example_259_1_b (α : ℝ) : (majority3Game α).core.Nonempty ↔ α ≤ 2 / 3 := by
  rw [example_259_1_a]
  constructor
  · rintro ⟨x, -, hN, h2⟩
    have h01 := h2 {0, 1} (by decide)
    have h02 := h2 {0, 2} (by decide)
    have h12 := h2 {1, 2} (by decide)
    rw [Fin.sum_univ_three] at hN
    rw [Finset.sum_pair (by decide)] at h01 h02 h12
    linarith
  · intro h
    refine ⟨fun _ => 1 / 3, fun _ => by norm_num, ?_, fun S hS => ?_⟩
    · rw [Fin.sum_univ_three]
      norm_num
    · rw [Finset.sum_const, hS, nsmul_eq_mul]
      norm_num
      linarith

/-! ### Example 259.2: the treasure game -/

/-- **Example 259.2** (O&R, p. 259). The treasure game: each pair can carry out one piece,
`v(S) = |S|/2` if `|S|` is even and `(|S| - 1)/2` if `|S|` is odd. -/
noncomputable def treasureGame {U : Type*} (N : Finset U) : TUGame U where
  N := N
  v S := if Even S.card then (S.card : ℝ) / 2 else ((S.card : ℝ) - 1) / 2
  v_empty := by simp

/-- If every pair of distinct players of `N` gets at least `1`, then for each `i ∈ N`,
`|N| - 1 ≤ (|N| - 2) xᵢ + x(N)` (sum the pair constraints of `i`). -/
theorem pair_constraints_sum {U : Type*} {N : Finset U} {x : U → ℝ}
    (hpair : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → 1 ≤ x i + x j) {i : U} (hi : i ∈ N) :
    (N.card : ℝ) - 1 ≤ ((N.card : ℝ) - 2) * x i + ∑ j ∈ N, x j := by
  classical
  have hsum : ∑ j ∈ N.erase i, (1 : ℝ) ≤ ∑ j ∈ N.erase i, (x i + x j) :=
    Finset.sum_le_sum fun j hj =>
      hpair i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
  have hc : ((N.erase i).card : ℝ) = (N.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.2 ⟨i, hi⟩), Nat.cast_one]
  rw [Finset.sum_const, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    hc, Finset.sum_erase_eq_sub hi] at hsum
  linear_combination hsum

/-- In the core of the treasure game every pair of distinct players gets at least `1`. -/
theorem treasureGame_pair {U : Type*} {N : Finset U} {x : U → ℝ}
    (hx : x ∈ (treasureGame N).core) : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → 1 ≤ x i + x j := by
  classical
  intro i hi j hj hij
  have h := TUGame.worth_le_sum_of_mem_core hx (S := {i, j})
    (Finset.insert_subset hi (Finset.singleton_subset_iff.2 hj))
  have hc : ({i, j} : Finset U).card = 2 := Finset.card_pair hij
  simp only [treasureGame, hc, Finset.sum_pair hij] at h
  norm_num at h
  exact h

/-- **Example 259.2** (O&R, p. 259). If `|N| ≥ 4` is even, the core of the treasure game
consists of the single payoff profile `(1/2, …, 1/2)`. -/
theorem example_259_2_a {U : Type*} (N : Finset U) (hev : Even N.card)
    (h4 : 4 ≤ N.card) : (treasureGame N).core = {x | ∀ i ∈ N, x i = 1 / 2} := by
  have hvN : (treasureGame N).v N = (N.card : ℝ) / 2 := by simp [treasureGame, hev]
  ext x
  constructor
  · intro hx
    have hN : ∑ i ∈ N, x i = (N.card : ℝ) / 2 := by
      have h := ((treasureGame N).mem_core_iff x).1 hx
      rw [← hvN]
      exact h.1
    have h4r : (4 : ℝ) ≤ N.card := by exact_mod_cast h4
    have hge : ∀ i ∈ N, 0 ≤ x i - 1 / 2 := by
      intro i hi
      have h := pair_constraints_sum (treasureGame_pair hx) hi
      rw [hN] at h
      nlinarith
    have hz : ∑ i ∈ N, (x i - 1 / 2) = 0 := by
      rw [Finset.sum_sub_distrib, hN, Finset.sum_const, nsmul_eq_mul]
      ring
    intro i hi
    have := (Finset.sum_eq_zero_iff_of_nonneg hge).1 hz i hi
    linarith
  · intro hx
    have hx' : ∀ i ∈ N, x i = 1 / 2 := hx
    have hs : ∀ S, S ⊆ N → ∑ i ∈ S, x i = (S.card : ℝ) / 2 := by
      intro S hS
      have h : ∑ i ∈ S, x i = ∑ i ∈ S, (1 / 2 : ℝ) :=
        Finset.sum_congr rfl fun i hi => hx' i (hS hi)
      rw [h, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [TUGame.mem_core_iff]
    refine ⟨by change ∑ i ∈ N, x i = (treasureGame N).v N; rw [hvN]; exact hs N subset_rfl,
      fun S hS => ?_⟩
    rw [hs S hS.2]
    simp only [treasureGame]
    split_ifs <;> linarith

/-- **Example 259.2** (O&R, p. 259). If `|N| ≥ 3` is odd, the core of the treasure game is
empty. -/
theorem example_259_2_b {U : Type*} (N : Finset U) (hodd : Odd N.card)
    (h3 : 3 ≤ N.card) : (treasureGame N).core = ∅ := by
  have hne : ¬ Even N.card := Nat.not_even_iff_odd.2 hodd
  have hvN : (treasureGame N).v N = ((N.card : ℝ) - 1) / 2 := by simp [treasureGame, hne]
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hN : ∑ i ∈ N, x i = ((N.card : ℝ) - 1) / 2 := by
    have h := ((treasureGame N).mem_core_iff x).1 hx
    rw [← hvN]
    exact h.1
  have hs := Finset.sum_le_sum fun i hi => pair_constraints_sum (treasureGame_pair hx) hi
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, hN] at hs
  have h3r : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
  nlinarith

/-! ### Exercise 259.3: a production economy -/

/-- **Exercise 259.3** (O&R, p. 259). The production economy: a capitalist `c` and workers `W`
(`N = {c} ∪ W`); `v(S) = f(|S ∩ W|)` if `c ∈ S` and `0` otherwise. The output `f(m)` of `m`
workers is given on `ℕ` (only these values matter), so that the game can be reused for
Exercise 268.1. -/
def prodGame {U : Type*} [DecidableEq U] (c : U) (W : Finset U) (f : ℕ → ℝ) : TUGame U where
  N := insert c W
  v S := if c ∈ S then f (S ∩ W).card else 0
  v_empty := by simp

/-- Discrete concavity: if the increments of `f` are nonincreasing, then
`(j + 1) (f(m+j+1) - f(m+j)) ≤ f(m+j+1) - f(m)`. -/
theorem increments_mul_le_of_concave (f : ℕ → ℝ)
    (hconc : ∀ k, f (k + 2) - f (k + 1) ≤ f (k + 1) - f k) (m j : ℕ) :
    ((j : ℝ) + 1) * (f (m + j + 1) - f (m + j)) ≤ f (m + j + 1) - f m := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := hconc (m + j)
    have e1 : m + (j + 1) + 1 = m + j + 2 := by omega
    have e2 : m + (j + 1) = m + j + 1 := by omega
    rw [e1, e2]
    push_cast
    have hj : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h hj]

/-- **Exercise 259.3** (O&R, p. 259), general form. If the increments of `f : ℕ → ℝ` are
nonincreasing (discrete concavity), the core of the production economy is
`{x : 0 ≤ xᵢ ≤ f(w) - f(w - 1) for i ∈ W, x(N) = f(w)}`, `w = |W|`. Neither monotonicity of
`f` nor `f(0) = 0` is needed; for `w = 0` the bounds are vacuous. -/
theorem exercise_259_3 {U : Type*} [DecidableEq U] {c : U} {W : Finset U} (hc : c ∉ W)
    (f : ℕ → ℝ) (hconc : ∀ k, f (k + 2) - f (k + 1) ≤ f (k + 1) - f k) :
    (prodGame c W f).core = {x | (∀ i ∈ W, 0 ≤ x i ∧ x i ≤ f W.card - f (W.card - 1)) ∧
      ∑ i ∈ insert c W, x i = f W.card} := by
  have hv : ∀ S, (prodGame c W f).v S = if c ∈ S then f (S ∩ W).card else 0 := fun _ => rfl
  have hNc : (prodGame c W f).N = insert c W := rfl
  have hNW : insert c W ∩ W = W := Finset.inter_eq_right.2 (Finset.subset_insert c W)
  have hvN : (prodGame c W f).v (insert c W) = f W.card := by
    rw [hv, hNW]
    simp
  ext x
  rw [TUGame.mem_core_iff, hNc, hvN]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨heff, hS⟩
    refine ⟨fun i hi => ⟨?_, ?_⟩, heff⟩
    · have hci : c ≠ i := fun h => hc (h ▸ hi)
      have h := hS {i} ⟨Finset.singleton_nonempty i,
        Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem hi)⟩
      rw [hv] at h
      simpa [hci] using h
    · have hiN : i ∈ insert c W := Finset.mem_insert_of_mem hi
      have hci : c ≠ i := fun h => hc (h ▸ hi)
      have hcE : c ∈ (insert c W).erase i :=
        Finset.mem_erase.2 ⟨hci, Finset.mem_insert_self c W⟩
      have h := hS ((insert c W).erase i) ⟨⟨c, hcE⟩, Finset.erase_subset i _⟩
      have hEW : (insert c W).erase i ∩ W = W.erase i := by
        rw [Finset.erase_inter, hNW]
      rw [hv] at h
      simp only [hcE, ↓reduceIte] at h
      rw [hEW, Finset.card_erase_of_mem hi, Finset.sum_erase_eq_sub hiN, heff] at h
      linarith
  · rintro ⟨hW, heff⟩
    refine ⟨heff, fun S hS => ?_⟩
    rw [hv]
    split_ifs with hcS
    · -- `S` contains the capitalist: `x(S) = f(w) - x(W \ S)`
      have hdiff : insert c W \ S = W \ S := by
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | h, hiS⟩
          · exact absurd hcS hiS
          · exact ⟨h, hiS⟩
        · rintro ⟨h, hiS⟩
          exact ⟨Or.inr h, hiS⟩
      have hsplit := Finset.sum_sdiff hS.2 (f := x)
      rw [hdiff, heff] at hsplit
      have hcard : (W \ S).card + (S ∩ W).card = W.card := by
        rw [Finset.inter_comm]
        exact Finset.card_sdiff_add_card_inter W S
      have hle : ∑ i ∈ W \ S, x i ≤ (W \ S).card • (f W.card - f (W.card - 1)) :=
        Finset.sum_le_card_nsmul _ _ _ fun i hi => (hW i (Finset.mem_sdiff.1 hi).1).2
      rw [nsmul_eq_mul] at hle
      rcases Nat.eq_zero_or_eq_succ_pred (W \ S).card with h0 | hk
      · rw [h0, zero_add] at hcard
        rw [h0, Nat.cast_zero, zero_mul] at hle
        rw [hcard]
        linarith
      · set j := ((W \ S).card).pred with hjdef
        set m := (S ∩ W).card with hmdef
        have hw : W.card = m + j + 1 := by omega
        have hw1 : W.card - 1 = m + j := by omega
        have hb := increments_mul_le_of_concave f hconc m j
        rw [hk, Nat.cast_succ, hw1, hw] at hle
        rw [hw] at hsplit
        linarith
    · have hSW : S ⊆ W := by
        intro i hi
        rcases Finset.mem_insert.1 (hS.2 hi) with rfl | h
        · exact absurd hi hcS
        · exact h
      exact Finset.sum_nonneg fun i hi => (hW i (hSW hi)).1

/-- **Exercise 259.3** (O&R, p. 259), the book's statement: for a concave `f : ℝ → ℝ` on
`ℝ₊`, the core of the production economy is
`{x : 0 ≤ xᵢ ≤ f(w) - f(w - 1) for i ∈ W, ∑ xᵢ = f(w)}`. (The book also assumes `f`
nondecreasing with `f(0) = 0`; these are not needed for the characterisation.) -/
theorem exercise_259_3_concave {U : Type*} [DecidableEq U] {c : U} {W : Finset U}
    (hc : c ∉ W) (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Set.Ici 0) f) :
    (prodGame c W fun m => f m).core =
      {x | (∀ i ∈ W, 0 ≤ x i ∧ x i ≤ f W.card - f ((W.card : ℝ) - 1)) ∧
        ∑ i ∈ insert c W, x i = f W.card} := by
  have hconc : ∀ k : ℕ, f ((k + 2 : ℕ) : ℝ) - f ((k + 1 : ℕ) : ℝ) ≤
      f ((k + 1 : ℕ) : ℝ) - f (k : ℝ) := by
    intro k
    have hk0 : (k : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (Nat.cast_nonneg k)
    have hk2 : (k : ℝ) + 2 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by positivity)
    have h := hf.2 hk0 hk2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hmid : (1 / 2 : ℝ) • (k : ℝ) + (1 / 2 : ℝ) • ((k : ℝ) + 2) = (k : ℝ) + 1 := by
      simp only [smul_eq_mul]
      ring
    rw [hmid, smul_eq_mul, smul_eq_mul] at h
    push_cast
    linarith
  rw [exercise_259_3 hc (fun m : ℕ => f m) hconc]
  ext x
  simp only [Set.mem_ofPred_eq]
  refine and_congr (forall₂_congr fun i hi => ?_) Iff.rfl
  rw [Nat.cast_sub (Finset.card_pos.2 ⟨i, hi⟩), Nat.cast_one]

/-! ### Example 260.1 and Exercise 260.2: a market for an indivisible good -/

/-- **Example 260.1** (O&R, p. 260). The market for an indivisible good: buyers `B`, sellers
`L`, `N = B ∪ L` and `v(S) = min {|S ∩ B|, |S ∩ L|}`. -/
def indivGame {U : Type*} [DecidableEq U] (B L : Finset U) : TUGame U where
  N := B ∪ L
  v S := ((min (S ∩ B).card (S ∩ L).card : ℕ) : ℝ)
  v_empty := by simp

/-- For `S ⊆ B ∪ L` with `B`, `L` disjoint, `x(S) = x(S ∩ B) + x(S ∩ L)`. -/
theorem sum_split_buyers_sellers {U : Type*} [DecidableEq U] {B L : Finset U}
    (hBL : Disjoint B L) {S : Finset U} (hS : S ⊆ B ∪ L) (x : U → ℝ) :
    ∑ i ∈ S, x i = ∑ i ∈ S ∩ B, x i + ∑ i ∈ S ∩ L, x i := by
  rw [← Finset.sum_union (hBL.mono Finset.inter_subset_right Finset.inter_subset_right),
    ← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hS]

/-- Necessary conditions for the core of the market for an indivisible good: nonnegative
payoffs, `x_b + x_ℓ ≥ 1` for every buyer `b` and seller `ℓ`, and
`x(B) + x(L) = min {|B|, |L|}`. -/
theorem indivGame_core_facts {U : Type*} [DecidableEq U] {B L : Finset U}
    (hBL : Disjoint B L) {x : U → ℝ} (hx : x ∈ (indivGame B L).core) :
    (∀ i ∈ B ∪ L, 0 ≤ x i) ∧ (∀ b ∈ B, ∀ l ∈ L, 1 ≤ x b + x l) ∧
      ∑ i ∈ B, x i + ∑ i ∈ L, x i = ((min B.card L.card : ℕ) : ℝ) := by
  refine ⟨fun i hi => ?_, fun b hb l hl => ?_, ?_⟩
  · have h := TUGame.worth_le_sum_of_mem_core hx (S := {i})
      (Finset.singleton_subset_iff.2 hi)
    rw [Finset.sum_singleton] at h
    exact (Nat.cast_nonneg _).trans h
  · have hbl : b ≠ l := fun h => Finset.disjoint_left.1 hBL hb (h ▸ hl)
    have h := TUGame.worth_le_sum_of_mem_core hx (S := {b, l})
      (Finset.insert_subset (Finset.mem_union_left _ hb)
        (Finset.singleton_subset_iff.2 (Finset.mem_union_right _ hl)))
    rw [Finset.sum_pair hbl] at h
    have h1 : 1 ≤ min ({b, l} ∩ B).card ({b, l} ∩ L).card :=
      le_min (Finset.card_pos.2 ⟨b, Finset.mem_inter.2 ⟨Finset.mem_insert_self _ _, hb⟩⟩)
        (Finset.card_pos.2 ⟨l, Finset.mem_inter.2
          ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hl⟩⟩)
    have h1' : (1 : ℝ) ≤ ((min ({b, l} ∩ B).card ({b, l} ∩ L).card : ℕ) : ℝ) := by
      exact_mod_cast h1
    exact h1'.trans h
  · have h := ((indivGame B L).mem_core_iff x).1 hx
    have hv : (indivGame B L).v (B ∪ L) = ((min B.card L.card : ℕ) : ℝ) := by
      simp only [indivGame, Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]
    rw [← hv, ← Finset.sum_union hBL]
    exact h.1

/-- **Example 260.1** (O&R, p. 260). If there are more buyers than sellers, the core of the
market for an indivisible good consists of the single profile in which every seller receives
`1` and every buyer `0`. -/
theorem example_260_1 {U : Type*} [DecidableEq U] {B L : Finset U} (hBL : Disjoint B L)
    (hcard : L.card < B.card) :
    (indivGame B L).core = {x | (∀ i ∈ L, x i = 1) ∧ ∀ i ∈ B, x i = 0} := by
  have hmin : min B.card L.card = L.card := min_eq_right hcard.le
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨hnn, hpair, heff⟩ := indivGame_core_facts hBL hx
    rw [hmin] at heff
    have hnnB : ∀ i ∈ B, 0 ≤ x i := fun i hi => hnn i (Finset.mem_union_left _ hi)
    rcases L.eq_empty_or_nonempty with hL0 | hLne
    · rw [hL0, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, add_zero] at heff
      refine ⟨fun i hi => by simp [hL0] at hi, fun i hi => ?_⟩
      exact (Finset.sum_eq_zero_iff_of_nonneg hnnB).1 heff i hi
    · have hBne : B.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨b, hb, hbmin⟩ := B.exists_min_image x hBne
      obtain ⟨l, hl, hlmin⟩ := L.exists_min_image x hLne
      have hsB : B.card • x b ≤ ∑ i ∈ B, x i := Finset.card_nsmul_le_sum B x (x b) hbmin
      have hsL : L.card • x l ≤ ∑ i ∈ L, x i := Finset.card_nsmul_le_sum L x (x l) hlmin
      rw [nsmul_eq_mul] at hsB hsL
      have hbl := hpair b hb l hl
      have hLr : (0 : ℝ) ≤ L.card := Nat.cast_nonneg _
      have hcr : (L.card : ℝ) < B.card := by exact_mod_cast hcard
      have hm := mul_le_mul_of_nonneg_left (show 1 - x b ≤ x l by linarith) hLr
      have hxb : x b ≤ 0 := by
        have hprod : ((B.card : ℝ) - L.card) * x b ≤ ((B.card : ℝ) - L.card) * 0 := by
          nlinarith
        exact le_of_mul_le_mul_left hprod (by linarith)
      have hsell : ∀ i ∈ L, 1 ≤ x i := fun i hi => by
        have := hpair b hb i hi
        linarith
      have hsL1 : L.card • (1 : ℝ) ≤ ∑ i ∈ L, x i := Finset.card_nsmul_le_sum L x 1 hsell
      rw [nsmul_eq_mul, mul_one] at hsL1
      have hB0 : ∑ i ∈ B, x i = 0 := by
        have := Finset.sum_nonneg hnnB
        linarith
      have hL1 : ∑ i ∈ L, (x i - 1) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        linarith
      refine ⟨fun i hi => ?_, fun i hi => (Finset.sum_eq_zero_iff_of_nonneg hnnB).1 hB0 i hi⟩
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j hj => sub_nonneg.2 (hsell j hj)).1
        hL1 i hi
      linarith
  · rintro ⟨hL1, hB0⟩
    have hsum : ∀ S, S ⊆ B ∪ L → ∑ i ∈ S, x i = ((S ∩ L).card : ℝ) := by
      intro S hS
      rw [sum_split_buyers_sellers hBL hS x,
        Finset.sum_congr rfl fun i hi => hB0 i (Finset.mem_inter.1 hi).2,
        Finset.sum_congr rfl fun i hi => hL1 i (Finset.mem_inter.1 hi).2]
      simp
    rw [TUGame.mem_core_iff]
    refine ⟨?_, fun S hS => ?_⟩
    · change ∑ i ∈ B ∪ L, x i = (indivGame B L).v (B ∪ L)
      rw [hsum _ subset_rfl]
      simp only [indivGame, Finset.union_inter_cancel_left, Finset.union_inter_cancel_right,
        hmin]
    · rw [hsum S hS.2]
      change ((min (S ∩ B).card (S ∩ L).card : ℕ) : ℝ) ≤ _
      exact_mod_cast min_le_right _ _

/-- **Example 260.1** (O&R, p. 260), instance: with buyers `{0, 1}` and seller `{2}` the market
is MWG's glove game (MWG, Example 18.AA.7). -/
theorem indivGame_glove_v : (indivGame ({0, 1} : Finset (Fin 3)) {2}).v = gloveGame := by
  funext S
  have key : ∀ T : Finset (Fin 3),
      ((min (T ∩ {0, 1}).card (T ∩ {2}).card : ℕ) : ℤ) = gloveInt T := by decide
  have h := key S
  change ((min (S ∩ {0, 1}).card (S ∩ {2}).card : ℕ) : ℝ) = ((gloveInt S : ℤ) : ℝ)
  rw [← h]
  push_cast
  rfl

/-- **Example 260.1** (O&R, p. 260), instance through MWG: the core of the market with buyers
`{0, 1}` and seller `{2}` is `{(0, 0, 1)}`, obtained from MWG's `example_18_AA_7_core` through
the bridge `TUGame.core_eq_tuCore_of_N_univ`. -/
theorem example_260_1_glove :
    (indivGame ({0, 1} : Finset (Fin 3)) {2}).core = {![0, 0, 1]} := by
  rw [TUGame.core_eq_tuCore_of_N_univ _ (by decide), indivGame_glove_v, example_18_AA_7_core]

/-- **Exercise 260.2** (O&R, p. 260). If there are as many buyers as sellers, the core of the
market for an indivisible good is the set of profiles in which every seller receives the same
`t ∈ [0, 1]` and every buyer `1 - t` (the good trades at a common price `t`). -/
theorem exercise_260_2 {U : Type*} [DecidableEq U] {B L : Finset U} (hBL : Disjoint B L)
    (hcard : B.card = L.card) :
    (indivGame B L).core = {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (∀ i ∈ L, x i = t) ∧
      ∀ i ∈ B, x i = 1 - t} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨hnn, hpair, heff⟩ := indivGame_core_facts hBL hx
    rw [hcard, min_self] at heff
    rcases L.eq_empty_or_nonempty with hL0 | hLne
    · have hB0 : B = ∅ := Finset.card_eq_zero.1 (by rw [hcard, hL0, Finset.card_empty])
      exact ⟨0, le_rfl, zero_le_one, fun i hi => by simp [hL0] at hi,
        fun i hi => by simp [hB0] at hi⟩
    · have hBne : B.Nonempty := Finset.card_pos.1 (by rw [hcard]; exact hLne.card_pos)
      obtain ⟨b, hb, hbmin⟩ := B.exists_min_image x hBne
      obtain ⟨l, hl, hlmin⟩ := L.exists_min_image x hLne
      have hsB : B.card • x b ≤ ∑ i ∈ B, x i := Finset.card_nsmul_le_sum B x (x b) hbmin
      have hsL : L.card • x l ≤ ∑ i ∈ L, x i := Finset.card_nsmul_le_sum L x (x l) hlmin
      rw [nsmul_eq_mul, hcard] at hsB
      rw [nsmul_eq_mul] at hsL
      have hbl := hpair b hb l hl
      have hm0 : (0 : ℝ) < L.card := by exact_mod_cast hLne.card_pos
      have hm := mul_le_mul_of_nonneg_left hbl hm0.le
      have hone : x b + x l = 1 := by
        have h2 : (L.card : ℝ) * (x b + x l) = L.card * 1 := by linarith
        exact mul_left_cancel₀ hm0.ne' h2
      have hBeq : ∑ i ∈ B, (x i - x b) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
        linarith
      have hLeq : ∑ i ∈ L, (x i - x l) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        linarith
      have hB' := (Finset.sum_eq_zero_iff_of_nonneg fun i hi => sub_nonneg.2 (hbmin i hi)).1
        hBeq
      have hL' := (Finset.sum_eq_zero_iff_of_nonneg fun i hi => sub_nonneg.2 (hlmin i hi)).1
        hLeq
      have hxb := hnn b (Finset.mem_union_left _ hb)
      have hxl := hnn l (Finset.mem_union_right _ hl)
      refine ⟨x l, hxl, by linarith, fun i hi => ?_, fun i hi => ?_⟩
      · have := hL' i hi
        linarith
      · have := hB' i hi
        linarith
  · rintro ⟨t, ht0, ht1, hL, hB⟩
    have hsum : ∀ S, S ⊆ B ∪ L →
        ∑ i ∈ S, x i = ((S ∩ B).card : ℝ) * (1 - t) + ((S ∩ L).card : ℝ) * t := by
      intro S hS
      rw [sum_split_buyers_sellers hBL hS x,
        Finset.sum_congr rfl fun i hi => hB i (Finset.mem_inter.1 hi).2,
        Finset.sum_congr rfl fun i hi => hL i (Finset.mem_inter.1 hi).2]
      simp
      ring
    rw [TUGame.mem_core_iff]
    refine ⟨?_, fun S hS => ?_⟩
    · change ∑ i ∈ B ∪ L, x i = (indivGame B L).v (B ∪ L)
      rw [hsum _ subset_rfl]
      simp only [indivGame, Finset.union_inter_cancel_left, Finset.union_inter_cancel_right,
        hcard, min_self]
      ring
    · rw [hsum S hS.2]
      change ((min (S ∩ B).card (S ∩ L).card : ℕ) : ℝ) ≤ _
      have ha : ((min (S ∩ B).card (S ∩ L).card : ℕ) : ℝ) ≤ (S ∩ B).card := by
        exact_mod_cast min_le_left _ _
      have hc : ((min (S ∩ B).card (S ∩ L).card : ℕ) : ℝ) ≤ (S ∩ L).card := by
        exact_mod_cast min_le_right _ _
      nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 ht1),
        mul_le_mul_of_nonneg_left hc ht0]

/-! ### Example 260.3: a majority game -/

/-- **Example 260.3** (O&R, p. 260). The majority game: `v(S) = 1` if `|S| ≥ n/2`
(`n = |N|`) and `0` otherwise, for coalitions `S` (`v(∅) = 0`). -/
noncomputable def majorityGame {U : Type*} (N : Finset U) : TUGame U where
  N := N
  v S := if S.Nonempty ∧ (N.card : ℝ) / 2 ≤ S.card then 1 else 0
  v_empty := by simp

/-- The core of the majority game is empty as soon as `|N| ≥ 2` (the book's counting
argument: the `n` coalitions of size `n - 1` each need `1`, but together they get
`(n - 1) x(N) = n - 1`). -/
theorem majorityGame_core_eq_empty {U : Type*} (N : Finset U)
    (hn : 2 ≤ N.card) : (majorityGame N).core = ∅ := by
  classical
  have hNne : N.Nonempty := Finset.card_pos.1 (by omega)
  have hnr : (2 : ℝ) ≤ N.card := by exact_mod_cast hn
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hcore := ((majorityGame N).mem_core_iff x).1 hx
  have hvN : (majorityGame N).v N = 1 := by
    have h : (N.card : ℝ) / 2 ≤ N.card := by linarith
    simp only [majorityGame, hNne, h, and_self, ↓reduceIte]
  have heff : ∑ i ∈ N, x i = 1 := by
    rw [← hvN]
    exact hcore.1
  have hi : ∀ i ∈ N, (1 : ℝ) ≤ ∑ j ∈ N, x j - x i := by
    intro i hi
    have hc : ((N.erase i).card : ℝ) = (N.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.2 hNne), Nat.cast_one]
    have hne : (N.erase i).Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem hi]
      omega)
    have hhalf : (N.card : ℝ) / 2 ≤ ((N.erase i).card : ℝ) := by
      rw [hc]
      linarith
    have h := hcore.2 (N.erase i) ⟨hne, Finset.erase_subset i N⟩
    have hv : (majorityGame N).v (N.erase i) = 1 := by
      simp only [majorityGame, hne, hhalf, and_self, ↓reduceIte]
    rw [hv, Finset.sum_erase_eq_sub hi] at h
    exact h
  have hs := Finset.sum_le_sum hi
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, heff, nsmul_eq_mul] at hs
  linarith

/-- **Example 260.3** (O&R, p. 260). For `n ≥ 3` odd the majority game has an empty core.
(Oddness is not used: see `majorityGame_core_eq_empty`.) -/
theorem example_260_3 {U : Type*} (N : Finset U) (hn : 3 ≤ N.card)
    (_hodd : Odd N.card) : (majorityGame N).core = ∅ :=
  majorityGame_core_eq_empty N (by omega)

end OR.Core

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercises on the core (O&R, §13.2, pp. 260–261)

* Exercise 260.4 (convex games): O&R's convexity `v(S) + v(T) ≤ v(S ∪ T) + v(S ∩ T)`
  (`TUGame.IsConvex`) implies MWG's increasing-marginal-contribution convexity
  (`TUGame.isConvexGame_of_isConvex`), so the marginal vector
  `xᵢ = v(Sᵢ ∪ {i}) - v(Sᵢ)`, `Sᵢ = {j : j < i}`, lies in the core (`exercise_260_4`, through
  MWG's `marginal_vector_mem_core` and `sum_margContrib`); the core of a convex game is
  nonempty (`exercise_260_4_nonempty`). Instance: `v(S) = |S|²`.
* Exercise 261.1 (simple games): the core of a simple game is the set of nonnegative feasible
  profiles giving zero to every non-veto player (`TUGame.core_eq_of_isSimple`, no hypothesis on
  veto players needed); hence (a) no veto player ⇒ empty core (`exercise_261_1_a`) and (b) the
  book's description (`exercise_261_1_b`). Instances: the majority game of Example 259.1 with
  `α = 1` (simple, no veto player) and the unanimity game of a player `j` (veto player `j`).
* Exercise 261.2 (zerosum games): a zerosum game that is not additive has an empty core
  (`exercise_261_2`). Instance: the majority game of Example 259.1 with `α = 1`.
* Exercise 261.3 (pollute the lake): (a) the worth `v(S) = -|S| min {nc, (n - |S|)c + b}` is the
  highest payoff of `S` when no outsider treats its waste (`exercise_261_3_a`); (b) under
  `c ≤ b ≤ nc` the core is always nonempty (it contains `(-b, …, -b)`,
  `exercise_261_3_b_nonempty`), and it is a single payoff profile iff `b = nc` or `n = 1`
  (`exercise_261_3_b`, with `exercise_261_3_b_singleton` and
  `exercise_261_3_b_not_singleton`). Part (c) is verbal.
-/

namespace OR.Core

open MWG.CoreFoundations

/-! ### Exercise 260.4: convex games -/

/-- **Exercise 260.4** (O&R, p. 260). A TU game is convex if
`v(S) + v(T) ≤ v(S ∪ T) + v(S ∩ T)` for all coalitions `S` and `T` (with `v(∅) = 0`). -/
def TUGame.IsConvex {U : Type*} [DecidableEq U] (G : TUGame U) : Prop :=
  ∀ S T, IsCoalition G.N S → IsCoalition G.N T → G.v S + G.v T ≤ G.v (S ∪ T) + G.v (S ∩ T)

/-- **Bridge** (O&R Exercise 260.4 ↔ MWG Appendix A). O&R's convexity implies MWG's
`IsConvexGame` (increasing marginal contributions), taking `S' = S ∪ {i}` and `T`. -/
theorem TUGame.isConvexGame_of_isConvex {n : ℕ} {G : TUGame (Fin n)}
    (hN : G.N = Finset.univ) (hG : G.IsConvex) : IsConvexGame G.v := by
  intro S T hST i hiT
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have h0 : S = ∅ := Finset.subset_empty.1 hST
    subst h0
    exact le_rfl
  · have h := hG (insert i S) T ⟨Finset.insert_nonempty i S, hN ▸ Finset.subset_univ _⟩
      ⟨hT, hN ▸ Finset.subset_univ _⟩
    have hu : insert i S ∪ T = insert i T := by
      rw [Finset.insert_union, Finset.union_eq_right.2 hST]
    have hi : insert i S ∩ T = S := by
      rw [Finset.insert_inter_of_notMem hiT, Finset.inter_eq_left.2 hST]
    rw [hu, hi] at h
    linarith

/-- **Exercise 260.4** (O&R, pp. 260–261). In a convex game on `{1, …, n}` (here `Fin n`),
the profile `xᵢ = v(Sᵢ ∪ {i}) - v(Sᵢ)` with `Sᵢ = {j : j < i}` is in the core. Proved through
MWG: `x` is the marginal vector of the identity ordering (`margContrib`), which is efficient
(`sum_margContrib`) and gives every coalition its worth (`marginal_vector_mem_core`). -/
theorem exercise_260_4 {n : ℕ} (G : TUGame (Fin n)) (hN : G.N = Finset.univ)
    (hG : G.IsConvex) :
    (fun i => G.v (insert i (Finset.univ.filter (· < i))) -
      G.v (Finset.univ.filter (· < i))) ∈ G.core := by
  have hx : (fun i => G.v (insert i (Finset.univ.filter (· < i))) -
      G.v (Finset.univ.filter (· < i))) = MWG.WelfareBargaining.margContrib G.v 1 := by
    funext i
    simp only [MWG.WelfareBargaining.margContrib, MWG.WelfareBargaining.preds,
      Equiv.Perm.one_apply]
    rfl
  rw [hx, G.mem_core_iff, hN]
  exact ⟨MWG.WelfareBargaining.sum_margContrib G.v G.v_empty 1, fun S _ =>
    marginal_vector_mem_core (TUGame.isConvexGame_of_isConvex hN hG) G.v_empty 1 S⟩

/-- **Exercise 260.4** (O&R, pp. 260–261), consequence: a convex game has a nonempty core. -/
theorem exercise_260_4_nonempty {n : ℕ} (G : TUGame (Fin n)) (hN : G.N = Finset.univ)
    (hG : G.IsConvex) : G.core.Nonempty :=
  ⟨_, exercise_260_4 G hN hG⟩

/-- The game `v(S) = |S|²` on `Fin n` (an instance of a convex game). -/
def squareGame (n : ℕ) : TUGame (Fin n) where
  N := Finset.univ
  v S := (S.card : ℝ) ^ 2
  v_empty := by simp

/-- **Exercise 260.4** (O&R, p. 260), instance: `v(S) = |S|²` is convex. -/
theorem squareGame_isConvex (n : ℕ) : (squareGame n).IsConvex := by
  intro S T _ _
  change (S.card : ℝ) ^ 2 + (T.card : ℝ) ^ 2 ≤ ((S ∪ T).card : ℝ) ^ 2 + ((S ∩ T).card : ℝ) ^ 2
  have hsum : ((S ∪ T).card : ℝ) + (S ∩ T).card = S.card + T.card := by
    exact_mod_cast Finset.card_union_add_card_inter S T
  have hS : ((S ∩ T).card : ℝ) ≤ S.card := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hT : ((S ∩ T).card : ℝ) ≤ T.card := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  nlinarith [mul_nonneg (sub_nonneg.2 hS) (sub_nonneg.2 hT)]

/-! ### Exercise 261.1: simple games -/

/-- **Exercise 261.1** (O&R, p. 261). A simple game: `v(S) ∈ {0, 1}` for every coalition and
`v(N) = 1`. -/
def TUGame.IsSimple {U : Type*} (G : TUGame U) : Prop :=
  (∀ S, IsCoalition G.N S → G.v S = 0 ∨ G.v S = 1) ∧ G.v G.N = 1

/-- **Exercise 261.1** (O&R, p. 261). A veto player: a player who belongs to every winning
coalition (`v(S) = 1`). -/
def TUGame.IsVeto {U : Type*} (G : TUGame U) (j : U) : Prop :=
  j ∈ G.N ∧ ∀ S, IsCoalition G.N S → G.v S = 1 → j ∈ S

/-- **Exercise 261.1** (O&R, p. 261), general form. The core of a simple game is the set of
nonnegative feasible payoff profiles that give zero to every player who is not a veto player
(whether or not there are veto players). -/
theorem TUGame.core_eq_of_isSimple {U : Type*} {G : TUGame U} (hG : G.IsSimple) :
    G.core = {x | (∀ i ∈ G.N, 0 ≤ x i) ∧ ∑ i ∈ G.N, x i = 1 ∧
      ∀ j ∈ G.N, ¬ G.IsVeto j → x j = 0} := by
  classical
  ext x
  rw [G.mem_core_iff, hG.2]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨heff, hS⟩
    have hnn : ∀ i ∈ G.N, 0 ≤ x i := by
      intro i hi
      have h := hS {i} ⟨Finset.singleton_nonempty i, Finset.singleton_subset_iff.2 hi⟩
      rw [Finset.sum_singleton] at h
      rcases hG.1 {i} ⟨Finset.singleton_nonempty i, Finset.singleton_subset_iff.2 hi⟩ with
        h0 | h1
      · linarith
      · linarith
    refine ⟨hnn, heff, fun j hj hnv => ?_⟩
    obtain ⟨S, hS', hv1, hjS⟩ : ∃ S, IsCoalition G.N S ∧ G.v S = 1 ∧ j ∉ S := by
      by_contra hcon
      exact hnv ⟨hj, fun S hS' hv1 => by
        by_contra hjS
        exact hcon ⟨S, hS', hv1, hjS⟩⟩
    have hxS := hS S hS'
    rw [hv1] at hxS
    have hsplit := Finset.sum_sdiff hS'.2 (f := x)
    have hnn' : ∀ i ∈ G.N \ S, 0 ≤ x i := fun i hi => hnn i (Finset.mem_sdiff.1 hi).1
    have hz : ∑ i ∈ G.N \ S, x i = 0 := by
      have := Finset.sum_nonneg hnn'
      linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn').1 hz j (Finset.mem_sdiff.2 ⟨hj, hjS⟩)
  · rintro ⟨hnn, heff, hz⟩
    refine ⟨heff, fun S hS => ?_⟩
    rcases hG.1 S hS with h0 | h1
    · rw [h0]
      exact Finset.sum_nonneg fun i hi => hnn i (hS.2 hi)
    · have hsplit := Finset.sum_sdiff hS.2 (f := x)
      have hzero : ∑ i ∈ G.N \ S, x i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        obtain ⟨hiN, hiS⟩ := Finset.mem_sdiff.1 hi
        exact hz i hiN fun hveto => hiS (hveto.2 S hS h1)
      rw [h1]
      linarith

/-- **Exercise 261.1(a)** (O&R, p. 261). A simple game without veto players has an empty
core. -/
theorem exercise_261_1_a {U : Type*} {G : TUGame U} (hG : G.IsSimple)
    (hno : ∀ j, ¬ G.IsVeto j) : G.core = ∅ := by
  rw [TUGame.core_eq_of_isSimple hG]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, heff, hz⟩
  rw [Finset.sum_eq_zero fun j hj => hz j hj (hno j)] at heff
  exact zero_ne_one heff

/-- **Exercise 261.1(b)** (O&R, p. 261). If the set of veto players of a simple game is
nonempty, the core is the set of nonnegative feasible payoff profiles that give zero to all
other players. (The hypothesis is not needed: `TUGame.core_eq_of_isSimple`.) -/
theorem exercise_261_1_b {U : Type*} {G : TUGame U} (hG : G.IsSimple)
    (_hveto : ∃ j, G.IsVeto j) :
    G.core = {x | (∀ i ∈ G.N, 0 ≤ x i) ∧ ∑ i ∈ G.N, x i = 1 ∧
      ∀ j ∈ G.N, ¬ G.IsVeto j → x j = 0} :=
  TUGame.core_eq_of_isSimple hG

/-- **Exercise 261.1** (O&R, p. 261), instance: the majority game of Example 259.1 with
`α = 1` is simple and has no veto player, so its core is empty (consistent with
`example_259_1_b`, since `1 > 2/3`). -/
theorem majority3Game_one_isSimple_noVeto :
    (majority3Game 1).IsSimple ∧ ∀ j, ¬ (majority3Game 1).IsVeto j := by
  refine ⟨⟨fun S _ => ?_, by simp [majority3Game]⟩, fun j hj => ?_⟩
  · simp only [majority3Game]
    split_ifs <;> simp
  · have hc : (Finset.univ.erase j).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
      simp
    have h := hj.2 (Finset.univ.erase j) ⟨Finset.card_pos.1 (by omega), Finset.subset_univ _⟩
      (by simp [majority3Game, hc])
    simp at h

/-- **Exercise 261.1** (O&R, p. 261), instance: the unanimity game of a player `j ∈ N`
(`v(S) = 1` iff `j ∈ S`) is simple and `j` is a veto player; its core gives `j` everything. -/
noncomputable def unanimityGame {U : Type*} (N : Finset U) (j : U) : TUGame U where
  N := N
  v S := by classical exact if j ∈ S then 1 else 0
  v_empty := by simp

/-- **Exercise 261.1** (O&R, p. 261), instance: the unanimity game of `j ∈ N` is simple with
veto player `j`. -/
theorem unanimityGame_isSimple_veto {U : Type*} {N : Finset U} {j : U} (hj : j ∈ N) :
    (unanimityGame N j).IsSimple ∧ (unanimityGame N j).IsVeto j := by
  classical
  refine ⟨⟨fun S _ => ?_, ?_⟩, hj, fun S _ hv => ?_⟩
  · simp only [unanimityGame]
    split_ifs <;> simp
  · simp [unanimityGame, hj]
  · by_contra hjS
    simp [unanimityGame, hjS] at hv

/-! ### Exercise 261.2: zerosum games -/

/-- **Exercise 261.2** (O&R, p. 261). A zerosum game: `v(S) + v(N \ S) = v(N)` for every
coalition `S`. -/
def TUGame.IsZerosum {U : Type*} [DecidableEq U] (G : TUGame U) : Prop :=
  ∀ S, IsCoalition G.N S → G.v S + G.v (G.N \ S) = G.v G.N

/-- **Exercise 261.2** (O&R, p. 261). An additive game: `v(S) + v(T) = v(S ∪ T)` for all
disjoint coalitions `S` and `T`. -/
def TUGame.IsAdditive {U : Type*} [DecidableEq U] (G : TUGame U) : Prop :=
  ∀ S T, IsCoalition G.N S → IsCoalition G.N T → Disjoint S T → G.v S + G.v T = G.v (S ∪ T)

/-- **Exercise 261.2** (O&R, p. 261). A zerosum game that is not additive has an empty core:
a core profile gives every coalition exactly its worth, which makes `v` additive. -/
theorem exercise_261_2 {U : Type*} [DecidableEq U] {G : TUGame U} (hz : G.IsZerosum)
    (hna : ¬ G.IsAdditive) : G.core = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have heff := ((G.mem_core_iff x).1 hx).1
  have hexact : ∀ S, IsCoalition G.N S → G.v S = ∑ i ∈ S, x i := by
    intro S hS
    have h1 := TUGame.worth_le_sum_of_mem_core hx hS.2
    have h2 := TUGame.worth_le_sum_of_mem_core hx (Finset.sdiff_subset (s := G.N) (t := S))
    have hsplit := Finset.sum_sdiff hS.2 (f := x)
    have h3 := hz S hS
    linarith
  apply hna
  intro S T hS hT hST
  have hU : IsCoalition G.N (S ∪ T) := ⟨hS.1.mono Finset.subset_union_left,
    Finset.union_subset hS.2 hT.2⟩
  rw [hexact S hS, hexact T hT, hexact _ hU, Finset.sum_union hST]

/-- **Exercise 261.2** (O&R, p. 261), instance: the majority game of Example 259.1 with
`α = 1` is zerosum and not additive. -/
theorem majority3Game_one_zerosum_not_additive :
    (majority3Game 1).IsZerosum ∧ ¬ (majority3Game 1).IsAdditive := by
  refine ⟨fun S hS => ?_, fun h => ?_⟩
  · have hc : (Finset.univ \ S).card = 3 - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
      simp
    have hle : S.card ≤ 3 := by simpa using Finset.card_le_univ S
    have hpos := hS.1.card_pos
    change (majority3Game 1).v S + (majority3Game 1).v (Finset.univ \ S) =
      (majority3Game 1).v Finset.univ
    simp only [majority3Game, hc, Finset.card_univ, Fintype.card_fin]
    obtain h1 | h2 | h3 : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
    · simp [h1]
    · simp [h2]
    · simp [h3]
  · have h01 := h {0} {1} ⟨Finset.singleton_nonempty 0, Finset.subset_univ _⟩
      ⟨Finset.singleton_nonempty 1, Finset.subset_univ _⟩ (by decide)
    simp [majority3Game] at h01

/-! ### Exercise 261.3: pollute the lake -/

/-- **Exercise 261.3** (O&R, p. 261). The total payoff of a coalition of `s` of the `n`
factories when `t` of its members treat their waste and no outsider does: each member pays
`(n - t) c` to purify its water and each treating member pays `b`. -/
def lakePayoff (n : ℕ) (c b : ℝ) (s t : ℕ) : ℝ :=
  -((s : ℝ) * ((n : ℝ) - t) * c + t * b)

/-- **Exercise 261.3(a)** (O&R, p. 261), the worth formula: the highest payoff of a coalition
of size `s` when no outsider treats is `-s min {nc, (n - s)c + b}` (all its members treat,
or none does). -/
theorem lakePayoff_isGreatest (n s : ℕ) (c b : ℝ) :
    IsGreatest {p | ∃ t ≤ s, p = lakePayoff n c b s t}
      (-((s : ℝ) * min ((n : ℝ) * c) (((n : ℝ) - s) * c + b))) := by
  refine ⟨?_, ?_⟩
  · rcases le_total ((n : ℝ) * c) (((n : ℝ) - s) * c + b) with h | h
    · refine ⟨0, Nat.zero_le s, ?_⟩
      rw [min_eq_left h, lakePayoff]
      push_cast
      ring
    · refine ⟨s, le_rfl, ?_⟩
      rw [min_eq_right h, lakePayoff]
      ring
  · rintro p ⟨t, hts, rfl⟩
    have hts' : (t : ℝ) ≤ s := by exact_mod_cast hts
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h1 := mul_le_mul_of_nonneg_left
      (min_le_left ((n : ℝ) * c) (((n : ℝ) - s) * c + b)) (sub_nonneg.2 hts')
    have h2 := mul_le_mul_of_nonneg_left
      (min_le_right ((n : ℝ) * c) (((n : ℝ) - s) * c + b)) ht0
    rw [lakePayoff]
    nlinarith

/-- **Exercise 261.3(a)** (O&R, p. 261). The pollution game on the set `N` of `n` factories:
`v(S) = -|S| min {nc, (n - |S|)c + b}`. -/
noncomputable def lakeGame {U : Type*} (N : Finset U) (c b : ℝ) : TUGame U where
  N := N
  v S := -((S.card : ℝ) * min ((N.card : ℝ) * c) (((N.card : ℝ) - S.card) * c + b))
  v_empty := by simp

/-- **Exercise 261.3(a)** (O&R, p. 261). The worth of every coalition `S` in `lakeGame` is the
highest payoff `S` can obtain when none of the other factories treats its waste. -/
theorem exercise_261_3_a {U : Type*} (N : Finset U) (c b : ℝ) (S : Finset U) :
    IsGreatest {p | ∃ t ≤ S.card, p = lakePayoff N.card c b S.card t} ((lakeGame N c b).v S) :=
  lakePayoff_isGreatest N.card S.card c b

/-- Under `c ≤ b ≤ nc`, `(n - s) c ≥ 0` for every coalition size `1 ≤ s ≤ n`. -/
theorem lake_sub_mul_nonneg {n s : ℕ} {c b : ℝ} (hs1 : 1 ≤ s) (hsn : s ≤ n) (hcb : c ≤ b)
    (hbn : b ≤ (n : ℝ) * c) : 0 ≤ ((n : ℝ) - s) * c := by
  have hsn' : (s : ℝ) ≤ n := by exact_mod_cast hsn
  rcases le_or_gt 0 c with hc | hc
  · exact mul_nonneg (sub_nonneg.2 hsn') hc
  · have hn1 : (n : ℝ) ≤ 1 := by nlinarith
    have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    have h0 : (n : ℝ) - s = 0 := by linarith
    rw [h0, zero_mul]

/-- The worth of the grand coalition in the pollution game is `-nb` (when `b ≤ nc`). -/
theorem lakeGame_v_N {U : Type*} {N : Finset U} {c b : ℝ} (hbn : b ≤ (N.card : ℝ) * c) :
    (lakeGame N c b).v N = -((N.card : ℝ) * b) := by
  change -((N.card : ℝ) * min ((N.card : ℝ) * c) (((N.card : ℝ) - N.card) * c + b)) = _
  rw [sub_self, zero_mul, zero_add, min_eq_right hbn]

/-- **Exercise 261.3(b)** (O&R, p. 261). Under `c ≤ b ≤ nc` the core of the pollution game is
nonempty: it contains the profile in which every factory gets `-b` (all treat). -/
theorem exercise_261_3_b_nonempty {U : Type*} {N : Finset U} {c b : ℝ} (hcb : c ≤ b)
    (hbn : b ≤ (N.card : ℝ) * c) : (fun _ => -b) ∈ (lakeGame N c b).core := by
  rw [TUGame.mem_core_iff]
  refine ⟨?_, fun S hS => ?_⟩
  · change ∑ i ∈ N, -b = (lakeGame N c b).v N
    rw [lakeGame_v_N hbn, Finset.sum_const, nsmul_eq_mul]
    ring
  · change -((S.card : ℝ) * min ((N.card : ℝ) * c) (((N.card : ℝ) - S.card) * c + b)) ≤ _
    rw [Finset.sum_const, nsmul_eq_mul]
    have hnn : 0 ≤ ((N.card : ℝ) - S.card) * c :=
      lake_sub_mul_nonneg hS.1.card_pos (Finset.card_le_card hS.2) hcb hbn
    have hmin : b ≤ min ((N.card : ℝ) * c) (((N.card : ℝ) - S.card) * c + b) :=
      le_min hbn (by linarith)
    have := mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg S.card)
    linarith

/-- **Exercise 261.3(b)** (O&R, p. 261). If `b = nc` or `n = 1` (and `c ≤ b ≤ nc`), the core
of the pollution game consists of the single payoff profile `(-b, …, -b)`. -/
theorem exercise_261_3_b_singleton {U : Type*} {N : Finset U} {c b : ℝ} (hcb : c ≤ b)
    (hbn : b ≤ (N.card : ℝ) * c) (hcase : b = (N.card : ℝ) * c ∨ N.card = 1) :
    (lakeGame N c b).core = {x | ∀ i ∈ N, x i = -b} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx
    have hlow : ∀ i ∈ N, -b ≤ x i := by
      intro i hi
      have h := TUGame.worth_le_sum_of_mem_core hx (S := {i})
        (Finset.singleton_subset_iff.2 hi)
      change -(((({i} : Finset U).card : ℕ) : ℝ) *
        min ((N.card : ℝ) * c) (((N.card : ℝ) - ({i} : Finset U).card) * c + b)) ≤ _ at h
      rw [Finset.card_singleton, Finset.sum_singleton, Nat.cast_one, one_mul] at h
      have hmin : min ((N.card : ℝ) * c) (((N.card : ℝ) - 1) * c + b) ≤ b := by
        rcases hcase with hb | hn
        · rw [hb]
          exact min_le_left _ _
        · have : ((N.card : ℝ) - 1) * c + b = b := by
            rw [hn, Nat.cast_one, sub_self, zero_mul, zero_add]
          rw [this]
          exact min_le_right _ _
      linarith
    have heff := ((lakeGame N c b).mem_core_iff x).1 hx
    have hN : ∑ i ∈ N, x i = -((N.card : ℝ) * b) := by
      rw [← lakeGame_v_N hbn]
      exact heff.1
    have hz : ∑ i ∈ N, (x i + b) = 0 := by
      rw [Finset.sum_add_distrib, hN, Finset.sum_const, nsmul_eq_mul]
      ring
    intro i hi
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j hj => by
      have := hlow j hj
      linarith).1 hz i hi
    linarith
  · intro hx
    exact ((lakeGame N c b).mem_core_congr fun i hi => hx i hi).2
      (exercise_261_3_b_nonempty hcb hbn)

/-- **Exercise 261.3(b)** (O&R, p. 261). If `b < nc` and `n ≥ 2`, the core of the pollution
game contains a profile other than `(-b, …, -b)`: shift `ε = min {nc - b, c} > 0` from one
factory to another. -/
theorem exercise_261_3_b_not_singleton {U : Type*} {N : Finset U} {c b : ℝ}
    (hcb : c ≤ b) (hbn : b < (N.card : ℝ) * c) (hn : 2 ≤ N.card) :
    ∃ x ∈ (lakeGame N c b).core, ∃ i ∈ N, x i ≠ -b := by
  classical
  have hnr : (2 : ℝ) ≤ N.card := by exact_mod_cast hn
  have hc : 0 < c := by
    by_contra h
    have h' := not_lt.1 h
    nlinarith
  obtain ⟨i₁, hi₁, i₂, hi₂, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < N.card)
  set ε := min ((N.card : ℝ) * c - b) c with hε
  have hεpos : 0 < ε := lt_min (by linarith) hc
  set x : U → ℝ := fun i => -b + (if i = i₁ then ε else 0) - (if i = i₂ then ε else 0)
    with hxdef
  have hsum : ∀ S : Finset U, ∑ i ∈ S, x i =
      -((S.card : ℝ) * b) + (if i₁ ∈ S then ε else 0) - (if i₂ ∈ S then ε else 0) := by
    intro S
    simp only [hxdef, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, Finset.sum_ite_eq']
    ring
  refine ⟨x, ?_, i₁, hi₁, ?_⟩
  · rw [TUGame.mem_core_iff]
    refine ⟨?_, fun S hS => ?_⟩
    · change ∑ i ∈ N, x i = (lakeGame N c b).v N
      rw [hsum, lakeGame_v_N hbn.le]
      simp [hi₁, hi₂]
    · change -((S.card : ℝ) * min ((N.card : ℝ) * c) (((N.card : ℝ) - S.card) * c + b)) ≤ _
      rw [hsum]
      have hS1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.1.card_pos
      have hind : -ε ≤ (if i₁ ∈ S then ε else 0) - (if i₂ ∈ S then ε else 0) := by
        split_ifs <;> linarith
      by_cases hSN : S = N
      · subst hSN
        rw [sub_self, zero_mul, zero_add, min_eq_right hbn.le]
        simp [hi₁, hi₂]
      · have hlt : S.card < N.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hS.2, hSN⟩)
        have hsn : (S.card : ℝ) + 1 ≤ N.card := by exact_mod_cast hlt
        have hεc : ε ≤ c := min_le_right _ _
        have hεb : ε ≤ (N.card : ℝ) * c - b := min_le_left _ _
        have hmc : c ≤ ((N.card : ℝ) - S.card) * c := by nlinarith
        have hmin : b + ε ≤ min ((N.card : ℝ) * c) (((N.card : ℝ) - S.card) * c + b) :=
          le_min (by linarith) (by linarith)
        have h1 := mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg S.card)
        nlinarith [mul_nonneg (sub_nonneg.2 hS1) hεpos.le]
  · simp [hxdef, h12, hεpos.ne']

/-- **Exercise 261.3(b)** (O&R, p. 261). Under `c ≤ b ≤ nc` (with `n ≥ 1` factories) the core of
the pollution game is always nonempty, and it consists of a single payoff profile (on `N`) if
and only if `b = nc` or `n = 1`. -/
theorem exercise_261_3_b {U : Type*} {N : Finset U} {c b : ℝ} (hn : 1 ≤ N.card) (hcb : c ≤ b)
    (hbn : b ≤ (N.card : ℝ) * c) :
    (lakeGame N c b).core.Nonempty ∧
      ((∀ x ∈ (lakeGame N c b).core, ∀ y ∈ (lakeGame N c b).core, ∀ i ∈ N, x i = y i) ↔
        (b = (N.card : ℝ) * c ∨ N.card = 1)) := by
  refine ⟨⟨_, exercise_261_3_b_nonempty hcb hbn⟩, ⟨fun h => ?_, fun hcase x hx y hy i hi => ?_⟩⟩
  · by_contra hcon
    rw [not_or] at hcon
    obtain ⟨x, hx, i, hi, hne⟩ :=
      exercise_261_3_b_not_singleton hcb (lt_of_le_of_ne hbn hcon.1) (by omega)
    exact hne (h x hx _ (exercise_261_3_b_nonempty hcb hbn) i hi)
  · rw [exercise_261_3_b_singleton hcb hbn hcase] at hx hy
    rw [hx i hi, hy i hi]

end OR.Core

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Balanced games and the Bondareva–Shapley theorem (O&R, §13.3, pp. 262–263)

* The set `C` of all coalitions (`coalitions`), characteristic vectors `1_S` (`charVec`),
  balanced collections of weights `(λ_S)_{S ∈ C}` with `λ_S ∈ [0, 1]` and `∑_S λ_S 1_S = 1_N`
  (`IsBalancedCollection`, with the vector form `isBalancedCollection_iff`; the bound
  `λ_S ≤ 1` is implied by the others, `isBalancedCollection_of_nonneg`), and balanced games
  (`TUGame.IsBalanced`). The two examples of p. 262 (`claim_13_3_a`, `claim_13_3_b`).
* **Bridge** to MWG 18's generalised partitions (MWG Exercise 18.AA.1, indexed families
  `S : Fin M → Finset (Fin n)` with weights `δ`): a TU game is balanced in O&R's sense iff its
  relabelling `TUGame.toMWG` is balanced in MWG's sense (`TUGame.isBalanced_iff_toMWG`).
* **Proposition 262.1** (Bondareva–Shapley): the core is nonempty iff the game is balanced
  (`proposition_262_1`), obtained through the bridges from MWG's `isBalanced_of_core` and
  `core_nonempty_of_isBalanced` (proved there by Farkas' lemma).
* The book's separation proof (`claim_13_3_e`): balancedness makes the ray
  `{(1_N, v(N) + ε) : ε > 0}` disjoint from the cone generated by the `(1_S, v(S))`
  (`claim_13_3_e`); every nonzero vector weakly separating them (the proper separation that
  Rockafellar's Theorem 11.3 provides) has `α < 0` and yields the core member `α_N / (-α)`
  (`claim_13_3_e_core`, the repair of the strict inequality (263.1), see the corrections);
  and a vector satisfying the printed strict inequalities (263.1) exists
  (`claim_13_3_e_separation`, from a core member).
* **Exercise 263.2**: the four-player game has an empty core (`exercise_263_2`), via the
  balanced collection with weights `1/3, 1/3, 1/3, 2/3` (`exercise_263_2_balanced`).

The claims of p. 262 that the core could be studied through general theorems of the
alternative (`claim_13_3_c`) and the time-allocation interpretation (`claim_13_3_d`) are
verbal.
-/

namespace OR.Core

open MWG.CoreFoundations

/-! ### Coalitions, characteristic vectors, balanced collections -/

/-- **Notation** (O&R, p. 262). `C`, the set of all coalitions (nonempty subsets) of `N`. -/
def coalitions {U : Type*} (N : Finset U) : Finset (Finset U) :=
  N.powerset.filter fun S => S.Nonempty

/-- Membership in `C` is being a coalition. -/
theorem mem_coalitions {U : Type*} {N S : Finset U} : S ∈ coalitions N ↔ IsCoalition N S := by
  simp [coalitions, IsCoalition, and_comm]

/-- **Notation** (O&R, p. 262). The characteristic vector `1_S` of `S`: `(1_S)ᵢ = 1` if `i ∈ S`
and `0` otherwise. -/
def charVec {U : Type*} [DecidableEq U] (S : Finset U) : U → ℝ :=
  fun i => if i ∈ S then 1 else 0

/-- A sum over the coalitions containing `i` as a sum weighted by `(1_S)ᵢ`. -/
theorem sum_filter_mem_eq {U : Type*} [DecidableEq U] (C : Finset (Finset U))
    (lam : Finset U → ℝ) (i : U) :
    ∑ S ∈ C.filter (fun S => i ∈ S), lam S = ∑ S ∈ C, lam S * charVec S i := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp [charVec]

/-- The `i`-th coordinate of `∑_S λ_S 1_S` is the sum of `λ_S` over the coalitions containing
`i`. -/
theorem sum_smul_charVec_apply {U : Type*} [DecidableEq U] (N : Finset U)
    (lam : Finset U → ℝ) (i : U) :
    (∑ S ∈ coalitions N, lam S • charVec S) i =
      ∑ S ∈ (coalitions N).filter (fun S => i ∈ S), lam S := by
  rw [Finset.sum_apply, sum_filter_mem_eq]
  rfl

/-- Exchanging the order of summation: `∑_{S ∈ C} ∑_{i ∈ S} g = ∑_{i ∈ N} ∑_{S ∈ C, S ∋ i} g`. -/
theorem sum_coalitions_swap {U : Type*} [DecidableEq U] {α : Type*} [AddCommMonoid α]
    (N : Finset U) (g : Finset U → U → α) :
    ∑ S ∈ coalitions N, ∑ i ∈ S, g S i =
      ∑ i ∈ N, ∑ S ∈ (coalitions N).filter (fun S => i ∈ S), g S i := by
  simp only [Finset.sum_filter]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 (mem_coalitions.1 hS).2]

/-- **Definition** (O&R, p. 262). A balanced collection of weights: numbers `λ_S ∈ [0, 1]`,
`S ∈ C`, such that for every player `i` the sum of `λ_S` over the coalitions containing `i`
is `1` (the values of `λ` off `C` are irrelevant). -/
def IsBalancedCollection {U : Type*} [DecidableEq U] (N : Finset U) (lam : Finset U → ℝ) :
    Prop :=
  (∀ S ∈ coalitions N, 0 ≤ lam S ∧ lam S ≤ 1) ∧
    ∀ i ∈ N, ∑ S ∈ (coalitions N).filter (fun S => i ∈ S), lam S = 1

/-- **Definition** (O&R, p. 262), the vector form: `∑_{S ∈ C} λ_S 1_S = 1_N`. -/
theorem isBalancedCollection_iff {U : Type*} [DecidableEq U] (N : Finset U)
    (lam : Finset U → ℝ) :
    IsBalancedCollection N lam ↔ (∀ S ∈ coalitions N, 0 ≤ lam S ∧ lam S ≤ 1) ∧
      ∑ S ∈ coalitions N, lam S • charVec S = charVec N := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h i hi => ?_⟩
  · funext i
    rw [sum_smul_charVec_apply]
    by_cases hi : i ∈ N
    · rw [h i hi]
      simp [charVec, hi]
    · rw [Finset.sum_eq_zero fun S hS => absurd
        ((mem_coalitions.1 (Finset.mem_filter.1 hS).1).2 (Finset.mem_filter.1 hS).2) hi]
      simp [charVec, hi]
  · have h' := congrFun h i
    rw [sum_smul_charVec_apply] at h'
    rw [h']
    simp [charVec, hi]

/-- **Remark** (O&R, p. 262). The condition `λ_S ≤ 1` is redundant: nonnegative weights whose
sums over the coalitions containing each player equal `1` form a balanced collection. -/
theorem isBalancedCollection_of_nonneg {U : Type*} [DecidableEq U] {N : Finset U}
    {lam : Finset U → ℝ} (h0 : ∀ S ∈ coalitions N, 0 ≤ lam S)
    (h1 : ∀ i ∈ N, ∑ S ∈ (coalitions N).filter (fun S => i ∈ S), lam S = 1) :
    IsBalancedCollection N lam := by
  refine ⟨fun S hS => ⟨h0 S hS, ?_⟩, h1⟩
  obtain ⟨⟨i, hi⟩, hSN⟩ := mem_coalitions.1 hS
  rw [← h1 i (hSN hi)]
  exact Finset.single_le_sum (fun T hT => h0 T (Finset.mem_filter.1 hT).1)
    (Finset.mem_filter.2 ⟨hS, hi⟩)

/-- **Definition** (O&R, p. 262). The game `⟨N, v⟩` is balanced: `∑_{S ∈ C} λ_S v(S) ≤ v(N)`
for every balanced collection of weights. -/
def TUGame.IsBalanced {U : Type*} [DecidableEq U] (G : TUGame U) : Prop :=
  ∀ lam : Finset U → ℝ, IsBalancedCollection G.N lam →
    ∑ S ∈ coalitions G.N, lam S * G.v S ≤ G.v G.N

/-- **Claim** (O&R, §13.3, p. 262). With `|N| = 3`, the weights `λ_S = 1/2` for `|S| = 2` and
`λ_S = 0` otherwise form a balanced collection. -/
theorem claim_13_3_a {U : Type*} [DecidableEq U] {N : Finset U} (hN : N.card = 3) :
    IsBalancedCollection N fun S => if S.card = 2 then 1 / 2 else 0 := by
  refine isBalancedCollection_of_nonneg (fun S _ => by split_ifs <;> norm_num) fun i hiN => ?_
  have hset : ((coalitions N).filter (fun S => i ∈ S)).filter (fun S => S.card = 2) =
      (N.erase i).image (fun j => ({i, j} : Finset U)) := by
    ext S
    simp only [Finset.mem_filter, mem_coalitions, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨⟨⟨_, hSN⟩, hiS⟩, hc⟩
      have hc1 : (S.erase i).card = 1 := by rw [Finset.card_erase_of_mem hiS, hc]
      obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hc1
      have hjS : j ∈ S.erase i := hj ▸ Finset.mem_singleton_self j
      refine ⟨j, ⟨(Finset.mem_erase.1 hjS).1, hSN (Finset.mem_erase.1 hjS).2⟩, ?_⟩
      rw [← hj, Finset.insert_erase hiS]
    · rintro ⟨j, ⟨hji, hjN⟩, rfl⟩
      exact ⟨⟨⟨Finset.insert_nonempty _ _,
        Finset.insert_subset hiN (Finset.singleton_subset_iff.2 hjN)⟩,
        Finset.mem_insert_self _ _⟩, Finset.card_pair (Ne.symm hji)⟩
  have hinj : Set.InjOn (fun j => ({i, j} : Finset U)) (N.erase i : Set U) := by
    intro j hj k _ hjk
    have hjk' : ({i, j} : Finset U) = {i, k} := hjk
    have hj' : j ∈ ({i, k} : Finset U) := hjk' ▸ Finset.mem_insert_of_mem
      (Finset.mem_singleton_self j)
    rcases Finset.mem_insert.1 hj' with h | h
    · exact absurd h (Finset.mem_erase.1 (Finset.mem_coe.1 hj)).1
    · exact Finset.mem_singleton.1 h
  rw [← Finset.sum_filter, hset, Finset.sum_const, Finset.card_image_of_injOn hinj,
    Finset.card_erase_of_mem hiN, hN]
  norm_num

/-- **Claim** (O&R, §13.3, p. 262). For every player set, the weights `λ_S = 1` for `|S| = 1`
and `λ_S = 0` otherwise form a balanced collection. -/
theorem claim_13_3_b {U : Type*} [DecidableEq U] (N : Finset U) :
    IsBalancedCollection N fun S => if S.card = 1 then 1 else 0 := by
  refine isBalancedCollection_of_nonneg (fun S _ => by split_ifs <;> norm_num) fun i hiN => ?_
  have hset : ((coalitions N).filter (fun S => i ∈ S)).filter (fun S => S.card = 1) =
      {{i}} := by
    ext S
    simp only [Finset.mem_filter, mem_coalitions, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hiS⟩, hc⟩
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
      rw [Finset.mem_singleton.1 hiS]
    · rintro rfl
      exact ⟨⟨⟨Finset.singleton_nonempty i, Finset.singleton_subset_iff.2 hiN⟩,
        Finset.mem_singleton_self i⟩, Finset.card_singleton i⟩
  rw [← Finset.sum_filter, hset, Finset.sum_singleton]

/-! ### Bridge to MWG's generalised partitions -/

/-- **Bridge** (O&R p. 262 ↔ MWG Exercise 18.AA.1). If a TU game is balanced in O&R's sense
(weights on all coalitions), its relabelling to `Fin |N|` is balanced in MWG's sense
(generalised partitions, possibly with repeated coalitions: repeated weights are merged). -/
theorem TUGame.isBalanced_toMWG {U : Type*} [DecidableEq U] {G : TUGame U}
    (h : G.IsBalanced) : MWG.CoreFoundations.IsBalanced G.toMWG := by
  intro M S δ ⟨hne, hδ, hsum⟩
  have hmaps : ∀ k ∈ (Finset.univ : Finset (Fin M)),
      (S k).map (labelEmb G.N) ∈ coalitions G.N :=
    fun k _ => mem_coalitions.2 ⟨(hne k).map, map_labelEmb_subset G.N _⟩
  have hfib : ∀ g : Finset U → ℝ, ∑ T ∈ coalitions G.N,
      (∑ k ∈ Finset.univ.filter (fun k => (S k).map (labelEmb G.N) = T), δ k) * g T =
        ∑ k, δ k * g ((S k).map (labelEmb G.N)) := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.1 hk).2]
  have hbal : IsBalancedCollection G.N fun T =>
      ∑ k ∈ Finset.univ.filter (fun k => (S k).map (labelEmb G.N) = T), δ k := by
    refine isBalancedCollection_of_nonneg
      (fun T _ => Finset.sum_nonneg fun k _ => (hδ k).1) fun i hi => ?_
    set j := G.N.equivFin ⟨i, hi⟩ with hj
    have hji : labelEmb G.N j = i := by simp [labelEmb, hj]
    rw [sum_filter_mem_eq, hfib, ← hsum j, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [charVec, ← hji, Finset.mem_map' (labelEmb G.N)]
    split_ifs <;> ring
  have hle := h _ hbal
  rw [hfib] at hle
  change ∑ k, δ k * G.v ((S k).map (labelEmb G.N)) ≤ G.v (Finset.univ.map (labelEmb G.N))
  rw [univ_map_labelEmb]
  exact hle

/-- **Bridge** (MWG Exercise 18.AA.1 ↔ O&R p. 262). If the relabelling of a TU game is balanced
in MWG's sense, the game is balanced in O&R's sense (enumerate the coalitions). -/
theorem TUGame.isBalanced_of_toMWG {U : Type*} [DecidableEq U] {G : TUGame U}
    (h : MWG.CoreFoundations.IsBalanced G.toMWG) : G.IsBalanced := by
  intro lam hlam
  obtain ⟨T, hTC, hTsum⟩ : ∃ T : Fin (coalitions G.N).card → Finset U,
      (∀ k, T k ∈ coalitions G.N) ∧
        ∀ g : Finset U → ℝ, ∑ k, g (T k) = ∑ X ∈ coalitions G.N, g X :=
    ⟨fun k => ((coalitions G.N).equivFin.symm k).1,
      fun k => ((coalitions G.N).equivFin.symm k).2, fun g => by
        rw [← Finset.sum_coe_sort (coalitions G.N) g]
        exact Equiv.sum_comp (coalitions G.N).equivFin.symm (fun x => g x.1)⟩
  have hsub : ∀ k, T k ⊆ G.N := fun k => (mem_coalitions.1 (hTC k)).2
  choose S hS using fun k => exists_map_labelEmb G.N (hsub k)
  have hmem : ∀ k j, j ∈ S k ↔ labelEmb G.N j ∈ T k := fun k j => by
    rw [← hS k, Finset.mem_map']
  have hgp : IsGeneralizedPartition S fun k => lam (T k) := by
    refine ⟨fun k => ?_, fun k => hlam.1 (T k) (hTC k), fun j => ?_⟩
    · have hne : (T k).Nonempty := (mem_coalitions.1 (hTC k)).1
      rw [← hS k] at hne
      exact Finset.map_nonempty.1 hne
    · rw [Finset.sum_filter]
      have e : ∀ k, (if j ∈ S k then lam (T k) else 0) =
          lam (T k) * charVec (T k) (labelEmb G.N j) := fun k => by
        simp only [charVec, hmem k j]
        split_ifs <;> ring
      simp only [e]
      rw [hTsum fun X => lam X * charVec X (labelEmb G.N j), ← sum_filter_mem_eq]
      exact hlam.2 _ (labelEmb_mem G.N j)
  have hle := h _ S _ hgp
  have e1 : ∀ k, G.toMWG (S k) = G.v (T k) := fun k => by
    change G.v ((S k).map (labelEmb G.N)) = _
    rw [hS k]
  have e2 : G.toMWG Finset.univ = G.v G.N := by
    change G.v (Finset.univ.map (labelEmb G.N)) = _
    rw [univ_map_labelEmb]
  simp only [e1, e2] at hle
  rw [← hTsum fun X => lam X * G.v X]
  exact hle

/-- **Bridge** (O&R p. 262 ↔ MWG Exercise 18.AA.1). A TU game is balanced (O&R's weights on all
coalitions) iff its relabelling is balanced (MWG's generalised partitions). -/
theorem TUGame.isBalanced_iff_toMWG {U : Type*} [DecidableEq U] (G : TUGame U) :
    G.IsBalanced ↔ MWG.CoreFoundations.IsBalanced G.toMWG :=
  ⟨TUGame.isBalanced_toMWG, TUGame.isBalanced_of_toMWG⟩

/-! ### Proposition 262.1 (Bondareva–Shapley) -/

/-- **Proposition 262.1** (O&R, p. 262; Bondareva–Shapley). A coalitional game with
transferable payoff has a nonempty core iff it is balanced. Obtained through the bridges from
MWG's `isBalanced_of_core` and `core_nonempty_of_isBalanced` (MWG Exercise 18.AA.1). -/
theorem proposition_262_1 {U : Type*} [DecidableEq U] (G : TUGame U) :
    G.core.Nonempty ↔ G.IsBalanced := by
  constructor
  · rintro ⟨x, hx⟩
    exact TUGame.isBalanced_of_toMWG (isBalanced_of_core ⟨_, (G.core_iff_mem_tuCore x).1 hx⟩)
  · intro h
    obtain ⟨w, hw⟩ := core_nonempty_of_isBalanced (TUGame.isBalanced_toMWG h)
    rw [G.tuCore_toMWG_eq_image] at hw
    obtain ⟨x, hx, -⟩ := hw
    exact ⟨x, hx⟩

/-- **Proposition 262.1** (O&R, p. 262), descriptive alias: the Bondareva–Shapley theorem. -/
theorem bondareva_shapley {U : Type*} [DecidableEq U] (G : TUGame U) :
    G.core.Nonempty ↔ G.IsBalanced :=
  proposition_262_1 G

/-! ### The separation argument of the proof of Proposition 262.1 -/

/-- **Claim** (O&R, §13.3, p. 263), the cone of the proof:
`{∑_{S ∈ C} λ_S (1_S, v(S)) : λ_S ≥ 0}` in `ℝ^N × ℝ` (vectors written `(U → ℝ) × ℝ`). -/
def TUGame.balancingCone {U : Type*} [DecidableEq U] (G : TUGame U) : Set ((U → ℝ) × ℝ) :=
  {y | ∃ lam : Finset U → ℝ, (∀ S ∈ coalitions G.N, 0 ≤ lam S) ∧
    y = ∑ S ∈ coalitions G.N, lam S • (charVec S, G.v S)}

/-- **Claim** (O&R, §13.3, p. 263), the ray of the proof: `{(1_N, v(N) + ε) : ε > 0}`. -/
def TUGame.balancingRay {U : Type*} [DecidableEq U] (G : TUGame U) : Set ((U → ℝ) × ℝ) :=
  {y | ∃ ε : ℝ, 0 < ε ∧ y = (charVec G.N, G.v G.N + ε)}

/-- The inner product `(α_N, α) · (y_N, y) = ∑_{i ∈ N} α_i (y_N)_i + α y` on `ℝ^N × ℝ`. -/
def balancingDot {U : Type*} (N : Finset U) (a : U → ℝ) (c : ℝ) (y : (U → ℝ) × ℝ) : ℝ :=
  ∑ i ∈ N, a i * y.1 i + c * y.2

/-- The inner product is linear in its vector argument. -/
theorem balancingDot_sum {U ι : Type*} (N : Finset U) (a : U → ℝ) (c : ℝ) (s : Finset ι)
    (w : ι → ℝ) (p : ι → (U → ℝ) × ℝ) :
    balancingDot N a c (∑ k ∈ s, w k • p k) = ∑ k ∈ s, w k * balancingDot N a c (p k) := by
  simp only [balancingDot, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Prod.smul_fst,
    Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun k _ => by ring

/-- The inner product with `(1_S, t)` for `S ⊆ N` is `α(S) + α t`. -/
theorem balancingDot_charVec {U : Type*} [DecidableEq U] {N S : Finset U} (hS : S ⊆ N)
    (a : U → ℝ) (c t : ℝ) : balancingDot N a c (charVec S, t) = ∑ i ∈ S, a i + c * t := by
  simp only [balancingDot, charVec, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hS]

/-- Each generator `(1_S, v(S))`, `S ∈ C`, lies in the cone. -/
theorem TUGame.charVec_mem_balancingCone {U : Type*} [DecidableEq U] (G : TUGame U)
    {S : Finset U} (hS : S ∈ coalitions G.N) : (charVec S, G.v S) ∈ G.balancingCone := by
  refine ⟨fun T => if T = S then 1 else 0, fun T _ => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp [ite_smul, hS]

/-- **Claim** (O&R, §13.3, p. 263). If the game is balanced, the ray
`{(1_N, v(N) + ε) : ε > 0}` is disjoint from the cone generated by the `(1_S, v(S))`. -/
theorem claim_13_3_e {U : Type*} [DecidableEq U] {G : TUGame U} (h : G.IsBalanced) :
    Disjoint G.balancingRay G.balancingCone := by
  rw [Set.disjoint_left]
  rintro y ⟨ε, hε, rfl⟩ ⟨lam, hlam0, hy⟩
  have h1 := congrArg Prod.fst hy
  have h2 := congrArg Prod.snd hy
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  have hbal : IsBalancedCollection G.N lam := by
    refine isBalancedCollection_of_nonneg hlam0 fun i hi => ?_
    rw [← sum_smul_charVec_apply, ← h1]
    simp [charVec, hi]
  have := h lam hbal
  linarith

/-- **Claim** (O&R, §13.3, p. 263), the end of the proof of Proposition 262.1, corrected
(inventory E1): if a nonzero `(α_N, α)` weakly separates the cone and the ray,
`(α_N, α) · y ≥ 0` on the cone and `(α_N, α) · y ≤ 0` on the ray (the proper separation that
the cited separation theorem gives, rather than the printed strict inequality), then `α < 0`
and `x = α_N / (-α)` is in the core. -/
theorem claim_13_3_e_core {U : Type*} [DecidableEq U] (G : TUGame U) {a : U → ℝ} {c : ℝ}
    (hne : (∃ i ∈ G.N, a i ≠ 0) ∨ c ≠ 0)
    (hcone : ∀ y ∈ G.balancingCone, 0 ≤ balancingDot G.N a c y)
    (hray : ∀ y ∈ G.balancingRay, balancingDot G.N a c y ≤ 0) :
    c < 0 ∧ (fun i => a i / (-c)) ∈ G.core := by
  have hR : ∀ ε, 0 < ε → ∑ i ∈ G.N, a i + c * (G.v G.N + ε) ≤ 0 := fun ε hε => by
    have := hray _ ⟨ε, hε, rfl⟩
    rwa [balancingDot_charVec subset_rfl] at this
  rcases G.N.eq_empty_or_nonempty with h0 | hNne
  · have hc : c ≠ 0 := by
      rcases hne with ⟨i, hi, -⟩ | hc
      · simp [h0] at hi
      · exact hc
    have h1 := hR 1 one_pos
    rw [h0, Finset.sum_empty, G.v_empty] at h1
    refine ⟨lt_of_le_of_ne (by linarith) hc, ?_⟩
    rw [TUGame.mem_core_iff, h0]
    refine ⟨by simp [G.v_empty], fun S hS => ?_⟩
    obtain ⟨⟨i, hi⟩, hS0⟩ := hS
    exact absurd (hS0 hi) (Finset.notMem_empty i)
  · have hS : ∀ S ∈ coalitions G.N, 0 ≤ ∑ i ∈ S, a i + c * G.v S := fun S hS => by
      have := hcone _ (G.charVec_mem_balancingCone hS)
      rwa [balancingDot_charVec (mem_coalitions.1 hS).2] at this
    have hNC : G.N ∈ coalitions G.N := mem_coalitions.2 (isCoalition_self hNne)
    have hN := hS G.N hNC
    have h1 := hR 1 one_pos
    have hcle : c ≤ 0 := by linarith
    have hc : c ≠ 0 := by
      rintro rfl
      have hai : ∀ i ∈ G.N, 0 ≤ a i := fun i hi => by
        have := hS {i} (mem_coalitions.2
          ⟨Finset.singleton_nonempty i, Finset.singleton_subset_iff.2 hi⟩)
        simpa using this
      have hsum0 : ∑ i ∈ G.N, a i = 0 := by
        have := Finset.sum_nonneg hai
        linarith
      rcases hne with ⟨i, hi, hai0⟩ | hc0
      · exact hai0 ((Finset.sum_eq_zero_iff_of_nonneg hai).1 hsum0 i hi)
      · exact hc0 rfl
    have hneg : 0 < -c := by
      have := lt_of_le_of_ne hcle hc
      linarith
    refine ⟨by linarith, ?_⟩
    have hdiv : ∀ S : Finset U, ∑ i ∈ S, a i / (-c) = (∑ i ∈ S, a i) / (-c) :=
      fun S => (Finset.sum_div _ _ _).symm
    have hge : ∀ S ∈ coalitions G.N, G.v S ≤ ∑ i ∈ S, a i / (-c) := fun S hS' => by
      rw [hdiv, le_div_iff₀ hneg]
      have e : G.v S * -c = -(c * G.v S) := by ring
      linarith [hS S hS']
    rw [TUGame.mem_core_iff]
    refine ⟨le_antisymm ?_ (hge G.N hNC), fun S hS' => hge S (mem_coalitions.2 hS')⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [hdiv, div_le_iff₀ hneg]
    have e : (G.v G.N + ε) * -c = -(c * (G.v G.N + ε)) := by ring
    linarith [hR ε hε]

/-- **Claim** (O&R, §13.3, p. 263), the separation (263.1) as printed: for a balanced game there
is a nonzero `(α_N, α)` with `(α_N, α) · y ≥ 0` on the cone and `(α_N, α) · y < 0` on the ray.
The book derives it from a separation theorem that only gives weak separation (inventory E1);
here it is obtained from a core member `x` (Proposition 262.1), with `(α_N, α) = (x, -1)`. -/
theorem claim_13_3_e_separation {U : Type*} [DecidableEq U] {G : TUGame U}
    (h : G.IsBalanced) : ∃ (a : U → ℝ) (c : ℝ), ((∃ i ∈ G.N, a i ≠ 0) ∨ c ≠ 0) ∧
      (∀ y ∈ G.balancingCone, 0 ≤ balancingDot G.N a c y) ∧
      ∀ y ∈ G.balancingRay, balancingDot G.N a c y < 0 := by
  obtain ⟨x, hx⟩ := (proposition_262_1 G).2 h
  have hx' := (G.mem_core_iff x).1 hx
  refine ⟨x, -1, Or.inr (by norm_num), ?_, ?_⟩
  · rintro y ⟨lam, hlam, rfl⟩
    rw [balancingDot_sum]
    refine Finset.sum_nonneg fun S hS => mul_nonneg (hlam S hS) ?_
    rw [balancingDot_charVec (mem_coalitions.1 hS).2]
    linarith [hx'.2 S (mem_coalitions.1 hS)]
  · rintro y ⟨ε, hε, rfl⟩
    rw [balancingDot_charVec subset_rfl, hx'.1]
    linarith

/-! ### Exercise 263.2 -/

/-- **Exercise 263.2** (O&R, p. 263). The four-player game (players `0, 1, 2, 3` for the book's
`1, 2, 3, 4`): `v(N) = 1`, `v(S) = 3/4` for `S = {1,2}, {1,3}, {1,4}, {2,3,4}`, `0` otherwise. -/
noncomputable def exercise263Game : TUGame (Fin 4) where
  N := Finset.univ
  v S := if S = Finset.univ then 1 else
    if S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 3} ∨ S = {1, 2, 3} then 3 / 4 else 0
  v_empty := by simp +decide

/-- **Exercise 263.2** (O&R, p. 263), the weights: `1/3` on `{1,2}, {1,3}, {1,4}` and `2/3` on
`{2,3,4}`. -/
noncomputable def exercise263Weights (S : Finset (Fin 4)) : ℝ :=
  if S = {1, 2, 3} then 2 / 3 else if S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 3} then 1 / 3 else 0

/-- The support of the weights of Exercise 263.2. -/
theorem exercise263Weights_support {g : Finset (Fin 4) → ℝ} :
    ∑ S ∈ coalitions (Finset.univ : Finset (Fin 4)), exercise263Weights S * g S =
      ∑ S ∈ ({{0, 1}, {0, 2}, {0, 3}, {1, 2, 3}} : Finset (Finset (Fin 4))),
        exercise263Weights S * g S := by
  refine (Finset.sum_subset (by decide) fun S _ hS => ?_).symm
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
  simp [exercise263Weights, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2]

/-- **Exercise 263.2** (O&R, p. 263). The weights form a balanced collection. -/
theorem exercise_263_2_balanced :
    IsBalancedCollection (Finset.univ : Finset (Fin 4)) exercise263Weights := by
  refine isBalancedCollection_of_nonneg
    (fun S _ => by unfold exercise263Weights; split_ifs <;> norm_num) fun i _ => ?_
  rw [sum_filter_mem_eq, exercise263Weights_support]
  fin_cases i <;> simp +decide [Finset.sum_insert, exercise263Weights, charVec] <;> norm_num

/-- **Exercise 263.2** (O&R, p. 263). The weighted worth of the collection is
`3 · (1/3)(3/4) + (2/3)(3/4) = 5/4 > 1 = v(N)`, so the game is not balanced. -/
theorem exercise_263_2_not_balanced : ¬ exercise263Game.IsBalanced := by
  intro h
  have h1 := h _ exercise_263_2_balanced
  change ∑ S ∈ coalitions Finset.univ, exercise263Weights S * exercise263Game.v S ≤
    exercise263Game.v Finset.univ at h1
  rw [exercise263Weights_support] at h1
  simp +decide [Finset.sum_insert, exercise263Weights, exercise263Game] at h1
  norm_num at h1

/-- **Exercise 263.2** (O&R, p. 263). The game has an empty core (by Proposition 262.1 and the
balanced collection `exercise263Weights`). -/
theorem exercise_263_2 : exercise263Game.core = ∅ :=
  Set.not_nonempty_iff_eq_empty.1 fun h =>
    exercise_263_2_not_balanced ((proposition_262_1 _).1 h)

end OR.Core

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Markets with transferable payoff (O&R, §13.4.1–13.4.2, pp. 263–265)

* **Definition** (pp. 263–264): a market with transferable payoff `⟨N, ℓ, (ωᵢ), (fᵢ)⟩`
  (`TPMarket`): finitely many agents, `ℓ ≥ 1` input goods, endowments `ωᵢ ∈ ℝ^ℓ_+` and
  continuous, nondecreasing, concave production functions `fᵢ : ℝ^ℓ_+ → ℝ_+` (bundles are
  `Fin ℓ → ℝ`, the orthant is MWG's `nonnegOrthant`). Allocations (`TPMarket.IsAllocation`);
  the `S`-allocations `TPMarket.allocSet` (profiles indexed by `U`, zero off `S`); the
  associated TU game (264.1) `v(S) = max ∑_{i ∈ S} fᵢ(zᵢ)` (`TPMarket.game`, `eq_264_1`)
  and the core of a market (`TPMarket.core`).
* `claim_13_4_a`: the maximum in (264.1) is attained (the `S`-allocations form a nonempty
  compact set and the objective is continuous on it); `v(S) ≥ 0`
  (`claim_13_4_a_nonneg`); the game is superadditive (`claim_13_4_a_superadditive`) and
  hence cohesive (`TPMarket.game_isCohesive`).
* **Proposition 264.2**: every market with transferable payoff has a nonempty core
  (`proposition_264_2`): the game is balanced (`TPMarket.game_isBalanced`, the book's
  argument: average the optimal `S`-allocations with the balancing weights and apply
  Jensen's inequality), then Proposition 262.1.
* The markets with `ℓ = 2` and `fᵢ(a, b) = min {a, b}` (`minMarket`), with
  `v(S) = min {∑_S ωᵢ₁, ∑_S ωᵢ₂}` (`minMarket_worth`). **Example 265.1**: with `ωᵢ = (1, 0)`
  on `K` and `(0, 1)` on `M`, `v(S) = min {|K ∩ S|, |M ∩ S|}` (`example_265_1_a`), the core is
  nonempty (`example_265_1_b`), and for `|K| < |M|` it is the single profile "`1` on `K`, `0`
  on `M`" (`example_265_1_c`, through Example 260.1). **Exercise 265.2**: the coalitional
  form (`exercise_265_2_a_worth`) and the core `{(0, 0, 1, 1, 1)}` (`exercise_265_2_a`); the
  syndicate game (`syndicateGame`), its core (`exercise_265_2_b_core`), and the answer: the
  syndicate gets at most `3`, what its members already get together without it, and can get
  less (`exercise_265_2_b`). The interpretation is verbal.

The remarks of p. 264 on gains from cooperation and on the role of the assumptions
(`claim_13_4_b`) are verbal.
-/

namespace OR.Core

/-- Membership in the nonnegative orthant `ℝ^ℓ_+` (MWG's `nonnegOrthant`). -/
theorem market_mem_orthant_iff {ℓ : ℕ} {z : Fin ℓ → ℝ} :
    z ∈ MWG.ConsumerChoice.nonnegOrthant ℓ ↔ ∀ k, 0 ≤ z k := Iff.rfl

/-! ### Definition: markets with transferable payoff -/

/-- **Definition** (O&R, pp. 263–264). A market with transferable payoff
`⟨N, ℓ, (ωᵢ), (fᵢ)⟩`: a finite set `N` of agents, a positive number `ℓ` of input goods, for
each agent an endowment `ωᵢ ∈ ℝ^ℓ_+` and a continuous, nondecreasing and concave production
function `fᵢ : ℝ^ℓ_+ → ℝ_+` (the data off `N` are irrelevant). -/
structure TPMarket (U : Type*) (ℓ : ℕ) where
  /-- The (finite) set of agents. -/
  N : Finset U
  /-- The number of input goods is a positive integer. -/
  hℓ : 0 < ℓ
  /-- The endowments. -/
  ω : U → Fin ℓ → ℝ
  /-- Endowments are input vectors (in `ℝ^ℓ_+`). -/
  ω_mem : ∀ i ∈ N, ω i ∈ MWG.ConsumerChoice.nonnegOrthant ℓ
  /-- The production functions. -/
  f : U → (Fin ℓ → ℝ) → ℝ
  /-- Production functions take values in `ℝ_+`. -/
  f_nonneg : ∀ i ∈ N, ∀ z ∈ MWG.ConsumerChoice.nonnegOrthant ℓ, 0 ≤ f i z
  /-- Production functions are continuous on `ℝ^ℓ_+`. -/
  f_cont : ∀ i ∈ N, ContinuousOn (f i) (MWG.ConsumerChoice.nonnegOrthant ℓ)
  /-- Production functions are nondecreasing. -/
  f_mono : ∀ i ∈ N, ∀ z ∈ MWG.ConsumerChoice.nonnegOrthant ℓ, ∀ z', z ≤ z' → f i z ≤ f i z'
  /-- Production functions are concave on `ℝ^ℓ_+`. -/
  f_concave : ∀ i ∈ N, ConcaveOn ℝ (MWG.ConsumerChoice.nonnegOrthant ℓ) (f i)

/-- **Definition** (O&R, p. 264). The `S`-allocations: input vectors `(zᵢ)_{i ∈ S}` with
`∑_{i ∈ S} zᵢ = ∑_{i ∈ S} ωᵢ` (as profiles on `U`, set to `0` off `S`). -/
def TPMarket.allocSet {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (S : Finset U) :
    Set (U → Fin ℓ → ℝ) :=
  {z | (∀ i ∈ S, z i ∈ MWG.ConsumerChoice.nonnegOrthant ℓ) ∧ (∀ i, i ∉ S → z i = 0) ∧
    ∑ i ∈ S, z i = ∑ i ∈ S, M.ω i}

/-- **Definition** (O&R, p. 264). An allocation: a profile of input vectors with
`∑_{i ∈ N} zᵢ = ∑_{i ∈ N} ωᵢ`. -/
def TPMarket.IsAllocation {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (z : U → Fin ℓ → ℝ) : Prop :=
  z ∈ M.allocSet M.N

/-- The total output `∑_{i ∈ S} fᵢ(zᵢ)` of the members of `S`. -/
def TPMarket.output {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (S : Finset U)
    (z : U → Fin ℓ → ℝ) : ℝ :=
  ∑ i ∈ S, M.f i (z i)

/-- **(264.1)** (O&R, p. 264). The worth of `S`: the maximal total output of `S` over its
`S`-allocations (a supremum, attained by `claim_13_4_a`). -/
noncomputable def TPMarket.worth {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (S : Finset U) : ℝ :=
  sSup (M.output S '' M.allocSet S)

/-- The worth is the output of an `S`-allocation that maximises the output. -/
theorem TPMarket.worth_eq_of_max {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ} {S : Finset U}
    {z : U → Fin ℓ → ℝ} (hz : z ∈ M.allocSet S)
    (hmax : ∀ z' ∈ M.allocSet S, M.output S z' ≤ M.output S z) :
    M.worth S = M.output S z :=
  IsGreatest.csSup_eq ⟨⟨z, hz, rfl⟩, by rintro _ ⟨z', hz', rfl⟩; exact hmax z' hz'⟩

/-- The empty coalition has worth `0`. -/
theorem TPMarket.worth_empty {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) : M.worth ∅ = 0 := by
  have h0 : (0 : U → Fin ℓ → ℝ) ∈ M.allocSet ∅ :=
    ⟨fun i hi => absurd hi (Finset.notMem_empty i), fun _ _ => rfl, by simp⟩
  rw [M.worth_eq_of_max h0 fun z' _ => by simp [TPMarket.output]]
  simp [TPMarket.output]

/-- The endowments restricted to `S` form an `S`-allocation. -/
theorem TPMarket.allocSet_nonempty {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) {S : Finset U}
    (hS : S ⊆ M.N) : (M.allocSet S).Nonempty := by
  classical
  refine ⟨fun i => if i ∈ S then M.ω i else 0, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · simp only [hi, ↓reduceIte]
    exact M.ω_mem i (hS hi)
  · simp [hi]
  · exact Finset.sum_congr rfl fun i hi => by simp [hi]

/-- The `S`-allocations form a compact set (closed, and inside the box `[0, ∑_S ωᵢ]^U`). -/
theorem TPMarket.isCompact_allocSet {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (S : Finset U) :
    IsCompact (M.allocSet S) := by
  have h1 : IsClosed {z : U → Fin ℓ → ℝ |
      ∀ i ∈ S, z i ∈ MWG.ConsumerChoice.nonnegOrthant ℓ} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      MWG.WelfareTheorems.isClosed_nonnegOrthant.preimage (continuous_apply i)
  have h2 : IsClosed {z : U → Fin ℓ → ℝ | ∀ i, i ∉ S → z i = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  have h3 : IsClosed {z : U → Fin ℓ → ℝ | ∑ i ∈ S, z i = ∑ i ∈ S, M.ω i} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  have hcl : IsClosed (M.allocSet S) := h1.inter (h2.inter h3)
  refine (isCompact_univ_pi fun _ => isCompact_Icc
    (a := (0 : Fin ℓ → ℝ)) (b := ∑ i ∈ S, M.ω i)).of_isClosed_subset hcl ?_
  rintro z ⟨hz0, hzout, hzsum⟩
  have hz0' : ∀ j ∈ S, (0 : Fin ℓ → ℝ) ≤ z j := fun j hj => Pi.le_def.2 (hz0 j hj)
  refine Set.mem_univ_pi.2 fun i => ?_
  by_cases hi : i ∈ S
  · refine ⟨hz0' i hi, ?_⟩
    rw [← hzsum]
    exact Finset.single_le_sum hz0' hi
  · rw [hzout i hi]
    refine ⟨le_rfl, ?_⟩
    rw [← hzsum]
    exact Finset.sum_nonneg hz0'

/-- The total output of `S` is continuous on the `S`-allocations. -/
theorem TPMarket.continuousOn_output {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) {S : Finset U}
    (hS : S ⊆ M.N) : ContinuousOn (M.output S) (M.allocSet S) := by
  unfold TPMarket.output
  exact continuousOn_finsetSum _ fun i hi =>
    (M.f_cont i (hS hi)).comp (continuous_apply i).continuousOn fun z hz => hz.1 i hi

/-- **Claim** (O&R, §13.4, p. 264). The maximum in (264.1) is attained: for `S ⊆ N` some
`S`-allocation has total output `v(S)`, and no `S`-allocation produces more. -/
theorem claim_13_4_a {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ} {S : Finset U} (hS : S ⊆ M.N) :
    ∃ z ∈ M.allocSet S, M.output S z = M.worth S ∧
      ∀ z' ∈ M.allocSet S, M.output S z' ≤ M.worth S := by
  obtain ⟨z, hz, hmax⟩ := (M.isCompact_allocSet S).exists_isMaxOn (M.allocSet_nonempty hS)
    (M.continuousOn_output hS)
  have hmax' := isMaxOn_iff.1 hmax
  have hw := M.worth_eq_of_max hz hmax'
  exact ⟨z, hz, hw.symm, fun z' hz' => hw ▸ hmax' z' hz'⟩

/-- **Claim** (O&R, §13.4, p. 264). Worths are nonnegative (production functions take values
in `ℝ_+`). -/
theorem claim_13_4_a_nonneg {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ} {S : Finset U}
    (hS : S ⊆ M.N) : 0 ≤ M.worth S := by
  obtain ⟨z, hz, hzv, -⟩ := claim_13_4_a hS
  rw [← hzv]
  exact Finset.sum_nonneg fun i hi => M.f_nonneg i (hS hi) (z i) (hz.1 i hi)

/-- **Definition** (O&R, p. 264). The coalitional game `⟨N, v⟩` of a market, with `v` given by
(264.1). -/
noncomputable def TPMarket.game {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) : TUGame U where
  N := M.N
  v := M.worth
  v_empty := M.worth_empty

/-- **(264.1)** (O&R, p. 264). The worth of a coalition in the game of a market. -/
theorem eq_264_1 {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (S : Finset U) :
    M.game.v S = sSup ((fun z => ∑ i ∈ S, M.f i (z i)) '' M.allocSet S) := rfl

/-- **Definition** (O&R, p. 264). The core of a market is the core of its game. -/
def TPMarket.core {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) : Set (U → ℝ) :=
  M.game.core

/-- **Claim** (O&R, §13.4, p. 264). The game of a market is superadditive: disjoint coalitions
can pool their optimal allocations. -/
theorem claim_13_4_a_superadditive {U : Type*} [DecidableEq U] {ℓ : ℕ} (M : TPMarket U ℓ) :
    M.game.IsSuperadditive := by
  intro S T hS hT hST
  obtain ⟨zS, hzS, hzSv, -⟩ := claim_13_4_a (M := M) hS.2
  obtain ⟨zT, hzT, hzTv, -⟩ := claim_13_4_a (M := M) hT.2
  obtain ⟨-, -, -, hmax⟩ := claim_13_4_a (M := M) (Finset.union_subset hS.2 hT.2)
  have hTS : ∀ i ∈ T, i ∉ S := fun i hi hiS => Finset.disjoint_left.1 hST hiS hi
  set z : U → Fin ℓ → ℝ := fun i => if i ∈ S then zS i else zT i with hz
  have ezS : ∀ i ∈ S, z i = zS i := fun i hi => by simp [hz, hi]
  have ezT : ∀ i ∈ T, z i = zT i := fun i hi => by simp [hz, hTS i hi]
  have hzmem : z ∈ M.allocSet (S ∪ T) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
    · rcases Finset.mem_union.1 hi with h | h
      · rw [ezS i h]
        exact hzS.1 i h
      · rw [ezT i h]
        exact hzT.1 i h
    · have h1 : i ∉ S := fun h => hi (Finset.mem_union_left _ h)
      have h2 : i ∉ T := fun h => hi (Finset.mem_union_right _ h)
      simp only [hz, h1, ↓reduceIte]
      exact hzT.2.1 i h2
    · rw [Finset.sum_union hST, Finset.sum_union hST, Finset.sum_congr rfl ezS,
        Finset.sum_congr rfl ezT, hzS.2.2, hzT.2.2]
  have hout : M.output (S ∪ T) z = M.output S zS + M.output T zT := by
    unfold TPMarket.output
    rw [Finset.sum_union hST]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by rw [ezS i hi]
    · exact Finset.sum_congr rfl fun i hi => by rw [ezT i hi]
  change M.worth S + M.worth T ≤ M.worth (S ∪ T)
  rw [← hzSv, ← hzTv, ← hout]
  exact hmax z hzmem

/-- **Claim** (O&R, §13.4, p. 264). The game of a market is cohesive (from superadditivity,
`claim_13_1_a`). -/
theorem TPMarket.game_isCohesive {U : Type*} [DecidableEq U] {ℓ : ℕ} (M : TPMarket U ℓ) :
    M.game.IsCohesive :=
  claim_13_1_a (claim_13_4_a_superadditive M)

/-! ### Proposition 264.2 -/

/-- **Proposition 264.2** (O&R, p. 264), the main step: the game of a market is balanced.
With `zˢ` optimal for (264.1) and `z*ᵢ = ∑_{S ∋ i} λ_S zᵢˢ`, `z*` is an allocation and, by
concavity (Jensen's inequality with the weights `λ_S`, `S ∋ i`, which sum to `1`),
`v(N) ≥ ∑ᵢ fᵢ(z*ᵢ) ≥ ∑_S λ_S v(S)`. -/
theorem TPMarket.game_isBalanced {U : Type*} [DecidableEq U] {ℓ : ℕ} (M : TPMarket U ℓ) :
    M.game.IsBalanced := by
  intro lam hlam
  change IsBalancedCollection M.N lam at hlam
  change ∑ S ∈ coalitions M.N, lam S * M.worth S ≤ M.worth M.N
  have hsubC : ∀ S ∈ coalitions M.N, S ⊆ M.N := fun S hS => (mem_coalitions.1 hS).2
  choose! zS hzS hzSv hzSmax using
    fun S (hS : S ∈ coalitions M.N) => claim_13_4_a (M := M) (hsubC S hS)
  have hout0 : ∀ S ∈ coalitions M.N, ∀ i, i ∉ S → zS S i = 0 :=
    fun S hS i hi => (hzS S hS).2.1 i hi
  have hz0 : ∀ S ∈ coalitions M.N, ∀ i k, 0 ≤ zS S i k := by
    intro S hS i k
    by_cases hi : i ∈ S
    · exact (hzS S hS).1 i hi k
    · rw [hout0 S hS i hi]
      exact le_rfl
  set zstar : U → Fin ℓ → ℝ := fun i => ∑ S ∈ coalitions M.N, lam S • zS S i with hzstar
  have hfilt : ∀ i, zstar i =
      ∑ S ∈ (coalitions M.N).filter (fun S => i ∈ S), lam S • zS S i := by
    intro i
    rw [Finset.sum_filter, hzstar]
    refine Finset.sum_congr rfl fun S hS => ?_
    split_ifs with h
    · rfl
    · rw [hout0 S hS i h, smul_zero]
  have hzmem : zstar ∈ M.allocSet M.N := by
    refine ⟨fun i _ => ?_, fun i hi => ?_, ?_⟩
    · rw [market_mem_orthant_iff]
      intro k
      simp only [hzstar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun S hS => mul_nonneg (hlam.1 S hS).1 (hz0 S hS i k)
    · exact Finset.sum_eq_zero fun S hS => by
        rw [hout0 S hS i fun h => hi (hsubC S hS h), smul_zero]
    · calc ∑ i ∈ M.N, zstar i = ∑ S ∈ coalitions M.N, lam S • ∑ i ∈ M.N, zS S i := by
            simp only [hzstar, Finset.smul_sum]
            exact Finset.sum_comm
        _ = ∑ S ∈ coalitions M.N, ∑ i ∈ S, lam S • M.ω i := by
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [← Finset.sum_subset (hsubC S hS) fun i _ hi => hout0 S hS i hi,
              (hzS S hS).2.2, Finset.smul_sum]
        _ = ∑ i ∈ M.N, (∑ S ∈ (coalitions M.N).filter (fun S => i ∈ S), lam S) • M.ω i := by
            rw [sum_coalitions_swap]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_smul.symm
        _ = ∑ i ∈ M.N, M.ω i :=
            Finset.sum_congr rfl fun i hi => by rw [hlam.2 i hi, one_smul]
  have hjensen : ∀ i ∈ M.N, ∑ S ∈ (coalitions M.N).filter (fun S => i ∈ S),
      lam S * M.f i (zS S i) ≤ M.f i (zstar i) := by
    intro i hi
    rw [hfilt i]
    have := (M.f_concave i hi).le_map_sum (t := (coalitions M.N).filter (fun S => i ∈ S))
      (w := lam) (p := fun S => zS S i)
      (fun S hS => (hlam.1 S (Finset.mem_filter.1 hS).1).1) (hlam.2 i hi)
      (fun S hS => (hzS S (Finset.mem_filter.1 hS).1).1 i (Finset.mem_filter.1 hS).2)
    simpa only [smul_eq_mul] using this
  obtain ⟨-, -, -, hmaxN⟩ := claim_13_4_a (M := M) subset_rfl
  calc ∑ S ∈ coalitions M.N, lam S * M.worth S
      = ∑ S ∈ coalitions M.N, ∑ i ∈ S, lam S * M.f i (zS S i) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [← hzSv S hS, TPMarket.output, Finset.mul_sum]
    _ = ∑ i ∈ M.N, ∑ S ∈ (coalitions M.N).filter (fun S => i ∈ S),
          lam S * M.f i (zS S i) := sum_coalitions_swap M.N _
    _ ≤ ∑ i ∈ M.N, M.f i (zstar i) := Finset.sum_le_sum hjensen
    _ ≤ M.worth M.N := hmaxN zstar hzmem

/-- **Proposition 264.2** (O&R, p. 264). Every market with transferable payoff has a nonempty
core (the game is balanced, `TPMarket.game_isBalanced`; then Proposition 262.1). -/
theorem proposition_264_2 {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) : M.core.Nonempty := by
  classical
  exact (proposition_262_1 M.game).2 M.game_isBalanced

/-! ### Markets with `ℓ = 2` and `fᵢ(a, b) = min {a, b}` -/

/-- The market with two inputs, endowments `ω` and the production function `min {a, b}` for
every agent (the markets of Example 265.1 and Exercise 265.2). -/
noncomputable def minMarket {U : Type*} (N : Finset U) (ω : U → Fin 2 → ℝ)
    (hω : ∀ i ∈ N, ω i ∈ MWG.ConsumerChoice.nonnegOrthant 2) : TPMarket U 2 where
  N := N
  hℓ := two_pos
  ω := ω
  ω_mem := hω
  f := fun _ z => min (z 0) (z 1)
  f_nonneg := fun _ _ _ hz => le_min (market_mem_orthant_iff.1 hz 0) (market_mem_orthant_iff.1 hz 1)
  f_cont := fun _ _ => ((continuous_apply 0).min (continuous_apply 1)).continuousOn
  f_mono := fun _ _ _ _ _ h => min_le_min (Pi.le_def.1 h 0) (Pi.le_def.1 h 1)
  f_concave := fun _ _ => ⟨MWG.ConsumerChoice.convex_nonnegOrthant 2,
    fun x _ y _ a b ha hb _ => by
      simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
      exact le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hb))
        (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hb))⟩

/-- In a `min` market, `v(S) = min {∑_{i ∈ S} ωᵢ₁, ∑_{i ∈ S} ωᵢ₂}`: no allocation does better
(`∑ min ≤ min ∑`), and the equal split of the coalition's endowment attains it. -/
theorem minMarket_worth {U : Type*} {N : Finset U} {ω : U → Fin 2 → ℝ}
    {hω : ∀ i ∈ N, ω i ∈ MWG.ConsumerChoice.nonnegOrthant 2} {S : Finset U} (hS : S ⊆ N) :
    (minMarket N ω hω).worth S = min (∑ i ∈ S, ω i 0) (∑ i ∈ S, ω i 1) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [TPMarket.worth_empty]
  have hc : (0 : ℝ) < S.card := Nat.cast_pos.2 hne.card_pos
  set W : Fin 2 → ℝ := ∑ j ∈ S, ω j with hW
  have hWk : ∀ k, W k = ∑ j ∈ S, ω j k := fun k => by rw [hW, Finset.sum_apply]
  set z : U → Fin 2 → ℝ := fun i => if i ∈ S then (1 / (S.card : ℝ)) • W else 0 with hz
  have hzS : ∀ i ∈ S, z i = (1 / (S.card : ℝ)) • W := fun i hi => by simp [hz, hi]
  have hzmem : z ∈ (minMarket N ω hω).allocSet S := by
    refine ⟨fun i hi => ?_, fun i hi => by simp [hz, hi], ?_⟩
    · rw [hzS i hi, market_mem_orthant_iff]
      intro k
      rw [Pi.smul_apply, smul_eq_mul, hWk]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj =>
        market_mem_orthant_iff.1 (hω j (hS hj)) k)
    · change ∑ i ∈ S, z i = W
      rw [Finset.sum_congr rfl hzS, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_one_div_cancel hc.ne', one_smul]
  have hout : (minMarket N ω hω).output S z = min (∑ i ∈ S, ω i 0) (∑ i ∈ S, ω i 1) := by
    change ∑ i ∈ S, min (z i 0) (z i 1) = _
    rw [Finset.sum_congr rfl fun i hi => by rw [hzS i hi], Finset.sum_const, nsmul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul, hWk]
    rw [← mul_min_of_nonneg _ _ (by positivity), ← mul_assoc, mul_one_div_cancel hc.ne',
      one_mul]
  have hub : ∀ z' ∈ (minMarket N ω hω).allocSet S,
      (minMarket N ω hω).output S z' ≤ (minMarket N ω hω).output S z := by
    intro z' hz'
    have hcoord : ∀ k, ∑ i ∈ S, z' i k = ∑ i ∈ S, ω i k := fun k => by
      have := congrFun hz'.2.2 k
      simpa [Finset.sum_apply, minMarket] using this
    rw [hout, ← hcoord 0, ← hcoord 1]
    exact le_min (Finset.sum_le_sum fun i _ => min_le_left _ _)
      (Finset.sum_le_sum fun i _ => min_le_right _ _)
  rw [TPMarket.worth_eq_of_max hzmem hub, hout]

/-! ### Example 265.1 -/

/-- **Example 265.1** (O&R, p. 265). The endowments: `(1, 0)` for the agents in `K`, `(0, 1)`
for the others. -/
noncomputable def example265Endow {U : Type*} [DecidableEq U] (K : Finset U) (i : U) :
    Fin 2 → ℝ :=
  if i ∈ K then ![1, 0] else ![0, 1]

/-- The endowments of Example 265.1 are input vectors. -/
theorem example265Endow_mem {U : Type*} [DecidableEq U] (K : Finset U) (i : U) :
    example265Endow K i ∈ MWG.ConsumerChoice.nonnegOrthant 2 := by
  rw [market_mem_orthant_iff]
  intro k
  unfold example265Endow
  split_ifs <;> fin_cases k <;> simp

/-- **Example 265.1** (O&R, p. 265). The market: `N = K ∪ M`, `ℓ = 2`, `ωᵢ = (1, 0)` for
`i ∈ K`, `ωᵢ = (0, 1)` for `i ∈ M`, and `fᵢ(a, b) = min {a, b}`. -/
noncomputable def example265Market {U : Type*} [DecidableEq U] (K M : Finset U) :
    TPMarket U 2 :=
  minMarket (K ∪ M) (example265Endow K) fun i _ => example265Endow_mem K i

/-- **Example 265.1** (O&R, p. 265). `v(S) = min {|K ∩ S|, |M ∩ S|}` (`K` and `M` disjoint). -/
theorem example_265_1_a {U : Type*} [DecidableEq U] {K M : Finset U} (hKM : Disjoint K M)
    {S : Finset U} (hS : S ⊆ K ∪ M) :
    (example265Market K M).game.v S = min ((K ∩ S).card : ℝ) ((M ∩ S).card : ℝ) := by
  change (minMarket _ _ _).worth S = _
  rw [minMarket_worth hS]
  have e0 : ∀ i, example265Endow K i 0 = if i ∈ K then 1 else 0 := fun i => by
    unfold example265Endow
    split_ifs <;> simp
  have e1 : ∀ i ∈ S, example265Endow K i 1 = if i ∈ M then 1 else 0 := fun i hi => by
    unfold example265Endow
    by_cases hK : i ∈ K
    · have hM : i ∉ M := Finset.disjoint_left.1 hKM hK
      simp [hK, hM]
    · have hM : i ∈ M := (Finset.mem_union.1 (hS hi)).resolve_left hK
      simp [hK, hM]
  rw [Finset.sum_congr rfl fun i _ => e0 i, Finset.sum_congr rfl e1, Finset.sum_boole,
    Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
    Finset.inter_comm S K, Finset.inter_comm S M]

/-- **Example 265.1** (O&R, p. 265). By Proposition 264.2 the core is nonempty. -/
theorem example_265_1_b {U : Type*} [DecidableEq U] (K M : Finset U) :
    (example265Market K M).core.Nonempty :=
  proposition_264_2 _

/-- Two TU games with the same players and the same worths of all subsets of the players
have the same core. -/
theorem TUGame.core_congr {U : Type*} {G H : TUGame U} (hN : G.N = H.N)
    (hv : ∀ S, S ⊆ G.N → G.v S = H.v S) : G.core = H.core := by
  ext x
  rw [G.mem_core_iff, H.mem_core_iff, ← hN, hv G.N subset_rfl]
  exact and_congr Iff.rfl (forall_congr' fun S => imp_congr_right fun hS => by rw [hv S hS.2])

/-- **Example 265.1** (O&R, p. 265). If `|K| < |M|`, the core consists of the single profile in
which every agent in `K` receives `1` and every agent in `M` receives `0`: the game is the
market for an indivisible good of Example 260.1 with sellers `K` and buyers `M`
(`example_260_1`). -/
theorem example_265_1_c {U : Type*} [DecidableEq U] {K M : Finset U} (hKM : Disjoint K M)
    (hcard : K.card < M.card) :
    (example265Market K M).core = {x | (∀ i ∈ K, x i = 1) ∧ ∀ i ∈ M, x i = 0} := by
  have hcore : (example265Market K M).core = (indivGame M K).core := by
    refine TUGame.core_congr (Finset.union_comm K M) fun S hS => ?_
    rw [example_265_1_a hKM hS]
    change _ = ((min (S ∩ M).card (S ∩ K).card : ℕ) : ℝ)
    rw [Nat.cast_min, min_comm, Finset.inter_comm S M, Finset.inter_comm S K]
  rw [hcore]
  exact example_260_1 hKM.symm hcard

/-! ### Exercise 265.2 -/

/-- **Exercise 265.2** (O&R, p. 265). The endowments (agents `0, …, 4` for the book's
`1, …, 5`): `ω₁ = ω₂ = (2, 0)`, `ω₃ = ω₄ = ω₅ = (0, 1)`. -/
noncomputable def exercise265Endow (i : Fin 5) : Fin 2 → ℝ :=
  if i ∈ ({0, 1} : Finset (Fin 5)) then ![2, 0] else ![0, 1]

/-- **Exercise 265.2** (O&R, p. 265). The market: five agents, `fᵢ(a, b) = min {a, b}`. -/
noncomputable def exercise265Market : TPMarket (Fin 5) 2 :=
  minMarket Finset.univ exercise265Endow fun i _ => by
    rw [market_mem_orthant_iff]
    intro k
    unfold exercise265Endow
    split_ifs <;> fin_cases k <;> simp

/-- **Exercise 265.2(a)** (O&R, p. 265), the coalitional form:
`v(S) = min {2 |S ∩ {1, 2}|, |S ∩ {3, 4, 5}|}`. -/
theorem exercise_265_2_a_worth (S : Finset (Fin 5)) :
    exercise265Market.game.v S =
      ((min (2 * (S ∩ {0, 1}).card) (S \ {0, 1}).card : ℕ) : ℝ) := by
  change (minMarket _ _ _).worth S = _
  rw [minMarket_worth (Finset.subset_univ S)]
  have e0 : ∀ i, exercise265Endow i 0 = 2 * if i ∈ ({0, 1} : Finset (Fin 5)) then 1 else 0 :=
    fun i => by
      unfold exercise265Endow
      split_ifs <;> simp
  have e1 : ∀ i, exercise265Endow i 1 = if i ∉ ({0, 1} : Finset (Fin 5)) then 1 else 0 :=
    fun i => by
      unfold exercise265Endow
      by_cases h : i ∈ ({0, 1} : Finset (Fin 5)) <;> simp [h]
  rw [Finset.sum_congr rfl fun i _ => e0 i, Finset.sum_congr rfl fun i _ => e1 i,
    ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole, Finset.filter_mem_eq_inter,
    ← Finset.sdiff_eq_filter]
  push_cast
  rfl

/-- **Exercise 265.2(a)** (O&R, p. 265). The core is the single profile `(0, 0, 1, 1, 1)`.
From the coalitions `{i, j, k}` with `i ∈ {1, 2}`, `j, k ∈ {3, 4, 5}` (worth `2`):
`x₁ ≥ 2x₂` and `x₂ ≥ 2x₁`, so `x₁ = x₂ = 0`, and then the pairs among `3, 4, 5` get `2`. -/
theorem exercise_265_2_a : exercise265Market.core = {![0, 0, 1, 1, 1]} := by
  have hN : exercise265Market.game.N = Finset.univ := rfl
  ext x
  rw [Set.mem_singleton_iff]
  constructor
  · intro hx
    have key : ∀ (s : Finset (Fin 5)) (m : ℕ),
        min (2 * (s ∩ {0, 1}).card) (s \ {0, 1}).card = m → (m : ℝ) ≤ ∑ i ∈ s, x i := by
      intro s m hm
      have := TUGame.worth_le_sum_of_mem_core hx (S := s) (by rw [hN]; exact Finset.subset_univ s)
      rwa [exercise_265_2_a_worth, hm] at this
    have heff := ((exercise265Market.game.mem_core_iff x).1 hx).1
    rw [hN, exercise_265_2_a_worth,
      show min (2 * ((Finset.univ : Finset (Fin 5)) ∩ {0, 1}).card)
        ((Finset.univ : Finset (Fin 5)) \ {0, 1}).card = 3 by decide] at heff
    have h0 := key {0} 0 (by decide)
    have h1 := key {1} 0 (by decide)
    have h023 := key {0, 2, 3} 2 (by decide)
    have h024 := key {0, 2, 4} 2 (by decide)
    have h034 := key {0, 3, 4} 2 (by decide)
    have h123 := key {1, 2, 3} 2 (by decide)
    have h124 := key {1, 2, 4} 2 (by decide)
    have h134 := key {1, 3, 4} 2 (by decide)
    simp [Finset.sum_insert, Fin.sum_univ_five] at heff h0 h1 h023 h024 h034 h123 h124 h134
    funext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    have hx : ∀ i : Fin 5, (![0, 0, 1, 1, 1] : Fin 5 → ℝ) i =
        if i ∉ ({0, 1} : Finset (Fin 5)) then 1 else 0 := by
      intro i
      fin_cases i <;> simp
    have hsum : ∀ S : Finset (Fin 5), ∑ i ∈ S, (![0, 0, 1, 1, 1] : Fin 5 → ℝ) i =
        ((S \ {0, 1}).card : ℝ) := fun S => by
      rw [Finset.sum_congr rfl fun i _ => hx i, Finset.sum_boole, ← Finset.sdiff_eq_filter]
    change _ ∈ exercise265Market.game.core
    rw [TUGame.mem_core_iff, hN]
    refine ⟨?_, fun S _ => ?_⟩
    · rw [hsum, exercise_265_2_a_worth]
      exact_mod_cast (by decide : ((Finset.univ : Finset (Fin 5)) \ {0, 1}).card =
        min (2 * ((Finset.univ : Finset (Fin 5)) ∩ {0, 1}).card)
          ((Finset.univ : Finset (Fin 5)) \ {0, 1}).card)
    · rw [hsum, exercise_265_2_a_worth]
      exact_mod_cast min_le_right _ _

/-- **Exercise 265.2(b)** (O&R, p. 265). The agents `3, 4, 5` act as one block: players `0, 1`
(the book's agents `1, 2`) and `2` (the syndicate `{3, 4, 5}`). -/
def syndicateBlocks : Fin 3 → Finset (Fin 5) :=
  ![{0}, {1}, {2, 3, 4}]

/-- **Exercise 265.2(b)** (O&R, p. 265). The three-player game of the syndicate: the worth of a
set of blocks is the worth in the market of the union of its members. -/
noncomputable def syndicateGame : TUGame (Fin 3) where
  N := Finset.univ
  v T := exercise265Market.game.v (T.biUnion syndicateBlocks)
  v_empty := by
    rw [Finset.biUnion_empty]
    exact exercise265Market.game.v_empty

/-- **Exercise 265.2(b)** (O&R, p. 265). The syndicate game: a set of blocks without the
syndicate has worth `0`; with it, `0`, `2` or `3` as it contains none, one or both of the
agents `1, 2` (i.e. `v({1, s}) = v({2, s}) = 2`, `v(N) = 3`, all other worths `0`). -/
theorem syndicateGame_worth (T : Finset (Fin 3)) :
    syndicateGame.v T = ((if 2 ∈ T then (if 0 ∈ T then (if 1 ∈ T then 3 else 2) else
      (if 1 ∈ T then 2 else 0)) else 0 : ℕ) : ℝ) := by
  have hnat : ∀ T : Finset (Fin 3),
      min (2 * ((T.biUnion syndicateBlocks) ∩ {0, 1}).card)
        ((T.biUnion syndicateBlocks) \ {0, 1}).card =
      if 2 ∈ T then (if 0 ∈ T then (if 1 ∈ T then 3 else 2) else
        (if 1 ∈ T then 2 else 0)) else 0 := by decide
  change exercise265Market.game.v _ = _
  rw [exercise_265_2_a_worth, hnat T]

/-- `x(T)` for a profile of the three-player syndicate game. -/
theorem syndicate_sum (x : Fin 3 → ℝ) (T : Finset (Fin 3)) :
    ∑ i ∈ T, x i = (if 0 ∈ T then x 0 else 0) + (if 1 ∈ T then x 1 else 0) +
      (if 2 ∈ T then x 2 else 0) := by
  conv_lhs => rw [← Finset.filter_univ_mem T]
  rw [Finset.sum_filter, Fin.sum_univ_three]

/-- **Exercise 265.2(b)** (O&R, p. 265). The core of the syndicate game:
`x₁, x₂ ∈ [0, 1]` and `x₁ + x₂ + x_s = 3`. -/
theorem exercise_265_2_b_core : syndicateGame.core =
    {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 0 + x 1 + x 2 = 3} := by
  have hN : syndicateGame.N = Finset.univ := rfl
  ext x
  rw [TUGame.mem_core_iff, hN]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨heff, hS⟩
    have c : ∀ T : Finset (Fin 3), T.Nonempty → syndicateGame.v T ≤ ∑ i ∈ T, x i :=
      fun T hT => hS T ⟨hT, Finset.subset_univ T⟩
    have h0 := c {0} (Finset.singleton_nonempty 0)
    have h1 := c {1} (Finset.singleton_nonempty 1)
    have h02 := c {0, 2} (Finset.insert_nonempty _ _)
    have h12 := c {1, 2} (Finset.insert_nonempty _ _)
    rw [syndicateGame_worth, syndicate_sum] at heff h0 h1 h02 h12
    simp at heff h0 h1 h02 h12
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h0', h1, h1', h3⟩
    refine ⟨?_, fun T _ => ?_⟩
    · rw [syndicateGame_worth, syndicate_sum]
      simp
      linarith
    · rw [syndicateGame_worth, syndicate_sum]
      by_cases a : (0 : Fin 3) ∈ T <;> by_cases b : (1 : Fin 3) ∈ T <;>
        by_cases c : (2 : Fin 3) ∈ T <;> simp [a, b, c] <;> linarith

/-- **Exercise 265.2(b)** (O&R, p. 265). The core does not predict that forming the syndicate
benefits its members: in the core of the syndicate game the syndicate receives between `1` and
`3`, never more than the `3` its members receive together in the core of the market
(`exercise_265_2_a`), and possibly less (e.g. `(1, 1, 1)`). The interpretation is verbal. -/
theorem exercise_265_2_b :
    (∀ x ∈ syndicateGame.core, 1 ≤ x 2 ∧ x 2 ≤ 3) ∧ (∃ x ∈ syndicateGame.core, x 2 < 3) ∧
      ∀ x ∈ exercise265Market.core, x 2 + x 3 + x 4 = 3 := by
  rw [exercise_265_2_b_core, exercise_265_2_a]
  refine ⟨fun x hx => ?_, ⟨![1, 1, 1], ?_, ?_⟩, fun x hx => ?_⟩
  · obtain ⟨h0, h0', h1, h1', h3⟩ := hx
    constructor <;> linarith
  · simp only [Set.mem_ofPred_eq]
    norm_num
  · norm_num
  · rw [Set.mem_singleton_iff.1 hx]
    norm_num

end OR.Core

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The core and the competitive equilibria of a market (O&R, §13.4.3, pp. 265–267)

Prices are vectors `p : Fin ℓ → ℝ`; the value of a bundle is `dotProduct p z`.

* **Single input, identical production functions** (pp. 265–266; stated for any `ℓ`): the
  worth of `S` is `|S| f(∑_S ωᵢ / |S|)` and the equal split maximises total output
  (`claim_13_4_c`, `claim_13_4_c_split`); for a supergradient `p*` of `f` at the average
  endowment `ω*` ("the slope of a tangent"), with `g(z) = f(ω*) + p*(z - ω*)`, the profile
  `(g(ωᵢ))ᵢ` is in the core (`claim_13_4_d`); a supergradient exists when `ω* ≫ 0`
  (`claim_13_4_d_exists`) but need not exist otherwise (`claim_13_4_d_no_tangent`, `f = √`
  at `0`); `ω*` solves `max_z f(z) - p*(z - ωᵢ)`, `(p*, (ω*)ᵢ)` is a competitive equilibrium
  and `g(ωᵢ)` is `i`'s competitive payoff (`claim_13_4_e`); the solution need not be unique
  (`claim_13_4_e_printed_false`).
* **Definition** (p. 266): agent `i`'s problem (266.1) (`TPMarket.SolvesAgentProblem`),
  competitive equilibrium (`TPMarket.IsCompEq`), competitive payoffs (`TPMarket.compPayoff`).
* `claim_13_4_g`: in a competitive equilibrium `z*` maximises total output, so
  `v(N) = ∑ fᵢ(zᵢ*)`. **Proposition 267.1**: competitive payoffs are in the core
  (`proposition_267_1`).
* **Exercise 267.2** (corrected, see below): with `∑ ωᵢ ≫ 0` and `z*` a solution of
  `max ∑ fᵢ(zᵢ)` s.t. `∑ zᵢ ≤ ∑ ωᵢ`, the sets `∑ᵢ Xᵢ` and `{(z, y) : z ≤ ∑ zᵢ*,
  y ≥ ∑ fᵢ(zᵢ*)}` meet (`exercise_267_2_not_disjoint`) but are weakly separated by a
  hyperplane with positive output coefficient (`exercise_267_2_separation`, geometric
  Hahn–Banach); the coefficients of EVERY such hyperplane give prices `p ≥ 0` at which each
  `zᵢ*` solves (266.1) (`exercise_267_2_prices`), a competitive equilibrium when `z*` is an
  allocation (`exercise_267_2_ce_of_alloc`); some separating hyperplane gives competitive
  prices (`exercise_267_2`). Printed as "the hyperplane … defines competitive prices" it is
  false when `∑ zᵢ* < ∑ ωᵢ` (`exercise_267_2_printed_false`).
* `claim_13_4_h`: "every market with transferable payoff has a competitive equilibrium" is
  false without `∑ ωᵢ ≫ 0` (`claim_13_4_h_printed_false`: one input, `f = √`, `ω = 0`); with
  `∑ ωᵢ ≫ 0` a competitive equilibrium exists and the core is nonempty by Proposition 267.1
  (`claim_13_4_h`).

The interpretation of competitive equilibrium (trade at fixed prices, `claim_13_4_f`) and the
remarks on bargaining power (`claim_13_4_i`) are verbal.
-/

namespace OR.Core

/-! ### Prices and bundles -/

/-- The value of a sum of bundles is the sum of their values. -/
theorem market_dot_sum_sub {U : Type*} {ℓ : ℕ} (p : Fin ℓ → ℝ) (S : Finset U)
    (a b : U → Fin ℓ → ℝ) :
    ∑ i ∈ S, dotProduct p (a i - b i) = dotProduct p (∑ i ∈ S, a i - ∑ i ∈ S, b i) := by
  rw [← Finset.sum_sub_distrib, dotProduct_sum]

/-- Nonnegative prices value larger bundles more. -/
theorem market_dot_le_dot {ℓ : ℕ} {p u v : Fin ℓ → ℝ} (hp : ∀ k, 0 ≤ p k) (huv : u ≤ v) :
    dotProduct p u ≤ dotProduct p v :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (huv k) (hp k)

/-- At any prices, the net trades of an `S`-allocation are worth `0`. -/
theorem TPMarket.sum_dot_alloc {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (p : Fin ℓ → ℝ)
    {S : Finset U} {z : U → Fin ℓ → ℝ} (hz : z ∈ M.allocSet S) :
    ∑ i ∈ S, dotProduct p (z i - M.ω i) = 0 := by
  rw [market_dot_sum_sub, hz.2.2, sub_self, dotProduct_zero]

/-! ### Definition: competitive equilibrium (p. 266) -/

/-- **(266.1)** (O&R, p. 266). The bundle `zᵢ` solves agent `i`'s problem at the prices `p`:
`zᵢ ∈ ℝ^ℓ_+` maximises `fᵢ(z) - p (z - ωᵢ)` over `z ∈ ℝ^ℓ_+`. -/
def TPMarket.SolvesAgentProblem {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (p : Fin ℓ → ℝ)
    (i : U) (zi : Fin ℓ → ℝ) : Prop :=
  zi ∈ MWG.ConsumerChoice.nonnegOrthant ℓ ∧ ∀ z ∈ MWG.ConsumerChoice.nonnegOrthant ℓ,
    M.f i z - dotProduct p (z - M.ω i) ≤ M.f i zi - dotProduct p (zi - M.ω i)

/-- **Definition** (O&R, p. 266). A competitive equilibrium of a market with transferable
payoff: a price vector `p* ∈ ℝ^ℓ_+` and an allocation `(zᵢ*)` such that each `zᵢ*` solves
(266.1). -/
def TPMarket.IsCompEq {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (p : Fin ℓ → ℝ)
    (z : U → Fin ℓ → ℝ) : Prop :=
  p ∈ MWG.ConsumerChoice.nonnegOrthant ℓ ∧ M.IsAllocation z ∧
    ∀ i ∈ M.N, M.SolvesAgentProblem p i (z i)

/-- **Definition** (O&R, p. 266). The competitive payoff `fᵢ(zᵢ*) - p*(zᵢ* - ωᵢ)` of agent `i`
(the value of the maximum in (266.1)). -/
def TPMarket.compPayoff {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (p : Fin ℓ → ℝ)
    (z : U → Fin ℓ → ℝ) : U → ℝ :=
  fun i => M.f i (z i) - dotProduct p (z i - M.ω i)

/-! ### Claim 13.4 g and Proposition 267.1 -/

/-- **Claim** (O&R, §13.4, p. 267, end of the proof of Proposition 267.1). In a competitive
equilibrium `(p*, z*)` the allocation `z*` maximises total output over all allocations, so
`v(N) = ∑ᵢ fᵢ(zᵢ*)`. -/
theorem claim_13_4_g {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ} {p : Fin ℓ → ℝ}
    {z : U → Fin ℓ → ℝ} (h : M.IsCompEq p z) :
    (∀ z' ∈ M.allocSet M.N, M.output M.N z' ≤ M.output M.N z) ∧
      M.worth M.N = ∑ i ∈ M.N, M.f i (z i) := by
  have hmax : ∀ z' ∈ M.allocSet M.N, M.output M.N z' ≤ M.output M.N z := by
    intro z' hz'
    have h1 := M.sum_dot_alloc p hz'
    have h2 := M.sum_dot_alloc p h.2.1
    have h3 : ∑ i ∈ M.N, (M.f i (z' i) - dotProduct p (z' i - M.ω i)) ≤
        ∑ i ∈ M.N, (M.f i (z i) - dotProduct p (z i - M.ω i)) :=
      Finset.sum_le_sum fun i hi => (h.2.2 i hi).2 (z' i) (hz'.1 i hi)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2] at h3
    simpa [TPMarket.output] using h3
  exact ⟨hmax, M.worth_eq_of_max h.2.1 hmax⟩

/-- **Proposition 267.1** (O&R, p. 267). Every profile of competitive payoffs in a market with
transferable payoff is in the core of the market. -/
theorem proposition_267_1 {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ} {p : Fin ℓ → ℝ}
    {z : U → Fin ℓ → ℝ} (h : M.IsCompEq p z) : M.compPayoff p z ∈ M.core := by
  change M.compPayoff p z ∈ M.game.core
  rw [TUGame.mem_core_iff]
  change ∑ i ∈ M.N, M.compPayoff p z i = M.worth M.N ∧
    ∀ S, IsCoalition M.N S → M.worth S ≤ ∑ i ∈ S, M.compPayoff p z i
  refine ⟨?_, fun S hS => ?_⟩
  · simp only [TPMarket.compPayoff]
    rw [Finset.sum_sub_distrib, M.sum_dot_alloc p h.2.1, sub_zero, (claim_13_4_g h).2]
  · obtain ⟨zS, hzS, hzSv, -⟩ := claim_13_4_a (M := M) hS.2
    rw [← hzSv, TPMarket.output]
    have h1 := M.sum_dot_alloc p hzS
    calc ∑ i ∈ S, M.f i (zS i)
        = ∑ i ∈ S, (M.f i (zS i) - dotProduct p (zS i - M.ω i)) := by
          rw [Finset.sum_sub_distrib, h1, sub_zero]
      _ ≤ ∑ i ∈ S, M.compPayoff p z i :=
          Finset.sum_le_sum fun i hi => (h.2.2 i (hS.2 hi)).2 (zS i) (hzS.1 i hi)

/-! ### Identical production functions: claims 13.4 c–e (pp. 265–266) -/

/-- The average endowment `∑_{i ∈ S} ωᵢ / |S|` of `S` (`ω*` for `S = N`). -/
noncomputable def TPMarket.avgEndow {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (S : Finset U) :
    Fin ℓ → ℝ :=
  ((S.card : ℝ)⁻¹) • ∑ i ∈ S, M.ω i

open Classical in
/-- The equal split on `S`: every member of `S` gets the average endowment of `S`. -/
noncomputable def TPMarket.splitOn {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (S : Finset U) :
    U → Fin ℓ → ℝ :=
  fun i => if i ∈ S then M.avgEndow S else 0

/-- `|S|` times the average endowment of `S` is the total endowment of `S`. -/
theorem TPMarket.card_smul_avgEndow {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) {S : Finset U}
    (hS : S.Nonempty) : (S.card : ℝ) • M.avgEndow S = ∑ i ∈ S, M.ω i := by
  have hc : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hS.card_pos.ne'
  rw [TPMarket.avgEndow, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- The average endowment of a set of agents is an input vector. -/
theorem TPMarket.avgEndow_mem {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) {S : Finset U}
    (hS : S ⊆ M.N) : M.avgEndow S ∈ MWG.ConsumerChoice.nonnegOrthant ℓ := by
  intro k
  simp only [TPMarket.avgEndow, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i hi => M.ω_mem i (hS hi) k)

/-- The equal split on a nonempty `S ⊆ N` is an `S`-allocation. -/
theorem TPMarket.splitOn_mem {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) {S : Finset U}
    (hSN : S ⊆ M.N) (hS : S.Nonempty) : M.splitOn S ∈ M.allocSet S := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
  · simp only [TPMarket.splitOn, hi, ↓reduceIte]
    exact M.avgEndow_mem hSN
  · simp [TPMarket.splitOn, hi]
  · rw [Finset.sum_congr rfl fun i hi => (by simp [TPMarket.splitOn, hi] :
      M.splitOn S i = M.avgEndow S), Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      M.card_smul_avgEndow hS]

/-- The net endowments `ωᵢ - ω_S` of the members of `S` are worth `0` at any prices. -/
theorem TPMarket.sum_dot_sub_avg {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (p : Fin ℓ → ℝ)
    {S : Finset U} (hS : S.Nonempty) :
    ∑ i ∈ S, dotProduct p (M.ω i - M.avgEndow S) = 0 := by
  rw [← dotProduct_sum, Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    M.card_smul_avgEndow hS, sub_self, dotProduct_zero]

/-- **Claim** (O&R, §13.4, p. 265). If all agents have the same production function `f`, the
worth of a coalition is `v(S) = |S| f(∑_{i ∈ S} ωᵢ / |S|)` (Jensen's inequality; the book
states it for a single input, the argument works for any number of inputs). -/
theorem claim_13_4_c {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ} {f : (Fin ℓ → ℝ) → ℝ}
    (hf : ∀ i ∈ M.N, M.f i = f) {S : Finset U} (hSN : S ⊆ M.N) (hS : S.Nonempty) :
    M.worth S = S.card * f (M.avgEndow S) := by
  have hcpos : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
  have hconc : ConcaveOn ℝ (MWG.ConsumerChoice.nonnegOrthant ℓ) f := by
    obtain ⟨i, hi⟩ := hS
    rw [← hf i (hSN hi)]
    exact M.f_concave i (hSN hi)
  have hout : ∀ z, M.output S z = ∑ i ∈ S, f (z i) := fun z =>
    Finset.sum_congr rfl fun i hi => by rw [hf i (hSN hi)]
  have hsplit : M.output S (M.splitOn S) = S.card * f (M.avgEndow S) := by
    rw [hout, Finset.sum_congr rfl fun i hi => (by simp [TPMarket.splitOn, hi] :
      f (M.splitOn S i) = f (M.avgEndow S)), Finset.sum_const, nsmul_eq_mul]
  rw [M.worth_eq_of_max (M.splitOn_mem hSN hS) fun z' hz' => ?_, hsplit]
  rw [hsplit, hout]
  have hj := hconc.le_map_sum (t := S) (w := fun _ => ((S.card : ℝ))⁻¹) (p := z')
    (fun _ _ => inv_nonneg.2 hcpos.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcpos.ne'])
    (fun i hi => hz'.1 i hi)
  have e : ∑ i ∈ S, ((S.card : ℝ))⁻¹ • z' i = M.avgEndow S := by
    rw [← Finset.smul_sum, hz'.2.2]
    rfl
  rw [e, ← Finset.smul_sum, smul_eq_mul] at hj
  have := mul_le_mul_of_nonneg_left hj hcpos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at this

/-- **Claim** (O&R, §13.4, p. 265). With identical production functions, the allocation in
which each agent receives the average endowment `ω*` maximises total output. -/
theorem claim_13_4_c_split {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ} {f : (Fin ℓ → ℝ) → ℝ}
    (hf : ∀ i ∈ M.N, M.f i = f) (hN : M.N.Nonempty) :
    M.IsAllocation (M.splitOn M.N) ∧
      ∀ z' ∈ M.allocSet M.N, M.output M.N z' ≤ M.output M.N (M.splitOn M.N) := by
  refine ⟨M.splitOn_mem subset_rfl hN, fun z' hz' => ?_⟩
  obtain ⟨-, -, -, hmax⟩ := claim_13_4_a (M := M) subset_rfl
  have hw := claim_13_4_c hf subset_rfl hN
  have hs : M.output M.N (M.splitOn M.N) = M.N.card * f (M.avgEndow M.N) := by
    rw [TPMarket.output, Finset.sum_congr rfl fun i hi => (by
      simp [TPMarket.splitOn, hi, hf i hi] :
      M.f i (M.splitOn M.N i) = f (M.avgEndow M.N)), Finset.sum_const, nsmul_eq_mul]
  rw [hs, ← hw]
  exact hmax z' hz'

/-- `p` is a supergradient of `f` at `x` on `ℝ^ℓ_+` (O&R's "slope of a tangent", p. 265):
`f(z) ≤ f(x) + p (z - x)` for every `z ∈ ℝ^ℓ_+`. -/
def IsSupergradientAt {ℓ : ℕ} (f : (Fin ℓ → ℝ) → ℝ) (x p : Fin ℓ → ℝ) : Prop :=
  ∀ z ∈ MWG.ConsumerChoice.nonnegOrthant ℓ, f z ≤ f x + dotProduct p (z - x)

/-- A supergradient of a nondecreasing function at a point of `ℝ^ℓ_+` is nonnegative. -/
theorem IsSupergradientAt.nonneg {ℓ : ℕ} {f : (Fin ℓ → ℝ) → ℝ} {x p : Fin ℓ → ℝ}
    (hp : IsSupergradientAt f x p) (hx : x ∈ MWG.ConsumerChoice.nonnegOrthant ℓ)
    (hmono : ∀ z ∈ MWG.ConsumerChoice.nonnegOrthant ℓ, ∀ z', z ≤ z' → f z ≤ f z') :
    p ∈ MWG.ConsumerChoice.nonnegOrthant ℓ := by
  classical
  intro k
  have hle : x ≤ x + Pi.single k 1 := le_add_of_nonneg_right fun j => by
    by_cases h : j = k
    · subst h
      simp
    · simp [h]
  have hmem : x + Pi.single k 1 ∈ MWG.ConsumerChoice.nonnegOrthant ℓ :=
    fun j => (hx j).trans (hle j)
  have h1 := hp _ hmem
  have h2 := hmono x hx _ hle
  rw [add_sub_cancel_left, dotProduct_single, mul_one] at h1
  linarith

/-- **Claim** (O&R, §13.4, pp. 265–266). With identical production functions `f`, let `p*` be
a supergradient of `f` at the average endowment `ω*` and `g(z) = f(ω*) + p*(z - ω*)`. Then
`(g(ωᵢ))_{i ∈ N}` is in the core: `v(S) = |S| f(ω_S) ≤ |S| g(ω_S) = ∑_{i ∈ S} g(ωᵢ)` and
`v(N) = |N| f(ω*) = ∑_{i ∈ N} g(ωᵢ)`. -/
theorem claim_13_4_d {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ} {f : (Fin ℓ → ℝ) → ℝ}
    (hf : ∀ i ∈ M.N, M.f i = f) (hN : M.N.Nonempty) {p : Fin ℓ → ℝ}
    (hp : IsSupergradientAt f (M.avgEndow M.N) p) :
    (fun i => f (M.avgEndow M.N) + dotProduct p (M.ω i - M.avgEndow M.N)) ∈ M.core := by
  change _ ∈ M.game.core
  rw [TUGame.mem_core_iff]
  change ∑ i ∈ M.N, _ = M.worth M.N ∧ ∀ S, IsCoalition M.N S → M.worth S ≤ ∑ i ∈ S, _
  refine ⟨?_, fun S hS => ?_⟩
  · rw [Finset.sum_add_distrib, M.sum_dot_sub_avg p hN, add_zero, Finset.sum_const,
      nsmul_eq_mul, claim_13_4_c hf subset_rfl hN]
  · have hsplit : ∀ i, dotProduct p (M.ω i - M.avgEndow M.N) =
        dotProduct p (M.ω i - M.avgEndow S) + dotProduct p (M.avgEndow S - M.avgEndow M.N) :=
      fun i => by rw [← dotProduct_add, sub_add_sub_cancel]
    rw [claim_13_4_c hf hS.2 hS.1, Finset.sum_add_distrib, Finset.sum_congr rfl
      fun i _ => hsplit i, Finset.sum_add_distrib, M.sum_dot_sub_avg p hS.1, zero_add,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hp _ (M.avgEndow_mem hS.2)) (Nat.cast_nonneg _)

/-- **Claim** (O&R, §13.4, p. 266). With identical production functions and a supergradient
`p*` of `f` at `ω*`: (a) `ω*` solves agent `i`'s problem `max_z f(z) - p*(z - ωᵢ)` (266.1);
(b) `(p*, (ω*)ᵢ)` is a competitive equilibrium; (c) `i`'s competitive payoff is `g(ωᵢ)`. -/
theorem claim_13_4_e {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ} {f : (Fin ℓ → ℝ) → ℝ}
    (hf : ∀ i ∈ M.N, M.f i = f) (hN : M.N.Nonempty) {p : Fin ℓ → ℝ}
    (hp : IsSupergradientAt f (M.avgEndow M.N) p) :
    (∀ i ∈ M.N, M.SolvesAgentProblem p i (M.avgEndow M.N)) ∧
      M.IsCompEq p (M.splitOn M.N) ∧
      ∀ i ∈ M.N, M.compPayoff p (M.splitOn M.N) i =
        f (M.avgEndow M.N) + dotProduct p (M.ω i - M.avgEndow M.N) := by
  have hmem := M.avgEndow_mem (subset_refl M.N)
  have hsolve : ∀ i ∈ M.N, M.SolvesAgentProblem p i (M.avgEndow M.N) := by
    intro i hi
    refine ⟨hmem, fun z hz => ?_⟩
    rw [hf i hi]
    have h := hp z hz
    have e1 : dotProduct p (z - M.ω i) =
        dotProduct p (z - M.avgEndow M.N) + dotProduct p (M.avgEndow M.N - M.ω i) := by
      rw [← dotProduct_add, sub_add_sub_cancel]
    rw [e1]
    linarith
  have hfN : ∀ i ∈ M.N, M.f i = f := hf
  have hmono : ∀ z ∈ MWG.ConsumerChoice.nonnegOrthant ℓ, ∀ z', z ≤ z' → f z ≤ f z' := by
    obtain ⟨i, hi⟩ := hN
    rw [← hfN i hi]
    exact M.f_mono i hi
  refine ⟨hsolve, ⟨hp.nonneg hmem hmono, M.splitOn_mem subset_rfl hN, fun i hi => ?_⟩,
    fun i hi => ?_⟩
  · simp only [TPMarket.splitOn, hi, ↓reduceIte]
    exact hsolve i hi
  · simp only [TPMarket.compPayoff, TPMarket.splitOn, hi, ↓reduceIte, hf i hi]
    rw [← neg_sub (M.ω i) (M.avgEndow M.N), dotProduct_neg]
    ring

/-! ### Supporting hyperplanes in `ℝ^ℓ × ℝ` (geometric Hahn–Banach) -/

/-- The open set `{(w, y) : w ≫ 0, y < 0}` of `ℝ^ℓ × ℝ`. -/
theorem market_isOpen_posNeg (ℓ : ℕ) :
    IsOpen {a : (Fin ℓ → ℝ) × ℝ | (∀ k, 0 < a.1 k) ∧ a.2 < 0} := by
  have h1 : IsOpen {a : (Fin ℓ → ℝ) × ℝ | ∀ k, 0 < a.1 k} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt continuous_const ((continuous_apply k).comp continuous_fst)
  exact h1.inter (isOpen_lt continuous_snd continuous_const)

/-- A point `(w₀, y₀)` with no point `(w₀, y₀ + ε)`, `ε > 0`, of `H` above it is not interior
to `H`. -/
theorem market_not_mem_interior {ℓ : ℕ} {H : Set ((Fin ℓ → ℝ) × ℝ)} {w0 : Fin ℓ → ℝ}
    {y0 : ℝ} (htop : ∀ ε > 0, (w0, y0 + ε) ∉ H) : (w0, y0) ∉ interior H := by
  intro h
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h
  obtain ⟨ε, hε, hball⟩ := h
  refine htop (ε / 2) (half_pos hε) (hball ?_)
  rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left,
    abs_of_pos (half_pos hε)]
  exact max_lt hε (half_lt_self hε)

/-- A continuous linear functional on `ℝ^ℓ × ℝ` evaluated at `(w, y)`. -/
theorem market_clm_apply {ℓ : ℕ} (φ : (Fin ℓ → ℝ) × ℝ →L[ℝ] ℝ) (w : Fin ℓ → ℝ) (y : ℝ) :
    φ (w, y) = ∑ k, w k * φ (Pi.single k 1, 0) + y * φ (0, 1) := by
  classical
  have hw : ((w, y) : (Fin ℓ → ℝ) × ℝ) =
      ∑ k, w k • ((Pi.single k (1 : ℝ) : Fin ℓ → ℝ), (0 : ℝ)) + y • ((0 : Fin ℓ → ℝ), 1) := by
    refine Prod.ext ?_ ?_
    · ext j
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [hw, map_add, map_sum, map_smul, smul_eq_mul]
  simp only [map_smul, smul_eq_mul]

/-- The prices defined by the coefficients of a hyperplane `φ` in `ℝ^ℓ × ℝ` (input
coefficients divided by minus the output coefficient). -/
noncomputable def sepPrice {ℓ : ℕ} (φ : (Fin ℓ → ℝ) × ℝ →L[ℝ] ℝ) : Fin ℓ → ℝ :=
  fun k => -φ (Pi.single k 1, 0) / φ (0, 1)

/-- With output coefficient `r ≠ 0`, `φ(w, y) = r (y - p w)` for the prices `p = sepPrice φ`. -/
theorem sepPrice_apply {ℓ : ℕ} {φ : (Fin ℓ → ℝ) × ℝ →L[ℝ] ℝ} (hr : φ (0, 1) ≠ 0)
    (w : Fin ℓ → ℝ) (y : ℝ) : φ (w, y) = φ (0, 1) * (y - dotProduct (sepPrice φ) w) := by
  rw [market_clm_apply, mul_sub, dotProduct, Finset.mul_sum]
  have h : ∀ k, φ (0, 1) * (sepPrice φ k * w k) = -(w k * φ (Pi.single k 1, 0)) := by
    intro k
    simp only [sepPrice]
    field_simp
  simp only [h, Finset.sum_neg_distrib]
  ring

/-- **Supporting hyperplane** (geometric Hahn–Banach). Let `H ⊆ ℝ^ℓ × ℝ` be convex and contain
every `(w, y)` with `w ≫ 0`, `y < 0`; let `w₀ ≫ 0`, `y₀ ≥ 0`, and suppose no point `(w₀, y)`,
`y > y₀`, is in `H`. Then some continuous linear `φ` with positive output coefficient
`φ(0, 1) > 0` attains its maximum over `H` at `(w₀, y₀)`. -/
theorem market_supporting_hyperplane {ℓ : ℕ} {H : Set ((Fin ℓ → ℝ) × ℝ)}
    (hconv : Convex ℝ H) (hO : ∀ a : (Fin ℓ → ℝ) × ℝ, (∀ k, 0 < a.1 k) → a.2 < 0 → a ∈ H)
    {w0 : Fin ℓ → ℝ} {y0 : ℝ} (hw0 : ∀ k, 0 < w0 k) (hy0 : 0 ≤ y0)
    (htop : ∀ ε > 0, (w0, y0 + ε) ∉ H) :
    ∃ φ : (Fin ℓ → ℝ) × ℝ →L[ℝ] ℝ, 0 < φ (0, 1) ∧ ∀ h ∈ H, φ h ≤ φ (w0, y0) := by
  have hint : (w0, (-1 : ℝ)) ∈ interior H :=
    interior_maximal (fun a ha => hO a ha.1 ha.2) (market_isOpen_posNeg ℓ)
      ⟨hw0, by norm_num⟩
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior
    (market_not_mem_interior htop)
  have hcl : H ⊆ closure (interior H) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior ⟨_, hint⟩]
    exact subset_closure
  have hclosed : IsClosed {h | φ h ≤ φ (w0, y0)} := isClosed_le φ.continuous continuous_const
  refine ⟨φ, ?_, fun h hh => closure_minimal (fun a ha => (hφ a ha).le) hclosed (hcl hh)⟩
  have h1 := hφ _ hint
  rw [market_clm_apply φ w0 (-1), market_clm_apply φ w0 y0] at h1
  nlinarith

/-- **Claim** (O&R, §13.4, p. 265): "the slope of a tangent" exists at an interior point. A
concave function `f ≥ 0` on `ℝ^ℓ_+` has a supergradient at every `x ≫ 0` (supporting
hyperplane to its hypograph). -/
theorem claim_13_4_d_exists {ℓ : ℕ} {f : (Fin ℓ → ℝ) → ℝ}
    (hconc : ConcaveOn ℝ (MWG.ConsumerChoice.nonnegOrthant ℓ) f)
    (hnonneg : ∀ z ∈ MWG.ConsumerChoice.nonnegOrthant ℓ, 0 ≤ f z) {x : Fin ℓ → ℝ}
    (hx : ∀ k, 0 < x k) : ∃ p, IsSupergradientAt f x p := by
  set H : Set ((Fin ℓ → ℝ) × ℝ) :=
    {a | a.1 ∈ MWG.ConsumerChoice.nonnegOrthant ℓ ∧ a.2 ≤ f a.1} with hH
  have hxmem : x ∈ MWG.ConsumerChoice.nonnegOrthant ℓ := fun k => (hx k).le
  have hconv : Convex ℝ H := by
    intro a ha b hb s t hs ht hst
    refine ⟨hconc.1 ha.1 hb.1 hs ht hst, ?_⟩
    have := hconc.2 ha.1 hb.1 hs ht hst
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this ⊢
    nlinarith [mul_le_mul_of_nonneg_left ha.2 hs, mul_le_mul_of_nonneg_left hb.2 ht]
  obtain ⟨φ, hr, hφ⟩ := market_supporting_hyperplane hconv
    (fun a ha1 ha2 => ⟨fun k => (ha1 k).le, ha2.le.trans (hnonneg _ fun k => (ha1 k).le)⟩)
    hx (hnonneg x hxmem) (fun ε hε h => by linarith [h.2])
  refine ⟨sepPrice φ, fun z hz => ?_⟩
  have h := hφ (z, f z) ⟨hz, le_rfl⟩
  rw [sepPrice_apply hr.ne' z (f z), sepPrice_apply hr.ne' x (f x)] at h
  have h2 := le_of_mul_le_mul_left h hr
  rw [dotProduct_sub]
  linarith

/-- For `c ≥ 0` and `t = (1/(c+1))²`: `√t - c t > 0` (the square root beats every line
through the origin near `0`). -/
theorem market_sqrt_beats_line {c : ℝ} (hc : 0 ≤ c) :
    0 < √((1 / (c + 1)) ^ 2) - c * (1 / (c + 1)) ^ 2 := by
  have hc1 : 0 < c + 1 := by linarith
  rw [Real.sqrt_sq (by positivity)]
  have : c * (1 / (c + 1)) ^ 2 = (1 / (c + 1)) * (c / (c + 1)) := by
    field_simp
  rw [this]
  have h3 : c / (c + 1) < 1 := (div_lt_one hc1).2 (by linarith)
  nlinarith [one_div_pos.2 hc1]

/-- **Claim** (O&R, §13.4, p. 265), the tangent can fail to exist (inventory E6): the concave,
nondecreasing `f(z) = √z` has no supergradient at `0` (`f'(0+) = ∞`). -/
theorem claim_13_4_d_no_tangent :
    ¬ ∃ p, IsSupergradientAt (fun z : Fin 1 → ℝ => √(z 0)) 0 p := by
  rintro ⟨p, hp⟩
  set t : ℝ := (1 / (|p 0| + 1)) ^ 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have h := hp (fun _ => t) fun _ => ht0
  simp only [Pi.zero_apply, Real.sqrt_zero, zero_add, sub_zero, dotProduct,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
  have h2 := market_sqrt_beats_line (abs_nonneg (p 0))
  rw [← ht] at h2
  have h3 : p 0 * t ≤ |p 0| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht0
  linarith

/-! ### One-input, one-agent markets (for counterexamples) -/

/-- The market with one agent (`Fin 1`), one input, endowment `ω₀ ≥ 0` and production function
`z ↦ g(z₀)` for a continuous, nondecreasing, concave `g ≥ 0` on `ℝ_+`. -/
noncomputable def oneInputMarket (ω0 : ℝ) (hω0 : 0 ≤ ω0) (g : ℝ → ℝ)
    (hg0 : ∀ t, 0 ≤ t → 0 ≤ g t) (hgc : ContinuousOn g (Set.Ici 0))
    (hgm : MonotoneOn g (Set.Ici 0)) (hgcc : ConcaveOn ℝ (Set.Ici 0) g) :
    TPMarket (Fin 1) 1 where
  N := Finset.univ
  hℓ := one_pos
  ω := fun _ _ => ω0
  ω_mem := fun _ _ _ => hω0
  f := fun _ z => g (z 0)
  f_nonneg := fun _ _ _ hz => hg0 _ (hz 0)
  f_cont := fun _ _ => hgc.comp (continuous_apply 0).continuousOn fun _ hz => hz 0
  f_mono := fun _ _ _ hz _ h =>
    hgm (Set.mem_Ici.2 (hz 0)) (Set.mem_Ici.2 ((hz 0).trans (h 0))) (h 0)
  f_concave := fun _ _ =>
    (hgcc.comp_linearMap (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)).subset
      (fun _ (hz : _ ∈ MWG.ConsumerChoice.nonnegOrthant 1) => Set.mem_Ici.2 (hz 0))
      (MWG.ConsumerChoice.convex_nonnegOrthant 1)

/-- In a one-agent, one-input market, an allocation gives the agent its endowment. -/
theorem oneInputMarket_alloc {ω0 : ℝ} {hω0 : 0 ≤ ω0} {g : ℝ → ℝ} {hg0 hgc hgm hgcc}
    {z : Fin 1 → Fin 1 → ℝ}
    (hz : (oneInputMarket ω0 hω0 g hg0 hgc hgm hgcc).IsAllocation z) : z 0 0 = ω0 := by
  have h := congrFun hz.2.2 0
  simpa [oneInputMarket] using h

/-- Agent `0`'s payoff `g(z₀) - p (z - ω)` in a one-agent, one-input market. -/
theorem oneInputMarket_payoff {ω0 : ℝ} {hω0 : 0 ≤ ω0} {g : ℝ → ℝ} {hg0 hgc hgm hgcc}
    (p z : Fin 1 → ℝ) :
    (oneInputMarket ω0 hω0 g hg0 hgc hgm hgcc).f 0 z -
      dotProduct p (z - (oneInputMarket ω0 hω0 g hg0 hgc hgm hgcc).ω 0) =
      g (z 0) - p 0 * (z 0 - ω0) := by
  simp [oneInputMarket, dotProduct]

/-- The market with one agent, one input, endowment `0` and `f(z) = √z`. -/
noncomputable abbrev marketSqrt : TPMarket (Fin 1) 1 :=
  oneInputMarket 0 le_rfl (fun t => √t) (fun _ _ => Real.sqrt_nonneg _)
    Real.continuous_sqrt.continuousOn (fun _ _ _ _ h => Real.sqrt_le_sqrt h)
    Real.strictConcaveOn_sqrt.concaveOn

/-- **Claim** (O&R, §13.4, p. 267), printed false (inventory E8): "every market with
transferable payoff has a competitive equilibrium". The market with one agent, one input,
`ω = 0` and `f(z) = √z` has none: the only allocation is `z = 0`, and `0` does not maximise
`√z - p z` for any `p`. (True when `∑ ωᵢ ≫ 0`: `claim_13_4_h`.) -/
theorem claim_13_4_h_printed_false :
    ¬ ∀ (U : Type) (ℓ : ℕ) (M : TPMarket U ℓ), ∃ p z, M.IsCompEq p z := by
  intro h
  obtain ⟨p, z, hp, hz, hopt⟩ := h (Fin 1) 1 marketSqrt
  have hz0 : z 0 0 = 0 := oneInputMarket_alloc hz
  set t : ℝ := (1 / (p 0 + 1)) ^ 2 with ht
  have h1 := (hopt 0 (Finset.mem_univ (0 : Fin 1) : (0 : Fin 1) ∈ marketSqrt.N)).2
    (fun _ => t) fun _ => by positivity
  simp [marketSqrt, oneInputMarket, dotProduct, hz0] at h1
  have h2 := market_sqrt_beats_line (hp 0)
  rw [← ht] at h2
  linarith

/-- The market with one agent, one input, endowment `1` and `f(z) = z` (linear). -/
noncomputable abbrev marketLin : TPMarket (Fin 1) 1 :=
  oneInputMarket 1 zero_le_one (fun t => t) (fun _ h => h) continuousOn_id monotoneOn_id
    (concaveOn_id (convex_Ici 0))

/-- **Claim** (O&R, §13.4, p. 266), printed too strongly (inventory E6): "the solution of
`max_z (f(z) - p*(z - ωᵢ))` is `ω*`" — `ω*` is *a* solution (`claim_13_4_e`), not the only
one. With `f(z) = z`, `ω = 1` and `p* = 1` (a supergradient at `ω* = 1`), every `z` solves the
problem, e.g. `z = 2`. -/
theorem claim_13_4_e_printed_false :
    ∃ (M : TPMarket (Fin 1) 1) (f : (Fin 1 → ℝ) → ℝ) (p : Fin 1 → ℝ),
      (∀ i ∈ M.N, M.f i = f) ∧ IsSupergradientAt f (M.avgEndow M.N) p ∧
      ∃ i ∈ M.N, ∃ z, z ≠ M.avgEndow M.N ∧ M.SolvesAgentProblem p i z := by
  have havg : marketLin.avgEndow marketLin.N = fun _ => 1 := by
    ext k
    simp [TPMarket.avgEndow, oneInputMarket]
  refine ⟨marketLin, fun z => z 0, fun _ => 1, fun _ _ => rfl, fun z _ => ?_, 0,
    Finset.mem_univ _, fun _ => 2, ?_, fun _ => zero_le_two, fun z _ => ?_⟩
  · rw [havg]
    simp [dotProduct]
  · rw [havg]
    intro h
    have := congrFun h 0
    norm_num at this
  · simp [oneInputMarket, dotProduct]

/-! ### Exercise 267.2: existence of a competitive equilibrium by separation -/

/-- **Exercise 267.2** (O&R, p. 267). Agent `i`'s production set
`Xᵢ = {(zᵢ, yᵢ) ∈ ℝ^ℓ_+ × ℝ : yᵢ ≤ fᵢ(zᵢ)}`. -/
def TPMarket.prodSet {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (i : U) :
    Set ((Fin ℓ → ℝ) × ℝ) :=
  {a | a.1 ∈ MWG.ConsumerChoice.nonnegOrthant ℓ ∧ a.2 ≤ M.f i a.1}

/-- **Exercise 267.2** (O&R, p. 267). The set `∑_{i ∈ N} Xᵢ` of sums of points of the
production sets. -/
def TPMarket.aggProdSet {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) : Set ((Fin ℓ → ℝ) × ℝ) :=
  {a | ∃ (z : U → Fin ℓ → ℝ) (y : U → ℝ), (∀ i ∈ M.N, (z i, y i) ∈ M.prodSet i) ∧
    a = (∑ i ∈ M.N, z i, ∑ i ∈ M.N, y i)}

/-- **Exercise 267.2** (O&R, p. 267). The set `{(z, y) ∈ ℝ^ℓ × ℝ : z ≤ ∑ zᵢ*,
y ≥ ∑ fᵢ(zᵢ*)}`. -/
def TPMarket.upperSet267 {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (zs : U → Fin ℓ → ℝ) :
    Set ((Fin ℓ → ℝ) × ℝ) :=
  {b | b.1 ≤ ∑ i ∈ M.N, zs i ∧ ∑ i ∈ M.N, M.f i (zs i) ≤ b.2}

/-- **Exercise 267.2** (O&R, p. 267). `z*` solves `max ∑ᵢ fᵢ(zᵢ)` subject to
`∑ᵢ zᵢ ≤ ∑ᵢ ωᵢ` (over input vectors `zᵢ ∈ ℝ^ℓ_+`). -/
def TPMarket.IsSolution267 {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (zs : U → Fin ℓ → ℝ) :
    Prop :=
  (∀ i ∈ M.N, zs i ∈ MWG.ConsumerChoice.nonnegOrthant ℓ) ∧
    ∑ i ∈ M.N, zs i ≤ ∑ i ∈ M.N, M.ω i ∧
    ∀ z : U → Fin ℓ → ℝ, (∀ i ∈ M.N, z i ∈ MWG.ConsumerChoice.nonnegOrthant ℓ) →
      ∑ i ∈ M.N, z i ≤ ∑ i ∈ M.N, M.ω i → ∑ i ∈ M.N, M.f i (z i) ≤ ∑ i ∈ M.N, M.f i (zs i)

/-- The hyperplane `φ` (weakly) separates `A` from `B`: `φ a ≤ φ b` for `a ∈ A`, `b ∈ B`. -/
def MarketWeaklySeparates {ℓ : ℕ} (φ : (Fin ℓ → ℝ) × ℝ →L[ℝ] ℝ) (A B : Set ((Fin ℓ → ℝ) × ℝ)) :
    Prop :=
  ∀ a ∈ A, ∀ b ∈ B, φ a ≤ φ b

open Classical in
/-- Give the extra bundle `v` to agent `i₀` (and nothing to agents outside `N`). -/
noncomputable def TPMarket.topUp {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (z : U → Fin ℓ → ℝ)
    (i0 : U) (v : Fin ℓ → ℝ) : U → Fin ℓ → ℝ :=
  fun i => if i ∈ M.N then z i + (if i = i0 then v else 0) else 0

/-- Properties of `topUp`: the extra bundle, zero off `N`, the total. -/
theorem TPMarket.topUp_spec {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (z : U → Fin ℓ → ℝ)
    {i0 : U} (hi0 : i0 ∈ M.N) (v : Fin ℓ → ℝ) :
    (∀ i ∈ M.N, ∃ e : Fin ℓ → ℝ, M.topUp z i0 v i = z i + e ∧ (e = 0 ∨ e = v)) ∧
      (∀ i, i ∉ M.N → M.topUp z i0 v i = 0) ∧
      ∑ i ∈ M.N, M.topUp z i0 v i = ∑ i ∈ M.N, z i + v := by
  classical
  refine ⟨fun i hi => ?_, fun i hi => by simp [TPMarket.topUp, hi], ?_⟩
  · by_cases h : i = i0
    · subst h
      exact ⟨v, by simp [TPMarket.topUp, hi], Or.inr rfl⟩
    · exact ⟨0, by simp [TPMarket.topUp, hi, h], Or.inl rfl⟩
  · rw [Finset.sum_congr rfl fun i hi => (by simp [TPMarket.topUp, hi] :
      M.topUp z i0 v i = z i + (if i = i0 then v else 0)), Finset.sum_add_distrib,
      Finset.sum_ite_eq' M.N i0]
    simp [hi0]

/-- Adding a nonnegative bundle of value `0` to a solution of (266.1) keeps it a solution
(production functions are nondecreasing). -/
theorem TPMarket.solvesAgentProblem_add {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ}
    {p : Fin ℓ → ℝ} {i : U} (hi : i ∈ M.N) {x e : Fin ℓ → ℝ}
    (hx : M.SolvesAgentProblem p i x) (he : 0 ≤ e) (hpe : dotProduct p e = 0) :
    M.SolvesAgentProblem p i (x + e) := by
  have hle : x ≤ x + e := le_add_of_nonneg_right he
  refine ⟨fun k => (hx.1 k).trans (hle k), fun z hz => ?_⟩
  have h1 := hx.2 z hz
  have h2 := M.f_mono i hi x hx.1 _ hle
  have h3 : dotProduct p (x + e - M.ω i) = dotProduct p (x - M.ω i) := by
    rw [add_sub_right_comm, dotProduct_add, hpe, add_zero]
  rw [h3]
  linarith

/-- **Exercise 267.2** (O&R, p. 267): the maximisation problem has a solution (an output
maximising allocation, with any slack handed to one agent, does at least as well). -/
theorem exercise_267_2_solution_exists {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) :
    ∃ zs, M.IsSolution267 zs := by
  obtain ⟨zo, hzo, hzov, hmax⟩ := claim_13_4_a (M := M) subset_rfl
  refine ⟨zo, hzo.1, hzo.2.2.le, fun z hz hle => ?_⟩
  rcases M.N.eq_empty_or_nonempty with hN | ⟨i0, hi0⟩
  · simp [hN]
  obtain ⟨hsp1, hsp2, hsp3⟩ := M.topUp_spec z hi0 (∑ i ∈ M.N, M.ω i - ∑ i ∈ M.N, z i)
  have hv : 0 ≤ ∑ i ∈ M.N, M.ω i - ∑ i ∈ M.N, z i := sub_nonneg.2 hle
  have hzle : ∀ i ∈ M.N, z i ≤ M.topUp z i0 (∑ i ∈ M.N, M.ω i - ∑ i ∈ M.N, z i) i := by
    intro i hi
    obtain ⟨e, he, he'⟩ := hsp1 i hi
    rw [he]
    rcases he' with rfl | rfl
    · rw [add_zero]
    · exact le_add_of_nonneg_right hv
  have hmem : M.topUp z i0 (∑ i ∈ M.N, M.ω i - ∑ i ∈ M.N, z i) ∈ M.allocSet M.N := by
    refine ⟨fun i hi k => (hz i hi k).trans (hzle i hi k), hsp2, ?_⟩
    rw [hsp3, add_sub_cancel]
  calc ∑ i ∈ M.N, M.f i (z i)
      ≤ M.output M.N (M.topUp z i0 (∑ i ∈ M.N, M.ω i - ∑ i ∈ M.N, z i)) :=
        Finset.sum_le_sum fun i hi => M.f_mono i hi _ (hz i hi) _ (hzle i hi)
    _ ≤ M.worth M.N := hmax _ hmem
    _ = ∑ i ∈ M.N, M.f i (zo i) := hzov.symm

/-- `∑ᵢ Xᵢ` is convex (each `fᵢ` is concave). -/
theorem TPMarket.convex_aggProdSet {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) :
    Convex ℝ M.aggProdSet := by
  rintro _ ⟨z, y, hzy, rfl⟩ _ ⟨z', y', hzy', rfl⟩ s t hs ht hst
  refine ⟨fun i => s • z i + t • z' i, fun i => s * y i + t * y' i, fun i hi => ⟨?_, ?_⟩, ?_⟩
  · exact MWG.ConsumerChoice.convex_nonnegOrthant ℓ (hzy i hi).1 (hzy' i hi).1 hs ht hst
  · have h := (M.f_concave i hi).2 (hzy i hi).1 (hzy' i hi).1 hs ht hst
    simp only [smul_eq_mul] at h
    exact (add_le_add (mul_le_mul_of_nonneg_left (hzy i hi).2 hs)
      (mul_le_mul_of_nonneg_left (hzy' i hi).2 ht)).trans h
  · refine Prod.ext ?_ ?_
    · simp [Finset.sum_add_distrib, Finset.smul_sum]
    · simp [Finset.sum_add_distrib, Finset.mul_sum]

/-- **Exercise 267.2** (O&R, p. 267), inventory E9: the two sets of the exercise are NOT
disjoint — both contain `(∑ zᵢ*, ∑ fᵢ(zᵢ*))` — so "the hyperplane that separates" them can
only separate them weakly. -/
theorem exercise_267_2_not_disjoint {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ}
    {zs : U → Fin ℓ → ℝ} (hzs : ∀ i ∈ M.N, zs i ∈ MWG.ConsumerChoice.nonnegOrthant ℓ) :
    (∑ i ∈ M.N, zs i, ∑ i ∈ M.N, M.f i (zs i)) ∈ M.aggProdSet ∩ M.upperSet267 zs :=
  ⟨⟨zs, fun i => M.f i (zs i), fun i hi => ⟨hzs i hi, le_rfl⟩, rfl⟩, le_rfl, le_rfl⟩

/-- **Exercise 267.2** (O&R, p. 267), the separation step. If every component of `∑ ωᵢ` is
positive and `z*` solves the problem, some hyperplane with positive output coefficient weakly
separates `∑ᵢ Xᵢ` from `{(z, y) : z ≤ ∑ zᵢ*, y ≥ ∑ fᵢ(zᵢ*)}`, and it supports `∑ᵢ Xᵢ` at
`(∑ ωᵢ, ∑ fᵢ(zᵢ*))` (geometric Hahn–Banach; `∑ ωᵢ ≫ 0` is the Slater condition that makes
the output coefficient nonzero). -/
theorem exercise_267_2_separation {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ}
    (hω : ∀ k, 0 < (∑ i ∈ M.N, M.ω i) k) {zs : U → Fin ℓ → ℝ} (hzs : M.IsSolution267 zs) :
    ∃ φ : (Fin ℓ → ℝ) × ℝ →L[ℝ] ℝ, 0 < φ (0, 1) ∧
      MarketWeaklySeparates φ M.aggProdSet (M.upperSet267 zs) ∧
      ∀ a ∈ M.aggProdSet, φ a ≤ φ (∑ i ∈ M.N, M.ω i, ∑ i ∈ M.N, M.f i (zs i)) := by
  classical
  obtain ⟨i0, hi0⟩ : M.N.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hω ⟨0, M.hℓ⟩
    simp [h] at this
  set V := ∑ i ∈ M.N, M.f i (zs i) with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i hi => M.f_nonneg i hi _ (hzs.1 i hi)
  have hO : ∀ a : (Fin ℓ → ℝ) × ℝ, (∀ k, 0 < a.1 k) → a.2 < 0 → a ∈ M.aggProdSet := by
    intro a ha1 ha2
    refine ⟨fun i => if i = i0 then a.1 else 0, fun i => if i = i0 then a.2 else 0,
      fun i hi => ?_, ?_⟩
    · by_cases h : i = i0
      · subst h
        simp only [↓reduceIte]
        exact ⟨fun k => (ha1 k).le, ha2.le.trans (M.f_nonneg i hi _ fun k => (ha1 k).le)⟩
      · simp only [h, ↓reduceIte]
        exact ⟨fun _ => le_rfl, M.f_nonneg i hi _ fun _ => le_rfl⟩
    · rw [Finset.sum_ite_eq' M.N i0, Finset.sum_ite_eq' M.N i0]
      simp [hi0]
  have htop : ∀ ε > 0, (∑ i ∈ M.N, M.ω i, V + ε) ∉ M.aggProdSet := by
    rintro ε hε ⟨z, y, hzy, heq⟩
    rw [Prod.mk.injEq] at heq
    have h1 : ∑ i ∈ M.N, y i ≤ ∑ i ∈ M.N, M.f i (z i) :=
      Finset.sum_le_sum fun i hi => (hzy i hi).2
    have h2 := hzs.2.2 z (fun i hi => (hzy i hi).1) heq.1.symm.le
    linarith [heq.2]
  obtain ⟨φ, hr, hφ⟩ := market_supporting_hyperplane M.convex_aggProdSet hO hω hV0 htop
  set p := sepPrice φ with hp
  have hφap : ∀ w y, φ (w, y) = φ (0, 1) * (y - dotProduct p w) := sepPrice_apply hr.ne'
  set r := φ (0, 1) with hrdef
  have hpnn : ∀ k, 0 ≤ p k := by
    intro k
    set e := ∑ i ∈ M.N, M.ω i - ∑ i ∈ M.N, zs i + Pi.single k 1 with he
    have he0 : 0 ≤ e := add_nonneg (sub_nonneg.2 hzs.2.1) (Pi.single_nonneg.2 zero_le_one)
    obtain ⟨hsp1, -, hsp3⟩ := M.topUp_spec zs hi0 e
    have hmem : (∑ i ∈ M.N, M.ω i + Pi.single k 1, V) ∈ M.aggProdSet := by
      refine ⟨M.topUp zs i0 e, fun i => M.f i (zs i), fun i hi => ?_, ?_⟩
      · obtain ⟨e', he', he''⟩ := hsp1 i hi
        have hle : zs i ≤ zs i + e' := le_add_of_nonneg_right (by
          rcases he'' with rfl | rfl
          · exact le_rfl
          · exact he0)
        rw [he']
        exact ⟨fun k => (hzs.1 i hi k).trans (hle k), M.f_mono i hi _ (hzs.1 i hi) _ hle⟩
      · rw [hsp3, he]
        congr 1
        abel
    have h := hφ _ hmem
    rw [hφap, hφap, dotProduct_add, dotProduct_single, mul_one] at h
    have h2 := le_of_mul_le_mul_left h hr
    linarith
  refine ⟨φ, hr, fun a ha b hb => (hφ a ha).trans ?_, hφ⟩
  rw [hφap, hφap]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  have h1 : dotProduct p b.1 ≤ dotProduct p (∑ i ∈ M.N, zs i) := market_dot_le_dot hpnn hb.1
  have h2 : dotProduct p (∑ i ∈ M.N, zs i) ≤ dotProduct p (∑ i ∈ M.N, M.ω i) :=
    market_dot_le_dot hpnn hzs.2.1
  linarith [hb.2]

/-- **Exercise 267.2** (O&R, p. 267), the prices. For ANY hyperplane `φ` with positive output
coefficient that weakly separates `∑ᵢ Xᵢ` from `{(z, y) : z ≤ ∑ zᵢ*, y ≥ ∑ fᵢ(zᵢ*)}` (where
the `zᵢ*` are input vectors), the coefficients define prices `p = sepPrice φ ≥ 0` at which
each `zᵢ*` solves agent `i`'s problem (266.1). -/
theorem exercise_267_2_prices {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ} {zs : U → Fin ℓ → ℝ}
    (hzs : ∀ i ∈ M.N, zs i ∈ MWG.ConsumerChoice.nonnegOrthant ℓ)
    {φ : (Fin ℓ → ℝ) × ℝ →L[ℝ] ℝ} (hr : 0 < φ (0, 1))
    (hsep : MarketWeaklySeparates φ M.aggProdSet (M.upperSet267 zs)) :
    sepPrice φ ∈ MWG.ConsumerChoice.nonnegOrthant ℓ ∧
      ∀ i ∈ M.N, M.SolvesAgentProblem (sepPrice φ) i (zs i) := by
  classical
  set p := sepPrice φ with hp
  have hφap : ∀ w y, φ (w, y) = φ (0, 1) * (y - dotProduct p w) := sepPrice_apply hr.ne'
  set r := φ (0, 1) with hrdef
  have hA := (exercise_267_2_not_disjoint hzs).1
  have hB := (exercise_267_2_not_disjoint hzs).2
  refine ⟨fun k => ?_, fun i hi => ⟨hzs i hi, fun z hz => ?_⟩⟩
  · have hb : (∑ i ∈ M.N, zs i - Pi.single k 1, ∑ i ∈ M.N, M.f i (zs i)) ∈
        M.upperSet267 zs := ⟨sub_le_self _ (Pi.single_nonneg.2 zero_le_one), le_rfl⟩
    have h := hsep _ hA _ hb
    rw [hφap, hφap, dotProduct_sub, dotProduct_single, mul_one] at h
    have h2 := le_of_mul_le_mul_left h hr
    linarith
  · set w := Function.update zs i z with hw
    have hwmem : ∀ j ∈ M.N, w j ∈ MWG.ConsumerChoice.nonnegOrthant ℓ := by
      intro j hj
      by_cases h : j = i
      · subst h
        simp [hw, hz]
      · simp only [hw, Function.update_of_ne h]
        exact hzs j hj
    have hwA : (∑ j ∈ M.N, w j, ∑ j ∈ M.N, M.f j (w j)) ∈ M.aggProdSet :=
      ⟨w, fun j => M.f j (w j), fun j hj => ⟨hwmem j hj, le_rfl⟩, rfl⟩
    have h := hsep _ hwA _ hB
    rw [hφap, hφap] at h
    have h2 := le_of_mul_le_mul_left h hr
    have key : ∀ u : U → Fin ℓ → ℝ, ∑ j ∈ M.N, M.f j (u j) - dotProduct p (∑ j ∈ M.N, u j) =
        (M.f i (u i) - dotProduct p (u i)) +
          ∑ j ∈ M.N.erase i, (M.f j (u j) - dotProduct p (u j)) := by
      intro u
      rw [dotProduct_sum, ← Finset.sum_sub_distrib]
      exact (Finset.add_sum_erase M.N (fun j => M.f j (u j) - dotProduct p (u j)) hi).symm
    have hrest : ∑ j ∈ M.N.erase i, (M.f j (w j) - dotProduct p (w j)) =
        ∑ j ∈ M.N.erase i, (M.f j (zs j) - dotProduct p (zs j)) :=
      Finset.sum_congr rfl fun j hj => by
        rw [hw, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [key w, key zs, hrest] at h2
    have hwi : w i = z := by simp [hw]
    rw [hwi] at h2
    rw [dotProduct_sub, dotProduct_sub]
    linarith

/-- **Exercise 267.2** (O&R, p. 267): if the solution `z*` is an allocation (it uses up the
endowments and is `0` off `N`), the prices of any separating hyperplane with positive output
coefficient form a competitive equilibrium `(p, z*)`. -/
theorem exercise_267_2_ce_of_alloc {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ}
    {zs : U → Fin ℓ → ℝ} (hzs : M.IsAllocation zs) {φ : (Fin ℓ → ℝ) × ℝ →L[ℝ] ℝ}
    (hr : 0 < φ (0, 1)) (hsep : MarketWeaklySeparates φ M.aggProdSet (M.upperSet267 zs)) :
    M.IsCompEq (sepPrice φ) zs :=
  ⟨(exercise_267_2_prices hzs.1 hr hsep).1, hzs, (exercise_267_2_prices hzs.1 hr hsep).2⟩

/-- **Exercise 267.2** (O&R, p. 267), corrected (inventory E9). Let every component of
`∑ ωᵢ` be positive and let `z*` solve `max ∑ fᵢ(zᵢ)` s.t. `∑ zᵢ ≤ ∑ ωᵢ`. Then some hyperplane
with positive output coefficient weakly separates `∑ᵢ Xᵢ` from
`{(z, y) : z ≤ ∑ zᵢ*, y ≥ ∑ fᵢ(zᵢ*)}` and its coefficients are competitive prices: with them,
`z*` plus the unused endowment (of value `0`) handed to one agent is a competitive
equilibrium. -/
theorem exercise_267_2 {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ}
    (hω : ∀ k, 0 < (∑ i ∈ M.N, M.ω i) k) {zs : U → Fin ℓ → ℝ} (hzs : M.IsSolution267 zs) :
    ∃ φ : (Fin ℓ → ℝ) × ℝ →L[ℝ] ℝ, 0 < φ (0, 1) ∧
      MarketWeaklySeparates φ M.aggProdSet (M.upperSet267 zs) ∧ ∃ z, M.IsCompEq (sepPrice φ) z := by
  obtain ⟨φ, hr, hsep, hsupp⟩ := exercise_267_2_separation hω hzs
  obtain ⟨hpnn, hsolve⟩ := exercise_267_2_prices hzs.1 hr hsep
  set p := sepPrice φ with hp
  obtain ⟨i0, hi0⟩ : M.N.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hω ⟨0, M.hℓ⟩
    simp [h] at this
  set e := ∑ i ∈ M.N, M.ω i - ∑ i ∈ M.N, zs i with he
  have he0 : 0 ≤ e := sub_nonneg.2 hzs.2.1
  have hpe : dotProduct p e = 0 := by
    have h := hsupp _ (exercise_267_2_not_disjoint hzs.1).1
    rw [sepPrice_apply hr.ne' (∑ i ∈ M.N, zs i), sepPrice_apply hr.ne' (∑ i ∈ M.N, M.ω i)] at h
    have h2 := le_of_mul_le_mul_left h hr
    have h3 := market_dot_le_dot hpnn hzs.2.1
    rw [he, dotProduct_sub]
    linarith
  obtain ⟨hsp1, hsp2, hsp3⟩ := M.topUp_spec zs hi0 e
  have hagent : ∀ i ∈ M.N, M.SolvesAgentProblem p i (M.topUp zs i0 e i) := by
    intro i hi
    obtain ⟨e', he', he''⟩ := hsp1 i hi
    rw [he']
    rcases he'' with rfl | rfl
    · rw [add_zero]
      exact hsolve i hi
    · exact M.solvesAgentProblem_add hi (hsolve i hi) he0 hpe
  exact ⟨φ, hr, hsep, M.topUp zs i0 e, hpnn,
    ⟨fun i hi => (hagent i hi).1, hsp2, by rw [hsp3, he, add_sub_cancel]⟩, hagent⟩

/-- The market with one agent, one input, endowment `1` and `f = 0`. -/
noncomputable abbrev marketZero : TPMarket (Fin 1) 1 :=
  oneInputMarket 1 zero_le_one (fun _ => 0) (fun _ _ => le_rfl) continuousOn_const
    monotoneOn_const (concaveOn_const 0 (convex_Ici 0))

/-- The hyperplane `φ(z, y) = y - z₀` in `ℝ × ℝ`. -/
noncomputable def market267Hyperplane : (Fin 1 → ℝ) × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ)

/-- `φ(z, y) = y - z₀`. -/
theorem market267Hyperplane_apply (w : Fin 1 → ℝ) (y : ℝ) :
    market267Hyperplane (w, y) = y - w 0 := rfl

/-- **Exercise 267.2** (O&R, p. 267), printed form false (inventory E9): "the coefficients of
the hyperplane that separates `∑ᵢ Xᵢ` from `{(z, y) : z ≤ ∑ zᵢ*, y ≥ ∑ fᵢ(zᵢ*)}` define
competitive prices". One agent, one input, `ω = 1`, `f = 0`: `z* = 0` solves the problem, the
hyperplane `y - z = 0` separates the two sets with output coefficient `1`, but its price
`p = 1` is not a competitive price (the agent then demands `0`, not his endowment `1`). The
separating hyperplane is not unique, and only the one supporting `∑ᵢ Xᵢ` at `(∑ ωᵢ, ·)`, or any
one when `z*` is an allocation, works (`exercise_267_2`, `exercise_267_2_ce_of_alloc`). -/
theorem exercise_267_2_printed_false :
    ∃ (M : TPMarket (Fin 1) 1) (zs : Fin 1 → Fin 1 → ℝ) (φ : (Fin 1 → ℝ) × ℝ →L[ℝ] ℝ),
      (∀ k, 0 < (∑ i ∈ M.N, M.ω i) k) ∧ M.IsSolution267 zs ∧ 0 < φ (0, 1) ∧
      MarketWeaklySeparates φ M.aggProdSet (M.upperSet267 zs) ∧
        ¬ ∃ z, M.IsCompEq (sepPrice φ) z := by
  have hp : sepPrice market267Hyperplane = fun _ => 1 := by
    ext k
    fin_cases k
    simp [sepPrice, market267Hyperplane_apply]
  refine ⟨marketZero, 0, market267Hyperplane, fun k => by simp [oneInputMarket],
    ⟨fun _ _ _ => le_rfl, fun k => by simp [oneInputMarket], fun _ _ _ => by
      simp [oneInputMarket]⟩, by simp [market267Hyperplane_apply], ?_, ?_⟩
  · rintro _ ⟨z, y, hzy, rfl⟩ b hb
    have h0 := hzy 0 (Finset.mem_univ _)
    have hb1 := hb.1 0
    have hb2 := hb.2
    simp only [marketZero, oneInputMarket, TPMarket.prodSet, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Pi.zero_apply] at h0 hb1 hb2 ⊢
    rw [market267Hyperplane_apply, market267Hyperplane_apply]
    have := h0.1 0
    linarith [h0.2]
  · rintro ⟨z, hpnn, hz, hopt⟩
    have hz0 : z 0 0 = 1 := oneInputMarket_alloc hz
    have h1 := (hopt 0 (Finset.mem_univ _)).2 0 fun _ => le_rfl
    rw [hp] at h1
    simp [oneInputMarket, dotProduct, hz0] at h1
    linarith

/-- **Claim** (O&R, §13.4, p. 267), corrected (inventory E8): if every component of `∑ ωᵢ`
is positive, the market has a competitive equilibrium (Exercise 267.2), and hence, by
Proposition 267.1, a nonempty core ("an alternative route" to Proposition 264.2). -/
theorem claim_13_4_h {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ}
    (hω : ∀ k, 0 < (∑ i ∈ M.N, M.ω i) k) :
    (∃ p z, M.IsCompEq p z) ∧ M.core.Nonempty := by
  obtain ⟨zs, hzs⟩ := exercise_267_2_solution_exists M
  obtain ⟨φ, -, -, z, hz⟩ := exercise_267_2 hω hzs
  exact ⟨⟨_, z, hz⟩, ⟨_, proposition_267_1 hz⟩⟩

end OR.Core

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A production economy with indivisible inputs (O&R, Exercise 268.1, p. 268)

A market with transferable payoff with a capitalist `c` endowed with `(1, 0)`, `k` workers `W`
endowed with `(0, 1)` each, and a common production function `f` on `ℝ²_+` (continuous,
nondecreasing, concave, `≥ 0`) with `f(0, m) = 0` for all `m`, `f(1, 0) = 0` and
`lim_{m → ∞} f(1, m) < ∞` (`Exercise268Hyp`, satisfied by `f(a, b) = min {a, b, 1}`,
`exercise268Hyp_min`). The inputs are indivisible: the worth (264.1) of a coalition is the
maximal output over INTEGER allocations (`intWorth268`), a departure from the market
definition, where inputs are in `ℝ^ℓ_+` (inventory E12).

* **Exercise 268.1**, the associated game: `v(S) = f(1, |S ∩ W|)` if `c ∈ S` and `0`
  otherwise (`intWorth268_eq`), i.e. the game of Exercise 259.3 with
  `f̂(m) = f(1, m)` (`exercise_268_1_a`), where `f̂(0) = 0`, `f̂` is nondecreasing, has
  nonincreasing increments and converges (`exercise_268_1_a_fhat`).
* The limit lemma: for nondecreasing, discretely concave, convergent `g : ℕ → ℝ`,
  `k (g(k) - g(k-1)) → 0` (`market268_mul_increment_small`).
* **Exercise 268.1**: for every `ε > 0` there is `k*(ε)` such that for `k > k*(ε)` every core
  member gives the capitalist at least `f(1, k) - ε` (`exercise_268_1`), via the core of
  Exercise 259.3 (`exercise_259_3`).
* The economic interpretation (as the number of workers grows, the core gives almost all of
  the output to the scarce input, as competitive equilibrium does) is verbal.
-/

namespace OR.Core

/-- **Exercise 268.1** (O&R, p. 268): the assumptions on the common production function
`f : ℝ²_+ → ℝ_+` — those of a market (continuous, nondecreasing, concave, nonnegative) and
`f(0, m) = 0` for all `m`, `f(1, 0) = 0`, `lim_{m → ∞} f(1, m) < ∞` (inputs indivisible, so
`m` ranges over `ℕ`). -/
structure Exercise268Hyp (f : (Fin 2 → ℝ) → ℝ) : Prop where
  /-- Output is nonnegative. -/
  nonneg : ∀ z ∈ MWG.ConsumerChoice.nonnegOrthant 2, 0 ≤ f z
  /-- `f` is continuous on `ℝ²_+`. -/
  cont : ContinuousOn f (MWG.ConsumerChoice.nonnegOrthant 2)
  /-- `f` is nondecreasing. -/
  mono : ∀ z ∈ MWG.ConsumerChoice.nonnegOrthant 2, ∀ z', z ≤ z' → f z ≤ f z'
  /-- `f` is concave on `ℝ²_+`. -/
  concave : ConcaveOn ℝ (MWG.ConsumerChoice.nonnegOrthant 2) f
  /-- No output without the first input: `f(0, m) = 0`. -/
  zero_left : ∀ m : ℕ, f ![0, (m : ℝ)] = 0
  /-- No output without workers: `f(1, 0) = 0`. -/
  one_zero : f ![1, 0] = 0
  /-- `lim_{m → ∞} f(1, m)` exists and is finite. -/
  lim : ∃ L, Filter.Tendsto (fun m : ℕ => f ![1, (m : ℝ)]) Filter.atTop (nhds L)

/-- The hypotheses of Exercise 268.1 are satisfiable: `f(a, b) = min {a, b, 1}`. -/
theorem exercise268Hyp_min : Exercise268Hyp fun z => min (min (z 0) (z 1)) 1 where
  nonneg z hz := le_min (le_min (hz 0) (hz 1)) zero_le_one
  cont := (((continuous_apply 0).min (continuous_apply 1)).min continuous_const).continuousOn
  mono _ _ _ h := min_le_min (min_le_min (h 0) (h 1)) le_rfl
  concave := ⟨MWG.ConsumerChoice.convex_nonnegOrthant 2, fun x _ y _ a b ha hb hab => by
    simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    refine le_min (le_min ?_ ?_) ?_
    · exact add_le_add
        (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) ha)
        (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) hb)
    · exact add_le_add
        (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) ha)
        (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) hb)
    · calc a * min (min (x 0) (x 1)) 1 + b * min (min (y 0) (y 1)) 1 ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
        _ = 1 := by rw [mul_one, mul_one, hab]⟩
  zero_left m := by simp
  one_zero := by simp
  lim := ⟨1, tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨1, fun m hm => by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    simp [min_eq_left this]⟩)⟩

/-! ### The market with indivisible inputs -/

/-- **Exercise 268.1** (O&R, p. 268). The endowments (as integer vectors): `(1, 0)` for the
capitalist `c`, `(0, 1)` for each worker in `W` (and `0` for anybody else). -/
def endow268 {U : Type*} [DecidableEq U] (c : U) (W : Finset U) (i : U) : Fin 2 → ℕ :=
  if i = c then ![1, 0] else if i ∈ W then ![0, 1] else 0

/-- **Exercise 268.1** (O&R, p. 268). Integer `S`-allocations: profiles of integer input
vectors, `0` off `S`, with `∑_{i ∈ S} zᵢ = ∑_{i ∈ S} ωᵢ`. -/
def intAllocSet268 {U : Type*} [DecidableEq U] (c : U) (W S : Finset U) :
    Set (U → Fin 2 → ℕ) :=
  {z | (∀ i, i ∉ S → z i = 0) ∧ ∑ i ∈ S, z i = ∑ i ∈ S, endow268 c W i}

/-- An integer input vector as a real one. -/
def market268ToReal (v : Fin 2 → ℕ) : Fin 2 → ℝ := fun k => (v k : ℝ)

/-- **Exercise 268.1** (O&R, p. 268). The worth (264.1) with indivisible inputs: the maximal
output of `S` over integer `S`-allocations (a supremum, attained by `intWorth268_eq`). -/
noncomputable def intWorth268 {U : Type*} [DecidableEq U] (f : (Fin 2 → ℝ) → ℝ) (c : U)
    (W S : Finset U) : ℝ :=
  sSup ((fun z => ∑ i ∈ S, f (market268ToReal (z i))) '' intAllocSet268 c W S)

/-- `market268ToReal v = (v₀, v₁)`. -/
theorem market268ToReal_eq (v : Fin 2 → ℕ) : market268ToReal v = ![(v 0 : ℝ), (v 1 : ℝ)] := by
  ext k
  fin_cases k <;> rfl

/-- The capitalist's input: `ωᵢ₀ = 1` if `i = c`, else `0`. -/
theorem endow268_zero {U : Type*} [DecidableEq U] (c : U) (W : Finset U) (i : U) :
    endow268 c W i 0 = if i = c then 1 else 0 := by
  unfold endow268
  split_ifs <;> simp

/-- The workers' input: `ωᵢ₁ = 1` if `i ∈ W`, else `0` (`c ∉ W`). -/
theorem endow268_one {U : Type*} [DecidableEq U] {c : U} {W : Finset U} (hc : c ∉ W)
    (i : U) : endow268 c W i 1 = if i ∈ W then 1 else 0 := by
  unfold endow268
  split_ifs <;> simp_all

/-- The total endowment of `S`: `(1, |S ∩ W|)` if `c ∈ S`, `(0, |S ∩ W|)` otherwise. -/
theorem sum_endow268 {U : Type*} [DecidableEq U] {c : U} {W : Finset U} (hc : c ∉ W)
    (S : Finset U) :
    (∑ i ∈ S, endow268 c W i) 0 = (if c ∈ S then 1 else 0) ∧
      (∑ i ∈ S, endow268 c W i) 1 = (S ∩ W).card := by
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_apply, Finset.sum_congr rfl fun i _ => endow268_zero c W i,
      Finset.sum_ite_eq' S c]
  · rw [Finset.sum_apply, Finset.sum_congr rfl fun i _ => endow268_one hc i, Finset.sum_boole,
      Finset.filter_mem_eq_inter]
    simp

/-- The input vectors `(a, b)` with `a, b ≥ 0` are in `ℝ²_+`. -/
theorem market268_mem_orthant {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ![a, b] ∈ MWG.ConsumerChoice.nonnegOrthant 2 := by
  intro k
  fin_cases k
  · exact ha
  · exact hb

/-- `f(1, a) ≤ f(1, b)` for `a ≤ b` (monotonicity in the second input). -/
theorem Exercise268Hyp.mono_one {f : (Fin 2 → ℝ) → ℝ} (hf : Exercise268Hyp f) {a b : ℕ}
    (hab : a ≤ b) : f ![1, (a : ℝ)] ≤ f ![1, (b : ℝ)] := by
  refine hf.mono _ (market268_mem_orthant zero_le_one (Nat.cast_nonneg a)) _ fun k => ?_
  fin_cases k
  · exact le_rfl
  · simpa using hab

/-- **Exercise 268.1** (O&R, p. 268). With indivisible inputs the worth of a coalition is
`v(S) = f(1, |S ∩ W|)` if `c ∈ S` and `0` otherwise: the whole capital unit goes to one agent
(the only one who can produce), who works it with all the workers of `S`. -/
theorem intWorth268_eq {U : Type*} [DecidableEq U] {f : (Fin 2 → ℝ) → ℝ}
    (hf : Exercise268Hyp f) {c : U} {W : Finset U} (hc : c ∉ W) (S : Finset U) :
    intWorth268 f c W S = if c ∈ S then f ![1, ((S ∩ W).card : ℝ)] else 0 := by
  obtain ⟨h0, h1⟩ := sum_endow268 hc S
  set m := (S ∩ W).card with hm
  set F : ℝ := f ![1, (m : ℝ)] with hF
  -- every integer allocation produces at most `(total capital) · F`
  have hbound : ∀ z ∈ intAllocSet268 c W S, ∑ i ∈ S, f (market268ToReal (z i)) ≤
      ((if c ∈ S then 1 else 0 : ℕ) : ℝ) * F := by
    intro z hz
    have hz0 : ∑ i ∈ S, z i 0 = if c ∈ S then 1 else 0 := by
      rw [← Finset.sum_apply, hz.2, h0]
    have hz1 : ∑ i ∈ S, z i 1 = m := by
      rw [← Finset.sum_apply, hz.2, h1]
    have hterm : ∀ i ∈ S, f (market268ToReal (z i)) ≤ (z i 0 : ℝ) * F := by
      intro i hi
      have hle0 : z i 0 ≤ 1 := by
        have := Finset.single_le_sum (f := fun j => z j 0) (fun _ _ => Nat.zero_le _) hi
        split_ifs at hz0 <;> omega
      have hle1 : z i 1 ≤ m := by
        have := Finset.single_le_sum (f := fun j => z j 1) (fun _ _ => Nat.zero_le _) hi
        omega
      rw [market268ToReal_eq]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle0 with h | h
      · rw [h, Nat.cast_zero, zero_mul, hf.zero_left]
      · rw [h, Nat.cast_one, one_mul]
        exact hf.mono_one hle1
    calc ∑ i ∈ S, f (market268ToReal (z i)) ≤ ∑ i ∈ S, (z i 0 : ℝ) * F := Finset.sum_le_sum hterm
      _ = ((∑ i ∈ S, z i 0 : ℕ) : ℝ) * F := by rw [Nat.cast_sum, Finset.sum_mul]
      _ = _ := by rw [hz0]
  by_cases hcS : c ∈ S
  · -- give the capital and all the workers' labour to the capitalist
    set z : U → Fin 2 → ℕ := fun i => if i = c then ![1, m] else 0 with hzdef
    have hzmem : z ∈ intAllocSet268 c W S := by
      refine ⟨fun i hi => ?_, ?_⟩
      · have : i ≠ c := fun h => hi (h ▸ hcS)
        simp [hzdef, this]
      · rw [Finset.sum_ite_eq' S c]
        simp only [hcS, ↓reduceIte]
        ext k
        fin_cases k
        · simp [h0, hcS]
        · simp [h1]
    have hzout : ∑ i ∈ S, f (market268ToReal (z i)) = F := by
      rw [Finset.sum_congr rfl fun i _ => (show f (market268ToReal (z i)) =
        if i = c then F else 0 by
          by_cases h : i = c
          · simp only [hzdef, h, ↓reduceIte, hF, market268ToReal_eq]
            simp
          · simp only [hzdef, h, ↓reduceIte, market268ToReal_eq]
            simpa using hf.zero_left 0), Finset.sum_ite_eq' S c]
      simp only [hcS, ↓reduceIte]
    simp only [hcS, ↓reduceIte]
    refine IsGreatest.csSup_eq ⟨⟨z, hzmem, hzout⟩, ?_⟩
    rintro _ ⟨z', hz', rfl⟩
    simpa [hcS] using hbound z' hz'
  · -- nobody can produce
    set z : U → Fin 2 → ℕ := fun i => if i ∈ S then endow268 c W i else 0 with hzdef
    have hzmem : z ∈ intAllocSet268 c W S :=
      ⟨fun i hi => by simp [hzdef, hi], Finset.sum_congr rfl fun i hi => by simp [hzdef, hi]⟩
    have hzout : ∑ i ∈ S, f (market268ToReal (z i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hic : i ≠ c := fun h => hcS (h ▸ hi)
      rw [market268ToReal_eq]
      have : z i 0 = 0 := by simp [hzdef, hi, endow268_zero, hic]
      rw [this, Nat.cast_zero]
      exact hf.zero_left _
    simp only [hcS, ↓reduceIte]
    refine IsGreatest.csSup_eq ⟨⟨z, hzmem, hzout⟩, ?_⟩
    rintro _ ⟨z', hz', rfl⟩
    simpa [hcS] using hbound z' hz'

/-- **Exercise 268.1** (O&R, p. 268). The coalitional game of the market with indivisible
inputs: players `{c} ∪ W`, worths `intWorth268`. -/
noncomputable def indivGame268 {U : Type*} [DecidableEq U] (f : (Fin 2 → ℝ) → ℝ)
    (hf : Exercise268Hyp f) (c : U) (W : Finset U) (hc : c ∉ W) : TUGame U where
  N := insert c W
  v := intWorth268 f c W
  v_empty := by rw [intWorth268_eq hf hc]; simp

/-- **Exercise 268.1** (O&R, p. 268), the production function of Exercise 259.3 obtained from
`f`: `f̂(m) = f(1, m)`. It satisfies the assumptions of Exercise 259.3: `f̂(0) = 0`, `f̂` is
nondecreasing with nonincreasing increments (concavity of `f`), and it converges. -/
theorem exercise_268_1_a_fhat {f : (Fin 2 → ℝ) → ℝ} (hf : Exercise268Hyp f) :
    f ![1, ((0 : ℕ) : ℝ)] = 0 ∧ Monotone (fun m : ℕ => f ![1, (m : ℝ)]) ∧
      (∀ k : ℕ, f ![1, ((k + 2 : ℕ) : ℝ)] - f ![1, ((k + 1 : ℕ) : ℝ)] ≤
        f ![1, ((k + 1 : ℕ) : ℝ)] - f ![1, (k : ℝ)]) ∧
      ∃ L, Filter.Tendsto (fun m : ℕ => f ![1, (m : ℝ)]) Filter.atTop (nhds L) := by
  refine ⟨by simpa using hf.one_zero, fun a b hab => hf.mono_one hab, fun k => ?_, hf.lim⟩
  have hk0 := market268_mem_orthant zero_le_one (Nat.cast_nonneg (α := ℝ) k)
  have hk2 := market268_mem_orthant zero_le_one (Nat.cast_nonneg (α := ℝ) (k + 2))
  have h := hf.concave.2 hk0 hk2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • ![1, (k : ℝ)] + (1 / 2 : ℝ) • ![1, ((k + 2 : ℕ) : ℝ)] =
      ![1, ((k + 1 : ℕ) : ℝ)] := by
    ext j
    fin_cases j
    · simp
      norm_num
    · simp
      ring
  rw [hmid, smul_eq_mul, smul_eq_mul] at h
  linarith

/-- **Exercise 268.1** (O&R, p. 268), first part: the coalitional game of the market with
indivisible inputs is the game of Exercise 259.3 with capitalist `c`, workers `W` and
`f̂(m) = f(1, m)`. -/
theorem exercise_268_1_a {U : Type*} [DecidableEq U] {f : (Fin 2 → ℝ) → ℝ}
    (hf : Exercise268Hyp f) {c : U} {W : Finset U} (hc : c ∉ W) :
    indivGame268 f hf c W hc = prodGame c W fun m => f ![1, (m : ℝ)] := by
  have hv : intWorth268 f c W = fun S => if c ∈ S then f ![1, ((S ∩ W).card : ℝ)] else 0 :=
    funext fun S => intWorth268_eq hf hc S
  simp only [indivGame268, prodGame, hv]

/-- **Exercise 268.1** (O&R, p. 268), the limit step: if `g : ℕ → ℝ` is nondecreasing, has
nonincreasing increments and converges, then `k (g(k) - g(k - 1)) → 0`: for every `ε > 0`,
`k (g(k) - g(k - 1)) ≤ ε` for all large `k`. (With `n = ⌊k/2⌋`,
`k (g(k) - g(k-1)) ≤ 2 (k - n)(g(k) - g(k-1)) ≤ 2 (g(k) - g(n)) ≤ 2 (L - g(n))`.) -/
theorem market268_mul_increment_small {g : ℕ → ℝ} (hmono : Monotone g)
    (hconc : ∀ k, g (k + 2) - g (k + 1) ≤ g (k + 1) - g k) {L : ℝ}
    (hL : Filter.Tendsto g Filter.atTop (nhds L)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k, K < k → (k : ℝ) * (g k - g (k - 1)) ≤ ε := by
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 hL (ε / 2) (half_pos hε)
  refine ⟨2 * N0 + 1, fun k hk => ?_⟩
  have hgL : ∀ n, g n ≤ L := hmono.ge_of_tendsto hL
  set n := k / 2 with hn
  have hnN : N0 ≤ n := by omega
  have h2n : 2 * n ≤ k := by omega
  obtain ⟨j, hj⟩ : ∃ j, k = n + j + 1 := ⟨k - n - 1, by omega⟩
  have hd : 0 ≤ g k - g (k - 1) := sub_nonneg.2 (hmono (Nat.sub_le k 1))
  have hinc := increments_mul_le_of_concave g hconc n j
  have hk1 : n + j = k - 1 := by omega
  rw [← hj, hk1] at hinc
  have hdist := hN0 n hnN
  rw [Real.dist_eq, abs_lt] at hdist
  have hcast : (k : ℝ) ≤ 2 * ((j : ℝ) + 1) := by
    have : k ≤ 2 * (j + 1) := by omega
    exact_mod_cast this
  have := mul_le_mul_of_nonneg_right hcast hd
  have := hgL k
  nlinarith

/-- **Exercise 268.1** (O&R, p. 268). For every `ε > 0` there is an integer `k*(ε)` such that
when there are `k > k*(ε)` workers, no member of the core gives the capitalist a payoff less
than `f(1, k) - ε`. (By Exercise 259.3 the core consists of the profiles with
`0 ≤ xᵢ ≤ f̂(k) - f̂(k-1)` for the workers, so the capitalist gets at least
`f̂(k) - k (f̂(k) - f̂(k-1))`, and `k (f̂(k) - f̂(k-1)) → 0`.) -/
theorem exercise_268_1 {U : Type*} [DecidableEq U] {f : (Fin 2 → ℝ) → ℝ}
    (hf : Exercise268Hyp f) (c : U) {ε : ℝ} (hε : 0 < ε) :
    ∃ kstar : ℕ, ∀ (W : Finset U) (hc : c ∉ W), kstar < W.card →
      ∀ x ∈ (indivGame268 f hf c W hc).core, f ![1, (W.card : ℝ)] - ε ≤ x c := by
  obtain ⟨-, hmono, hconc, L, hL⟩ := exercise_268_1_a_fhat hf
  obtain ⟨K, hK⟩ := market268_mul_increment_small hmono hconc hL hε
  refine ⟨K, fun W hc hW x hx => ?_⟩
  rw [exercise_268_1_a hf hc, exercise_259_3 hc _ hconc] at hx
  obtain ⟨hxW, hsum⟩ := hx
  rw [Finset.sum_insert hc] at hsum
  have hle : ∑ i ∈ W, x i ≤ ∑ _i ∈ W, (f ![1, ((W.card : ℕ) : ℝ)] -
      f ![1, ((W.card - 1 : ℕ) : ℝ)]) := Finset.sum_le_sum fun i hi => (hxW i hi).2
  rw [Finset.sum_const, nsmul_eq_mul] at hle
  have := hK W.card hW
  linarith

end OR.Core

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exchange economies (O&R, §13.6, pp. 269–272)

**Definitions (§13.6.1, pp. 269–271).** An exchange economy `⟨N, ℓ, (ωᵢ), (≿ᵢ)⟩`
(`ExchangeEconomy ι ℓ`): a finite set `ι` of agents (a `Fintype`), `ℓ ≥ 1` goods, endowments
`ωᵢ ∈ ℝ^ℓ_+` with `∑ᵢ ωᵢ ≫ 0`, and preference relations `≿ᵢ` on `ℝ^ℓ_+` (MWG's
`nonnegOrthant`) that are complete and transitive (`RationalOn`), nondecreasing, continuous
(`PrefContinuous`, the sequential form of O&R p. 7) and quasi-concave (`PrefConvex`).
O&R define "nondecreasing" and "increasing" only for functions (p. 7, with `x > y` meaning
`xₖ > yₖ` for every `k`); for preference relations we read them in the same way:
`PrefNondecreasing` (`y ≫ x ⇒ y ≿ x`) and "increasing" `y ≫ x ⇒ y ≻ x`, which is MWG's
`PrefMonotone`. With continuity, nondecreasing gives `x ≤ y ⇒ y ≿ x` (`pref_of_le`).
Allocations (`IsAllocation`, with equality `∑ xᵢ = ∑ ωᵢ`), competitive equilibria
(`IsCompEq`, condition (269.1) is `eq_269_1`) and competitive allocations (`IsCompAlloc`).
The associated coalitional game without transferable payoff (`ExchangeEconomy.game`, a
`CoalitionalGame` of Definition 268.2 on the profiles `BundleProfile ι ℓ` of bundles in
`ℝ^ℓ_+`) and the core of the economy (`ExchangeEconomy.core`), with its direct description
by blocking coalitions (`mem_core_iff`).

**Claims.** `claim_13_6_b` (p. 270, existence of a competitive equilibrium when every `≿ᵢ` is
increasing) is proved when every `ωᵢ ≫ 0`, through MWG's footnote 17.BB.82
(`footnote_17_BB_82`; the free-disposal equilibrium is turned into an O&R equilibrium by
handing the disposed goods, all of price `0`, to one agent), and also, with only `∑ ωᵢ ≫ 0`,
for preferences represented by continuous, strictly quasi-concave, strongly monotone
utilities (`claim_13_6_b_utility`, through MWG's `proposition_17_C_1_economy`). The general
statement (only `∑ ωᵢ ≫ 0`, Arrow–Hahn's resource relatedness) is OPEN. `claim_13_6_d` (many
equilibria: a continuum of competitive allocations in a linear economy), `claim_13_6_e` (the
budget line through `ωᵢ` and `xᵢ*`: `p*·xᵢ* = p*·ωᵢ`), `claim_13_6_f` (each agent cares only
about his own bundle), `claim_13_6_g` (`V(N)` is the set of allocations, `V({j}) = {ω}`),
`claim_13_6_h` (the core of a two-agent economy), **Proposition 272.1**
(`proposition_272_1`) and `claim_13_6_j` (an economy with a competitive equilibrium has a
nonempty core). Claims 13.6 a, c and i are verbal or graphical (see the source map).

**Bridge to MWG 18.** `ExchangeEconomy.toMWG` is MWG's `CoreEconomy` with `Y = -ℝ^ℓ_+`
(free disposal in feasibility and in blocking). Without further assumptions O&R's core is
contained in MWG's (`core_subset_toMWG_core`) and an O&R equilibrium is an MWG equilibrium
(`isCompEq_toMWG`). Under strong monotonicity the cores coincide (`core_eq_toMWG_core`) and so
do the equilibria (`isCompEq_iff_toMWG`, `isCompAlloc_iff_toMWG`): every MWG equilibrium price
is then `≫ 0` (`walras_price_pos`), so MWG's missing clause `p ≠ 0` holds and nothing is
disposed. Strict quasi-concavity (with the standing continuity and nondecreasingness) implies
strong monotonicity (`prefStronglyMonotone_of_strictlyConvex`), so under O&R's hypotheses of
Lemma 272.2 / Proposition 273.1 MWG's standing assumptions hold (`toMWG_standing`). The
`k`-replica `ExchangeEconomy.replica` (p. 272) satisfies
`(E.replica k hk).toMWG = E.toMWG.replica k` (`replica_toMWG`, by `rfl`).

*For Lemma 272.2 and Proposition 273.1 (batch B6).* Given
`hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)`:
- `E.toMWG_standing hsc : E.toMWG.Standing` (MWG 18.B standing assumptions);
- strong monotonicity of `E` and of its replica:
  `fun i => E.prefStronglyMonotone_of_strictlyConvex i (hsc i)` and, for `E.replica k hk`,
  `fun j => E.prefStronglyMonotone_of_strictlyConvex j.1 (hsc j.1)` (its `pref j` is
  `E.pref j.1` by definition);
- `(E.replica k hk).core_eq_toMWG_core hsm : (E.replica k hk).core = (E.replica k hk).toMWG.core`
  and `E.replica_toMWG k hk : (E.replica k hk).toMWG = E.toMWG.replica k` (`rfl`) turn an O&R
  core of the replica into MWG's `(E.toMWG.replica k).core`;
- Lemma 272.2: `proposition_18_B_2 E.toMWG (E.toMWG_standing hsc) hx : EqualTreatment x` for
  `hx : x ∈ (E.toMWG.replica k).core`;
- Proposition 273.1: `proposition_18_B_3 E.toMWG (E.toMWG_standing hsc) hω hx :
  E.toMWG.IsWalrasAlloc x`, which needs `hω : ∀ i k, 0 < E.ω i k` (MWG assumes `ωₕ ≫ 0`) and
  `hx : ∀ N, 1 ≤ N → x ∈ E.toMWG.CN N`; return with
  `(E.isCompAlloc_iff_toMWG hsm x).2 : E.toMWG.IsWalrasAlloc x → E.IsCompAlloc x`.

Concrete instances of every hypothesis: the linear economies `linearExchange` (utility
`∑ₖ xₖ`, strongly monotone) and the square-root economies `sqrtExchange` (utility `∑ₖ √xₖ`,
strictly convex, a `StandardUtility`).
-/

namespace OR.Core

open MWG.ConsumerChoice MWG.ClassicalDemand MWG.WelfareTheorems MWG.CoreFoundations
open Kreps.PreferenceProperties

/-! ### Preference properties and the definition of an exchange economy -/

/-- **Notation** (O&R, p. 7), for preference relations: `≿` is nondecreasing on `X` if
`y > x` (every coordinate larger) implies `y ≿ x`. -/
def PrefNondecreasing {ℓ : ℕ} (X : Set (Fin ℓ → ℝ)) (r : (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → Prop) :
    Prop :=
  ∀ x ∈ X, ∀ y ∈ X, (∀ k, x k < y k) → r y x

/-- **Definition** (O&R, p. 269). An exchange economy `⟨N, ℓ, (ωᵢ), (≿ᵢ)⟩`: a finite set of
agents (the `Fintype` `ι`), a positive number `ℓ` of goods, endowments `ωᵢ ∈ ℝ^ℓ_+` with
every component of `∑ᵢ ωᵢ` positive, and for each agent a nondecreasing, continuous and
quasi-concave preference relation on `ℝ^ℓ_+` (`pref i x y` is `x ≿ᵢ y`). -/
structure ExchangeEconomy (ι : Type*) [Fintype ι] (ℓ : ℕ) where
  /-- The number of goods is a positive integer. -/
  hℓ : 0 < ℓ
  /-- The endowments. -/
  ω : ι → Fin ℓ → ℝ
  /-- Endowments are bundles in `ℝ^ℓ_+`. -/
  ω_mem : ∀ i, ω i ∈ nonnegOrthant ℓ
  /-- Every component of the total endowment is positive. -/
  total_pos : ∀ k, 0 < ∑ i, ω i k
  /-- The preference relations: `pref i x y` is `x ≿ᵢ y`. -/
  pref : ι → (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → Prop
  /-- Each `≿ᵢ` is a preference relation (complete and transitive) on `ℝ^ℓ_+`. -/
  pref_rational : ∀ i, RationalOn (nonnegOrthant ℓ) (pref i)
  /-- Each `≿ᵢ` is nondecreasing. -/
  pref_nondecreasing : ∀ i, PrefNondecreasing (nonnegOrthant ℓ) (pref i)
  /-- Each `≿ᵢ` is continuous. -/
  pref_cont : ∀ i, PrefContinuous (nonnegOrthant ℓ) (pref i)
  /-- Each `≿ᵢ` is quasi-concave (convex upper contour sets). -/
  pref_quasiConcave : ∀ i, PrefConvex (nonnegOrthant ℓ) (pref i)

variable {ι : Type*} [Fintype ι] {ℓ : ℕ}

/-- An exchange economy has at least one agent (`∑ᵢ ωᵢ ≫ 0` and `ℓ ≥ 1`). -/
theorem ExchangeEconomy.nonempty (E : ExchangeEconomy ι ℓ) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := E.total_pos ⟨0, E.hℓ⟩
  simp at this

/-- Strict preference is preserved when the better bundle is replaced by a weakly better one. -/
theorem ExchangeEconomy.strict_of_pref_of_strict (E : ExchangeEconomy ι ℓ) (i : ι)
    {a b c : Fin ℓ → ℝ} (ha : a ∈ nonnegOrthant ℓ) (hb : b ∈ nonnegOrthant ℓ)
    (hc : c ∈ nonnegOrthant ℓ) (hab : E.pref i a b) (hbc : Strict (E.pref i) b c) :
    Strict (E.pref i) a c :=
  ⟨(E.pref_rational i).2 a ha b hb c hc hab hbc.1,
    fun hca => hbc.2 ((E.pref_rational i).2 c hc a ha b hb hca hab)⟩

/-- With continuity, a nondecreasing preference relation prefers more of every good weakly:
`x ≤ y` implies `y ≿ x`. -/
theorem ExchangeEconomy.pref_of_le (E : ExchangeEconomy ι ℓ) (i : ι) {x y : Fin ℓ → ℝ}
    (hx : x ∈ nonnegOrthant ℓ) (hxy : x ≤ y) : E.pref i y x := by
  have hy : y ∈ nonnegOrthant ℓ := fun k => (hx k).trans (hxy k)
  have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hmem : ∀ n : ℕ, (fun k => y k + 1 / ((n : ℝ) + 1)) ∈ nonnegOrthant ℓ :=
    fun n k => by
      change 0 ≤ y k + 1 / ((n : ℝ) + 1)
      linarith [hy k, hpos n]
  have hlim : Filter.Tendsto (fun n : ℕ => fun k => y k + 1 / ((n : ℝ) + 1)) Filter.atTop
      (nhds y) := by
    rw [tendsto_pi_nhds]
    intro k
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (y k)
  exact E.pref_cont i _ (fun _ => x) y x hmem (fun _ => hx) hy hx
    (fun n => E.pref_nondecreasing i x hx _ (hmem n) fun k => by
      linarith [hxy k, hpos n]) hlim tendsto_const_nhds

/-- Strong monotonicity implies O&R's "increasing" (`PrefMonotone`). -/
theorem exch_prefMonotone_of_stronglyMonotone (hℓ : 0 < ℓ)
    {r : (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → Prop} (h : PrefStronglyMonotone (nonnegOrthant ℓ) r) :
    PrefMonotone (nonnegOrthant ℓ) r :=
  fun x hx y hy hxy => h x hx y hy (fun k => (hxy k).le)
    fun he => (hxy ⟨0, hℓ⟩).ne (congrFun he ⟨0, hℓ⟩).symm

/-- An increasing preference relation is locally nonsatiated. -/
theorem exch_lns_of_prefMonotone {r : (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → Prop}
    (h : PrefMonotone (nonnegOrthant ℓ) r) : LocallyNonsatiated (nonnegOrthant ℓ) r := by
  intro x hx ε hε
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hδ : 0 < ε / ((ℓ : ℝ) + 1) := by positivity
  have hδε : ε / ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 1) = ε := div_mul_cancel₀ ε (by positivity)
  have hmem : (fun k => x k + ε / ((ℓ : ℝ) + 1)) ∈ nonnegOrthant ℓ := fun k => by
    change 0 ≤ x k + ε / ((ℓ : ℝ) + 1)
    linarith [hx k]
  refine ⟨_, hmem, ?_, h x hx _ hmem fun k => by
    linarith⟩
  unfold euclidDist
  have hsum : ∑ l : Fin ℓ, ((fun k => x k + ε / ((ℓ : ℝ) + 1)) l - x l) ^ 2 =
      (ℓ : ℝ) * (ε / ((ℓ : ℝ) + 1)) ^ 2 := by
    simp
  rw [hsum]
  calc Real.sqrt ((ℓ : ℝ) * (ε / ((ℓ : ℝ) + 1)) ^ 2) ≤ Real.sqrt (ε ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_pos hδ hδ])
    _ = ε := Real.sqrt_sq hε.le

/-- With continuity and nondecreasingness, a strictly quasi-concave preference relation is
strongly monotone: `x ≤ y`, `y ≠ x` imply `y ≻ x` (the midpoint of `x` and `y` is strictly
better than `x` and weakly worse than `y`). -/
theorem ExchangeEconomy.prefStronglyMonotone_of_strictlyConvex (E : ExchangeEconomy ι ℓ)
    (i : ι) (hsc : PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)) :
    PrefStronglyMonotone (nonnegOrthant ℓ) (E.pref i) := by
  intro x hx y hy hxy hne
  refine ⟨E.pref_of_le i hx hxy, fun hxy' => ?_⟩
  have hxx : E.pref i x x := ((E.pref_rational i).1 x hx x hx).elim id id
  have hm := hsc x hx y hy x hx (E.pref_of_le i hx hxy) hxx hne (1 / 2) (by norm_num)
    (by norm_num)
  have hmX : (1 / 2 : ℝ) • y + (1 - 1 / 2 : ℝ) • x ∈ nonnegOrthant ℓ :=
    convex_nonnegOrthant ℓ hy hx (by norm_num) (by norm_num) (by norm_num)
  have hmy : (1 / 2 : ℝ) • y + (1 - 1 / 2 : ℝ) • x ≤ y := fun k => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hxy k]
  exact hm.2 ((E.pref_rational i).2 x hx y hy _ hmX hxy' (E.pref_of_le i hmX hmy))

/-! ### Allocations and competitive equilibrium -/

/-- **Definition** (O&R, p. 269). An allocation: a profile of bundles `xᵢ ∈ ℝ^ℓ_+` with
`∑ᵢ xᵢ = ∑ᵢ ωᵢ`. -/
def ExchangeEconomy.IsAllocation (E : ExchangeEconomy ι ℓ) (x : ι → Fin ℓ → ℝ) : Prop :=
  (∀ i, x i ∈ nonnegOrthant ℓ) ∧ ∑ i, x i = ∑ i, E.ω i

/-- **Definition** (O&R, p. 269). A competitive equilibrium `(p*, (x*ᵢ))`: a price vector
`p* ∈ ℝ^ℓ_+`, `p* ≠ 0`, and an allocation `x*` with `p*·x*ᵢ ≤ p*·ωᵢ` and (269.1): `x*ᵢ ≿ᵢ xᵢ`
for every `xᵢ ∈ ℝ^ℓ_+` with `p*·xᵢ ≤ p*·ωᵢ`. -/
def ExchangeEconomy.IsCompEq (E : ExchangeEconomy ι ℓ) (p : Fin ℓ → ℝ)
    (x : ι → Fin ℓ → ℝ) : Prop :=
  p ∈ nonnegOrthant ℓ ∧ p ≠ 0 ∧ E.IsAllocation x ∧
    ∀ i, p ⬝ᵥ x i ≤ p ⬝ᵥ E.ω i ∧
      ∀ y ∈ nonnegOrthant ℓ, p ⬝ᵥ y ≤ p ⬝ᵥ E.ω i → E.pref i (x i) y

/-- **(269.1)** (O&R, p. 269). In a competitive equilibrium each agent's bundle is optimal in
his budget set. -/
theorem eq_269_1 (E : ExchangeEconomy ι ℓ) {p : Fin ℓ → ℝ} {x : ι → Fin ℓ → ℝ}
    (h : E.IsCompEq p x) (i : ι) {y : Fin ℓ → ℝ} (hy : y ∈ nonnegOrthant ℓ)
    (hb : p ⬝ᵥ y ≤ p ⬝ᵥ E.ω i) : E.pref i (x i) y :=
  (h.2.2.2 i).2 y hy hb

/-- **Definition** (O&R, p. 269). A competitive allocation: the allocation of some competitive
equilibrium. -/
def ExchangeEconomy.IsCompAlloc (E : ExchangeEconomy ι ℓ) (x : ι → Fin ℓ → ℝ) : Prop :=
  ∃ p, E.IsCompEq p x

/-- **Claim** (O&R, §13.6, pp. 270–271, Figure 270.1). In a competitive equilibrium every
agent's bundle lies on his budget line through his endowment: `p*·x*ᵢ = p*·ωᵢ`. -/
theorem claim_13_6_e (E : ExchangeEconomy ι ℓ) {p : Fin ℓ → ℝ} {x : ι → Fin ℓ → ℝ}
    (h : E.IsCompEq p x) (i : ι) : p ⬝ᵥ x i = p ⬝ᵥ E.ω i := by
  obtain ⟨-, -, ⟨-, hsum⟩, hopt⟩ := h
  have htot : ∑ j, (p ⬝ᵥ E.ω j - p ⬝ᵥ x j) = 0 := by
    rw [Finset.sum_sub_distrib, ← dotProduct_sum, ← dotProduct_sum, hsum, sub_self]
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (hopt j).1).1 htot i
    (Finset.mem_univ i)
  linarith

/-! ### The associated coalitional game and the core -/

/-- The profiles `(xᵢ)` of bundles `xᵢ ∈ ℝ^ℓ_+`: the consequences `X` of the game of an
exchange economy (O&R, p. 271). -/
abbrev BundleProfile (ι : Type*) (ℓ : ℕ) : Type _ :=
  {x : ι → Fin ℓ → ℝ // ∀ i, x i ∈ nonnegOrthant ℓ}

/-- **Definition** (O&R, p. 271). The coalitional game `⟨N, X, V, (≿ᵢ)⟩` associated with an
exchange economy: `X` the profiles of bundles in `ℝ^ℓ_+`,
`V(S) = {x ∈ X : ∑_{i∈S} xᵢ = ∑_{i∈S} ωᵢ, xⱼ = ωⱼ for j ∉ S}` and `x ≿ᵢ y ⟺ xᵢ ≿ᵢ yᵢ`. -/
def ExchangeEconomy.game (E : ExchangeEconomy ι ℓ) : CoalitionalGame ι (BundleProfile ι ℓ) where
  N := Finset.univ
  V := fun S => {x | ∑ i ∈ S, x.1 i = ∑ i ∈ S, E.ω i ∧ ∀ j, j ∉ S → x.1 j = E.ω j}
  pref := fun i x y => E.pref i (x.1 i) (y.1 i)
  pref_total := fun i x y => (E.pref_rational i).1 _ (x.2 i) _ (y.2 i)
  pref_trans := fun i x y z => (E.pref_rational i).2 _ (x.2 i) _ (y.2 i) _ (z.2 i)

/-- **Definition** (O&R, p. 271). The core of an exchange economy: the core (Definition 268.3)
of the associated coalitional game, as a set of profiles of bundles. -/
def ExchangeEconomy.core (E : ExchangeEconomy ι ℓ) : Set (ι → Fin ℓ → ℝ) :=
  Subtype.val '' E.game.core

/-- The coalition `S` can improve on `x` in the economy: a nonempty `S` and bundles
`yᵢ ∈ ℝ^ℓ_+`, `i ∈ S`, with `∑_{i∈S} yᵢ = ∑_{i∈S} ωᵢ` and `yᵢ ≻ᵢ xᵢ` for every `i ∈ S`. -/
def ExchangeEconomy.Blocks (E : ExchangeEconomy ι ℓ) (S : Finset ι) (x : ι → Fin ℓ → ℝ) :
    Prop :=
  S.Nonempty ∧ ∃ y : ι → Fin ℓ → ℝ, (∀ i ∈ S, y i ∈ nonnegOrthant ℓ) ∧
    ∑ i ∈ S, y i = ∑ i ∈ S, E.ω i ∧ ∀ i ∈ S, Strict (E.pref i) (y i) (x i)

/-- **Claim** (O&R, §13.6, p. 271): "each agent cares only about his own consumption". -/
theorem claim_13_6_f (E : ExchangeEconomy ι ℓ) (i : ι) (x y : BundleProfile ι ℓ) :
    E.game.pref i x y ↔ E.pref i (x.1 i) (y.1 i) :=
  Iff.rfl

/-- **Definition** (O&R, p. 271), unfolded: `x` is in the core iff it is an allocation and no
coalition can improve on it by redistributing its own endowment. -/
theorem ExchangeEconomy.mem_core_iff (E : ExchangeEconomy ι ℓ) (x : ι → Fin ℓ → ℝ) :
    x ∈ E.core ↔ E.IsAllocation x ∧ ∀ S, ¬ E.Blocks S x := by
  classical
  constructor
  · rintro ⟨z, ⟨hzV, hz⟩, rfl⟩
    obtain ⟨hz1, -⟩ := hzV
    refine ⟨⟨z.2, hz1⟩, ?_⟩
    rintro S ⟨hS, y, hy, hsum, hstr⟩
    let w : BundleProfile ι ℓ := ⟨fun i => if i ∈ S then y i else E.ω i, fun i => by
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        exact hy i hi
      · simp only [hi, ↓reduceIte]
        exact E.ω_mem i⟩
    have hw : ∀ i ∈ S, w.1 i = y i := fun i hi => by simp [w, hi]
    refine hz S ⟨⟨hS, Finset.subset_univ S⟩, w, ⟨?_, fun j hj => by simp [w, hj]⟩,
      fun i hi => ?_⟩
    · rw [← hsum]
      exact Finset.sum_congr rfl hw
    · change Strict (E.pref i) (w.1 i) (z.1 i)
      rw [hw i hi]
      exact hstr i hi
  · rintro ⟨⟨hx0, hsum⟩, hb⟩
    refine ⟨⟨x, hx0⟩, ⟨⟨hsum, fun j hj => absurd (Finset.mem_univ j) hj⟩, ?_⟩, rfl⟩
    rintro S ⟨⟨hS, -⟩, w, ⟨hwS, -⟩, hstr⟩
    exact hb S ⟨hS, w.1, fun i _ => w.2 i, hwS, fun i hi => hstr i hi⟩

/-- **Claim** (O&R, §13.6.2, p. 271). In the game of an exchange economy `V(N)` is the set of
allocations and `V({j}) = {(ωᵢ)}` for every agent `j`. -/
theorem claim_13_6_g (E : ExchangeEconomy ι ℓ) :
    (∀ x : BundleProfile ι ℓ, x ∈ E.game.V Finset.univ ↔ E.IsAllocation x.1) ∧
      ∀ j : ι, ∀ x : BundleProfile ι ℓ, x ∈ E.game.V {j} ↔ x.1 = E.ω := by
  refine ⟨fun x => ⟨fun h => ?_, fun h => ⟨h.2, fun j hj => absurd (Finset.mem_univ j) hj⟩⟩,
    fun j x => ⟨fun h => ?_, fun h => ⟨by rw [h], fun i _ => by rw [h]⟩⟩⟩
  · obtain ⟨h1, -⟩ := h
    exact ⟨x.2, h1⟩
  · obtain ⟨h1, h2⟩ := h
    funext i
    by_cases hij : i = j
    · subst hij
      simpa using h1
    · exact h2 i (by simpa using hij)

/-- Core allocations are individually rational: `xⱼ ≿ⱼ ωⱼ` (else `{j}` improves on `x`). -/
theorem ExchangeEconomy.core_pref_endowment (E : ExchangeEconomy ι ℓ) {x : ι → Fin ℓ → ℝ}
    (hx : x ∈ E.core) (j : ι) : E.pref j (x j) (E.ω j) := by
  obtain ⟨⟨hx0, -⟩, hb⟩ := (E.mem_core_iff x).1 hx
  by_contra h
  refine hb {j} ⟨Finset.singleton_nonempty j, E.ω, fun i _ => E.ω_mem i, rfl, fun i hi => ?_⟩
  rw [Finset.mem_singleton] at hi
  subst hi
  exact ⟨((E.pref_rational i).1 _ (E.ω_mem i) _ (hx0 i)).resolve_right h, h⟩

/-- No allocation makes every agent strictly better off than a core allocation (else `N`
improves on it). -/
theorem ExchangeEconomy.core_not_dominated (E : ExchangeEconomy ι ℓ) {x : ι → Fin ℓ → ℝ}
    (hx : x ∈ E.core) : ¬ ∃ x', E.IsAllocation x' ∧ ∀ j, Strict (E.pref j) (x' j) (x j) := by
  have := E.nonempty
  rintro ⟨x', ⟨hx'0, hsum⟩, hstr⟩
  exact ((E.mem_core_iff x).1 hx).2 Finset.univ
    ⟨Finset.univ_nonempty, x', fun i _ => hx'0 i, hsum, fun i _ => hstr i⟩

/-- **Claim** (O&R, §13.6.2, p. 271). The core of a two-agent economy is the set of allocations
`x` with `xⱼ ≿ⱼ ωⱼ` for both agents such that no allocation `x'` has `x'ⱼ ≻ⱼ xⱼ` for both. -/
theorem claim_13_6_h (E : ExchangeEconomy ι ℓ) (hcard : Fintype.card ι = 2)
    (x : ι → Fin ℓ → ℝ) :
    x ∈ E.core ↔ E.IsAllocation x ∧ (∀ j, E.pref j (x j) (E.ω j)) ∧
      ¬ ∃ x', E.IsAllocation x' ∧ ∀ j, Strict (E.pref j) (x' j) (x j) := by
  refine ⟨fun hx => ⟨((E.mem_core_iff x).1 hx).1, E.core_pref_endowment hx,
    E.core_not_dominated hx⟩, ?_⟩
  rintro ⟨hal, hir, hpo⟩
  refine (E.mem_core_iff x).2 ⟨hal, fun S ⟨hS, y, hy, hsum, hstr⟩ => ?_⟩
  have hle : S.card ≤ 2 := hcard ▸ Finset.card_le_univ S
  have hpos : 0 < S.card := Finset.card_pos.mpr hS
  rcases (show S.card = 1 ∨ S.card = 2 by omega) with h1 | h2
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
    have hyj : y j = E.ω j := by simpa using hsum
    exact (hstr j (Finset.mem_singleton_self j)).2 (by rw [hyj]; exact hir j)
  · have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by rw [h2, hcard])
    subst hSu
    exact hpo ⟨y, ⟨fun i => hy i (Finset.mem_univ i), hsum⟩,
      fun j => hstr j (Finset.mem_univ j)⟩

/-! ### Proposition 272.1 -/

/-- **Proposition 272.1** (O&R, p. 272). Every competitive allocation of an exchange economy is
in the core: if `S` improves on `x*` with `y`, (269.1) gives `p*·yᵢ > p*·ωᵢ` for `i ∈ S`,
contradicting `∑_{i∈S} yᵢ = ∑_{i∈S} ωᵢ`. -/
theorem proposition_272_1 (E : ExchangeEconomy ι ℓ) {p : Fin ℓ → ℝ} {x : ι → Fin ℓ → ℝ}
    (h : E.IsCompEq p x) : x ∈ E.core := by
  obtain ⟨-, -, hal, hopt⟩ := h
  refine (E.mem_core_iff x).2 ⟨hal, fun S ⟨hS, y, hy, hsum, hstr⟩ => ?_⟩
  have hgt : ∀ i ∈ S, p ⬝ᵥ E.ω i < p ⬝ᵥ y i := by
    intro i hi
    by_contra hle
    exact (hstr i hi).2 ((hopt i).2 _ (hy i hi) (not_lt.1 hle))
  have hlt := Finset.sum_lt_sum_of_nonempty hS hgt
  rw [← dotProduct_sum, ← dotProduct_sum, hsum] at hlt
  exact lt_irrefl _ hlt

/-- **Proposition 272.1** (O&R, p. 272), for competitive allocations. -/
theorem proposition_272_1_alloc (E : ExchangeEconomy ι ℓ) {x : ι → Fin ℓ → ℝ}
    (h : E.IsCompAlloc x) : x ∈ E.core :=
  proposition_272_1 E h.choose_spec

/-- **Claim** (O&R, §13.6.2, p. 272). An economy that has a competitive equilibrium has a
nonempty core. -/
theorem claim_13_6_j (E : ExchangeEconomy ι ℓ) (h : ∃ p x, E.IsCompEq p x) :
    E.core.Nonempty :=
  let ⟨_, x, hx⟩ := h
  ⟨x, proposition_272_1 E hx⟩

/-! ### The bridge to MWG 18 (`CoreEconomy` with `Y = -ℝ^ℓ_+`) -/

/-- The exchange economy as an MWG `CoreEconomy` with the free-disposal technology
`Y = -ℝ^ℓ_+` (MWG, Section 18.B, p. 653). -/
def ExchangeEconomy.toMWG (E : ExchangeEconomy ι ℓ) : CoreEconomy ι ℓ where
  pref := E.pref
  ω := E.ω
  Y := nonposOrthant ℓ

/-- An O&R allocation is MWG-feasible (with `y = 0`). -/
theorem ExchangeEconomy.isFeasible_toMWG (E : ExchangeEconomy ι ℓ) {x : ι → Fin ℓ → ℝ}
    (h : E.IsAllocation x) : E.toMWG.IsFeasible x :=
  ⟨h.1, 0, fun _ => le_refl 0, by rw [zero_add]; exact h.2⟩

/-- O&R's core is contained in MWG's core of `toMWG` (only nondecreasingness and continuity are
used: a blocking coalition of MWG's economy hands the goods it would dispose of to one of its
members). -/
theorem ExchangeEconomy.core_subset_toMWG_core (E : ExchangeEconomy ι ℓ) :
    E.core ⊆ E.toMWG.core := by
  classical
  intro x hx
  obtain ⟨hal, hb⟩ := (E.mem_core_iff x).1 hx
  refine ⟨E.isFeasible_toMWG hal, ?_⟩
  rintro S ⟨hS, x', hx', y, hy, hsum'⟩
  obtain ⟨i₀, hi₀⟩ := hS
  have hy' : ∀ k, y k ≤ 0 := hy
  obtain ⟨d, hd⟩ : ∃ d : ι → Fin ℓ → ℝ, d = Pi.single i₀ (-y) := ⟨_, rfl⟩
  have hd' : ∀ i, (0 : Fin ℓ → ℝ) ≤ d i := fun i => by
    rw [hd, Pi.single_apply]
    split_ifs
    · exact fun k => neg_nonneg.2 (hy' k)
    · exact le_refl 0
  have hle : ∀ i, x' i ≤ x' i + d i := fun i => le_add_of_nonneg_right (hd' i)
  have hmem : ∀ i ∈ S, x' i + d i ∈ nonnegOrthant ℓ :=
    fun i hi k => ((hx' i hi).1 k).trans (hle i k)
  refine hb S ⟨⟨i₀, hi₀⟩, fun i => x' i + d i, hmem, ?_, fun i hi =>
    E.strict_of_pref_of_strict i (hmem i hi) (hx' i hi).1 (hal.1 i)
      (E.pref_of_le i (hx' i hi).1 (hle i)) (hx' i hi).2⟩
  have hsum : ∑ i ∈ S, x' i = y + ∑ i ∈ S, E.ω i := hsum'
  rw [Finset.sum_add_distrib, hd, Finset.sum_pi_single', hsum]
  simp only [hi₀, ↓reduceIte]
  abel

/-- An O&R competitive equilibrium is an MWG Walrasian equilibrium of `toMWG` (with `y = 0`). -/
theorem ExchangeEconomy.isCompEq_toMWG (E : ExchangeEconomy ι ℓ) {p : Fin ℓ → ℝ}
    {x : ι → Fin ℓ → ℝ} (h : E.IsCompEq p x) : E.toMWG.IsWalrasEqm x p := by
  obtain ⟨hp, -, hal, hopt⟩ := h
  refine ⟨⟨0, fun _ => le_refl 0, by rw [zero_add]; exact hal.2, fun y' hy' => ?_⟩,
    fun i => ⟨⟨hal.1 i, (hopt i).1⟩, fun z hz => (hopt i).2 z hz.1 hz.2⟩⟩
  rw [dotProduct_zero]
  exact Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hp k) (hy' k)

/-- MWG equilibrium prices of `toMWG` are nonnegative (profit maximization on `-ℝ^ℓ_+`). -/
theorem ExchangeEconomy.walras_price_nonneg (E : ExchangeEconomy ι ℓ) {x : ι → Fin ℓ → ℝ}
    {p : Fin ℓ → ℝ} (h : E.toMWG.IsWalrasEqm x p) (k : Fin ℓ) : 0 ≤ p k := by
  obtain ⟨⟨y, hy, -, hmax⟩, -⟩ := h
  have h0 : p ⬝ᵥ y = 0 := profit_eq_zero_of_max isCRSTechnology_nonposOrthant hy hmax
  have hk := hmax (-Pi.single k 1) fun l => neg_nonpos.2 (by
    rw [Pi.single_apply]
    split_ifs <;> norm_num)
  rw [dotProduct_neg, dotProduct_single, mul_one, h0] at hk
  linarith

/-- With increasing preferences, MWG equilibrium prices of `toMWG` are not `0` (at `p = 0`
every bundle is affordable and none is maximal). -/
theorem ExchangeEconomy.walras_price_ne_zero (E : ExchangeEconomy ι ℓ)
    (hinc : ∀ i, PrefMonotone (nonnegOrthant ℓ) (E.pref i)) {x : ι → Fin ℓ → ℝ}
    {p : Fin ℓ → ℝ} (h : E.toMWG.IsWalrasEqm x p) : p ≠ 0 := by
  rintro rfl
  obtain ⟨i⟩ := E.nonempty
  obtain ⟨-, hx⟩ := h
  have hxi : x i ∈ nonnegOrthant ℓ := (hx i).1.1
  have hz : (fun k => x i k + 1) ∈ nonnegOrthant ℓ := fun k => by
    change 0 ≤ x i k + 1
    linarith [hxi k]
  exact (hinc i (x i) hxi _ hz fun k => by linarith).2
    ((hx i).2 _ ⟨hz, by simp⟩)

/-- With strongly monotone preferences, MWG equilibrium prices of `toMWG` are `≫ 0`. -/
theorem ExchangeEconomy.walras_price_pos (E : ExchangeEconomy ι ℓ)
    (hsm : ∀ i, PrefStronglyMonotone (nonnegOrthant ℓ) (E.pref i)) {x : ι → Fin ℓ → ℝ}
    {p : Fin ℓ → ℝ} (h : E.toMWG.IsWalrasEqm x p) (k : Fin ℓ) : 0 < p k := by
  rcases (E.walras_price_nonneg h k).lt_or_eq with hk | hk
  · exact hk
  exfalso
  obtain ⟨i⟩ := E.nonempty
  have hxi : x i ∈ nonnegOrthant ℓ := (h.2 i).1.1
  have hle : x i ≤ x i + Pi.single k 1 :=
    le_add_of_nonneg_right (Pi.single_nonneg.2 zero_le_one)
  have hz : x i + Pi.single k 1 ∈ budgetSetOn (nonnegOrthant ℓ) p (p ⬝ᵥ E.ω i) := by
    refine ⟨fun l => (hxi l).trans (hle l), ?_⟩
    rw [dotProduct_add, dotProduct_single, ← hk, mul_one, add_zero]
    exact (h.2 i).1.2
  have hne : x i + Pi.single k 1 ≠ x i := by
    intro he
    have := congrFun he k
    simp at this
  exact (hsm i (x i) hxi _ hz.1 hle hne).2 ((h.2 i).2 _ hz)

/-- With strongly monotone preferences an MWG equilibrium of `toMWG` disposes of nothing: its
consumption profile is an O&R allocation. -/
theorem ExchangeEconomy.walras_isAllocation (E : ExchangeEconomy ι ℓ)
    (hsm : ∀ i, PrefStronglyMonotone (nonnegOrthant ℓ) (E.pref i)) {x : ι → Fin ℓ → ℝ}
    {p : Fin ℓ → ℝ} (h : E.toMWG.IsWalrasEqm x p) : E.IsAllocation x := by
  obtain ⟨y, hy, hsum, hmax⟩ := h.1
  have hy' : ∀ k, y k ≤ 0 := hy
  have h0 : ∑ k, p k * y k = 0 := profit_eq_zero_of_max isCRSTechnology_nonposOrthant hy hmax
  have hterm := (Finset.sum_eq_zero_iff_of_nonpos fun k _ =>
    mul_nonpos_of_nonneg_of_nonpos (E.walras_price_pos hsm h k).le (hy' k)).1 h0
  have hy0 : y = 0 := funext fun k => by
    rcases mul_eq_zero.1 (hterm k (Finset.mem_univ k)) with hp | hyk
    · exact absurd hp (E.walras_price_pos hsm h k).ne'
    · exact hyk
  have hsum' : ∑ i, x i = y + ∑ i, E.ω i := hsum
  exact ⟨fun i => (h.2 i).1.1, by rw [hsum', hy0, zero_add]⟩

/-- **Bridge** (O&R, p. 269; MWG, p. 655). With strongly monotone preferences the O&R
competitive equilibria are exactly the MWG Walrasian equilibria of `toMWG` (MWG's definition
has no clause `p ≠ 0`; here every equilibrium price is `≫ 0`). -/
theorem ExchangeEconomy.isCompEq_iff_toMWG (E : ExchangeEconomy ι ℓ)
    (hsm : ∀ i, PrefStronglyMonotone (nonnegOrthant ℓ) (E.pref i)) (p : Fin ℓ → ℝ)
    (x : ι → Fin ℓ → ℝ) : E.IsCompEq p x ↔ E.toMWG.IsWalrasEqm x p := by
  refine ⟨E.isCompEq_toMWG, fun h => ⟨fun k => (E.walras_price_pos hsm h k).le, fun hp0 => ?_,
    E.walras_isAllocation hsm h, fun i => ⟨(h.2 i).1.2, fun z hz hzb => (h.2 i).2 z ⟨hz, hzb⟩⟩⟩⟩
  have := E.walras_price_pos hsm h ⟨0, E.hℓ⟩
  rw [hp0] at this
  exact lt_irrefl _ this

/-- **Bridge**: with strongly monotone preferences the competitive allocations are MWG's
Walrasian allocations of `toMWG`. -/
theorem ExchangeEconomy.isCompAlloc_iff_toMWG (E : ExchangeEconomy ι ℓ)
    (hsm : ∀ i, PrefStronglyMonotone (nonnegOrthant ℓ) (E.pref i)) (x : ι → Fin ℓ → ℝ) :
    E.IsCompAlloc x ↔ E.toMWG.IsWalrasAlloc x :=
  exists_congr fun p => E.isCompEq_iff_toMWG hsm p x

/-- **Bridge** (O&R, p. 271; MWG, Definition 18.B.2). With strongly monotone preferences the
core of the exchange economy is MWG's core of `toMWG` (free disposal in feasibility and in
blocking changes nothing: disposed goods can be shared out to make everybody better off). -/
theorem ExchangeEconomy.core_eq_toMWG_core (E : ExchangeEconomy ι ℓ)
    (hsm : ∀ i, PrefStronglyMonotone (nonnegOrthant ℓ) (E.pref i)) :
    E.core = E.toMWG.core := by
  refine Set.Subset.antisymm E.core_subset_toMWG_core fun x hx => ?_
  obtain ⟨⟨hx0, y, hy, hsum⟩, hb⟩ := hx
  have hy' : ∀ k, y k ≤ 0 := hy
  have hsum' : ∑ i, x i = y + ∑ i, E.ω i := hsum
  have := E.nonempty
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hc : (0 : ℝ) < 1 / (Fintype.card ι : ℝ) := by positivity
  have hy0 : y = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    have hle : ∀ i, x i ≤ x i + (1 / (Fintype.card ι : ℝ)) • -y := fun i =>
      le_add_of_nonneg_right (smul_nonneg hc.le fun l => neg_nonneg.2 (hy' l))
    have hmem : ∀ i, x i + (1 / (Fintype.card ι : ℝ)) • -y ∈ nonnegOrthant ℓ :=
      fun i l => (hx0 i l).trans (hle i l)
    have hne' : ∀ i, x i + (1 / (Fintype.card ι : ℝ)) • -y ≠ x i := fun i he => by
      have h1 := congrFun he k
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at h1
      have h2 : 1 / (Fintype.card ι : ℝ) * y k = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact hc.ne' h3
      · exact hk h3
    refine hb Finset.univ ⟨Finset.univ_nonempty,
      fun i => x i + (1 / (Fintype.card ι : ℝ)) • -y,
      fun i _ => ⟨hmem i, hsm i (x i) (hx0 i) _ (hmem i) (hle i) (hne' i)⟩, 0,
      fun _ => le_refl 0, ?_⟩
    change ∑ i, (x i + (1 / (Fintype.card ι : ℝ)) • -y) = 0 + ∑ i, E.ω i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hsum',
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel hcard.ne', one_smul, zero_add]
    abel
  refine (E.mem_core_iff x).2 ⟨⟨hx0, by rw [hsum', hy0, zero_add]⟩,
    fun S ⟨hS, z, hz, hzs, hstr⟩ => hb S ⟨hS, z, fun i hi => ⟨hz i hi, hstr i hi⟩, 0,
      fun _ => le_refl 0, by rw [zero_add]; exact hzs⟩⟩

/-- **Bridge** (O&R, pp. 272–273; MWG, p. 653). If every `≿ᵢ` is strictly quasi-concave, the
MWG economy `toMWG` satisfies MWG's standing assumptions of Section 18.B (constant returns
`Y = -ℝ^ℓ_+`, `ωᵢ ≥ 0`, rational, continuous, strictly convex, strongly monotone). -/
theorem ExchangeEconomy.toMWG_standing (E : ExchangeEconomy ι ℓ)
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)) : E.toMWG.Standing :=
  ⟨isCRSTechnology_nonposOrthant, fun i => ⟨E.ω_mem i, E.pref_rational i, E.pref_cont i, hsc i,
    E.prefStronglyMonotone_of_strictlyConvex i (hsc i)⟩⟩

/-- **Definition** (O&R, p. 272). The `k`-replica `kE` (`k ≥ 1`): agents `(i, m)`,
`m = 1, …, k`, where agent `(i, m)` (of type `i`) has the endowment and preferences of `i`. -/
def ExchangeEconomy.replica (E : ExchangeEconomy ι ℓ) (k : ℕ) (hk : 0 < k) :
    ExchangeEconomy (ι × Fin k) ℓ where
  hℓ := E.hℓ
  ω := fun j => E.ω j.1
  ω_mem := fun j => E.ω_mem j.1
  total_pos := fun l => by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    exact mul_pos (by exact_mod_cast hk) (E.total_pos l)
  pref := fun j => E.pref j.1
  pref_rational := fun j => E.pref_rational j.1
  pref_nondecreasing := fun j => E.pref_nondecreasing j.1
  pref_cont := fun j => E.pref_cont j.1
  pref_quasiConcave := fun j => E.pref_quasiConcave j.1

/-- **Bridge**: the replica of the O&R economy is MWG's replica (MWG, p. 656). -/
theorem ExchangeEconomy.replica_toMWG (E : ExchangeEconomy ι ℓ) (k : ℕ) (hk : 0 < k) :
    (E.replica k hk).toMWG = E.toMWG.replica k :=
  rfl

/-! ### Existence of competitive equilibrium (p. 270) -/

/-- Converting a free-disposal (MWG) equilibrium with `p ≠ 0` into an O&R competitive
equilibrium at the same prices: the disposed goods have price `0` and are handed to one agent,
who (by nondecreasingness and continuity) likes the bigger bundle at least as much. -/
theorem ExchangeEconomy.exists_compEq_of_walras (E : ExchangeEconomy ι ℓ)
    {x : ι → Fin ℓ → ℝ} {p : Fin ℓ → ℝ} (h : E.toMWG.IsWalrasEqm x p) (hp : p ≠ 0) :
    ∃ x', E.IsCompEq p x' := by
  classical
  obtain ⟨i₀⟩ := E.nonempty
  have hpn : ∀ k, 0 ≤ p k := E.walras_price_nonneg h
  obtain ⟨⟨y, hy, hsum, hmax⟩, hx⟩ := h
  have hy' : ∀ k, y k ≤ 0 := hy
  have h0 : p ⬝ᵥ y = 0 := profit_eq_zero_of_max isCRSTechnology_nonposOrthant hy hmax
  have hsum' : ∑ i, x i = y + ∑ i, E.ω i := hsum
  obtain ⟨d, hd⟩ : ∃ d : ι → Fin ℓ → ℝ, d = Pi.single i₀ (-y) := ⟨_, rfl⟩
  have hd' : ∀ i, (0 : Fin ℓ → ℝ) ≤ d i := fun i => by
    rw [hd, Pi.single_apply]
    split_ifs
    · exact fun k => neg_nonneg.2 (hy' k)
    · exact le_refl 0
  have hle : ∀ i, x i ≤ x i + d i := fun i => le_add_of_nonneg_right (hd' i)
  have hdp : ∀ i, p ⬝ᵥ d i = 0 := fun i => by
    by_cases hi : i = i₀
    · subst hi
      rw [hd, Pi.single_eq_same, dotProduct_neg, h0, neg_zero]
    · rw [hd, Pi.single_eq_of_ne hi, dotProduct_zero]
  have hxi : ∀ i, x i ∈ nonnegOrthant ℓ := fun i => (hx i).1.1
  have hmem : ∀ i, x i + d i ∈ nonnegOrthant ℓ :=
    fun i k => (hxi i k).trans (hle i k)
  refine ⟨fun i => x i + d i, hpn, hp, ⟨hmem, ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · rw [Finset.sum_add_distrib, hd, Finset.sum_pi_single', hsum']
    simp only [Finset.mem_univ, ↓reduceIte]
    abel
  · rw [dotProduct_add, hdp, add_zero]
    exact (hx i).1.2
  · intro z hz hzb
    exact (E.pref_rational i).2 _ (hmem i) _ (hxi i) z hz (E.pref_of_le i (hxi i) (hle i))
      ((hx i).2 z ⟨hz, hzb⟩)

/-- The ownership economy (MWG, Section 16.B) of an exchange economy: one firm with the
free-disposal technology, owned in equal shares, satisfies every hypothesis of MWG's
Proposition 17.BB.2 when the preferences are increasing (the feasible set is bounded by the
total endowment). -/
theorem ExchangeEconomy.generalExistenceHyp (E : ExchangeEconomy ι ℓ)
    (hinc : ∀ i, PrefMonotone (nonnegOrthant ℓ) (E.pref i)) :
    MWG.PositiveEquilibriumTheory.GeneralExistenceHyp
      (E.toMWG.toPriv fun _ => 1 / (Fintype.card ι : ℝ)) := by
  have := E.nonempty
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨fun _ => isClosed_nonnegOrthant, fun _ => convex_nonnegOrthant ℓ, E.pref_rational,
    E.pref_cont, fun i => exch_lns_of_prefMonotone (hinc i), E.pref_quasiConcave,
    fun i => ⟨0, fun _ => le_refl 0, fun k => E.ω_mem i k⟩, fun _ => isClosed_nonposOrthant,
    fun _ => isCRSTechnology_nonposOrthant.1, fun _ => isCRSTechnology_nonposOrthant.2.1,
    fun _ y hy y' hy' k => (hy' k).trans (hy k), ?_,
    ⟨fun _ _ => ⟨div_nonneg zero_le_one hcard.le, ?_⟩, fun _ => ?_⟩⟩
  · have hW : ∀ k, ∑ i, E.ω i k ≤ ∑ l, ∑ i, E.ω i l := fun k =>
      Finset.single_le_sum (f := fun l => ∑ i, E.ω i l)
        (fun l _ => Finset.sum_nonneg fun i _ => E.ω_mem i l) (Finset.mem_univ k)
    refine (isCompact_Icc (a := ((fun _ _ => -∑ l, ∑ i, E.ω i l, fun _ _ => -∑ l, ∑ i, E.ω i l) :
        (ι → Fin ℓ → ℝ) × (Unit → Fin ℓ → ℝ)))
      (b := (fun _ _ => ∑ l, ∑ i, E.ω i l, fun _ _ => ∑ l, ∑ i, E.ω i l))).of_isClosed_subset
      (MWG.PositiveEquilibriumTheory.isClosed_bbFeasibleSet (fun _ => isClosed_nonnegOrthant)
        fun _ => isClosed_nonposOrthant) fun a ha => ?_
    obtain ⟨hx, hy, hs⟩ := ha
    have hx' : ∀ i k, 0 ≤ a.1 i k := fun i k => hx i k
    have hy' : ∀ k, a.2 () k ≤ 0 := fun k => hy () k
    have hsl : ∀ k, ∑ i, a.1 i k ≤ ∑ i, E.ω i k + a.2 () k := fun k => by
      have := hs k
      simpa [Finset.sum_apply, CoreEconomy.toPriv, ExchangeEconomy.toMWG] using this
    have hxle : ∀ i k, a.1 i k ≤ ∑ i, E.ω i k + a.2 () k := fun i k =>
      (Finset.single_le_sum (fun j _ => hx' j k) (Finset.mem_univ i)).trans (hsl k)
    have hs0 : ∀ k, 0 ≤ ∑ i, a.1 i k := fun k => Finset.sum_nonneg fun i _ => hx' i k
    have hW0 : ∀ k, 0 ≤ ∑ i, E.ω i k := fun k => Finset.sum_nonneg fun i _ => E.ω_mem i k
    refine ⟨⟨fun i k => ?_, fun j k => ?_⟩, ⟨fun i k => ?_, fun j k => ?_⟩⟩
    · change -(∑ l, ∑ i, E.ω i l) ≤ a.1 i k
      linarith [hx' i k, hW k, hW0 k]
    · change -(∑ l, ∑ i, E.ω i l) ≤ a.2 j k
      linarith [hsl k, hs0 k, hW k]
    · change a.1 i k ≤ ∑ l, ∑ i, E.ω i l
      linarith [hxle i k, hy' k, hW k]
    · change a.2 j k ≤ ∑ l, ∑ i, E.ω i l
      linarith [hy' k, hW k, hW0 k]
  · exact (div_le_one hcard).2 (by exact_mod_cast Fintype.card_pos)
  · change ∑ _i : ι, 1 / (Fintype.card ι : ℝ) = 1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hcard.ne']

/-- **Claim** (O&R, §13.6.1, p. 270; Arrow–Hahn 1971, Theorem 5, p. 119), the case where every
endowment is `≫ 0`: an exchange economy in which every preference relation is increasing has a
competitive equilibrium. Proof through MWG's footnote 17.BB.82 (an equilibrium of the economy
with free disposal and `p ≠ 0`), then `exists_compEq_of_walras`. The general statement (only
`∑ᵢ ωᵢ ≫ 0`) is OPEN. -/
theorem claim_13_6_b (E : ExchangeEconomy ι ℓ)
    (hinc : ∀ i, PrefMonotone (nonnegOrthant ℓ) (E.pref i)) (hω : ∀ i k, 0 < E.ω i k) :
    ∃ p x, E.IsCompEq p x := by
  have := E.nonempty
  obtain ⟨a, p, ha, hp, -⟩ := MWG.PositiveEquilibriumTheory.footnote_17_BB_82
    (E.generalExistenceHyp hinc) fun i => ⟨0, fun _ => le_refl 0, fun k => hω i k⟩
  have hW : E.toMWG.IsWalrasEqm a.x p :=
    (isWalrasEqm_iff_toPriv E.toMWG isCRSTechnology_nonposOrthant _ a.x p).2
      ⟨a.y (), (ha.1 ()).1, ha⟩
  obtain ⟨x, hx⟩ := E.exists_compEq_of_walras hW hp
  exact ⟨p, x, hx⟩

/-- **Claim** (O&R, §13.6.1, p. 270), the case of utility-represented preferences with only
`∑ᵢ ωᵢ ≫ 0`: if every `≿ᵢ` is represented by a continuous, strictly quasi-concave, strongly
monotone utility (MWG's `StandardUtility`), a competitive equilibrium exists. Proof through
MWG's Proposition 17.C.1 (`proposition_17_C_1_economy`). -/
theorem claim_13_6_b_utility (E : ExchangeEconomy ι ℓ) (u : ι → (Fin ℓ → ℝ) → ℝ)
    (hrep : ∀ i, E.pref i = utilityPref (u i))
    (hu : ∀ i, MWG.PositiveEquilibriumTheory.StandardUtility (u i)) :
    ∃ p x, E.IsCompEq p x := by
  obtain ⟨p, a, ha⟩ := MWG.PositiveEquilibriumTheory.proposition_17_C_1_economy
    (E := ⟨fun _ => nonnegOrthant ℓ, u, E.ω⟩) E.hℓ (fun _ => rfl) hu E.ω_mem fun k => by
      simpa [MWG.GeneralEquilibriumExamples.ExchangeEconomy.totalEndowment, Finset.sum_apply]
        using E.total_pos k
  have heq : MWG.PositiveEquilibriumTheory.pureExchangeEconomy ⟨fun _ => nonnegOrthant ℓ, u, E.ω⟩
      = E.toMWG.toPriv fun _ => 1 := by
    simp only [MWG.PositiveEquilibriumTheory.pureExchangeEconomy, CoreEconomy.toPriv,
      ExchangeEconomy.toMWG]
    congr 1
    funext i
    exact (hrep i).symm
  rw [heq] at ha
  have hW : E.toMWG.IsWalrasEqm a.x p :=
    (isWalrasEqm_iff_toPriv E.toMWG isCRSTechnology_nonposOrthant _ a.x p).2
      ⟨a.y (), (ha.1 ()).1, ha⟩
  have hsm : ∀ i, PrefStronglyMonotone (nonnegOrthant ℓ) (E.pref i) := fun i => by
    rw [hrep i]
    exact (hu i).2.2
  obtain ⟨x, hx⟩ := E.exists_compEq_of_walras hW (E.walras_price_ne_zero
    (fun i => exch_prefMonotone_of_stronglyMonotone E.hℓ (hsm i)) hW)
  exact ⟨p, x, hx⟩

/-! ### Concrete economies -/

/-- The linear utility `∑ₖ xₖ`. -/
def exchLinU (x : Fin ℓ → ℝ) : ℝ := ∑ k, x k

/-- The linear utility is strongly monotone on `ℝ^ℓ_+`. -/
theorem exchLinU_stronglyMonotone :
    PrefStronglyMonotone (nonnegOrthant ℓ) (utilityPref (exchLinU (ℓ := ℓ))) := by
  intro x _ y _ hxy hne
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
  have hlt : exchLinU x < exchLinU y :=
    Finset.sum_lt_sum (fun l _ => hxy l) ⟨k, Finset.mem_univ k, lt_of_le_of_ne (hxy k) hk.symm⟩
  exact ⟨hlt.le, not_le.2 hlt⟩

/-- The linear utility gives convex preferences. -/
theorem exchLinU_prefConvex :
    PrefConvex (nonnegOrthant ℓ) (utilityPref (exchLinU (ℓ := ℓ))) := by
  intro x _ y hy z hz a b ha hb hab
  refine ⟨convex_nonnegOrthant ℓ hy.1 hz.1 ha hb hab, ?_⟩
  have h1 : exchLinU x ≤ exchLinU y := hy.2
  have h2 : exchLinU x ≤ exchLinU z := hz.2
  change exchLinU x ≤ exchLinU (a • y + b • z)
  have hlin : exchLinU (a • y + b • z) = a * exchLinU y + b * exchLinU z := by
    simp only [exchLinU, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
  have hx : a * exchLinU x + b * exchLinU x = exchLinU x := by rw [← add_mul, hab, one_mul]
  rw [hlin]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- The exchange economy in which every agent has the linear utility `∑ₖ xₖ` (an instance of
the definition: increasing, continuous, quasi-concave preferences). -/
def linearExchange (hℓ : 0 < ℓ) (ω : ι → Fin ℓ → ℝ) (hω : ∀ i, ω i ∈ nonnegOrthant ℓ)
    (htot : ∀ k, 0 < ∑ i, ω i k) : ExchangeEconomy ι ℓ where
  hℓ := hℓ
  ω := ω
  ω_mem := hω
  total_pos := htot
  pref := fun _ => utilityPref exchLinU
  pref_rational := fun _ => rationalOn_utilityPref _ _
  pref_nondecreasing := fun _ _ _ _ _ hxy => Finset.sum_le_sum fun k _ => (hxy k).le
  pref_cont := fun _ => prefContinuous_utilityPref
    (show Continuous (exchLinU (ℓ := ℓ)) from
      continuous_finsetSum _ fun k _ => continuous_apply k).continuousOn
  pref_quasiConcave := fun _ => exchLinU_prefConvex

/-- The linear economies have strongly monotone (hence increasing) preferences: an instance of
the hypotheses of the bridge theorems and of `claim_13_6_b`. -/
theorem linearExchange_stronglyMonotone (hℓ : 0 < ℓ) (ω : ι → Fin ℓ → ℝ)
    (hω : ∀ i, ω i ∈ nonnegOrthant ℓ) (htot : ∀ k, 0 < ∑ i, ω i k) (i : ι) :
    PrefStronglyMonotone (nonnegOrthant ℓ) ((linearExchange hℓ ω hω htot).pref i) :=
  exchLinU_stronglyMonotone

/-- The square-root utility `∑ₖ √xₖ` (MWG's `sqrtU`) gives strictly convex preferences. -/
theorem exch_sqrtU_strictlyConvex :
    PrefStrictlyConvex (nonnegOrthant ℓ) (utilityPref (sqrtU (L := ℓ))) :=
  ((sqrtEconomy_standing (ι := Unit) (ω := fun _ _ => (0 : ℝ))
    fun _ _ => le_refl 0).2 ()).2.2.2.1

/-- The square-root utility gives strongly monotone preferences. -/
theorem exch_sqrtU_stronglyMonotone :
    PrefStronglyMonotone (nonnegOrthant ℓ) (utilityPref (sqrtU (L := ℓ))) :=
  ((sqrtEconomy_standing (ι := Unit) (ω := fun _ _ => (0 : ℝ))
    fun _ _ => le_refl 0).2 ()).2.2.2.2

/-- The exchange economy in which every agent has the utility `∑ₖ √xₖ` (strictly convex,
strongly monotone, continuous preferences). -/
noncomputable def sqrtExchange (hℓ : 0 < ℓ) (ω : ι → Fin ℓ → ℝ)
    (hω : ∀ i, ω i ∈ nonnegOrthant ℓ) (htot : ∀ k, 0 < ∑ i, ω i k) : ExchangeEconomy ι ℓ where
  hℓ := hℓ
  ω := ω
  ω_mem := hω
  total_pos := htot
  pref := fun _ => utilityPref sqrtU
  pref_rational := fun _ => rationalOn_utilityPref _ _
  pref_nondecreasing := fun _ x hx y hy hxy =>
    (exch_prefMonotone_of_stronglyMonotone hℓ exch_sqrtU_stronglyMonotone x hx y hy hxy).1
  pref_cont := fun _ => prefContinuous_utilityPref continuous_sqrtU.continuousOn
  pref_quasiConcave := fun _ _ hx => convex_upper_of_strictlyConvex exch_sqrtU_strictlyConvex hx

/-- Instance of `toMWG_standing`: the square-root economies satisfy MWG's standing
assumptions. -/
theorem sqrtExchange_standing (hℓ : 0 < ℓ) (ω : ι → Fin ℓ → ℝ)
    (hω : ∀ i, ω i ∈ nonnegOrthant ℓ) (htot : ∀ k, 0 < ∑ i, ω i k) :
    (sqrtExchange hℓ ω hω htot).toMWG.Standing :=
  (sqrtExchange hℓ ω hω htot).toMWG_standing fun _ => exch_sqrtU_strictlyConvex

/-- The endowments `ω₁ = (1, 0)`, `ω₂ = (0, 1)`. -/
def exchUnitEndow : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

/-- The endowments `exchUnitEndow` are bundles in `ℝ²₊`. -/
theorem exchUnitEndow_mem (i : Fin 2) : exchUnitEndow i ∈ nonnegOrthant 2 := fun k => by
  fin_cases i <;> fin_cases k <;> simp [exchUnitEndow]

/-- The total endowment `(1, 1)` is `≫ 0`. -/
theorem exchUnitEndow_total (k : Fin 2) : 0 < ∑ i, exchUnitEndow i k := by
  fin_cases k <;> simp [exchUnitEndow, Fin.sum_univ_two]

/-- The two-agent, two-good linear economy with `ω₁ = (1, 0)`, `ω₂ = (0, 1)`. -/
def exchLinearBox : ExchangeEconomy (Fin 2) 2 :=
  linearExchange (by norm_num) exchUnitEndow exchUnitEndow_mem exchUnitEndow_total

/-- The allocation `x₁ = (a, 1 - a)`, `x₂ = (1 - a, a)`. -/
def exchSwapAlloc (a : ℝ) : Fin 2 → Fin 2 → ℝ := ![![a, 1 - a], ![1 - a, a]]

/-- Different `a` give different allocations. -/
theorem exchSwapAlloc_injective : Function.Injective exchSwapAlloc := fun a b h => by
  have := congrFun (congrFun h 0) 0
  simpa [exchSwapAlloc] using this

/-- In `exchLinearBox`, `p = (1, 1)` with the allocation `((a, 1 - a), (1 - a, a))` is a
competitive equilibrium for every `a ∈ [0, 1]`. -/
theorem exchLinearBox_compEq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    exchLinearBox.IsCompEq ![1, 1] (exchSwapAlloc a) := by
  refine ⟨fun k => by fin_cases k <;> simp, fun h => by simpa using congrFun h 0,
    ⟨fun i k => ?_, ?_⟩, fun i => ⟨?_, fun z hz hzb => ?_⟩⟩
  · fin_cases i <;> fin_cases k <;> simp [exchSwapAlloc] <;> linarith
  · funext k
    fin_cases k <;> simp [exchSwapAlloc, exchLinearBox, linearExchange, exchUnitEndow,
      Fin.sum_univ_two]
  · fin_cases i <;> simp [exchSwapAlloc, exchLinearBox, linearExchange, exchUnitEndow,
      dotProduct, Fin.sum_univ_two]
  · have hz' : z 0 + z 1 ≤ 1 := by
      fin_cases i <;> simpa [exchLinearBox, linearExchange, exchUnitEndow, dotProduct,
        Fin.sum_univ_two] using hzb
    change exchLinU z ≤ exchLinU (exchSwapAlloc a i)
    fin_cases i <;> simp [exchLinU, exchSwapAlloc, Fin.sum_univ_two] <;> linarith

/-- **Claim** (O&R, §13.6.1, p. 270): "an economy may possess many such equilibria". In the
linear economy `exchLinearBox` the set of competitive allocations is infinite. -/
theorem claim_13_6_d : {x | exchLinearBox.IsCompAlloc x}.Infinite := by
  refine Set.Infinite.mono ?_
    ((Set.Icc_infinite (zero_lt_one' ℝ)).image exchSwapAlloc_injective.injOn)
  rintro _ ⟨a, ⟨ha0, ha1⟩, rfl⟩
  exact ⟨_, exchLinearBox_compEq ha0 ha1⟩

/-- Instance of `claim_13_6_b`: the linear economy with `ω₁ = ω₂ = (1, 1)` (increasing
preferences, endowments `≫ 0`) has a competitive equilibrium. -/
theorem claim_13_6_b_example :
    ∃ p x, (linearExchange (ι := Fin 2) (ℓ := 2) (by norm_num) (fun _ _ => 1)
      (fun _ _ => zero_le_one) (fun _ => by simp)).IsCompEq p x :=
  claim_13_6_b _ (fun _ => exch_prefMonotone_of_stronglyMonotone (by norm_num)
    exchLinU_stronglyMonotone) fun _ _ => one_pos

/-- Instance of `claim_13_6_b_utility`: the square-root economy with `ω₁ = (1, 0)`,
`ω₂ = (0, 1)` (no endowment is `≫ 0`) has a competitive equilibrium. -/
theorem claim_13_6_b_utility_example :
    ∃ p x, (sqrtExchange (by norm_num) exchUnitEndow exchUnitEndow_mem
      exchUnitEndow_total).IsCompEq p x :=
  claim_13_6_b_utility _ (fun _ => MWG.PositiveEquilibriumTheory.sqrtUtility 2) (fun _ => rfl)
    fun _ => MWG.PositiveEquilibriumTheory.standardUtility_sqrtUtility 2

/-- Instance of `core_eq_toMWG_core`: in `exchLinearBox` the O&R core is MWG's core. -/
theorem exchLinearBox_core_eq : exchLinearBox.core = exchLinearBox.toMWG.core :=
  exchLinearBox.core_eq_toMWG_core fun _ => exchLinU_stronglyMonotone

end OR.Core

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Replica economies: equal treatment and the Debreu–Scarf theorem (O&R, §13.6.2, pp. 272–274)

For an exchange economy `E` and `k ≥ 1`, `kE` is `E.replica k hk` (agents `(t, m)`, type `t`).
A profile `x` of bundles for the types induces MWG's equal-treatment profile `typeAlloc x k`.

**Lemma 272.2** (`lemma_272_2`, equal treatment in the core of `kE`) is obtained from MWG's
`proposition_18_B_2` through the bridge of `ORCore.Exchange` (`core_eq_toMWG_core`,
`replica_toMWG`, `toMWG_standing`). O&R assume "increasing and strictly quasi-concave"
preferences; with the standing nondecreasingness and continuity, strict quasi-concavity alone
gives strong monotonicity (`prefStronglyMonotone_of_strictlyConvex`), so only it is assumed.
The steps of its proof (`claim_13_6_m`): the type averages `z_t` sum to `∑ ω_t`
(`claim_13_6_m_sum`), are weakly preferred to the worst bundle of the type
(`claim_13_6_m_worst`, quasi-concavity) and strictly when two bundles of the type differ
(`claim_13_6_m_strict`). The identification of the core of `kE` with type profiles and the
inclusion in the core of `E` (`claim_13_6_n`, from `mem_core_of_typeAlloc` and the monotonicity
`typeAlloc_core_mono`: a coalition blocking in `jE` blocks in `kE` for `j ≤ k`; no assumption
on preferences).

**Proposition 273.1** (`proposition_273_1`, Debreu–Scarf) through MWG's `proposition_18_B_3`
(whose hypothesis `ωₕ ≫ 0` is exactly O&R's "every agent's endowment of every good is
positive"), and its converse (`proposition_273_1_iff`, with Proposition 272.1). The rational
weights in the book's proof ("we need to do some approximation", inventory E3) are handled in
MWG by `exists_rounding`. Elementary steps of the proof (`claim_13_6_o_*`): `p·ωᵢ > 0`
(printed "pwᵢ > 0"), the limit `ε → 0`, and equality of expenditure in an allocation.

**Claims on p. 274.** `claim_13_6_q`: `(p, x)` is a competitive equilibrium of `E` iff
`(p, typeAlloc x k)` is one of `kE` (no assumption on preferences). `claim_13_6_p` ("in any
competitive equilibrium of `kE` all agents of the same type consume the same bundle") holds
under strict quasi-concavity (`claim_13_6_p`, via MWG `replica_walras_equalTreatment`) and is
false as printed (`claim_13_6_p_printed_false` in `ORCore.Exercise274`).
-/

namespace OR.Core

open MWG.ConsumerChoice MWG.ClassicalDemand MWG.WelfareTheorems MWG.CoreFoundations
open Kreps.PreferenceProperties

variable {ι : Type*} [Fintype ι] {ℓ : ℕ}

/-! ### The replica under strict quasi-concavity -/

/-- Under strict quasi-concavity every agent of `kE` has strongly monotone preferences. -/
theorem ExchangeEconomy.replica_stronglyMonotone (E : ExchangeEconomy ι ℓ)
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)) (k : ℕ) (hk : 0 < k)
    (j : ι × Fin k) : PrefStronglyMonotone (nonnegOrthant ℓ) ((E.replica k hk).pref j) :=
  E.prefStronglyMonotone_of_strictlyConvex j.1 (hsc j.1)

/-- **Bridge**: under strict quasi-concavity the O&R core of `kE` is MWG's core of the
`k`-replica of `toMWG`. -/
theorem ExchangeEconomy.replica_core_eq_mwg (E : ExchangeEconomy ι ℓ)
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)) (k : ℕ) (hk : 0 < k) :
    (E.replica k hk).core = (E.toMWG.replica k).core := by
  rw [(E.replica k hk).core_eq_toMWG_core (E.replica_stronglyMonotone hsc k hk),
    E.replica_toMWG k hk]

/-- **Lemma 272.2** (O&R, p. 272; equal treatment in the core). If every preference relation is
strictly quasi-concave (with the standing assumptions this implies "increasing"), then in every
allocation in the core of `kE` all agents of the same type obtain the same bundle. Through MWG's
Proposition 18.B.2. -/
theorem lemma_272_2 (E : ExchangeEconomy ι ℓ)
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)) (k : ℕ) (hk : 0 < k)
    {x : ι × Fin k → Fin ℓ → ℝ} (hx : x ∈ (E.replica k hk).core) : EqualTreatment x :=
  proposition_18_B_2 E.toMWG (E.toMWG_standing hsc) (by
    rw [← E.replica_core_eq_mwg hsc k hk]
    exact hx)

/-- **Lemma 272.2** (O&R, p. 272), in the book's words: two agents of the same type
`ι(j) = ι(j')` get the same bundle. -/
theorem lemma_272_2_types (E : ExchangeEconomy ι ℓ)
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)) (k : ℕ) (hk : 0 < k)
    {x : ι × Fin k → Fin ℓ → ℝ} (hx : x ∈ (E.replica k hk).core) {j j' : ι × Fin k}
    (h : j.1 = j'.1) : x j = x j' := by
  obtain ⟨t, m⟩ := j
  obtain ⟨t', m'⟩ := j'
  obtain rfl : t = t' := h
  exact lemma_272_2 E hsc k hk hx t m m'

/-! ### The proof of Lemma 272.2 (claim 13.6 m) -/

/-- The type averages `z_t = (1/k) ∑_m x_{(t,m)}` of a profile of `kE`. -/
noncomputable def repTypeAvg {k : ℕ} (x : ι × Fin k → Fin ℓ → ℝ) (t : ι) : Fin ℓ → ℝ :=
  ((Finset.univ : Finset (Fin k)).card : ℝ)⁻¹ • ∑ m, x (t, m)

/-- The sum over the agents of `kE` of an equal-treatment profile is `k` times the sum over
types. -/
theorem sum_typeAlloc (x : ι → Fin ℓ → ℝ) (k : ℕ) :
    ∑ j, typeAlloc x k j = (k : ℝ) • ∑ i, x i := by
  rw [Fintype.sum_prod_type]
  simp only [typeAlloc, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Nat.cast_smul_eq_nsmul, Finset.smul_sum]

/-- **Claim** (O&R, §13.6.2, p. 273, proof of Lemma 272.2): for an allocation `x` of `kE` the
type averages satisfy `∑_t z_t = ∑_t ω_t`. -/
theorem claim_13_6_m_sum (E : ExchangeEconomy ι ℓ) (k : ℕ) (hk : 0 < k)
    {x : ι × Fin k → Fin ℓ → ℝ} (hx : (E.replica k hk).IsAllocation x) :
    ∑ t, repTypeAvg x t = ∑ t, E.ω t := by
  have hsum : ∑ j, x j = (k : ℝ) • ∑ t, E.ω t := by
    rw [hx.2]
    exact sum_typeAlloc E.ω k
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  simp only [repTypeAvg, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.smul_sum, ← Fintype.sum_prod_type', hsum, smul_smul, inv_mul_cancel₀ hk',
    one_smul]

/-- **Claim** (O&R, §13.6.2, p. 273, proof of Lemma 272.2): for each type `t` some agent
`(t, m)` of `kE` is worst off in his type, and the type average `z_t` is weakly preferred to his
bundle (quasi-concavity of `≿_t`, a standing assumption). -/
theorem claim_13_6_m_worst (E : ExchangeEconomy ι ℓ) (k : ℕ) (hk : 0 < k)
    {x : ι × Fin k → Fin ℓ → ℝ} (hx : ∀ j, x j ∈ nonnegOrthant ℓ) (t : ι) :
    ∃ m, (∀ m', E.pref t (x (t, m')) (x (t, m))) ∧ E.pref t (repTypeAvg x t) (x (t, m)) := by
  obtain ⟨m, -, hm⟩ := exists_worst (E.pref_rational t) Finset.univ
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun m => x (t, m)) fun m _ => hx (t, m)
  refine ⟨m, fun m' => hm m' (Finset.mem_univ _), ?_⟩
  have hc : (0 : ℝ) < (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hk
  have hmem := (E.pref_quasiConcave t (x (t, m)) (hx (t, m))).sum_mem
    (t := Finset.univ) (w := fun _ => ((Finset.univ : Finset (Fin k)).card : ℝ)⁻¹)
    (z := fun m' => x (t, m')) (fun _ _ => inv_nonneg.2 hc.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne'])
    fun m' _ => ⟨hx (t, m'), hm m' (Finset.mem_univ _)⟩
  rw [← Finset.smul_sum] at hmem
  exact hmem.2

/-- **Claim** (O&R, §13.6.2, p. 273, proof of Lemma 272.2): if two agents of type `t` get
different bundles, the type average is strictly preferred to the bundle of the worst agent of
the type (strict quasi-concavity; MWG's `avg_strict`). -/
theorem claim_13_6_m_strict (E : ExchangeEconomy ι ℓ) (k : ℕ)
    {x : ι × Fin k → Fin ℓ → ℝ} (hx : ∀ j, x j ∈ nonnegOrthant ℓ) (t : ι)
    (hsc : PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref t)) {m : Fin k}
    (hm : ∀ m', E.pref t (x (t, m')) (x (t, m))) {a b : Fin k} (hab : x (t, a) ≠ x (t, b)) :
    Strict (E.pref t) (repTypeAvg x t) (x (t, m)) :=
  avg_strict hsc (hx (t, m)) Finset.univ (fun m' => x (t, m'))
    (fun m' _ => ⟨hx (t, m'), hm m'⟩) (Finset.mem_univ a) (Finset.mem_univ b) hab

/-! ### The core of `kE` as a set of type profiles (claim 13.6 n) -/

/-- An equal-treatment profile is an allocation of `kE` iff the type profile is an allocation of
`E`. -/
theorem ExchangeEconomy.isAllocation_typeAlloc_iff (E : ExchangeEconomy ι ℓ) (k : ℕ)
    (hk : 0 < k) (x : ι → Fin ℓ → ℝ) :
    (E.replica k hk).IsAllocation (typeAlloc x k) ↔ E.IsAllocation x := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hω : ∑ j, (E.replica k hk).ω j = (k : ℝ) • ∑ i, E.ω i := sum_typeAlloc E.ω k
  constructor
  · rintro ⟨h0, hs⟩
    refine ⟨fun i => h0 (i, ⟨0, hk⟩), ?_⟩
    rw [sum_typeAlloc, hω] at hs
    exact smul_right_injective _ hk' hs
  · rintro ⟨h0, hs⟩
    refine ⟨fun j => h0 j.1, ?_⟩
    rw [sum_typeAlloc, hω, hs]

/-- If the equal-treatment profile of `x` is in the core of `kE`, then `x` is in the core of
`E`: a coalition `S` blocking `x` in `E` gives the coalition of the `m`-th copies of its members,
which blocks in `kE`. No assumption on preferences. -/
theorem ExchangeEconomy.mem_core_of_typeAlloc (E : ExchangeEconomy ι ℓ) (k : ℕ) (hk : 0 < k)
    {x : ι → Fin ℓ → ℝ} (hx : typeAlloc x k ∈ (E.replica k hk).core) : x ∈ E.core := by
  rw [ExchangeEconomy.mem_core_iff] at hx ⊢
  refine ⟨(E.isAllocation_typeAlloc_iff k hk x).1 hx.1, ?_⟩
  rintro S ⟨hS, y, hy, hsum, hstr⟩
  let e : ι ↪ ι × Fin k := ⟨fun i => (i, ⟨0, hk⟩), fun a b h => (Prod.mk.inj h).1⟩
  refine hx.2 (S.map e) ⟨hS.map, fun j => y j.1, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    exact hy i hi
  · rw [Finset.sum_map, Finset.sum_map]
    exact hsum
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    exact hstr i hi

/-- `C_k ⊆ C_j` for `1 ≤ j ≤ k` (O&R, p. 273; MWG's `CN_succ_subset`, here without any
assumption on preferences and without free disposal): if the equal-treatment profile of `x` is in
the core of `kE`, it is in the core of `jE` (a coalition blocking in `jE` blocks in `kE`). -/
theorem ExchangeEconomy.typeAlloc_core_mono (E : ExchangeEconomy ι ℓ) {j k : ℕ} (hj : 0 < j)
    (hjk : j ≤ k) {x : ι → Fin ℓ → ℝ}
    (hx : typeAlloc x k ∈ (E.replica k (hj.trans_le hjk)).core) :
    typeAlloc x j ∈ (E.replica j hj).core := by
  rw [ExchangeEconomy.mem_core_iff] at hx ⊢
  refine ⟨(E.isAllocation_typeAlloc_iff j hj x).2
    ((E.isAllocation_typeAlloc_iff k _ x).1 hx.1), ?_⟩
  rintro S ⟨hS, y, hy, hsum, hstr⟩
  let e : ι × Fin j ↪ ι × Fin k := ⟨fun q => (q.1, Fin.castLE hjk q.2), fun a b h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (Fin.castLE_injective hjk h2)⟩
  let y' : ι × Fin k → Fin ℓ → ℝ := fun q =>
    if h : q.2.val < j then y (q.1, ⟨q.2.val, h⟩) else 0
  have hy' : ∀ q, y' (e q) = y q := fun q => by
    change (if h : (Fin.castLE hjk q.2 : ℕ) < j then y (q.1, ⟨(Fin.castLE hjk q.2 : ℕ), h⟩)
      else 0) = y q
    split_ifs with h
    · rfl
    · exact absurd q.2.isLt h
  refine hx.2 (S.map e) ⟨hS.map, y', ?_, ?_, ?_⟩
  · intro q' hq'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hq'
    rw [hy']
    exact hy q hq
  · rw [Finset.sum_map, Finset.sum_map]
    simp only [hy']
    exact hsum
  · intro q' hq'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hq'
    rw [hy']
    exact hstr q hq

/-- **Claim** (O&R, §13.6.2, p. 273): under the hypotheses of Lemma 272.2 the core of `kE` is
identified with a set of profiles of bundles for the types, and "under this identification it is
clear that the core of `kE` is a subset of the core of `E`": every core allocation of `kE` is the
equal-treatment profile of some `x̄` in the core of `E`. -/
theorem claim_13_6_n (E : ExchangeEconomy ι ℓ)
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)) (k : ℕ) (hk : 0 < k)
    {x : ι × Fin k → Fin ℓ → ℝ} (hx : x ∈ (E.replica k hk).core) :
    ∃ xbar ∈ E.core, x = typeAlloc xbar k := by
  have hx' : x = typeAlloc (fun i => x (i, ⟨0, hk⟩)) k := by
    funext q
    exact lemma_272_2 E hsc k hk hx q.1 q.2 ⟨0, hk⟩
  refine ⟨fun i => x (i, ⟨0, hk⟩), E.mem_core_of_typeAlloc k hk ?_, hx'⟩
  rw [← hx']
  exact hx

/-- **Bridge**: for an allocation `x` of `E` and strictly quasi-concave preferences, MWG's
`C_k` membership is O&R's "the equal-treatment allocation is in the core of `kE`". -/
theorem ExchangeEconomy.mem_CN_iff (E : ExchangeEconomy ι ℓ)
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)) (k : ℕ) (hk : 0 < k)
    {x : ι → Fin ℓ → ℝ} (hx : E.IsAllocation x) :
    x ∈ E.toMWG.CN k ↔ typeAlloc x k ∈ (E.replica k hk).core := by
  rw [E.replica_core_eq_mwg hsc k hk]
  exact ⟨fun h => h.2, fun h => ⟨E.isFeasible_toMWG hx, h⟩⟩

/-! ### Proposition 273.1 (Debreu–Scarf) -/

/-- **Proposition 273.1** (O&R, p. 273; Debreu–Scarf). Let every preference relation be strictly
quasi-concave (hence, with the standing assumptions, increasing) and every endowment `ωᵢ ≫ 0`.
If `x` is an allocation of `E` such that for every `k ≥ 1` the allocation of `kE` in which every
agent of type `t` receives `x_t` is in the core of `kE`, then `x` is a competitive allocation of
`E`. Through MWG's Proposition 18.B.3. -/
theorem proposition_273_1 (E : ExchangeEconomy ι ℓ)
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)) (hω : ∀ i l, 0 < E.ω i l)
    {x : ι → Fin ℓ → ℝ} (hx : E.IsAllocation x)
    (hcore : ∀ k (hk : 0 < k), typeAlloc x k ∈ (E.replica k hk).core) : E.IsCompAlloc x :=
  (E.isCompAlloc_iff_toMWG (fun i => E.prefStronglyMonotone_of_strictlyConvex i (hsc i)) x).2
    (proposition_18_B_3 E.toMWG (E.toMWG_standing hsc) hω fun k hk =>
      (E.mem_CN_iff hsc k hk hx).2 (hcore k hk))

/-! ### Claim 13.6 q: equilibria of `E` and equal-treatment equilibria of `kE` -/

/-- **Claim** (O&R, §13.6.2, p. 274): a competitive equilibrium `(p, x)` of `E` gives the
equal-treatment competitive equilibrium `(p, (x_{ι(j)}))` of `kE`, and conversely (`k ≥ 1`; no
assumption on preferences). -/
theorem claim_13_6_q (E : ExchangeEconomy ι ℓ) (k : ℕ) (hk : 0 < k) (p : Fin ℓ → ℝ)
    (x : ι → Fin ℓ → ℝ) : E.IsCompEq p x ↔ (E.replica k hk).IsCompEq p (typeAlloc x k) := by
  constructor
  · rintro ⟨hp, hp0, hal, hopt⟩
    exact ⟨hp, hp0, (E.isAllocation_typeAlloc_iff k hk x).2 hal, fun j => hopt j.1⟩
  · rintro ⟨hp, hp0, hal, hopt⟩
    exact ⟨hp, hp0, (E.isAllocation_typeAlloc_iff k hk x).1 hal, fun i => hopt (i, ⟨0, hk⟩)⟩

/-- **Proposition 273.1** with its converse (O&R, pp. 272–273): under the hypotheses of
Proposition 273.1 an allocation `x` of `E` is competitive iff for every `k ≥ 1` its
equal-treatment allocation is in the core of `kE` (the converse by Proposition 272.1 and
`claim_13_6_q`, without any assumption). -/
theorem proposition_273_1_iff (E : ExchangeEconomy ι ℓ)
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)) (hω : ∀ i l, 0 < E.ω i l)
    {x : ι → Fin ℓ → ℝ} (hx : E.IsAllocation x) :
    E.IsCompAlloc x ↔ ∀ k (hk : 0 < k), typeAlloc x k ∈ (E.replica k hk).core := by
  refine ⟨fun ⟨p, hp⟩ k hk => ?_, proposition_273_1 E hsc hω hx⟩
  exact proposition_272_1 (E.replica k hk) ((claim_13_6_q E k hk p x).1 hp)

/-! ### Steps of the proof of Proposition 273.1 (claim 13.6 o) -/

/-- **Claim** (O&R, §13.6.2, p. 274, proof of Proposition 273.1): a nonzero `p ≥ 0` gives
`p·ωᵢ > 0` when every component of `ωᵢ` is positive (printed "pwᵢ > 0", a misprint for
`pωᵢ > 0`). -/
theorem claim_13_6_o_pos {p ω : Fin ℓ → ℝ} (hp : ∀ l, 0 ≤ p l) (hp0 : p ≠ 0)
    (hω : ∀ l, 0 < ω l) : 0 < p ⬝ᵥ ω := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hp0
  exact Finset.sum_pos' (fun m _ => mul_nonneg (hp m) (hω m).le)
    ⟨l, Finset.mem_univ l, mul_pos (lt_of_le_of_ne (hp l) (Ne.symm hl)) (hω l)⟩

/-- **Claim** (O&R, §13.6.2, p. 274, proof of Proposition 273.1): if
`p·(xᵢ - ωᵢ + ε𝟙) ≥ 0` for every `ε > 0`, then `p·xᵢ ≥ p·ωᵢ` ("taking `ε` small"). -/
theorem claim_13_6_o_eps {p x ω : Fin ℓ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → 0 ≤ p ⬝ᵥ (x - ω + fun _ => ε)) : p ⬝ᵥ ω ≤ p ⬝ᵥ x := by
  have hlin : ∀ ε : ℝ, p ⬝ᵥ (x - ω + fun _ => ε) = p ⬝ᵥ x - p ⬝ᵥ ω + ε * ∑ l, p l := by
    intro ε
    simp only [dotProduct, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  by_contra hlt
  push Not at hlt
  set d := p ⬝ᵥ ω - p ⬝ᵥ x with hd
  have hd0 : 0 < d := by linarith
  set c := |∑ l, p l| + 1 with hc
  have hc0 : 0 < c := by positivity
  have h1 := h (d / (2 * c)) (by positivity)
  rw [hlin] at h1
  have h2 : d / (2 * c) * ∑ l, p l ≤ d / (2 * c) * c := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [le_abs_self (∑ l, p l)]
  have h3 : d / (2 * c) * c = d / 2 := by field_simp
  linarith

/-- **Claim** (O&R, §13.6.2, p. 274, proof of Proposition 273.1): "but `x` is an allocation, so
`pxᵢ = pωᵢ` for all `i`": in an allocation, `p·xᵢ ≥ p·ωᵢ` for all `i` forces equality. -/
theorem claim_13_6_o_alloc (E : ExchangeEconomy ι ℓ) {x : ι → Fin ℓ → ℝ}
    (hx : E.IsAllocation x) {p : Fin ℓ → ℝ} (h : ∀ i, p ⬝ᵥ E.ω i ≤ p ⬝ᵥ x i) (i : ι) :
    p ⬝ᵥ x i = p ⬝ᵥ E.ω i := by
  have htot : ∑ j, (p ⬝ᵥ x j - p ⬝ᵥ E.ω j) = 0 := by
    rw [Finset.sum_sub_distrib, ← dotProduct_sum, ← dotProduct_sum, hx.2, sub_self]
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (h j)).1 htot i
    (Finset.mem_univ i)
  linarith

/-- **Claim** (O&R, §13.6.2, p. 274, end of the proof of Proposition 273.1): if
`θ·(p·yᵢ) ≥ p·ωᵢ` for some `θ ∈ [0, 1)` and `p·ωᵢ > 0`, then `p·yᵢ > p·ωᵢ`. -/
theorem claim_13_6_o_theta {a b θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hb : 0 < b)
    (h : b ≤ θ * a) : b < a := by
  have ha : 0 < a := by
    by_contra ha
    push Not at ha
    nlinarith
  nlinarith

/-! ### Claim 13.6 p (corrected) -/

/-- **Claim** (O&R, §13.6.2, p. 274), corrected: if every preference relation is strictly
quasi-concave, then in every competitive equilibrium of `kE` all agents of the same type consume
the same bundle (MWG's `replica_walras_equalTreatment`; Exercise 18.B.3). As printed, without
strict quasi-concavity, the claim is false: `claim_13_6_p_printed_false`. -/
theorem claim_13_6_p (E : ExchangeEconomy ι ℓ)
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)) (k : ℕ) (hk : 0 < k)
    {p : Fin ℓ → ℝ} {x : ι × Fin k → Fin ℓ → ℝ} (h : (E.replica k hk).IsCompEq p x) :
    EqualTreatment x :=
  replica_walras_equalTreatment E.toMWG (fun i => E.pref_rational i) hsc
    ⟨p, (E.replica k hk).isCompEq_toMWG h⟩

/-- **Claim** (O&R, §13.6.2, p. 274), corrected: under strict quasi-concavity every competitive
equilibrium of `kE` "is naturally associated with a competitive equilibrium of `E`": its
allocation is the equal-treatment allocation of a competitive allocation of `E` at the same
prices. -/
theorem claim_13_6_p_assoc (E : ExchangeEconomy ι ℓ)
    (hsc : ∀ i, PrefStrictlyConvex (nonnegOrthant ℓ) (E.pref i)) (k : ℕ) (hk : 0 < k)
    {p : Fin ℓ → ℝ} {x : ι × Fin k → Fin ℓ → ℝ} (h : (E.replica k hk).IsCompEq p x) :
    ∃ xbar, E.IsCompEq p xbar ∧ x = typeAlloc xbar k := by
  have hx' : x = typeAlloc (fun i => x (i, ⟨0, hk⟩)) k := by
    funext q
    exact claim_13_6_p E hsc k hk h q.1 q.2 ⟨0, hk⟩
  refine ⟨fun i => x (i, ⟨0, hk⟩), (claim_13_6_q E k hk p _).2 ?_, hx'⟩
  rw [← hx']
  exact h

/-! ### Instances of the hypotheses -/

/-- The endowments `ω₁ = ω₂ = (1, 1)` (every component positive). -/
def repOnesEndow : Fin 2 → Fin 2 → ℝ := fun _ _ => 1

/-- The square-root economy with `ω₁ = ω₂ = (1, 1)`. -/
noncomputable def repSqrtEconomy : ExchangeEconomy (Fin 2) 2 :=
  sqrtExchange (by norm_num) repOnesEndow (fun _ _ => zero_le_one)
    fun _ => by simp [repOnesEndow]

/-- Instance of the hypotheses of Lemma 272.2 and Proposition 273.1: `repSqrtEconomy` has
strictly quasi-concave preferences and endowments `≫ 0`. -/
theorem repSqrtEconomy_hyp :
    (∀ i, PrefStrictlyConvex (nonnegOrthant 2) (repSqrtEconomy.pref i)) ∧
      ∀ i l, 0 < repSqrtEconomy.ω i l :=
  ⟨fun _ => exch_sqrtU_strictlyConvex, fun _ _ => one_pos⟩

/-- Instance of Proposition 273.1: in `repSqrtEconomy` the no-trade allocation (each type keeps
`(1, 1)`) is in the core of every replica, hence competitive; and its equal-treatment profile
is in the core of every replica by Proposition 272.1 at the price `(1, 1)`. -/
theorem repSqrtEconomy_noTrade_compAlloc : repSqrtEconomy.IsCompAlloc repOnesEndow := by
  refine proposition_273_1 _ repSqrtEconomy_hyp.1 repSqrtEconomy_hyp.2
    ⟨fun _ _ => zero_le_one, rfl⟩ fun k hk => ?_
  refine proposition_272_1 (repSqrtEconomy.replica k hk) (p := fun _ => 1) ?_
  refine ⟨fun _ => zero_le_one, fun h => by simpa using congrFun h 0,
    ⟨fun _ _ => zero_le_one, rfl⟩, fun j => ⟨le_rfl, fun z hz hzb => ?_⟩⟩
  have hb : z 0 + z 1 ≤ 2 := by
    simpa [repSqrtEconomy, sqrtExchange, ExchangeEconomy.replica, repOnesEndow, dotProduct,
      Fin.sum_univ_two] using hzb
  change sqrtU z ≤ sqrtU (typeAlloc repOnesEndow k j)
  simp only [sqrtU, typeAlloc, repOnesEndow, Fin.sum_univ_two, Real.sqrt_one]
  nlinarith [Real.sq_sqrt (hz 0), Real.sq_sqrt (hz 1), sq_nonneg (Real.sqrt (z 0) - 1),
    sq_nonneg (Real.sqrt (z 1) - 1)]

end OR.Core

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercise 274.1: a linear and a Leontief trader (O&R, §13.6.2, p. 274)

The economy `ex274Economy`: two goods, two agents; agent 1 has `ω₁ = (1, 0)` and utility
`x₁ + x₂` (`ex274Lin`), agent 2 has `ω₂ = (0, 1)` and utility `min{x₁, x₂}` (`ex274Min`).
In `kE` the agents are `(t, m)`, `t ∈ {0, 1}` the type (book's agents 1 and 2), `m < k`.

**Competitive equilibria of `kE`, every `k ≥ 1`** (`exercise_274_1_compEq`): the price vector
is proportional to `(1, 1)` (`p₁ = p₂ > 0`), every type-2 agent consumes `(1/2, 1/2)` and the
type-1 agent `m` consumes `(a_m, 1 - a_m)` with `a_m ∈ [0, 1]`, `∑_m a_m = k/2`
(`Ex274Form`). So the competitive allocations are exactly the profiles of this form
(`exercise_274_1_compAlloc`); for `k = 1` there is a single one, `((1/2, 1/2), (1/2, 1/2))`
(`exercise_274_1_compAlloc_one`).

**Core of `kE`.** For `k = 1` the core is `{((a, a), (1 - a, 1 - a)) : a ∈ [1/2, 1]}`
(`exercise_274_1_core_one`), strictly larger than the set of competitive allocations
(`claim_13_6_k`, "in a two-good two-agent economy the core may be large"). For `k ≥ 2` the core
of `kE` is the set of competitive allocations (`exercise_274_1_core`); it does not have the
equal-treatment property. The proof uses a sufficient condition for a coalition with type-1
members `A` and type-2 members `B` to improve on `x` (`ex274_blocks`) and five coalitions:
single type-1 agents, the grand coalition (type-2 bundles are diagonal), all agents but one of
type 2 (`min ≤ 1/2`), pairs (all type-2 agents get the same utility) and, for `k ≥ 2`, one
type-1 agent with two type-2 agents (`min = 1/2`).

**Claim 13.6 p is false as printed** (`claim_13_6_p_printed_false`): in `2E` the profile with
type-1 bundles `(1, 0)` and `(0, 1)` is a competitive allocation without equal treatment.
Agent 1's preferences are not strictly quasi-concave (`ex274_not_strictlyConvex`), so neither
Lemma 272.2 nor the corrected `claim_13_6_p` applies.
-/

namespace OR.Core

open MWG.ConsumerChoice MWG.ClassicalDemand MWG.WelfareTheorems MWG.CoreFoundations
open Kreps.PreferenceProperties

/-! ### The economy -/

/-- Agent 1's utility `x₁ + x₂` (O&R, Exercise 274.1). -/
def ex274Lin (x : Fin 2 → ℝ) : ℝ := x 0 + x 1

/-- Agent 2's utility `min{x₁, x₂}` (O&R, Exercise 274.1). -/
noncomputable def ex274Min (x : Fin 2 → ℝ) : ℝ := min (x 0) (x 1)

/-- The utilities of Exercise 274.1. -/
noncomputable def ex274U : Fin 2 → (Fin 2 → ℝ) → ℝ := ![ex274Lin, ex274Min]

/-- A utility with `a·u(y) + b·u(z) ≤ u(a•y + b•z)` for `a, b ≥ 0` gives quasi-concave
preferences. -/
theorem ex274_prefConvex {u : (Fin 2 → ℝ) → ℝ}
    (hu : ∀ y z : Fin 2 → ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a * u y + b * u z ≤ u (a • y + b • z)) :
    PrefConvex (nonnegOrthant 2) (utilityPref u) := by
  intro x _ y hy z hz a b ha hb hab
  refine ⟨convex_nonnegOrthant 2 hy.1 hz.1 ha hb hab, ?_⟩
  have h1 : u x ≤ u y := hy.2
  have h2 : u x ≤ u z := hz.2
  change u x ≤ u (a • y + b • z)
  have hx : a * u x + b * u x = u x := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb, hu y z a b ha hb]

/-- Each utility of Exercise 274.1 satisfies `a·u(y) + b·u(z) ≤ u(a•y + b•z)` for `a, b ≥ 0`. -/
theorem ex274U_concave (i : Fin 2) (y z : Fin 2 → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * ex274U i y + b * ex274U i z ≤ ex274U i (a • y + b • z) := by
  fin_cases i
  · change a * ex274Lin y + b * ex274Lin z ≤ ex274Lin (a • y + b • z)
    simp only [ex274Lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · change a * ex274Min y + b * ex274Min z ≤ ex274Min (a • y + b • z)
    simp only [ex274Min, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine le_min ?_ ?_
    · nlinarith [mul_le_mul_of_nonneg_left (min_le_left (y 0) (y 1)) ha,
        mul_le_mul_of_nonneg_left (min_le_left (z 0) (z 1)) hb]
    · nlinarith [mul_le_mul_of_nonneg_left (min_le_right (y 0) (y 1)) ha,
        mul_le_mul_of_nonneg_left (min_le_right (z 0) (z 1)) hb]

/-- Each utility of Exercise 274.1 is continuous. -/
theorem ex274U_continuous (i : Fin 2) : Continuous (ex274U i) := by
  fin_cases i
  · exact (continuous_apply 0).add (continuous_apply 1)
  · exact (continuous_apply 0).min (continuous_apply 1)

/-- Each utility of Exercise 274.1 is nondecreasing. -/
theorem ex274U_mono (i : Fin 2) {x y : Fin 2 → ℝ} (h : ∀ l, x l < y l) :
    ex274U i x ≤ ex274U i y := by
  fin_cases i
  · change ex274Lin x ≤ ex274Lin y
    simp only [ex274Lin]
    linarith [h 0, h 1]
  · change ex274Min x ≤ ex274Min y
    exact min_le_min (h 0).le (h 1).le

/-- **Exercise 274.1** (O&R, p. 274). The exchange economy with two goods and two agents:
`ω₁ = (1, 0)`, `u₁ = x₁ + x₂`; `ω₂ = (0, 1)`, `u₂ = min{x₁, x₂}`. -/
noncomputable def ex274Economy : ExchangeEconomy (Fin 2) 2 where
  hℓ := by norm_num
  ω := exchUnitEndow
  ω_mem := exchUnitEndow_mem
  total_pos := exchUnitEndow_total
  pref := fun i => utilityPref (ex274U i)
  pref_rational := fun _ => rationalOn_utilityPref _ _
  pref_nondecreasing := fun i _ _ _ _ h => ex274U_mono i h
  pref_cont := fun i => prefContinuous_utilityPref (ex274U_continuous i).continuousOn
  pref_quasiConcave := fun i => ex274_prefConvex (ex274U_concave i)

/-- Agent 1's preferences are not strictly quasi-concave: `(1, 0)` and `(0, 1)` are indifferent
and so is their midpoint. -/
theorem ex274_not_strictlyConvex :
    ¬ PrefStrictlyConvex (nonnegOrthant 2) (ex274Economy.pref 0) := by
  intro h
  have hmem : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (![a, b] : Fin 2 → ℝ) ∈ nonnegOrthant 2 :=
    fun a b ha hb l => by fin_cases l <;> simpa
  have := h ![1, 0] (hmem 1 0 zero_le_one le_rfl) ![1, 0] (hmem 1 0 zero_le_one le_rfl)
    ![0, 1] (hmem 0 1 le_rfl zero_le_one) le_rfl
    (show ex274Lin ![1, 0] ≤ ex274Lin ![0, 1] by simp [ex274Lin])
    (fun he => by simpa using congrFun he 0) (1 / 2) (by norm_num) (by norm_num)
  apply this.2
  change ex274Lin _ ≤ ex274Lin _
  simp [ex274Lin]

/-! ### Bookkeeping in `kE` -/

/-- The agents `(t, m)` of type `t`. -/
def ex274Emb (k : ℕ) (t : Fin 2) : Fin k ↪ Fin 2 × Fin k :=
  ⟨fun m => (t, m), fun _ _ h => (Prod.mk.inj h).2⟩

/-- A sum over the agents of `kE`, split by type. -/
theorem ex274_sum_apply {k : ℕ} (f : Fin 2 × Fin k → Fin 2 → ℝ) (l : Fin 2) :
    (∑ j, f j) l = ∑ m, f (0, m) l + ∑ m, f (1, m) l := by
  rw [Finset.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- A sum over the coalition with type-1 members `A` and type-2 members `B`. -/
theorem ex274_sum_coalition {k : ℕ} {M : Type*} [AddCommMonoid M] (A B : Finset (Fin k))
    (f : Fin 2 × Fin k → M) :
    ∑ j ∈ A.map (ex274Emb k 0) ∪ B.map (ex274Emb k 1), f j =
      ∑ m ∈ A, f (0, m) + ∑ m ∈ B, f (1, m) := by
  classical
  rw [Finset.sum_union, Finset.sum_map, Finset.sum_map]
  · rfl
  · rw [Finset.disjoint_left]
    intro j hj hj'
    obtain ⟨m, -, rfl⟩ := Finset.mem_map.1 hj
    obtain ⟨m', -, h⟩ := Finset.mem_map.1 hj'
    exact absurd (Prod.mk.inj h).1 (by decide)

/-- In an allocation of `kE` each good's total is `k`. -/
theorem ex274_total {k : ℕ} (hk : 0 < k) {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (hal : (ex274Economy.replica k hk).IsAllocation x) (l : Fin 2) :
    ∑ m, x (0, m) l + ∑ m, x (1, m) l = k := by
  have h := congrFun hal.2 l
  rw [ex274_sum_apply, ex274_sum_apply] at h
  rw [h]
  fin_cases l <;> simp [ExchangeEconomy.replica, ex274Economy, exchUnitEndow]

/-- In an allocation of `kE` the total utility of type 1 and the total coordinate sum of
type 2 add up to `2k`. -/
theorem ex274_total_lin {k : ℕ} (hk : 0 < k) {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (hal : (ex274Economy.replica k hk).IsAllocation x) :
    ∑ m, ex274Lin (x (0, m)) + ∑ m, ex274Lin (x (1, m)) = 2 * k := by
  have h0 := ex274_total hk hal 0
  have h1 := ex274_total hk hal 1
  simp only [ex274Lin, Finset.sum_add_distrib]
  linarith

/-- Strict preference of a type-1 agent of `kE`. -/
theorem ex274_strict0 {k : ℕ} (hk : 0 < k) (m : Fin k) (y z : Fin 2 → ℝ) :
    Strict ((ex274Economy.replica k hk).pref (0, m)) y z ↔ ex274Lin z < ex274Lin y :=
  ⟨fun h => lt_of_not_ge h.2, fun h => ⟨h.le, not_le.2 h⟩⟩

/-- Strict preference of a type-2 agent of `kE`. -/
theorem ex274_strict1 {k : ℕ} (hk : 0 < k) (m : Fin k) (y z : Fin 2 → ℝ) :
    Strict ((ex274Economy.replica k hk).pref (1, m)) y z ↔ ex274Min z < ex274Min y :=
  ⟨fun h => lt_of_not_ge h.2, fun h => ⟨h.le, not_le.2 h⟩⟩

/-! ### Competitive equilibria of `kE` -/

/-- The competitive allocations of `kE` (derived answer): type-2 agents get `(1/2, 1/2)`, the
type-1 agent `m` gets `(a_m, 1 - a_m)` with `a_m ∈ [0, 1]` and `∑_m a_m = k/2`. -/
def Ex274Form (k : ℕ) (x : Fin 2 × Fin k → Fin 2 → ℝ) : Prop :=
  ∃ a : Fin k → ℝ, (∀ m, 0 ≤ a m ∧ a m ≤ 1) ∧ ∑ m, a m = k / 2 ∧
    ∀ m, x (0, m) = ![a m, 1 - a m] ∧ x (1, m) = ![1 / 2, 1 / 2]

/-- `Ex274Form` in terms of allocations and bundles. -/
theorem ex274Form_iff {k : ℕ} (hk : 0 < k) (x : Fin 2 × Fin k → Fin 2 → ℝ) :
    Ex274Form k x ↔ (ex274Economy.replica k hk).IsAllocation x ∧
      (∀ m, ex274Lin (x (0, m)) = 1) ∧ ∀ m, x (1, m) = ![1 / 2, 1 / 2] := by
  constructor
  · rintro ⟨a, ha, hsum, hx⟩
    refine ⟨⟨fun j l => ?_, ?_⟩, fun m => ?_, fun m => (hx m).2⟩
    · obtain ⟨t, m⟩ := j
      fin_cases t
      · change 0 ≤ x (0, m) l
        rw [(hx m).1]
        fin_cases l <;> simp [(ha m).1, (ha m).2]
      · change 0 ≤ x (1, m) l
        rw [(hx m).2]
        fin_cases l <;> norm_num
    · funext l
      rw [ex274_sum_apply, ex274_sum_apply]
      simp only [fun m => (hx m).1, fun m => (hx m).2]
      fin_cases l
      · simp [hsum, ExchangeEconomy.replica, ex274Economy, exchUnitEndow]
        ring
      · simp [Finset.sum_sub_distrib, hsum, ExchangeEconomy.replica, ex274Economy,
          exchUnitEndow]
        ring
    · rw [ex274Lin, (hx m).1]
      simp
  · rintro ⟨hal, hlin, hx1⟩
    refine ⟨fun m => x (0, m) 0, fun m => ⟨hal.1 (0, m) 0, ?_⟩, ?_, fun m => ⟨?_, hx1 m⟩⟩
    · have := hlin m
      have := hal.1 (0, m) 1
      simp only [ex274Lin] at *
      linarith
    · have h := ex274_total hk hal 0
      simp only [hx1] at h
      simp at h
      linarith
    · have := hlin m
      simp only [ex274Lin] at this
      funext l
      fin_cases l
      · simp
      · simp
        linarith

/-- Budget and optimality of a type-1 agent at prices `p` in a competitive equilibrium. -/
theorem ex274_opt0 {k : ℕ} (hk : 0 < k) {p : Fin 2 → ℝ} {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (h : (ex274Economy.replica k hk).IsCompEq p x) (m : Fin k) :
    p 0 * x (0, m) 0 + p 1 * x (0, m) 1 ≤ p 0 ∧ ∀ y : Fin 2 → ℝ, 0 ≤ y 0 → 0 ≤ y 1 →
      p 0 * y 0 + p 1 * y 1 ≤ p 0 → y 0 + y 1 ≤ x (0, m) 0 + x (0, m) 1 := by
  obtain ⟨-, -, -, hopt⟩ := h
  have hω : p ⬝ᵥ (ex274Economy.replica k hk).ω (0, m) = p 0 := by
    simp [ExchangeEconomy.replica, ex274Economy, exchUnitEndow, dotProduct, Fin.sum_univ_two]
  have hdot : ∀ y : Fin 2 → ℝ, p ⬝ᵥ y = p 0 * y 0 + p 1 * y 1 := fun y => by
    simp [dotProduct, Fin.sum_univ_two]
  refine ⟨?_, fun y h0 h1 hb => ?_⟩
  · have := (hopt (0, m)).1
    rwa [hω, hdot] at this
  · have hy : y ∈ nonnegOrthant 2 := fun l => by fin_cases l <;> assumption
    exact (hopt (0, m)).2 y hy (by rw [hω, hdot]; exact hb)

/-- Budget and optimality of a type-2 agent at prices `p` in a competitive equilibrium. -/
theorem ex274_opt1 {k : ℕ} (hk : 0 < k) {p : Fin 2 → ℝ} {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (h : (ex274Economy.replica k hk).IsCompEq p x) (m : Fin k) :
    p 0 * x (1, m) 0 + p 1 * x (1, m) 1 ≤ p 1 ∧ ∀ y : Fin 2 → ℝ, 0 ≤ y 0 → 0 ≤ y 1 →
      p 0 * y 0 + p 1 * y 1 ≤ p 1 → min (y 0) (y 1) ≤ min (x (1, m) 0) (x (1, m) 1) := by
  obtain ⟨-, -, -, hopt⟩ := h
  have hω : p ⬝ᵥ (ex274Economy.replica k hk).ω (1, m) = p 1 := by
    simp [ExchangeEconomy.replica, ex274Economy, exchUnitEndow, dotProduct, Fin.sum_univ_two]
  have hdot : ∀ y : Fin 2 → ℝ, p ⬝ᵥ y = p 0 * y 0 + p 1 * y 1 := fun y => by
    simp [dotProduct, Fin.sum_univ_two]
  refine ⟨?_, fun y h0 h1 hb => ?_⟩
  · have := (hopt (1, m)).1
    rwa [hω, hdot] at this
  · have hy : y ∈ nonnegOrthant 2 := fun l => by fin_cases l <;> assumption
    exact (hopt (1, m)).2 y hy (by rw [hω, hdot]; exact hb)

/-- In a competitive equilibrium of `kE` both prices are positive and equal; type-1 agents get
utility `1` and type-2 agents `(1/2, 1/2)`. -/
theorem ex274_compEq_imp {k : ℕ} (hk : 0 < k) {p : Fin 2 → ℝ} {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (h : (ex274Economy.replica k hk).IsCompEq p x) :
    (0 < p 0 ∧ p 1 = p 0) ∧ (∀ m, ex274Lin (x (0, m)) = 1) ∧
      ∀ m, x (1, m) = ![1 / 2, 1 / 2] := by
  have hp : ∀ l, 0 ≤ p l := h.1
  have hal := h.2.2.1
  have hx := hal.1
  let m0 : Fin k := ⟨0, hk⟩
  have hx00 := hx (0, m0) 0
  have hx01 := hx (0, m0) 1
  -- both prices are positive
  have hpos1 : 0 < p 1 := by
    rcases (hp 1).lt_or_eq with h1 | h1
    · exact h1
    exfalso
    have := (ex274_opt0 hk h m0).2 ![0, x (0, m0) 0 + x (0, m0) 1 + 1] (by simp)
      (show (0 : ℝ) ≤ x (0, m0) 0 + x (0, m0) 1 + 1 by linarith) (by simp [← h1, hp 0])
    simp at this
    linarith
  have hpos0 : 0 < p 0 := by
    rcases (hp 0).lt_or_eq with h0 | h0
    · exact h0
    exfalso
    have := (ex274_opt0 hk h m0).2 ![x (0, m0) 0 + x (0, m0) 1 + 1, 0]
      (show (0 : ℝ) ≤ x (0, m0) 0 + x (0, m0) 1 + 1 by linarith)
      (by simp) (by simp [← h0])
    simp at this
    linarith
  -- the prices are equal
  have heq : p 1 = p 0 := by
    rcases lt_trichotomy (p 0) (p 1) with hlt | heq | hgt
    · -- type-1 agents only buy good 1, type-2 agents get more than `1/2` of it
      exfalso
      have h1 : ∀ m, 1 ≤ x (0, m) 0 := fun m => by
        have hb := (ex274_opt0 hk h m).1
        have ho := (ex274_opt0 hk h m).2 ![1, 0] (by simp) (by simp) (by simp)
        simp at ho
        nlinarith [hx (0, m) 0, hx (0, m) 1]
      have h2 : ∀ m, 1 / 2 < x (1, m) 0 := fun m => by
        have ho := (ex274_opt1 hk h m).2 ![p 1 / (p 0 + p 1), p 1 / (p 0 + p 1)]
          (show (0 : ℝ) ≤ p 1 / (p 0 + p 1) by positivity)
          (show (0 : ℝ) ≤ p 1 / (p 0 + p 1) by positivity)
          (show p 0 * (p 1 / (p 0 + p 1)) + p 1 * (p 1 / (p 0 + p 1)) ≤ p 1 by
            rw [← add_mul, mul_div_cancel₀ _ (by positivity)])
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, min_self] at ho
        have ht : 1 / 2 < p 1 / (p 0 + p 1) := by
          rw [lt_div_iff₀ (by positivity)]
          linarith
        exact ht.trans_le (ho.trans (min_le_left _ _))
      have htot := ex274_total hk hal 0
      have hs1 : (k : ℝ) ≤ ∑ m, x (0, m) 0 := by
        have := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => h1 m
        simpa using this
      have hs2 : 0 < ∑ m, x (1, m) 0 :=
        Finset.sum_pos (fun m _ => (by norm_num : (0 : ℝ) < 1 / 2).trans (h2 m))
          ⟨m0, Finset.mem_univ _⟩
      linarith
    · exact heq.symm
    · -- type-1 agents only buy good 2, and each gets more than `1` of it
      exfalso
      have h1 : ∀ m, 1 < x (0, m) 1 := fun m => by
        have hb := (ex274_opt0 hk h m).1
        have ho := (ex274_opt0 hk h m).2 ![0, p 0 / p 1] (by simp)
          (show (0 : ℝ) ≤ p 0 / p 1 by positivity)
          (show p 0 * 0 + p 1 * (p 0 / p 1) ≤ p 0 by rw [mul_div_cancel₀ _ hpos1.ne']; linarith)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add] at ho
        have hq : p 0 ≤ p 1 * (x (0, m) 0 + x (0, m) 1) := by
          have := mul_le_mul_of_nonneg_left ho hpos1.le
          rwa [mul_div_cancel₀ _ hpos1.ne'] at this
        have ha : x (0, m) 0 = 0 := by nlinarith [hx (0, m) 0, hx (0, m) 1]
        rw [ha] at hq
        nlinarith
      have htot := ex274_total hk hal 1
      have hs1 : (k : ℝ) < ∑ m, x (0, m) 1 := by
        have := Finset.sum_lt_sum_of_nonempty ⟨m0, Finset.mem_univ _⟩
          fun m (_ : m ∈ Finset.univ) => h1 m
        simpa using this
      have hs2 : 0 ≤ ∑ m, x (1, m) 1 := Finset.sum_nonneg fun m _ => hx (1, m) 1
      linarith
  refine ⟨⟨hpos0, heq⟩, fun m => ?_, fun m => ?_⟩
  · have hb := (ex274_opt0 hk h m).1
    have ho := (ex274_opt0 hk h m).2 ![1, 0] (by simp) (by simp) (by simp)
    simp at ho
    rw [heq] at hb
    have : x (0, m) 0 + x (0, m) 1 ≤ 1 := by
      by_contra hc
      push Not at hc
      nlinarith
    simp only [ex274Lin]
    linarith
  · have hb := (ex274_opt1 hk h m).1
    have ho := (ex274_opt1 hk h m).2 ![1 / 2, 1 / 2] (by simp) (by simp)
      (show p 0 * (1 / 2) + p 1 * (1 / 2) ≤ p 1 by rw [heq]; linarith)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, min_self] at ho
    rw [heq] at hb
    have hs : x (1, m) 0 + x (1, m) 1 ≤ 1 := by
      by_contra hc
      push Not at hc
      nlinarith
    have ha := ho.trans (min_le_left _ _)
    have hb' := ho.trans (min_le_right _ _)
    funext l
    fin_cases l
    · simp
      linarith
    · simp
      linarith

/-- **Exercise 274.1** (O&R, p. 274), competitive equilibria of `kE` for every `k ≥ 1`:
`(p, x)` is a competitive equilibrium iff `p₁ = p₂ > 0` and `x` has the form `Ex274Form`
(type-2 agents `(1/2, 1/2)`, type-1 agent `m` gets `(a_m, 1 - a_m)`, `∑ a_m = k/2`). -/
theorem exercise_274_1_compEq {k : ℕ} (hk : 0 < k) (p : Fin 2 → ℝ)
    (x : Fin 2 × Fin k → Fin 2 → ℝ) :
    (ex274Economy.replica k hk).IsCompEq p x ↔ (0 < p 0 ∧ p 1 = p 0) ∧ Ex274Form k x := by
  constructor
  · intro h
    obtain ⟨hp, hlin, hx1⟩ := ex274_compEq_imp hk h
    exact ⟨hp, (ex274Form_iff hk x).2 ⟨h.2.2.1, hlin, hx1⟩⟩
  · rintro ⟨⟨hp0, hp1⟩, hform⟩
    obtain ⟨hal, hlin, hx1⟩ := (ex274Form_iff hk x).1 hform
    have hdot : ∀ y : Fin 2 → ℝ, p ⬝ᵥ y = p 0 * (y 0 + y 1) := fun y => by
      simp [dotProduct, Fin.sum_univ_two, hp1]
      ring
    refine ⟨fun l => by fin_cases l <;> simp [hp1, hp0.le], fun h => ?_, hal,
      fun j => ?_⟩
    · have := congrFun h 0
      simp at this
      linarith
    obtain ⟨t, m⟩ := j
    fin_cases t
    · refine ⟨?_, fun y hy hb => ?_⟩
      · change p ⬝ᵥ x (0, m) ≤ p ⬝ᵥ exchUnitEndow 0
        rw [hdot, hdot]
        have := hlin m
        simp only [ex274Lin] at this
        simp [this, exchUnitEndow]
      · change p ⬝ᵥ y ≤ p ⬝ᵥ exchUnitEndow 0 at hb
        rw [hdot, hdot] at hb
        simp [exchUnitEndow] at hb
        change ex274Lin y ≤ ex274Lin (x (0, m))
        rw [hlin m, ex274Lin]
        nlinarith
    · refine ⟨?_, fun y hy hb => ?_⟩
      · change p ⬝ᵥ x (1, m) ≤ p ⬝ᵥ exchUnitEndow 1
        rw [hdot, hdot, hx1 m]
        simp [exchUnitEndow]
        norm_num
      · change p ⬝ᵥ y ≤ p ⬝ᵥ exchUnitEndow 1 at hb
        rw [hdot, hdot] at hb
        simp [exchUnitEndow] at hb
        change ex274Min y ≤ ex274Min (x (1, m))
        rw [hx1 m]
        simp only [ex274Min, Matrix.cons_val_zero, Matrix.cons_val_one, min_self]
        have hs : y 0 + y 1 ≤ 1 := by
          by_contra hc
          push Not at hc
          nlinarith
        have := min_le_left (y 0) (y 1)
        have := min_le_right (y 0) (y 1)
        linarith

/-- **Exercise 274.1** (O&R, p. 274): the competitive allocations of `kE` (every `k ≥ 1`) are
exactly the profiles of the form `Ex274Form`. -/
theorem exercise_274_1_compAlloc {k : ℕ} (hk : 0 < k) (x : Fin 2 × Fin k → Fin 2 → ℝ) :
    (ex274Economy.replica k hk).IsCompAlloc x ↔ Ex274Form k x := by
  constructor
  · rintro ⟨p, hp⟩
    exact ((exercise_274_1_compEq hk p x).1 hp).2
  · intro hx
    exact ⟨fun _ => 1, (exercise_274_1_compEq hk _ x).2 ⟨⟨one_pos, rfl⟩, hx⟩⟩

/-- **Exercise 274.1** (O&R, p. 274), `k = 1`: the unique competitive allocation gives each
agent `(1/2, 1/2)`. -/
theorem exercise_274_1_compAlloc_one (x : Fin 2 × Fin 1 → Fin 2 → ℝ) :
    (ex274Economy.replica 1 one_pos).IsCompAlloc x ↔ x = fun _ => ![1 / 2, 1 / 2] := by
  rw [exercise_274_1_compAlloc]
  constructor
  · rintro ⟨a, -, hsum, hx⟩
    have ha : a 0 = 1 / 2 := by simpa using hsum
    funext j
    obtain ⟨t, m⟩ := j
    obtain rfl : m = 0 := Subsingleton.elim _ _
    fin_cases t
    · change x (0, 0) = _
      rw [(hx 0).1, ha]
      norm_num
    · exact (hx 0).2
  · rintro rfl
    refine ⟨fun _ => 1 / 2, fun _ => by norm_num, by simp, fun m => ⟨?_, rfl⟩⟩
    funext l
    fin_cases l <;> norm_num

/-! ### A sufficient condition for blocking in `kE` -/

/-- A coalition of `kE` with type-1 members `A ≠ ∅` and type-2 members `B` improves on `x` if
there are utility levels `v_m > min(x_{(2,m)})` for `m ∈ B` with `∑_B v ≤ |A|`, `∑_B v ≤ |B|`
and `∑_A (x₁ + x₂)_{(1,m)} < |A| + |B| - 2 ∑_B v`: give each `m ∈ B` the bundle `(v_m, v_m)` and
share the rest among `A`. -/
theorem ex274_blocks {k : ℕ} (hk : 0 < k) {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (hx : ∀ j, x j ∈ nonnegOrthant 2) (A B : Finset (Fin k)) (hA : A.Nonempty)
    (v : Fin k → ℝ) (hv : ∀ m ∈ B, ex274Min (x (1, m)) < v m)
    (h1 : ∑ m ∈ B, v m ≤ A.card) (h2 : ∑ m ∈ B, v m ≤ B.card)
    (hw : ∑ m ∈ A, ex274Lin (x (0, m)) < A.card + B.card - 2 * ∑ m ∈ B, v m) :
    (ex274Economy.replica k hk).Blocks (A.map (ex274Emb k 0) ∪ B.map (ex274Emb k 1)) x := by
  classical
  obtain ⟨V, hV⟩ : ∃ V, ∑ m ∈ B, v m = V := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, ∑ m ∈ A, ex274Lin (x (0, m)) = W := ⟨_, rfl⟩
  rw [hV] at h1 h2 hw
  rw [hW] at hw
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hlin0 : ∀ m, 0 ≤ ex274Lin (x (0, m)) := fun m => add_nonneg (hx _ 0) (hx _ 1)
  have hW0 : 0 ≤ W := hW ▸ Finset.sum_nonneg fun m _ => hlin0 m
  obtain ⟨T, hT⟩ : ∃ T : ℝ, (A.card : ℝ) + B.card - 2 * V = T := ⟨_, rfl⟩
  rw [hT] at hw
  have hT0 : 0 < T := lt_of_le_of_lt hW0 hw
  obtain ⟨ε, hε⟩ : ∃ ε, (T - W) / A.card = ε := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ div_pos (by linarith) hA0
  have hAε : (A.card : ℝ) * ε = T - W := by rw [← hε, mul_div_cancel₀ _ hA0.ne']
  have hv0 : ∀ m ∈ B, 0 ≤ v m := fun m hm =>
    le_trans (le_min (hx (1, m) 0) (hx (1, m) 1)) (hv m hm).le
  let R : Fin 2 → ℝ := ![(A.card : ℝ) - V, (B.card : ℝ) - V]
  let θ : Fin k → ℝ := fun m => (ex274Lin (x (0, m)) + ε) / T
  let y : Fin 2 × Fin k → Fin 2 → ℝ := fun j => if j.1 = 0 then θ j.2 • R else ![v j.2, v j.2]
  have hy0 : ∀ m, y (0, m) = θ m • R := fun m => by simp [y]
  have hy1 : ∀ m, y (1, m) = ![v m, v m] := fun m => by simp [y]
  have hθ0 : ∀ m, 0 ≤ θ m := fun m => div_nonneg (by linarith [hlin0 m]) hT0.le
  have hθsum : ∑ m ∈ A, θ m = 1 := by
    have hs : ∑ m ∈ A, (ex274Lin (x (0, m)) + ε) = T := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hW, hAε]
      ring
    simp only [θ]
    rw [← Finset.sum_div, hs, div_self hT0.ne']
  have hR : ∀ l, 0 ≤ R l := fun l => by
    fin_cases l <;> simp [R] <;> linarith
  refine ⟨(hA.map).mono Finset.subset_union_left, y, ?_, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_union.1 hj with hj | hj
    · obtain ⟨m, -, rfl⟩ := Finset.mem_map.1 hj
      change y (0, m) ∈ nonnegOrthant 2
      rw [hy0]
      exact fun l => mul_nonneg (hθ0 m) (hR l)
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hj
      change y (1, m) ∈ nonnegOrthant 2
      rw [hy1]
      exact fun l => by fin_cases l <;> simpa using hv0 m hm
  · rw [ex274_sum_coalition, ex274_sum_coalition]
    simp only [hy0, hy1]
    rw [← Finset.sum_smul, hθsum, one_smul]
    funext l
    simp only [Pi.add_apply, Finset.sum_apply]
    fin_cases l
    · simp [R, hV, ExchangeEconomy.replica, ex274Economy, exchUnitEndow]
    · simp [R, hV, ExchangeEconomy.replica, ex274Economy, exchUnitEndow]
  · intro j hj
    rcases Finset.mem_union.1 hj with hj | hj
    · obtain ⟨m, -, rfl⟩ := Finset.mem_map.1 hj
      change Strict ((ex274Economy.replica k hk).pref (0, m)) (y (0, m)) (x (0, m))
      rw [ex274_strict0, hy0]
      have hlin : ex274Lin (θ m • R) = θ m * T := by
        simp only [ex274Lin, Pi.smul_apply, smul_eq_mul, R, Matrix.cons_val_zero,
          Matrix.cons_val_one, ← hT]
        ring
      rw [hlin]
      simp only [θ]
      rw [div_mul_cancel₀ _ hT0.ne']
      linarith
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hj
      change Strict ((ex274Economy.replica k hk).pref (1, m)) (y (1, m)) (x (1, m))
      rw [ex274_strict1, hy1]
      simpa [ex274Min] using hv m hm

/-! ### The core of `kE` -/

/-- In a core allocation of `kE` every type-1 agent gets utility at least `1` (his endowment). -/
theorem ex274_core_lin_ge {k : ℕ} (hk : 0 < k) {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (hc : x ∈ (ex274Economy.replica k hk).core) (m : Fin k) : 1 ≤ ex274Lin (x (0, m)) := by
  rw [ExchangeEconomy.mem_core_iff] at hc
  by_contra h
  push Not at h
  exact hc.2 _ (ex274_blocks hk hc.1.1 {m} ∅ (Finset.singleton_nonempty m) 0 (by simp)
    (by simp) (by simp) (by simpa using h))

/-- In a core allocation of `kE` every type-2 agent gets a diagonal bundle (else the grand
coalition improves on `x`). -/
theorem ex274_core_diag {k : ℕ} (hk : 0 < k) {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (hc : x ∈ (ex274Economy.replica k hk).core) (m : Fin k) :
    ex274Lin (x (1, m)) = 2 * ex274Min (x (1, m)) := by
  have hc' := (ExchangeEconomy.mem_core_iff _ x).1 hc
  have hx := hc'.1.1
  have hgap : ∀ m, 0 ≤ ex274Lin (x (1, m)) - 2 * ex274Min (x (1, m)) := fun m => by
    simp only [ex274Lin, ex274Min]
    linarith [min_le_left (x (1, m) 0) (x (1, m) 1), min_le_right (x (1, m) 0) (x (1, m) 1)]
  by_contra hne
  have hd : 0 < ex274Lin (x (1, m)) - 2 * ex274Min (x (1, m)) :=
    lt_of_le_of_ne (hgap m) (fun h => hne (by linarith))
  set d := ex274Lin (x (1, m)) - 2 * ex274Min (x (1, m)) with hddef
  have hD : d ≤ ∑ m', (ex274Lin (x (1, m')) - 2 * ex274Min (x (1, m'))) :=
    Finset.single_le_sum (f := fun m' => ex274Lin (x (1, m')) - 2 * ex274Min (x (1, m')))
      (fun m' _ => hgap m') (Finset.mem_univ m)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hD
  have htot := ex274_total_lin hk hc'.1
  have hW : (k : ℝ) ≤ ∑ m', ex274Lin (x (0, m')) := by
    have := Finset.sum_le_sum fun m' (_ : m' ∈ Finset.univ) => ex274_core_lin_ge hk hc m'
    simpa using this
  have hU0 : 0 ≤ ∑ m', ex274Min (x (1, m')) :=
    Finset.sum_nonneg fun m' _ => le_min (hx (1, m') 0) (hx (1, m') 1)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set δ := d / (4 * k) with hδ
  have hkδ : (k : ℝ) * δ = d / 4 := by
    rw [hδ]
    field_simp
  have hδ0 : 0 < δ := by positivity
  have hsumv : ∑ m', (ex274Min (x (1, m')) + δ) = ∑ m', ex274Min (x (1, m')) + k * δ := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  refine hc'.2 _ (ex274_blocks hk hx Finset.univ Finset.univ ⟨m, Finset.mem_univ _⟩
    (fun m' => ex274Min (x (1, m')) + δ) (fun m' _ => by linarith) ?_ ?_ ?_)
  · rw [hsumv, Finset.card_univ, Fintype.card_fin]
    linarith
  · rw [hsumv, Finset.card_univ, Fintype.card_fin]
    linarith
  · rw [hsumv, Finset.card_univ, Fintype.card_fin]
    linarith

/-- In a core allocation of `kE` the type-1 utilities add up to `2k - 2 ∑ min(x_{(2,m)})`. -/
theorem ex274_core_sum {k : ℕ} (hk : 0 < k) {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (hc : x ∈ (ex274Economy.replica k hk).core) :
    ∑ m, ex274Lin (x (0, m)) = 2 * k - 2 * ∑ m, ex274Min (x (1, m)) := by
  have htot := ex274_total_lin hk ((ExchangeEconomy.mem_core_iff _ x).1 hc).1
  simp only [ex274_core_diag hk hc, ← Finset.mul_sum] at htot
  linarith

/-- In a core allocation of `kE` every type-2 agent gets utility at most `1/2` (else all agents
but him improve on `x`). -/
theorem ex274_core_min_le {k : ℕ} (hk : 0 < k) {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (hc : x ∈ (ex274Economy.replica k hk).core) (m : Fin k) :
    ex274Min (x (1, m)) ≤ 1 / 2 := by
  classical
  have hc' := (ExchangeEconomy.mem_core_iff _ x).1 hc
  have hx := hc'.1.1
  by_contra hgt
  push Not at hgt
  have hsum := ex274_core_sum hk hc
  have hW : (k : ℝ) ≤ ∑ m', ex274Lin (x (0, m')) := by
    have := Finset.sum_le_sum fun m' (_ : m' ∈ Finset.univ) => ex274_core_lin_ge hk hc m'
    simpa using this
  have hu0 : ∀ m', 0 ≤ ex274Min (x (1, m')) := fun m' => le_min (hx (1, m') 0) (hx (1, m') 1)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have herase := Finset.add_sum_erase Finset.univ (fun m' => ex274Min (x (1, m')))
    (Finset.mem_univ m)
  have hcard : ((Finset.univ.erase m).card : ℝ) + 1 = k := by
    have := Finset.card_erase_add_one (Finset.mem_univ m)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  set u := ex274Min (x (1, m)) with hu
  set δ := (2 * u - 1) / (4 * k) with hδ
  have hkδ : (k : ℝ) * δ = (2 * u - 1) / 4 := by
    rw [hδ]
    field_simp
  have hδ0 : 0 < δ := div_pos (by linarith) (by positivity)
  have hsumv : ∑ m' ∈ Finset.univ.erase m, (ex274Min (x (1, m')) + δ) =
      ∑ m' ∈ Finset.univ.erase m, ex274Min (x (1, m')) + ((Finset.univ.erase m).card : ℝ) * δ := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcδ : ((Finset.univ.erase m).card : ℝ) * δ = k * δ - δ := by
    rw [← hcard]
    ring
  refine hc'.2 _ (ex274_blocks hk hx Finset.univ (Finset.univ.erase m) ⟨m, Finset.mem_univ _⟩
    (fun m' => ex274Min (x (1, m')) + δ) (fun m' _ => by linarith) ?_ ?_ ?_)
  · rw [hsumv, Finset.card_univ, Fintype.card_fin, hcδ]
    linarith
  · rw [hsumv, hcδ]
    linarith
  · rw [hsumv, Finset.card_univ, Fintype.card_fin, hcδ]
    linarith

/-- In a core allocation of `kE`, `x₁ + x₂ ≥ 2 - 2 min(x_{(2,m')})` for every type-1 agent `m`
and type-2 agent `m'` (else the pair improves on `x`). -/
theorem ex274_core_pair {k : ℕ} (hk : 0 < k) {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (hc : x ∈ (ex274Economy.replica k hk).core) (m m' : Fin k) :
    2 - 2 * ex274Min (x (1, m')) ≤ ex274Lin (x (0, m)) := by
  have hc' := (ExchangeEconomy.mem_core_iff _ x).1 hc
  by_contra hlt
  push Not at hlt
  have hle := ex274_core_min_le hk hc m'
  have hge := ex274_core_lin_ge hk hc m
  set u := ex274Min (x (1, m')) with hu
  set δ := (2 - 2 * u - ex274Lin (x (0, m))) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  refine hc'.2 _ (ex274_blocks hk hc'.1.1 {m} {m'} (Finset.singleton_nonempty m)
    (fun _ => u + δ) (fun m'' hm'' => ?_) ?_ ?_ ?_)
  · rw [Finset.mem_singleton.1 hm'']
    linarith
  · simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one]
    rw [hδ]
    linarith
  · simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one]
    rw [hδ]
    linarith
  · simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one]
    rw [hδ]
    linarith

/-- In a core allocation of `kE` with `k ≥ 2` every type-2 agent gets utility exactly `1/2`. -/
theorem ex274_core_min_eq {k : ℕ} (hk2 : 2 ≤ k) {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (hc : x ∈ (ex274Economy.replica k (by omega)).core) (m : Fin k) :
    ex274Min (x (1, m)) = 1 / 2 := by
  classical
  have hk : 0 < k := by omega
  have hc' := (ExchangeEconomy.mem_core_iff _ x).1 hc
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum := ex274_core_sum hk hc
  -- all type-2 agents get the same utility
  have hge : ∀ m', ∑ m'', ex274Min (x (1, m'')) ≤ k * ex274Min (x (1, m')) := fun m' => by
    have := Finset.sum_le_sum fun m'' (_ : m'' ∈ Finset.univ) => ex274_core_pair hk hc m'' m'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have hall : ∀ m', k * ex274Min (x (1, m')) = ∑ m'', ex274Min (x (1, m'')) := by
    have hz : ∑ m', (k * ex274Min (x (1, m')) - ∑ m'', ex274Min (x (1, m''))) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    intro m'
    have := (Finset.sum_eq_zero_iff_of_nonneg fun m'' _ => sub_nonneg.2 (hge m'')).1 hz m'
      (Finset.mem_univ _)
    linarith
  set c := ex274Min (x (1, m)) with hcdef
  have hsame : ∀ m', ex274Min (x (1, m')) = c := fun m' => by
    have h1 := hall m'
    have h2 := hall m
    rw [← hcdef] at h2
    have : (k : ℝ) * (ex274Min (x (1, m')) - c) = 0 := by rw [mul_sub]; linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hk0.ne'
    · linarith
  have hU : ∑ m', ex274Min (x (1, m')) = k * c := by
    rw [Finset.sum_congr rfl fun m' _ => hsame m', Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  refine le_antisymm (ex274_core_min_le hk hc m) (not_lt.1 fun hlt => ?_)
  -- one type-1 agent and two type-2 agents improve on `x`
  obtain ⟨ms, -, hms⟩ := Finset.exists_le_of_sum_le (s := Finset.univ)
    (f := fun m' => ex274Lin (x (0, m'))) (g := fun _ => 2 - 2 * c) ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (by
      rw [hsum, hU, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring))
  let m0 : Fin k := ⟨0, by omega⟩
  let m1 : Fin k := ⟨1, by omega⟩
  have hm01 : m0 ≠ m1 := fun h => by simpa [m0, m1] using congrArg Fin.val h
  set δ := (1 - 2 * c) / 8 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hB : ∑ _m' ∈ ({m0, m1} : Finset (Fin k)), (c + δ) = 2 * (c + δ) := by
    rw [Finset.sum_const, Finset.card_pair hm01, nsmul_eq_mul]
    norm_num
  have hBc : (({m0, m1} : Finset (Fin k)).card : ℝ) = 2 := by
    rw [Finset.card_pair hm01]
    norm_num
  refine hc'.2 _ (ex274_blocks hk hc'.1.1 {ms} {m0, m1} (Finset.singleton_nonempty ms)
    (fun _ => c + δ) (fun m' _ => by rw [hsame m']; linarith) ?_ ?_ ?_)
  · rw [hB, Finset.card_singleton, Nat.cast_one, hδ]
    linarith
  · rw [hB, hBc, hδ]
    linarith
  · rw [hB, hBc, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, hδ]
    linarith

/-- **Exercise 274.1** (O&R, p. 274), `k ≥ 2`: every core allocation of `kE` is competitive. -/
theorem exercise_274_1_core_subset {k : ℕ} (hk2 : 2 ≤ k) {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (hc : x ∈ (ex274Economy.replica k (by omega)).core) :
    (ex274Economy.replica k (by omega)).IsCompAlloc x := by
  have hk : 0 < k := by omega
  have hc' := (ExchangeEconomy.mem_core_iff _ x).1 hc
  have hx := hc'.1.1
  have hmin := ex274_core_min_eq hk2 hc
  have hx1 : ∀ m, x (1, m) = ![1 / 2, 1 / 2] := fun m => by
    have hd := ex274_core_diag hk hc m
    have hu := hmin m
    rw [hu] at hd
    simp only [ex274Lin] at hd
    simp only [ex274Min] at hu
    have h0 := min_le_left (x (1, m) 0) (x (1, m) 1)
    have h1 := min_le_right (x (1, m) 0) (x (1, m) 1)
    funext l
    fin_cases l
    · simp
      linarith
    · simp
      linarith
  have hsum := ex274_core_sum hk hc
  rw [Finset.sum_congr rfl fun m _ => hmin m, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hlin : ∀ m, ex274Lin (x (0, m)) = 1 := by
    have hz : ∑ m, (ex274Lin (x (0, m)) - 1) = 0 := by
      rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    intro m
    have := (Finset.sum_eq_zero_iff_of_nonneg fun m' _ =>
      sub_nonneg.2 (ex274_core_lin_ge hk hc m')).1 hz m (Finset.mem_univ _)
    linarith
  exact (exercise_274_1_compAlloc hk x).2 ((ex274Form_iff hk x).2 ⟨hc'.1, hlin, hx1⟩)

/-- **Exercise 274.1** (O&R, p. 274), `k ≥ 2`: the core of `kE` is the set of competitive
allocations of `kE` (Proposition 272.1 for one inclusion), i.e. the profiles `Ex274Form`. -/
theorem exercise_274_1_core {k : ℕ} (hk2 : 2 ≤ k) :
    (ex274Economy.replica k (by omega)).core =
      {x | (ex274Economy.replica k (by omega)).IsCompAlloc x} :=
  Set.Subset.antisymm (fun _ hc => exercise_274_1_core_subset hk2 hc)
    fun _ hx => proposition_272_1_alloc _ hx

/-- A sum over a coalition of `1E`. -/
theorem ex274_sum_one {M : Type*} [AddCommMonoid M] (S : Finset (Fin 2 × Fin 1))
    (f : Fin 2 × Fin 1 → M) :
    ∑ j ∈ S, f j = (if (0, 0) ∈ S then f (0, 0) else 0) + (if (1, 0) ∈ S then f (1, 0) else 0) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not S (fun j => j.1 = 0)]
  have h0 : S.filter (fun j => j.1 = 0) = if (0, 0) ∈ S then {(0, 0)} else ∅ := by
    ext ⟨t, m⟩
    obtain rfl : m = 0 := Subsingleton.elim _ _
    split_ifs with h <;> fin_cases t <;> simp [h]
  have h1 : S.filter (fun j => ¬ j.1 = 0) = if (1, 0) ∈ S then {(1, 0)} else ∅ := by
    ext ⟨t, m⟩
    obtain rfl : m = 0 := Subsingleton.elim _ _
    split_ifs with h <;> fin_cases t <;> simp [h]
  rw [h0, h1]
  split_ifs <;> simp

/-- **Exercise 274.1** (O&R, p. 274), `k = 1`: the core of `1E` is
`{((a, a), (1 - a, 1 - a)) : a ∈ [1/2, 1]}`. -/
theorem exercise_274_1_core_one (x : Fin 2 × Fin 1 → Fin 2 → ℝ) :
    x ∈ (ex274Economy.replica 1 one_pos).core ↔
      ∃ a : ℝ, 1 / 2 ≤ a ∧ a ≤ 1 ∧ x (0, 0) = ![a, a] ∧ x (1, 0) = ![1 - a, 1 - a] := by
  constructor
  · intro hc
    have hc' := (ExchangeEconomy.mem_core_iff _ x).1 hc
    have hx := hc'.1.1
    have hd := ex274_core_diag one_pos hc 0
    have hle := ex274_core_min_le one_pos hc 0
    have h0 := ex274_total one_pos hc'.1 0
    have h1 := ex274_total one_pos hc'.1 1
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Nat.cast_one] at h0 h1
    simp only [ex274Lin, ex274Min] at hd hle
    have hm0 := min_le_left (x (1, 0) 0) (x (1, 0) 1)
    have hm1 := min_le_right (x (1, 0) 0) (x (1, 0) 1)
    have he : x (1, 0) 0 = x (1, 0) 1 := by
      rcases min_choice (x (1, 0) 0) (x (1, 0) 1) with h | h <;> rw [h] at hd <;> linarith
    refine ⟨1 - x (1, 0) 0, ?_, ?_, ?_, ?_⟩
    · rw [← he, min_self] at hle
      linarith
    · linarith [hx (1, 0) 0]
    · funext l
      fin_cases l
      · simp
        linarith
      · simp
        linarith
    · funext l
      fin_cases l
      · simp
      · simp
        linarith
  · rintro ⟨a, ha1, ha2, hx0, hx1⟩
    have hal : (ex274Economy.replica 1 one_pos).IsAllocation x := by
      refine ⟨fun j l => ?_, ?_⟩
      · obtain ⟨t, m⟩ := j
        obtain rfl : m = 0 := Subsingleton.elim _ _
        fin_cases t
        · change 0 ≤ x (0, 0) l
          rw [hx0]
          fin_cases l <;> simp <;> linarith
        · change 0 ≤ x (1, 0) l
          rw [hx1]
          fin_cases l <;> simp <;> linarith
      · funext l
        rw [ex274_sum_apply, ex274_sum_apply]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        rw [hx0, hx1]
        fin_cases l <;> simp [ExchangeEconomy.replica, ex274Economy, exchUnitEndow]
    refine (ExchangeEconomy.mem_core_iff _ x).2 ⟨hal, ?_⟩
    rintro S ⟨⟨j, hj⟩, y, hy, hsum, hstr⟩
    rw [ex274_sum_one, ex274_sum_one] at hsum
    have hω0 : (ex274Economy.replica 1 one_pos).ω (0, 0) = ![1, 0] := rfl
    have hω1 : (ex274Economy.replica 1 one_pos).ω (1, 0) = ![0, 1] := rfl
    by_cases h0 : ((0 : Fin 2), (0 : Fin 1)) ∈ S <;> by_cases h1 : ((1 : Fin 2), (0 : Fin 1)) ∈ S
    · simp only [h0, h1, ↓reduceIte, hω0, hω1] at hsum
      have hs0 := (ex274_strict0 one_pos 0 _ _).1 (hstr _ h0)
      have hs1 := (ex274_strict1 one_pos 0 _ _).1 (hstr _ h1)
      rw [hx0] at hs0
      rw [hx1] at hs1
      simp only [ex274Lin, ex274Min, Matrix.cons_val_zero, Matrix.cons_val_one,
        min_self, lt_min_iff] at hs0 hs1
      have e0 := congrFun hsum 0
      have e1 := congrFun hsum 1
      simp at e0 e1
      linarith
    · simp only [h0, h1, ↓reduceIte, hω0, add_zero] at hsum
      have hs0 := (ex274_strict0 one_pos 0 _ _).1 (hstr _ h0)
      rw [hx0, hsum] at hs0
      simp [ex274Lin] at hs0
      linarith
    · simp only [h0, h1, ↓reduceIte, hω1, zero_add] at hsum
      have hs1 := (ex274_strict1 one_pos 0 _ _).1 (hstr _ h1)
      rw [hx1, hsum] at hs1
      simp [ex274Min] at hs1
      linarith
    · obtain ⟨t, m⟩ := j
      obtain rfl : m = 0 := Subsingleton.elim _ _
      fin_cases t
      · exact h0 hj
      · exact h1 hj

/-- **Claim** (O&R, §13.6.2, p. 272): "in a two-good two-agent economy the core may be large".
In `1E` of Exercise 274.1 the set of competitive allocations is a proper subset of the core
(the core is the segment `a ∈ [1/2, 1]`, the competitive allocation is `a = 1/2`). -/
theorem claim_13_6_k :
    {x | (ex274Economy.replica 1 one_pos).IsCompAlloc x} ⊂
      (ex274Economy.replica 1 one_pos).core := by
  refine ⟨fun _ hx => proposition_272_1_alloc _ hx, fun hsub => ?_⟩
  let x : Fin 2 × Fin 1 → Fin 2 → ℝ := fun j => if j.1 = 0 then ![1, 1] else ![0, 0]
  have hx : x ∈ (ex274Economy.replica 1 one_pos).core :=
    (exercise_274_1_core_one x).2 ⟨1, by norm_num, le_rfl, by simp [x], by
      funext l
      simp [x]⟩
  have := congrFun (congrFun ((exercise_274_1_compAlloc_one x).1 (hsub hx)) (1, 0)) 0
  simp [x] at this

/-- **Claim** (O&R, §13.6.2, p. 274) as printed: "in any competitive equilibrium of `kE` all
agents of the same type consume the same bundle". False: in `2E` of Exercise 274.1 the prices
`(1, 1)` with type-1 bundles `(1, 0)`, `(0, 1)` and type-2 bundles `(1/2, 1/2)` form a
competitive equilibrium without equal treatment (agent 1's preferences are not strictly
quasi-concave; the corrected statement is `claim_13_6_p`). -/
theorem claim_13_6_p_printed_false :
    ∃ p x, (ex274Economy.replica 2 two_pos).IsCompEq p x ∧ ¬ EqualTreatment x := by
  let a : Fin 2 → ℝ := ![1, 0]
  let x : Fin 2 × Fin 2 → Fin 2 → ℝ := fun j =>
    if j.1 = 0 then ![a j.2, 1 - a j.2] else ![1 / 2, 1 / 2]
  refine ⟨fun _ => 1, x, (exercise_274_1_compEq two_pos _ x).2 ⟨⟨one_pos, rfl⟩,
    ⟨a, fun m => ?_, ?_, fun m => ⟨by simp [x], by simp [x]⟩⟩⟩, fun h => ?_⟩
  · fin_cases m <;> simp [a]
  · simp [a, Fin.sum_univ_two]
  · have := congrFun (h 0 0 1) 0
    simp [x, a] at this

/-- Instance of `Ex274Form` (and of `exercise_274_1_compAlloc`) for every `k ≥ 1`: every
agent gets `(1/2, 1/2)`. -/
theorem ex274Form_half (k : ℕ) : Ex274Form k fun _ => ![1 / 2, 1 / 2] := by
  refine ⟨fun _ => 1 / 2, fun _ => by norm_num, ?_, fun m => ⟨?_, rfl⟩⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  funext l
  fin_cases l <;> norm_num

end OR.Core

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Existence of competitive equilibrium with endowments on the boundary (O&R, §13.6.1, p. 270)

O&R state (p. 270, citing Arrow and Hahn 1971, Theorem 5, p. 119) that an exchange economy in
which every preference relation is increasing has a competitive equilibrium; endowments need
only satisfy `∑ᵢ ωᵢ ≫ 0`. `ORCore.Exchange` proves this when every `ωᵢ ≫ 0` (`claim_13_6_b`)
and for strictly quasi-concave strongly monotone utilities (`claim_13_6_b_utility`). This
module proves two further cases with only `∑ᵢ ωᵢ ≫ 0`, both from MWG's quasiequilibrium
existence theorem (Proposition 17.BB.2, `proposition_17_BB_2`) for the ownership economy of
`ExchangeEconomy.generalExistenceHyp`:

* `claim_13_6_b_stronglyMonotone`: every `≿ᵢ` strongly monotone (no strict convexity, no
  utility representation). The quasiequilibrium price is `≫ 0` (MWG's small type after
  Proposition 17.BB.1, `smalltype_17_BB_price_pos`); a consumer with positive wealth has the
  cheaper bundle `0` and maximizes his preferences (`proposition_17_BB_1`); a consumer with
  wealth `0` can afford only the bundle `0` at prices `≫ 0`, so maximizes trivially.
* `claim_13_6_b_indecomposable`: each `≿ᵢ` strongly monotone in a nonempty set `Dᵢ` of desired
  goods, and the economy indecomposable in MWG's sense (Exercise 17.BB.2, `exercise_17_BB_2`):
  every quasiequilibrium is then an equilibrium.

Instances: `claim_13_6_b_stronglyMonotone_example` (linear utilities, the second agent owns
nothing, so neither `claim_13_6_b` nor the indecomposable case applies, and linear utilities
are not strictly quasi-concave) and `claim_13_6_b_indecomposable_example` (two agents, each
caring only for the good the other owns: preferences increasing but not strongly monotone,
`exchCrossBox_not_stronglyMonotone`, and no endowment `≫ 0`).

O&R's general statement (increasing preferences only) remains OPEN: it needs Arrow–Hahn's
resource-relatedness argument turning a quasiequilibrium with some zero prices and some
zero-wealth agents into an equilibrium; see the source map.
-/

namespace OR.Core

open MWG.ConsumerChoice MWG.ClassicalDemand MWG.WelfareTheorems MWG.CoreFoundations
open Kreps.PreferenceProperties

variable {ι : Type*} [Fintype ι] {ℓ : ℕ}

/-- From a Walrasian equilibrium (MWG 16.B.3) of the ownership economy of
`generalExistenceHyp` with `p ≠ 0` to an O&R competitive equilibrium. -/
theorem ExchangeEconomy.exists_compEq_of_priv (E : ExchangeEconomy ι ℓ)
    {a : MWG.CompetitiveMarkets.Allocation ι Unit ℓ} {p : Fin ℓ → ℝ}
    (h : (E.toMWG.toPriv fun _ => 1 / (Fintype.card ι : ℝ)).IsWalrasEqm a p) (hp : p ≠ 0) :
    ∃ p x, E.IsCompEq p x := by
  have hW : E.toMWG.IsWalrasEqm a.x p :=
    (isWalrasEqm_iff_toPriv E.toMWG isCRSTechnology_nonposOrthant _ a.x p).2
      ⟨a.y (), (h.1 ()).1, h⟩
  obtain ⟨x, hx⟩ := E.exists_compEq_of_walras hW hp
  exact ⟨p, x, hx⟩

/-- **Claim** (O&R, §13.6.1, p. 270), the case of strongly monotone preferences with only
`∑ᵢ ωᵢ ≫ 0` (some agents may own nothing): an exchange economy in which every `≿ᵢ` is strongly
monotone (hence increasing) has a competitive equilibrium. Proof: MWG's quasiequilibrium
(`proposition_17_BB_2`) has prices `≫ 0` (`smalltype_17_BB_price_pos`); agents with positive
wealth maximize (`proposition_17_BB_1`, cheaper bundle `0`), agents with zero wealth can afford
only `0`. Generalises `claim_13_6_b_utility` (no strict convexity, no utility). -/
theorem claim_13_6_b_stronglyMonotone (E : ExchangeEconomy ι ℓ)
    (hsm : ∀ i, PrefStronglyMonotone (nonnegOrthant ℓ) (E.pref i)) :
    ∃ p x, E.IsCompEq p x := by
  have := E.nonempty
  have hH := E.generalExistenceHyp fun i => exch_prefMonotone_of_stronglyMonotone E.hℓ (hsm i)
  obtain ⟨a, p, hq⟩ := MWG.PositiveEquilibriumTheory.proposition_17_BB_2 hH
  have hp0 : ∀ l, 0 ≤ p l :=
    MWG.PositiveEquilibriumTheory.smalltype_17_BB_price_nonneg (hH.Y_fd ()) (hq.2.1 ())
  have hpos : ∀ l, 0 < p l :=
    MWG.PositiveEquilibriumTheory.smalltype_17_BB_price_pos hq hp0 hH.shares.2
      (xh := fun _ => 0) (yh := fun _ => 0) (fun _ _ => le_refl 0) (fun _ => hH.Y_zero ())
      (fun l => by
        simpa [Finset.sum_apply, CoreEconomy.toPriv, ExchangeEconomy.toMWG] using E.total_pos l)
      (fun _ x hx v hv k => add_nonneg (hx k) (hv k)) hH.X_convex hH.rational hH.cont hsm
  refine E.exists_compEq_of_priv ⟨hq.2.1, fun i => ?_, hq.2.2.2⟩ hq.1
  by_cases hw : 0 < (E.toMWG.toPriv fun _ => 1 / (Fintype.card ι : ℝ)).wealth a p i
  · exact MWG.PositiveEquilibriumTheory.proposition_17_BB_1 hq (hH.X_convex i) (hH.rational i)
      (hH.cont i) ⟨0, fun _ => le_refl 0, by rw [dotProduct_zero]; exact hw⟩
  · push Not at hw
    obtain ⟨hxi, hbud, -⟩ := hq.2.2.1 i
    have hzero : ∀ z ∈ nonnegOrthant ℓ,
        p ⬝ᵥ z ≤ (E.toMWG.toPriv fun _ => 1 / (Fintype.card ι : ℝ)).wealth a p i → z = 0 :=
      fun z hz hzb => funext fun k => by
        have hnn : ∀ l ∈ Finset.univ, 0 ≤ p l * z l := fun l _ => mul_nonneg (hp0 l) (hz l)
        have h1 : ∑ l, p l * z l ≤ 0 := hzb.trans hw
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
          (le_antisymm h1 (Finset.sum_nonneg hnn)) k (Finset.mem_univ k)
        rcases mul_eq_zero.1 hterm with h | h
        · exact absurd h (hpos k).ne'
        · exact h
    refine ⟨⟨hxi, hbud⟩, fun z hz => ?_⟩
    rw [hzero z hz.1 hz.2, hzero _ hxi hbud]
    exact ((E.pref_rational i).1 0 (fun _ => le_refl 0) 0 (fun _ => le_refl 0)).elim id id

/-- **Claim** (O&R, §13.6.1, p. 270), the indecomposable case with only `∑ᵢ ωᵢ ≫ 0`: if each
`≿ᵢ` is strongly monotone in a nonempty set `Dᵢ` of desired goods (so increasing) and the
economy is indecomposable (for every split of the agents into two nonempty groups, someone in
the first desires a good owned by someone in the second; MWG Exercise 17.BB.2), a competitive
equilibrium exists. Proof: MWG's quasiequilibrium (`proposition_17_BB_2`) is an equilibrium by
`exercise_17_BB_2`. -/
theorem claim_13_6_b_indecomposable (E : ExchangeEconomy ι ℓ) (D : ι → Set (Fin ℓ))
    (hD : ∀ i, (D i).Nonempty)
    (hmono : ∀ i, MWG.PositiveEquilibriumTheory.PrefStronglyMonotoneIn (D i) (E.pref i))
    (hind : MWG.PositiveEquilibriumTheory.Indecomposable D E.ω) : ∃ p x, E.IsCompEq p x := by
  have := E.nonempty
  have hH := E.generalExistenceHyp fun i x hx y hy hxy => by
    obtain ⟨l, hl⟩ := hD i
    exact hmono i x hx y hy (fun k _ => (hxy k).le) ⟨l, hl, hxy l⟩
  obtain ⟨a, p, hq⟩ := MWG.PositiveEquilibriumTheory.proposition_17_BB_2 hH
  exact E.exists_compEq_of_priv (MWG.PositiveEquilibriumTheory.exercise_17_BB_2
    (E := E.toMWG.toPriv fun _ => 1 / (Fintype.card ι : ℝ)) (fun _ => rfl) (fun _ => rfl)
    hH.rational hH.cont hmono (fun i k => E.ω_mem i k)
    (fun l => by
      simpa [Finset.sum_apply, CoreEconomy.toPriv, ExchangeEconomy.toMWG] using E.total_pos l)
    hind hq) hq.1

/-! ### Instances -/

/-- The endowments `ω₁ = (1, 1)`, `ω₂ = (0, 0)` (the second agent owns nothing). -/
def exchZeroEndow : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 0]]

/-- The endowments `exchZeroEndow` are bundles in `ℝ²₊`. -/
theorem exchZeroEndow_mem (i : Fin 2) : exchZeroEndow i ∈ nonnegOrthant 2 := fun k => by
  fin_cases i <;> fin_cases k <;> simp [exchZeroEndow]

/-- The total endowment `(1, 1)` is `≫ 0`. -/
theorem exchZeroEndow_total (k : Fin 2) : 0 < ∑ i, exchZeroEndow i k := by
  fin_cases k <;> simp [exchZeroEndow, Fin.sum_univ_two]

/-- Instance of `claim_13_6_b_stronglyMonotone`: the linear economy with `ω₁ = (1, 1)`,
`ω₂ = (0, 0)` has a competitive equilibrium (no endowment hypothesis of `claim_13_6_b`, no
strict quasi-concavity as in `claim_13_6_b_utility`). -/
theorem claim_13_6_b_stronglyMonotone_example :
    ∃ p x, (linearExchange (by norm_num) exchZeroEndow exchZeroEndow_mem
      exchZeroEndow_total).IsCompEq p x :=
  claim_13_6_b_stronglyMonotone _ fun _ => exchLinU_stronglyMonotone

/-- The utility `x_{i.rev}` of agent `i ∈ {0, 1}` of `exchCrossBox`: he cares only for good
`i.rev` (agent `0` for good `1`, agent `1` for good `0`). -/
def exchCrossU (i : Fin 2) (x : Fin 2 → ℝ) : ℝ := x i.rev

/-- The utilities `exchCrossU i` give convex preferences. -/
theorem exchCrossU_prefConvex (i : Fin 2) :
    PrefConvex (nonnegOrthant 2) (utilityPref (exchCrossU i)) := by
  intro x _ y hy z hz a b ha hb hab
  refine ⟨convex_nonnegOrthant 2 hy.1 hz.1 ha hb hab, ?_⟩
  have h1 : x i.rev ≤ y i.rev := hy.2
  have h2 : x i.rev ≤ z i.rev := hz.2
  change x i.rev ≤ (a • y + b • z) i.rev
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hx : a * x i.rev + b * x i.rev = x i.rev := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- The two-agent, two-good economy with `ω₁ = (1, 0)`, `ω₂ = (0, 1)` in which each agent
cares only for the good the other owns (`exchCrossU`). -/
def exchCrossBox : ExchangeEconomy (Fin 2) 2 where
  hℓ := by norm_num
  ω := exchUnitEndow
  ω_mem := exchUnitEndow_mem
  total_pos := exchUnitEndow_total
  pref := fun i => utilityPref (exchCrossU i)
  pref_rational := fun _ => rationalOn_utilityPref _ _
  pref_nondecreasing := fun i _ _ _ _ hxy => (hxy i.rev).le
  pref_cont := fun i => prefContinuous_utilityPref
    (show Continuous (exchCrossU i) from continuous_apply _).continuousOn
  pref_quasiConcave := exchCrossU_prefConvex

/-- The desired goods of `exchCrossBox`: `Dᵢ = {i.rev}`. -/
def exchCrossD (i : Fin 2) : Set (Fin 2) := {i.rev}

/-- In `exchCrossBox` agent `0`'s preferences are not strongly monotone (more of good `0`
leaves him indifferent), so `claim_13_6_b_stronglyMonotone` does not apply. -/
theorem exchCrossBox_not_stronglyMonotone :
    ¬ PrefStronglyMonotone (nonnegOrthant 2) (exchCrossBox.pref 0) := by
  intro h
  have h0 : (0 : Fin 2 → ℝ) ∈ nonnegOrthant 2 := fun _ => le_refl 0
  have h1 : (![1, 0] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := fun k => by
    fin_cases k <;> simp
  have hle : (0 : Fin 2 → ℝ) ≤ ![1, 0] := fun k => by
    fin_cases k <;> simp
  have hne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun he => by
    simpa using congrFun he 0
  refine (h 0 h0 _ h1 hle hne).2 ?_
  change exchCrossU 0 ![1, 0] ≤ exchCrossU 0 0
  simp [exchCrossU]

/-- Instance of `claim_13_6_b_indecomposable`: `exchCrossBox` (no endowment `≫ 0`, preferences
not strongly monotone) has a competitive equilibrium. -/
theorem claim_13_6_b_indecomposable_example : ∃ p x, exchCrossBox.IsCompEq p x := by
  refine claim_13_6_b_indecomposable exchCrossBox exchCrossD (fun i => ⟨i.rev, rfl⟩)
    (fun i x _ y _ _ hlt => ?_) ?_
  · obtain ⟨l, hl, hxy⟩ := hlt
    have hl' : l = i.rev := hl
    subst hl'
    exact ⟨hxy.le, not_le.2 hxy⟩
  · rintro G ⟨i, hi⟩ ⟨k, hk⟩
    have hki : k = i.rev := by
      fin_cases i <;> fin_cases k <;> simp_all
    subst hki
    refine ⟨i, hi, i.rev, hk, i.rev, rfl, ?_⟩
    change 0 < exchUnitEndow i.rev i.rev
    fin_cases i <;> simp [exchUnitEndow]

end OR.Core

set_option linter.style.longLine false
#print axioms OR.Core.TUGame
#print axioms OR.Core.TUGame.mk
#print axioms OR.Core.TUGame.N
#print axioms OR.Core.TUGame.v
#print axioms OR.Core.TUGame.v_empty
#print axioms OR.Core.definition_257_1
#print axioms OR.Core.IsCoalition
#print axioms OR.Core.coalitionSum
#print axioms OR.Core.coalitionSum_eq
#print axioms OR.Core.coalitionSum_empty
#print axioms OR.Core.coalitionSum_union
#print axioms OR.Core.isCoalition_self
#print axioms OR.Core.TUGame.IsCohesive
#print axioms OR.Core.definition_258_1
#print axioms OR.Core.TUGame.IsSuperadditive
#print axioms OR.Core.TUGame.sum_le_of_superadditive
#print axioms OR.Core.claim_13_1_a
#print axioms OR.Core.TUGame.ofWeights
#print axioms OR.Core.TUGame.ofWeights_isSuperadditive
#print axioms OR.Core.TUGame.IsSFeasible
#print axioms OR.Core.TUGame.IsFeasible
#print axioms OR.Core.TUGame.Blocks
#print axioms OR.Core.TUGame.core
#print axioms OR.Core.definition_258_2
#print axioms OR.Core.TUGame.blocks_iff
#print axioms OR.Core.claim_13_2_a
#print axioms OR.Core.TUGame.mem_core_iff
#print axioms OR.Core.claim_13_2_b
#print axioms OR.Core.TUGame.ofWeights_mem_core
#print axioms OR.Core.labelEmb
#print axioms OR.Core.labelEmb_mem
#print axioms OR.Core.map_labelEmb_subset
#print axioms OR.Core.exists_map_labelEmb
#print axioms OR.Core.univ_map_labelEmb
#print axioms OR.Core.TUGame.toMWG
#print axioms OR.Core.TUGame.toMWGPayoff
#print axioms OR.Core.TUGame.core_iff_mem_tuCore
#print axioms OR.Core.TUGame.toMWGPayoff_surjective
#print axioms OR.Core.TUGame.tuCore_toMWG_eq_image
#print axioms OR.Core.CoalitionalGame
#print axioms OR.Core.CoalitionalGame.mk
#print axioms OR.Core.CoalitionalGame.N
#print axioms OR.Core.CoalitionalGame.V
#print axioms OR.Core.CoalitionalGame.pref
#print axioms OR.Core.CoalitionalGame.pref_total
#print axioms OR.Core.CoalitionalGame.pref_trans
#print axioms OR.Core.CoalitionalGame.StrictPref
#print axioms OR.Core.CoalitionalGame.Blocks
#print axioms OR.Core.CoalitionalGame.core
#print axioms OR.Core.definition_268_2
#print axioms OR.Core.definition_268_3
#print axioms OR.Core.TUGame.toNTU
#print axioms OR.Core.TUGame.toNTU_strictPref
#print axioms OR.Core.claim_13_5_a
#print axioms OR.Core.claim_13_5_b
#print axioms OR.Core.TUGame.toNTU_N
#print axioms OR.Core.claim_13_5_c
#print axioms OR.Core.CoalitionalGame.IsRepresentedBy
#print axioms OR.Core.TUGame.toNTU_isRepresentedBy
#print axioms OR.Core.CoalitionalGame.toMWG
#print axioms OR.Core.CoalitionalGame.utilVec
#print axioms OR.Core.CoalitionalGame.core_iff_mem_ntuCore
#print axioms OR.Core.TUGame.worth_le_sum_of_mem_core
#print axioms OR.Core.TUGame.mem_core_congr
#print axioms OR.Core.TUGame.core_eq_tuCore_of_N_univ
#print axioms OR.Core.majority3Game
#print axioms OR.Core.example_259_1_a
#print axioms OR.Core.example_259_1_b
#print axioms OR.Core.treasureGame
#print axioms OR.Core.pair_constraints_sum
#print axioms OR.Core.treasureGame_pair
#print axioms OR.Core.example_259_2_a
#print axioms OR.Core.example_259_2_b
#print axioms OR.Core.prodGame
#print axioms OR.Core.increments_mul_le_of_concave
#print axioms OR.Core.exercise_259_3
#print axioms OR.Core.exercise_259_3_concave
#print axioms OR.Core.indivGame
#print axioms OR.Core.sum_split_buyers_sellers
#print axioms OR.Core.indivGame_core_facts
#print axioms OR.Core.example_260_1
#print axioms OR.Core.indivGame_glove_v
#print axioms OR.Core.example_260_1_glove
#print axioms OR.Core.exercise_260_2
#print axioms OR.Core.majorityGame
#print axioms OR.Core.majorityGame_core_eq_empty
#print axioms OR.Core.example_260_3
#print axioms OR.Core.TUGame.IsConvex
#print axioms OR.Core.TUGame.isConvexGame_of_isConvex
#print axioms OR.Core.exercise_260_4
#print axioms OR.Core.exercise_260_4_nonempty
#print axioms OR.Core.squareGame
#print axioms OR.Core.squareGame_isConvex
#print axioms OR.Core.TUGame.IsSimple
#print axioms OR.Core.TUGame.IsVeto
#print axioms OR.Core.TUGame.core_eq_of_isSimple
#print axioms OR.Core.exercise_261_1_a
#print axioms OR.Core.exercise_261_1_b
#print axioms OR.Core.majority3Game_one_isSimple_noVeto
#print axioms OR.Core.unanimityGame
#print axioms OR.Core.unanimityGame_isSimple_veto
#print axioms OR.Core.TUGame.IsZerosum
#print axioms OR.Core.TUGame.IsAdditive
#print axioms OR.Core.exercise_261_2
#print axioms OR.Core.majority3Game_one_zerosum_not_additive
#print axioms OR.Core.lakePayoff
#print axioms OR.Core.lakePayoff_isGreatest
#print axioms OR.Core.lakeGame
#print axioms OR.Core.exercise_261_3_a
#print axioms OR.Core.lake_sub_mul_nonneg
#print axioms OR.Core.lakeGame_v_N
#print axioms OR.Core.exercise_261_3_b_nonempty
#print axioms OR.Core.exercise_261_3_b_singleton
#print axioms OR.Core.exercise_261_3_b_not_singleton
#print axioms OR.Core.exercise_261_3_b
#print axioms OR.Core.coalitions
#print axioms OR.Core.mem_coalitions
#print axioms OR.Core.charVec
#print axioms OR.Core.sum_filter_mem_eq
#print axioms OR.Core.sum_smul_charVec_apply
#print axioms OR.Core.sum_coalitions_swap
#print axioms OR.Core.IsBalancedCollection
#print axioms OR.Core.isBalancedCollection_iff
#print axioms OR.Core.isBalancedCollection_of_nonneg
#print axioms OR.Core.TUGame.IsBalanced
#print axioms OR.Core.claim_13_3_a
#print axioms OR.Core.claim_13_3_b
#print axioms OR.Core.TUGame.isBalanced_toMWG
#print axioms OR.Core.TUGame.isBalanced_of_toMWG
#print axioms OR.Core.TUGame.isBalanced_iff_toMWG
#print axioms OR.Core.proposition_262_1
#print axioms OR.Core.bondareva_shapley
#print axioms OR.Core.TUGame.balancingCone
#print axioms OR.Core.TUGame.balancingRay
#print axioms OR.Core.balancingDot
#print axioms OR.Core.balancingDot_sum
#print axioms OR.Core.balancingDot_charVec
#print axioms OR.Core.TUGame.charVec_mem_balancingCone
#print axioms OR.Core.claim_13_3_e
#print axioms OR.Core.claim_13_3_e_core
#print axioms OR.Core.claim_13_3_e_separation
#print axioms OR.Core.exercise263Game
#print axioms OR.Core.exercise263Weights
#print axioms OR.Core.exercise263Weights_support
#print axioms OR.Core.exercise_263_2_balanced
#print axioms OR.Core.exercise_263_2_not_balanced
#print axioms OR.Core.exercise_263_2
#print axioms OR.Core.market_mem_orthant_iff
#print axioms OR.Core.TPMarket
#print axioms OR.Core.TPMarket.mk
#print axioms OR.Core.TPMarket.N
#print axioms OR.Core.TPMarket.hℓ
#print axioms OR.Core.TPMarket.ω
#print axioms OR.Core.TPMarket.ω_mem
#print axioms OR.Core.TPMarket.f
#print axioms OR.Core.TPMarket.f_nonneg
#print axioms OR.Core.TPMarket.f_cont
#print axioms OR.Core.TPMarket.f_mono
#print axioms OR.Core.TPMarket.f_concave
#print axioms OR.Core.TPMarket.allocSet
#print axioms OR.Core.TPMarket.IsAllocation
#print axioms OR.Core.TPMarket.output
#print axioms OR.Core.TPMarket.worth
#print axioms OR.Core.TPMarket.worth_eq_of_max
#print axioms OR.Core.TPMarket.worth_empty
#print axioms OR.Core.TPMarket.allocSet_nonempty
#print axioms OR.Core.TPMarket.isCompact_allocSet
#print axioms OR.Core.TPMarket.continuousOn_output
#print axioms OR.Core.claim_13_4_a
#print axioms OR.Core.claim_13_4_a_nonneg
#print axioms OR.Core.TPMarket.game
#print axioms OR.Core.eq_264_1
#print axioms OR.Core.TPMarket.core
#print axioms OR.Core.claim_13_4_a_superadditive
#print axioms OR.Core.TPMarket.game_isCohesive
#print axioms OR.Core.TPMarket.game_isBalanced
#print axioms OR.Core.proposition_264_2
#print axioms OR.Core.minMarket
#print axioms OR.Core.minMarket_worth
#print axioms OR.Core.example265Endow
#print axioms OR.Core.example265Endow_mem
#print axioms OR.Core.example265Market
#print axioms OR.Core.example_265_1_a
#print axioms OR.Core.example_265_1_b
#print axioms OR.Core.TUGame.core_congr
#print axioms OR.Core.example_265_1_c
#print axioms OR.Core.exercise265Endow
#print axioms OR.Core.exercise265Market
#print axioms OR.Core.exercise_265_2_a_worth
#print axioms OR.Core.exercise_265_2_a
#print axioms OR.Core.syndicateBlocks
#print axioms OR.Core.syndicateGame
#print axioms OR.Core.syndicateGame_worth
#print axioms OR.Core.syndicate_sum
#print axioms OR.Core.exercise_265_2_b_core
#print axioms OR.Core.exercise_265_2_b
#print axioms OR.Core.market_dot_sum_sub
#print axioms OR.Core.market_dot_le_dot
#print axioms OR.Core.TPMarket.sum_dot_alloc
#print axioms OR.Core.TPMarket.SolvesAgentProblem
#print axioms OR.Core.TPMarket.IsCompEq
#print axioms OR.Core.TPMarket.compPayoff
#print axioms OR.Core.claim_13_4_g
#print axioms OR.Core.proposition_267_1
#print axioms OR.Core.TPMarket.avgEndow
#print axioms OR.Core.TPMarket.splitOn
#print axioms OR.Core.TPMarket.card_smul_avgEndow
#print axioms OR.Core.TPMarket.avgEndow_mem
#print axioms OR.Core.TPMarket.splitOn_mem
#print axioms OR.Core.TPMarket.sum_dot_sub_avg
#print axioms OR.Core.claim_13_4_c
#print axioms OR.Core.claim_13_4_c_split
#print axioms OR.Core.IsSupergradientAt
#print axioms OR.Core.IsSupergradientAt.nonneg
#print axioms OR.Core.claim_13_4_d
#print axioms OR.Core.claim_13_4_e
#print axioms OR.Core.market_isOpen_posNeg
#print axioms OR.Core.market_not_mem_interior
#print axioms OR.Core.market_clm_apply
#print axioms OR.Core.sepPrice
#print axioms OR.Core.sepPrice_apply
#print axioms OR.Core.market_supporting_hyperplane
#print axioms OR.Core.claim_13_4_d_exists
#print axioms OR.Core.market_sqrt_beats_line
#print axioms OR.Core.claim_13_4_d_no_tangent
#print axioms OR.Core.oneInputMarket
#print axioms OR.Core.oneInputMarket_alloc
#print axioms OR.Core.oneInputMarket_payoff
#print axioms OR.Core.marketSqrt
#print axioms OR.Core.claim_13_4_h_printed_false
#print axioms OR.Core.marketLin
#print axioms OR.Core.claim_13_4_e_printed_false
#print axioms OR.Core.TPMarket.prodSet
#print axioms OR.Core.TPMarket.aggProdSet
#print axioms OR.Core.TPMarket.upperSet267
#print axioms OR.Core.TPMarket.IsSolution267
#print axioms OR.Core.MarketWeaklySeparates
#print axioms OR.Core.TPMarket.topUp
#print axioms OR.Core.TPMarket.topUp_spec
#print axioms OR.Core.TPMarket.solvesAgentProblem_add
#print axioms OR.Core.exercise_267_2_solution_exists
#print axioms OR.Core.TPMarket.convex_aggProdSet
#print axioms OR.Core.exercise_267_2_not_disjoint
#print axioms OR.Core.exercise_267_2_separation
#print axioms OR.Core.exercise_267_2_prices
#print axioms OR.Core.exercise_267_2_ce_of_alloc
#print axioms OR.Core.exercise_267_2
#print axioms OR.Core.marketZero
#print axioms OR.Core.market267Hyperplane
#print axioms OR.Core.market267Hyperplane_apply
#print axioms OR.Core.exercise_267_2_printed_false
#print axioms OR.Core.claim_13_4_h
#print axioms OR.Core.Exercise268Hyp
#print axioms OR.Core.Exercise268Hyp.mk
#print axioms OR.Core.Exercise268Hyp.nonneg
#print axioms OR.Core.Exercise268Hyp.cont
#print axioms OR.Core.Exercise268Hyp.mono
#print axioms OR.Core.Exercise268Hyp.concave
#print axioms OR.Core.Exercise268Hyp.zero_left
#print axioms OR.Core.Exercise268Hyp.one_zero
#print axioms OR.Core.Exercise268Hyp.lim
#print axioms OR.Core.exercise268Hyp_min
#print axioms OR.Core.endow268
#print axioms OR.Core.intAllocSet268
#print axioms OR.Core.market268ToReal
#print axioms OR.Core.intWorth268
#print axioms OR.Core.market268ToReal_eq
#print axioms OR.Core.endow268_zero
#print axioms OR.Core.endow268_one
#print axioms OR.Core.sum_endow268
#print axioms OR.Core.market268_mem_orthant
#print axioms OR.Core.Exercise268Hyp.mono_one
#print axioms OR.Core.intWorth268_eq
#print axioms OR.Core.indivGame268
#print axioms OR.Core.exercise_268_1_a_fhat
#print axioms OR.Core.exercise_268_1_a
#print axioms OR.Core.market268_mul_increment_small
#print axioms OR.Core.exercise_268_1
#print axioms OR.Core.PrefNondecreasing
#print axioms OR.Core.ExchangeEconomy
#print axioms OR.Core.ExchangeEconomy.mk
#print axioms OR.Core.ExchangeEconomy.hℓ
#print axioms OR.Core.ExchangeEconomy.ω
#print axioms OR.Core.ExchangeEconomy.ω_mem
#print axioms OR.Core.ExchangeEconomy.total_pos
#print axioms OR.Core.ExchangeEconomy.pref
#print axioms OR.Core.ExchangeEconomy.pref_rational
#print axioms OR.Core.ExchangeEconomy.pref_nondecreasing
#print axioms OR.Core.ExchangeEconomy.pref_cont
#print axioms OR.Core.ExchangeEconomy.pref_quasiConcave
#print axioms OR.Core.ExchangeEconomy.nonempty
#print axioms OR.Core.ExchangeEconomy.strict_of_pref_of_strict
#print axioms OR.Core.ExchangeEconomy.pref_of_le
#print axioms OR.Core.exch_prefMonotone_of_stronglyMonotone
#print axioms OR.Core.exch_lns_of_prefMonotone
#print axioms OR.Core.ExchangeEconomy.prefStronglyMonotone_of_strictlyConvex
#print axioms OR.Core.ExchangeEconomy.IsAllocation
#print axioms OR.Core.ExchangeEconomy.IsCompEq
#print axioms OR.Core.eq_269_1
#print axioms OR.Core.ExchangeEconomy.IsCompAlloc
#print axioms OR.Core.claim_13_6_e
#print axioms OR.Core.BundleProfile
#print axioms OR.Core.ExchangeEconomy.game
#print axioms OR.Core.ExchangeEconomy.core
#print axioms OR.Core.ExchangeEconomy.Blocks
#print axioms OR.Core.claim_13_6_f
#print axioms OR.Core.ExchangeEconomy.mem_core_iff
#print axioms OR.Core.claim_13_6_g
#print axioms OR.Core.ExchangeEconomy.core_pref_endowment
#print axioms OR.Core.ExchangeEconomy.core_not_dominated
#print axioms OR.Core.claim_13_6_h
#print axioms OR.Core.proposition_272_1
#print axioms OR.Core.proposition_272_1_alloc
#print axioms OR.Core.claim_13_6_j
#print axioms OR.Core.ExchangeEconomy.toMWG
#print axioms OR.Core.ExchangeEconomy.isFeasible_toMWG
#print axioms OR.Core.ExchangeEconomy.core_subset_toMWG_core
#print axioms OR.Core.ExchangeEconomy.isCompEq_toMWG
#print axioms OR.Core.ExchangeEconomy.walras_price_nonneg
#print axioms OR.Core.ExchangeEconomy.walras_price_ne_zero
#print axioms OR.Core.ExchangeEconomy.walras_price_pos
#print axioms OR.Core.ExchangeEconomy.walras_isAllocation
#print axioms OR.Core.ExchangeEconomy.isCompEq_iff_toMWG
#print axioms OR.Core.ExchangeEconomy.isCompAlloc_iff_toMWG
#print axioms OR.Core.ExchangeEconomy.core_eq_toMWG_core
#print axioms OR.Core.ExchangeEconomy.toMWG_standing
#print axioms OR.Core.ExchangeEconomy.replica
#print axioms OR.Core.ExchangeEconomy.replica_toMWG
#print axioms OR.Core.ExchangeEconomy.exists_compEq_of_walras
#print axioms OR.Core.ExchangeEconomy.generalExistenceHyp
#print axioms OR.Core.claim_13_6_b
#print axioms OR.Core.claim_13_6_b_utility
#print axioms OR.Core.exchLinU
#print axioms OR.Core.exchLinU_stronglyMonotone
#print axioms OR.Core.exchLinU_prefConvex
#print axioms OR.Core.linearExchange
#print axioms OR.Core.linearExchange_stronglyMonotone
#print axioms OR.Core.exch_sqrtU_strictlyConvex
#print axioms OR.Core.exch_sqrtU_stronglyMonotone
#print axioms OR.Core.sqrtExchange
#print axioms OR.Core.sqrtExchange_standing
#print axioms OR.Core.exchUnitEndow
#print axioms OR.Core.exchUnitEndow_mem
#print axioms OR.Core.exchUnitEndow_total
#print axioms OR.Core.exchLinearBox
#print axioms OR.Core.exchSwapAlloc
#print axioms OR.Core.exchSwapAlloc_injective
#print axioms OR.Core.exchLinearBox_compEq
#print axioms OR.Core.claim_13_6_d
#print axioms OR.Core.claim_13_6_b_example
#print axioms OR.Core.claim_13_6_b_utility_example
#print axioms OR.Core.exchLinearBox_core_eq
#print axioms OR.Core.ExchangeEconomy.replica_stronglyMonotone
#print axioms OR.Core.ExchangeEconomy.replica_core_eq_mwg
#print axioms OR.Core.lemma_272_2
#print axioms OR.Core.lemma_272_2_types
#print axioms OR.Core.repTypeAvg
#print axioms OR.Core.sum_typeAlloc
#print axioms OR.Core.claim_13_6_m_sum
#print axioms OR.Core.claim_13_6_m_worst
#print axioms OR.Core.claim_13_6_m_strict
#print axioms OR.Core.ExchangeEconomy.isAllocation_typeAlloc_iff
#print axioms OR.Core.ExchangeEconomy.mem_core_of_typeAlloc
#print axioms OR.Core.ExchangeEconomy.typeAlloc_core_mono
#print axioms OR.Core.claim_13_6_n
#print axioms OR.Core.ExchangeEconomy.mem_CN_iff
#print axioms OR.Core.proposition_273_1
#print axioms OR.Core.claim_13_6_q
#print axioms OR.Core.proposition_273_1_iff
#print axioms OR.Core.claim_13_6_o_pos
#print axioms OR.Core.claim_13_6_o_eps
#print axioms OR.Core.claim_13_6_o_alloc
#print axioms OR.Core.claim_13_6_o_theta
#print axioms OR.Core.claim_13_6_p
#print axioms OR.Core.claim_13_6_p_assoc
#print axioms OR.Core.repOnesEndow
#print axioms OR.Core.repSqrtEconomy
#print axioms OR.Core.repSqrtEconomy_hyp
#print axioms OR.Core.repSqrtEconomy_noTrade_compAlloc
#print axioms OR.Core.ex274Lin
#print axioms OR.Core.ex274Min
#print axioms OR.Core.ex274U
#print axioms OR.Core.ex274_prefConvex
#print axioms OR.Core.ex274U_concave
#print axioms OR.Core.ex274U_continuous
#print axioms OR.Core.ex274U_mono
#print axioms OR.Core.ex274Economy
#print axioms OR.Core.ex274_not_strictlyConvex
#print axioms OR.Core.ex274Emb
#print axioms OR.Core.ex274_sum_apply
#print axioms OR.Core.ex274_sum_coalition
#print axioms OR.Core.ex274_total
#print axioms OR.Core.ex274_total_lin
#print axioms OR.Core.ex274_strict0
#print axioms OR.Core.ex274_strict1
#print axioms OR.Core.Ex274Form
#print axioms OR.Core.ex274Form_iff
#print axioms OR.Core.ex274_opt0
#print axioms OR.Core.ex274_opt1
#print axioms OR.Core.ex274_compEq_imp
#print axioms OR.Core.exercise_274_1_compEq
#print axioms OR.Core.exercise_274_1_compAlloc
#print axioms OR.Core.exercise_274_1_compAlloc_one
#print axioms OR.Core.ex274_blocks
#print axioms OR.Core.ex274_core_lin_ge
#print axioms OR.Core.ex274_core_diag
#print axioms OR.Core.ex274_core_sum
#print axioms OR.Core.ex274_core_min_le
#print axioms OR.Core.ex274_core_pair
#print axioms OR.Core.ex274_core_min_eq
#print axioms OR.Core.exercise_274_1_core_subset
#print axioms OR.Core.exercise_274_1_core
#print axioms OR.Core.ex274_sum_one
#print axioms OR.Core.exercise_274_1_core_one
#print axioms OR.Core.claim_13_6_k
#print axioms OR.Core.claim_13_6_p_printed_false
#print axioms OR.Core.ex274Form_half
#print axioms OR.Core.ExchangeEconomy.exists_compEq_of_priv
#print axioms OR.Core.claim_13_6_b_stronglyMonotone
#print axioms OR.Core.claim_13_6_b_indecomposable
#print axioms OR.Core.exchZeroEndow
#print axioms OR.Core.exchZeroEndow_mem
#print axioms OR.Core.exchZeroEndow_total
#print axioms OR.Core.claim_13_6_b_stronglyMonotone_example
#print axioms OR.Core.exchCrossU
#print axioms OR.Core.exchCrossU_prefConvex
#print axioms OR.Core.exchCrossBox
#print axioms OR.Core.exchCrossD
#print axioms OR.Core.exchCrossBox_not_stronglyMonotone
#print axioms OR.Core.claim_13_6_b_indecomposable_example
