import ORImperfectInformation.Nash
import MWGDynamicGames.Sequential
import ORImperfectInformation.EquivalenceExamples
import ORMixedCorrelatedEvolutionary.FiniteExamples
import ORRationalizability.WeakDominance
import MWGSimultaneousMoveGames.TwoPlayerConverse
import MWGSimultaneousMoveGames.ExercisesCF
import TIOGameTheoryManual.ExistenceRefinements
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.GDelta.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Assessments, sequential rationality, consistency (O&R §12.1-§12.2, pp. 219-225)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.1 (Strategies and Beliefs,
pp. 219-222) and the general part of §12.2 (Sequential Equilibrium, pp. 222-225). The games are
the finite extensive games with imperfect information of project 10
(`OR.ImperfectInformation.ImperfectGameForm`; `hfin` says that `H` is finite, `A` is a finite
type and `h0` says that the empty history is nonterminal); `T = F.toMWG hfin h0 u` is the MWG
tree of the game (project 10's bridge: nodes are reversed histories, information sets are the
information sets of the players and singletons at histories of chance, payoffs `u`).
Preferences over lotteries are represented by the expected payoffs of `u` (Definition 200.1,
as in project 10).

## Definitions

* **Definition 222.1.** A belief system `μ` assigns to every information set `S` of every
  player a probability `μ j S` on the histories of `S` (`IsBeliefs`); an assessment is a
  profile of behavioral strategies with a belief system (`IsAssessment`). `toMWGBelief` reads
  `μ` as MWG's nodewise beliefs (`μ(I)(h)` at the node `h.reverse`, `1` at the nodes of
  chance) and `fromMWGBelief` goes back; `definition_222_1`: an assessment is exactly a MWG
  behaviour profile with a MWG system of beliefs (`IsBehaviorProfile`, `IsBeliefSystem`).
* **The conditional outcome** `O(β, μ | I)` (p. 223) is `condOutcome`: at a terminal `z`, the
  sum over the histories `h ∈ I` that are initial segments of `z` of `μ(I)(h)` times the
  probability `pathProb β h z` of the moves from `h` to `z` (the product of `β_{P(h')}(h')(a)`
  and of `f_c(a | h')` along the way; `pathProb_append_movesAt`, `pathProb_append_chance`).
  With perfect recall at most one term is nonzero (`claim_12_2_e`), so this is the book's
  formula (`condOutcome_of_prefix`, `condOutcome_of_no_prefix`). `condExpPayoff` is the
  expected payoff, equal to MWG's `condPayoff` (`condExpPayoff_eq_condPayoff`).
* **Definition 224.1.** `IsSeqRational`; `definition_224_1`: it is MWG's `SeqRational` on `T`.
* **Claim 12.2.i.** `IsCompletelyMixed`, equivalent to MWG's `IsTotallyMixedB` (`claim_12_2_i`).
* **Definition 224.2.** `bayesBeliefs β` (Bayes' rule; `0/0 = 0` as in MWG) and
  `IsConsistentAssessment`: completely mixed `βⁿ → β` whose Bayes beliefs converge to `μ`
  at every history of every information set. `ChanceFullSupport` (chance gives every action
  positive probability; `chanceFullSupport_iff`, MWG's `NatureFullSupport`).
  `definition_224_2`: under `ChanceFullSupport` the notion is MWG's `IsConsistent`; without it
  the MWG notion still implies O&R's (`isConsistentAssessment_of_toMWG`).
* **Definition 225.1.** `IsSeqEquilibrium`; `definition_225_1`: under `ChanceFullSupport` it
  is MWG's `IsSequentialEq`.

## Results

* `claim_12_1_i`: in a game with perfect information (singleton information sets,
  `ofChance B`) the only belief system puts probability one on the unique history of each
  information set, so assessments are behavioral profiles.
* `claim_12_2_c` (`O(β, μ | I)` is a probability distribution on `Z`), `claim_12_2_d`
  (`O(β, μ | {∅}) = O(β)`), `claim_12_2_e` (at most one initial segment of a terminal history
  in an information set; only no absent-mindedness is needed, `claim_12_2_e_of_noAbsentMinded`),
  `claim_12_2_f` (the histories of players along a path lie in different information sets).
* `claim_12_2_k`: every finite game with perfect recall and `ChanceFullSupport` has a
  sequential equilibrium (MWG `exists_isSequentialEq` through the bridge).
* `claim_12_2_l`: with perfect recall the strategy profile of a sequential equilibrium is a
  Nash equilibrium (`IsBehavNE` of project 10; no full-support hypothesis needed). Through
  `isBehavNE_iff_isNashB` (project 10's `IsBehavNE` is MWG's `IsNashB` on `T`) and MWG's
  `isNashB_of_isWeakPBE`.

## Departures

* Finite games with expected-payoff preferences (O&R state Definition 224.1 for arbitrary
  games; project 10's convention for lotteries).
* Bayes' rule with `0/0 = 0`; consistency and the existence of a sequential equilibrium need
  chance moves with full support (Definition 200.1 allows `f_c(a | h) = 0`), stated as the
  explicit hypothesis `ChanceFullSupport` (see docs/corrections.md).
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation Function Filter Topology

variable {N A : Type*}

/-! ### Information sets as finite sets of histories -/

/-- The members of an information set of `j` are histories of `j`. -/
theorem movesAt_of_mem {F : ImperfectGameForm N A} {j : N} (S : F.InfoSet j) {h : List A}
    (hh : h ∈ S.1) : MovesAt F.base j h := by
  obtain ⟨_, g, hg, rfl⟩ := S
  exact F.info_movesAt j g hg h hh

/-- The information set of a member of `S` is `S`. -/
theorem infoOf_eq_of_mem {F : ImperfectGameForm N A} {j : N} (S : F.InfoSet j) {h : List A}
    (hh : h ∈ S.1) : F.infoOf (movesAt_of_mem S hh) = S := by
  obtain ⟨_, g, hg, rfl⟩ := S
  exact Subtype.ext (F.info_eq j g hg h hh)

/-- An information set as the information set of one of its members. -/
theorem exists_eq_infoOf {F : ImperfectGameForm N A} {j : N} (S : F.InfoSet j) :
    ∃ g, ∃ hg : MovesAt F.base j g, S = F.infoOf hg := by
  obtain ⟨_, g, hg, rfl⟩ := S
  exact ⟨g, hg, rfl⟩

open Classical in
/-- The histories of a set `S`, as a finite set (`H` is finite). -/
noncomputable def infoFinset (F : ImperfectGameForm N A) (hfin : F.base.form.H.Finite)
    (S : Set (List A)) : Finset (List A) :=
  hfin.toFinset.filter (· ∈ S)

theorem mem_infoFinset {F : ImperfectGameForm N A} {hfin : F.base.form.H.Finite} {j : N}
    (S : F.InfoSet j) {h : List A} : h ∈ infoFinset F hfin S.1 ↔ h ∈ S.1 := by
  classical
  simp only [infoFinset, Finset.mem_filter, Set.Finite.mem_toFinset, and_iff_right_iff_imp]
  exact fun hh => (movesAt_of_mem S hh).mem

/-! ### Definition 222.1: belief systems and assessments -/

/-- **Definition 222.1** (O&R, p. 222), belief system. `μ j S` is a probability measure on the
histories of the information set `S` of player `j`: nonnegative on `S`, summing to one over
`S` (the values of `μ j S` off `S` play no role). -/
def IsBeliefs (F : ImperfectGameForm N A) (hfin : F.base.form.H.Finite)
    (μ : (j : N) → F.InfoSet j → List A → ℝ) : Prop :=
  ∀ j (S : F.InfoSet j), (∀ h ∈ S.1, 0 ≤ μ j S h) ∧ ∑ h ∈ infoFinset F hfin S.1, μ j S h = 1

/-- **Definition 222.1** (O&R, p. 222). An *assessment* `(β, μ)`: a profile `β` of behavioral
strategies (Definition 212.1) and a belief system `μ`. -/
def IsAssessment [Fintype A] (F : ImperfectGameForm N A) (hfin : F.base.form.H.Finite)
    (β : (j : N) → F.InfoSet j → A → ℝ) (μ : (j : N) → F.InfoSet j → List A → ℝ) : Prop :=
  (∀ j, F.IsBehavioral j (β j)) ∧ IsBeliefs F hfin μ

variable (F : ImperfectGameForm N A) (hfin : F.base.form.H.Finite)

open Classical in
/-- A belief system as MWG's nodewise beliefs on the tree of `F`: `μ(I)(h)` at the node
`h.reverse` of a history `h` of a player, `1` elsewhere (in particular at the nodes of chance,
whose MWG information sets are singletons). -/
noncomputable def toMWGBelief (μ : (j : N) → F.InfoSet j → List A → ℝ) (x : List A) : ℝ :=
  if hx : ∃ j, MovesAt F.base j x.reverse then μ hx.choose (F.infoOf hx.choose_spec) x.reverse
  else 1

/-- MWG nodewise beliefs read on O&R's information sets. -/
noncomputable def fromMWGBelief (ν : List A → ℝ) : (j : N) → F.InfoSet j → List A → ℝ :=
  fun _ _ h => ν h.reverse

theorem toMWGBelief_of_movesAt (μ : (j : N) → F.InfoSet j → List A → ℝ) {j : N} {h : List A}
    (hm : MovesAt F.base j h) : toMWGBelief F μ h.reverse = μ j (F.infoOf hm) h := by
  have hx : ∃ j, MovesAt F.base j h.reverse.reverse := ⟨j, by rwa [List.reverse_reverse]⟩
  have key : ∀ (j' : N) (hj' : MovesAt F.base j' h.reverse.reverse),
      μ j' (F.infoOf hj') h.reverse.reverse = μ j (F.infoOf hm) h := by
    intro j'
    rw [List.reverse_reverse]
    intro hj'
    obtain rfl := hj'.unique hm
    rfl
  unfold toMWGBelief
  simp only [hx, ↓reduceDIte]
  exact key _ _

theorem toMWGBelief_of_mem (μ : (j : N) → F.InfoSet j → List A → ℝ) {j : N} (S : F.InfoSet j)
    {h : List A} (hh : h ∈ S.1) : toMWGBelief F μ h.reverse = μ j S h := by
  rw [toMWGBelief_of_movesAt F μ (movesAt_of_mem S hh), infoOf_eq_of_mem S hh]

theorem toMWGBelief_of_chance (μ : (j : N) → F.InfoSet j → List A → ℝ) {h : List A}
    (hc : F.base.IsChanceHistory h) : toMWGBelief F μ h.reverse = 1 := by
  have hx : ¬ ∃ j, MovesAt F.base j h.reverse.reverse := by
    rw [List.reverse_reverse]
    exact fun ⟨_, hm⟩ => hm.not_chance hc
  unfold toMWGBelief
  simp only [hx, ↓reduceDIte]

variable [DecidableEq A] [Fintype A] (h0 : F.base.form.IsNonterminal [])
  (u : N → F.base.form.Terminal → ℝ)

/-! ### Information sets of the MWG tree -/

/-- The MWG information set of the node of a history `g` of player `j` consists of the nodes of
the histories in `Iⱼ(g)`. -/
theorem mem_toMWG_infoSet_of_movesAt {j : N} {g : List A} (hg : MovesAt F.base j g)
    {x : List A} :
    x ∈ (F.toMWG hfin h0 u).infoSet ((F.toMWG hfin h0 u).info g.reverse) ↔
      x.reverse ∈ F.info g := by
  rw [MWG.DynamicGames.mem_infoSet, F.toMWG_isDecision_iff hfin h0 u]
  constructor
  · rintro ⟨hn, he⟩
    have hn' : F.base.form.IsNonterminal x.reverse.reverse.reverse := by
      rwa [List.reverse_reverse]
    have he' : (F.toMWG hfin h0 u).info x.reverse.reverse =
        (F.toMWG hfin h0 u).info g.reverse := by rwa [List.reverse_reverse]
    rw [F.toMWG_info_eq_iff hfin h0 u hn hg.1, F.cell_of_movesAt hg] at he'
    rw [← he']
    exact F.mem_cell hn
  · intro hx
    have hm := F.info_movesAt j g hg _ hx
    refine ⟨hm.1, ?_⟩
    have e : (F.toMWG hfin h0 u).info x.reverse.reverse = (F.toMWG hfin h0 u).info g.reverse := by
      rw [F.toMWG_info_eq_iff hfin h0 u hm.1 hg.1, F.cell_of_movesAt hm, F.cell_of_movesAt hg,
        F.info_eq j g hg _ hx]
    rwa [List.reverse_reverse] at e

/-- The MWG information set of the node of a history of chance is that node alone. -/
theorem mem_toMWG_infoSet_of_chance {g : List A} (hc : F.base.IsChanceHistory g) {x : List A} :
    x ∈ (F.toMWG hfin h0 u).infoSet ((F.toMWG hfin h0 u).info g.reverse) ↔ x = g.reverse := by
  rw [MWG.DynamicGames.mem_infoSet, F.toMWG_isDecision_iff hfin h0 u]
  constructor
  · rintro ⟨hn, he⟩
    have he' : (F.toMWG hfin h0 u).info x.reverse.reverse =
        (F.toMWG hfin h0 u).info g.reverse := by rwa [List.reverse_reverse]
    rw [F.toMWG_info_eq_iff hfin h0 u hn hc.1, F.cell_of_chance hc] at he'
    have hx : x.reverse ∈ ({g} : Set (List A)) := by
      rw [← he']
      exact F.mem_cell hn
    rw [← Set.mem_singleton_iff.mp hx, List.reverse_reverse]
  · rintro rfl
    rw [List.reverse_reverse]
    exact ⟨hc.1, rfl⟩

/-- The MWG information set of `S` consists of the nodes of the histories of `S`. -/
theorem mem_toMWG_infoSet {j : N} (S : F.InfoSet j) {x : List A} :
    x ∈ (F.toMWG hfin h0 u).infoSet (F.toMWGInfoSet hfin h0 u j S).1 ↔ x.reverse ∈ S.1 := by
  obtain ⟨g, hg, rfl⟩ := exists_eq_infoOf S
  rw [F.toMWGInfoSet_infoOf hfin h0 u hg, mem_toMWG_infoSet_of_movesAt F hfin h0 u hg]
  rfl

/-- Sums over the MWG information set of `S` are sums over the histories of `S`. -/
theorem sum_toMWG_infoSet {j : N} (S : F.InfoSet j) (f : List A → ℝ) :
    ∑ x ∈ (F.toMWG hfin h0 u).infoSet (F.toMWGInfoSet hfin h0 u j S).1, f x =
      ∑ h ∈ infoFinset F hfin S.1, f h.reverse := by
  refine (Finset.sum_nbij' List.reverse List.reverse (fun h hh => ?_) (fun x hx => ?_)
    (fun h _ => List.reverse_reverse h) (fun x _ => List.reverse_reverse x)
    fun _ _ => rfl).symm
  · rw [mem_toMWG_infoSet, List.reverse_reverse]
    exact (mem_infoFinset S).mp hh
  · rw [mem_infoFinset]
    exact (mem_toMWG_infoSet F hfin h0 u S).mp hx

/-- The MWG information set of the node of a history of chance is a singleton. -/
theorem toMWG_infoSet_of_chance {g : List A} (hc : F.base.IsChanceHistory g) :
    (F.toMWG hfin h0 u).infoSet ((F.toMWG hfin h0 u).info g.reverse) = {g.reverse} := by
  ext x
  rw [Finset.mem_singleton]
  exact mem_toMWG_infoSet_of_chance F hfin h0 u hc

/-- Every information set of the MWG tree is that of the node of a nonterminal history. -/
theorem exists_info_eq (k : F.BridgeLabel hfin) :
    ∃ g, F.base.form.IsNonterminal g ∧ (F.toMWG hfin h0 u).info g.reverse = k := by
  obtain ⟨x, hx, hb, rfl⟩ := (F.toMWG hfin h0 u).info_surj k
  exact ⟨x.reverse, (F.toMWG_isDecision_iff hfin h0 u).mp ⟨hx, hb⟩, by rw [List.reverse_reverse]⟩

/-! ### Definition 222.1 through the bridge -/

/-- **Definition 222.1** (O&R, p. 222) and MWG's Definition 9.C.1 agree: `μ` is a belief system
iff its nodewise reading is a MWG system of beliefs on the tree of `F`. -/
theorem isBeliefs_iff (μ : (j : N) → F.InfoSet j → List A → ℝ) :
    IsBeliefs F hfin μ ↔
      MWG.DynamicGames.IsBeliefSystem (F.toMWG hfin h0 u) (toMWGBelief F μ) := by
  classical
  constructor
  · intro hμ
    refine ⟨fun x hx => ?_, fun k => ?_⟩
    · obtain ⟨g, rfl⟩ : ∃ g, x = g.reverse := ⟨x.reverse, (List.reverse_reverse x).symm⟩
      have hn := (F.toMWG_isDecision_reverse hfin h0 u).mp hx
      rcases F.nonterminal_cases hn with ⟨j, hm⟩ | hc
      · rw [toMWGBelief_of_movesAt F μ hm]
        obtain ⟨hnn, hs⟩ := hμ j (F.infoOf hm)
        have hg : g ∈ (F.infoOf hm).1 := F.mem_info j g hm
        refine ⟨hnn g hg, ?_⟩
        rw [← hs]
        exact Finset.single_le_sum (f := fun h => μ j (F.infoOf hm) h)
          (fun h hh => hnn h ((mem_infoFinset _).mp hh)) ((mem_infoFinset _).mpr hg)
      · rw [toMWGBelief_of_chance F μ hc]
        norm_num
    · obtain ⟨g, hn, rfl⟩ := exists_info_eq F hfin h0 u k
      rcases F.nonterminal_cases hn with ⟨j, hm⟩ | hc
      · rw [← F.toMWGInfoSet_infoOf hfin h0 u hm, sum_toMWG_infoSet, ← (hμ j (F.infoOf hm)).2]
        exact Finset.sum_congr rfl fun h hh =>
          toMWGBelief_of_mem F μ _ ((mem_infoFinset _).mp hh)
      · rw [toMWG_infoSet_of_chance F hfin h0 u hc, Finset.sum_singleton,
          toMWGBelief_of_chance F μ hc]
  · rintro ⟨h1, h2⟩ j S
    refine ⟨fun h hh => ?_, ?_⟩
    · rw [← toMWGBelief_of_mem F μ S hh]
      exact (h1 _ ((F.toMWG_isDecision_reverse hfin h0 u).mpr (movesAt_of_mem S hh).1)).1
    · rw [← h2 (F.toMWGInfoSet hfin h0 u j S).1, sum_toMWG_infoSet]
      exact Finset.sum_congr rfl fun h hh =>
        (toMWGBelief_of_mem F μ S ((mem_infoFinset _).mp hh)).symm

/-- **Definition 222.1** (O&R, p. 222) through the bridge: `(β, μ)` is an assessment iff the
translated profile is a MWG behaviour profile (Definition 7.E.2) and the nodewise beliefs are a
MWG system of beliefs (Definition 9.C.1). -/
theorem definition_222_1 (β : (j : N) → F.InfoSet j → A → ℝ)
    (μ : (j : N) → F.InfoSet j → List A → ℝ) :
    IsAssessment F hfin β μ ↔
      MWG.DynamicGames.IsBehaviorProfile (F.toMWG hfin h0 u)
          (fun j => F.toMWGBeh hfin h0 u (β j)) ∧
        MWG.DynamicGames.IsBeliefSystem (F.toMWG hfin h0 u) (toMWGBelief F μ) := by
  classical
  exact and_congr (forall_congr' fun j => F.isBehavioral_iff_toMWGBeh hfin h0 u (β j))
    (isBeliefs_iff F hfin h0 u μ)

/-- A MWG system of beliefs read on O&R's information sets is a belief system. -/
theorem isBeliefs_fromMWGBelief {ν : List A → ℝ}
    (hν : MWG.DynamicGames.IsBeliefSystem (F.toMWG hfin h0 u) ν) :
    IsBeliefs F hfin (fromMWGBelief F ν) := by
  classical
  intro j S
  refine ⟨fun h hh => (hν.1 _ ((F.toMWG_isDecision_reverse hfin h0 u).mpr
    (movesAt_of_mem S hh).1)).1, ?_⟩
  rw [← hν.2 (F.toMWGInfoSet hfin h0 u j S).1, sum_toMWG_infoSet]
  rfl

/-- Reading MWG beliefs on information sets and back recovers them at every decision node. -/
theorem toMWGBelief_fromMWGBelief {ν : List A → ℝ}
    (hν : MWG.DynamicGames.IsBeliefSystem (F.toMWG hfin h0 u) ν) {x : List A}
    (hx : (F.toMWG hfin h0 u).IsDecision x) : toMWGBelief F (fromMWGBelief F ν) x = ν x := by
  classical
  obtain ⟨g, rfl⟩ : ∃ g, x = g.reverse := ⟨x.reverse, (List.reverse_reverse x).symm⟩
  have hn := (F.toMWG_isDecision_reverse hfin h0 u).mp hx
  rcases F.nonterminal_cases hn with ⟨j, hm⟩ | hc
  · rw [toMWGBelief_of_movesAt F _ hm]
    rfl
  · rw [toMWGBelief_of_chance F _ hc]
    have := hν.2 ((F.toMWG hfin h0 u).info g.reverse)
    rw [toMWG_infoSet_of_chance F hfin h0 u hc, Finset.sum_singleton] at this
    exact this.symm

/-! ### The outcome `O(β, μ | I)` conditional on an information set (p. 223) -/

/-- The probability of the moves from the history `h` to the history `z` under the profile `β`
(chance moving by `f_c`): the product of `β_{P(h')}(h')(a)` and `f_c(a | h')` over the moves
`(h', a)` from `h` to `z` (MWG's `reachFrom` on the reversed histories). -/
noncomputable def pathProb (β : (j : N) → F.InfoSet j → A → ℝ) (h z : List A) : ℝ :=
  MWG.DynamicGames.reachFrom (F.toMWG hfin h0 u)
    ((F.toMWG hfin h0 u).assemble fun j => F.toMWGBeh hfin h0 u (β j)) h.reverse z.reverse

theorem pathProb_self (β : (j : N) → F.InfoSet j → A → ℝ) (h : List A) :
    pathProb F hfin h0 u β h h = 1 :=
  MWG.DynamicGames.reachFrom_self _ _ _

/-- One more move of a player: the factor `βⱼ(p)(a)`. -/
theorem pathProb_append_movesAt (β : (j : N) → F.InfoSet j → A → ℝ) {h p : List A}
    (hp : h <+: p) {j : N} (hm : MovesAt F.base j p) (a : A) :
    pathProb F hfin h0 u β h (p ++ [a]) = pathProb F hfin h0 u β h p * F.behavAt (β j) hm a := by
  have hk := F.toMWG_player_info_of_movesAt hfin h0 u hm
  rw [pathProb, pathProb, reverse_append_singleton,
    MWG.DynamicGames.reachFrom_cons _ _ (List.reverse_suffix.mpr hp),
    MWG.NoncooperativeGames.ExtensiveForm.assemble_of_some _ _ hk, F.toMWGBeh_of hfin h0 u _ hk,
    F.toMWGInfoSet_symm_info hfin h0 u hm]
  rfl

/-- One more move of chance: the factor `f_c(a | p)`. -/
theorem pathProb_append_chance (β : (j : N) → F.InfoSet j → A → ℝ) {h p : List A}
    (hp : h <+: p) (hc : F.base.IsChanceHistory p) (a : A) :
    pathProb F hfin h0 u β h (p ++ [a]) =
      pathProb F hfin h0 u β h p * (F.base.chance p hc a).toReal := by
  have hk := F.toMWG_player_info_of_chance hfin h0 u hc
  rw [pathProb, pathProb, reverse_append_singleton,
    MWG.DynamicGames.reachFrom_cons _ _ (List.reverse_suffix.mpr hp),
    MWG.NoncooperativeGames.ExtensiveForm.assemble_of_none _ _ hk,
    F.toMWG_natureProb hfin h0 u hc]

open Classical in
/-- **The outcome `O(β, μ | I)`** (O&R, p. 223): the probability of the terminal history `z`
conditional on the information set `S` being reached, when the history in `S` is drawn from
`μ(S)` and play then follows `β`: the sum over the histories `h ∈ S` that are initial segments
of `z` of `μ(S)(h)` times the probability of the moves from `h` to `z`. With perfect recall at
most one `h` contributes (`claim_12_2_e`), giving the book's formula. -/
noncomputable def condOutcome (β : (j : N) → F.InfoSet j → A → ℝ)
    (μ : (j : N) → F.InfoSet j → List A → ℝ) {i : N} (S : F.InfoSet i) (z : List A) : ℝ :=
  ∑ h ∈ infoFinset F hfin S.1, if h <+: z then μ i S h * pathProb F hfin h0 u β h z else 0

omit [DecidableEq A] [Fintype A] in
/-- **Claim** (O&R, §12.2, p. 223), without absent-mindedness: a terminal history has at most
one initial segment in any information set. -/
theorem claim_12_2_e_of_noAbsentMinded (hNA : F.NoAbsentMindedness) {i : N} (S : F.InfoSet i)
    {z h h' : List A} (hh : h ∈ S.1) (hh' : h' ∈ S.1) (hz : h <+: z) (hz' : h' <+: z) :
    h = h' := by
  obtain ⟨g, hg, rfl⟩ := exists_eq_infoOf S
  have key : ∀ p q, p ∈ F.info g → q ∈ F.info g → p <+: q → p = q := fun p q hp hq hpq => by
    refine hNA i p (F.info_movesAt i g hg p hp) q ?_ hpq
    rw [F.info_eq i g hg p hp]
    exact hq
  rcases le_total h.length h'.length with hl | hl
  · exact key h h' hh hh' (List.prefix_of_prefix_length_le hz hz' hl)
  · exact (key h' h hh' hh (List.prefix_of_prefix_length_le hz' hz hl)).symm

omit [DecidableEq A] [Fintype A] in
/-- **Claim** (O&R, §12.2, p. 223). With perfect recall there is at most one subhistory of a
(terminal) history `h*` in an information set `I`. (Only no absent-mindedness is used,
`claim_12_2_e_of_noAbsentMinded`.) -/
theorem claim_12_2_e (hPR : F.HasPerfectRecall) {i : N} (S : F.InfoSet i)
    {z h h' : List A} (hh : h ∈ S.1) (hh' : h' ∈ S.1) (hz : h <+: z) (hz' : h' <+: z) :
    h = h' :=
  claim_12_2_e_of_noAbsentMinded F hPR.noAbsentMindedness S hh hh' hz hz'

/-- **The outcome `O(β, μ | I)`** (O&R, p. 223), second case: if `h ∈ I` is an initial segment
of `z` (no absent-mindedness), `O(β, μ | I)(z) = μ(I)(h) · ∏_{k=L}^{K-1} β(a¹, …, aᵏ)(aᵏ⁺¹)`. -/
theorem condOutcome_of_prefix (hNA : F.NoAbsentMindedness) (β : (j : N) → F.InfoSet j → A → ℝ)
    (μ : (j : N) → F.InfoSet j → List A → ℝ) {i : N} (S : F.InfoSet i) {h z : List A}
    (hh : h ∈ S.1) (hz : h <+: z) :
    condOutcome F hfin h0 u β μ S z = μ i S h * pathProb F hfin h0 u β h z := by
  classical
  unfold condOutcome
  rw [Finset.sum_eq_single h (fun h' hh' hne => ?_)
    (fun hn => absurd ((mem_infoFinset S).mpr hh) hn)]
  · simp only [hz, ↓reduceIte]
  · have : ¬ h' <+: z := fun hz' =>
      hne (claim_12_2_e_of_noAbsentMinded F hNA S ((mem_infoFinset S).mp hh') hh hz' hz)
    simp only [this, ↓reduceIte]

/-- **The outcome `O(β, μ | I)`** (O&R, p. 223), first case: `O(β, μ | I)(z) = 0` if no
subhistory of `z` lies in `I`. -/
theorem condOutcome_of_no_prefix (β : (j : N) → F.InfoSet j → A → ℝ)
    (μ : (j : N) → F.InfoSet j → List A → ℝ) {i : N} (S : F.InfoSet i) {z : List A}
    (hno : ∀ h ∈ S.1, ¬ h <+: z) : condOutcome F hfin h0 u β μ S z = 0 := by
  classical
  refine Finset.sum_eq_zero fun h hh => ?_
  simp only [hno h ((mem_infoFinset S).mp hh), ↓reduceIte]

/-- Sums over the terminal histories after `h` are MWG sums over the terminal nodes below the
node of `h`. -/
theorem sum_termSet_pathProb (β : (j : N) → F.InfoSet j → A → ℝ) (h : List A)
    (g : List A → ℝ) :
    ∑ z ∈ F.termSet hfin, (if h <+: z then pathProb F hfin h0 u β h z * g z else 0) =
      ∑ y ∈ (F.toMWG hfin h0 u).terminals with h.reverse <:+ y,
        MWG.DynamicGames.reachFrom (F.toMWG hfin h0 u)
          ((F.toMWG hfin h0 u).assemble fun j => F.toMWGBeh hfin h0 u (β j)) h.reverse y *
          g y.reverse := by
  rw [Finset.sum_filter, ← F.sum_termSet_reverse hfin h0 u]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [List.reverse_suffix, List.reverse_reverse, pathProb]

/-- **Claim** (O&R, §12.2, p. 223). `O(β, μ | I)` is a probability distribution over the
terminal histories: it is nonnegative and sums to one over `Z` (for a profile of behavioral
strategies and a belief system). -/
theorem claim_12_2_c (β : (j : N) → F.InfoSet j → A → ℝ)
    (μ : (j : N) → F.InfoSet j → List A → ℝ) (hβ : ∀ j, F.IsBehavioral j (β j))
    (hμ : IsBeliefs F hfin μ) {i : N} (S : F.InfoSet i) :
    (∀ z, 0 ≤ condOutcome F hfin h0 u β μ S z) ∧
      ∑ z ∈ F.termSet hfin, condOutcome F hfin h0 u β μ S z = 1 := by
  classical
  have hB : MWG.DynamicGames.IsBehaviorProfile (F.toMWG hfin h0 u)
      (fun j => F.toMWGBeh hfin h0 u (β j)) := fun j =>
    (F.isBehavioral_iff_toMWGBeh hfin h0 u (β j)).mp (hβ j)
  refine ⟨fun z => Finset.sum_nonneg fun h hh => ?_, ?_⟩
  · split_ifs
    · exact mul_nonneg ((hμ i S).1 h ((mem_infoFinset S).mp hh))
        (MWG.DynamicGames.reachFrom_nonneg _ (MWG.DynamicGames.assemble_nonneg _ hB) _ _)
    · exact le_refl 0
  · unfold condOutcome
    rw [Finset.sum_comm, ← (hμ i S).2]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hx : h.reverse ∈ (F.toMWG hfin h0 u).nodes := by
      rw [F.mem_toMWG_nodes hfin h0 u, List.reverse_reverse]
      exact (movesAt_of_mem S ((mem_infoFinset S).mp hh)).mem
    have h1 := MWG.DynamicGames.sum_reachFrom_terminals _
      (MWG.DynamicGames.assemble_sum _ hB) hx
    have h2 := sum_termSet_pathProb F hfin h0 u β h fun _ => 1
    simp only [mul_one] at h2
    rw [h1] at h2
    calc ∑ z ∈ F.termSet hfin, (if h <+: z then μ i S h * pathProb F hfin h0 u β h z else 0)
        = μ i S h * ∑ z ∈ F.termSet hfin,
            (if h <+: z then pathProb F hfin h0 u β h z else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          split_ifs <;> ring
      _ = μ i S h := by rw [h2, mul_one]

/-- **Claim** (O&R, §12.2, p. 223). If `I` is the information set consisting of the initial
history then `O(β, μ | I)` is the outcome `O(β)` of Section 11.4 (project 10's
`behavOutcome`). -/
theorem claim_12_2_d (β : (j : N) → F.InfoSet j → A → ℝ)
    (μ : (j : N) → F.InfoSet j → List A → ℝ) (hμ : IsBeliefs F hfin μ) {i : N}
    (S : F.InfoSet i) (hS : S.1 = {[]}) (z : List A) :
    condOutcome F hfin h0 u β μ S z = F.behavOutcome hfin h0 u β z := by
  classical
  have e : infoFinset F hfin S.1 = {[]} := by
    ext h
    rw [mem_infoFinset, hS, Finset.mem_singleton, Set.mem_singleton_iff]
  have h1 := (hμ i S).2
  rw [e, Finset.sum_singleton] at h1
  unfold condOutcome
  rw [e, Finset.sum_singleton]
  simp only [List.nil_prefix, ↓reduceIte, h1, one_mul, pathProb, List.reverse_nil,
    MWG.DynamicGames.reachFrom_nil]
  rfl

omit [DecidableEq A] [Fintype A] in
/-- **Claim** (O&R, §12.2, p. 223), without absent-mindedness: two distinct histories of
players, one an initial segment of the other, lie in different information sets (so along a
terminal history the moves after `h ∈ I` are made at distinct information sets and the factors
of `O(β, μ | I)` are independent). -/
theorem claim_12_2_f_of_noAbsentMinded (hNA : F.NoAbsentMindedness) {j j' : N}
    {p q : List A} (hp : MovesAt F.base j p) (hq : MovesAt F.base j' q) (hpq : p <+: q)
    (hne : p ≠ q) : F.info p ≠ F.info q := by
  intro he
  have hqp : q ∈ F.info p := by
    rw [he]
    exact F.mem_info j' q hq
  exact hne (hNA j p hp q hqp hpq)

omit [DecidableEq A] [Fintype A] in
/-- **Claim** (O&R, §12.2, p. 223). By perfect recall, for `h = (a¹, …, aᴸ) ∈ I` and a terminal
history `(a¹, …, aᴷ)`, the histories `(a¹, …, aᵏ)`, `L ≤ k < K`, of players lie in different
information sets: any two distinct histories of players, one an initial segment of the other,
do. -/
theorem claim_12_2_f (hPR : F.HasPerfectRecall) {j j' : N} {p q : List A}
    (hp : MovesAt F.base j p) (hq : MovesAt F.base j' q) (hpq : p <+: q) (hne : p ≠ q) :
    F.info p ≠ F.info q :=
  claim_12_2_f_of_noAbsentMinded F hPR.noAbsentMindedness hp hq hpq hne

/-! ### Expected payoffs conditional on an information set -/

/-- Player `j`'s expected payoff from `O(β, μ | I)`: `∑_{z ∈ Z} O(β, μ | I)(z) uⱼ(z)`. -/
noncomputable def condExpPayoff (β : (j : N) → F.InfoSet j → A → ℝ)
    (μ : (j : N) → F.InfoSet j → List A → ℝ) {i : N} (S : F.InfoSet i) (j : N) : ℝ :=
  ∑ z ∈ F.termSet hfin, condOutcome F hfin h0 u β μ S z * F.base.liftPayoff (u j) z

/-- MWG's continuation payoff at the node of `h`, as a sum over the terminal histories. -/
theorem cont_eq_sum (β : (j : N) → F.InfoSet j → A → ℝ) (h : List A) (j : N) :
    MWG.DynamicGames.cont (F.toMWG hfin h0 u)
        ((F.toMWG hfin h0 u).assemble fun j => F.toMWGBeh hfin h0 u (β j)) h.reverse j =
      ∑ z ∈ F.termSet hfin,
        (if h <+: z then pathProb F hfin h0 u β h z * F.base.liftPayoff (u j) z else 0) := by
  rw [sum_termSet_pathProb, MWG.DynamicGames.cont]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mem_filter, MWG.NoncooperativeGames.ExtensiveForm.mem_terminals,
    F.toMWG_isTerminal_iff hfin h0 u] at hy
  have e := F.toMWG_payoff_reverse hfin h0 u hy.1 j
  rw [List.reverse_reverse] at e
  rw [e]
  simp [ChanceGameForm.liftPayoff, hy.1]

/-- The expected payoff conditional on `S` is MWG's `E[uⱼ | H, μ, σ]` (`condPayoff`) at the MWG
information set of `S`, with the nodewise beliefs `toMWGBelief μ`. -/
theorem condExpPayoff_eq_condPayoff (β : (j : N) → F.InfoSet j → A → ℝ)
    (μ : (j : N) → F.InfoSet j → List A → ℝ) {i : N} (S : F.InfoSet i) (j : N) :
    condExpPayoff F hfin h0 u β μ S j =
      MWG.DynamicGames.condPayoff (F.toMWG hfin h0 u)
        ((F.toMWG hfin h0 u).assemble fun j => F.toMWGBeh hfin h0 u (β j)) (toMWGBelief F μ)
        (F.toMWGInfoSet hfin h0 u i S).1 j := by
  classical
  rw [MWG.DynamicGames.condPayoff, sum_toMWG_infoSet, condExpPayoff]
  simp only [condOutcome, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [toMWGBelief_of_mem F μ S ((mem_infoFinset S).mp hh), cont_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

/-! ### Definition 224.1: sequential rationality -/

/-- **Definition 224.1** (O&R, p. 224). The assessment `(β, μ)` is *sequentially rational* if
for every player `i` and every information set `Iᵢ` of `i`,
`O(β, μ | Iᵢ) ≿ᵢ O((β₋ᵢ, βᵢ'), μ | Iᵢ)` for every behavioral strategy `βᵢ'` of `i` (the
preferences represented by the expected payoffs `u`). -/
def IsSeqRational [DecidableEq N] (β : (j : N) → F.InfoSet j → A → ℝ)
    (μ : (j : N) → F.InfoSet j → List A → ℝ) : Prop :=
  ∀ i (S : F.InfoSet i) β', F.IsBehavioral i β' →
    condExpPayoff F hfin h0 u (update β i β') μ S i ≤ condExpPayoff F hfin h0 u β μ S i

/-- Translating an updated profile is updating the translated profile. -/
theorem toMWGBeh_update [DecidableEq N] (β : (j : N) → F.InfoSet j → A → ℝ) (i : N)
    (β' : F.InfoSet i → A → ℝ) :
    (fun j => F.toMWGBeh hfin h0 u (update β i β' j)) =
      update (fun j => F.toMWGBeh hfin h0 u (β j)) i (F.toMWGBeh hfin h0 u β') := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [update_of_ne hj]

/-- A MWG behaviour strategy and its reading on O&R's information sets give the same moves. -/
theorem assemble_update_fromMWGBeh [DecidableEq N] (G : N → F.BridgeLabel hfin → A → ℝ)
    (i : N) (g : F.BridgeLabel hfin → A → ℝ) :
    (F.toMWG hfin h0 u).assemble
        (update G i (F.toMWGBeh hfin h0 u (F.fromMWGBeh hfin h0 u (i := i) g))) =
      (F.toMWG hfin h0 u).assemble (update G i g) := by
  refine F.assemble_congr hfin h0 u fun k j hk => ?_
  by_cases hj : j = i
  · subst hj
    simp only [update_self]
    funext a
    exact F.toMWGBeh_fromMWGBeh hfin h0 u g hk a
  · simp only [update_of_ne hj]

/-- **Definition 224.1** (O&R, p. 224) and MWG's Definition 9.C.2 agree: `(β, μ)` is
sequentially rational iff the translated profile is sequentially rational (`SeqRational`) on
the MWG tree given the nodewise beliefs. -/
theorem definition_224_1 [DecidableEq N] (β : (j : N) → F.InfoSet j → A → ℝ)
    (μ : (j : N) → F.InfoSet j → List A → ℝ) :
    IsSeqRational F hfin h0 u β μ ↔
      MWG.DynamicGames.SeqRational (F.toMWG hfin h0 u) (fun j => F.toMWGBeh hfin h0 u (β j))
        (toMWGBelief F μ) := by
  constructor
  · intro h k i hk g hg
    obtain ⟨S, hS⟩ := (F.toMWGInfoSet hfin h0 u i).surjective ⟨k, hk⟩
    have hk' : k = (F.toMWGInfoSet hfin h0 u i S).1 := by rw [hS]
    subst hk'
    have h1 := h i S _ (F.isBehavioral_fromMWGBeh hfin h0 u hg)
    rwa [condExpPayoff_eq_condPayoff, condExpPayoff_eq_condPayoff, toMWGBeh_update,
      assemble_update_fromMWGBeh] at h1
  · intro h i S β' hβ'
    rw [condExpPayoff_eq_condPayoff, condExpPayoff_eq_condPayoff, toMWGBeh_update]
    exact h _ i (F.toMWGInfoSet hfin h0 u i S).2 _
      ((F.isBehavioral_iff_toMWGBeh hfin h0 u β').mp hβ')

/-! ### Completely mixed profiles, Bayes' rule, chance with full support -/

/-- **Claim** (O&R, §12.2, p. 224), definition. A profile of behavioral strategies is
*completely mixed* if it assigns positive probability to every action at every information
set. -/
def IsCompletelyMixed (β : (j : N) → F.InfoSet j → A → ℝ) : Prop :=
  (∀ j, F.IsBehavioral j (β j)) ∧ ∀ j (S : F.InfoSet j) a, a ∈ F.actionsAt S.1 → 0 < β j S a

/-- **Claim** (O&R, §12.2, p. 224). A behavioral profile is completely mixed iff its
translation is totally mixed in MWG's sense (`IsTotallyMixedB`). -/
theorem claim_12_2_i (β : (j : N) → F.InfoSet j → A → ℝ) :
    IsCompletelyMixed F β ↔
      MWG.DynamicGames.IsTotallyMixedB (F.toMWG hfin h0 u)
        (fun j => F.toMWGBeh hfin h0 u (β j)) := by
  classical
  refine and_congr (forall_congr' fun j => F.isBehavioral_iff_toMWGBeh hfin h0 u (β j))
    ⟨fun h i k hk a ha => ?_, fun h j S a ha => ?_⟩
  · obtain ⟨S, hS⟩ := (F.toMWGInfoSet hfin h0 u i).surjective ⟨k, hk⟩
    have hk' : k = (F.toMWGInfoSet hfin h0 u i S).1 := by rw [hS]
    subst hk'
    simp only [F.toMWGBeh_toMWGInfoSet]
    exact h i S a ((F.actionsAt_iff_avail hfin h0 u S a).mpr ha)
  · have := h j _ (F.toMWGInfoSet hfin h0 u j S).2 a
      ((F.actionsAt_iff_avail hfin h0 u S a).mp ha)
    simpa only [F.toMWGBeh_toMWGInfoSet] using this

/-- The beliefs derived from `β` by Bayes' rule: `μ(I)(h) = O(β)(h) / ∑_{h' ∈ I} O(β)(h')`
(`0` when `I` is reached with probability zero, as in MWG's `bayesBelief`). -/
noncomputable def bayesBeliefs (β : (j : N) → F.InfoSet j → A → ℝ) :
    (j : N) → F.InfoSet j → List A → ℝ :=
  fun _ S h => F.behavOutcome hfin h0 u β h /
    ∑ h' ∈ infoFinset F hfin S.1, F.behavOutcome hfin h0 u β h'

/-- On the histories of `S`, the Bayes beliefs are MWG's `bayesBelief`. -/
theorem bayesBeliefs_eq_bayesBelief (β : (j : N) → F.InfoSet j → A → ℝ) {j : N}
    (S : F.InfoSet j) {h : List A} (hh : h ∈ S.1) :
    bayesBeliefs F hfin h0 u β j S h =
      MWG.DynamicGames.bayesBelief (F.toMWG hfin h0 u)
        ((F.toMWG hfin h0 u).assemble fun j => F.toMWGBeh hfin h0 u (β j)) h.reverse := by
  have e : (F.toMWG hfin h0 u).info h.reverse = (F.toMWGInfoSet hfin h0 u j S).1 := by
    rw [← F.toMWGInfoSet_infoOf hfin h0 u (movesAt_of_mem S hh), infoOf_eq_of_mem S hh]
  rw [MWG.DynamicGames.bayesBelief, MWG.DynamicGames.probInfo, e, sum_toMWG_infoSet]
  rfl

/-- Chance moves have full support: `f_c(a | h) > 0` for every action `a ∈ A(h)` at every
history `h` of chance (an explicit hypothesis of consistency, Definition 224.2; see
docs/corrections.md). -/
def ChanceFullSupport : Prop :=
  ∀ h (hc : F.base.IsChanceHistory h) a, h ++ [a] ∈ F.base.form.H → F.base.chance h hc a ≠ 0

/-- Chance has full support iff nature has full support in the MWG tree
(`NatureFullSupport`). -/
theorem chanceFullSupport_iff :
    ChanceFullSupport F ↔ MWG.DynamicGames.NatureFullSupport (F.toMWG hfin h0 u) := by
  classical
  constructor
  · intro hN k hk a ha
    have hc : F.base.IsChanceHistory k.1 := ⟨((F.mem_bridgeLabels hfin).mp k.2).1, hk⟩
    have hk1 : (F.toMWG hfin h0 u).info k.1.reverse = k := by
      rw [F.toMWG_info_reverse hfin h0 u hc.1]
      exact Subtype.ext ((F.mem_bridgeLabels hfin).mp k.2).2
    have e := F.toMWG_natureProb hfin h0 u hc a
    rw [hk1] at e
    rw [e, ENNReal.toReal_pos_iff]
    exact ⟨pos_iff_ne_zero.mpr (hN k.1 hc a ((F.mem_toMWG_avail hfin h0 u k).mp ha)),
      PMF.apply_lt_top _ _⟩
  · intro hN h hc a ha
    have hk := F.toMWG_player_info_of_chance hfin h0 u hc
    have e1 : ((F.toMWG hfin h0 u).info h.reverse).1 = h := by
      rw [F.toMWG_info_reverse hfin h0 u hc.1]
      change ImperfectGameForm.rep (F.cell h) = h
      rw [F.cell_of_chance hc]
      exact ImperfectGameForm.rep_mem (Set.singleton_nonempty h)
    have hav : a ∈ (F.toMWG hfin h0 u).avail ((F.toMWG hfin h0 u).info h.reverse) := by
      rw [F.mem_toMWG_avail hfin h0 u, e1]
      exact ha
    have hpos := hN _ hk a hav
    rw [F.toMWG_natureProb hfin h0 u hc a] at hpos
    intro hz
    rw [hz, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos

/-! ### Definition 224.2: consistency -/

/-- **Definition 224.2** (O&R, p. 224). The assessment `(β, μ)` is *consistent* if there is a
sequence `(βⁿ, μⁿ)` of assessments converging to `(β, μ)` with every `βⁿ` completely mixed and
every `μⁿ` derived from `βⁿ` by Bayes' rule: `βⁿ → β` coordinatewise and, at every history `h`
of every information set `I`, the Bayes belief `μⁿ(I)(h)` tends to `μ(I)(h)` (convergence "in
Euclidean space" of the finitely many coordinates). -/
def IsConsistentAssessment (β : (j : N) → F.InfoSet j → A → ℝ)
    (μ : (j : N) → F.InfoSet j → List A → ℝ) : Prop :=
  ∃ βs : ℕ → (j : N) → F.InfoSet j → A → ℝ, (∀ n, IsCompletelyMixed F (βs n)) ∧
    Tendsto βs atTop (𝓝 β) ∧ ∀ j (S : F.InfoSet j), ∀ h ∈ S.1,
      Tendsto (fun n => bayesBeliefs F hfin h0 u (βs n) j S h) atTop (𝓝 (μ j S h))

/-- Translating behavioral profiles is continuous. -/
theorem tendsto_toMWGBeh {βs : ℕ → (j : N) → F.InfoSet j → A → ℝ}
    {β : (j : N) → F.InfoSet j → A → ℝ} (h : Tendsto βs atTop (𝓝 β)) :
    Tendsto (fun n j => F.toMWGBeh hfin h0 u (βs n j)) atTop
      (𝓝 fun j => F.toMWGBeh hfin h0 u (β j)) := by
  classical
  rw [tendsto_pi_nhds]
  intro j
  rw [tendsto_pi_nhds]
  intro k
  rw [tendsto_pi_nhds]
  intro a
  by_cases hk : (F.toMWG hfin h0 u).player k = some j
  · simp only [F.toMWGBeh_of hfin h0 u _ hk]
    exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h j) _) a
  · simp only [ImperfectGameForm.toMWGBeh, hk, ↓reduceDIte]
    exact tendsto_const_nhds

/-- Reading MWG move probabilities on O&R's information sets and back recovers a profile. -/
theorem fromMWGBeh_toMWGBeh {i : N} (β : F.InfoSet i → A → ℝ) :
    F.fromMWGBeh hfin h0 u (i := i) (F.toMWGBeh hfin h0 u β) = β := by
  funext S a
  exact F.toMWGBeh_toMWGInfoSet hfin h0 u β S a

/-- Consistency depends on the beliefs only on the information sets. -/
theorem IsConsistentAssessment.congr {β : (j : N) → F.InfoSet j → A → ℝ}
    {μ μ' : (j : N) → F.InfoSet j → List A → ℝ}
    (he : ∀ j (S : F.InfoSet j), ∀ h ∈ S.1, μ j S h = μ' j S h)
    (h : IsConsistentAssessment F hfin h0 u β μ) : IsConsistentAssessment F hfin h0 u β μ' := by
  obtain ⟨βs, hmix, hlim, hbel⟩ := h
  exact ⟨βs, hmix, hlim, fun j S h hh => he j S h hh ▸ hbel j S h hh⟩

/-- **Definition 224.2** (O&R, p. 224) from MWG's Definition 9.C.4(ii): a MWG-consistent
assessment of the tree of `F`, read on O&R's information sets, is consistent (no hypothesis on
chance). -/
theorem isConsistentAssessment_of_toMWG {G : N → F.BridgeLabel hfin → A → ℝ}
    {ν : List A → ℝ} (h : MWG.DynamicGames.IsConsistent (F.toMWG hfin h0 u) G ν) :
    IsConsistentAssessment F hfin h0 u (fun j => F.fromMWGBeh hfin h0 u (G j))
      (fromMWGBelief F ν) := by
  classical
  obtain ⟨Gs, hmix, hlim, hbel⟩ := h
  refine ⟨fun n j => F.fromMWGBeh hfin h0 u (Gs n j), fun n => ⟨fun j =>
    F.isBehavioral_fromMWGBeh hfin h0 u ((hmix n).1 j), fun j S a ha => ?_⟩, ?_,
    fun j S h hh => ?_⟩
  · exact (hmix n).2 j _ (F.toMWGInfoSet hfin h0 u j S).2 a
      ((F.actionsAt_iff_avail hfin h0 u S a).mp ha)
  · rw [tendsto_pi_nhds]
    intro j
    rw [tendsto_pi_nhds]
    intro S
    rw [tendsto_pi_nhds]
    intro a
    exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim j) _) a
  · have e : ∀ n, bayesBeliefs F hfin h0 u (fun j => F.fromMWGBeh hfin h0 u (Gs n j)) j S h =
        MWG.DynamicGames.bayesBelief (F.toMWG hfin h0 u)
          ((F.toMWG hfin h0 u).assemble (Gs n)) h.reverse := by
      intro n
      have ha : (F.toMWG hfin h0 u).assemble
            (fun j => F.toMWGBeh hfin h0 u (F.fromMWGBeh hfin h0 u (Gs n j))) =
          (F.toMWG hfin h0 u).assemble (Gs n) :=
        F.assemble_congr hfin h0 u fun k j' hk =>
          funext fun a => F.toMWGBeh_fromMWGBeh hfin h0 u _ hk a
      rw [bayesBeliefs_eq_bayesBelief F hfin h0 u _ S hh, ha]
    simp only [e]
    exact hbel _ ((F.toMWG_isDecision_reverse hfin h0 u).mpr (movesAt_of_mem S hh).1)

/-- **Definition 224.2** (O&R, p. 224) to MWG's Definition 9.C.4(ii): with chance moves of full
support a consistent assessment is MWG-consistent on the tree of `F` (MWG also asks the
beliefs at the singleton information sets of chance to be limits of Bayes beliefs, which needs
those nodes to be reached). -/
theorem toMWG_isConsistent (hN : ChanceFullSupport F) {β : (j : N) → F.InfoSet j → A → ℝ}
    {μ : (j : N) → F.InfoSet j → List A → ℝ} (h : IsConsistentAssessment F hfin h0 u β μ) :
    MWG.DynamicGames.IsConsistent (F.toMWG hfin h0 u) (fun j => F.toMWGBeh hfin h0 u (β j))
      (toMWGBelief F μ) := by
  classical
  obtain ⟨βs, hmix, hlim, hbel⟩ := h
  refine ⟨fun n j => F.toMWGBeh hfin h0 u (βs n j), fun n => (claim_12_2_i F hfin h0 u (βs n)).mp
    (hmix n), tendsto_toMWGBeh F hfin h0 u hlim, fun x hx => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, x = g.reverse := ⟨x.reverse, (List.reverse_reverse x).symm⟩
  have hn := (F.toMWG_isDecision_reverse hfin h0 u).mp hx
  rcases F.nonterminal_cases hn with ⟨j, hm⟩ | hc
  · have hg : g ∈ (F.infoOf hm).1 := F.mem_info j g hm
    rw [toMWGBelief_of_mem F μ _ hg]
    simp only [← bayesBeliefs_eq_bayesBelief F hfin h0 u _ _ hg]
    exact hbel j _ g hg
  · rw [toMWGBelief_of_chance F μ hc]
    have hN' := (chanceFullSupport_iff F hfin h0 u).mp hN
    refine Tendsto.congr (fun n => ?_) tendsto_const_nhds
    have hpos := MWG.DynamicGames.reach_pos_of_totallyMixed _ hN'
      ((claim_12_2_i F hfin h0 u (βs n)).mp (hmix n)) hx.1
    rw [MWG.DynamicGames.bayesBelief, MWG.DynamicGames.probInfo,
      toMWG_infoSet_of_chance F hfin h0 u hc, Finset.sum_singleton, div_self hpos.ne']

/-- **Definition 224.2** (O&R, p. 224) and MWG's Definition 9.C.4(ii) agree when chance moves
have full support: `(β, μ)` is consistent iff the translated assessment is MWG-consistent. -/
theorem definition_224_2 (hN : ChanceFullSupport F)
    (β : (j : N) → F.InfoSet j → A → ℝ) (μ : (j : N) → F.InfoSet j → List A → ℝ) :
    IsConsistentAssessment F hfin h0 u β μ ↔
      MWG.DynamicGames.IsConsistent (F.toMWG hfin h0 u) (fun j => F.toMWGBeh hfin h0 u (β j))
        (toMWGBelief F μ) := by
  classical
  refine ⟨toMWG_isConsistent F hfin h0 u hN, fun h => ?_⟩
  have h1 := isConsistentAssessment_of_toMWG F hfin h0 u h
  simp only [fromMWGBeh_toMWGBeh] at h1
  exact IsConsistentAssessment.congr F hfin h0 u (fun j S h hh => toMWGBelief_of_mem F μ S hh) h1

/-! ### Definition 225.1: sequential equilibrium -/

/-- **Definition 225.1** (O&R, p. 225). An assessment is a *sequential equilibrium* of a finite
extensive game with perfect recall if it is sequentially rational and consistent. -/
def IsSeqEquilibrium [DecidableEq N] (β : (j : N) → F.InfoSet j → A → ℝ)
    (μ : (j : N) → F.InfoSet j → List A → ℝ) : Prop :=
  IsAssessment F hfin β μ ∧ IsSeqRational F hfin h0 u β μ ∧ IsConsistentAssessment F hfin h0 u β μ

/-- **Definition 225.1** (O&R, p. 225) and MWG's Definition 9.C.4 agree when chance moves have
full support: `(β, μ)` is a sequential equilibrium iff the translated assessment is one of the
MWG tree (`IsSequentialEq`). -/
theorem definition_225_1 [DecidableEq N] (hN : ChanceFullSupport F)
    (β : (j : N) → F.InfoSet j → A → ℝ) (μ : (j : N) → F.InfoSet j → List A → ℝ) :
    IsSeqEquilibrium F hfin h0 u β μ ↔
      MWG.DynamicGames.IsSequentialEq (F.toMWG hfin h0 u) (fun j => F.toMWGBeh hfin h0 u (β j))
        (toMWGBelief F μ) := by
  rw [IsSeqEquilibrium, definition_222_1 F hfin h0 u, definition_224_1 F hfin h0 u,
    definition_224_2 F hfin h0 u hN]
  exact and_assoc

/-! ### MWG sequential equilibria depend only on the relevant coordinates -/

omit [DecidableEq A] [Fintype A] in
/-- MWG's move probabilities depend on each player's plan only at her information sets. -/
theorem assemble_congr_of {I H : Type*} {G : MWG.NoncooperativeGames.ExtensiveForm I A H}
    {Φ Φ' : I → H → A → ℝ} (hΦ : ∀ j k, G.player k = some j → Φ j k = Φ' j k) :
    G.assemble Φ = G.assemble Φ' := by
  funext k
  cases hk : G.player k with
  | none => rw [G.assemble_of_none _ hk, G.assemble_of_none _ hk]
  | some j => rw [G.assemble_of_some _ hk, G.assemble_of_some _ hk, hΦ j k hk]

omit [Fintype A] in
/-- A MWG sequential equilibrium stays one when the profile is changed only off each player's
information sets and the beliefs only off the decision nodes. -/
theorem isSequentialEq_congr [Fintype A] {I H : Type*} [DecidableEq I] [DecidableEq H]
    {G : MWG.NoncooperativeGames.ExtensiveForm I A H} {Φ Φ' : I → H → A → ℝ}
    {ν ν' : List A → ℝ} (hΦ : ∀ j k, G.player k = some j → Φ j k = Φ' j k)
    (hν : ∀ x, G.IsDecision x → ν x = ν' x) (h : MWG.DynamicGames.IsSequentialEq G Φ ν) :
    MWG.DynamicGames.IsSequentialEq G Φ' ν' := by
  obtain ⟨hb, ⟨hν1, hν2⟩, hsr, Φs, hmix, hlim, hbel⟩ := h
  have hcp : ∀ f k i, MWG.DynamicGames.condPayoff G f ν k i =
      MWG.DynamicGames.condPayoff G f ν' k i := by
    intro f k i
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hν x ((MWG.DynamicGames.mem_infoSet G).mp hx).1]
  have hupd : ∀ i g, G.assemble (update Φ i g) = G.assemble (update Φ' i g) := by
    intro i g
    refine assemble_congr_of fun j k hk => ?_
    by_cases hj : j = i
    · subst hj
      simp
    · simp only [update_of_ne hj]
      exact hΦ j k hk
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j k hk
    rw [← hΦ j k hk]
    exact hb j k hk
  · intro x hx
    rw [← hν x hx]
    exact hν1 x hx
  · intro k
    rw [← hν2 k]
    exact Finset.sum_congr rfl fun x hx => (hν x ((MWG.DynamicGames.mem_infoSet G).mp hx).1).symm
  · intro k i hk g hg
    rw [← hcp, ← hcp, ← hupd, ← assemble_congr_of hΦ]
    exact hsr k i hk g hg
  · refine ⟨fun n j k a => if G.player k = some j then Φs n j k a else Φ' j k a, fun n => ⟨?_, ?_⟩,
      ?_, ?_⟩
    · intro j k hk
      simp only [hk, ↓reduceIte]
      exact (hmix n).1 j k hk
    · intro j k hk a ha
      simp only [hk, ↓reduceIte]
      exact (hmix n).2 j k hk a ha
    · rw [tendsto_pi_nhds]
      intro j
      rw [tendsto_pi_nhds]
      intro k
      rw [tendsto_pi_nhds]
      intro a
      by_cases hk : G.player k = some j
      · simp only [hk, ↓reduceIte]
        rw [← hΦ j k hk]
        exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim j) k) a
      · simp only [hk, ↓reduceIte]
        exact tendsto_const_nhds
    · intro x hx
      rw [← hν x hx]
      have e : ∀ n, G.assemble (fun j k a => if G.player k = some j then Φs n j k a else Φ' j k a)
          = G.assemble (Φs n) := fun n => assemble_congr_of fun j k hk => by
        funext a
        simp [hk]
      simp only [e]
      exact hbel x hx

/-! ### Existence (claim 12.2.k) and Nash equilibrium (claim 12.2.l) -/

/-- **Claim** (O&R, §12.2, p. 225). Every finite extensive game with perfect recall has a
sequential equilibrium ("we show later", Corollary 253.2; the book cites Proposition 249.1),
when chance moves have full support (`ChanceFullSupport`; see docs/corrections.md). From MWG's
`exists_isSequentialEq` through the bridge. -/
theorem claim_12_2_k [DecidableEq N] (hPR : F.HasPerfectRecall) (hN : ChanceFullSupport F) :
    ∃ β μ, IsSeqEquilibrium F hfin h0 u β μ := by
  obtain ⟨Φ, ν, hse⟩ := MWG.DynamicGames.exists_isSequentialEq (F.toMWG hfin h0 u)
    ((F.hasPerfectRecall_iff_toMWG hfin h0 u).mp hPR) ((chanceFullSupport_iff F hfin h0 u).mp hN)
  refine ⟨fun j => F.fromMWGBeh hfin h0 u (Φ j), fromMWGBelief F ν,
    (definition_225_1 F hfin h0 u hN _ _).mpr ?_⟩
  refine isSequentialEq_congr (fun j k hk => ?_) (fun x hx => ?_) hse
  · funext a
    exact (F.toMWGBeh_fromMWGBeh hfin h0 u (Φ j) hk a).symm
  · exact (toMWGBelief_fromMWGBelief F hfin h0 u hse.2.1 hx).symm

/-- A player's expected payoff from a behavioral profile is MWG's continuation payoff at the
initial node of the tree of `F`. -/
theorem behavPayoff_eq_cont (β : (j : N) → F.InfoSet j → A → ℝ) (i : N) :
    F.behavPayoff hfin h0 u β i =
      MWG.DynamicGames.cont (F.toMWG hfin h0 u)
        ((F.toMWG hfin h0 u).assemble fun j => F.toMWGBeh hfin h0 u (β j)) [] i := by
  rw [MWG.DynamicGames.cont_nil, ← F.sum_termSet_reverse hfin h0 u
    (fun x => (F.toMWG hfin h0 u).reach
      ((F.toMWG hfin h0 u).assemble fun j => F.toMWGBeh hfin h0 u (β j)) x *
      (F.toMWG hfin h0 u).payoff i x)]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz' := (F.mem_termSet hfin).mp hz
  rw [F.toMWG_payoff_reverse hfin h0 u hz' i]
  simp [ImperfectGameForm.behavOutcome, ChanceGameForm.liftPayoff, hz']

/-- Project 10's Nash equilibrium in behavioral strategies (O&R §11.5) is MWG's Nash
equilibrium of the tree of `F` in behaviour strategies (`IsNashB`). -/
theorem isBehavNE_iff_isNashB [DecidableEq N] (β : (j : N) → F.InfoSet j → A → ℝ) :
    F.IsBehavNE hfin h0 u β ↔
      MWG.DynamicGames.IsNashB (F.toMWG hfin h0 u) (fun j => F.toMWGBeh hfin h0 u (β j)) := by
  refine and_congr (forall_congr' fun j => F.isBehavioral_iff_toMWGBeh hfin h0 u (β j))
    ⟨fun h i g hg => ?_, fun h i β' hβ' => ?_⟩
  · have h1 := h i _ (F.isBehavioral_fromMWGBeh hfin h0 u hg)
    rwa [behavPayoff_eq_cont, behavPayoff_eq_cont, toMWGBeh_update,
      assemble_update_fromMWGBeh] at h1
  · rw [behavPayoff_eq_cont, behavPayoff_eq_cont, toMWGBeh_update]
    exact h i _ ((F.isBehavioral_iff_toMWGBeh hfin h0 u β').mp hβ')

/-- **Claim** (O&R, §12.2, p. 225). If `(β, μ)` is a sequential equilibrium then `β` is a Nash
equilibrium (in behavioral strategies, `IsBehavNE`); perfect recall is the standing assumption
of §12.2, and no hypothesis on chance is needed. Proof: the translated assessment is a weak
perfect Bayesian equilibrium of the MWG tree (on information sets reached with positive
probability the limit of the Bayes beliefs is the Bayes belief), hence a Nash equilibrium
(MWG's `isNashB_of_isWeakPBE`, Proposition 9.C.1). -/
theorem claim_12_2_l [DecidableEq N] (hPR : F.HasPerfectRecall)
    {β : (j : N) → F.InfoSet j → A → ℝ} {μ : (j : N) → F.InfoSet j → List A → ℝ}
    (h : IsSeqEquilibrium F hfin h0 u β μ) : F.IsBehavNE hfin h0 u β := by
  rw [isBehavNE_iff_isNashB]
  refine MWG.DynamicGames.isNashB_of_isWeakPBE _ (μ := toMWGBelief F μ)
    ((F.hasPerfectRecall_iff_toMWG hfin h0 u).mp hPR) ?_
  obtain ⟨hA, hSR, βs, hmix, hlim, hbel⟩ := h
  obtain ⟨hB, hμ⟩ := (definition_222_1 F hfin h0 u β μ).mp hA
  refine ⟨hB, hμ, (definition_224_1 F hfin h0 u β μ).mp hSR, fun k hk x hx => ?_⟩
  obtain ⟨g, hn, rfl⟩ := exists_info_eq F hfin h0 u k
  rcases F.nonterminal_cases hn with ⟨j, hm⟩ | hc
  · have hxS : x.reverse ∈ (F.infoOf hm).1 := (mem_toMWG_infoSet_of_movesAt F hfin h0 u hm).mp hx
    have e1 := toMWGBelief_of_mem F μ (F.infoOf hm) hxS
    rw [List.reverse_reverse] at e1
    rw [e1]
    have hxk : (F.toMWG hfin h0 u).info x = (F.toMWG hfin h0 u).info g.reverse :=
      ((MWG.DynamicGames.mem_infoSet _).mp hx).2
    have hlim' := tendsto_toMWGBeh F hfin h0 u hlim
    have e2 : ∀ n, bayesBeliefs F hfin h0 u (βs n) j (F.infoOf hm) x.reverse =
        (F.toMWG hfin h0 u).reach
            ((F.toMWG hfin h0 u).assemble fun j => F.toMWGBeh hfin h0 u (βs n j)) x /
          MWG.DynamicGames.probInfo (F.toMWG hfin h0 u)
            ((F.toMWG hfin h0 u).assemble fun j => F.toMWGBeh hfin h0 u (βs n j))
            ((F.toMWG hfin h0 u).info g.reverse) := fun n => by
      rw [bayesBeliefs_eq_bayesBelief F hfin h0 u _ _ hxS, List.reverse_reverse,
        MWG.DynamicGames.bayesBelief, hxk]
    have h2 := (tendsto_congr e2).mpr
      ((MWG.DynamicGames.tendsto_reach _ hlim' x).div
        (tendsto_finsetSum _ fun y _ => MWG.DynamicGames.tendsto_reach _ hlim' y) hk.ne')
    exact tendsto_nhds_unique (hbel j _ _ hxS) h2
  · have hs := toMWG_infoSet_of_chance F hfin h0 u hc
    rw [hs, Finset.mem_singleton] at hx
    subst hx
    rw [toMWGBelief_of_chance F μ hc]
    unfold MWG.DynamicGames.probInfo at hk ⊢
    rw [hs, Finset.sum_singleton] at hk ⊢
    exact (div_self hk.ne').symm

/-! ### Claim 12.1.i: games with perfect information -/

omit [DecidableEq A] in
/-- **Claim** (O&R, §12.1, p. 221). In an extensive game with perfect information (and chance
moves; every information set a singleton, `ofChance B`) there is exactly one belief system:
`μ` is a belief system iff it puts probability one on the unique history of every information
set. Hence an assessment is a profile of behavioral strategies together with this belief
system. -/
theorem claim_12_1_i (B : ChanceGameForm N A) (hfin : (ofChance B).base.form.H.Finite) :
    (∀ j, ∀ S ∈ (ofChance B).infoSets j, ∃ h, S = {h}) ∧
    (∀ μ : (j : N) → (ofChance B).InfoSet j → List A → ℝ, IsBeliefs (ofChance B) hfin μ ↔
      ∀ j (S : (ofChance B).InfoSet j), ∀ h ∈ S.1, μ j S h = 1) ∧
    ∀ (β : (j : N) → (ofChance B).InfoSet j → A → ℝ)
      (μ : (j : N) → (ofChance B).InfoSet j → List A → ℝ),
      IsAssessment (ofChance B) hfin β μ ↔ (∀ j, (ofChance B).IsBehavioral j (β j)) ∧
        ∀ j (S : (ofChance B).InfoSet j), ∀ h ∈ S.1, μ j S h = 1 := by
  have key : ∀ j (S : (ofChance B).InfoSet j), ∃ g, S.1 = {g} ∧
      infoFinset (ofChance B) hfin S.1 = {g} := by
    intro j S
    obtain ⟨g, hg, rfl⟩ := exists_eq_infoOf S
    refine ⟨g, rfl, ?_⟩
    ext h
    rw [mem_infoFinset, Finset.mem_singleton]
    exact Set.mem_singleton_iff
  have hb : ∀ μ : (j : N) → (ofChance B).InfoSet j → List A → ℝ, IsBeliefs (ofChance B) hfin μ ↔
      ∀ j (S : (ofChance B).InfoSet j), ∀ h ∈ S.1, μ j S h = 1 := by
    intro μ
    constructor
    · intro hμ j S h hh
      obtain ⟨g, hS, hF⟩ := key j S
      have := (hμ j S).2
      rw [hF, Finset.sum_singleton] at this
      rw [hS, Set.mem_singleton_iff] at hh
      rw [hh, this]
    · intro hμ j S
      obtain ⟨g, hS, hF⟩ := key j S
      refine ⟨fun h hh => by rw [hμ j S h hh]; norm_num, ?_⟩
      rw [hF, Finset.sum_singleton]
      exact hμ j S g (by rw [hS]; rfl)
  exact ⟨(claim_11_1_c B).1, hb, fun β μ => and_congr Iff.rfl (hb μ)⟩

end OR.SequentialEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Examples of §12.1-§12.2: Figures 219.1 and 220.1 (O&R, pp. 219-225)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, the examples of §12.1 (pp.
219-221) and the Figure 220.1 example of §12.2 (p. 225), on the games of `Assessment`.

## The common game form

Figures 219.1, 220.1, 226.1 and the top game of Figure 227.1 share one game form, `triForm`:
player 1 (`0`) chooses `L = 0` (ending the game), `M = 1` or `R = 2`; player 2 (`1`), at the
information set `{M, R}` (`triS1`), chooses `L = 0` or `R = 1`. The payoffs are a table
`w` on the terminal histories (`triPay w`). For every table:

* `tri_behavPayoff`, `tri_condExpPayoff1`: expected payoffs, and those conditional on `{M, R}`;
* `tri_isBehavNE_iff`, `tri_isSeqRational_iff`: Nash equilibrium and sequential rationality
  reduce to pure deviations (payoffs are linear in a player's own strategy);
* `tri_isConsistent_iff`: an assessment is consistent iff Bayes' rule holds at `{M, R}` when
  `{M, R}` is reached (`β₁(M) + β₁(R) > 0`); when it is not reached every belief is consistent,
  through the sequence `triSeq` (`(1 - ε) β + ε c(ε)` with trembles to `M`, `R` in the ratio
  `aₑ : 1 - aₑ`, `aₑ → μ(M)`);
* `tri_isSeqEquilibrium_iff`: the sequential equilibria, combining the three.

General facts used later: `condOutcome_root`, `condExpPayoff_root`, `bayesBeliefs_root` and
`IsBeliefs.root` (the information set `{∅}`), `tendsto_coord`, and the trembles `seqEps`.

## Results

* Figure 219.1 (`w219`): `claim_12_1_b` (`(L, R)` is a Nash equilibrium in which player 2's
  information set is not reached), `claim_12_1_c` (`R` is worse than `L` for every belief, so
  `(L, R)` is not sequentially rational with any belief system; `(M, L)` is a Nash equilibrium and,
  with `μ(M) = 1`, a sequential equilibrium).
* Figure 220.1 (`w220`): `claim_12_1_e` (`(L, R)` is a Nash equilibrium, `{M, R}` unreached),
  `claim_12_1_f` (`R` optimal iff `μ(M) ≥ 1/2`, `L` iff `μ(M) ≤ 1/2`), `claim_12_1_g` (Bayes'
  rule gives no belief at `{M, R}` under `(L, R)`), `claim_12_1_k` (Bayes' rule when `{M, R}` is
  reached; `(M, L)` cannot be supported by the belief `R`), `claim_12_2_n` (`((L, R), μ(M) = α)`
  is consistent for every `α ∈ [0, 1]`), `claim_12_2_o` (sequentially rational, hence a
  sequential equilibrium, iff `α ≥ 1/2`).

## Departures

* `claim_12_2_n_printed_false`: the book's sequence `β₁ᵉ = (1 - ε, αε, (1 - α)ε)` is not
  completely mixed for `α ∈ {0, 1}` (and `α = 1` lies in the range `α ≥ 1/2` of the claim); the
  proof uses the corrected sequence `triSeq`. For `0 < α < 1` the printed sequence works
  (`claim_12_2_n_printed_interior`).
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation Function Filter Topology

/-! ### Two general facts: the information set of the initial history -/

variable {N A : Type*} (F : ImperfectGameForm N A) (hfin : F.base.form.H.Finite)
  [DecidableEq A] [Fintype A] (h0 : F.base.form.IsNonterminal [])
  (u : N → F.base.form.Terminal → ℝ)

/-- At the information set `{∅}`, `O(β, μ | {∅})(z) = μ({∅})(∅) · O(β)(z)` (for any `μ`). -/
theorem condOutcome_root (β : (j : N) → F.InfoSet j → A → ℝ)
    (μ : (j : N) → F.InfoSet j → List A → ℝ) {i : N} (S : F.InfoSet i) (hS : S.1 = {[]})
    (z : List A) :
    condOutcome F hfin h0 u β μ S z = μ i S [] * F.behavOutcome hfin h0 u β z := by
  classical
  have e : infoFinset F hfin S.1 = {[]} := by
    ext h
    rw [mem_infoFinset, hS, Finset.mem_singleton, Set.mem_singleton_iff]
  unfold condOutcome
  rw [e, Finset.sum_singleton]
  simp only [List.nil_prefix, ↓reduceIte, pathProb, List.reverse_nil,
    MWG.DynamicGames.reachFrom_nil]
  rfl

/-- At the information set `{∅}` the conditional expected payoff is `μ({∅})(∅)` times the
expected payoff. -/
theorem condExpPayoff_root (β : (j : N) → F.InfoSet j → A → ℝ)
    (μ : (j : N) → F.InfoSet j → List A → ℝ) {i : N} (S : F.InfoSet i) (hS : S.1 = {[]})
    (j : N) :
    condExpPayoff F hfin h0 u β μ S j = μ i S [] * F.behavPayoff hfin h0 u β j := by
  unfold condExpPayoff ImperfectGameForm.behavPayoff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [condOutcome_root F hfin h0 u β μ S hS z]
  ring

/-- The Bayes belief at the information set `{∅}` is `1`. -/
theorem bayesBeliefs_root (β : (j : N) → F.InfoSet j → A → ℝ) {i : N} (S : F.InfoSet i)
    (hS : S.1 = {[]}) : bayesBeliefs F hfin h0 u β i S [] = 1 := by
  have e : infoFinset F hfin S.1 = {[]} := by
    ext h
    rw [mem_infoFinset, hS, Finset.mem_singleton, Set.mem_singleton_iff]
  rw [bayesBeliefs, e, Finset.sum_singleton, ImperfectGameForm.behavOutcome_nil, div_one]

omit [DecidableEq A] [Fintype A] in
/-- A belief system puts probability one on the initial history at `{∅}`. -/
theorem IsBeliefs.root {μ : (j : N) → F.InfoSet j → List A → ℝ} (hμ : IsBeliefs F hfin μ)
    {i : N} (S : F.InfoSet i) (hS : S.1 = {[]}) : μ i S [] = 1 := by
  have e : infoFinset F hfin S.1 = {[]} := by
    ext h
    rw [mem_infoFinset, hS, Finset.mem_singleton, Set.mem_singleton_iff]
  have := (hμ i S).2
  rwa [e, Finset.sum_singleton] at this

/-! ### The game form of Figures 219.1, 220.1, 226.1 and the top game of Figure 227.1

Player 1 (`0`) chooses `L = 0`, `M = 1` or `R = 2`; `L` ends the game; after `M` and `R`
player 2 (`1`) chooses `L = 0` or `R = 1` at the information set `{M, R}`. -/

/-- The histories of the game form of Figures 219.1, 220.1, 226.1 and 227.1 (top). -/
def triHist : List (List (Fin 3)) := [[], [0], [1], [2], [1, 0], [1, 1], [2, 0], [2, 1]]

/-- Player 1 (`0`) moves at the initial history, player 2 (`1`) after `M` and `R`. -/
def triPlayer : List (Fin 3) → Fin 2
  | [] => 0
  | _ => 1

/-- The histories and player function (no chance moves). -/
noncomputable abbrev triBase : ChanceGameForm (Fin 2) (Fin 3) :=
  ofListNoChance triHist (by decide) (by decide) triPlayer

/-- The information sets: `{∅}` and `{M, R}`. -/
def triInfo : List (Fin 3) → List (List (Fin 3))
  | [] => [[]]
  | [1] => [[1], [2]]
  | [2] => [[1], [2]]
  | _ => []

/-- **Figures 219.1, 220.1, 226.1, 227.1 (top)** (O&R, pp. 219-227), the common game form:
player 1 chooses `L`, `M` or `R`; after `M` or `R` player 2, not knowing which, chooses `L` or
`R`. -/
noncomputable abbrev triForm : ImperfectGameForm (Fin 2) (Fin 3) :=
  ofLists triBase triHist (fun h => some (triPlayer h)) (fun _ => Iff.rfl) (fun _ => rfl)
    triInfo (by decide)

/-- Payoffs given by a table `w` on the terminal histories. -/
def triPay (w : List (Fin 3) → Fin 2 → ℝ) : Fin 2 → triForm.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => w l i) (fun _ => 0) z.1

theorem tri_mem_H {h : List (Fin 3)} : h ∈ triForm.base.form.H ↔ h ∈ triHist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem tri_finite : triForm.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite triHist (by decide) (by decide) _)

theorem tri_movesAt_iff {i : Fin 2} {h : List (Fin 3)} :
    MovesAt triForm.base i h ↔ (h = [] ∧ i = 0) ∨ ((h = [1] ∨ h = [2]) ∧ i = 1) := by
  rw [movesAt_iff_list (L := triHist) (P := fun h => some (triPlayer h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) <;> decide

theorem tri_hm0 : MovesAt triForm.base 0 [] := tri_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem tri_hm1 : MovesAt triForm.base 1 [1] := tri_movesAt_iff.mpr (Or.inr ⟨Or.inl rfl, rfl⟩)

theorem tri_hm2 : MovesAt triForm.base 1 [2] := tri_movesAt_iff.mpr (Or.inr ⟨Or.inr rfl, rfl⟩)

theorem tri_h0 : triForm.base.form.IsNonterminal [] := tri_hm0.1

/-- Player 1's information set `{∅}`. -/
noncomputable abbrev triS0 : triForm.InfoSet 0 := triForm.infoOf tri_hm0

/-- Player 2's information set `{M, R}`. -/
noncomputable abbrev triS1 : triForm.InfoSet 1 := triForm.infoOf tri_hm1

theorem tri_infoOf2 : triForm.infoOf tri_hm2 = triS1 := Subtype.ext rfl

theorem tri_infoSet0 (S : triForm.InfoSet 0) : S = triS0 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases tri_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨-, h1⟩
  · rfl
  · exact absurd h1 (by decide)

theorem tri_infoSet1 (S : triForm.InfoSet 1) : S = triS1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases tri_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨rfl | rfl, -⟩
  · exact absurd h1 (by decide)
  · rfl
  · exact Subtype.ext rfl

theorem tri_S0_eq : triS0.1 = {[]} := by
  ext h
  change h ∈ triInfo [] ↔ _
  simp [triInfo]

theorem tri_mem_S1 {h : List (Fin 3)} : h ∈ triS1.1 ↔ h = [1] ∨ h = [2] := by
  change h ∈ triInfo [1] ↔ _
  simp [triInfo]

theorem tri_infoFinset1 : infoFinset triForm tri_finite triS1.1 = {[1], [2]} := by
  ext h
  rw [mem_infoFinset, tri_mem_S1]
  simp

theorem tri_terminal_iff {z : List (Fin 3)} :
    triForm.base.form.IsFiniteTerminal z ↔
      z = [0] ∨ z = [1, 0] ∨ z = [1, 1] ∨ z = [2, 0] ∨ z = [2, 1] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [tri_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ triHist, (∀ a : Fin 3, z ++ [a] ∉ triHist) →
        z = [0] ∨ z = [1, 0] ∨ z = [1, 1] ∨ z = [2, 0] ∨ z = [2, 1] := by decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide

theorem tri_termSet : triForm.termSet tri_finite = {[0], [1, 0], [1, 1], [2, 0], [2, 1]} := by
  ext z
  rw [ImperfectGameForm.mem_termSet, tri_terminal_iff]
  simp

theorem tri_actionsAt0 (a : Fin 3) : a ∈ triForm.actionsAt triS0.1 := by
  change a ∈ triForm.actionsAt (triForm.info [])
  rw [triForm.actionsAt_info tri_hm0, ExtensiveGameForm.mem_actionSet, tri_mem_H]
  revert a
  decide

theorem tri_actionsAt1 (a : Fin 3) : a ∈ triForm.actionsAt triS1.1 ↔ a ≠ 2 := by
  change a ∈ triForm.actionsAt (triForm.info [1]) ↔ _
  rw [triForm.actionsAt_info tri_hm1, ExtensiveGameForm.mem_actionSet, tri_mem_H]
  revert a
  decide

theorem tri_liftPayoff (w : List (Fin 3) → Fin 2 → ℝ) (i : Fin 2) {z : List (Fin 3)}
    (hz : triForm.base.form.IsFiniteTerminal z) :
    triForm.base.liftPayoff (triPay w i) z = w z i := by
  simp only [ChanceGameForm.liftPayoff, hz, ↓reduceDIte, triPay, Sum.elim_inl]

/-! #### Outcomes and payoffs -/

variable (w : List (Fin 3) → Fin 2 → ℝ)

/-- `O(β)(a) = β₁(a)` after player 1's move. -/
theorem tri_bo1 (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ) (a : Fin 3) :
    triForm.behavOutcome tri_finite tri_h0 (triPay w) β [a] = β 0 triS0 a := by
  have e := triForm.behavOutcome_append_movesAt tri_finite tri_h0 (triPay w) β tri_hm0 a
  simpa only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
    ImperfectGameForm.behavAt] using e

/-- `O(β)(M, x) = β₁(M) β₂(x)`. -/
theorem tri_bo2M (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ) (x : Fin 3) :
    triForm.behavOutcome tri_finite tri_h0 (triPay w) β [1, x] = β 0 triS0 1 * β 1 triS1 x := by
  have e := triForm.behavOutcome_append_movesAt tri_finite tri_h0 (triPay w) β tri_hm1 x
  simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
  rw [e, tri_bo1]

/-- `O(β)(R, x) = β₁(R) β₂(x)`. -/
theorem tri_bo2R (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ) (x : Fin 3) :
    triForm.behavOutcome tri_finite tri_h0 (triPay w) β [2, x] = β 0 triS0 2 * β 1 triS1 x := by
  have e := triForm.behavOutcome_append_movesAt tri_finite tri_h0 (triPay w) β tri_hm2 x
  simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt, tri_infoOf2] at e
  rw [e, tri_bo1]

/-- The expected payoff of player `i` in the game with payoff table `w`. -/
theorem tri_behavPayoff (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ) (i : Fin 2) :
    triForm.behavPayoff tri_finite tri_h0 (triPay w) β i =
      β 0 triS0 0 * w [0] i +
        β 0 triS0 1 * (β 1 triS1 0 * w [1, 0] i + β 1 triS1 1 * w [1, 1] i) +
        β 0 triS0 2 * (β 1 triS1 0 * w [2, 0] i + β 1 triS1 1 * w [2, 1] i) := by
  unfold ImperfectGameForm.behavPayoff
  rw [tri_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [tri_liftPayoff w i (tri_terminal_iff.mpr (Or.inl rfl)),
    tri_liftPayoff w i (tri_terminal_iff.mpr (Or.inr (Or.inl rfl))),
    tri_liftPayoff w i (tri_terminal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))),
    tri_liftPayoff w i (tri_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    tri_liftPayoff w i (tri_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
    tri_bo1, tri_bo2M, tri_bo2M, tri_bo2R, tri_bo2R]
  ring

/-- The expected payoff of player `i` conditional on player 2's information set `{M, R}`:
`μ(M) (β₂(L) wᵢ(M, L) + β₂(R) wᵢ(M, R)) + μ(R) (β₂(L) wᵢ(R, L) + β₂(R) wᵢ(R, R))`. -/
theorem tri_condExpPayoff1 (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ)
    (μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ) (i : Fin 2) :
    condExpPayoff triForm tri_finite tri_h0 (triPay w) β μ triS1 i =
      μ 1 triS1 [1] * (β 1 triS1 0 * w [1, 0] i + β 1 triS1 1 * w [1, 1] i) +
        μ 1 triS1 [2] * (β 1 triS1 0 * w [2, 0] i + β 1 triS1 1 * w [2, 1] i) := by
  have pM : ∀ x : Fin 3, pathProb triForm tri_finite tri_h0 (triPay w) β [1] [1, x] =
      β 1 triS1 x := by
    intro x
    have e := pathProb_append_movesAt triForm tri_finite tri_h0 (triPay w) β
      (List.prefix_refl [1]) tri_hm1 x
    simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt] using e
  have pR : ∀ x : Fin 3, pathProb triForm tri_finite tri_h0 (triPay w) β [2] [2, x] =
      β 1 triS1 x := by
    intro x
    have e := pathProb_append_movesAt triForm tri_finite tri_h0 (triPay w) β
      (List.prefix_refl [2]) tri_hm2 x
    simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt, tri_infoOf2] using e
  have hc : ∀ z : List (Fin 3), condOutcome triForm tri_finite tri_h0 (triPay w) β μ triS1 z =
      (if [1] <+: z then μ 1 triS1 [1] *
          pathProb triForm tri_finite tri_h0 (triPay w) β [1] z else 0) +
        (if [2] <+: z then μ 1 triS1 [2] *
          pathProb triForm tri_finite tri_h0 (triPay w) β [2] z else 0) := by
    intro z
    unfold condOutcome
    rw [tri_infoFinset1, Finset.sum_pair (by decide)]
  unfold condExpPayoff
  rw [tri_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [hc]
  have d1 : ¬ ([1] : List (Fin 3)) <+: [0] := by decide
  have d2 : ¬ ([2] : List (Fin 3)) <+: [0] := by decide
  have d3 : ([1] : List (Fin 3)) <+: [1, 0] := by decide
  have d4 : ¬ ([2] : List (Fin 3)) <+: [1, 0] := by decide
  have d5 : ([1] : List (Fin 3)) <+: [1, 1] := by decide
  have d6 : ¬ ([2] : List (Fin 3)) <+: [1, 1] := by decide
  have d7 : ¬ ([1] : List (Fin 3)) <+: [2, 0] := by decide
  have d8 : ([2] : List (Fin 3)) <+: [2, 0] := by decide
  have d9 : ¬ ([1] : List (Fin 3)) <+: [2, 1] := by decide
  have d10 : ([2] : List (Fin 3)) <+: [2, 1] := by decide
  simp only [d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, ↓reduceIte, pM, pR]
  rw [tri_liftPayoff w i (tri_terminal_iff.mpr (Or.inr (Or.inl rfl))),
    tri_liftPayoff w i (tri_terminal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))),
    tri_liftPayoff w i (tri_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    tri_liftPayoff w i (tri_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]
  ring


/-! #### Nash equilibrium and sequential rationality reduce to pure deviations -/

/-- The point mass on the action `a`. -/
def triDirac (a : Fin 3) : Fin 3 → ℝ := fun b => if b = a then 1 else 0

/-- Player 1's payoff from the action `a` against player 2's strategy in `β`. -/
noncomputable def triV1 (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ) (a : Fin 3) : ℝ :=
  if a = 0 then w [0] 0 else β 1 triS1 0 * w [a, 0] 0 + β 1 triS1 1 * w [a, 1] 0

/-- Player 2's expected payoff from the action `x` against player 1's strategy in `β`. -/
noncomputable def triV2N (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ) (x : Fin 3) : ℝ :=
  β 0 triS0 0 * w [0] 1 + β 0 triS0 1 * w [1, x] 1 + β 0 triS0 2 * w [2, x] 1

/-- Player 2's expected payoff from the action `x` given his belief `μ` at `{M, R}`. -/
noncomputable def triV2 (μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ) (x : Fin 3) :
    ℝ :=
  μ 1 triS1 [1] * w [1, x] 1 + μ 1 triS1 [2] * w [2, x] 1

theorem tri_beh1_two {β : triForm.InfoSet 1 → Fin 3 → ℝ} (hβ : triForm.IsBehavioral 1 β) :
    β triS1 2 = 0 :=
  (hβ triS1).2.1 2 fun h => (tri_actionsAt1 2).mp h rfl

theorem tri_beh1_sum {β : triForm.InfoSet 1 → Fin 3 → ℝ} (hβ : triForm.IsBehavioral 1 β) :
    β triS1 0 + β triS1 1 = 1 := by
  have h := (hβ triS1).2.2
  rw [Fin.sum_univ_three, tri_beh1_two hβ] at h
  linarith

theorem tri_beh0_sum {β : triForm.InfoSet 0 → Fin 3 → ℝ} (hβ : triForm.IsBehavioral 0 β) :
    β triS0 0 + β triS0 1 + β triS0 2 = 1 := by
  have h := (hβ triS0).2.2
  rwa [Fin.sum_univ_three] at h

theorem tri_isBehavioral0_dirac (a : Fin 3) :
    triForm.IsBehavioral 0 (fun _ => triDirac a) := by
  intro S
  refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
  · dsimp only
    unfold triDirac
    split_ifs <;> norm_num
  · rw [tri_infoSet0 S] at hb
    exact absurd (tri_actionsAt0 b) hb
  · simp [triDirac]

theorem tri_isBehavioral1_dirac {x : Fin 3} (hx : x ≠ 2) :
    triForm.IsBehavioral 1 (fun _ => triDirac x) := by
  intro S
  refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
  · dsimp only
    unfold triDirac
    split_ifs <;> norm_num
  · rw [tri_infoSet1 S, tri_actionsAt1, not_not] at hb
    subst hb
    simp only [triDirac, ite_eq_right_iff, one_ne_zero, imp_false]
    exact fun h => hx h.symm
  · simp [triDirac]

/-- Player 1's payoff is linear in her strategy, with coefficients `triV1`. -/
theorem tri_payoff0_update (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ)
    (β' : triForm.InfoSet 0 → Fin 3 → ℝ) :
    triForm.behavPayoff tri_finite tri_h0 (triPay w) (update β 0 β') 0 =
      β' triS0 0 * triV1 w β 0 + β' triS0 1 * triV1 w β 1 + β' triS0 2 * triV1 w β 2 := by
  rw [tri_behavPayoff, update_self, update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  simp only [triV1, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]

/-- Player 2's payoff is linear in his strategy, with coefficients `triV2N`. -/
theorem tri_payoff1_update (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ)
    {β' : triForm.InfoSet 1 → Fin 3 → ℝ} (hβ' : triForm.IsBehavioral 1 β') :
    triForm.behavPayoff tri_finite tri_h0 (triPay w) (update β 1 β') 1 =
      β' triS1 0 * triV2N w β 0 + β' triS1 1 * triV2N w β 1 := by
  rw [tri_behavPayoff, update_self, update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  have hs := tri_beh1_sum hβ'
  simp only [triV2N]
  linear_combination (-(β 0 triS0 0 * w [0] 1)) * hs

/-- Player 2's conditional payoff at `{M, R}` is linear in his strategy, with coefficients
`triV2`. -/
theorem tri_cond1_update (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ)
    (μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ) (β' : triForm.InfoSet 1 → Fin 3 → ℝ) :
    condExpPayoff triForm tri_finite tri_h0 (triPay w) (update β 1 β') μ triS1 1 =
      β' triS1 0 * triV2 w μ 0 + β' triS1 1 * triV2 w μ 1 := by
  rw [tri_condExpPayoff1, update_self]
  simp only [triV2]
  ring

theorem tri_payoff0_eq (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ) :
    triForm.behavPayoff tri_finite tri_h0 (triPay w) β 0 =
      β 0 triS0 0 * triV1 w β 0 + β 0 triS0 1 * triV1 w β 1 + β 0 triS0 2 * triV1 w β 2 := by
  have e := tri_payoff0_update w β (β 0)
  rwa [update_eq_self] at e

theorem tri_payoff1_eq {β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ}
    (hβ : triForm.IsBehavioral 1 (β 1)) :
    triForm.behavPayoff tri_finite tri_h0 (triPay w) β 1 =
      β 1 triS1 0 * triV2N w β 0 + β 1 triS1 1 * triV2N w β 1 := by
  have e := tri_payoff1_update w β hβ
  rwa [update_eq_self] at e

theorem tri_cond1_eq (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ)
    (μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ) :
    condExpPayoff triForm tri_finite tri_h0 (triPay w) β μ triS1 1 =
      β 1 triS1 0 * triV2 w μ 0 + β 1 triS1 1 * triV2 w μ 1 := by
  have e := tri_cond1_update w β μ (β 1)
  rwa [update_eq_self] at e

/-- A behavioral strategy of player 1 cannot beat the best action. -/
theorem tri_le_of_pure0 {β' : triForm.InfoSet 0 → Fin 3 → ℝ} (hβ' : triForm.IsBehavioral 0 β')
    {v : Fin 3 → ℝ} {P : ℝ} (hv : ∀ a, v a ≤ P) :
    β' triS0 0 * v 0 + β' triS0 1 * v 1 + β' triS0 2 * v 2 ≤ P := by
  have hs := tri_beh0_sum hβ'
  have h0 := mul_le_mul_of_nonneg_left (hv 0) ((hβ' triS0).1 0)
  have h1 := mul_le_mul_of_nonneg_left (hv 1) ((hβ' triS0).1 1)
  have h2 := mul_le_mul_of_nonneg_left (hv 2) ((hβ' triS0).1 2)
  have e : P = (β' triS0 0 + β' triS0 1 + β' triS0 2) * P := by rw [hs, one_mul]
  linarith

/-- A behavioral strategy of player 2 cannot beat the best action. -/
theorem tri_le_of_pure1 {β' : triForm.InfoSet 1 → Fin 3 → ℝ} (hβ' : triForm.IsBehavioral 1 β')
    {v0 v1 P : ℝ} (h0 : v0 ≤ P) (h1 : v1 ≤ P) : β' triS1 0 * v0 + β' triS1 1 * v1 ≤ P := by
  have hs := tri_beh1_sum hβ'
  have e0 := mul_le_mul_of_nonneg_left h0 ((hβ' triS1).1 0)
  have e1 := mul_le_mul_of_nonneg_left h1 ((hβ' triS1).1 1)
  have e : P = (β' triS1 0 + β' triS1 1) * P := by rw [hs, one_mul]
  linarith

theorem tri_dirac_sum0 (a : Fin 3) (v : Fin 3 → ℝ) :
    triDirac a 0 * v 0 + triDirac a 1 * v 1 + triDirac a 2 * v 2 = v a := by
  fin_cases a <;> simp [triDirac]

/-- **Nash equilibria of the game form with payoffs `w`**: a behavioral profile is a Nash
equilibrium iff no pure action of either player does better. -/
theorem tri_isBehavNE_iff {β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ}
    (hβ : ∀ j, triForm.IsBehavioral j (β j)) :
    triForm.IsBehavNE tri_finite tri_h0 (triPay w) β ↔
      (∀ a, triV1 w β a ≤ triForm.behavPayoff tri_finite tri_h0 (triPay w) β 0) ∧
      (∀ x, x ≠ 2 → triV2N w β x ≤ triForm.behavPayoff tri_finite tri_h0 (triPay w) β 1) := by
  constructor
  · rintro ⟨-, h⟩
    refine ⟨fun a => ?_, fun x hx => ?_⟩
    · have := h 0 _ (tri_isBehavioral0_dirac a)
      rwa [tri_payoff0_update, tri_dirac_sum0] at this
    · have := h 1 _ (tri_isBehavioral1_dirac hx)
      rw [tri_payoff1_update w β (tri_isBehavioral1_dirac hx)] at this
      have e : triDirac x 0 * triV2N w β 0 + triDirac x 1 * triV2N w β 1 = triV2N w β x := by
        fin_cases x
        · simp [triDirac]
        · simp [triDirac]
        · exact absurd rfl hx
      rwa [e] at this
  · rintro ⟨h0, h1⟩
    refine ⟨hβ, fun i β' hβ' => ?_⟩
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [tri_payoff0_update]
      exact tri_le_of_pure0 hβ' h0
    · rw [tri_payoff1_update w β hβ']
      exact tri_le_of_pure1 hβ' (h1 0 (by decide)) (h1 1 (by decide))

/-- **Sequential rationality in the game form with payoffs `w`**: an assessment is sequentially
rational iff no pure action of player 1 does better at `{∅}` and no pure action of player 2
does better at `{M, R}` given his belief. -/
theorem tri_isSeqRational_iff {β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ}
    {μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ}
    (hA : IsAssessment triForm tri_finite β μ) :
    IsSeqRational triForm tri_finite tri_h0 (triPay w) β μ ↔
      (∀ a, triV1 w β a ≤ triForm.behavPayoff tri_finite tri_h0 (triPay w) β 0) ∧
      (∀ x, x ≠ 2 → triV2 w μ x ≤ β 1 triS1 0 * triV2 w μ 0 + β 1 triS1 1 * triV2 w μ 1) := by
  have hroot : μ 0 triS0 [] = 1 := hA.2.root triForm tri_finite triS0 tri_S0_eq
  have c0 : ∀ β'', condExpPayoff triForm tri_finite tri_h0 (triPay w) β'' μ triS0 0 =
      triForm.behavPayoff tri_finite tri_h0 (triPay w) β'' 0 := fun β'' => by
    rw [condExpPayoff_root triForm tri_finite tri_h0 _ β'' μ triS0 tri_S0_eq, hroot, one_mul]
  constructor
  · intro h
    refine ⟨fun a => ?_, fun x hx => ?_⟩
    · have := h 0 triS0 _ (tri_isBehavioral0_dirac a)
      rwa [c0, c0, tri_payoff0_update, tri_dirac_sum0] at this
    · have := h 1 triS1 _ (tri_isBehavioral1_dirac hx)
      rw [tri_cond1_update, tri_cond1_eq] at this
      have e : triDirac x 0 * triV2 w μ 0 + triDirac x 1 * triV2 w μ 1 = triV2 w μ x := by
        fin_cases x
        · simp [triDirac]
        · simp [triDirac]
        · exact absurd rfl hx
      rwa [e] at this
  · rintro ⟨h0, h1⟩ i S β' hβ'
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [tri_infoSet0 S, c0, c0, tri_payoff0_update]
      exact tri_le_of_pure0 hβ' h0
    · rw [tri_infoSet1 S, tri_cond1_update, tri_cond1_eq]
      exact tri_le_of_pure1 hβ' (h1 0 (by decide)) (h1 1 (by decide))

/-! #### Consistency -/

omit [DecidableEq A] [Fintype A] in
/-- Coordinates of a convergent sequence of behavioral profiles converge. -/
theorem tendsto_coord {βs : ℕ → (j : N) → F.InfoSet j → A → ℝ}
    {β : (j : N) → F.InfoSet j → A → ℝ} (h : Tendsto βs atTop (𝓝 β)) (j : N) (S : F.InfoSet j)
    (a : A) : Tendsto (fun n => βs n j S a) atTop (𝓝 (β j S a)) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h j) S) a

/-- The trembles `εₙ = 1 / (2 (n + 1))` used in the consistency sequences of this module. -/
noncomputable def seqEps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) / 2

theorem seqEps_pos (n : ℕ) : 0 < seqEps n := by
  unfold seqEps
  positivity

theorem seqEps_le_half (n : ℕ) : seqEps n ≤ 1 / 2 := by
  unfold seqEps
  have : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  linarith

theorem tendsto_seqEps : Tendsto seqEps atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  rw [zero_div] at this
  exact this

theorem tendsto_comp_seqEps {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun n => g (seqEps n)) atTop (𝓝 (g 0)) :=
  (hg.tendsto 0).comp tendsto_seqEps

/-- Bayes' rule at `{M, R}`: `μ(M) = β₁(M) / (β₁(M) + β₁(R))`. -/
theorem tri_bayesM (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ) :
    bayesBeliefs triForm tri_finite tri_h0 (triPay w) β 1 triS1 [1] =
      β 0 triS0 1 / (β 0 triS0 1 + β 0 triS0 2) := by
  simp only [bayesBeliefs, tri_infoFinset1]
  rw [Finset.sum_pair (by decide), tri_bo1, tri_bo1]

/-- Bayes' rule at `{M, R}`: `μ(R) = β₁(R) / (β₁(M) + β₁(R))`. -/
theorem tri_bayesR (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ) :
    bayesBeliefs triForm tri_finite tri_h0 (triPay w) β 1 triS1 [2] =
      β 0 triS0 2 / (β 0 triS0 1 + β 0 triS0 2) := by
  simp only [bayesBeliefs, tri_infoFinset1]
  rw [Finset.sum_pair (by decide), tri_bo1, tri_bo1]

/-- The trembles of the consistency sequence: player 1 trembles to `L, M, R` with weights
`1/3, (2/3) aₑ, (2/3) (1 - aₑ)` where `aₑ = (1 - ε) α + ε / 2` (strictly between `0` and `1`,
tending to `α`); player 2 trembles to `L, R` with weights `1/2, 1/2`. -/
noncomputable def triC (j : Fin 2) (e α : ℝ) (a : Fin 3) : ℝ :=
  if j = 0 then
    (if a = 0 then 1 / 3 else if a = 1 then 2 / 3 * ((1 - e) * α + e / 2)
      else 2 / 3 * (1 - ((1 - e) * α + e / 2)))
  else if a = 2 then 0 else 1 / 2

/-- The consistency sequence `βⁿ = (1 - εₙ) β + εₙ c(εₙ)` (completely mixed, `→ β`, with Bayes
belief `μⁿ(M) → α` when `{M, R}` is not reached). -/
noncomputable def triSeq (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ) (α : ℝ) (n : ℕ) :
    (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ :=
  fun j S a => (1 - seqEps n) * β j S a + seqEps n * triC j (seqEps n) α a

theorem continuous_triC (j : Fin 2) (α : ℝ) (a : Fin 3) : Continuous fun e => triC j e α a := by
  unfold triC
  split_ifs <;> fun_prop

theorem triC_sum (j : Fin 2) (e α : ℝ) : ∑ a, triC j e α a = 1 := by
  rw [Fin.sum_univ_three]
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · simp only [triC, ↓reduceIte, Fin.isValue, one_ne_zero, Fin.reduceEq]
    ring
  · simp only [triC, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.reduceEq]
    norm_num

theorem triC_nonneg (j : Fin 2) {e α : ℝ} (he0 : 0 < e) (he1 : e ≤ 1 / 2) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (a : Fin 3) : 0 ≤ triC j e α a := by
  unfold triC
  split_ifs <;> nlinarith

theorem triC_pos {j : Fin 2} {e α : ℝ} (he0 : 0 < e) (he1 : e ≤ 1 / 2) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {a : Fin 3} (ha : j = 0 ∨ a ≠ 2) : 0 < triC j e α a := by
  unfold triC
  split_ifs with h1 h2 h3 h4
  · norm_num
  · nlinarith
  · nlinarith
  · rcases ha with ha | ha
    · exact absurd ha h1
    · exact absurd h4 ha
  · norm_num

theorem tri_triSeq_completelyMixed {β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ}
    (hβ : ∀ j, triForm.IsBehavioral j (β j)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ) :
    IsCompletelyMixed triForm (triSeq β α n) := by
  have he0 := seqEps_pos n
  have he1 := seqEps_le_half n
  refine ⟨fun j S => ⟨fun a => ?_, fun a ha => ?_, ?_⟩, fun j S a ha => ?_⟩
  · exact add_nonneg (mul_nonneg (by linarith) ((hβ j S).1 a))
      (mul_nonneg he0.le (triC_nonneg j he0 he1 hα0 hα1 a))
  · rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · obtain rfl := tri_infoSet0 S
      exact absurd (tri_actionsAt0 a) ha
    · obtain rfl := tri_infoSet1 S
      have h2 : a = 2 := by
        by_contra h
        exact ha ((tri_actionsAt1 a).mpr h)
      subst h2
      simp only [triSeq, triC, tri_beh1_two (hβ 1), Fin.isValue, one_ne_zero, ↓reduceIte,
        mul_zero, add_zero]
  · simp only [triSeq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (hβ j S).2.2, triC_sum]
    ring
  · refine add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) ((hβ j S).1 a))
      (mul_pos he0 (triC_pos he0 he1 hα0 hα1 ?_))
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · exact Or.inl rfl
    · obtain rfl := tri_infoSet1 S
      exact Or.inr ((tri_actionsAt1 a).mp ha)

theorem tri_triSeq_tendsto (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ) (α : ℝ) :
    Tendsto (triSeq β α) atTop (𝓝 β) := by
  refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun S => tendsto_pi_nhds.mpr
    fun a => ?_
  have := tendsto_comp_seqEps (g := fun e => (1 - e) * β j S a + e * triC j e α a)
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul (continuous_triC j α a)))
  simp only [sub_zero, one_mul, zero_mul, add_zero] at this
  exact this

/-- **Consistency in the game form of Figures 219.1-227.1.** An assessment is consistent iff,
when player 2's information set is reached (`β₁(M) + β₁(R) > 0`), his belief is given by
Bayes' rule, `μ(M) = β₁(M) / (β₁(M) + β₁(R))`; when it is not reached every belief is
consistent (the sequence `triSeq`). -/
theorem tri_isConsistent_iff {β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ}
    {μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ}
    (hA : IsAssessment triForm tri_finite β μ) :
    IsConsistentAssessment triForm tri_finite tri_h0 (triPay w) β μ ↔
      (0 < β 0 triS0 1 + β 0 triS0 2 →
        μ 1 triS1 [1] * (β 0 triS0 1 + β 0 triS0 2) = β 0 triS0 1) := by
  have hsum : μ 1 triS1 [1] + μ 1 triS1 [2] = 1 := by
    have := (hA.2 1 triS1).2
    rwa [tri_infoFinset1, Finset.sum_pair (by decide)] at this
  constructor
  · rintro ⟨βs, -, hT, hB⟩ hpos
    have h1 := hB 1 triS1 [1] (tri_mem_S1.mpr (Or.inl rfl))
    simp only [tri_bayesM] at h1
    have hlim := (tendsto_coord triForm hT 0 triS0 1).div
      ((tendsto_coord triForm hT 0 triS0 1).add (tendsto_coord triForm hT 0 triS0 2)) hpos.ne'
    rw [tendsto_nhds_unique h1 hlim]
    field_simp
  · intro hcons
    have hα0 : 0 ≤ μ 1 triS1 [1] := (hA.2 1 triS1).1 [1] (tri_mem_S1.mpr (Or.inl rfl))
    have hα1 : μ 1 triS1 [1] ≤ 1 := by
      have := (hA.2 1 triS1).1 [2] (tri_mem_S1.mpr (Or.inr rfl))
      linarith
    refine ⟨triSeq β (μ 1 triS1 [1]), tri_triSeq_completelyMixed hA.1 hα0 hα1,
      tri_triSeq_tendsto β _, fun j S h hh => ?_⟩
    have hT := tri_triSeq_tendsto β (μ 1 triS1 [1])
    have hb1 := (hA.1 0 triS0).1 1
    have hb2 := (hA.1 0 triS0).1 2
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · obtain rfl := tri_infoSet0 S
      rw [tri_S0_eq, Set.mem_singleton_iff] at hh
      subst hh
      simp only [bayesBeliefs_root triForm tri_finite tri_h0 _ _ triS0 tri_S0_eq,
        hA.2.root triForm tri_finite triS0 tri_S0_eq]
      exact tendsto_const_nhds
    · obtain rfl := tri_infoSet1 S
      by_cases hpos : 0 < β 0 triS0 1 + β 0 triS0 2
      · have hα : μ 1 triS1 [1] = β 0 triS0 1 / (β 0 triS0 1 + β 0 triS0 2) := by
          rw [eq_div_iff hpos.ne']
          exact hcons hpos
        have hden := (tendsto_coord triForm hT 0 triS0 1).add (tendsto_coord triForm hT 0 triS0 2)
        rcases tri_mem_S1.mp hh with rfl | rfl
        · simp only [tri_bayesM]
          have key := (tendsto_coord triForm hT 0 triS0 1).div hden hpos.ne'
          rw [← hα] at key
          exact key
        · simp only [tri_bayesR]
          have hβ' : μ 1 triS1 [2] = β 0 triS0 2 / (β 0 triS0 1 + β 0 triS0 2) := by
            rw [eq_div_iff hpos.ne']
            rw [eq_div_iff hpos.ne'] at hα
            linear_combination (-1 : ℝ) * hα + (β 0 triS0 1 + β 0 triS0 2) * hsum
          have key := (tendsto_coord triForm hT 0 triS0 2).div hden hpos.ne'
          rw [← hβ'] at key
          exact key
      · have e1 : β 0 triS0 1 = 0 := by linarith
        have e2 : β 0 triS0 2 = 0 := by linarith
        have ha := tendsto_comp_seqEps (g := fun e => (1 - e) * μ 1 triS1 [1] + e / 2)
          (by fun_prop)
        simp only [sub_zero, one_mul, zero_div, add_zero] at ha
        rcases tri_mem_S1.mp hh with rfl | rfl
        · simp only [tri_bayesM]
          refine ha.congr fun n => ?_
          have he := (seqEps_pos n).ne'
          simp only [triSeq, triC, e1, e2, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq,
            mul_zero, zero_add]
          field_simp
          ring
        · simp only [tri_bayesR]
          have ha' := ha.const_sub 1
          rw [show (1 : ℝ) - μ 1 triS1 [1] = μ 1 triS1 [2] by linarith] at ha'
          refine ha'.congr fun n => ?_
          have he := (seqEps_pos n).ne'
          simp only [triSeq, triC, e1, e2, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq,
            mul_zero, zero_add]
          field_simp
          ring

/-- **Sequential equilibria of the game form of Figures 219.1-227.1**: an assessment is a
sequential equilibrium iff it is sequentially rational (no profitable pure deviation, at `{∅}`
and at `{M, R}`) and Bayes' rule holds at `{M, R}` when it is reached. -/
theorem tri_isSeqEquilibrium_iff (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ)
    (μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ) :
    IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w) β μ ↔
      IsAssessment triForm tri_finite β μ ∧
      ((∀ a, triV1 w β a ≤ triForm.behavPayoff tri_finite tri_h0 (triPay w) β 0) ∧
        (∀ x, x ≠ 2 → triV2 w μ x ≤ β 1 triS1 0 * triV2 w μ 0 + β 1 triS1 1 * triV2 w μ 1)) ∧
      (0 < β 0 triS0 1 + β 0 triS0 2 →
        μ 1 triS1 [1] * (β 0 triS0 1 + β 0 triS0 2) = β 0 triS0 1) :=
  ⟨fun h => ⟨h.1, (tri_isSeqRational_iff w h.1).mp h.2.1, (tri_isConsistent_iff w h.1).mp h.2.2⟩,
    fun ⟨hA, h1, h2⟩ => ⟨hA, (tri_isSeqRational_iff w hA).mpr h1,
      (tri_isConsistent_iff w hA).mpr h2⟩⟩

/-! #### Profiles and beliefs given by vectors -/

/-- The behavioral profile in which player 1 uses `p` and player 2 uses `q`. -/
noncomputable def triProf (p q : Fin 3 → ℝ) : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ :=
  fun j _ a => if j = 0 then p a else q a

/-- The belief system in which player 2 assigns probability `α` to `M` (and `1 - α` to `R`). -/
noncomputable def triBel (α : ℝ) : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ :=
  fun j _ h => if j = 0 then 1 else if h = [1] then α else 1 - α

theorem tri_infoFinset0 : infoFinset triForm tri_finite triS0.1 = {[]} := by
  ext h
  rw [mem_infoFinset, tri_S0_eq]
  simp

theorem triDirac_nonneg (a b : Fin 3) : 0 ≤ triDirac a b := by
  unfold triDirac
  split_ifs <;> norm_num

theorem triDirac_sum (a : Fin 3) : triDirac a 0 + triDirac a 1 + triDirac a 2 = 1 := by
  fin_cases a <;> simp [triDirac]

theorem tri_isBehavioral_prof {p q : Fin 3 → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hps : p 0 + p 1 + p 2 = 1) (hq : ∀ a, 0 ≤ q a) (hq2 : q 2 = 0) (hqs : q 0 + q 1 = 1) :
    ∀ j, triForm.IsBehavioral j (triProf p q j) := by
  intro j S
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · refine ⟨fun a => hp a, fun a ha => ?_, ?_⟩
    · rw [tri_infoSet0 S] at ha
      exact absurd (tri_actionsAt0 a) ha
    · simp only [triProf, ↓reduceIte, Fin.sum_univ_three]
      exact hps
  · refine ⟨fun a => hq a, fun a ha => ?_, ?_⟩
    · rw [tri_infoSet1 S, tri_actionsAt1, not_not] at ha
      subst ha
      simpa [triProf] using hq2
    · simp only [triProf, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.sum_univ_three, hq2,
        add_zero]
      exact hqs

theorem tri_isBeliefs_bel {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsBeliefs triForm tri_finite (triBel α) := by
  intro j S
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · obtain rfl := tri_infoSet0 S
    refine ⟨fun h _ => by simp [triBel], ?_⟩
    rw [tri_infoFinset0, Finset.sum_singleton]
    simp [triBel]
  · obtain rfl := tri_infoSet1 S
    refine ⟨fun h hh => ?_, ?_⟩
    · rcases tri_mem_S1.mp hh with rfl | rfl
      · simpa [triBel] using hα0
      · simp [triBel]
        linarith
    · rw [tri_infoFinset1, Finset.sum_pair (by decide)]
      simp [triBel]

theorem tri_isAssessment_prof {p q : Fin 3 → ℝ} {α : ℝ} (hp : ∀ a, 0 ≤ p a)
    (hps : p 0 + p 1 + p 2 = 1) (hq : ∀ a, 0 ≤ q a) (hq2 : q 2 = 0) (hqs : q 0 + q 1 = 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsAssessment triForm tri_finite (triProf p q) (triBel α) :=
  ⟨tri_isBehavioral_prof hp hps hq hq2 hqs, tri_isBeliefs_bel hα0 hα1⟩

theorem tri_isCompletelyMixed_prof {p q : Fin 3 → ℝ} (hp : ∀ a, 0 < p a)
    (hps : p 0 + p 1 + p 2 = 1) (hq0 : 0 < q 0) (hq1 : 0 < q 1) (hq2 : q 2 = 0)
    (hqs : q 0 + q 1 = 1) : IsCompletelyMixed triForm (triProf p q) := by
  have hq : ∀ a, 0 ≤ q a := fun a => by
    fin_cases a
    · exact hq0.le
    · exact hq1.le
    · exact hq2.ge
  refine ⟨tri_isBehavioral_prof (fun a => (hp a).le) hps hq hq2 hqs, fun j S a ha => ?_⟩
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · simpa [triProf] using hp a
  · rw [tri_infoSet1 S, tri_actionsAt1] at ha
    simp only [triProf, Fin.isValue, one_ne_zero, ↓reduceIte]
    fin_cases a
    · exact hq0
    · exact hq1
    · exact absurd rfl ha

theorem tri_tendsto_prof {p q : ℕ → Fin 3 → ℝ} {p₀ q₀ : Fin 3 → ℝ}
    (hp : ∀ a, Tendsto (fun n => p n a) atTop (𝓝 (p₀ a)))
    (hq : ∀ a, Tendsto (fun n => q n a) atTop (𝓝 (q₀ a))) :
    Tendsto (fun n => triProf (p n) (q n)) atTop (𝓝 (triProf p₀ q₀)) := by
  refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun S => tendsto_pi_nhds.mpr
    fun a => ?_
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · simpa [triProf] using hp a
  · simpa [triProf] using hq a

theorem tri_beliefs_sum {μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ}
    (hμ : IsBeliefs triForm tri_finite μ) : μ 1 triS1 [1] + μ 1 triS1 [2] = 1 := by
  have := (hμ 1 triS1).2
  rwa [tri_infoFinset1, Finset.sum_pair (by decide)] at this

theorem tri_beliefs_nonneg {μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ}
    (hμ : IsBeliefs triForm tri_finite μ) :
    0 ≤ μ 1 triS1 [1] ∧ 0 ≤ μ 1 triS1 [2] :=
  ⟨(hμ 1 triS1).1 _ (tri_mem_S1.mpr (Or.inl rfl)), (hμ 1 triS1).1 _ (tri_mem_S1.mpr (Or.inr rfl))⟩

/-! ### Figure 219.1 -/

/-- The payoffs of Figure 219.1: `L` gives `(2, 2)`; `(M, L)` `(3, 1)`, `(M, R)` `(0, 0)`,
`(R, L)` `(0, 2)`, `(R, R)` `(1, 1)`. -/
def w219 : List (Fin 3) → Fin 2 → ℝ
  | [0] => fun _ => 2
  | [1, 0] => fun i => if i = 0 then 3 else 1
  | [2, 0] => fun i => if i = 0 then 0 else 2
  | [2, 1] => fun _ => 1
  | _ => fun _ => 0

/-- The profile `(L, R)`: player 1 chooses `L`, player 2 chooses `R`. -/
noncomputable abbrev triLR : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ :=
  triProf (triDirac 0) (triDirac 1)

/-- The profile `(M, L)`. -/
noncomputable abbrev triML : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ :=
  triProf (triDirac 1) (triDirac 0)

theorem triLR_isBehavioral : ∀ j, triForm.IsBehavioral j (triLR j) :=
  tri_isBehavioral_prof (triDirac_nonneg 0) (triDirac_sum 0) (triDirac_nonneg 1)
    (by simp [triDirac]) (by simp [triDirac])

theorem triML_isBehavioral : ∀ j, triForm.IsBehavioral j (triML j) :=
  tri_isBehavioral_prof (triDirac_nonneg 1) (triDirac_sum 1) (triDirac_nonneg 0)
    (by simp [triDirac]) (by simp [triDirac])

/-- Under `(L, R)` player 2's information set `{M, R}` is reached with probability zero (for any
payoffs). -/
theorem triLR_unreached (w' : List (Fin 3) → Fin 2 → ℝ) :
    ∀ h ∈ triS1.1, triForm.behavOutcome tri_finite tri_h0 (triPay w') triLR h = 0 := by
  intro h hh
  rcases tri_mem_S1.mp hh with rfl | rfl <;> simp [tri_bo1, triProf, triDirac]

/-- **Claim** (O&R, §12.1, p. 219). In the game of Figure 219.1, `(L, R)` is a Nash equilibrium
and, if player 1 adheres to it, player 2's information set is not reached. -/
theorem claim_12_1_b :
    triForm.IsBehavNE tri_finite tri_h0 (triPay w219) triLR ∧
      ∀ h ∈ triS1.1, triForm.behavOutcome tri_finite tri_h0 (triPay w219) triLR h = 0 := by
  refine ⟨(tri_isBehavNE_iff w219 triLR_isBehavioral).mpr ⟨fun a => ?_, fun x hx => ?_⟩,
    triLR_unreached w219⟩
  · rw [tri_behavPayoff]
    fin_cases a <;> norm_num [triV1, triProf, triDirac, w219]
  · rw [tri_behavPayoff]
    fin_cases x <;> first | exact absurd rfl hx | norm_num [triV2N, triProf, triDirac, w219]

/-- **Claim** (O&R, §12.1, p. 220). In Figure 219.1, at player 2's information set `R` is worse
than `L` whatever player 2 believes (`L` is better after `M` and after `R`); hence `(L, R)` with
any belief system is not sequentially rational (it fails optimality at player 2's information
set), while the Nash equilibrium `(M, L)`, with the belief `μ(M) = 1` derived from it, is
sequentially rational, indeed a sequential equilibrium. -/
theorem claim_12_1_c :
    (∀ μ, IsBeliefs triForm tri_finite μ → triV2 w219 μ 1 < triV2 w219 μ 0) ∧
    (∀ μ, IsAssessment triForm tri_finite triLR μ →
      ¬ IsSeqRational triForm tri_finite tri_h0 (triPay w219) triLR μ) ∧
    triForm.IsBehavNE tri_finite tri_h0 (triPay w219) triML ∧
    IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w219) triML (triBel 1) := by
  have hlt : ∀ μ, IsBeliefs triForm tri_finite μ → triV2 w219 μ 1 < triV2 w219 μ 0 := by
    intro μ hμ
    have hs := tri_beliefs_sum hμ
    have hn := tri_beliefs_nonneg hμ
    simp only [triV2, w219]
    norm_num
    linarith
  refine ⟨hlt, fun μ hA hSR => ?_, ?_, ?_⟩
  · have h := ((tri_isSeqRational_iff w219 hA).mp hSR).2 0 (by decide)
    have := hlt μ hA.2
    simp only [triProf, triDirac, Fin.isValue, one_ne_zero, ↓reduceIte, zero_mul,
      zero_add, one_mul, zero_ne_one] at h
    linarith
  · refine (tri_isBehavNE_iff w219 triML_isBehavioral).mpr ⟨fun a => ?_, fun x hx => ?_⟩
    · rw [tri_behavPayoff]
      fin_cases a <;> norm_num [triV1, triProf, triDirac, w219]
    · rw [tri_behavPayoff]
      fin_cases x <;> first | exact absurd rfl hx | norm_num [triV2N, triProf, triDirac, w219]
  · refine (tri_isSeqEquilibrium_iff w219 _ _).mpr ⟨tri_isAssessment_prof (triDirac_nonneg 1)
      (triDirac_sum 1) (triDirac_nonneg 0) (by simp [triDirac]) (by simp [triDirac]) zero_le_one
      le_rfl, ⟨fun a => ?_, fun x hx => ?_⟩, fun _ => ?_⟩
    · rw [tri_behavPayoff]
      fin_cases a <;> norm_num [triV1, triProf, triDirac, w219]
    · fin_cases x <;> first | exact absurd rfl hx |
        norm_num [triV2, triProf, triDirac, triBel, w219]
    · norm_num [triProf, triDirac, triBel]

/-! ### Figure 220.1 -/

/-- Player 2's optimality at `{M, R}` (against all his behavioral strategies) reduces to his two
actions. -/
theorem tri_opt1_iff (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ)
    (μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ) :
    (∀ β', triForm.IsBehavioral 1 β' →
      condExpPayoff triForm tri_finite tri_h0 (triPay w) (update β 1 β') μ triS1 1 ≤
        condExpPayoff triForm tri_finite tri_h0 (triPay w) β μ triS1 1) ↔
      triV2 w μ 0 ≤ condExpPayoff triForm tri_finite tri_h0 (triPay w) β μ triS1 1 ∧
        triV2 w μ 1 ≤ condExpPayoff triForm tri_finite tri_h0 (triPay w) β μ triS1 1 := by
  constructor
  · intro h
    have h0 := h _ (tri_isBehavioral1_dirac (by decide : (0 : Fin 3) ≠ 2))
    have h1 := h _ (tri_isBehavioral1_dirac (by decide : (1 : Fin 3) ≠ 2))
    rw [tri_cond1_update] at h0 h1
    simp only [triDirac, Fin.isValue, ↓reduceIte, one_mul, zero_ne_one, zero_mul, add_zero,
      one_ne_zero, zero_add] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ β' hβ'
    rw [tri_cond1_update]
    exact tri_le_of_pure1 hβ' h0 h1

/-- The payoffs of Figure 220.1: as in Figure 219.1 except `(M, R)`, which gives `(0, 2)`. -/
def w220 : List (Fin 3) → Fin 2 → ℝ
  | [0] => fun _ => 2
  | [1, 0] => fun i => if i = 0 then 3 else 1
  | [1, 1] => fun i => if i = 0 then 0 else 2
  | [2, 0] => fun i => if i = 0 then 0 else 2
  | [2, 1] => fun _ => 1
  | _ => fun _ => 0

/-- **Claim** (O&R, §12.1, p. 220). In the game of Figure 220.1, `(L, R)` is a Nash equilibrium
in which player 2's information set is not reached. -/
theorem claim_12_1_e :
    triForm.IsBehavNE tri_finite tri_h0 (triPay w220) triLR ∧
      ∀ h ∈ triS1.1, triForm.behavOutcome tri_finite tri_h0 (triPay w220) triLR h = 0 := by
  refine ⟨(tri_isBehavNE_iff w220 triLR_isBehavioral).mpr ⟨fun a => ?_, fun x hx => ?_⟩,
    triLR_unreached w220⟩
  · rw [tri_behavPayoff]
    fin_cases a <;> norm_num [triV1, triProf, triDirac, w220]
  · rw [tri_behavPayoff]
    fin_cases x <;> first | exact absurd rfl hx | norm_num [triV2N, triProf, triDirac, w220]

/-- **Claim** (O&R, §12.1, p. 220). In Figure 220.1, player 2's optimal action at his
information set depends on his belief: `R` is optimal (among all his behavioral strategies) iff
he assigns probability at least `1/2` to `M`, and `L` is optimal iff he assigns probability at
most `1/2` to `M` (his expected payoffs are `1 + μ(M)` and `2 - μ(M)`). -/
theorem claim_12_1_f {β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ}
    (hβ : triForm.IsBehavioral 1 (β 1)) {μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ}
    (hμ : IsBeliefs triForm tri_finite μ) :
    (β 1 triS1 1 = 1 →
      ((∀ β', triForm.IsBehavioral 1 β' →
        condExpPayoff triForm tri_finite tri_h0 (triPay w220) (update β 1 β') μ triS1 1 ≤
          condExpPayoff triForm tri_finite tri_h0 (triPay w220) β μ triS1 1) ↔
        1 / 2 ≤ μ 1 triS1 [1])) ∧
    (β 1 triS1 0 = 1 →
      ((∀ β', triForm.IsBehavioral 1 β' →
        condExpPayoff triForm tri_finite tri_h0 (triPay w220) (update β 1 β') μ triS1 1 ≤
          condExpPayoff triForm tri_finite tri_h0 (triPay w220) β μ triS1 1) ↔
        μ 1 triS1 [1] ≤ 1 / 2)) := by
  have hs := tri_beliefs_sum hμ
  have hb := tri_beh1_sum hβ
  have v0 : triV2 w220 μ 0 = 2 - μ 1 triS1 [1] := by
    simp only [triV2, w220]
    norm_num
    linarith
  have v1 : triV2 w220 μ 1 = 1 + μ 1 triS1 [1] := by
    simp only [triV2, w220]
    norm_num
    linarith
  refine ⟨fun hR => ?_, fun hL => ?_⟩
  · rw [tri_opt1_iff, tri_cond1_eq, v0, v1, hR, show β 1 triS1 0 = 0 by linarith]
    constructor
    · rintro ⟨h0, -⟩
      linarith
    · intro h
      constructor <;> linarith
  · rw [tri_opt1_iff, tri_cond1_eq, v0, v1, hL, show β 1 triS1 1 = 0 by linarith]
    constructor
    · rintro ⟨-, h1⟩
      linarith
    · intro h
      constructor <;> linarith

/-- **Claim** (O&R, §12.1, p. 220). In Figure 220.1 player 2's belief cannot be derived from
`(L, R)`: his information set has probability zero, and Bayes' rule (with `0/0 = 0`) gives no
probability distribution on it. -/
theorem claim_12_1_g :
    (∀ h ∈ triS1.1, triForm.behavOutcome tri_finite tri_h0 (triPay w220) triLR h = 0) ∧
      ¬ IsBeliefs triForm tri_finite
        (bayesBeliefs triForm tri_finite tri_h0 (triPay w220) triLR) := by
  refine ⟨triLR_unreached w220, fun h => ?_⟩
  have := (h 1 triS1).2
  rw [tri_infoFinset1, Finset.sum_pair (by decide), tri_bayesM, tri_bayesR] at this
  norm_num [triProf, triDirac] at this

/-- **Claim** (O&R, §12.1, p. 221). Consistency with strategies in Figure 220.1: if player 1's
strategy gives positive probability to `M` or `R`, Bayes' rule gives player 2's belief
`μ(M) = β₁(M) / (β₁(M) + β₁(R))`; so `(M, L)` is not supported by the belief that `R` occurred:
every consistent assessment with profile `(M, L)` has `μ(M) = 1`, although `(M, L)` with the
belief `μ(R) = 1` is sequentially rational. -/
theorem claim_12_1_k :
    (∀ β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ, 0 < β 0 triS0 1 + β 0 triS0 2 →
      bayesBeliefs triForm tri_finite tri_h0 (triPay w220) β 1 triS1 [1] =
        β 0 triS0 1 / (β 0 triS0 1 + β 0 triS0 2)) ∧
    (∀ μ, IsAssessment triForm tri_finite triML μ →
      IsConsistentAssessment triForm tri_finite tri_h0 (triPay w220) triML μ →
        μ 1 triS1 [1] = 1) ∧
    IsSeqRational triForm tri_finite tri_h0 (triPay w220) triML (triBel 0) ∧
    ¬ IsConsistentAssessment triForm tri_finite tri_h0 (triPay w220) triML (triBel 0) := by
  have hA0 : IsAssessment triForm tri_finite triML (triBel 0) :=
    tri_isAssessment_prof (triDirac_nonneg 1) (triDirac_sum 1) (triDirac_nonneg 0)
      (by simp [triDirac]) (by simp [triDirac]) le_rfl zero_le_one
  have key : ∀ μ, IsAssessment triForm tri_finite triML μ →
      IsConsistentAssessment triForm tri_finite tri_h0 (triPay w220) triML μ →
        μ 1 triS1 [1] = 1 := by
    intro μ hA hC
    have := (tri_isConsistent_iff w220 hA).mp hC (by norm_num [triProf, triDirac])
    norm_num [triProf, triDirac] at this
    exact this
  refine ⟨fun β _ => tri_bayesM w220 β, key, ?_, fun hC => ?_⟩
  · refine (tri_isSeqRational_iff w220 hA0).mpr ⟨fun a => ?_, fun x hx => ?_⟩
    · rw [tri_behavPayoff]
      fin_cases a <;> norm_num [triV1, triProf, triDirac, w220]
    · fin_cases x <;> first | exact absurd rfl hx |
        norm_num [triV2, triProf, triDirac, triBel, w220]
  · have := key _ hA0 hC
    norm_num [triBel] at this

/-- **Claim** (O&R, §12.2, p. 225). In Figure 220.1 the assessment `(β, μ)` with `β₁(L) = 1`,
`β₂(R) = 1` and `μ({M, R})(M) = α` is consistent for every `α ∈ [0, 1]`. (The book's sequence
is not completely mixed for `α ∈ {0, 1}`, `claim_12_2_n_printed_false`; the proof uses the
corrected sequence `triSeq`, player 1 trembling to `M` and `R` with weights `(2/3) aₑ` and
`(2/3) (1 - aₑ)`, `aₑ = (1 - ε) α + ε / 2 ∈ (0, 1)`, through `tri_isConsistent_iff`.) -/
theorem claim_12_2_n {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsConsistentAssessment triForm tri_finite tri_h0 (triPay w220) triLR (triBel α) :=
  (tri_isConsistent_iff w220 (tri_isAssessment_prof (triDirac_nonneg 0) (triDirac_sum 0)
    (triDirac_nonneg 1) (by simp [triDirac]) (by simp [triDirac]) hα0 hα1)).mpr
    fun h => absurd h (by norm_num [triProf, triDirac])

/-- The book's sequence for Figure 220.1 (p. 225): `β₁ᵉ = (1 - ε, αε, (1 - α)ε)`,
`β₂ᵉ = (ε, 1 - ε)`. -/
noncomputable def fig220Printed (α ε : ℝ) : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ :=
  triProf (fun a => if a = 0 then 1 - ε else if a = 1 then α * ε else (1 - α) * ε)
    (fun a => if a = 0 then ε else if a = 1 then 1 - ε else 0)

/-- **Claim** (O&R, §12.2, p. 225), the printed sequence. For `α = 1` (in the range `α ≥ 1/2`
of the claim) and for `α = 0` the book's `β₁ᵉ = (1 - ε, αε, (1 - α)ε)` gives probability zero
to `R`, resp. `M`, so it is not completely mixed for any `ε`. -/
theorem claim_12_2_n_printed_false :
    ((1 : ℝ) ∈ Set.Icc (1 / 2) 1 ∧ ∀ ε, ¬ IsCompletelyMixed triForm (fig220Printed 1 ε)) ∧
      ∀ ε, ¬ IsCompletelyMixed triForm (fig220Printed 0 ε) := by
  refine ⟨⟨⟨by norm_num, le_rfl⟩, fun ε h => ?_⟩, fun ε h => ?_⟩
  · have := h.2 0 triS0 2 (tri_actionsAt0 2)
    norm_num [fig220Printed, triProf] at this
  · have := h.2 0 triS0 1 (tri_actionsAt0 1)
    norm_num [fig220Printed, triProf] at this

/-- **Claim** (O&R, §12.2, p. 225), the printed sequence for `0 < α < 1`: there it is
completely mixed (for `0 < ε < 1`) and Bayes' rule gives exactly `μᵉ(M) = α`. -/
theorem claim_12_2_n_printed_interior {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    IsCompletelyMixed triForm (fig220Printed α ε) ∧
      bayesBeliefs triForm tri_finite tri_h0 (triPay w220) (fig220Printed α ε) 1 triS1 [1] =
        α := by
  refine ⟨tri_isCompletelyMixed_prof (fun a => ?_) ?_ (by simpa using hε0) ?_ (by simp)
    (by simp), ?_⟩
  · fin_cases a
    · simpa using hε1
    · simpa using mul_pos hα0 hε0
    · simpa using mul_pos (sub_pos.mpr hα1) hε0
  · simp
    ring
  · simpa using hε1
  · rw [tri_bayesM]
    simp only [fig220Printed, triProf, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]
    field_simp
    ring

/-- **Claim** (O&R, §12.2, p. 225). In Figure 220.1 the consistent assessment `((L, R), μ)` with
`μ(M) = α ∈ [0, 1]` is sequentially rational iff `α ≥ 1/2`; so it is a sequential equilibrium
iff `α ≥ 1/2` (the book: "for `α ≥ 1/2`"). -/
theorem claim_12_2_o {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (IsSeqRational triForm tri_finite tri_h0 (triPay w220) triLR (triBel α) ↔ 1 / 2 ≤ α) ∧
    (IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w220) triLR (triBel α) ↔ 1 / 2 ≤ α) := by
  have hA : IsAssessment triForm tri_finite triLR (triBel α) :=
    tri_isAssessment_prof (triDirac_nonneg 0) (triDirac_sum 0) (triDirac_nonneg 1)
      (by simp [triDirac]) (by simp [triDirac]) hα0 hα1
  have hSR : IsSeqRational triForm tri_finite tri_h0 (triPay w220) triLR (triBel α) ↔
      1 / 2 ≤ α := by
    rw [tri_isSeqRational_iff w220 hA]
    constructor
    · rintro ⟨-, h⟩
      have := h 0 (by decide)
      norm_num [triV2, triProf, triDirac, triBel, w220] at this
      linarith
    · intro h
      refine ⟨fun a => ?_, fun x hx => ?_⟩
      · rw [tri_behavPayoff]
        fin_cases a <;> norm_num [triV1, triProf, triDirac, w220]
      · fin_cases x
        · norm_num [triV2, triProf, triDirac, triBel, w220]
          linarith
        · norm_num [triV2, triProf, triDirac, triBel, w220]
        · exact absurd rfl hx
  exact ⟨hSR, ⟨fun h => hSR.mp h.2.1, fun h => ⟨hA, hSR.mpr h, claim_12_2_n hα0 hα1⟩⟩⟩
end OR.SequentialEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercise 226.1 and Example 226.2 (O&R §12.2, pp. 226-227)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.2, pp. 226-227.

* **Exercise 226.1** (`w226`, on the game form `triForm` of `Examples`): `exercise_226_1` gives
  the set of sequential equilibria of Figure 226.1: (i) `β₁ = M`, `β₂ = L`, `μ(M) = 1`;
  (ii) `β₁ = L`, `β₂ = R`, `μ(M) ≤ 1/2`; (iii) `β₁ = L`, `0 < β₂(L) ≤ 3/5`, `μ(M) = 1/2`.
* **Example 226.2**, the top game `Γ₁` (`w227` on `triForm`): `example_226_2_gamma1`
  (`β₁ = L`, `β₂ = L`, `μ(R) = 0` is a sequential equilibrium with payoffs `(3, 3)`) and
  `example_226_2_sequence` (the printed sequence `β₁ᵉ = (1 - ε - ε², ε, ε²)`,
  `β₂ᵉ = (1 - ε, ε)` verifies its consistency).
* **Example 226.2**, the bottom game `Γ₂` (`coalG2Form`): `example_226_2_gamma2` (in every
  sequential equilibrium player 1 plays `R` at her second information set, player 2 believes
  `(C, R)`, plays `R`, player 1 plays `C`; the payoffs are `(5, 1)`) and
  `example_226_2_gamma2_exists` (`((C, R), R)` with `μ(C, R) = 1` is one).
* **Coalescing** (§11.2, project 10's `IsCoalescing`): `example_226_2_coalescing` (`Γ₁`,
  written `coalG1Form` on the actions `Fin 2 ⊕ Fin 2`, is `Γ₂` with player 1's moves coalesced)
  and `example_226_2_iso` (`coalG1Form` is `triForm` with payoffs `w227` up to renaming the
  actions). So sequential equilibrium is not invariant to coalescing of moves.
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation Function Filter Topology

/-! ### Exercise 226.1 (Figure 226.1) -/

theorem fin3_forall_iff {P : Fin 3 → Prop} : (∀ a, P a) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ a => by fin_cases a <;> assumption⟩

theorem fin3_forall_ne_two_iff {P : Fin 3 → Prop} : (∀ x, x ≠ 2 → P x) ↔ P 0 ∧ P 1 :=
  ⟨fun h => ⟨h 0 (by decide), h 1 (by decide)⟩, fun ⟨h0, h1⟩ x hx => by
    fin_cases x
    · exact h0
    · exact h1
    · exact absurd rfl hx⟩

/-- The payoffs of Figure 226.1: `L` gives `(1, 1)`; `(M, L)` `(3, 1)`, `(M, R)` `(-2, 0)`,
`(R, L)` `(2, 0)`, `(R, R)` `(-1, 1)`. -/
def w226 : List (Fin 3) → Fin 2 → ℝ
  | [0] => fun _ => 1
  | [1, 0] => fun i => if i = 0 then 3 else 1
  | [1, 1] => fun i => if i = 0 then -2 else 0
  | [2, 0] => fun i => if i = 0 then 2 else 0
  | [2, 1] => fun i => if i = 0 then -1 else 1
  | _ => fun _ => 0

/-- **Exercise 226.1** (O&R, p. 226). The sequential equilibria of the game of Figure 226.1 are
exactly: (i) `β₁ = M`, `β₂ = L`, `μ(M) = 1`; (ii) `β₁ = L`, `β₂ = R`, `μ(M) ≤ 1/2`;
(iii) `β₁ = L`, `0 < β₂(L) ≤ 3/5`, `μ(M) = 1/2`. (With `p = β₂(L)`, player 1's payoffs are
`1`, `5p - 2`, `3p - 1` from `L`, `M`, `R`; player 2's are `μ(M)` and `μ(R)` from `L`, `R`.) -/
theorem exercise_226_1 (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ)
    (μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ) :
    IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w226) β μ ↔
      IsAssessment triForm tri_finite β μ ∧
        ((β 0 triS0 1 = 1 ∧ β 1 triS1 0 = 1 ∧ μ 1 triS1 [1] = 1) ∨
          (β 0 triS0 0 = 1 ∧ β 1 triS1 0 = 0 ∧ μ 1 triS1 [1] ≤ 1 / 2) ∨
          (β 0 triS0 0 = 1 ∧ 0 < β 1 triS1 0 ∧ β 1 triS1 0 ≤ 3 / 5 ∧ μ 1 triS1 [1] = 1 / 2)) := by
  rw [tri_isSeqEquilibrium_iff, tri_payoff0_eq, fin3_forall_iff, fin3_forall_ne_two_iff]
  refine and_congr_right fun hA => ?_
  have hs0 := tri_beh0_sum (hA.1 0)
  have hs1 := tri_beh1_sum (hA.1 1)
  have hl := (hA.1 0 triS0).1 0
  have hm := (hA.1 0 triS0).1 1
  have hr := (hA.1 0 triS0).1 2
  have hp := (hA.1 1 triS1).1 0
  have hq := (hA.1 1 triS1).1 1
  have hμs := tri_beliefs_sum hA.2
  have hμn := tri_beliefs_nonneg hA.2
  clear hA
  simp only [triV1, triV2, w226, Fin.isValue, ↓reduceIte, Fin.reduceEq, one_ne_zero]
  generalize β 0 triS0 0 = l at *
  generalize β 0 triS0 1 = m at *
  generalize β 0 triS0 2 = r at *
  generalize β 1 triS1 0 = p at *
  generalize β 1 triS1 1 = q at *
  generalize μ 1 triS1 [1] = α at *
  generalize μ 1 triS1 [2] = ν at *
  obtain rfl : q = 1 - p := by linarith
  obtain rfl : ν = 1 - α := by linarith
  obtain rfl : l = 1 - m - r := by linarith
  obtain ⟨hν, -⟩ := hμn
  constructor
  · rintro ⟨⟨⟨a0, a1, a2⟩, x0, x1⟩, hC⟩
    by_cases hmr : 0 < m + r
    · have hc := hC hmr
      rcases eq_or_lt_of_le hp with hp0 | hp0
      · subst hp0
        exfalso
        nlinarith
      rcases eq_or_lt_of_le (show p ≤ 1 by linarith) with hp1 | hp1
      · subst hp1
        have hm1 : m = 1 := by nlinarith
        have hr0 : r = 0 := by linarith
        subst hm1 hr0
        left
        refine ⟨rfl, rfl, by linarith⟩
      · exfalso
        have e1 : 2 * α - 1 ≤ 0 := by nlinarith
        have e2 : 0 ≤ 2 * α - 1 := by nlinarith
        have hα : α = 1 / 2 := by linarith
        subst hα
        have hrm : r = m := by linarith
        subst hrm
        have hmpos : 0 < r := by linarith
        have a0' : 1 ≤ 1 - 5 * r + 8 * r * p := by linarith
        have a1' : 5 * p - 2 ≤ 1 - 5 * r + 8 * r * p := by linarith
        have a2' : 3 * p - 1 ≤ 1 - 5 * r + 8 * r * p := by linarith
        have t1 := mul_nonneg (show 0 ≤ 1 - 2 * r by linarith) (sub_nonneg.mpr a0')
        have t2 := mul_nonneg hmpos.le (sub_nonneg.mpr a1')
        have t3 := mul_nonneg hmpos.le (sub_nonneg.mpr a2')
        have z2 : r * ((1 - 5 * r + 8 * r * p) - (5 * p - 2)) = 0 := by linarith
        have z3 : r * ((1 - 5 * r + 8 * r * p) - (3 * p - 1)) = 0 := by linarith
        rcases mul_eq_zero.mp z2 with h | h2
        · linarith
        rcases mul_eq_zero.mp z3 with h | h3
        · linarith
        linarith
    · have hm0 : m = 0 := by linarith
      have hr0 : r = 0 := by linarith
      subst hm0 hr0
      have hp35 : p ≤ 3 / 5 := by linarith
      right
      rcases eq_or_lt_of_le hp with hp0 | hp0
      · subst hp0
        left
        exact ⟨by ring, rfl, by nlinarith⟩
      · right
        have e1 : 2 * α - 1 ≤ 0 := by nlinarith
        have e2 : 0 ≤ 2 * α - 1 := by nlinarith
        exact ⟨by ring, hp0, hp35, by linarith⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨h1, rfl, hα⟩ | ⟨h1, hp0, hp35, rfl⟩)
    · have hr0 : r = 0 := by linarith
      subst hr0
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, fun _ => ?_⟩ <;> norm_num
    · have hr0 : r = 0 := by linarith
      have hm0 : m = 0 := by linarith
      subst hr0 hm0
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, fun _ => ?_⟩ <;> norm_num
      linarith
    · have hr0 : r = 0 := by linarith
      have hm0 : m = 0 := by linarith
      subst hr0 hm0
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, fun _ => ?_⟩ <;> norm_num <;> linarith

/-! ### Example 226.2, the top game `Γ₁` of Figure 227.1 -/

/-- The payoffs of `Γ₁` (Figure 227.1, top): `L` gives `(3, 3)`; `(M, L)` `(0, 1)`, `(M, R)`
`(0, 0)`, `(R, L)` `(1, 0)`, `(R, R)` `(5, 1)`. -/
def w227 : List (Fin 3) → Fin 2 → ℝ
  | [0] => fun _ => 3
  | [1, 0] => fun i => if i = 0 then 0 else 1
  | [2, 0] => fun i => if i = 0 then 1 else 0
  | [2, 1] => fun i => if i = 0 then 5 else 1
  | _ => fun _ => 0

/-- The profile `(L, L)` of `Γ₁`. -/
noncomputable abbrev triLL : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ :=
  triProf (triDirac 0) (triDirac 0)

/-- **Example 226.2** (O&R, p. 226), the game `Γ₁`. The assessment with `β₁ = L`, `β₂ = L` and
`μ({M, R})(R) = 0` is a sequential equilibrium of `Γ₁`, with payoff profile `(3, 3)`. -/
theorem example_226_2_gamma1 :
    IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w227) triLL (triBel 1) ∧
      triBel 1 1 triS1 [2] = 0 ∧
      triForm.behavPayoff tri_finite tri_h0 (triPay w227) triLL 0 = 3 ∧
      triForm.behavPayoff tri_finite tri_h0 (triPay w227) triLL 1 = 3 := by
  refine ⟨(tri_isSeqEquilibrium_iff w227 _ _).mpr ⟨tri_isAssessment_prof (triDirac_nonneg 0)
      (triDirac_sum 0) (triDirac_nonneg 0) (by simp [triDirac]) (by simp [triDirac])
      zero_le_one le_rfl, ⟨fun a => ?_, fun x hx => ?_⟩, fun h => ?_⟩, ?_, ?_, ?_⟩
  · rw [tri_behavPayoff]
    fin_cases a <;> norm_num [triV1, triProf, triDirac, w227]
  · fin_cases x <;> first | exact absurd rfl hx |
      norm_num [triV2, triProf, triDirac, triBel, w227]
  · norm_num [triProf, triDirac] at h
  · norm_num [triBel]
  · rw [tri_behavPayoff]
    norm_num [triProf, triDirac, w227]
  · rw [tri_behavPayoff]
    norm_num [triProf, triDirac, w227]

/-- The book's consistency sequence for `Γ₁` (p. 226): `β₁ᵉ = (1 - ε - ε², ε, ε²)`,
`β₂ᵉ = (1 - ε, ε)`, with `ε = εₙ`. -/
noncomputable def gam1Seq (n : ℕ) : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ :=
  triProf (fun a => if a = 0 then 1 - seqEps n - seqEps n ^ 2 else if a = 1 then seqEps n
      else seqEps n ^ 2)
    (fun a => if a = 0 then 1 - seqEps n else if a = 1 then seqEps n else 0)

/-- **Example 226.2** (O&R, p. 226), the consistency sequence. The printed sequence verifies the
consistency of the sequential equilibrium of `Γ₁`: each `βᵉ` is completely mixed, `βᵉ → β`,
and the Bayes beliefs converge to `μ` (`μᵉ(M) = 1 / (1 + ε) → 1`). -/
theorem example_226_2_sequence :
    (∀ n, IsCompletelyMixed triForm (gam1Seq n)) ∧ Tendsto gam1Seq atTop (𝓝 triLL) ∧
      ∀ j (S : triForm.InfoSet j), ∀ h ∈ S.1,
        Tendsto (fun n => bayesBeliefs triForm tri_finite tri_h0 (triPay w227) (gam1Seq n) j S h)
          atTop (𝓝 (triBel 1 j S h)) := by
  refine ⟨fun n => ?_, ?_, fun j S h hh => ?_⟩
  · have he0 := seqEps_pos n
    have he1 := seqEps_le_half n
    refine tri_isCompletelyMixed_prof (fun a => ?_) ?_ ?_ ?_ (by simp) ?_
    · fin_cases a
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
        nlinarith
      · simpa using he0
      · simpa using pow_pos he0 2
    · simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, one_ne_zero]
      ring
    · simp only [Fin.isValue, ↓reduceIte]
      linarith
    · simpa using he0
    · simp
  · refine tri_tendsto_prof (fun a => ?_) (fun a => ?_)
    · fin_cases a
      · have := tendsto_comp_seqEps (g := fun e => 1 - e - e ^ 2) (by fun_prop)
        simpa [triDirac] using this
      · simpa [triDirac] using tendsto_seqEps
      · have := tendsto_comp_seqEps (g := fun e => e ^ 2) (by fun_prop)
        simpa [triDirac] using this
    · fin_cases a
      · have := tendsto_comp_seqEps (g := fun e => 1 - e) (by fun_prop)
        simpa [triDirac] using this
      · simpa [triDirac] using tendsto_seqEps
      · simp [triDirac]
  · rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · obtain rfl := tri_infoSet0 S
      rw [tri_S0_eq, Set.mem_singleton_iff] at hh
      subst hh
      simp only [bayesBeliefs_root triForm tri_finite tri_h0 _ _ triS0 tri_S0_eq]
      simp [triBel]
    · obtain rfl := tri_infoSet1 S
      have hlim : Tendsto (fun n => 1 / (1 + seqEps n)) atTop (𝓝 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_const_nhds.add tendsto_seqEps)
          (by norm_num : (1 : ℝ) + 0 ≠ 0)
        rw [add_zero, div_one] at this
        exact this
      rcases tri_mem_S1.mp hh with rfl | rfl
      · simp only [tri_bayesM]
        refine (show triBel 1 1 triS1 [1] = 1 by simp [triBel]) ▸ hlim.congr fun n => ?_
        have he := (seqEps_pos n).ne'
        simp only [gam1Seq, triProf, Fin.isValue, ↓reduceIte, Fin.reduceEq, one_ne_zero]
        field_simp
      · simp only [tri_bayesR]
        have hlim2 := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
        rw [sub_self] at hlim2
        refine (show triBel 1 1 triS1 [2] = 0 by simp [triBel]) ▸ hlim2.congr fun n => ?_
        have he := (seqEps_pos n).ne'
        have he' : 1 + seqEps n ≠ 0 := by linarith [seqEps_pos n]
        simp only [gam1Seq, triProf, Fin.isValue, ↓reduceIte, Fin.reduceEq, one_ne_zero]
        field_simp
        ring

/-! ### Example 226.2, the bottom game `Γ₂` of Figure 227.1

Player 1 (`0`) chooses `S = 0` (ending the game) or `C = 1`; after `C` she chooses `L = 0` or
`R = 1`; then player 2 (`1`), not knowing her second choice, chooses `L = 0` or `R = 1`. -/

/-- The histories of `Γ₂`. -/
def coalG2Hist : List (List (Fin 2)) :=
  [[], [0], [1], [1, 0], [1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]

/-- Player 2 (`1`) moves after `(C, L)` and `(C, R)`, player 1 (`0`) otherwise. -/
def coalG2Player : List (Fin 2) → Fin 2
  | [1, _] => 1
  | _ => 0

/-- The histories and player function of `Γ₂` (no chance moves). -/
noncomputable abbrev coalG2Base : ChanceGameForm (Fin 2) (Fin 2) :=
  ofListNoChance coalG2Hist (by decide) (by decide) coalG2Player

/-- The information sets of `Γ₂`: `{∅}`, `{C}` and `{(C, L), (C, R)}`. -/
def coalG2Info : List (Fin 2) → List (List (Fin 2))
  | [] => [[]]
  | [1] => [[1]]
  | [1, _] => [[1, 0], [1, 1]]
  | _ => []

/-- **Figure 227.1, bottom** (O&R, p. 227): the game form `Γ₂`. -/
noncomputable abbrev coalG2Form : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists coalG2Base coalG2Hist (fun h => some (coalG2Player h)) (fun _ => Iff.rfl)
    (fun _ => rfl) coalG2Info (by decide)

/-- The payoffs of `Γ₂`: `S` gives `(3, 3)`; `(C, L, L)` `(0, 1)`, `(C, L, R)` `(0, 0)`,
`(C, R, L)` `(1, 0)`, `(C, R, R)` `(5, 1)`. -/
def coalG2W : List (Fin 2) → Fin 2 → ℝ
  | [0] => fun _ => 3
  | [1, 0, 0] => fun i => if i = 0 then 0 else 1
  | [1, 1, 0] => fun i => if i = 0 then 1 else 0
  | [1, 1, 1] => fun i => if i = 0 then 5 else 1
  | _ => fun _ => 0

/-- The payoff functions of `Γ₂`. -/
def coalG2Pay : Fin 2 → coalG2Form.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => coalG2W l i) (fun _ => 0) z.1

theorem coalG2_mem_H {h : List (Fin 2)} : h ∈ coalG2Form.base.form.H ↔ h ∈ coalG2Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem coalG2_finite : coalG2Form.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite coalG2Hist (by decide) (by decide) _)

theorem coalG2_movesAt_iff {i : Fin 2} {h : List (Fin 2)} :
    MovesAt coalG2Form.base i h ↔
      ((h = [] ∨ h = [1]) ∧ i = 0) ∨ ((h = [1, 0] ∨ h = [1, 1]) ∧ i = 1) := by
  rw [movesAt_iff_list (L := coalG2Hist) (P := fun h => some (coalG2Player h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) <;> decide

theorem coalG2_hm0 : MovesAt coalG2Form.base 0 [] :=
  coalG2_movesAt_iff.mpr (Or.inl ⟨Or.inl rfl, rfl⟩)

theorem coalG2_hmC : MovesAt coalG2Form.base 0 [1] :=
  coalG2_movesAt_iff.mpr (Or.inl ⟨Or.inr rfl, rfl⟩)

theorem coalG2_hmL : MovesAt coalG2Form.base 1 [1, 0] :=
  coalG2_movesAt_iff.mpr (Or.inr ⟨Or.inl rfl, rfl⟩)

theorem coalG2_hmR : MovesAt coalG2Form.base 1 [1, 1] :=
  coalG2_movesAt_iff.mpr (Or.inr ⟨Or.inr rfl, rfl⟩)

theorem coalG2_h0 : coalG2Form.base.form.IsNonterminal [] := coalG2_hm0.1

/-- Player 1's first information set `{∅}`. -/
noncomputable abbrev coalG2S0 : coalG2Form.InfoSet 0 := coalG2Form.infoOf coalG2_hm0

/-- Player 1's second information set `{C}`. -/
noncomputable abbrev coalG2S1 : coalG2Form.InfoSet 0 := coalG2Form.infoOf coalG2_hmC

/-- Player 2's information set `{(C, L), (C, R)}`. -/
noncomputable abbrev coalG2T : coalG2Form.InfoSet 1 := coalG2Form.infoOf coalG2_hmL

theorem coalG2_infoOfR : coalG2Form.infoOf coalG2_hmR = coalG2T := Subtype.ext rfl

theorem coalG2_infoSet0 (S : coalG2Form.InfoSet 0) : S = coalG2S0 ∨ S = coalG2S1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases coalG2_movesAt_iff.mp hm with ⟨rfl | rfl, -⟩ | ⟨-, h1⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd h1 (by decide)

theorem coalG2_infoSet1 (S : coalG2Form.InfoSet 1) : S = coalG2T := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases coalG2_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨rfl | rfl, -⟩
  · exact absurd h1 (by decide)
  · rfl
  · exact Subtype.ext rfl

theorem coalG2_S0_eq : coalG2S0.1 = {[]} := by
  ext h
  change h ∈ coalG2Info [] ↔ _
  simp [coalG2Info]

theorem coalG2_S1_eq : coalG2S1.1 = {[1]} := by
  ext h
  change h ∈ coalG2Info [1] ↔ _
  simp [coalG2Info]

theorem coalG2_S0_ne_S1 : coalG2S0 ≠ coalG2S1 := fun h => by
  have : ([] : List (Fin 2)) ∈ coalG2S1.1 := by
    rw [← h, coalG2_S0_eq]
    rfl
  rw [coalG2_S1_eq] at this
  exact absurd this (by simp)

theorem coalG2_mem_T {h : List (Fin 2)} : h ∈ coalG2T.1 ↔ h = [1, 0] ∨ h = [1, 1] := by
  change h ∈ coalG2Info [1, 0] ↔ _
  simp [coalG2Info]

theorem coalG2_infoFinsetS1 : infoFinset coalG2Form coalG2_finite coalG2S1.1 = {[1]} := by
  ext h
  rw [mem_infoFinset, coalG2_S1_eq]
  simp

theorem coalG2_infoFinsetT : infoFinset coalG2Form coalG2_finite coalG2T.1 = {[1, 0], [1, 1]} := by
  ext h
  rw [mem_infoFinset, coalG2_mem_T]
  simp

theorem coalG2_terminal_iff {z : List (Fin 2)} :
    coalG2Form.base.form.IsFiniteTerminal z ↔
      z = [0] ∨ z = [1, 0, 0] ∨ z = [1, 0, 1] ∨ z = [1, 1, 0] ∨ z = [1, 1, 1] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [coalG2_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ coalG2Hist, (∀ a : Fin 2, z ++ [a] ∉ coalG2Hist) →
        z = [0] ∨ z = [1, 0, 0] ∨ z = [1, 0, 1] ∨ z = [1, 1, 0] ∨ z = [1, 1, 1] := by decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide

theorem coalG2_termSet : coalG2Form.termSet coalG2_finite =
    {[0], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]} := by
  ext z
  rw [ImperfectGameForm.mem_termSet, coalG2_terminal_iff]
  simp

theorem coalG2_actionsAt {j : Fin 2} (S : coalG2Form.InfoSet j) (a : Fin 2) :
    a ∈ coalG2Form.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rw [coalG2Form.actionsAt_info hm, ExtensiveGameForm.mem_actionSet, coalG2_mem_H]
  rcases coalG2_movesAt_iff.mp hm with ⟨rfl | rfl, -⟩ | ⟨rfl | rfl, -⟩ <;>
    · revert a
      decide

theorem coalG2_liftPayoff (i : Fin 2) {z : List (Fin 2)}
    (hz : coalG2Form.base.form.IsFiniteTerminal z) :
    coalG2Form.base.liftPayoff (coalG2Pay i) z = coalG2W z i := by
  simp only [ChanceGameForm.liftPayoff, hz, ↓reduceDIte, coalG2Pay, Sum.elim_inl]

theorem coalG2_beh_sum {j : Fin 2} {β : coalG2Form.InfoSet j → Fin 2 → ℝ}
    (hβ : coalG2Form.IsBehavioral j β) (S : coalG2Form.InfoSet j) : β S 0 + β S 1 = 1 := by
  have h := (hβ S).2.2
  rwa [Fin.sum_univ_two] at h

/-- The outcome of `Γ₂` at the terminal histories after `C`. -/
theorem coalG2_bo (β : (j : Fin 2) → coalG2Form.InfoSet j → Fin 2 → ℝ) :
    coalG2Form.behavOutcome coalG2_finite coalG2_h0 coalG2Pay β [0] = β 0 coalG2S0 0 ∧
    coalG2Form.behavOutcome coalG2_finite coalG2_h0 coalG2Pay β [1] = β 0 coalG2S0 1 ∧
    (∀ x, coalG2Form.behavOutcome coalG2_finite coalG2_h0 coalG2Pay β [1, x] =
      β 0 coalG2S0 1 * β 0 coalG2S1 x) ∧
    (∀ x, coalG2Form.behavOutcome coalG2_finite coalG2_h0 coalG2Pay β [1, 0, x] =
      β 0 coalG2S0 1 * β 0 coalG2S1 0 * β 1 coalG2T x) ∧
    ∀ x, coalG2Form.behavOutcome coalG2_finite coalG2_h0 coalG2Pay β [1, 1, x] =
      β 0 coalG2S0 1 * β 0 coalG2S1 1 * β 1 coalG2T x := by
  have e1 : ∀ a, coalG2Form.behavOutcome coalG2_finite coalG2_h0 coalG2Pay β [a] =
      β 0 coalG2S0 a := fun a => by
    have e := coalG2Form.behavOutcome_append_movesAt coalG2_finite coalG2_h0 coalG2Pay β
      coalG2_hm0 a
    simpa only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
      ImperfectGameForm.behavAt] using e
  have e2 : ∀ x, coalG2Form.behavOutcome coalG2_finite coalG2_h0 coalG2Pay β [1, x] =
      β 0 coalG2S0 1 * β 0 coalG2S1 x := fun x => by
    have e := coalG2Form.behavOutcome_append_movesAt coalG2_finite coalG2_h0 coalG2Pay β
      coalG2_hmC x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, e1]
  refine ⟨e1 0, e1 1, e2, fun x => ?_, fun x => ?_⟩
  · have e := coalG2Form.behavOutcome_append_movesAt coalG2_finite coalG2_h0 coalG2Pay β
      coalG2_hmL x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, e2]
  · have e := coalG2Form.behavOutcome_append_movesAt coalG2_finite coalG2_h0 coalG2Pay β
      coalG2_hmR x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
      coalG2_infoOfR] at e
    rw [e, e2]

/-- Player `i`'s value of the continuation after `C`. -/
noncomputable def coalG2Cont (β : (j : Fin 2) → coalG2Form.InfoSet j → Fin 2 → ℝ)
    (i : Fin 2) : ℝ :=
  β 0 coalG2S1 0 * (β 1 coalG2T 0 * coalG2W [1, 0, 0] i + β 1 coalG2T 1 * coalG2W [1, 0, 1] i) +
    β 0 coalG2S1 1 * (β 1 coalG2T 0 * coalG2W [1, 1, 0] i + β 1 coalG2T 1 * coalG2W [1, 1, 1] i)

theorem coalG2_behavPayoff (β : (j : Fin 2) → coalG2Form.InfoSet j → Fin 2 → ℝ) (i : Fin 2) :
    coalG2Form.behavPayoff coalG2_finite coalG2_h0 coalG2Pay β i =
      β 0 coalG2S0 0 * coalG2W [0] i + β 0 coalG2S0 1 * coalG2Cont β i := by
  obtain ⟨b0, -, -, b3, b4⟩ := coalG2_bo β
  unfold ImperfectGameForm.behavPayoff coalG2Cont
  rw [coalG2_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inl rfl)),
    coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inr (Or.inl rfl))),
    coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))),
    coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
    b0, b3, b3, b4, b4]
  ring

/-- The expected payoff conditional on `{C}` (with belief `μ({C})(C)`). -/
theorem coalG2_condS1 (β : (j : Fin 2) → coalG2Form.InfoSet j → Fin 2 → ℝ)
    (μ : (j : Fin 2) → coalG2Form.InfoSet j → List (Fin 2) → ℝ) (i : Fin 2) :
    condExpPayoff coalG2Form coalG2_finite coalG2_h0 coalG2Pay β μ coalG2S1 i =
      μ 0 coalG2S1 [1] * coalG2Cont β i := by
  have p1 : ∀ x, pathProb coalG2Form coalG2_finite coalG2_h0 coalG2Pay β [1] [1, x] =
      β 0 coalG2S1 x := fun x => by
    have e := pathProb_append_movesAt coalG2Form coalG2_finite coalG2_h0 coalG2Pay β
      (List.prefix_refl [1]) coalG2_hmC x
    simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt] using e
  have pL : ∀ x, pathProb coalG2Form coalG2_finite coalG2_h0 coalG2Pay β [1] [1, 0, x] =
      β 0 coalG2S1 0 * β 1 coalG2T x := fun x => by
    have e := pathProb_append_movesAt coalG2Form coalG2_finite coalG2_h0 coalG2Pay β
      (h := [1]) (by decide) coalG2_hmL x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, p1]
  have pR : ∀ x, pathProb coalG2Form coalG2_finite coalG2_h0 coalG2Pay β [1] [1, 1, x] =
      β 0 coalG2S1 1 * β 1 coalG2T x := fun x => by
    have e := pathProb_append_movesAt coalG2Form coalG2_finite coalG2_h0 coalG2Pay β
      (h := [1]) (by decide) coalG2_hmR x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
      coalG2_infoOfR] at e
    rw [e, p1]
  have hc : ∀ z, condOutcome coalG2Form coalG2_finite coalG2_h0 coalG2Pay β μ coalG2S1 z =
      if [1] <+: z then μ 0 coalG2S1 [1] *
        pathProb coalG2Form coalG2_finite coalG2_h0 coalG2Pay β [1] z else 0 := by
    intro z
    unfold condOutcome
    rw [coalG2_infoFinsetS1, Finset.sum_singleton]
  unfold condExpPayoff coalG2Cont
  rw [coalG2_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [hc]
  have d0 : ¬ ([1] : List (Fin 2)) <+: [0] := by decide
  have d1 : ([1] : List (Fin 2)) <+: [1, 0, 0] := by decide
  have d2 : ([1] : List (Fin 2)) <+: [1, 0, 1] := by decide
  have d3 : ([1] : List (Fin 2)) <+: [1, 1, 0] := by decide
  have d4 : ([1] : List (Fin 2)) <+: [1, 1, 1] := by decide
  simp only [d0, d1, d2, d3, d4, ↓reduceIte, pL, pR]
  rw [coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inr (Or.inl rfl))),
    coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))),
    coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]
  ring

/-- The expected payoff conditional on player 2's information set `{(C, L), (C, R)}`. -/
theorem coalG2_condT (β : (j : Fin 2) → coalG2Form.InfoSet j → Fin 2 → ℝ)
    (μ : (j : Fin 2) → coalG2Form.InfoSet j → List (Fin 2) → ℝ) (i : Fin 2) :
    condExpPayoff coalG2Form coalG2_finite coalG2_h0 coalG2Pay β μ coalG2T i =
      μ 1 coalG2T [1, 0] *
          (β 1 coalG2T 0 * coalG2W [1, 0, 0] i + β 1 coalG2T 1 * coalG2W [1, 0, 1] i) +
        μ 1 coalG2T [1, 1] *
          (β 1 coalG2T 0 * coalG2W [1, 1, 0] i + β 1 coalG2T 1 * coalG2W [1, 1, 1] i) := by
  have pL : ∀ x, pathProb coalG2Form coalG2_finite coalG2_h0 coalG2Pay β [1, 0] [1, 0, x] =
      β 1 coalG2T x := fun x => by
    have e := pathProb_append_movesAt coalG2Form coalG2_finite coalG2_h0 coalG2Pay β
      (List.prefix_refl [1, 0]) coalG2_hmL x
    simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt] using e
  have pR : ∀ x, pathProb coalG2Form coalG2_finite coalG2_h0 coalG2Pay β [1, 1] [1, 1, x] =
      β 1 coalG2T x := fun x => by
    have e := pathProb_append_movesAt coalG2Form coalG2_finite coalG2_h0 coalG2Pay β
      (List.prefix_refl [1, 1]) coalG2_hmR x
    simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt, coalG2_infoOfR] using e
  have hc : ∀ z, condOutcome coalG2Form coalG2_finite coalG2_h0 coalG2Pay β μ coalG2T z =
      (if [1, 0] <+: z then μ 1 coalG2T [1, 0] *
          pathProb coalG2Form coalG2_finite coalG2_h0 coalG2Pay β [1, 0] z else 0) +
        (if [1, 1] <+: z then μ 1 coalG2T [1, 1] *
          pathProb coalG2Form coalG2_finite coalG2_h0 coalG2Pay β [1, 1] z else 0) := by
    intro z
    unfold condOutcome
    rw [coalG2_infoFinsetT, Finset.sum_pair (by decide)]
  unfold condExpPayoff
  rw [coalG2_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [hc]
  have d1 : ¬ ([1, 0] : List (Fin 2)) <+: [0] := by decide
  have d2 : ¬ ([1, 1] : List (Fin 2)) <+: [0] := by decide
  have d3 : ([1, 0] : List (Fin 2)) <+: [1, 0, 0] := by decide
  have d4 : ¬ ([1, 1] : List (Fin 2)) <+: [1, 0, 0] := by decide
  have d5 : ([1, 0] : List (Fin 2)) <+: [1, 0, 1] := by decide
  have d6 : ¬ ([1, 1] : List (Fin 2)) <+: [1, 0, 1] := by decide
  have d7 : ¬ ([1, 0] : List (Fin 2)) <+: [1, 1, 0] := by decide
  have d8 : ([1, 1] : List (Fin 2)) <+: [1, 1, 0] := by decide
  have d9 : ¬ ([1, 0] : List (Fin 2)) <+: [1, 1, 1] := by decide
  have d10 : ([1, 1] : List (Fin 2)) <+: [1, 1, 1] := by decide
  simp only [d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, ↓reduceIte, pL, pR]
  rw [coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inr (Or.inl rfl))),
    coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))),
    coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]
  ring

/-- Bayes' rule at player 2's information set: `μ(C, L) = β₁({C})(L)` when `C` has positive
probability. -/
theorem coalG2_bayesL (β : (j : Fin 2) → coalG2Form.InfoSet j → Fin 2 → ℝ)
    (hβ : coalG2Form.IsBehavioral 0 (β 0)) (hC : β 0 coalG2S0 1 ≠ 0) :
    bayesBeliefs coalG2Form coalG2_finite coalG2_h0 coalG2Pay β 1 coalG2T [1, 0] =
      β 0 coalG2S1 0 := by
  obtain ⟨-, -, b2, -, -⟩ := coalG2_bo β
  simp only [bayesBeliefs, coalG2_infoFinsetT]
  rw [Finset.sum_pair (by decide), b2, b2, ← mul_add, coalG2_beh_sum hβ, mul_one]
  field_simp

/-- Bayes' rule at `{C}`: probability one, when `C` has positive probability. -/
theorem coalG2_bayesS1 (β : (j : Fin 2) → coalG2Form.InfoSet j → Fin 2 → ℝ)
    (hC : β 0 coalG2S0 1 ≠ 0) :
    bayesBeliefs coalG2Form coalG2_finite coalG2_h0 coalG2Pay β 0 coalG2S1 [1] = 1 := by
  obtain ⟨-, b1, -, -, -⟩ := coalG2_bo β
  simp only [bayesBeliefs, coalG2_infoFinsetS1, Finset.sum_singleton, b1]
  exact div_self hC

/-- The pure behavioral strategy taking the action `a` at every information set. -/
def coalG2Pure {j : Fin 2} (a : Fin 2) : coalG2Form.InfoSet j → Fin 2 → ℝ :=
  fun _ b => if b = a then 1 else 0

theorem coalG2Pure_isBehavioral {j : Fin 2} (a : Fin 2) :
    coalG2Form.IsBehavioral j (coalG2Pure a) := by
  intro S
  refine ⟨fun b => ?_, fun b hb => absurd (coalG2_actionsAt S b) hb, ?_⟩
  · unfold coalG2Pure
    split_ifs <;> norm_num
  · simp [coalG2Pure]

/-- **Example 226.2** (O&R, pp. 226-227), the game `Γ₂`. In every sequential equilibrium of
`Γ₂`: player 1 chooses `R` at her second information set (sequential rationality: `R`
dominates `L`); consistency then makes player 2's belief assign probability one to `(C, R)`;
so player 2 chooses `R`; and player 1 chooses `C` at the start. Hence `β₁ = (C, R)` and the
unique sequential equilibrium payoff profile is `(5, 1)` (it is attained:
`example_226_2_gamma2_exists`). -/
theorem example_226_2_gamma2 (β : (j : Fin 2) → coalG2Form.InfoSet j → Fin 2 → ℝ)
    (μ : (j : Fin 2) → coalG2Form.InfoSet j → List (Fin 2) → ℝ)
    (h : IsSeqEquilibrium coalG2Form coalG2_finite coalG2_h0 coalG2Pay β μ) :
    β 0 coalG2S1 1 = 1 ∧ μ 1 coalG2T [1, 1] = 1 ∧ β 1 coalG2T 1 = 1 ∧ β 0 coalG2S0 1 = 1 ∧
      coalG2Form.behavPayoff coalG2_finite coalG2_h0 coalG2Pay β 0 = 5 ∧
      coalG2Form.behavPayoff coalG2_finite coalG2_h0 coalG2Pay β 1 = 1 := by
  obtain ⟨hA, hSR, βs, hmix, hT, hB⟩ := h
  have hb0 := coalG2_beh_sum (hA.1 0) coalG2S0
  have hb1 := coalG2_beh_sum (hA.1 0) coalG2S1
  have hbT := coalG2_beh_sum (hA.1 1) coalG2T
  have n1 := (hA.1 0 coalG2S1).1
  have nT := (hA.1 1 coalG2T).1
  have n0 := (hA.1 0 coalG2S0).1
  -- belief one at `{C}`
  have hμ1 : μ 0 coalG2S1 [1] = 1 := by
    have := (hA.2 0 coalG2S1).2
    rwa [coalG2_infoFinsetS1, Finset.sum_singleton] at this
  have hμT : μ 1 coalG2T [1, 0] + μ 1 coalG2T [1, 1] = 1 := by
    have := (hA.2 1 coalG2T).2
    rwa [coalG2_infoFinsetT, Finset.sum_pair (by decide)] at this
  have u01 : ∀ β' : coalG2Form.InfoSet 0 → Fin 2 → ℝ, update β 0 β' 1 = β 1 :=
    fun β' => update_of_ne (by decide) _ _
  have u10 : ∀ β' : coalG2Form.InfoSet 1 → Fin 2 → ℝ, update β 1 β' 0 = β 0 :=
    fun β' => update_of_ne (by decide) _ _
  -- (1) `R` at `{C}`
  have hR : β 0 coalG2S1 1 = 1 := by
    have h1 := hSR 0 coalG2S1 _ (coalG2Pure_isBehavioral (j := 0) 1)
    rw [coalG2_condS1, coalG2_condS1, hμ1, one_mul, one_mul] at h1
    simp only [coalG2Cont, update_self, u01, coalG2Pure, coalG2W] at h1
    norm_num at h1
    have hpos : 0 < β 1 coalG2T 0 + β 1 coalG2T 1 * 5 := by linarith [nT 0, nT 1]
    by_contra hne
    have hb : β 0 coalG2S1 1 < 1 := lt_of_le_of_ne (by linarith [n1 0]) hne
    nlinarith [mul_pos (sub_pos.mpr hb) hpos]
  have hL : β 0 coalG2S1 0 = 0 := by linarith
  -- (2) consistency: belief one on `(C, R)`
  have hμR : μ 1 coalG2T [1, 1] = 1 := by
    have hlim := hB 1 coalG2T [1, 0] (coalG2_mem_T.mpr (Or.inl rfl))
    have e : ∀ n, bayesBeliefs coalG2Form coalG2_finite coalG2_h0 coalG2Pay (βs n) 1 coalG2T
        [1, 0] = βs n 0 coalG2S1 0 := fun n =>
      coalG2_bayesL (βs n) ((hmix n).1 0) ((hmix n).2 0 coalG2S0 1 (coalG2_actionsAt _ _)).ne'
    simp only [e] at hlim
    have := tendsto_nhds_unique hlim (tendsto_coord coalG2Form hT 0 coalG2S1 0)
    linarith
  have hμL : μ 1 coalG2T [1, 0] = 0 := by linarith
  -- (3) player 2 chooses `R`
  have hR2 : β 1 coalG2T 1 = 1 := by
    have h1 := hSR 1 coalG2T _ (coalG2Pure_isBehavioral (j := 1) 1)
    rw [coalG2_condT, coalG2_condT, hμL, hμR] at h1
    simp only [update_self, coalG2Pure, coalG2W] at h1
    norm_num at h1
    linarith [nT 0]
  have hL2 : β 1 coalG2T 0 = 0 := by linarith
  -- (4) player 1 chooses `C`
  have hcont : coalG2Cont β 0 = 5 := by
    simp only [coalG2Cont, hL, hR, hL2, hR2, coalG2W]
    norm_num
  have hC : β 0 coalG2S0 1 = 1 := by
    have h1 := hSR 0 coalG2S0 _ (coalG2Pure_isBehavioral (j := 0) 1)
    rw [condExpPayoff_root coalG2Form coalG2_finite coalG2_h0 _ _ μ coalG2S0 coalG2_S0_eq,
      condExpPayoff_root coalG2Form coalG2_finite coalG2_h0 _ _ μ coalG2S0 coalG2_S0_eq,
      hA.2.root coalG2Form coalG2_finite coalG2S0 coalG2_S0_eq, one_mul, one_mul,
      coalG2_behavPayoff, coalG2_behavPayoff, hcont] at h1
    simp only [coalG2Cont, update_self, u01, coalG2Pure, coalG2W, hL2, hR2] at h1
    norm_num at h1
    linarith [n0 0]
  refine ⟨hR, hμR, hR2, hC, ?_, ?_⟩
  · rw [coalG2_behavPayoff, hcont, hC, show β 0 coalG2S0 0 = 0 by linarith]
    norm_num
  · rw [coalG2_behavPayoff, hC, show β 0 coalG2S0 0 = 0 by linarith]
    simp only [coalG2Cont, hL, hR, hL2, hR2, coalG2W]
    norm_num

/-- The profile `((C, R), R)` of `Γ₂`. -/
noncomputable def coalG2CRR : (j : Fin 2) → coalG2Form.InfoSet j → Fin 2 → ℝ :=
  fun _ _ a => if a = 1 then 1 else 0

/-- The belief system of `Γ₂` with `μ({(C, L), (C, R)})(C, R) = 1`. -/
noncomputable def coalG2Bel : (j : Fin 2) → coalG2Form.InfoSet j → List (Fin 2) → ℝ :=
  fun _ _ h => if h = [1, 0] then 0 else 1

/-- The consistency sequence for `((C, R), R)`: every action other than `C`, `R`, `R` has
probability `εₙ`. -/
noncomputable def coalG2Seq (n : ℕ) : (j : Fin 2) → coalG2Form.InfoSet j → Fin 2 → ℝ :=
  fun _ _ a => if a = 1 then 1 - seqEps n else seqEps n

/-- **Example 226.2** (O&R, p. 226), existence. In `Γ₂` the assessment `((C, R), R)` with
`μ(C, R) = 1` is a sequential equilibrium (so the payoff profile `(5, 1)` of
`example_226_2_gamma2` is attained). -/
theorem example_226_2_gamma2_exists :
    IsSeqEquilibrium coalG2Form coalG2_finite coalG2_h0 coalG2Pay coalG2CRR coalG2Bel := by
  have hβ : ∀ j, coalG2Form.IsBehavioral j (coalG2CRR j) := fun j =>
    coalG2Pure_isBehavioral (j := j) 1
  have hμ : IsBeliefs coalG2Form coalG2_finite coalG2Bel := by
    intro j S
    refine ⟨fun h _ => by unfold coalG2Bel; split_ifs <;> norm_num, ?_⟩
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rcases coalG2_infoSet0 S with rfl | rfl
      · have e : infoFinset coalG2Form coalG2_finite coalG2S0.1 = {[]} := by
          ext h
          rw [mem_infoFinset, coalG2_S0_eq]
          simp
        rw [e, Finset.sum_singleton]
        simp [coalG2Bel]
      · rw [coalG2_infoFinsetS1, Finset.sum_singleton]
        simp [coalG2Bel]
    · obtain rfl := coalG2_infoSet1 S
      rw [coalG2_infoFinsetT, Finset.sum_pair (by decide)]
      simp [coalG2Bel]
  have u01 : ∀ β' : coalG2Form.InfoSet 0 → Fin 2 → ℝ, update coalG2CRR 0 β' 1 = coalG2CRR 1 :=
    fun β' => update_of_ne (by decide) _ _
  refine ⟨⟨hβ, hμ⟩, fun i S β' hβ' => ?_, coalG2Seq, fun n => ?_, ?_, fun j S h hh => ?_⟩
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · have s0 := coalG2_beh_sum hβ' coalG2S0
      have s1 := coalG2_beh_sum hβ' coalG2S1
      have n0 := (hβ' coalG2S0).1
      have n1 := (hβ' coalG2S1).1
      rcases coalG2_infoSet0 S with rfl | rfl
      · rw [condExpPayoff_root coalG2Form coalG2_finite coalG2_h0 _ _ _ coalG2S0 coalG2_S0_eq,
          condExpPayoff_root coalG2Form coalG2_finite coalG2_h0 _ _ _ coalG2S0 coalG2_S0_eq,
          coalG2_behavPayoff, coalG2_behavPayoff]
        simp only [coalG2Cont, update_self, u01, coalG2CRR, coalG2W, coalG2Bel]
        norm_num
        nlinarith [n0 0, n0 1, n1 0, n1 1]
      · rw [coalG2_condS1, coalG2_condS1]
        simp only [coalG2Cont, update_self, u01, coalG2CRR, coalG2W, coalG2Bel]
        norm_num
        nlinarith [n1 0, n1 1]
    · obtain rfl := coalG2_infoSet1 S
      have s := coalG2_beh_sum hβ' coalG2T
      have n := (hβ' coalG2T).1
      rw [coalG2_condT, coalG2_condT]
      simp only [update_self, coalG2CRR, coalG2W, coalG2Bel]
      norm_num
      linarith [n 0]
  · have he0 := seqEps_pos n
    have he1 := seqEps_le_half n
    refine ⟨fun j S => ⟨fun a => ?_, fun a ha => absurd (coalG2_actionsAt S a) ha, ?_⟩,
      fun j S a _ => ?_⟩
    · unfold coalG2Seq
      split_ifs <;> linarith
    · simp [coalG2Seq, Fin.sum_univ_two]
    · unfold coalG2Seq
      split_ifs <;> linarith
  · refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun S => tendsto_pi_nhds.mpr
      fun a => ?_
    unfold coalG2Seq coalG2CRR
    split_ifs
    · have := tendsto_comp_seqEps (g := fun e => 1 - e) (by fun_prop)
      simpa using this
    · exact tendsto_seqEps
  · have hC : ∀ n, coalG2Seq n 0 coalG2S0 1 ≠ 0 := fun n => by
      have := seqEps_le_half n
      simp only [coalG2Seq, ↓reduceIte]
      linarith
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rcases coalG2_infoSet0 S with rfl | rfl
      · rw [coalG2_S0_eq, Set.mem_singleton_iff] at hh
        subst hh
        simp only [bayesBeliefs_root coalG2Form coalG2_finite coalG2_h0 _ _ coalG2S0
          coalG2_S0_eq]
        simp [coalG2Bel]
      · rw [coalG2_S1_eq, Set.mem_singleton_iff] at hh
        subst hh
        simp only [coalG2_bayesS1 _ (hC _)]
        simp [coalG2Bel]
    · obtain rfl := coalG2_infoSet1 S
      have hbeh : ∀ n, coalG2Form.IsBehavioral 0 (coalG2Seq n 0) := fun n S =>
        ⟨fun a => by
          have := seqEps_pos n
          have := seqEps_le_half n
          unfold coalG2Seq
          split_ifs <;> linarith,
          fun a ha => absurd (coalG2_actionsAt S a) ha, by simp [coalG2Seq, Fin.sum_univ_two]⟩
      have hsum : ∀ n, bayesBeliefs coalG2Form coalG2_finite coalG2_h0 coalG2Pay (coalG2Seq n) 1
          coalG2T [1, 1] = 1 - seqEps n := fun n => by
        obtain ⟨-, -, b2, -, -⟩ := coalG2_bo (coalG2Seq n)
        simp only [bayesBeliefs, coalG2_infoFinsetT]
        rw [Finset.sum_pair (by decide), b2, b2, ← mul_add, coalG2_beh_sum (hbeh n), mul_one,
          mul_div_cancel_left₀ _ (hC n)]
        simp [coalG2Seq]
      rcases coalG2_mem_T.mp hh with rfl | rfl
      · simp only [coalG2_bayesL _ (hbeh _) (hC _)]
        simpa [coalG2Seq, coalG2Bel] using tendsto_seqEps
      · simp only [hsum]
        have := tendsto_comp_seqEps (g := fun e => 1 - e) (by fun_prop)
        simpa [coalG2Bel] using this

/-! ### Example 226.2: `Γ₁` is obtained from `Γ₂` by coalescing the moves of player 1 -/

/-- The histories of `Γ₁` as the coalesced game (project 10's `IsCoalescing`, actions
`A ⊕ A`): `Sum.inl 0` is `S` (`L` of Figure 227.1, top), `Sum.inr 0` and `Sum.inr 1` are the
new actions `CL` and `CR` (`M` and `R`), and player 2's actions are `Sum.inl 0`, `Sum.inl 1`. -/
def coalG1Hist : List (List (Fin 2 ⊕ Fin 2)) :=
  [[], [.inl 0], [.inr 0], [.inr 1], [.inr 0, .inl 0], [.inr 0, .inl 1], [.inr 1, .inl 0],
    [.inr 1, .inl 1]]

/-- Player 2 (`1`) moves after `CL` and `CR`. -/
def coalG1Player : List (Fin 2 ⊕ Fin 2) → Fin 2
  | [.inr _] => 1
  | _ => 0

/-- The histories and player function of the coalesced `Γ₁`. -/
noncomputable abbrev coalG1Base : ChanceGameForm (Fin 2) (Fin 2 ⊕ Fin 2) :=
  ofListNoChance coalG1Hist (by decide) (by decide) coalG1Player

/-- The information sets of the coalesced `Γ₁`: `{∅}` and `{CL, CR}`. -/
def coalG1Info : List (Fin 2 ⊕ Fin 2) → List (List (Fin 2 ⊕ Fin 2))
  | [] => [[]]
  | [.inr _] => [[.inr 0], [.inr 1]]
  | _ => []

/-- **Figure 227.1, top** (O&R, p. 227): `Γ₁` as the game obtained from `Γ₂` by coalescing. -/
noncomputable abbrev coalG1Form : ImperfectGameForm (Fin 2) (Fin 2 ⊕ Fin 2) :=
  ofLists coalG1Base coalG1Hist (fun h => some (coalG1Player h)) (fun _ => Iff.rfl)
    (fun _ => rfl) coalG1Info (by let _ : BEq (Fin 2 ⊕ Fin 2) := instBEqOfDecidableEq; decide)

/-- The outcomes (letters) of `Γ₂`: `S`, `CLL`, `CLR`, `CRL`, `CRR`. -/
def coalG2Lab : List (Fin 2) → Fin 5
  | [0] => 0
  | [1, 0, 0] => 1
  | [1, 0, 1] => 2
  | [1, 1, 0] => 3
  | [1, 1, 1] => 4
  | _ => 0

/-- The outcomes (letters) of the coalesced `Γ₁`. -/
def coalG1Lab : List (Fin 2 ⊕ Fin 2) → Fin 5
  | [.inl 0] => 0
  | [.inr 0, .inl 0] => 1
  | [.inr 0, .inl 1] => 2
  | [.inr 1, .inl 0] => 3
  | [.inr 1, .inl 1] => 4
  | _ => 0

/-- **Example 226.2** (O&R, p. 226). "The top game `Γ₁` is obtained from the bottom one `Γ₂` by
coalescing the moves of player 1": project 10's principle of coalescing of moves (`IsCoalescing`,
§11.2) holds with `I = {∅}`, `i = 1`, `a = C`. -/
theorem example_226_2_coalescing :
    IsCoalescing coalG2Form coalG1Form coalG2Lab coalG1Lab 0 {[]} 1 := by
  let _ : BEq (Fin 2 ⊕ Fin 2) := instBEqOfDecidableEq
  have hm0 : MovesAt coalG2Base 0 [] := coalG2_hm0
  have hmA : MovesAt coalG2Base 0 [1] := coalG2_hmC
  refine ⟨⟨[], hm0, ?_⟩, fun h hh => ?_, ?_, fun g => ?_, fun g hn => ?_,
    fun j g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
    fun g hg => ?_⟩
  · ext x
    simp [mem_info_ofLists, coalG2Info]
  · rw [Set.mem_singleton_iff.mp hh]
    exact ⟨[1], by decide, rfl⟩
  · rw [Set.image_singleton]
    refine ⟨[1], hmA, ?_⟩
    ext x
    simp [mem_info_ofLists, coalG2Info]
  · change (∃ y ∈ coalG1Hist, g = y) ↔ (∃ y ∈ coalG2Hist, coalExp 1 g = y) ∧ _
    simp only [exists_eq_right']
    exact mem_iff_rootDec (by decide) (by decide) g
  · obtain ⟨⟨y, hy, e⟩, -⟩ := hn
    have key : ∀ y ∈ coalG1Hist,
        some (coalG1Player y) = some (coalG2Player (coalExp 1 y)) := by
      decide
    rw [e]
    exact key y hy
  · have hmv : ∀ j g', MovesAt coalG1Form.base j g' ↔ (∃ y ∈ coalG1Hist, g' = y) ∧
        (∃ a, ∃ y ∈ coalG1Hist, g' ++ [a] = y) ∧ some (coalG1Player g') = some j :=
      fun _ _ => movesAt_ofListNoChance
    obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmv j g).mp hm
    rw [e] at ha hp ⊢
    rw [mem_info_ofLists, hmv, mem_info_ofLists]
    constructor
    · intro hg'
      have k1 : ∀ y ∈ coalG1Hist, ∀ g' ∈ coalG1Info y,
          (∃ z ∈ coalG1Hist, g' = z) ∧ (∃ a, ∃ z ∈ coalG1Hist, g' ++ [a] = z) := by decide
      have k2 : ∀ y ∈ coalG1Hist, ∀ g' ∈ coalG1Info y, coalG1Player g' = coalG1Player y := by
        decide
      have k3 : ∀ y ∈ coalG1Hist, ∀ g' ∈ coalG1Info y,
          coalExp 1 g' ∈ coalG2Info (coalExp 1 y) := by
        decide
      exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
        k3 y hy g' hg'⟩
    · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
      rw [e'] at ha' hp' hin ⊢
      have key : ∀ y ∈ coalG1Hist, ∀ z ∈ coalG1Hist, (∃ a, ∃ w ∈ coalG1Hist, y ++ [a] = w) →
          (∃ a, ∃ w ∈ coalG1Hist, z ++ [a] = w) → coalG1Player z = coalG1Player y →
          coalExp 1 z ∈ coalG2Info (coalExp 1 y) → z ∈ coalG1Info y := by
        decide
      exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin
  · obtain ⟨⟨y, hy, e⟩, hy'⟩ := hg
    have key : ∀ y ∈ coalG1Hist, (∀ a, ¬ ∃ z ∈ coalG1Hist, y ++ [a] = z) →
        coalG1Lab y = coalG2Lab (coalExp 1 y) := by
      decide
    rw [e] at hy' ⊢
    exact key y hy hy'

/-- The renaming of the actions of the coalesced `Γ₁` into those of `triForm`:
`Sum.inl x ↦ x`, `Sum.inr b ↦ b + 1` (so `S, CL, CR ↦ L, M, R`). -/
def coalG1Act : Fin 2 ⊕ Fin 2 → Fin 3 := Sum.elim Fin.castSucc Fin.succ

/-- **Example 226.2** (O&R, p. 226). The coalesced game `coalG1Form` is `triForm` with the payoffs
`w227` (the game `Γ₁` studied in `example_226_2_gamma1`) up to the renaming `coalG1Act` of
actions: the histories, the player function (at nonterminal histories) and the information
sets correspond, and the
payoffs of `Γ₁` at a terminal history are those of `Γ₂` at the corresponding history
`coalExp C g`. -/
theorem example_226_2_iso :
    coalG1Hist.map (List.map coalG1Act) = triHist ∧
    (∀ g ∈ coalG1Hist, (∃ a, ∃ y ∈ coalG1Hist, g ++ [a] = y) →
      triPlayer (g.map coalG1Act) = coalG1Player g) ∧
    (∀ g ∈ coalG1Hist, (coalG1Info g).map (List.map coalG1Act) = triInfo (g.map coalG1Act)) ∧
    ∀ g ∈ coalG1Hist, ∀ i, w227 (g.map coalG1Act) i = coalG2W (coalExp 1 g) i := by
  let _ : BEq (Fin 2 ⊕ Fin 2) := instBEqOfDecidableEq
  refine ⟨by decide, by decide, by decide, fun g hg i => ?_⟩
  simp only [coalG1Hist, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [w227, coalG2W, coalG1Act, coalExp, coalDec]
end OR.SequentialEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 223.1 and Example 225.2, Selten's horse (O&R §12.2, pp. 223-226)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.2.

* **Example 225.2** (Selten's horse, Figure 225.1, `horseForm`): `example_225_2` (the Nash
  equilibria are exactly the two types: `β₁(D) = 1`, `β₂(c) ≥ 1/3`, `β₃(L) = 1`; and
  `β₁(C) = 1`, `β₂(c) = 1`, `β₃(R) ≥ 3/4`), `example_225_2_type1` (no assessment with
  `β₂(c) ≥ 1/3`, `β₃(L) = 1` is sequentially rational: player 2's singleton information set),
  `example_225_2_type2` (every equilibrium of the second type with `μ(I)(D) = 1/3` is a
  sequential equilibrium; consistency through the corrected sequence `horseSeq`).
* **Example 223.1** (Figure 224.1, `fig224Form`, chance move `A`/`B`): `example_223_1` (with
  `β₁ = β₃ = Out` player 2's information set is unreached; Bayes beliefs giving positive
  probability to `(A, C)` and `(B, C)` need `β₁(C), β₃(C) > 0`; `O(β, μ | I)` uses `β₃` after
  `(A, C)`; the three information sets are unordered).

## Departures

* `example_225_2_printed_false`: the printed sequence `β₂ᵉ(C)(c) = 2ε/(1 - ε)` does not converge
  to a second-type equilibrium (`β₂(c) = 1`); the tremble belongs to `d`, as on p. 252
  (`horseSeq`, with `ε ≤ 1/4` so that `2ε/(1 - ε) < 1`).
* Figure 224.1 is a game form without payoffs: `example_223_1` holds for every payoff `u`.
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation Function Filter Topology

/-! ### Selten's horse (Figure 225.1)

Player 1 (`0`) chooses `C = 0` or `D = 1`; after `C` player 2 (`1`) chooses `c = 0` (ending
the game) or `d = 1`; player 3 (`2`), at the information set `{D, (C, d)}`, chooses `L = 0` or
`R = 1`. -/

/-- The histories of Selten's horse. -/
def horseHist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [0, 1, 0], [0, 1, 1]]

/-- Player 1 moves at the start, player 2 after `C`, player 3 after `D` and `(C, d)`. -/
def horsePlayer : List (Fin 2) → Fin 3
  | [0] => 1
  | [1] => 2
  | [0, 1] => 2
  | _ => 0

/-- The histories and player function of Selten's horse (no chance moves). -/
noncomputable abbrev horseBase : ChanceGameForm (Fin 3) (Fin 2) :=
  ofListNoChance horseHist (by decide) (by decide) horsePlayer

/-- The information sets: `{∅}`, `{C}` and `I = {D, (C, d)}`. -/
def horseInfo : List (Fin 2) → List (List (Fin 2))
  | [] => [[]]
  | [0] => [[0]]
  | [1] => [[1], [0, 1]]
  | [0, 1] => [[1], [0, 1]]
  | _ => []

/-- **Figure 225.1** (O&R, p. 225, = Figure 252.1): the game form of Selten's horse. -/
noncomputable abbrev horseForm : ImperfectGameForm (Fin 3) (Fin 2) :=
  ofLists horseBase horseHist (fun h => some (horsePlayer h)) (fun _ => Iff.rfl)
    (fun _ => rfl) horseInfo (by decide)

/-- The payoffs of Selten's horse: `(C, c)` `(1, 1, 1)`, `(D, L)` `(3, 3, 2)`, `(D, R)`
`(0, 0, 0)`, `(C, d, L)` `(4, 4, 0)`, `(C, d, R)` `(0, 0, 1)`. -/
def horseW : List (Fin 2) → Fin 3 → ℝ
  | [0, 0] => fun _ => 1
  | [1, 0] => fun i => if i = 2 then 2 else 3
  | [0, 1, 0] => fun i => if i = 2 then 0 else 4
  | [0, 1, 1] => fun i => if i = 2 then 1 else 0
  | _ => fun _ => 0

/-- The payoff functions of Selten's horse. -/
def horsePay : Fin 3 → horseForm.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => horseW l i) (fun _ => 0) z.1

theorem horse_mem_H {h : List (Fin 2)} : h ∈ horseForm.base.form.H ↔ h ∈ horseHist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem horse_finite : horseForm.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite horseHist (by decide) (by decide) _)

theorem horse_movesAt_iff {i : Fin 3} {h : List (Fin 2)} :
    MovesAt horseForm.base i h ↔
      (h = [] ∧ i = 0) ∨ (h = [0] ∧ i = 1) ∨ ((h = [1] ∨ h = [0, 1]) ∧ i = 2) := by
  rw [movesAt_iff_list (L := horseHist) (P := fun h => some (horsePlayer h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) <;> decide

theorem horse_hm0 : MovesAt horseForm.base 0 [] := horse_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem horse_hm1 : MovesAt horseForm.base 1 [0] :=
  horse_movesAt_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem horse_hmD : MovesAt horseForm.base 2 [1] :=
  horse_movesAt_iff.mpr (Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩))

theorem horse_hmCd : MovesAt horseForm.base 2 [0, 1] :=
  horse_movesAt_iff.mpr (Or.inr (Or.inr ⟨Or.inr rfl, rfl⟩))

theorem horse_h0 : horseForm.base.form.IsNonterminal [] := horse_hm0.1

/-- Player 1's information set `{∅}`. -/
noncomputable abbrev horseS0 : horseForm.InfoSet 0 := horseForm.infoOf horse_hm0

/-- Player 2's (singleton) information set `{C}`. -/
noncomputable abbrev horseS1 : horseForm.InfoSet 1 := horseForm.infoOf horse_hm1

/-- Player 3's information set `I = {D, (C, d)}`. -/
noncomputable abbrev horseS2 : horseForm.InfoSet 2 := horseForm.infoOf horse_hmD

theorem horse_infoOfCd : horseForm.infoOf horse_hmCd = horseS2 := Subtype.ext rfl

theorem horse_infoSet0 (S : horseForm.InfoSet 0) : S = horseS0 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases horse_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
  · rfl
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

theorem horse_infoSet1 (S : horseForm.InfoSet 1) : S = horseS1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases horse_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨rfl, -⟩ | ⟨-, h1⟩
  · exact absurd h1 (by decide)
  · rfl
  · exact absurd h1 (by decide)

theorem horse_infoSet2 (S : horseForm.InfoSet 2) : S = horseS2 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases horse_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨rfl | rfl, -⟩
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · rfl
  · exact Subtype.ext rfl

theorem horse_S0_eq : horseS0.1 = {[]} := by
  ext h
  change h ∈ horseInfo [] ↔ _
  simp [horseInfo]

theorem horse_S1_eq : horseS1.1 = {[0]} := by
  ext h
  change h ∈ horseInfo [0] ↔ _
  simp [horseInfo]

theorem horse_mem_S2 {h : List (Fin 2)} : h ∈ horseS2.1 ↔ h = [1] ∨ h = [0, 1] := by
  change h ∈ horseInfo [1] ↔ _
  simp [horseInfo]

theorem horse_infoFinset1 : infoFinset horseForm horse_finite horseS1.1 = {[0]} := by
  ext h
  rw [mem_infoFinset, horse_S1_eq]
  simp

theorem horse_infoFinset2 : infoFinset horseForm horse_finite horseS2.1 = {[1], [0, 1]} := by
  ext h
  rw [mem_infoFinset, horse_mem_S2]
  simp

theorem horse_terminal_iff {z : List (Fin 2)} :
    horseForm.base.form.IsFiniteTerminal z ↔
      z = [0, 0] ∨ z = [1, 0] ∨ z = [1, 1] ∨ z = [0, 1, 0] ∨ z = [0, 1, 1] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [horse_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ horseHist, (∀ a : Fin 2, z ++ [a] ∉ horseHist) →
        z = [0, 0] ∨ z = [1, 0] ∨ z = [1, 1] ∨ z = [0, 1, 0] ∨ z = [0, 1, 1] := by decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide

theorem horse_termSet : horseForm.termSet horse_finite =
    {[0, 0], [1, 0], [1, 1], [0, 1, 0], [0, 1, 1]} := by
  ext z
  rw [ImperfectGameForm.mem_termSet, horse_terminal_iff]
  simp

theorem horse_actionsAt {j : Fin 3} (S : horseForm.InfoSet j) (a : Fin 2) :
    a ∈ horseForm.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rw [horseForm.actionsAt_info hm, ExtensiveGameForm.mem_actionSet, horse_mem_H]
  rcases horse_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl | rfl, -⟩ <;>
    · revert a
      decide

theorem horse_liftPayoff (i : Fin 3) {z : List (Fin 2)}
    (hz : horseForm.base.form.IsFiniteTerminal z) :
    horseForm.base.liftPayoff (horsePay i) z = horseW z i := by
  simp only [ChanceGameForm.liftPayoff, hz, ↓reduceDIte, horsePay, Sum.elim_inl]

theorem horse_beh_sum {j : Fin 3} {β : horseForm.InfoSet j → Fin 2 → ℝ}
    (hβ : horseForm.IsBehavioral j β) (S : horseForm.InfoSet j) : β S 0 + β S 1 = 1 := by
  have h := (hβ S).2.2
  rwa [Fin.sum_univ_two] at h

/-- The outcome of a behavioral profile in Selten's horse. -/
theorem horse_bo (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ) :
    horseForm.behavOutcome horse_finite horse_h0 horsePay β [0] = β 0 horseS0 0 ∧
    horseForm.behavOutcome horse_finite horse_h0 horsePay β [1] = β 0 horseS0 1 ∧
    (∀ x, horseForm.behavOutcome horse_finite horse_h0 horsePay β [0, x] =
      β 0 horseS0 0 * β 1 horseS1 x) ∧
    (∀ x, horseForm.behavOutcome horse_finite horse_h0 horsePay β [1, x] =
      β 0 horseS0 1 * β 2 horseS2 x) ∧
    ∀ x, horseForm.behavOutcome horse_finite horse_h0 horsePay β [0, 1, x] =
      β 0 horseS0 0 * β 1 horseS1 1 * β 2 horseS2 x := by
  have e1 : ∀ a, horseForm.behavOutcome horse_finite horse_h0 horsePay β [a] =
      β 0 horseS0 a := fun a => by
    have e := horseForm.behavOutcome_append_movesAt horse_finite horse_h0 horsePay β horse_hm0 a
    simpa only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
      ImperfectGameForm.behavAt] using e
  have e2 : ∀ x, horseForm.behavOutcome horse_finite horse_h0 horsePay β [0, x] =
      β 0 horseS0 0 * β 1 horseS1 x := fun x => by
    have e := horseForm.behavOutcome_append_movesAt horse_finite horse_h0 horsePay β horse_hm1 x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, e1]
  refine ⟨e1 0, e1 1, e2, fun x => ?_, fun x => ?_⟩
  · have e := horseForm.behavOutcome_append_movesAt horse_finite horse_h0 horsePay β horse_hmD x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, e1]
  · have e := horseForm.behavOutcome_append_movesAt horse_finite horse_h0 horsePay β
      horse_hmCd x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
      horse_infoOfCd] at e
    rw [e, e2]

/-- Player `i`'s payoff after `(C, d)` (player 3's choice). -/
noncomputable def horseCd (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ) (i : Fin 3) : ℝ :=
  β 2 horseS2 0 * horseW [0, 1, 0] i + β 2 horseS2 1 * horseW [0, 1, 1] i

/-- Player `i`'s payoff after `D` (player 3's choice). -/
noncomputable def horseD (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ) (i : Fin 3) : ℝ :=
  β 2 horseS2 0 * horseW [1, 0] i + β 2 horseS2 1 * horseW [1, 1] i

/-- Player `i`'s payoff after `C`. -/
noncomputable def horseC (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ) (i : Fin 3) : ℝ :=
  β 1 horseS1 0 * horseW [0, 0] i + β 1 horseS1 1 * horseCd β i

theorem horse_behavPayoff (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ) (i : Fin 3) :
    horseForm.behavPayoff horse_finite horse_h0 horsePay β i =
      β 0 horseS0 0 * horseC β i + β 0 horseS0 1 * horseD β i := by
  obtain ⟨-, -, b2, b3, b4⟩ := horse_bo β
  unfold ImperfectGameForm.behavPayoff horseC horseCd horseD
  rw [horse_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [horse_liftPayoff i (horse_terminal_iff.mpr (Or.inl rfl)),
    horse_liftPayoff i (horse_terminal_iff.mpr (Or.inr (Or.inl rfl))),
    horse_liftPayoff i (horse_terminal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))),
    horse_liftPayoff i (horse_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    horse_liftPayoff i (horse_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
    b2, b3, b3, b4, b4]
  ring

/-- The expected payoff conditional on player 2's information set `{C}`. -/
theorem horse_cond1 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    (μ : (j : Fin 3) → horseForm.InfoSet j → List (Fin 2) → ℝ) (i : Fin 3) :
    condExpPayoff horseForm horse_finite horse_h0 horsePay β μ horseS1 i =
      μ 1 horseS1 [0] * horseC β i := by
  have p1 : ∀ x, pathProb horseForm horse_finite horse_h0 horsePay β [0] [0, x] =
      β 1 horseS1 x := fun x => by
    have e := pathProb_append_movesAt horseForm horse_finite horse_h0 horsePay β
      (List.prefix_refl [0]) horse_hm1 x
    simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt] using e
  have p2 : ∀ x, pathProb horseForm horse_finite horse_h0 horsePay β [0] [0, 1, x] =
      β 1 horseS1 1 * β 2 horseS2 x := fun x => by
    have e := pathProb_append_movesAt horseForm horse_finite horse_h0 horsePay β
      (h := [0]) (by decide) horse_hmCd x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
      horse_infoOfCd] at e
    rw [e, p1]
  have hc : ∀ z, condOutcome horseForm horse_finite horse_h0 horsePay β μ horseS1 z =
      if [0] <+: z then μ 1 horseS1 [0] *
        pathProb horseForm horse_finite horse_h0 horsePay β [0] z else 0 := by
    intro z
    unfold condOutcome
    rw [horse_infoFinset1, Finset.sum_singleton]
  unfold condExpPayoff horseC horseCd
  rw [horse_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [hc]
  have d1 : ([0] : List (Fin 2)) <+: [0, 0] := by decide
  have d2 : ¬ ([0] : List (Fin 2)) <+: [1, 0] := by decide
  have d3 : ¬ ([0] : List (Fin 2)) <+: [1, 1] := by decide
  have d4 : ([0] : List (Fin 2)) <+: [0, 1, 0] := by decide
  have d5 : ([0] : List (Fin 2)) <+: [0, 1, 1] := by decide
  simp only [d1, d2, d3, d4, d5, ↓reduceIte, p1, p2]
  rw [horse_liftPayoff i (horse_terminal_iff.mpr (Or.inl rfl)),
    horse_liftPayoff i (horse_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    horse_liftPayoff i (horse_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]
  ring

/-- The expected payoff conditional on player 3's information set `I = {D, (C, d)}`. -/
theorem horse_cond2 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    (μ : (j : Fin 3) → horseForm.InfoSet j → List (Fin 2) → ℝ) (i : Fin 3) :
    condExpPayoff horseForm horse_finite horse_h0 horsePay β μ horseS2 i =
      μ 2 horseS2 [1] * horseD β i + μ 2 horseS2 [0, 1] * horseCd β i := by
  have pD : ∀ x, pathProb horseForm horse_finite horse_h0 horsePay β [1] [1, x] =
      β 2 horseS2 x := fun x => by
    have e := pathProb_append_movesAt horseForm horse_finite horse_h0 horsePay β
      (List.prefix_refl [1]) horse_hmD x
    simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt] using e
  have pCd : ∀ x, pathProb horseForm horse_finite horse_h0 horsePay β [0, 1] [0, 1, x] =
      β 2 horseS2 x := fun x => by
    have e := pathProb_append_movesAt horseForm horse_finite horse_h0 horsePay β
      (List.prefix_refl [0, 1]) horse_hmCd x
    simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt, horse_infoOfCd] using e
  have hc : ∀ z, condOutcome horseForm horse_finite horse_h0 horsePay β μ horseS2 z =
      (if [1] <+: z then μ 2 horseS2 [1] *
          pathProb horseForm horse_finite horse_h0 horsePay β [1] z else 0) +
        (if [0, 1] <+: z then μ 2 horseS2 [0, 1] *
          pathProb horseForm horse_finite horse_h0 horsePay β [0, 1] z else 0) := by
    intro z
    unfold condOutcome
    rw [horse_infoFinset2, Finset.sum_pair (by decide)]
  unfold condExpPayoff horseD horseCd
  rw [horse_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [hc]
  have d1 : ¬ ([1] : List (Fin 2)) <+: [0, 0] := by decide
  have d2 : ¬ ([0, 1] : List (Fin 2)) <+: [0, 0] := by decide
  have d3 : ([1] : List (Fin 2)) <+: [1, 0] := by decide
  have d4 : ¬ ([0, 1] : List (Fin 2)) <+: [1, 0] := by decide
  have d5 : ([1] : List (Fin 2)) <+: [1, 1] := by decide
  have d6 : ¬ ([0, 1] : List (Fin 2)) <+: [1, 1] := by decide
  have d7 : ¬ ([1] : List (Fin 2)) <+: [0, 1, 0] := by decide
  have d8 : ([0, 1] : List (Fin 2)) <+: [0, 1, 0] := by decide
  have d9 : ¬ ([1] : List (Fin 2)) <+: [0, 1, 1] := by decide
  have d10 : ([0, 1] : List (Fin 2)) <+: [0, 1, 1] := by decide
  simp only [d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, ↓reduceIte, pD, pCd]
  rw [horse_liftPayoff i (horse_terminal_iff.mpr (Or.inr (Or.inl rfl))),
    horse_liftPayoff i (horse_terminal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))),
    horse_liftPayoff i (horse_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    horse_liftPayoff i (horse_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]
  ring

/-- Bayes' rule at `I`: `μ(D) = β₁(D) / (β₁(D) + β₁(C) β₂(d))`. -/
theorem horse_bayesD (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ) :
    bayesBeliefs horseForm horse_finite horse_h0 horsePay β 2 horseS2 [1] =
      β 0 horseS0 1 / (β 0 horseS0 1 + β 0 horseS0 0 * β 1 horseS1 1) := by
  obtain ⟨-, b1, b2, -, -⟩ := horse_bo β
  simp only [bayesBeliefs, horse_infoFinset2]
  rw [Finset.sum_pair (by decide), b1, b2]

/-- Bayes' rule at `I`: `μ(C, d) = β₁(C) β₂(d) / (β₁(D) + β₁(C) β₂(d))`. -/
theorem horse_bayesCd (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ) :
    bayesBeliefs horseForm horse_finite horse_h0 horsePay β 2 horseS2 [0, 1] =
      β 0 horseS0 0 * β 1 horseS1 1 / (β 0 horseS0 1 + β 0 horseS0 0 * β 1 horseS1 1) := by
  obtain ⟨-, b1, b2, -, -⟩ := horse_bo β
  simp only [bayesBeliefs, horse_infoFinset2]
  rw [Finset.sum_pair (by decide), b1, b2]

/-- Bayes' rule at `{C}`. -/
theorem horse_bayes1 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    (hC : β 0 horseS0 0 ≠ 0) :
    bayesBeliefs horseForm horse_finite horse_h0 horsePay β 1 horseS1 [0] = 1 := by
  obtain ⟨b0, -, -, -, -⟩ := horse_bo β
  simp only [bayesBeliefs, horse_infoFinset1, Finset.sum_singleton, b0]
  exact div_self hC

/-- The pure behavioral strategy taking the action `a`. -/
def horsePure {j : Fin 3} (a : Fin 2) : horseForm.InfoSet j → Fin 2 → ℝ :=
  fun _ b => if b = a then 1 else 0

theorem horsePure_isBehavioral {j : Fin 3} (a : Fin 2) :
    horseForm.IsBehavioral j (horsePure a) := by
  intro S
  refine ⟨fun b => ?_, fun b hb => absurd (horse_actionsAt S b) hb, ?_⟩
  · unfold horsePure
    split_ifs <;> norm_num
  · simp [horsePure]

/-! #### Deviations -/

theorem horse_two_le {x0 x1 a b P : ℝ} (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (hs : x0 + x1 = 1)
    (ha : a ≤ P) (hb : b ≤ P) : x0 * a + x1 * b ≤ P := by
  have e0 := mul_le_mul_of_nonneg_left ha h0
  have e1 := mul_le_mul_of_nonneg_left hb h1
  have e : P = (x0 + x1) * P := by rw [hs, one_mul]
  linarith

theorem horse_u01 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    (β' : horseForm.InfoSet 0 → Fin 2 → ℝ) : update β 0 β' 1 = β 1 :=
  update_of_ne (by decide) _ _

theorem horse_u02 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    (β' : horseForm.InfoSet 0 → Fin 2 → ℝ) : update β 0 β' 2 = β 2 :=
  update_of_ne (by decide) _ _

theorem horse_u10 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    (β' : horseForm.InfoSet 1 → Fin 2 → ℝ) : update β 1 β' 0 = β 0 :=
  update_of_ne (by decide) _ _

theorem horse_u12 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    (β' : horseForm.InfoSet 1 → Fin 2 → ℝ) : update β 1 β' 2 = β 2 :=
  update_of_ne (by decide) _ _

theorem horse_u20 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    (β' : horseForm.InfoSet 2 → Fin 2 → ℝ) : update β 2 β' 0 = β 0 :=
  update_of_ne (by decide) _ _

theorem horse_u21 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    (β' : horseForm.InfoSet 2 → Fin 2 → ℝ) : update β 2 β' 1 = β 1 :=
  update_of_ne (by decide) _ _

/-- A deviation of player 1. -/
theorem horse_upd0 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    (β' : horseForm.InfoSet 0 → Fin 2 → ℝ) (i : Fin 3) :
    horseForm.behavPayoff horse_finite horse_h0 horsePay (update β 0 β') i =
      β' horseS0 0 * horseC β i + β' horseS0 1 * horseD β i := by
  rw [horse_behavPayoff]
  simp only [horseC, horseCd, horseD, update_self, horse_u01, horse_u02]

/-- A deviation of player 2. -/
theorem horse_upd1 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    {β' : horseForm.InfoSet 1 → Fin 2 → ℝ} (hβ' : horseForm.IsBehavioral 1 β') (i : Fin 3) :
    horseForm.behavPayoff horse_finite horse_h0 horsePay (update β 1 β') i =
      β' horseS1 0 * (β 0 horseS0 0 * horseW [0, 0] i + β 0 horseS0 1 * horseD β i) +
        β' horseS1 1 * (β 0 horseS0 0 * horseCd β i + β 0 horseS0 1 * horseD β i) := by
  have hs := horse_beh_sum hβ' horseS1
  rw [horse_behavPayoff]
  simp only [horseC, horseCd, horseD, update_self, horse_u10, horse_u12]
  linear_combination (-(β 0 horseS0 1 * (β 2 horseS2 0 * horseW [1, 0] i +
    β 2 horseS2 1 * horseW [1, 1] i))) * hs

/-- A deviation of player 3. -/
theorem horse_upd2 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    {β' : horseForm.InfoSet 2 → Fin 2 → ℝ} (hβ' : horseForm.IsBehavioral 2 β') (i : Fin 3) :
    horseForm.behavPayoff horse_finite horse_h0 horsePay (update β 2 β') i =
      β' horseS2 0 * (β 0 horseS0 0 * (β 1 horseS1 0 * horseW [0, 0] i +
          β 1 horseS1 1 * horseW [0, 1, 0] i) + β 0 horseS0 1 * horseW [1, 0] i) +
        β' horseS2 1 * (β 0 horseS0 0 * (β 1 horseS1 0 * horseW [0, 0] i +
          β 1 horseS1 1 * horseW [0, 1, 1] i) + β 0 horseS0 1 * horseW [1, 1] i) := by
  have hs := horse_beh_sum hβ' horseS2
  rw [horse_behavPayoff]
  simp only [horseC, horseCd, horseD, update_self, horse_u20, horse_u21]
  linear_combination (-(β 0 horseS0 0 * β 1 horseS1 0 * horseW [0, 0] i)) * hs

/-- **Nash equilibria of Selten's horse by pure deviations.** -/
theorem horse_isBehavNE_iff {β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ}
    (hβ : ∀ j, horseForm.IsBehavioral j (β j)) :
    horseForm.IsBehavNE horse_finite horse_h0 horsePay β ↔
      (horseC β 0 ≤ horseForm.behavPayoff horse_finite horse_h0 horsePay β 0 ∧
        horseD β 0 ≤ horseForm.behavPayoff horse_finite horse_h0 horsePay β 0) ∧
      (β 0 horseS0 0 * horseW [0, 0] 1 + β 0 horseS0 1 * horseD β 1 ≤
          horseForm.behavPayoff horse_finite horse_h0 horsePay β 1 ∧
        β 0 horseS0 0 * horseCd β 1 + β 0 horseS0 1 * horseD β 1 ≤
          horseForm.behavPayoff horse_finite horse_h0 horsePay β 1) ∧
      (β 0 horseS0 0 * (β 1 horseS1 0 * horseW [0, 0] 2 +
          β 1 horseS1 1 * horseW [0, 1, 0] 2) + β 0 horseS0 1 * horseW [1, 0] 2 ≤
          horseForm.behavPayoff horse_finite horse_h0 horsePay β 2 ∧
        β 0 horseS0 0 * (β 1 horseS1 0 * horseW [0, 0] 2 +
          β 1 horseS1 1 * horseW [0, 1, 1] 2) + β 0 horseS0 1 * horseW [1, 1] 2 ≤
          horseForm.behavPayoff horse_finite horse_h0 horsePay β 2) := by
  constructor
  · rintro ⟨-, h⟩
    have a0 := h 0 _ (horsePure_isBehavioral (j := 0) 0)
    have a1 := h 0 _ (horsePure_isBehavioral (j := 0) 1)
    have b0 := h 1 _ (horsePure_isBehavioral (j := 1) 0)
    have b1 := h 1 _ (horsePure_isBehavioral (j := 1) 1)
    have c0 := h 2 _ (horsePure_isBehavioral (j := 2) 0)
    have c1 := h 2 _ (horsePure_isBehavioral (j := 2) 1)
    rw [horse_upd0] at a0 a1
    rw [horse_upd1 β (horsePure_isBehavioral 0)] at b0
    rw [horse_upd1 β (horsePure_isBehavioral 1)] at b1
    rw [horse_upd2 β (horsePure_isBehavioral 0)] at c0
    rw [horse_upd2 β (horsePure_isBehavioral 1)] at c1
    simp only [horsePure, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, one_mul, zero_mul,
      add_zero, zero_add] at a0 a1 b0 b1 c0 c1
    exact ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩
  · rintro ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩
    refine ⟨hβ, fun i β' hβ' => ?_⟩
    have hs : ∀ S, β' S 0 + β' S 1 = 1 := horse_beh_sum hβ'
    have hn := fun S => (hβ' S).1
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · rw [horse_upd0]
      exact horse_two_le (hn _ 0) (hn _ 1) (hs _) a0 a1
    · rw [horse_upd1 β hβ']
      exact horse_two_le (hn _ 0) (hn _ 1) (hs _) b0 b1
    · rw [horse_upd2 β hβ']
      exact horse_two_le (hn _ 0) (hn _ 1) (hs _) c0 c1

/-- **Example 225.2** (O&R, p. 225), Selten's horse: the Nash equilibria are exactly the
profiles of the first type (`β₁(∅)(D) = 1`, `1/3 ≤ β₂(C)(c) ≤ 1`, `β₃(I)(L) = 1`) and of the
second type (`β₁(∅)(C) = 1`, `β₂(C)(c) = 1`, `3/4 ≤ β₃(I)(R) ≤ 1`). -/
theorem example_225_2 {β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ}
    (hβ : ∀ j, horseForm.IsBehavioral j (β j)) :
    horseForm.IsBehavNE horse_finite horse_h0 horsePay β ↔
      (β 0 horseS0 1 = 1 ∧ 1 / 3 ≤ β 1 horseS1 0 ∧ β 2 horseS2 0 = 1) ∨
      (β 0 horseS0 0 = 1 ∧ β 1 horseS1 0 = 1 ∧ 3 / 4 ≤ β 2 horseS2 1) := by
  rw [horse_isBehavNE_iff hβ, horse_behavPayoff, horse_behavPayoff, horse_behavPayoff]
  have s0 := horse_beh_sum (hβ 0) horseS0
  have s1 := horse_beh_sum (hβ 1) horseS1
  have s2 := horse_beh_sum (hβ 2) horseS2
  have n0 := (hβ 0 horseS0).1
  have n1 := (hβ 1 horseS1).1
  have n2 := (hβ 2 horseS2).1
  have hp := n0 0
  have hp' := n0 1
  have hq := n1 0
  have hq' := n1 1
  have hr := n2 0
  have hr' := n2 1
  clear n0 n1 n2 hβ
  simp only [horseC, horseCd, horseD, horseW, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  norm_num
  generalize β 0 horseS0 0 = p at *
  generalize β 0 horseS0 1 = p' at *
  generalize β 1 horseS1 0 = q at *
  generalize β 1 horseS1 1 = q' at *
  generalize β 2 horseS2 0 = r at *
  generalize β 2 horseS2 1 = r' at *
  obtain rfl : p' = 1 - p := by linarith
  obtain rfl : q' = 1 - q := by linarith
  obtain rfl : r' = 1 - r := by linarith
  constructor
  · rintro ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩
    rcases eq_or_lt_of_le hp with hp0 | hp0
    · subst hp0
      left
      have hr1 : r = 1 := by linarith
      subst hr1
      refine ⟨by ring, by linarith, rfl⟩
    · right
      -- player 1 is indifferent: `C` is a best reply
      have P0 : 1 * q + 4 * r * (1 - q) =
          p * (q + 4 * r * (1 - q)) + (1 - p) * (3 * r) := by
        have t1 := mul_nonneg hp (show 0 ≤ p * (q + 4 * r * (1 - q)) + (1 - p) * (3 * r) -
          (q + 4 * r * (1 - q)) by linarith)
        have t2 := mul_nonneg hp' (show 0 ≤ p * (q + 4 * r * (1 - q)) + (1 - p) * (3 * r) -
          3 * r by linarith)
        have z : p * (p * (q + 4 * r * (1 - q)) + (1 - p) * (3 * r) - (q + 4 * r * (1 - q))) =
            0 := by linarith
        rcases mul_eq_zero.mp z with h | h
        · linarith
        · linarith
      rcases eq_or_lt_of_le (show q ≤ 1 by linarith) with hq1 | hq1
      · subst hq1
        have hr4 : r ≤ 1 / 4 := by nlinarith
        rcases eq_or_lt_of_le (show p ≤ 1 by linarith) with hp1 | hp1
        · subst hp1
          refine ⟨rfl, rfl, by linarith⟩
        · exfalso
          have t1 := mul_nonneg hp (show 0 ≤ p * 1 + (1 - p) * (3 * r) - 1 by linarith)
          have t2 := mul_nonneg hp' (show 0 ≤ p * 1 + (1 - p) * (3 * r) - 3 * r by linarith)
          have z : (1 - p) * (p * 1 + (1 - p) * (3 * r) - 3 * r) = 0 := by nlinarith
          rcases mul_eq_zero.mp z with h | h
          · linarith
          · nlinarith
      · exfalso
        -- player 2 is not sure to choose `c`: `d` is a best reply, so `r ≥ 1/4`
        have hd : 4 * r * p + 3 * r * (1 - p) ≥ p + 3 * r * (1 - p) := by
          have t1 := mul_nonneg hq (show 0 ≤ p * (q + 4 * r * (1 - q)) + (1 - p) * (3 * r) -
            (p + 3 * r * (1 - p)) by nlinarith)
          have t2 := mul_nonneg hq' (show 0 ≤ p * (q + 4 * r * (1 - q)) + (1 - p) * (3 * r) -
            (4 * r * p + 3 * r * (1 - p)) by nlinarith)
          have z : (1 - q) * (p * (q + 4 * r * (1 - q)) + (1 - p) * (3 * r) -
              (4 * r * p + 3 * r * (1 - p))) = 0 := by nlinarith
          rcases mul_eq_zero.mp z with h | h
          · linarith
          · nlinarith
        have hr4 : 1 / 4 ≤ r := by nlinarith
        -- player 3: `L` is a best reply
        have hL : 2 * (1 - p) ≥ p * (1 - q) := by
          have t1 := mul_nonneg hr (show 0 ≤ p * (q + (1 - q) * (1 - r)) + (1 - p) * (2 * r) -
            (p * q + 2 * (1 - p)) by nlinarith)
          have t2 := mul_nonneg hr' (show 0 ≤ p * (q + (1 - q) * (1 - r)) +
            (1 - p) * (2 * r) - (p * q + p * (1 - q)) by nlinarith)
          have z : r * (p * (q + (1 - q) * (1 - r)) + (1 - p) * (2 * r) -
              (p * q + 2 * (1 - p))) = 0 := by nlinarith
          rcases mul_eq_zero.mp z with h | h
          · linarith
          · nlinarith
        rcases eq_or_lt_of_le (show p ≤ 1 by linarith) with hp1 | hp1
        · subst hp1
          linarith
        · -- player 1 is indifferent between `C` and `D`
          have hCD : q + 4 * r * (1 - q) = 3 * r := by
            have z : (1 - p) * (p * (q + 4 * r * (1 - q)) + (1 - p) * (3 * r) - 3 * r) = 0 := by
              nlinarith
            rcases mul_eq_zero.mp z with h | h
            · linarith
            · linarith
          rcases eq_or_lt_of_le hq with hq0 | hq0
          · subst hq0
            linarith
          · have hc : p + 3 * r * (1 - p) = 4 * r * p + 3 * r * (1 - p) := by
              have z : q * (p * (q + 4 * r * (1 - q)) + (1 - p) * (3 * r) -
                  (p + 3 * r * (1 - p))) = 0 := by nlinarith
              rcases mul_eq_zero.mp z with h | h
              · linarith
              · nlinarith
            have hr' : r = 1 / 4 := by nlinarith
            subst hr'
            linarith
  · rintro (⟨hp1, hq3, rfl⟩ | ⟨rfl, rfl, hr4⟩)
    · have hp0 : p = 0 := by linarith
      subst hp0
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-- **Example 225.2** (O&R, pp. 225-226), first type. If `β₂(C)(c) ≥ 1/3` and `β₃(I)(L) = 1`
(in particular for every Nash equilibrium of the first type) no assessment `(β, μ)` is
sequentially rational: at player 2's singleton information set `{C}` the action `d` gives `4`,
while `β₂` gives `4 - 3 β₂(C)(c) ≤ 3`. So no Nash equilibrium of the first type is part of a
sequential equilibrium. -/
theorem example_225_2_type1 {β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ}
    {μ : (j : Fin 3) → horseForm.InfoSet j → List (Fin 2) → ℝ}
    (hA : IsAssessment horseForm horse_finite β μ) (hq : 1 / 3 ≤ β 1 horseS1 0)
    (hr : β 2 horseS2 0 = 1) :
    ¬ IsSeqRational horseForm horse_finite horse_h0 horsePay β μ := by
  intro hSR
  have hμ1 : μ 1 horseS1 [0] = 1 := by
    have := (hA.2 1 horseS1).2
    rwa [horse_infoFinset1, Finset.sum_singleton] at this
  have s1 := horse_beh_sum (hA.1 1) horseS1
  have s2 := horse_beh_sum (hA.1 2) horseS2
  have h := hSR 1 horseS1 _ (horsePure_isBehavioral (j := 1) 1)
  rw [horse_cond1, horse_cond1, hμ1] at h
  simp only [horseC, horseCd, update_self, horse_u12, horsePure, horseW, hr,
    show β 2 horseS2 1 = 0 by linarith] at h
  norm_num at h
  linarith

/-- The belief system of Example 225.2 with `μ(I)(D) = 1/3` (and `μ(I)(C, d) = 2/3`). -/
noncomputable def horseBel : (j : Fin 3) → horseForm.InfoSet j → List (Fin 2) → ℝ :=
  fun j _ h => if j = 2 then (if h = [1] then 1 / 3 else 2 / 3) else 1

/-- The trembles `δₙ = εₙ / 2 ≤ 1/4` of the consistency sequence of Example 225.2. -/
noncomputable def horseDelta (n : ℕ) : ℝ := seqEps n / 2

theorem horseDelta_pos (n : ℕ) : 0 < horseDelta n := by
  have := seqEps_pos n
  unfold horseDelta
  linarith

theorem horseDelta_le (n : ℕ) : horseDelta n ≤ 1 / 4 := by
  have := seqEps_le_half n
  unfold horseDelta
  linarith

theorem tendsto_horseDelta : Tendsto horseDelta atTop (𝓝 0) := by
  have := tendsto_seqEps.div_const 2
  rw [zero_div] at this
  exact this

/-- The corrected consistency sequence of Example 225.2 (p. 226): `β₁ⁿ(D) = δ`,
`β₂ⁿ(d) = 2δ / (1 - δ)` (the book prints `β₂ᵉ(C)(c) = 2ε/(1 - ε)`), `β₃ⁿ(R) = β₃(R) - δ`. -/
noncomputable def horseSeq (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ) (n : ℕ) :
    (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ :=
  fun j S a =>
    if j = 0 then (if a = 0 then 1 - horseDelta n else horseDelta n)
    else if j = 1 then
      (if a = 0 then 1 - 2 * horseDelta n / (1 - horseDelta n)
        else 2 * horseDelta n / (1 - horseDelta n))
    else (if a = 0 then β j S 0 + horseDelta n else β j S 1 - horseDelta n)

theorem horse_trem_lt (n : ℕ) : 2 * horseDelta n / (1 - horseDelta n) < 1 := by
  have h0 := horseDelta_pos n
  have h1 := horseDelta_le n
  rw [div_lt_one (by linarith)]
  linarith

theorem horse_trem_pos (n : ℕ) : 0 < 2 * horseDelta n / (1 - horseDelta n) := by
  have h0 := horseDelta_pos n
  have h1 := horseDelta_le n
  exact div_pos (by linarith) (by linarith)

/-- **Example 225.2** (O&R, p. 226), second type. For every Nash equilibrium `β` of the second
type (`β₁(C) = 1`, `β₂(c) = 1`, `β₃(R) ≥ 3/4`), `(β, μ)` with `μ(I)(D) = 1/3` is a sequential
equilibrium (player 3 is then indifferent: `2 · 1/3 = 1 · 2/3`). Consistency is verified by the
corrected sequence `horseSeq` (Bayes' rule gives exactly `μⁿ(I)(D) = δ / (δ + 2δ) = 1/3`). -/
theorem example_225_2_type2 {β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ}
    (hβ : ∀ j, horseForm.IsBehavioral j (β j)) (hp : β 0 horseS0 0 = 1)
    (hq : β 1 horseS1 0 = 1) (hr : 3 / 4 ≤ β 2 horseS2 1) :
    IsSeqEquilibrium horseForm horse_finite horse_h0 horsePay β horseBel := by
  have s0 := horse_beh_sum (hβ 0) horseS0
  have s1 := horse_beh_sum (hβ 1) horseS1
  have s2 := horse_beh_sum (hβ 2) horseS2
  have hp' : β 0 horseS0 1 = 0 := by linarith
  have hq' : β 1 horseS1 1 = 0 := by linarith
  have hr0 := (hβ 2 horseS2).1 0
  have hμ : IsBeliefs horseForm horse_finite horseBel := by
    intro j S
    refine ⟨fun h _ => by unfold horseBel; split_ifs <;> norm_num, ?_⟩
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · obtain rfl := horse_infoSet0 S
      have e : infoFinset horseForm horse_finite horseS0.1 = {[]} := by
        ext h
        rw [mem_infoFinset, horse_S0_eq]
        simp
      rw [e, Finset.sum_singleton]
      simp [horseBel]
    · obtain rfl := horse_infoSet1 S
      rw [horse_infoFinset1, Finset.sum_singleton]
      simp [horseBel]
    · obtain rfl := horse_infoSet2 S
      rw [horse_infoFinset2, Finset.sum_pair (by decide)]
      norm_num [horseBel]
  refine ⟨⟨hβ, hμ⟩, fun i S β' hβ' => ?_, horseSeq β, fun n => ?_, ?_, fun j S h hh => ?_⟩
  · -- sequential rationality
    have hs : ∀ S, β' S 0 + β' S 1 = 1 := horse_beh_sum hβ'
    have hn := fun S => (hβ' S).1
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · obtain rfl := horse_infoSet0 S
      rw [condExpPayoff_root horseForm horse_finite horse_h0 _ _ _ horseS0 horse_S0_eq,
        condExpPayoff_root horseForm horse_finite horse_h0 _ _ _ horseS0 horse_S0_eq,
        horse_upd0, horse_behavPayoff]
      simp only [horseBel, horseC, horseCd, horseD, horseW, hp, hp', hq, hq']
      norm_num
      have hr3 : β 2 horseS2 0 * 3 ≤ 1 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hr3 (hn horseS0 1), hs horseS0]
    · obtain rfl := horse_infoSet1 S
      rw [horse_cond1, horse_cond1]
      simp only [horseBel, horseC, horseCd, update_self, horse_u12, horseW, hq, hq']
      norm_num
      have hr4 : β 2 horseS2 0 * 4 ≤ 1 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hr4 (hn horseS1 1), hs horseS1]
    · obtain rfl := horse_infoSet2 S
      rw [horse_cond2, horse_cond2]
      simp only [horseBel, horseD, horseCd, update_self, horseW]
      norm_num
      linarith [hs horseS2]
  · -- the sequence is completely mixed
    have d0 := horseDelta_pos n
    have d1 := horseDelta_le n
    have t0 := horse_trem_pos n
    have t1 := horse_trem_lt n
    refine ⟨fun j S => ⟨fun a => ?_, fun a ha => absurd (horse_actionsAt S a) ha, ?_⟩,
      fun j S a _ => ?_⟩
    · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      · simp only [horseSeq, ↓reduceIte]
        split_ifs <;> linarith
      · simp only [horseSeq, Fin.isValue, one_ne_zero, ↓reduceIte]
        split_ifs <;> linarith
      · obtain rfl := horse_infoSet2 S
        simp only [horseSeq, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        split_ifs <;> linarith
    · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      · simp [horseSeq, Fin.sum_univ_two]
      · simp [horseSeq, Fin.sum_univ_two]
      · simp only [horseSeq, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.sum_univ_two]
        have := horse_beh_sum (hβ 2) S
        linarith
    · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      · simp only [horseSeq, ↓reduceIte]
        split_ifs <;> linarith
      · simp only [horseSeq, Fin.isValue, one_ne_zero, ↓reduceIte]
        split_ifs <;> linarith
      · obtain rfl := horse_infoSet2 S
        simp only [horseSeq, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        split_ifs <;> linarith
  · -- the sequence converges to `β`
    have ht : Tendsto (fun n => 2 * horseDelta n / (1 - horseDelta n)) atTop (𝓝 0) := by
      have := (tendsto_horseDelta.const_mul 2).div (tendsto_horseDelta.const_sub 1)
        (by norm_num : (1 : ℝ) - 0 ≠ 0)
      rw [mul_zero, zero_div] at this
      exact this
    refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun S => tendsto_pi_nhds.mpr
      fun a => ?_
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · obtain rfl := horse_infoSet0 S
      fin_cases a
      · simpa [horseSeq, hp] using tendsto_horseDelta.const_sub 1
      · simpa [horseSeq, hp'] using tendsto_horseDelta
    · obtain rfl := horse_infoSet1 S
      fin_cases a
      · simpa [horseSeq, hq] using ht.const_sub 1
      · simpa [horseSeq, hq'] using ht
    · fin_cases a
      · simpa [horseSeq] using tendsto_horseDelta.const_add (β 2 S 0)
      · simpa [horseSeq] using (tendsto_const_nhds (x := β 2 S 1)).sub tendsto_horseDelta
  · -- the Bayes beliefs converge to `μ`
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · obtain rfl := horse_infoSet0 S
      rw [horse_S0_eq, Set.mem_singleton_iff] at hh
      subst hh
      simp only [bayesBeliefs_root horseForm horse_finite horse_h0 _ _ horseS0 horse_S0_eq]
      simp [horseBel]
    · obtain rfl := horse_infoSet1 S
      rw [horse_S1_eq, Set.mem_singleton_iff] at hh
      subst hh
      have hC : ∀ n, horseSeq β n 0 horseS0 0 ≠ 0 := fun n => by
        have := horseDelta_le n
        simp only [horseSeq, ↓reduceIte]
        linarith
      simp only [horse_bayes1 _ (hC _)]
      simp [horseBel]
    · obtain rfl := horse_infoSet2 S
      have e : ∀ n, horseSeq β n 0 horseS0 0 * horseSeq β n 1 horseS1 1 =
          2 * horseDelta n := fun n => by
        have hne : 1 - horseDelta n ≠ 0 := by linarith [horseDelta_le n]
        simp only [horseSeq, Fin.isValue, ↓reduceIte, one_ne_zero]
        field_simp
      rcases horse_mem_S2.mp hh with rfl | rfl
      · have : ∀ n, bayesBeliefs horseForm horse_finite horse_h0 horsePay (horseSeq β n) 2 horseS2
            [1] = 1 / 3 := fun n => by
          have := horseDelta_pos n
          rw [horse_bayesD, e]
          simp only [horseSeq, Fin.isValue, ↓reduceIte, one_ne_zero]
          field_simp
          ring
        simp only [this]
        simp [horseBel]
      · have : ∀ n, bayesBeliefs horseForm horse_finite horse_h0 horsePay (horseSeq β n) 2 horseS2
            [0, 1] = 2 / 3 := fun n => by
          have := horseDelta_pos n
          rw [horse_bayesCd, e]
          simp only [horseSeq, Fin.isValue, ↓reduceIte, one_ne_zero]
          field_simp
          ring
        simp only [this]
        simp [horseBel]

/-- The book's sequence for Example 225.2 (p. 226): `β₁ᵉ(C) = 1 - ε`, `β₂ᵉ(C)(c) = 2ε/(1 - ε)`,
`β₃ᵉ(R) = β₃(R) - ε`. -/
noncomputable def horsePrinted (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ) (ε : ℝ) :
    (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ :=
  fun j S a =>
    if j = 0 then (if a = 0 then 1 - ε else ε)
    else if j = 1 then (if a = 0 then 2 * ε / (1 - ε) else 1 - 2 * ε / (1 - ε))
    else (if a = 0 then β j S 0 + ε else β j S 1 - ε)

/-- **Example 225.2** (O&R, p. 226), the printed sequence is wrong. For a Nash equilibrium of the
second type (`β₂(C)(c) = 1`), the book's sequence with `β₂ᵉ(C)(c) = 2ε/(1 - ε)` does not converge
to `β` along any `ε → 0` (its `c`-coordinate tends to `0`); the probability `2ε/(1 - ε)` belongs
to `d` (`example_225_2_type2`, as on p. 252). -/
theorem example_225_2_printed_false (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    (hq : β 1 horseS1 0 = 1) {εs : ℕ → ℝ} (hε : Tendsto εs atTop (𝓝 0)) :
    ¬ Tendsto (fun n => horsePrinted β (εs n)) atTop (𝓝 β) := by
  intro h
  have h1 := tendsto_coord horseForm h 1 horseS1 0
  have h2 : Tendsto (fun n => horsePrinted β (εs n) 1 horseS1 0) atTop (𝓝 0) := by
    have := (hε.const_mul 2).div (hε.const_sub 1) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [mul_zero, zero_div] at this
    refine this.congr fun n => ?_
    simp [horsePrinted]
  have := tendsto_nhds_unique h1 h2
  rw [hq] at this
  norm_num at this

/-! ### Example 223.1 (Figure 224.1)

Chance chooses `A = 0` or `B = 1` with probability `1/2` each; after `A` players 1, 2, 3 (`0`,
`1`, `2`) move in this order, after `B` in the order 3, 2, 1, each choosing `Out = 0` (ending
the game) or `C = 1`. Player 1's information set is `{(A), (B, C, C)}`, player 2's
`I = {(A, C), (B, C)}`, player 3's `{(A, C, C), (B)}`. -/

/-- The histories of Figure 224.1. -/
def fig224Hist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [0, 1, 0], [0, 1, 1], [0, 1, 1, 0], [0, 1, 1, 1],
    [1, 0], [1, 1], [1, 1, 0], [1, 1, 1], [1, 1, 1, 0], [1, 1, 1, 1]]

/-- Chance moves at the start; then players 1, 2, 3 after `A` and 3, 2, 1 after `B`. -/
def fig224Player : List (Fin 2) → Option (Fin 3)
  | [] => none
  | [0] => some 0
  | [0, 1] => some 1
  | [0, 1, 1] => some 2
  | [1] => some 2
  | [1, 1] => some 1
  | _ => some 0

/-- The histories, player function and chance move (`A`, `B` equally likely) of
Figure 224.1. -/
noncomputable abbrev fig224Base : ChanceGameForm (Fin 3) (Fin 2) where
  form := ExtensiveGameForm.ofList fig224Hist (by decide) (by decide) fig224Player
  chance _ _ := PMF.uniformOfFintype (Fin 2)
  chance_mem h hc a ha := by
    clear ha
    obtain ⟨⟨⟨y, hy, rfl⟩, -⟩, hp⟩ := hc
    have key : ∀ a, ∀ h ∈ fig224Hist, fig224Player h = none → h ++ [a] ∈ fig224Hist := by
      decide
    exact ExtensiveGameForm.mem_ofList.mpr (key a h hy hp)

/-- The information sets of Figure 224.1. -/
def fig224Info : List (Fin 2) → List (List (Fin 2))
  | [0] => [[0], [1, 1, 1]]
  | [1, 1, 1] => [[0], [1, 1, 1]]
  | [0, 1] => [[0, 1], [1, 1]]
  | [1, 1] => [[0, 1], [1, 1]]
  | [0, 1, 1] => [[0, 1, 1], [1]]
  | [1] => [[0, 1, 1], [1]]
  | _ => []

/-- **Figure 224.1** (O&R, p. 224): the game form of Example 223.1 (Kreps and Ramey). -/
noncomputable abbrev fig224Form : ImperfectGameForm (Fin 3) (Fin 2) :=
  ofLists fig224Base fig224Hist fig224Player (fun _ => Iff.rfl) (fun _ => rfl) fig224Info
    (by decide)

theorem fig224_mem_H {h : List (Fin 2)} : h ∈ fig224Form.base.form.H ↔ h ∈ fig224Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem fig224_finite : fig224Form.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite fig224Hist (by decide) (by decide) _)

theorem fig224_chance : fig224Form.base.IsChanceHistory [] :=
  ⟨⟨fig224_mem_H.mpr (by decide), 0, fig224_mem_H.mpr (by decide)⟩, rfl⟩

theorem fig224_h0 : fig224Form.base.form.IsNonterminal [] := fig224_chance.1

theorem fig224_chance_half (a : Fin 2) :
    (fig224Form.base.chance [] fig224_chance a).toReal = 1 / 2 := by
  change (PMF.uniformOfFintype (Fin 2) a).toReal = 1 / 2
  simp [PMF.uniformOfFintype_apply]

theorem fig224_movesAt_of {i : Fin 3} {h : List (Fin 2)}
    (hh : (∃ y ∈ fig224Hist, h = y) ∧ (∃ a, ∃ y ∈ fig224Hist, h ++ [a] = y) ∧
      fig224Player h = some i) : MovesAt fig224Form.base i h :=
  (movesAt_iff_list (L := fig224Hist) (P := fig224Player) (fun _ => Iff.rfl)
    (fun _ => rfl)).mpr hh

theorem fig224_hm1A : MovesAt fig224Form.base 0 [0] := fig224_movesAt_of (by decide)

theorem fig224_hm2A : MovesAt fig224Form.base 1 [0, 1] := fig224_movesAt_of (by decide)

theorem fig224_hm3A : MovesAt fig224Form.base 2 [0, 1, 1] := fig224_movesAt_of (by decide)

theorem fig224_hm3B : MovesAt fig224Form.base 2 [1] := fig224_movesAt_of (by decide)

theorem fig224_hm2B : MovesAt fig224Form.base 1 [1, 1] := fig224_movesAt_of (by decide)

/-- Player 1's information set `{(A), (B, C, C)}`. -/
noncomputable abbrev fig224I1 : fig224Form.InfoSet 0 := fig224Form.infoOf fig224_hm1A

/-- Player 2's information set `I = {(A, C), (B, C)}`. -/
noncomputable abbrev fig224I2 : fig224Form.InfoSet 1 := fig224Form.infoOf fig224_hm2A

/-- Player 3's information set `{(A, C, C), (B)}`. -/
noncomputable abbrev fig224I3 : fig224Form.InfoSet 2 := fig224Form.infoOf fig224_hm3A

theorem fig224_mem_I1 {h : List (Fin 2)} : h ∈ fig224I1.1 ↔ h = [0] ∨ h = [1, 1, 1] := by
  change h ∈ fig224Info [0] ↔ _
  simp [fig224Info]

theorem fig224_mem_I2 {h : List (Fin 2)} : h ∈ fig224I2.1 ↔ h = [0, 1] ∨ h = [1, 1] := by
  change h ∈ fig224Info [0, 1] ↔ _
  simp [fig224Info]

theorem fig224_mem_I3 {h : List (Fin 2)} : h ∈ fig224I3.1 ↔ h = [0, 1, 1] ∨ h = [1] := by
  change h ∈ fig224Info [0, 1, 1] ↔ _
  simp [fig224Info]

theorem fig224_infoOf3B : fig224Form.infoOf fig224_hm3B = fig224I3 := Subtype.ext rfl

theorem fig224_infoOf2B : fig224Form.infoOf fig224_hm2B = fig224I2 := Subtype.ext rfl

theorem fig224_infoFinset2 :
    infoFinset fig224Form fig224_finite fig224I2.1 = {[0, 1], [1, 1]} := by
  ext h
  rw [mem_infoFinset, fig224_mem_I2]
  simp

variable (u : Fin 3 → fig224Form.base.form.Terminal → ℝ)

/-- In Figure 224.1, `O(β)(A, C) = β₁(C) / 2` and `O(β)(B, C) = β₃(C) / 2`. -/
theorem fig224_bo (β : (j : Fin 3) → fig224Form.InfoSet j → Fin 2 → ℝ) :
    fig224Form.behavOutcome fig224_finite fig224_h0 u β [0, 1] = 1 / 2 * β 0 fig224I1 1 ∧
    fig224Form.behavOutcome fig224_finite fig224_h0 u β [1, 1] = 1 / 2 * β 2 fig224I3 1 := by
  have c : ∀ a, fig224Form.behavOutcome fig224_finite fig224_h0 u β [a] = 1 / 2 := fun a => by
    have := fig224Form.behavOutcome_append_chance fig224_finite fig224_h0 u β fig224_chance a
    rw [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul, fig224_chance_half] at this
    exact this
  have e1 := fig224Form.behavOutcome_append_movesAt fig224_finite fig224_h0 u β fig224_hm1A 1
  have e3 := fig224Form.behavOutcome_append_movesAt fig224_finite fig224_h0 u β fig224_hm3B 1
  simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
    fig224_infoOf3B] at e1 e3
  rw [e1, e3, c, c]
  exact ⟨rfl, rfl⟩

/-- **Example 223.1** (O&R, pp. 223-224), Figure 224.1.
(1) If `β₁ = β₃ = Out` then player 2's information set `I` is not reached.
(2) Any profile of behavioral strategies whose Bayes belief at `I` gives positive probability to
both `(A, C)` and `(B, C)` has `β₁(C) > 0` and `β₃(C) > 0`, so it differs from such a `β`.
(3) Player 2's conditional outcome `O(β, μ | I)` still uses `β₃` after `(A, C)`:
`O(β, μ | I)(A, C, C, C) = μ(I)(A, C) · β₂(I)(C) · β₃(C)`, which is `0` when `β₃ = Out` (his
explanation of the past is inconsistent with his expectation of the future).
(4) The information sets are unordered: each of the three precedes another on one path and
follows it on the other (after `A` the order is 1, 2, 3, after `B` it is 3, 2, 1; claim 12.2.g's
situation). -/
theorem example_223_1 :
    (∀ β : (j : Fin 3) → fig224Form.InfoSet j → Fin 2 → ℝ, β 0 fig224I1 1 = 0 →
      β 2 fig224I3 1 = 0 →
        ∀ h ∈ fig224I2.1, fig224Form.behavOutcome fig224_finite fig224_h0 u β h = 0) ∧
    (∀ β : (j : Fin 3) → fig224Form.InfoSet j → Fin 2 → ℝ, 0 ≤ β 0 fig224I1 1 →
      0 ≤ β 2 fig224I3 1 →
      0 < bayesBeliefs fig224Form fig224_finite fig224_h0 u β 1 fig224I2 [0, 1] →
      0 < bayesBeliefs fig224Form fig224_finite fig224_h0 u β 1 fig224I2 [1, 1] →
        0 < β 0 fig224I1 1 ∧ 0 < β 2 fig224I3 1) ∧
    (∀ (β : (j : Fin 3) → fig224Form.InfoSet j → Fin 2 → ℝ)
      (μ : (j : Fin 3) → fig224Form.InfoSet j → List (Fin 2) → ℝ),
        condOutcome fig224Form fig224_finite fig224_h0 u β μ fig224I2 [0, 1, 1, 1] =
          μ 1 fig224I2 [0, 1] * β 1 fig224I2 1 * β 2 fig224I3 1) ∧
    ((∃ h ∈ fig224I1.1, ∃ h' ∈ fig224I2.1, h <+: h') ∧
      (∃ h ∈ fig224I2.1, ∃ h' ∈ fig224I1.1, h <+: h')) ∧
    ((∃ h ∈ fig224I2.1, ∃ h' ∈ fig224I3.1, h <+: h') ∧
      (∃ h ∈ fig224I3.1, ∃ h' ∈ fig224I2.1, h <+: h')) ∧
    ((∃ h ∈ fig224I1.1, ∃ h' ∈ fig224I3.1, h <+: h') ∧
      (∃ h ∈ fig224I3.1, ∃ h' ∈ fig224I1.1, h <+: h')) := by
  refine ⟨fun β h1 h3 h hh => ?_, fun β n1 n3 hA hB => ?_, fun β μ => ?_,
    ⟨⟨[0], fig224_mem_I1.mpr (Or.inl rfl), [0, 1], fig224_mem_I2.mpr (Or.inl rfl), by decide⟩,
      ⟨[1, 1], fig224_mem_I2.mpr (Or.inr rfl), [1, 1, 1], fig224_mem_I1.mpr (Or.inr rfl),
        by decide⟩⟩,
    ⟨⟨[0, 1], fig224_mem_I2.mpr (Or.inl rfl), [0, 1, 1], fig224_mem_I3.mpr (Or.inl rfl),
        by decide⟩,
      ⟨[1], fig224_mem_I3.mpr (Or.inr rfl), [1, 1], fig224_mem_I2.mpr (Or.inr rfl), by decide⟩⟩,
    ⟨⟨[0], fig224_mem_I1.mpr (Or.inl rfl), [0, 1, 1], fig224_mem_I3.mpr (Or.inl rfl),
        by decide⟩,
      ⟨[1], fig224_mem_I3.mpr (Or.inr rfl), [1, 1, 1], fig224_mem_I1.mpr (Or.inr rfl),
        by decide⟩⟩⟩
  · obtain ⟨e1, e2⟩ := fig224_bo u β
    rcases fig224_mem_I2.mp hh with rfl | rfl
    · rw [e1, h1, mul_zero]
    · rw [e2, h3, mul_zero]
  · obtain ⟨e1, e2⟩ := fig224_bo u β
    simp only [bayesBeliefs, fig224_infoFinset2] at hA hB
    rw [Finset.sum_pair (by decide), e1, e2] at hA hB
    refine ⟨lt_of_le_of_ne n1 fun h => ?_, lt_of_le_of_ne n3 fun h => ?_⟩
    · rw [← h] at hA
      simp at hA
    · rw [← h] at hB
      simp at hB
  · have p1 := pathProb_append_movesAt fig224Form fig224_finite fig224_h0 u β
      (List.prefix_refl [0, 1]) fig224_hm2A 1
    have p2 := pathProb_append_movesAt fig224Form fig224_finite fig224_h0 u β
      (h := [0, 1]) (by decide) fig224_hm3A 1
    simp only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt] at p1 p2
    unfold condOutcome
    rw [fig224_infoFinset2, Finset.sum_pair (by decide)]
    have d1 : ([0, 1] : List (Fin 2)) <+: [0, 1, 1, 1] := by decide
    have d2 : ¬ ([1, 1] : List (Fin 2)) <+: [0, 1, 1, 1] := by decide
    simp only [d1, d2, ↓reduceIte, add_zero, p2, p1]
    ring
end OR.SequentialEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The one deviation property for sequential equilibrium (O&R, pp. 225 and 227)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.2: Exercise 227.1 (the one
deviation property for sequential equilibrium) and the claim of p. 225 that in a game with
perfect information an assessment is a sequential equilibrium iff its strategy profile is
subgame perfect. The games are those of `Assessment` (project 10's finite game forms, MWG tree
`T = F.toMWG hfin h0 u`).

## Exercise 227.1

* **(a)** `exercise_227_1_a`: for a consistent assessment `(β, μ)` of a game with perfect
  recall (chance moves of full support), a strategy `βᵢ'` of `i`, `β' = (β₋ᵢ, βᵢ')` and two
  information sets `Iᵢ`, `Iᵢ'` of `i` such that `Iᵢ'` contains a history with a subhistory in
  `Iᵢ`: `O(β', μ | Iᵢ)(h) = O(β', μ | Iᵢ')(h) · Pr(β', μ | Iᵢ)(Iᵢ')` for every history `h`
  with a subhistory in `Iᵢ'`, where `Pr(β', μ | Iᵢ)(Iᵢ') = ∑_{h' ∈ Iᵢ'} O(β', μ | Iᵢ)(h')`
  (`condReachProb`). The proof works on the MWG tree (`mwg_factor`): along a completely mixed
  sequence `βⁿ → β` with Bayes beliefs `μⁿ → μ`, player `i`'s own move probabilities are
  replaced by a completely mixed `γⁿ → βᵢ'`; by perfect recall `i`'s own factor of the
  probability of reaching a node is constant on each of her information sets
  (`mwg_weight_eq_of_recall`, through MWG's Kuhn theorem), so the weights that `μⁿ(Iᵢ)` and
  `(βⁿ₋ᵢ, γⁿ)` put on `Iᵢ'` are proportional to `μⁿ(Iᵢ')` (`mwg_propagate`), and so are the
  limits.
* **(b)** `exercise_227_1_b`: a consistent assessment is sequentially rational iff no player
  can raise his expected payoff conditional on reaching an information set `Iᵢ` by changing
  `βᵢ(Iᵢ)` alone (`NoOneDeviationGain`). The direction ⇐ is MWG's one-shot deviation principle
  for consistent assessments (`oneShot_consistent`, proved there with the Bayes propagation of
  part (a)); a change to a sure action at a single information set is translated with
  `cont_update_dirac`.

## Perfect information (claim 12.2.m, p. 225)

For `ofChance B` (a game with perfect information and chance moves; every information set a
singleton, `ofChance_perfectInformation`):

* `claim_12_2_m_spne`: if `(β, μ)` is a sequential equilibrium then `β` is a subgame perfect
  equilibrium (MWG's `IsSPNE` on `T`); no hypothesis on chance is needed (sequential
  rationality at the singleton information sets is one-shot optimality, MWG's
  `isSPNE_iff_oneShotOptimal`).
* `claim_12_2_m_of_spne`: conversely, with chance moves of full support, if `β` is subgame
  perfect and `μ` is the (unique) belief system then `(β, μ)` is a sequential equilibrium:
  every behavioral profile with these beliefs is consistent
  (`mwg_isConsistent_of_perfectInformation`).
* `claim_12_2_m`: the equivalence, under `ChanceFullSupport`.
* `claim_12_2_m_pure`: for a profile `s` of pure strategies, `(s, μ)` is a sequential
  equilibrium iff `μ` is the belief system and `s` is a subgame perfect equilibrium of the
  game with chance moves of project 05 (`ChanceGame.IsSubgamePerfect`, Definition 97.2 with
  chance moves, §6.3.1; the preferences over lotteries are the expected payoffs of `u`).
  Through MWG's one-shot optimality, `cont_pure_eq_expectFrom` (MWG continuation payoffs are
  project 05's recursive expected payoffs `expectFrom`) and project 05's one deviation property
  `exercise_102_1_1` (Lemma 98.2 with chance moves).

## Departures

* As everywhere in this project, chance moves have full support (`ChanceFullSupport`) where
  consistency is used: Exercise 227.1 (a), (b) and the direction SPE ⇒ SE of claim 12.2.m (see
  docs/corrections.md).
* Part (a) is proved for every history with a subhistory in `Iᵢ'`, not only terminal ones.
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation MWG.NoncooperativeGames
  MWG.NoncooperativeGames.ExtensiveForm MWG.DynamicGames Function Filter Topology

variable {N A : Type*}

/-! ### Player `i`'s own factor of reach probabilities (MWG trees) -/

/-- The probability of reaching a node factorises into player `i`'s own move probabilities
(`weight (some i) g`) and those of everybody else (the profile with `i`'s moves replaced by
`1`). -/
theorem mwg_reach_update {I H : Type*} [DecidableEq I] (G : ExtensiveForm I A H)
    (Φ : I → H → A → ℝ) (i : I) (g : H → A → ℝ) (x : List A) :
    G.reach (G.assemble (update Φ i g)) x =
      G.weight (some i) g x * G.reach (G.assemble (update Φ i fun _ _ => 1)) x := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [reach_cons, reach_cons, ih, weight_cons]
    cases hk : G.player (G.info x) with
    | none =>
      rw [G.assemble_of_none _ hk, G.assemble_of_none _ hk]
      simp only [reduceCtorEq, ↓reduceIte, mul_one]
      ring
    | some j =>
      rw [G.assemble_of_some _ hk, G.assemble_of_some _ hk]
      by_cases hj : j = i
      · subst hj
        simp only [update_self, ↓reduceIte, mul_one]
        ring
      · have hji : (some j : Option I) ≠ some i := fun h => hj (Option.some_inj.mp h)
        simp only [update_of_ne hj, hji, ↓reduceIte, mul_one]
        ring

/-- **Perfect recall and own weights.** With perfect recall, player `i`'s own factor of the
reach probability under a behaviour strategy `g` is the same at all nodes of one of her
information sets (MWG's Kuhn theorem: `g` is realization equivalent to a mixed strategy, whose
weights agree on the information set). -/
theorem mwg_weight_eq_of_recall {I H : Type*} [DecidableEq I] [Finite A] [Finite H]
    (G : ExtensiveForm I A H) (hPR : G.PerfectRecall) {i : I}
    {g : H → A → ℝ} (hg : G.IsBehaviorStrategy i g) {x x' : List A} (hx : G.IsDecision x)
    (hx' : G.IsDecision x') (hown : G.player (G.info x) = some i) (he : G.info x = G.info x') :
    G.weight (some i) g x = G.weight (some i) g x' := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite H
  rw [← G.mixedWeight_mixedOfBehavior hPR.1 hg x hx.1,
    ← G.mixedWeight_mixedOfBehavior hPR.1 hg x' hx'.1]
  exact (G.mixedWeight_eq_of_recall (hPR.2 i) _ hx hx' hown he hx.2.choose).1

/-- A behaviour strategy with positive probabilities gives positive own weights. -/
theorem mwg_weight_pos {I H : Type*} [DecidableEq I] (G : ExtensiveForm I A H) {i : I}
    {g : H → A → ℝ} (hg : ∀ k, G.player k = some i → ∀ a ∈ G.avail k, 0 < g k a)
    {x : List A} (hx : x ∈ G.nodes) : 0 < G.weight (some i) g x := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [weight_cons]
    have ha : a ∈ G.avail (G.info x) := G.mem_avail_of_cons_mem hx
    refine mul_pos (ih (G.mem_of_cons_mem hx)) ?_
    split_ifs with hk
    · exact hg _ hk a ha
    · exact one_pos

/-! ### The conditional outcome on the MWG tree -/

/-- MWG form of `O(β, μ | I)`: the sum over the nodes `x` of the information set `k` that
precede `z` of `μ(x)` times the probability of the moves from `x` to `z`. -/
noncomputable def mwgCondOutcome {I H : Type*} [DecidableEq A] [Fintype A] [DecidableEq H]
    (G : ExtensiveForm I A H) (f : H → A → ℝ)
    (μ : List A → ℝ) (k : H) (z : List A) : ℝ :=
  ∑ x ∈ G.infoSet k, if x <:+ z then μ x * reachFrom G f x z else 0

/-- Without absent-mindedness only one node of `k` precedes `z`. -/
theorem mwgCondOutcome_of_suffix {I H : Type*} [DecidableEq A] [Fintype A] [DecidableEq H]
    (G : ExtensiveForm I A H)
    (hNA : G.NoAbsentMindedness) (f : H → A → ℝ) (μ : List A → ℝ) {k : H} {x z : List A}
    (hx : x ∈ G.infoSet k) (hxz : x <:+ z) :
    mwgCondOutcome G f μ k z = μ x * reachFrom G f x z := by
  classical
  unfold mwgCondOutcome
  rw [Finset.sum_eq_single x (fun y hy hne => ?_) (fun h => absurd hx h)]
  · simp only [hxz, ↓reduceIte]
  · have hyz : ¬ y <:+ z := by
      intro hyz
      apply hne
      obtain ⟨hyd, hyk⟩ := (mem_infoSet G).1 hy
      obtain ⟨hxd, hxk⟩ := (mem_infoSet G).1 hx
      rcases le_total y.length x.length with hl | hl
      · exact eq_of_absentMinded G hNA hyd hxd (by rw [hyk, hxk])
          (List.suffix_of_suffix_length_le hyz hxz hl)
      · exact (eq_of_absentMinded G hNA hxd hyd (by rw [hyk, hxk])
          (List.suffix_of_suffix_length_le hxz hyz hl)).symm
    simp only [hyz, ↓reduceIte]

/-- With perfect recall, if one node of player `i`'s information set `k'` follows a node of her
information set `k`, then every node of `k'` does. -/
theorem mwg_pred_all {I H : Type*} [DecidableEq A] [Fintype A] [DecidableEq H]
    (G : ExtensiveForm I A H)
    (hPR : G.PerfectRecall) {i : I} {k k' : H} (hk : G.player k = some i)
    (hk' : G.player k' = some i) {x₀ x'₀ : List A} (hx₀ : x₀ ∈ G.infoSet k)
    (hx'₀ : x'₀ ∈ G.infoSet k') (h : x₀ <:+ x'₀) :
    ∀ x'' ∈ G.infoSet k', ∃ x ∈ G.infoSet k, x <:+ x'' := by
  intro x'' hx''
  obtain ⟨hd₀, hi₀⟩ := (mem_infoSet G).1 hx₀
  obtain ⟨hd'₀, hi'₀⟩ := (mem_infoSet G).1 hx'₀
  obtain ⟨hd'', hi''⟩ := (mem_infoSet G).1 hx''
  by_cases he : x₀ = x'₀
  · subst he
    refine ⟨x'', ?_, List.suffix_refl _⟩
    rw [mem_infoSet]
    exact ⟨hd'', by rw [hi'', ← hi'₀, hi₀]⟩
  · obtain ⟨b, hb⟩ := exists_cons_suffix h he
    obtain ⟨y', hy', hby', hinfo⟩ := recall_pred G (hPR.2 i) hd'₀ hd'' (by rw [hi'₀]; exact hk')
      (by rw [hi'₀, hi'']) hb (by rw [hi₀]; exact hk)
    exact ⟨y', (mem_infoSet G).2 ⟨hy', by rw [hinfo, hi₀]⟩,
      (List.suffix_cons b y').trans hby'⟩

/-! ### Bayes propagation for a deviation of player `i` (Exercise 227.1(a) on MWG trees) -/

/-- **Bayes propagation under a deviation.** Perfect recall, nature with full support, a
consistent assessment `(F, μ)`, two information sets `k`, `k'` of player `i` with every node of
`k'` following a node of `k`, and a behaviour strategy `g` of `i`: the weights that the beliefs
at `k` followed by `(F₋ᵢ, g)` put on the nodes of `k'` are proportional to the beliefs at `k'`.
Proof: along the totally mixed sequence `Fⁿ`, replace `i`'s moves by the totally mixed
`γⁿ = (1 - εₙ) g + εₙ Fⁿᵢ → g`; by perfect recall `i`'s own weights are constant on `k` and on
`k'`, so the exact Bayes relation holds for every `n` with a factor independent of the node of
`k'`; pass to the limit. -/
theorem mwg_propagate {I H : Type*} [DecidableEq I] [DecidableEq A] [Fintype A] [Finite H]
    [DecidableEq H] (G : ExtensiveForm I A H) (hPR : G.PerfectRecall)
    (hN : NatureFullSupport G) {F : I → H → A → ℝ} {μ : List A → ℝ} (hc : IsConsistent G F μ)
    {i : I} {k k' : H} (hk : G.player k = some i) (hk' : G.player k' = some i)
    (hpred : ∀ x' ∈ G.infoSet k', ∃ x ∈ G.infoSet k, x <:+ x')
    {g : H → A → ℝ} (hg : G.IsBehaviorStrategy i g) :
    ∃ c, 0 ≤ c ∧ ∀ x' ∈ G.infoSet k',
      mwgCondOutcome G (G.assemble (update F i g)) μ k x' = c * μ x' := by
  obtain ⟨Fs, hFs, hlim, hbel⟩ := hc
  -- the trembles
  obtain ⟨ε, hε⟩ : ∃ ε : ℕ → ℝ, ε = fun n : ℕ => 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hε0 : ∀ n, 0 < ε n := fun n => by rw [hε]; positivity
  have hε1 : ∀ n, ε n ≤ 1 := fun n => by
    rw [hε]
    exact (div_le_one (by positivity)).2 (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    rw [hε]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨gs, hgs⟩ : ∃ gs : ℕ → H → A → ℝ,
      gs = fun n k a => (1 - ε n) * g k a + ε n * Fs n i k a := ⟨_, rfl⟩
  obtain ⟨Hs, hHs⟩ : ∃ Hs : ℕ → I → H → A → ℝ, Hs = fun n => update (Fs n) i (gs n) :=
    ⟨_, rfl⟩
  have hgsB : ∀ n, G.IsBehaviorStrategy i (gs n) := by
    intro n k₁ hk₁
    obtain ⟨h1, h2, h3⟩ := hg k₁ hk₁
    obtain ⟨f1, f2, f3⟩ := (hFs n).1 i k₁ hk₁
    have hε1' : 0 ≤ 1 - ε n := by linarith [hε1 n]
    refine ⟨fun a => ?_, fun a ha => ?_, ?_⟩
    · rw [hgs]
      exact add_nonneg (mul_nonneg hε1' (h1 a)) (mul_nonneg (hε0 n).le (f1 a))
    · rw [hgs]
      simp only [h2 a ha, f2 a ha, mul_zero, add_zero]
    · rw [hgs]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h3, f3]
      ring
  have hgspos : ∀ n k₁, G.player k₁ = some i → ∀ a ∈ G.avail k₁, 0 < gs n k₁ a := by
    intro n k₁ hk₁ a ha
    rw [hgs]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hε1 n]) ((hg k₁ hk₁).1 a))
      (mul_pos (hε0 n) ((hFs n).2 i k₁ hk₁ a ha))
  have hHsM : ∀ n, IsTotallyMixedB G (Hs n) := by
    intro n
    refine ⟨fun j => ?_, fun j k₁ hk₁ a ha => ?_⟩
    · by_cases hj : j = i
      · subst hj
        rw [hHs]
        simp only [update_self]
        exact hgsB n
      · rw [hHs]
        simp only [update_of_ne hj]
        exact (hFs n).1 j
    · by_cases hj : j = i
      · subst hj
        rw [hHs]
        simp only [update_self]
        exact hgspos n k₁ hk₁ a ha
      · rw [hHs]
        simp only [update_of_ne hj]
        exact (hFs n).2 j k₁ hk₁ a ha
  have hgslim : Tendsto gs atTop (𝓝 g) := by
    refine tendsto_pi_nhds.2 fun k₁ => tendsto_pi_nhds.2 fun a => ?_
    have h1 : Tendsto (fun n => Fs n i k₁ a) atTop (𝓝 (F i k₁ a)) :=
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim i) k₁) a
    have h2 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hεlim).mul
      (tendsto_const_nhds (x := g k₁ a))).add
      (hεlim.mul h1)
    rw [sub_zero, one_mul, zero_mul, add_zero] at h2
    rw [hgs]
    exact h2
  have hHslim : Tendsto Hs atTop (𝓝 (update F i g)) := by
    refine tendsto_pi_nhds.2 fun j => ?_
    by_cases hj : j = i
    · subst hj
      rw [hHs]
      simp only [update_self]
      exact hgslim
    · rw [hHs]
      simp only [update_of_ne hj]
      exact tendsto_pi_nhds.1 hlim j
  -- notation for the sequence
  set fn : ℕ → H → A → ℝ := fun n => G.assemble (Fs n) with hfn
  set fn' : ℕ → H → A → ℝ := fun n => G.assemble (Hs n) with hfn'
  set R : ℕ → List A → ℝ := fun n => G.reach (G.assemble (update (Fs n) i fun _ _ => 1))
    with hR
  have hreach : ∀ n y, G.reach (fn n) y = G.weight (some i) (Fs n i) y * R n y := by
    intro n y
    have := mwg_reach_update G (Fs n) i (Fs n i) y
    rw [update_eq_self] at this
    exact this
  have hreach' : ∀ n y, G.reach (fn' n) y = G.weight (some i) (gs n) y * R n y := by
    intro n y
    have := mwg_reach_update G (Fs n) i (gs n) y
    simp only [fn', hHs]
    exact this
  have hP : ∀ n k₁, 0 < probInfo G (fn n) k₁ := fun n k₁ => probInfo_pos G hN (hFs n) k₁
  -- representatives
  set r := G.rep k
  set r' := G.rep k'
  have hr : r ∈ G.infoSet k := (mem_infoSet G).2 ⟨G.rep_isDecision k, G.info_rep k⟩
  have hr' : r' ∈ G.infoSet k' := (mem_infoSet G).2 ⟨G.rep_isDecision k', G.info_rep k'⟩
  have hw : ∀ (f : H → A → ℝ), G.IsBehaviorStrategy i f → ∀ k₁, G.player k₁ = some i →
      ∀ x ∈ G.infoSet k₁, G.weight (some i) f x = G.weight (some i) f (G.rep k₁) := by
    intro f hf k₁ hk₁ x hx
    obtain ⟨hxd, hxk⟩ := (mem_infoSet G).1 hx
    exact mwg_weight_eq_of_recall G hPR hf hxd (G.rep_isDecision k₁) (by rw [hxk]; exact hk₁)
      (by rw [hxk, G.info_rep])
  have hwpos : ∀ n x, x ∈ G.nodes → 0 < G.weight (some i) (Fs n i) x := fun n x hx =>
    mwg_weight_pos G (fun k₁ hk₁ a ha => (hFs n).2 i k₁ hk₁ a ha) hx
  have hwpos' : ∀ n x, x ∈ G.nodes → 0 < G.weight (some i) (gs n) x := fun n x hx =>
    mwg_weight_pos G (fun k₁ hk₁ a ha => hgspos n k₁ hk₁ a ha) hx
  -- the exact relation along the sequence
  set lam : ℕ → ℝ := fun n => G.weight (some i) (Fs n i) r * G.weight (some i) (gs n) r' *
    probInfo G (fn n) k' / (probInfo G (fn n) k * G.weight (some i) (gs n) r *
      G.weight (some i) (Fs n i) r') with hlam
  have hrel : ∀ n, ∀ x' ∈ G.infoSet k', mwgCondOutcome G (fn' n) (bayesBelief G (fn n)) k x' =
      lam n * bayesBelief G (fn n) x' := by
    intro n x' hx'
    obtain ⟨x₀, hx₀, hx₀x'⟩ := hpred x' hx'
    rw [mwgCondOutcome_of_suffix G hPR.1 _ _ hx₀ hx₀x']
    obtain ⟨hx₀d, hx₀k⟩ := (mem_infoSet G).1 hx₀
    obtain ⟨hx'd, hx'k⟩ := (mem_infoSet G).1 hx'
    have e1 : bayesBelief G (fn n) x₀ =
        G.weight (some i) (Fs n i) r * R n x₀ / probInfo G (fn n) k := by
      rw [bayesBelief, hx₀k, hreach, hw _ ((hFs n).1 i) k hk x₀ hx₀]
    have e2 : bayesBelief G (fn n) x' =
        G.weight (some i) (Fs n i) r' * R n x' / probInfo G (fn n) k' := by
      rw [bayesBelief, hx'k, hreach, hw _ ((hFs n).1 i) k' hk' x' hx']
    have e3 : G.weight (some i) (gs n) r' * R n x' =
        G.weight (some i) (gs n) r * R n x₀ * reachFrom G (fn' n) x₀ x' := by
      have := reach_eq_mul_reachFrom G (fn' n) hx₀x'
      rw [hreach', hreach', hw _ (hgsB n) k' hk' x' hx', hw _ (hgsB n) k hk x₀ hx₀] at this
      exact this
    have p1 := (hP n k).ne'
    have p2 := (hP n k').ne'
    have p3 := (hwpos' n r ((mem_infoSet G).1 hr).1.1).ne'
    have p4 := (hwpos n r' ((mem_infoSet G).1 hr').1.1).ne'
    rw [e1, e2, hlam]
    field_simp
    linear_combination (-G.weight (some i) (Fs n i) r) * e3
  -- summing the relation over `k'`
  have hsum1 : ∀ n, ∑ x' ∈ G.infoSet k', bayesBelief G (fn n) x' = 1 := fun n =>
    sum_bayesBelief G (hP n k')
  have hrel' : ∀ n, ∀ x' ∈ G.infoSet k', mwgCondOutcome G (fn' n) (bayesBelief G (fn n)) k x' =
      (∑ y' ∈ G.infoSet k', mwgCondOutcome G (fn' n) (bayesBelief G (fn n)) k y') *
        bayesBelief G (fn n) x' := by
    intro n x' hx'
    rw [Finset.sum_congr rfl (hrel n), ← Finset.mul_sum, hsum1 n, mul_one, hrel n x' hx']
  -- limits
  have hconv : ∀ z, Tendsto (fun n => mwgCondOutcome G (fn' n) (bayesBelief G (fn n)) k z) atTop
      (𝓝 (mwgCondOutcome G (G.assemble (update F i g)) μ k z)) := by
    intro z
    unfold mwgCondOutcome
    refine tendsto_finsetSum _ fun x hx => ?_
    split_ifs
    · exact (hbel x ((mem_infoSet G).1 hx).1).mul (tendsto_reachFrom G hHslim x z)
    · exact tendsto_const_nhds
  have hFnn : ∀ k₁ a, 0 ≤ G.assemble (update F i g) k₁ a := fun k₁ a =>
    ge_of_tendsto' (tendsto_assemble G hHslim k₁ a) fun n => assemble_nonneg G (hHsM n).1 k₁ a
  have hμnn : ∀ x, G.IsDecision x → 0 ≤ μ x := fun x hx =>
    ge_of_tendsto' (hbel x hx) fun n => div_nonneg
      (G.reach_nonneg (assemble_nonneg G (hFs n).1) x)
      (Finset.sum_nonneg fun y _ => G.reach_nonneg (assemble_nonneg G (hFs n).1) y)
  refine ⟨∑ y' ∈ G.infoSet k', mwgCondOutcome G (G.assemble (update F i g)) μ k y',
    Finset.sum_nonneg fun y' _ => Finset.sum_nonneg fun x hx => ?_, fun x' hx' => ?_⟩
  · split_ifs
    · exact mul_nonneg (hμnn x ((mem_infoSet G).1 hx).1) (reachFrom_nonneg G hFnn _ _)
    · exact le_rfl
  · refine tendsto_nhds_unique (hconv x') ?_
    exact ((tendsto_finsetSum _ fun y' _ => hconv y').mul
      (hbel x' ((mem_infoSet G).1 hx').1)).congr fun n => (hrel' n x' hx').symm

/-- **Exercise 227.1(a) on MWG trees.** Under the hypotheses of `mwg_propagate`, for a node `z`
following a node `x'` of `k'`: `O(f', μ | k)(z) = O(f', μ | k')(z) · Pr(f', μ | k)(k')`, where
`f' = (F₋ᵢ, g)` and `Pr(f', μ | k)(k') = ∑_{y' ∈ k'} O(f', μ | k)(y')`. -/
theorem mwg_factor {I H : Type*} [DecidableEq I] [DecidableEq A] [Fintype A] [Finite H]
    [DecidableEq H] (G : ExtensiveForm I A H) (hPR : G.PerfectRecall)
    (hN : NatureFullSupport G) {F : I → H → A → ℝ} {μ : List A → ℝ} (hc : IsConsistent G F μ)
    (hμ : IsBeliefSystem G μ) {i : I} {k k' : H} (hk : G.player k = some i)
    (hk' : G.player k' = some i) {x₀ x'₀ : List A} (hx₀ : x₀ ∈ G.infoSet k)
    (hx'₀ : x'₀ ∈ G.infoSet k') (h : x₀ <:+ x'₀) {g : H → A → ℝ}
    (hg : G.IsBehaviorStrategy i g) {x' z : List A} (hx' : x' ∈ G.infoSet k') (hxz : x' <:+ z) :
    mwgCondOutcome G (G.assemble (update F i g)) μ k z =
      mwgCondOutcome G (G.assemble (update F i g)) μ k' z *
        ∑ y' ∈ G.infoSet k', mwgCondOutcome G (G.assemble (update F i g)) μ k y' := by
  have hpred := mwg_pred_all G hPR hk hk' hx₀ hx'₀ h
  obtain ⟨c, -, hcμ⟩ := mwg_propagate G hPR hN hc hk hk' hpred hg
  obtain ⟨x, hx, hxx'⟩ := hpred x' hx'
  have hsum : ∑ y' ∈ G.infoSet k', mwgCondOutcome G (G.assemble (update F i g)) μ k y' = c := by
    rw [Finset.sum_congr rfl hcμ, ← Finset.mul_sum, hμ.2 k', mul_one]
  have hW := hcμ x' hx'
  rw [mwgCondOutcome_of_suffix G hPR.1 _ _ hx hxx'] at hW
  rw [hsum, mwgCondOutcome_of_suffix G hPR.1 _ _ hx (hxx'.trans hxz),
    mwgCondOutcome_of_suffix G hPR.1 _ _ hx' hxz, reachFrom_trans G _ hxx' hxz]
  calc μ x * (reachFrom G (G.assemble (update F i g)) x x' *
        reachFrom G (G.assemble (update F i g)) x' z)
      = (μ x * reachFrom G (G.assemble (update F i g)) x x') *
          reachFrom G (G.assemble (update F i g)) x' z := by ring
    _ = μ x' * reachFrom G (G.assemble (update F i g)) x' z * c := by rw [hW]; ring

/-! ### Perfect information (claim 12.2.m): MWG trees -/

/-- In a game of perfect information the information set of a decision node is that node. -/
theorem mwg_infoSet_of_perfectInformation {I H : Type*} [DecidableEq A] [Fintype A] [DecidableEq H]
    (G : ExtensiveForm I A H) (hPI : G.PerfectInformation) {x : List A} (hx : G.IsDecision x) :
    G.infoSet (G.info x) = {x} := by
  ext y
  rw [mem_infoSet, Finset.mem_singleton]
  constructor
  · rintro ⟨hy, he⟩
    exact hPI y hy.1 x hx.1 hy.2 hx.2 he
  · rintro rfl
    exact ⟨hx, rfl⟩

/-- In a game of perfect information the only system of beliefs puts probability one on every
decision node. -/
theorem mwg_belief_eq_one {I H : Type*} [DecidableEq A] [Fintype A] [DecidableEq H]
    (G : ExtensiveForm I A H)
    (hPI : G.PerfectInformation) {μ : List A → ℝ} (hμ : IsBeliefSystem G μ) {x : List A}
    (hx : G.IsDecision x) : μ x = 1 := by
  have := hμ.2 (G.info x)
  rwa [mwg_infoSet_of_perfectInformation G hPI hx, Finset.sum_singleton] at this

/-- In a game of perfect information the expected payoff at the information set of a decision
node, with beliefs one, is the continuation payoff there. -/
theorem mwg_condPayoff_of_perfectInformation {I H : Type*} [DecidableEq A] [Fintype A]
    [DecidableEq H]
    (G : ExtensiveForm I A H) (hPI : G.PerfectInformation) (f : H → A → ℝ) {μ : List A → ℝ}
    (hμ : IsBeliefSystem G μ) {x : List A} (hx : G.IsDecision x) (i : I) :
    condPayoff G f μ (G.info x) i = cont G f x i := by
  rw [condPayoff, mwg_infoSet_of_perfectInformation G hPI hx, Finset.sum_singleton,
    mwg_belief_eq_one G hPI hμ hx, one_mul]

/-- Replacing player `i`'s move at her information set `k` by the sure action `b`. -/
theorem mwg_assemble_update_dirac {I H : Type*} [DecidableEq I] [DecidableEq A] [DecidableEq H]
    (G : ExtensiveForm I A H) (Φ : I → H → A → ℝ) {i : I} {k : H} (hk : G.player k = some i)
    (b : A) :
    G.assemble (update Φ i (update (Φ i) k (dirac b))) =
      update (G.assemble Φ) k (dirac b) := by
  funext k₁
  by_cases hkk : k₁ = k
  · subst hkk
    rw [assemble_update_self G Φ _ hk, update_self, update_self]
  · rw [update_of_ne hkk]
    cases hk₁ : G.player k₁ with
    | none => rw [assemble_update_of_none G Φ i _ hk₁]
    | some l =>
      by_cases hli : l = i
      · subst hli
        rw [assemble_update_self G Φ _ hk₁, update_of_ne hkk, G.assemble_of_some _ hk₁]
      · rw [assemble_update_of_ne G Φ _ hk₁ hli]

/-- A behaviour strategy with the move at `k` replaced by an available sure action is a
behaviour strategy. -/
theorem mwg_isBehaviorStrategy_update_dirac {I H : Type*} [DecidableEq A] [DecidableEq H]
    (G : ExtensiveForm I A H) {i : I} {g : H → A → ℝ} (hg : G.IsBehaviorStrategy i g) {k : H}
    {b : A} (hb : b ∈ G.avail k) : G.IsBehaviorStrategy i (update g k (dirac b)) := by
  intro k₁ hk₁
  by_cases hkk : k₁ = k
  · subst hkk
    simp only [update_self]
    refine ⟨fun a => by unfold dirac; split_ifs <;> norm_num, fun a ha => ?_, ?_⟩
    · have hab : a ≠ b := fun h => ha (h ▸ hb)
      simp [dirac, hab]
    · simp only [dirac]
      rw [Finset.sum_ite_eq' (G.avail k₁)]
      simp [hb]
  · simp only [update_of_ne hkk]
    exact hg k₁ hk₁

/-- **Perfect information, sequential rationality ⇒ SPNE.** In a game of perfect information
a behaviour profile sequentially rational for a system of beliefs is a subgame perfect Nash
equilibrium (sequential rationality at the singleton information sets gives one-shot
optimality, MWG's `isSPNE_iff_oneShotOptimal`). -/
theorem mwg_isSPNE_of_seqRational {I H : Type*} [DecidableEq I] [DecidableEq A] [Fintype A]
    [DecidableEq H] (G : ExtensiveForm I A H) (hPI : G.PerfectInformation)
    {F : I → H → A → ℝ} (hF : IsBehaviorProfile G F) {μ : List A → ℝ}
    (hμ : IsBeliefSystem G μ) (hSR : SeqRational G F μ) : IsSPNE G F := by
  rw [isSPNE_iff_oneShotOptimal G hPI hF]
  intro x hx j hj a ha
  have h1 := hSR (G.info x) j hj _ (mwg_isBehaviorStrategy_update_dirac G (hF j) ha)
  rw [mwg_assemble_update_dirac G F hj a, mwg_condPayoff_of_perfectInformation G hPI _ hμ hx,
    mwg_condPayoff_of_perfectInformation G hPI _ hμ hx, cont_dirac_update G hPI _ hx ha] at h1
  exact h1

/-- **Perfect information, SPNE ⇒ sequential rationality** (every decision node starts a
subgame). -/
theorem mwg_seqRational_of_isSPNE {I H : Type*} [DecidableEq I] [DecidableEq A] [Fintype A]
    [DecidableEq H] (G : ExtensiveForm I A H) (hPI : G.PerfectInformation)
    {F : I → H → A → ℝ} (h : IsSPNE G F) {μ : List A → ℝ} (hμ : IsBeliefSystem G μ) :
    SeqRational G F μ := by
  intro k i hk g hg
  obtain ⟨x, hx, hb, rfl⟩ := G.info_surj k
  have hxd : G.IsDecision x := ⟨hx, hb⟩
  rw [mwg_condPayoff_of_perfectInformation G hPI _ hμ hxd,
    mwg_condPayoff_of_perfectInformation G hPI _ hμ hxd]
  exact h.2 x (isSubgameRoot_of_perfectInformation G hPI hxd) i g hg

/-- **Perfect information: every assessment is consistent.** In a game of perfect information
in which nature's moves have full support, every behaviour profile with the beliefs one at
every decision node is consistent: the totally mixed profiles `(1 - εₙ) F + εₙ U` (`U`
uniform on the available actions) converge to `F`, and every information set being a single
node reached with positive probability, their Bayes beliefs are one. -/
theorem mwg_isConsistent_of_perfectInformation {I H : Type*} [DecidableEq A] [Fintype A]
    [DecidableEq H] (G : ExtensiveForm I A H) (hPI : G.PerfectInformation)
    (hN : NatureFullSupport G) {F : I → H → A → ℝ} (hF : IsBehaviorProfile G F)
    {μ : List A → ℝ} (hμ1 : ∀ x, G.IsDecision x → μ x = 1) : IsConsistent G F μ := by
  classical
  obtain ⟨ε, hε⟩ : ∃ ε : ℕ → ℝ, ε = fun n : ℕ => 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hε0 : ∀ n, 0 < ε n := fun n => by rw [hε]; positivity
  have hε1 : ∀ n, ε n ≤ 1 := fun n => by
    rw [hε]
    exact (div_le_one (by positivity)).2 (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    rw [hε]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨U, hU⟩ : ∃ U : H → A → ℝ,
      U = fun k a => if a ∈ G.avail k then 1 / ((G.avail k).card : ℝ) else 0 := ⟨_, rfl⟩
  have hcard : ∀ k, 0 < ((G.avail k).card : ℝ) := fun k =>
    Nat.cast_pos.2 (Finset.card_pos.2 (G.avail_nonempty k))
  obtain ⟨Fs, hFs⟩ : ∃ Fs : ℕ → I → H → A → ℝ,
      Fs = fun n j k a => (1 - ε n) * F j k a + ε n * U k a := ⟨_, rfl⟩
  have hTM : ∀ n, IsTotallyMixedB G (Fs n) := by
    intro n
    have hε1' : 0 ≤ 1 - ε n := by linarith [hε1 n]
    refine ⟨fun j k hk => ⟨fun a => ?_, fun a ha => ?_, ?_⟩, fun j k hk a ha => ?_⟩
    · rw [hFs, hU]
      refine add_nonneg (mul_nonneg hε1' ((hF j k hk).1 a)) (mul_nonneg (hε0 n).le ?_)
      dsimp only
      split_ifs
      · exact (one_div_pos.2 (hcard k)).le
      · exact le_rfl
    · rw [hFs, hU]
      simp only [(hF j k hk).2.1 a ha, ha, ↓reduceIte, mul_zero, add_zero]
    · rw [hFs, hU]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, (hF j k hk).2.2]
      rw [Finset.sum_ite_of_true (fun a ha => ha), Finset.sum_const, nsmul_eq_mul,
        mul_one_div_cancel (hcard k).ne']
      ring
    · rw [hFs, hU]
      simp only [ha, ↓reduceIte]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hε1' ((hF j k hk).1 a))
        (mul_pos (hε0 n) (one_div_pos.2 (hcard k)))
  refine ⟨Fs, hTM, ?_, fun x hx => ?_⟩
  · refine tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun a => ?_
    have h2 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hεlim).mul
      (tendsto_const_nhds (x := F j k a))).add (hεlim.mul (tendsto_const_nhds (x := U k a)))
    rw [sub_zero, one_mul, zero_mul, add_zero] at h2
    rw [hFs]
    exact h2
  · rw [hμ1 x hx]
    refine tendsto_const_nhds.congr fun n => ?_
    have hpos := reach_pos_of_totallyMixed G hN (hTM n) hx.1
    rw [bayesBelief, probInfo, mwg_infoSet_of_perfectInformation G hPI hx, Finset.sum_singleton,
      div_self hpos.ne']

/-! ### Exercise 227.1(a) -/

variable (F : ImperfectGameForm N A) (hfin : F.base.form.H.Finite) [DecidableEq A] [Fintype A]
  (h0 : F.base.form.IsNonterminal []) (u : N → F.base.form.Terminal → ℝ)

/-- `O(β, μ | I)` is its MWG form on the tree of `F`. -/
theorem condOutcome_eq_mwg (β : (j : N) → F.InfoSet j → A → ℝ)
    (μ : (j : N) → F.InfoSet j → List A → ℝ) {i : N} (S : F.InfoSet i) (z : List A) :
    condOutcome F hfin h0 u β μ S z =
      mwgCondOutcome (F.toMWG hfin h0 u)
        ((F.toMWG hfin h0 u).assemble fun j => F.toMWGBeh hfin h0 u (β j)) (toMWGBelief F μ)
        (F.toMWGInfoSet hfin h0 u i S).1 z.reverse := by
  classical
  rw [mwgCondOutcome, sum_toMWG_infoSet, condOutcome]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [toMWGBelief_of_mem F μ S ((mem_infoFinset S).mp hh)]
  by_cases hz : h <+: z
  · have hz' : h.reverse <:+ z.reverse := List.reverse_suffix.mpr hz
    simp only [hz, hz', ↓reduceIte]
    rfl
  · have hz' : ¬ h.reverse <:+ z.reverse := fun h' => hz (List.reverse_suffix.mp h')
    simp only [hz, hz', ↓reduceIte]

/-- `Pr(β, μ | I)(I')` (O&R, p. 227): the probability, according to `(β, μ)`, that the
information set `I'` is reached given that `I` is reached, `∑_{h' ∈ I'} O(β, μ | I)(h')`. -/
noncomputable def condReachProb (β : (j : N) → F.InfoSet j → A → ℝ)
    (μ : (j : N) → F.InfoSet j → List A → ℝ) {i : N} (S S' : F.InfoSet i) : ℝ :=
  ∑ h' ∈ infoFinset F hfin S'.1, condOutcome F hfin h0 u β μ S h'

/-- **Exercise 227.1(a)** (O&R, p. 227). Let `(β, μ)` be a consistent assessment of a finite
game with perfect recall (chance moves of full support), `βᵢ'` a strategy of player `i` and
`β' = (β₋ᵢ, βᵢ')`. If `Iᵢ'` contains a history with a subhistory in `Iᵢ`, then
`O(β', μ | Iᵢ)(h) = O(β', μ | Iᵢ')(h) · Pr(β', μ | Iᵢ)(Iᵢ')` for every (terminal) history `h`
with a subhistory in `Iᵢ'`. -/
theorem exercise_227_1_a [DecidableEq N] (hPR : F.HasPerfectRecall) (hN : ChanceFullSupport F)
    {β : (j : N) → F.InfoSet j → A → ℝ} {μ : (j : N) → F.InfoSet j → List A → ℝ}
    (hA : IsAssessment F hfin β μ) (hc : IsConsistentAssessment F hfin h0 u β μ) {i : N}
    {βi' : F.InfoSet i → A → ℝ} (hβ' : F.IsBehavioral i βi') (S S' : F.InfoSet i)
    (hSS' : ∃ h' ∈ S'.1, ∃ h ∈ S.1, h <+: h') {z : List A} (hz : ∃ h' ∈ S'.1, h' <+: z) :
    condOutcome F hfin h0 u (update β i βi') μ S z =
      condOutcome F hfin h0 u (update β i βi') μ S' z *
        condReachProb F hfin h0 u (update β i βi') μ S S' := by
  classical
  have hPR' := (F.hasPerfectRecall_iff_toMWG hfin h0 u).mp hPR
  have hN' := (chanceFullSupport_iff F hfin h0 u).mp hN
  have hc' := toMWG_isConsistent F hfin h0 u hN hc
  have hμ := ((definition_222_1 F hfin h0 u β μ).mp hA).2
  have hg := (F.isBehavioral_iff_toMWGBeh hfin h0 u βi').mp hβ'
  have hupd := toMWGBeh_update F hfin h0 u β i βi'
  obtain ⟨h', hh', h, hh, hhh'⟩ := hSS'
  obtain ⟨g', hg', hg'z⟩ := hz
  have mem : ∀ (S₀ : F.InfoSet i) {g : List A}, g ∈ S₀.1 →
      g.reverse ∈ (F.toMWG hfin h0 u).infoSet (F.toMWGInfoSet hfin h0 u i S₀).1 :=
    fun S₀ g hg => (mem_toMWG_infoSet F hfin h0 u S₀).mpr (by rwa [List.reverse_reverse])
  have key := mwg_factor (F.toMWG hfin h0 u) hPR' hN' hc' hμ (F.toMWGInfoSet hfin h0 u i S).2
    (F.toMWGInfoSet hfin h0 u i S').2 (mem S hh) (mem S' hh') (List.reverse_suffix.mpr hhh') hg
    (mem S' hg') (List.reverse_suffix.mpr hg'z)
  rw [condReachProb]
  simp only [condOutcome_eq_mwg F hfin h0 u, hupd]
  rw [key, sum_toMWG_infoSet]

/-! ### Exercise 227.1(b): the one deviation property -/

/-- No player `i` has an information set `Iᵢ` at which a change in `βᵢ(Iᵢ)` alone (holding the
rest of `βᵢ` fixed) increases his expected payoff conditional on reaching `Iᵢ`. -/
def NoOneDeviationGain [DecidableEq N] (β : (j : N) → F.InfoSet j → A → ℝ)
    (μ : (j : N) → F.InfoSet j → List A → ℝ) : Prop :=
  ∀ i (S : F.InfoSet i) (βi' : F.InfoSet i → A → ℝ), F.IsBehavioral i βi' →
    (∀ S', S' ≠ S → βi' S' = β i S') →
      condExpPayoff F hfin h0 u (update β i βi') μ S i ≤ condExpPayoff F hfin h0 u β μ S i

/-- **Exercise 227.1(b)** (O&R, p. 227), the one deviation property for sequential
equilibrium: a consistent assessment `(β, μ)` of a finite game with perfect recall (chance
moves of full support) is sequentially rational iff no player can increase his expected payoff
conditional on reaching one of his information sets `Iᵢ` by changing `βᵢ(Iᵢ)` alone. The
direction ⇐ is MWG's one-shot deviation principle for consistent assessments
(`oneShot_consistent`, whose proof is the Bayes propagation of part (a)), applied to the
deviations to a sure action at one information set (`cont_update_dirac`). -/
theorem exercise_227_1_b [DecidableEq N] (hPR : F.HasPerfectRecall) (hN : ChanceFullSupport F)
    {β : (j : N) → F.InfoSet j → A → ℝ} {μ : (j : N) → F.InfoSet j → List A → ℝ}
    (hA : IsAssessment F hfin β μ) (hc : IsConsistentAssessment F hfin h0 u β μ) :
    IsSeqRational F hfin h0 u β μ ↔ NoOneDeviationGain F hfin h0 u β μ := by
  classical
  refine ⟨fun h i S βi' hβ' _ => h i S βi' hβ', fun h => ?_⟩
  have hPR' := (F.hasPerfectRecall_iff_toMWG hfin h0 u).mp hPR
  have hN' := (chanceFullSupport_iff F hfin h0 u).mp hN
  have hc' := toMWG_isConsistent F hfin h0 u hN hc
  rw [definition_224_1]
  intro k i hk g hg
  refine oneShot_consistent (F.toMWG hfin h0 u) hPR' hN' hc' (fun k hk b hb => ?_) hg hk
  set T := F.toMWG hfin h0 u with hT
  set Φ : N → F.BridgeLabel hfin → A → ℝ := fun j => F.toMWGBeh hfin h0 u (β j) with hΦ
  obtain ⟨S, hS⟩ := (F.toMWGInfoSet hfin h0 u i).surjective ⟨k, hk⟩
  have hkS : (F.toMWGInfoSet hfin h0 u i S).1 = k := by rw [hS]
  set gb : F.BridgeLabel hfin → A → ℝ := update (Φ i) k (dirac b) with hgb
  have hΦB : T.IsBehaviorStrategy i (Φ i) :=
    (F.isBehavioral_iff_toMWGBeh hfin h0 u (β i)).mp (hA.1 i)
  have hgbB : T.IsBehaviorStrategy i gb := by
    intro k₁ hk₁
    by_cases hkk : k₁ = k
    · subst hkk
      simp only [hgb, update_self]
      refine ⟨fun a => by unfold dirac; split_ifs <;> norm_num, fun a ha => ?_, ?_⟩
      · have hab : a ≠ b := fun h => ha (h ▸ hb)
        simp [dirac, hab]
      · simp only [dirac]
        rw [Finset.sum_ite_eq' (T.avail k₁)]
        simp [hb]
    · simp only [hgb, update_of_ne hkk]
      exact hΦB k₁ hk₁
  have hagree : ∀ S', S' ≠ S → F.fromMWGBeh hfin h0 u (i := i) gb S' = β i S' := by
    intro S' hS'
    funext a
    have hne : (F.toMWGInfoSet hfin h0 u i S').1 ≠ k := fun he =>
      hS' ((F.toMWGInfoSet hfin h0 u i).injective (Subtype.ext (he.trans hkS.symm)))
    simp only [ImperfectGameForm.fromMWGBeh, hgb, update_of_ne hne, hΦ]
    exact F.toMWGBeh_toMWGInfoSet hfin h0 u (β i) S' a
  have h1 := h i S _ (F.isBehavioral_fromMWGBeh hfin h0 u hgbB) hagree
  rw [condExpPayoff_eq_condPayoff, condExpPayoff_eq_condPayoff, toMWGBeh_update,
    assemble_update_fromMWGBeh, hkS] at h1
  have heq : T.assemble (update Φ i gb) = update (T.assemble Φ) k (dirac b) := by
    funext k₁
    by_cases hkk : k₁ = k
    · subst hkk
      rw [assemble_update_self T Φ gb hk, update_self, hgb, update_self]
    · rw [update_of_ne hkk]
      cases hk₁ : T.player k₁ with
      | none => rw [assemble_update_of_none T Φ i gb hk₁]
      | some l =>
        by_cases hli : l = i
        · subst hli
          rw [assemble_update_self T Φ gb hk₁, hgb, update_of_ne hkk, T.assemble_of_some _ hk₁]
        · rw [assemble_update_of_ne T Φ gb hk₁ hli]
  rw [heq] at h1
  refine Eq.trans_le ?_ h1
  unfold condPayoff
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hxd, hxk⟩ := (mem_infoSet T).1 hx
  rw [← hxk, cont_update_dirac T hPR'.1 _ hxd (by rw [hxk]; exact hb)]


/-! ### Claim 12.2.m: perfect information -/

omit [DecidableEq A] [Fintype A] in
/-- In `ofChance B` (perfect information) the cell of every nonterminal history is the history
alone. -/
theorem ofChance_cell (B : ChanceGameForm N A) {h : List A} (hn : B.form.IsNonterminal h) :
    (ofChance B).cell h = {h} := by
  rcases (ofChance B).nonterminal_cases hn with ⟨i, hm⟩ | hc
  · rw [(ofChance B).cell_of_movesAt hm]
    rfl
  · exact (ofChance B).cell_of_chance hc

/-- The MWG tree of a game with perfect information and chance moves (`ofChance B`) has
perfect information. -/
theorem ofChance_perfectInformation (B : ChanceGameForm N A)
    (hfin : (ofChance B).base.form.H.Finite) (h0 : (ofChance B).base.form.IsNonterminal [])
    (u : N → (ofChance B).base.form.Terminal → ℝ) :
    ((ofChance B).toMWG hfin h0 u).PerfectInformation := by
  intro x hx x' hx' hb hb' he
  have hn := ((ofChance B).toMWG_isDecision_iff hfin h0 u).mp ⟨hx, hb⟩
  have hn' := ((ofChance B).toMWG_isDecision_iff hfin h0 u).mp ⟨hx', hb'⟩
  have he' : ((ofChance B).toMWG hfin h0 u).info x.reverse.reverse =
      ((ofChance B).toMWG hfin h0 u).info x'.reverse.reverse := by
    rw [List.reverse_reverse, List.reverse_reverse]
    exact he
  have hc := ((ofChance B).toMWG_info_eq_iff hfin h0 u hn hn').mp he'
  rw [ofChance_cell B hn, ofChance_cell B hn'] at hc
  exact List.reverse_injective (Set.singleton_eq_singleton_iff.mp hc)

/-- **Claim** (O&R, §12.2, p. 225), direction ⇒: in an extensive game with perfect information
(and chance moves), if `(β, μ)` is a sequential equilibrium then `β` is a subgame perfect
equilibrium (MWG's `IsSPNE` on the tree of the game; no hypothesis on chance is needed). -/
theorem claim_12_2_m_spne [DecidableEq N] (B : ChanceGameForm N A)
    (hfin : (ofChance B).base.form.H.Finite) (h0 : (ofChance B).base.form.IsNonterminal [])
    (u : N → (ofChance B).base.form.Terminal → ℝ)
    {β : (j : N) → (ofChance B).InfoSet j → A → ℝ}
    {μ : (j : N) → (ofChance B).InfoSet j → List A → ℝ}
    (h : IsSeqEquilibrium (ofChance B) hfin h0 u β μ) :
    IsSPNE ((ofChance B).toMWG hfin h0 u) fun j => (ofChance B).toMWGBeh hfin h0 u (β j) := by
  obtain ⟨hA, hSR, -⟩ := h
  obtain ⟨hB, hμ⟩ := (definition_222_1 (ofChance B) hfin h0 u β μ).mp hA
  exact mwg_isSPNE_of_seqRational _ (ofChance_perfectInformation B hfin h0 u) hB hμ
    ((definition_224_1 (ofChance B) hfin h0 u β μ).mp hSR)

/-- **Claim** (O&R, §12.2, p. 225), direction ⇐: in an extensive game with perfect information
in which chance moves have full support, if `β` is a subgame perfect equilibrium and `μ` is the
(unique) belief system, then `(β, μ)` is a sequential equilibrium. -/
theorem claim_12_2_m_of_spne [DecidableEq N] (B : ChanceGameForm N A)
    (hfin : (ofChance B).base.form.H.Finite) (h0 : (ofChance B).base.form.IsNonterminal [])
    (u : N → (ofChance B).base.form.Terminal → ℝ) (hN : ChanceFullSupport (ofChance B))
    {β : (j : N) → (ofChance B).InfoSet j → A → ℝ}
    {μ : (j : N) → (ofChance B).InfoSet j → List A → ℝ} (hμ : IsBeliefs (ofChance B) hfin μ)
    (h : IsSPNE ((ofChance B).toMWG hfin h0 u) fun j => (ofChance B).toMWGBeh hfin h0 u (β j)) :
    IsSeqEquilibrium (ofChance B) hfin h0 u β μ := by
  have hPI := ofChance_perfectInformation B hfin h0 u
  have hν := (isBeliefs_iff (ofChance B) hfin h0 u μ).mp hμ
  rw [definition_225_1 (ofChance B) hfin h0 u hN]
  exact ⟨h.1, hν, mwg_seqRational_of_isSPNE _ hPI h hν,
    mwg_isConsistent_of_perfectInformation _ hPI ((chanceFullSupport_iff _ hfin h0 u).mp hN) h.1
      fun x hx => mwg_belief_eq_one _ hPI hν hx⟩

/-- **Claim** (O&R, §12.2, p. 225). In an extensive game with perfect information (and chance
moves of full support), `(β, μ)` is a sequential equilibrium iff `μ` is the (unique) belief
system and `β` is a subgame perfect equilibrium. -/
theorem claim_12_2_m [DecidableEq N] (B : ChanceGameForm N A)
    (hfin : (ofChance B).base.form.H.Finite) (h0 : (ofChance B).base.form.IsNonterminal [])
    (u : N → (ofChance B).base.form.Terminal → ℝ) (hN : ChanceFullSupport (ofChance B))
    (β : (j : N) → (ofChance B).InfoSet j → A → ℝ)
    (μ : (j : N) → (ofChance B).InfoSet j → List A → ℝ) :
    IsSeqEquilibrium (ofChance B) hfin h0 u β μ ↔ IsBeliefs (ofChance B) hfin μ ∧
      IsSPNE ((ofChance B).toMWG hfin h0 u) fun j => (ofChance B).toMWGBeh hfin h0 u (β j) :=
  ⟨fun h => ⟨h.1.2, claim_12_2_m_spne B hfin h0 u h⟩,
    fun h => claim_12_2_m_of_spne B hfin h0 u hN h.1 h.2⟩

/-- At a nonterminal history `g`, the MWG choices at the node of `g` are the actions `a` with
`(g, a) ∈ H`. -/
theorem mem_toMWG_avail_info {g : List A} (hn : F.base.form.IsNonterminal g) (a : A) :
    a ∈ (F.toMWG hfin h0 u).avail ((F.toMWG hfin h0 u).info g.reverse) ↔
      g ++ [a] ∈ F.base.form.H := by
  have hd := (F.toMWG_isDecision_reverse hfin h0 u).mpr hn
  constructor
  · intro ha
    have := (F.toMWG hfin h0 u).cons_mem_of_mem_avail hd ha
    rw [F.mem_toMWG_nodes hfin h0 u] at this
    simpa using this
  · intro ha
    refine (F.toMWG hfin h0 u).mem_avail_of_cons_mem ?_
    rw [F.mem_toMWG_nodes hfin h0 u]
    simpa using ha

/-- MWG continuation payoffs under a pure profile are project 05's recursive expected payoffs
`expectFrom` of the induced profile (Definition 97.2 with chance moves, §6.3.1). -/
theorem cont_pure_eq_expectFrom (s : OR.StrategicGames.Profile F.PureStrategy) (i : N) :
    ∀ g ∈ F.base.form.H, cont (F.toMWG hfin h0 u)
        ((F.toMWG hfin h0 u).assemble fun j => F.toMWGBeh hfin h0 u (F.pureBehav (s j)))
        g.reverse i =
      F.base.expectFrom (F.toHistProfile s) (F.base.liftPayoff (u i)) g := by
  classical
  have hF := F.base.form.hasFiniteHorizon_of_isFinite (F.base.form.isFinite_iff.mpr hfin)
  set T := F.toMWG hfin h0 u with hT
  set f := T.assemble fun j => F.toMWGBeh hfin h0 u (F.pureBehav (s j)) with hf
  refine F.base.form.hasFiniteHorizon_induction hF fun g hg ih => ?_
  by_cases hn : F.base.form.IsNonterminal g
  · have hd := (F.toMWG_isDecision_reverse hfin h0 u).mpr hn
    rw [cont_decision T f hd]
    rcases F.nonterminal_cases hn with ⟨j, hm⟩ | hc
    · have hk := F.toMWG_player_info_of_movesAt hfin h0 u hm
      have hp : F.base.form.player g ≠ none := by rw [hm.2]; simp
      obtain ⟨c, hc⟩ : ∃ c, c = (s j (F.infoOf hm)).1 := ⟨_, rfl⟩
      have hcH : g ++ [c] ∈ F.base.form.H := by
        rw [hc]
        exact F.definition_203_1 (s j) hm
      have hact : F.base.form.act (F.base.fillChance (F.toHistProfile s)) g hn = c := by
        rw [F.base.act_fillChance _ hn hm.2, hc]
        exact F.toHistStrategy_apply (s j) hm
      have hfa : ∀ a, f (T.info g.reverse) a = if c = a then 1 else 0 := by
        intro a
        rw [hf, T.assemble_of_some _ hk, F.toMWGBeh_of hfin h0 u _ hk,
          F.toMWGInfoSet_symm_info hfin h0 u hm, hc]
        rfl
      simp only [hfa, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      have hcav : c ∈ T.avail (T.info g.reverse) := (mem_toMWG_avail_info F hfin h0 u hn _).mpr hcH
      simp only [hcav, ↓reduceIte]
      rw [F.base.expectFrom_player hF _ _ hn hp, hact, ← ih _ hcH, reverse_append_singleton]
    · have hk := F.toMWG_player_info_of_chance hfin h0 u hc
      have hfa : ∀ a, f (T.info g.reverse) a = (F.base.chance g hc a).toReal := fun a => by
        rw [hf, T.assemble_of_none _ hk, F.toMWG_natureProb hfin h0 u hc]
      rw [F.base.expectFrom_chance hfin _ _ hc (S := T.avail (T.info g.reverse))
        fun a ha => (mem_toMWG_avail_info F hfin h0 u hn a).mpr (F.base.chance_mem g hc a ha)]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hfa, ← ih a ((mem_toMWG_avail_info F hfin h0 u hn a).mp ha),
        reverse_append_singleton]
  · have ht : F.base.form.IsFiniteTerminal g := ⟨hg, fun a ha => hn ⟨hg, a, ha⟩⟩
    have ht' : T.IsTerminal g.reverse := (F.toMWG_isTerminal_iff hfin h0 u).mpr (by
      rw [List.reverse_reverse]
      exact ht)
    rw [F.base.expectFrom_of_not_isNonterminal _ _ hn, cont_terminal T f ht' i,
      F.toMWG_payoff_reverse hfin h0 u ht i]
    simp [ChanceGameForm.liftPayoff, ht]

/-- **Claim** (O&R, §12.2, p. 225), for pure strategy profiles, with project 05's subgame
perfect equilibrium: in an extensive game with perfect information and chance moves of full
support (preferences over lotteries given by the expected payoffs of `u`), the profile `s` of
pure strategies with the belief system `μ` is a sequential equilibrium iff `μ` is the (unique)
belief system and `s` is a subgame perfect equilibrium (`ChanceGame.IsSubgamePerfect`,
§6.3.1). Proof: one-shot optimality in MWG (`isSPNE_iff_oneShotOptimal`) is project 05's one
deviation property (`exercise_102_1_1`) through `cont_pure_eq_expectFrom`. -/
theorem claim_12_2_m_pure [DecidableEq N] (B : ChanceGameForm N A)
    (hfin : (ofChance B).base.form.H.Finite) (h0 : (ofChance B).base.form.IsNonterminal [])
    (u : N → (ofChance B).base.form.Terminal → ℝ) (hN : ChanceFullSupport (ofChance B))
    (s : OR.StrategicGames.Profile (ofChance B).PureStrategy)
    (μ : (j : N) → (ofChance B).InfoSet j → List A → ℝ) :
    IsSeqEquilibrium (ofChance B) hfin h0 u (fun j => (ofChance B).pureBehav (s j)) μ ↔
      IsBeliefs (ofChance B) hfin μ ∧
        (ChanceGame.ofExpectedPayoff B u).IsSubgamePerfect ((ofChance B).toHistProfile s) := by
  classical
  have hPI := ofChance_perfectInformation B hfin h0 u
  have hB : IsBehaviorProfile ((ofChance B).toMWG hfin h0 u)
      (fun j => (ofChance B).toMWGBeh hfin h0 u ((ofChance B).pureBehav (s j))) := fun j =>
    ((ofChance B).isBehavioral_iff_toMWGBeh hfin h0 u _).mp
      ((ofChance B).isBehavioral_pureBehav (s j))
  rw [claim_12_2_m B hfin h0 u hN, isSPNE_iff_oneShotOptimal _ hPI hB]
  refine and_congr_right fun _ => Iff.trans ?_ ((ChanceGame.ofExpectedPayoff B u).exercise_102_1_1
    hfin (ChanceGame.ofExpectedPayoff_isExpectedPayoffRep B u) ((ofChance B).toHistProfile s)).symm
  refine ⟨fun h g hg i hp a ha => ?_, fun h x hx j hj a ha => ?_⟩
  · have hd := ((ofChance B).toMWG_isDecision_reverse hfin h0 u).mpr hg
    have h1 := h _ hd i (by rw [(ofChance B).toMWG_player_info hfin h0 u hg]; exact hp) a
      ((mem_toMWG_avail_info (ofChance B) hfin h0 u hg a).mpr ha)
    rw [← reverse_append_singleton, cont_pure_eq_expectFrom (ofChance B) hfin h0 u s i _ ha,
      cont_pure_eq_expectFrom (ofChance B) hfin h0 u s i _ hg.1] at h1
    have e1 := ChanceGameForm.lotteryExpect_outcomeLottery B hfin
      ((ofChance B).toHistProfile s) ha (u i)
    have e2 := ChanceGameForm.lotteryExpect_outcomeLottery B hfin
      ((ofChance B).toHistProfile s) hg.1 (u i)
    exact (e1.trans_le h1).trans_eq e2.symm
  · obtain ⟨g, rfl⟩ : ∃ g, x = g.reverse := ⟨x.reverse, (List.reverse_reverse x).symm⟩
    have hg := ((ofChance B).toMWG_isDecision_reverse hfin h0 u).mp hx
    have hp : (ofChance B).base.form.player g = some j := by
      rw [← (ofChance B).toMWG_player_info hfin h0 u hg]
      exact hj
    have ha' := (mem_toMWG_avail_info (ofChance B) hfin h0 u hg a).mp ha
    have h1 := h g hg j hp a ha'
    have e1 := ChanceGameForm.lotteryExpect_outcomeLottery B hfin
      ((ofChance B).toHistProfile s) ha' (u j)
    have e2 := ChanceGameForm.lotteryExpect_outcomeLottery B hfin
      ((ofChance B).toHistProfile s) hg.1 (u j)
    rw [← reverse_append_singleton, cont_pure_eq_expectFrom (ofChance B) hfin h0 u s j _ ha',
      cont_pure_eq_expectFrom (ofChance B) hfin h0 u s j _ hg.1]
    exact (e1.symm.trans_le h1).trans_eq e2

end OR.SequentialEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Structural consistency; Example 228.2 (O&R §12.2, pp. 228-229)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.2, pp. 228-229.

* **Definition 228.1** (`IsStructurallyConsistent`, `definition_228_1`): `μ` is structurally
  consistent if for every information set `I` some profile `β` of behavioral strategies reaches
  `I` with positive probability (`infoReachProb`) and gives `μ(I)` by Bayes' rule (different
  profiles for different information sets: `claim_12_2_r`, in `StructuralConsistency3`).
* General facts: `tendsto_behavOutcome` (outcomes are continuous in the profile) and
  `bayesBeliefs_of_consistent` (a consistent assessment satisfies Bayes' rule at every
  information set reached with positive probability).
* **Example 228.2** (Figure 228.1, `g228Form`): `example_228_2` (the Nash equilibria are exactly
  `β₁(R) = β₂(R) = 1`, `β₃(R) ∈ [1/3, 2/3]`; `example_228_2_outcome`: the unique Nash equilibrium
  outcome is `(R, R)`), `example_228_2_seqRational` (sequential rationality forces
  `μ(I₃)(L, R) = μ(I₃)(R, L)`), `example_228_2_consistent` (with such a belief the assessment is
  consistent iff `γ = 1/2`, and `μ(I₂)(R) = 1`), `example_228_2_seqEquilibrium` (the sequential
  equilibria, completely), `example_228_2_not_structurallyConsistent` (the belief `(0, 1/2, 1/2)`
  is not structurally consistent) and `claim_12_2_s` (a sequential equilibrium whose belief
  system is not structurally consistent).

## Departures

* "`I` is reached with positive probability under `β`" is `0 < ∑_{h ∈ I} O(β)(h)`; the profile
  `β` ranges over profiles of behavioral strategies. The definition is stated for every game
  form (O&R assume perfect recall; the definition does not use it).
* Example 228.2: "consistent iff `γ = 1/2`" also needs player 2's belief `μ(I₂)(R) = 1` (forced by
  Bayes' rule, since `I₂` is reached); `example_228_2_consistent` states both.
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation Function Filter Topology

/-! ### Definition 228.1 -/

variable {N A : Type*} (F : ImperfectGameForm N A) (hfin : F.base.form.H.Finite)
  [DecidableEq A] [Fintype A] (h0 : F.base.form.IsNonterminal [])
  (u : N → F.base.form.Terminal → ℝ)

/-- The probability `∑_{h ∈ I} O(β)(h)` that the information set `I` is reached under `β`. -/
noncomputable def infoReachProb (β : (j : N) → F.InfoSet j → A → ℝ) {j : N} (S : F.InfoSet j) :
    ℝ :=
  ∑ h ∈ infoFinset F hfin S.1, F.behavOutcome hfin h0 u β h

/-- **Definition 228.1** (O&R, p. 228). The belief system `μ` is *structurally consistent* if
for each information set `I` there is a profile `β` of behavioral strategies under which `I` is
reached with positive probability and `μ(I)` is derived from `β` by Bayes' rule. -/
def IsStructurallyConsistent (μ : (j : N) → F.InfoSet j → List A → ℝ) : Prop :=
  ∀ j (S : F.InfoSet j), ∃ β : (k : N) → F.InfoSet k → A → ℝ,
    (∀ k, F.IsBehavioral k (β k)) ∧ 0 < infoReachProb F hfin h0 u β S ∧
      ∀ h ∈ S.1, μ j S h = bayesBeliefs F hfin h0 u β j S h

/-- **Definition 228.1** (O&R, p. 228), unfolded: for every information set `I` of every player
there is a behavioral profile `β` with `∑_{h ∈ I} O(β)(h) > 0` and
`μ(I)(h) = O(β)(h) / ∑_{h' ∈ I} O(β)(h')` for `h ∈ I`. -/
theorem definition_228_1 (μ : (j : N) → F.InfoSet j → List A → ℝ) :
    IsStructurallyConsistent F hfin h0 u μ ↔
      ∀ j (S : F.InfoSet j), ∃ β : (k : N) → F.InfoSet k → A → ℝ,
        (∀ k, F.IsBehavioral k (β k)) ∧
          0 < ∑ h ∈ infoFinset F hfin S.1, F.behavOutcome hfin h0 u β h ∧
          ∀ h ∈ S.1, μ j S h = F.behavOutcome hfin h0 u β h /
            ∑ h' ∈ infoFinset F hfin S.1, F.behavOutcome hfin h0 u β h' :=
  Iff.rfl

/-- If one profile `β` reaches every information set and gives `μ` by Bayes' rule everywhere,
`μ` is structurally consistent (Definition 228.1 allows one profile per information set). -/
theorem isStructurallyConsistent_of_bayes {β : (k : N) → F.InfoSet k → A → ℝ}
    (hβ : ∀ k, F.IsBehavioral k (β k))
    (hpos : ∀ j (S : F.InfoSet j), 0 < infoReachProb F hfin h0 u β S)
    {μ : (j : N) → F.InfoSet j → List A → ℝ}
    (hμ : ∀ j (S : F.InfoSet j), ∀ h ∈ S.1, μ j S h = bayesBeliefs F hfin h0 u β j S h) :
    IsStructurallyConsistent F hfin h0 u μ :=
  fun j S => ⟨β, hβ, hpos j S, hμ j S⟩

/-- Outcomes are continuous in the profile: if `βₙ → β` then `O(βₙ)(z) → O(β)(z)`. -/
theorem tendsto_behavOutcome {βs : ℕ → (j : N) → F.InfoSet j → A → ℝ}
    {β : (j : N) → F.InfoSet j → A → ℝ} (h : Tendsto βs atTop (𝓝 β)) (z : List A) :
    Tendsto (fun n => F.behavOutcome hfin h0 u (βs n) z) atTop
      (𝓝 (F.behavOutcome hfin h0 u β z)) :=
  MWG.DynamicGames.tendsto_reach _ (tendsto_toMWGBeh F hfin h0 u h) z.reverse

/-- At an information set that `β` reaches with positive probability, the Bayes beliefs are
continuous: if `βₙ → β` then `μ_{βₙ}(I)(h) → μ_β(I)(h)`. -/
theorem tendsto_bayesBeliefs {βs : ℕ → (j : N) → F.InfoSet j → A → ℝ}
    {β : (j : N) → F.InfoSet j → A → ℝ} (hlim : Tendsto βs atTop (𝓝 β)) {j : N}
    (S : F.InfoSet j) (hpos : infoReachProb F hfin h0 u β S ≠ 0) (h : List A) :
    Tendsto (fun n => bayesBeliefs F hfin h0 u (βs n) j S h) atTop
      (𝓝 (bayesBeliefs F hfin h0 u β j S h)) :=
  (tendsto_behavOutcome F hfin h0 u hlim h).div
    (tendsto_finsetSum _ fun y _ => tendsto_behavOutcome F hfin h0 u hlim y) hpos

/-- A consistent assessment satisfies Bayes' rule at every information set that `β` reaches
with positive probability. -/
theorem bayesBeliefs_of_consistent {β : (j : N) → F.InfoSet j → A → ℝ}
    {μ : (j : N) → F.InfoSet j → List A → ℝ} (hc : IsConsistentAssessment F hfin h0 u β μ)
    {j : N} (S : F.InfoSet j) (hpos : infoReachProb F hfin h0 u β S ≠ 0) {h : List A}
    (hh : h ∈ S.1) : μ j S h = bayesBeliefs F hfin h0 u β j S h := by
  obtain ⟨βs, -, hlim, hbel⟩ := hc
  exact tendsto_nhds_unique (hbel j S h hh) (tendsto_bayesBeliefs F hfin h0 u hlim S hpos h)

/-- Bayes' rule: `μ(I)(h) = O(β)(h) / Pr_β(I)`. -/
theorem bayesBeliefs_eq_div (β : (j : N) → F.InfoSet j → A → ℝ) {j : N} (S : F.InfoSet j)
    (h : List A) :
    bayesBeliefs F hfin h0 u β j S h =
      F.behavOutcome hfin h0 u β h / infoReachProb F hfin h0 u β S :=
  rfl

/-- `x₀ a + x₁ b ≤ P` for a probability vector `(x₀, x₁)` when `a, b ≤ P`. -/
theorem sc_two_le {x0 x1 a b P : ℝ} (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (hs : x0 + x1 = 1)
    (ha : a ≤ P) (hb : b ≤ P) : x0 * a + x1 * b ≤ P := by
  have e0 := mul_le_mul_of_nonneg_left ha h0
  have e1 := mul_le_mul_of_nonneg_left hb h1
  have e : P = (x0 + x1) * P := by rw [hs, one_mul]
  linarith

/-! ### Figure 228.1

Player 1 (`0`) chooses `L = 0` or `R = 1`; player 2 (`1`), not observing her choice, chooses
`L = 0` or `R = 1`; after `(R, R)` the game ends with `(3, 3, 1)`; otherwise player 3 (`2`), at
the information set `I₃ = {(L, L), (L, R), (R, L)}`, chooses `L = 0` or `R = 1`. -/

/-- The histories of Figure 228.1. -/
def g228Hist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1],
    [1, 0, 0], [1, 0, 1]]

/-- Player 1 moves at the start, player 2 after `L` and `R`, player 3 after `(L, L)`, `(L, R)`
and `(R, L)`. -/
def g228Player : List (Fin 2) → Fin 3
  | [0] => 1
  | [1] => 1
  | [0, 0] => 2
  | [0, 1] => 2
  | [1, 0] => 2
  | _ => 0

/-- The histories and player function of Figure 228.1 (no chance moves). -/
noncomputable abbrev g228Base : ChanceGameForm (Fin 3) (Fin 2) :=
  ofListNoChance g228Hist (by decide) (by decide) g228Player

/-- The information sets: `{∅}`, `I₂ = {L, R}` and `I₃ = {(L, L), (L, R), (R, L)}`. -/
def g228Info : List (Fin 2) → List (List (Fin 2))
  | [] => [[]]
  | [0] => [[0], [1]]
  | [1] => [[0], [1]]
  | [0, 0] => [[0, 0], [0, 1], [1, 0]]
  | [0, 1] => [[0, 0], [0, 1], [1, 0]]
  | [1, 0] => [[0, 0], [0, 1], [1, 0]]
  | _ => []

/-- **Figure 228.1** (O&R, p. 228): the game form of Example 228.2. -/
noncomputable abbrev g228Form : ImperfectGameForm (Fin 3) (Fin 2) :=
  ofLists g228Base g228Hist (fun h => some (g228Player h)) (fun _ => Iff.rfl)
    (fun _ => rfl) g228Info (by decide)

/-- The payoffs of Figure 228.1: `(L, L, ·)` `(0, 0, 0)`, `(L, R, L)` `(4, 1, 1)`, `(L, R, R)`
`(1, 1, 2)`, `(R, L, L)` `(1, 1, 2)`, `(R, L, R)` `(1, 4, 1)`, `(R, R)` `(3, 3, 1)`. -/
def g228W : List (Fin 2) → Fin 3 → ℝ
  | [1, 1] => fun i => if i = 2 then 1 else 3
  | [0, 1, 0] => fun i => if i = 0 then 4 else 1
  | [0, 1, 1] => fun i => if i = 2 then 2 else 1
  | [1, 0, 0] => fun i => if i = 2 then 2 else 1
  | [1, 0, 1] => fun i => if i = 1 then 4 else 1
  | _ => fun _ => 0

/-- The payoff functions of Figure 228.1. -/
def g228Pay : Fin 3 → g228Form.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => g228W l i) (fun _ => 0) z.1

theorem g228_mem_H {h : List (Fin 2)} : h ∈ g228Form.base.form.H ↔ h ∈ g228Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem g228_finite : g228Form.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite g228Hist (by decide) (by decide) _)

theorem g228_movesAt_iff {i : Fin 3} {h : List (Fin 2)} :
    MovesAt g228Form.base i h ↔
      (h = [] ∧ i = 0) ∨ ((h = [0] ∨ h = [1]) ∧ i = 1) ∨
        ((h = [0, 0] ∨ h = [0, 1] ∨ h = [1, 0]) ∧ i = 2) := by
  rw [movesAt_iff_list (L := g228Hist) (P := fun h => some (g228Player h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl | rfl, rfl⟩) <;> decide

theorem g228_hm0 : MovesAt g228Form.base 0 [] := g228_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem g228_hmL : MovesAt g228Form.base 1 [0] :=
  g228_movesAt_iff.mpr (Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩))

theorem g228_hmR : MovesAt g228Form.base 1 [1] :=
  g228_movesAt_iff.mpr (Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩))

theorem g228_hmLL : MovesAt g228Form.base 2 [0, 0] :=
  g228_movesAt_iff.mpr (Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩))

theorem g228_hmLR : MovesAt g228Form.base 2 [0, 1] :=
  g228_movesAt_iff.mpr (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), rfl⟩))

theorem g228_hmRL : MovesAt g228Form.base 2 [1, 0] :=
  g228_movesAt_iff.mpr (Or.inr (Or.inr ⟨Or.inr (Or.inr rfl), rfl⟩))

theorem g228_h0 : g228Form.base.form.IsNonterminal [] := g228_hm0.1

/-- Player 1's information set `{∅}`. -/
noncomputable abbrev g228S0 : g228Form.InfoSet 0 := g228Form.infoOf g228_hm0

/-- Player 2's information set `I₂ = {L, R}`. -/
noncomputable abbrev g228S1 : g228Form.InfoSet 1 := g228Form.infoOf g228_hmL

/-- Player 3's information set `I₃ = {(L, L), (L, R), (R, L)}`. -/
noncomputable abbrev g228S2 : g228Form.InfoSet 2 := g228Form.infoOf g228_hmLL

theorem g228_infoOfR : g228Form.infoOf g228_hmR = g228S1 := Subtype.ext rfl

theorem g228_infoOfLR : g228Form.infoOf g228_hmLR = g228S2 := Subtype.ext rfl

theorem g228_infoOfRL : g228Form.infoOf g228_hmRL = g228S2 := Subtype.ext rfl

theorem g228_infoSet0 (S : g228Form.InfoSet 0) : S = g228S0 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases g228_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
  · rfl
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

theorem g228_infoSet1 (S : g228Form.InfoSet 1) : S = g228S1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases g228_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨rfl | rfl, -⟩ | ⟨-, h1⟩
  · exact absurd h1 (by decide)
  · rfl
  · exact Subtype.ext rfl
  · exact absurd h1 (by decide)

theorem g228_infoSet2 (S : g228Form.InfoSet 2) : S = g228S2 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases g228_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨rfl | rfl | rfl, -⟩
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · rfl
  · exact Subtype.ext rfl
  · exact Subtype.ext rfl

theorem g228_S0_eq : g228S0.1 = {[]} := by
  ext h
  change h ∈ g228Info [] ↔ _
  simp [g228Info]

theorem g228_mem_S1 {h : List (Fin 2)} : h ∈ g228S1.1 ↔ h = [0] ∨ h = [1] := by
  change h ∈ g228Info [0] ↔ _
  simp [g228Info]

theorem g228_mem_S2 {h : List (Fin 2)} :
    h ∈ g228S2.1 ↔ h = [0, 0] ∨ h = [0, 1] ∨ h = [1, 0] := by
  change h ∈ g228Info [0, 0] ↔ _
  simp [g228Info]

theorem g228_infoFinset1 : infoFinset g228Form g228_finite g228S1.1 = {[0], [1]} := by
  ext h
  rw [mem_infoFinset, g228_mem_S1]
  simp

theorem g228_infoFinset2 :
    infoFinset g228Form g228_finite g228S2.1 = {[0, 0], [0, 1], [1, 0]} := by
  ext h
  rw [mem_infoFinset, g228_mem_S2]
  simp

theorem g228_terminal_iff {z : List (Fin 2)} :
    g228Form.base.form.IsFiniteTerminal z ↔
      z = [1, 1] ∨ z = [0, 0, 0] ∨ z = [0, 0, 1] ∨ z = [0, 1, 0] ∨ z = [0, 1, 1] ∨
        z = [1, 0, 0] ∨ z = [1, 0, 1] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [g228_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ g228Hist, (∀ a : Fin 2, z ++ [a] ∉ g228Hist) →
        z = [1, 1] ∨ z = [0, 0, 0] ∨ z = [0, 0, 1] ∨ z = [0, 1, 0] ∨ z = [0, 1, 1] ∨
          z = [1, 0, 0] ∨ z = [1, 0, 1] := by decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

theorem g228_termSet : g228Form.termSet g228_finite =
    {[1, 1], [0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1]} := by
  ext z
  rw [ImperfectGameForm.mem_termSet, g228_terminal_iff]
  simp

theorem g228_actionsAt {j : Fin 3} (S : g228Form.InfoSet j) (a : Fin 2) :
    a ∈ g228Form.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rw [g228Form.actionsAt_info hm, ExtensiveGameForm.mem_actionSet, g228_mem_H]
  rcases g228_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨rfl | rfl, -⟩ | ⟨rfl | rfl | rfl, -⟩ <;>
    · revert a
      decide

theorem g228_liftPayoff (i : Fin 3) {z : List (Fin 2)}
    (hz : g228Form.base.form.IsFiniteTerminal z) :
    g228Form.base.liftPayoff (g228Pay i) z = g228W z i := by
  simp only [ChanceGameForm.liftPayoff, hz, ↓reduceDIte, g228Pay, Sum.elim_inl]

/-- The payoffs at the seven terminal histories. -/
theorem g228_lifts (i : Fin 3) :
    g228Form.base.liftPayoff (g228Pay i) [1, 1] = g228W [1, 1] i ∧
    g228Form.base.liftPayoff (g228Pay i) [0, 0, 0] = g228W [0, 0, 0] i ∧
    g228Form.base.liftPayoff (g228Pay i) [0, 0, 1] = g228W [0, 0, 1] i ∧
    g228Form.base.liftPayoff (g228Pay i) [0, 1, 0] = g228W [0, 1, 0] i ∧
    g228Form.base.liftPayoff (g228Pay i) [0, 1, 1] = g228W [0, 1, 1] i ∧
    g228Form.base.liftPayoff (g228Pay i) [1, 0, 0] = g228W [1, 0, 0] i ∧
    g228Form.base.liftPayoff (g228Pay i) [1, 0, 1] = g228W [1, 0, 1] i :=
  ⟨g228_liftPayoff i (g228_terminal_iff.mpr (by simp)),
    g228_liftPayoff i (g228_terminal_iff.mpr (by simp)),
    g228_liftPayoff i (g228_terminal_iff.mpr (by simp)),
    g228_liftPayoff i (g228_terminal_iff.mpr (by simp)),
    g228_liftPayoff i (g228_terminal_iff.mpr (by simp)),
    g228_liftPayoff i (g228_terminal_iff.mpr (by simp)),
    g228_liftPayoff i (g228_terminal_iff.mpr (by simp))⟩

theorem g228_beh_sum {j : Fin 3} {β : g228Form.InfoSet j → Fin 2 → ℝ}
    (hβ : g228Form.IsBehavioral j β) (S : g228Form.InfoSet j) : β S 0 + β S 1 = 1 := by
  have h := (hβ S).2.2
  rwa [Fin.sum_univ_two] at h

/-- The outcome of a behavioral profile in Figure 228.1. -/
theorem g228_bo (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ) :
    (∀ a, g228Form.behavOutcome g228_finite g228_h0 g228Pay β [a] = β 0 g228S0 a) ∧
    (∀ a b, g228Form.behavOutcome g228_finite g228_h0 g228Pay β [a, b] =
      β 0 g228S0 a * β 1 g228S1 b) ∧
    (∀ c, g228Form.behavOutcome g228_finite g228_h0 g228Pay β [0, 0, c] =
      β 0 g228S0 0 * β 1 g228S1 0 * β 2 g228S2 c) ∧
    (∀ c, g228Form.behavOutcome g228_finite g228_h0 g228Pay β [0, 1, c] =
      β 0 g228S0 0 * β 1 g228S1 1 * β 2 g228S2 c) ∧
    ∀ c, g228Form.behavOutcome g228_finite g228_h0 g228Pay β [1, 0, c] =
      β 0 g228S0 1 * β 1 g228S1 0 * β 2 g228S2 c := by
  have e1 : ∀ a, g228Form.behavOutcome g228_finite g228_h0 g228Pay β [a] =
      β 0 g228S0 a := fun a => by
    have e := g228Form.behavOutcome_append_movesAt g228_finite g228_h0 g228Pay β g228_hm0 a
    simpa only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
      ImperfectGameForm.behavAt] using e
  have e2 : ∀ a b, g228Form.behavOutcome g228_finite g228_h0 g228Pay β [a, b] =
      β 0 g228S0 a * β 1 g228S1 b := fun a b => by
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    · have e := g228Form.behavOutcome_append_movesAt g228_finite g228_h0 g228Pay β g228_hmL b
      simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
      rw [e, e1]
    · have e := g228Form.behavOutcome_append_movesAt g228_finite g228_h0 g228Pay β g228_hmR b
      simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
        g228_infoOfR] at e
      rw [e, e1]
  refine ⟨e1, e2, fun c => ?_, fun c => ?_, fun c => ?_⟩
  · have e := g228Form.behavOutcome_append_movesAt g228_finite g228_h0 g228Pay β g228_hmLL c
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, e2]
  · have e := g228Form.behavOutcome_append_movesAt g228_finite g228_h0 g228Pay β g228_hmLR c
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
      g228_infoOfLR] at e
    rw [e, e2]
  · have e := g228Form.behavOutcome_append_movesAt g228_finite g228_h0 g228Pay β g228_hmRL c
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
      g228_infoOfRL] at e
    rw [e, e2]

/-- Player `i`'s payoff after `(a, b) ≠ (R, R)` (player 3's choice). -/
noncomputable def g228X (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ) (a b : Fin 2)
    (i : Fin 3) : ℝ :=
  β 2 g228S2 0 * g228W [a, b, 0] i + β 2 g228S2 1 * g228W [a, b, 1] i

theorem g228_behavPayoff (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ) (i : Fin 3) :
    g228Form.behavPayoff g228_finite g228_h0 g228Pay β i =
      β 0 g228S0 0 * β 1 g228S1 0 * g228X β 0 0 i +
        β 0 g228S0 0 * β 1 g228S1 1 * g228X β 0 1 i +
        β 0 g228S0 1 * β 1 g228S1 0 * g228X β 1 0 i +
        β 0 g228S0 1 * β 1 g228S1 1 * g228W [1, 1] i := by
  obtain ⟨-, b2, b3, b4, b5⟩ := g228_bo β
  unfold ImperfectGameForm.behavPayoff g228X
  rw [g228_termSet]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := g228_lifts i
  simp only [l1, l2, l3, l4, l5, l6, l7, b2, b3, b4, b5]
  ring

/-- The expected payoff conditional on player 2's information set `I₂ = {L, R}`. -/
theorem g228_cond1 (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ)
    (μ : (j : Fin 3) → g228Form.InfoSet j → List (Fin 2) → ℝ) (i : Fin 3) :
    condExpPayoff g228Form g228_finite g228_h0 g228Pay β μ g228S1 i =
      μ 1 g228S1 [0] * (β 1 g228S1 0 * g228X β 0 0 i + β 1 g228S1 1 * g228X β 0 1 i) +
        μ 1 g228S1 [1] * (β 1 g228S1 0 * g228X β 1 0 i + β 1 g228S1 1 * g228W [1, 1] i) := by
  have p1 : ∀ a b, pathProb g228Form g228_finite g228_h0 g228Pay β [a] [a, b] =
      β 1 g228S1 b := fun a b => by
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    · have e := pathProb_append_movesAt g228Form g228_finite g228_h0 g228Pay β
        (List.prefix_refl [0]) g228_hmL b
      simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
        ImperfectGameForm.behavAt] using e
    · have e := pathProb_append_movesAt g228Form g228_finite g228_h0 g228Pay β
        (List.prefix_refl [1]) g228_hmR b
      simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
        ImperfectGameForm.behavAt, g228_infoOfR] using e
  have p2 : ∀ b c, pathProb g228Form g228_finite g228_h0 g228Pay β [0] [0, b, c] =
      β 1 g228S1 b * β 2 g228S2 c := fun b c => by
    obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · have e := pathProb_append_movesAt g228Form g228_finite g228_h0 g228Pay β
        (h := [0]) (by decide) g228_hmLL c
      simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
      rw [e, p1]
    · have e := pathProb_append_movesAt g228Form g228_finite g228_h0 g228Pay β
        (h := [0]) (by decide) g228_hmLR c
      simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
        g228_infoOfLR] at e
      rw [e, p1]
  have p3 : ∀ c, pathProb g228Form g228_finite g228_h0 g228Pay β [1] [1, 0, c] =
      β 1 g228S1 0 * β 2 g228S2 c := fun c => by
    have e := pathProb_append_movesAt g228Form g228_finite g228_h0 g228Pay β
      (h := [1]) (by decide) g228_hmRL c
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
      g228_infoOfRL] at e
    rw [e, p1]
  have hc : ∀ z, condOutcome g228Form g228_finite g228_h0 g228Pay β μ g228S1 z =
      (if [0] <+: z then μ 1 g228S1 [0] *
          pathProb g228Form g228_finite g228_h0 g228Pay β [0] z else 0) +
        (if [1] <+: z then μ 1 g228S1 [1] *
          pathProb g228Form g228_finite g228_h0 g228Pay β [1] z else 0) := by
    intro z
    unfold condOutcome
    rw [g228_infoFinset1, Finset.sum_pair (by decide)]
  unfold condExpPayoff g228X
  rw [g228_termSet]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [hc]
  simp only [show ¬ ([0] : List (Fin 2)) <+: [1, 1] by decide,
    show ([1] : List (Fin 2)) <+: [1, 1] by decide,
    show ∀ b c, ([0] : List (Fin 2)) <+: [0, b, c] from fun b c => by simp,
    show ∀ b c, ¬ ([1] : List (Fin 2)) <+: [0, b, c] from fun b c => by simp,
    show ∀ b c, ¬ ([0] : List (Fin 2)) <+: [1, b, c] from fun b c => by simp,
    show ∀ b c, ([1] : List (Fin 2)) <+: [1, b, c] from fun b c => by simp,
    ↓reduceIte, p1, p2, p3, zero_add, add_zero]
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := g228_lifts i
  simp only [l1, l2, l3, l4, l5, l6, l7]
  ring

/-- The expected payoff conditional on player 3's information set `I₃`. -/
theorem g228_cond2 (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ)
    (μ : (j : Fin 3) → g228Form.InfoSet j → List (Fin 2) → ℝ) (i : Fin 3) :
    condExpPayoff g228Form g228_finite g228_h0 g228Pay β μ g228S2 i =
      μ 2 g228S2 [0, 0] * g228X β 0 0 i + μ 2 g228S2 [0, 1] * g228X β 0 1 i +
        μ 2 g228S2 [1, 0] * g228X β 1 0 i := by
  have pp : ∀ (h : List (Fin 2)) (hm : MovesAt g228Form.base 2 h),
      g228Form.infoOf hm = g228S2 → ∀ c,
        pathProb g228Form g228_finite g228_h0 g228Pay β h (h ++ [c]) = β 2 g228S2 c := by
    intro h hm he c
    have e := pathProb_append_movesAt g228Form g228_finite g228_h0 g228Pay β
      (List.prefix_refl h) hm c
    simpa only [pathProb_self, one_mul, ImperfectGameForm.behavAt, he] using e
  have q1 := pp [0, 0] g228_hmLL rfl
  have q2 := pp [0, 1] g228_hmLR g228_infoOfLR
  have q3 := pp [1, 0] g228_hmRL g228_infoOfRL
  simp only [List.cons_append, List.nil_append] at q1 q2 q3
  have hc : ∀ z, condOutcome g228Form g228_finite g228_h0 g228Pay β μ g228S2 z =
      (if [0, 0] <+: z then μ 2 g228S2 [0, 0] *
          pathProb g228Form g228_finite g228_h0 g228Pay β [0, 0] z else 0) +
        ((if [0, 1] <+: z then μ 2 g228S2 [0, 1] *
          pathProb g228Form g228_finite g228_h0 g228Pay β [0, 1] z else 0) +
        (if [1, 0] <+: z then μ 2 g228S2 [1, 0] *
          pathProb g228Form g228_finite g228_h0 g228Pay β [1, 0] z else 0)) := by
    intro z
    unfold condOutcome
    rw [g228_infoFinset2, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  unfold condExpPayoff g228X
  rw [g228_termSet]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [hc]
  simp only [List.cons_prefix_cons, List.nil_prefix, and_true, Fin.isValue,
    Fin.reduceEq, and_false, ↓reduceIte, List.prefix_nil, zero_add, add_zero, q1, q2, q3]
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := g228_lifts i
  simp only [l1, l2, l3, l4, l5, l6, l7]
  ring

theorem g228_reach1 (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ) :
    infoReachProb g228Form g228_finite g228_h0 g228Pay β g228S1 =
      β 0 g228S0 0 + β 0 g228S0 1 := by
  obtain ⟨b1, -⟩ := g228_bo β
  unfold infoReachProb
  rw [g228_infoFinset1, Finset.sum_pair (by decide), b1, b1]

theorem g228_reach2 (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ) :
    infoReachProb g228Form g228_finite g228_h0 g228Pay β g228S2 =
      β 0 g228S0 0 * β 1 g228S1 0 + β 0 g228S0 0 * β 1 g228S1 1 +
        β 0 g228S0 1 * β 1 g228S1 0 := by
  obtain ⟨-, b2, -⟩ := g228_bo β
  unfold infoReachProb
  rw [g228_infoFinset2, Finset.sum_insert (by decide), Finset.sum_pair (by decide), b2, b2, b2]
  ring

/-- Bayes' rule at `I₂`. -/
theorem g228_bayes1 (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ) (a : Fin 2) :
    bayesBeliefs g228Form g228_finite g228_h0 g228Pay β 1 g228S1 [a] =
      β 0 g228S0 a / (β 0 g228S0 0 + β 0 g228S0 1) := by
  rw [bayesBeliefs_eq_div, g228_reach1, (g228_bo β).1]

/-- Bayes' rule at `I₃`. -/
theorem g228_bayes2 (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ) (a b : Fin 2) :
    bayesBeliefs g228Form g228_finite g228_h0 g228Pay β 2 g228S2 [a, b] =
      β 0 g228S0 a * β 1 g228S1 b / (β 0 g228S0 0 * β 1 g228S1 0 +
        β 0 g228S0 0 * β 1 g228S1 1 + β 0 g228S0 1 * β 1 g228S1 0) := by
  rw [bayesBeliefs_eq_div, g228_reach2, (g228_bo β).2.1]

/-- The pure behavioral strategy taking the action `a`. -/
def g228Pure {j : Fin 3} (a : Fin 2) : g228Form.InfoSet j → Fin 2 → ℝ :=
  fun _ b => if b = a then 1 else 0

theorem g228Pure_isBehavioral {j : Fin 3} (a : Fin 2) :
    g228Form.IsBehavioral j (g228Pure a) := by
  intro S
  refine ⟨fun b => ?_, fun b hb => absurd (g228_actionsAt S b) hb, ?_⟩
  · unfold g228Pure
    split_ifs <;> norm_num
  · simp [g228Pure]

theorem g228_u01 (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ)
    (β' : g228Form.InfoSet 0 → Fin 2 → ℝ) : update β 0 β' 1 = β 1 :=
  update_of_ne (by decide) _ _

theorem g228_u02 (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ)
    (β' : g228Form.InfoSet 0 → Fin 2 → ℝ) : update β 0 β' 2 = β 2 :=
  update_of_ne (by decide) _ _

theorem g228_u10 (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ)
    (β' : g228Form.InfoSet 1 → Fin 2 → ℝ) : update β 1 β' 0 = β 0 :=
  update_of_ne (by decide) _ _

theorem g228_u12 (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ)
    (β' : g228Form.InfoSet 1 → Fin 2 → ℝ) : update β 1 β' 2 = β 2 :=
  update_of_ne (by decide) _ _

theorem g228_u20 (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ)
    (β' : g228Form.InfoSet 2 → Fin 2 → ℝ) : update β 2 β' 0 = β 0 :=
  update_of_ne (by decide) _ _

theorem g228_u21 (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ)
    (β' : g228Form.InfoSet 2 → Fin 2 → ℝ) : update β 2 β' 1 = β 1 :=
  update_of_ne (by decide) _ _

/-- Payoffs are linear in a player's own strategy (each player has one information set). -/
theorem g228_lin (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ) {j : Fin 3}
    {β' : g228Form.InfoSet j → Fin 2 → ℝ} (hβ' : g228Form.IsBehavioral j β')
    (S : g228Form.InfoSet j) (i : Fin 3) :
    g228Form.behavPayoff g228_finite g228_h0 g228Pay (update β j β') i =
      β' S 0 * g228Form.behavPayoff g228_finite g228_h0 g228Pay (update β j (g228Pure 0)) i +
        β' S 1 * g228Form.behavPayoff g228_finite g228_h0 g228Pay
          (update β j (g228Pure 1)) i := by
  have hs := g228_beh_sum hβ' S
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  · obtain rfl := g228_infoSet0 S
    simp only [g228_behavPayoff, g228X, update_self, g228_u01, g228_u02, g228Pure]
    simp
    ring
  · obtain rfl := g228_infoSet1 S
    simp only [g228_behavPayoff, g228X, update_self, g228_u10, g228_u12, g228Pure]
    simp
    ring
  · obtain rfl := g228_infoSet2 S
    simp only [g228_behavPayoff, g228X, update_self, g228_u20, g228_u21, g228Pure]
    simp
    linear_combination (-(β 0 g228S0 1 * β 1 g228S1 1 * g228W [1, 1] i)) * hs

/-- **Nash equilibria of Figure 228.1 by pure deviations.** -/
theorem g228_isBehavNE_iff {β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ}
    (hβ : ∀ j, g228Form.IsBehavioral j (β j)) :
    g228Form.IsBehavNE g228_finite g228_h0 g228Pay β ↔
      ∀ i (a : Fin 2), g228Form.behavPayoff g228_finite g228_h0 g228Pay
        (update β i (g228Pure a)) i ≤ g228Form.behavPayoff g228_finite g228_h0 g228Pay β i := by
  constructor
  · rintro ⟨-, h⟩ i a
    exact h i _ (g228Pure_isBehavioral a)
  · intro h
    refine ⟨hβ, fun i β' hβ' => ?_⟩
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · rw [g228_lin β hβ' g228S0]
      exact sc_two_le ((hβ' _).1 0) ((hβ' _).1 1) (g228_beh_sum hβ' _) (h 0 0) (h 0 1)
    · rw [g228_lin β hβ' g228S1]
      exact sc_two_le ((hβ' _).1 0) ((hβ' _).1 1) (g228_beh_sum hβ' _) (h 1 0) (h 1 1)
    · rw [g228_lin β hβ' g228S2]
      exact sc_two_le ((hβ' _).1 0) ((hβ' _).1 1) (g228_beh_sum hβ' _) (h 2 0) (h 2 1)

/-- The algebra of Example 228.2, with `p = β₁(R)`, `q = β₂(R)`, `r = β₃(R)`: the six
pure-deviation conditions hold iff `p = q = 1` and `1/3 ≤ r ≤ 2/3` (the book's two cases
`r ≤ 1/2` and `r ≥ 1/2`). -/
theorem g228_alg {p q r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (q * (4 - 3 * r) ≤ (1 - p) * q * (4 - 3 * r) + p * (1 + 2 * q) ∧
      1 + 2 * q ≤ (1 - p) * q * (4 - 3 * r) + p * (1 + 2 * q) ∧
      p * (1 + 3 * r) ≤ (1 - q) * p * (1 + 3 * r) + q * (1 + 2 * p) ∧
      1 + 2 * p ≤ (1 - q) * p * (1 + 3 * r) + q * (1 + 2 * p) ∧
      0 ≤ r * (q - p) ∧ 0 ≤ (1 - r) * (p - q)) ↔
      p = 1 ∧ q = 1 ∧ 1 / 3 ≤ r ∧ r ≤ 2 / 3 := by
  constructor
  · rintro ⟨a1, a2, b1, b2, c1, c2⟩
    have hpq : p = 1 ∧ q = 1 := by
      rcases le_or_gt r (1 / 2) with hr | hr
      · -- player 2 strictly prefers `R`
        have hpos : 0 < 1 + p - 3 * p * r := by nlinarith
        have hq : q = 1 := by
          have hb : (1 - q) * (1 + p - 3 * p * r) ≤ 0 := by linarith
          by_contra hne
          have : 0 < 1 - q := by
            rcases lt_or_eq_of_le hq1 with h | h
            · linarith
            · exact absurd h hne
          nlinarith [mul_pos this hpos]
        subst hq
        have : 0 ≤ (1 - r) * (p - 1) := c2
        have hp : p = 1 := by nlinarith
        exact ⟨hp, rfl⟩
      · -- player 1 strictly prefers `R`
        have hpos : 0 < 1 - 2 * q + 3 * q * r := by nlinarith
        have hp : p = 1 := by
          have ha : (1 - p) * (1 - 2 * q + 3 * q * r) ≤ 0 := by linarith
          by_contra hne
          have : 0 < 1 - p := by
            rcases lt_or_eq_of_le hp1 with h | h
            · linarith
            · exact absurd h hne
          nlinarith [mul_pos this hpos]
        subst hp
        have hq : q = 1 := by nlinarith
        exact ⟨rfl, hq⟩
    obtain ⟨rfl, rfl⟩ := hpq
    exact ⟨rfl, rfl, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, h1, h2⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith, by simp, by simp⟩

/-- **Example 228.2** (O&R, pp. 228-229), Figure 228.1. A profile of behavioral strategies is a
Nash equilibrium iff players 1 and 2 choose `R` (`β₁(R) = β₂(R) = 1`) and
`β₃(I₃)(R) ∈ [1/3, 2/3]`. -/
theorem example_228_2 {β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ}
    (hβ : ∀ j, g228Form.IsBehavioral j (β j)) :
    g228Form.IsBehavNE g228_finite g228_h0 g228Pay β ↔
      β 0 g228S0 1 = 1 ∧ β 1 g228S1 1 = 1 ∧ 1 / 3 ≤ β 2 g228S2 1 ∧
        β 2 g228S2 1 ≤ 2 / 3 := by
  rw [g228_isBehavNE_iff hβ]
  have s0 := g228_beh_sum (hβ 0) g228S0
  have s1 := g228_beh_sum (hβ 1) g228S1
  have s2 := g228_beh_sum (hβ 2) g228S2
  have hp := (hβ 0 g228S0).1 1
  have hp' := (hβ 0 g228S0).1 0
  have hq := (hβ 1 g228S1).1 1
  have hq' := (hβ 1 g228S1).1 0
  have hr := (hβ 2 g228S2).1 1
  have hr' := (hβ 2 g228S2).1 0
  have key := g228_alg (r := β 2 g228S2 1) hp (by linarith) hq (by linarith)
  constructor
  · intro h
    have a0 := h 0 0
    have a1 := h 0 1
    have b0 := h 1 0
    have b1 := h 1 1
    have c0 := h 2 0
    have c1 := h 2 1
    simp only [g228_behavPayoff, g228X, update_self, g228_u01, g228_u02, g228_u10, g228_u12,
      g228_u20, g228_u21, g228Pure, g228W] at a0 a1 b0 b1 c0 c1
    norm_num at a0 a1 b0 b1 c0 c1
    rw [show β 0 g228S0 0 = 1 - β 0 g228S0 1 by linarith,
      show β 1 g228S1 0 = 1 - β 1 g228S1 1 by linarith,
      show β 2 g228S2 0 = 1 - β 2 g228S2 1 by linarith] at a0 a1 b0 b1 c0 c1
    exact key.mp ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩
  · rintro ⟨hp1, hq1, hr1, hr2⟩ i a
    have hp0 : β 0 g228S0 0 = 0 := by linarith
    have hq0 : β 1 g228S1 0 = 0 := by linarith
    have hr0e : β 2 g228S2 0 = 1 - β 2 g228S2 1 := by linarith
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    all_goals obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    all_goals simp only [g228_behavPayoff, g228X, update_self, g228_u01, g228_u02, g228_u10,
      g228_u12, g228_u20, g228_u21, g228Pure, g228W, hp0, hp1, hq0, hq1, hr0e]
    all_goals norm_num
    all_goals linarith

/-- **Example 228.2** (O&R, p. 228): the unique Nash equilibrium outcome is `(R, R)`, and in every
Nash equilibrium player 3's information set is reached with probability zero. -/
theorem example_228_2_outcome {β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ}
    (hβ : ∀ j, g228Form.IsBehavioral j (β j))
    (hNE : g228Form.IsBehavNE g228_finite g228_h0 g228Pay β) :
    g228Form.behavOutcome g228_finite g228_h0 g228Pay β [1, 1] = 1 ∧
      infoReachProb g228Form g228_finite g228_h0 g228Pay β g228S2 = 0 := by
  obtain ⟨hp, hq, -, -⟩ := (example_228_2 hβ).mp hNE
  have hp0 : β 0 g228S0 0 = 0 := by linarith [g228_beh_sum (hβ 0) g228S0]
  have hq0 : β 1 g228S1 0 = 0 := by linarith [g228_beh_sum (hβ 1) g228S1]
  rw [(g228_bo β).2.1, g228_reach2, hp, hq, hp0, hq0]
  norm_num

/-- **Example 228.2** (O&R, p. 229). If `β` is a Nash equilibrium and `(β, μ)` is sequentially
rational, player 3's belief gives equal probabilities to `(L, R)` and `(R, L)` (so it has the
form `(1 - 2γ, γ, γ)`): she mixes, `β₃(R) ∈ [1/3, 2/3]`. -/
theorem example_228_2_seqRational {β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ}
    {μ : (j : Fin 3) → g228Form.InfoSet j → List (Fin 2) → ℝ}
    (hA : IsAssessment g228Form g228_finite β μ)
    (hNE : g228Form.IsBehavNE g228_finite g228_h0 g228Pay β)
    (hSR : IsSeqRational g228Form g228_finite g228_h0 g228Pay β μ) :
    μ 2 g228S2 [0, 1] = μ 2 g228S2 [1, 0] := by
  obtain ⟨-, -, hr1, hr2⟩ := (example_228_2 hA.1).mp hNE
  have hr0 : β 2 g228S2 0 = 1 - β 2 g228S2 1 := by linarith [g228_beh_sum (hA.1 2) g228S2]
  have hL := hSR 2 g228S2 _ (g228Pure_isBehavioral 0)
  have hR := hSR 2 g228S2 _ (g228Pure_isBehavioral 1)
  rw [g228_cond2, g228_cond2] at hL hR
  simp only [g228X, update_self, g228Pure, g228W, hr0] at hL hR
  norm_num at hL hR
  have h1 : 0 ≤ β 2 g228S2 1 * (μ 2 g228S2 [0, 1] - μ 2 g228S2 [1, 0]) := by linarith
  have h2 : 0 ≤ (1 - β 2 g228S2 1) * (μ 2 g228S2 [1, 0] - μ 2 g228S2 [0, 1]) := by linarith
  have e1 := (mul_nonneg_iff_of_pos_left (by linarith)).mp h1
  have e2 := (mul_nonneg_iff_of_pos_left (by linarith)).mp h2
  linarith

/-- If `βⁿ → β` with `βⁿ` completely mixed and `β₂(L) = 0`, the Bayes belief at `(L, L)` tends
to `0`: `μⁿ(I₃)(L, L) ≤ βⁿ₂(L)`. So a consistent assessment with `β₂(L) = 0` has
`μ(I₃)(L, L) = 0`. -/
theorem g228_LL_of_consistent {β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ}
    {μ : (j : Fin 3) → g228Form.InfoSet j → List (Fin 2) → ℝ} (hq0 : β 1 g228S1 0 = 0)
    (hc : IsConsistentAssessment g228Form g228_finite g228_h0 g228Pay β μ) :
    μ 2 g228S2 [0, 0] = 0 := by
  obtain ⟨βs, hmix, hlim, hbel⟩ := hc
  have h := hbel 2 g228S2 [0, 0] (g228_mem_S2.mpr (Or.inl rfl))
  have hq' := tendsto_coord g228Form hlim 1 g228S1 0
  rw [hq0] at hq'
  have hlow : ∀ n, 0 ≤ bayesBeliefs g228Form g228_finite g228_h0 g228Pay (βs n) 2 g228S2 [0, 0] :=
    fun n => by
      have p0 := (hmix n).2 0 g228S0 0 (g228_actionsAt _ _)
      have p1 := (hmix n).2 0 g228S0 1 (g228_actionsAt _ _)
      have q0 := (hmix n).2 1 g228S1 0 (g228_actionsAt _ _)
      have q1 := (hmix n).2 1 g228S1 1 (g228_actionsAt _ _)
      rw [g228_bayes2]
      positivity
  have hup : ∀ n, bayesBeliefs g228Form g228_finite g228_h0 g228Pay (βs n) 2 g228S2 [0, 0] ≤
      βs n 1 g228S1 0 := fun n => by
    have p0 := (hmix n).2 0 g228S0 0 (g228_actionsAt _ _)
    have p1 := (hmix n).2 0 g228S0 1 (g228_actionsAt _ _)
    have q0 := (hmix n).2 1 g228S1 0 (g228_actionsAt _ _)
    have q1 := (hmix n).2 1 g228S1 1 (g228_actionsAt _ _)
    have hs := g228_beh_sum ((hmix n).1 1) g228S1
    have hD : βs n 0 g228S0 0 ≤ βs n 0 g228S0 0 * βs n 1 g228S1 0 +
        βs n 0 g228S0 0 * βs n 1 g228S1 1 + βs n 0 g228S0 1 * βs n 1 g228S1 0 := by
      have e : βs n 0 g228S0 0 * βs n 1 g228S1 0 + βs n 0 g228S0 0 * βs n 1 g228S1 1 =
          βs n 0 g228S0 0 := by rw [← mul_add, hs, mul_one]
      nlinarith [mul_pos p1 q0]
    rw [g228_bayes2, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hD q0.le]
  have hz := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq' hlow hup
  exact tendsto_nhds_unique h hz

/-- The consistency sequence of Example 228.2: `βⁿ₁(R) = βⁿ₂(R) = 1 - εₙ`, `βⁿ₃ = β₃`. -/
noncomputable def g228Seq (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ) (n : ℕ) :
    (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ :=
  fun j S a => if j = 2 then β j S a else (if a = 0 then seqEps n else 1 - seqEps n)

theorem g228_infoFinset0 : infoFinset g228Form g228_finite g228S0.1 = {[]} := by
  ext h
  rw [mem_infoFinset, g228_S0_eq]
  simp

/-- **Example 228.2** (O&R, p. 229). Let `β` be a Nash equilibrium and let player 3's belief have
the form `(1 - 2γ, γ, γ)`. The assessment is consistent iff `γ = 1/2` (and player 2's belief,
forced by Bayes' rule, is `μ(I₂)(R) = 1`). The sequence `βⁿ₁(R) = βⁿ₂(R) = 1 - εₙ`,
`βⁿ₃(R) = β₃(R)` (`g228Seq`) demonstrates consistency. -/
theorem example_228_2_consistent {β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ}
    {μ : (j : Fin 3) → g228Form.InfoSet j → List (Fin 2) → ℝ}
    (hA : IsAssessment g228Form g228_finite β μ)
    (hNE : g228Form.IsBehavNE g228_finite g228_h0 g228Pay β)
    (hγ : μ 2 g228S2 [0, 1] = μ 2 g228S2 [1, 0]) :
    IsConsistentAssessment g228Form g228_finite g228_h0 g228Pay β μ ↔
      μ 2 g228S2 [0, 1] = 1 / 2 ∧ μ 1 g228S1 [1] = 1 := by
  obtain ⟨hp1, hq1, hr1, hr2⟩ := (example_228_2 hA.1).mp hNE
  have hp0 : β 0 g228S0 0 = 0 := by linarith [g228_beh_sum (hA.1 0) g228S0]
  have hq0 : β 1 g228S1 0 = 0 := by linarith [g228_beh_sum (hA.1 1) g228S1]
  have hsum2 : μ 2 g228S2 [0, 0] + μ 2 g228S2 [0, 1] + μ 2 g228S2 [1, 0] = 1 := by
    have := (hA.2 2 g228S2).2
    rwa [g228_infoFinset2, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      ← add_assoc] at this
  have hsum1 : μ 1 g228S1 [0] + μ 1 g228S1 [1] = 1 := by
    have := (hA.2 1 g228S1).2
    rwa [g228_infoFinset1, Finset.sum_pair (by decide)] at this
  constructor
  · intro hc
    have h00 := g228_LL_of_consistent hq0 hc
    have hR := bayesBeliefs_of_consistent g228Form g228_finite g228_h0 g228Pay hc g228S1
      (by rw [g228_reach1, hp0, hp1]; norm_num) (g228_mem_S1.mpr (Or.inr rfl))
    rw [g228_bayes1, hp0, hp1] at hR
    norm_num at hR
    exact ⟨by linarith, hR⟩
  · rintro ⟨h01, h1⟩
    have h00 : μ 2 g228S2 [0, 0] = 0 := by linarith
    have h0 : μ 1 g228S1 [0] = 0 := by linarith
    have hT : Tendsto (g228Seq β) atTop (𝓝 β) := by
      refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun S => tendsto_pi_nhds.mpr
        fun a => ?_
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      · obtain rfl := g228_infoSet0 S
        obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        · simpa [g228Seq, hp0] using tendsto_seqEps
        · simpa [g228Seq, hp1] using tendsto_seqEps.const_sub 1
      · obtain rfl := g228_infoSet1 S
        obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        · simpa [g228Seq, hq0] using tendsto_seqEps
        · simpa [g228Seq, hq1] using tendsto_seqEps.const_sub 1
      · simp [g228Seq]
    refine ⟨g228Seq β, fun n => ?_, hT, fun j S h hh => ?_⟩
    · have e0 := seqEps_pos n
      have e1 := seqEps_le_half n
      refine ⟨fun j S => ⟨fun a => ?_, fun a ha => absurd (g228_actionsAt S a) ha, ?_⟩,
        fun j S a _ => ?_⟩
      · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
        · simp only [g228Seq, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          split_ifs <;> linarith
        · simp only [g228Seq, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          split_ifs <;> linarith
        · simp only [g228Seq, Fin.isValue, ↓reduceIte]
          exact (hA.1 2 S).1 a
      · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
        · simp [g228Seq, Fin.sum_univ_two]
        · simp [g228Seq, Fin.sum_univ_two]
        · simp only [g228Seq, Fin.isValue, ↓reduceIte]
          exact (hA.1 2 S).2.2
      · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
        · simp only [g228Seq, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          split_ifs <;> linarith
        · simp only [g228Seq, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          split_ifs <;> linarith
        · obtain rfl := g228_infoSet2 S
          simp only [g228Seq, Fin.isValue, ↓reduceIte]
          obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
          · linarith [g228_beh_sum (hA.1 2) g228S2]
          · linarith
    · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      · obtain rfl := g228_infoSet0 S
        rw [g228_S0_eq, Set.mem_singleton_iff] at hh
        subst hh
        simp only [bayesBeliefs_root g228Form g228_finite g228_h0 _ _ g228S0 g228_S0_eq,
          hA.2.root g228Form g228_finite g228S0 g228_S0_eq]
        exact tendsto_const_nhds
      · obtain rfl := g228_infoSet1 S
        have e : ∀ n a, bayesBeliefs g228Form g228_finite g228_h0 g228Pay (g228Seq β n) 1
            g228S1 [a] = g228Seq β n 0 g228S0 a := fun n a => by
          rw [g228_bayes1]
          simp [g228Seq]
        rcases g228_mem_S1.mp hh with rfl | rfl
        · simp only [e, h0]
          simpa [g228Seq] using tendsto_seqEps
        · simp only [e, h1]
          simpa [g228Seq] using tendsto_seqEps.const_sub 1
      · obtain rfl := g228_infoSet2 S
        have hD : ∀ n, seqEps n * seqEps n + seqEps n * (1 - seqEps n) +
            (1 - seqEps n) * seqEps n ≠ 0 := fun n => by
          have := seqEps_pos n
          have := seqEps_le_half n
          nlinarith
        have h2e : ∀ n, 2 - seqEps n ≠ 0 := fun n => by
          have := seqEps_le_half n
          linarith
        rcases g228_mem_S2.mp hh with rfl | rfl | rfl
        · have e : ∀ n, bayesBeliefs g228Form g228_finite g228_h0 g228Pay (g228Seq β n) 2
              g228S2 [0, 0] = seqEps n / (2 - seqEps n) := fun n => by
            rw [g228_bayes2]
            simp only [g228Seq, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_ne_zero]
            rw [div_eq_div_iff (hD n) (h2e n)]
            ring
          simp only [e, h00]
          have := tendsto_seqEps.div (tendsto_seqEps.const_sub 2)
            (by norm_num : (2 : ℝ) - 0 ≠ 0)
          rw [zero_div] at this
          exact this
        · have e : ∀ n, bayesBeliefs g228Form g228_finite g228_h0 g228Pay (g228Seq β n) 2
              g228S2 [0, 1] = (1 - seqEps n) / (2 - seqEps n) := fun n => by
            have := seqEps_pos n
            rw [g228_bayes2]
            simp only [g228Seq, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_ne_zero]
            rw [div_eq_div_iff (hD n) (h2e n)]
            ring
          simp only [e, h01]
          have := (tendsto_seqEps.const_sub 1).div (tendsto_seqEps.const_sub 2) (by norm_num)
          norm_num at this
          exact this
        · have e : ∀ n, bayesBeliefs g228Form g228_finite g228_h0 g228Pay (g228Seq β n) 2
              g228S2 [1, 0] = (1 - seqEps n) / (2 - seqEps n) := fun n => by
            have := seqEps_pos n
            rw [g228_bayes2]
            simp only [g228Seq, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_ne_zero]
            rw [div_eq_div_iff (hD n) (h2e n)]
            ring
          simp only [e, show μ 2 g228S2 [1, 0] = 1 / 2 by linarith]
          have := (tendsto_seqEps.const_sub 1).div (tendsto_seqEps.const_sub 2) (by norm_num)
          norm_num at this
          exact this

/-- In Figure 228.1 a consistent, sequentially rational assessment is a Nash equilibrium (each
player's information set is reached, or her choice does not matter; consistency gives Bayes'
rule where it is reached). -/
theorem g228_isBehavNE_of_seq {β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ}
    {μ : (j : Fin 3) → g228Form.InfoSet j → List (Fin 2) → ℝ}
    (hA : IsAssessment g228Form g228_finite β μ)
    (hSR : IsSeqRational g228Form g228_finite g228_h0 g228Pay β μ)
    (hc : IsConsistentAssessment g228Form g228_finite g228_h0 g228Pay β μ) :
    g228Form.IsBehavNE g228_finite g228_h0 g228Pay β := by
  rw [g228_isBehavNE_iff hA.1]
  have s0 := g228_beh_sum (hA.1 0) g228S0
  intro i a
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · have h := hSR 0 g228S0 _ (g228Pure_isBehavioral a)
    rw [condExpPayoff_root g228Form g228_finite g228_h0 _ _ _ g228S0 g228_S0_eq,
      condExpPayoff_root g228Form g228_finite g228_h0 _ _ _ g228S0 g228_S0_eq,
      hA.2.root g228Form g228_finite g228S0 g228_S0_eq, one_mul, one_mul] at h
    exact h
  · have hμ : ∀ b, μ 1 g228S1 [b] = β 0 g228S0 b := fun b => by
      have hb : [b] ∈ g228S1.1 := by
        obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
        · exact g228_mem_S1.mpr (Or.inl rfl)
        · exact g228_mem_S1.mpr (Or.inr rfl)
      rw [bayesBeliefs_of_consistent g228Form g228_finite g228_h0 g228Pay hc g228S1
        (by rw [g228_reach1, s0]; norm_num) hb, g228_bayes1, s0, div_one]
    have key : ∀ β'' : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ, β'' 0 = β 0 →
        β'' 2 = β 2 →
        condExpPayoff g228Form g228_finite g228_h0 g228Pay β'' μ g228S1 1 =
          g228Form.behavPayoff g228_finite g228_h0 g228Pay β'' 1 := by
      intro β'' e0 e2
      rw [g228_cond1, g228_behavPayoff, hμ, hμ, e0]
      simp only [g228X, e2]
      ring
    have h := hSR 1 g228S1 _ (g228Pure_isBehavioral a)
    rwa [key _ (g228_u10 _ _) (g228_u12 _ _), key β rfl rfl] at h
  · have n0 := (hA.1 0 g228S0).1
    have n1 := (hA.1 1 g228S1).1
    by_cases hD : infoReachProb g228Form g228_finite g228_h0 g228Pay β g228S2 = 0
    · rw [g228_reach2] at hD
      have z1 : β 0 g228S0 0 * β 1 g228S1 0 = 0 := by
        nlinarith [mul_nonneg (n0 0) (n1 0), mul_nonneg (n0 0) (n1 1), mul_nonneg (n0 1) (n1 0)]
      have z2 : β 0 g228S0 0 * β 1 g228S1 1 = 0 := by
        nlinarith [mul_nonneg (n0 0) (n1 0), mul_nonneg (n0 0) (n1 1), mul_nonneg (n0 1) (n1 0)]
      have z3 : β 0 g228S0 1 * β 1 g228S1 0 = 0 := by
        nlinarith [mul_nonneg (n0 0) (n1 0), mul_nonneg (n0 0) (n1 1), mul_nonneg (n0 1) (n1 0)]
      rw [g228_behavPayoff, g228_behavPayoff]
      simp only [g228_u20, g228_u21, z1, z2, z3, zero_mul, zero_add, le_refl]
    · have hDn : 0 ≤ infoReachProb g228Form g228_finite g228_h0 g228Pay β g228S2 := by
        rw [g228_reach2]
        nlinarith [mul_nonneg (n0 0) (n1 0), mul_nonneg (n0 0) (n1 1), mul_nonneg (n0 1) (n1 0)]
      have hDp := lt_of_le_of_ne hDn (Ne.symm hD)
      have hμ : ∀ b c, [b, c] ∈ g228S2.1 → μ 2 g228S2 [b, c] =
          β 0 g228S0 b * β 1 g228S1 c /
            infoReachProb g228Form g228_finite g228_h0 g228Pay β g228S2 := fun b c hb => by
        rw [bayesBeliefs_of_consistent g228Form g228_finite g228_h0 g228Pay hc g228S2 hD hb,
          bayesBeliefs_eq_div, (g228_bo β).2.1]
      have m1 := hμ 0 0 (g228_mem_S2.mpr (Or.inl rfl))
      have m2 := hμ 0 1 (g228_mem_S2.mpr (Or.inr (Or.inl rfl)))
      have m3 := hμ 1 0 (g228_mem_S2.mpr (Or.inr (Or.inr rfl)))
      have key : ∀ β'' : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ, β'' 0 = β 0 →
          β'' 1 = β 1 →
          g228Form.behavPayoff g228_finite g228_h0 g228Pay β'' 2 =
            infoReachProb g228Form g228_finite g228_h0 g228Pay β g228S2 *
              condExpPayoff g228Form g228_finite g228_h0 g228Pay β'' μ g228S2 2 +
                β 0 g228S0 1 * β 1 g228S1 1 * g228W [1, 1] 2 := by
        intro β'' e0 e1
        rw [g228_cond2, g228_behavPayoff, m1, m2, m3, e0, e1]
        field_simp
      have h := mul_le_mul_of_nonneg_left (hSR 2 g228S2 _ (g228Pure_isBehavioral a)) hDn
      rw [key _ (g228_u20 _ _) (g228_u21 _ _), key β rfl rfl]
      linarith

/-- The equilibrium belief system of Example 228.2: `μ(I₂)(R) = 1`, `μ(I₃) = (0, 1/2, 1/2)` on
`((L, L), (L, R), (R, L))`. -/
noncomputable def g228Bel : (j : Fin 3) → g228Form.InfoSet j → List (Fin 2) → ℝ :=
  fun j _ h => if j = 0 then 1 else if j = 1 then (if h = [1] then 1 else 0)
    else (if h = [0, 0] then 0 else 1 / 2)

/-- **Example 228.2** (O&R, pp. 228-229), the sequential equilibria of Figure 228.1: an
assessment is a sequential equilibrium iff `β₁(R) = β₂(R) = 1`, `β₃(R) ∈ [1/3, 2/3]`,
`μ(I₂)(R) = 1` and `μ(I₃) = (0, 1/2, 1/2)` on `((L, L), (L, R), (R, L))`. -/
theorem example_228_2_seqEquilibrium {β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ}
    {μ : (j : Fin 3) → g228Form.InfoSet j → List (Fin 2) → ℝ}
    (hA : IsAssessment g228Form g228_finite β μ) :
    IsSeqEquilibrium g228Form g228_finite g228_h0 g228Pay β μ ↔
      β 0 g228S0 1 = 1 ∧ β 1 g228S1 1 = 1 ∧ 1 / 3 ≤ β 2 g228S2 1 ∧ β 2 g228S2 1 ≤ 2 / 3 ∧
        μ 1 g228S1 [1] = 1 ∧ μ 2 g228S2 [0, 1] = 1 / 2 ∧ μ 2 g228S2 [1, 0] = 1 / 2 := by
  constructor
  · rintro ⟨-, hSR, hc⟩
    have hNE := g228_isBehavNE_of_seq hA hSR hc
    have hγ := example_228_2_seqRational hA hNE hSR
    obtain ⟨h01, h1⟩ := (example_228_2_consistent hA hNE hγ).mp hc
    exact ⟨((example_228_2 hA.1).mp hNE).1, ((example_228_2 hA.1).mp hNE).2.1,
      ((example_228_2 hA.1).mp hNE).2.2.1, ((example_228_2 hA.1).mp hNE).2.2.2, h1, h01,
      by rw [← hγ, h01]⟩
  · rintro ⟨hp1, hq1, hr1, hr2, h1, h01, h10⟩
    have hNE := (example_228_2 hA.1).mpr ⟨hp1, hq1, hr1, hr2⟩
    have hsum2 : μ 2 g228S2 [0, 0] + μ 2 g228S2 [0, 1] + μ 2 g228S2 [1, 0] = 1 := by
      have := (hA.2 2 g228S2).2
      rwa [g228_infoFinset2, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        ← add_assoc] at this
    have hsum1 : μ 1 g228S1 [0] + μ 1 g228S1 [1] = 1 := by
      have := (hA.2 1 g228S1).2
      rwa [g228_infoFinset1, Finset.sum_pair (by decide)] at this
    have h00 : μ 2 g228S2 [0, 0] = 0 := by linarith
    have h0 : μ 1 g228S1 [0] = 0 := by linarith
    have hq0 : β 1 g228S1 0 = 0 := by linarith [g228_beh_sum (hA.1 1) g228S1]
    have hr0 : β 2 g228S2 0 = 1 - β 2 g228S2 1 := by linarith [g228_beh_sum (hA.1 2) g228S2]
    refine ⟨hA, fun i S β' hβ' => ?_,
      (example_228_2_consistent hA hNE (by rw [h01, h10])).mpr ⟨h01, h1⟩⟩
    have hs := g228_beh_sum hβ' S
    have hn := (hβ' S).1
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · obtain rfl := g228_infoSet0 S
      rw [condExpPayoff_root g228Form g228_finite g228_h0 _ _ _ g228S0 g228_S0_eq,
        condExpPayoff_root g228Form g228_finite g228_h0 _ _ _ g228S0 g228_S0_eq]
      exact mul_le_mul_of_nonneg_left (hNE.2 0 β' hβ')
        ((hA.2 0 g228S0).1 [] (by rw [g228_S0_eq]; rfl))
    · obtain rfl := g228_infoSet1 S
      rw [g228_cond1, g228_cond1, h0, h1]
      simp only [g228X, update_self, g228_u12, g228W, hq1, hq0, hr0]
      norm_num
      nlinarith [hn 0, hn 1]
    · obtain rfl := g228_infoSet2 S
      rw [g228_cond2, g228_cond2, h00, h01, h10]
      simp only [g228X, update_self, g228W, hr0]
      norm_num
      linarith

/-- **Example 228.2** (O&R, p. 229). A belief of player 3 with `μ(I₃)(L, L) = 0` and positive
probabilities on `(L, R)` and `(R, L)`, in particular `(0, 1/2, 1/2)`, is not structurally
consistent: a profile that gives `(L, L)` probability zero gives `(L, R)` or `(R, L)`
probability zero. -/
theorem example_228_2_not_structurallyConsistent
    {μ : (j : Fin 3) → g228Form.InfoSet j → List (Fin 2) → ℝ} (h00 : μ 2 g228S2 [0, 0] = 0)
    (h01 : 0 < μ 2 g228S2 [0, 1]) (h10 : 0 < μ 2 g228S2 [1, 0]) :
    ¬ IsStructurallyConsistent g228Form g228_finite g228_h0 g228Pay μ := by
  intro hSC
  obtain ⟨β, -, hpos, hμ⟩ := hSC 2 g228S2
  have e1 := hμ [0, 0] (g228_mem_S2.mpr (Or.inl rfl))
  have e2 := hμ [0, 1] (g228_mem_S2.mpr (Or.inr (Or.inl rfl)))
  have e3 := hμ [1, 0] (g228_mem_S2.mpr (Or.inr (Or.inr rfl)))
  rw [bayesBeliefs_eq_div, (g228_bo β).2.1] at e1 e2 e3
  rw [h00, eq_comm, div_eq_zero_iff] at e1
  rcases e1 with e1 | e1
  · rcases mul_eq_zero.mp e1 with e | e
    · rw [e, zero_mul, zero_div] at e2
      linarith
    · rw [e, mul_zero, zero_div] at e3
      linarith
  · linarith

/-- **Claim** (O&R, §12.2, p. 228), second half (by Example 228.2). Some games have sequential
equilibria (hence consistent assessments) whose belief system is not structurally consistent:
in Figure 228.1, `β₁ = β₂ = R`, `β₃(R) = 1/2` with `μ(I₂)(R) = 1`, `μ(I₃) = (0, 1/2, 1/2)`. The
first half ("in many games" consistency implies structural consistency) is verbal. -/
theorem claim_12_2_s :
    ∃ (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ)
      (μ : (j : Fin 3) → g228Form.InfoSet j → List (Fin 2) → ℝ),
      IsSeqEquilibrium g228Form g228_finite g228_h0 g228Pay β μ ∧
        ¬ IsStructurallyConsistent g228Form g228_finite g228_h0 g228Pay μ := by
  let β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ :=
    fun j _ a => if j = 2 then 1 / 2 else (if a = 0 then 0 else 1)
  have hβ : ∀ j, g228Form.IsBehavioral j (β j) := fun j S =>
    ⟨fun a => by simp only [β]; split_ifs <;> norm_num,
      fun a ha => absurd (g228_actionsAt S a) ha,
      by simp only [β, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte]
         split_ifs <;> norm_num⟩
  have hμ : IsBeliefs g228Form g228_finite g228Bel := by
    intro j S
    refine ⟨fun h _ => by unfold g228Bel; split_ifs <;> norm_num, ?_⟩
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · obtain rfl := g228_infoSet0 S
      rw [g228_infoFinset0, Finset.sum_singleton]
      simp [g228Bel]
    · obtain rfl := g228_infoSet1 S
      rw [g228_infoFinset1, Finset.sum_pair (by decide)]
      simp [g228Bel]
    · obtain rfl := g228_infoSet2 S
      rw [g228_infoFinset2, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      norm_num [g228Bel]
  refine ⟨β, g228Bel, (example_228_2_seqEquilibrium ⟨hβ, hμ⟩).mpr ?_,
    example_228_2_not_structurallyConsistent (by simp [g228Bel]) (by norm_num [g228Bel])
      (by norm_num [g228Bel])⟩
  norm_num [β, g228Bel]

end OR.SequentialEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercise 229.1 (O&R §12.2, p. 229)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.2, p. 229.

The game of Figure 229.1 (`g229Form`): chance chooses `a` or `b` (probability `1/2` each). After
`a`, player 1 chooses `s` (ending the game) or `c`, then player 2 chooses `ℓ`, `r` (ending the
game) or `d`, then player 3 chooses `s` or `e`. After `b` the order is 3, 2, 1. Player 1's
information set is `{(a), (b, e, d)}`, player 2's `{(a, c), (b, e)}`, player 3's
`{(a, c, d), (b)}`: the information sets are not ordered.

* **Exercise 229.1 (a)**: `exercise_229_1_a` (a pure profile with a belief system is a sequential
  equilibrium iff the profile is `(s, d, s)`, `(c, ℓ, e)` or `(c, r, e)` and
  `μ₁(a) = 1`, `μ₂(a, c) = 1/2`, `μ₃(b) = 1`), `exercise_229_1_a_three` (exactly three pure
  profiles are parts of sequential equilibria; in `(s, d, s)` players 1 and 3 both choose `s`).
* **Exercise 229.1 (b)** ("discuss the reasonableness") is verbal.

## Departures

* The text writes `S`, the figure `s`. Actions are encoded in `Fin 3`: `s = 0`, `c = e = 1` for
  players 1 and 3 (who never take `2`), `ℓ = 0`, `r = 1`, `d = 2` for player 2; chance `a = 0`,
  `b = 1`.
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation Function Filter Topology

/-! ### Figure 229.1 -/

/-- The histories of Figure 229.1. -/
def g229Hist : List (List (Fin 3)) :=
  [[], [0], [1], [0, 0], [0, 1], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 2, 0], [0, 1, 2, 1],
    [1, 0], [1, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 1, 2, 0], [1, 1, 2, 1]]

/-- Chance moves at the start; then players 1, 2, 3 after `a` and 3, 2, 1 after `b`. -/
def g229Player : List (Fin 3) → Option (Fin 3)
  | [] => none
  | [0] => some 0
  | [0, 1] => some 1
  | [0, 1, 2] => some 2
  | [1] => some 2
  | [1, 1] => some 1
  | [1, 1, 2] => some 0
  | _ => some 0

/-- The histories, player function and chance move (`a`, `b` equally likely) of
Figure 229.1. -/
noncomputable abbrev g229Base : ChanceGameForm (Fin 3) (Fin 3) where
  form := ExtensiveGameForm.ofList g229Hist (by decide) (by decide) g229Player
  chance _ _ := PMF.uniformOfFinset {0, 1} (Finset.insert_nonempty 0 {1})
  chance_mem h hc a ha := by
    obtain ⟨⟨⟨y, hy, rfl⟩, -⟩, hp⟩ := hc
    have ha' : a ∈ ({0, 1} : Finset (Fin 3)) := by
      by_contra hn
      exact ha (PMF.uniformOfFinset_apply_of_notMem _ hn)
    have key : ∀ a ∈ ({0, 1} : Finset (Fin 3)), ∀ h ∈ g229Hist, g229Player h = none →
        h ++ [a] ∈ g229Hist := by decide
    exact ExtensiveGameForm.mem_ofList.mpr (key a ha' _ hy hp)

/-- The information sets of Figure 229.1. -/
def g229Info : List (Fin 3) → List (List (Fin 3))
  | [0] => [[0], [1, 1, 2]]
  | [1, 1, 2] => [[0], [1, 1, 2]]
  | [0, 1] => [[0, 1], [1, 1]]
  | [1, 1] => [[0, 1], [1, 1]]
  | [0, 1, 2] => [[0, 1, 2], [1]]
  | [1] => [[0, 1, 2], [1]]
  | _ => []

/-- **Figure 229.1** (O&R, p. 229): the game of Exercise 229.1. -/
noncomputable abbrev g229Form : ImperfectGameForm (Fin 3) (Fin 3) :=
  ofLists g229Base g229Hist g229Player (fun _ => Iff.rfl) (fun _ => rfl) g229Info (by decide)

/-- The payoffs of Figure 229.1. -/
def g229W : List (Fin 3) → Fin 3 → ℝ
  | [0, 0] => ![2, 3, 2]
  | [0, 1, 0] => ![3, 1, 2]
  | [0, 1, 1] => ![3, 3, 2]
  | [0, 1, 2, 0] => ![2, 2, 2]
  | [0, 1, 2, 1] => ![0, 0, 2]
  | [1, 0] => ![2, 3, 2]
  | [1, 1, 0] => ![2, 3, 3]
  | [1, 1, 1] => ![2, 1, 3]
  | [1, 1, 2, 0] => ![2, 2, 2]
  | [1, 1, 2, 1] => ![2, 0, 0]
  | _ => fun _ => 0

/-- The payoff functions of Figure 229.1. -/
def g229Pay : Fin 3 → g229Form.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => g229W l i) (fun _ => 0) z.1

theorem g229_mem_H {h : List (Fin 3)} : h ∈ g229Form.base.form.H ↔ h ∈ g229Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem g229_finite : g229Form.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite g229Hist (by decide) (by decide) _)

theorem g229_chance : g229Form.base.IsChanceHistory [] :=
  ⟨⟨g229_mem_H.mpr (by decide), 0, g229_mem_H.mpr (by decide)⟩, rfl⟩

theorem g229_h0 : g229Form.base.form.IsNonterminal [] := g229_chance.1

theorem g229_chance_half {a : Fin 3} (ha : a ≠ 2) :
    (g229Form.base.chance [] g229_chance a).toReal = 1 / 2 := by
  have hm : a ∈ ({0, 1} : Finset (Fin 3)) := by
    revert a
    decide
  change (PMF.uniformOfFinset {0, 1} (Finset.insert_nonempty 0 {1}) a).toReal = 1 / 2
  rw [PMF.uniformOfFinset_apply_of_mem _ hm]
  simp

theorem g229_movesAt_iff {i : Fin 3} {h : List (Fin 3)} :
    MovesAt g229Form.base i h ↔
      ((h = [0] ∨ h = [1, 1, 2]) ∧ i = 0) ∨ ((h = [0, 1] ∨ h = [1, 1]) ∧ i = 1) ∨
        ((h = [0, 1, 2] ∨ h = [1]) ∧ i = 2) := by
  rw [movesAt_iff_list (L := g229Hist) (P := g229Player) (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) <;> decide

theorem g229_hmA1 : MovesAt g229Form.base 0 [0] :=
  g229_movesAt_iff.mpr (Or.inl ⟨Or.inl rfl, rfl⟩)

theorem g229_hmB1 : MovesAt g229Form.base 0 [1, 1, 2] :=
  g229_movesAt_iff.mpr (Or.inl ⟨Or.inr rfl, rfl⟩)

theorem g229_hmA2 : MovesAt g229Form.base 1 [0, 1] :=
  g229_movesAt_iff.mpr (Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩))

theorem g229_hmB2 : MovesAt g229Form.base 1 [1, 1] :=
  g229_movesAt_iff.mpr (Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩))

theorem g229_hmA3 : MovesAt g229Form.base 2 [0, 1, 2] :=
  g229_movesAt_iff.mpr (Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩))

theorem g229_hmB3 : MovesAt g229Form.base 2 [1] :=
  g229_movesAt_iff.mpr (Or.inr (Or.inr ⟨Or.inr rfl, rfl⟩))

/-- Player 1's information set `{(a), (b, e, d)}`. -/
noncomputable abbrev g229I1 : g229Form.InfoSet 0 := g229Form.infoOf g229_hmA1

/-- Player 2's information set `{(a, c), (b, e)}`. -/
noncomputable abbrev g229I2 : g229Form.InfoSet 1 := g229Form.infoOf g229_hmA2

/-- Player 3's information set `{(a, c, d), (b)}`. -/
noncomputable abbrev g229I3 : g229Form.InfoSet 2 := g229Form.infoOf g229_hmA3

theorem g229_infoOfB1 : g229Form.infoOf g229_hmB1 = g229I1 := Subtype.ext rfl

theorem g229_infoOfB2 : g229Form.infoOf g229_hmB2 = g229I2 := Subtype.ext rfl

theorem g229_infoOfB3 : g229Form.infoOf g229_hmB3 = g229I3 := Subtype.ext rfl

theorem g229_infoSet0 (S : g229Form.InfoSet 0) : S = g229I1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases g229_movesAt_iff.mp hm with ⟨rfl | rfl, -⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
  · rfl
  · exact Subtype.ext rfl
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

theorem g229_infoSet1 (S : g229Form.InfoSet 1) : S = g229I2 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases g229_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨rfl | rfl, -⟩ | ⟨-, h1⟩
  · exact absurd h1 (by decide)
  · rfl
  · exact Subtype.ext rfl
  · exact absurd h1 (by decide)

theorem g229_infoSet2 (S : g229Form.InfoSet 2) : S = g229I3 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases g229_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨rfl | rfl, -⟩
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · rfl
  · exact Subtype.ext rfl

theorem g229_mem_I1 {h : List (Fin 3)} : h ∈ g229I1.1 ↔ h = [0] ∨ h = [1, 1, 2] := by
  change h ∈ g229Info [0] ↔ _
  simp [g229Info]

theorem g229_mem_I2 {h : List (Fin 3)} : h ∈ g229I2.1 ↔ h = [0, 1] ∨ h = [1, 1] := by
  change h ∈ g229Info [0, 1] ↔ _
  simp [g229Info]

theorem g229_mem_I3 {h : List (Fin 3)} : h ∈ g229I3.1 ↔ h = [0, 1, 2] ∨ h = [1] := by
  change h ∈ g229Info [0, 1, 2] ↔ _
  simp [g229Info]

theorem g229_infoFinset1 : infoFinset g229Form g229_finite g229I1.1 = {[0], [1, 1, 2]} := by
  ext h
  rw [mem_infoFinset, g229_mem_I1]
  simp

theorem g229_infoFinset2 : infoFinset g229Form g229_finite g229I2.1 = {[0, 1], [1, 1]} := by
  ext h
  rw [mem_infoFinset, g229_mem_I2]
  simp

theorem g229_infoFinset3 : infoFinset g229Form g229_finite g229I3.1 = {[0, 1, 2], [1]} := by
  ext h
  rw [mem_infoFinset, g229_mem_I3]
  simp

theorem g229_terminal_iff {z : List (Fin 3)} :
    g229Form.base.form.IsFiniteTerminal z ↔
      z = [0, 0] ∨ z = [0, 1, 0] ∨ z = [0, 1, 1] ∨ z = [0, 1, 2, 0] ∨ z = [0, 1, 2, 1] ∨
        z = [1, 0] ∨ z = [1, 1, 0] ∨ z = [1, 1, 1] ∨ z = [1, 1, 2, 0] ∨ z = [1, 1, 2, 1] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [g229_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ g229Hist, (∀ a : Fin 3, z ++ [a] ∉ g229Hist) →
        z = [0, 0] ∨ z = [0, 1, 0] ∨ z = [0, 1, 1] ∨ z = [0, 1, 2, 0] ∨ z = [0, 1, 2, 1] ∨
          z = [1, 0] ∨ z = [1, 1, 0] ∨ z = [1, 1, 1] ∨ z = [1, 1, 2, 0] ∨
            z = [1, 1, 2, 1] := by decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

theorem g229_termSet : g229Form.termSet g229_finite =
    {[0, 0], [0, 1, 0], [0, 1, 1], [0, 1, 2, 0], [0, 1, 2, 1], [1, 0], [1, 1, 0], [1, 1, 1],
      [1, 1, 2, 0], [1, 1, 2, 1]} := by
  ext z
  rw [ImperfectGameForm.mem_termSet, g229_terminal_iff]
  simp

/-- Players 1 and 3 choose from `{0, 1}`, player 2 from `{0, 1, 2}`. -/
theorem g229_actionsAt {j : Fin 3} (S : g229Form.InfoSet j) (a : Fin 3) :
    a ∈ g229Form.actionsAt S.1 ↔ j = 1 ∨ a ≠ 2 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rw [g229Form.actionsAt_info hm, ExtensiveGameForm.mem_actionSet, g229_mem_H]
  rcases g229_movesAt_iff.mp hm with ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ <;>
    · revert a
      decide

/-- The payoffs at the ten terminal histories. -/
theorem g229_lifts (i : Fin 3) {z : List (Fin 3)} (hz : z ∈ g229Form.termSet g229_finite) :
    g229Form.base.liftPayoff (g229Pay i) z = g229W z i := by
  have hz' := (g229Form.mem_termSet g229_finite).mp hz
  simp only [ChanceGameForm.liftPayoff, hz', ↓reduceDIte, g229Pay, Sum.elim_inl]

/-- A behavioral strategy of player 1 or 3: `β(2) = 0` and `β(0) + β(1) = 1`. -/
theorem g229_beh_two {j : Fin 3} (hj : j ≠ 1) {β : g229Form.InfoSet j → Fin 3 → ℝ}
    (hβ : g229Form.IsBehavioral j β) (S : g229Form.InfoSet j) :
    β S 2 = 0 ∧ β S 0 + β S 1 = 1 := by
  have h2 : β S 2 = 0 := (hβ S).2.1 2 fun h => by
    rcases (g229_actionsAt S 2).mp h with h | h
    · exact hj h
    · exact h rfl
  refine ⟨h2, ?_⟩
  have h := (hβ S).2.2
  rw [Fin.sum_univ_three, h2, add_zero] at h
  exact h

/-- A behavioral strategy of player 2 sums to one over `ℓ, r, d`. -/
theorem g229_beh_three {β : g229Form.InfoSet 1 → Fin 3 → ℝ}
    (hβ : g229Form.IsBehavioral 1 β) (S : g229Form.InfoSet 1) : β S 0 + β S 1 + β S 2 = 1 := by
  have h := (hβ S).2.2
  rwa [Fin.sum_univ_three] at h

/-- The outcome of a behavioral profile at the histories of the information sets
(`x = β₁`, `y = β₂`, `z = β₃`): `O(a) = O(b) = 1/2`, `O(a, c) = x(c)/2`, `O(b, e) = z(e)/2`,
`O(a, c, d) = x(c) y(d)/2`, `O(b, e, d) = z(e) y(d)/2`. -/
theorem g229_bo (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ) :
    g229Form.behavOutcome g229_finite g229_h0 g229Pay β [0] = 1 / 2 ∧
    g229Form.behavOutcome g229_finite g229_h0 g229Pay β [1] = 1 / 2 ∧
    g229Form.behavOutcome g229_finite g229_h0 g229Pay β [0, 1] = 1 / 2 * β 0 g229I1 1 ∧
    g229Form.behavOutcome g229_finite g229_h0 g229Pay β [1, 1] = 1 / 2 * β 2 g229I3 1 ∧
    g229Form.behavOutcome g229_finite g229_h0 g229Pay β [0, 1, 2] =
      1 / 2 * β 0 g229I1 1 * β 1 g229I2 2 ∧
    g229Form.behavOutcome g229_finite g229_h0 g229Pay β [1, 1, 2] =
      1 / 2 * β 2 g229I3 1 * β 1 g229I2 2 := by
  have c : ∀ a : Fin 3, a ≠ 2 →
      g229Form.behavOutcome g229_finite g229_h0 g229Pay β [a] = 1 / 2 := fun a ha => by
    have := g229Form.behavOutcome_append_chance g229_finite g229_h0 g229Pay β g229_chance a
    rw [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul, g229_chance_half ha]
      at this
    exact this
  have e1 := g229Form.behavOutcome_append_movesAt g229_finite g229_h0 g229Pay β g229_hmA1 1
  have e2 := g229Form.behavOutcome_append_movesAt g229_finite g229_h0 g229Pay β g229_hmB3 1
  have e3 := g229Form.behavOutcome_append_movesAt g229_finite g229_h0 g229Pay β g229_hmA2 2
  have e4 := g229Form.behavOutcome_append_movesAt g229_finite g229_h0 g229Pay β g229_hmB2 2
  simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt, g229_infoOfB3,
    g229_infoOfB2] at e1 e2 e3 e4
  have c0 := c 0 (by decide)
  have c1 := c 1 (by decide)
  refine ⟨c0, c1, by rw [e1, c0], by rw [e2, c1], by rw [e3, e1, c0], by rw [e4, e2, c1]⟩

theorem g229_reach1 (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ) :
    infoReachProb g229Form g229_finite g229_h0 g229Pay β g229I1 =
      1 / 2 + 1 / 2 * β 2 g229I3 1 * β 1 g229I2 2 := by
  obtain ⟨b0, -, -, -, -, b5⟩ := g229_bo β
  unfold infoReachProb
  rw [g229_infoFinset1, Finset.sum_pair (by decide), b0, b5]

theorem g229_reach2 (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ) :
    infoReachProb g229Form g229_finite g229_h0 g229Pay β g229I2 =
      1 / 2 * β 0 g229I1 1 + 1 / 2 * β 2 g229I3 1 := by
  obtain ⟨-, -, b2, b3, -, -⟩ := g229_bo β
  unfold infoReachProb
  rw [g229_infoFinset2, Finset.sum_pair (by decide), b2, b3]

theorem g229_reach3 (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ) :
    infoReachProb g229Form g229_finite g229_h0 g229Pay β g229I3 =
      1 / 2 * β 0 g229I1 1 * β 1 g229I2 2 + 1 / 2 := by
  obtain ⟨-, b1, -, -, b4, -⟩ := g229_bo β
  unfold infoReachProb
  rw [g229_infoFinset3, Finset.sum_pair (by decide), b4, b1]

/-- One step of a path probability inside Figure 229.1. -/
theorem g229_pp (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ) {h p : List (Fin 3)}
    (hp : h <+: p) {j : Fin 3} (hm : MovesAt g229Form.base j p) (S : g229Form.InfoSet j)
    (he : g229Form.infoOf hm = S) (a : Fin 3) :
    pathProb g229Form g229_finite g229_h0 g229Pay β h (p ++ [a]) =
      pathProb g229Form g229_finite g229_h0 g229Pay β h p * β j S a := by
  rw [pathProb_append_movesAt g229Form g229_finite g229_h0 g229Pay β hp hm a]
  simp only [ImperfectGameForm.behavAt, he]

/-- Conditional expected payoffs as sums of the payoff table. -/
theorem g229_condExp (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ)
    (μ : (j : Fin 3) → g229Form.InfoSet j → List (Fin 3) → ℝ) {k : Fin 3}
    (S : g229Form.InfoSet k) (i : Fin 3) :
    condExpPayoff g229Form g229_finite g229_h0 g229Pay β μ S i =
      ∑ z ∈ g229Form.termSet g229_finite,
        condOutcome g229Form g229_finite g229_h0 g229Pay β μ S z * g229W z i := by
  unfold condExpPayoff
  exact Finset.sum_congr rfl fun z hz => by rw [g229_lifts i hz]

/-- Player `i`'s expected payoff after `(a, c)`. -/
noncomputable def g229Ka (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  β 1 g229I2 0 * g229W [0, 1, 0] i + β 1 g229I2 1 * g229W [0, 1, 1] i +
    β 1 g229I2 2 * (β 2 g229I3 0 * g229W [0, 1, 2, 0] i + β 2 g229I3 1 * g229W [0, 1, 2, 1] i)

/-- Player `i`'s expected payoff after `(b, e)`. -/
noncomputable def g229Kb (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  β 1 g229I2 0 * g229W [1, 1, 0] i + β 1 g229I2 1 * g229W [1, 1, 1] i +
    β 1 g229I2 2 * (β 0 g229I1 0 * g229W [1, 1, 2, 0] i + β 0 g229I1 1 * g229W [1, 1, 2, 1] i)

/-- The expected payoff conditional on player 1's information set `{(a), (b, e, d)}`. -/
theorem g229_cond1 (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ)
    (μ : (j : Fin 3) → g229Form.InfoSet j → List (Fin 3) → ℝ) (i : Fin 3) :
    condExpPayoff g229Form g229_finite g229_h0 g229Pay β μ g229I1 i =
      μ 0 g229I1 [0] * (β 0 g229I1 0 * g229W [0, 0] i + β 0 g229I1 1 * g229Ka β i) +
        μ 0 g229I1 [1, 1, 2] *
          (β 0 g229I1 0 * g229W [1, 1, 2, 0] i + β 0 g229I1 1 * g229W [1, 1, 2, 1] i) := by
  have a1 := fun a => g229_pp β (List.prefix_refl [0]) g229_hmA1 _ rfl a
  have a2 := fun b => g229_pp β (h := [0]) (by decide) g229_hmA2 _ rfl b
  have a3 := fun c => g229_pp β (h := [0]) (by decide) g229_hmA3 _ rfl c
  have b1 := fun c => g229_pp β (List.prefix_refl [1, 1, 2]) g229_hmB1 _ g229_infoOfB1 c
  simp only [List.cons_append, List.nil_append, pathProb_self, one_mul] at a1 a2 a3 b1
  have hc : ∀ z, condOutcome g229Form g229_finite g229_h0 g229Pay β μ g229I1 z =
      (if [0] <+: z then μ 0 g229I1 [0] *
          pathProb g229Form g229_finite g229_h0 g229Pay β [0] z else 0) +
        (if [1, 1, 2] <+: z then μ 0 g229I1 [1, 1, 2] *
          pathProb g229Form g229_finite g229_h0 g229Pay β [1, 1, 2] z else 0) := by
    intro z
    unfold condOutcome
    rw [g229_infoFinset1, Finset.sum_pair (by decide)]
  rw [g229_condExp, g229_termSet]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [hc]
  simp only [List.cons_prefix_cons, List.nil_prefix, and_true, Fin.isValue, Fin.reduceEq,
    and_false, ↓reduceIte, List.prefix_nil, zero_add, add_zero, a1, a2, a3, b1,
    reduceCtorEq, zero_mul]
  unfold g229Ka
  ring

/-- The expected payoff conditional on player 2's information set `{(a, c), (b, e)}`. -/
theorem g229_cond2 (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ)
    (μ : (j : Fin 3) → g229Form.InfoSet j → List (Fin 3) → ℝ) (i : Fin 3) :
    condExpPayoff g229Form g229_finite g229_h0 g229Pay β μ g229I2 i =
      μ 1 g229I2 [0, 1] * g229Ka β i + μ 1 g229I2 [1, 1] * g229Kb β i := by
  have a1 := fun b => g229_pp β (List.prefix_refl [0, 1]) g229_hmA2 _ rfl b
  have a2 := fun c => g229_pp β (h := [0, 1]) (by decide) g229_hmA3 _ rfl c
  have b1 := fun b => g229_pp β (List.prefix_refl [1, 1]) g229_hmB2 _ g229_infoOfB2 b
  have b2 := fun c => g229_pp β (h := [1, 1]) (by decide) g229_hmB1 _ g229_infoOfB1 c
  simp only [List.cons_append, List.nil_append, pathProb_self, one_mul] at a1 a2 b1 b2
  have hc : ∀ z, condOutcome g229Form g229_finite g229_h0 g229Pay β μ g229I2 z =
      (if [0, 1] <+: z then μ 1 g229I2 [0, 1] *
          pathProb g229Form g229_finite g229_h0 g229Pay β [0, 1] z else 0) +
        (if [1, 1] <+: z then μ 1 g229I2 [1, 1] *
          pathProb g229Form g229_finite g229_h0 g229Pay β [1, 1] z else 0) := by
    intro z
    unfold condOutcome
    rw [g229_infoFinset2, Finset.sum_pair (by decide)]
  rw [g229_condExp, g229_termSet]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [hc]
  simp only [List.cons_prefix_cons, List.nil_prefix, and_true, Fin.isValue, Fin.reduceEq,
    and_false, ↓reduceIte, List.prefix_nil, zero_add, add_zero, a1, a2, b1, b2, zero_mul]
  unfold g229Ka g229Kb
  ring

/-- The expected payoff conditional on player 3's information set `{(a, c, d), (b)}`. -/
theorem g229_cond3 (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ)
    (μ : (j : Fin 3) → g229Form.InfoSet j → List (Fin 3) → ℝ) (i : Fin 3) :
    condExpPayoff g229Form g229_finite g229_h0 g229Pay β μ g229I3 i =
      μ 2 g229I3 [0, 1, 2] *
          (β 2 g229I3 0 * g229W [0, 1, 2, 0] i + β 2 g229I3 1 * g229W [0, 1, 2, 1] i) +
        μ 2 g229I3 [1] * (β 2 g229I3 0 * g229W [1, 0] i + β 2 g229I3 1 * g229Kb β i) := by
  have a1 := fun c => g229_pp β (List.prefix_refl [0, 1, 2]) g229_hmA3 _ rfl c
  have b1 := fun a => g229_pp β (List.prefix_refl [1]) g229_hmB3 _ g229_infoOfB3 a
  have b2 := fun b => g229_pp β (h := [1]) (by decide) g229_hmB2 _ g229_infoOfB2 b
  have b3 := fun c => g229_pp β (h := [1]) (by decide) g229_hmB1 _ g229_infoOfB1 c
  simp only [List.cons_append, List.nil_append, pathProb_self, one_mul] at a1 b1 b2 b3
  have hc : ∀ z, condOutcome g229Form g229_finite g229_h0 g229Pay β μ g229I3 z =
      (if [0, 1, 2] <+: z then μ 2 g229I3 [0, 1, 2] *
          pathProb g229Form g229_finite g229_h0 g229Pay β [0, 1, 2] z else 0) +
        (if [1] <+: z then μ 2 g229I3 [1] *
          pathProb g229Form g229_finite g229_h0 g229Pay β [1] z else 0) := by
    intro z
    unfold condOutcome
    rw [g229_infoFinset3, Finset.sum_pair (by decide)]
  rw [g229_condExp, g229_termSet]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [hc]
  simp only [List.cons_prefix_cons, List.nil_prefix, and_true, Fin.isValue, Fin.reduceEq,
    and_false, ↓reduceIte, List.prefix_nil, zero_add, add_zero, a1, b1, b2, b3,
    reduceCtorEq, zero_mul]
  unfold g229Kb
  ring

/-! ### Pure profiles and deviations -/

/-- The pure behavioral strategy taking the action `a`. -/
def g229Dev {j : Fin 3} (a : Fin 3) : g229Form.InfoSet j → Fin 3 → ℝ :=
  fun _ b => if b = a then 1 else 0

theorem g229Dev_isBehavioral {j : Fin 3} {a : Fin 3} (ha : j = 1 ∨ a ≠ 2) :
    g229Form.IsBehavioral j (g229Dev a) := by
  intro S
  refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
  · unfold g229Dev
    split_ifs <;> norm_num
  · have hb' := mt (g229_actionsAt S b).mpr hb
    push Not at hb'
    obtain ⟨hj, rfl⟩ := hb'
    have : (2 : Fin 3) ≠ a := by
      rcases ha with h | h
      · exact absurd h hj
      · exact Ne.symm h
    simp [g229Dev, this]
  · simp [g229Dev]

/-- The pure profile in which player `j` takes the action `x j`. -/
def g229Pure (x : Fin 3 → Fin 3) : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ :=
  fun j => g229Dev (x j)

theorem g229Pure_isBehavioral {x : Fin 3 → Fin 3} (hx0 : x 0 ≠ 2) (hx2 : x 2 ≠ 2) (j : Fin 3) :
    g229Form.IsBehavioral j (g229Pure x j) := by
  refine g229Dev_isBehavioral ?_
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  · exact Or.inr hx0
  · exact Or.inl rfl
  · exact Or.inr hx2

theorem g229_u01 (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ)
    (β' : g229Form.InfoSet 0 → Fin 3 → ℝ) : update β 0 β' 1 = β 1 :=
  update_of_ne (by decide) _ _

theorem g229_u02 (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ)
    (β' : g229Form.InfoSet 0 → Fin 3 → ℝ) : update β 0 β' 2 = β 2 :=
  update_of_ne (by decide) _ _

theorem g229_u10 (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ)
    (β' : g229Form.InfoSet 1 → Fin 3 → ℝ) : update β 1 β' 0 = β 0 :=
  update_of_ne (by decide) _ _

theorem g229_u12 (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ)
    (β' : g229Form.InfoSet 1 → Fin 3 → ℝ) : update β 1 β' 2 = β 2 :=
  update_of_ne (by decide) _ _

theorem g229_u20 (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ)
    (β' : g229Form.InfoSet 2 → Fin 3 → ℝ) : update β 2 β' 0 = β 0 :=
  update_of_ne (by decide) _ _

theorem g229_u21 (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ)
    (β' : g229Form.InfoSet 2 → Fin 3 → ℝ) : update β 2 β' 1 = β 1 :=
  update_of_ne (by decide) _ _

/-! ### Consistency -/

/-- The trembles `εₙ / 2 ≤ 1/4` of the consistency sequences of Exercise 229.1. -/
noncomputable def g229Eps (n : ℕ) : ℝ := seqEps n / 2

theorem g229Eps_pos (n : ℕ) : 0 < g229Eps n := by
  have := seqEps_pos n
  unfold g229Eps
  linarith

theorem g229Eps_le (n : ℕ) : g229Eps n ≤ 1 / 4 := by
  have := seqEps_le_half n
  unfold g229Eps
  linarith

theorem tendsto_g229Eps : Tendsto g229Eps atTop (𝓝 0) := by
  have := tendsto_seqEps.div_const 2
  rw [zero_div] at this
  exact this

/-- The consistency sequence for the pure profile `x`: each player takes `x j` with probability
`1 - ε` (player 2: `1 - 2ε`) and each other available action with probability `ε`. -/
noncomputable def g229Seq (x : Fin 3 → Fin 3) (n : ℕ) :
    (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ :=
  fun j _ b => if j = 1 then (if b = x 1 then 1 - 2 * g229Eps n else g229Eps n)
    else (if b = 2 then 0 else if b = x j then 1 - g229Eps n else g229Eps n)

theorem g229_fin3_cases (t : Fin 3) : t = 0 ∨ t = 1 ∨ t = 2 := by
  fin_cases t <;> simp

/-- If players 1 and 3 take the same action (`s` or `c = e`), `(β, μ)` is consistent as soon as
`μ₂(a, c) = 1/2` and `μ₁`, `μ₃` are given by Bayes' rule (their information sets are always
reached): the sequence `g229Seq` makes player 2's belief exactly `1/2`. -/
theorem g229_consistent {x : Fin 3 → Fin 3} (hx0 : x 0 ≠ 2) (hx02 : x 0 = x 2)
    {μ : (j : Fin 3) → g229Form.InfoSet j → List (Fin 3) → ℝ}
    (hμ : IsBeliefs g229Form g229_finite μ) (h2 : μ 1 g229I2 [0, 1] = 1 / 2)
    (h1 : ∀ h ∈ g229I1.1,
      μ 0 g229I1 h = bayesBeliefs g229Form g229_finite g229_h0 g229Pay (g229Pure x) 0 g229I1 h)
    (h3 : ∀ h ∈ g229I3.1,
      μ 2 g229I3 h = bayesBeliefs g229Form g229_finite g229_h0 g229Pay (g229Pure x) 2 g229I3 h) :
    IsConsistentAssessment g229Form g229_finite g229_h0 g229Pay (g229Pure x) μ := by
  have hx2 : x 2 ≠ 2 := hx02 ▸ hx0
  have hB := g229Pure_isBehavioral hx0 hx2
  have hT : Tendsto (g229Seq x) atTop (𝓝 (g229Pure x)) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun S => tendsto_pi_nhds.mpr
      fun b => ?_
    obtain rfl | rfl | rfl := g229_fin3_cases j
    · by_cases hb2 : b = 2
      · subst hb2
        have : (2 : Fin 3) ≠ x 0 := Ne.symm hx0
        simp [g229Seq, g229Pure, g229Dev, this]
      · by_cases hb : b = x 0
        · simpa [g229Seq, g229Pure, g229Dev, hb, hx0] using tendsto_g229Eps.const_sub 1
        · simpa [g229Seq, g229Pure, g229Dev, hb, hb2] using tendsto_g229Eps
    · by_cases hb : b = x 1
      · simpa [g229Seq, g229Pure, g229Dev, hb] using (tendsto_g229Eps.const_mul 2).const_sub 1
      · simpa [g229Seq, g229Pure, g229Dev, hb] using tendsto_g229Eps
    · by_cases hb2 : b = 2
      · subst hb2
        have : (2 : Fin 3) ≠ x 2 := Ne.symm hx2
        simp [g229Seq, g229Pure, g229Dev, this]
      · by_cases hb : b = x 2
        · simpa [g229Seq, g229Pure, g229Dev, hb, hx2] using tendsto_g229Eps.const_sub 1
        · simpa [g229Seq, g229Pure, g229Dev, hb, hb2] using tendsto_g229Eps
  have hr1 : infoReachProb g229Form g229_finite g229_h0 g229Pay (g229Pure x) g229I1 ≠ 0 := by
    rw [g229_reach1]
    have := mul_nonneg ((hB 2 g229I3).1 1) ((hB 1 g229I2).1 2)
    nlinarith
  have hr3 : infoReachProb g229Form g229_finite g229_h0 g229Pay (g229Pure x) g229I3 ≠ 0 := by
    rw [g229_reach3]
    have := mul_nonneg ((hB 0 g229I1).1 1) ((hB 1 g229I2).1 2)
    nlinarith
  refine ⟨g229Seq x, fun n => ?_, hT, fun j S h hh => ?_⟩
  · have e0 := g229Eps_pos n
    have e1 := g229Eps_le n
    refine ⟨fun j S => ⟨fun b => ?_, fun b hb => ?_, ?_⟩, fun j S b hb => ?_⟩
    · simp only [g229Seq]
      split_ifs <;> linarith
    · have hb' := mt (g229_actionsAt S b).mpr hb
      push Not at hb'
      obtain ⟨hj, rfl⟩ := hb'
      simp [g229Seq, hj]
    · obtain rfl | rfl | rfl := g229_fin3_cases j
      · rcases g229_fin3_cases (x 0) with h | h | h
        · simp [g229Seq, Fin.sum_univ_three, h]
        · simp [g229Seq, Fin.sum_univ_three, h]
        · exact absurd h hx0
      · rcases g229_fin3_cases (x 1) with h | h | h <;>
        · simp [g229Seq, Fin.sum_univ_three, h]
          ring
      · rcases g229_fin3_cases (x 2) with h | h | h
        · simp [g229Seq, Fin.sum_univ_three, h]
        · simp [g229Seq, Fin.sum_univ_three, h]
        · exact absurd h hx2
    · have hb' := (g229_actionsAt S b).mp hb
      simp only [g229Seq]
      split_ifs with hj hbx hb2 hbx'
      · linarith
      · linarith
      · exact absurd ‹b = 2› (hb'.resolve_left hj)
      · linarith
      · linarith
  · obtain rfl | rfl | rfl := g229_fin3_cases j
    · obtain rfl := g229_infoSet0 S
      rw [h1 h hh]
      exact tendsto_bayesBeliefs g229Form g229_finite g229_h0 g229Pay hT g229I1 hr1 h
    · obtain rfl := g229_infoSet1 S
      have e : ∀ n, bayesBeliefs g229Form g229_finite g229_h0 g229Pay (g229Seq x n) 1 g229I2
          [0, 1] = 1 / 2 := fun n => by
        have e0 := g229Eps_pos n
        have e1 := g229Eps_le n
        rw [bayesBeliefs_eq_div, g229_reach2, (g229_bo _).2.2.1]
        simp only [g229Seq, Fin.isValue, Fin.reduceEq, ↓reduceIte, hx02]
        split_ifs
        all_goals rw [div_eq_iff (by linarith)]
        all_goals ring
      have hs := (hμ 1 g229I2).2
      rw [g229_infoFinset2, Finset.sum_pair (by decide), h2] at hs
      rcases g229_mem_I2.mp hh with rfl | rfl
      · simp only [e, h2]
        exact tendsto_const_nhds
      · have e' : ∀ n, bayesBeliefs g229Form g229_finite g229_h0 g229Pay (g229Seq x n) 1 g229I2
            [1, 1] = 1 / 2 := fun n => by
          have e0 := g229Eps_pos n
          have e1 := g229Eps_le n
          rw [bayesBeliefs_eq_div, g229_reach2, (g229_bo _).2.2.2.1]
          simp only [g229Seq, Fin.isValue, Fin.reduceEq, ↓reduceIte, hx02]
          split_ifs
          all_goals rw [div_eq_iff (by linarith)]
          all_goals ring
        simp only [e', show μ 1 g229I2 [1, 1] = 1 / 2 by linarith]
        exact tendsto_const_nhds
    · obtain rfl := g229_infoSet2 S
      rw [h3 h hh]
      exact tendsto_bayesBeliefs g229Form g229_finite g229_h0 g229Pay hT g229I3 hr3 h

/-! ### Exercise 229.1 -/

theorem g229_sums {μ : (j : Fin 3) → g229Form.InfoSet j → List (Fin 3) → ℝ}
    (hμ : IsBeliefs g229Form g229_finite μ) :
    μ 0 g229I1 [0] + μ 0 g229I1 [1, 1, 2] = 1 ∧ μ 1 g229I2 [0, 1] + μ 1 g229I2 [1, 1] = 1 ∧
      μ 2 g229I3 [0, 1, 2] + μ 2 g229I3 [1] = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have := (hμ 0 g229I1).2
    rwa [g229_infoFinset1, Finset.sum_pair (by decide)] at this
  · have := (hμ 1 g229I2).2
    rwa [g229_infoFinset2, Finset.sum_pair (by decide)] at this
  · have := (hμ 2 g229I3).2
    rwa [g229_infoFinset3, Finset.sum_pair (by decide)] at this

theorem g229_fin3_ne_two {t : Fin 3} (ht : t ≠ 2) : t = 0 ∨ t = 1 := by
  revert t
  decide

set_option maxHeartbeats 1600000 in
-- twelve pure profiles, each simplifying seven deviation inequalities and three Bayes beliefs
/-- **Exercise 229.1 (a)** (O&R, p. 229). For a pure profile `x` (player 1 and player 3 choose
`s = 0` or `c = e = 1`, player 2 chooses `ℓ = 0`, `r = 1` or `d = 2`) and a belief system `μ`,
`(x, μ)` is a sequential equilibrium iff `x` is `(s, d, s)`, `(c, ℓ, e)` or `(c, r, e)` and
`μ₁(a) = 1`, `μ₂(a, c) = 1/2`, `μ₃(b) = 1`. -/
theorem exercise_229_1_a {x : Fin 3 → Fin 3} (hx0 : x 0 ≠ 2) (hx2 : x 2 ≠ 2)
    {μ : (j : Fin 3) → g229Form.InfoSet j → List (Fin 3) → ℝ}
    (hμ : IsBeliefs g229Form g229_finite μ) :
    IsSeqEquilibrium g229Form g229_finite g229_h0 g229Pay (g229Pure x) μ ↔
      (x = ![0, 2, 0] ∨ x = ![1, 0, 1] ∨ x = ![1, 1, 1]) ∧
        μ 0 g229I1 [0] = 1 ∧ μ 1 g229I2 [0, 1] = 1 / 2 ∧ μ 2 g229I3 [1] = 1 := by
  obtain ⟨s1, s2, s3⟩ := g229_sums hμ
  have hB := g229Pure_isBehavioral hx0 hx2
  have hr1 : infoReachProb g229Form g229_finite g229_h0 g229Pay (g229Pure x) g229I1 ≠ 0 := by
    rw [g229_reach1]
    have := mul_nonneg ((hB 2 g229I3).1 1) ((hB 1 g229I2).1 2)
    nlinarith
  have hr3 : infoReachProb g229Form g229_finite g229_h0 g229Pay (g229Pure x) g229I3 ≠ 0 := by
    rw [g229_reach3]
    have := mul_nonneg ((hB 0 g229I1).1 1) ((hB 1 g229I2).1 2)
    nlinarith
  constructor
  · rintro ⟨-, hSR, hc⟩
    have hb1 := bayesBeliefs_of_consistent g229Form g229_finite g229_h0 g229Pay hc g229I1 hr1
      (g229_mem_I1.mpr (Or.inl rfl))
    have hb3 := bayesBeliefs_of_consistent g229Form g229_finite g229_h0 g229Pay hc g229I3 hr3
      (g229_mem_I3.mpr (Or.inr rfl))
    have hb2 := fun hr2 => bayesBeliefs_of_consistent g229Form g229_finite g229_h0 g229Pay hc
      g229I2 hr2 (g229_mem_I2.mpr (Or.inl rfl))
    rw [bayesBeliefs_eq_div, (g229_bo _).1, g229_reach1] at hb1
    rw [bayesBeliefs_eq_div, (g229_bo _).2.1, g229_reach3] at hb3
    simp only [bayesBeliefs_eq_div, (g229_bo _).2.2.1, g229_reach2] at hb2
    have d10 := hSR 0 g229I1 _ (g229Dev_isBehavioral (j := 0) (a := 0) (Or.inr (by decide)))
    have d11 := hSR 0 g229I1 _ (g229Dev_isBehavioral (j := 0) (a := 1) (Or.inr (by decide)))
    have d20 := hSR 1 g229I2 _ (g229Dev_isBehavioral (j := 1) (a := 0) (Or.inl rfl))
    have d21 := hSR 1 g229I2 _ (g229Dev_isBehavioral (j := 1) (a := 1) (Or.inl rfl))
    have d22 := hSR 1 g229I2 _ (g229Dev_isBehavioral (j := 1) (a := 2) (Or.inl rfl))
    have d30 := hSR 2 g229I3 _ (g229Dev_isBehavioral (j := 2) (a := 0) (Or.inr (by decide)))
    have d31 := hSR 2 g229I3 _ (g229Dev_isBehavioral (j := 2) (a := 1) (Or.inr (by decide)))
    rw [g229_cond1, g229_cond1] at d10 d11
    rw [g229_cond2, g229_cond2] at d20 d21 d22
    rw [g229_cond3, g229_cond3] at d30 d31
    simp only [g229Ka, g229Kb, update_self, g229_u01, g229_u02, g229_u10, g229_u12, g229_u20,
      g229_u21] at d10 d11 d20 d21 d22 d30 d31
    rcases g229_fin3_ne_two hx0 with h0 | h0 <;>
      rcases g229_fin3_cases (x 1) with h1 | h1 | h1 <;>
      rcases g229_fin3_ne_two hx2 with h2 | h2
    all_goals simp only [g229Pure, g229Dev, g229W, h0, h1, h2, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, one_mul, zero_mul, add_zero,
      zero_add] at d10 d11 d20 d21 d22 d30 d31 hb1 hb2 hb3
    all_goals norm_num at d10 d11 d20 d21 d22 d30 d31 hb1 hb2 hb3
    all_goals first | (exfalso; linarith) | skip
    all_goals refine ⟨?_, by linarith, by linarith, by linarith⟩
    all_goals rw [show x = ![x 0, x 1, x 2] from funext fun k => by fin_cases k <;> rfl, h0,
      h1, h2]
    all_goals decide
  · rintro ⟨hx, m1, m2, m3⟩
    have n1 : μ 0 g229I1 [1, 1, 2] = 0 := by linarith
    have n3 : μ 2 g229I3 [0, 1, 2] = 0 := by linarith
    have n2 : μ 1 g229I2 [1, 1] = 1 / 2 := by linarith
    have hx02 : x 0 = x 2 := by rcases hx with rfl | rfl | rfl <;> rfl
    have hz : g229Pure x 2 g229I3 1 * g229Pure x 1 g229I2 2 = 0 := by
      rcases hx with rfl | rfl | rfl <;> simp [g229Pure, g229Dev]
    have hz' : g229Pure x 0 g229I1 1 * g229Pure x 1 g229I2 2 = 0 := by
      rcases hx with rfl | rfl | rfl <;> simp [g229Pure, g229Dev]
    refine ⟨⟨hB, hμ⟩, ?_, g229_consistent hx0 hx02 hμ m2 (fun h hh => ?_) (fun h hh => ?_)⟩
    · intro i S β' hβ'
      have hn := (hβ' S).1
      obtain rfl | rfl | rfl := g229_fin3_cases i
      · obtain rfl := g229_infoSet0 S
        obtain ⟨e2, es⟩ := g229_beh_two (by decide) hβ' g229I1
        rw [g229_cond1, g229_cond1, m1, n1]
        simp only [g229Ka, update_self, g229_u01, g229_u02]
        rcases hx with rfl | rfl | rfl
        all_goals simp [g229Pure, g229Dev, g229W]
        all_goals nlinarith [hn 0, hn 1]
      · obtain rfl := g229_infoSet1 S
        have es := g229_beh_three hβ' g229I2
        rw [g229_cond2, g229_cond2, m2, n2]
        simp only [g229Ka, g229Kb, update_self, g229_u10, g229_u12]
        rcases hx with rfl | rfl | rfl
        all_goals simp [g229Pure, g229Dev, g229W]
        all_goals nlinarith [hn 0, hn 1, hn 2]
      · obtain rfl := g229_infoSet2 S
        obtain ⟨e2, es⟩ := g229_beh_two (by decide) hβ' g229I3
        rw [g229_cond3, g229_cond3, m3, n3]
        simp only [g229Kb, update_self, g229_u20, g229_u21]
        rcases hx with rfl | rfl | rfl
        all_goals simp [g229Pure, g229Dev, g229W]
        all_goals nlinarith [hn 0, hn 1]
    · rcases g229_mem_I1.mp hh with rfl | rfl
      · rw [bayesBeliefs_eq_div, (g229_bo _).1, g229_reach1, m1, mul_assoc, hz]
        norm_num
      · rw [bayesBeliefs_eq_div, (g229_bo _).2.2.2.2.2, g229_reach1, n1, mul_assoc, hz]
        norm_num
    · rcases g229_mem_I3.mp hh with rfl | rfl
      · rw [bayesBeliefs_eq_div, (g229_bo _).2.2.2.2.1, g229_reach3, n3, mul_assoc, hz']
        norm_num
      · rw [bayesBeliefs_eq_div, (g229_bo _).2.1, g229_reach3, m3, mul_assoc, hz']
        norm_num

/-- The beliefs of the pure sequential equilibria: `μ₁(a) = 1`, `μ₂(a, c) = μ₂(b, e) = 1/2`,
`μ₃(b) = 1`. -/
noncomputable def g229Bel : (j : Fin 3) → g229Form.InfoSet j → List (Fin 3) → ℝ :=
  fun j _ h => if j = 1 then 1 / 2 else if j = 0 then (if h = [0] then 1 else 0)
    else (if h = [1] then 1 else 0)

theorem g229Bel_isBeliefs : IsBeliefs g229Form g229_finite g229Bel := by
  intro j S
  refine ⟨fun h _ => by unfold g229Bel; split_ifs <;> norm_num, ?_⟩
  obtain rfl | rfl | rfl := g229_fin3_cases j
  · obtain rfl := g229_infoSet0 S
    rw [g229_infoFinset1, Finset.sum_pair (by decide)]
    simp [g229Bel]
  · obtain rfl := g229_infoSet1 S
    rw [g229_infoFinset2, Finset.sum_pair (by decide)]
    norm_num [g229Bel]
  · obtain rfl := g229_infoSet2 S
    rw [g229_infoFinset3, Finset.sum_pair (by decide)]
    simp [g229Bel]

/-- **Exercise 229.1 (a)** (O&R, p. 229). The game of Figure 229.1 has exactly three sequential
equilibria in pure strategies, `(s, d, s)`, `(c, ℓ, e)` and `(c, r, e)`; in the first, players
1 and 3 both choose `s`. -/
theorem exercise_229_1_a_three :
    {x : Fin 3 → Fin 3 | x 0 ≠ 2 ∧ x 2 ≠ 2 ∧
        ∃ μ, IsSeqEquilibrium g229Form g229_finite g229_h0 g229Pay (g229Pure x) μ} =
      {![0, 2, 0], ![1, 0, 1], ![1, 1, 1]} ∧
    (![0, 2, 0] : Fin 3 → Fin 3) 0 = 0 ∧ (![0, 2, 0] : Fin 3 → Fin 3) 2 = 0 := by
  refine ⟨Set.ext fun x => ⟨?_, ?_⟩, rfl, rfl⟩
  · rintro ⟨hx0, hx2, μ, hse⟩
    obtain ⟨h, -⟩ := (exercise_229_1_a hx0 hx2 hse.1.2).mp hse
    rcases h with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · intro hx
    have hx' : x = ![0, 2, 0] ∨ x = ![1, 0, 1] ∨ x = ![1, 1, 1] := by
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hx0 : x 0 ≠ 2 := by rcases hx' with rfl | rfl | rfl <;> decide
    have hx2 : x 2 ≠ 2 := by rcases hx' with rfl | rfl | rfl <;> decide
    exact ⟨hx0, hx2, g229Bel, (exercise_229_1_a hx0 hx2 g229Bel_isBeliefs).mpr
      ⟨hx', by simp [g229Bel], by norm_num [g229Bel], by simp [g229Bel]⟩⟩

end OR.SequentialEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 229.2 and Example 230.1 (O&R §12.2, pp. 229-231)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.2, pp. 229-231.

* **Example 229.2** (Figure 230.1, `g230Form`): `example_229_2_seqRational` (the assessment
  `β = (R, S, R)`, `μ(I₂)(R) = 1`, `μ(I₃)(L, C) = 1` is sequentially rational),
  `example_229_2_structurallyConsistent` (its belief system is structurally consistent: player 3's
  belief is supported by the profile in which player 1 chooses `L` and player 2 chooses `C`),
  `g230_consistent_beliefs` (every consistent assessment has `μ(I₂)(R) = μ(I₃)(R, C) = β₁(R)`),
  `example_229_2_not_consistent` (so the assessment is not consistent, and not a sequential
  equilibrium), `example_229_2_unique` (the only sequential equilibrium is `(R, C, L)` with
  `μ(I₂)(R) = 1`, `μ(I₃)(R, C) = 1`), `claim_12_2_t` (a profile that justifies player 3's belief
  has player 1 choosing `L`).
* **Example 230.1** (Kohlberg and Reny, `krForm`): `example_230_1_identity` (for every profile
  the three Bayes beliefs satisfy `x₁ x₂ x₃ = (1 - x₁)(1 - x₂)(1 - x₃)`: the product of the three
  likelihood ratios is `1`), `example_230_1` (the beliefs `2/3` are structurally consistent but
  no assessment with them is consistent, whatever `β` and the payoffs), `claim_12_2_r` (different
  profiles must justify the beliefs at different information sets: no single profile reaching
  them gives all three beliefs `2/3`).

## Departures

* Example 230.1 does not specify player 3's actions or the payoffs: player 3 chooses from
  `{L, M, R}` and the payoffs `u` are arbitrary (the results hold for every `u`). The book's
  argument (the three likelihood ratios tend to `2`, their product is `1`) is formalised as the
  polynomial identity `μ₁ μ₂ μ₃ = (1 - μ₁)(1 - μ₂)(1 - μ₃)` for Bayes beliefs, passed to the limit.
* `claim_12_2_t` ("structural consistency allows player 3 to revise her belief about player 1")
  is verbal; `claim_12_2_t` proves its precise content.
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation Function Filter Topology

/-! ### Figure 230.1

Player 1 (`0`) chooses `L = 0` or `R = 1`; player 2 (`1`), not observing her choice, chooses
`S = 0` (ending the game) or `C = 1`; after `C` player 3 (`2`), at `I₃ = {(L, C), (R, C)}`,
chooses `L = 0` or `R = 1`. -/

/-- The histories of Figure 230.1. -/
def g230Hist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [0, 1, 0], [0, 1, 1], [1, 1, 0], [1, 1, 1]]

/-- Player 1 moves at the start, player 2 after `L` and `R`, player 3 after `(L, C)` and
`(R, C)`. -/
def g230Player : List (Fin 2) → Fin 3
  | [0] => 1
  | [1] => 1
  | [0, 1] => 2
  | [1, 1] => 2
  | _ => 0

/-- The histories and player function of Figure 230.1 (no chance moves). -/
noncomputable abbrev g230Base : ChanceGameForm (Fin 3) (Fin 2) :=
  ofListNoChance g230Hist (by decide) (by decide) g230Player

/-- The information sets: `{∅}`, `I₂ = {L, R}` and `I₃ = {(L, C), (R, C)}`. -/
def g230Info : List (Fin 2) → List (List (Fin 2))
  | [] => [[]]
  | [0] => [[0], [1]]
  | [1] => [[0], [1]]
  | [0, 1] => [[0, 1], [1, 1]]
  | [1, 1] => [[0, 1], [1, 1]]
  | _ => []

/-- **Figure 230.1** (O&R, p. 230): the game of Example 229.2. -/
noncomputable abbrev g230Form : ImperfectGameForm (Fin 3) (Fin 2) :=
  ofLists g230Base g230Hist (fun h => some (g230Player h)) (fun _ => Iff.rfl)
    (fun _ => rfl) g230Info (by decide)

/-- The payoffs of Figure 230.1: `(L, S)` `(0, 0, 0)`, `(R, S)` `(1, 1, 2)`, `(L, C, L)`
`(0, 0, 0)`, `(L, C, R)` `(0, 0, 1)`, `(R, C, L)` `(1, 2, 1)`, `(R, C, R)` `(1, 0, 0)`. -/
def g230W : List (Fin 2) → Fin 3 → ℝ
  | [1, 0] => ![1, 1, 2]
  | [0, 1, 1] => ![0, 0, 1]
  | [1, 1, 0] => ![1, 2, 1]
  | [1, 1, 1] => ![1, 0, 0]
  | _ => fun _ => 0

/-- The payoff functions of Figure 230.1. -/
def g230Pay : Fin 3 → g230Form.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => g230W l i) (fun _ => 0) z.1

theorem g230_mem_H {h : List (Fin 2)} : h ∈ g230Form.base.form.H ↔ h ∈ g230Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem g230_finite : g230Form.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite g230Hist (by decide) (by decide) _)

theorem g230_movesAt_iff {i : Fin 3} {h : List (Fin 2)} :
    MovesAt g230Form.base i h ↔
      (h = [] ∧ i = 0) ∨ ((h = [0] ∨ h = [1]) ∧ i = 1) ∨ ((h = [0, 1] ∨ h = [1, 1]) ∧ i = 2) := by
  rw [movesAt_iff_list (L := g230Hist) (P := fun h => some (g230Player h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) <;> decide

theorem g230_hm0 : MovesAt g230Form.base 0 [] := g230_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem g230_hmL : MovesAt g230Form.base 1 [0] :=
  g230_movesAt_iff.mpr (Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩))

theorem g230_hmR : MovesAt g230Form.base 1 [1] :=
  g230_movesAt_iff.mpr (Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩))

theorem g230_hmLC : MovesAt g230Form.base 2 [0, 1] :=
  g230_movesAt_iff.mpr (Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩))

theorem g230_hmRC : MovesAt g230Form.base 2 [1, 1] :=
  g230_movesAt_iff.mpr (Or.inr (Or.inr ⟨Or.inr rfl, rfl⟩))

theorem g230_h0 : g230Form.base.form.IsNonterminal [] := g230_hm0.1

/-- Player 1's information set `{∅}`. -/
noncomputable abbrev g230S0 : g230Form.InfoSet 0 := g230Form.infoOf g230_hm0

/-- Player 2's information set `I₂ = {L, R}`. -/
noncomputable abbrev g230S1 : g230Form.InfoSet 1 := g230Form.infoOf g230_hmL

/-- Player 3's information set `I₃ = {(L, C), (R, C)}`. -/
noncomputable abbrev g230S2 : g230Form.InfoSet 2 := g230Form.infoOf g230_hmLC

theorem g230_infoOfR : g230Form.infoOf g230_hmR = g230S1 := Subtype.ext rfl

theorem g230_infoOfRC : g230Form.infoOf g230_hmRC = g230S2 := Subtype.ext rfl

theorem g230_infoSet0 (S : g230Form.InfoSet 0) : S = g230S0 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases g230_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
  · rfl
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

theorem g230_infoSet1 (S : g230Form.InfoSet 1) : S = g230S1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases g230_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨rfl | rfl, -⟩ | ⟨-, h1⟩
  · exact absurd h1 (by decide)
  · rfl
  · exact Subtype.ext rfl
  · exact absurd h1 (by decide)

theorem g230_infoSet2 (S : g230Form.InfoSet 2) : S = g230S2 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases g230_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨rfl | rfl, -⟩
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · rfl
  · exact Subtype.ext rfl

theorem g230_S0_eq : g230S0.1 = {[]} := by
  ext h
  change h ∈ g230Info [] ↔ _
  simp [g230Info]

theorem g230_mem_S1 {h : List (Fin 2)} : h ∈ g230S1.1 ↔ h = [0] ∨ h = [1] := by
  change h ∈ g230Info [0] ↔ _
  simp [g230Info]

theorem g230_mem_S2 {h : List (Fin 2)} : h ∈ g230S2.1 ↔ h = [0, 1] ∨ h = [1, 1] := by
  change h ∈ g230Info [0, 1] ↔ _
  simp [g230Info]

theorem g230_infoFinset0 : infoFinset g230Form g230_finite g230S0.1 = {[]} := by
  ext h
  rw [mem_infoFinset, g230_S0_eq]
  simp

theorem g230_infoFinset1 : infoFinset g230Form g230_finite g230S1.1 = {[0], [1]} := by
  ext h
  rw [mem_infoFinset, g230_mem_S1]
  simp

theorem g230_infoFinset2 : infoFinset g230Form g230_finite g230S2.1 = {[0, 1], [1, 1]} := by
  ext h
  rw [mem_infoFinset, g230_mem_S2]
  simp

theorem g230_terminal_iff {z : List (Fin 2)} :
    g230Form.base.form.IsFiniteTerminal z ↔
      z = [0, 0] ∨ z = [1, 0] ∨ z = [0, 1, 0] ∨ z = [0, 1, 1] ∨ z = [1, 1, 0] ∨
        z = [1, 1, 1] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [g230_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ g230Hist, (∀ a : Fin 2, z ++ [a] ∉ g230Hist) →
        z = [0, 0] ∨ z = [1, 0] ∨ z = [0, 1, 0] ∨ z = [0, 1, 1] ∨ z = [1, 1, 0] ∨
          z = [1, 1, 1] := by decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

theorem g230_termSet : g230Form.termSet g230_finite =
    {[0, 0], [1, 0], [0, 1, 0], [0, 1, 1], [1, 1, 0], [1, 1, 1]} := by
  ext z
  rw [ImperfectGameForm.mem_termSet, g230_terminal_iff]
  simp

theorem g230_actionsAt {j : Fin 3} (S : g230Form.InfoSet j) (a : Fin 2) :
    a ∈ g230Form.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rw [g230Form.actionsAt_info hm, ExtensiveGameForm.mem_actionSet, g230_mem_H]
  rcases g230_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨rfl | rfl, -⟩ | ⟨rfl | rfl, -⟩ <;>
    · revert a
      decide

theorem g230_lifts (i : Fin 3) {z : List (Fin 2)} (hz : z ∈ g230Form.termSet g230_finite) :
    g230Form.base.liftPayoff (g230Pay i) z = g230W z i := by
  have hz' := (g230Form.mem_termSet g230_finite).mp hz
  simp only [ChanceGameForm.liftPayoff, hz', ↓reduceDIte, g230Pay, Sum.elim_inl]

theorem g230_beh_sum {j : Fin 3} {β : g230Form.InfoSet j → Fin 2 → ℝ}
    (hβ : g230Form.IsBehavioral j β) (S : g230Form.InfoSet j) : β S 0 + β S 1 = 1 := by
  have h := (hβ S).2.2
  rwa [Fin.sum_univ_two] at h

/-- The outcome of a behavioral profile in Figure 230.1. -/
theorem g230_bo (β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ) :
    (∀ a, g230Form.behavOutcome g230_finite g230_h0 g230Pay β [a] = β 0 g230S0 a) ∧
    (∀ a b, g230Form.behavOutcome g230_finite g230_h0 g230Pay β [a, b] =
      β 0 g230S0 a * β 1 g230S1 b) ∧
    (∀ a c, g230Form.behavOutcome g230_finite g230_h0 g230Pay β [a, 1, c] =
      β 0 g230S0 a * β 1 g230S1 1 * β 2 g230S2 c) := by
  have e1 : ∀ a, g230Form.behavOutcome g230_finite g230_h0 g230Pay β [a] =
      β 0 g230S0 a := fun a => by
    have e := g230Form.behavOutcome_append_movesAt g230_finite g230_h0 g230Pay β g230_hm0 a
    simpa only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
      ImperfectGameForm.behavAt] using e
  have e2 : ∀ a b, g230Form.behavOutcome g230_finite g230_h0 g230Pay β [a, b] =
      β 0 g230S0 a * β 1 g230S1 b := fun a b => by
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    · have e := g230Form.behavOutcome_append_movesAt g230_finite g230_h0 g230Pay β g230_hmL b
      simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
      rw [e, e1]
    · have e := g230Form.behavOutcome_append_movesAt g230_finite g230_h0 g230Pay β g230_hmR b
      simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
        g230_infoOfR] at e
      rw [e, e1]
  refine ⟨e1, e2, fun a c => ?_⟩
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · have e := g230Form.behavOutcome_append_movesAt g230_finite g230_h0 g230Pay β g230_hmLC c
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, e2]
  · have e := g230Form.behavOutcome_append_movesAt g230_finite g230_h0 g230Pay β g230_hmRC c
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
      g230_infoOfRC] at e
    rw [e, e2]

/-- Player `i`'s payoff after `(a, C)` (player 3's choice). -/
noncomputable def g230X (β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ) (a : Fin 2)
    (i : Fin 3) : ℝ :=
  β 2 g230S2 0 * g230W [a, 1, 0] i + β 2 g230S2 1 * g230W [a, 1, 1] i

theorem g230_behavPayoff (β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ) (i : Fin 3) :
    g230Form.behavPayoff g230_finite g230_h0 g230Pay β i =
      β 0 g230S0 0 * (β 1 g230S1 0 * g230W [0, 0] i + β 1 g230S1 1 * g230X β 0 i) +
        β 0 g230S0 1 * (β 1 g230S1 0 * g230W [1, 0] i + β 1 g230S1 1 * g230X β 1 i) := by
  obtain ⟨-, b2, b3⟩ := g230_bo β
  unfold ImperfectGameForm.behavPayoff
  rw [Finset.sum_congr rfl fun z hz => by rw [g230_lifts i hz], g230_termSet]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [b2, b3, g230X]
  ring

/-- The expected payoff conditional on player 2's information set `I₂ = {L, R}`. -/
theorem g230_cond1 (β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ)
    (μ : (j : Fin 3) → g230Form.InfoSet j → List (Fin 2) → ℝ) (i : Fin 3) :
    condExpPayoff g230Form g230_finite g230_h0 g230Pay β μ g230S1 i =
      μ 1 g230S1 [0] * (β 1 g230S1 0 * g230W [0, 0] i + β 1 g230S1 1 * g230X β 0 i) +
        μ 1 g230S1 [1] * (β 1 g230S1 0 * g230W [1, 0] i + β 1 g230S1 1 * g230X β 1 i) := by
  have p1 : ∀ a b, pathProb g230Form g230_finite g230_h0 g230Pay β [a] [a, b] =
      β 1 g230S1 b := fun a b => by
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    · have e := pathProb_append_movesAt g230Form g230_finite g230_h0 g230Pay β
        (List.prefix_refl [0]) g230_hmL b
      simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
        ImperfectGameForm.behavAt] using e
    · have e := pathProb_append_movesAt g230Form g230_finite g230_h0 g230Pay β
        (List.prefix_refl [1]) g230_hmR b
      simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
        ImperfectGameForm.behavAt, g230_infoOfR] using e
  have p2 : ∀ a c, pathProb g230Form g230_finite g230_h0 g230Pay β [a] [a, 1, c] =
      β 1 g230S1 1 * β 2 g230S2 c := fun a c => by
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    · have e := pathProb_append_movesAt g230Form g230_finite g230_h0 g230Pay β
        (h := [0]) (by decide) g230_hmLC c
      simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
      rw [e, p1]
    · have e := pathProb_append_movesAt g230Form g230_finite g230_h0 g230Pay β
        (h := [1]) (by decide) g230_hmRC c
      simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
        g230_infoOfRC] at e
      rw [e, p1]
  have hc : ∀ z, condOutcome g230Form g230_finite g230_h0 g230Pay β μ g230S1 z =
      (if [0] <+: z then μ 1 g230S1 [0] *
          pathProb g230Form g230_finite g230_h0 g230Pay β [0] z else 0) +
        (if [1] <+: z then μ 1 g230S1 [1] *
          pathProb g230Form g230_finite g230_h0 g230Pay β [1] z else 0) := by
    intro z
    unfold condOutcome
    rw [g230_infoFinset1, Finset.sum_pair (by decide)]
  unfold condExpPayoff
  rw [Finset.sum_congr rfl fun z hz => by rw [g230_lifts i hz], g230_termSet]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [hc]
  simp only [List.cons_prefix_cons, List.nil_prefix, and_true, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, zero_add, add_zero, p1, p2, g230X]
  ring

/-- The expected payoff conditional on player 3's information set `I₃ = {(L, C), (R, C)}`. -/
theorem g230_cond2 (β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ)
    (μ : (j : Fin 3) → g230Form.InfoSet j → List (Fin 2) → ℝ) (i : Fin 3) :
    condExpPayoff g230Form g230_finite g230_h0 g230Pay β μ g230S2 i =
      μ 2 g230S2 [0, 1] * g230X β 0 i + μ 2 g230S2 [1, 1] * g230X β 1 i := by
  have q1 : ∀ c, pathProb g230Form g230_finite g230_h0 g230Pay β [0, 1] [0, 1, c] =
      β 2 g230S2 c := fun c => by
    have e := pathProb_append_movesAt g230Form g230_finite g230_h0 g230Pay β
      (List.prefix_refl [0, 1]) g230_hmLC c
    simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt] using e
  have q2 : ∀ c, pathProb g230Form g230_finite g230_h0 g230Pay β [1, 1] [1, 1, c] =
      β 2 g230S2 c := fun c => by
    have e := pathProb_append_movesAt g230Form g230_finite g230_h0 g230Pay β
      (List.prefix_refl [1, 1]) g230_hmRC c
    simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt, g230_infoOfRC] using e
  have hc : ∀ z, condOutcome g230Form g230_finite g230_h0 g230Pay β μ g230S2 z =
      (if [0, 1] <+: z then μ 2 g230S2 [0, 1] *
          pathProb g230Form g230_finite g230_h0 g230Pay β [0, 1] z else 0) +
        (if [1, 1] <+: z then μ 2 g230S2 [1, 1] *
          pathProb g230Form g230_finite g230_h0 g230Pay β [1, 1] z else 0) := by
    intro z
    unfold condOutcome
    rw [g230_infoFinset2, Finset.sum_pair (by decide)]
  unfold condExpPayoff
  rw [Finset.sum_congr rfl fun z hz => by rw [g230_lifts i hz], g230_termSet]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [hc]
  simp only [List.cons_prefix_cons, List.nil_prefix, and_true, Fin.isValue, Fin.reduceEq,
    and_false, ↓reduceIte, List.prefix_nil, zero_add, add_zero, q1, q2, zero_mul, g230X]
  ring

theorem g230_reach1 (β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ) :
    infoReachProb g230Form g230_finite g230_h0 g230Pay β g230S1 =
      β 0 g230S0 0 + β 0 g230S0 1 := by
  unfold infoReachProb
  rw [g230_infoFinset1, Finset.sum_pair (by decide), (g230_bo β).1, (g230_bo β).1]

theorem g230_reach2 (β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ) :
    infoReachProb g230Form g230_finite g230_h0 g230Pay β g230S2 =
      β 0 g230S0 0 * β 1 g230S1 1 + β 0 g230S0 1 * β 1 g230S1 1 := by
  unfold infoReachProb
  rw [g230_infoFinset2, Finset.sum_pair (by decide), (g230_bo β).2.1, (g230_bo β).2.1]

theorem g230_u01 (β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ)
    (β' : g230Form.InfoSet 0 → Fin 2 → ℝ) : update β 0 β' 1 = β 1 :=
  update_of_ne (by decide) _ _

theorem g230_u02 (β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ)
    (β' : g230Form.InfoSet 0 → Fin 2 → ℝ) : update β 0 β' 2 = β 2 :=
  update_of_ne (by decide) _ _

theorem g230_u12 (β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ)
    (β' : g230Form.InfoSet 1 → Fin 2 → ℝ) : update β 1 β' 2 = β 2 :=
  update_of_ne (by decide) _ _

/-- The pure behavioral strategy taking the action `a`. -/
def g230Pure {j : Fin 3} (a : Fin 2) : g230Form.InfoSet j → Fin 2 → ℝ :=
  fun _ b => if b = a then 1 else 0

theorem g230Pure_isBehavioral {j : Fin 3} (a : Fin 2) :
    g230Form.IsBehavioral j (g230Pure a) := by
  intro S
  refine ⟨fun b => ?_, fun b hb => absurd (g230_actionsAt S b) hb, ?_⟩
  · unfold g230Pure
    split_ifs <;> norm_num
  · simp [g230Pure]

/-- The pure profile in which player `j` takes the action `x j`. -/
def g230Prof (x : Fin 3 → Fin 2) : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ :=
  fun j => g230Pure (x j)

/-- The belief system of Example 229.2: `μ(I₂)(R) = 1`, `μ(I₃)(L, C) = 1`. -/
noncomputable def g230BelA : (j : Fin 3) → g230Form.InfoSet j → List (Fin 2) → ℝ :=
  fun j _ h => if j = 0 then 1 else if j = 1 then (if h = [1] then 1 else 0)
    else (if h = [0, 1] then 1 else 0)

/-- **Example 229.2** (O&R, pp. 229-230). The assessment `β = (R, S, R)`, `μ(I₂)(R) = 1`,
`μ(I₃)(L, C) = 1` is sequentially rational. -/
theorem example_229_2_seqRational :
    IsSeqRational g230Form g230_finite g230_h0 g230Pay (g230Prof ![1, 0, 1]) g230BelA := by
  intro i S β' hβ'
  have hs := g230_beh_sum hβ' S
  have hn := (hβ' S).1
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · obtain rfl := g230_infoSet0 S
    rw [condExpPayoff_root g230Form g230_finite g230_h0 _ _ _ g230S0 g230_S0_eq,
      condExpPayoff_root g230Form g230_finite g230_h0 _ _ _ g230S0 g230_S0_eq,
      g230_behavPayoff, g230_behavPayoff]
    simp only [g230X, update_self, g230_u01, g230_u02]
    simp [g230Prof, g230Pure, g230BelA, g230W]
    linarith [hn 0]
  · obtain rfl := g230_infoSet1 S
    rw [g230_cond1, g230_cond1]
    simp only [g230X, update_self, g230_u12]
    simp [g230Prof, g230Pure, g230BelA, g230W]
    linarith [hn 1]
  · obtain rfl := g230_infoSet2 S
    rw [g230_cond2, g230_cond2]
    simp only [g230X, update_self]
    simp [g230Prof, g230Pure, g230BelA, g230W]
    linarith [hn 0]

theorem g230Prof_isBehavioral (x : Fin 3 → Fin 2) (j : Fin 3) :
    g230Form.IsBehavioral j (g230Prof x j) :=
  g230Pure_isBehavioral (x j)

/-- **Example 229.2** (O&R, p. 230). The belief system `μ(I₂)(R) = 1`, `μ(I₃)(L, C) = 1` is
structurally consistent: `(R, S, R)` reaches `I₂` and gives `μ(I₂)` by Bayes' rule; the profile
`(L, C, L)`, in which player 1 chooses `L` and player 2 chooses `C`, reaches `I₃` and gives
`μ(I₃)`. -/
theorem example_229_2_structurallyConsistent :
    IsStructurallyConsistent g230Form g230_finite g230_h0 g230Pay g230BelA := by
  intro j S
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  · obtain rfl := g230_infoSet0 S
    refine ⟨g230Prof ![1, 0, 1], g230Prof_isBehavioral _, ?_, fun h hh => ?_⟩
    · unfold infoReachProb
      rw [g230_infoFinset0, Finset.sum_singleton, ImperfectGameForm.behavOutcome_nil]
      norm_num
    · rw [g230_S0_eq, Set.mem_singleton_iff] at hh
      subst hh
      rw [bayesBeliefs_root g230Form g230_finite g230_h0 _ _ g230S0 g230_S0_eq]
      simp [g230BelA]
  · obtain rfl := g230_infoSet1 S
    refine ⟨g230Prof ![1, 0, 1], g230Prof_isBehavioral _, ?_, fun h hh => ?_⟩
    · rw [g230_reach1]
      simp [g230Prof, g230Pure]
    · rw [bayesBeliefs_eq_div, g230_reach1]
      rcases g230_mem_S1.mp hh with rfl | rfl
      · rw [(g230_bo _).1]
        simp [g230Prof, g230Pure, g230BelA]
      · rw [(g230_bo _).1]
        simp [g230Prof, g230Pure, g230BelA]
  · obtain rfl := g230_infoSet2 S
    refine ⟨g230Prof ![0, 1, 0], g230Prof_isBehavioral _, ?_, fun h hh => ?_⟩
    · rw [g230_reach2]
      simp [g230Prof, g230Pure]
    · rw [bayesBeliefs_eq_div, g230_reach2]
      rcases g230_mem_S2.mp hh with rfl | rfl
      · rw [(g230_bo _).2.1]
        simp [g230Prof, g230Pure, g230BelA]
      · rw [(g230_bo _).2.1]
        simp [g230Prof, g230Pure, g230BelA]

theorem g230_mem_S1' (a : Fin 2) : [a] ∈ g230S1.1 := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · exact g230_mem_S1.mpr (Or.inl rfl)
  · exact g230_mem_S1.mpr (Or.inr rfl)

theorem g230_mem_S2' (a : Fin 2) : [a, 1] ∈ g230S2.1 := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · exact g230_mem_S2.mpr (Or.inl rfl)
  · exact g230_mem_S2.mpr (Or.inr rfl)

/-- **Example 229.2** (O&R, p. 230), the key step. In every consistent assessment of
Figure 230.1, player 2's belief and player 3's belief both equal player 1's strategy:
`μ(I₂)(a) = μ(I₃)(a, C) = β₁(a)` (for completely mixed `βⁿ` the Bayes belief at `I₃` is
`βⁿ₁(a) βⁿ₂(C) / βⁿ₂(C) = βⁿ₁(a)`). -/
theorem g230_consistent_beliefs {β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ}
    {μ : (j : Fin 3) → g230Form.InfoSet j → List (Fin 2) → ℝ}
    (hc : IsConsistentAssessment g230Form g230_finite g230_h0 g230Pay β μ) :
    (∀ a, μ 1 g230S1 [a] = β 0 g230S0 a) ∧ ∀ a, μ 2 g230S2 [a, 1] = β 0 g230S0 a := by
  obtain ⟨βs, hmix, hlim, hbel⟩ := hc
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have e : ∀ n, bayesBeliefs g230Form g230_finite g230_h0 g230Pay (βs n) 1 g230S1 [a] =
        βs n 0 g230S0 a := fun n => by
      rw [bayesBeliefs_eq_div, g230_reach1, (g230_bo _).1, g230_beh_sum ((hmix n).1 0), div_one]
    have h := hbel 1 g230S1 [a] (g230_mem_S1' a)
    simp only [e] at h
    exact tendsto_nhds_unique h (tendsto_coord g230Form hlim 0 g230S0 a)
  · have e : ∀ n, bayesBeliefs g230Form g230_finite g230_h0 g230Pay (βs n) 2 g230S2 [a, 1] =
        βs n 0 g230S0 a := fun n => by
      have hq := (hmix n).2 1 g230S1 1 (g230_actionsAt _ _)
      rw [bayesBeliefs_eq_div, g230_reach2, (g230_bo _).2.1, ← add_mul,
        g230_beh_sum ((hmix n).1 0), one_mul, mul_div_assoc, div_self hq.ne', mul_one]
    have h := hbel 2 g230S2 [a, 1] (g230_mem_S2' a)
    simp only [e] at h
    exact tendsto_nhds_unique h (tendsto_coord g230Form hlim 0 g230S0 a)

/-- **Example 229.2** (O&R, p. 230). The structurally consistent, sequentially rational
assessment `((R, S, R), μ)` with `μ(I₃)(L, C) = 1` is not consistent (consistency forces
`μ(I₃)(R, C) = β₁(R) = 1`), hence not a sequential equilibrium. -/
theorem example_229_2_not_consistent :
    ¬ IsConsistentAssessment g230Form g230_finite g230_h0 g230Pay (g230Prof ![1, 0, 1])
      g230BelA ∧
    ¬ IsSeqEquilibrium g230Form g230_finite g230_h0 g230Pay (g230Prof ![1, 0, 1]) g230BelA := by
  have key : ¬ IsConsistentAssessment g230Form g230_finite g230_h0 g230Pay
      (g230Prof ![1, 0, 1]) g230BelA := fun hc => by
    have h := (g230_consistent_beliefs hc).2 1
    simp [g230BelA, g230Prof, g230Pure] at h
  exact ⟨key, fun h => key h.2.2⟩

/-- The consistency sequence of the sequential equilibrium `(R, C, L)`: `βⁿ₁(R) = βⁿ₂(C) =
βⁿ₃(L) = 1 - εₙ`. -/
noncomputable def g230Seq (n : ℕ) : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ :=
  fun j _ a => if j = 2 then (if a = 0 then 1 - seqEps n else seqEps n)
    else (if a = 0 then seqEps n else 1 - seqEps n)

/-- **Example 229.2** (O&R, p. 230): the only sequential equilibrium of Figure 230.1 is
`(R, C, L)` with `μ(I₂)(R) = 1` and `μ(I₃)(R, C) = 1`. -/
theorem example_229_2_unique {β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ}
    {μ : (j : Fin 3) → g230Form.InfoSet j → List (Fin 2) → ℝ}
    (hA : IsAssessment g230Form g230_finite β μ) :
    IsSeqEquilibrium g230Form g230_finite g230_h0 g230Pay β μ ↔
      β 0 g230S0 1 = 1 ∧ β 1 g230S1 1 = 1 ∧ β 2 g230S2 0 = 1 ∧ μ 1 g230S1 [1] = 1 ∧
        μ 2 g230S2 [1, 1] = 1 := by
  have s0 := g230_beh_sum (hA.1 0) g230S0
  have s1 := g230_beh_sum (hA.1 1) g230S1
  have s2 := g230_beh_sum (hA.1 2) g230S2
  have n0 := (hA.1 0 g230S0).1
  have n1 := (hA.1 1 g230S1).1
  have n2 := (hA.1 2 g230S2).1
  have hroot := hA.2.root g230Form g230_finite g230S0 g230_S0_eq
  constructor
  · rintro ⟨-, hSR, hc⟩
    obtain ⟨m1, m2⟩ := g230_consistent_beliefs hc
    -- player 1 gets `1` from `R` whatever the others do, `0` from `L`
    have d0 := hSR 0 g230S0 _ (g230Pure_isBehavioral 1)
    rw [condExpPayoff_root g230Form g230_finite g230_h0 _ _ _ g230S0 g230_S0_eq,
      condExpPayoff_root g230Form g230_finite g230_h0 _ _ _ g230S0 g230_S0_eq, hroot,
      g230_behavPayoff, g230_behavPayoff] at d0
    simp only [g230X, update_self, g230_u01, g230_u02, g230Pure, g230W] at d0
    norm_num at d0
    rw [s2, mul_one, s1, mul_one] at d0
    have hp : β 0 g230S0 1 = 1 := by linarith [n0 0]
    have hp0 : β 0 g230S0 0 = 0 := by linarith
    -- player 3 then believes `(R, C)` and chooses `L`
    have d2 := hSR 2 g230S2 _ (g230Pure_isBehavioral 0)
    rw [g230_cond2, g230_cond2, m2, m2] at d2
    simp only [g230X, update_self, g230Pure, g230W, hp, hp0] at d2
    norm_num at d2
    have hr : β 2 g230S2 0 = 1 := by linarith [n2 1]
    -- player 2 believes `R` and chooses `C`
    have d1 := hSR 1 g230S1 _ (g230Pure_isBehavioral 1)
    rw [g230_cond1, g230_cond1, m1, m1] at d1
    simp only [g230X, update_self, g230_u12, g230Pure, g230W, hp, hp0, hr] at d1
    norm_num at d1
    refine ⟨hp, by linarith [n1 0], hr, by rw [m1, hp], by rw [m2, hp]⟩
  · rintro ⟨hp, hq, hr, m1, m2⟩
    have hp0 : β 0 g230S0 0 = 0 := by linarith
    have hq0 : β 1 g230S1 0 = 0 := by linarith
    have hr1 : β 2 g230S2 1 = 0 := by linarith
    have m10 : μ 1 g230S1 [0] = 0 := by
      have := (hA.2 1 g230S1).2
      rw [g230_infoFinset1, Finset.sum_pair (by decide), m1] at this
      linarith
    have m20 : μ 2 g230S2 [0, 1] = 0 := by
      have := (hA.2 2 g230S2).2
      rw [g230_infoFinset2, Finset.sum_pair (by decide), m2] at this
      linarith
    refine ⟨hA, fun i S β' hβ' => ?_, g230Seq, fun n => ?_, ?_, fun j S h hh => ?_⟩
    · have hs := g230_beh_sum hβ' S
      have hn := (hβ' S).1
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      · obtain rfl := g230_infoSet0 S
        rw [condExpPayoff_root g230Form g230_finite g230_h0 _ _ _ g230S0 g230_S0_eq,
          condExpPayoff_root g230Form g230_finite g230_h0 _ _ _ g230S0 g230_S0_eq, hroot,
          g230_behavPayoff, g230_behavPayoff]
        simp only [g230X, update_self, g230_u01, g230_u02, g230W, hp, hp0, hq, hq0, hr, hr1]
        norm_num
        linarith [hn 0]
      · obtain rfl := g230_infoSet1 S
        rw [g230_cond1, g230_cond1, m1, m10]
        simp only [g230X, update_self, g230_u12, g230W, hq, hq0, hr, hr1]
        norm_num
        linarith [hn 0]
      · obtain rfl := g230_infoSet2 S
        rw [g230_cond2, g230_cond2, m2, m20]
        simp only [g230X, update_self, g230W, hr, hr1]
        norm_num
        linarith [hn 1]
    · have e0 := seqEps_pos n
      have e1 := seqEps_le_half n
      refine ⟨fun j S => ⟨fun a => ?_, fun a ha => absurd (g230_actionsAt S a) ha, ?_⟩,
        fun j S a _ => ?_⟩
      · simp only [g230Seq]
        split_ifs <;> linarith
      · simp only [g230Seq, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        split_ifs <;> ring
      · simp only [g230Seq]
        split_ifs <;> linarith
    · refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun S => tendsto_pi_nhds.mpr
        fun a => ?_
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      · obtain rfl := g230_infoSet0 S
        obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        · simpa [g230Seq, hp0] using tendsto_seqEps
        · simpa [g230Seq, hp] using tendsto_seqEps.const_sub 1
      · obtain rfl := g230_infoSet1 S
        obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        · simpa [g230Seq, hq0] using tendsto_seqEps
        · simpa [g230Seq, hq] using tendsto_seqEps.const_sub 1
      · obtain rfl := g230_infoSet2 S
        obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        · simpa [g230Seq, hr] using tendsto_seqEps.const_sub 1
        · simpa [g230Seq, hr1] using tendsto_seqEps
    · have e1 : ∀ n a, bayesBeliefs g230Form g230_finite g230_h0 g230Pay (g230Seq n) 1 g230S1
          [a] = g230Seq n 0 g230S0 a := fun n a => by
        rw [bayesBeliefs_eq_div, g230_reach1, (g230_bo _).1]
        simp [g230Seq]
      have e2 : ∀ n a, bayesBeliefs g230Form g230_finite g230_h0 g230Pay (g230Seq n) 2 g230S2
          [a, 1] = g230Seq n 0 g230S0 a := fun n a => by
        have := seqEps_le_half n
        have hq : g230Seq n 1 g230S1 1 ≠ 0 := by
          simp only [g230Seq]
          norm_num
          linarith
        rw [bayesBeliefs_eq_div, g230_reach2, (g230_bo _).2.1, ← add_mul, mul_div_assoc,
          div_mul_cancel_right₀ hq]
        simp [g230Seq]
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      · obtain rfl := g230_infoSet0 S
        rw [g230_S0_eq, Set.mem_singleton_iff] at hh
        subst hh
        simp only [bayesBeliefs_root g230Form g230_finite g230_h0 _ _ g230S0 g230_S0_eq, hroot]
        exact tendsto_const_nhds
      · obtain rfl := g230_infoSet1 S
        rcases g230_mem_S1.mp hh with rfl | rfl
        · simp only [e1, m10]
          simpa [g230Seq] using tendsto_seqEps
        · simp only [e1, m1]
          simpa [g230Seq] using tendsto_seqEps.const_sub 1
      · obtain rfl := g230_infoSet2 S
        rcases g230_mem_S2.mp hh with rfl | rfl
        · simp only [e2, m20]
          simpa [g230Seq] using tendsto_seqEps
        · simp only [e2, m2]
          simpa [g230Seq] using tendsto_seqEps.const_sub 1

/-- **Claim** (O&R, §12.2, p. 230), in the discussion of Example 229.2 (verbal: "structural
consistency allows player 3 to revise her belief about player 1"). Precise content: any
profile that reaches `I₃` and justifies player 3's belief `μ(I₃)(L, C) = 1` by Bayes' rule has
player 1 choosing `L` for sure (a deviation from `β₁ = R`), although reaching `I₃` only requires
player 2 to choose `C`. -/
theorem claim_12_2_t {β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ}
    (hβ : ∀ j, g230Form.IsBehavioral j (β j))
    (hpos : 0 < infoReachProb g230Form g230_finite g230_h0 g230Pay β g230S2)
    (hb : bayesBeliefs g230Form g230_finite g230_h0 g230Pay β 2 g230S2 [0, 1] = 1) :
    β 0 g230S0 0 = 1 ∧ 0 < β 1 g230S1 1 := by
  have s0 := g230_beh_sum (hβ 0) g230S0
  rw [g230_reach2, ← add_mul, s0, one_mul] at hpos
  rw [bayesBeliefs_eq_div, g230_reach2, (g230_bo _).2.1, ← add_mul, s0, one_mul,
    mul_div_assoc, div_self hpos.ne', mul_one] at hb
  exact ⟨hb, hpos⟩

/-! ### Example 230.1 (Kohlberg and Reny)

Players 1 (`0`) and 2 (`1`) choose simultaneously from `{L, M, R}` (`0`, `1`, `2`); player 3
(`2`) learns how many chose `R` and how many chose `L` (the unordered pair of actions) and
chooses from `{L, M, R}`. -/

/-- The histories of Example 230.1: all sequences of at most three actions. -/
def krHist : List (List (Fin 3)) :=
  [[], [0], [1], [2], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [2, 0], [2, 1], [2, 2],
    [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [0, 2, 1],
    [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 0],
    [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 1], [2, 0, 2], [2, 1, 0], [2, 1, 1], [2, 1, 2],
    [2, 2, 0], [2, 2, 1], [2, 2, 2]]

/-- Player 1 moves first, then player 2, then player 3. -/
def krPlayer : List (Fin 3) → Fin 3
  | [_] => 1
  | [_, _] => 2
  | _ => 0

/-- The histories and player function of Example 230.1 (no chance moves). -/
noncomputable abbrev krBase : ChanceGameForm (Fin 3) (Fin 3) :=
  ofListNoChance krHist (by decide) (by decide) krPlayer

/-- The information sets: `{∅}`, player 2's `{L, M, R}` (the moves are simultaneous), and
player 3's six sets `{(a, b), (b, a)}` (she learns the unordered pair of actions). -/
def krInfo : List (Fin 3) → List (List (Fin 3))
  | [] => [[]]
  | [_] => [[0], [1], [2]]
  | [a, b] => if a = b then [[a, b]] else if a < b then [[a, b], [b, a]] else [[b, a], [a, b]]
  | _ => []

/-- **Example 230.1** (O&R, pp. 230-231): the game form of Kohlberg and Reny. -/
noncomputable abbrev krForm : ImperfectGameForm (Fin 3) (Fin 3) :=
  ofLists krBase krHist (fun h => some (krPlayer h)) (fun _ => Iff.rfl) (fun _ => rfl) krInfo
    (by decide)

theorem kr_mem_H {h : List (Fin 3)} : h ∈ krForm.base.form.H ↔ h ∈ krHist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem kr_finite : krForm.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite krHist (by decide) (by decide) _)

theorem kr_movesAt_iff {i : Fin 3} {h : List (Fin 3)} :
    MovesAt krForm.base i h ↔
      (h = [] ∧ i = 0) ∨ (∃ a, h = [a] ∧ i = 1) ∨ (∃ a b, h = [a, b] ∧ i = 2) := by
  rw [movesAt_iff_list (L := krHist) (P := fun h => some (krPlayer h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩)
    · decide
    · revert a
      decide
    · revert a b
      decide

theorem kr_hm0 : MovesAt krForm.base 0 [] := kr_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem kr_hm1 (a : Fin 3) : MovesAt krForm.base 1 [a] :=
  kr_movesAt_iff.mpr (Or.inr (Or.inl ⟨a, rfl, rfl⟩))

theorem kr_hm2 (a b : Fin 3) : MovesAt krForm.base 2 [a, b] :=
  kr_movesAt_iff.mpr (Or.inr (Or.inr ⟨a, b, rfl, rfl⟩))

theorem kr_h0 : krForm.base.form.IsNonterminal [] := kr_hm0.1

/-- Player 1's information set `{∅}`. -/
noncomputable abbrev krS0 : krForm.InfoSet 0 := krForm.infoOf kr_hm0

/-- Player 2's information set `{L, M, R}`. -/
noncomputable abbrev krS1 : krForm.InfoSet 1 := krForm.infoOf (kr_hm1 0)

/-- Player 3's information set `{(a, b), (b, a)}`. -/
noncomputable abbrev krS2 (a b : Fin 3) : krForm.InfoSet 2 := krForm.infoOf (kr_hm2 a b)

theorem kr_infoOf1 (a : Fin 3) : krForm.infoOf (kr_hm1 a) = krS1 := Subtype.ext rfl

theorem kr_infoSet0 (S : krForm.InfoSet 0) : S = krS0 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases kr_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨-, -, h1⟩ | ⟨-, -, -, h1⟩
  · rfl
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

theorem kr_infoSet1 (S : krForm.InfoSet 1) : S = krS1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases kr_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨a, rfl, -⟩ | ⟨-, -, -, h1⟩
  · exact absurd h1 (by decide)
  · exact kr_infoOf1 a
  · exact absurd h1 (by decide)

theorem kr_infoSet2 (S : krForm.InfoSet 2) : ∃ a b, S = krS2 a b := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases kr_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨-, -, h1⟩ | ⟨a, b, rfl, -⟩
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact ⟨a, b, rfl⟩

theorem kr_S0_eq : krS0.1 = {[]} := by
  ext h
  change h ∈ krInfo [] ↔ _
  simp [krInfo]

theorem kr_mem_S1 {h : List (Fin 3)} : h ∈ krS1.1 ↔ h = [0] ∨ h = [1] ∨ h = [2] := by
  change h ∈ krInfo [0] ↔ _
  simp [krInfo]

theorem kr_mem_S2 (a b : Fin 3) {h : List (Fin 3)} :
    h ∈ (krS2 a b).1 ↔ h = [a, b] ∨ h = [b, a] := by
  change h ∈ krInfo [a, b] ↔ _
  fin_cases a <;> fin_cases b <;> simp [krInfo] <;> tauto

theorem kr_infoFinset0 : infoFinset krForm kr_finite krS0.1 = {[]} := by
  ext h
  rw [mem_infoFinset, kr_S0_eq]
  simp

theorem kr_infoFinset1 : infoFinset krForm kr_finite krS1.1 = {[0], [1], [2]} := by
  ext h
  rw [mem_infoFinset, kr_mem_S1]
  simp

theorem kr_infoFinset2 (a b : Fin 3) :
    infoFinset krForm kr_finite (krS2 a b).1 = {[a, b], [b, a]} := by
  ext h
  rw [mem_infoFinset, kr_mem_S2]
  simp

theorem kr_actionsAt {j : Fin 3} (S : krForm.InfoSet j) (c : Fin 3) :
    c ∈ krForm.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rw [krForm.actionsAt_info hm, ExtensiveGameForm.mem_actionSet, kr_mem_H]
  rcases kr_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨a, rfl, -⟩ | ⟨a, b, rfl, -⟩ <;> clear hm
  · revert c
    decide
  · revert a c
    decide
  · revert a b c
    decide

variable (u : Fin 3 → krForm.base.form.Terminal → ℝ)

/-- Outcomes in Example 230.1: `O(β)(a, b) = β₁(a) β₂(b)`. -/
theorem kr_bo (β : (j : Fin 3) → krForm.InfoSet j → Fin 3 → ℝ) (a b : Fin 3) :
    krForm.behavOutcome kr_finite kr_h0 u β [a, b] = β 0 krS0 a * β 1 krS1 b := by
  have e1 := krForm.behavOutcome_append_movesAt kr_finite kr_h0 u β kr_hm0 a
  have e2 := krForm.behavOutcome_append_movesAt kr_finite kr_h0 u β (kr_hm1 a) b
  simp only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
    ImperfectGameForm.behavAt, List.cons_append, kr_infoOf1] at e1 e2
  rw [e2, e1]

/-- Bayes' rule at player 3's information set `{(a, b), (b, a)}` (`a ≠ b`). -/
theorem kr_bayes (β : (j : Fin 3) → krForm.InfoSet j → Fin 3 → ℝ) {a b : Fin 3} (hab : a ≠ b) :
    bayesBeliefs krForm kr_finite kr_h0 u β 2 (krS2 a b) [a, b] =
      β 0 krS0 a * β 1 krS1 b / (β 0 krS0 a * β 1 krS1 b + β 0 krS0 b * β 1 krS1 a) ∧
    bayesBeliefs krForm kr_finite kr_h0 u β 2 (krS2 a b) [b, a] =
      β 0 krS0 b * β 1 krS1 a / (β 0 krS0 a * β 1 krS1 b + β 0 krS0 b * β 1 krS1 a) := by
  have hne : [a, b] ≠ [b, a] := by simp [hab]
  unfold bayesBeliefs
  rw [kr_infoFinset2, Finset.sum_pair hne, kr_bo, kr_bo]
  exact ⟨rfl, rfl⟩

/-- **Example 230.1** (O&R, p. 231), the identity behind the argument. For every profile `β`,
the Bayes beliefs `x₁ = μ({(M, L), (L, M)})(M, L)`, `x₂ = μ({(L, R), (R, L)})(L, R)`,
`x₃ = μ({(M, R), (R, M)})(R, M)` satisfy `x₁ x₂ x₃ = (1 - x₁)(1 - x₂)(1 - x₃)` in the form
`x₁ x₂ x₃ = μ(L, M) μ(R, L) μ(M, R)`: the product of the three likelihood ratios
`β₁(M)β₂(L)/β₁(L)β₂(M)`, `β₁(L)β₂(R)/β₁(R)β₂(L)`, `β₁(R)β₂(M)/β₁(M)β₂(R)` is `1`. -/
theorem example_230_1_identity (β : (j : Fin 3) → krForm.InfoSet j → Fin 3 → ℝ) :
    bayesBeliefs krForm kr_finite kr_h0 u β 2 (krS2 1 0) [1, 0] *
        bayesBeliefs krForm kr_finite kr_h0 u β 2 (krS2 0 2) [0, 2] *
        bayesBeliefs krForm kr_finite kr_h0 u β 2 (krS2 2 1) [2, 1] =
      bayesBeliefs krForm kr_finite kr_h0 u β 2 (krS2 1 0) [0, 1] *
        bayesBeliefs krForm kr_finite kr_h0 u β 2 (krS2 0 2) [2, 0] *
        bayesBeliefs krForm kr_finite kr_h0 u β 2 (krS2 2 1) [1, 2] := by
  obtain ⟨x1, y1⟩ := kr_bayes u β (a := 1) (b := 0) (by decide)
  obtain ⟨x2, y2⟩ := kr_bayes u β (a := 0) (b := 2) (by decide)
  obtain ⟨x3, y3⟩ := kr_bayes u β (a := 2) (b := 1) (by decide)
  rw [x1, x2, x3, y1, y2, y3, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
    div_mul_div_comm]
  congr 1
  ring

/-- In a consistent assessment of Example 230.1 the identity passes to the limit:
`μ(M, L) μ(L, R) μ(R, M) = μ(L, M) μ(R, L) μ(M, R)` at player 3's three information sets. -/
theorem kr_consistent_identity {β : (j : Fin 3) → krForm.InfoSet j → Fin 3 → ℝ}
    {μ : (j : Fin 3) → krForm.InfoSet j → List (Fin 3) → ℝ}
    (hc : IsConsistentAssessment krForm kr_finite kr_h0 u β μ) :
    μ 2 (krS2 1 0) [1, 0] * μ 2 (krS2 0 2) [0, 2] * μ 2 (krS2 2 1) [2, 1] =
      μ 2 (krS2 1 0) [0, 1] * μ 2 (krS2 0 2) [2, 0] * μ 2 (krS2 2 1) [1, 2] := by
  obtain ⟨βs, -, -, hbel⟩ := hc
  have t := fun a b h (hh : h = [a, b] ∨ h = [b, a]) =>
    hbel 2 (krS2 a b) h ((kr_mem_S2 a b).mpr hh)
  have l := ((t 1 0 [1, 0] (Or.inl rfl)).mul (t 0 2 [0, 2] (Or.inl rfl))).mul
    (t 2 1 [2, 1] (Or.inl rfl))
  have r := ((t 1 0 [0, 1] (Or.inr rfl)).mul (t 0 2 [2, 0] (Or.inr rfl))).mul
    (t 2 1 [1, 2] (Or.inr rfl))
  simp only [example_230_1_identity u] at l
  exact tendsto_nhds_unique l r

/-- Player 3's beliefs in Example 230.1: `2/3` on `(M, L)`, `(L, R)`, `(R, M)`, `1/3` on the
reversed histories, `1` on `(a, a)`. -/
noncomputable def krW (a b : Fin 3) : ℝ := if a = b then 1 else if b = a + 2 then 2 / 3 else 1 / 3

/-- The belief of player 3 at a history `(a, b)`. -/
noncomputable def krBelH : List (Fin 3) → ℝ
  | [a, b] => krW a b
  | _ => 0

/-- The belief system of Example 230.1 (player 2 believes each action of player 1 equally
likely). -/
noncomputable def krBel : (j : Fin 3) → krForm.InfoSet j → List (Fin 3) → ℝ :=
  fun j _ h => if j = 0 then 1 else if j = 1 then 1 / 3 else krBelH h

theorem krW_add {a b : Fin 3} (hab : a ≠ b) : krW a b + krW b a = 1 := by
  fin_cases a <;> fin_cases b <;> simp_all [krW] <;> norm_num

theorem krW_nonneg (a b : Fin 3) : 0 ≤ krW a b := by
  unfold krW
  split_ifs <;> norm_num

theorem krBelH_nonneg (h : List (Fin 3)) : 0 ≤ krBelH h := by
  unfold krBelH
  split
  · exact krW_nonneg _ _
  · exact le_refl _

/-- `O(β)(a) = β₁(a)`. -/
theorem kr_bo1 (β : (j : Fin 3) → krForm.InfoSet j → Fin 3 → ℝ) (a : Fin 3) :
    krForm.behavOutcome kr_finite kr_h0 u β [a] = β 0 krS0 a := by
  have e1 := krForm.behavOutcome_append_movesAt kr_finite kr_h0 u β kr_hm0 a
  simpa only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
    ImperfectGameForm.behavAt] using e1

/-- The sum over player 3's information set `{(a, a)}`. -/
theorem kr_sum2_self (f : List (Fin 3) → ℝ) (a : Fin 3) :
    ∑ h ∈ infoFinset krForm kr_finite (krS2 a a).1, f h = f [a, a] := by
  rw [kr_infoFinset2, Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
    Finset.sum_singleton]

/-- The sum over player 3's information set `{(a, b), (b, a)}`, `a ≠ b`. -/
theorem kr_sum2 (f : List (Fin 3) → ℝ) {a b : Fin 3} (hab : a ≠ b) :
    ∑ h ∈ infoFinset krForm kr_finite (krS2 a b).1, f h = f [a, b] + f [b, a] := by
  rw [kr_infoFinset2]
  exact Finset.sum_pair (by simp [hab])

theorem krBel_isBeliefs : IsBeliefs krForm kr_finite krBel := by
  intro j S
  refine ⟨fun h _ => ?_, ?_⟩
  · unfold krBel
    split_ifs
    · norm_num
    · norm_num
    · exact krBelH_nonneg h
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  · obtain rfl := kr_infoSet0 S
    rw [kr_infoFinset0, Finset.sum_singleton]
    simp [krBel]
  · obtain rfl := kr_infoSet1 S
    rw [kr_infoFinset1, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [krBel]
  · obtain ⟨a, b, rfl⟩ := kr_infoSet2 S
    by_cases hab : a = b
    · subst hab
      rw [kr_sum2_self]
      simp [krBel, krBelH, krW]
    · rw [kr_sum2 _ hab]
      simpa [krBel, krBelH] using krW_add hab

/-- A profile in which players 1 and 2 play `p` and `q` (player 3 uniformly). -/
noncomputable def krProf (p q : Fin 3 → ℝ) : (j : Fin 3) → krForm.InfoSet j → Fin 3 → ℝ :=
  fun j _ c => if j = 0 then p c else if j = 1 then q c else 1 / 3

theorem krProf_isBehavioral {p q : Fin 3 → ℝ} (hp : ∀ c, 0 ≤ p c) (hq : ∀ c, 0 ≤ q c)
    (hp1 : ∑ c, p c = 1) (hq1 : ∑ c, q c = 1) (j : Fin 3) :
    krForm.IsBehavioral j (krProf p q j) := by
  intro S
  refine ⟨fun c => ?_, fun c hc => absurd (kr_actionsAt S c) hc, ?_⟩
  · unfold krProf
    split_ifs
    · exact hp c
    · exact hq c
    · norm_num
  · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · simpa [krProf] using hp1
    · simpa [krProf] using hq1
    · simp [krProf]

/-- **Example 230.1** (O&R, p. 231), first claim: the belief system `krBel` (player 3 gives
probability `2/3` to `(M, L)`, `(L, R)` and `(R, M)` at her three information sets
`{(M, L), (L, M)}`, `{(L, R), (R, L)}`, `{(M, R), (R, M)}`) is structurally consistent: at
`{(a, b), (b, a)}` the profile `β₁ = (krW a b on a, krW b a on b)`, `β₂ = (1/2 on a, 1/2 on b)`
gives the belief by Bayes' rule. -/
theorem krBel_structurallyConsistent :
    IsStructurallyConsistent krForm kr_finite kr_h0 u krBel := by
  have hU : ∑ c : Fin 3, (fun _ => (1 : ℝ) / 3) c = 1 := by
    simp
  have hUn : ∀ c : Fin 3, 0 ≤ (fun _ => (1 : ℝ) / 3) c := fun _ => by norm_num
  intro j S
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  · obtain rfl := kr_infoSet0 S
    refine ⟨krProf (fun _ => 1 / 3) (fun _ => 1 / 3), krProf_isBehavioral hUn hUn hU hU, ?_,
      fun h hh => ?_⟩
    · unfold infoReachProb
      rw [kr_infoFinset0, Finset.sum_singleton, ImperfectGameForm.behavOutcome_nil]
      norm_num
    · rw [kr_S0_eq, Set.mem_singleton_iff] at hh
      subst hh
      rw [bayesBeliefs_root krForm kr_finite kr_h0 _ _ krS0 kr_S0_eq]
      simp [krBel]
  · obtain rfl := kr_infoSet1 S
    have hr : infoReachProb krForm kr_finite kr_h0 u
        (krProf (fun _ => 1 / 3) (fun _ => 1 / 3)) krS1 = 1 := by
      unfold infoReachProb
      rw [kr_infoFinset1, Finset.sum_insert (by decide), Finset.sum_pair (by decide), kr_bo1,
        kr_bo1, kr_bo1]
      simp [krProf]
      norm_num
    refine ⟨krProf (fun _ => 1 / 3) (fun _ => 1 / 3), krProf_isBehavioral hUn hUn hU hU,
      by rw [hr]; norm_num, fun h hh => ?_⟩
    rcases kr_mem_S1.mp hh with rfl | rfl | rfl <;>
    · rw [bayesBeliefs_eq_div, hr, div_one, kr_bo1]
      simp [krBel, krProf]
  · obtain ⟨a, b, rfl⟩ := kr_infoSet2 S
    by_cases hab : a = b
    · subst hab
      let d : Fin 3 → ℝ := fun c => if c = a then 1 else 0
      have hd : ∀ c, 0 ≤ d c := fun c => by simp only [d]; split_ifs <;> norm_num
      have hd1 : ∑ c, d c = 1 := by simp [d]
      have hr : infoReachProb krForm kr_finite kr_h0 u (krProf d d) (krS2 a a) = 1 := by
        unfold infoReachProb
        rw [kr_sum2_self, kr_bo]
        simp [krProf, d]
      refine ⟨krProf d d, krProf_isBehavioral hd hd hd1 hd1, by rw [hr]; norm_num,
        fun h hh => ?_⟩
      have hh' : h = [a, a] := by
        rcases (kr_mem_S2 a a).mp hh with h | h <;> exact h
      subst hh'
      rw [bayesBeliefs_eq_div, hr, div_one, kr_bo]
      simp [krBel, krBelH, krW, krProf, d]
    · let p : Fin 3 → ℝ := fun c => if c = a then krW a b else if c = b then krW b a else 0
      let q : Fin 3 → ℝ := fun c => if c = a ∨ c = b then 1 / 2 else 0
      have hp : ∀ c, 0 ≤ p c := fun c => by
        simp only [p]
        split_ifs
        · exact krW_nonneg _ _
        · exact krW_nonneg _ _
        · exact le_refl _
      have hq : ∀ c, 0 ≤ q c := fun c => by simp only [q]; split_ifs <;> norm_num
      have hp1 : ∑ c, p c = 1 := by
        simp only [p, Fin.sum_univ_three]
        fin_cases a <;> fin_cases b <;> simp_all [krW] <;> norm_num
      have hq1 : ∑ c, q c = 1 := by
        simp only [q, Fin.sum_univ_three]
        fin_cases a <;> fin_cases b <;> simp_all <;> norm_num
      have hpa : p a = krW a b := by simp [p]
      have hpb : p b = krW b a := by simp [p, Ne.symm hab]
      have hqa : q a = 1 / 2 := by simp [q]
      have hqb : q b = 1 / 2 := by simp [q]
      have hr : infoReachProb krForm kr_finite kr_h0 u (krProf p q) (krS2 a b) = 1 / 2 := by
        unfold infoReachProb
        rw [kr_sum2 _ hab, kr_bo, kr_bo]
        simp only [krProf, Fin.isValue, ↓reduceIte, one_ne_zero, hpa, hpb, hqa, hqb]
        linear_combination (1 / 2 : ℝ) * krW_add hab
      refine ⟨krProf p q, krProf_isBehavioral hp hq hp1 hq1, by rw [hr]; norm_num,
        fun h hh => ?_⟩
      rcases (kr_mem_S2 a b).mp hh with rfl | rfl
      · rw [bayesBeliefs_eq_div, hr, kr_bo]
        simp only [krProf, Fin.isValue, ↓reduceIte, one_ne_zero, hpa, hqb]
        simp [krBel, krBelH]
      · rw [bayesBeliefs_eq_div, hr, kr_bo]
        simp only [krProf, Fin.isValue, ↓reduceIte, one_ne_zero, hpb, hqa]
        simp [krBel, krBelH]

/-- **Example 230.1** (O&R, pp. 230-231). The beliefs `μ({(M, L), (L, M)})(M, L) =
μ({(L, R), (R, L)})(L, R) = μ({(M, R), (R, M)})(R, M) = 2/3` are structurally consistent
(`krBel`), but no assessment with these beliefs is consistent, whatever the profile `β` (and
whatever the payoffs): consistency would give `(2/3)³ = (1/3)³`
(`kr_consistent_identity`). -/
theorem example_230_1 :
    (IsStructurallyConsistent krForm kr_finite kr_h0 u krBel ∧
      krBel 2 (krS2 1 0) [1, 0] = 2 / 3 ∧ krBel 2 (krS2 0 2) [0, 2] = 2 / 3 ∧
        krBel 2 (krS2 2 1) [2, 1] = 2 / 3) ∧
    ∀ (β : (j : Fin 3) → krForm.InfoSet j → Fin 3 → ℝ)
      (μ : (j : Fin 3) → krForm.InfoSet j → List (Fin 3) → ℝ), IsBeliefs krForm kr_finite μ →
      μ 2 (krS2 1 0) [1, 0] = 2 / 3 → μ 2 (krS2 0 2) [0, 2] = 2 / 3 →
        μ 2 (krS2 2 1) [2, 1] = 2 / 3 → ¬ IsConsistentAssessment krForm kr_finite kr_h0 u β μ := by
  refine ⟨⟨krBel_structurallyConsistent u, by norm_num [krBel, krBelH, krW],
    by norm_num [krBel, krBelH, krW], by norm_num [krBel, krBelH, krW]⟩,
    fun β μ hμ h1 h2 h3 hc => ?_⟩
  have key := kr_consistent_identity u hc
  have e : ∀ a b, a ≠ b → μ 2 (krS2 a b) [a, b] + μ 2 (krS2 a b) [b, a] = 1 := fun a b hab => by
    have := (hμ 2 (krS2 a b)).2
    rwa [kr_sum2 _ hab] at this
  have e1 := e 1 0 (by decide)
  have e2 := e 0 2 (by decide)
  have e3 := e 2 1 (by decide)
  rw [h1, h2, h3, show μ 2 (krS2 1 0) [0, 1] = 1 / 3 by linarith,
    show μ 2 (krS2 0 2) [2, 0] = 1 / 3 by linarith,
    show μ 2 (krS2 2 1) [1, 2] = 1 / 3 by linarith] at key
  norm_num at key

/-- **Claim** (O&R, §12.2, p. 228; note to Definition 228.1): different profiles may justify
the beliefs at different information sets, and this is essential. In Example 230.1 the belief
system `krBel` is structurally consistent, but no single behavioral profile reaches every
information set and gives `krBel` by Bayes' rule everywhere (the three beliefs `2/3` would
violate `example_230_1_identity`). -/
theorem claim_12_2_r :
    IsStructurallyConsistent krForm kr_finite kr_h0 u krBel ∧
      ¬ ∃ β : (j : Fin 3) → krForm.InfoSet j → Fin 3 → ℝ, (∀ k, krForm.IsBehavioral k (β k)) ∧
        ∀ j (S : krForm.InfoSet j), 0 < infoReachProb krForm kr_finite kr_h0 u β S ∧
          ∀ h ∈ S.1, krBel j S h = bayesBeliefs krForm kr_finite kr_h0 u β j S h := by
  refine ⟨krBel_structurallyConsistent u, fun hex => ?_⟩
  obtain ⟨β, -, hβ⟩ := hex
  have key := example_230_1_identity u β
  have m := fun a b h (hh : h = [a, b] ∨ h = [b, a]) =>
    (hβ 2 (krS2 a b)).2 h ((kr_mem_S2 a b).mpr hh)
  rw [← m 1 0 [1, 0] (Or.inl rfl), ← m 0 2 [0, 2] (Or.inl rfl), ← m 2 1 [2, 1] (Or.inl rfl),
    ← m 1 0 [0, 1] (Or.inr rfl), ← m 0 2 [2, 0] (Or.inr rfl), ← m 2 1 [1, 2] (Or.inr rfl)]
    at key
  norm_num [krBel, krBelH, krW] at key

end OR.SequentialEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Trembling hand perfect equilibrium of strategic games (O&R, §12.5.1, pp. 246-250)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, opening of §12.5 (pp. 246-247)
and §12.5.1 "Strategic Games" (pp. 247-250). Finite strategic games are MWG's `NormalForm ι A`
with O&R's mixed strategies of project 02 (`MixedStrategy`, `MixedProfile`, `mixedVals`,
`expectedPayoff`, `IsMixedNE`, best responses in the mixed extension `mixedExtGame`).

* **Claim 12.5.b** (`IsCompletelyMixedStrategy`, `claim_12_5_b`): a completely mixed strategy
  gives every action positive probability; it is MWG's `IsTotallyMixed`.
* **Definition 248.1** (`IsTHPE`, `definition_248_1`): `α` is a trembling hand perfect
  equilibrium if some sequence `αᵏ → α` of completely mixed profiles has `αᵢ` a best response to
  `αᵏ₋ᵢ` for every `i` and every `k`. This is the primary definition. Bridges: to MWG's
  perturbed-game Definition 8.F.1 (`isTHPE_iff_isTHP`, through MWG Proposition 8.F.1 after
  claim 12.5.c), to Tirole's limit of `ε`-perfect equilibria (`isTHPE_iff_isTTHP`), and in the
  subspace topology of `MixedProfile A` (`isTHPE_iff_tendsto`).
* **Claim 12.5.c** (`claim_12_5_c`): every trembling hand perfect equilibrium is a mixed strategy
  Nash equilibrium (continuity of expected payoffs).
* **Claim 12.5.d** (`claim_12_5_d`): a game of our own (`thpDGame`) with a trembling hand perfect
  equilibrium that is not a best response to some completely mixed sequence converging to it.
* **Claims 12.5.e-f** (Figure 248.1, `fig248Game`): `(A, A)` and `(C, C)` are Nash equilibria but
  not trembling hand perfect, `(B, B)` is the only trembling hand perfect equilibrium; `A` and
  `C` are weakly dominated (Definition 62.1).
* **Claim 12.5.g** (`claim_12_5_g_not_bestResponse`, `claim_12_5_g`, `claim_12_5_g_pmf`,
  `claim_12_5_g_action`): a weakly dominated strategy is not a best response to a profile of
  completely mixed strategies, so no strategy of a trembling hand perfect equilibrium is weakly
  dominated (MWG's `MixedWeaklyDominated`, O&R's `IsMixedWeaklyDominated` of Exercise 64.2 through
  `mixedWeaklyDominated_iff_isMixedWeaklyDominated`, and actions of Definition 62.1).
* **Proposition 248.2** (`proposition_248_2`, `proposition_248_2_pmf`): in a two-player game a
  profile is trembling hand perfect iff it is a mixed strategy Nash equilibrium in which neither
  player's strategy is weakly dominated (⇒ claims 12.5.c, g; ⇐ MWG's
  `isTHP_of_not_weaklyDominated_two`, the Stiemke step being O&R's Exercise 64.2).
* **Claim 12.5.h** (Figure 249.1, `fig249Game`, equal to MWG's van Damme game `vanDamme`):
  `(B, L, ℓ)` is a Nash equilibrium, none of its actions is weakly dominated, and it is not
  trembling hand perfect; `T` beats `B` by `q + r - 3qr` (`fig249_payoff_diff`).
* **Proposition 249.1** (`proposition_249_1` through MWG Exercise 8.F.3, and
  `proposition_249_1_book` by the book's proof): every finite strategic game has a trembling hand
  perfect equilibrium. **Claim 12.5.i** (`claim_12_5_i`): the limit of Nash equilibria of
  perturbed games whose minimum probabilities tend to zero is trembling hand perfect. Correction:
  the limit is a best response only to the later terms of the sequence; Definition 248.1 asks for
  all `k`, so one passes to a tail (`isTHPE_of_eventually`).
* Claim 12.5.a (the idea of trembles, p. 246-247) is verbal.
-/

namespace OR.SequentialEquilibrium

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames OR.StrategicGames
  OR.MixedCorrelatedEvolutionary OR.Rationalizability Function Filter Topology

variable {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]

/-! ### Completely mixed strategies (claim 12.5.b) -/

/-- **Claim** (O&R, §12.5.1, p. 247). A mixed strategy is *completely mixed* if it assigns
positive probability to each of the player's actions. -/
def IsCompletelyMixedStrategy {T : Type*} [Fintype T] (σ : MixedStrategy T) : Prop := ∀ a, 0 < σ.1 a

/-- **Claim** (O&R, §12.5.1, p. 247). A completely mixed strategy is MWG's totally mixed
strategy (Section 8.F). -/
theorem claim_12_5_b {T : Type*} [Fintype T] (σ : MixedStrategy T) :
    IsCompletelyMixedStrategy σ ↔ IsTotallyMixed σ.1 :=
  ⟨fun h => ⟨σ.2, h⟩, fun h => h.2⟩

/-! ### Definition 248.1 -/

/-- **Definition 248.1** (O&R, p. 248). A *trembling hand perfect equilibrium* of a finite
strategic game is a mixed strategy profile `α` for which some sequence `(αᵏ)` of completely mixed
strategy profiles converges to `α` and, for each player `i`, `αᵢ` is a best response to `αᵏ₋ᵢ`
for all `k`. Convergence is that of the probability vectors (`mixedVals`), i.e. in the subspace
topology (`isTHPE_iff_tendsto`). -/
def IsTHPE (N : NormalForm ι A) (α : MixedProfile A) : Prop :=
  ∃ αs : ℕ → MixedProfile A, (∀ k i, IsCompletelyMixedStrategy (αs k i)) ∧
    Tendsto (fun k => mixedVals (αs k)) atTop (𝓝 (mixedVals α)) ∧
    ∀ i k, α i ∈ (mixedExtGame N).bestResponse i (others (αs k) i)

/-- **Definition 248.1** (O&R, p. 248), unfolded. -/
theorem definition_248_1 (N : NormalForm ι A) (α : MixedProfile A) :
    IsTHPE N α ↔ ∃ αs : ℕ → MixedProfile A, (∀ k i, IsCompletelyMixedStrategy (αs k i)) ∧
      Tendsto (fun k => mixedVals (αs k)) atTop (𝓝 (mixedVals α)) ∧
      ∀ i k, α i ∈ (mixedExtGame N).bestResponse i (others (αs k) i) :=
  Iff.rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Convergence of mixed profiles in the topology of `×ᵢ Δ(Aᵢ)` is convergence of their
probability vectors. -/
theorem tendsto_mixedVals_iff (αs : ℕ → MixedProfile A) (α : MixedProfile A) :
    Tendsto αs atTop (𝓝 α) ↔ Tendsto (fun k => mixedVals (αs k)) atTop (𝓝 (mixedVals α)) := by
  rw [tendsto_pi_nhds, tendsto_pi_nhds]
  exact forall_congr' fun i => tendsto_subtype_rng

/-- **Definition 248.1** (O&R, p. 248), with convergence in the topology of the set of mixed
strategy profiles. -/
theorem isTHPE_iff_tendsto (N : NormalForm ι A) (α : MixedProfile A) :
    IsTHPE N α ↔ ∃ αs : ℕ → MixedProfile A, (∀ k i, IsCompletelyMixedStrategy (αs k i)) ∧
      Tendsto αs atTop (𝓝 α) ∧
      ∀ i k, α i ∈ (mixedExtGame N).bestResponse i (others (αs k) i) := by
  simp only [IsTHPE, tendsto_mixedVals_iff]

/-- Definition 248.1 in MWG's vectors: the right-hand side of MWG Proposition 8.F.1. -/
theorem isTHPE_iff_seq (N : NormalForm ι A) (α : MixedProfile A) :
    IsTHPE N α ↔ ∃ ρ : ℕ → (i : ι) → A i → ℝ, (∀ k i, IsTotallyMixed (ρ k i)) ∧
      Tendsto ρ atTop (𝓝 (mixedVals α)) ∧ ∀ k i, IsBestResponse N i (mixedVals α i) (ρ k) := by
  constructor
  · rintro ⟨αs, hcm, hlim, hbr⟩
    refine ⟨fun k => mixedVals (αs k), fun k i => ⟨(αs k i).2, hcm k i⟩, hlim, fun k i => ?_⟩
    exact (mem_bestResponse_mixedExtGame_iff_isBestResponse N (αs k) i (α i)).1 (hbr i k)
  · rintro ⟨ρ, hρ, hlim, hbr⟩
    refine ⟨fun k i => ⟨ρ k i, (hρ k i).1⟩, fun k i => (hρ k i).2, hlim, fun i k => ?_⟩
    exact (mem_bestResponse_mixedExtGame_iff_isBestResponse N _ i (α i)).2 (hbr k i)

/-! ### Claim 12.5.c: trembling hand perfect equilibria are Nash equilibria -/

/-- **Claim** (O&R, §12.5.1, p. 248). Since each player's expected payoff is continuous in the
other players' mixed strategies, `αᵢ` is a best response to `α₋ᵢ`: every trembling hand perfect
equilibrium is a mixed strategy Nash equilibrium. -/
theorem claim_12_5_c (N : NormalForm ι A) {α : MixedProfile A} (h : IsTHPE N α) :
    IsMixedNE N α := by
  obtain ⟨ρ, -, hlim, hbr⟩ := (isTHPE_iff_seq N α).1 h
  rw [isMixedNE_iff_isMixedNash]
  refine ⟨isMixedProfile_mixedVals α, fun i τ hτ => ?_⟩
  have h1 := tendsto_mixedPayoff_update N i hlim (tendsto_const_nhds (x := τ))
  have h2 := tendsto_mixedPayoff_update N i hlim (tendsto_const_nhds (x := mixedVals α i))
  rw [update_eq_self] at h2
  exact le_of_tendsto_of_tendsto' h1 h2 fun k => (hbr k i).2 τ hτ

/-! ### Bridges to MWG and Tirole -/

/-- **Definition 248.1** (O&R, p. 248) is MWG's normal-form trembling-hand perfection
(Definition 8.F.1, perturbed games): ⇒ by claim 12.5.c and MWG Proposition 8.F.1, ⇐ by MWG
Proposition 8.F.1. -/
theorem isTHPE_iff_isTHP (N : NormalForm ι A) (α : MixedProfile A) :
    IsTHPE N α ↔ IsTHP N (mixedVals α) := by
  constructor
  · intro h
    have hNE := (isMixedNE_iff_isMixedNash N α).1 (claim_12_5_c N h)
    exact (proposition_8_F_1 N hNE).2 ((isTHPE_iff_seq N α).1 h)
  · intro h
    exact (isTHPE_iff_seq N α).2 ((proposition_8_F_1 N h.1).1 h)

/-- An MWG trembling-hand perfect equilibrium is a profile of probability vectors that is an
O&R trembling hand perfect equilibrium. -/
theorem isTHP_iff_exists_isTHPE (N : NormalForm ι A) (σ : (i : ι) → A i → ℝ) :
    IsTHP N σ ↔ ∃ hσ : IsMixedProfile σ, IsTHPE N fun i => ⟨σ i, hσ i⟩ :=
  ⟨fun h => ⟨h.1.1, (isTHPE_iff_isTHP N _).2 h⟩, fun ⟨_, h⟩ => (isTHPE_iff_isTHP N _).1 h⟩

/-- **Definition 248.1** (O&R, p. 248) is Tirole's "trembling hand" perfect equilibrium, a limit
of `ε`-perfect equilibria (Tirole, p. 445), through MWG Definition 8.F.1. -/
theorem isTHPE_iff_isTTHP (N : NormalForm ι A) (α : MixedProfile A) :
    IsTHPE N α ↔ TIO.GameTheoryManual.IsTTHP N (mixedVals α) :=
  (isTHPE_iff_isTHP N α).trans (TIO.GameTheoryManual.isTTHP_iff_isTHP N _).symm

/-- The tail of a sequence: a completely mixed sequence converging to `α` against whose later
terms every `αᵢ` is a best response witnesses Definition 248.1 (pass to the tail). -/
theorem isTHPE_of_eventually (N : NormalForm ι A) {α : MixedProfile A}
    (αs : ℕ → MixedProfile A) (hcm : ∀ k i, IsCompletelyMixedStrategy (αs k i))
    (hlim : Tendsto (fun k => mixedVals (αs k)) atTop (𝓝 (mixedVals α)))
    (hbr : ∀ᶠ k in atTop, ∀ i, α i ∈ (mixedExtGame N).bestResponse i (others (αs k) i)) :
    IsTHPE N α := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 hbr
  exact ⟨fun k => αs (k + K), fun k i => hcm _ i, hlim.comp (tendsto_add_atTop_nat K),
    fun i k => hK (k + K) (Nat.le_add_left K k) i⟩

/-! ### Claim 12.5.g: weakly dominated strategies -/

/-- O&R's weak domination of mixed strategies (Exercise 64.2, probability mass functions) is
MWG's `MixedWeaklyDominated` (probability vectors). -/
theorem mixedWeaklyDominated_iff_isMixedWeaklyDominated (N : NormalForm ι A) (i : ι)
    (β : MixedStrategy (A i)) :
    MixedWeaklyDominated N i β.1 ↔ IsMixedWeaklyDominated N i (vecToPMF β.1 β.2) := by
  classical
  obtain ⟨y₀, -⟩ := mixed_exists_pos β.2
  unfold MixedWeaklyDominated IsMixedWeaklyDominated
  simp only [mixedWeaklyDominates_iff_pure, mixedPayoff_pureProfile_update_mixed,
    mixedValue_eq_sum, vecToPMF_apply_toReal]
  constructor
  · rintro ⟨τ', hτ', h1, s, hs⟩
    refine ⟨vecToPMF τ' hτ', fun b => ?_, others s i, ?_⟩
    · simp only [vecToPMF_apply_toReal]
      simpa only [update_combine] using h1 (combine b y₀)
    · simp only [vecToPMF_apply_toReal, combine_others]
      exact hs
  · rintro ⟨m, h1, b, hb⟩
    refine ⟨pmfToVec m, isMixedStrategy_pmfToVec m, fun s => ?_, combine b y₀, ?_⟩
    · simpa only [combine_others, pmfToVec] using h1 (others s i)
    · simpa only [update_combine, pmfToVec] using hb

/-- **Claim** (O&R, §12.5.1, p. 248). A weakly dominated strategy is not a best response to a
vector of completely mixed strategies. -/
theorem claim_12_5_g_not_bestResponse (N : NormalForm ι A) (α : MixedProfile A)
    (hcm : ∀ j, IsCompletelyMixedStrategy (α j)) (i : ι) (β : MixedStrategy (A i))
    (hβ : MixedWeaklyDominated N i β.1) :
    β ∉ (mixedExtGame N).bestResponse i (others α i) := by
  intro hbr
  obtain ⟨τ', hτ', hdom⟩ := hβ
  have hlt := hdom.lt_of_totallyMixed (ρ := mixedVals α) fun j => ⟨(α j).2, hcm j⟩
  have hle := ((mem_bestResponse_mixedExtGame_iff_isBestResponse N α i β).1 hbr).2 τ' hτ'
  linarith

/-- **Claim** (O&R, §12.5.1, p. 248). Trembling hand perfect equilibrium rules out weakly
dominated strategies: no player's strategy in a trembling hand perfect equilibrium is weakly
dominated. -/
theorem claim_12_5_g (N : NormalForm ι A) {α : MixedProfile A} (h : IsTHPE N α) (i : ι) :
    ¬MixedWeaklyDominated N i (α i).1 := by
  obtain ⟨αs, hcm, -, hbr⟩ := h
  exact fun hd => claim_12_5_g_not_bestResponse N (αs 0) (hcm 0) i (α i) hd (hbr i 0)

/-- **Claim** (O&R, §12.5.1, p. 248), with O&R's weak domination of mixed strategies
(Exercise 64.2). -/
theorem claim_12_5_g_pmf (N : NormalForm ι A) {α : MixedProfile A} (h : IsTHPE N α) (i : ι) :
    ¬IsMixedWeaklyDominated N i (vecToPMF (α i).1 (α i).2) := by
  rw [← mixedWeaklyDominated_iff_isMixedWeaklyDominated]
  exact claim_12_5_g N h i

/-- **Claim** (O&R, §12.5.1, p. 248), for actions: in a trembling hand perfect equilibrium no
weakly dominated action (Definition 62.1) is used with positive probability. -/
theorem claim_12_5_g_action (N : NormalForm ι A) {α : MixedProfile A}
    (h : IsTHPE N α) (i : ι) (x : A i) (hx : IsWeaklyDominated N i x) : (α i).1 x = 0 := by
  classical
  exact proposition_8_F_2_pure N ((isTHPE_iff_isTHP N α).1 h) i x
    ((isWeaklyDominated_iff_mixedWeaklyDominated N i x).1 hx)

/-! ### Proposition 248.2 -/

/-- **Proposition 248.2** (O&R, pp. 248-249). A strategy profile in a finite two-player
strategic game is a trembling hand perfect equilibrium iff it is a mixed strategy Nash
equilibrium and the strategy of neither player is weakly dominated. ⇒ is claims 12.5.c and
12.5.g; ⇐ is MWG's two-player converse of Proposition 8.F.2 (whose key step, that an undominated
`αᵢ` is a best response to a completely mixed strategy of the opponent, is Exercise 64.2). -/
theorem proposition_248_2 (N : NormalForm ι A) {i j : ι} (hij : i ≠ j)
    (htwo : ∀ k, k = i ∨ k = j) (α : MixedProfile A) :
    IsTHPE N α ↔ IsMixedNE N α ∧ ∀ k, ¬MixedWeaklyDominated N k (α k).1 := by
  constructor
  · intro h
    exact ⟨claim_12_5_c N h, claim_12_5_g N h⟩
  · rintro ⟨hNE, hnd⟩
    exact (isTHPE_iff_isTHP N α).2 (isTHP_of_not_weaklyDominated_two N hij htwo
      ((isMixedNE_iff_isMixedNash N α).1 hNE) hnd)

/-- **Proposition 248.2** (O&R, pp. 248-249), with O&R's weak domination of mixed strategies
(Exercise 64.2). -/
theorem proposition_248_2_pmf (N : NormalForm ι A) {i j : ι} (hij : i ≠ j)
    (htwo : ∀ k, k = i ∨ k = j) (α : MixedProfile A) :
    IsTHPE N α ↔
      IsMixedNE N α ∧ ∀ k, ¬IsMixedWeaklyDominated N k (vecToPMF (α k).1 (α k).2) := by
  simp only [proposition_248_2 N hij htwo α, mixedWeaklyDominated_iff_isMixedWeaklyDominated]

/-! ### Proposition 249.1 and its proof (claim 12.5.i) -/

/-- **Proposition 249.1** (O&R, p. 249). Every finite strategic game (nonempty action sets) has
a trembling hand perfect equilibrium; through MWG Exercise 8.F.3 (Selten's theorem). -/
theorem proposition_249_1 [∀ i, Nonempty (A i)] (N : NormalForm ι A) : ∃ α, IsTHPE N α := by
  obtain ⟨σ, hσ⟩ := exercise_8_F_3 N
  obtain ⟨_, h⟩ := (isTHP_iff_exists_isTHPE N σ).1 hσ
  exact ⟨_, h⟩

/-- **Claim** (O&R, §12.5.1, pp. 249-250), the proof of Proposition 249.1: let `εᵏ` be
perturbations (each action `a` of `i` played with probability at least `εᵏᵢ(a) > 0`) with
`εᵏ → 0`, and `σᵏ` a Nash equilibrium of the `k`-th perturbed game. If `σᵏ → α`, then `α` is
trembling hand perfect. (Each action in the support of `αᵢ` is eventually played with more than
its minimum probability, hence is a best response to `σᵏ`; so `αᵢ` is a best response to `σᵏ`
only for all large `k`, and the witnessing sequence is a tail of `(σᵏ)`.) -/
theorem claim_12_5_i (N : NormalForm ι A) {ε : ℕ → (i : ι) → A i → ℝ}
    {σs : ℕ → (i : ι) → A i → ℝ} {α : MixedProfile A} (hε : ∀ k, IsPerturbation (ε k))
    (hε0 : ∀ i a, Tendsto (fun k => ε k i a) atTop (𝓝 0))
    (hNE : ∀ k, IsPerturbedNash N (ε k) (σs k)) (hlim : Tendsto σs atTop (𝓝 (mixedVals α))) :
    IsTHPE N α := by
  classical
  have hev : ∀ᶠ k in atTop, ∀ i a, 0 < (α i).1 a → ε k i a < σs k i a := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro a
    by_cases ha : 0 < (α i).1 a
    · have h1 : Tendsto (fun k => σs k i a - ε k i a) atTop (𝓝 ((α i).1 a - 0)) :=
        (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim i) a).sub (hε0 i a)
      rw [sub_zero] at h1
      filter_upwards [h1.eventually (lt_mem_nhds ha)] with k hk _
      linarith
    · exact Eventually.of_forall fun k h => absurd h ha
  refine isTHPE_of_eventually N
    (fun k i => ⟨σs k i, isMixedStrategy_of_mem_perturbedSet (hε k) ((hNE k).1 i)⟩)
    (fun k i => (isTotallyMixed_of_perturbedNash (hε k) (hNE k) i).2) hlim ?_
  filter_upwards [hev] with k hk i
  rw [mem_bestResponse_mixedExtGame_iff_isBestResponse, isBestResponse_iff_support N i (α i).2]
  intro a ha b
  by_contra hlt
  push Not at hlt
  have := perturbedNash_eq_of_not_best (hNE k) i hlt
  linarith [hk i a ha]

/-- **Proposition 249.1** (O&R, p. 249), by the book's proof: the uniformly perturbed games have
Nash equilibria (Proposition 20.3, here through MWG's `exists_perturbedNash`), a subsequence
converges by compactness, and its limit is trembling hand perfect (claim 12.5.i). -/
theorem proposition_249_1_book [∀ i, Nonempty (A i)] (N : NormalForm ι A) :
    ∃ α, IsTHPE N α := by
  choose σs hσs using fun n => exists_perturbedNash N (isPerturbation_uniformTremble (S := A) n)
  have hK : IsCompact (Set.pi Set.univ fun i => mixedExtension (A i)) :=
    isCompact_univ_pi fun i => isCompact_mixedExtension (A i)
  have hmem : ∀ n, σs n ∈ Set.pi Set.univ fun i => mixedExtension (A i) := fun n i _ =>
    isMixedStrategy_of_mem_perturbedSet (isPerturbation_uniformTremble n) ((hσs n).1 i)
  obtain ⟨σ, hσK, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  exact ⟨fun i => ⟨σ i, hσK i (Set.mem_univ i)⟩,
    claim_12_5_i N (ε := fun n => uniformTremble A (φ n)) (σs := σs ∘ φ)
      (fun n => isPerturbation_uniformTremble _)
      (fun i a => (tendsto_uniformTremble i a).comp hφ.tendsto_atTop) (fun n => hσs (φ n)) hlim⟩

/-! ### Figure 248.1 (claims 12.5.e and 12.5.f) -/

/-- Player 1's payoffs in Figure 248.1 (rows and columns `A, B, C` are `0, 1, 2`). -/
def fig248U₁ : Fin 3 → Fin 3 → ℝ := ![![0, 0, 0], ![0, 1, 2], ![0, 0, 2]]

/-- Player 2's payoffs in Figure 248.1. -/
def fig248U₂ : Fin 3 → Fin 3 → ℝ := ![![0, 0, 0], ![0, 1, 0], ![0, 2, 2]]

/-- **Figure 248.1** (O&R, p. 248). A two-player game with actions `A, B, C` (`0, 1, 2`). -/
def fig248Game : NormalForm (Fin 2) (S2 3 3) := bimatrix fig248U₁ fig248U₂

/-- The pure profile `(a, b)` of Figure 248.1 as a profile of degenerate mixed strategies. -/
def fig248Pure (a b : Fin 3) : MixedProfile (S2 3 3) := fun i => degenerate (pp a b i)

/-- In Figure 248.1, `B` weakly dominates `A` and `C` for player 1. -/
theorem fig248_dom_zero : WeaklyDominates fig248Game 0 (1 : Fin 3) (0 : Fin 3) ∧
    WeaklyDominates fig248Game 0 (1 : Fin 3) (2 : Fin 3) := by
  refine ⟨(bimatrix_weaklyDominates_zero_iff _ _ _ _).2 ⟨fun b => ?_, 1, ?_⟩,
    (bimatrix_weaklyDominates_zero_iff _ _ _ _).2 ⟨fun b => ?_, 1, ?_⟩⟩ <;>
    first | (fin_cases b <;> norm_num [fig248U₁]) | norm_num [fig248U₁]

/-- In Figure 248.1, `B` weakly dominates `A` and `C` for player 2. -/
theorem fig248_dom_one : WeaklyDominates fig248Game 1 (1 : Fin 3) (0 : Fin 3) ∧
    WeaklyDominates fig248Game 1 (1 : Fin 3) (2 : Fin 3) := by
  refine ⟨(bimatrix_weaklyDominates_one_iff _ _ _ _).2 ⟨fun a => ?_, 1, ?_⟩,
    (bimatrix_weaklyDominates_one_iff _ _ _ _).2 ⟨fun a => ?_, 1, ?_⟩⟩ <;>
    first | (fin_cases a <;> norm_num [fig248U₂]) | norm_num [fig248U₂]

/-- **Claim** (O&R, §12.5.1, p. 248). In Figure 248.1 the actions `A` and `C` of each player are
weakly dominated (Definition 62.1, by `B`), yet `(A, A)` and `(C, C)` are Nash equilibria: the
notion of Nash equilibrium does not rule out weakly dominated actions. -/
theorem claim_12_5_f :
    IsWeaklyDominated fig248Game 0 (0 : Fin 3) ∧ IsWeaklyDominated fig248Game 0 (2 : Fin 3) ∧
      IsWeaklyDominated fig248Game 1 (0 : Fin 3) ∧ IsWeaklyDominated fig248Game 1 (2 : Fin 3) ∧
      IsMixedNE fig248Game (fig248Pure 0 0) ∧ IsMixedNE fig248Game (fig248Pure 2 2) := by
  obtain ⟨h0A, h0C⟩ := fig248_dom_zero
  obtain ⟨h1A, h1C⟩ := fig248_dom_one
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (isWeaklyDominated_iff_mixedWeaklyDominated _ _ _).2
      ⟨_, isMixedStrategy_pureMixed _, mixedWeaklyDominates_pureMixed h0A⟩
  · exact (isWeaklyDominated_iff_mixedWeaklyDominated _ _ _).2
      ⟨_, isMixedStrategy_pureMixed _, mixedWeaklyDominates_pureMixed h0C⟩
  · exact (isWeaklyDominated_iff_mixedWeaklyDominated _ _ _).2
      ⟨_, isMixedStrategy_pureMixed _, mixedWeaklyDominates_pureMixed h1A⟩
  · exact (isWeaklyDominated_iff_mixedWeaklyDominated _ _ _).2
      ⟨_, isMixedStrategy_pureMixed _, mixedWeaklyDominates_pureMixed h1C⟩
  · refine (claim_3_1_e _ _).1 ((StrategicGame.isNashEquilibrium_ofPayoff_iff _ _).2
      ((bimatrix_isNash_iff _ _ _ _).2 ⟨fun a => ?_, fun b => ?_⟩))
    · fin_cases a <;> norm_num [fig248U₁]
    · fin_cases b <;> norm_num [fig248U₂]
  · refine (claim_3_1_e _ _).1 ((StrategicGame.isNashEquilibrium_ofPayoff_iff _ _).2
      ((bimatrix_isNash_iff _ _ _ _).2 ⟨fun a => ?_, fun b => ?_⟩))
    · fin_cases a <;> norm_num [fig248U₁]
    · fin_cases b <;> norm_num [fig248U₂]

/-- Figure 248.1: every trembling hand perfect equilibrium is `(B, B)` (it uses no weakly
dominated action, claim 12.5.g). -/
theorem fig248_eq_of_isTHPE {α : MixedProfile (S2 3 3)} (h : IsTHPE fig248Game α) :
    α = fig248Pure 1 1 := by
  obtain ⟨h0A, h0C, h1A, h1C, -⟩ := claim_12_5_f
  have a0 := claim_12_5_g_action fig248Game h 0 _ h0A
  have c0 := claim_12_5_g_action fig248Game h 0 _ h0C
  have a1 := claim_12_5_g_action fig248Game h 1 _ h1A
  have c1 := claim_12_5_g_action fig248Game h 1 _ h1C
  have s0 : (α 0).1 (0 : Fin 3) + (α 0).1 (1 : Fin 3) + (α 0).1 (2 : Fin 3) = 1 :=
    (Fin.sum_univ_three (fun x : Fin 3 => (α 0).1 x)).symm.trans (α 0).2.2
  have s1 : (α 1).1 (0 : Fin 3) + (α 1).1 (1 : Fin 3) + (α 1).1 (2 : Fin 3) = 1 :=
    (Fin.sum_univ_three (fun x : Fin 3 => (α 1).1 x)).symm.trans (α 1).2.2
  have e0 : α 0 = degenerate (1 : Fin 3) := by
    apply Subtype.ext
    funext x
    change Fin 3 at x
    fin_cases x <;> simp [degenerate, pureMixed] at a0 c0 s0 ⊢ <;> linarith
  have e1 : α 1 = degenerate (1 : Fin 3) := by
    apply Subtype.ext
    funext x
    change Fin 3 at x
    fin_cases x <;> simp [degenerate, pureMixed] at a1 c1 s1 ⊢ <;> linarith
  funext i
  fin_cases i
  · exact e0
  · exact e1

/-- **Claim** (O&R, §12.5.1, p. 248). Not all Nash equilibria are trembling hand perfect: in
Figure 248.1, `(A, A)` and `(C, C)` are Nash equilibria but not trembling hand perfect, and
`(B, B)` is the only trembling hand perfect equilibrium. -/
theorem claim_12_5_e :
    IsMixedNE fig248Game (fig248Pure 0 0) ∧ IsMixedNE fig248Game (fig248Pure 2 2) ∧
      ¬IsTHPE fig248Game (fig248Pure 0 0) ∧ ¬IsTHPE fig248Game (fig248Pure 2 2) ∧
      ∀ α, IsTHPE fig248Game α ↔ α = fig248Pure 1 1 := by
  obtain ⟨-, -, -, -, hA, hC⟩ := claim_12_5_f
  have hne : ∀ i, Nonempty (S2 3 3 i) := fun i => by fin_cases i <;> exact ⟨(0 : Fin 3)⟩
  have hB : IsTHPE fig248Game (fig248Pure 1 1) := by
    obtain ⟨β, hβ⟩ := proposition_249_1 fig248Game
    rwa [fig248_eq_of_isTHPE hβ] at hβ
  have hdiff : ∀ a : Fin 3, a ≠ 1 → fig248Pure a a ≠ fig248Pure 1 1 := by
    intro a ha he
    exact ha (degenerate_injective (congrFun he 0))
  refine ⟨hA, hC, fun h => hdiff 0 (by decide) (fig248_eq_of_isTHPE h),
    fun h => hdiff 2 (by decide) (fig248_eq_of_isTHPE h), fun α => ⟨fig248_eq_of_isTHPE, ?_⟩⟩
  rintro rfl
  exact hB

/-! ### Claim 12.5.d: one sequence, not all sequences -/

/-- Player 1's payoffs in our example for claim 12.5.d (rows `T, B, X` are `0, 1, 2`; columns
`L, M, R` are `0, 1, 2`): `T` pays `1` against `M`, `B` pays `1` against `R`, `X` pays `-1`. -/
def thpDU₁ : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![0, 0, 1], ![-1, -1, -1]]

/-- Player 2's payoffs in the example for claim 12.5.d: identically `0`. -/
def thpDU₂ : Fin 3 → Fin 3 → ℝ := fun _ _ => 0

/-- The game of our example for claim 12.5.d (project 01's two-player table). -/
def thpDGame : NormalForm (Fin 2) (fun _ => Fin 3) := payoffTable thpDU₁ thpDU₂

/-- The profile `(T, L)` of the example for claim 12.5.d. -/
def thpDEq : MixedProfile (fun _ : Fin 2 => Fin 3) := fun _ => degenerate 0

/-- The trembles `εₖ = 1 / (4 (k + 1))`. -/
noncomputable def thpDTremble (k : ℕ) : ℝ := 1 / (4 * ((k : ℝ) + 1))

theorem thpDTremble_pos (k : ℕ) : 0 < thpDTremble k := by
  unfold thpDTremble
  positivity

theorem thpDTremble_le (k : ℕ) : thpDTremble k ≤ 1 / 4 := by
  unfold thpDTremble
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [k.cast_nonneg (α := ℝ)]

theorem tendsto_thpDTremble : Tendsto thpDTremble atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 4)
  rw [mul_zero] at h
  refine h.congr fun k => ?_
  unfold thpDTremble
  rw [one_div_mul_one_div]

/-- The completely mixed profiles `((1 - 2εₖ, εₖ, εₖ), (1 - 3εₖ, εₖ, 2εₖ))`. -/
noncomputable def thpDVec (k : ℕ) : Fin 2 → Fin 3 → ℝ :=
  ![![1 - 2 * thpDTremble k, thpDTremble k, thpDTremble k],
    ![1 - 3 * thpDTremble k, thpDTremble k, 2 * thpDTremble k]]

theorem isMixedProfile_thpDVec (k : ℕ) : IsMixedProfile (thpDVec k) := by
  have h := thpDTremble_pos k
  have h' := thpDTremble_le k
  intro i
  refine ⟨fun a => ?_, ?_⟩
  · fin_cases i <;> fin_cases a <;> simp [thpDVec] <;> linarith
  · fin_cases i <;> simp [thpDVec, Fin.sum_univ_three] <;> ring

/-- The sequence `thpDVec` as O&R mixed profiles. -/
noncomputable def thpDSeq (k : ℕ) : MixedProfile (fun _ : Fin 2 => Fin 3) :=
  fun i => ⟨thpDVec k i, isMixedProfile_thpDVec k i⟩

/-- **Claim** (O&R, §12.5.1, p. 248). Definition 248.1 requires each `αᵢ` to be a best response
to *some* sequence of completely mixed profiles converging to `α` (the same sequence for all
players), not to all of them. In our example `thpDGame` (player 1 gets `1` from `(T, M)` and from
`(B, R)`, `-1` from `X`, `0` otherwise; player 2 is indifferent), `(T, L)` is trembling hand
perfect, but `T` is not a best response to any term of the completely mixed sequence
`((1 - 2εₖ, εₖ, εₖ), (1 - 3εₖ, εₖ, 2εₖ)) → (T, L)`. -/
theorem claim_12_5_d :
    IsTHPE thpDGame thpDEq ∧ (∀ k i, IsCompletelyMixedStrategy (thpDSeq k i)) ∧
      Tendsto (fun k => mixedVals (thpDSeq k)) atTop (𝓝 (mixedVals thpDEq)) ∧
      ∀ k, thpDEq 0 ∉ (mixedExtGame thpDGame).bestResponse 0 (others (thpDSeq k) 0) := by
  refine ⟨?_, fun k i a => ?_, ?_, fun k hbr => ?_⟩
  · have htwo : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k => by fin_cases k <;> simp
    refine (proposition_248_2 thpDGame (by decide : (0 : Fin 2) ≠ 1) htwo thpDEq).2
      ⟨(claim_3_1_e _ (fun _ => 0)).1 ((StrategicGame.isNashEquilibrium_ofPayoff_iff _ _).2
        fun i t => ?_), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · fin_cases i <;> fin_cases t <;> simp [thpDGame, payoffTable, thpDU₁, thpDU₂, Function.update]
    · rintro ⟨τ, hτ, hdom⟩
      obtain ⟨hle, s, hs⟩ := (mixedWeaklyDominates_iff_pure _ _ _ _).1 hdom
      have hM := hle fun _ => 1
      simp only [mixedPayoff_pureProfile_update_mixed] at hM hs
      have hs3 : τ 0 + τ 1 + τ 2 = 1 := (Fin.sum_univ_three τ).symm.trans hτ.2
      have h1 := hτ.1 1
      have h2 := hτ.1 2
      simp [Fin.sum_univ_three, thpDGame, payoffTable, thpDU₁, thpDEq, pureMixed,
        Function.update] at hM
      have hs' : s = Function.update (fun _ => s 1) 0 (s 0) := by
        funext j
        fin_cases j <;> rfl
      rw [hs'] at hs
      generalize s 1 = b at hs
      fin_cases b <;>
        simp [Fin.sum_univ_three, thpDGame, payoffTable, thpDU₁, thpDEq, pureMixed, Function.update]
          at hs <;> linarith
    · rintro ⟨τ, -, hdom⟩
      obtain ⟨-, s, hs⟩ := (mixedWeaklyDominates_iff_pure _ _ _ _).1 hdom
      simp [mixedPayoff_pureProfile_update_mixed, thpDGame, payoffTable, thpDU₂] at hs
  · have h := thpDTremble_pos k
    have h' := thpDTremble_le k
    fin_cases i <;> fin_cases a <;> simp [thpDSeq, thpDVec] <;> linarith
  · change Tendsto thpDVec atTop (𝓝 fun _ => pureMixed 0)
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro a
    have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_thpDTremble.const_mul 3)
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_thpDTremble.const_mul 2)
    fin_cases i <;> fin_cases a <;>
      first
      | simpa [thpDVec, pureMixed] using tendsto_thpDTremble
      | simpa [thpDVec, pureMixed] using h2
      | simpa [thpDVec, pureMixed] using h3
      | simpa [thpDVec, pureMixed] using tendsto_thpDTremble.const_mul 2
  · have h :=
      (mem_bestResponse_mixedExtGame_iff thpDGame (thpDSeq k) 0 (thpDEq 0)).1 hbr (degenerate 1)
    change expectedPayoff (payoffTable thpDU₁ thpDU₂) (update (thpDSeq k) 0 (degenerate 1)) 0 ≤
      expectedPayoff (payoffTable thpDU₁ thpDU₂) (update (thpDSeq k) 0 (degenerate 0)) 0 at h
    rw [expectedPayoff_payoffTable_dev_zero, expectedPayoff_payoffTable_dev_zero] at h
    simp [Fin.sum_univ_three, thpDU₁, thpDSeq, thpDVec] at h
    linarith [thpDTremble_pos k]

/-! ### Figure 249.1 (claim 12.5.h) -/

/-- The payoffs of Figure 249.1, `fig249U i x y z` for player `i` when player 1 chooses row
`x ∈ {T, B}`, player 2 column `y ∈ {L, R}` and player 3 matrix `z ∈ {ℓ, r}` (each `0, 1`). -/
def fig249U : Fin 3 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
  ![![![![1, 1], ![1, 0]], ![![1, 0], ![0, 1]]],
    ![![![1, 1], ![0, 0]], ![![1, 1], ![0, 0]]],
    ![![![1, 0], ![1, 0]], ![![1, 0], ![1, 0]]]]

/-- **Figure 249.1** (O&R, p. 249). A three-player game. -/
def fig249Game : NormalForm (Fin 3) (fun _ => Fin 2) where
  payoff i s := fig249U i (s 0) (s 1) (s 2)

/-- Figure 249.1 is van Damme's game of MWG Exercise 8.F.2 (`T, B` = `U, D`; `ℓ, r` =
`B₁, B₂`). -/
theorem fig249Game_eq_vanDamme : fig249Game = vanDamme := by
  unfold fig249Game vanDamme
  congr 1
  funext i s
  generalize s 0 = x
  generalize s 1 = y
  generalize s 2 = z
  fin_cases i <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [fig249U, vdU₁]

/-- The profile `(B, L, ℓ)` of Figure 249.1. -/
def fig249BLl : MixedProfile (fun _ : Fin 3 => Fin 2) := fun i => degenerate (p3 1 0 0 i)

/-- Figure 249.1: player 1's payoff to `T` minus her payoff to `B` is `q + r - 3qr`, where `q`
and `r` are the probabilities that players 2 and 3 assign to `R` and `r`. -/
theorem fig249_payoff_diff (α : MixedProfile (fun _ : Fin 3 => Fin 2)) :
    expectedPayoff fig249Game (update α 0 (degenerate 0)) 0 -
        expectedPayoff fig249Game (update α 0 (degenerate 1)) 0 =
      (α 1).1 1 + (α 2).1 1 - 3 * ((α 1).1 1 * (α 2).1 1) := by
  have h1 : (α 1).1 0 + (α 1).1 1 = 1 := (Fin.sum_univ_two _).symm.trans (α 1).2.2
  have h2 : (α 2).1 0 + (α 2).1 1 = 1 := (Fin.sum_univ_two _).symm.trans (α 2).2.2
  rw [expectedPayoff_update, expectedPayoff_update, fig249Game_eq_vanDamme, degenerate_val,
    degenerate_val, mixedPayoff_three, mixedPayoff_three]
  simp [Fin.sum_univ_two, vanDamme, p3, vdU₁, mixedVals]
  linear_combination (α 2).1 1 * h1 + (α 1).1 1 * h2

/-- **Claim** (O&R, §12.5.1, p. 249). Proposition 248.2 fails for three players: in Figure 249.1,
`(B, L, ℓ)` is a Nash equilibrium in which no player's action is weakly dominated
(Definition 62.1), but it is not trembling hand perfect: player 1's payoff to `T` exceeds her
payoff to `B` whenever players 2 and 3 assign small enough positive probabilities `q`, `r` to `R`
and `r` (`0 < q, r < 1/3`). -/
theorem claim_12_5_h :
    IsMixedNE fig249Game fig249BLl ∧ ¬IsWeaklyDominated fig249Game 0 (1 : Fin 2) ∧
      ¬IsWeaklyDominated fig249Game 1 (0 : Fin 2) ∧ ¬IsWeaklyDominated fig249Game 2 (0 : Fin 2) ∧
      ¬IsTHPE fig249Game fig249BLl ∧
      ∀ α : MixedProfile (fun _ : Fin 3 => Fin 2), 0 < (α 1).1 1 → (α 1).1 1 < 1 / 3 →
        0 < (α 2).1 1 → (α 2).1 1 < 1 / 3 →
        expectedPayoff fig249Game (update α 0 (degenerate 1)) 0 <
          expectedPayoff fig249Game (update α 0 (degenerate 0)) 0 := by
  obtain ⟨u0, u1, u2⟩ := exercise_8_F_2_undominated
  refine ⟨?_, ?_, ?_, ?_, ?_, fun α hq hq' hr hr' => ?_⟩
  · rw [fig249Game_eq_vanDamme]
    exact (claim_3_1_e _ _).1 ((StrategicGame.isNashEquilibrium_ofPayoff_iff _ _).2
      exercise_8_F_2_nash.1)
  · rwa [fig249Game_eq_vanDamme, isWeaklyDominated_iff_mixedWeaklyDominated]
  · rwa [fig249Game_eq_vanDamme, isWeaklyDominated_iff_mixedWeaklyDominated]
  · rwa [fig249Game_eq_vanDamme, isWeaklyDominated_iff_mixedWeaklyDominated]
  · rw [isTHPE_iff_isTHP, fig249Game_eq_vanDamme]
    unfold fig249BLl
    rw [mixedVals_degenerate]
    exact exercise_8_F_2
  · have h := fig249_payoff_diff α
    nlinarith [mul_pos hq hr]

end OR.SequentialEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Trembling hand perfect equilibrium of extensive games (O&R, §12.5.2, pp. 250-253)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.5.2 "Extensive Games"
(pp. 250-253): the general results. Games are project 10's finite extensive games with imperfect
information (`ImperfectGameForm`); `T = F.toMWG hfin h0 u` is the MWG tree of the game, and the
agent strategic form is MWG's agent normal form `agentNF T` (one agent per information set of a
player, with its owner's payoff).

* **Claim 12.5.m** (pp. 250-251): `behavOfAgent` and `agentOfBehav` translate mixed profiles of
  the agent strategic form and behavioral profiles into each other; `claim_12_5_m`: they are
  inverse bijections and each agent's payoff is its owner's expected payoff (no
  absent-mindedness; MWG's `agentNF_mixedPayoff`).
* **Definition 251.1**: `IsTHPExt` (a behavioral profile corresponding to a trembling hand perfect
  equilibrium of the agent strategic form in the sense of Definition 248.1, `IsTHPE`);
  `definition_251_1`: it is MWG's Definition 9.BB.1 (`IsEFTHP`) on `T`; `isTHPExt_iff_seq`: the
  unfolded form with completely mixed behavioral profiles `βᵏ → β` and agent best responses
  (`agentUpdate`, `IsActionDist`).
* **Proposition 251.2**: `proposition_251_2` (MWG's `isSequentialEq_of_isEFTHP` through the
  bridges), with chance moves of full support (`ChanceFullSupport`).
* **Corollary 253.2**: `corollary_253_2_thp` (existence of a trembling hand perfect equilibrium,
  no hypothesis; MWG's `exists_isEFTHP`), `corollary_253_2` (and a sequential equilibrium, with
  perfect recall and chance moves of full support).
* **Claim 12.5.o** (p. 251): `claim_12_5_o`, every Nash equilibrium under which all information
  sets are reached (as in a game with simultaneous moves) is the profile of a sequential
  equilibrium (MWG version `isSequentialEq_of_isNashB_of_reached`: Proposition 9.C.1 and
  consistency along uniform trembles `trembleUniform`).
* Tools for the examples: `agentUpdate_self`, `agentUpdate_of_ne_set`, `agentUpdate_of_ne`,
  `agent_zero_of_lt`, `agent_br_of_support`, `isActionDist_pure`, `two_action_zero`,
  `ofLists_noAbsentMindedness`, `ofLists_hasPerfectRecall`, `ofChance_hasPerfectRecall`,
  `chanceFullSupport_of_noChance`, `ofChance_isBeliefs_one`.

## Departures

* Proposition 251.2 and the sequential-equilibrium part of Corollary 253.2 assume chance moves of
  full support (see `TremblingExtensive2` for the counterexamples and docs/corrections.md).
* Claim 12.5.o is stated with the hypothesis that every information set (and every history of
  chance) is reached with positive probability; in a game with simultaneous moves this holds.
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation MWG.NoncooperativeGames
  MWG.NoncooperativeGames.ExtensiveForm MWG.SimultaneousMoveGames MWG.DynamicGames
  OR.MixedCorrelatedEvolutionary Function Filter Topology

/-! ### The agent strategic form of a MWG tree -/

variable {A I H : Type*} [DecidableEq A] [Fintype A] [DecidableEq I] [DecidableEq H]
  [Fintype H]

/-- A probability distribution on the choices available at the information set `k`. -/
def IsMoveDist (G : ExtensiveForm I A H) (k : H) (d : A → ℝ) : Prop :=
  (∀ a, 0 ≤ d a) ∧ (∀ a, a ∉ G.avail k → d a = 0) ∧ ∑ a ∈ G.avail k, d a = 1

/-- The mixed strategy of agent `ag` (a vector on its pure strategies, which are the choices at
its information set) given by the move probabilities `d`. -/
def agentMixedOfMoves (G : ExtensiveForm I A H) (ag : Agent G) (d : A → ℝ) :
    (agentForm G).PureStrategy ag → ℝ :=
  fun s => d (s (agentSelf G ag)).1

/-- The mixed profile of the agent normal form read off the moves `f` at the agents' sets. -/
def agentMixedOf (G : ExtensiveForm I A H) (f : H → A → ℝ) :
    (ag : Agent G) → (agentForm G).PureStrategy ag → ℝ :=
  fun ag => agentMixedOfMoves G ag (f ag.1)

/-- The move probabilities at its information set of a mixed strategy `τ` of agent `ag`. -/
def agentMoves (G : ExtensiveForm I A H) (ag : Agent G)
    (τ : (agentForm G).PureStrategy ag → ℝ) : A → ℝ :=
  fun a => if ha : a ∈ G.avail ag.1 then τ (agentPure G ag ⟨a, ha⟩) else 0

omit [Fintype A] [DecidableEq I] [DecidableEq H] [Fintype H] in
theorem agentMoves_agentMixedOfMoves (G : ExtensiveForm I A H) (ag : Agent G) {d : A → ℝ}
    (hd : ∀ a, a ∉ G.avail ag.1 → d a = 0) : agentMoves G ag (agentMixedOfMoves G ag d) = d := by
  funext a
  unfold agentMoves
  split_ifs with ha
  · rfl
  · exact (hd a ha).symm

omit [Fintype A] [DecidableEq I] [DecidableEq H] [Fintype H] in
theorem agentMixedOfMoves_agentMoves (G : ExtensiveForm I A H) (ag : Agent G)
    (τ : (agentForm G).PureStrategy ag → ℝ) :
    agentMixedOfMoves G ag (agentMoves G ag τ) = τ := by
  funext s
  have hm : (s (agentSelf G ag)).1 ∈ G.avail ag.1 := (s (agentSelf G ag)).2
  unfold agentMixedOfMoves agentMoves
  simp only [hm, ↓reduceDIte]
  exact congrArg τ ((agentEquiv G ag).right_inv s)

omit [DecidableEq A] [Fintype A] [DecidableEq I] in
theorem isMixedStrategy_agentMixedOfMoves (G : ExtensiveForm I A H) (ag : Agent G)
    {d : A → ℝ} (hd : IsMoveDist G ag.1 d) : IsMixedStrategy (agentMixedOfMoves G ag d) := by
  refine ⟨fun s => hd.1 _, ?_⟩
  calc ∑ s, agentMixedOfMoves G ag d s
      = ∑ x, agentMixedOfMoves G ag d (agentEquiv G ag x) :=
        (Equiv.sum_comp (agentEquiv G ag) _).symm
    _ = ∑ x : {a // a ∈ G.avail ag.1}, d x.1 := rfl
    _ = 1 := by rw [Finset.sum_coe_sort]; exact hd.2.2

omit [Fintype A] [DecidableEq I] in
theorem isMoveDist_agentMoves (G : ExtensiveForm I A H) (ag : Agent G)
    {τ : (agentForm G).PureStrategy ag → ℝ} (hτ : IsMixedStrategy τ) :
    IsMoveDist G ag.1 (agentMoves G ag τ) := by
  refine ⟨fun a => ?_, fun a ha => ?_, ?_⟩
  · unfold agentMoves
    split_ifs
    · exact hτ.1 _
    · exact le_rfl
  · unfold agentMoves
    simp only [ha, ↓reduceDIte]
  · rw [← hτ.2, ← Equiv.sum_comp (agentEquiv G ag), ← Finset.sum_coe_sort]
    refine Fintype.sum_congr _ _ fun a => ?_
    unfold agentMoves
    simp only [a.2, ↓reduceDIte]
    rfl

omit [Fintype A] [DecidableEq I] [Fintype H] in
/-- The agent profile of `σ` with agent `ag` switched to `τ`. -/
theorem assemble_agentProfile_update' (G : ExtensiveForm I A H)
    (σ : (ag : Agent G) → (agentForm G).PureStrategy ag → ℝ) (ag : Agent G)
    (τ : (agentForm G).PureStrategy ag → ℝ) :
    G.assemble (agentProfile G (Function.update σ ag τ)) =
      Function.update (G.assemble (agentProfile G σ)) ag.1 (agentMoves G ag τ) := by
  funext k a
  by_cases hk : k = ag.1
  · subst hk
    rw [Function.update_self, assemble_agentProfile_apply, Function.update_self]
    rfl
  · rw [Function.update_of_ne hk]
    cases hp : G.player k with
    | none => rw [G.assemble_of_none _ hp, G.assemble_of_none _ hp]
    | some j =>
      have hne : G.player k ≠ none := by rw [hp]; simp
      have hag : (⟨k, hne⟩ : Agent G) ≠ ag := fun h => hk (congrArg Subtype.val h)
      rw [G.assemble_of_some _ hp, G.assemble_of_some _ hp]
      simp [agentProfile, hne, agentBeh, Function.update_of_ne hag]

omit [Fintype A] [DecidableEq I] [DecidableEq H] [Fintype H] in
/-- The agent profile of the agent mixed profile read off `f` has the moves of `f` at every
personal information set. -/
theorem assemble_agentProfile_agentMixedOf (G : ExtensiveForm I A H) {f : H → A → ℝ}
    (hf : ∀ k, G.player k ≠ none → ∀ a, a ∉ G.avail k → f k a = 0) {k : H}
    (hk : G.player k ≠ none) : G.assemble (agentProfile G (agentMixedOf G f)) k = f k := by
  funext a
  rw [assemble_agentProfile_apply G _ ⟨k, hk⟩ a]
  split_ifs with ha
  · rfl
  · exact (hf k hk a ha).symm

omit [Fintype A] [DecidableEq I] [DecidableEq H] [Fintype H] in
/-- Reading off the moves of an agent profile gives back the agent mixed profile. -/
theorem agentMixedOf_assemble_agentProfile (G : ExtensiveForm I A H)
    (σ : (ag : Agent G) → (agentForm G).PureStrategy ag → ℝ) :
    agentMixedOf G (G.assemble (agentProfile G σ)) = σ := by
  funext ag
  have e : G.assemble (agentProfile G σ) ag.1 = agentMoves G ag (σ ag) := by
    funext a
    rw [assemble_agentProfile_apply]
    rfl
  rw [agentMixedOf, e, agentMixedOfMoves_agentMoves]

omit [DecidableEq I] in
/-- **Appendix 9.B** (MWG, p. 299). Best responses of an agent in the agent normal form: the
agent's mixed payoff after switching to `τ` is the owner's payoff when the moves at the agent's
set are replaced by those of `τ` (no absent-mindedness). -/
theorem agentNF_mixedPayoff_update (G : ExtensiveForm I A H)
    (hNA : G.NoAbsentMindedness) {σ : (ag : Agent G) → (agentForm G).PureStrategy ag → ℝ}
    (hσ : ∀ ag, IsMixedStrategy (σ ag)) (ag : Agent G)
    {τ : (agentForm G).PureStrategy ag → ℝ} (hτ : IsMixedStrategy τ) :
    (agentNF G).mixedPayoff (Function.update σ ag τ) ag =
      cont G (Function.update (G.assemble (agentProfile G σ)) ag.1 (agentMoves G ag τ)) []
        (owner G ag) := by
  have hm : ∀ ag', IsMixedStrategy (Function.update σ ag τ ag') := by
    intro ag'
    by_cases h : ag' = ag
    · subst h
      rw [Function.update_self]
      exact hτ
    · rw [Function.update_of_ne h]
      exact hσ ag'
  rw [agentNF_mixedPayoff G hNA hm, assemble_agentProfile_update']

omit [DecidableEq I] in
/-- **Appendix 9.B** (MWG, p. 299). A best response of an agent in the agent normal form,
written with the moves at its information set. -/
theorem agent_isBestResponse_iff (G : ExtensiveForm I A H)
    (hNA : G.NoAbsentMindedness) {ρ : (ag : Agent G) → (agentForm G).PureStrategy ag → ℝ}
    (hρ : ∀ ag, IsMixedStrategy (ρ ag)) (ag : Agent G)
    (τ : (agentForm G).PureStrategy ag → ℝ) :
    IsBestResponse (agentNF G) ag τ ρ ↔ IsMixedStrategy τ ∧ ∀ d, IsMoveDist G ag.1 d →
      cont G (Function.update (G.assemble (agentProfile G ρ)) ag.1 d) [] (owner G ag) ≤
        cont G (Function.update (G.assemble (agentProfile G ρ)) ag.1 (agentMoves G ag τ)) []
          (owner G ag) := by
  constructor
  · rintro ⟨hτ, h⟩
    refine ⟨hτ, fun d hd => ?_⟩
    have h1 := h _ (isMixedStrategy_agentMixedOfMoves G ag hd)
    rw [agentNF_mixedPayoff_update G hNA hρ ag (isMixedStrategy_agentMixedOfMoves G ag hd),
      agentNF_mixedPayoff_update G hNA hρ ag hτ, agentMoves_agentMixedOfMoves G ag hd.2.1] at h1
    exact h1
  · rintro ⟨hτ, h⟩
    refine ⟨hτ, fun τ' hτ' => ?_⟩
    rw [agentNF_mixedPayoff_update G hNA hρ ag hτ', agentNF_mixedPayoff_update G hNA hρ ag hτ]
    exact h _ (isMoveDist_agentMoves G ag hτ')

end OR.SequentialEquilibrium

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation MWG.NoncooperativeGames MWG.NoncooperativeGames.ExtensiveForm
  MWG.SimultaneousMoveGames MWG.DynamicGames OR.MixedCorrelatedEvolutionary Function Filter
  Topology

/-! ### The agent strategic form of an O&R game (claim 12.5.m) -/

variable {N A : Type*} [DecidableEq N] [DecidableEq A] [Fintype A] (F : ImperfectGameForm N A)
  (hfin : F.base.form.H.Finite) (h0 : F.base.form.IsNonterminal [])
  (u : N → F.base.form.Terminal → ℝ)

/-- The agent of the information set `S` of player `j`: the personal information set of the
MWG tree of `F` corresponding to `S`. -/
noncomputable def agentOf {j : N} (S : F.InfoSet j) : Agent (F.toMWG hfin h0 u) :=
  ⟨(F.toMWGInfoSet hfin h0 u j S).1, by rw [(F.toMWGInfoSet hfin h0 u j S).2]; simp⟩

omit [DecidableEq N] in
/-- The agent of an information set of `j` belongs to `j`. -/
theorem owner_agentOf {j : N} (S : F.InfoSet j) :
    owner (F.toMWG hfin h0 u) (agentOf F hfin h0 u S) = j := by
  have h := player_owner (F.toMWG hfin h0 u) (agentOf F hfin h0 u S)
  have e : (F.toMWG hfin h0 u).player (agentOf F hfin h0 u S).1 = some j :=
    (F.toMWGInfoSet hfin h0 u j S).2
  rw [e] at h
  exact (Option.some_injective _ h).symm

omit [DecidableEq N] in
/-- Every agent is the agent of an information set. -/
theorem exists_agentOf (ag : Agent (F.toMWG hfin h0 u)) :
    ∃ j, ∃ S : F.InfoSet j, agentOf F hfin h0 u S = ag := by
  refine ⟨owner _ ag, (F.toMWGInfoSet hfin h0 u _).symm ⟨ag.1, player_owner _ ag⟩,
    Subtype.ext ?_⟩
  change ((F.toMWGInfoSet hfin h0 u _) ((F.toMWGInfoSet hfin h0 u _).symm
    ⟨ag.1, player_owner _ ag⟩)).1 = ag.1
  rw [Equiv.apply_symm_apply]

/-- **Claim** (O&R, §12.5.2, p. 251). The behavioral profile `β` corresponding to a mixed profile
`σ` of the agent strategic form: `βᵢ(Iᵢ)` is the mixed strategy of player `i`'s agent at `Iᵢ`. -/
noncomputable def behavOfAgent
    (σ : (ag : Agent (F.toMWG hfin h0 u)) → (agentForm (F.toMWG hfin h0 u)).PureStrategy ag → ℝ) :
    (j : N) → F.InfoSet j → A → ℝ :=
  fun _ S => agentMoves (F.toMWG hfin h0 u) (agentOf F hfin h0 u S) (σ (agentOf F hfin h0 u S))

/-- The mixed profile of the agent strategic form corresponding to a behavioral profile. -/
noncomputable def agentOfBehav (β : (j : N) → F.InfoSet j → A → ℝ) :
    (ag : Agent (F.toMWG hfin h0 u)) → (agentForm (F.toMWG hfin h0 u)).PureStrategy ag → ℝ :=
  agentMixedOf (F.toMWG hfin h0 u)
    ((F.toMWG hfin h0 u).assemble fun j => F.toMWGBeh hfin h0 u (β j))

omit [DecidableEq N] in
theorem toMWGBeh_behavOfAgent
    (σ : (ag : Agent (F.toMWG hfin h0 u)) → (agentForm (F.toMWG hfin h0 u)).PureStrategy ag → ℝ)
    {j : N} {k : F.BridgeLabel hfin} (hk : (F.toMWG hfin h0 u).player k = some j) :
    F.toMWGBeh hfin h0 u (behavOfAgent F hfin h0 u σ j) k =
      agentProfile (F.toMWG hfin h0 u) σ j k := by
  have hne : (F.toMWG hfin h0 u).player k ≠ none := by rw [hk]; simp
  have hag : agentOf F hfin h0 u ((F.toMWGInfoSet hfin h0 u j).symm ⟨k, hk⟩) = ⟨k, hne⟩ :=
    Subtype.ext (by
      change ((F.toMWGInfoSet hfin h0 u j) ((F.toMWGInfoSet hfin h0 u j).symm ⟨k, hk⟩)).1 = k
      rw [Equiv.apply_symm_apply])
  funext a
  rw [F.toMWGBeh_of hfin h0 u _ hk]
  unfold behavOfAgent
  rw [hag]
  simp [agentProfile, hne, agentBeh, agentMoves]

omit [DecidableEq N] in
/-- The moves of the behavioral profile of `σ` are those of MWG's `agentProfile σ`. -/
theorem assemble_behavOfAgent
    (σ : (ag : Agent (F.toMWG hfin h0 u)) → (agentForm (F.toMWG hfin h0 u)).PureStrategy ag → ℝ) :
    (F.toMWG hfin h0 u).assemble (fun j => F.toMWGBeh hfin h0 u (behavOfAgent F hfin h0 u σ j)) =
      (F.toMWG hfin h0 u).assemble (agentProfile (F.toMWG hfin h0 u) σ) :=
  assemble_congr_of fun _ _ hk => toMWGBeh_behavOfAgent F hfin h0 u σ hk

omit [DecidableEq N] in
/-- **Claim** (O&R, §12.5.2, p. 251). Going from a behavioral profile to the agent strategic
form and back is the identity. -/
theorem behavOfAgent_agentOfBehav {β : (j : N) → F.InfoSet j → A → ℝ}
    (hβ : ∀ j, F.IsBehavioral j (β j)) :
    behavOfAgent F hfin h0 u (agentOfBehav F hfin h0 u β) = β := by
  funext j S
  have e : (F.toMWG hfin h0 u).assemble (fun j => F.toMWGBeh hfin h0 u (β j))
      (F.toMWGInfoSet hfin h0 u j S).1 = β j S := by
    funext a
    rw [(F.toMWG hfin h0 u).assemble_of_some _ (F.toMWGInfoSet hfin h0 u j S).2]
    exact F.toMWGBeh_toMWGInfoSet hfin h0 u (β j) S a
  have hd : ∀ a, a ∉ (F.toMWG hfin h0 u).avail (agentOf F hfin h0 u S).1 → β j S a = 0 :=
    fun a ha => (hβ j S).2.1 a fun ha' => ha ((F.actionsAt_iff_avail hfin h0 u S a).mp ha')
  change agentMoves _ (agentOf F hfin h0 u S) (agentMixedOfMoves _ (agentOf F hfin h0 u S)
    ((F.toMWG hfin h0 u).assemble (fun j => F.toMWGBeh hfin h0 u (β j))
      (F.toMWGInfoSet hfin h0 u j S).1)) = β j S
  rw [e]
  exact agentMoves_agentMixedOfMoves _ _ hd

omit [DecidableEq N] in
/-- **Claim** (O&R, §12.5.2, p. 251). Going from a mixed profile of the agent strategic form to
behavioral strategies and back is the identity. -/
theorem agentOfBehav_behavOfAgent
    (σ : (ag : Agent (F.toMWG hfin h0 u)) → (agentForm (F.toMWG hfin h0 u)).PureStrategy ag → ℝ) :
    agentOfBehav F hfin h0 u (behavOfAgent F hfin h0 u σ) = σ := by
  unfold agentOfBehav
  rw [assemble_behavOfAgent, agentMixedOf_assemble_agentProfile]

omit [DecidableEq N] in
/-- Mixed strategies of the agents give behavioral strategies. -/
theorem isBehavioral_behavOfAgent
    {σ : (ag : Agent (F.toMWG hfin h0 u)) → (agentForm (F.toMWG hfin h0 u)).PureStrategy ag → ℝ}
    (hσ : ∀ ag, IsMixedStrategy (σ ag)) (j : N) :
    F.IsBehavioral j (behavOfAgent F hfin h0 u σ j) := by
  rw [F.isBehavioral_iff_toMWGBeh hfin h0 u]
  intro k hk
  rw [toMWGBeh_behavOfAgent F hfin h0 u σ hk]
  exact isBehaviorProfile_agentProfile _ hσ j k hk

omit [DecidableEq N] in
/-- Behavioral strategies give mixed strategies of the agents. -/
theorem isMixedStrategy_agentOfBehav {β : (j : N) → F.InfoSet j → A → ℝ}
    (hβ : ∀ j, F.IsBehavioral j (β j)) (ag : Agent (F.toMWG hfin h0 u)) :
    IsMixedStrategy (agentOfBehav F hfin h0 u β ag) := by
  have hp := player_owner (F.toMWG hfin h0 u) ag
  have hb := (F.isBehavioral_iff_toMWGBeh hfin h0 u _).mp (hβ (owner _ ag)) ag.1 hp
  refine isMixedStrategy_agentMixedOfMoves _ ag ?_
  rw [(F.toMWG hfin h0 u).assemble_of_some _ hp]
  exact hb

omit [DecidableEq N] in
/-- **Claim** (O&R, §12.5.2, pp. 250-251), the agent strategic form: the mixed profiles of the
agent strategic form (MWG's agent normal form `agentNF` of the tree of `F`) correspond one to one
to the behavioral profiles of `F` (`behavOfAgent`, `agentOfBehav`), and each agent's payoff is
the expected payoff of the player who owns it (no absent-mindedness). -/
theorem claim_12_5_m (hNA : F.NoAbsentMindedness) :
    (∀ σ : (ag : Agent (F.toMWG hfin h0 u)) → (agentForm (F.toMWG hfin h0 u)).PureStrategy ag → ℝ,
      (∀ ag, IsMixedStrategy (σ ag)) →
        (∀ j, F.IsBehavioral j (behavOfAgent F hfin h0 u σ j)) ∧
        agentOfBehav F hfin h0 u (behavOfAgent F hfin h0 u σ) = σ ∧
        ∀ ag, (agentNF (F.toMWG hfin h0 u)).mixedPayoff σ ag =
          F.behavPayoff hfin h0 u (behavOfAgent F hfin h0 u σ) (owner _ ag)) ∧
    ∀ β : (j : N) → F.InfoSet j → A → ℝ, (∀ j, F.IsBehavioral j (β j)) →
      (∀ ag, IsMixedStrategy (agentOfBehav F hfin h0 u β ag)) ∧
        behavOfAgent F hfin h0 u (agentOfBehav F hfin h0 u β) = β := by
  refine ⟨fun σ hσ => ⟨isBehavioral_behavOfAgent F hfin h0 u hσ,
    agentOfBehav_behavOfAgent F hfin h0 u σ, fun ag => ?_⟩, fun β hβ =>
    ⟨isMixedStrategy_agentOfBehav F hfin h0 u hβ, behavOfAgent_agentOfBehav F hfin h0 u hβ⟩⟩
  rw [agentNF_mixedPayoff _ ((F.toMWG_noAbsentMindedness_iff hfin h0 u).mpr hNA) hσ ag,
    behavPayoff_eq_cont, assemble_behavOfAgent]

omit [DecidableEq N] in
/-- Completely mixed agents give a completely mixed behavioral profile. -/
theorem isCompletelyMixed_behavOfAgent
    {ρ : (ag : Agent (F.toMWG hfin h0 u)) → (agentForm (F.toMWG hfin h0 u)).PureStrategy ag → ℝ}
    (hρ : ∀ ag, IsTotallyMixed (ρ ag)) : IsCompletelyMixed F (behavOfAgent F hfin h0 u ρ) := by
  refine ⟨isBehavioral_behavOfAgent F hfin h0 u fun ag => (hρ ag).1, fun j S a ha => ?_⟩
  have ha' : a ∈ (F.toMWG hfin h0 u).avail (agentOf F hfin h0 u S).1 :=
    (F.actionsAt_iff_avail hfin h0 u S a).mp ha
  unfold behavOfAgent agentMoves
  simp only [ha', ↓reduceDIte]
  exact (hρ _).2 _

omit [DecidableEq N] in
/-- A completely mixed behavioral profile gives completely mixed agents. -/
theorem isTotallyMixed_agentOfBehav {β : (j : N) → F.InfoSet j → A → ℝ}
    (h : IsCompletelyMixed F β) (ag : Agent (F.toMWG hfin h0 u)) :
    IsTotallyMixed (agentOfBehav F hfin h0 u β ag) := by
  refine ⟨isMixedStrategy_agentOfBehav F hfin h0 u h.1 ag, fun s => ?_⟩
  have hp := player_owner (F.toMWG hfin h0 u) ag
  unfold agentOfBehav agentMixedOf agentMixedOfMoves
  rw [(F.toMWG hfin h0 u).assemble_of_some _ hp]
  exact ((claim_12_2_i F hfin h0 u β).mp h).2 _ _ hp _ (s (agentSelf _ ag)).2

omit [DecidableEq N] in
theorem tendsto_behavOfAgent
    {ρ : ℕ → (ag : Agent (F.toMWG hfin h0 u)) → (agentForm (F.toMWG hfin h0 u)).PureStrategy ag → ℝ}
    {σ : (ag : Agent (F.toMWG hfin h0 u)) → (agentForm (F.toMWG hfin h0 u)).PureStrategy ag → ℝ}
    (h : Tendsto ρ atTop (𝓝 σ)) :
    Tendsto (fun n => behavOfAgent F hfin h0 u (ρ n)) atTop (𝓝 (behavOfAgent F hfin h0 u σ)) := by
  refine tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun S => tendsto_pi_nhds.2 fun a => ?_
  unfold behavOfAgent agentMoves
  split_ifs
  · exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h _) _
  · exact tendsto_const_nhds

omit [DecidableEq N] in
theorem tendsto_agentOfBehav {βs : ℕ → (j : N) → F.InfoSet j → A → ℝ}
    {β : (j : N) → F.InfoSet j → A → ℝ} (h : Tendsto βs atTop (𝓝 β)) :
    Tendsto (fun n => agentOfBehav F hfin h0 u (βs n)) atTop (𝓝 (agentOfBehav F hfin h0 u β)) :=
  tendsto_pi_nhds.2 fun ag => tendsto_pi_nhds.2 fun _ =>
    tendsto_assemble _ (tendsto_toMWGBeh F hfin h0 u h) ag.1 _

omit [DecidableEq N] in
/-- The moves of the agent profile of a behavioral profile. -/
theorem assemble_agentProfile_agentOfBehav {β : (j : N) → F.InfoSet j → A → ℝ}
    (hβ : ∀ j, F.IsBehavioral j (β j)) :
    (F.toMWG hfin h0 u).assemble (agentProfile (F.toMWG hfin h0 u) (agentOfBehav F hfin h0 u β)) =
      (F.toMWG hfin h0 u).assemble fun j => F.toMWGBeh hfin h0 u (β j) := by
  rw [← assemble_behavOfAgent, behavOfAgent_agentOfBehav F hfin h0 u hβ]

open Classical in
/-- The profile `β` with the agent of player `j`'s information set `S` switched to the
distribution `b` (the other agents of `j` unchanged). -/
noncomputable def agentUpdate (β : (i : N) → F.InfoSet i → A → ℝ) (j : N) (S : F.InfoSet j)
    (b : A → ℝ) : (i : N) → F.InfoSet i → A → ℝ :=
  update β j (update (β j) S b)

theorem assemble_agentUpdate (β : (i : N) → F.InfoSet i → A → ℝ) (j : N) (S : F.InfoSet j)
    (b : A → ℝ) :
    (F.toMWG hfin h0 u).assemble (fun i => F.toMWGBeh hfin h0 u (agentUpdate F β j S b i)) =
      Function.update ((F.toMWG hfin h0 u).assemble fun i => F.toMWGBeh hfin h0 u (β i))
        (F.toMWGInfoSet hfin h0 u j S).1 b := by
  funext k
  by_cases hk : k = (F.toMWGInfoSet hfin h0 u j S).1
  · subst hk
    rw [Function.update_self, (F.toMWG hfin h0 u).assemble_of_some _
      (F.toMWGInfoSet hfin h0 u j S).2]
    funext a
    rw [F.toMWGBeh_toMWGInfoSet hfin h0 u]
    simp [agentUpdate]
  · rw [Function.update_of_ne hk]
    cases hp : (F.toMWG hfin h0 u).player k with
    | none => rw [(F.toMWG hfin h0 u).assemble_of_none _ hp,
        (F.toMWG hfin h0 u).assemble_of_none _ hp]
    | some i =>
      rw [(F.toMWG hfin h0 u).assemble_of_some _ hp, (F.toMWG hfin h0 u).assemble_of_some _ hp]
      funext a
      rw [F.toMWGBeh_of hfin h0 u _ hp, F.toMWGBeh_of hfin h0 u _ hp]
      by_cases hij : i = j
      · subst hij
        have hS : (F.toMWGInfoSet hfin h0 u i).symm ⟨k, hp⟩ ≠ S := by
          intro he
          apply hk
          rw [← he, Equiv.apply_symm_apply]
        simp [agentUpdate, Function.update_of_ne hS]
      · simp [agentUpdate, Function.update_of_ne hij]

/-- A player's payoff after one of her agents switches to `b`, on the MWG tree. -/
theorem behavPayoff_agentUpdate (β : (i : N) → F.InfoSet i → A → ℝ) (j : N) (S : F.InfoSet j)
    (b : A → ℝ) (i : N) :
    F.behavPayoff hfin h0 u (agentUpdate F β j S b) i =
      cont (F.toMWG hfin h0 u) (Function.update ((F.toMWG hfin h0 u).assemble
        fun i => F.toMWGBeh hfin h0 u (β i)) (F.toMWGInfoSet hfin h0 u j S).1 b) [] i := by
  rw [behavPayoff_eq_cont, assemble_agentUpdate]

/-- A probability distribution on the actions `A(S)` available at the information set `S`. -/
def IsActionDist {j : N} (S : F.InfoSet j) (b : A → ℝ) : Prop :=
  (∀ a, 0 ≤ b a) ∧ (∀ a, a ∉ F.actionsAt S.1 → b a = 0) ∧ ∑ a, b a = 1

omit [DecidableEq N] in
theorem isActionDist_iff {j : N} (S : F.InfoSet j) (b : A → ℝ) :
    IsActionDist F S b ↔ IsMoveDist (F.toMWG hfin h0 u) (F.toMWGInfoSet hfin h0 u j S).1 b := by
  have hz : (∀ a, a ∉ F.actionsAt S.1 → b a = 0) ↔
      ∀ a, a ∉ (F.toMWG hfin h0 u).avail (F.toMWGInfoSet hfin h0 u j S).1 → b a = 0 :=
    forall_congr' fun a => by rw [F.actionsAt_iff_avail hfin h0 u S a]
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, hz.1 h2, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, hz.2 h2, ?_⟩⟩
  · rw [← h3]
    exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hz.1 h2 a ha
  · rw [← h3]
    exact (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => h2 a ha).symm

/-! ### Definition 251.1 -/

/-- **Definition 251.1** (O&R, p. 251). A trembling hand perfect equilibrium of a finite
extensive game is a behavioral strategy profile that corresponds to a trembling hand perfect
equilibrium (Definition 248.1, `IsTHPE`) of the agent strategic form. -/
def IsTHPExt (β : (j : N) → F.InfoSet j → A → ℝ) : Prop :=
  ∃ α : MixedProfile fun ag : Agent (F.toMWG hfin h0 u) =>
      (agentForm (F.toMWG hfin h0 u)).PureStrategy ag,
    IsTHPE (agentNF (F.toMWG hfin h0 u)) α ∧ β = behavOfAgent F hfin h0 u (mixedVals α)

omit [DecidableEq N] in
/-- **Definition 251.1** (O&R, p. 251) and MWG's Definition 9.BB.1 agree: `β` is a trembling hand
perfect equilibrium of `F` iff its translation is an extensive form trembling-hand perfect Nash
equilibrium of the MWG tree of `F` (`IsEFTHP`). -/
theorem definition_251_1 (β : (j : N) → F.InfoSet j → A → ℝ) :
    IsTHPExt F hfin h0 u β ↔ IsEFTHP (F.toMWG hfin h0 u) fun j => F.toMWGBeh hfin h0 u (β j) := by
  constructor
  · rintro ⟨α, hα, rfl⟩
    have hσ : ∀ ag, IsMixedStrategy (mixedVals α ag) := fun ag => (α ag).2
    refine ⟨fun j => (F.isBehavioral_iff_toMWGBeh hfin h0 u _).mp
      (isBehavioral_behavOfAgent F hfin h0 u hσ j), mixedVals α, (isTHPE_iff_isTHP _ α).1 hα,
      fun k _ => by rw [assemble_behavOfAgent]⟩
  · rintro ⟨-, σ, hT, hag⟩
    have hσ : ∀ ag, IsMixedStrategy (σ ag) := hT.1.1
    refine ⟨fun ag => ⟨σ ag, hσ ag⟩, (isTHPE_iff_isTHP _ _).2 hT, ?_⟩
    funext j S a
    change β j S a = behavOfAgent F hfin h0 u σ j S a
    have h1 := congrFun (hag (F.toMWGInfoSet hfin h0 u j S).1 (agentOf F hfin h0 u S).2) a
    rw [← assemble_behavOfAgent, (F.toMWG hfin h0 u).assemble_of_some _
      (F.toMWGInfoSet hfin h0 u j S).2, (F.toMWG hfin h0 u).assemble_of_some _
      (F.toMWGInfoSet hfin h0 u j S).2, F.toMWGBeh_toMWGInfoSet hfin h0 u,
      F.toMWGBeh_toMWGInfoSet hfin h0 u] at h1
    exact h1

/-- **Definition 251.1** (O&R, p. 251) unfolded through Definition 248.1: `β` is a trembling
hand perfect equilibrium iff there are completely mixed behavioral profiles `βᵏ → β` such that
for every `k` the strategy `βᵢ(Iᵢ)` of each agent is a best response to `βᵏ` (the agent may
switch only its own information set; the player's other agents keep `βᵏ`). No absent-mindedness
is assumed (an agent's payoff is its owner's expected payoff). -/
theorem isTHPExt_iff_seq (hNA : F.NoAbsentMindedness) (β : (j : N) → F.InfoSet j → A → ℝ) :
    IsTHPExt F hfin h0 u β ↔ (∀ j, F.IsBehavioral j (β j)) ∧
      ∃ βs : ℕ → (j : N) → F.InfoSet j → A → ℝ, (∀ n, IsCompletelyMixed F (βs n)) ∧
        Tendsto βs atTop (𝓝 β) ∧ ∀ n j (S : F.InfoSet j) b, IsActionDist F S b →
          F.behavPayoff hfin h0 u (agentUpdate F (βs n) j S b) j ≤
            F.behavPayoff hfin h0 u (agentUpdate F (βs n) j S (β j S)) j := by
  have hNA' := (F.toMWG_noAbsentMindedness_iff hfin h0 u).mpr hNA
  constructor
  · rintro ⟨α, hα, rfl⟩
    have hσ : ∀ ag, IsMixedStrategy (mixedVals α ag) := fun ag => (α ag).2
    refine ⟨isBehavioral_behavOfAgent F hfin h0 u hσ, ?_⟩
    obtain ⟨ρ, hρ, hlim, hbr⟩ := (isTHPE_iff_seq _ α).1 hα
    refine ⟨fun n => behavOfAgent F hfin h0 u (ρ n), fun n => isCompletelyMixed_behavOfAgent
      F hfin h0 u (hρ n), tendsto_behavOfAgent F hfin h0 u hlim, fun n j S b hb => ?_⟩
    have h := ((agent_isBestResponse_iff _ hNA' (fun ag => (hρ n ag).1) (agentOf F hfin h0 u S)
      _).1 (hbr n (agentOf F hfin h0 u S))).2 b ((isActionDist_iff F hfin h0 u S b).1 hb)
    rw [owner_agentOf] at h
    rw [behavPayoff_agentUpdate, behavPayoff_agentUpdate, assemble_behavOfAgent]
    exact h
  · rintro ⟨hβ, βs, hcm, hlim, hbr⟩
    let α : MixedProfile fun ag : Agent (F.toMWG hfin h0 u) =>
        (agentForm (F.toMWG hfin h0 u)).PureStrategy ag :=
      fun ag => ⟨agentOfBehav F hfin h0 u β ag, isMixedStrategy_agentOfBehav F hfin h0 u hβ ag⟩
    refine ⟨α, (isTHPE_iff_seq _ α).2 ⟨fun n => agentOfBehav F hfin h0 u (βs n),
      fun n ag => isTotallyMixed_agentOfBehav F hfin h0 u (hcm n) ag,
      tendsto_agentOfBehav F hfin h0 u hlim, fun n ag => ?_⟩,
      (behavOfAgent_agentOfBehav F hfin h0 u hβ).symm⟩
    obtain ⟨j, S, rfl⟩ := exists_agentOf F hfin h0 u ag
    refine (agent_isBestResponse_iff _ hNA'
      (fun ag => (isTotallyMixed_agentOfBehav F hfin h0 u (hcm n) ag).1) _ _).2
      ⟨isMixedStrategy_agentOfBehav F hfin h0 u hβ _, fun d hd => ?_⟩
    have h := hbr n j S d ((isActionDist_iff F hfin h0 u S d).2 hd)
    rw [behavPayoff_agentUpdate, behavPayoff_agentUpdate] at h
    have e : agentMoves (F.toMWG hfin h0 u) (agentOf F hfin h0 u S)
        (mixedVals α (agentOf F hfin h0 u S)) = β j S :=
      congrFun (congrFun (behavOfAgent_agentOfBehav F hfin h0 u hβ) j) S
    rw [owner_agentOf, assemble_agentProfile_agentOfBehav F hfin h0 u (hcm n).1, e]
    exact h

/-! ### Proposition 251.2 and Corollary 253.2 -/

/-- **Proposition 251.2** (O&R, p. 251). In a finite extensive game with perfect recall (and chance
moves with full support, see docs/corrections.md), for every trembling hand perfect equilibrium
`β` there is a belief system `μ` such that `(β, μ)` is a sequential equilibrium. Through
MWG's `isSequentialEq_of_isEFTHP` (the proof of p. 251: Bayes limits along the trembles and the
one deviation property, Exercise 227.1). -/
theorem proposition_251_2 (hPR : F.HasPerfectRecall) (hN : ChanceFullSupport F)
    {β : (j : N) → F.InfoSet j → A → ℝ} (h : IsTHPExt F hfin h0 u β) :
    ∃ μ, IsSeqEquilibrium F hfin h0 u β μ := by
  obtain ⟨ν, hse⟩ := isSequentialEq_of_isEFTHP _ ((F.hasPerfectRecall_iff_toMWG hfin h0 u).mp hPR)
    ((chanceFullSupport_iff F hfin h0 u).mp hN) ((definition_251_1 F hfin h0 u β).mp h)
  refine ⟨fromMWGBelief F ν, (definition_225_1 F hfin h0 u hN _ _).mpr ?_⟩
  exact isSequentialEq_congr (fun _ _ _ => rfl)
    (fun x hx => (toMWGBelief_fromMWGBelief F hfin h0 u hse.2.1 hx).symm) hse

omit [DecidableEq N] in
/-- MWG's extensive form trembling-hand perfection depends on a profile only through the moves
of each player at her own information sets. -/
theorem isEFTHP_congr {I H : Type*} [DecidableEq H] [Fintype H]
    {G : ExtensiveForm I A H} {Φ Φ' : I → H → A → ℝ} (h : IsEFTHP G Φ)
    (he : ∀ j k, G.player k = some j → Φ' j k = Φ j k) : IsEFTHP G Φ' := by
  obtain ⟨hB, σ, hT, hag⟩ := h
  refine ⟨fun i k hk => by rw [he i k hk]; exact hB i k hk, σ, hT, fun k hk => ?_⟩
  rw [← hag k hk, assemble_congr_of fun j k hk => he j k hk]

omit [DecidableEq N] in
/-- **Corollary 253.2** (O&R, p. 253), first part: every finite extensive game has a trembling
hand perfect equilibrium (Selten 1975; Proposition 249.1 applied to the agent strategic form,
MWG's `exists_isEFTHP`). No perfect recall and no full support of chance are needed. -/
theorem corollary_253_2_thp : ∃ β, IsTHPExt F hfin h0 u β := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_isEFTHP (F.toMWG hfin h0 u)
  exact ⟨fun j => F.fromMWGBeh hfin h0 u (Φ j), (definition_251_1 F hfin h0 u _).2
    (isEFTHP_congr hΦ fun j k hk => funext fun a => F.toMWGBeh_fromMWGBeh hfin h0 u (Φ j) hk a)⟩

/-- **Corollary 253.2** (O&R, p. 253). Every finite extensive game with perfect recall has a
trembling hand perfect equilibrium and thus (Proposition 251.2), when chance moves have full
support, a sequential equilibrium. -/
theorem corollary_253_2 (hPR : F.HasPerfectRecall) (hN : ChanceFullSupport F) :
    (∃ β, IsTHPExt F hfin h0 u β) ∧ ∃ β μ, IsSeqEquilibrium F hfin h0 u β μ := by
  obtain ⟨β, hβ⟩ := corollary_253_2_thp F hfin h0 u
  obtain ⟨μ, hμ⟩ := proposition_251_2 F hfin h0 u hPR hN hβ
  exact ⟨⟨β, hβ⟩, β, μ, hμ⟩

/-! ### Claim 12.5.o: Nash equilibria whose information sets are all reached -/

end OR.SequentialEquilibrium

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation MWG.NoncooperativeGames MWG.NoncooperativeGames.ExtensiveForm
  MWG.DynamicGames Function Filter Topology

variable {A I H : Type*} [DecidableEq A] [Fintype A] [DecidableEq I] [DecidableEq H]

/-- The uniform distribution on the choices at `k`. -/
noncomputable def uniformMoves (G : ExtensiveForm I A H) (k : H) (a : A) : ℝ :=
  if a ∈ G.avail k then 1 / ((G.avail k).card : ℝ) else 0

/-- The profile that follows `F` with probability `1 - e` and trembles uniformly with
probability `e`. -/
noncomputable def trembleUniform (G : ExtensiveForm I A H) (F : I → H → A → ℝ) (e : ℝ) :
    I → H → A → ℝ :=
  fun i k a => (1 - e) * F i k a + e * uniformMoves G k a

omit [Fintype A] [DecidableEq I] [DecidableEq H] in
theorem sum_uniformMoves (G : ExtensiveForm I A H) (k : H) :
    ∑ a ∈ G.avail k, uniformMoves G k a = 1 := by
  have hc : ((G.avail k).card : ℝ) ≠ 0 := by
    obtain ⟨a, ha⟩ := G.avail_nonempty k
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨a, ha⟩)
  calc ∑ a ∈ G.avail k, uniformMoves G k a = ∑ _a ∈ G.avail k, (1 / ((G.avail k).card : ℝ)) :=
        Finset.sum_congr rfl fun a ha => by simp only [uniformMoves, ha, ↓reduceIte]
    _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hc]

omit [Fintype A] [DecidableEq I] [DecidableEq H] in
theorem isTotallyMixedB_trembleUniform (G : ExtensiveForm I A H) {F : I → H → A → ℝ}
    (hF : IsBehaviorProfile G F) {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    IsTotallyMixedB G (trembleUniform G F e) := by
  refine ⟨fun i k hk => ⟨fun a => ?_, fun a ha => ?_, ?_⟩, fun i k hk a ha => ?_⟩
  · have h1 := (hF i k hk).1 a
    have h2 : 0 ≤ uniformMoves G k a := by
      unfold uniformMoves
      split_ifs
      · positivity
      · exact le_rfl
    unfold trembleUniform
    have : 0 ≤ 1 - e := by linarith
    positivity
  · simp [trembleUniform, uniformMoves, ha, (hF i k hk).2.1 a ha]
  · simp only [trembleUniform, Finset.sum_add_distrib, ← Finset.mul_sum, (hF i k hk).2.2,
      sum_uniformMoves]
    ring
  · have h1 := (hF i k hk).1 a
    have hc : (0 : ℝ) < (G.avail k).card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, ha⟩)
    have h2 : 0 < uniformMoves G k a := by
      simp only [uniformMoves, ha, ↓reduceIte]
      positivity
    unfold trembleUniform
    have : 0 ≤ 1 - e := by linarith
    have := mul_nonneg this h1
    have := mul_pos he h2
    linarith

omit [Fintype A] [DecidableEq I] [DecidableEq H] in
theorem tendsto_trembleUniform (G : ExtensiveForm I A H) (F : I → H → A → ℝ) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => trembleUniform G F (e n)) atTop (𝓝 F) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun a => ?_
  have h : Tendsto (fun n => (1 - e n) * F i k a + e n * uniformMoves G k a) atTop
      (𝓝 ((1 - 0) * F i k a + 0 * uniformMoves G k a)) :=
    ((tendsto_const_nhds.sub he).mul tendsto_const_nhds).add (he.mul tendsto_const_nhds)
  simp only [sub_zero, one_mul, zero_mul, add_zero] at h
  exact h

/-- **Claim** (O&R, §12.5.2, p. 251), on MWG trees: in a game with perfect recall, a Nash
equilibrium (in behaviour strategies) under which every information set is reached with
positive probability is the profile of a sequential equilibrium (beliefs by Bayes' rule;
consistency along uniform trembles). -/
theorem isSequentialEq_of_isNashB_of_reached (G : ExtensiveForm I A H) (hPR : G.PerfectRecall)
    {F : I → H → A → ℝ} (hF : IsNashB G F) (hreach : ∀ k, 0 < probInfo G (G.assemble F) k) :
    ∃ μ, IsSequentialEq G F μ := by
  obtain ⟨hB, μ, hμ, hSR, hBayes⟩ := (proposition_9_C_1 G hPR F).1 hF
  have he : Tendsto (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  refine ⟨μ, hB, hμ, fun k => hSR k (hreach k),
    fun n => trembleUniform G F (1 / (((n + 1 : ℕ) : ℝ) + 1)),
    fun n => isTotallyMixedB_trembleUniform G hB (by positivity) ?_,
    tendsto_trembleUniform G F he, fun x hx => ?_⟩
  · rw [div_lt_one (by positivity)]
    push_cast
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · have hlim := tendsto_trembleUniform G F he
    have hxk : x ∈ G.infoSet (G.info x) := (mem_infoSet G).2 ⟨hx, rfl⟩
    rw [hBayes (G.info x) (hreach _) x hxk]
    unfold bayesBelief
    exact (tendsto_reach G hlim x).div
      (tendsto_finsetSum _ fun y _ => tendsto_reach G hlim y) (hreach _).ne'

end OR.SequentialEquilibrium

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation MWG.NoncooperativeGames MWG.NoncooperativeGames.ExtensiveForm
  MWG.DynamicGames Function Filter Topology

variable {N A : Type*} [DecidableEq N] [DecidableEq A] [Fintype A] (F : ImperfectGameForm N A)
  (hfin : F.base.form.H.Finite) (h0 : F.base.form.IsNonterminal [])
  (u : N → F.base.form.Terminal → ℝ)

/-- **Claim** (O&R, §12.5.2, p. 251). "In a game with simultaneous moves every Nash equilibrium
is the strategy profile of a sequential equilibrium": precisely, in a finite game with perfect
recall (chance with full support), every Nash equilibrium `β` under which every information set
of every player and every history of chance is reached with positive probability (as in a game
with simultaneous moves, where each information set is reached with probability one) is the
profile of a sequential equilibrium. -/
theorem claim_12_5_o (hPR : F.HasPerfectRecall) (hN : ChanceFullSupport F)
    {β : (j : N) → F.InfoSet j → A → ℝ} (hNE : F.IsBehavNE hfin h0 u β)
    (hreach : ∀ j (S : F.InfoSet j), 0 < ∑ h ∈ infoFinset F hfin S.1, F.behavOutcome hfin h0 u β h)
    (hchance : ∀ g, F.base.IsChanceHistory g → 0 < F.behavOutcome hfin h0 u β g) :
    ∃ μ, IsSeqEquilibrium F hfin h0 u β μ := by
  have hk : ∀ k, 0 < probInfo (F.toMWG hfin h0 u)
      ((F.toMWG hfin h0 u).assemble fun j => F.toMWGBeh hfin h0 u (β j)) k := by
    intro k
    obtain ⟨g, hg, rfl⟩ := exists_info_eq F hfin h0 u k
    cases hp : F.base.form.player g with
    | none =>
      have hc : F.base.IsChanceHistory g := ⟨hg, hp⟩
      rw [probInfo, toMWG_infoSet_of_chance F hfin h0 u hc, Finset.sum_singleton]
      exact hchance g hc
    | some j =>
      have hm : MovesAt F.base j g := ⟨hg, hp⟩
      rw [← F.toMWGInfoSet_infoOf hfin h0 u hm, probInfo, sum_toMWG_infoSet]
      exact hreach j _
  obtain ⟨ν, hse⟩ := isSequentialEq_of_isNashB_of_reached _
    ((F.hasPerfectRecall_iff_toMWG hfin h0 u).mp hPR) ((isBehavNE_iff_isNashB F hfin h0 u β).mp hNE)
    hk
  refine ⟨fromMWGBelief F ν, (definition_225_1 F hfin h0 u hN _ _).mpr ?_⟩
  exact isSequentialEq_congr (fun _ _ _ => rfl)
    (fun x hx => (toMWGBelief_fromMWGBelief F hfin h0 u hse.2.1 hx).symm) hse

/-! ### Tools for the examples -/

omit [DecidableEq A] [Fintype A] in
theorem agentUpdate_self (β : (i : N) → F.InfoSet i → A → ℝ) (j : N) (S : F.InfoSet j)
    (b : A → ℝ) : agentUpdate F β j S b j S = b := by
  simp [agentUpdate]

omit [DecidableEq A] [Fintype A] in
theorem agentUpdate_of_ne_set (β : (i : N) → F.InfoSet i → A → ℝ) {j : N} {S S' : F.InfoSet j}
    (h : S' ≠ S) (b : A → ℝ) : agentUpdate F β j S b j S' = β j S' := by
  simp [agentUpdate, Function.update_of_ne h]

omit [DecidableEq A] [Fintype A] in
theorem agentUpdate_of_ne (β : (i : N) → F.InfoSet i → A → ℝ) {i j : N} (h : i ≠ j)
    (S : F.InfoSet j) (b : A → ℝ) : agentUpdate F β j S b i = β i := by
  simp [agentUpdate, Function.update_of_ne h]

omit [DecidableEq N] [DecidableEq A] [Fintype A] in
/-- A player who mixes over two actions with probabilities `x₀, x₁` and whose best response
condition `c₁ ≤ x₀ c₀ + x₁ c₁` holds while `c₀ < c₁` puts probability `0` on the worse action. -/
theorem two_action_zero {x₀ x₁ c₀ c₁ : ℝ} (h0 : 0 ≤ x₀) (hs : x₀ + x₁ = 1)
    (hbr : c₁ ≤ x₀ * c₀ + x₁ * c₁) (hlt : c₀ < c₁) : x₀ = 0 := by
  have hx : x₁ = 1 - x₀ := by linarith
  subst hx
  nlinarith

omit [DecidableEq N] [DecidableEq A] [Fintype A] in
/-- A game form without information sets containing a history and a proper continuation of it,
given by lists (decidable for concrete games). -/
theorem ofLists_noAbsentMindedness {B : OR.PerfectInformation.ChanceGameForm N A}
    {L : List (List A)}
    {P : List A → Option N} {hH : ∀ h, h ∈ B.form.H ↔ ∃ y ∈ L, h = y}
    {hP : ∀ h, B.form.player h = P h} {I : List A → List (List A)} {hI}
    (hNA : ∀ h ∈ L, ∀ h' ∈ I h, h <+: h' → h = h') :
    (ofLists B L P hH hP I hI).NoAbsentMindedness := by
  intro i h hm h' hh' hp
  obtain ⟨⟨y, hy, rfl⟩, -, -⟩ := (movesAt_iff_list hH hP).mp hm
  exact hNA h hy h' hh' hp

omit [DecidableEq N] [DecidableEq A] [Fintype A] in
/-- Perfect recall of a game form given by lists (decidable for concrete games). -/
theorem ofLists_hasPerfectRecall {B : OR.PerfectInformation.ChanceGameForm N A} {L : List (List A)}
    {P : List A → Option N} {hH : ∀ h, h ∈ B.form.H ↔ ∃ y ∈ L, h = y}
    {hP : ∀ h, B.form.player h = P h} {I : List A → List (List A)} {hI}
    (hNA : ∀ h ∈ L, ∀ h' ∈ I h, h <+: h' → h = h')
    (hR : ∀ h ∈ L, ∀ h' ∈ I h, ∀ p ∈ L, P p = P h → ∀ a : A, p ++ [a] <+: h →
      ∃ p' ∈ I p, p' ++ [a] <+: h') :
    (ofLists B L P hH hP I hI).HasPerfectRecall := by
  rw [ImperfectGameForm.hasPerfectRecall_iff]
  refine ⟨ofLists_noAbsentMindedness hNA, fun i h hm h' hh' p a hpa hpm => ?_⟩
  obtain ⟨⟨y, hy, rfl⟩, -, hpy⟩ := (movesAt_iff_list hH hP).mp hm
  obtain ⟨⟨q, hq, rfl⟩, -, hpq⟩ := (movesAt_iff_list hH hP).mp hpm
  obtain ⟨p', hp', hpa'⟩ := hR h hy h' hh' p hq (hpq.trans hpy.symm) a hpa
  exact ⟨p', hpa', hp'⟩

omit [DecidableEq N] [DecidableEq A] [Fintype A] in
/-- A game with perfect information (singleton information sets, `ofChance B`) has perfect
recall. -/
theorem ofChance_hasPerfectRecall (B : OR.PerfectInformation.ChanceGameForm N A) :
    (ofChance B).HasPerfectRecall := by
  rw [ImperfectGameForm.hasPerfectRecall_iff]
  refine ⟨fun i h _ h' hh' _ => (Set.mem_singleton_iff.mp hh').symm,
    fun i h _ h' hh' p a hpa _ => ⟨p, ?_, Set.mem_singleton p⟩⟩
  rw [Set.mem_singleton_iff.mp hh']
  exact hpa

omit [DecidableEq N] in
/-- Best responses of an agent whose payoff is affine in its own move probabilities
`K + M ∑ₐ b(a) w(a)` with `M > 0`: if the agent's strategy `x` is a best response to the pure
move `c` that maximises `w`, then `x` puts probability `0` on every action `a` with
`w(a) < w(c)`. -/
theorem agent_zero_of_lt {j : N} {S : F.InfoSet j} {x : A → ℝ} (hx : IsActionDist F S x)
    {P : (A → ℝ) → ℝ} {K M : ℝ} {w : A → ℝ} (hP : ∀ b, P b = K + M * ∑ a, b a * w a)
    (hM : 0 < M) {c : A} (hbest : ∀ a, w a ≤ w c)
    (hbr : P (fun a => if a = c then 1 else 0) ≤ P x) {a : A} (ha : w a < w c) : x a = 0 := by
  rw [hP, hP] at hbr
  have e : ∑ a, (if a = c then (1 : ℝ) else 0) * w a = w c := by simp
  rw [e] at hbr
  have h1 : w c ≤ ∑ a, x a * w a := le_of_mul_le_mul_left (by linarith) hM
  have h2 : ∑ a, x a * (w c - w a) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun a _ => mul_nonneg (hx.1 a)
      (sub_nonneg.mpr (hbest a)))
    have e2 : ∑ a, x a * (w c - w a) = w c * ∑ a, x a - ∑ a, x a * w a := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e2, hx.2.2]
    linarith
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg (hx.1 a)
    (sub_nonneg.mpr (hbest a))).mp h2 a (Finset.mem_univ a)
  rcases mul_eq_zero.mp h3 with h | h
  · exact h
  · linarith

omit [DecidableEq N] [DecidableEq A] in
/-- An agent whose payoff is `K + M ∑ₐ b(a) w(a)` with `M ≥ 0` best responds with any
distribution `x` supported on maximisers of `w`. -/
theorem agent_br_of_support {j : N} {S : F.InfoSet j} {x : A → ℝ} (hx : IsActionDist F S x)
    {P : (A → ℝ) → ℝ} {K M : ℝ} {w : A → ℝ} (hP : ∀ b, P b = K + M * ∑ a, b a * w a)
    (hM : 0 ≤ M) {m : ℝ} (hbest : ∀ a, w a ≤ m) (hxs : ∀ a, x a ≠ 0 → w a = m)
    {b : A → ℝ} (hb : IsActionDist F S b) : P b ≤ P x := by
  rw [hP, hP]
  have e : ∑ a, x a * w a = m := by
    rw [show m = ∑ a, x a * m by rw [← Finset.sum_mul, hx.2.2, one_mul]]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : x a = 0
    · rw [h, zero_mul, zero_mul]
    · rw [hxs a h]
  have h1 : ∑ a, b a * w a ≤ m := by
    calc ∑ a, b a * w a ≤ ∑ a, b a * m :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hbest a) (hb.1 a)
      _ = m := by rw [← Finset.sum_mul, hb.2.2, one_mul]
  rw [e]
  nlinarith

omit [DecidableEq N] [Fintype A] in
/-- The pure distribution on an available action. -/
theorem isActionDist_pure [Fintype A] {j : N} {S : F.InfoSet j} {c : A}
    (hc : c ∈ F.actionsAt S.1) : IsActionDist F S fun a => if a = c then 1 else 0 := by
  refine ⟨fun a => ?_, fun a ha => ?_, by simp⟩
  · dsimp only
    split_ifs <;> norm_num
  · have : a ≠ c := fun h => ha (h ▸ hc)
    simp [this]

omit [DecidableEq N] [DecidableEq A] [Fintype A] in
/-- A game form in which chance never moves trivially has chance moves with full support. -/
theorem chanceFullSupport_of_noChance (h : ∀ g, F.base.form.player g ≠ none) :
    ChanceFullSupport F :=
  fun g hc => absurd hc.2 (h g)

omit [DecidableEq N] [DecidableEq A] [Fintype A] in
/-- In a game with perfect information the information sets are singletons, so the belief
system that is identically `1` is a belief system. -/
theorem ofChance_isBeliefs_one (B : OR.PerfectInformation.ChanceGameForm N A)
    (hfin : (ofChance B).base.form.H.Finite) :
    IsBeliefs (ofChance B) hfin fun _ _ _ => 1 := by
  intro j S
  refine ⟨fun _ _ => zero_le_one, ?_⟩
  obtain ⟨_, h, hm, rfl⟩ := S
  have e : infoFinset (ofChance B) hfin ((ofChance B).info h) = {h} := by
    ext g
    rw [mem_infoFinset (S := ⟨(ofChance B).info h, h, hm, rfl⟩), Finset.mem_singleton]
    exact Set.mem_singleton_iff
  rw [e, Finset.sum_singleton]

end OR.SequentialEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Figure 250.1 (O&R, §12.5.2, pp. 250-251)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.5.2 (pp. 250-253): Figure
250.1, the simultaneous-move version of Figure 248.1, and the counterexamples to Corollary 253.2
and Proposition 251.2 without full support of chance.

* **Figure 250.1** (`fig250Form`, perfect information): `claim_12_5_j` (the unique subgame
  perfect equilibrium, MWG's `IsSPNE` on the tree, is `((B, b), R)`), `claim_12_5_n`
  (`((A, a), L)` is not a trembling hand perfect equilibrium of the extensive game: the second
  agent of player 1 best responds only with `b`; the unique one is `((B, b), R)`,
  `fig250_eq_of_isTHPExt`), `claim_12_5_k` (the strategic form `fig250SF`: `((A, a), L)` is
  trembling hand perfect, with the exact best response conditions).
* **Claims 12.5.o, 12.5.p** (p. 251): Figure 248.1 as a simultaneous-move extensive game
  (`fig248sForm`): `(A, A)` and `(C, C)` are profiles of sequential equilibria (`claim_12_5_o`)
  but not trembling hand perfect; `(B, B)` is the only trembling hand perfect equilibrium
  (`claim_12_5_p`).
* **Corollary 253.2 and Proposition 251.2 as printed** (`pfForm`: a chance move of probability
  `0` leads to an information set): `corollary_253_2_printed_false`,
  `proposition_251_2_printed_false`.

## Departures

* The strategic form of Figure 250.1 is the printed table (`fig250U₁`, `fig250U₂`).
* `claim_12_5_k`: the book's "the probability of `(A, a)` close to 1" is not needed for `L` to be
  a best response (`2 σ₁(B, a) ≥ σ₁(B, b)` suffices).
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation MWG.NoncooperativeGames
  MWG.SimultaneousMoveGames OR.MixedCorrelatedEvolutionary Function Filter Topology

/-! ### The game of Figure 250.1

Player 1 (`0`) chooses `A = 0` (ending the game with payoffs `(1, 1)`) or `B = 1`; then player 2
(`1`) chooses `L = 0` (payoffs `(0, 2)`) or `R = 1`; then player 1 chooses `a = 0` (payoffs
`(2, 0)`) or `b = 1` (payoffs `(3, 3)`). Perfect information (`ofChance`). -/

/-- The histories of Figure 250.1. -/
def fig250Hist : List (List (Fin 2)) := [[], [0], [1], [1, 0], [1, 1], [1, 1, 0], [1, 1, 1]]

/-- Player 2 moves after `B`, player 1 at the start and after `(B, R)`. -/
def fig250Player : List (Fin 2) → Fin 2
  | [1] => 1
  | _ => 0

/-- The histories and player function of Figure 250.1 (no chance moves). -/
noncomputable abbrev fig250Base : ChanceGameForm (Fin 2) (Fin 2) :=
  ofListNoChance fig250Hist (by decide) (by decide) fig250Player

/-- **Figure 250.1** (O&R, p. 250), a game with perfect information. -/
noncomputable abbrev fig250Form : ImperfectGameForm (Fin 2) (Fin 2) := ofChance fig250Base

/-- The payoffs of Figure 250.1. -/
def fig250W : List (Fin 2) → Fin 2 → ℝ
  | [0] => fun _ => 1
  | [1, 0] => fun i => if i = 0 then 0 else 2
  | [1, 1, 0] => fun i => if i = 0 then 2 else 0
  | [1, 1, 1] => fun _ => 3
  | _ => fun _ => 0

/-- The payoff functions of Figure 250.1. -/
def fig250Pay : Fin 2 → fig250Form.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => fig250W l i) (fun _ => 0) z.1

theorem fig250_mem_H {h : List (Fin 2)} : h ∈ fig250Form.base.form.H ↔ h ∈ fig250Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem fig250_finite : fig250Form.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite fig250Hist (by decide) (by decide) _)

theorem fig250_movesAt_iff {i : Fin 2} {h : List (Fin 2)} :
    MovesAt fig250Form.base i h ↔
      (h = [] ∧ i = 0) ∨ (h = [1] ∧ i = 1) ∨ (h = [1, 1] ∧ i = 0) := by
  rw [movesAt_iff_list (L := fig250Hist) (P := fun h => some (fig250Player h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

theorem fig250_hm0 : MovesAt fig250Form.base 0 [] := fig250_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem fig250_hm1 : MovesAt fig250Form.base 1 [1] :=
  fig250_movesAt_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem fig250_hm2 : MovesAt fig250Form.base 0 [1, 1] :=
  fig250_movesAt_iff.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))

theorem fig250_h0 : fig250Form.base.form.IsNonterminal [] := fig250_hm0.1

/-- Player 1's first information set `{∅}`. -/
noncomputable abbrev fig250S0 : fig250Form.InfoSet 0 := fig250Form.infoOf fig250_hm0

/-- Player 2's information set `{B}`. -/
noncomputable abbrev fig250S1 : fig250Form.InfoSet 1 := fig250Form.infoOf fig250_hm1

/-- Player 1's second information set `{(B, R)}`. -/
noncomputable abbrev fig250S2 : fig250Form.InfoSet 0 := fig250Form.infoOf fig250_hm2

theorem fig250_infoSet0 (S : fig250Form.InfoSet 0) : S = fig250S0 ∨ S = fig250S2 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases fig250_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨-, h1⟩ | ⟨rfl, -⟩
  · exact Or.inl rfl
  · exact absurd h1 (by decide)
  · exact Or.inr rfl

theorem fig250_infoSet1 (S : fig250Form.InfoSet 1) : S = fig250S1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases fig250_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨rfl, -⟩ | ⟨-, h1⟩
  · exact absurd h1 (by decide)
  · rfl
  · exact absurd h1 (by decide)

theorem fig250_S0_ne_S2 : fig250S0 ≠ fig250S2 := by
  intro h
  have e : ([] : List (Fin 2)) ∈ fig250S2.1 := by
    rw [← h]
    exact Set.mem_singleton _
  have e' : ([] : List (Fin 2)) = [1, 1] := Set.mem_singleton_iff.mp e
  exact absurd e' (by decide)

theorem fig250_actionsAt {j : Fin 2} (S : fig250Form.InfoSet j) (a : Fin 2) :
    a ∈ fig250Form.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rw [fig250Form.actionsAt_info hm, ExtensiveGameForm.mem_actionSet, fig250_mem_H]
  rcases fig250_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
    · revert a
      decide

theorem fig250_noChance (g : List (Fin 2)) : fig250Form.base.form.player g ≠ none := by
  change some (fig250Player g) ≠ none
  simp

theorem fig250_terminal_iff {z : List (Fin 2)} :
    fig250Form.base.form.IsFiniteTerminal z ↔
      z = [0] ∨ z = [1, 0] ∨ z = [1, 1, 0] ∨ z = [1, 1, 1] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [fig250_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ fig250Hist, (∀ a : Fin 2, z ++ [a] ∉ fig250Hist) →
        z = [0] ∨ z = [1, 0] ∨ z = [1, 1, 0] ∨ z = [1, 1, 1] := by decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl | rfl) <;> decide

theorem fig250_termSet :
    fig250Form.termSet fig250_finite = {[0], [1, 0], [1, 1, 0], [1, 1, 1]} := by
  ext z
  rw [ImperfectGameForm.mem_termSet, fig250_terminal_iff]
  simp

theorem fig250_liftPayoff (i : Fin 2) {z : List (Fin 2)}
    (hz : fig250Form.base.form.IsFiniteTerminal z) :
    fig250Form.base.liftPayoff (fig250Pay i) z = fig250W z i := by
  simp only [ChanceGameForm.liftPayoff, hz, ↓reduceDIte, fig250Pay, Sum.elim_inl]

theorem fig250_beh_sum {j : Fin 2} {β : fig250Form.InfoSet j → Fin 2 → ℝ}
    (hβ : fig250Form.IsBehavioral j β) (S : fig250Form.InfoSet j) : β S 0 + β S 1 = 1 := by
  have h := (hβ S).2.2
  rwa [Fin.sum_univ_two] at h

/-- The outcome of a behavioral profile in Figure 250.1. -/
theorem fig250_bo (β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ) :
    (∀ x, fig250Form.behavOutcome fig250_finite fig250_h0 fig250Pay β [x] = β 0 fig250S0 x) ∧
    (∀ x, fig250Form.behavOutcome fig250_finite fig250_h0 fig250Pay β [1, x] =
      β 0 fig250S0 1 * β 1 fig250S1 x) ∧
    ∀ x, fig250Form.behavOutcome fig250_finite fig250_h0 fig250Pay β [1, 1, x] =
      β 0 fig250S0 1 * β 1 fig250S1 1 * β 0 fig250S2 x := by
  have e1 : ∀ x, fig250Form.behavOutcome fig250_finite fig250_h0 fig250Pay β [x] =
      β 0 fig250S0 x := fun x => by
    have e := fig250Form.behavOutcome_append_movesAt fig250_finite fig250_h0 fig250Pay β
      fig250_hm0 x
    simpa only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
      ImperfectGameForm.behavAt] using e
  have e2 : ∀ x, fig250Form.behavOutcome fig250_finite fig250_h0 fig250Pay β [1, x] =
      β 0 fig250S0 1 * β 1 fig250S1 x := fun x => by
    have e := fig250Form.behavOutcome_append_movesAt fig250_finite fig250_h0 fig250Pay β
      fig250_hm1 x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, e1]
  refine ⟨e1, e2, fun x => ?_⟩
  have e := fig250Form.behavOutcome_append_movesAt fig250_finite fig250_h0 fig250Pay β
    fig250_hm2 x
  simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
  rw [e, e2]

/-- Player `i`'s payoff after `(B, R)`. -/
noncomputable def fig250BR (β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ) (i : Fin 2) :
    ℝ :=
  β 0 fig250S2 0 * fig250W [1, 1, 0] i + β 0 fig250S2 1 * fig250W [1, 1, 1] i

/-- Player `i`'s payoff after `B`. -/
noncomputable def fig250B (β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ) (i : Fin 2) :
    ℝ :=
  β 1 fig250S1 0 * fig250W [1, 0] i + β 1 fig250S1 1 * fig250BR β i

theorem fig250_behavPayoff (β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ) (i : Fin 2) :
    fig250Form.behavPayoff fig250_finite fig250_h0 fig250Pay β i =
      β 0 fig250S0 0 * fig250W [0] i + β 0 fig250S0 1 * fig250B β i := by
  obtain ⟨b1, b2, b3⟩ := fig250_bo β
  unfold ImperfectGameForm.behavPayoff fig250B fig250BR
  rw [fig250_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [fig250_liftPayoff i (fig250_terminal_iff.mpr (Or.inl rfl)),
    fig250_liftPayoff i (fig250_terminal_iff.mpr (Or.inr (Or.inl rfl))),
    fig250_liftPayoff i (fig250_terminal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))),
    fig250_liftPayoff i (fig250_terminal_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))),
    b1, b2, b3, b3]
  ring

/-! ### Trembling hand perfect equilibria of Figure 250.1 -/

theorem fig250_noAbsentMindedness : fig250Form.NoAbsentMindedness :=
  ImperfectGameForm.HasPerfectRecall.noAbsentMindedness _ (ofChance_hasPerfectRecall _)

/-- Player 1's second agent switches to `b`. -/
theorem fig250_upd2 (β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 2) :
    fig250Form.behavPayoff fig250_finite fig250_h0 fig250Pay (agentUpdate fig250Form β 0 fig250S2 b)
        i =
      (β 0 fig250S0 0 * fig250W [0] i + β 0 fig250S0 1 * β 1 fig250S1 0 * fig250W [1, 0] i) +
        β 0 fig250S0 1 * β 1 fig250S1 1 * ∑ a, b a * fig250W [1, 1, a] i := by
  rw [fig250_behavPayoff, Fin.sum_univ_two]
  simp only [fig250B, fig250BR, agentUpdate_self,
    agentUpdate_of_ne_set _ _ fig250_S0_ne_S2, agentUpdate_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]
  ring

/-- Player 2 switches to `b`. -/
theorem fig250_upd1 (β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 2) :
    fig250Form.behavPayoff fig250_finite fig250_h0 fig250Pay (agentUpdate fig250Form β 1 fig250S1 b)
        i =
      β 0 fig250S0 0 * fig250W [0] i +
        β 0 fig250S0 1 * ∑ a, b a * ![fig250W [1, 0] i, fig250BR β i] a := by
  rw [fig250_behavPayoff, Fin.sum_univ_two]
  simp only [fig250B, fig250BR, agentUpdate_self,
    agentUpdate_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1), Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Player 1's first agent switches to `b`. -/
theorem fig250_upd0 (β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 2) :
    fig250Form.behavPayoff fig250_finite fig250_h0 fig250Pay (agentUpdate fig250Form β 0 fig250S0 b)
        i = 0 + 1 * ∑ a, b a * ![fig250W [0] i, fig250B β i] a := by
  rw [fig250_behavPayoff, Fin.sum_univ_two]
  simp only [fig250B, fig250BR, agentUpdate_self,
    agentUpdate_of_ne_set _ _ fig250_S0_ne_S2.symm,
    agentUpdate_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- The pure profile in which every agent takes the action `a`: `a = 1` is `((B, b), R)`,
`a = 0` is `((A, a), L)`. -/
def fig250Pure (a : Fin 2) : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ :=
  fun _ _ b => if b = a then 1 else 0

theorem fig250Pure_isBehavioral (j : Fin 2) (a : Fin 2) :
    fig250Form.IsBehavioral j (fig250Pure a j) :=
  fun S => isActionDist_pure fig250Form (fig250_actionsAt S a)

/-- A behavioral profile with `β₁(∅)(B) = β₂(B)(R) = β₁(B, R)(b) = 1` is `((B, b), R)`. -/
theorem fig250_eq_pure_one {β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ}
    (hβ : ∀ j, fig250Form.IsBehavioral j (β j)) (h0 : β 0 fig250S0 0 = 0)
    (h1 : β 1 fig250S1 0 = 0) (h2 : β 0 fig250S2 0 = 0) : β = fig250Pure 1 := by
  have s0 := fig250_beh_sum (hβ 0) fig250S0
  have s1 := fig250_beh_sum (hβ 1) fig250S1
  have s2 := fig250_beh_sum (hβ 0) fig250S2
  funext j S a
  fin_cases j
  · rcases fig250_infoSet0 S with rfl | rfl <;> fin_cases a <;> simp [fig250Pure] <;> linarith
  · obtain rfl := fig250_infoSet1 S
    fin_cases a <;> simp [fig250Pure] <;> linarith

/-- Figure 250.1: every trembling hand perfect equilibrium of the extensive game is
`((B, b), R)`. -/
theorem fig250_eq_of_isTHPExt {β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ}
    (h : IsTHPExt fig250Form fig250_finite fig250_h0 fig250Pay β) : β = fig250Pure 1 := by
  obtain ⟨hβ, βs, hcm, hlim, hbr⟩ :=
    (isTHPExt_iff_seq _ _ _ _ fig250_noAbsentMindedness β).1 h
  have tl : ∀ j (S : fig250Form.InfoSet j) a, Tendsto (fun n => βs n j S a) atTop
      (𝓝 (β j S a)) := fun j S a =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim j) S) a
  have pos : ∀ n j (S : fig250Form.InfoSet j) a, 0 < βs n j S a := fun n j S a =>
    (hcm n).2 j S a (fig250_actionsAt S a)
  -- player 1's second agent: `b` is strictly better
  have e2 : β 0 fig250S2 0 = 0 :=
    agent_zero_of_lt fig250Form (hβ 0 fig250S2) (fun b => fig250_upd2 (βs 0) b 0)
      (mul_pos (pos 0 0 fig250S0 1) (pos 0 1 fig250S1 1)) (c := 1)
      (fun a => by fin_cases a <;> norm_num [fig250W])
      (hbr 0 0 fig250S2 _ (isActionDist_pure _ (fig250_actionsAt _ 1))) (by norm_num [fig250W])
  have e2' : β 0 fig250S2 1 = 1 := by linarith [fig250_beh_sum (hβ 0) fig250S2]
  -- player 2: `R` is eventually strictly better
  obtain ⟨n, hn⟩ := ((tl 0 fig250S2 1).eventually
    (lt_mem_nhds (show (2 / 3 : ℝ) < β 0 fig250S2 1 by rw [e2']; norm_num))).exists
  have hBR : fig250BR (βs n) 1 = 3 * βs n 0 fig250S2 1 := by
    simp only [fig250BR, fig250W]
    norm_num
    ring
  have e1 : β 1 fig250S1 0 = 0 :=
    agent_zero_of_lt fig250Form (hβ 1 fig250S1) (fun b => fig250_upd1 (βs n) b 1)
      (pos n 0 fig250S0 1) (c := 1)
      (fun a => by fin_cases a <;> simp [hBR, fig250W]; linarith)
      (hbr n 1 fig250S1 _ (isActionDist_pure _ (fig250_actionsAt _ 1)))
      (by simp [hBR, fig250W]; linarith)
  have e1' : β 1 fig250S1 1 = 1 := by linarith [fig250_beh_sum (hβ 1) fig250S1]
  -- player 1's first agent: `B` is eventually strictly better
  have hlimB : Tendsto (fun n => fig250B (βs n) 0) atTop (𝓝 (fig250B β 0)) := by
    unfold fig250B fig250BR
    exact ((tl 1 fig250S1 0).mul tendsto_const_nhds).add ((tl 1 fig250S1 1).mul
      (((tl 0 fig250S2 0).mul tendsto_const_nhds).add ((tl 0 fig250S2 1).mul
        tendsto_const_nhds)))
  have hB3 : fig250B β 0 = 3 := by
    simp only [fig250B, fig250BR, e1, e1', e2, e2', fig250W]
    norm_num
  obtain ⟨m, hm⟩ := (hlimB.eventually
    (lt_mem_nhds (show (1 : ℝ) < fig250B β 0 by rw [hB3]; norm_num))).exists
  have e0 : β 0 fig250S0 0 = 0 :=
    agent_zero_of_lt fig250Form (hβ 0 fig250S0) (fun b => fig250_upd0 (βs m) b 0)
      one_pos (c := 1)
      (fun a => by fin_cases a <;> simp [fig250W]; linarith)
      (hbr m 0 fig250S0 _ (isActionDist_pure _ (fig250_actionsAt _ 1)))
      (by simp [fig250W]; linarith)
  exact fig250_eq_pure_one hβ e0 e1 e2

/-- Figure 250.1: `((B, b), R)` is a trembling hand perfect equilibrium of the extensive game
(there is one, Corollary 253.2, and it is `((B, b), R)`). -/
theorem fig250_isTHPExt : IsTHPExt fig250Form fig250_finite fig250_h0 fig250Pay (fig250Pure 1) := by
  obtain ⟨β, hβ⟩ := corollary_253_2_thp fig250Form fig250_finite fig250_h0 fig250Pay
  rwa [fig250_eq_of_isTHPExt hβ] at hβ

/-- **Claim** (O&R, §12.5.2, p. 251). `((A, a), L)` is not a trembling hand perfect
equilibrium of the extensive game of Figure 250.1: against any completely mixed strategies of
player 1's first agent and of player 2, the unique best response of player 1's second agent is
the pure strategy `b`; and the unique trembling hand perfect equilibrium is `((B, b), R)`. -/
theorem claim_12_5_n :
    (∀ β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ, IsCompletelyMixed fig250Form β →
      ∀ x : Fin 2 → ℝ, IsActionDist fig250Form fig250S2 x →
        ((∀ b, IsActionDist fig250Form fig250S2 b →
          fig250Form.behavPayoff fig250_finite fig250_h0 fig250Pay
              (agentUpdate fig250Form β 0 fig250S2 b) 0 ≤
            fig250Form.behavPayoff fig250_finite fig250_h0 fig250Pay
              (agentUpdate fig250Form β 0 fig250S2 x) 0) ↔ x = fun a => if a = 1 then 1 else 0)) ∧
    ¬IsTHPExt fig250Form fig250_finite fig250_h0 fig250Pay (fig250Pure 0) ∧
    ∀ β, IsTHPExt fig250Form fig250_finite fig250_h0 fig250Pay β ↔ β = fig250Pure 1 := by
  refine ⟨fun β hcm x hx => ⟨fun hbr => ?_, ?_⟩, fun h => ?_, fun β => ⟨fig250_eq_of_isTHPExt,
    fun h => h ▸ fig250_isTHPExt⟩⟩
  · have pos : ∀ j (S : fig250Form.InfoSet j) a, 0 < β j S a := fun j S a =>
      hcm.2 j S a (fig250_actionsAt S a)
    have e := agent_zero_of_lt fig250Form hx (fun b => fig250_upd2 β b 0)
      (mul_pos (pos 0 fig250S0 1) (pos 1 fig250S1 1)) (c := 1)
      (fun a => by fin_cases a <;> norm_num [fig250W])
      (hbr _ (isActionDist_pure _ (fig250_actionsAt _ 1))) (a := 0) (by norm_num [fig250W])
    have hs : x 0 + x 1 = 1 := by have := hx.2.2; rwa [Fin.sum_univ_two] at this
    funext a
    fin_cases a <;> simp <;> linarith
  · rintro rfl b hb
    refine agent_br_of_support fig250Form (isActionDist_pure _ (fig250_actionsAt _ 1))
      (fun b => fig250_upd2 β b 0) (mul_nonneg ((hcm.1 0 fig250S0).1 1)
        ((hcm.1 1 fig250S1).1 1)) (m := 3)
      (fun a => by fin_cases a <;> norm_num [fig250W]) (fun a ha => ?_) hb
    fin_cases a
    · simp at ha
    · norm_num [fig250W]
  · have := congrFun (congrFun (congrFun (fig250_eq_of_isTHPExt h) 0) fig250S0) 0
    simp [fig250Pure] at this

/-! ### Claim 12.5.j: the unique subgame perfect equilibrium -/

theorem fig250_infoFinset1 : infoFinset fig250Form fig250_finite fig250S1.1 = {[1]} := by
  ext h
  rw [mem_infoFinset, Finset.mem_singleton]
  exact Set.mem_singleton_iff

theorem fig250_infoFinset2 : infoFinset fig250Form fig250_finite fig250S2.1 = {[1, 1]} := by
  ext h
  rw [mem_infoFinset, Finset.mem_singleton]
  exact Set.mem_singleton_iff

/-- The expected payoff conditional on player 1's second information set `{(B, R)}`. -/
theorem fig250_cond2 (β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ)
    (μ : (j : Fin 2) → fig250Form.InfoSet j → List (Fin 2) → ℝ) (i : Fin 2) :
    condExpPayoff fig250Form fig250_finite fig250_h0 fig250Pay β μ fig250S2 i =
      μ 0 fig250S2 [1, 1] * fig250BR β i := by
  have p2 : ∀ x, pathProb fig250Form fig250_finite fig250_h0 fig250Pay β [1, 1] [1, 1, x] =
      β 0 fig250S2 x := fun x => by
    have e := pathProb_append_movesAt fig250Form fig250_finite fig250_h0 fig250Pay β
      (List.prefix_refl [1, 1]) fig250_hm2 x
    simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt] using e
  have hc : ∀ z, condOutcome fig250Form fig250_finite fig250_h0 fig250Pay β μ fig250S2 z =
      if [1, 1] <+: z then μ 0 fig250S2 [1, 1] *
        pathProb fig250Form fig250_finite fig250_h0 fig250Pay β [1, 1] z else 0 := by
    intro z
    unfold condOutcome
    rw [fig250_infoFinset2, Finset.sum_singleton]
  unfold condExpPayoff fig250BR
  rw [fig250_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [hc]
  have d1 : ¬ ([1, 1] : List (Fin 2)) <+: [0] := by decide
  have d2 : ¬ ([1, 1] : List (Fin 2)) <+: [1, 0] := by decide
  have d3 : ([1, 1] : List (Fin 2)) <+: [1, 1, 0] := by decide
  have d4 : ([1, 1] : List (Fin 2)) <+: [1, 1, 1] := by decide
  simp only [d1, d2, d3, d4, ↓reduceIte, p2]
  rw [fig250_liftPayoff i (fig250_terminal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))),
    fig250_liftPayoff i (fig250_terminal_iff.mpr (Or.inr (Or.inr (Or.inr rfl))))]
  ring

/-- The expected payoff conditional on player 2's information set `{B}`. -/
theorem fig250_cond1 (β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ)
    (μ : (j : Fin 2) → fig250Form.InfoSet j → List (Fin 2) → ℝ) (i : Fin 2) :
    condExpPayoff fig250Form fig250_finite fig250_h0 fig250Pay β μ fig250S1 i =
      μ 1 fig250S1 [1] * fig250B β i := by
  have p1 : ∀ x, pathProb fig250Form fig250_finite fig250_h0 fig250Pay β [1] [1, x] =
      β 1 fig250S1 x := fun x => by
    have e := pathProb_append_movesAt fig250Form fig250_finite fig250_h0 fig250Pay β
      (List.prefix_refl [1]) fig250_hm1 x
    simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt] using e
  have p2 : ∀ x, pathProb fig250Form fig250_finite fig250_h0 fig250Pay β [1] [1, 1, x] =
      β 1 fig250S1 1 * β 0 fig250S2 x := fun x => by
    have e := pathProb_append_movesAt fig250Form fig250_finite fig250_h0 fig250Pay β
      (h := [1]) (by decide) fig250_hm2 x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, p1]
  have hc : ∀ z, condOutcome fig250Form fig250_finite fig250_h0 fig250Pay β μ fig250S1 z =
      if [1] <+: z then μ 1 fig250S1 [1] *
        pathProb fig250Form fig250_finite fig250_h0 fig250Pay β [1] z else 0 := by
    intro z
    unfold condOutcome
    rw [fig250_infoFinset1, Finset.sum_singleton]
  unfold condExpPayoff fig250B fig250BR
  rw [fig250_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [hc]
  have d1 : ¬ ([1] : List (Fin 2)) <+: [0] := by decide
  have d2 : ([1] : List (Fin 2)) <+: [1, 0] := by decide
  have d3 : ([1] : List (Fin 2)) <+: [1, 1, 0] := by decide
  have d4 : ([1] : List (Fin 2)) <+: [1, 1, 1] := by decide
  simp only [d1, d2, d3, d4, ↓reduceIte, p1, p2]
  rw [fig250_liftPayoff i (fig250_terminal_iff.mpr (Or.inr (Or.inl rfl))),
    fig250_liftPayoff i (fig250_terminal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))),
    fig250_liftPayoff i (fig250_terminal_iff.mpr (Or.inr (Or.inr (Or.inr rfl))))]
  ring

/-- The expected payoff conditional on player 1's first information set `{∅}` is the expected
payoff (claim 12.2.d). -/
theorem fig250_cond0 (β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ)
    {μ : (j : Fin 2) → fig250Form.InfoSet j → List (Fin 2) → ℝ}
    (hμ : IsBeliefs fig250Form fig250_finite μ) (i : Fin 2) :
    condExpPayoff fig250Form fig250_finite fig250_h0 fig250Pay β μ fig250S0 i =
      fig250Form.behavPayoff fig250_finite fig250_h0 fig250Pay β i := by
  unfold condExpPayoff ImperfectGameForm.behavPayoff
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [claim_12_2_d fig250Form fig250_finite fig250_h0 fig250Pay β μ hμ fig250S0 rfl z]

/-- **Claim** (O&R, §12.5.2, p. 250). The game of Figure 250.1 has a unique subgame perfect
equilibrium, `((B, b), R)`: a behavioral profile is a subgame perfect equilibrium (MWG's
`IsSPNE` on the tree of the game) iff it is `((B, b), R)`. (Via claim 12.2.m: a subgame perfect
equilibrium with the trivial beliefs is a sequential equilibrium, whose sequential rationality
forces `b`, then `R`, then `B`; conversely `((B, b), R)` is trembling hand perfect, so by
Proposition 251.2 it is the profile of a sequential equilibrium, hence subgame perfect.) -/
theorem claim_12_5_j {β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ}
    (hβ : ∀ j, fig250Form.IsBehavioral j (β j)) :
    MWG.DynamicGames.IsSPNE (fig250Form.toMWG fig250_finite fig250_h0 fig250Pay)
        (fun j => fig250Form.toMWGBeh fig250_finite fig250_h0 fig250Pay (β j)) ↔
      β = fig250Pure 1 := by
  have hN : ChanceFullSupport fig250Form := chanceFullSupport_of_noChance _ fig250_noChance
  constructor
  · intro hS
    have hμ := ofChance_isBeliefs_one fig250Base fig250_finite
    have hSR := (claim_12_2_m_of_spne fig250Base fig250_finite fig250_h0 fig250Pay hN hμ hS).2.1
    have h2 := hSR 0 fig250S2 (fig250Pure 1 0) (fig250Pure_isBehavioral 0 1)
    rw [fig250_cond2, fig250_cond2] at h2
    simp only [fig250BR, update_self, fig250Pure, fig250W] at h2
    norm_num at h2
    have s2 := fig250_beh_sum (hβ 0) fig250S2
    have e2 : β 0 fig250S2 0 = 0 := by linarith [(hβ 0 fig250S2).1 0]
    have e2' : β 0 fig250S2 1 = 1 := by linarith
    have h1 := hSR 1 fig250S1 (fig250Pure 1 1) (fig250Pure_isBehavioral 1 1)
    rw [fig250_cond1, fig250_cond1] at h1
    simp only [fig250B, fig250BR, update_self, update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      fig250Pure, fig250W, e2, e2'] at h1
    norm_num at h1
    have s1 := fig250_beh_sum (hβ 1) fig250S1
    have e1 : β 1 fig250S1 0 = 0 := by linarith [(hβ 1 fig250S1).1 0]
    have e1' : β 1 fig250S1 1 = 1 := by linarith
    have h0 := hSR 0 fig250S0 (fig250Pure 1 0) (fig250Pure_isBehavioral 0 1)
    rw [fig250_cond0 _ hμ, fig250_cond0 _ hμ, fig250_behavPayoff, fig250_behavPayoff] at h0
    simp only [fig250B, fig250BR, update_self, update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      fig250Pure, fig250W, e1, e1', e2, e2'] at h0
    norm_num at h0
    have s0 := fig250_beh_sum (hβ 0) fig250S0
    have e0 : β 0 fig250S0 0 = 0 := by linarith [(hβ 0 fig250S0).1 0]
    exact fig250_eq_pure_one hβ e0 e1 e2
  · rintro rfl
    obtain ⟨μ, hμ⟩ := proposition_251_2 fig250Form fig250_finite fig250_h0 fig250Pay
      (ofChance_hasPerfectRecall _) hN fig250_isTHPExt
    exact claim_12_2_m_spne fig250Base fig250_finite fig250_h0 fig250Pay hμ

/-! ### Claim 12.5.k: the strategic form of Figure 250.1 -/

/-- Player 1's payoffs in the strategic form of Figure 250.1 (rows `(A, a), (A, b), (B, a),
(B, b)` are `0, 1, 2, 3`; columns `L, R` are `0, 1`). -/
def fig250U₁ : Fin 4 → Fin 2 → ℝ := ![![1, 1], ![1, 1], ![0, 2], ![0, 3]]

/-- Player 2's payoffs in the strategic form of Figure 250.1. -/
def fig250U₂ : Fin 4 → Fin 2 → ℝ := ![![1, 1], ![1, 1], ![2, 0], ![2, 3]]

/-- **Figure 250.1** (O&R, p. 250), right: the strategic form of the game. -/
def fig250SF : NormalForm (Fin 2) (S2 4 2) :=
  bimatrix fig250U₁ fig250U₂

/-- The profile `((A, a), L)` of the strategic form. -/
def fig250AaL : MixedProfile (S2 4 2) :=
  fun i => degenerate (pp (0 : Fin 4)
    (0 : Fin 2) i)

/-- The trembles of claim 12.5.k: `((1 - 3ε, ε, ε, ε), (1 - ε, ε))`. -/
noncomputable def fig250SFSeq (k : ℕ) : (i : Fin 2) → S2 4 2 i → ℝ :=
  mp ![1 - 3 * thpDTremble k, thpDTremble k, thpDTremble k,
    thpDTremble k] ![1 - thpDTremble k, thpDTremble k]

/-- **Claim** (O&R, §12.5.2, p. 250). `((A, a), L)` is a trembling hand perfect equilibrium of
the strategic form of Figure 250.1 (Definition 248.1). The exact best response conditions:
`(A, a)` is a best response to player 2's mixed strategy `y` iff `y(L) ≥ 2/3`, and `L` is a best
response to player 1's mixed strategy `x` iff `2 x(B, a) ≥ x(B, b)` (the book's additional "the
probability of `(A, a)` close to 1" is not needed). -/
theorem claim_12_5_k :
    IsTHPE fig250SF fig250AaL ∧
    (∀ y : Fin 2 → ℝ, IsMixedStrategy y →
      ((∀ a', ∑ b, y b * fig250U₁ a' b ≤ ∑ b, y b * fig250U₁ 0 b) ↔ 2 / 3 ≤ y 0)) ∧
    ∀ x : Fin 4 → ℝ,
      (∑ a, x a * fig250U₂ a 1 ≤ ∑ a, x a * fig250U₂ a 0 ↔ x 3 ≤ 2 * x 2) := by
  refine ⟨?_, fun y hy => ?_, fun x => ?_⟩
  · refine (isTHPE_iff_seq _ _).2 ⟨fig250SFSeq, fun k i => ?_, ?_, fun k i => ?_⟩
    · have h := thpDTremble_pos k
      have h' := thpDTremble_le k
      refine ⟨⟨fun a => ?_, ?_⟩, fun a => ?_⟩
      · fin_cases i <;> fin_cases a <;> simp [fig250SFSeq] <;> linarith
      · fin_cases i
        · change ∑ a : Fin 4, ![1 - 3 * thpDTremble k, thpDTremble k, thpDTremble k,
            thpDTremble k] a = 1
          simp [Fin.sum_univ_four]
          ring
        · change ∑ a : Fin 2, ![1 - thpDTremble k, thpDTremble k] a = 1
          simp [Fin.sum_univ_two]
      · fin_cases i <;> fin_cases a <;> simp [fig250SFSeq] <;> linarith
    · refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun a => ?_
      have t := tendsto_thpDTremble
      have t1 : Tendsto (fun k => 1 - thpDTremble k) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub t
      have t3 : Tendsto (fun k => 1 - 3 * thpDTremble k) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (t.const_mul 3)
      fin_cases i <;> fin_cases a <;> first | exact t3 | exact t | exact t1
    · have h := thpDTremble_pos k
      have h' := thpDTremble_le k
      fin_cases i
      · refine bimatrix_isBestResponse_row _ _ (fig250SFSeq k)
          (0 : Fin 4) fun a' => ?_
        fin_cases a' <;> simp [fig250SFSeq, fig250U₁, Fin.sum_univ_two] <;> nlinarith
      · refine bimatrix_isBestResponse_col _ _ (fig250SFSeq k)
          (0 : Fin 2) fun b' => ?_
        fin_cases b' <;> simp [fig250SFSeq, fig250U₂, Fin.sum_univ_four]
        nlinarith
  · have hs : y 0 + y 1 = 1 := by have := hy.2; rwa [Fin.sum_univ_two] at this
    simp only [Fin.sum_univ_two, fig250U₁]
    constructor
    · intro h
      have := h 3
      simp at this
      linarith
    · intro h a'
      fin_cases a' <;> simp <;> nlinarith [hy.1 0, hy.1 1]
  · simp only [Fin.sum_univ_four, fig250U₂, Fin.isValue, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, mul_one, Matrix.cons_val, mul_zero, add_zero]
    constructor <;> intro h <;> linarith

/-! ### Claims 12.5.o and 12.5.p: Figure 248.1 as a simultaneous-move extensive game

Player 1 (`0`) chooses `A, B, C` (`0, 1, 2`); player 2 (`1`), not informed of this choice
(information set `{A, B, C}`), chooses `A, B, C`; the payoffs are those of Figure 248.1. -/

/-- The histories of the simultaneous-move game of Figure 248.1. -/
def fig248sHist : List (List (Fin 3)) :=
  [[], [0], [1], [2], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [2, 0], [2, 1], [2, 2]]

/-- Player 1 moves at the start, player 2 after player 1's move. -/
def fig248sPlayer : List (Fin 3) → Fin 2
  | [] => 0
  | _ => 1

/-- The histories and player function (no chance moves). -/
noncomputable abbrev fig248sBase : ChanceGameForm (Fin 2) (Fin 3) :=
  ofListNoChance fig248sHist (by decide) (by decide) fig248sPlayer

/-- The information sets: `{∅}` and player 2's `{A, B, C}`. -/
def fig248sInfo : List (Fin 3) → List (List (Fin 3))
  | [] => [[]]
  | [_] => [[0], [1], [2]]
  | _ => []

/-- **Figure 248.1** (O&R, p. 248) as a simultaneous-move extensive game (O&R, p. 251). -/
noncomputable abbrev fig248sForm : ImperfectGameForm (Fin 2) (Fin 3) :=
  ofLists fig248sBase fig248sHist (fun h => some (fig248sPlayer h)) (fun _ => Iff.rfl)
    (fun _ => rfl) fig248sInfo (by decide)

/-- The payoffs: `(a, b)` gives `(u₁(a, b), u₂(a, b))` of Figure 248.1. -/
def fig248sW : List (Fin 3) → Fin 2 → ℝ
  | [a, b] => fun i => if i = 0 then fig248U₁ a b else fig248U₂ a b
  | _ => fun _ => 0

/-- The payoff functions. -/
def fig248sPay : Fin 2 → fig248sForm.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => fig248sW l i) (fun _ => 0) z.1

theorem fig248s_mem_H {h : List (Fin 3)} : h ∈ fig248sForm.base.form.H ↔ h ∈ fig248sHist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem fig248s_finite : fig248sForm.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite fig248sHist (by decide) (by decide) _)

theorem fig248s_movesAt_iff {i : Fin 2} {h : List (Fin 3)} :
    MovesAt fig248sForm.base i h ↔ (h = [] ∧ i = 0) ∨ ((∃ a, h = [a]) ∧ i = 1) := by
  rw [movesAt_iff_list (L := fig248sHist) (P := fun h => some (fig248sPlayer h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨⟨a, rfl⟩, rfl⟩)
    · decide
    · revert a
      decide

theorem fig248s_hm0 : MovesAt fig248sForm.base 0 [] := fig248s_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem fig248s_hm1 (a : Fin 3) : MovesAt fig248sForm.base 1 [a] :=
  fig248s_movesAt_iff.mpr (Or.inr ⟨⟨a, rfl⟩, rfl⟩)

theorem fig248s_h0 : fig248sForm.base.form.IsNonterminal [] := fig248s_hm0.1

/-- Player 1's information set `{∅}`. -/
noncomputable abbrev fig248sS0 : fig248sForm.InfoSet 0 := fig248sForm.infoOf fig248s_hm0

/-- Player 2's information set `{A, B, C}`. -/
noncomputable abbrev fig248sS1 : fig248sForm.InfoSet 1 := fig248sForm.infoOf (fig248s_hm1 0)

theorem fig248s_infoOf1 (a : Fin 3) : fig248sForm.infoOf (fig248s_hm1 a) = fig248sS1 :=
  Subtype.ext rfl

theorem fig248s_infoSet0 (S : fig248sForm.InfoSet 0) : S = fig248sS0 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases fig248s_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨-, h1⟩
  · rfl
  · exact absurd h1 (by decide)

theorem fig248s_infoSet1 (S : fig248sForm.InfoSet 1) : S = fig248sS1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases fig248s_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨⟨a, rfl⟩, -⟩
  · exact absurd h1 (by decide)
  · exact fig248s_infoOf1 a

theorem fig248s_actionsAt {j : Fin 2} (S : fig248sForm.InfoSet j) (a : Fin 3) :
    a ∈ fig248sForm.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rw [fig248sForm.actionsAt_info hm, ExtensiveGameForm.mem_actionSet, fig248s_mem_H]
  rcases fig248s_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨⟨b, rfl⟩, -⟩
  · revert a
    decide
  · clear hm
    revert a b
    decide

theorem fig248s_noChance (g : List (Fin 3)) : fig248sForm.base.form.player g ≠ none := by
  change some (fig248sPlayer g) ≠ none
  simp

theorem fig248s_terminal_iff {z : List (Fin 3)} :
    fig248sForm.base.form.IsFiniteTerminal z ↔ ∃ a b, z = [a, b] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [fig248s_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ fig248sHist, (∀ a : Fin 3, z ++ [a] ∉ fig248sHist) →
        ∃ a b, z = [a, b] := by decide
    exact key z hz ht
  · rintro ⟨a, b, rfl⟩
    revert a b
    decide

theorem fig248s_termSet : fig248sForm.termSet fig248s_finite =
    (Finset.univ : Finset (Fin 3 × Fin 3)).image fun p => [p.1, p.2] := by
  ext z
  rw [ImperfectGameForm.mem_termSet, fig248s_terminal_iff]
  simp [eq_comm]

theorem fig248s_liftPayoff (i : Fin 2) (a b : Fin 3) :
    fig248sForm.base.liftPayoff (fig248sPay i) [a, b] = fig248sW [a, b] i := by
  have hz : fig248sForm.base.form.IsFiniteTerminal [a, b] := fig248s_terminal_iff.mpr ⟨a, b, rfl⟩
  simp only [ChanceGameForm.liftPayoff, hz, ↓reduceDIte, fig248sPay, Sum.elim_inl]

theorem fig248s_bo (β : (j : Fin 2) → fig248sForm.InfoSet j → Fin 3 → ℝ) (a b : Fin 3) :
    fig248sForm.behavOutcome fig248s_finite fig248s_h0 fig248sPay β [a] = β 0 fig248sS0 a ∧
    fig248sForm.behavOutcome fig248s_finite fig248s_h0 fig248sPay β [a, b] =
      β 0 fig248sS0 a * β 1 fig248sS1 b := by
  have e1 : fig248sForm.behavOutcome fig248s_finite fig248s_h0 fig248sPay β [a] =
      β 0 fig248sS0 a := by
    have e := fig248sForm.behavOutcome_append_movesAt fig248s_finite fig248s_h0 fig248sPay β
      fig248s_hm0 a
    simpa only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
      ImperfectGameForm.behavAt] using e
  refine ⟨e1, ?_⟩
  have e := fig248sForm.behavOutcome_append_movesAt fig248s_finite fig248s_h0 fig248sPay β
    (fig248s_hm1 a) b
  simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
    fig248s_infoOf1] at e
  rw [e, e1]

/-- The expected payoffs: `∑_{a, b} β₁(a) β₂(b) uᵢ(a, b)`. -/
theorem fig248s_behavPayoff (β : (j : Fin 2) → fig248sForm.InfoSet j → Fin 3 → ℝ) (i : Fin 2) :
    fig248sForm.behavPayoff fig248s_finite fig248s_h0 fig248sPay β i =
      ∑ a, ∑ b, β 0 fig248sS0 a * β 1 fig248sS1 b * fig248sW [a, b] i := by
  unfold ImperfectGameForm.behavPayoff
  rw [fig248s_termSet, Finset.sum_image (fun p _ q _ h => by
    simp only [List.cons.injEq, and_true] at h
    exact Prod.ext h.1 h.2), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [(fig248s_bo β a b).2, fig248s_liftPayoff]

/-- Player 1's agent switches to `d`. -/
theorem fig248s_upd0 (β : (j : Fin 2) → fig248sForm.InfoSet j → Fin 3 → ℝ) (d : Fin 3 → ℝ) :
    fig248sForm.behavPayoff fig248s_finite fig248s_h0 fig248sPay
        (agentUpdate fig248sForm β 0 fig248sS0 d) 0 =
      0 + 1 * ∑ a, d a * ∑ b, β 1 fig248sS1 b * fig248U₁ a b := by
  rw [fig248s_behavPayoff]
  simp only [agentUpdate_self, agentUpdate_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0), fig248sW,
    ↓reduceIte, zero_add, one_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Player 2's agent switches to `d`. -/
theorem fig248s_upd1 (β : (j : Fin 2) → fig248sForm.InfoSet j → Fin 3 → ℝ) (d : Fin 3 → ℝ) :
    fig248sForm.behavPayoff fig248s_finite fig248s_h0 fig248sPay
        (agentUpdate fig248sForm β 1 fig248sS1 d) 1 =
      0 + 1 * ∑ b, d b * ∑ a, β 0 fig248sS0 a * fig248U₂ a b := by
  rw [fig248s_behavPayoff, Finset.sum_comm]
  simp only [agentUpdate_self, agentUpdate_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1), fig248sW,
    (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, zero_add, one_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- The pure profile in which both players choose `a`. -/
def fig248sPure (a : Fin 3) : (j : Fin 2) → fig248sForm.InfoSet j → Fin 3 → ℝ :=
  fun _ _ b => if b = a then 1 else 0

theorem fig248sPure_isBehavioral (j : Fin 2) (a : Fin 3) :
    fig248sForm.IsBehavioral j (fig248sPure a j) :=
  fun S => isActionDist_pure fig248sForm (fig248s_actionsAt S a)

theorem fig248s_noAbsentMindedness : fig248sForm.NoAbsentMindedness :=
  ofLists_noAbsentMindedness (by decide)

theorem fig248s_hasPerfectRecall : fig248sForm.HasPerfectRecall :=
  ofLists_hasPerfectRecall (by decide) (by decide)

/-- In the simultaneous-move version of Figure 248.1, every trembling hand perfect equilibrium
has both players choosing `B` (against completely mixed trembles `B` is strictly better than
`A` and than `C`). -/
theorem fig248s_eq_of_isTHPExt {β : (j : Fin 2) → fig248sForm.InfoSet j → Fin 3 → ℝ}
    (h : IsTHPExt fig248sForm fig248s_finite fig248s_h0 fig248sPay β) : β = fig248sPure 1 := by
  obtain ⟨hβ, βs, hcm, -, hbr⟩ :=
    (isTHPExt_iff_seq _ _ _ _ fig248s_noAbsentMindedness β).1 h
  have pos : ∀ j (S : fig248sForm.InfoSet j) a, 0 < βs 0 j S a := fun j S a =>
    (hcm 0).2 j S a (fig248s_actionsAt S a)
  have p0 := pos 0 fig248sS0
  have p1 := pos 1 fig248sS1
  have z0 : ∀ a, a ≠ 1 → β 0 fig248sS0 a = 0 := by
    intro a ha
    refine agent_zero_of_lt fig248sForm (hβ 0 fig248sS0) (fun d => fig248s_upd0 (βs 0) d)
      one_pos (c := 1) (fun a => ?_)
      (hbr 0 0 fig248sS0 _ (isActionDist_pure _ (fig248s_actionsAt _ 1))) ?_
    · fin_cases a <;> simp [Fin.sum_univ_three, fig248U₁] <;> linarith [p1 0, p1 1, p1 2]
    · fin_cases a
      · simp [Fin.sum_univ_three, fig248U₁]
        linarith [p1 0, p1 1, p1 2]
      · exact absurd rfl ha
      · simp [Fin.sum_univ_three, fig248U₁]
        linarith [p1 0, p1 1, p1 2]
  have z1 : ∀ b, b ≠ 1 → β 1 fig248sS1 b = 0 := by
    intro b hb
    refine agent_zero_of_lt fig248sForm (hβ 1 fig248sS1) (fun d => fig248s_upd1 (βs 0) d)
      one_pos (c := 1) (fun b => ?_)
      (hbr 0 1 fig248sS1 _ (isActionDist_pure _ (fig248s_actionsAt _ 1))) ?_
    · fin_cases b <;> simp [Fin.sum_univ_three, fig248U₂] <;> linarith [p0 0, p0 1, p0 2]
    · fin_cases b
      · simp [Fin.sum_univ_three, fig248U₂]
        linarith [p0 0, p0 1, p0 2]
      · exact absurd rfl hb
      · simp [Fin.sum_univ_three, fig248U₂]
        linarith [p0 0, p0 1, p0 2]
  have s0 := (hβ 0 fig248sS0).2.2
  have s1 := (hβ 1 fig248sS1).2.2
  rw [Fin.sum_univ_three] at s0 s1
  funext j S a
  fin_cases j
  · obtain rfl := fig248s_infoSet0 S
    have := z0 0 (by decide)
    have := z0 2 (by decide)
    fin_cases a <;> simp [fig248sPure] <;> linarith
  · obtain rfl := fig248s_infoSet1 S
    have := z1 0 (by decide)
    have := z1 2 (by decide)
    fin_cases a <;> simp [fig248sPure] <;> linarith

/-- In the simultaneous-move version of Figure 248.1 the pure profile `(a, a)` is a Nash
equilibrium for `a = A, C` (and `B`). -/
theorem fig248s_isBehavNE (a : Fin 3) (ha : a = 0 ∨ a = 2) :
    fig248sForm.IsBehavNE fig248s_finite fig248s_h0 fig248sPay (fig248sPure a) := by
  refine ⟨fun j => fig248sPure_isBehavioral j a, fun i β' hβ' => ?_⟩
  rw [fig248s_behavPayoff, fig248s_behavPayoff]
  fin_cases i
  · have hn := (hβ' fig248sS0).1
    have hs0 := (hβ' fig248sS0).2.2
    rw [Fin.sum_univ_three] at hs0
    rcases ha with rfl | rfl <;> simp [Fin.sum_univ_three, fig248sPure, fig248sW, fig248U₁]
    all_goals nlinarith [hn 0, hn 1, hn 2]
  · have hn := (hβ' fig248sS1).1
    have hs1 := (hβ' fig248sS1).2.2
    rw [Fin.sum_univ_three] at hs1
    rcases ha with rfl | rfl <;> simp [Fin.sum_univ_three, fig248sPure, fig248sW, fig248U₂]
    all_goals nlinarith [hn 0, hn 1, hn 2]

/-- **Claim** (O&R, §12.5.2, p. 251). In the simultaneous-move extensive game whose strategic
form is Figure 248.1, `(A, A)` and `(C, C)` are the strategy profiles of sequential equilibria
(every Nash equilibrium of a simultaneous-move game is, claim 12.5.o) but are not trembling hand
perfect equilibria; the only trembling hand perfect equilibrium is `(B, B)`. So the converse of
Proposition 251.2 fails. -/
theorem claim_12_5_p :
    (∃ μ, IsSeqEquilibrium fig248sForm fig248s_finite fig248s_h0 fig248sPay (fig248sPure 0) μ) ∧
    (∃ μ, IsSeqEquilibrium fig248sForm fig248s_finite fig248s_h0 fig248sPay (fig248sPure 2) μ) ∧
    ¬IsTHPExt fig248sForm fig248s_finite fig248s_h0 fig248sPay (fig248sPure 0) ∧
    ¬IsTHPExt fig248sForm fig248s_finite fig248s_h0 fig248sPay (fig248sPure 2) ∧
    ∀ β, IsTHPExt fig248sForm fig248s_finite fig248s_h0 fig248sPay β ↔ β = fig248sPure 1 := by
  have hN : ChanceFullSupport fig248sForm := chanceFullSupport_of_noChance _ fig248s_noChance
  have hreach : ∀ a : Fin 3, ∀ j (S : fig248sForm.InfoSet j),
      0 < ∑ h ∈ infoFinset fig248sForm fig248s_finite S.1,
        fig248sForm.behavOutcome fig248s_finite fig248s_h0 fig248sPay (fig248sPure a) h := by
    intro a j S
    fin_cases j
    · obtain rfl := fig248s_infoSet0 S
      have e : infoFinset fig248sForm fig248s_finite fig248sS0.1 = {[]} := by
        ext h
        rw [mem_infoFinset]
        change h ∈ fig248sInfo [] ↔ _
        simp [fig248sInfo]
      rw [e, Finset.sum_singleton, ImperfectGameForm.behavOutcome_nil]
      exact one_pos
    · obtain rfl := fig248s_infoSet1 S
      have e : infoFinset fig248sForm fig248s_finite fig248sS1.1 = {[0], [1], [2]} := by
        ext h
        rw [mem_infoFinset]
        change h ∈ fig248sInfo [0] ↔ _
        simp [fig248sInfo]
      rw [e, Finset.sum_insert (by decide), Finset.sum_pair (by decide), (fig248s_bo _ 0 0).1,
        (fig248s_bo _ 1 0).1, (fig248s_bo _ 2 0).1]
      fin_cases a <;> simp [fig248sPure]
  have hchance : ∀ a : Fin 3, ∀ g, fig248sForm.base.IsChanceHistory g →
      0 < fig248sForm.behavOutcome fig248s_finite fig248s_h0 fig248sPay (fig248sPure a) g :=
    fun _ g hc => absurd hc.2 (fig248s_noChance g)
  have hB : IsTHPExt fig248sForm fig248s_finite fig248s_h0 fig248sPay (fig248sPure 1) := by
    obtain ⟨β, hβ⟩ := corollary_253_2_thp fig248sForm fig248s_finite fig248s_h0 fig248sPay
    rwa [fig248s_eq_of_isTHPExt hβ] at hβ
  have hne : ∀ a : Fin 3, a ≠ 1 → fig248sPure a ≠ fig248sPure 1 := by
    intro a ha he
    have := congrFun (congrFun (congrFun he 0) fig248sS0) a
    simp [fig248sPure, ha] at this
  refine ⟨claim_12_5_o _ _ _ _ fig248s_hasPerfectRecall hN (fig248s_isBehavNE 0 (Or.inl rfl))
      (hreach 0) (hchance 0),
    claim_12_5_o _ _ _ _ fig248s_hasPerfectRecall hN (fig248s_isBehavNE 2 (Or.inr rfl))
      (hreach 2) (hchance 2),
    fun h => hne 0 (by decide) (fig248s_eq_of_isTHPExt h),
    fun h => hne 2 (by decide) (fig248s_eq_of_isTHPExt h),
    fun β => ⟨fig248s_eq_of_isTHPExt, fun h => h ▸ hB⟩⟩

/-! ### Corollary 253.2 and Proposition 251.2 without full support of chance

Chance chooses `0` with probability `1` (ending the game) and `1` with probability `0`; after
`1` the single player chooses `0` or `1`. The game is finite, has perfect information (hence
perfect recall), and has a trembling hand perfect equilibrium, but no sequential equilibrium:
the player's information set `{1}` has probability `0` under every profile, so the Bayes
beliefs there are `0` along every sequence and cannot converge to a probability measure. -/

/-- The histories of the counterexample. -/
def pfHist : List (List (Fin 2)) := [[], [0], [1], [1, 0], [1, 1]]

/-- Chance moves at the start, the player after chance's `1`. -/
def pfPlayer : List (Fin 2) → Option (Fin 1)
  | [] => none
  | _ => some 0

/-- The game form of the counterexample: chance's move `1` has probability `0`. -/
noncomputable abbrev pfBase : ChanceGameForm (Fin 1) (Fin 2) where
  form := ExtensiveGameForm.ofList pfHist (by decide) (by decide) pfPlayer
  chance _ _ := PMF.pure 0
  chance_mem h hc a ha := by
    clear ha
    obtain ⟨⟨⟨y, hy, rfl⟩, -⟩, hp⟩ := hc
    have key : ∀ a, ∀ h ∈ pfHist, pfPlayer h = none → h ++ [a] ∈ pfHist := by decide
    exact ExtensiveGameForm.mem_ofList.mpr (key a h hy hp)

/-- The counterexample as a game with perfect information. -/
noncomputable abbrev pfForm : ImperfectGameForm (Fin 1) (Fin 2) := ofChance pfBase

/-- Payoffs (immaterial): zero. -/
def pfPay : Fin 1 → pfForm.base.form.Terminal → ℝ := fun _ _ => 0

theorem pf_mem_H {h : List (Fin 2)} : h ∈ pfForm.base.form.H ↔ h ∈ pfHist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem pf_finite : pfForm.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite pfHist (by decide) (by decide) _)

theorem pf_chance : pfForm.base.IsChanceHistory [] :=
  ⟨⟨pf_mem_H.mpr (by decide), 0, pf_mem_H.mpr (by decide)⟩, rfl⟩

theorem pf_h0 : pfForm.base.form.IsNonterminal [] := pf_chance.1

theorem pf_hm : MovesAt pfForm.base 0 [1] :=
  (movesAt_iff_list (L := pfHist) (P := pfPlayer) (fun _ => Iff.rfl) (fun _ => rfl)).mpr
    (by decide)

/-- The player's information set `{1}`. -/
noncomputable abbrev pfS : pfForm.InfoSet 0 := pfForm.infoOf pf_hm

theorem pf_infoFinset : infoFinset pfForm pf_finite pfS.1 = {[1]} := by
  ext h
  rw [mem_infoFinset, Finset.mem_singleton]
  exact Set.mem_singleton_iff

/-- The information set `{1}` is reached with probability `0` under every profile. -/
theorem pf_behavOutcome (β : (j : Fin 1) → pfForm.InfoSet j → Fin 2 → ℝ) :
    pfForm.behavOutcome pf_finite pf_h0 pfPay β [1] = 0 := by
  have e := pfForm.behavOutcome_append_chance pf_finite pf_h0 pfPay β pf_chance 1
  rw [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul] at e
  rw [e]
  change (PMF.pure (0 : Fin 2) 1).toReal = 0
  simp [PMF.pure_apply]

theorem pf_not_chanceFullSupport : ¬ChanceFullSupport pfForm := by
  intro h
  apply h [] pf_chance 1 (pf_mem_H.mpr (by decide))
  change PMF.pure (0 : Fin 2) 1 = 0
  simp [PMF.pure_apply]

/-- The counterexample has no sequential equilibrium. -/
theorem pf_no_seqEquilibrium :
    ¬∃ β μ, IsSeqEquilibrium pfForm pf_finite pf_h0 pfPay β μ := by
  rintro ⟨β, μ, ⟨-, hμ⟩, -, βs, -, -, hbel⟩
  have hlim := hbel 0 pfS [1] (Set.mem_singleton _)
  have e : ∀ n, bayesBeliefs pfForm pf_finite pf_h0 pfPay (βs n) 0 pfS [1] = 0 := by
    intro n
    simp only [bayesBeliefs, pf_infoFinset, Finset.sum_singleton, pf_behavOutcome, div_zero]
  simp only [e] at hlim
  have h0 : μ 0 pfS [1] = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  have h1 := (hμ 0 pfS).2
  rw [pf_infoFinset, Finset.sum_singleton, h0] at h1
  exact zero_ne_one h1

/-- **Corollary 253.2** (O&R, p. 253) as printed is false: the counterexample is a finite
extensive game with perfect recall that has a trembling hand perfect equilibrium but no
sequential equilibrium (a chance move of probability `0` leads to an information set; the
correct statement assumes chance moves with full support, `corollary_253_2`). The same game
refutes claim 12.2.k as printed. -/
theorem corollary_253_2_printed_false :
    pfForm.HasPerfectRecall ∧ ¬ChanceFullSupport pfForm ∧
      (∃ β, IsTHPExt pfForm pf_finite pf_h0 pfPay β) ∧
      ¬∃ β μ, IsSeqEquilibrium pfForm pf_finite pf_h0 pfPay β μ :=
  ⟨ofChance_hasPerfectRecall _, pf_not_chanceFullSupport,
    corollary_253_2_thp pfForm pf_finite pf_h0 pfPay, pf_no_seqEquilibrium⟩

/-- **Proposition 251.2** (O&R, p. 251) as printed is false without full support of chance: in
the counterexample (finite, perfect recall) there is a trembling hand perfect equilibrium `β`
for which no belief system makes `(β, μ)` a sequential equilibrium. -/
theorem proposition_251_2_printed_false :
    pfForm.HasPerfectRecall ∧ ∃ β, IsTHPExt pfForm pf_finite pf_h0 pfPay β ∧
      ¬∃ μ, IsSeqEquilibrium pfForm pf_finite pf_h0 pfPay β μ := by
  obtain ⟨β, hβ⟩ := corollary_253_2_thp pfForm pf_finite pf_h0 pfPay
  exact ⟨ofChance_hasPerfectRecall _, β, hβ, fun ⟨μ, hμ⟩ => pf_no_seqEquilibrium ⟨β, μ, hμ⟩⟩

end OR.SequentialEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 252.1 (Selten's horse) and Figure 253.1 (O&R, §12.5.2, pp. 252-253)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.5.2 (pp. 252-253).

* **Example 252.1** (Selten's horse, `horseForm` of `Examples3`): `example_252_1_type1` (no Nash
  equilibrium of the first type is trembling hand perfect), `example_252_1_trembles` (the book's
  trembles `horseTrem`: completely mixed, with best responses `C`, `c` and indifference of player
  3, for `0 < ε ≤ 1/4`), `example_252_1_type2` (every Nash equilibrium of the second type is
  trembling hand perfect), `example_252_1_range` (`2ε / (1 - ε) < 1` iff `ε < 1/3`).
* **Figure 253.1** (`fig253Form`, perfect information): `claim_12_5_r` (`((L, r), R)` is a
  trembling hand perfect equilibrium of the extensive game, `fig253Trem`: player 1's second agent
  trembles more than player 2), `claim_12_5_s` (it is not one of the strategic form `fig253SF`,
  since `(L, r)` is weakly dominated by `(R, r)`).

## Departures

* Example 252.1: the printed trembles are valid only for small `ε` (`ε < 1/3` for `σ₂(d) < 1`, and
  `ε ≤ 1/4` when `β₃(R) = 1`); we use `εₙ = 1/(4(n+1))` (docs/corrections.md).
* The strategic form of Figure 253.1 is the printed table (`fig253U`).
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation MWG.NoncooperativeGames
  MWG.SimultaneousMoveGames OR.MixedCorrelatedEvolutionary Function Filter Topology

/-! ### Example 252.1: Selten's horse -/

theorem horse_noAbsentMindedness : horseForm.NoAbsentMindedness :=
  ofLists_noAbsentMindedness (by decide)

/-- Player 1's agent switches to `b`. -/
theorem horse_aupd0 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 3) :
    horseForm.behavPayoff horse_finite horse_h0 horsePay (agentUpdate horseForm β 0 horseS0 b) i =
      0 + 1 * ∑ a, b a * ![horseC β i, horseD β i] a := by
  rw [horse_behavPayoff, Fin.sum_univ_two]
  simp only [horseC, horseCd, horseD, agentUpdate_self,
    agentUpdate_of_ne _ _ (by decide : (1 : Fin 3) ≠ 0),
    agentUpdate_of_ne _ _ (by decide : (2 : Fin 3) ≠ 0), Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Player 2's agent switches to `b`. -/
theorem horse_aupd1 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 3) :
    horseForm.behavPayoff horse_finite horse_h0 horsePay (agentUpdate horseForm β 1 horseS1 b) i =
      β 0 horseS0 1 * horseD β i +
        β 0 horseS0 0 * ∑ a, b a * ![horseW [0, 0] i, horseCd β i] a := by
  rw [horse_behavPayoff, Fin.sum_univ_two]
  simp only [horseC, horseCd, horseD, agentUpdate_self,
    agentUpdate_of_ne _ _ (by decide : (0 : Fin 3) ≠ 1),
    agentUpdate_of_ne _ _ (by decide : (2 : Fin 3) ≠ 1), Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Player 3's agent switches to `b`. -/
theorem horse_aupd2 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 3) :
    horseForm.behavPayoff horse_finite horse_h0 horsePay (agentUpdate horseForm β 2 horseS2 b) i =
      β 0 horseS0 0 * β 1 horseS1 0 * horseW [0, 0] i + 1 * ∑ a, b a *
        (β 0 horseS0 0 * β 1 horseS1 1 * horseW [0, 1, a] i + β 0 horseS0 1 * horseW [1, a] i) := by
  rw [horse_behavPayoff, Fin.sum_univ_two]
  simp only [horseC, horseCd, horseD, agentUpdate_self,
    agentUpdate_of_ne _ _ (by decide : (0 : Fin 3) ≠ 2),
    agentUpdate_of_ne _ _ (by decide : (1 : Fin 3) ≠ 2)]
  ring

/-- **Example 252.1** (O&R, p. 252), first type: no Nash equilibrium of the first type
(`β₁(D) = 1`, `β₂(c) ≥ 1/3`, `β₃(L) = 1`) is trembling hand perfect: if player 1 chooses `C`
with positive probability and player 3 chooses `L` with probability close to `1`, then `d` is
better than `c` for player 2. -/
theorem example_252_1_type1 {β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ}
    (hq : 1 / 3 ≤ β 1 horseS1 0) (hr : β 2 horseS2 0 = 1) :
    ¬IsTHPExt horseForm horse_finite horse_h0 horsePay β := by
  intro h
  obtain ⟨hβ, βs, hcm, hlim, hbr⟩ :=
    (isTHPExt_iff_seq _ _ _ _ horse_noAbsentMindedness β).1 h
  have tl : ∀ j (S : horseForm.InfoSet j) a, Tendsto (fun n => βs n j S a) atTop
      (𝓝 (β j S a)) := fun j S a =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim j) S) a
  obtain ⟨n, hn⟩ := ((tl 2 horseS2 0).eventually
    (lt_mem_nhds (show (1 / 4 : ℝ) < β 2 horseS2 0 by rw [hr]; norm_num))).exists
  have hCd : horseCd (βs n) 1 = 4 * βs n 2 horseS2 0 := by
    simp only [horseCd, horseW]
    norm_num
    ring
  have e := agent_zero_of_lt horseForm (hβ 1 horseS1) (fun b => horse_aupd1 (βs n) b 1)
    ((hcm n).2 0 horseS0 0 (horse_actionsAt _ 0)) (c := 1)
    (fun a => by fin_cases a <;> simp [hCd, horseW]; linarith)
    (hbr n 1 horseS1 _ (isActionDist_pure _ (horse_actionsAt _ 1))) (a := 0)
    (by simp [hCd, horseW]; linarith)
  linarith

/-- The trembles of Example 252.1: `σ₁(D) = ε`, `σ₂(d) = 2ε / (1 - ε)`, `σ₃(R) = β₃(R)` if
`β₃(R) < 1` and `1 - ε` if `β₃(R) = 1` (here `r = β₃(R)`). -/
noncomputable def horseTrem (r ε : ℝ) : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ :=
  fun j _ => ![![1 - ε, ε], ![1 - 2 * ε / (1 - ε), 2 * ε / (1 - ε)],
    ![1 - (if r < 1 then r else 1 - ε), if r < 1 then r else 1 - ε]] j

theorem horseTrem_d_bounds {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    0 < 2 * ε / (1 - ε) ∧ 2 * ε / (1 - ε) ≤ 2 / 3 := by
  have h1 : 0 < 1 - ε := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ h1]
  linarith

/-- **Example 252.1** (O&R, p. 252), the book's trembles: for `0 < ε ≤ 1/4` and
`3/4 ≤ r` the profile `horseTrem r ε` is completely mixed, and against it player 1's
agent best responds with `C`, player 2's agent with `c`, and player 3's agent with every
strategy (`μ(D) = 1/3` makes player 3 indifferent: `L` and `R` both give `2ε`). -/
theorem example_252_1_trembles {r ε : ℝ} (hr : 3 / 4 ≤ r) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4) :
    IsCompletelyMixed horseForm (horseTrem r ε) ∧
    horseCd (horseTrem r ε) 1 ≤ horseW [0, 0] 1 ∧
    horseD (horseTrem r ε) 0 ≤ horseC (horseTrem r ε) 0 ∧
    (horseTrem r ε) 0 horseS0 0 * (horseTrem r ε) 1 horseS1 1 * horseW [0, 1, 0] 2 +
        (horseTrem r ε) 0 horseS0 1 * horseW [1, 0] 2 =
      (horseTrem r ε) 0 horseS0 0 * (horseTrem r ε) 1 horseS1 1 * horseW [0, 1, 1] 2 +
        (horseTrem r ε) 0 horseS0 1 * horseW [1, 1] 2 := by
  obtain ⟨hd, hd'⟩ := horseTrem_d_bounds hε hε'
  set ρ : ℝ := if r < 1 then r else 1 - ε with hρ
  have hρ1 : 3 / 4 ≤ ρ ∧ ρ < 1 := by
    rw [hρ]
    split_ifs with h
    · exact ⟨hr, h⟩
    · exact ⟨by linarith, by linarith⟩
  have h1 : (0 : ℝ) < 1 - ε := by linarith
  have hT : ∀ j S, horseTrem r ε j S = ![![1 - ε, ε], ![1 - 2 * ε / (1 - ε), 2 * ε / (1 - ε)],
      ![1 - ρ, ρ]] j := fun _ _ => rfl
  refine ⟨⟨fun j S => ⟨fun a => ?_, fun a ha => absurd (horse_actionsAt S a) ha, ?_⟩,
    fun j S a _ => ?_⟩, ?_, ?_, ?_⟩
  · rw [hT]
    fin_cases j <;> fin_cases a <;> simp <;> linarith
  · rw [hT, Fin.sum_univ_two]
    fin_cases j <;> simp
  · rw [hT]
    fin_cases j <;> fin_cases a <;> simp <;> linarith
  · simp only [horseCd, hT, horseW]
    norm_num
    linarith
  · simp only [horseC, horseCd, horseD, hT, horseW]
    norm_num
    nlinarith
  · simp only [hT, horseW]
    norm_num
    field_simp

/-- **Example 252.1** (O&R, p. 252), second type: every Nash equilibrium of the second type
(`β₁(C) = 1`, `β₂(c) = 1`, `β₃(R) ≥ 3/4`) is trembling hand perfect, through the book's
trembles `horseTrem` with `ε = εₙ → 0` (`εₙ ≤ 1/4`, so that `2ε / (1 - ε) < 1`). -/
theorem example_252_1_type2 {β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ}
    (hβ : ∀ j, horseForm.IsBehavioral j (β j)) (hp : β 0 horseS0 0 = 1)
    (hq : β 1 horseS1 0 = 1) (hr : 3 / 4 ≤ β 2 horseS2 1) :
    IsTHPExt horseForm horse_finite horse_h0 horsePay β := by
  have s0 := horse_beh_sum (hβ 0) horseS0
  have s1 := horse_beh_sum (hβ 1) horseS1
  have s2 := horse_beh_sum (hβ 2) horseS2
  have hr1 : β 2 horseS2 1 ≤ 1 := by linarith [(hβ 2 horseS2).1 0]
  set r := β 2 horseS2 1 with hrdef
  refine (isTHPExt_iff_seq _ _ _ _ horse_noAbsentMindedness β).2 ⟨hβ,
    fun n => horseTrem r (thpDTremble n), fun n => (example_252_1_trembles hr
      (thpDTremble_pos n) (thpDTremble_le n)).1, ?_, fun n j S b hb => ?_⟩
  · have t := tendsto_thpDTremble
    have td : Tendsto (fun n => 2 * thpDTremble n / (1 - thpDTremble n)) atTop (𝓝 0) := by
      have := (t.const_mul 2).div (tendsto_const_nhds.sub t) (by norm_num : (1 : ℝ) - 0 ≠ 0)
      rw [mul_zero, zero_div] at this
      exact this
    have tρ : Tendsto (fun n => if r < 1 then r else 1 - thpDTremble n) atTop (𝓝 r) := by
      split_ifs with h
      · exact tendsto_const_nhds
      · have e : r = 1 := le_antisymm hr1 (not_lt.mp h)
        rw [e]
        simpa using tendsto_const_nhds.sub t
    refine tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun S => tendsto_pi_nhds.2 fun a => ?_
    fin_cases j
    · obtain rfl := horse_infoSet0 S
      fin_cases a
      · simpa [horseTrem, hp] using tendsto_const_nhds.sub t
      · simpa [horseTrem, show β 0 horseS0 1 = 0 by linarith] using t
    · obtain rfl := horse_infoSet1 S
      fin_cases a
      · simpa [horseTrem, hq] using tendsto_const_nhds.sub td
      · simpa [horseTrem, show β 1 horseS1 1 = 0 by linarith] using td
    · obtain rfl := horse_infoSet2 S
      fin_cases a
      · simpa [horseTrem, show β 2 horseS2 0 = 1 - r by linarith] using tendsto_const_nhds.sub tρ
      · simpa [horseTrem] using tρ
  · obtain ⟨-, hCd, hDC, h3⟩ := example_252_1_trembles hr (thpDTremble_pos n)
      (thpDTremble_le n)
    have hT : IsCompletelyMixed horseForm (horseTrem r (thpDTremble n)) :=
      (example_252_1_trembles hr (thpDTremble_pos n) (thpDTremble_le n)).1
    have nn : ∀ j (S : horseForm.InfoSet j) a, 0 ≤ horseTrem r (thpDTremble n) j S a :=
      fun j S a => (hT.1 j S).1 a
    fin_cases j
    · obtain rfl := horse_infoSet0 S
      refine agent_br_of_support horseForm (hβ 0 horseS0)
        (fun b => horse_aupd0 (horseTrem r (thpDTremble n)) b 0)
        zero_le_one (m := horseC (horseTrem r (thpDTremble n)) 0) (fun a => ?_)
        (fun a ha => ?_) hb
      · fin_cases a
        · exact le_rfl
        · exact hDC
      · fin_cases a
        · rfl
        · exact absurd (show β 0 horseS0 1 = 0 by linarith) ha
    · obtain rfl := horse_infoSet1 S
      refine agent_br_of_support horseForm (hβ 1 horseS1)
        (fun b => horse_aupd1 (horseTrem r (thpDTremble n)) b 1)
        (nn 0 horseS0 0) (m := horseW [0, 0] 1) (fun a => ?_) (fun a ha => ?_) hb
      · fin_cases a
        · exact le_rfl
        · exact hCd
      · fin_cases a
        · rfl
        · exact absurd (show β 1 horseS1 1 = 0 by linarith) ha
    · obtain rfl := horse_infoSet2 S
      refine agent_br_of_support horseForm (hβ 2 horseS2)
        (fun b => horse_aupd2 (horseTrem r (thpDTremble n)) b 2)
        zero_le_one (m := horseTrem r (thpDTremble n) 0 horseS0 0 *
          horseTrem r (thpDTremble n) 1 horseS1 1 * horseW [0, 1, 0] 2 +
            horseTrem r (thpDTremble n) 0 horseS0 1 * horseW [1, 0] 2) (fun a => ?_)
        (fun a _ => ?_) hb
      · fin_cases a
        · exact le_rfl
        · exact h3.symm.le
      · fin_cases a
        · rfl
        · exact h3.symm

/-- **Example 252.1** (O&R, p. 252), the range of the printed trembles: `σ₂(d) = 2ε / (1 - ε)`
is a probability below one only for `ε < 1/3`; at `ε = 1/3` it is `1` (so the sequence must
start below `1/3`; with `β₃(R) = 1` and `σ₃(R) = 1 - ε` player 2's best response `c` even
needs `ε ≤ 1/4`). -/
theorem example_252_1_range :
    (∀ ε : ℝ, 0 < ε → ε < 1 → (2 * ε / (1 - ε) < 1 ↔ ε < 1 / 3)) ∧
    2 * (1 / 3 : ℝ) / (1 - 1 / 3) = 1 := by
  refine ⟨fun ε hε hε1 => ?_, by norm_num⟩
  rw [div_lt_one (by linarith)]
  constructor <;> intro h <;> linarith

/-! ### Figure 253.1

Player 1 (`0`) chooses `L = 0` or `R = 1`; after `L` player 2 (`1`) chooses `L = 0` (payoffs
`(0, 0)`) or `R = 1` (payoffs `(1, 1)`); after `R` player 1 chooses `ℓ = 0` (payoffs `(0, 0)`)
or `r = 1` (payoffs `(1, 1)`). Perfect information (`ofChance`). -/

/-- The histories of Figure 253.1. -/
def fig253Hist : List (List (Fin 2)) := [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1]]

/-- Player 2 moves after `L`, player 1 at the start and after `R`. -/
def fig253Player : List (Fin 2) → Fin 2
  | [0] => 1
  | _ => 0

/-- The histories and player function of Figure 253.1 (no chance moves). -/
noncomputable abbrev fig253Base : ChanceGameForm (Fin 2) (Fin 2) :=
  ofListNoChance fig253Hist (by decide) (by decide) fig253Player

/-- **Figure 253.1** (O&R, p. 253), a game with perfect information. -/
noncomputable abbrev fig253Form : ImperfectGameForm (Fin 2) (Fin 2) := ofChance fig253Base

/-- The payoffs of Figure 253.1 (the same for both players). -/
def fig253W : List (Fin 2) → Fin 2 → ℝ
  | [0, 1] => fun _ => 1
  | [1, 1] => fun _ => 1
  | _ => fun _ => 0

/-- The payoff functions of Figure 253.1. -/
def fig253Pay : Fin 2 → fig253Form.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => fig253W l i) (fun _ => 0) z.1

theorem fig253_mem_H {h : List (Fin 2)} : h ∈ fig253Form.base.form.H ↔ h ∈ fig253Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem fig253_finite : fig253Form.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite fig253Hist (by decide) (by decide) _)

theorem fig253_movesAt_iff {i : Fin 2} {h : List (Fin 2)} :
    MovesAt fig253Form.base i h ↔
      (h = [] ∧ i = 0) ∨ (h = [0] ∧ i = 1) ∨ (h = [1] ∧ i = 0) := by
  rw [movesAt_iff_list (L := fig253Hist) (P := fun h => some (fig253Player h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

theorem fig253_hm0 : MovesAt fig253Form.base 0 [] := fig253_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem fig253_hm1 : MovesAt fig253Form.base 1 [0] :=
  fig253_movesAt_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem fig253_hm2 : MovesAt fig253Form.base 0 [1] :=
  fig253_movesAt_iff.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))

theorem fig253_h0 : fig253Form.base.form.IsNonterminal [] := fig253_hm0.1

/-- Player 1's first information set `{∅}`. -/
noncomputable abbrev fig253S0 : fig253Form.InfoSet 0 := fig253Form.infoOf fig253_hm0

/-- Player 2's information set `{L}`. -/
noncomputable abbrev fig253S1 : fig253Form.InfoSet 1 := fig253Form.infoOf fig253_hm1

/-- Player 1's second information set `{R}`. -/
noncomputable abbrev fig253S2 : fig253Form.InfoSet 0 := fig253Form.infoOf fig253_hm2

theorem fig253_infoSet0 (S : fig253Form.InfoSet 0) : S = fig253S0 ∨ S = fig253S2 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases fig253_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨-, h1⟩ | ⟨rfl, -⟩
  · exact Or.inl rfl
  · exact absurd h1 (by decide)
  · exact Or.inr rfl

theorem fig253_infoSet1 (S : fig253Form.InfoSet 1) : S = fig253S1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases fig253_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨rfl, -⟩ | ⟨-, h1⟩
  · exact absurd h1 (by decide)
  · rfl
  · exact absurd h1 (by decide)

theorem fig253_nil_mem_S0 : ([] : List (Fin 2)) ∈ fig253S0.1 := Set.mem_singleton _

theorem fig253_nil_not_mem_S1 : ([] : List (Fin 2)) ∉ fig253S1.1 := fun h =>
  absurd (Set.mem_singleton_iff.mp h) (by decide)

theorem fig253_nil_not_mem_S2 : ([] : List (Fin 2)) ∉ fig253S2.1 := fun h =>
  absurd (Set.mem_singleton_iff.mp h) (by decide)

theorem fig253_S0_ne_S2 : fig253S0 ≠ fig253S2 := fun h =>
  fig253_nil_not_mem_S2 (h ▸ fig253_nil_mem_S0)

theorem fig253_actionsAt {j : Fin 2} (S : fig253Form.InfoSet j) (a : Fin 2) :
    a ∈ fig253Form.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rw [fig253Form.actionsAt_info hm, ExtensiveGameForm.mem_actionSet, fig253_mem_H]
  rcases fig253_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
    · revert a
      decide

theorem fig253_terminal_iff {z : List (Fin 2)} :
    fig253Form.base.form.IsFiniteTerminal z ↔
      z = [0, 0] ∨ z = [0, 1] ∨ z = [1, 0] ∨ z = [1, 1] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [fig253_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ fig253Hist, (∀ a : Fin 2, z ++ [a] ∉ fig253Hist) →
        z = [0, 0] ∨ z = [0, 1] ∨ z = [1, 0] ∨ z = [1, 1] := by decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl | rfl) <;> decide

theorem fig253_termSet :
    fig253Form.termSet fig253_finite = {[0, 0], [0, 1], [1, 0], [1, 1]} := by
  ext z
  rw [ImperfectGameForm.mem_termSet, fig253_terminal_iff]
  simp

theorem fig253_liftPayoff (i : Fin 2) {z : List (Fin 2)}
    (hz : fig253Form.base.form.IsFiniteTerminal z) :
    fig253Form.base.liftPayoff (fig253Pay i) z = fig253W z i := by
  simp only [ChanceGameForm.liftPayoff, hz, ↓reduceDIte, fig253Pay, Sum.elim_inl]

/-- Player `i`'s payoff after `L` (player 2's choice). -/
noncomputable def fig253L (β : (j : Fin 2) → fig253Form.InfoSet j → Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  β 1 fig253S1 0 * fig253W [0, 0] i + β 1 fig253S1 1 * fig253W [0, 1] i

/-- Player `i`'s payoff after `R` (player 1's second choice). -/
noncomputable def fig253R (β : (j : Fin 2) → fig253Form.InfoSet j → Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  β 0 fig253S2 0 * fig253W [1, 0] i + β 0 fig253S2 1 * fig253W [1, 1] i

theorem fig253_behavPayoff (β : (j : Fin 2) → fig253Form.InfoSet j → Fin 2 → ℝ) (i : Fin 2) :
    fig253Form.behavPayoff fig253_finite fig253_h0 fig253Pay β i =
      β 0 fig253S0 0 * fig253L β i + β 0 fig253S0 1 * fig253R β i := by
  have e1 : ∀ x, fig253Form.behavOutcome fig253_finite fig253_h0 fig253Pay β [x] =
      β 0 fig253S0 x := fun x => by
    have e := fig253Form.behavOutcome_append_movesAt fig253_finite fig253_h0 fig253Pay β
      fig253_hm0 x
    simpa only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
      ImperfectGameForm.behavAt] using e
  have e2 : ∀ x, fig253Form.behavOutcome fig253_finite fig253_h0 fig253Pay β [0, x] =
      β 0 fig253S0 0 * β 1 fig253S1 x := fun x => by
    have e := fig253Form.behavOutcome_append_movesAt fig253_finite fig253_h0 fig253Pay β
      fig253_hm1 x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, e1]
  have e3 : ∀ x, fig253Form.behavOutcome fig253_finite fig253_h0 fig253Pay β [1, x] =
      β 0 fig253S0 1 * β 0 fig253S2 x := fun x => by
    have e := fig253Form.behavOutcome_append_movesAt fig253_finite fig253_h0 fig253Pay β
      fig253_hm2 x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, e1]
  unfold ImperfectGameForm.behavPayoff fig253L fig253R
  rw [fig253_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [fig253_liftPayoff i (fig253_terminal_iff.mpr (Or.inl rfl)),
    fig253_liftPayoff i (fig253_terminal_iff.mpr (Or.inr (Or.inl rfl))),
    fig253_liftPayoff i (fig253_terminal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))),
    fig253_liftPayoff i (fig253_terminal_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))),
    e2, e2, e3, e3]
  ring

theorem fig253_upd0 (β : (j : Fin 2) → fig253Form.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 2) :
    fig253Form.behavPayoff fig253_finite fig253_h0 fig253Pay
        (agentUpdate fig253Form β 0 fig253S0 b) i =
      0 + 1 * ∑ a, b a * ![fig253L β i, fig253R β i] a := by
  rw [fig253_behavPayoff, Fin.sum_univ_two]
  simp only [fig253L, fig253R, agentUpdate_self, agentUpdate_of_ne_set _ _ fig253_S0_ne_S2.symm,
    agentUpdate_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

theorem fig253_upd1 (β : (j : Fin 2) → fig253Form.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 2) :
    fig253Form.behavPayoff fig253_finite fig253_h0 fig253Pay
        (agentUpdate fig253Form β 1 fig253S1 b) i =
      β 0 fig253S0 1 * fig253R β i + β 0 fig253S0 0 * ∑ a, b a * fig253W [0, a] i := by
  rw [fig253_behavPayoff, Fin.sum_univ_two]
  simp only [fig253L, fig253R, agentUpdate_self,
    agentUpdate_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1)]
  ring

theorem fig253_upd2 (β : (j : Fin 2) → fig253Form.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 2) :
    fig253Form.behavPayoff fig253_finite fig253_h0 fig253Pay
        (agentUpdate fig253Form β 0 fig253S2 b) i =
      β 0 fig253S0 0 * fig253L β i + β 0 fig253S0 1 * ∑ a, b a * fig253W [1, a] i := by
  rw [fig253_behavPayoff, Fin.sum_univ_two]
  simp only [fig253L, fig253R, agentUpdate_self, agentUpdate_of_ne_set _ _ fig253_S0_ne_S2,
    agentUpdate_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]

theorem fig253_noAbsentMindedness : fig253Form.NoAbsentMindedness :=
  ImperfectGameForm.HasPerfectRecall.noAbsentMindedness _ (ofChance_hasPerfectRecall _)

open Classical in
/-- The profile `((L, r), R)`: player 1's first agent `L`, her second agent `r`, player 2 `R`. -/
noncomputable def fig253LrR : (j : Fin 2) → fig253Form.InfoSet j → Fin 2 → ℝ :=
  fun _ S a => if ([] : List (Fin 2)) ∈ S.1 then (if a = 0 then 1 else 0) else
    (if a = 1 then 1 else 0)

open Classical in
/-- The trembles of claim 12.5.r: player 1's first agent plays `R` with probability `ε`, player
2 plays `L` with probability `ε`, and player 1's second agent, trembling more, plays `ℓ` with
probability `2ε`. -/
noncomputable def fig253Trem (ε : ℝ) : (j : Fin 2) → fig253Form.InfoSet j → Fin 2 → ℝ :=
  fun j S => if ([] : List (Fin 2)) ∈ S.1 then ![1 - ε, ε] else
    if j = 1 then ![ε, 1 - ε] else ![2 * ε, 1 - 2 * ε]

/-- **Claim** (O&R, §12.5.2, p. 252). `((L, r), R)` is a trembling hand perfect equilibrium of
the extensive game of Figure 253.1: take trembles in which player 1's second agent trembles more
than player 2 (`L` gives player 1's first agent `σ₂(R) = 1 - ε`, `R` gives `σ₁(R)(r) = 1 - 2ε`). -/
theorem claim_12_5_r : IsTHPExt fig253Form fig253_finite fig253_h0 fig253Pay fig253LrR := by
  have v0 : ∀ ε, fig253Trem ε 0 fig253S0 = ![1 - ε, ε] := fun ε => by
    simp [fig253Trem, fig253_nil_mem_S0]
  have v1 : ∀ ε, fig253Trem ε 1 fig253S1 = ![ε, 1 - ε] := fun ε => by
    simp [fig253Trem, fig253_nil_not_mem_S1]
  have v2 : ∀ ε, fig253Trem ε 0 fig253S2 = ![2 * ε, 1 - 2 * ε] := fun ε => by
    simp [fig253Trem, fig253_nil_not_mem_S2]
  have w0 : fig253LrR 0 fig253S0 = fun a => if a = 0 then 1 else 0 := by
    funext a
    simp [fig253LrR, fig253_nil_mem_S0]
  have w1 : fig253LrR 1 fig253S1 = fun a => if a = 1 then 1 else 0 := by
    funext a
    simp [fig253LrR, fig253_nil_not_mem_S1]
  have w2 : fig253LrR 0 fig253S2 = fun a => if a = 1 then 1 else 0 := by
    funext a
    simp [fig253LrR, fig253_nil_not_mem_S2]
  have hβ : ∀ j, fig253Form.IsBehavioral j (fig253LrR j) := by
    intro j S
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rcases fig253_infoSet0 S with rfl | rfl
      · rw [w0]
        exact isActionDist_pure _ (fig253_actionsAt _ 0)
      · rw [w2]
        exact isActionDist_pure _ (fig253_actionsAt _ 1)
    · obtain rfl := fig253_infoSet1 S
      rw [w1]
      exact isActionDist_pure _ (fig253_actionsAt _ 1)
  refine (isTHPExt_iff_seq _ _ _ _ fig253_noAbsentMindedness _).2 ⟨hβ,
    fun n => fig253Trem (thpDTremble n), fun n => ?_, ?_, fun n j S b hb => ?_⟩
  · have h := thpDTremble_pos n
    have h' := thpDTremble_le n
    refine ⟨fun j S => ⟨fun a => ?_, fun a ha => absurd (fig253_actionsAt S a) ha, ?_⟩,
      fun j S a _ => ?_⟩
    · rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> dsimp only
      · rcases fig253_infoSet0 S with rfl | rfl
        · rw [v0]; fin_cases a <;> simp <;> linarith
        · rw [v2]; fin_cases a <;> simp <;> linarith
      · obtain rfl := fig253_infoSet1 S
        rw [v1]; fin_cases a <;> simp <;> linarith
    · rw [Fin.sum_univ_two]
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> dsimp only
      · rcases fig253_infoSet0 S with rfl | rfl
        · rw [v0]; simp
        · rw [v2]; simp
      · obtain rfl := fig253_infoSet1 S
        rw [v1]; simp
    · rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> dsimp only
      · rcases fig253_infoSet0 S with rfl | rfl
        · rw [v0]; fin_cases a <;> simp <;> linarith
        · rw [v2]; fin_cases a <;> simp <;> linarith
      · obtain rfl := fig253_infoSet1 S
        rw [v1]; fin_cases a <;> simp <;> linarith
  · have t := tendsto_thpDTremble
    have t1 : Tendsto (fun n => 1 - thpDTremble n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub t
    have t2 : Tendsto (fun n => 2 * thpDTremble n) atTop (𝓝 0) := by
      simpa using t.const_mul 2
    have t3 : Tendsto (fun n => 1 - 2 * thpDTremble n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub t2
    refine tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun S => tendsto_pi_nhds.2 fun a => ?_
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rcases fig253_infoSet0 S with rfl | rfl
      · simp only [v0, w0]
        fin_cases a
        · simpa using t1
        · simpa using t
      · simp only [v2, w2]
        fin_cases a
        · simpa using t2
        · simpa using t3
    · obtain rfl := fig253_infoSet1 S
      simp only [v1, w1]
      fin_cases a
      · simpa using t
      · simpa using t1
  · have h := thpDTremble_pos n
    have h' := thpDTremble_le n
    have nn0 : 0 ≤ fig253Trem (thpDTremble n) 0 fig253S0 0 := by rw [v0]; simp; linarith
    have nn1 : 0 ≤ fig253Trem (thpDTremble n) 0 fig253S0 1 := by rw [v0]; simp; linarith
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> dsimp only
    · rcases fig253_infoSet0 S with rfl | rfl
      · refine agent_br_of_support fig253Form (hβ 0 fig253S0)
          (fun b => fig253_upd0 (fig253Trem (thpDTremble n)) b 0) zero_le_one
          (m := 1 - thpDTremble n) (fun a => ?_) (fun a ha => ?_) hb
        · fin_cases a
          · simp [fig253L, v1, fig253W]
          · simp [fig253R, v2, fig253W]
            linarith
        · rw [w0] at ha
          fin_cases a
          · simp [fig253L, v1, fig253W]
          · simp at ha
      · refine agent_br_of_support fig253Form (hβ 0 fig253S2)
          (fun b => fig253_upd2 (fig253Trem (thpDTremble n)) b 0) nn1 (m := 1)
          (fun a => ?_) (fun a ha => ?_) hb
        · fin_cases a <;> simp [fig253W]
        · rw [w2] at ha
          fin_cases a
          · simp at ha
          · simp [fig253W]
    · obtain rfl := fig253_infoSet1 S
      refine agent_br_of_support fig253Form (hβ 1 fig253S1)
        (fun b => fig253_upd1 (fig253Trem (thpDTremble n)) b 1) nn0 (m := 1)
        (fun a => ?_) (fun a ha => ?_) hb
      · fin_cases a <;> simp [fig253W]
      · rw [w1] at ha
        fin_cases a
        · simp at ha
        · simp [fig253W]

/-- Payoffs of the strategic form of Figure 253.1 (the same for both players; rows `(L, ℓ),
(L, r), (R, ℓ), (R, r)` are `0, 1, 2, 3`; columns `L, R` are `0, 1`). -/
def fig253U : Fin 4 → Fin 2 → ℝ := ![![0, 1], ![0, 1], ![0, 0], ![1, 1]]

/-- **Figure 253.1** (O&R, p. 253), right: the strategic form of the game. -/
def fig253SF : NormalForm (Fin 2) (S2 4 2) := bimatrix fig253U fig253U

/-- **Claim** (O&R, §12.5.2, p. 252). `((L, r), R)` is not a trembling hand perfect equilibrium
of the strategic form of Figure 253.1, since `(L, r)` is weakly dominated by `(R, r)` (claim
12.5.g). Together with claim 12.5.r: the set of trembling hand perfect equilibria of an extensive
game is not a subset of that of its strategic form, and in a trembling hand perfect equilibrium
of an extensive game a player may use a weakly dominated strategy. -/
theorem claim_12_5_s :
    OR.Rationalizability.IsWeaklyDominated fig253SF 0 (1 : Fin 4) ∧
      ¬IsTHPE fig253SF (fun i => degenerate (pp (1 : Fin 4) (1 : Fin 2) i)) := by
  have hd : WeaklyDominates fig253SF 0 (3 : Fin 4) (1 : Fin 4) :=
    (bimatrix_weaklyDominates_zero_iff _ _ _ _).2 ⟨fun b => by fin_cases b <;> norm_num [fig253U],
      0, by norm_num [fig253U]⟩
  have hw : OR.Rationalizability.IsWeaklyDominated fig253SF 0 (1 : Fin 4) :=
    (OR.Rationalizability.isWeaklyDominated_iff_mixedWeaklyDominated _ _ _).2
      ⟨_, isMixedStrategy_pureMixed _, mixedWeaklyDominates_pureMixed hd⟩
  refine ⟨hw, fun h => ?_⟩
  have h1 := claim_12_5_g_action fig253SF h 0 _ hw
  have h2 : (degenerate (pp (1 : Fin 4) (1 : Fin 2) 0)).1 (1 : Fin 4) = 1 := by
    rw [degenerate_val]
    unfold pureMixed
    split_ifs with h3
    · rfl
    · exact absurd rfl h3
  rw [h2] at h1
  exact one_ne_zero h1

end OR.SequentialEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Kreps-Wilson genericity claim (O&R, §12.5.2, p. 252)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.5.2, p. 252: after the
example showing that the converse of Proposition 251.2 fails (claim 12.5.p), the book says that
the converse is "almost" true: for almost every game the strategy profile of almost every
sequential equilibrium is a trembling hand perfect equilibrium (Kreps and Wilson 1982b,
Theorems 1 and 3).

* **The claim, stated** (`KrepsWilsonGenericity`): for a finite game form with perfect recall and
  chance moves of full support, for Lebesgue-almost every payoff vector `w ∈ ℝ^{N × Z}` (`Z` the
  terminal histories, `payOfVec`) the set of profiles of sequential equilibria that are not
  trembling hand perfect is nowhere dense in the set of profiles of sequential equilibria
  (`AlmostEverySeqIsTHP`; for the semialgebraic sets in question, nowhere dense is the same as
  of lower dimension). The general statement is OPEN here: its proof needs semialgebraic
  dimension theory (generic finiteness of equilibrium outcomes), which is not formalised.
* **The genericity qualifier is needed** (`claim_12_5_q_not_every_game`): for the
  simultaneous-move game of Figure 248.1 the profiles of sequential equilibria that are not
  trembling hand perfect form a nonempty relatively open set, so the conclusion fails at that
  payoff vector.
* **A generic perturbation restores it** (`claim_12_5_q_perturbed`): adding any bonus `ε > 0` to
  each player's payoff from `B` makes `B` strictly dominant; then the only profile of a
  sequential equilibrium is `(B, B)`, it is trembling hand perfect, and the conclusion holds.
  So on the line `ε ↦ payoffs(ε)` through Figure 248.1 the conclusion fails at `ε = 0` and holds
  for every `ε > 0` (`claim_12_5_q`).
* Tool: `isBehavNE_of_isSeqEquilibrium` (the profile of a sequential equilibrium is a Nash
  equilibrium; perfect recall, chance with full support; MWG's `isWeakPBE_of_isSequentialEq`
  and `isNashB_of_isWeakPBE` through the bridges).
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation MWG.NoncooperativeGames
  MWG.SimultaneousMoveGames OR.MixedCorrelatedEvolutionary Function Filter Topology

/-! ### The statement of the claim -/

variable {N A : Type*} [DecidableEq N] [DecidableEq A] [Fintype A] (F : ImperfectGameForm N A)
  (hfin : F.base.form.H.Finite) (h0 : F.base.form.IsNonterminal [])

/-- The strategy profiles of sequential equilibria of the game `F` with payoffs `u`. -/
def seqEqProfiles (u : N → F.base.form.Terminal → ℝ) : Set ((j : N) → F.InfoSet j → A → ℝ) :=
  {β | ∃ μ, IsSeqEquilibrium F hfin h0 u β μ}

/-- The profiles of sequential equilibria that are not trembling hand perfect, as a subset of
the space of profiles of sequential equilibria (with the subspace topology). -/
def nonTHPSeqProfiles (u : N → F.base.form.Terminal → ℝ) :
    Set (seqEqProfiles F hfin h0 u) :=
  {β | ¬IsTHPExt F hfin h0 u β.1}

/-- "Almost every sequential equilibrium is trembling hand perfect" for the payoffs `u`: the
profiles of sequential equilibria that are not trembling hand perfect are nowhere dense among the
profiles of sequential equilibria. -/
def AlmostEverySeqIsTHP (u : N → F.base.form.Terminal → ℝ) : Prop :=
  IsNowhereDense (nonTHPSeqProfiles F hfin h0 u)

/-- The payoff functions of a payoff vector `w ∈ ℝ^{N × Z}` (`Z` the finite set of terminal
histories; infinite terminal histories, which a finite game does not have, get `0`). -/
noncomputable def payOfVec (w : N → F.termSet hfin → ℝ) : N → F.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => if hl : l ∈ F.termSet hfin then w i ⟨l, hl⟩ else 0)
    (fun _ => 0) z.1

open MeasureTheory in
/-- **Claim** (O&R, §12.5.2, p. 252), stated (OPEN). Kreps and Wilson (1982b, Theorems 1 and 3):
for a finite game form with perfect recall (and chance moves of full support), for Lebesgue-almost
every payoff vector `w ∈ ℝ^{N × Z}` the profiles of sequential equilibria that are not trembling
hand perfect are nowhere dense among the profiles of sequential equilibria. Not proved here (see
docs/source-map.md); `claim_12_5_q` proves what is in reach. -/
def KrepsWilsonGenericity [Fintype N] : Prop :=
  F.HasPerfectRecall → ChanceFullSupport F →
    ∀ᵐ w ∂(volume : Measure (N → F.termSet hfin → ℝ)),
      AlmostEverySeqIsTHP F hfin h0 (payOfVec F hfin w)

/-- The profile of a sequential equilibrium is a Nash equilibrium (perfect recall, chance moves
of full support). -/
theorem isBehavNE_of_isSeqEquilibrium (u : N → F.base.form.Terminal → ℝ)
    (hPR : F.HasPerfectRecall) (hN : ChanceFullSupport F) {β : (j : N) → F.InfoSet j → A → ℝ}
    {μ : (j : N) → F.InfoSet j → List A → ℝ} (h : IsSeqEquilibrium F hfin h0 u β μ) :
    F.IsBehavNE hfin h0 u β :=
  (isBehavNE_iff_isNashB F hfin h0 u β).2 (MWG.DynamicGames.isNashB_of_isWeakPBE _
    ((F.hasPerfectRecall_iff_toMWG hfin h0 u).mp hPR)
    (MWG.DynamicGames.isWeakPBE_of_isSequentialEq _ ((definition_225_1 F hfin h0 u hN β μ).mp h)))

/-- If the set of profiles of sequential equilibria that are not trembling hand perfect contains
a nonempty set that is open in the space of profiles of sequential equilibria, the conclusion of
the claim fails. -/
theorem not_almostEverySeqIsTHP_of_open (u : N → F.base.form.Terminal → ℝ)
    {U : Set (seqEqProfiles F hfin h0 u)} (hU : IsOpen U) (hne : U.Nonempty)
    (hsub : U ⊆ nonTHPSeqProfiles F hfin h0 u) : ¬AlmostEverySeqIsTHP F hfin h0 u := by
  intro h
  obtain ⟨x, hx⟩ := hne
  have h1 : U ⊆ interior (closure (nonTHPSeqProfiles F hfin h0 u)) :=
    interior_maximal (hsub.trans subset_closure) hU
  have h2 := h1 hx
  rw [AlmostEverySeqIsTHP, IsNowhereDense] at h
  rw [h] at h2
  exact h2

/-- If every profile of a sequential equilibrium is trembling hand perfect, the conclusion of the
claim holds. -/
theorem almostEverySeqIsTHP_of_forall (u : N → F.base.form.Terminal → ℝ)
    (h : ∀ β μ, IsSeqEquilibrium F hfin h0 u β μ → IsTHPExt F hfin h0 u β) :
    AlmostEverySeqIsTHP F hfin h0 u := by
  have e : nonTHPSeqProfiles F hfin h0 u = ∅ := by
    ext ⟨β, μ, hμ⟩
    simp only [nonTHPSeqProfiles, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact h β μ hμ
  rw [AlmostEverySeqIsTHP, e]
  exact isNowhereDense_empty

/-! ### Figure 248.1: the conclusion fails -/

/-- **Claim** (O&R, §12.5.2, p. 252): the qualifier "for almost every game" cannot be dropped. In
the simultaneous-move game of Figure 248.1 (claim 12.5.p) the profiles of sequential equilibria
that are not trembling hand perfect (all but `(B, B)`; among them `(A, A)` and `(C, C)`) form a
nonempty open subset of the space of profiles of sequential equilibria, so they are not nowhere
dense there. -/
theorem claim_12_5_q_not_every_game :
    ¬AlmostEverySeqIsTHP fig248sForm fig248s_finite fig248s_h0 fig248sPay := by
  obtain ⟨⟨μ, hμ⟩, -, -, -, hiff⟩ := claim_12_5_p
  refine not_almostEverySeqIsTHP_of_open _ _ _ _
    (U := {x | x.1 ≠ fig248sPure 1}) ?_ ⟨⟨fig248sPure 0, μ, hμ⟩, ?_⟩ ?_
  · exact isOpen_ne.preimage continuous_subtype_val
  · intro he
    have := congrFun (congrFun (congrFun he 0) fig248sS0) 0
    simp [fig248sPure] at this
  · intro x hx h
    exact hx ((hiff x.1).1 h)

/-! ### A perturbation of Figure 248.1: the conclusion holds -/

/-- Figure 248.1 perturbed, the bonus for choosing `B`: player `i` gets `1` when her own action
is `B` (`1`). -/
def fig248sBonus : List (Fin 3) → Fin 2 → ℝ
  | [a, b] => fun i => if i = 0 then (if a = 1 then 1 else 0) else (if b = 1 then 1 else 0)
  | _ => fun _ => 0

/-- The payoffs of Figure 248.1 with the bonus `ε` added to each player's payoff from `B`. -/
def fig248sPayε (ε : ℝ) : Fin 2 → fig248sForm.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => fig248sW l i + ε * fig248sBonus l i) (fun _ => 0) z.1

theorem fig248sPayε_zero : fig248sPayε 0 = fig248sPay := by
  funext i z
  simp [fig248sPayε, fig248sPay]

theorem fig248sε_behavPayoff (ε : ℝ) (β : (j : Fin 2) → fig248sForm.InfoSet j → Fin 3 → ℝ)
    (i : Fin 2) :
    fig248sForm.behavPayoff fig248s_finite fig248s_h0 (fig248sPayε ε) β i =
      ∑ a, ∑ b, β 0 fig248sS0 a * β 1 fig248sS1 b *
        (fig248sW [a, b] i + ε * fig248sBonus [a, b] i) := by
  unfold ImperfectGameForm.behavPayoff
  rw [fig248s_termSet, Finset.sum_image (fun p _ q _ h => by
    simp only [List.cons.injEq, and_true] at h
    exact Prod.ext h.1 h.2), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hz : fig248sForm.base.form.IsFiniteTerminal [a, b] := fig248s_terminal_iff.mpr ⟨a, b, rfl⟩
  have e : fig248sForm.behavOutcome fig248s_finite fig248s_h0 (fig248sPayε ε) β [a, b] =
      β 0 fig248sS0 a * β 1 fig248sS1 b := (fig248s_bo β a b).2
  rw [e]
  simp only [ChanceGameForm.liftPayoff, hz, ↓reduceDIte, fig248sPayε, Sum.elim_inl]


/-- **Claim** (O&R, §12.5.2, p. 252), perturbed game: with the bonus `ε > 0`, `B` is strictly
dominant for both players. -/
theorem fig248sε_dominant {ε : ℝ} (hε : 0 < ε) (a b : Fin 3) (ha : a ≠ 1) :
    fig248sW [a, b] 0 + ε * fig248sBonus [a, b] 0 <
      fig248sW [1, b] 0 + ε * fig248sBonus [1, b] 0 ∧
    fig248sW [b, a] 1 + ε * fig248sBonus [b, a] 1 <
      fig248sW [b, 1] 1 + ε * fig248sBonus [b, 1] 1 := by
  fin_cases a <;> fin_cases b <;> simp_all [fig248sW, fig248sBonus, fig248U₁, fig248U₂] <;> linarith

/-- The arithmetic behind `fig248sε_eq_of_isBehavNE`: if neither player gains by switching to
`B` in the perturbed game, both put probability `0` on `A` and on `C`. -/
theorem fig248sε_aux {ε x0 x1 x2 y0 y1 y2 : ℝ} (hε : 0 < ε) (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1)
    (hx2 : 0 ≤ x2) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (sx : x0 + x1 + x2 = 1)
    (sy : y0 + y1 + y2 = 1)
    (d0 : y1 + 2 * y2 + ε * (y0 + y1 + y2) ≤
      x1 * y1 + 2 * x1 * y2 + 2 * x2 * y2 + ε * x1 * (y0 + y1 + y2))
    (d1 : x1 + 2 * x2 + ε * (x0 + x1 + x2) ≤
      y1 * x1 + 2 * x2 * y1 + 2 * x2 * y2 + ε * y1 * (x0 + x1 + x2)) :
    x0 = 0 ∧ x2 = 0 ∧ y0 = 0 ∧ y2 = 0 := by
  have e1 : ε * (y0 + y1 + y2) = ε := by rw [sy, mul_one]
  have e2 : ε * x1 * (y0 + y1 + y2) = ε * x1 := by rw [sy, mul_one]
  have e3 : ε * (x0 + x1 + x2) = ε := by rw [sx, mul_one]
  have e4 : ε * y1 * (x0 + x1 + x2) = ε * y1 := by rw [sx, mul_one]
  have e5 : (x0 + x1 + x2) * (y1 + 2 * y2) = y1 + 2 * y2 := by rw [sx, one_mul]
  have e6 : (y0 + y1 + y2) * (x1 + 2 * x2) = x1 + 2 * x2 := by rw [sy, one_mul]
  have k0 : ε * x0 + ε * x2 ≤ 0 := by
    nlinarith [mul_nonneg hx0 hy1, mul_nonneg hx0 hy2, mul_nonneg hx2 hy1]
  have k1 : ε * y0 + ε * y2 ≤ 0 := by
    nlinarith [mul_nonneg hy0 hx1, mul_nonneg hy0 hx2, mul_nonneg hy2 hx1]
  have p0 := mul_nonneg hε.le hx0
  have p2 := mul_nonneg hε.le hx2
  have q0 := mul_nonneg hε.le hy0
  have q2 := mul_nonneg hε.le hy2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hε) hx0
  · exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hε) hx2
  · exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hε) hy0
  · exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hε) hy2

/-- In the perturbed game (`ε > 0`) the only Nash equilibrium is `(B, B)`: a player who puts
positive probability on `A` or `C` gains by switching to `B`. -/
theorem fig248sε_eq_of_isBehavNE {ε : ℝ} (hε : 0 < ε)
    {β : (j : Fin 2) → fig248sForm.InfoSet j → Fin 3 → ℝ}
    (h : fig248sForm.IsBehavNE fig248s_finite fig248s_h0 (fig248sPayε ε) β) :
    β = fig248sPure 1 := by
  obtain ⟨hβ, hne⟩ := h
  have d0 := hne 0 (fig248sPure 1 0) (fig248sPure_isBehavioral 0 1)
  have d1 := hne 1 (fig248sPure 1 1) (fig248sPure_isBehavioral 1 1)
  rw [fig248sε_behavPayoff, fig248sε_behavPayoff] at d0 d1
  simp only [update_self, update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at d0 d1
  simp [Fin.sum_univ_three, fig248sPure, fig248sW, fig248U₁, fig248U₂, fig248sBonus] at d0 d1
  have hx := (hβ 0 fig248sS0).1
  have hy := (hβ 1 fig248sS1).1
  have sx := (hβ 0 fig248sS0).2.2
  have sy := (hβ 1 fig248sS1).2.2
  rw [Fin.sum_univ_three] at sx sy
  obtain ⟨z0, z2, w0, w2⟩ := fig248sε_aux hε (hx 0) (hx 1) (hx 2) (hy 0) (hy 1) (hy 2) sx sy
    (by linarith) (by linarith)
  funext j S a
  fin_cases j
  · obtain rfl := fig248s_infoSet0 S
    fin_cases a <;> simp [fig248sPure] <;> linarith
  · obtain rfl := fig248s_infoSet1 S
    fin_cases a <;> simp [fig248sPure] <;> linarith

/-- **Claim** (O&R, §12.5.2, p. 252), a generic perturbation restores the conclusion. Adding a
bonus `ε > 0` to each player's payoff from `B` in the game of Figure 248.1, the only profile of a
sequential equilibrium is `(B, B)`; it is the profile of a sequential equilibrium and trembling
hand perfect; so almost every (indeed every) sequential equilibrium profile is trembling hand
perfect. -/
theorem claim_12_5_q_perturbed {ε : ℝ} (hε : 0 < ε) :
    (∀ β μ, IsSeqEquilibrium fig248sForm fig248s_finite fig248s_h0 (fig248sPayε ε) β μ →
      β = fig248sPure 1) ∧
    (∃ μ, IsSeqEquilibrium fig248sForm fig248s_finite fig248s_h0 (fig248sPayε ε)
      (fig248sPure 1) μ) ∧
    IsTHPExt fig248sForm fig248s_finite fig248s_h0 (fig248sPayε ε) (fig248sPure 1) ∧
    AlmostEverySeqIsTHP fig248sForm fig248s_finite fig248s_h0 (fig248sPayε ε) := by
  have hN : ChanceFullSupport fig248sForm := chanceFullSupport_of_noChance _ fig248s_noChance
  have hse : ∀ β μ, IsSeqEquilibrium fig248sForm fig248s_finite fig248s_h0 (fig248sPayε ε) β μ →
      β = fig248sPure 1 := fun β μ h => fig248sε_eq_of_isBehavNE hε
    (isBehavNE_of_isSeqEquilibrium _ _ _ _ fig248s_hasPerfectRecall hN h)
  obtain ⟨β, hβ⟩ := corollary_253_2_thp fig248sForm fig248s_finite fig248s_h0 (fig248sPayε ε)
  obtain ⟨μ, hμ⟩ := proposition_251_2 fig248sForm fig248s_finite fig248s_h0 (fig248sPayε ε)
    fig248s_hasPerfectRecall hN hβ
  obtain rfl := hse β μ hμ
  refine ⟨hse, ⟨μ, hμ⟩, hβ, almostEverySeqIsTHP_of_forall _ _ _ _ fun β' μ' h => ?_⟩
  rw [hse β' μ' h]
  exact hβ

/-- **Claim** (O&R, §12.5.2, p. 252), on the line `ε ↦ fig248sPayε ε` through Figure 248.1:
the conclusion of the Kreps-Wilson claim fails at `ε = 0` (the printed game) and holds for every
`ε > 0`. -/
theorem claim_12_5_q :
    ¬AlmostEverySeqIsTHP fig248sForm fig248s_finite fig248s_h0 (fig248sPayε 0) ∧
    ∀ ε, 0 < ε → AlmostEverySeqIsTHP fig248sForm fig248s_finite fig248s_h0 (fig248sPayε ε) :=
  ⟨by rw [fig248sPayε_zero]; exact claim_12_5_q_not_every_game,
    fun _ hε => (claim_12_5_q_perturbed hε).2.2.2⟩

end OR.SequentialEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercises 252.2 and 253.1 (O&R, §12.5.2, pp. 252-253)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.5.2 (pp. 252-253).

* **Exercise 252.2**: the game `coal253Form` is obtained from Figure 253.1 by coalescing player
  1's moves (`coal253_isCoalescing`, project 10's `IsCoalescing`, §11.2); its only trembling hand
  perfect equilibrium is `(Rr, R)` (`coal253_eq_of_isTHPExt`), so the counterpart `(L, R)` of the
  trembling hand perfect equilibrium `((L, r), R)` of Figure 253.1 is not trembling hand perfect:
  `exercise_252_2`.
* **Exercise 253.1 (a)** (Mertens' game, `mertensForm`, with a chance move): in every trembling
  hand perfect equilibrium of the extensive game both choosers choose `Good`
  (`mertens_good_of_isTHPExt`) and at least one player names the other with probability one
  (`mertens_names_of_isTHPExt`); the strategic form `mertensSF` (checked against the game,
  `mertens_strategicForm`) has the unique trembling hand perfect equilibrium `((S, G), (S, G))`
  (`mertens_isTHPE_iff`); hence the two sets are disjoint (`exercise_253_1_a`). The profile in
  which player 1 names himself and player 2 names the other is trembling hand perfect
  (`mertens_SO_isTHPExt`).
* Exercise 253.1 (b) (interpretation) is verbal.

## Departures

* `agent_le_of_pos` is a local tool (a best-responding agent with positive weight on an action).
* "The behavioral strategy profiles associated with" `((S, G), (S, G))` name `Self` with
  probability one (and choose `Good`); `exercise_253_1_a` shows no trembling hand perfect
  equilibrium of the extensive game does.
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation MWG.NoncooperativeGames
  MWG.SimultaneousMoveGames OR.MixedCorrelatedEvolutionary Function Filter Topology

/-! ### Exercise 252.2: Figure 253.1 with player 1's moves coalesced

Coalescing player 1's moves `R` and then `ℓ` / `r` (O&R §11.2; `I = {∅}`, `a = R`): the new
actions are `Rℓ = Sum.inr 0` and `Rr = Sum.inr 1`, the old actions are `Sum.inl`. -/

/-- The histories of the coalesced game. -/
def coal253Hist : List (List (Fin 2 ⊕ Fin 2)) :=
  [[], [.inl 0], [.inr 0], [.inr 1], [.inl 0, .inl 0], [.inl 0, .inl 1]]

/-- Player 2 (`1`) moves after `L`, player 1 at the start. -/
def coal253Player : List (Fin 2 ⊕ Fin 2) → Fin 2
  | [.inl 0] => 1
  | _ => 0

/-- The histories and player function of the coalesced game (no chance moves). -/
noncomputable abbrev coal253Base : ChanceGameForm (Fin 2) (Fin 2 ⊕ Fin 2) :=
  ofListNoChance coal253Hist (by decide) (by decide) coal253Player

/-- **Exercise 252.2** (O&R, p. 252): the game of Figure 253.1 with the moves of player 1
coalesced (perfect information). -/
noncomputable abbrev coal253Form : ImperfectGameForm (Fin 2) (Fin 2 ⊕ Fin 2) := ofChance coal253Base

/-- The payoffs of the coalesced game (the same for both players). -/
def coal253W : List (Fin 2 ⊕ Fin 2) → Fin 2 → ℝ
  | [.inl 0, .inl 1] => fun _ => 1
  | [.inr 1] => fun _ => 1
  | _ => fun _ => 0

/-- The payoff functions of the coalesced game. -/
def coal253Pay : Fin 2 → coal253Form.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => coal253W l i) (fun _ => 0) z.1

/-- The outcomes (letters) of Figure 253.1: `(L, L)`, `(L, R)`, `(R, ℓ)`, `(R, r)`. -/
def fig253Lab : List (Fin 2) → Fin 4
  | [0, 1] => 1
  | [1, 0] => 2
  | [1, 1] => 3
  | _ => 0

/-- The outcomes (letters) of the coalesced game. -/
def coal253Lab : List (Fin 2 ⊕ Fin 2) → Fin 4
  | [.inl 0, .inl 1] => 1
  | [.inr 0] => 2
  | [.inr 1] => 3
  | _ => 0

theorem coal253_mem_H {h : List (Fin 2 ⊕ Fin 2)} :
    h ∈ coal253Form.base.form.H ↔ h ∈ coal253Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem coal253_finite : coal253Form.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite coal253Hist (by decide) (by decide) _)

theorem coal253_movesAt_iff {i : Fin 2} {h : List (Fin 2 ⊕ Fin 2)} :
    MovesAt coal253Form.base i h ↔ (h = [] ∧ i = 0) ∨ (h = [.inl 0] ∧ i = 1) := by
  rw [movesAt_iff_list (L := coal253Hist) (P := fun h => some (coal253Player h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

theorem coal253_hm0 : MovesAt coal253Form.base 0 [] := coal253_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem coal253_hm1 : MovesAt coal253Form.base 1 [.inl 0] :=
  coal253_movesAt_iff.mpr (Or.inr ⟨rfl, rfl⟩)

theorem coal253_h0 : coal253Form.base.form.IsNonterminal [] := coal253_hm0.1

/-- Player 1's information set `{∅}` in the coalesced game. -/
noncomputable abbrev coal253S0 : coal253Form.InfoSet 0 := coal253Form.infoOf coal253_hm0

/-- Player 2's information set `{L}` in the coalesced game. -/
noncomputable abbrev coal253S1 : coal253Form.InfoSet 1 := coal253Form.infoOf coal253_hm1

theorem coal253_infoSet0 (S : coal253Form.InfoSet 0) : S = coal253S0 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases coal253_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨-, h1⟩
  · rfl
  · exact absurd h1 (by decide)

theorem coal253_infoSet1 (S : coal253Form.InfoSet 1) : S = coal253S1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases coal253_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨rfl, -⟩
  · exact absurd h1 (by decide)
  · rfl

theorem coal253_actionsAt0 (a : Fin 2 ⊕ Fin 2) :
    a ∈ coal253Form.actionsAt coal253S0.1 ↔ a ≠ .inl 1 := by
  let _ : BEq (Fin 2 ⊕ Fin 2) := instBEqOfDecidableEq
  change a ∈ coal253Form.actionsAt (coal253Form.info []) ↔ _
  rw [coal253Form.actionsAt_info coal253_hm0, ExtensiveGameForm.mem_actionSet, coal253_mem_H]
  revert a
  decide

theorem coal253_actionsAt1 (a : Fin 2 ⊕ Fin 2) :
    a ∈ coal253Form.actionsAt coal253S1.1 ↔ a = .inl 0 ∨ a = .inl 1 := by
  let _ : BEq (Fin 2 ⊕ Fin 2) := instBEqOfDecidableEq
  change a ∈ coal253Form.actionsAt (coal253Form.info [.inl 0]) ↔ _
  rw [coal253Form.actionsAt_info coal253_hm1, ExtensiveGameForm.mem_actionSet, coal253_mem_H]
  revert a
  decide

theorem coal253_terminal_iff {z : List (Fin 2 ⊕ Fin 2)} :
    coal253Form.base.form.IsFiniteTerminal z ↔
      z = [.inl 0, .inl 0] ∨ z = [.inl 0, .inl 1] ∨ z = [.inr 0] ∨ z = [.inr 1] := by
  let _ : BEq (Fin 2 ⊕ Fin 2) := instBEqOfDecidableEq
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [coal253_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ coal253Hist, (∀ a : Fin 2 ⊕ Fin 2, z ++ [a] ∉ coal253Hist) →
        z = [.inl 0, .inl 0] ∨ z = [.inl 0, .inl 1] ∨ z = [.inr 0] ∨ z = [.inr 1] := by
      decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl | rfl) <;> decide

theorem coal253_termSet : coal253Form.termSet coal253_finite =
    {[.inl 0, .inl 0], [.inl 0, .inl 1], [.inr 0], [.inr 1]} := by
  ext z
  rw [ImperfectGameForm.mem_termSet, coal253_terminal_iff]
  simp

theorem coal253_liftPayoff (i : Fin 2) {z : List (Fin 2 ⊕ Fin 2)}
    (hz : coal253Form.base.form.IsFiniteTerminal z) :
    coal253Form.base.liftPayoff (coal253Pay i) z = coal253W z i := by
  simp only [ChanceGameForm.liftPayoff, hz, ↓reduceDIte, coal253Pay, Sum.elim_inl]

/-- The expected payoffs in the coalesced game: `L` gives `β₂(R)`, `Rℓ` gives `0`, `Rr` gives
`1` (to both players). -/
theorem coal253_behavPayoff (β : (j : Fin 2) → coal253Form.InfoSet j → (Fin 2 ⊕ Fin 2) → ℝ)
    (i : Fin 2) :
    coal253Form.behavPayoff coal253_finite coal253_h0 coal253Pay β i =
      β 0 coal253S0 (.inl 0) * β 1 coal253S1 (.inl 1) + β 0 coal253S0 (.inr 1) := by
  have e1 : ∀ x, coal253Form.behavOutcome coal253_finite coal253_h0 coal253Pay β [x] =
      β 0 coal253S0 x := fun x => by
    have e := coal253Form.behavOutcome_append_movesAt coal253_finite coal253_h0 coal253Pay β
      coal253_hm0 x
    simpa only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
      ImperfectGameForm.behavAt] using e
  have e2 : ∀ x, coal253Form.behavOutcome coal253_finite coal253_h0 coal253Pay β [.inl 0, x] =
      β 0 coal253S0 (.inl 0) * β 1 coal253S1 x := fun x => by
    have e := coal253Form.behavOutcome_append_movesAt coal253_finite coal253_h0 coal253Pay β
      coal253_hm1 x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, e1]
  unfold ImperfectGameForm.behavPayoff
  rw [coal253_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [coal253_liftPayoff i (coal253_terminal_iff.mpr (Or.inl rfl)),
    coal253_liftPayoff i (coal253_terminal_iff.mpr (Or.inr (Or.inl rfl))),
    coal253_liftPayoff i (coal253_terminal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))),
    coal253_liftPayoff i (coal253_terminal_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))),
    e2, e2, e1, e1]
  simp only [coal253W]
  ring

/-- Player 1's moves are worth `w₀`: `L ↦ q`, `Rr ↦ 1`, and `0` otherwise. -/
def coal253W0 (q : ℝ) : (Fin 2 ⊕ Fin 2) → ℝ
  | .inl 0 => q
  | .inr 1 => 1
  | _ => 0

/-- Player 2's moves are worth `w₁`: `R ↦ 1`, and `0` otherwise. -/
def coal253W1 : (Fin 2 ⊕ Fin 2) → ℝ
  | .inl 1 => 1
  | _ => 0

theorem coal253_upd0 (β : (j : Fin 2) → coal253Form.InfoSet j → (Fin 2 ⊕ Fin 2) → ℝ)
    (b : (Fin 2 ⊕ Fin 2) → ℝ) (i : Fin 2) :
    coal253Form.behavPayoff coal253_finite coal253_h0 coal253Pay
        (agentUpdate coal253Form β 0 coal253S0 b) i =
      0 + 1 * ∑ a, b a * coal253W0 (β 1 coal253S1 (.inl 1)) a := by
  rw [coal253_behavPayoff, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [agentUpdate_self, agentUpdate_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0), coal253W0]
  ring

theorem coal253_upd1 (β : (j : Fin 2) → coal253Form.InfoSet j → (Fin 2 ⊕ Fin 2) → ℝ)
    (b : (Fin 2 ⊕ Fin 2) → ℝ) (i : Fin 2) :
    coal253Form.behavPayoff coal253_finite coal253_h0 coal253Pay
        (agentUpdate coal253Form β 1 coal253S1 b) i =
      β 0 coal253S0 (.inr 1) + β 0 coal253S0 (.inl 0) * ∑ a, b a * coal253W1 a := by
  rw [coal253_behavPayoff, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [agentUpdate_self, agentUpdate_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1), coal253W1]
  ring

theorem coal253_noAbsentMindedness : coal253Form.NoAbsentMindedness :=
  ImperfectGameForm.HasPerfectRecall.noAbsentMindedness _ (ofChance_hasPerfectRecall _)

/-- The pure profile `(Rr, R)` of the coalesced game. -/
def coal253RrR : (j : Fin 2) → coal253Form.InfoSet j → (Fin 2 ⊕ Fin 2) → ℝ :=
  fun j _ a => if j = 0 then (if a = .inr 1 then 1 else 0) else (if a = .inl 1 then 1 else 0)

/-- The pure profile `(L, R)` of the coalesced game: the counterpart of `((L, r), R)`. -/
def coal253LR : (j : Fin 2) → coal253Form.InfoSet j → (Fin 2 ⊕ Fin 2) → ℝ :=
  fun j _ a => if j = 0 then (if a = .inl 0 then 1 else 0) else (if a = .inl 1 then 1 else 0)

/-- The coalesced game: every trembling hand perfect equilibrium is `(Rr, R)` (against
completely mixed trembles of player 2, `L` gives player 1 `σ₂(R) < 1` while `Rr` gives `1`). -/
theorem coal253_eq_of_isTHPExt {β : (j : Fin 2) → coal253Form.InfoSet j → (Fin 2 ⊕ Fin 2) → ℝ}
    (h : IsTHPExt coal253Form coal253_finite coal253_h0 coal253Pay β) : β = coal253RrR := by
  obtain ⟨hβ, βs, hcm, -, hbr⟩ :=
    (isTHPExt_iff_seq _ _ _ _ coal253_noAbsentMindedness β).1 h
  have p00 : 0 < βs 0 0 coal253S0 (.inl 0) :=
    (hcm 0).2 0 _ _ ((coal253_actionsAt0 _).2 (by decide))
  have p10 : 0 < βs 0 1 coal253S1 (.inl 0) :=
    (hcm 0).2 1 _ _ ((coal253_actionsAt1 _).2 (Or.inl rfl))
  have s1 : ∑ a, βs 0 1 coal253S1 a = 1 := ((hcm 0).1 1 coal253S1).2.2
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two] at s1
  have n1 := ((hcm 0).1 1 coal253S1).1
  have hq : βs 0 1 coal253S1 (.inl 1) < 1 := by
    linarith [n1 (.inr 0), n1 (.inr 1)]
  -- player 1
  have z0 : ∀ a, a ≠ .inr 1 → β 0 coal253S0 a = 0 := by
    intro a ha
    by_cases hav : a ∈ coal253Form.actionsAt coal253S0.1
    · refine agent_zero_of_lt coal253Form (hβ 0 coal253S0) (fun b => coal253_upd0 (βs 0) b 0)
        one_pos (c := .inr 1) (fun a => ?_)
        (hbr 0 0 coal253S0 _ (isActionDist_pure _ ((coal253_actionsAt0 _).2 (by decide)))) ?_
      · rcases a with a | a <;> fin_cases a <;> simp [coal253W0]
        linarith
      · rcases a with a | a <;> fin_cases a <;> simp [coal253W0] at ha ⊢
        linarith
    · exact (hβ 0 coal253S0).2.1 a hav
  -- player 2
  have z1 : ∀ a, a ≠ .inl 1 → β 1 coal253S1 a = 0 := by
    intro a ha
    by_cases hav : a ∈ coal253Form.actionsAt coal253S1.1
    · refine agent_zero_of_lt coal253Form (hβ 1 coal253S1) (fun b => coal253_upd1 (βs 0) b 1)
        p00 (c := .inl 1) (fun a => ?_)
        (hbr 0 1 coal253S1 _ (isActionDist_pure _ ((coal253_actionsAt1 _).2 (Or.inr rfl)))) ?_
      · rcases a with a | a <;> fin_cases a <;> simp [coal253W1]
      · rcases a with a | a <;> fin_cases a <;> simp [coal253W1] at ha ⊢
    · exact (hβ 1 coal253S1).2.1 a hav
  have t0 := (hβ 0 coal253S0).2.2
  have t1 := (hβ 1 coal253S1).2.2
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two] at t0 t1
  funext j S a
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · obtain rfl := coal253_infoSet0 S
    have := z0 (.inl 0) (by decide)
    have := z0 (.inl 1) (by decide)
    have := z0 (.inr 0) (by decide)
    rcases a with a | a <;> fin_cases a <;> simp [coal253RrR]
    all_goals linarith
  · obtain rfl := coal253_infoSet1 S
    have := z1 (.inl 0) (by decide)
    have := z1 (.inr 0) (by decide)
    have := z1 (.inr 1) (by decide)
    rcases a with a | a <;> fin_cases a <;> simp [coal253RrR]
    all_goals linarith

/-- **Exercise 252.2** (O&R, p. 252). The coalesced game is obtained from Figure 253.1 by
coalescing the moves of player 1 (project 10's principle of coalescing of moves, `IsCoalescing`,
§11.2): `I = {∅}`, `i = 1`, `a = R`, with `{R}` player 1's next information set. -/
theorem coal253_isCoalescing :
    IsCoalescing fig253Form coal253Form fig253Lab coal253Lab 0 {[]} 1 := by
  let _ : BEq (Fin 2 ⊕ Fin 2) := instBEqOfDecidableEq
  refine ⟨⟨[], fig253_hm0, rfl⟩, fun h hh => ?_, ?_, fun g => ?_, fun g hn => ?_,
    fun j g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
    fun g hg => ?_⟩
  · rw [Set.mem_singleton_iff.mp hh]
    exact fig253_mem_H.mpr (by decide)
  · rw [Set.image_singleton]
    exact ⟨[1], fig253_hm2, rfl⟩
  · change (∃ y ∈ coal253Hist, g = y) ↔ (∃ y ∈ fig253Hist, coalExp 1 g = y) ∧ _
    simp only [exists_eq_right']
    exact mem_iff_rootDec (by decide) (by decide) g
  · obtain ⟨⟨y, hy, e⟩, -⟩ := hn
    have key : ∀ y ∈ coal253Hist,
        some (coal253Player y) = some (fig253Player (coalExp 1 y)) := by
      decide
    rw [e]
    exact key y hy
  · constructor
    · intro hg'
      rw [Set.mem_singleton_iff.mp hg']
      exact ⟨hm, Set.mem_singleton _⟩
    · rintro ⟨hm', he⟩
      have he' := Set.mem_singleton_iff.mp he
      refine Set.mem_singleton_iff.mpr ?_
      rcases coal253_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases coal253_movesAt_iff.mp hm' with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rfl
      · exact absurd he' (by decide)
      · exact absurd he' (by decide)
      · rfl
  · obtain ⟨⟨y, hy, e⟩, hy'⟩ := hg
    have key : ∀ y ∈ coal253Hist, (∀ a, ¬ ∃ z ∈ coal253Hist, y ++ [a] = z) →
        coal253Lab y = fig253Lab (coalExp 1 y) := by
      decide
    rw [e] at hy' ⊢
    exact key y hy hy'

/-- **Exercise 252.2** (O&R, p. 252). Trembling hand perfection of extensive games is not
invariant to the coalescing of moves (Figure 253.1): `((L, r), R)` is a trembling hand perfect
equilibrium of Figure 253.1 (claim 12.5.r), but in the game obtained by coalescing player 1's
moves (`coal253_isCoalescing`) the corresponding profile `(L, R)` is not trembling hand perfect:
the only trembling hand perfect equilibrium there is `(Rr, R)`. -/
theorem exercise_252_2 :
    IsCoalescing fig253Form coal253Form fig253Lab coal253Lab 0 {[]} 1 ∧
    IsTHPExt fig253Form fig253_finite fig253_h0 fig253Pay fig253LrR ∧
    ¬IsTHPExt coal253Form coal253_finite coal253_h0 coal253Pay coal253LR ∧
    ∀ β, IsTHPExt coal253Form coal253_finite coal253_h0 coal253Pay β ↔ β = coal253RrR := by
  have hRr : IsTHPExt coal253Form coal253_finite coal253_h0 coal253Pay coal253RrR := by
    obtain ⟨β, hβ⟩ := corollary_253_2_thp coal253Form coal253_finite coal253_h0 coal253Pay
    rwa [coal253_eq_of_isTHPExt hβ] at hβ
  refine ⟨coal253_isCoalescing, claim_12_5_r, fun h => ?_, fun β =>
    ⟨coal253_eq_of_isTHPExt, fun h => h ▸ hRr⟩⟩
  have := congrFun (congrFun (congrFun (coal253_eq_of_isTHPExt h) 0) coal253S0) (.inl 0)
  simp [coal253LR, coal253RrR] at this

/-! ### Exercise 253.1: Mertens' game

Each player names `Self = 0` or `Other = 1` (player 1 (`0`) first, then player 2 (`1`), who is
not informed of player 1's naming); if both name player 1 (`(S, O)`) player 1 chooses, if both
name player 2 (`(O, S)`) player 2 chooses, if each names himself (`(S, S)`) chance selects the
chooser with probability `1/2` each, and if each names the other (`(O, O)`) the good outcome
results. The chooser chooses `Good = 0` (payoffs `(2, 2)`) or `Bad = 1` (`0` to the chooser and
`1` to the other). The chooser is not informed of how he was selected: player 1's choice set is
`{(S, O), (S, S, 1 chosen)}`, player 2's is `{(O, S), (S, S, 2 chosen)}`. -/

/-- The histories of Mertens' game. -/
def mertensHist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1],
    [1, 0, 0], [1, 0, 1], [0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, 0, 1, 1]]

/-- The player function of Mertens' game (chance after `(S, S)`). -/
def mertensPlayer : List (Fin 2) → Option (Fin 2)
  | [] => some 0
  | [_] => some 1
  | [0, 0] => none
  | [0, 1] => some 0
  | [1, 0] => some 1
  | [0, 0, 0] => some 0
  | [0, 0, 1] => some 1
  | _ => some 0

/-- The histories, player function and chance move (each player selected with probability
`1/2`) of Mertens' game. -/
noncomputable abbrev mertensBase : ChanceGameForm (Fin 2) (Fin 2) where
  form := ExtensiveGameForm.ofList mertensHist (by decide) (by decide) mertensPlayer
  chance _ _ := PMF.uniformOfFintype (Fin 2)
  chance_mem h hc a ha := by
    clear ha
    obtain ⟨⟨⟨y, hy, rfl⟩, -⟩, hp⟩ := hc
    have key : ∀ a, ∀ h ∈ mertensHist, mertensPlayer h = none → h ++ [a] ∈ mertensHist := by
      decide
    exact ExtensiveGameForm.mem_ofList.mpr (key a h hy hp)

/-- The information sets of Mertens' game. -/
def mertensInfo : List (Fin 2) → List (List (Fin 2))
  | [] => [[]]
  | [_] => [[0], [1]]
  | [0, 1] => [[0, 1], [0, 0, 0]]
  | [0, 0, 0] => [[0, 1], [0, 0, 0]]
  | [1, 0] => [[1, 0], [0, 0, 1]]
  | [0, 0, 1] => [[1, 0], [0, 0, 1]]
  | _ => []

/-- **Exercise 253.1** (O&R, p. 253): Mertens' game. -/
noncomputable abbrev mertensForm : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists mertensBase mertensHist mertensPlayer (fun _ => Iff.rfl) (fun _ => rfl) mertensInfo
    (by decide)

/-- The payoffs of Mertens' game. -/
def mertensW : List (Fin 2) → Fin 2 → ℝ
  | [0, 1, 1] => fun i => if i = 0 then 0 else 1
  | [0, 0, 0, 1] => fun i => if i = 0 then 0 else 1
  | [1, 0, 1] => fun i => if i = 0 then 1 else 0
  | [0, 0, 1, 1] => fun i => if i = 0 then 1 else 0
  | _ => fun _ => 2

/-- The payoff functions of Mertens' game. -/
def mertensPay : Fin 2 → mertensForm.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => mertensW l i) (fun _ => 0) z.1

theorem mertens_mem_H {h : List (Fin 2)} : h ∈ mertensForm.base.form.H ↔ h ∈ mertensHist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem mertens_finite : mertensForm.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite mertensHist (by decide) (by decide) _)

theorem mertens_chance : mertensForm.base.IsChanceHistory [0, 0] :=
  ⟨⟨mertens_mem_H.mpr (by decide), 0, mertens_mem_H.mpr (by decide)⟩, rfl⟩

theorem mertens_chance_half (a : Fin 2) :
    (mertensForm.base.chance [0, 0] mertens_chance a).toReal = 1 / 2 := by
  change (PMF.uniformOfFintype (Fin 2) a).toReal = 1 / 2
  simp [PMF.uniformOfFintype_apply]

theorem mertens_movesAt_iff {i : Fin 2} {h : List (Fin 2)} :
    MovesAt mertensForm.base i h ↔ (h = [] ∧ i = 0) ∨ ((h = [0] ∨ h = [1]) ∧ i = 1) ∨
      ((h = [0, 1] ∨ h = [0, 0, 0]) ∧ i = 0) ∨ ((h = [1, 0] ∨ h = [0, 0, 1]) ∧ i = 1) := by
  rw [movesAt_iff_list (L := mertensHist) (P := mertensPlayer) (fun _ => Iff.rfl)
    (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) <;> decide

theorem mertens_hmN1 : MovesAt mertensForm.base 0 [] := mertens_movesAt_iff.mpr (by simp)

theorem mertens_hmN2 (x : Fin 2) : MovesAt mertensForm.base 1 [x] :=
  mertens_movesAt_iff.mpr (by fin_cases x <;> simp)

theorem mertens_hmC1 : MovesAt mertensForm.base 0 [0, 1] := mertens_movesAt_iff.mpr (by simp)

theorem mertens_hmC1' : MovesAt mertensForm.base 0 [0, 0, 0] := mertens_movesAt_iff.mpr (by simp)

theorem mertens_hmC2 : MovesAt mertensForm.base 1 [1, 0] := mertens_movesAt_iff.mpr (by simp)

theorem mertens_hmC2' : MovesAt mertensForm.base 1 [0, 0, 1] := mertens_movesAt_iff.mpr (by simp)

theorem mertens_h0 : mertensForm.base.form.IsNonterminal [] := mertens_hmN1.1

/-- Player 1's naming information set `{∅}`. -/
noncomputable abbrev mN1 : mertensForm.InfoSet 0 := mertensForm.infoOf mertens_hmN1

/-- Player 2's naming information set `{S, O}`. -/
noncomputable abbrev mN2 : mertensForm.InfoSet 1 := mertensForm.infoOf (mertens_hmN2 0)

/-- Player 1's choice information set `{(S, O), (S, S, 1)}`. -/
noncomputable abbrev mC1 : mertensForm.InfoSet 0 := mertensForm.infoOf mertens_hmC1

/-- Player 2's choice information set `{(O, S), (S, S, 2)}`. -/
noncomputable abbrev mC2 : mertensForm.InfoSet 1 := mertensForm.infoOf mertens_hmC2

theorem mertens_infoOfN2 (x : Fin 2) : mertensForm.infoOf (mertens_hmN2 x) = mN2 := by
  fin_cases x <;> exact Subtype.ext rfl

theorem mertens_infoOfC1' : mertensForm.infoOf mertens_hmC1' = mC1 := Subtype.ext rfl

theorem mertens_infoOfC2' : mertensForm.infoOf mertens_hmC2' = mC2 := Subtype.ext rfl

theorem mertens_infoSet0 (S : mertensForm.InfoSet 0) : S = mN1 ∨ S = mC1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases mertens_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨-, h1⟩ | ⟨rfl | rfl, -⟩ | ⟨-, h1⟩
  · exact Or.inl rfl
  · exact absurd h1 (by decide)
  · exact Or.inr rfl
  · exact Or.inr mertens_infoOfC1'
  · exact absurd h1 (by decide)

theorem mertens_infoSet1 (S : mertensForm.InfoSet 1) : S = mN2 ∨ S = mC2 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases mertens_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨rfl | rfl, -⟩ | ⟨-, h1⟩ | ⟨rfl | rfl, -⟩
  · exact absurd h1 (by decide)
  · exact Or.inl rfl
  · exact Or.inl (mertens_infoOfN2 1)
  · exact absurd h1 (by decide)
  · exact Or.inr rfl
  · exact Or.inr mertens_infoOfC2'

theorem mertens_nil_mem_N1 : ([] : List (Fin 2)) ∈ mN1.1 := by
  change [] ∈ mertensInfo []
  decide

theorem mertens_nil_not_mem_C1 : ([] : List (Fin 2)) ∉ mC1.1 := by
  change [] ∉ mertensInfo [0, 1]
  decide

theorem mertens_zero_mem_N2 : ([0] : List (Fin 2)) ∈ mN2.1 := by
  change [0] ∈ mertensInfo [0]
  decide

theorem mertens_zero_not_mem_C2 : ([0] : List (Fin 2)) ∉ mC2.1 := by
  change [0] ∉ mertensInfo [1, 0]
  decide

theorem mertens_N1_ne_C1 : mN1 ≠ mC1 := fun h => mertens_nil_not_mem_C1 (h ▸ mertens_nil_mem_N1)

theorem mertens_N2_ne_C2 : mN2 ≠ mC2 := fun h =>
  mertens_zero_not_mem_C2 (h ▸ mertens_zero_mem_N2)

theorem mertens_actionsAt {j : Fin 2} (S : mertensForm.InfoSet j) (a : Fin 2) :
    a ∈ mertensForm.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rw [mertensForm.actionsAt_info hm, ExtensiveGameForm.mem_actionSet, mertens_mem_H]
  rcases mertens_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨rfl | rfl, -⟩ | ⟨rfl | rfl, -⟩ |
    ⟨rfl | rfl, -⟩ <;>
    · revert a
      decide

theorem mertens_terminal_iff {z : List (Fin 2)} :
    mertensForm.base.form.IsFiniteTerminal z ↔
      z = [1, 1] ∨ z = [0, 1, 0] ∨ z = [0, 1, 1] ∨ z = [1, 0, 0] ∨ z = [1, 0, 1] ∨
        z = [0, 0, 0, 0] ∨ z = [0, 0, 0, 1] ∨ z = [0, 0, 1, 0] ∨ z = [0, 0, 1, 1] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [mertens_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ mertensHist, (∀ a : Fin 2, z ++ [a] ∉ mertensHist) →
        z = [1, 1] ∨ z = [0, 1, 0] ∨ z = [0, 1, 1] ∨ z = [1, 0, 0] ∨ z = [1, 0, 1] ∨
          z = [0, 0, 0, 0] ∨ z = [0, 0, 0, 1] ∨ z = [0, 0, 1, 0] ∨ z = [0, 0, 1, 1] := by
      decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

theorem mertens_termSet : mertensForm.termSet mertens_finite =
    {[1, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [0, 0, 0, 0], [0, 0, 0, 1],
      [0, 0, 1, 0], [0, 0, 1, 1]} := by
  ext z
  rw [ImperfectGameForm.mem_termSet, mertens_terminal_iff]
  simp

theorem mertens_liftPayoff (i : Fin 2) {z : List (Fin 2)}
    (hz : mertensForm.base.form.IsFiniteTerminal z) :
    mertensForm.base.liftPayoff (mertensPay i) z = mertensW z i := by
  simp only [ChanceGameForm.liftPayoff, hz, ↓reduceDIte, mertensPay, Sum.elim_inl]

/-- Player `i`'s payoff when player 1 chooses. -/
noncomputable def mV1 (β : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  β 0 mC1 0 * mertensW [0, 1, 0] i + β 0 mC1 1 * mertensW [0, 1, 1] i

/-- Player `i`'s payoff when player 2 chooses. -/
noncomputable def mV2 (β : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  β 1 mC2 0 * mertensW [1, 0, 0] i + β 1 mC2 1 * mertensW [1, 0, 1] i

/-- The expected payoffs in Mertens' game. -/
theorem mertens_behavPayoff (β : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ) (i : Fin 2) :
    mertensForm.behavPayoff mertens_finite mertens_h0 mertensPay β i =
      β 0 mN1 1 * β 1 mN2 1 * 2 + β 0 mN1 0 * β 1 mN2 1 * mV1 β i +
        β 0 mN1 1 * β 1 mN2 0 * mV2 β i +
          β 0 mN1 0 * β 1 mN2 0 * (1 / 2 * mV1 β i + 1 / 2 * mV2 β i) := by
  have e1 : ∀ x, mertensForm.behavOutcome mertens_finite mertens_h0 mertensPay β [x] =
      β 0 mN1 x := fun x => by
    have e := mertensForm.behavOutcome_append_movesAt mertens_finite mertens_h0 mertensPay β
      mertens_hmN1 x
    simpa only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
      ImperfectGameForm.behavAt] using e
  have e2 : ∀ x y, mertensForm.behavOutcome mertens_finite mertens_h0 mertensPay β [x, y] =
      β 0 mN1 x * β 1 mN2 y := fun x y => by
    have e := mertensForm.behavOutcome_append_movesAt mertens_finite mertens_h0 mertensPay β
      (mertens_hmN2 x) y
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
      mertens_infoOfN2] at e
    rw [e, e1]
  have e3 : ∀ c, mertensForm.behavOutcome mertens_finite mertens_h0 mertensPay β [0, 0, c] =
      β 0 mN1 0 * β 1 mN2 0 * (1 / 2) := fun c => by
    have e := mertensForm.behavOutcome_append_chance mertens_finite mertens_h0 mertensPay β
      mertens_chance c
    simp only [List.cons_append, List.nil_append, mertens_chance_half] at e
    rw [e, e2]
  have e4 : ∀ a, mertensForm.behavOutcome mertens_finite mertens_h0 mertensPay β [0, 1, a] =
      β 0 mN1 0 * β 1 mN2 1 * β 0 mC1 a := fun a => by
    have e := mertensForm.behavOutcome_append_movesAt mertens_finite mertens_h0 mertensPay β
      mertens_hmC1 a
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, e2]
  have e5 : ∀ a, mertensForm.behavOutcome mertens_finite mertens_h0 mertensPay β [1, 0, a] =
      β 0 mN1 1 * β 1 mN2 0 * β 1 mC2 a := fun a => by
    have e := mertensForm.behavOutcome_append_movesAt mertens_finite mertens_h0 mertensPay β
      mertens_hmC2 a
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, e2]
  have e6 : ∀ a, mertensForm.behavOutcome mertens_finite mertens_h0 mertensPay β [0, 0, 0, a] =
      β 0 mN1 0 * β 1 mN2 0 * (1 / 2) * β 0 mC1 a := fun a => by
    have e := mertensForm.behavOutcome_append_movesAt mertens_finite mertens_h0 mertensPay β
      mertens_hmC1' a
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
      mertens_infoOfC1'] at e
    rw [e, e3]
  have e7 : ∀ a, mertensForm.behavOutcome mertens_finite mertens_h0 mertensPay β [0, 0, 1, a] =
      β 0 mN1 0 * β 1 mN2 0 * (1 / 2) * β 1 mC2 a := fun a => by
    have e := mertensForm.behavOutcome_append_movesAt mertens_finite mertens_h0 mertensPay β
      mertens_hmC2' a
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
      mertens_infoOfC2'] at e
    rw [e, e3]
  unfold ImperfectGameForm.behavPayoff mV1 mV2
  rw [mertens_termSet]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  rw [mertens_liftPayoff i (z := [1, 1]) (mertens_terminal_iff.mpr (by simp)),
    mertens_liftPayoff i (z := [0, 1, 0]) (mertens_terminal_iff.mpr (by simp)),
    mertens_liftPayoff i (z := [0, 1, 1]) (mertens_terminal_iff.mpr (by simp)),
    mertens_liftPayoff i (z := [1, 0, 0]) (mertens_terminal_iff.mpr (by simp)),
    mertens_liftPayoff i (z := [1, 0, 1]) (mertens_terminal_iff.mpr (by simp)),
    mertens_liftPayoff i (z := [0, 0, 0, 0]) (mertens_terminal_iff.mpr (by simp)),
    mertens_liftPayoff i (z := [0, 0, 0, 1]) (mertens_terminal_iff.mpr (by simp)),
    mertens_liftPayoff i (z := [0, 0, 1, 0]) (mertens_terminal_iff.mpr (by simp)),
    mertens_liftPayoff i (z := [0, 0, 1, 1]) (mertens_terminal_iff.mpr (by simp))]
  simp only [e2, e4, e5, e6, e7, mertensW]
  ring

theorem mertens_noAbsentMindedness : mertensForm.NoAbsentMindedness :=
  ofLists_noAbsentMindedness (by decide)

theorem mertens_hasPerfectRecall : mertensForm.HasPerfectRecall :=
  ofLists_hasPerfectRecall (by decide) (by decide)

/-- Player 1's naming agent switches to `b`. -/
theorem mertens_updN1 (β : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 2) :
    mertensForm.behavPayoff mertens_finite mertens_h0 mertensPay
        (agentUpdate mertensForm β 0 mN1 b) i =
      0 + 1 * ∑ a, b a * ![β 1 mN2 1 * mV1 β i + β 1 mN2 0 * (1 / 2 * mV1 β i + 1 / 2 * mV2 β i),
        β 1 mN2 1 * 2 + β 1 mN2 0 * mV2 β i] a := by
  rw [mertens_behavPayoff, Fin.sum_univ_two]
  simp only [mV1, mV2, agentUpdate_self, agentUpdate_of_ne_set _ _ mertens_N1_ne_C1.symm,
    agentUpdate_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Player 2's naming agent switches to `b`. -/
theorem mertens_updN2 (β : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 2) :
    mertensForm.behavPayoff mertens_finite mertens_h0 mertensPay
        (agentUpdate mertensForm β 1 mN2 b) i =
      0 + 1 * ∑ a, b a * ![β 0 mN1 1 * mV2 β i + β 0 mN1 0 * (1 / 2 * mV1 β i + 1 / 2 * mV2 β i),
        β 0 mN1 1 * 2 + β 0 mN1 0 * mV1 β i] a := by
  rw [mertens_behavPayoff, Fin.sum_univ_two]
  simp only [mV1, mV2, agentUpdate_self, agentUpdate_of_ne_set _ _ mertens_N2_ne_C2.symm,
    agentUpdate_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1), Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Player 1's choosing agent switches to `b`. -/
theorem mertens_updC1 (β : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 2) :
    mertensForm.behavPayoff mertens_finite mertens_h0 mertensPay
        (agentUpdate mertensForm β 0 mC1 b) i =
      (β 0 mN1 1 * β 1 mN2 1 * 2 + β 0 mN1 1 * β 1 mN2 0 * mV2 β i +
          β 0 mN1 0 * β 1 mN2 0 * (1 / 2 * mV2 β i)) +
        (β 0 mN1 0 * β 1 mN2 1 + β 0 mN1 0 * β 1 mN2 0 * (1 / 2)) *
          ∑ a, b a * mertensW [0, 1, a] i := by
  rw [mertens_behavPayoff, Fin.sum_univ_two]
  simp only [mV1, mV2, agentUpdate_self, agentUpdate_of_ne_set _ _ mertens_N1_ne_C1,
    agentUpdate_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]
  ring

/-- Player 2's choosing agent switches to `b`. -/
theorem mertens_updC2 (β : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 2) :
    mertensForm.behavPayoff mertens_finite mertens_h0 mertensPay
        (agentUpdate mertensForm β 1 mC2 b) i =
      (β 0 mN1 1 * β 1 mN2 1 * 2 + β 0 mN1 0 * β 1 mN2 1 * mV1 β i +
          β 0 mN1 0 * β 1 mN2 0 * (1 / 2 * mV1 β i)) +
        (β 0 mN1 1 * β 1 mN2 0 + β 0 mN1 0 * β 1 mN2 0 * (1 / 2)) *
          ∑ a, b a * mertensW [1, 0, a] i := by
  rw [mertens_behavPayoff, Fin.sum_univ_two]
  simp only [mV1, mV2, agentUpdate_self, agentUpdate_of_ne_set _ _ mertens_N2_ne_C2,
    agentUpdate_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1)]
  ring

/-- An agent whose payoff is `K + M ∑ₐ b(a) w(a)` with `M > 0`, whose strategy `x` puts positive
probability on `a` and is supported on `{a, c}`, and which best responds to the pure move `c`,
values `a` at least as much as `c`. -/
theorem agent_le_of_pos {N A : Type*} [DecidableEq A] [Fintype A] (F : ImperfectGameForm N A)
    {j : N} {S : F.InfoSet j} {x : A → ℝ} (hx : IsActionDist F S x) {P : (A → ℝ) → ℝ}
    {K M : ℝ} {w : A → ℝ} (hP : ∀ b, P b = K + M * ∑ a, b a * w a) (hM : 0 < M) {a c : A}
    (hac : a ≠ c) (hsupp : ∀ a', a' ≠ a → a' ≠ c → x a' = 0)
    (hbr : P (fun a' => if a' = c then 1 else 0) ≤ P x) (hxa : 0 < x a) : w c ≤ w a := by
  rw [hP, hP] at hbr
  have e : ∑ a', (if a' = c then (1 : ℝ) else 0) * w a' = w c := by simp
  rw [e] at hbr
  have h1 : w c ≤ ∑ a', x a' * w a' := le_of_mul_le_mul_left (by linarith) hM
  rw [Fintype.sum_eq_add a c hac fun a' h => by rw [hsupp a' h.1 h.2, zero_mul]] at h1
  have h2 : x a + x c = 1 := by
    rw [← hx.2.2, Fintype.sum_eq_add a c hac fun a' h => hsupp a' h.1 h.2]
  have h1' : w c ≤ x a * w a + (1 - x a) * w c := by
    rwa [show x c = 1 - x a by linarith] at h1
  have h3 : 0 ≤ x a * (w a - w c) := by linarith
  by_contra hlt
  push Not at hlt
  nlinarith [mul_pos hxa (sub_pos.2 hlt)]

/-- **Exercise 253.1** (O&R, p. 253), choices: in every trembling hand perfect equilibrium of
Mertens' game both choosers choose `Good` (when reached with positive probability, `Good`
gives the chooser `2` and `Bad` gives `0`). -/
theorem mertens_good_of_isTHPExt {β : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ}
    (h : IsTHPExt mertensForm mertens_finite mertens_h0 mertensPay β) :
    β 0 mC1 0 = 1 ∧ β 1 mC2 0 = 1 := by
  obtain ⟨hβ, βs, hcm, -, hbr⟩ :=
    (isTHPExt_iff_seq _ _ _ _ mertens_noAbsentMindedness β).1 h
  have pos : ∀ j (S : mertensForm.InfoSet j) a, 0 < βs 0 j S a := fun j S a =>
    (hcm 0).2 j S a (mertens_actionsAt S a)
  have p1 := pos 0 mN1
  have p2 := pos 1 mN2
  have e1 := agent_zero_of_lt mertensForm (hβ 0 mC1) (fun b => mertens_updC1 (βs 0) b 0)
    (by nlinarith [mul_pos (p1 0) (p2 1), mul_pos (p1 0) (p2 0)]) (c := 0)
    (fun a => by fin_cases a <;> norm_num [mertensW])
    (hbr 0 0 mC1 _ (isActionDist_pure _ (mertens_actionsAt _ 0))) (a := 1)
    (by norm_num [mertensW])
  have e2 := agent_zero_of_lt mertensForm (hβ 1 mC2) (fun b => mertens_updC2 (βs 0) b 1)
    (by nlinarith [mul_pos (p1 1) (p2 0), mul_pos (p1 0) (p2 0)]) (c := 0)
    (fun a => by fin_cases a <;> norm_num [mertensW])
    (hbr 0 1 mC2 _ (isActionDist_pure _ (mertens_actionsAt _ 0))) (a := 1)
    (by norm_num [mertensW])
  have s1 := (hβ 0 mC1).2.2
  have s2 := (hβ 1 mC2).2.2
  rw [Fin.sum_univ_two] at s1 s2
  constructor <;> linarith

/-- **Exercise 253.1** (O&R, p. 253), naming: in every trembling hand perfect equilibrium of
Mertens' game at least one player names the other person with probability one. If both named
themselves with positive probability, both naming agents would have to weakly prefer `Self`
against the trembles `βⁿ`; with `t = βⁿ₂(S)`, `s = βⁿ₁(S)` and `eᵢ` the trembles of the choosers to
`Bad` this needs `(2 - t) e₁ ≤ t e₂ / 2` and `(2 - s) e₂ ≤ s e₁ / 2`, so `e₂ > 2 e₁` and
`e₁ > 2 e₂`, impossible. -/
theorem mertens_names_of_isTHPExt {β : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ}
    (h : IsTHPExt mertensForm mertens_finite mertens_h0 mertensPay β) :
    β 0 mN1 0 = 0 ∨ β 1 mN2 0 = 0 := by
  obtain ⟨hβ, βs, hcm, -, hbr⟩ :=
    (isTHPExt_iff_seq _ _ _ _ mertens_noAbsentMindedness β).1 h
  by_contra hc
  push Not at hc
  have hp : 0 < β 0 mN1 0 := lt_of_le_of_ne ((hβ 0 mN1).1 0) hc.1.symm
  have hq : 0 < β 1 mN2 0 := lt_of_le_of_ne ((hβ 1 mN2).1 0) hc.2.symm
  have pos : ∀ j (S : mertensForm.InfoSet j) a, 0 < βs 0 j S a := fun j S a =>
    (hcm 0).2 j S a (mertens_actionsAt S a)
  have hsupp : ∀ a' : Fin 2, a' ≠ 0 → a' ≠ 1 → ∀ x : Fin 2 → ℝ, x a' = 0 := by
    intro a' h0 h1
    fin_cases a' <;> simp at h0 h1
  have hA := agent_le_of_pos mertensForm (hβ 0 mN1) (fun b => mertens_updN1 (βs 0) b 0) one_pos
    (a := 0) (c := 1) (by decide) (fun a' h0 h1 => hsupp a' h0 h1 _)
    (hbr 0 0 mN1 _ (isActionDist_pure _ (mertens_actionsAt _ 1))) hp
  have hB := agent_le_of_pos mertensForm (hβ 1 mN2) (fun b => mertens_updN2 (βs 0) b 1) one_pos
    (a := 0) (c := 1) (by decide) (fun a' h0 h1 => hsupp a' h0 h1 _)
    (hbr 0 1 mN2 _ (isActionDist_pure _ (mertens_actionsAt _ 1))) hq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mV1, mV2,
    mertensW] at hA hB
  norm_num at hA hB
  have sN1 := ((hcm 0).1 0 mN1).2.2
  have sN2 := ((hcm 0).1 1 mN2).2.2
  have sC1 := ((hcm 0).1 0 mC1).2.2
  have sC2 := ((hcm 0).1 1 mC2).2.2
  rw [Fin.sum_univ_two] at sN1 sN2 sC1 sC2
  have a1 := pos 0 mN1 1
  have a2 := pos 1 mN2 1
  have b1 := pos 0 mC1 1
  have b2 := pos 1 mC2 1
  have c1 := pos 0 mN1 0
  have c2 := pos 1 mN2 0
  -- `e₁ < e₂ / 2` and `e₂ < e₁ / 2`
  have k1 : βs 0 0 mC1 1 < βs 0 1 mC2 1 / 2 := by
    nlinarith [mul_pos a2 b1, mul_pos a2 b2, mul_pos c2 b2]
  have k2 : βs 0 1 mC2 1 < βs 0 0 mC1 1 / 2 := by
    nlinarith [mul_pos a1 b1, mul_pos a1 b2, mul_pos c1 b1]
  linarith

open Classical in
/-- The profile in which player 1 names `Self`, player 2 names `Other` and both choosers choose
`Good` (player 1 chooses, the good outcome results). -/
noncomputable def mertensSO : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ :=
  fun j S a => if j = 0 then (if a = 0 then 1 else 0) else
    (if ([0] : List (Fin 2)) ∈ S.1 then (if a = 1 then 1 else 0) else (if a = 0 then 1 else 0))

open Classical in
/-- Trembles towards `mertensSO`: player 2 names `Self` and chooses `Bad` with probability `ε`,
player 1 names `Other` with probability `ε` and chooses `Bad` with probability `ε³`. -/
noncomputable def mertensSOTrem (ε : ℝ) : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ :=
  fun j S => if j = 0 then
      (if ([] : List (Fin 2)) ∈ S.1 then ![1 - ε, ε] else ![1 - ε ^ 3, ε ^ 3])
    else (if ([0] : List (Fin 2)) ∈ S.1 then ![ε, 1 - ε] else ![1 - ε, ε])

/-- **Exercise 253.1** (O&R, p. 253): not every trembling hand perfect equilibrium of Mertens'
game has both players naming `Other`: the profile in which player 1 names `Self` (and then
chooses `Good`) while player 2 names `Other` is trembling hand perfect (player 1's chooser
trembles much less than player 2's). So the set of trembling hand perfect equilibria is larger
than `{both name Other}`; it is still disjoint from `((S, G), (S, G))` (`exercise_253_1_a`). -/
theorem mertens_SO_isTHPExt :
    IsTHPExt mertensForm mertens_finite mertens_h0 mertensPay mertensSO := by
  have vN1 : ∀ ε, mertensSOTrem ε 0 mN1 = ![1 - ε, ε] := fun ε => by
    simp [mertensSOTrem, mertens_nil_mem_N1]
  have vC1 : ∀ ε, mertensSOTrem ε 0 mC1 = ![1 - ε ^ 3, ε ^ 3] := fun ε => by
    simp [mertensSOTrem, mertens_nil_not_mem_C1]
  have vN2 : ∀ ε, mertensSOTrem ε 1 mN2 = ![ε, 1 - ε] := fun ε => by
    simp [mertensSOTrem, mertens_zero_mem_N2]
  have vC2 : ∀ ε, mertensSOTrem ε 1 mC2 = ![1 - ε, ε] := fun ε => by
    simp [mertensSOTrem, mertens_zero_not_mem_C2]
  have wN1 : mertensSO 0 mN1 = fun a => if a = 0 then 1 else 0 := by
    funext a
    simp [mertensSO]
  have wC1 : mertensSO 0 mC1 = fun a => if a = 0 then 1 else 0 := by
    funext a
    simp [mertensSO]
  have wN2 : mertensSO 1 mN2 = fun a => if a = 1 then 1 else 0 := by
    funext a
    simp [mertensSO, mertens_zero_mem_N2]
  have wC2 : mertensSO 1 mC2 = fun a => if a = 0 then 1 else 0 := by
    funext a
    simp [mertensSO, mertens_zero_not_mem_C2]
  have hβ : ∀ j, mertensForm.IsBehavioral j (mertensSO j) := by
    intro j S
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rcases mertens_infoSet0 S with rfl | rfl
      · rw [wN1]
        exact isActionDist_pure _ (mertens_actionsAt _ 0)
      · rw [wC1]
        exact isActionDist_pure _ (mertens_actionsAt _ 0)
    · rcases mertens_infoSet1 S with rfl | rfl
      · rw [wN2]
        exact isActionDist_pure _ (mertens_actionsAt _ 1)
      · rw [wC2]
        exact isActionDist_pure _ (mertens_actionsAt _ 0)
  refine (isTHPExt_iff_seq _ _ _ _ mertens_noAbsentMindedness _).2 ⟨hβ,
    fun n => mertensSOTrem (thpDTremble n), fun n => ?_, ?_, fun n j S b hb => ?_⟩
  · have h := thpDTremble_pos n
    have h' := thpDTremble_le n
    have h3 : thpDTremble n ^ 3 < 1 := by
      have : thpDTremble n ^ 3 ≤ thpDTremble n := by
        nlinarith [pow_pos h 2, pow_pos h 3]
      linarith
    have h3' := pow_pos h 3
    refine ⟨fun j S => ⟨fun a => ?_, fun a ha => absurd (mertens_actionsAt S a) ha, ?_⟩,
      fun j S a _ => ?_⟩
    · dsimp only
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · rcases mertens_infoSet0 S with rfl | rfl
        · rw [vN1]; fin_cases a <;> simp <;> linarith
        · rw [vC1]; fin_cases a <;> simp <;> linarith
      · rcases mertens_infoSet1 S with rfl | rfl
        · rw [vN2]; fin_cases a <;> simp <;> linarith
        · rw [vC2]; fin_cases a <;> simp <;> linarith
    · rw [Fin.sum_univ_two]
      dsimp only
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · rcases mertens_infoSet0 S with rfl | rfl
        · rw [vN1]; simp
        · rw [vC1]; simp
      · rcases mertens_infoSet1 S with rfl | rfl
        · rw [vN2]; simp
        · rw [vC2]; simp
    · dsimp only
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · rcases mertens_infoSet0 S with rfl | rfl
        · rw [vN1]; fin_cases a <;> simp <;> linarith
        · rw [vC1]; fin_cases a <;> simp <;> linarith
      · rcases mertens_infoSet1 S with rfl | rfl
        · rw [vN2]; fin_cases a <;> simp <;> linarith
        · rw [vC2]; fin_cases a <;> simp <;> linarith
  · have t := tendsto_thpDTremble
    have t1 : Tendsto (fun n => 1 - thpDTremble n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub t
    have t3 : Tendsto (fun n => thpDTremble n ^ 3) atTop (𝓝 0) := by
      simpa using t.pow 3
    have t3' : Tendsto (fun n => 1 - thpDTremble n ^ 3) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub t3
    refine tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun S => tendsto_pi_nhds.2 fun a => ?_
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rcases mertens_infoSet0 S with rfl | rfl
      · simp only [vN1, wN1]
        fin_cases a
        · simpa using t1
        · simpa using t
      · simp only [vC1, wC1]
        fin_cases a
        · simpa using t3'
        · simpa using t3
    · rcases mertens_infoSet1 S with rfl | rfl
      · simp only [vN2, wN2]
        fin_cases a
        · simpa using t
        · simpa using t1
      · simp only [vC2, wC2]
        fin_cases a
        · simpa using t1
        · simpa using t
  · have h := thpDTremble_pos n
    have h' := thpDTremble_le n
    set ε := thpDTremble n with hε
    have nn : ∀ j (S : mertensForm.InfoSet j) a, 0 ≤ mertensSOTrem ε j S a := by
      intro j S a
      have h3 : ε ^ 3 ≤ ε := by nlinarith [pow_pos h 2, pow_pos h 3]
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · rcases mertens_infoSet0 S with rfl | rfl
        · rw [vN1]; fin_cases a <;> simp <;> linarith
        · rw [vC1]; fin_cases a <;> simp <;> nlinarith [pow_pos h 3]
      · rcases mertens_infoSet1 S with rfl | rfl
        · rw [vN2]; fin_cases a <;> simp <;> linarith
        · rw [vC2]; fin_cases a <;> simp <;> linarith
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rcases mertens_infoSet0 S with rfl | rfl
      · refine agent_br_of_support mertensForm (hβ 0 mN1)
          (fun b => mertens_updN1 (mertensSOTrem ε) b 0) zero_le_one
          (m := ![mertensSOTrem ε 1 mN2 1 * mV1 (mertensSOTrem ε) 0 + mertensSOTrem ε 1 mN2 0 *
            (1 / 2 * mV1 (mertensSOTrem ε) 0 + 1 / 2 * mV2 (mertensSOTrem ε) 0),
            mertensSOTrem ε 1 mN2 1 * 2 + mertensSOTrem ε 1 mN2 0 * mV2 (mertensSOTrem ε) 0] 0)
          (fun a => ?_) (fun a ha => ?_) hb
        · fin_cases a
          · exact le_rfl
          · simp only [mV1, mV2, vN2, vC1, vC2, mertensW, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one]
            norm_num
            nlinarith [pow_pos h 2, pow_pos h 3, pow_pos h 4]
        · rw [wN1] at ha
          fin_cases a
          · rfl
          · simp at ha
      · refine agent_br_of_support mertensForm (hβ 0 mC1)
          (fun b => mertens_updC1 (mertensSOTrem ε) b 0)
          (by nlinarith [nn 0 mN1 0, nn 1 mN2 1, nn 1 mN2 0]) (m := 2)
          (fun a => ?_) (fun a ha => ?_) hb
        · fin_cases a <;> norm_num [mertensW]
        · rw [wC1] at ha
          fin_cases a
          · norm_num [mertensW]
          · simp at ha
    · rcases mertens_infoSet1 S with rfl | rfl
      · refine agent_br_of_support mertensForm (hβ 1 mN2)
          (fun b => mertens_updN2 (mertensSOTrem ε) b 1) zero_le_one
          (m := ![mertensSOTrem ε 0 mN1 1 * mV2 (mertensSOTrem ε) 1 + mertensSOTrem ε 0 mN1 0 *
            (1 / 2 * mV1 (mertensSOTrem ε) 1 + 1 / 2 * mV2 (mertensSOTrem ε) 1),
            mertensSOTrem ε 0 mN1 1 * 2 + mertensSOTrem ε 0 mN1 0 * mV1 (mertensSOTrem ε) 1] 1)
          (fun a => ?_) (fun a ha => ?_) hb
        · fin_cases a
          · simp only [mV1, mV2, vN1, vC1, vC2, mertensW, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one]
            norm_num
            nlinarith [pow_pos h 2, pow_pos h 3, pow_pos h 4]
          · exact le_rfl
        · rw [wN2] at ha
          fin_cases a
          · simp at ha
          · rfl
      · refine agent_br_of_support mertensForm (hβ 1 mC2)
          (fun b => mertens_updC2 (mertensSOTrem ε) b 1)
          (by nlinarith [nn 0 mN1 1, nn 0 mN1 0, nn 1 mN2 0]) (m := 2)
          (fun a => ?_) (fun a ha => ?_) hb
        · fin_cases a <;> norm_num [mertensW]
        · rw [wC2] at ha
          fin_cases a
          · norm_num [mertensW]
          · simp at ha

/-! #### The strategic form of Mertens' game

A strategy is a pair (naming, choice): rows and columns `(S, G), (S, B), (O, G), (O, B)` are
`0, 1, 2, 3`. -/

/-- The naming of each strategy. -/
def mName : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- The choice of each strategy. -/
def mChoice : Fin 4 → Fin 2 := ![0, 1, 0, 1]

/-- Player 1's payoffs in the strategic form of Mertens' game (player 2's are the transpose). -/
noncomputable def mertensU : Fin 4 → Fin 4 → ℝ :=
  ![![2, 3 / 2, 2, 2], ![1, 1 / 2, 0, 0], ![2, 1, 2, 2], ![2, 1, 2, 2]]

/-- The strategic form of Mertens' game. -/
noncomputable def mertensSF : NormalForm (Fin 2) (S2 4 4) :=
  bimatrix mertensU fun r c => mertensU c r

open Classical in
/-- The pure behavioral profile in which player 1 uses the strategy `r` and player 2 the
strategy `c` (naming at the naming set, choice at the choice set). -/
noncomputable def mertensPure (r c : Fin 4) : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ :=
  fun j S a => if j = 0 then
      (if ([] : List (Fin 2)) ∈ S.1 then (if a = mName r then 1 else 0) else
        (if a = mChoice r then 1 else 0))
    else (if ([0] : List (Fin 2)) ∈ S.1 then (if a = mName c then 1 else 0) else
        (if a = mChoice c then 1 else 0))

/-- **Exercise 253.1** (O&R, p. 253): `mertensSF` is the strategic form of Mertens' game: the
expected payoffs of each pair of pure strategies in the extensive game are the entries of the
table. -/
theorem mertens_strategicForm (r c : Fin 4) :
    mertensForm.behavPayoff mertens_finite mertens_h0 mertensPay (mertensPure r c) 0 =
        mertensU r c ∧
      mertensForm.behavPayoff mertens_finite mertens_h0 mertensPay (mertensPure r c) 1 =
        mertensU c r := by
  rw [mertens_behavPayoff, mertens_behavPayoff]
  simp only [mV1, mV2, mertensPure, mertens_nil_mem_N1, mertens_nil_not_mem_C1,
    mertens_zero_mem_N2, mertens_zero_not_mem_C2, ↓reduceIte, Fin.isValue,
    (by decide : (1 : Fin 2) ≠ 0)]
  fin_cases r <;> fin_cases c <;> norm_num [mName, mChoice, mertensU, mertensW]

/-- In the strategic form, `(S, G)` weakly dominates every other strategy of player 1. -/
theorem mertens_dom_zero (x : Fin 4) (hx : x ≠ 0) :
    OR.Rationalizability.IsWeaklyDominated mertensSF 0 x := by
  have hd : WeaklyDominates mertensSF 0 (0 : Fin 4) x := by
    refine (bimatrix_weaklyDominates_zero_iff _ _ _ _).2 ⟨fun b => ?_, 1, ?_⟩ <;>
      fin_cases x <;> first | exact absurd rfl hx | skip
    all_goals first | (fin_cases b <;> norm_num [mertensU]) | norm_num [mertensU]
  exact (OR.Rationalizability.isWeaklyDominated_iff_mixedWeaklyDominated _ _ _).2
    ⟨_, isMixedStrategy_pureMixed _, mixedWeaklyDominates_pureMixed hd⟩

/-- In the strategic form, `(S, G)` weakly dominates every other strategy of player 2. -/
theorem mertens_dom_one (x : Fin 4) (hx : x ≠ 0) :
    OR.Rationalizability.IsWeaklyDominated mertensSF 1 x := by
  have hd : WeaklyDominates mertensSF 1 (0 : Fin 4) x := by
    refine (bimatrix_weaklyDominates_one_iff _ _ _ _).2 ⟨fun a => ?_, 1, ?_⟩ <;>
      fin_cases x <;> first | exact absurd rfl hx | skip
    all_goals first | (fin_cases a <;> norm_num [mertensU]) | norm_num [mertensU]
  exact (OR.Rationalizability.isWeaklyDominated_iff_mixedWeaklyDominated _ _ _).2
    ⟨_, isMixedStrategy_pureMixed _, mixedWeaklyDominates_pureMixed hd⟩

/-- The pure profile `((S, G), (S, G))` of the strategic form. -/
def mertensSGSG : MixedProfile (S2 4 4) := fun i => degenerate (pp (0 : Fin 4) (0 : Fin 4) i)

/-- **Exercise 253.1** (O&R, p. 253), the strategic form: its only trembling hand perfect
equilibrium is `((S, G), (S, G))` (every other strategy is weakly dominated by `(S, G)`). -/
theorem mertens_isTHPE_iff (α : MixedProfile (S2 4 4)) : IsTHPE mertensSF α ↔ α = mertensSGSG := by
  have key : ∀ α, IsTHPE mertensSF α → α = mertensSGSG := by
    intro α h
    have z0 : ∀ x : Fin 4, x ≠ 0 → (α 0).1 x = 0 := fun x hx =>
      claim_12_5_g_action mertensSF h 0 x (mertens_dom_zero x hx)
    have z1 : ∀ x : Fin 4, x ≠ 0 → (α 1).1 x = 0 := fun x hx =>
      claim_12_5_g_action mertensSF h 1 x (mertens_dom_one x hx)
    have s0 : (α 0).1 (0 : Fin 4) + (α 0).1 (1 : Fin 4) + (α 0).1 (2 : Fin 4) +
        (α 0).1 (3 : Fin 4) = 1 :=
      (Fin.sum_univ_four (fun x : Fin 4 => (α 0).1 x)).symm.trans (α 0).2.2
    have s1 : (α 1).1 (0 : Fin 4) + (α 1).1 (1 : Fin 4) + (α 1).1 (2 : Fin 4) +
        (α 1).1 (3 : Fin 4) = 1 :=
      (Fin.sum_univ_four (fun x : Fin 4 => (α 1).1 x)).symm.trans (α 1).2.2
    have a1 := z0 1 (by decide)
    have a2 := z0 2 (by decide)
    have a3 := z0 3 (by decide)
    have b1 := z1 1 (by decide)
    have b2 := z1 2 (by decide)
    have b3 := z1 3 (by decide)
    have v0 : ∀ x : Fin 4, (α 0).1 x = if x = 0 then 1 else 0 := by
      intro x
      by_cases hx : x = 0
      · simp only [hx, ↓reduceIte]
        linarith
      · simp only [hx, ↓reduceIte]
        exact z0 x hx
    have v1 : ∀ x : Fin 4, (α 1).1 x = if x = 0 then 1 else 0 := by
      intro x
      by_cases hx : x = 0
      · simp only [hx, ↓reduceIte]
        linarith
      · simp only [hx, ↓reduceIte]
        exact z1 x hx
    funext i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · exact Subtype.ext (funext fun x => v0 x)
    · exact Subtype.ext (funext fun x => v1 x)
  have hne : ∀ i, Nonempty (S2 4 4 i) := fun i => by fin_cases i <;> exact ⟨(0 : Fin 4)⟩
  obtain ⟨α₀, h₀⟩ := proposition_249_1 mertensSF
  refine ⟨key α, ?_⟩
  rintro rfl
  rwa [key α₀ h₀] at h₀

/-- **Exercise 253.1 (a)** (O&R, p. 253). In Mertens' game:
(1) in every trembling hand perfect equilibrium of the extensive game both choosers choose
`Good` and at least one player names the other person with probability one, using the weakly
dominated strategy `(O, G)` of the strategic form;
(2) the extensive game has a trembling hand perfect equilibrium (Corollary 253.2);
(3) the only trembling hand perfect equilibrium of the strategic form is `((S, G), (S, G))`,
whose associated behavioral strategies name `Self` with probability one;
(4) hence the set of trembling hand perfect equilibria of the extensive game is disjoint from
the set of behavioral profiles associated with the trembling hand perfect equilibria of its
strategic form. -/
theorem exercise_253_1_a :
    (∀ β, IsTHPExt mertensForm mertens_finite mertens_h0 mertensPay β →
      β 0 mC1 0 = 1 ∧ β 1 mC2 0 = 1 ∧ (β 0 mN1 1 = 1 ∨ β 1 mN2 1 = 1)) ∧
    OR.Rationalizability.IsWeaklyDominated mertensSF 0 (2 : Fin 4) ∧
    OR.Rationalizability.IsWeaklyDominated mertensSF 1 (2 : Fin 4) ∧
    (∃ β, IsTHPExt mertensForm mertens_finite mertens_h0 mertensPay β) ∧
    (∀ α, IsTHPE mertensSF α ↔ α = mertensSGSG) ∧
    ∀ β, IsTHPExt mertensForm mertens_finite mertens_h0 mertensPay β →
      ¬(β 0 mN1 0 = 1 ∧ β 1 mN2 0 = 1) := by
  have hn : ∀ β : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ,
      IsTHPExt mertensForm mertens_finite mertens_h0 mertensPay β →
        β 0 mN1 1 = 1 ∨ β 1 mN2 1 = 1 := by
    intro β h
    obtain ⟨hβ, -⟩ := (isTHPExt_iff_seq _ _ _ _ mertens_noAbsentMindedness β).1 h
    have s1 := (hβ 0 mN1).2.2
    have s2 := (hβ 1 mN2).2.2
    rw [Fin.sum_univ_two] at s1 s2
    rcases mertens_names_of_isTHPExt h with h1 | h1
    · left
      linarith
    · right
      linarith
  refine ⟨fun β h => ⟨(mertens_good_of_isTHPExt h).1, (mertens_good_of_isTHPExt h).2, hn β h⟩,
    mertens_dom_zero 2 (by decide), mertens_dom_one 2 (by decide),
    corollary_253_2_thp _ _ _ _, mertens_isTHPE_iff, fun β h ⟨h1, h2⟩ => ?_⟩
  rcases mertens_names_of_isTHPExt h with h3 | h3
  · rw [h1] at h3
    exact one_ne_zero h3
  · rw [h2] at h3
    exact one_ne_zero h3

end OR.SequentialEquilibrium

set_option linter.style.longLine false
#print axioms OR.SequentialEquilibrium.movesAt_of_mem
#print axioms OR.SequentialEquilibrium.infoOf_eq_of_mem
#print axioms OR.SequentialEquilibrium.exists_eq_infoOf
#print axioms OR.SequentialEquilibrium.infoFinset
#print axioms OR.SequentialEquilibrium.mem_infoFinset
#print axioms OR.SequentialEquilibrium.IsBeliefs
#print axioms OR.SequentialEquilibrium.IsAssessment
#print axioms OR.SequentialEquilibrium.toMWGBelief
#print axioms OR.SequentialEquilibrium.fromMWGBelief
#print axioms OR.SequentialEquilibrium.toMWGBelief_of_movesAt
#print axioms OR.SequentialEquilibrium.toMWGBelief_of_mem
#print axioms OR.SequentialEquilibrium.toMWGBelief_of_chance
#print axioms OR.SequentialEquilibrium.mem_toMWG_infoSet_of_movesAt
#print axioms OR.SequentialEquilibrium.mem_toMWG_infoSet_of_chance
#print axioms OR.SequentialEquilibrium.mem_toMWG_infoSet
#print axioms OR.SequentialEquilibrium.sum_toMWG_infoSet
#print axioms OR.SequentialEquilibrium.toMWG_infoSet_of_chance
#print axioms OR.SequentialEquilibrium.exists_info_eq
#print axioms OR.SequentialEquilibrium.isBeliefs_iff
#print axioms OR.SequentialEquilibrium.definition_222_1
#print axioms OR.SequentialEquilibrium.isBeliefs_fromMWGBelief
#print axioms OR.SequentialEquilibrium.toMWGBelief_fromMWGBelief
#print axioms OR.SequentialEquilibrium.pathProb
#print axioms OR.SequentialEquilibrium.pathProb_self
#print axioms OR.SequentialEquilibrium.pathProb_append_movesAt
#print axioms OR.SequentialEquilibrium.pathProb_append_chance
#print axioms OR.SequentialEquilibrium.condOutcome
#print axioms OR.SequentialEquilibrium.claim_12_2_e_of_noAbsentMinded
#print axioms OR.SequentialEquilibrium.claim_12_2_e
#print axioms OR.SequentialEquilibrium.condOutcome_of_prefix
#print axioms OR.SequentialEquilibrium.condOutcome_of_no_prefix
#print axioms OR.SequentialEquilibrium.sum_termSet_pathProb
#print axioms OR.SequentialEquilibrium.claim_12_2_c
#print axioms OR.SequentialEquilibrium.claim_12_2_d
#print axioms OR.SequentialEquilibrium.claim_12_2_f_of_noAbsentMinded
#print axioms OR.SequentialEquilibrium.claim_12_2_f
#print axioms OR.SequentialEquilibrium.condExpPayoff
#print axioms OR.SequentialEquilibrium.cont_eq_sum
#print axioms OR.SequentialEquilibrium.condExpPayoff_eq_condPayoff
#print axioms OR.SequentialEquilibrium.IsSeqRational
#print axioms OR.SequentialEquilibrium.toMWGBeh_update
#print axioms OR.SequentialEquilibrium.assemble_update_fromMWGBeh
#print axioms OR.SequentialEquilibrium.definition_224_1
#print axioms OR.SequentialEquilibrium.IsCompletelyMixed
#print axioms OR.SequentialEquilibrium.claim_12_2_i
#print axioms OR.SequentialEquilibrium.bayesBeliefs
#print axioms OR.SequentialEquilibrium.bayesBeliefs_eq_bayesBelief
#print axioms OR.SequentialEquilibrium.ChanceFullSupport
#print axioms OR.SequentialEquilibrium.chanceFullSupport_iff
#print axioms OR.SequentialEquilibrium.IsConsistentAssessment
#print axioms OR.SequentialEquilibrium.tendsto_toMWGBeh
#print axioms OR.SequentialEquilibrium.fromMWGBeh_toMWGBeh
#print axioms OR.SequentialEquilibrium.IsConsistentAssessment.congr
#print axioms OR.SequentialEquilibrium.isConsistentAssessment_of_toMWG
#print axioms OR.SequentialEquilibrium.toMWG_isConsistent
#print axioms OR.SequentialEquilibrium.definition_224_2
#print axioms OR.SequentialEquilibrium.IsSeqEquilibrium
#print axioms OR.SequentialEquilibrium.definition_225_1
#print axioms OR.SequentialEquilibrium.assemble_congr_of
#print axioms OR.SequentialEquilibrium.isSequentialEq_congr
#print axioms OR.SequentialEquilibrium.claim_12_2_k
#print axioms OR.SequentialEquilibrium.behavPayoff_eq_cont
#print axioms OR.SequentialEquilibrium.isBehavNE_iff_isNashB
#print axioms OR.SequentialEquilibrium.claim_12_2_l
#print axioms OR.SequentialEquilibrium.claim_12_1_i
#print axioms OR.SequentialEquilibrium.condOutcome_root
#print axioms OR.SequentialEquilibrium.condExpPayoff_root
#print axioms OR.SequentialEquilibrium.bayesBeliefs_root
#print axioms OR.SequentialEquilibrium.IsBeliefs.root
#print axioms OR.SequentialEquilibrium.triHist
#print axioms OR.SequentialEquilibrium.triPlayer
#print axioms OR.SequentialEquilibrium.triBase
#print axioms OR.SequentialEquilibrium.triInfo
#print axioms OR.SequentialEquilibrium.triForm
#print axioms OR.SequentialEquilibrium.triPay
#print axioms OR.SequentialEquilibrium.tri_mem_H
#print axioms OR.SequentialEquilibrium.tri_finite
#print axioms OR.SequentialEquilibrium.tri_movesAt_iff
#print axioms OR.SequentialEquilibrium.tri_hm0
#print axioms OR.SequentialEquilibrium.tri_hm1
#print axioms OR.SequentialEquilibrium.tri_hm2
#print axioms OR.SequentialEquilibrium.tri_h0
#print axioms OR.SequentialEquilibrium.triS0
#print axioms OR.SequentialEquilibrium.triS1
#print axioms OR.SequentialEquilibrium.tri_infoOf2
#print axioms OR.SequentialEquilibrium.tri_infoSet0
#print axioms OR.SequentialEquilibrium.tri_infoSet1
#print axioms OR.SequentialEquilibrium.tri_S0_eq
#print axioms OR.SequentialEquilibrium.tri_mem_S1
#print axioms OR.SequentialEquilibrium.tri_infoFinset1
#print axioms OR.SequentialEquilibrium.tri_terminal_iff
#print axioms OR.SequentialEquilibrium.tri_termSet
#print axioms OR.SequentialEquilibrium.tri_actionsAt0
#print axioms OR.SequentialEquilibrium.tri_actionsAt1
#print axioms OR.SequentialEquilibrium.tri_liftPayoff
#print axioms OR.SequentialEquilibrium.tri_bo1
#print axioms OR.SequentialEquilibrium.tri_bo2M
#print axioms OR.SequentialEquilibrium.tri_bo2R
#print axioms OR.SequentialEquilibrium.tri_behavPayoff
#print axioms OR.SequentialEquilibrium.tri_condExpPayoff1
#print axioms OR.SequentialEquilibrium.triDirac
#print axioms OR.SequentialEquilibrium.triV1
#print axioms OR.SequentialEquilibrium.triV2N
#print axioms OR.SequentialEquilibrium.triV2
#print axioms OR.SequentialEquilibrium.tri_beh1_two
#print axioms OR.SequentialEquilibrium.tri_beh1_sum
#print axioms OR.SequentialEquilibrium.tri_beh0_sum
#print axioms OR.SequentialEquilibrium.tri_isBehavioral0_dirac
#print axioms OR.SequentialEquilibrium.tri_isBehavioral1_dirac
#print axioms OR.SequentialEquilibrium.tri_payoff0_update
#print axioms OR.SequentialEquilibrium.tri_payoff1_update
#print axioms OR.SequentialEquilibrium.tri_cond1_update
#print axioms OR.SequentialEquilibrium.tri_payoff0_eq
#print axioms OR.SequentialEquilibrium.tri_payoff1_eq
#print axioms OR.SequentialEquilibrium.tri_cond1_eq
#print axioms OR.SequentialEquilibrium.tri_le_of_pure0
#print axioms OR.SequentialEquilibrium.tri_le_of_pure1
#print axioms OR.SequentialEquilibrium.tri_dirac_sum0
#print axioms OR.SequentialEquilibrium.tri_isBehavNE_iff
#print axioms OR.SequentialEquilibrium.tri_isSeqRational_iff
#print axioms OR.SequentialEquilibrium.tendsto_coord
#print axioms OR.SequentialEquilibrium.seqEps
#print axioms OR.SequentialEquilibrium.seqEps_pos
#print axioms OR.SequentialEquilibrium.seqEps_le_half
#print axioms OR.SequentialEquilibrium.tendsto_seqEps
#print axioms OR.SequentialEquilibrium.tendsto_comp_seqEps
#print axioms OR.SequentialEquilibrium.tri_bayesM
#print axioms OR.SequentialEquilibrium.tri_bayesR
#print axioms OR.SequentialEquilibrium.triC
#print axioms OR.SequentialEquilibrium.triSeq
#print axioms OR.SequentialEquilibrium.continuous_triC
#print axioms OR.SequentialEquilibrium.triC_sum
#print axioms OR.SequentialEquilibrium.triC_nonneg
#print axioms OR.SequentialEquilibrium.triC_pos
#print axioms OR.SequentialEquilibrium.tri_triSeq_completelyMixed
#print axioms OR.SequentialEquilibrium.tri_triSeq_tendsto
#print axioms OR.SequentialEquilibrium.tri_isConsistent_iff
#print axioms OR.SequentialEquilibrium.tri_isSeqEquilibrium_iff
#print axioms OR.SequentialEquilibrium.triProf
#print axioms OR.SequentialEquilibrium.triBel
#print axioms OR.SequentialEquilibrium.tri_infoFinset0
#print axioms OR.SequentialEquilibrium.triDirac_nonneg
#print axioms OR.SequentialEquilibrium.triDirac_sum
#print axioms OR.SequentialEquilibrium.tri_isBehavioral_prof
#print axioms OR.SequentialEquilibrium.tri_isBeliefs_bel
#print axioms OR.SequentialEquilibrium.tri_isAssessment_prof
#print axioms OR.SequentialEquilibrium.tri_isCompletelyMixed_prof
#print axioms OR.SequentialEquilibrium.tri_tendsto_prof
#print axioms OR.SequentialEquilibrium.tri_beliefs_sum
#print axioms OR.SequentialEquilibrium.tri_beliefs_nonneg
#print axioms OR.SequentialEquilibrium.w219
#print axioms OR.SequentialEquilibrium.triLR
#print axioms OR.SequentialEquilibrium.triML
#print axioms OR.SequentialEquilibrium.triLR_isBehavioral
#print axioms OR.SequentialEquilibrium.triML_isBehavioral
#print axioms OR.SequentialEquilibrium.triLR_unreached
#print axioms OR.SequentialEquilibrium.claim_12_1_b
#print axioms OR.SequentialEquilibrium.claim_12_1_c
#print axioms OR.SequentialEquilibrium.tri_opt1_iff
#print axioms OR.SequentialEquilibrium.w220
#print axioms OR.SequentialEquilibrium.claim_12_1_e
#print axioms OR.SequentialEquilibrium.claim_12_1_f
#print axioms OR.SequentialEquilibrium.claim_12_1_g
#print axioms OR.SequentialEquilibrium.claim_12_1_k
#print axioms OR.SequentialEquilibrium.claim_12_2_n
#print axioms OR.SequentialEquilibrium.fig220Printed
#print axioms OR.SequentialEquilibrium.claim_12_2_n_printed_false
#print axioms OR.SequentialEquilibrium.claim_12_2_n_printed_interior
#print axioms OR.SequentialEquilibrium.claim_12_2_o
#print axioms OR.SequentialEquilibrium.fin3_forall_iff
#print axioms OR.SequentialEquilibrium.fin3_forall_ne_two_iff
#print axioms OR.SequentialEquilibrium.w226
#print axioms OR.SequentialEquilibrium.exercise_226_1
#print axioms OR.SequentialEquilibrium.w227
#print axioms OR.SequentialEquilibrium.triLL
#print axioms OR.SequentialEquilibrium.example_226_2_gamma1
#print axioms OR.SequentialEquilibrium.gam1Seq
#print axioms OR.SequentialEquilibrium.example_226_2_sequence
#print axioms OR.SequentialEquilibrium.coalG2Hist
#print axioms OR.SequentialEquilibrium.coalG2Player
#print axioms OR.SequentialEquilibrium.coalG2Base
#print axioms OR.SequentialEquilibrium.coalG2Info
#print axioms OR.SequentialEquilibrium.coalG2Form
#print axioms OR.SequentialEquilibrium.coalG2W
#print axioms OR.SequentialEquilibrium.coalG2Pay
#print axioms OR.SequentialEquilibrium.coalG2_mem_H
#print axioms OR.SequentialEquilibrium.coalG2_finite
#print axioms OR.SequentialEquilibrium.coalG2_movesAt_iff
#print axioms OR.SequentialEquilibrium.coalG2_hm0
#print axioms OR.SequentialEquilibrium.coalG2_hmC
#print axioms OR.SequentialEquilibrium.coalG2_hmL
#print axioms OR.SequentialEquilibrium.coalG2_hmR
#print axioms OR.SequentialEquilibrium.coalG2_h0
#print axioms OR.SequentialEquilibrium.coalG2S0
#print axioms OR.SequentialEquilibrium.coalG2S1
#print axioms OR.SequentialEquilibrium.coalG2T
#print axioms OR.SequentialEquilibrium.coalG2_infoOfR
#print axioms OR.SequentialEquilibrium.coalG2_infoSet0
#print axioms OR.SequentialEquilibrium.coalG2_infoSet1
#print axioms OR.SequentialEquilibrium.coalG2_S0_eq
#print axioms OR.SequentialEquilibrium.coalG2_S1_eq
#print axioms OR.SequentialEquilibrium.coalG2_S0_ne_S1
#print axioms OR.SequentialEquilibrium.coalG2_mem_T
#print axioms OR.SequentialEquilibrium.coalG2_infoFinsetS1
#print axioms OR.SequentialEquilibrium.coalG2_infoFinsetT
#print axioms OR.SequentialEquilibrium.coalG2_terminal_iff
#print axioms OR.SequentialEquilibrium.coalG2_termSet
#print axioms OR.SequentialEquilibrium.coalG2_actionsAt
#print axioms OR.SequentialEquilibrium.coalG2_liftPayoff
#print axioms OR.SequentialEquilibrium.coalG2_beh_sum
#print axioms OR.SequentialEquilibrium.coalG2_bo
#print axioms OR.SequentialEquilibrium.coalG2Cont
#print axioms OR.SequentialEquilibrium.coalG2_behavPayoff
#print axioms OR.SequentialEquilibrium.coalG2_condS1
#print axioms OR.SequentialEquilibrium.coalG2_condT
#print axioms OR.SequentialEquilibrium.coalG2_bayesL
#print axioms OR.SequentialEquilibrium.coalG2_bayesS1
#print axioms OR.SequentialEquilibrium.coalG2Pure
#print axioms OR.SequentialEquilibrium.coalG2Pure_isBehavioral
#print axioms OR.SequentialEquilibrium.example_226_2_gamma2
#print axioms OR.SequentialEquilibrium.coalG2CRR
#print axioms OR.SequentialEquilibrium.coalG2Bel
#print axioms OR.SequentialEquilibrium.coalG2Seq
#print axioms OR.SequentialEquilibrium.example_226_2_gamma2_exists
#print axioms OR.SequentialEquilibrium.coalG1Hist
#print axioms OR.SequentialEquilibrium.coalG1Player
#print axioms OR.SequentialEquilibrium.coalG1Base
#print axioms OR.SequentialEquilibrium.coalG1Info
#print axioms OR.SequentialEquilibrium.coalG1Form
#print axioms OR.SequentialEquilibrium.coalG2Lab
#print axioms OR.SequentialEquilibrium.coalG1Lab
#print axioms OR.SequentialEquilibrium.example_226_2_coalescing
#print axioms OR.SequentialEquilibrium.coalG1Act
#print axioms OR.SequentialEquilibrium.example_226_2_iso
#print axioms OR.SequentialEquilibrium.horseHist
#print axioms OR.SequentialEquilibrium.horsePlayer
#print axioms OR.SequentialEquilibrium.horseBase
#print axioms OR.SequentialEquilibrium.horseInfo
#print axioms OR.SequentialEquilibrium.horseForm
#print axioms OR.SequentialEquilibrium.horseW
#print axioms OR.SequentialEquilibrium.horsePay
#print axioms OR.SequentialEquilibrium.horse_mem_H
#print axioms OR.SequentialEquilibrium.horse_finite
#print axioms OR.SequentialEquilibrium.horse_movesAt_iff
#print axioms OR.SequentialEquilibrium.horse_hm0
#print axioms OR.SequentialEquilibrium.horse_hm1
#print axioms OR.SequentialEquilibrium.horse_hmD
#print axioms OR.SequentialEquilibrium.horse_hmCd
#print axioms OR.SequentialEquilibrium.horse_h0
#print axioms OR.SequentialEquilibrium.horseS0
#print axioms OR.SequentialEquilibrium.horseS1
#print axioms OR.SequentialEquilibrium.horseS2
#print axioms OR.SequentialEquilibrium.horse_infoOfCd
#print axioms OR.SequentialEquilibrium.horse_infoSet0
#print axioms OR.SequentialEquilibrium.horse_infoSet1
#print axioms OR.SequentialEquilibrium.horse_infoSet2
#print axioms OR.SequentialEquilibrium.horse_S0_eq
#print axioms OR.SequentialEquilibrium.horse_S1_eq
#print axioms OR.SequentialEquilibrium.horse_mem_S2
#print axioms OR.SequentialEquilibrium.horse_infoFinset1
#print axioms OR.SequentialEquilibrium.horse_infoFinset2
#print axioms OR.SequentialEquilibrium.horse_terminal_iff
#print axioms OR.SequentialEquilibrium.horse_termSet
#print axioms OR.SequentialEquilibrium.horse_actionsAt
#print axioms OR.SequentialEquilibrium.horse_liftPayoff
#print axioms OR.SequentialEquilibrium.horse_beh_sum
#print axioms OR.SequentialEquilibrium.horse_bo
#print axioms OR.SequentialEquilibrium.horseCd
#print axioms OR.SequentialEquilibrium.horseD
#print axioms OR.SequentialEquilibrium.horseC
#print axioms OR.SequentialEquilibrium.horse_behavPayoff
#print axioms OR.SequentialEquilibrium.horse_cond1
#print axioms OR.SequentialEquilibrium.horse_cond2
#print axioms OR.SequentialEquilibrium.horse_bayesD
#print axioms OR.SequentialEquilibrium.horse_bayesCd
#print axioms OR.SequentialEquilibrium.horse_bayes1
#print axioms OR.SequentialEquilibrium.horsePure
#print axioms OR.SequentialEquilibrium.horsePure_isBehavioral
#print axioms OR.SequentialEquilibrium.horse_two_le
#print axioms OR.SequentialEquilibrium.horse_u01
#print axioms OR.SequentialEquilibrium.horse_u02
#print axioms OR.SequentialEquilibrium.horse_u10
#print axioms OR.SequentialEquilibrium.horse_u12
#print axioms OR.SequentialEquilibrium.horse_u20
#print axioms OR.SequentialEquilibrium.horse_u21
#print axioms OR.SequentialEquilibrium.horse_upd0
#print axioms OR.SequentialEquilibrium.horse_upd1
#print axioms OR.SequentialEquilibrium.horse_upd2
#print axioms OR.SequentialEquilibrium.horse_isBehavNE_iff
#print axioms OR.SequentialEquilibrium.example_225_2
#print axioms OR.SequentialEquilibrium.example_225_2_type1
#print axioms OR.SequentialEquilibrium.horseBel
#print axioms OR.SequentialEquilibrium.horseDelta
#print axioms OR.SequentialEquilibrium.horseDelta_pos
#print axioms OR.SequentialEquilibrium.horseDelta_le
#print axioms OR.SequentialEquilibrium.tendsto_horseDelta
#print axioms OR.SequentialEquilibrium.horseSeq
#print axioms OR.SequentialEquilibrium.horse_trem_lt
#print axioms OR.SequentialEquilibrium.horse_trem_pos
#print axioms OR.SequentialEquilibrium.example_225_2_type2
#print axioms OR.SequentialEquilibrium.horsePrinted
#print axioms OR.SequentialEquilibrium.example_225_2_printed_false
#print axioms OR.SequentialEquilibrium.fig224Hist
#print axioms OR.SequentialEquilibrium.fig224Player
#print axioms OR.SequentialEquilibrium.fig224Base
#print axioms OR.SequentialEquilibrium.fig224Info
#print axioms OR.SequentialEquilibrium.fig224Form
#print axioms OR.SequentialEquilibrium.fig224_mem_H
#print axioms OR.SequentialEquilibrium.fig224_finite
#print axioms OR.SequentialEquilibrium.fig224_chance
#print axioms OR.SequentialEquilibrium.fig224_h0
#print axioms OR.SequentialEquilibrium.fig224_chance_half
#print axioms OR.SequentialEquilibrium.fig224_movesAt_of
#print axioms OR.SequentialEquilibrium.fig224_hm1A
#print axioms OR.SequentialEquilibrium.fig224_hm2A
#print axioms OR.SequentialEquilibrium.fig224_hm3A
#print axioms OR.SequentialEquilibrium.fig224_hm3B
#print axioms OR.SequentialEquilibrium.fig224_hm2B
#print axioms OR.SequentialEquilibrium.fig224I1
#print axioms OR.SequentialEquilibrium.fig224I2
#print axioms OR.SequentialEquilibrium.fig224I3
#print axioms OR.SequentialEquilibrium.fig224_mem_I1
#print axioms OR.SequentialEquilibrium.fig224_mem_I2
#print axioms OR.SequentialEquilibrium.fig224_mem_I3
#print axioms OR.SequentialEquilibrium.fig224_infoOf3B
#print axioms OR.SequentialEquilibrium.fig224_infoOf2B
#print axioms OR.SequentialEquilibrium.fig224_infoFinset2
#print axioms OR.SequentialEquilibrium.fig224_bo
#print axioms OR.SequentialEquilibrium.example_223_1
#print axioms OR.SequentialEquilibrium.mwg_reach_update
#print axioms OR.SequentialEquilibrium.mwg_weight_eq_of_recall
#print axioms OR.SequentialEquilibrium.mwg_weight_pos
#print axioms OR.SequentialEquilibrium.mwgCondOutcome
#print axioms OR.SequentialEquilibrium.mwgCondOutcome_of_suffix
#print axioms OR.SequentialEquilibrium.mwg_pred_all
#print axioms OR.SequentialEquilibrium.mwg_propagate
#print axioms OR.SequentialEquilibrium.mwg_factor
#print axioms OR.SequentialEquilibrium.mwg_infoSet_of_perfectInformation
#print axioms OR.SequentialEquilibrium.mwg_belief_eq_one
#print axioms OR.SequentialEquilibrium.mwg_condPayoff_of_perfectInformation
#print axioms OR.SequentialEquilibrium.mwg_assemble_update_dirac
#print axioms OR.SequentialEquilibrium.mwg_isBehaviorStrategy_update_dirac
#print axioms OR.SequentialEquilibrium.mwg_isSPNE_of_seqRational
#print axioms OR.SequentialEquilibrium.mwg_seqRational_of_isSPNE
#print axioms OR.SequentialEquilibrium.mwg_isConsistent_of_perfectInformation
#print axioms OR.SequentialEquilibrium.condOutcome_eq_mwg
#print axioms OR.SequentialEquilibrium.condReachProb
#print axioms OR.SequentialEquilibrium.exercise_227_1_a
#print axioms OR.SequentialEquilibrium.NoOneDeviationGain
#print axioms OR.SequentialEquilibrium.exercise_227_1_b
#print axioms OR.SequentialEquilibrium.ofChance_cell
#print axioms OR.SequentialEquilibrium.ofChance_perfectInformation
#print axioms OR.SequentialEquilibrium.claim_12_2_m_spne
#print axioms OR.SequentialEquilibrium.claim_12_2_m_of_spne
#print axioms OR.SequentialEquilibrium.claim_12_2_m
#print axioms OR.SequentialEquilibrium.mem_toMWG_avail_info
#print axioms OR.SequentialEquilibrium.cont_pure_eq_expectFrom
#print axioms OR.SequentialEquilibrium.claim_12_2_m_pure
#print axioms OR.SequentialEquilibrium.infoReachProb
#print axioms OR.SequentialEquilibrium.IsStructurallyConsistent
#print axioms OR.SequentialEquilibrium.definition_228_1
#print axioms OR.SequentialEquilibrium.isStructurallyConsistent_of_bayes
#print axioms OR.SequentialEquilibrium.tendsto_behavOutcome
#print axioms OR.SequentialEquilibrium.tendsto_bayesBeliefs
#print axioms OR.SequentialEquilibrium.bayesBeliefs_of_consistent
#print axioms OR.SequentialEquilibrium.bayesBeliefs_eq_div
#print axioms OR.SequentialEquilibrium.sc_two_le
#print axioms OR.SequentialEquilibrium.g228Hist
#print axioms OR.SequentialEquilibrium.g228Player
#print axioms OR.SequentialEquilibrium.g228Base
#print axioms OR.SequentialEquilibrium.g228Info
#print axioms OR.SequentialEquilibrium.g228Form
#print axioms OR.SequentialEquilibrium.g228W
#print axioms OR.SequentialEquilibrium.g228Pay
#print axioms OR.SequentialEquilibrium.g228_mem_H
#print axioms OR.SequentialEquilibrium.g228_finite
#print axioms OR.SequentialEquilibrium.g228_movesAt_iff
#print axioms OR.SequentialEquilibrium.g228_hm0
#print axioms OR.SequentialEquilibrium.g228_hmL
#print axioms OR.SequentialEquilibrium.g228_hmR
#print axioms OR.SequentialEquilibrium.g228_hmLL
#print axioms OR.SequentialEquilibrium.g228_hmLR
#print axioms OR.SequentialEquilibrium.g228_hmRL
#print axioms OR.SequentialEquilibrium.g228_h0
#print axioms OR.SequentialEquilibrium.g228S0
#print axioms OR.SequentialEquilibrium.g228S1
#print axioms OR.SequentialEquilibrium.g228S2
#print axioms OR.SequentialEquilibrium.g228_infoOfR
#print axioms OR.SequentialEquilibrium.g228_infoOfLR
#print axioms OR.SequentialEquilibrium.g228_infoOfRL
#print axioms OR.SequentialEquilibrium.g228_infoSet0
#print axioms OR.SequentialEquilibrium.g228_infoSet1
#print axioms OR.SequentialEquilibrium.g228_infoSet2
#print axioms OR.SequentialEquilibrium.g228_S0_eq
#print axioms OR.SequentialEquilibrium.g228_mem_S1
#print axioms OR.SequentialEquilibrium.g228_mem_S2
#print axioms OR.SequentialEquilibrium.g228_infoFinset1
#print axioms OR.SequentialEquilibrium.g228_infoFinset2
#print axioms OR.SequentialEquilibrium.g228_terminal_iff
#print axioms OR.SequentialEquilibrium.g228_termSet
#print axioms OR.SequentialEquilibrium.g228_actionsAt
#print axioms OR.SequentialEquilibrium.g228_liftPayoff
#print axioms OR.SequentialEquilibrium.g228_lifts
#print axioms OR.SequentialEquilibrium.g228_beh_sum
#print axioms OR.SequentialEquilibrium.g228_bo
#print axioms OR.SequentialEquilibrium.g228X
#print axioms OR.SequentialEquilibrium.g228_behavPayoff
#print axioms OR.SequentialEquilibrium.g228_cond1
#print axioms OR.SequentialEquilibrium.g228_cond2
#print axioms OR.SequentialEquilibrium.g228_reach1
#print axioms OR.SequentialEquilibrium.g228_reach2
#print axioms OR.SequentialEquilibrium.g228_bayes1
#print axioms OR.SequentialEquilibrium.g228_bayes2
#print axioms OR.SequentialEquilibrium.g228Pure
#print axioms OR.SequentialEquilibrium.g228Pure_isBehavioral
#print axioms OR.SequentialEquilibrium.g228_u01
#print axioms OR.SequentialEquilibrium.g228_u02
#print axioms OR.SequentialEquilibrium.g228_u10
#print axioms OR.SequentialEquilibrium.g228_u12
#print axioms OR.SequentialEquilibrium.g228_u20
#print axioms OR.SequentialEquilibrium.g228_u21
#print axioms OR.SequentialEquilibrium.g228_lin
#print axioms OR.SequentialEquilibrium.g228_isBehavNE_iff
#print axioms OR.SequentialEquilibrium.g228_alg
#print axioms OR.SequentialEquilibrium.example_228_2
#print axioms OR.SequentialEquilibrium.example_228_2_outcome
#print axioms OR.SequentialEquilibrium.example_228_2_seqRational
#print axioms OR.SequentialEquilibrium.g228_LL_of_consistent
#print axioms OR.SequentialEquilibrium.g228Seq
#print axioms OR.SequentialEquilibrium.g228_infoFinset0
#print axioms OR.SequentialEquilibrium.example_228_2_consistent
#print axioms OR.SequentialEquilibrium.g228_isBehavNE_of_seq
#print axioms OR.SequentialEquilibrium.g228Bel
#print axioms OR.SequentialEquilibrium.example_228_2_seqEquilibrium
#print axioms OR.SequentialEquilibrium.example_228_2_not_structurallyConsistent
#print axioms OR.SequentialEquilibrium.claim_12_2_s
#print axioms OR.SequentialEquilibrium.g229Hist
#print axioms OR.SequentialEquilibrium.g229Player
#print axioms OR.SequentialEquilibrium.g229Base
#print axioms OR.SequentialEquilibrium.g229Info
#print axioms OR.SequentialEquilibrium.g229Form
#print axioms OR.SequentialEquilibrium.g229W
#print axioms OR.SequentialEquilibrium.g229Pay
#print axioms OR.SequentialEquilibrium.g229_mem_H
#print axioms OR.SequentialEquilibrium.g229_finite
#print axioms OR.SequentialEquilibrium.g229_chance
#print axioms OR.SequentialEquilibrium.g229_h0
#print axioms OR.SequentialEquilibrium.g229_chance_half
#print axioms OR.SequentialEquilibrium.g229_movesAt_iff
#print axioms OR.SequentialEquilibrium.g229_hmA1
#print axioms OR.SequentialEquilibrium.g229_hmB1
#print axioms OR.SequentialEquilibrium.g229_hmA2
#print axioms OR.SequentialEquilibrium.g229_hmB2
#print axioms OR.SequentialEquilibrium.g229_hmA3
#print axioms OR.SequentialEquilibrium.g229_hmB3
#print axioms OR.SequentialEquilibrium.g229I1
#print axioms OR.SequentialEquilibrium.g229I2
#print axioms OR.SequentialEquilibrium.g229I3
#print axioms OR.SequentialEquilibrium.g229_infoOfB1
#print axioms OR.SequentialEquilibrium.g229_infoOfB2
#print axioms OR.SequentialEquilibrium.g229_infoOfB3
#print axioms OR.SequentialEquilibrium.g229_infoSet0
#print axioms OR.SequentialEquilibrium.g229_infoSet1
#print axioms OR.SequentialEquilibrium.g229_infoSet2
#print axioms OR.SequentialEquilibrium.g229_mem_I1
#print axioms OR.SequentialEquilibrium.g229_mem_I2
#print axioms OR.SequentialEquilibrium.g229_mem_I3
#print axioms OR.SequentialEquilibrium.g229_infoFinset1
#print axioms OR.SequentialEquilibrium.g229_infoFinset2
#print axioms OR.SequentialEquilibrium.g229_infoFinset3
#print axioms OR.SequentialEquilibrium.g229_terminal_iff
#print axioms OR.SequentialEquilibrium.g229_termSet
#print axioms OR.SequentialEquilibrium.g229_actionsAt
#print axioms OR.SequentialEquilibrium.g229_lifts
#print axioms OR.SequentialEquilibrium.g229_beh_two
#print axioms OR.SequentialEquilibrium.g229_beh_three
#print axioms OR.SequentialEquilibrium.g229_bo
#print axioms OR.SequentialEquilibrium.g229_reach1
#print axioms OR.SequentialEquilibrium.g229_reach2
#print axioms OR.SequentialEquilibrium.g229_reach3
#print axioms OR.SequentialEquilibrium.g229_pp
#print axioms OR.SequentialEquilibrium.g229_condExp
#print axioms OR.SequentialEquilibrium.g229Ka
#print axioms OR.SequentialEquilibrium.g229Kb
#print axioms OR.SequentialEquilibrium.g229_cond1
#print axioms OR.SequentialEquilibrium.g229_cond2
#print axioms OR.SequentialEquilibrium.g229_cond3
#print axioms OR.SequentialEquilibrium.g229Dev
#print axioms OR.SequentialEquilibrium.g229Dev_isBehavioral
#print axioms OR.SequentialEquilibrium.g229Pure
#print axioms OR.SequentialEquilibrium.g229Pure_isBehavioral
#print axioms OR.SequentialEquilibrium.g229_u01
#print axioms OR.SequentialEquilibrium.g229_u02
#print axioms OR.SequentialEquilibrium.g229_u10
#print axioms OR.SequentialEquilibrium.g229_u12
#print axioms OR.SequentialEquilibrium.g229_u20
#print axioms OR.SequentialEquilibrium.g229_u21
#print axioms OR.SequentialEquilibrium.g229Eps
#print axioms OR.SequentialEquilibrium.g229Eps_pos
#print axioms OR.SequentialEquilibrium.g229Eps_le
#print axioms OR.SequentialEquilibrium.tendsto_g229Eps
#print axioms OR.SequentialEquilibrium.g229Seq
#print axioms OR.SequentialEquilibrium.g229_fin3_cases
#print axioms OR.SequentialEquilibrium.g229_consistent
#print axioms OR.SequentialEquilibrium.g229_sums
#print axioms OR.SequentialEquilibrium.g229_fin3_ne_two
#print axioms OR.SequentialEquilibrium.exercise_229_1_a
#print axioms OR.SequentialEquilibrium.g229Bel
#print axioms OR.SequentialEquilibrium.g229Bel_isBeliefs
#print axioms OR.SequentialEquilibrium.exercise_229_1_a_three
#print axioms OR.SequentialEquilibrium.g230Hist
#print axioms OR.SequentialEquilibrium.g230Player
#print axioms OR.SequentialEquilibrium.g230Base
#print axioms OR.SequentialEquilibrium.g230Info
#print axioms OR.SequentialEquilibrium.g230Form
#print axioms OR.SequentialEquilibrium.g230W
#print axioms OR.SequentialEquilibrium.g230Pay
#print axioms OR.SequentialEquilibrium.g230_mem_H
#print axioms OR.SequentialEquilibrium.g230_finite
#print axioms OR.SequentialEquilibrium.g230_movesAt_iff
#print axioms OR.SequentialEquilibrium.g230_hm0
#print axioms OR.SequentialEquilibrium.g230_hmL
#print axioms OR.SequentialEquilibrium.g230_hmR
#print axioms OR.SequentialEquilibrium.g230_hmLC
#print axioms OR.SequentialEquilibrium.g230_hmRC
#print axioms OR.SequentialEquilibrium.g230_h0
#print axioms OR.SequentialEquilibrium.g230S0
#print axioms OR.SequentialEquilibrium.g230S1
#print axioms OR.SequentialEquilibrium.g230S2
#print axioms OR.SequentialEquilibrium.g230_infoOfR
#print axioms OR.SequentialEquilibrium.g230_infoOfRC
#print axioms OR.SequentialEquilibrium.g230_infoSet0
#print axioms OR.SequentialEquilibrium.g230_infoSet1
#print axioms OR.SequentialEquilibrium.g230_infoSet2
#print axioms OR.SequentialEquilibrium.g230_S0_eq
#print axioms OR.SequentialEquilibrium.g230_mem_S1
#print axioms OR.SequentialEquilibrium.g230_mem_S2
#print axioms OR.SequentialEquilibrium.g230_infoFinset0
#print axioms OR.SequentialEquilibrium.g230_infoFinset1
#print axioms OR.SequentialEquilibrium.g230_infoFinset2
#print axioms OR.SequentialEquilibrium.g230_terminal_iff
#print axioms OR.SequentialEquilibrium.g230_termSet
#print axioms OR.SequentialEquilibrium.g230_actionsAt
#print axioms OR.SequentialEquilibrium.g230_lifts
#print axioms OR.SequentialEquilibrium.g230_beh_sum
#print axioms OR.SequentialEquilibrium.g230_bo
#print axioms OR.SequentialEquilibrium.g230X
#print axioms OR.SequentialEquilibrium.g230_behavPayoff
#print axioms OR.SequentialEquilibrium.g230_cond1
#print axioms OR.SequentialEquilibrium.g230_cond2
#print axioms OR.SequentialEquilibrium.g230_reach1
#print axioms OR.SequentialEquilibrium.g230_reach2
#print axioms OR.SequentialEquilibrium.g230_u01
#print axioms OR.SequentialEquilibrium.g230_u02
#print axioms OR.SequentialEquilibrium.g230_u12
#print axioms OR.SequentialEquilibrium.g230Pure
#print axioms OR.SequentialEquilibrium.g230Pure_isBehavioral
#print axioms OR.SequentialEquilibrium.g230Prof
#print axioms OR.SequentialEquilibrium.g230BelA
#print axioms OR.SequentialEquilibrium.example_229_2_seqRational
#print axioms OR.SequentialEquilibrium.g230Prof_isBehavioral
#print axioms OR.SequentialEquilibrium.example_229_2_structurallyConsistent
#print axioms OR.SequentialEquilibrium.g230_mem_S1'
#print axioms OR.SequentialEquilibrium.g230_mem_S2'
#print axioms OR.SequentialEquilibrium.g230_consistent_beliefs
#print axioms OR.SequentialEquilibrium.example_229_2_not_consistent
#print axioms OR.SequentialEquilibrium.g230Seq
#print axioms OR.SequentialEquilibrium.example_229_2_unique
#print axioms OR.SequentialEquilibrium.claim_12_2_t
#print axioms OR.SequentialEquilibrium.krHist
#print axioms OR.SequentialEquilibrium.krPlayer
#print axioms OR.SequentialEquilibrium.krBase
#print axioms OR.SequentialEquilibrium.krInfo
#print axioms OR.SequentialEquilibrium.krForm
#print axioms OR.SequentialEquilibrium.kr_mem_H
#print axioms OR.SequentialEquilibrium.kr_finite
#print axioms OR.SequentialEquilibrium.kr_movesAt_iff
#print axioms OR.SequentialEquilibrium.kr_hm0
#print axioms OR.SequentialEquilibrium.kr_hm1
#print axioms OR.SequentialEquilibrium.kr_hm2
#print axioms OR.SequentialEquilibrium.kr_h0
#print axioms OR.SequentialEquilibrium.krS0
#print axioms OR.SequentialEquilibrium.krS1
#print axioms OR.SequentialEquilibrium.krS2
#print axioms OR.SequentialEquilibrium.kr_infoOf1
#print axioms OR.SequentialEquilibrium.kr_infoSet0
#print axioms OR.SequentialEquilibrium.kr_infoSet1
#print axioms OR.SequentialEquilibrium.kr_infoSet2
#print axioms OR.SequentialEquilibrium.kr_S0_eq
#print axioms OR.SequentialEquilibrium.kr_mem_S1
#print axioms OR.SequentialEquilibrium.kr_mem_S2
#print axioms OR.SequentialEquilibrium.kr_infoFinset0
#print axioms OR.SequentialEquilibrium.kr_infoFinset1
#print axioms OR.SequentialEquilibrium.kr_infoFinset2
#print axioms OR.SequentialEquilibrium.kr_actionsAt
#print axioms OR.SequentialEquilibrium.kr_bo
#print axioms OR.SequentialEquilibrium.kr_bayes
#print axioms OR.SequentialEquilibrium.example_230_1_identity
#print axioms OR.SequentialEquilibrium.kr_consistent_identity
#print axioms OR.SequentialEquilibrium.krW
#print axioms OR.SequentialEquilibrium.krBelH
#print axioms OR.SequentialEquilibrium.krBel
#print axioms OR.SequentialEquilibrium.krW_add
#print axioms OR.SequentialEquilibrium.krW_nonneg
#print axioms OR.SequentialEquilibrium.krBelH_nonneg
#print axioms OR.SequentialEquilibrium.kr_bo1
#print axioms OR.SequentialEquilibrium.kr_sum2_self
#print axioms OR.SequentialEquilibrium.kr_sum2
#print axioms OR.SequentialEquilibrium.krBel_isBeliefs
#print axioms OR.SequentialEquilibrium.krProf
#print axioms OR.SequentialEquilibrium.krProf_isBehavioral
#print axioms OR.SequentialEquilibrium.krBel_structurallyConsistent
#print axioms OR.SequentialEquilibrium.example_230_1
#print axioms OR.SequentialEquilibrium.claim_12_2_r
#print axioms OR.SequentialEquilibrium.IsCompletelyMixedStrategy
#print axioms OR.SequentialEquilibrium.claim_12_5_b
#print axioms OR.SequentialEquilibrium.IsTHPE
#print axioms OR.SequentialEquilibrium.definition_248_1
#print axioms OR.SequentialEquilibrium.tendsto_mixedVals_iff
#print axioms OR.SequentialEquilibrium.isTHPE_iff_tendsto
#print axioms OR.SequentialEquilibrium.isTHPE_iff_seq
#print axioms OR.SequentialEquilibrium.claim_12_5_c
#print axioms OR.SequentialEquilibrium.isTHPE_iff_isTHP
#print axioms OR.SequentialEquilibrium.isTHP_iff_exists_isTHPE
#print axioms OR.SequentialEquilibrium.isTHPE_iff_isTTHP
#print axioms OR.SequentialEquilibrium.isTHPE_of_eventually
#print axioms OR.SequentialEquilibrium.mixedWeaklyDominated_iff_isMixedWeaklyDominated
#print axioms OR.SequentialEquilibrium.claim_12_5_g_not_bestResponse
#print axioms OR.SequentialEquilibrium.claim_12_5_g
#print axioms OR.SequentialEquilibrium.claim_12_5_g_pmf
#print axioms OR.SequentialEquilibrium.claim_12_5_g_action
#print axioms OR.SequentialEquilibrium.proposition_248_2
#print axioms OR.SequentialEquilibrium.proposition_248_2_pmf
#print axioms OR.SequentialEquilibrium.proposition_249_1
#print axioms OR.SequentialEquilibrium.claim_12_5_i
#print axioms OR.SequentialEquilibrium.proposition_249_1_book
#print axioms OR.SequentialEquilibrium.fig248U₁
#print axioms OR.SequentialEquilibrium.fig248U₂
#print axioms OR.SequentialEquilibrium.fig248Game
#print axioms OR.SequentialEquilibrium.fig248Pure
#print axioms OR.SequentialEquilibrium.fig248_dom_zero
#print axioms OR.SequentialEquilibrium.fig248_dom_one
#print axioms OR.SequentialEquilibrium.claim_12_5_f
#print axioms OR.SequentialEquilibrium.fig248_eq_of_isTHPE
#print axioms OR.SequentialEquilibrium.claim_12_5_e
#print axioms OR.SequentialEquilibrium.thpDU₁
#print axioms OR.SequentialEquilibrium.thpDU₂
#print axioms OR.SequentialEquilibrium.thpDGame
#print axioms OR.SequentialEquilibrium.thpDEq
#print axioms OR.SequentialEquilibrium.thpDTremble
#print axioms OR.SequentialEquilibrium.thpDTremble_pos
#print axioms OR.SequentialEquilibrium.thpDTremble_le
#print axioms OR.SequentialEquilibrium.tendsto_thpDTremble
#print axioms OR.SequentialEquilibrium.thpDVec
#print axioms OR.SequentialEquilibrium.isMixedProfile_thpDVec
#print axioms OR.SequentialEquilibrium.thpDSeq
#print axioms OR.SequentialEquilibrium.claim_12_5_d
#print axioms OR.SequentialEquilibrium.fig249U
#print axioms OR.SequentialEquilibrium.fig249Game
#print axioms OR.SequentialEquilibrium.fig249Game_eq_vanDamme
#print axioms OR.SequentialEquilibrium.fig249BLl
#print axioms OR.SequentialEquilibrium.fig249_payoff_diff
#print axioms OR.SequentialEquilibrium.claim_12_5_h
#print axioms OR.SequentialEquilibrium.IsMoveDist
#print axioms OR.SequentialEquilibrium.agentMixedOfMoves
#print axioms OR.SequentialEquilibrium.agentMixedOf
#print axioms OR.SequentialEquilibrium.agentMoves
#print axioms OR.SequentialEquilibrium.agentMoves_agentMixedOfMoves
#print axioms OR.SequentialEquilibrium.agentMixedOfMoves_agentMoves
#print axioms OR.SequentialEquilibrium.isMixedStrategy_agentMixedOfMoves
#print axioms OR.SequentialEquilibrium.isMoveDist_agentMoves
#print axioms OR.SequentialEquilibrium.assemble_agentProfile_update'
#print axioms OR.SequentialEquilibrium.assemble_agentProfile_agentMixedOf
#print axioms OR.SequentialEquilibrium.agentMixedOf_assemble_agentProfile
#print axioms OR.SequentialEquilibrium.agentNF_mixedPayoff_update
#print axioms OR.SequentialEquilibrium.agent_isBestResponse_iff
#print axioms OR.SequentialEquilibrium.agentOf
#print axioms OR.SequentialEquilibrium.owner_agentOf
#print axioms OR.SequentialEquilibrium.exists_agentOf
#print axioms OR.SequentialEquilibrium.behavOfAgent
#print axioms OR.SequentialEquilibrium.agentOfBehav
#print axioms OR.SequentialEquilibrium.toMWGBeh_behavOfAgent
#print axioms OR.SequentialEquilibrium.assemble_behavOfAgent
#print axioms OR.SequentialEquilibrium.behavOfAgent_agentOfBehav
#print axioms OR.SequentialEquilibrium.agentOfBehav_behavOfAgent
#print axioms OR.SequentialEquilibrium.isBehavioral_behavOfAgent
#print axioms OR.SequentialEquilibrium.isMixedStrategy_agentOfBehav
#print axioms OR.SequentialEquilibrium.claim_12_5_m
#print axioms OR.SequentialEquilibrium.isCompletelyMixed_behavOfAgent
#print axioms OR.SequentialEquilibrium.isTotallyMixed_agentOfBehav
#print axioms OR.SequentialEquilibrium.tendsto_behavOfAgent
#print axioms OR.SequentialEquilibrium.tendsto_agentOfBehav
#print axioms OR.SequentialEquilibrium.assemble_agentProfile_agentOfBehav
#print axioms OR.SequentialEquilibrium.agentUpdate
#print axioms OR.SequentialEquilibrium.assemble_agentUpdate
#print axioms OR.SequentialEquilibrium.behavPayoff_agentUpdate
#print axioms OR.SequentialEquilibrium.IsActionDist
#print axioms OR.SequentialEquilibrium.isActionDist_iff
#print axioms OR.SequentialEquilibrium.IsTHPExt
#print axioms OR.SequentialEquilibrium.definition_251_1
#print axioms OR.SequentialEquilibrium.isTHPExt_iff_seq
#print axioms OR.SequentialEquilibrium.proposition_251_2
#print axioms OR.SequentialEquilibrium.isEFTHP_congr
#print axioms OR.SequentialEquilibrium.corollary_253_2_thp
#print axioms OR.SequentialEquilibrium.corollary_253_2
#print axioms OR.SequentialEquilibrium.uniformMoves
#print axioms OR.SequentialEquilibrium.trembleUniform
#print axioms OR.SequentialEquilibrium.sum_uniformMoves
#print axioms OR.SequentialEquilibrium.isTotallyMixedB_trembleUniform
#print axioms OR.SequentialEquilibrium.tendsto_trembleUniform
#print axioms OR.SequentialEquilibrium.isSequentialEq_of_isNashB_of_reached
#print axioms OR.SequentialEquilibrium.claim_12_5_o
#print axioms OR.SequentialEquilibrium.agentUpdate_self
#print axioms OR.SequentialEquilibrium.agentUpdate_of_ne_set
#print axioms OR.SequentialEquilibrium.agentUpdate_of_ne
#print axioms OR.SequentialEquilibrium.two_action_zero
#print axioms OR.SequentialEquilibrium.ofLists_noAbsentMindedness
#print axioms OR.SequentialEquilibrium.ofLists_hasPerfectRecall
#print axioms OR.SequentialEquilibrium.ofChance_hasPerfectRecall
#print axioms OR.SequentialEquilibrium.agent_zero_of_lt
#print axioms OR.SequentialEquilibrium.agent_br_of_support
#print axioms OR.SequentialEquilibrium.isActionDist_pure
#print axioms OR.SequentialEquilibrium.chanceFullSupport_of_noChance
#print axioms OR.SequentialEquilibrium.ofChance_isBeliefs_one
#print axioms OR.SequentialEquilibrium.fig250Hist
#print axioms OR.SequentialEquilibrium.fig250Player
#print axioms OR.SequentialEquilibrium.fig250Base
#print axioms OR.SequentialEquilibrium.fig250Form
#print axioms OR.SequentialEquilibrium.fig250W
#print axioms OR.SequentialEquilibrium.fig250Pay
#print axioms OR.SequentialEquilibrium.fig250_mem_H
#print axioms OR.SequentialEquilibrium.fig250_finite
#print axioms OR.SequentialEquilibrium.fig250_movesAt_iff
#print axioms OR.SequentialEquilibrium.fig250_hm0
#print axioms OR.SequentialEquilibrium.fig250_hm1
#print axioms OR.SequentialEquilibrium.fig250_hm2
#print axioms OR.SequentialEquilibrium.fig250_h0
#print axioms OR.SequentialEquilibrium.fig250S0
#print axioms OR.SequentialEquilibrium.fig250S1
#print axioms OR.SequentialEquilibrium.fig250S2
#print axioms OR.SequentialEquilibrium.fig250_infoSet0
#print axioms OR.SequentialEquilibrium.fig250_infoSet1
#print axioms OR.SequentialEquilibrium.fig250_S0_ne_S2
#print axioms OR.SequentialEquilibrium.fig250_actionsAt
#print axioms OR.SequentialEquilibrium.fig250_noChance
#print axioms OR.SequentialEquilibrium.fig250_terminal_iff
#print axioms OR.SequentialEquilibrium.fig250_termSet
#print axioms OR.SequentialEquilibrium.fig250_liftPayoff
#print axioms OR.SequentialEquilibrium.fig250_beh_sum
#print axioms OR.SequentialEquilibrium.fig250_bo
#print axioms OR.SequentialEquilibrium.fig250BR
#print axioms OR.SequentialEquilibrium.fig250B
#print axioms OR.SequentialEquilibrium.fig250_behavPayoff
#print axioms OR.SequentialEquilibrium.fig250_noAbsentMindedness
#print axioms OR.SequentialEquilibrium.fig250_upd2
#print axioms OR.SequentialEquilibrium.fig250_upd1
#print axioms OR.SequentialEquilibrium.fig250_upd0
#print axioms OR.SequentialEquilibrium.fig250Pure
#print axioms OR.SequentialEquilibrium.fig250Pure_isBehavioral
#print axioms OR.SequentialEquilibrium.fig250_eq_pure_one
#print axioms OR.SequentialEquilibrium.fig250_eq_of_isTHPExt
#print axioms OR.SequentialEquilibrium.fig250_isTHPExt
#print axioms OR.SequentialEquilibrium.claim_12_5_n
#print axioms OR.SequentialEquilibrium.fig250_infoFinset1
#print axioms OR.SequentialEquilibrium.fig250_infoFinset2
#print axioms OR.SequentialEquilibrium.fig250_cond2
#print axioms OR.SequentialEquilibrium.fig250_cond1
#print axioms OR.SequentialEquilibrium.fig250_cond0
#print axioms OR.SequentialEquilibrium.claim_12_5_j
#print axioms OR.SequentialEquilibrium.fig250U₁
#print axioms OR.SequentialEquilibrium.fig250U₂
#print axioms OR.SequentialEquilibrium.fig250SF
#print axioms OR.SequentialEquilibrium.fig250AaL
#print axioms OR.SequentialEquilibrium.fig250SFSeq
#print axioms OR.SequentialEquilibrium.claim_12_5_k
#print axioms OR.SequentialEquilibrium.fig248sHist
#print axioms OR.SequentialEquilibrium.fig248sPlayer
#print axioms OR.SequentialEquilibrium.fig248sBase
#print axioms OR.SequentialEquilibrium.fig248sInfo
#print axioms OR.SequentialEquilibrium.fig248sForm
#print axioms OR.SequentialEquilibrium.fig248sW
#print axioms OR.SequentialEquilibrium.fig248sPay
#print axioms OR.SequentialEquilibrium.fig248s_mem_H
#print axioms OR.SequentialEquilibrium.fig248s_finite
#print axioms OR.SequentialEquilibrium.fig248s_movesAt_iff
#print axioms OR.SequentialEquilibrium.fig248s_hm0
#print axioms OR.SequentialEquilibrium.fig248s_hm1
#print axioms OR.SequentialEquilibrium.fig248s_h0
#print axioms OR.SequentialEquilibrium.fig248sS0
#print axioms OR.SequentialEquilibrium.fig248sS1
#print axioms OR.SequentialEquilibrium.fig248s_infoOf1
#print axioms OR.SequentialEquilibrium.fig248s_infoSet0
#print axioms OR.SequentialEquilibrium.fig248s_infoSet1
#print axioms OR.SequentialEquilibrium.fig248s_actionsAt
#print axioms OR.SequentialEquilibrium.fig248s_noChance
#print axioms OR.SequentialEquilibrium.fig248s_terminal_iff
#print axioms OR.SequentialEquilibrium.fig248s_termSet
#print axioms OR.SequentialEquilibrium.fig248s_liftPayoff
#print axioms OR.SequentialEquilibrium.fig248s_bo
#print axioms OR.SequentialEquilibrium.fig248s_behavPayoff
#print axioms OR.SequentialEquilibrium.fig248s_upd0
#print axioms OR.SequentialEquilibrium.fig248s_upd1
#print axioms OR.SequentialEquilibrium.fig248sPure
#print axioms OR.SequentialEquilibrium.fig248sPure_isBehavioral
#print axioms OR.SequentialEquilibrium.fig248s_noAbsentMindedness
#print axioms OR.SequentialEquilibrium.fig248s_hasPerfectRecall
#print axioms OR.SequentialEquilibrium.fig248s_eq_of_isTHPExt
#print axioms OR.SequentialEquilibrium.fig248s_isBehavNE
#print axioms OR.SequentialEquilibrium.claim_12_5_p
#print axioms OR.SequentialEquilibrium.pfHist
#print axioms OR.SequentialEquilibrium.pfPlayer
#print axioms OR.SequentialEquilibrium.pfBase
#print axioms OR.SequentialEquilibrium.pfForm
#print axioms OR.SequentialEquilibrium.pfPay
#print axioms OR.SequentialEquilibrium.pf_mem_H
#print axioms OR.SequentialEquilibrium.pf_finite
#print axioms OR.SequentialEquilibrium.pf_chance
#print axioms OR.SequentialEquilibrium.pf_h0
#print axioms OR.SequentialEquilibrium.pf_hm
#print axioms OR.SequentialEquilibrium.pfS
#print axioms OR.SequentialEquilibrium.pf_infoFinset
#print axioms OR.SequentialEquilibrium.pf_behavOutcome
#print axioms OR.SequentialEquilibrium.pf_not_chanceFullSupport
#print axioms OR.SequentialEquilibrium.pf_no_seqEquilibrium
#print axioms OR.SequentialEquilibrium.corollary_253_2_printed_false
#print axioms OR.SequentialEquilibrium.proposition_251_2_printed_false
#print axioms OR.SequentialEquilibrium.horse_noAbsentMindedness
#print axioms OR.SequentialEquilibrium.horse_aupd0
#print axioms OR.SequentialEquilibrium.horse_aupd1
#print axioms OR.SequentialEquilibrium.horse_aupd2
#print axioms OR.SequentialEquilibrium.example_252_1_type1
#print axioms OR.SequentialEquilibrium.horseTrem
#print axioms OR.SequentialEquilibrium.horseTrem_d_bounds
#print axioms OR.SequentialEquilibrium.example_252_1_trembles
#print axioms OR.SequentialEquilibrium.example_252_1_type2
#print axioms OR.SequentialEquilibrium.example_252_1_range
#print axioms OR.SequentialEquilibrium.fig253Hist
#print axioms OR.SequentialEquilibrium.fig253Player
#print axioms OR.SequentialEquilibrium.fig253Base
#print axioms OR.SequentialEquilibrium.fig253Form
#print axioms OR.SequentialEquilibrium.fig253W
#print axioms OR.SequentialEquilibrium.fig253Pay
#print axioms OR.SequentialEquilibrium.fig253_mem_H
#print axioms OR.SequentialEquilibrium.fig253_finite
#print axioms OR.SequentialEquilibrium.fig253_movesAt_iff
#print axioms OR.SequentialEquilibrium.fig253_hm0
#print axioms OR.SequentialEquilibrium.fig253_hm1
#print axioms OR.SequentialEquilibrium.fig253_hm2
#print axioms OR.SequentialEquilibrium.fig253_h0
#print axioms OR.SequentialEquilibrium.fig253S0
#print axioms OR.SequentialEquilibrium.fig253S1
#print axioms OR.SequentialEquilibrium.fig253S2
#print axioms OR.SequentialEquilibrium.fig253_infoSet0
#print axioms OR.SequentialEquilibrium.fig253_infoSet1
#print axioms OR.SequentialEquilibrium.fig253_nil_mem_S0
#print axioms OR.SequentialEquilibrium.fig253_nil_not_mem_S1
#print axioms OR.SequentialEquilibrium.fig253_nil_not_mem_S2
#print axioms OR.SequentialEquilibrium.fig253_S0_ne_S2
#print axioms OR.SequentialEquilibrium.fig253_actionsAt
#print axioms OR.SequentialEquilibrium.fig253_terminal_iff
#print axioms OR.SequentialEquilibrium.fig253_termSet
#print axioms OR.SequentialEquilibrium.fig253_liftPayoff
#print axioms OR.SequentialEquilibrium.fig253L
#print axioms OR.SequentialEquilibrium.fig253R
#print axioms OR.SequentialEquilibrium.fig253_behavPayoff
#print axioms OR.SequentialEquilibrium.fig253_upd0
#print axioms OR.SequentialEquilibrium.fig253_upd1
#print axioms OR.SequentialEquilibrium.fig253_upd2
#print axioms OR.SequentialEquilibrium.fig253_noAbsentMindedness
#print axioms OR.SequentialEquilibrium.fig253LrR
#print axioms OR.SequentialEquilibrium.fig253Trem
#print axioms OR.SequentialEquilibrium.claim_12_5_r
#print axioms OR.SequentialEquilibrium.fig253U
#print axioms OR.SequentialEquilibrium.fig253SF
#print axioms OR.SequentialEquilibrium.claim_12_5_s
#print axioms OR.SequentialEquilibrium.seqEqProfiles
#print axioms OR.SequentialEquilibrium.nonTHPSeqProfiles
#print axioms OR.SequentialEquilibrium.AlmostEverySeqIsTHP
#print axioms OR.SequentialEquilibrium.payOfVec
#print axioms OR.SequentialEquilibrium.KrepsWilsonGenericity
#print axioms OR.SequentialEquilibrium.isBehavNE_of_isSeqEquilibrium
#print axioms OR.SequentialEquilibrium.not_almostEverySeqIsTHP_of_open
#print axioms OR.SequentialEquilibrium.almostEverySeqIsTHP_of_forall
#print axioms OR.SequentialEquilibrium.claim_12_5_q_not_every_game
#print axioms OR.SequentialEquilibrium.fig248sBonus
#print axioms OR.SequentialEquilibrium.fig248sPayε
#print axioms OR.SequentialEquilibrium.fig248sPayε_zero
#print axioms OR.SequentialEquilibrium.fig248sε_behavPayoff
#print axioms OR.SequentialEquilibrium.fig248sε_dominant
#print axioms OR.SequentialEquilibrium.fig248sε_aux
#print axioms OR.SequentialEquilibrium.fig248sε_eq_of_isBehavNE
#print axioms OR.SequentialEquilibrium.claim_12_5_q_perturbed
#print axioms OR.SequentialEquilibrium.claim_12_5_q
#print axioms OR.SequentialEquilibrium.coal253Hist
#print axioms OR.SequentialEquilibrium.coal253Player
#print axioms OR.SequentialEquilibrium.coal253Base
#print axioms OR.SequentialEquilibrium.coal253Form
#print axioms OR.SequentialEquilibrium.coal253W
#print axioms OR.SequentialEquilibrium.coal253Pay
#print axioms OR.SequentialEquilibrium.fig253Lab
#print axioms OR.SequentialEquilibrium.coal253Lab
#print axioms OR.SequentialEquilibrium.coal253_mem_H
#print axioms OR.SequentialEquilibrium.coal253_finite
#print axioms OR.SequentialEquilibrium.coal253_movesAt_iff
#print axioms OR.SequentialEquilibrium.coal253_hm0
#print axioms OR.SequentialEquilibrium.coal253_hm1
#print axioms OR.SequentialEquilibrium.coal253_h0
#print axioms OR.SequentialEquilibrium.coal253S0
#print axioms OR.SequentialEquilibrium.coal253S1
#print axioms OR.SequentialEquilibrium.coal253_infoSet0
#print axioms OR.SequentialEquilibrium.coal253_infoSet1
#print axioms OR.SequentialEquilibrium.coal253_actionsAt0
#print axioms OR.SequentialEquilibrium.coal253_actionsAt1
#print axioms OR.SequentialEquilibrium.coal253_terminal_iff
#print axioms OR.SequentialEquilibrium.coal253_termSet
#print axioms OR.SequentialEquilibrium.coal253_liftPayoff
#print axioms OR.SequentialEquilibrium.coal253_behavPayoff
#print axioms OR.SequentialEquilibrium.coal253W0
#print axioms OR.SequentialEquilibrium.coal253W1
#print axioms OR.SequentialEquilibrium.coal253_upd0
#print axioms OR.SequentialEquilibrium.coal253_upd1
#print axioms OR.SequentialEquilibrium.coal253_noAbsentMindedness
#print axioms OR.SequentialEquilibrium.coal253RrR
#print axioms OR.SequentialEquilibrium.coal253LR
#print axioms OR.SequentialEquilibrium.coal253_eq_of_isTHPExt
#print axioms OR.SequentialEquilibrium.coal253_isCoalescing
#print axioms OR.SequentialEquilibrium.exercise_252_2
#print axioms OR.SequentialEquilibrium.mertensHist
#print axioms OR.SequentialEquilibrium.mertensPlayer
#print axioms OR.SequentialEquilibrium.mertensBase
#print axioms OR.SequentialEquilibrium.mertensInfo
#print axioms OR.SequentialEquilibrium.mertensForm
#print axioms OR.SequentialEquilibrium.mertensW
#print axioms OR.SequentialEquilibrium.mertensPay
#print axioms OR.SequentialEquilibrium.mertens_mem_H
#print axioms OR.SequentialEquilibrium.mertens_finite
#print axioms OR.SequentialEquilibrium.mertens_chance
#print axioms OR.SequentialEquilibrium.mertens_chance_half
#print axioms OR.SequentialEquilibrium.mertens_movesAt_iff
#print axioms OR.SequentialEquilibrium.mertens_hmN1
#print axioms OR.SequentialEquilibrium.mertens_hmN2
#print axioms OR.SequentialEquilibrium.mertens_hmC1
#print axioms OR.SequentialEquilibrium.mertens_hmC1'
#print axioms OR.SequentialEquilibrium.mertens_hmC2
#print axioms OR.SequentialEquilibrium.mertens_hmC2'
#print axioms OR.SequentialEquilibrium.mertens_h0
#print axioms OR.SequentialEquilibrium.mN1
#print axioms OR.SequentialEquilibrium.mN2
#print axioms OR.SequentialEquilibrium.mC1
#print axioms OR.SequentialEquilibrium.mC2
#print axioms OR.SequentialEquilibrium.mertens_infoOfN2
#print axioms OR.SequentialEquilibrium.mertens_infoOfC1'
#print axioms OR.SequentialEquilibrium.mertens_infoOfC2'
#print axioms OR.SequentialEquilibrium.mertens_infoSet0
#print axioms OR.SequentialEquilibrium.mertens_infoSet1
#print axioms OR.SequentialEquilibrium.mertens_nil_mem_N1
#print axioms OR.SequentialEquilibrium.mertens_nil_not_mem_C1
#print axioms OR.SequentialEquilibrium.mertens_zero_mem_N2
#print axioms OR.SequentialEquilibrium.mertens_zero_not_mem_C2
#print axioms OR.SequentialEquilibrium.mertens_N1_ne_C1
#print axioms OR.SequentialEquilibrium.mertens_N2_ne_C2
#print axioms OR.SequentialEquilibrium.mertens_actionsAt
#print axioms OR.SequentialEquilibrium.mertens_terminal_iff
#print axioms OR.SequentialEquilibrium.mertens_termSet
#print axioms OR.SequentialEquilibrium.mertens_liftPayoff
#print axioms OR.SequentialEquilibrium.mV1
#print axioms OR.SequentialEquilibrium.mV2
#print axioms OR.SequentialEquilibrium.mertens_behavPayoff
#print axioms OR.SequentialEquilibrium.mertens_noAbsentMindedness
#print axioms OR.SequentialEquilibrium.mertens_hasPerfectRecall
#print axioms OR.SequentialEquilibrium.mertens_updN1
#print axioms OR.SequentialEquilibrium.mertens_updN2
#print axioms OR.SequentialEquilibrium.mertens_updC1
#print axioms OR.SequentialEquilibrium.mertens_updC2
#print axioms OR.SequentialEquilibrium.agent_le_of_pos
#print axioms OR.SequentialEquilibrium.mertens_good_of_isTHPExt
#print axioms OR.SequentialEquilibrium.mertens_names_of_isTHPExt
#print axioms OR.SequentialEquilibrium.mertensSO
#print axioms OR.SequentialEquilibrium.mertensSOTrem
#print axioms OR.SequentialEquilibrium.mertens_SO_isTHPExt
#print axioms OR.SequentialEquilibrium.mName
#print axioms OR.SequentialEquilibrium.mChoice
#print axioms OR.SequentialEquilibrium.mertensU
#print axioms OR.SequentialEquilibrium.mertensSF
#print axioms OR.SequentialEquilibrium.mertensPure
#print axioms OR.SequentialEquilibrium.mertens_strategicForm
#print axioms OR.SequentialEquilibrium.mertens_dom_zero
#print axioms OR.SequentialEquilibrium.mertens_dom_one
#print axioms OR.SequentialEquilibrium.mertensSGSG
#print axioms OR.SequentialEquilibrium.mertens_isTHPE_iff
#print axioms OR.SequentialEquilibrium.exercise_253_1_a
