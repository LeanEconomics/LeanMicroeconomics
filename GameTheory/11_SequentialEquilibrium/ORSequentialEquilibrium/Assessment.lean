/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORImperfectInformation.Nash
import MWGDynamicGames.Sequential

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
