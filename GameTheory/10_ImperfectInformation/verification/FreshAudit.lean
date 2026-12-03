import ORPerfectInformation.Extensions
import ORPerfectInformation.FiniteBridge
import ORMixedCorrelatedEvolutionary.FiniteExamples
import MWGSimultaneousMoveGames.Existence
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Extensive games with imperfect information (O&R §11.1.1-11.1.2, pp. 199-203)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 11, §11.1. This module defines
extensive games with imperfect information in O&R's own form, extending the framework of
project 05 (`OR.PerfectInformation`: histories as lists in book order, `(h, a)` is
`h ++ [a]`, infinite histories as sequences, chance moves `ChanceGameForm`) by information
partitions.

## Definitions

* **Definition 200.1.** `ImperfectGameForm N A`: a game form with chance moves
  `⟨N, H, P, f_c⟩` (`base : ChanceGameForm N A`, `none` is chance) and the information
  partitions, given by the function `info` that sends a history `h` of player `i` to the
  member of `𝓘ᵢ` containing it. `MovesAt B i h` says that `h` is a nonterminal history with
  `P(h) = i`. The partition `𝓘ᵢ` itself is `infoSets i` and `definition_200_1` proves that it
  is a partition of `{h : P(h) = i}` on whose members `A(h)` is constant; conversely
  `ofPartition` builds the game form from any such family of partitions
  (`infoSets_ofPartition`), so the representation by `info` is faithful.
  `ImperfectGame N A` adds preference relations on lotteries over `Z` with an expected-payoff
  representation (`ImperfectGame.isPreference`, `ImperfectGame.ofPayoff`); `claim_11_1_a`
  (the game form is the tuple without preferences).
* **Definition 203.1.** `PureStrategy i`: an action of `A(Iᵢ)` (`actionsAt`) at each
  information set; `toHistStrategy` reads it as a strategy of the underlying game with
  perfect information (an action at each history), injective (`toHistStrategy_injective`)
  with range the strategies constant on information sets (`exists_toHistStrategy_eq`).
* **Claim 11.1.e.** `outcome s` (a lottery over `Z`, through project 05's
  `outcomeLottery`), `ImperfectGame.strategicForm` (Definition 94.1) and the reduced strategic
  form (Definition 95.1, through project 05's `reducedForm`).
* **Claim 11.1.c.** `ofChance B`: a game with perfect information and chance moves as the
  game with singleton information sets; its pure strategies are those of `B`
  (`ofChanceStrategyEquiv`) and outcomes coincide (`claim_11_1_c`).
* **Claim 11.1.b.** `fig214_1Form` (one player, actions `a = 0`, `b = 1` twice, the root and
  `(a)` in one information set) is a valid game form: Definition 200.1 permits an information
  set containing `h` and `(h, a)`.

## Departures

* Chance probabilities and lotteries over terminal histories are discrete (`PMF`): the book's
  "probability measures" on possibly uncountable sets come without a σ-algebra. All later
  results concern finite games, where this is no restriction.
-/

namespace OR.ImperfectInformation

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation Function

variable {N A : Type*}

/-- Player `i` moves after `h`: `h` is a nonterminal history and `P(h) = i`. -/
def MovesAt (B : ChanceGameForm N A) (i : N) (h : List A) : Prop :=
  B.form.IsNonterminal h ∧ B.form.player h = some i

theorem MovesAt.mem {B : ChanceGameForm N A} {i : N} {h : List A} (hm : MovesAt B i h) :
    h ∈ B.form.H :=
  hm.1.1

theorem MovesAt.unique {B : ChanceGameForm N A} {i j : N} {h : List A} (hi : MovesAt B i h)
    (hj : MovesAt B j h) : i = j :=
  Option.some_injective _ (hi.2.symm.trans hj.2)

theorem MovesAt.not_chance {B : ChanceGameForm N A} {i : N} {h : List A}
    (hm : MovesAt B i h) : ¬ B.IsChanceHistory h := fun hc => by
  have := hm.2.symm.trans hc.2
  exact Option.some_ne_none _ this

/-- **Definition 200.1** (O&R, pp. 200-201). An *extensive game form* `⟨N, H, P, f_c, (𝓘ᵢ)⟩`:
a game form with chance moves `⟨N, H, P, f_c⟩` (`base`; `P(h) = none` is chance, `f_c(·|h)` a
probability on `A(h)`) and the information partitions. `info h` is the member of player `i`'s
partition `𝓘ᵢ` that contains the history `h` of `i` (its values at other lists are
irrelevant): it contains `h`, it consists of histories of `i`, two histories in it have the
same information set, and `A(h) = A(h')` for `h'` in it. The partition `𝓘ᵢ` is `infoSets i`
(`definition_200_1`). -/
structure ImperfectGameForm (N A : Type*) where
  /-- The game form with chance moves `⟨N, H, P, f_c⟩`. -/
  base : ChanceGameForm N A
  /-- The information set of a history of a player. -/
  info : List A → Set (List A)
  /-- `h ∈ info h`. -/
  mem_info : ∀ i h, MovesAt base i h → h ∈ info h
  /-- The information set of a history of `i` consists of histories of `i`. -/
  info_movesAt : ∀ i h, MovesAt base i h → ∀ h' ∈ info h, MovesAt base i h'
  /-- The members of an information set share it. -/
  info_eq : ∀ i h, MovesAt base i h → ∀ h' ∈ info h, info h' = info h
  /-- `A(h) = A(h')` for `h, h'` in one information set. -/
  info_actions : ∀ i h, MovesAt base i h → ∀ h' ∈ info h, ∀ a,
    h ++ [a] ∈ base.form.H ↔ h' ++ [a] ∈ base.form.H

namespace ImperfectGameForm

variable (F : ImperfectGameForm N A)

/-- Player `i`'s information partition `𝓘ᵢ`. -/
def infoSets (i : N) : Set (Set (List A)) := {S | ∃ h, MovesAt F.base i h ∧ F.info h = S}

/-- The information sets of player `i`, as a type. -/
abbrev InfoSet (i : N) : Type _ := ↥(F.infoSets i)

/-- `A(Iᵢ)`: the actions available after every history of `Iᵢ` (O&R, p. 200). -/
def actionsAt (S : Set (List A)) : Set A := {a | ∀ h ∈ S, h ++ [a] ∈ F.base.form.H}

theorem info_mem_infoSets {i : N} {h : List A} (hm : MovesAt F.base i h) :
    F.info h ∈ F.infoSets i :=
  ⟨h, hm, rfl⟩

/-- The information set of `h`, as a member of `𝓘ᵢ`. -/
def infoOf {i : N} {h : List A} (hm : MovesAt F.base i h) : F.InfoSet i :=
  ⟨F.info h, F.info_mem_infoSets hm⟩

theorem info_symm {i : N} {h h' : List A} (hm : MovesAt F.base i h) (hh' : h' ∈ F.info h) :
    h ∈ F.info h' := by
  rw [F.info_eq i h hm _ hh']
  exact F.mem_info i h hm

/-- For an information set `info h`, `A(Iᵢ) = A(h)`. -/
theorem actionsAt_info {i : N} {h : List A} (hm : MovesAt F.base i h) :
    F.actionsAt (F.info h) = F.base.form.actionSet h := by
  ext a
  refine ⟨fun ha => ha h (F.mem_info i h hm), fun ha h' hh' => ?_⟩
  exact (F.info_actions i h hm h' hh' a).mp ha

/-- **Definition 200.1** (O&R, pp. 200-201). `𝓘ᵢ` is a partition of `{h ∈ H \ Z : P(h) = i}`
(its members are nonempty sets of histories of `i`, and each history of `i` lies in exactly
one of them), `A(h) = A(h')` whenever `h, h'` lie in one member, and `f_c(·|h)` is a
probability on `A(h)` at every history of chance. -/
theorem definition_200_1 (i : N) :
    (∀ S ∈ F.infoSets i, S.Nonempty ∧ ∀ h ∈ S, MovesAt F.base i h) ∧
    (∀ h, MovesAt F.base i h → ∃! S, S ∈ F.infoSets i ∧ h ∈ S) ∧
    (∀ S ∈ F.infoSets i, ∀ h ∈ S, ∀ h' ∈ S,
      F.base.form.actionSet h = F.base.form.actionSet h') ∧
    (∀ h (hc : F.base.IsChanceHistory h) a, F.base.chance h hc a ≠ 0 →
      a ∈ F.base.form.actionSet h) := by
  refine ⟨?_, fun h hm => ⟨F.info h, ⟨F.info_mem_infoSets hm, F.mem_info i h hm⟩, ?_⟩,
    ?_, fun h hc a ha => F.base.chance_mem h hc a ha⟩
  · rintro S ⟨h, hm, rfl⟩
    exact ⟨⟨h, F.mem_info i h hm⟩, F.info_movesAt i h hm⟩
  · rintro S ⟨⟨g, hg, rfl⟩, hh⟩
    exact (F.info_eq i g hg h hh).symm
  · rintro S ⟨g, hg, rfl⟩ h hh h' hh'
    ext a
    exact (F.info_actions i g hg h hh a).symm.trans (F.info_actions i g hg h' hh' a)

/-- Two histories of `i` lie in the same member of `𝓘ᵢ` iff they have the same information
set. -/
theorem sameInfoSet_iff {i : N} {h h' : List A} (hm : MovesAt F.base i h) :
    (∃ S ∈ F.infoSets i, h ∈ S ∧ h' ∈ S) ↔ h' ∈ F.info h := by
  constructor
  · rintro ⟨S, ⟨g, hg, rfl⟩, hh, hh'⟩
    rw [F.info_eq i g hg h hh]
    exact hh'
  · intro hh'
    exact ⟨F.info h, F.info_mem_infoSets hm, F.mem_info i h hm, hh'⟩

end ImperfectGameForm

/-! ### Building a game form from information partitions -/

open Classical in
/-- The information function of a family of partitions `P i` (the member of `P i` containing
`h`, for a history `h` of `i`; `{h}` elsewhere). -/
noncomputable def partitionInfo (B : ChanceGameForm N A) (P : N → Set (Set (List A)))
    (hP : ∀ i h, MovesAt B i h → ∃! S, S ∈ P i ∧ h ∈ S) (h : List A) : Set (List A) :=
  if hh : ∃ i, MovesAt B i h then (hP hh.choose h hh.choose_spec).exists.choose else {h}

theorem partitionInfo_spec (B : ChanceGameForm N A) (P : N → Set (Set (List A)))
    (hP : ∀ i h, MovesAt B i h → ∃! S, S ∈ P i ∧ h ∈ S) {i : N} {h : List A}
    (hm : MovesAt B i h) : partitionInfo B P hP h ∈ P i ∧ h ∈ partitionInfo B P hP h := by
  have hh : ∃ i, MovesAt B i h := ⟨i, hm⟩
  have key : ∀ (j : N) (hj : MovesAt B j h),
      (hP j h hj).exists.choose ∈ P i ∧ h ∈ (hP j h hj).exists.choose := by
    intro j hj
    obtain rfl := hj.unique hm
    exact (hP j h hj).exists.choose_spec
  unfold partitionInfo
  simp only [hh, ↓reduceDIte]
  exact key _ hh.choose_spec

theorem partitionInfo_eq (B : ChanceGameForm N A) (P : N → Set (Set (List A)))
    (hP : ∀ i h, MovesAt B i h → ∃! S, S ∈ P i ∧ h ∈ S) {i : N} {h : List A}
    (hm : MovesAt B i h) {S : Set (List A)} (hS : S ∈ P i) (hh : h ∈ S) :
    partitionInfo B P hP h = S :=
  (hP i h hm).unique (partitionInfo_spec B P hP hm) ⟨hS, hh⟩

/-- **Definition 200.1** (O&R, pp. 200-201), from the printed data: the game form with
information partitions `P i`, given that each `P i` is a partition of the histories of `i`
(nonempty members consisting of histories of `i`, each history of `i` in exactly one member)
on whose members `A(h)` is constant. -/
noncomputable def ofPartition (B : ChanceGameForm N A) (P : N → Set (Set (List A)))
    (hsub : ∀ i, ∀ S ∈ P i, ∀ h ∈ S, MovesAt B i h)
    (hP : ∀ i h, MovesAt B i h → ∃! S, S ∈ P i ∧ h ∈ S)
    (hA : ∀ i, ∀ S ∈ P i, ∀ h ∈ S, ∀ h' ∈ S, ∀ a, h ++ [a] ∈ B.form.H ↔ h' ++ [a] ∈ B.form.H) :
    ImperfectGameForm N A where
  base := B
  info := partitionInfo B P hP
  mem_info _ _ hm := (partitionInfo_spec B P hP hm).2
  info_movesAt i _ hm h' hh' := hsub i _ (partitionInfo_spec B P hP hm).1 h' hh'
  info_eq i h hm h' hh' := by
    have hm' := hsub i _ (partitionInfo_spec B P hP hm).1 h' hh'
    exact partitionInfo_eq B P hP hm' (partitionInfo_spec B P hP hm).1 hh'
  info_actions i h hm h' hh' a :=
    hA i _ (partitionInfo_spec B P hP hm).1 h (partitionInfo_spec B P hP hm).2 h' hh' a

/-- **Definition 200.1** (O&R, pp. 200-201). The information partitions of `ofPartition B P`
are the given partitions `P i` (every member being nonempty), so every family of information
partitions satisfying the printed conditions is represented by an `ImperfectGameForm`. -/
theorem infoSets_ofPartition (B : ChanceGameForm N A) (P : N → Set (Set (List A)))
    (hsub : ∀ i, ∀ S ∈ P i, ∀ h ∈ S, MovesAt B i h)
    (hP : ∀ i h, MovesAt B i h → ∃! S, S ∈ P i ∧ h ∈ S)
    (hA : ∀ i, ∀ S ∈ P i, ∀ h ∈ S, ∀ h' ∈ S, ∀ a, h ++ [a] ∈ B.form.H ↔ h' ++ [a] ∈ B.form.H)
    (hne : ∀ i, ∀ S ∈ P i, S.Nonempty) (i : N) :
    (ofPartition B P hsub hP hA).infoSets i = P i := by
  ext S
  constructor
  · rintro ⟨h, hm, rfl⟩
    exact (partitionInfo_spec B P hP hm).1
  · intro hS
    obtain ⟨h, hh⟩ := hne i S hS
    exact ⟨h, hsub i S hS h hh, partitionInfo_eq B P hP (hsub i S hS h hh) hS hh⟩

/-! ### Extensive games: preferences over lotteries on terminal histories -/

/-- **Definition 200.1** (O&R, pp. 200-201). An *extensive game* `⟨N, H, P, f_c, (𝓘ᵢ), (≿ᵢ)⟩`:
a game form and for each player a preference relation `≿ᵢ` on lotteries over the terminal
histories `Z` that can be represented as the expected value of a payoff function on `Z`. -/
structure ImperfectGame (N A : Type*) where
  /-- The game form `⟨N, H, P, f_c, (𝓘ᵢ)⟩`. -/
  form : ImperfectGameForm N A
  /-- Player `i`'s preference over lotteries on `Z`; `pref i p q` reads `p ≿ᵢ q`. -/
  pref : N → PMF form.base.form.Terminal → PMF form.base.form.Terminal → Prop
  /-- The preferences have an expected-payoff representation. -/
  exists_payoff : ∃ u : N → form.base.form.Terminal → ℝ,
    ∀ i p q, pref i p q ↔ lotteryExpect q (u i) ≤ lotteryExpect p (u i)

namespace ImperfectGame

/-- The game whose players rank lotteries over `Z` by the expected value of `u i`. -/
def ofPayoff (F : ImperfectGameForm N A) (u : N → F.base.form.Terminal → ℝ) :
    ImperfectGame N A where
  form := F
  pref i p q := lotteryExpect q (u i) ≤ lotteryExpect p (u i)
  exists_payoff := ⟨u, fun _ _ _ => Iff.rfl⟩

/-- Each `≿ᵢ` is a preference relation. -/
theorem isPreference (G : ImperfectGame N A) (i : N) : IsPreference (G.pref i) := by
  obtain ⟨u, hu⟩ := G.exists_payoff
  exact isPreference_of_represents (u := fun p => lotteryExpect p (u i)) (hu i)

/-- The underlying game with perfect information and chance moves (the information partitions
forgotten). -/
def toChanceGame (G : ImperfectGame N A) : ChanceGame N A where
  form := G.form.base
  pref := G.pref
  isPreference := G.isPreference

end ImperfectGame

/-- **Claim** (O&R, §11.1.2, p. 201). An *extensive game form* is the tuple
`⟨N, H, P, f_c, (𝓘ᵢ)⟩` of a game without the preferences: every game form is the form of a
game (for any payoff functions), and two games with the same form and the same preferences are
equal. -/
theorem claim_11_1_a (F : ImperfectGameForm N A) (u : N → F.base.form.Terminal → ℝ) :
    (ImperfectGame.ofPayoff F u).form = F ∧
      ∀ G G' : ImperfectGame N A, G.form = G'.form → HEq G.pref G'.pref → G = G' := by
  refine ⟨rfl, ?_⟩
  rintro ⟨F, p, hp⟩ ⟨F', p', hp'⟩ e e'
  simp only at e e'
  subst e
  cases e'
  rfl

/-! ### Definition 203.1: pure strategies -/

namespace ImperfectGameForm

variable (F : ImperfectGameForm N A)

/-- **Definition 203.1** (O&R, p. 203). A *pure strategy* of player `i`: a function assigning
an action in `A(Iᵢ)` to each information set `Iᵢ ∈ 𝓘ᵢ`. -/
abbrev PureStrategy (i : N) : Type _ := (S : F.InfoSet i) → {a : A // a ∈ F.actionsAt S.1}

/-- **Definition 203.1** (O&R, p. 203). A pure strategy prescribes an action of `A(h)` after
every history `h` of its player, the same at all histories of one information set. -/
theorem definition_203_1 {i : N} (s : F.PureStrategy i) {h : List A}
    (hm : MovesAt F.base i h) : (s (F.infoOf hm)).1 ∈ F.base.form.actionSet h :=
  (s (F.infoOf hm)).2 h (F.mem_info i h hm)

/-- A pure strategy read as a strategy of the underlying game with perfect information: the
action after the history `h` of `i` is the one prescribed at `info h`. -/
def toHistStrategy {i : N} (s : F.PureStrategy i) : F.base.Strategy i :=
  fun g => ⟨(s (F.infoOf g.2)).1, F.definition_203_1 s g.2⟩

theorem toHistStrategy_apply {i : N} (s : F.PureStrategy i) {h : List A}
    (hm : MovesAt F.base i h) : (F.toHistStrategy s ⟨h, hm⟩).1 = (s (F.infoOf hm)).1 :=
  rfl

/-- Pure strategies prescribe the same action at all histories of an information set. -/
theorem toHistStrategy_info {i : N} (s : F.PureStrategy i) {h h' : List A}
    (hm : MovesAt F.base i h) (hh' : h' ∈ F.info h) :
    (F.toHistStrategy s ⟨h', F.info_movesAt i h hm h' hh'⟩).1 =
      (F.toHistStrategy s ⟨h, hm⟩).1 := by
  have e : F.infoOf (F.info_movesAt i h hm h' hh') = F.infoOf hm :=
    Subtype.ext (F.info_eq i h hm h' hh')
  exact congrArg (fun S => (s S).1) e

/-- Distinct pure strategies give distinct strategies of the underlying game. -/
theorem toHistStrategy_injective (i : N) : Injective (F.toHistStrategy (i := i)) := by
  intro s t e
  funext S
  obtain ⟨S, h, hm, rfl⟩ := S
  have := congrArg (fun σ : F.base.Strategy i => (σ ⟨h, hm⟩).1) e
  exact Subtype.ext this

/-- A strategy of the underlying game comes from a pure strategy iff it prescribes the same
action at any two histories of one information set. -/
theorem exists_toHistStrategy_eq {i : N} (σ : F.base.Strategy i)
    (hσ : ∀ (h h' : List A) (hm : MovesAt F.base i h) (hh' : h' ∈ F.info h),
      (σ ⟨h', F.info_movesAt i h hm h' hh'⟩).1 = (σ ⟨h, hm⟩).1) :
    ∃ s : F.PureStrategy i, F.toHistStrategy s = σ := by
  refine ⟨fun S => ⟨(σ ⟨S.2.choose, S.2.choose_spec.1⟩).1, fun h hh => ?_⟩, ?_⟩
  · have hS := S.2.choose_spec
    have hh' : h ∈ F.info S.2.choose := by rw [hS.2]; exact hh
    rw [← hσ _ h hS.1 hh']
    exact (σ ⟨h, F.info_movesAt i _ hS.1 h hh'⟩).2
  · funext g
    apply Subtype.ext
    obtain ⟨h, hm⟩ := g
    change (σ ⟨(F.infoOf hm).2.choose, _⟩).1 = (σ ⟨h, hm⟩).1
    have hS := (F.infoOf hm).2.choose_spec
    have hh : h ∈ F.info (F.infoOf hm).2.choose := by
      rw [hS.2]
      exact F.mem_info i h hm
    exact (hσ _ h hS.1 hh).symm

/-- The profile of the underlying game induced by a profile of pure strategies. -/
def toHistProfile (s : Profile F.PureStrategy) : Profile F.base.Strategy :=
  fun i => F.toHistStrategy (s i)

/-- **Claim** (O&R, §11.1.2, p. 203). The *outcome* of a profile of pure strategies is a lottery
over the terminal histories (chance moves): the outcome lottery of the induced profile of the
underlying game (project 05's `outcomeLottery`). -/
noncomputable def outcome (s : Profile F.PureStrategy) : PMF F.base.form.Terminal :=
  F.base.outcomeLottery (F.toHistProfile s) [] F.base.form.nil_mem

end ImperfectGameForm

namespace ImperfectGame

variable (G : ImperfectGame N A)

/-- **Definition 94.1** (O&R, p. 94) for an extensive game with imperfect information: the
*strategic form*, with the pure strategies of Definition 203.1 and `s ≿'ᵢ s'` iff
`O(s) ≿ᵢ O(s')`. -/
def strategicForm : StrategicGame N G.form.PureStrategy where
  pref i s s' := G.pref i (G.form.outcome s) (G.form.outcome s')
  isPreference i := (claim_2_1_b G.form.outcome (G.isPreference i)).1

/-- **Claim** (O&R, §11.1.2, p. 203). The strategic form (Definition 94.1) and the reduced
strategic form (Definition 95.1) extend to games with imperfect information: in the strategic
form `s ≿'ᵢ s'` iff `O(s) ≿ᵢ O(s')` for the outcome LOTTERIES; a reduced strategic form exists
(representatives of the classes of equivalent strategies), and in it `a ≿''ᵢ b` iff
`O(a) ≿ᵢ O(b)`; a payoff representation `u` gives the expected payoffs `E_{O(s)} uᵢ` as a
representation of the strategic form. -/
theorem claim_11_1_e :
    (∀ i s s', G.strategicForm.pref i s s' ↔ G.pref i (G.form.outcome s) (G.form.outcome s')) ∧
    (∃ T, IsRepresentativeSet G.strategicForm T) ∧
    (∀ (T : ∀ i, Set (G.form.PureStrategy i)) i (a b : Profile fun i => ↥(T i)),
      (reducedForm G.strategicForm T).pref i a b ↔
        G.pref i (G.form.outcome fun j => (a j).1) (G.form.outcome fun j => (b j).1)) ∧
    (∀ u : N → G.form.base.form.Terminal → ℝ,
      (∀ i p q, G.pref i p q ↔ lotteryExpect q (u i) ≤ lotteryExpect p (u i)) →
      ∀ i, Represents (fun s => lotteryExpect (G.form.outcome s) (u i)) (G.strategicForm.pref i)) :=
  ⟨fun _ _ _ => Iff.rfl, exists_isRepresentativeSet _, fun _ _ _ _ => Iff.rfl,
    fun _ hu i _ _ => hu i _ _⟩

end ImperfectGame

/-! ### Claim 11.1.c: perfect information with chance moves as singleton information sets -/

/-- The game form with imperfect information in which every information set is a singleton:
the extensive game with perfect information and chance moves `B` (O&R, p. 202). -/
def ofChance (B : ChanceGameForm N A) : ImperfectGameForm N A where
  base := B
  info h := {h}
  mem_info _ _ _ := rfl
  info_movesAt _ _ hm h' hh' := by
    rw [Set.mem_singleton_iff.mp hh']
    exact hm
  info_eq _ _ _ h' hh' := by rw [Set.mem_singleton_iff.mp hh']
  info_actions _ _ _ h' hh' _ := by rw [Set.mem_singleton_iff.mp hh']

/-- The pure strategies of `ofChance B` are the strategies of `B`. -/
theorem toHistStrategy_ofChance_bijective (B : ChanceGameForm N A) (i : N) :
    Bijective ((ofChance B).toHistStrategy (i := i)) := by
  refine ⟨(ofChance B).toHistStrategy_injective i, fun σ => ?_⟩
  refine (ofChance B).exists_toHistStrategy_eq σ fun h h' hm hh' => ?_
  have e : h' = h := Set.mem_singleton_iff.mp hh'
  subst e
  rfl

/-- The pure strategies of `ofChance B` are the strategies of `B` (Definition 203.1 reduces to
Definition 92.1). -/
noncomputable def ofChanceStrategyEquiv (B : ChanceGameForm N A) (i : N) :
    (ofChance B).PureStrategy i ≃ B.Strategy i :=
  Equiv.ofBijective _ (toHistStrategy_ofChance_bijective B i)

/-- **Claim** (O&R, §11.1.2, pp. 201-202). The extensive game with perfect information and
chance moves `B` is identified with the game with imperfect information in which every
information set is a singleton: every member of every `𝓘ᵢ` of `ofChance B` is a singleton, its
pure strategies correspond bijectively to the strategies of `B` (`ofChanceStrategyEquiv`), and a
profile has the same outcome lottery in both. -/
theorem claim_11_1_c (B : ChanceGameForm N A) :
    (∀ i, ∀ S ∈ (ofChance B).infoSets i, ∃ h, S = {h}) ∧
    (∀ i, Bijective ((ofChance B).toHistStrategy (i := i))) ∧
    ∀ s : Profile (ofChance B).PureStrategy,
      (ofChance B).outcome s =
        B.outcomeLottery (fun i => ofChanceStrategyEquiv B i (s i)) [] B.form.nil_mem := by
  refine ⟨fun i S hS => ?_, toHistStrategy_ofChance_bijective B, fun s => rfl⟩
  obtain ⟨h, -, rfl⟩ := hS
  exact ⟨h, rfl⟩


/-! ### Finite game forms given by explicit lists -/

/-- When the histories of `B` are the members of the list `L` and its player function is `P`,
`i` moves after `h` iff `h` is in `L`, has an extension in `L`, and `P(h) = i` (a decidable
condition for concrete games). -/
theorem movesAt_iff_list {B : ChanceGameForm N A} {L : List (List A)} {P : List A → Option N}
    (hH : ∀ h, h ∈ B.form.H ↔ ∃ y ∈ L, h = y) (hP : ∀ h, B.form.player h = P h) {i : N}
    {h : List A} :
    MovesAt B i h ↔ (∃ y ∈ L, h = y) ∧ (∃ a, ∃ y ∈ L, h ++ [a] = y) ∧ P h = some i := by
  simp only [MovesAt, ExtensiveGameForm.IsNonterminal, hH, hP, and_assoc]

/-- The game form with information sets given by lists: `info h` is the set of members of the
list `I h`. The single hypothesis `hI` (decidable for concrete games) says that for every
history `h` of a player `i`, `h ∈ I h` and every `h' ∈ I h` is a history of `i` with
`I h' = I h` and `A(h') = A(h)`. -/
def ofLists (B : ChanceGameForm N A) (L : List (List A)) (P : List A → Option N)
    (hH : ∀ h, h ∈ B.form.H ↔ ∃ y ∈ L, h = y) (hP : ∀ h, B.form.player h = P h)
    (I : List A → List (List A))
    (hI : ∀ h ∈ L, ∀ i, P h = some i → (∃ a, ∃ y ∈ L, h ++ [a] = y) →
      h ∈ I h ∧ ∀ h' ∈ I h, ((∃ y ∈ L, h' = y) ∧ (∃ a, ∃ y ∈ L, h' ++ [a] = y) ∧
        P h' = some i) ∧ I h' = I h ∧
          ∀ a, ((∃ y ∈ L, h ++ [a] = y) ↔ (∃ y ∈ L, h' ++ [a] = y))) :
    ImperfectGameForm N A where
  base := B
  info h := {h' | h' ∈ I h}
  mem_info i h hm := by
    obtain ⟨⟨y, hy, rfl⟩, ha, hp⟩ := (movesAt_iff_list hH hP).mp hm
    exact (hI h hy i hp ha).1
  info_movesAt i h hm h' hh' := by
    obtain ⟨⟨y, hy, rfl⟩, ha, hp⟩ := (movesAt_iff_list hH hP).mp hm
    exact (movesAt_iff_list hH hP).mpr ((hI h hy i hp ha).2 h' hh').1
  info_eq i h hm h' hh' := by
    obtain ⟨⟨y, hy, rfl⟩, ha, hp⟩ := (movesAt_iff_list hH hP).mp hm
    simp only [((hI h hy i hp ha).2 h' hh').2.1]
  info_actions i h hm h' hh' a := by
    obtain ⟨⟨y, hy, rfl⟩, ha, hp⟩ := (movesAt_iff_list hH hP).mp hm
    rw [hH, hH]
    exact ((hI h hy i hp ha).2 h' hh').2.2 a

theorem mem_info_ofLists {B : ChanceGameForm N A} {L : List (List A)} {P : List A → Option N}
    {hH : ∀ h, h ∈ B.form.H ↔ ∃ y ∈ L, h = y} {hP : ∀ h, B.form.player h = P h}
    {I : List A → List (List A)} {hI} {h h' : List A} :
    h' ∈ (ofLists B L P hH hP I hI).info h ↔ h' ∈ I h :=
  Iff.rfl

/-- A chance-free game form with histories `L` and player function `P` (chance never moves:
`P` takes only values `some i`). -/
noncomputable abbrev ofListNoChance [Inhabited A] (L : List (List A)) (hnil : ∃ y ∈ L, [] = y)
    (hL : ∀ x ∈ L, ∀ p ∈ x.inits, ∃ y ∈ L, p = y) (P : List A → N) : ChanceGameForm N A where
  form := ExtensiveGameForm.ofList L hnil hL (fun h => some (P h))
  chance _ _ := PMF.pure default
  chance_mem _ hc _ _ := absurd hc.2 (Option.some_ne_none _)

/-! ### Figure 214.1 (= the left game of Figure 203.1): absent-mindedness is allowed -/

/-- The histories of Figure 214.1 (actions `a = 0`, `b = 1`): `a` or `b` (terminal), and after
`a` again `a` or `b`. -/
def fig214_1Hist : List (List (Fin 2)) := [[], [0], [1], [0, 0], [0, 1]]

/-- The histories and player function of Figure 214.1 (one player). -/
noncomputable abbrev fig214_1Base : ChanceGameForm Unit (Fin 2) :=
  ofListNoChance fig214_1Hist (by decide) (by decide) fun _ => ()

/-- The information sets of Figure 214.1: the root and `(a)` in one information set. -/
def fig214_1Info : List (Fin 2) → List (List (Fin 2))
  | [] => [[], [0]]
  | [0] => [[], [0]]
  | _ => []

/-- **Figure 214.1** (O&R, p. 214), also the left game of **Figure 203.1** (p. 203): the
one-player game form in which the player chooses `a` or `b` twice, not knowing whether she has
already chosen; the empty history and `(a)` form one information set. -/
noncomputable abbrev fig214_1Form : ImperfectGameForm Unit (Fin 2) :=
  ofLists fig214_1Base fig214_1Hist (fun _ => some ()) (fun _ => Iff.rfl) (fun _ => rfl)
    fig214_1Info (by decide)

theorem fig214_1_movesAt_iff {h : List (Fin 2)} :
    MovesAt fig214_1Form.base () h ↔ h = [] ∨ h = [0] := by
  rw [movesAt_iff_list (L := fig214_1Hist) (P := fun _ => some ()) (fun _ => Iff.rfl)
    (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, -⟩
    revert h
    decide
  · rintro (rfl | rfl) <;> decide

theorem fig214_1_H_finite : fig214_1Form.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite fig214_1Hist (by decide) (by decide) _)

/-- **Claim** (O&R, §11.1.2, p. 201). Definition 200.1 does not rule out an information set
containing a history `h` and a history `(h, a¹, …, aᴷ)`: in the game form of Figure 214.1 the
information set of the empty history contains `(a)`. -/
theorem claim_11_1_b :
    ∃ (h t : List (Fin 2)), t ≠ [] ∧ MovesAt fig214_1Form.base () h ∧
      h ++ t ∈ fig214_1Form.info h :=
  ⟨[], [0], by decide, fig214_1_movesAt_iff.mpr (Or.inl rfl), mem_info_ofLists.mpr (by decide)⟩

/-! ### Example 202.1 -/

/-- The histories of Figure 202.1 (`L = 0`, `R = 1`, `A = 2`, `B = 3`, `ℓ = 4`, `r = 5`). -/
def fig202_1Hist : List (List (Fin 6)) :=
  [[], [0], [1], [0, 2], [0, 3], [0, 2, 4], [0, 2, 5], [0, 3, 4], [0, 3, 5]]

/-- The player function of Figure 202.1: player 2 (`1`) moves after `L`, player 1 (`0`)
elsewhere. -/
def fig202_1Player : List (Fin 6) → Fin 2
  | [0] => 1
  | _ => 0

/-- The histories and player function of Figure 202.1 (no chance moves). -/
noncomputable abbrev fig202_1Base : ChanceGameForm (Fin 2) (Fin 6) :=
  ofListNoChance fig202_1Hist (by decide) (by decide) fig202_1Player

/-- The information sets of Figure 202.1: `{∅}`, `{L}` and `{(L, A), (L, B)}`. -/
def fig202_1Info : List (Fin 6) → List (List (Fin 6))
  | [] => [[]]
  | [0] => [[0]]
  | [0, 2] => [[0, 2], [0, 3]]
  | [0, 3] => [[0, 2], [0, 3]]
  | _ => []

/-- The game form of Figure 202.1. -/
noncomputable abbrev fig202_1Form : ImperfectGameForm (Fin 2) (Fin 6) :=
  ofLists fig202_1Base fig202_1Hist (fun h => some (fig202_1Player h)) (fun _ => Iff.rfl)
    (fun _ => rfl) fig202_1Info (by decide)

/-- The payoffs of Figure 202.1: `(2, 1)` after `R`, `(0, 0)` after `(L, A, ℓ)` and
`(L, B, r)`, `(1, 2)` after `(L, A, r)` and `(L, B, ℓ)`. -/
def fig202_1Payoff (i : Fin 2) (z : fig202_1Form.base.form.Terminal) : ℝ :=
  match z.1 with
  | Sum.inl [1] => if i = 0 then 2 else 1
  | Sum.inl [0, 2, 5] => if i = 0 then 1 else 2
  | Sum.inl [0, 3, 4] => if i = 0 then 1 else 2
  | _ => 0

/-- **Example 202.1** (O&R, p. 202): the game of Figure 202.1. -/
noncomputable def fig202_1Game : ImperfectGame (Fin 2) (Fin 6) :=
  ImperfectGame.ofPayoff fig202_1Form fig202_1Payoff

theorem fig202_1_movesAt_iff {i : Fin 2} {h : List (Fin 6)} :
    MovesAt fig202_1Form.base i h ↔
      (h = [] ∧ i = 0) ∨ (h = [0] ∧ i = 1) ∨ (h = [0, 2] ∧ i = 0) ∨ (h = [0, 3] ∧ i = 0) := by
  rw [movesAt_iff_list (L := fig202_1Hist) (P := fun h => some (fig202_1Player h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

theorem fig202_1_H_finite : fig202_1Form.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite fig202_1Hist (by decide) (by decide) _)

/-- **Example 202.1** (O&R, p. 202). In the game of Figure 202.1, `P(∅) = P(L, A) = P(L, B) = 1`
and `P(L) = 2` (players `0` and `1` here), `𝓘₁ = {{∅}, {(L, A), (L, B)}}` and `𝓘₂ = {{L}}`. -/
theorem example_202_1 :
    (∀ h, MovesAt fig202_1Form.base 0 h ↔ h = [] ∨ h = [0, 2] ∨ h = [0, 3]) ∧
    (∀ h, MovesAt fig202_1Form.base 1 h ↔ h = [0]) ∧
    fig202_1Form.infoSets 0 = {{[]}, {[0, 2], [0, 3]}} ∧
    fig202_1Form.infoSets 1 = {{[0]}} := by
  have i0 : ∀ h, MovesAt fig202_1Form.base 0 h ↔ h = [] ∨ h = [0, 2] ∨ h = [0, 3] := by
    intro h
    rw [fig202_1_movesAt_iff]
    simp
  have i1 : ∀ h, MovesAt fig202_1Form.base 1 h ↔ h = [0] := by
    intro h
    rw [fig202_1_movesAt_iff]
    simp
  have e0 : fig202_1Form.info [] = {[]} := by
    ext x
    simp [mem_info_ofLists, fig202_1Info]
  have e1 : fig202_1Form.info [0] = {[0]} := by
    ext x
    simp [mem_info_ofLists, fig202_1Info]
  have e2 : fig202_1Form.info [0, 2] = {[0, 2], [0, 3]} := by
    ext x
    simp [mem_info_ofLists, fig202_1Info]
  have e3 : fig202_1Form.info [0, 3] = {[0, 2], [0, 3]} := by
    ext x
    simp [mem_info_ofLists, fig202_1Info]
  refine ⟨i0, i1, ?_, ?_⟩
  · ext S
    constructor
    · rintro ⟨h, hm, rfl⟩
      rcases (i0 h).mp hm with rfl | rfl | rfl
      · exact Or.inl e0
      · exact Or.inr e2
      · exact Or.inr e3
    · rintro (rfl | rfl)
      · exact ⟨[], (i0 _).mpr (Or.inl rfl), e0⟩
      · exact ⟨[0, 2], (i0 _).mpr (Or.inr (Or.inl rfl)), e2⟩
  · ext S
    constructor
    · rintro ⟨h, hm, rfl⟩
      rw [(i1 h).mp hm]
      exact e1
    · rintro rfl
      exact ⟨[0], (i1 _).mpr rfl, e1⟩


/-! ### The middle and right games of Figure 203.1 -/

/-- The histories of the middle game of Figure 203.1 (chance chooses `0` or `1`; the player,
informed, chooses `0` or `1`, and the game continues after `(0, 1)` and `(1, 0)`, where she
chooses again). -/
def fig203_1MidHist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1]]

/-- The player function of the middle game of Figure 203.1: chance at the root. -/
def fig203_1MidPlayer : List (Fin 2) → Option Unit
  | [] => none
  | _ => some ()

/-- The middle game of Figure 203.1 as a game form with chance moves (chance's two moves are
equally likely; the figure gives no probabilities and none matter). -/
noncomputable abbrev fig203_1MidBase : ChanceGameForm Unit (Fin 2) where
  form := ExtensiveGameForm.ofList fig203_1MidHist (by decide) (by decide) fig203_1MidPlayer
  chance _ _ := PMF.uniformOfFintype (Fin 2)
  chance_mem h hc a ha := by
    clear ha
    obtain ⟨⟨⟨y, hy, rfl⟩, -⟩, hp⟩ := hc
    have key : ∀ a, ∀ h ∈ fig203_1MidHist, fig203_1MidPlayer h = none →
        h ++ [a] ∈ fig203_1MidHist := by decide
    exact ExtensiveGameForm.mem_ofList.mpr (key a h hy hp)

/-- The information sets of the middle game of Figure 203.1: after each move of chance a
singleton, then `{(0, 1), (1, 0)}`. -/
def fig203_1MidInfo : List (Fin 2) → List (List (Fin 2))
  | [0] => [[0]]
  | [1] => [[1]]
  | [0, 1] => [[0, 1], [1, 0]]
  | [1, 0] => [[0, 1], [1, 0]]
  | _ => []

/-- **Figure 203.1, middle** (O&R, p. 203): the player forgets the move of chance. -/
noncomputable abbrev fig203_1MidForm : ImperfectGameForm Unit (Fin 2) :=
  ofLists fig203_1MidBase fig203_1MidHist fig203_1MidPlayer (fun _ => Iff.rfl) (fun _ => rfl)
    fig203_1MidInfo (by decide)

theorem fig203_1Mid_movesAt_iff {h : List (Fin 2)} :
    MovesAt fig203_1MidForm.base () h ↔ h = [0] ∨ h = [1] ∨ h = [0, 1] ∨ h = [1, 0] := by
  rw [movesAt_iff_list (L := fig203_1MidHist) (P := fig203_1MidPlayer) (fun _ => Iff.rfl)
    (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    decide
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- The histories of the right game of Figure 203.1: the player chooses `0` or `1`, then again
`0` or `1` without knowing her first choice. -/
def fig203_1RightHist : List (List (Fin 2)) := [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1]]

/-- The information sets of the right game of Figure 203.1: `{∅}` and `{(0), (1)}`. -/
def fig203_1RightInfo : List (Fin 2) → List (List (Fin 2))
  | [] => [[]]
  | [0] => [[0], [1]]
  | [1] => [[0], [1]]
  | _ => []

/-- The histories and player function of the right game of Figure 203.1. -/
noncomputable abbrev fig203_1RightBase : ChanceGameForm Unit (Fin 2) :=
  ofListNoChance fig203_1RightHist (by decide) (by decide) fun _ => ()

/-- **Figure 203.1, right** (O&R, p. 203): the player forgets her own first action. -/
noncomputable abbrev fig203_1RightForm : ImperfectGameForm Unit (Fin 2) :=
  ofLists fig203_1RightBase fig203_1RightHist (fun _ => some ()) (fun _ => Iff.rfl)
    (fun _ => rfl) fig203_1RightInfo (by decide)

theorem fig203_1Right_movesAt_iff {h : List (Fin 2)} :
    MovesAt fig203_1RightForm.base () h ↔ h = [] ∨ h = [0] ∨ h = [1] := by
  rw [movesAt_iff_list (L := fig203_1RightHist) (P := fun _ => some ()) (fun _ => Iff.rfl)
    (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, -⟩
    revert h
    decide
  · rintro (rfl | rfl | rfl) <;> decide

end OR.ImperfectInformation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Perfect and imperfect recall; the bridge to MWG's extensive forms (O&R §11.1.3, pp. 203-204)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 11, §11.1.3.

## Experience records and perfect recall

* **Exercise 203.2.** `experience i h`, the record `Xᵢ(h)` of player `i`'s experience along `h`:
  the information sets of `i` met along `h` (including that of `h` itself) and the actions `i`
  took at them, in order, as a list of `Sum.inl Iᵢ` and `Sum.inr a`. It is built from
  `past i h`, the list of pairs `(Iᵢ, a)` for the moves of `i` strictly before the end of `h`.
  `exercise_203_2` gives the defining recursion `Xᵢ(∅)`, `Xᵢ(h, a)`; `mem_past_iff`,
  `past_append_prefix` and `past_last` describe `past`.
* **Definition 203.3.** `HasPerfectRecall` (`definition_203_3` in the printed form "for any
  `h, h'` in one information set of `i`, `Xᵢ(h) = Xᵢ(h')`").
* **Characterisation.** `hasPerfectRecall_iff`: perfect recall holds iff no information set
  contains a history and a proper continuation of it (`NoAbsentMindedness`) and, for every
  player `i`, whenever `h, h'` lie in one information set of `i` and `i` took action `a` at a
  history `p` before `h`, `i` took `a` at some history in the information set of `p` before
  `h'` (`RecallFor i`). The direction `⇐` needs both conditions; it is proved by induction on
  the length of `h`, the information sets of `i` necessarily occurring in the same order along
  `h` and `h'`.
* **Claim 11.4.f.** `claim_11_4_f`: with perfect recall no information set contains `h` and
  `(h, h')` with `h' ≠ ∅`.

## The bridge to MWG (finite games)

For a finite game form (`hfin : H` finite), with a finite type of actions and the empty history
nonterminal, `F.toMWG hfin h0 u` is the MWG extensive form (MWG §7.C,
`MWG.NoncooperativeGames.ExtensiveForm`) with nodes the reversed histories, information sets the
cells `cell h` (the information set of a history of a player, `{h}` at a history of chance),
labelled by a representative history (`BridgeLabel`), chance's probabilities `f_c` as nature's,
and payoffs `u`. Lemmas: `mem_toMWG_nodes`, `toMWG_isDecision_iff`, `toMWG_isTerminal_iff`,
`toMWG_info_eq_iff`, `toMWG_player_info`, `mem_toMWG_avail`, `toMWG_natureProb`,
`toMWG_payoff_reverse`.

* Pure strategies: `toMWGInfoSet i : F.InfoSet i ≃ (F.toMWG hfin h0 u).InfoSetOf i` and
  `toMWGStrategy i : F.PureStrategy i ≃ (F.toMWG hfin h0 u).PureStrategy i`, which prescribes the
  same action at every history (`toMWGStrategy_info`).
* Perfect recall: `toMWG_noAbsentMindedness_iff`, `toMWG_recallFor_iff` and
  `hasPerfectRecall_iff_toMWG`: O&R perfect recall (Definition 203.3) ⟺ MWG `PerfectRecall`,
  with no extra condition (MWG's condition (ii) compares the SETS of earlier moves; together
  with condition (i) it forces the same order, `past_eq_of_recall`).
* Kuhn's theorem through the bridge: `toMWG_kuhn` (MWG `kuhn_theorem`, not re-proved), for use
  by Proposition 214.1.

## Examples

`claim_11_1_f` (`X₁((L, A)) = ({∅}, L, {(L, A), (L, B)})` in Figure 202.1; the book prints `∅`
for `{∅}`), `claim_11_1_g` (Figure 202.1 has perfect recall), `claim_11_1_h`, `claim_11_1_i`,
`claim_11_1_j` (the three game forms of Figure 203.1 do not).
-/

namespace OR.ImperfectInformation

open OR.StrategicGames OR.PerfectInformation Function

variable {N A : Type*}

/-- `flatMap` of a pair list into alternating entries is injective. -/
theorem flatMap_pair_injective {α β : Type*} :
    Injective fun l : List (α × β) => l.flatMap fun p => [Sum.inl p.1, Sum.inr p.2] := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ e
    cases l₂ with
    | nil => rfl
    | cons q l₂ => simp at e
  | cons p l₁ ih =>
    intro l₂ e
    cases l₂ with
    | nil => simp at e
    | cons q l₂ =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq,
        Sum.inl.injEq, Sum.inr.injEq] at e
      obtain ⟨e1, e2, e3⟩ := e
      rw [Prod.ext e1 e2, ih e3]

namespace ImperfectGameForm

variable (F : ImperfectGameForm N A)

open Classical in
/-- The moves of player `i` along a history, read from its REVERSE (latest action first): the
pairs `(Iᵢ, a)` of an information set of `i` met and the action `i` took there. -/
noncomputable def pastRev (i : N) : List A → List (Set (List A) × A)
  | [] => []
  | a :: x => pastRev i x ++ if MovesAt F.base i x.reverse then [(F.info x.reverse, a)] else []

/-- The moves of player `i` strictly before the end of the history `h`, in order: the pairs
`(Iᵢ, a)` with `(p, a)` an initial segment of `h`, `P(p) = i` and `Iᵢ` the information set of
`p`. -/
noncomputable def past (i : N) (h : List A) : List (Set (List A) × A) := F.pastRev i h.reverse

open Classical in
/-- **Exercise 203.2** (O&R, p. 203). The *experience record* `Xᵢ(h)`: the sequence of the
information sets of player `i` met along `h` and the actions `i` took at them, in the order of
occurrence (`Sum.inl Iᵢ` for an information set, `Sum.inr a` for an action); the information
set of `h` itself is included when `i` moves after `h`. -/
noncomputable def experience (i : N) (h : List A) : List (Set (List A) ⊕ A) :=
  ((F.past i h).flatMap fun p => [Sum.inl p.1, Sum.inr p.2]) ++
    if MovesAt F.base i h then [Sum.inl (F.info h)] else []

@[simp] theorem past_nil (i : N) : F.past i [] = [] := rfl

open Classical in
theorem past_append_singleton (i : N) (h : List A) (a : A) :
    F.past i (h ++ [a]) =
      F.past i h ++ if MovesAt F.base i h then [(F.info h, a)] else [] := by
  simp [past, pastRev]

theorem past_append_singleton_of_movesAt {i : N} {h : List A} (hm : MovesAt F.base i h)
    (a : A) : F.past i (h ++ [a]) = F.past i h ++ [(F.info h, a)] := by
  classical
  simp [F.past_append_singleton, hm]

theorem past_append_singleton_of_not {i : N} {h : List A} (hm : ¬ MovesAt F.base i h)
    (a : A) : F.past i (h ++ [a]) = F.past i h := by
  classical
  simp [F.past_append_singleton, hm]

open Classical in
/-- **Exercise 203.2** (O&R, p. 203). The experience record is given by the recursion
`Xᵢ(∅) = (Iᵢ(∅))` if `i` moves at the start (`()` otherwise) and
`Xᵢ(h, a) = (Xᵢ(h), a, Iᵢ(h, a))`, where the action `a` is recorded only if `i` moved after `h`
and the information set `Iᵢ(h, a)` only if `i` moves after `(h, a)`. -/
theorem exercise_203_2 (i : N) (h : List A) (a : A) :
    F.experience i [] = (if MovesAt F.base i [] then [Sum.inl (F.info [])] else []) ∧
    F.experience i (h ++ [a]) =
      F.experience i h ++ (if MovesAt F.base i h then [Sum.inr a] else []) ++
        (if MovesAt F.base i (h ++ [a]) then [Sum.inl (F.info (h ++ [a]))] else []) := by
  refine ⟨by simp [experience], ?_⟩
  unfold experience
  rw [F.past_append_singleton]
  by_cases hm : MovesAt F.base i h <;> simp [hm]

/-- `(Iᵢ, a)` is recorded in `past i h` iff `i` took `a` at some `p` with `(p, a)` an initial
segment of `h` and `Iᵢ` the information set of `p`. -/
theorem mem_past_iff {i : N} {h : List A} {S : Set (List A)} {a : A} :
    (S, a) ∈ F.past i h ↔ ∃ p, p ++ [a] <+: h ∧ MovesAt F.base i p ∧ F.info p = S := by
  induction h using List.reverseRecOn with
  | nil =>
    simp only [past_nil, List.not_mem_nil, false_iff]
    rintro ⟨p, hp, -⟩
    have := hp.length_le
    simp at this
  | append_singleton h b ih =>
    by_cases hm : MovesAt F.base i h
    · rw [F.past_append_singleton_of_movesAt hm, List.mem_append, ih, List.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro (⟨p, hp, hpm, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨p, hp.trans (List.prefix_append h [b]), hpm, rfl⟩
        · exact ⟨h, List.prefix_refl _, hm, rfl⟩
      · rintro ⟨p, hp, hpm, rfl⟩
        rcases List.prefix_concat_iff.mp hp with e | e
        · obtain ⟨rfl, e2⟩ := List.append_inj' e rfl
          cases e2
          exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨p, e, hpm, rfl⟩
    · rw [F.past_append_singleton_of_not hm, ih]
      constructor
      · rintro ⟨p, hp, hpm, rfl⟩
        exact ⟨p, hp.trans (List.prefix_append h [b]), hpm, rfl⟩
      · rintro ⟨p, hp, hpm, rfl⟩
        rcases List.prefix_concat_iff.mp hp with e | e
        · obtain ⟨rfl, -⟩ := List.append_inj' e rfl
          exact absurd hpm hm
        · exact ⟨p, e, hpm, rfl⟩

/-- The record of `i`'s moves grows along a history. -/
theorem past_prefix (i : N) {p h : List A} (hp : p <+: h) : F.past i p <+: F.past i h := by
  obtain ⟨t, rfl⟩ := hp
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t b ih =>
    rw [← List.append_assoc, F.past_append_singleton]
    exact ih.trans (List.prefix_append _ _)

/-- If `i` took `a` after `p` along `h`, the record of `h` extends that of `(p, a)`. -/
theorem past_append_prefix {i : N} {p h : List A} {a : A} (hpa : p ++ [a] <+: h)
    (hm : MovesAt F.base i p) : F.past i p ++ [(F.info p, a)] <+: F.past i h := by
  rw [← F.past_append_singleton_of_movesAt hm]
  exact F.past_prefix i hpa

/-- The last move of `i` along `h`: either `i` never moved before the end of `h`, or there is
a last history `p` of `i` with `(p, a)` an initial segment of `h`, and then
`past i h = (past i p, (Iᵢ(p), a))`. -/
theorem past_last (i : N) (h : List A) :
    F.past i h = [] ∨ ∃ p a, p ++ [a] <+: h ∧ MovesAt F.base i p ∧
      F.past i h = F.past i p ++ [(F.info p, a)] ∧
      ∀ q b, q ++ [b] <+: h → MovesAt F.base i q → q <+: p := by
  induction h using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton h b ih =>
    by_cases hm : MovesAt F.base i h
    · refine Or.inr ⟨h, b, List.prefix_refl _, hm, F.past_append_singleton_of_movesAt hm b,
        fun q c hq _ => ?_⟩
      rcases List.prefix_concat_iff.mp hq with e | e
      · obtain ⟨rfl, -⟩ := List.append_inj' e rfl
        exact List.prefix_refl _
      · exact (List.prefix_append q [c]).trans e
    · rw [F.past_append_singleton_of_not hm]
      rcases ih with e | ⟨p, a, hpa, hp, e, hlast⟩
      · exact Or.inl e
      · refine Or.inr ⟨p, a, hpa.trans (List.prefix_append h [b]), hp, e, fun q c hq hqm => ?_⟩
        rcases List.prefix_concat_iff.mp hq with e' | e'
        · obtain ⟨rfl, -⟩ := List.append_inj' e' rfl
          exact absurd hqm hm
        · exact hlast q c e' hqm

/-- **Definition 203.3** (O&R, p. 203). The game form has *perfect recall* if for each player
`i`, `Xᵢ(h) = Xᵢ(h')` whenever `h` and `h'` are in the same information set of `i`. -/
def HasPerfectRecall : Prop :=
  ∀ i h h', MovesAt F.base i h → h' ∈ F.info h → F.experience i h = F.experience i h'

/-- **Definition 203.3** (O&R, p. 203), as printed: for every player `i`, every member `Iᵢ` of
`𝓘ᵢ` and all `h, h' ∈ Iᵢ`, `Xᵢ(h) = Xᵢ(h')`. -/
theorem definition_203_3 :
    F.HasPerfectRecall ↔
      ∀ i, ∀ S ∈ F.infoSets i, ∀ h ∈ S, ∀ h' ∈ S, F.experience i h = F.experience i h' := by
  constructor
  · rintro hPR i S ⟨g, hg, rfl⟩ h hh h' hh'
    have hm := F.info_movesAt i g hg h hh
    exact hPR i h h' hm (by rw [F.info_eq i g hg h hh]; exact hh')
  · intro hPR i h h' hm hh'
    exact hPR i _ (F.info_mem_infoSets hm) h (F.mem_info i h hm) h' hh'

/-- For `h, h'` in one information set of `i`, the experience records agree iff the records of
`i`'s earlier moves agree. -/
theorem experience_eq_iff_past {i : N} {h h' : List A} (hm : MovesAt F.base i h)
    (hh' : h' ∈ F.info h) :
    F.experience i h = F.experience i h' ↔ F.past i h = F.past i h' := by
  classical
  have hm' := F.info_movesAt i h hm h' hh'
  have he := F.info_eq i h hm h' hh'
  unfold experience
  simp only [hm, hm', ↓reduceIte, he, List.append_cancel_right_eq]
  exact flatMap_pair_injective.eq_iff

/-- No information set contains a history and a proper continuation of it (O&R, p. 214: "no
information set contains both some history `h` and a history of the form `(h, h')` for some
`h' ≠ ∅`"; MWG's perfect recall condition (i)). -/
def NoAbsentMindedness : Prop :=
  ∀ i h, MovesAt F.base i h → ∀ h' ∈ F.info h, h <+: h' → h = h'

/-- Player `i` remembers his information sets and actions (as sets, MWG's perfect recall
condition (ii)): if `h, h'` lie in one information set of `i` and `i` took the action `a` at a
history `p` along `h`, then `i` took `a` at some history `p'` along `h'` in the information set
of `p`. -/
def RecallFor (i : N) : Prop :=
  ∀ h, MovesAt F.base i h → ∀ h' ∈ F.info h, ∀ p a, p ++ [a] <+: h → MovesAt F.base i p →
    ∃ p', p' ++ [a] <+: h' ∧ p' ∈ F.info p

/-- A strict initial segment `h` of `h'` is followed along `h'` by some action. -/
theorem exists_append_prefix {h h' : List A} (hp : h <+: h') (hne : h ≠ h') :
    ∃ b, h ++ [b] <+: h' := by
  obtain ⟨t, rfl⟩ := hp
  cases t with
  | nil => exact absurd (List.append_nil h).symm hne
  | cons b t => exact ⟨b, t, by simp⟩

/-- Perfect recall excludes absent-mindedness. -/
theorem HasPerfectRecall.noAbsentMindedness (hPR : F.HasPerfectRecall) :
    F.NoAbsentMindedness := by
  intro i h hm h' hh' hp
  by_contra hne
  obtain ⟨b, hb⟩ := exists_append_prefix hp hne
  have e := (F.experience_eq_iff_past hm hh').mp (hPR i h h' hm hh')
  have := (F.past_append_prefix hb hm).length_le
  rw [← e, List.length_append] at this
  simp at this

/-- Perfect recall gives MWG's condition (ii) for every player. -/
theorem HasPerfectRecall.recallFor (hPR : F.HasPerfectRecall) (i : N) : F.RecallFor i := by
  intro h hm h' hh' p a hpa hp
  have e := (F.experience_eq_iff_past hm hh').mp (hPR i h h' hm hh')
  have hmem : (F.info p, a) ∈ F.past i h' := by
    rw [← e]
    exact F.mem_past_iff.mpr ⟨p, hpa, hp, rfl⟩
  obtain ⟨p', hp', hpm', he⟩ := F.mem_past_iff.mp hmem
  refine ⟨p', hp', ?_⟩
  rw [← he]
  exact F.mem_info i p' hpm'

/-- Under no absent-mindedness and `RecallFor i`, histories in one information set of `i` have
the same record of `i`'s earlier moves (induction on the length of `h`). -/
theorem past_eq_of_recall (hNA : F.NoAbsentMindedness) {i : N} (hR : F.RecallFor i) :
    ∀ n, ∀ h h', h.length < n → MovesAt F.base i h → h' ∈ F.info h →
      F.past i h = F.past i h' := by
  -- if `i` never moved before `g`, he never moved before any `g'` in the information set of `g`
  have nil_of : ∀ g g', MovesAt F.base i g → g' ∈ F.info g → F.past i g = [] →
      F.past i g' = [] := by
    intro g g' hg hg' h0
    rcases F.past_last i g' with e | ⟨p', a', hpa', hp', -, -⟩
    · exact e
    · exfalso
      have hg'm := F.info_movesAt i g hg g' hg'
      obtain ⟨q, hq, hqi⟩ := hR g' hg'm g (F.info_symm hg hg') p' a' hpa' hp'
      have hqm := F.info_movesAt i p' hp' q hqi
      have hmem : (F.info q, a') ∈ F.past i g := F.mem_past_iff.mpr ⟨q, hq, hqm, rfl⟩
      rw [h0] at hmem
      simp at hmem
  intro n
  induction n with
  | zero => intro h _ hl; simp at hl
  | succ n ih =>
    intro h h' hl hm hh'
    have hm' := F.info_movesAt i h hm h' hh'
    have hh := F.info_symm hm hh'
    rcases F.past_last i h with e | ⟨p, a, hpa, hp, e, hlast⟩
    · rw [e, nil_of h h' hm hh' e]
    obtain ⟨q, hq, hqi⟩ := hR h hm h' hh' p a hpa hp
    have hqm := F.info_movesAt i p hp q hqi
    rcases F.past_last i h' with e' | ⟨p', a', hpa', hp', e', hlast'⟩
    · have := nil_of h' h hm' hh e'
      rw [e] at this
      simp at this
    have hqp' : q <+: p' := hlast' q a hq hqm
    have hpq : p' = q := by
      by_contra hne
      have hlt : q.length < p'.length := by
        rcases Nat.lt_or_ge q.length p'.length with hl | hl
        · exact hl
        · exact absurd (hqp'.eq_of_length (le_antisymm hqp'.length_le hl)).symm hne
      obtain ⟨r, hr, hri⟩ := hR h' hm' h hh p' a' hpa' hp'
      have hrm := F.info_movesAt i p' hp' r hri
      have hrp : r <+: p := hlast r a' hr hrm
      by_cases hre : r = p
      · subst hre
        have hq' : q ∈ F.info p' := by
          rw [← F.info_eq i p' hp' r hri]
          exact hqi
        have hp'q : p' ∈ F.info q := by
          rw [F.info_eq i p' hp' q hq']
          exact F.mem_info i p' hp'
        exact hne (hNA i q hqm p' hp'q hqp').symm
      · have hqa : q ++ [a] <+: p' :=
          List.prefix_of_prefix_length_le hq ((List.prefix_append p' [a']).trans hpa')
            (by simpa using hlt)
        obtain ⟨w, hw, hwi⟩ := hR p' hp' r hri q a hqa hqm
        have hwm := F.info_movesAt i q hqm w hwi
        have hpw : p ∈ F.info w := by
          rw [F.info_eq i q hqm w hwi, F.info_eq i p hp q hqi]
          exact F.mem_info i p hp
        have hwr : w <+: r := (List.prefix_append w [a]).trans hw
        have hwl : w.length < r.length := by
          have := hw.length_le
          simp at this
          omega
        have hrl : r.length < p.length := by
          rcases Nat.lt_or_ge r.length p.length with hl | hl
          · exact hl
          · exact absurd (hrp.eq_of_length (le_antisymm hrp.length_le hl)) hre
        have := hNA i w hwm p hpw (hwr.trans hrp)
        subst this
        omega
    subst hpq
    have haa : p' ++ [a'] = p' ++ [a] :=
      List.IsPrefix.eq_of_length
        (List.prefix_of_prefix_length_le hpa' hq (by simp)) (by simp)
    have ha : a' = a := by simpa using haa
    have hpl : p.length < n := by
      have := hpa.length_le
      simp at this
      omega
    rw [e, e', ih p p' hpl hp hqi, F.info_eq i p hp p' hqi, ha]

/-- **Definition 203.3** (O&R, p. 203), characterised: a game form has perfect recall iff no
information set contains a history and a proper continuation of it and every player recalls
his information sets and actions (MWG's conditions (i) and (ii)). -/
theorem hasPerfectRecall_iff :
    F.HasPerfectRecall ↔ F.NoAbsentMindedness ∧ ∀ i, F.RecallFor i := by
  refine ⟨fun hPR => ⟨HasPerfectRecall.noAbsentMindedness F hPR,
    HasPerfectRecall.recallFor F hPR⟩, fun ⟨hNA, hR⟩ i h h' hm hh' => ?_⟩
  exact (F.experience_eq_iff_past hm hh').mpr
    (F.past_eq_of_recall hNA (hR i) (h.length + 1) h h' (Nat.lt_succ_self _) hm hh')

/-- **Claim** (O&R, §11.4, p. 214). In a game with perfect recall no information set contains
both a history `h` and a history `(h, h')` with `h' ≠ ∅`. -/
theorem claim_11_4_f (hPR : F.HasPerfectRecall) {i : N} {h : List A}
    (hm : MovesAt F.base i h) (h' : List A) (hh' : h ++ h' ∈ F.info h) : h' = [] := by
  have e := HasPerfectRecall.noAbsentMindedness F hPR i h hm (h ++ h') hh' (List.prefix_append h h')
  have := congrArg List.length e
  simp only [List.length_append, left_eq_add] at this
  exact List.length_eq_zero_iff.mp this

/-! ### Cells: information sets of players and singletons of chance -/

open Classical in
/-- The cell of a history in the partition of all nonterminal histories used by MWG: the
information set of a history of a player, the singleton `{h}` at a history of chance. -/
noncomputable def cell (h : List A) : Set (List A) :=
  if ∃ i, MovesAt F.base i h then F.info h else {h}

theorem cell_of_movesAt {i : N} {h : List A} (hm : MovesAt F.base i h) :
    F.cell h = F.info h := by
  classical
  have : ∃ i, MovesAt F.base i h := ⟨i, hm⟩
  simp [cell, this]

theorem cell_of_chance {h : List A} (hc : F.base.IsChanceHistory h) : F.cell h = {h} := by
  classical
  have : ¬ ∃ i, MovesAt F.base i h := fun ⟨_, hm⟩ => hm.not_chance hc
  simp [cell, this]

/-- A nonterminal history is a history of a player or of chance. -/
theorem nonterminal_cases {h : List A} (hn : F.base.form.IsNonterminal h) :
    (∃ i, MovesAt F.base i h) ∨ F.base.IsChanceHistory h := by
  rcases e : F.base.form.player h with _ | i
  · exact Or.inr ⟨hn, e⟩
  · exact Or.inl ⟨i, hn, e⟩

theorem mem_cell {h : List A} (hn : F.base.form.IsNonterminal h) : h ∈ F.cell h := by
  rcases F.nonterminal_cases hn with ⟨i, hm⟩ | hc
  · rw [F.cell_of_movesAt hm]
    exact F.mem_info i h hm
  · rw [F.cell_of_chance hc]
    rfl

/-- The members of a cell are nonterminal histories with the same mover, the same cell and the
same available actions. -/
theorem cell_spec {h : List A} (hn : F.base.form.IsNonterminal h) {h' : List A}
    (hh' : h' ∈ F.cell h) :
    F.base.form.IsNonterminal h' ∧ F.base.form.player h' = F.base.form.player h ∧
      F.cell h' = F.cell h ∧ ∀ a, (h ++ [a] ∈ F.base.form.H ↔ h' ++ [a] ∈ F.base.form.H) := by
  rcases F.nonterminal_cases hn with ⟨i, hm⟩ | hc
  · rw [F.cell_of_movesAt hm] at hh' ⊢
    have hm' := F.info_movesAt i h hm h' hh'
    refine ⟨hm'.1, hm'.2.trans hm.2.symm, ?_, F.info_actions i h hm h' hh'⟩
    rw [F.cell_of_movesAt hm', F.info_eq i h hm h' hh']
  · rw [F.cell_of_chance hc] at hh'
    rw [Set.mem_singleton_iff.mp hh']
    exact ⟨hn, rfl, rfl, fun _ => Iff.rfl⟩

open Classical in
/-- A representative of a set of histories (a member if it is nonempty). -/
noncomputable def rep (S : Set (List A)) : List A := if hS : S.Nonempty then hS.some else []

omit F in
theorem rep_mem {S : Set (List A)} (hS : S.Nonempty) : rep S ∈ S := by
  classical
  simp only [rep, hS, ↓reduceDIte]
  exact hS.some_mem

theorem rep_cell {h : List A} (hn : F.base.form.IsNonterminal h) : rep (F.cell h) ∈ F.cell h :=
  rep_mem ⟨h, F.mem_cell hn⟩

/-! ### The bridge to MWG -/

variable (hfin : F.base.form.H.Finite)

open Classical in
/-- The labels of the information sets of the MWG tree: the representatives of the cells. -/
noncomputable def bridgeLabels : Finset (List A) :=
  (F.base.form.bridgeDecisions hfin).filter fun h => rep (F.cell h) = h

theorem mem_bridgeLabels {h : List A} :
    h ∈ F.bridgeLabels hfin ↔ F.base.form.IsNonterminal h ∧ rep (F.cell h) = h := by
  classical
  simp only [bridgeLabels, Finset.mem_filter, F.base.form.mem_bridgeDecisions hfin]

/-- The information-set labels of the MWG tree of `F`. -/
abbrev BridgeLabel : Type _ := {h : List A // h ∈ F.bridgeLabels hfin}

theorem rep_cell_mem_bridgeLabels {h : List A} (hn : F.base.form.IsNonterminal h) :
    rep (F.cell h) ∈ F.bridgeLabels hfin := by
  have hs := F.cell_spec hn (F.rep_cell hn)
  exact (F.mem_bridgeLabels hfin).mpr ⟨hs.1, by rw [hs.2.2.1]⟩

/-- The label of the cell of a nonterminal history. -/
noncomputable def labelOf {h : List A} (hn : F.base.form.IsNonterminal h) : F.BridgeLabel hfin :=
  ⟨rep (F.cell h), F.rep_cell_mem_bridgeLabels hfin hn⟩

theorem labelOf_eq_iff {h h' : List A} (hn : F.base.form.IsNonterminal h)
    (hn' : F.base.form.IsNonterminal h') :
    F.labelOf hfin hn = F.labelOf hfin hn' ↔ F.cell h = F.cell h' := by
  constructor
  · intro e
    have e' : rep (F.cell h) = rep (F.cell h') := congrArg Subtype.val e
    rw [← (F.cell_spec hn (F.rep_cell hn)).2.2.1, ← (F.cell_spec hn' (F.rep_cell hn')).2.2.1, e']
  · intro e
    exact Subtype.ext (congrArg rep e)

theorem chance_congr {h₁ h₂ : List A} (e : h₁ = h₂) (hc₁ : F.base.IsChanceHistory h₁)
    (hc₂ : F.base.IsChanceHistory h₂) : F.base.chance h₁ hc₁ = F.base.chance h₂ hc₂ := by
  subst e
  rfl

variable [DecidableEq A] [Fintype A] (h0 : F.base.form.IsNonterminal [])
  (u : N → F.base.form.Terminal → ℝ)

open Classical in
/-- **The bridge** (finite games). The MWG extensive form (MWG §7.C) of a finite game form with
imperfect information `F` and payoffs `u`: nodes are the reversed histories (MWG stores the
latest action first), the information set of a decision node is the label of the cell of its
history (the information set for a player, a singleton for chance), `C(k) = A(h)` for `h` in
the cell, player `P(h)` moves there (`none` is nature), nature's probabilities are `f_c(·|h)`,
and the payoff at the terminal node `z.reverse` is `u(z)`. The hypothesis `h0` only supplies a
default label. -/
noncomputable def toMWG : MWG.NoncooperativeGames.ExtensiveForm N A (F.BridgeLabel hfin) where
  nodes := hfin.toFinset.image List.reverse
  nil_mem := (F.base.form.mem_image_reverse hfin).mpr F.base.form.nil_mem
  tail_mem x hx := by
    rw [F.base.form.mem_image_reverse hfin] at hx ⊢
    cases x with
    | nil => exact hx
    | cons a t =>
      rw [List.reverse_cons] at hx
      exact F.base.form.mem_of_append_mem _ _ hx
  info x := if hx : F.base.form.IsNonterminal x.reverse then F.labelOf hfin hx
    else F.labelOf hfin h0
  avail k := Finset.univ.filter fun a => k.1 ++ [a] ∈ F.base.form.H
  avail_spec x hx hb a := by
    obtain ⟨b, hb⟩ := hb
    rw [F.base.form.mem_image_reverse hfin, List.reverse_cons] at hb
    have hn : F.base.form.IsNonterminal x.reverse := ⟨F.base.form.mem_of_append_mem _ _ hb, b, hb⟩
    rw [F.base.form.mem_image_reverse hfin, List.reverse_cons]
    simp only [hn, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (F.cell_spec hn (F.rep_cell hn)).2.2.2 a
  info_surj k := by
    have hk := (F.mem_bridgeLabels hfin).mp k.2
    obtain ⟨b, hb⟩ := hk.1.2
    refine ⟨k.1.reverse, (F.base.form.mem_image_reverse hfin).mpr (by simpa using hk.1.1),
      ⟨b, ?_⟩, ?_⟩
    · rw [F.base.form.mem_image_reverse hfin, List.reverse_cons, List.reverse_reverse]
      exact hb
    · have hn : F.base.form.IsNonterminal k.1.reverse.reverse := by
        rw [List.reverse_reverse]
        exact hk.1
      simp only [hn, ↓reduceDIte]
      exact Subtype.ext (by simp [labelOf, hk.2])
  player k := F.base.form.player k.1
  natureProb k a := if hc : F.base.form.player k.1 = none then
      (F.base.chance k.1 ⟨((F.mem_bridgeLabels hfin).mp k.2).1, hc⟩ a).toReal else 0
  nature_nonneg k hk a := by
    have hc : F.base.form.player k.1 = none := hk
    simp only [hc, ↓reduceDIte]
    exact ENNReal.toReal_nonneg
  nature_zero k hk a ha := by
    have hc : F.base.form.player k.1 = none := hk
    simp only [hc, ↓reduceDIte]
    rw [ENNReal.toReal_eq_zero_iff]
    left
    by_contra hne
    exact ha (by simpa using F.base.chance_mem _ _ a hne)
  nature_sum k hk := by
    have hc : F.base.form.player k.1 = none := hk
    simp only [hc, ↓reduceDIte]
    have hs : ∀ a ∉ Finset.univ.filter (fun a => k.1 ++ [a] ∈ F.base.form.H),
        F.base.chance k.1 ⟨((F.mem_bridgeLabels hfin).mp k.2).1, hc⟩ a = 0 := by
      intro a ha
      by_contra hne
      exact ha (by simpa using F.base.chance_mem _ _ a hne)
    have ht := tsum_eq_sum (L := SummationFilter.unconditional A) hs
    rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top _ a), ← ht, PMF.tsum_coe,
      ENNReal.toReal_one]
  payoff i x := if hx : F.base.form.IsFiniteTerminal x.reverse then
      u i ⟨Sum.inl x.reverse, hx⟩ else 0

theorem mem_toMWG_nodes {x : List A} :
    x ∈ (F.toMWG hfin h0 u).nodes ↔ x.reverse ∈ F.base.form.H :=
  F.base.form.mem_image_reverse hfin

theorem toMWG_isDecision_iff {x : List A} :
    (F.toMWG hfin h0 u).IsDecision x ↔ F.base.form.IsNonterminal x.reverse := by
  simp only [MWG.NoncooperativeGames.ExtensiveForm.IsDecision, mem_toMWG_nodes,
    List.reverse_cons, ExtensiveGameForm.IsNonterminal]

theorem toMWG_isDecision_reverse {h : List A} :
    (F.toMWG hfin h0 u).IsDecision h.reverse ↔ F.base.form.IsNonterminal h := by
  rw [toMWG_isDecision_iff, List.reverse_reverse]

theorem toMWG_isTerminal_iff {x : List A} :
    (F.toMWG hfin h0 u).IsTerminal x ↔ F.base.form.IsFiniteTerminal x.reverse := by
  simp only [MWG.NoncooperativeGames.ExtensiveForm.IsTerminal, mem_toMWG_nodes,
    List.reverse_cons, ExtensiveGameForm.IsFiniteTerminal]

theorem toMWG_info_reverse {h : List A} (hn : F.base.form.IsNonterminal h) :
    (F.toMWG hfin h0 u).info h.reverse = F.labelOf hfin hn := by
  have hn' : F.base.form.IsNonterminal h.reverse.reverse := by rwa [List.reverse_reverse]
  simp only [toMWG, hn', ↓reduceDIte]
  exact Subtype.ext (by simp [labelOf])

/-- Two decision nodes have the same MWG information set iff their histories have the same
cell. -/
theorem toMWG_info_eq_iff {h h' : List A} (hn : F.base.form.IsNonterminal h)
    (hn' : F.base.form.IsNonterminal h') :
    (F.toMWG hfin h0 u).info h.reverse = (F.toMWG hfin h0 u).info h'.reverse ↔
      F.cell h = F.cell h' := by
  rw [F.toMWG_info_reverse hfin h0 u hn, F.toMWG_info_reverse hfin h0 u hn', labelOf_eq_iff]

/-- The mover at the information set of a decision node is `P(h)`. -/
theorem toMWG_player_info {h : List A} (hn : F.base.form.IsNonterminal h) :
    (F.toMWG hfin h0 u).player ((F.toMWG hfin h0 u).info h.reverse) = F.base.form.player h := by
  rw [F.toMWG_info_reverse hfin h0 u hn]
  exact (F.cell_spec hn (F.rep_cell hn)).2.1

theorem mem_toMWG_avail (k : F.BridgeLabel hfin) {a : A} :
    a ∈ (F.toMWG hfin h0 u).avail k ↔ k.1 ++ [a] ∈ F.base.form.H := by
  classical
  simp [toMWG]

/-- Nature's probabilities at the node of a history of chance are `f_c(·|h)`. -/
theorem toMWG_natureProb {h : List A} (hc : F.base.IsChanceHistory h) (a : A) :
    (F.toMWG hfin h0 u).natureProb ((F.toMWG hfin h0 u).info h.reverse) a =
      (F.base.chance h hc a).toReal := by
  rw [F.toMWG_info_reverse hfin h0 u hc.1]
  have e : (F.labelOf hfin hc.1).1 = h := by
    change rep (F.cell h) = h
    rw [F.cell_of_chance hc]
    exact rep_mem (Set.singleton_nonempty h)
  have key : ∀ k : F.BridgeLabel hfin, k.1 = h →
      (F.toMWG hfin h0 u).natureProb k a = (F.base.chance h hc a).toReal := by
    rintro ⟨k, hk⟩ rfl
    simp only [toMWG, hc.2, ↓reduceDIte]
  exact key _ e

theorem toMWG_payoff_reverse {z : List A} (hz : F.base.form.IsFiniteTerminal z) (i : N) :
    (F.toMWG hfin h0 u).payoff i z.reverse = u i ⟨Sum.inl z, hz⟩ := by
  have hz' : F.base.form.IsFiniteTerminal z.reverse.reverse := by rwa [List.reverse_reverse]
  simp only [toMWG, hz', ↓reduceDIte]
  exact congrArg (u i) (Subtype.ext (by simp))

/-! ### Pure strategies through the bridge -/

omit [DecidableEq A] [Fintype A] in
/-- An information set of `i` is the information set of its representative, a history of `i`. -/
theorem infoSet_rep {i : N} (S : F.InfoSet i) : MovesAt F.base i (rep S.1) ∧
    F.info (rep S.1) = S.1 := by
  obtain ⟨S, g, hg, rfl⟩ := S
  have hr : rep (F.info g) ∈ F.info g := rep_mem ⟨g, F.mem_info i g hg⟩
  exact ⟨F.info_movesAt i g hg _ hr, F.info_eq i g hg _ hr⟩

/-- The information sets of player `i` correspond to MWG's `ℋᵢ`. -/
noncomputable def toMWGInfoSet (i : N) :
    F.InfoSet i ≃ (F.toMWG hfin h0 u).InfoSetOf i where
  toFun S := ⟨⟨rep S.1, (F.mem_bridgeLabels hfin).mpr ⟨(F.infoSet_rep S).1.1, by
      rw [F.cell_of_movesAt (F.infoSet_rep S).1, (F.infoSet_rep S).2]⟩⟩,
    (F.infoSet_rep S).1.2⟩
  invFun k := ⟨F.cell k.1.1, k.1.1, ⟨((F.mem_bridgeLabels hfin).mp k.1.2).1, k.2⟩,
    (F.cell_of_movesAt ⟨((F.mem_bridgeLabels hfin).mp k.1.2).1, k.2⟩).symm⟩
  left_inv S := Subtype.ext (by
    change F.cell (rep S.1) = S.1
    rw [F.cell_of_movesAt (F.infoSet_rep S).1, (F.infoSet_rep S).2])
  right_inv k := Subtype.ext (Subtype.ext ((F.mem_bridgeLabels hfin).mp k.1.2).2)

theorem toMWGInfoSet_val {i : N} (S : F.InfoSet i) :
    (F.toMWGInfoSet hfin h0 u i S).1.1 = rep S.1 :=
  rfl

/-- `A(Iᵢ)` is MWG's choice set `C(Iᵢ)`. -/
theorem actionsAt_iff_avail {i : N} (S : F.InfoSet i) (a : A) :
    a ∈ F.actionsAt S.1 ↔ a ∈ (F.toMWG hfin h0 u).avail (F.toMWGInfoSet hfin h0 u i S).1 := by
  have e := F.actionsAt_info (F.infoSet_rep S).1
  rw [(F.infoSet_rep S).2] at e
  rw [e, mem_toMWG_avail, toMWGInfoSet_val]
  rfl

/-- **Definition 203.1** (O&R, p. 203) and MWG's Definition 7.D.1 agree: the pure strategies of
`i` correspond to the pure strategies of the MWG tree. -/
noncomputable def toMWGStrategy (i : N) :
    F.PureStrategy i ≃ (F.toMWG hfin h0 u).PureStrategy i :=
  Equiv.piCongr (F.toMWGInfoSet hfin h0 u i) fun S =>
    Equiv.subtypeEquivRight fun a => F.actionsAt_iff_avail hfin h0 u S a

/-- The MWG pure strategy corresponding to `s` takes, at the information set of the node of a
history `h` of `i`, the action `s` prescribes after `h`. -/
theorem toMWGStrategy_info {i : N} (s : F.PureStrategy i) {h : List A}
    (hm : MovesAt F.base i h) (k : (F.toMWG hfin h0 u).InfoSetOf i)
    (hk : k.1 = (F.toMWG hfin h0 u).info h.reverse) :
    (F.toMWGStrategy hfin h0 u i s k).1 = (F.toHistStrategy s ⟨h, hm⟩).1 := by
  have e : k = F.toMWGInfoSet hfin h0 u i (F.infoOf hm) := by
    apply Subtype.ext
    rw [hk, F.toMWG_info_reverse hfin h0 u hm.1]
    apply Subtype.ext
    change rep (F.cell h) = rep (F.info h)
    rw [F.cell_of_movesAt hm]
  subst e
  simp only [toMWGStrategy, Equiv.piCongr_apply_apply, Equiv.subtypeEquivRight_apply_coe]
  rfl

/-! ### Perfect recall through the bridge -/

theorem toMWG_noAbsentMindedness_iff :
    (F.toMWG hfin h0 u).NoAbsentMindedness ↔ F.NoAbsentMindedness := by
  constructor
  · intro hM i h hm h' hh' hp
    by_contra hne
    have hm' := F.info_movesAt i h hm h' hh'
    have hd := (F.toMWG_isDecision_reverse hfin h0 u).mpr hm.1
    have hd' := (F.toMWG_isDecision_reverse hfin h0 u).mpr hm'.1
    refine hM _ hd.1 _ hd'.1 hd.2 hd'.2 ?_ ⟨List.reverse_suffix.mpr hp, fun e => hne ?_⟩
    · rw [F.toMWG_info_eq_iff hfin h0 u hm.1 hm'.1, F.cell_of_movesAt hm, F.cell_of_movesAt hm',
        F.info_eq i h hm h' hh']
    · simpa using e
  · intro hNA x hx x' hx' hb hb' he ⟨hs, hne⟩
    obtain ⟨h, rfl⟩ : ∃ h, x = h.reverse := ⟨x.reverse, (List.reverse_reverse x).symm⟩
    obtain ⟨h', rfl⟩ : ∃ h', x' = h'.reverse := ⟨x'.reverse, (List.reverse_reverse x').symm⟩
    have hn := (F.toMWG_isDecision_reverse hfin h0 u).mp ⟨hx, hb⟩
    have hn' := (F.toMWG_isDecision_reverse hfin h0 u).mp ⟨hx', hb'⟩
    rw [F.toMWG_info_eq_iff hfin h0 u hn hn'] at he
    have hmem : h' ∈ F.cell h := by
      rw [he]
      exact F.mem_cell hn'
    rcases F.nonterminal_cases hn with ⟨i, hm⟩ | hc
    · rw [F.cell_of_movesAt hm] at hmem
      exact hne (congrArg List.reverse (hNA i h hm h' hmem (List.reverse_suffix.mp hs)))
    · rw [F.cell_of_chance hc] at hmem
      exact hne (congrArg List.reverse (Set.mem_singleton_iff.mp hmem).symm)

theorem toMWG_recallFor_iff (i : N) :
    (F.toMWG hfin h0 u).RecallFor i ↔ F.RecallFor i := by
  constructor
  · intro hM h hm h' hh' p a hpa hp
    have hm' := F.info_movesAt i h hm h' hh'
    have hd := (F.toMWG_isDecision_reverse hfin h0 u).mpr hm.1
    have hd' := (F.toMWG_isDecision_reverse hfin h0 u).mpr hm'.1
    have hpd := (F.toMWG_isDecision_reverse hfin h0 u).mpr hp.1
    have hsuf : a :: p.reverse <:+ h.reverse := by
      rw [← List.reverse_concat']
      exact List.reverse_suffix.mpr hpa
    obtain ⟨y', hy', hsuf', hinfo⟩ := hM _ hd.1 _ hd'.1 hd.2 hd'.2
      (by rw [F.toMWG_player_info hfin h0 u hm.1]; exact hm.2)
      (by rw [F.toMWG_info_eq_iff hfin h0 u hm.1 hm'.1, F.cell_of_movesAt hm,
        F.cell_of_movesAt hm', F.info_eq i h hm h' hh'])
      _ hpd.1 a hsuf (by rw [F.toMWG_player_info hfin h0 u hp.1]; exact hp.2)
    obtain ⟨p', rfl⟩ : ∃ p', y' = p'.reverse := ⟨y'.reverse, (List.reverse_reverse y').symm⟩
    have hp'a : p' ++ [a] <+: h' := by
      rw [← List.reverse_concat'] at hsuf'
      exact List.reverse_suffix.mp hsuf'
    have hp'n : F.base.form.IsNonterminal p' :=
      (F.toMWG_isDecision_reverse hfin h0 u).mp
        ((F.toMWG hfin h0 u).isDecision_of_cons_mem
          ((F.toMWG hfin h0 u).mem_of_suffix hsuf' hd'.1))
    rw [F.toMWG_info_eq_iff hfin h0 u hp'n hp.1, F.cell_of_movesAt hp] at hinfo
    refine ⟨p', hp'a, ?_⟩
    rw [← hinfo]
    exact F.mem_cell hp'n
  · intro hR x hx x' hx' hb hb' hpl he y hy a hya hpy
    obtain ⟨h, rfl⟩ : ∃ h, x = h.reverse := ⟨x.reverse, (List.reverse_reverse x).symm⟩
    obtain ⟨h', rfl⟩ : ∃ h', x' = h'.reverse := ⟨x'.reverse, (List.reverse_reverse x').symm⟩
    obtain ⟨p, rfl⟩ : ∃ p, y = p.reverse := ⟨y.reverse, (List.reverse_reverse y).symm⟩
    have hn := (F.toMWG_isDecision_reverse hfin h0 u).mp ⟨hx, hb⟩
    have hn' := (F.toMWG_isDecision_reverse hfin h0 u).mp ⟨hx', hb'⟩
    have hm : MovesAt F.base i h := ⟨hn, by rw [← F.toMWG_player_info hfin h0 u hn]; exact hpl⟩
    rw [F.toMWG_info_eq_iff hfin h0 u hn hn', F.cell_of_movesAt hm] at he
    have hh' : h' ∈ F.info h := by
      rw [he]
      exact F.mem_cell hn'
    have hpa : p ++ [a] <+: h := by
      rw [← List.reverse_concat'] at hya
      exact List.reverse_suffix.mp hya
    have hpH : p ++ [a] ∈ F.base.form.H := F.base.form.mem_of_prefix_mem hpa hn.1
    have hpn : F.base.form.IsNonterminal p := ⟨F.base.form.mem_of_append_mem _ _ hpH, a, hpH⟩
    have hp : MovesAt F.base i p :=
      ⟨hpn, by rw [← F.toMWG_player_info hfin h0 u hpn]; exact hpy⟩
    obtain ⟨p', hp'a, hp'i⟩ := hR h hm h' hh' p a hpa hp
    have hp'm := F.info_movesAt i p hp p' hp'i
    refine ⟨p'.reverse, (F.mem_toMWG_nodes hfin h0 u).mpr (by simpa using hp'm.1.1), ?_, ?_⟩
    · rw [← List.reverse_concat']
      exact List.reverse_suffix.mpr hp'a
    · rw [F.toMWG_info_eq_iff hfin h0 u hp'm.1 hpn, F.cell_of_movesAt hp'm, F.cell_of_movesAt hp,
        F.info_eq i p hp p' hp'i]

/-- **Definition 203.3** (O&R, p. 203) and MWG's perfect recall (footnote 1, p. 224) agree: a
finite game form has perfect recall in O&R's sense (equal experience records) iff its MWG tree
satisfies MWG's `PerfectRecall` (no information set crossed twice, and condition (ii) for every
player). -/
theorem hasPerfectRecall_iff_toMWG :
    F.HasPerfectRecall ↔ (F.toMWG hfin h0 u).PerfectRecall := by
  rw [hasPerfectRecall_iff, MWG.NoncooperativeGames.ExtensiveForm.PerfectRecall,
    toMWG_noAbsentMindedness_iff]
  simp only [toMWG_recallFor_iff]

/-- Kuhn's theorem through the bridge (MWG `kuhn_theorem`, not re-proved): in a finite game form
with perfect recall (Definition 203.3), for every player `i` of the MWG tree of `F` every
behaviour strategy has a realization-equivalent mixed strategy and every mixed strategy has a
realization-equivalent behaviour strategy. -/
theorem toMWG_kuhn [DecidableEq N] [Finite N] (hPR : F.HasPerfectRecall) (i : N) :
    (∀ β : F.BridgeLabel hfin → A → ℝ, (F.toMWG hfin h0 u).IsBehaviorStrategy i β →
      ∃ σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ,
        MWG.NoncooperativeGames.IsMixedStrategy σ ∧
          (F.toMWG hfin h0 u).RealizationEquivalent i σ β) ∧
    (∀ σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ, MWG.NoncooperativeGames.IsMixedStrategy σ →
      ∃ β : F.BridgeLabel hfin → A → ℝ, (F.toMWG hfin h0 u).IsBehaviorStrategy i β ∧
        (F.toMWG hfin h0 u).RealizationEquivalent i σ β) :=
  (F.toMWG hfin h0 u).kuhn_theorem ((F.hasPerfectRecall_iff_toMWG hfin h0 u).mp hPR) i

end ImperfectGameForm

/-! ### Examples: Figures 202.1 and 203.1 -/


theorem fig202_1_info_nil : fig202_1Form.info [] = {[]} := by
  ext x
  simp [mem_info_ofLists, fig202_1Info]

theorem fig202_1_info_LA : fig202_1Form.info [0, 2] = {[0, 2], [0, 3]} := by
  ext x
  simp [mem_info_ofLists, fig202_1Info]

theorem fig202_1_info_LB : fig202_1Form.info [0, 3] = {[0, 2], [0, 3]} := by
  ext x
  simp [mem_info_ofLists, fig202_1Info]

/-- Player 1's experience record after `(L, a)`, for `a = A` (`2`) or `B` (`3`). -/
theorem fig202_1_experience_L {a : Fin 6} (ha : a = 2 ∨ a = 3) :
    fig202_1Form.experience 0 [0, a] = [Sum.inl {[]}, Sum.inr 0, Sum.inl {[0, 2], [0, 3]}] := by
  classical
  have m0 : MovesAt fig202_1Form.base 0 [] := fig202_1_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)
  have m1 : ¬ MovesAt fig202_1Form.base 0 [0] := fun h => by
    rcases fig202_1_movesAt_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp_all
  have m2 : MovesAt fig202_1Form.base 0 [0, a] := by
    rcases ha with rfl | rfl
    · exact fig202_1_movesAt_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact fig202_1_movesAt_iff.mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have e2 : fig202_1Form.info [0, a] = {[0, 2], [0, 3]} := by
    rcases ha with rfl | rfl
    · exact fig202_1_info_LA
    · exact fig202_1_info_LB
  obtain ⟨-, e1⟩ := fig202_1Form.exercise_203_2 0 [] 0
  obtain ⟨ex0, e2'⟩ := fig202_1Form.exercise_203_2 0 [0] a
  simp only [List.nil_append, List.cons_append] at e1 e2'
  rw [e2', e1, ex0]
  simp [m0, m1, m2, fig202_1_info_nil, e2]

/-- **Claim** (O&R, §11.1.3, p. 203). In the game of Figure 202.1,
`X₁((L, A)) = ({∅}, L, {(L, A), (L, B)})`. (The book prints `∅` for the first entry, which is
the information set `{∅}` of player 1.) -/
theorem claim_11_1_f :
    fig202_1Form.experience 0 [0, 2] = [Sum.inl {[]}, Sum.inr 0, Sum.inl {[0, 2], [0, 3]}] :=
  fig202_1_experience_L (Or.inl rfl)

/-- **Claim** (O&R, §11.1.3, p. 203). The game of Figure 202.1 has perfect recall. -/
theorem claim_11_1_g : fig202_1Form.HasPerfectRecall := by
  intro i h h' hm hh'
  rw [mem_info_ofLists] at hh'
  rcases fig202_1_movesAt_iff.mp hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain rfl : h' = [] := by simpa [fig202_1Info] using hh'
    rfl
  · obtain rfl : h' = [0] := by simpa [fig202_1Info] using hh'
    rfl
  · rcases (by simpa [fig202_1Info] using hh' : h' = [0, 2] ∨ h' = [0, 3]) with rfl | rfl
    · rfl
    · rw [fig202_1_experience_L (Or.inl rfl), fig202_1_experience_L (Or.inr rfl)]
  · rcases (by simpa [fig202_1Info] using hh' : h' = [0, 2] ∨ h' = [0, 3]) with rfl | rfl
    · rw [fig202_1_experience_L (Or.inl rfl), fig202_1_experience_L (Or.inr rfl)]
    · rfl

/-- **Claim** (O&R, §11.1.3, pp. 203-204). The left game form of Figure 203.1 (= Figure 214.1)
does not have perfect recall: the empty history and `(a)` lie in one information set, so the
player does not know whether she has already made a choice. -/
theorem claim_11_1_h :
    [0] ∈ fig214_1Form.info [] ∧ ¬ fig214_1Form.HasPerfectRecall := by
  have hmem : [0] ∈ fig214_1Form.info [] := mem_info_ofLists.mpr (by decide)
  refine ⟨hmem, fun hPR => ?_⟩
  have := ImperfectGameForm.HasPerfectRecall.noAbsentMindedness _ hPR () []
    (fig214_1_movesAt_iff.mpr (Or.inl rfl)) [0] hmem List.nil_prefix
  simp at this

/-- **Claim** (O&R, §11.1.3, pp. 203-204). The middle game form of Figure 203.1 does not have
perfect recall: after chance's move `0` the player is informed (`{(0)}` is an information set)
and chooses `1`, but at her information set `{(0, 1), (1, 0)}` she no longer knows chance's
move. -/
theorem claim_11_1_i :
    fig203_1MidForm.info [0] = {[0]} ∧ [1, 0] ∈ fig203_1MidForm.info [0, 1] ∧
      ¬ fig203_1MidForm.HasPerfectRecall := by
  have e0 : fig203_1MidForm.info [0] = {[0]} := by
    ext x
    simp [mem_info_ofLists, fig203_1MidInfo]
  have hmem : [1, 0] ∈ fig203_1MidForm.info [0, 1] := mem_info_ofLists.mpr (by decide)
  refine ⟨e0, hmem, fun hPR => ?_⟩
  obtain ⟨p', hp', hpi⟩ := ImperfectGameForm.HasPerfectRecall.recallFor _ hPR () [0, 1]
    (fig203_1Mid_movesAt_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))) [1, 0] hmem [0] 1
    (List.prefix_refl _) (fig203_1Mid_movesAt_iff.mpr (Or.inl rfl))
  rw [e0, Set.mem_singleton_iff] at hpi
  subst hpi
  exact absurd hp' (by decide)

/-- **Claim** (O&R, §11.1.3, pp. 203-204). The right game form of Figure 203.1 does not have
perfect recall: at her information set `{(0), (1)}` the player does not remember the action
she took at the start. -/
theorem claim_11_1_j :
    [1] ∈ fig203_1RightForm.info [0] ∧ ¬ fig203_1RightForm.HasPerfectRecall := by
  have hmem : [1] ∈ fig203_1RightForm.info [0] := mem_info_ofLists.mpr (by decide)
  refine ⟨hmem, fun hPR => ?_⟩
  obtain ⟨p', hp', hpi⟩ := ImperfectGameForm.HasPerfectRecall.recallFor _ hPR () [0]
    (fig203_1Right_movesAt_iff.mpr (Or.inr (Or.inl rfl))) [1] hmem [] 0
    (List.prefix_refl _) (fig203_1Right_movesAt_iff.mpr (Or.inl rfl))
  have : p' = [] := by simpa [mem_info_ofLists, fig203_1RightInfo] using hpi
  subst this
  exact absurd hp' (by decide)

end OR.ImperfectInformation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Principles for the equivalence of extensive games (O&R §11.2, pp. 204-209)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 11, §11.2. The four principles of
Thompson (1952) (inflation-deflation, addition of a superfluous move, coalescing of moves,
interchange of moves) as relations between finite extensive games, and the theorem that each
preserves the reduced strategic form.

## Setting

In §11.2 terminal histories carry *letters* (`o₁, o₂, …`): two terminal histories with the same
letter are the same event. A `LabeledForm N O` is a finite game form (`Act` its type of actions)
with a labelling `lab` of histories by outcomes in a common set `O`; the game with payoffs
`u : N → O → ℝ` is `LabeledForm.game` (preferences: expected payoff of the lottery of letters).
`SameReducedForm X Y` says that for every payoff profile `u` the reduced strategic forms
(Definition 95.1, project 05's `reducedForm`) of the two games are isomorphic (project 05's
`IsIsomorphic`), for every choice of the representative strategies.

## Main results

* `sim_histLottery`: two plays related by a step relation give the same lottery of letters
  (the engine of all four proofs).
* `IsCorrespondence.sameReducedForm`: a relation between the pure strategies of the two games,
  total in both directions and such that related profiles give the same lottery of letters,
  gives the same reduced strategic form (finitely many players).
* The four principles: `IsInflation` (claim 11.2.b), `IsSuperfluous` (claim 11.2.d),
  `IsCoalescing` (claim 11.2.f), `IsInterchange` (claim 11.2.h), and their preservation of the
  reduced strategic form `claim_11_2_j`, `claim_11_2_k`, `claim_11_2_l`, `claim_11_2_m`.
  `Equivalent` is the equivalence relation generated by the four principles; it preserves the
  reduced strategic form (`Equivalent.sameReducedForm`).
* Thompson's converse (claim 11.2.o) is stated as the proposition `ThompsonConverse`.

## Departures

* Finite games only (all of Thompson's results are for finite games).
* Each principle is stated as a relation between `Γ` and `Γ'` that describes `Γ'` exactly
  through an explicit correspondence of histories (the book's "differs from `Γ` only in that").
  Coalescing names the new action `ab` as `Sum.inr b` (and an old action `c` as `Sum.inl c`).
* Inflation-deflation: the two subhistories must lie in the same information set of the finer
  game `Γ'`; addition of a superfluous move: when `(h, a, h')` is a chance history, so is
  `(h, b, h')`, with the same probabilities (the book speaks only of information sets, which
  chance histories do not have); interchange of moves: `j ≠ i`, and no history of `H'` is a
  proper initial segment of another (otherwise the replacement of `(h', a, b)` by `(h', b, a)`
  is ambiguous).
-/

namespace OR.ImperfectInformation

universe u

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation Function

variable {N A A' O : Type*}

/-! ### Strategies read at information sets -/

namespace ImperfectGameForm

variable (F : ImperfectGameForm N A)

open Classical in
/-- The action that the pure strategy `x` of `j` prescribes at `S`, if `S` is an information
set of `j` (and `none` otherwise). -/
noncomputable def pick {j : N} (x : F.PureStrategy j) (S : Set (List A)) : Option A :=
  if hS : S ∈ F.infoSets j then some (x ⟨S, hS⟩).1 else none

theorem pick_of_mem {j : N} (x : F.PureStrategy j) {S : Set (List A)} (hS : S ∈ F.infoSets j) :
    F.pick x S = some (x ⟨S, hS⟩).1 := by
  unfold pick
  split_ifs
  rfl

theorem pick_info {j : N} (x : F.PureStrategy j) {h : List A} (hm : MovesAt F.base j h) :
    F.pick x (F.info h) = some (x (F.infoOf hm)).1 :=
  F.pick_of_mem x (F.info_mem_infoSets hm)

/-- The action prescribed at `S` is available at every history of `S`. -/
theorem pick_mem {j : N} (x : F.PureStrategy j) {S : Set (List A)} {c : A}
    (hc : F.pick x S = some c) {h : List A} (hh : h ∈ S) : h ++ [c] ∈ F.base.form.H := by
  unfold pick at hc
  split_ifs at hc with hS
  cases hc
  exact (x ⟨S, hS⟩).2 h hh

/-- In the play of a profile, the action after a history `h` of `j` is the one `sⱼ` prescribes
at the information set of `h`. -/
theorem act_toHistProfile (s : Profile F.PureStrategy) {j : N} {h : List A}
    (hm : MovesAt F.base j h) :
    F.base.form.act (F.base.fillChance (F.toHistProfile s)) h hm.1 = (s j (F.infoOf hm)).1 :=
  F.base.act_fillChance _ hm.1 hm.2

theorem pick_act (s : Profile F.PureStrategy) {j : N} {h : List A} (hm : MovesAt F.base j h) :
    F.pick (s j) (F.info h) =
      some (F.base.form.act (F.base.fillChance (F.toHistProfile s)) h hm.1) := by
  rw [F.act_toHistProfile s hm, F.pick_info _ hm]

theorem act_eq_of_pick (s : Profile F.PureStrategy) {j : N} {h : List A}
    (hm : MovesAt F.base j h) {c : A} (hc : F.pick (s j) (F.info h) = some c) :
    F.base.form.act (F.base.fillChance (F.toHistProfile s)) h hm.1 = c := by
  rw [F.pick_act s hm] at hc
  exact Option.some_injective _ hc

/-- A history at which some player moves. -/
theorem exists_movesAt {h : List A} (hn : F.base.form.IsNonterminal h)
    (hp : F.base.form.player h ≠ none) : ∃ j, MovesAt F.base j h := by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hp
  exact ⟨j, hn, hj⟩

/-- Two strategies that prescribe the same action at every information set are equal. -/
theorem pureStrategy_ext {j : N} {x y : F.PureStrategy j}
    (h : ∀ S ∈ F.infoSets j, F.pick x S = F.pick y S) : x = y := by
  funext S
  apply Subtype.ext
  have := h S.1 S.2
  rw [F.pick_of_mem x S.2, F.pick_of_mem y S.2] at this
  exact Option.some_injective _ this

/-- A pure strategy built from a choice of action at each information set: given `f S` in
`A(S)` for every information set `S` of `j`. -/
def mkStrategy {j : N} (f : Set (List A) → A) (hf : ∀ S ∈ F.infoSets j, f S ∈ F.actionsAt S) :
    F.PureStrategy j :=
  fun S => ⟨f S.1, hf S.1 S.2⟩

theorem pick_mkStrategy {j : N} (f : Set (List A) → A)
    (hf : ∀ S ∈ F.infoSets j, f S ∈ F.actionsAt S) {S : Set (List A)} (hS : S ∈ F.infoSets j) :
    F.pick (F.mkStrategy f hf) S = some (f S) :=
  F.pick_of_mem _ hS

/-- Every information set has an available action. -/
theorem actionsAt_nonempty {j : N} {S : Set (List A)} (hS : S ∈ F.infoSets j) :
    (F.actionsAt S).Nonempty := by
  obtain ⟨h, hm, rfl⟩ := hS
  rw [F.actionsAt_info hm]
  exact hm.1.2

/-- The history chosen to name an information set lies in it. -/
theorem choose_mem {j : N} {S : Set (List A)} (hS : S ∈ F.infoSets j) : hS.choose ∈ S := by
  have h1 := F.mem_info j _ hS.choose_spec.1
  rwa [hS.choose_spec.2] at h1

/-- The members of an information set share it. -/
theorem info_eq_of_mem {j : N} {S : Set (List A)} (hS : S ∈ F.infoSets j) {h : List A}
    (hh : h ∈ S) : F.info h = S := by
  obtain ⟨g, hg, rfl⟩ := hS
  exact F.info_eq j g hg h hh

theorem movesAt_of_mem {j : N} {S : Set (List A)} (hS : S ∈ F.infoSets j) {h : List A}
    (hh : h ∈ S) : MovesAt F.base j h := by
  obtain ⟨g, hg, rfl⟩ := hS
  exact F.info_movesAt j g hg h hh

/-- The lottery over the letters of the terminal histories reached under the profile `s`
(`lab` gives the letter of each terminal history). -/
noncomputable def labOutcome (lab : List A → O) (s : Profile F.PureStrategy) : PMF O :=
  (F.base.histLottery (F.toHistProfile s) []).map lab

end ImperfectGameForm

/-! ### Labelled finite game forms and their games -/

/-- A finite extensive game form whose terminal histories carry letters in `O` (O&R, p. 204:
"we associate letters with terminal histories"). The action type `Act` is part of the data, so
that games with different actions can be compared. -/
structure LabeledForm (N : Type*) (O : Type*) where
  /-- The actions. -/
  Act : Type u
  /-- The game form. -/
  form : ImperfectGameForm N Act
  /-- The letter of each (terminal) history. -/
  lab : List Act → O
  /-- The game is finite. -/
  finite : form.base.form.H.Finite

namespace LabeledForm

variable (X : LabeledForm N O)

theorem hasFiniteHorizon : X.form.base.form.HasFiniteHorizon :=
  X.form.base.form.hasFiniteHorizon_of_isFinite
    ((ExtensiveGameForm.isFinite_iff _).mpr X.finite)

/-- The letter of a terminal history (finite games have no infinite histories). -/
def labT (z : X.form.base.form.Terminal) : O := Sum.elim X.lab (fun _ => X.lab []) z.1

/-- The extensive game in which player `i` evaluates a lottery over terminal histories by the
expected value of `u i` at their letters. -/
def game (u : N → O → ℝ) : ImperfectGame N X.Act :=
  ImperfectGame.ofPayoff X.form fun i z => u i (X.labT z)

/-- The strategic form (Definition 94.1) of `X.game u`. -/
abbrev sGame (u : N → O → ℝ) : StrategicGame N X.form.PureStrategy := (X.game u).strategicForm

/-- The lottery of letters of a profile. -/
noncomputable abbrev out (s : Profile X.form.PureStrategy) : PMF O := X.form.labOutcome X.lab s

theorem map_outcome (s : Profile X.form.PureStrategy) :
    (X.form.outcome s).map X.labT = X.out s := by
  obtain ⟨z⟩ : Nonempty X.form.base.form.Terminal :=
    ⟨X.form.base.form.outcomeFrom (X.form.base.fillChance (X.form.toHistProfile s)) []
      X.form.base.form.nil_mem⟩
  unfold ImperfectGameForm.outcome
  rw [X.form.base.outcomeLottery_eq_map X.hasFiniteHorizon _ _ z, PMF.map_comp]
  change _ = (X.form.base.histLottery (X.form.toHistProfile s) []).map X.lab
  refine lottery_map_congr _ fun l hl => ?_
  have ht := X.form.base.isFiniteTerminal_of_mem_support_histLottery X.hasFiniteHorizon _
    X.form.base.form.nil_mem hl
  simp only [comp_apply, X.form.base.terminalOf_of_isFiniteTerminal _ ht, labT, Sum.elim_inl]

/-- The expected payoff of a profile is the expected payoff of its lottery of letters. -/
theorem expect_outcome (u : N → O → ℝ) (i : N) (s : Profile X.form.PureStrategy) :
    lotteryExpect (X.form.outcome s) (fun z => u i (X.labT z)) =
      lotteryExpect (X.out s) (u i) := by
  have hfin : Finite X.form.base.form.Terminal :=
    X.form.base.form.finite_terminal ((ExtensiveGameForm.isFinite_iff _).mpr X.finite)
  have := Fintype.ofFinite X.form.base.form.Terminal
  rw [← X.map_outcome, lotteryExpect_map (S := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rfl

theorem sGame_pref (u : N → O → ℝ) (i : N) (s t : Profile X.form.PureStrategy) :
    (X.sGame u).pref i s t ↔ lotteryExpect (X.out t) (u i) ≤ lotteryExpect (X.out s) (u i) := by
  change lotteryExpect (X.form.outcome t) (fun z => u i (X.labT z)) ≤
    lotteryExpect (X.form.outcome s) (fun z => u i (X.labT z)) ↔ _
  rw [X.expect_outcome, X.expect_outcome]

theorem indifferent_iff (u : N → O → ℝ) (k : N) (a b : Profile X.form.PureStrategy) :
    Indifferent ((X.sGame u).pref k) a b ↔
      lotteryExpect (X.out a) (u k) = lotteryExpect (X.out b) (u k) := by
  simp only [Indifferent, sGame_pref]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

end LabeledForm

/-- **Claims 11.2.j-m** (O&R, §11.2, p. 205): the conclusion. Two labelled game forms have the
*same reduced strategic form*: for every payoff profile `u` on the letters and every choice of
representatives (Definition 95.1), the reduced strategic forms of the two games are isomorphic
(the names of the strategies do not matter). -/
def SameReducedForm (X : LabeledForm N O) (Y : LabeledForm N O) : Prop :=
  ∀ (u : N → O → ℝ) (T : ∀ i, Set (X.form.PureStrategy i)) (T' : ∀ i, Set (Y.form.PureStrategy i)),
    IsRepresentativeSet (X.sGame u) T → IsRepresentativeSet (Y.sGame u) T' →
      IsIsomorphic (reducedForm (X.sGame u) T) (reducedForm (Y.sGame u) T')

/-! ### Strategy correspondences -/

/-- A relation between the pure strategies of the players in two labelled game forms. -/
abbrev StratRel (X Y : LabeledForm N O) :=
  ∀ i, X.form.PureStrategy i → Y.form.PureStrategy i → Prop

/-- A *correspondence* of strategies: every strategy of either game is related to some strategy
of the other, and profiles related player by player give the same lottery of letters. -/
structure IsCorrespondence (X Y : LabeledForm N O) (R : StratRel X Y) : Prop where
  /-- Every strategy of `X` has a partner. -/
  total : ∀ i x, ∃ y, R i x y
  /-- Every strategy of `Y` has a partner. -/
  total' : ∀ i y, ∃ x, R i x y
  /-- Related profiles give the same lottery of letters. -/
  out_eq : ∀ s t, (∀ i, R i (s i) (t i)) → X.out s = Y.out t

theorem IsCorrespondence.symm {X Y : LabeledForm N O} {R : StratRel X Y}
    (h : IsCorrespondence X Y R) : IsCorrespondence Y X (fun i y x => R i x y) :=
  ⟨h.total', h.total, fun s t hst => (h.out_eq t s hst).symm⟩

/-- If the partners of `x` and `y` are equivalent (Definition 95.1), so are `x` and `y`. -/
theorem IsCorrespondence.equiv_of {X Y : LabeledForm N O} {R : StratRel X Y}
    (hR : IsCorrespondence X Y R) (u : N → O → ℝ) {i : N} {x y : X.form.PureStrategy i}
    {x' y' : Y.form.PureStrategy i} (hx : R i x x') (hy : R i y y')
    (h' : IsEquivalentStrategy (Y.sGame u) i x' y') : IsEquivalentStrategy (X.sGame u) i x y := by
  classical
  intro a b hab ha hb k
  let c : Profile Y.form.PureStrategy := fun j => (hR.total j (a j)).choose
  have hc : ∀ j, R j (a j) (c j) := fun j => (hR.total j (a j)).choose_spec
  have hra : ∀ j, R j (a j) (update c i x' j) := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [update_self, ha]
      exact hx
    · rw [update_of_ne hj]
      exact hc j
  have hrb : ∀ j, R j (b j) (update c i y' j) := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [update_self, hb]
      exact hy
    · rw [update_of_ne hj]
      have hba : b j = a j := (congrFun hab ⟨j, hj⟩).symm
      rw [hba]
      exact hc j
  have hI := h' (update c i x') (update c i y') (by rw [others_update, others_update])
    (update_self i x' c) (update_self i y' c) k
  rw [X.indifferent_iff, hR.out_eq a _ hra, hR.out_eq b _ hrb]
  exact (Y.indifferent_iff u k _ _).mp hI

/-- The representative in `T i` of the strategy `x`. -/
noncomputable def repOf {ι : Type*} {S : ι → Type*} {G : StrategicGame ι S} {T : ∀ i, Set (S i)}
    (hT : IsRepresentativeSet G T) (i : ι) (x : S i) : T i :=
  ⟨(hT i x).exists.choose, (hT i x).exists.choose_spec.1⟩

theorem repOf_equiv {ι : Type*} {S : ι → Type*} {G : StrategicGame ι S} {T : ∀ i, Set (S i)}
    (hT : IsRepresentativeSet G T) (i : ι) (x : S i) :
    IsEquivalentStrategy G i x (repOf hT i x).1 :=
  (hT i x).exists.choose_spec.2

theorem eq_repOf {ι : Type*} {S : ι → Type*} {G : StrategicGame ι S} {T : ∀ i, Set (S i)}
    (hT : IsRepresentativeSet G T) {i : ι} {x y : S i} (hy : y ∈ T i)
    (hxy : IsEquivalentStrategy G i x y) : y = (repOf hT i x).1 :=
  (hT i x).unique ⟨hy, hxy⟩ (hT i x).exists.choose_spec

/-- The map between representatives induced by a correspondence. -/
noncomputable def corrMap {X Y : LabeledForm N O} {R : StratRel X Y} (hR : IsCorrespondence X Y R)
    {u : N → O → ℝ} {T : ∀ i, Set (X.form.PureStrategy i)} {T' : ∀ i, Set (Y.form.PureStrategy i)}
    (hT' : IsRepresentativeSet (Y.sGame u) T') (i : N) (x : T i) : T' i :=
  repOf hT' i (hR.total i x.1).choose

theorem corrMap_symm {X Y : LabeledForm N O} {R : StratRel X Y} (hR : IsCorrespondence X Y R)
    {u : N → O → ℝ} {T : ∀ i, Set (X.form.PureStrategy i)} {T' : ∀ i, Set (Y.form.PureStrategy i)}
    (hT : IsRepresentativeSet (X.sGame u) T) (hT' : IsRepresentativeSet (Y.sGame u) T') (i : N)
    (x : T i) : corrMap hR.symm hT i (corrMap hR hT' i x) = x := by
  apply Subtype.ext
  have hx' := (hR.total i x.1).choose_spec
  have hy := repOf_equiv hT' i (hR.total i x.1).choose
  have hx'' := (hR.symm.total i (corrMap hR hT' i x).1).choose_spec
  have key : IsEquivalentStrategy (X.sGame u) i
      (hR.symm.total i (corrMap hR hT' i x).1).choose x.1 :=
    hR.equiv_of u hx'' hx' ((isEquivalentStrategy_equivalence _ i).symm hy)
  exact (eq_repOf hT x.2 key).symm

/-- **Claims 11.2.j-m** (O&R, §11.2, p. 205): the common step. A correspondence of strategies
gives the same reduced strategic form (finitely many players). -/
theorem IsCorrespondence.sameReducedForm [Finite N] {X Y : LabeledForm N O} {R : StratRel X Y}
    (hR : IsCorrespondence X Y R) : SameReducedForm X Y := by
  intro u T T' hT hT'
  refine ⟨fun i => ⟨corrMap hR hT' i, corrMap hR.symm hT i, corrMap_symm hR hT hT' i,
    corrMap_symm hR.symm hT' hT i⟩, fun i a b => ?_⟩
  have key : ∀ a : Profile fun i => ↥(T i),
      lotteryExpect (X.out fun j => (a j).1) (u i) =
        lotteryExpect (Y.out fun j => (corrMap hR hT' j (a j)).1) (u i) := by
    intro a
    have hrel : ∀ j, R j (a j).1 (hR.total j (a j).1).choose :=
      fun j => (hR.total j (a j).1).choose_spec
    rw [hR.out_eq _ _ hrel]
    have hind := indifferent_of_isEquivalentStrategy (Y.sGame u)
      (a := fun j => (hR.total j (a j).1).choose) (b := fun j => (corrMap hR hT' j (a j)).1)
      (fun j => repOf_equiv hT' j _) i
    exact (Y.indifferent_iff u i _ _).mp hind
  change (X.sGame u).pref i _ _ ↔ (Y.sGame u).pref i _ _
  rw [X.sGame_pref, Y.sGame_pref, key a, key b]
  rfl

/-- Having the same reduced strategic form is symmetric. -/
theorem SameReducedForm.symm {X Y : LabeledForm N O} (h : SameReducedForm X Y) :
    SameReducedForm Y X := by
  intro u T T' hT hT'
  obtain ⟨e, he⟩ := h u T' T hT' hT
  refine ⟨fun i => (e i).symm, fun i a b => ?_⟩
  rw [he]
  simp

/-- Having the same reduced strategic form is transitive. -/
theorem SameReducedForm.trans {X Y Z : LabeledForm N O} (h : SameReducedForm X Y)
    (h' : SameReducedForm Y Z) : SameReducedForm X Z := by
  intro u T T'' hT hT''
  obtain ⟨T', hT'⟩ := exists_isRepresentativeSet (Y.sGame u)
  obtain ⟨e, he⟩ := h u T T' hT hT'
  obtain ⟨e', he'⟩ := h' u T' T'' hT' hT''
  exact ⟨fun i => (e i).trans (e' i), fun i a b => (he i a b).trans (he' i _ _)⟩

theorem SameReducedForm.refl [Finite N] (X : LabeledForm N O) : SameReducedForm X X :=
  IsCorrespondence.sameReducedForm (R := fun _ x y => x = y)
    ⟨fun _ x => ⟨x, rfl⟩, fun _ y => ⟨y, rfl⟩, fun s t hst => by rw [funext hst]⟩

/-! ### The engine: two plays related step by step -/

/-- One step of a relation `Q` between the histories of two games played under the profiles
`s`, `s'`: both histories are terminal with the same letter, or one or both players move along
the prescribed action, or both are chance moves with corresponding probabilities. -/
def SimStep (B : ChanceGameForm N A) (B' : ChanceGameForm N A') (s : Profile B.Strategy)
    (s' : Profile B'.Strategy) (lab : List A → O) (lab' : List A' → O)
    (Q : List A → List A' → Prop) (h : List A) (h' : List A') : Prop :=
  (¬ B.form.IsNonterminal h ∧ ¬ B'.form.IsNonterminal h' ∧ lab h = lab' h') ∨
  (∃ hn : B.form.IsNonterminal h, B.form.player h ≠ none ∧
    Q (h ++ [B.form.act (B.fillChance s) h hn]) h') ∨
  (∃ hn' : B'.form.IsNonterminal h', B'.form.player h' ≠ none ∧
    Q h (h' ++ [B'.form.act (B'.fillChance s') h' hn'])) ∨
  (∃ (hn : B.form.IsNonterminal h) (hn' : B'.form.IsNonterminal h'), B.form.player h ≠ none ∧
    B'.form.player h' ≠ none ∧
    Q (h ++ [B.form.act (B.fillChance s) h hn]) (h' ++ [B'.form.act (B'.fillChance s') h' hn'])) ∨
  (∃ (hc : B.IsChanceHistory h) (hc' : B'.IsChanceHistory h') (g : A → A'),
    B'.chance h' hc' = (B.chance h hc).map g ∧
    ∀ a ∈ (B.chance h hc).support, Q (h ++ [a]) (h' ++ [g a]))

/-- **The simulation lemma.** If `Q` relates histories of two finite horizon games and every
related pair takes a `SimStep` within `Q`, then related histories lead to the same lottery of
letters. -/
theorem sim_histLottery (B : ChanceGameForm N A) (B' : ChanceGameForm N A')
    (hB : B.form.HasFiniteHorizon) (hB' : B'.form.HasFiniteHorizon) (s : Profile B.Strategy)
    (s' : Profile B'.Strategy) (lab : List A → O) (lab' : List A' → O)
    (Q : List A → List A' → Prop)
    (hQ : ∀ h h', Q h h' → h ∈ B.form.H ∧ h' ∈ B'.form.H ∧ SimStep B B' s s' lab lab' Q h h')
    {h : List A} {h' : List A'} (hq : Q h h') :
    (B.histLottery s h).map lab = (B'.histLottery s' h').map lab' := by
  have main : ∀ n, ∀ h h', (B.horizonBound - h.length) + (B'.horizonBound - h'.length) < n →
      Q h h' → (B.histLottery s h).map lab = (B'.histLottery s' h').map lab' := by
    intro n
    induction n with
    | zero => intro h h' hn; omega
    | succ n ih =>
      intro h h' hn hq
      obtain ⟨hh, hh', hst⟩ := hQ h h' hq
      have l1 := B.length_le_horizonBound hB hh
      have l2 := B'.length_le_horizonBound hB' hh'
      rcases hst with ⟨t1, t2, hl⟩ | ⟨hn1, hp1, hq1⟩ | ⟨hn1, hp1, hq1⟩ |
          ⟨hn1, hn2, hp1, hp2, hq1⟩ | ⟨hc, hc', g, hg, hq1⟩
      · rw [B.histLottery_of_not_isNonterminal s t1, B'.histLottery_of_not_isNonterminal s' t2,
          PMF.pure_map, PMF.pure_map, hl]
      · obtain ⟨k1, -, -⟩ := hQ _ _ hq1
        have k3 := B.length_le_horizonBound hB k1
        simp only [List.length_append, List.length_singleton] at k3
        rw [B.histLottery_player hB s hn1 hp1]
        exact ih _ _ (by simp only [List.length_append, List.length_singleton]; omega) hq1
      · obtain ⟨-, k2, -⟩ := hQ _ _ hq1
        have k3 := B'.length_le_horizonBound hB' k2
        simp only [List.length_append, List.length_singleton] at k3
        rw [B'.histLottery_player hB' s' hn1 hp1]
        exact ih _ _ (by simp only [List.length_append, List.length_singleton]; omega) hq1
      · obtain ⟨k1, k2, -⟩ := hQ _ _ hq1
        have k3 := B.length_le_horizonBound hB k1
        have k4 := B'.length_le_horizonBound hB' k2
        simp only [List.length_append, List.length_singleton] at k3 k4
        rw [B.histLottery_player hB s hn1 hp1, B'.histLottery_player hB' s' hn2 hp2]
        exact ih _ _ (by simp only [List.length_append, List.length_singleton]; omega) hq1
      · rw [B.histLottery_chance hB s hc, B'.histLottery_chance hB' s' hc', hg, PMF.map_bind,
          PMF.map_bind, PMF.bind_map]
        refine lottery_bind_congr _ fun a ha => ?_
        obtain ⟨k1, k2, -⟩ := hQ _ _ (hq1 a ha)
        have k3 := B.length_le_horizonBound hB k1
        have k4 := B'.length_le_horizonBound hB' k2
        simp only [List.length_append, List.length_singleton] at k3 k4
        simp only [comp_apply]
        exact ih _ _ (by simp only [List.length_append, List.length_singleton]; omega) (hq1 a ha)
  exact main _ h h' (Nat.lt_succ_self _) hq

/-! ### Consistency of a history with a strategy -/

namespace ImperfectGameForm

variable (F : ImperfectGameForm N A)

/-- The history `h` is *consistent* with the strategy `y` of `k`: at every proper initial
segment `p` of `h` after which `k` moves, `y` prescribes the action that `h` takes after `p`. -/
def ConsistentWith {k : N} (y : F.PureStrategy k) (h : List A) : Prop :=
  ∀ p c, p ++ [c] <+: h → MovesAt F.base k p → F.pick y (F.info p) = some c

theorem concat_eq_concat {p h : List A} {c a : A} (e : p ++ [c] = h ++ [a]) : p = h ∧ c = a := by
  obtain ⟨h1, h2⟩ := List.append_inj' e rfl
  exact ⟨h1, List.singleton_injective h2⟩

theorem concat_prefix_concat {p h : List A} {c a : A} (hp : p ++ [c] <+: h ++ [a]) :
    p ++ [c] <+: h ∨ (p = h ∧ c = a) := by
  rcases List.prefix_concat_iff.mp hp with e | e
  · exact Or.inr (concat_eq_concat e)
  · exact Or.inl e

theorem consistentWith_nil {k : N} (y : F.PureStrategy k) : F.ConsistentWith y [] := by
  intro p c hp
  have := hp.length_le
  simp at this

theorem ConsistentWith.append {F : ImperfectGameForm N A} {k : N} {y : F.PureStrategy k}
    {h : List A} (hc : F.ConsistentWith y h) {a : A}
    (ha : MovesAt F.base k h → F.pick y (F.info h) = some a) :
    F.ConsistentWith y (h ++ [a]) := by
  intro p c hp hm
  rcases concat_prefix_concat hp with hp | ⟨rfl, rfl⟩
  · exact hc p c hp hm
  · exact ha hm

end ImperfectGameForm

/-! ### Inflation-deflation -/

/-- **Claim** (O&R, §11.2, p. 206). The principle of *inflation-deflation*: `Γ'` differs from
`Γ` only in that an information set `I` of player `i` in `Γ` is a union of information sets of
`i` in `Γ'` (`info_sub`; elsewhere the information sets agree, `info_eq`) such that any two
histories `h, h'` of `I` in different members of the union have initial segments `p`, `p'` in
one information set of `i` in `Γ'` at which `i`'s actions in `h` and `h'` differ
(`separated`). -/
structure IsInflation (F F' : ImperfectGameForm N A) (i : N) (I : Set (List A)) : Prop where
  /-- The histories, player function and chance moves are the same. -/
  base_eq : F'.base = F.base
  /-- `I` is an information set of `i` in `Γ`. -/
  mem_infoSets : I ∈ F.infoSets i
  /-- Outside `I` the information sets are those of `Γ`. -/
  info_eq : ∀ j h, MovesAt F.base j h → h ∉ I → F'.info h = F.info h
  /-- `I` is a union of information sets of `Γ'`. -/
  info_sub : ∀ h ∈ I, F'.info h ⊆ I
  /-- Histories in different members of the union are separated by an earlier move of `i`. -/
  separated : ∀ h ∈ I, ∀ h' ∈ I, h' ∉ F'.info h → ∃ p c p' c', p ++ [c] <+: h ∧
    p' ++ [c'] <+: h' ∧ MovesAt F.base i p ∧ p' ∈ F'.info p ∧ c ≠ c'

namespace IsInflation

variable {F F' : ImperfectGameForm N A} {i : N} {I : Set (List A)}

theorem movesAt_iff (hinf : IsInflation F F' i I) {k : N} {h : List A} :
    MovesAt F'.base k h ↔ MovesAt F.base k h := by
  rw [hinf.base_eq]

theorem info_subset (hinf : IsInflation F F' i I) {k : N} {h : List A}
    (hm : MovesAt F.base k h) : F'.info h ⊆ F.info h := by
  by_cases hh : h ∈ I
  · rw [F.info_eq_of_mem hinf.mem_infoSets hh]
    exact hinf.info_sub h hh
  · rw [hinf.info_eq k h hm hh]

/-- Two histories of `I` consistent with one strategy of `i` in `Γ'` lie in one information set
of `Γ'`. -/
theorem mem_info_of_consistent (hinf : IsInflation F F' i I) {y : F'.PureStrategy i}
    {g h : List A} (hg : g ∈ I) (hh : h ∈ I) (cg : F'.ConsistentWith y g)
    (ch : F'.ConsistentWith y h) : g ∈ F'.info h := by
  by_contra hgh
  obtain ⟨p, c, p', c', hp, hp', hm, hpp, hne⟩ := hinf.separated h hh g hg hgh
  have hm' : MovesAt F'.base i p := hinf.movesAt_iff.mpr hm
  have e1 := ch p c hp hm'
  have hm'' : MovesAt F'.base i p' := F'.info_movesAt i p hm' p' hpp
  have e2 := cg p' c' hp' hm''
  rw [F'.info_eq i p hm' p' hpp, e1] at e2
  exact hne (Option.some_injective _ e2)

end IsInflation

/-- **Claim** (O&R, §11.2, pp. 205-209: "the four principles … all preserve the reduced
strategic form"). Inflation-deflation preserves the reduced strategic form. -/
theorem claim_11_2_j [Finite N] {F F' : ImperfectGameForm N A} {i : N} {I : Set (List A)}
    (hinf : IsInflation F F' i I) (lab : List A → O) (hF : F.base.form.H.Finite)
    (hF' : F'.base.form.H.Finite) :
    SameReducedForm ⟨A, F, lab, hF⟩ ⟨A, F', lab, hF'⟩ := by
  classical
  have hmov : ∀ {k : N} {h : List A}, MovesAt F'.base k h ↔ MovesAt F.base k h :=
    hinf.movesAt_iff
  have hH : ∀ g, g ∈ F'.base.form.H ↔ g ∈ F.base.form.H := by rw [hinf.base_eq]; simp
  have hnt : ∀ g, F'.base.form.IsNonterminal g ↔ F.base.form.IsNonterminal g := by
    rw [hinf.base_eq]; simp
  have hpl : ∀ g, F'.base.form.player g = F.base.form.player g := by rw [hinf.base_eq]; simp
  -- the strategy of `Γ` built from a strategy of `Γ'`
  let act' : ∀ {k : N} (y : F'.PureStrategy k) (g : List A), MovesAt F.base k g → A :=
    fun y g hg => (y (F'.infoOf (hmov.mpr hg))).1
  have act'_info : ∀ {k : N} (y : F'.PureStrategy k) {g h : List A} (hg : MovesAt F.base k g)
      (hh : MovesAt F.base k h), g ∈ F'.info h → act' y g hg = act' y h hh := by
    intro k y g h hg hh hgh
    have e : F'.infoOf (hmov.mpr hg) = F'.infoOf (hmov.mpr hh) :=
      Subtype.ext (F'.info_eq k h (hmov.mpr hh) g hgh)
    exact congrArg (fun S => (y S).1) e
  have pick'_eq : ∀ {k : N} (y : F'.PureStrategy k) {h : List A} (hh : MovesAt F.base k h),
      F'.pick y (F'.info h) = some (act' y h hh) :=
    fun y h hh => F'.pick_info y (hmov.mpr hh)
  have act'_mem : ∀ {k : N} (y : F'.PureStrategy k) {g : List A} (hg : MovesAt F.base k g),
      g ++ [act' y g hg] ∈ F.base.form.H := by
    intro k y g hg
    exact (hH _).mp (F'.pick_mem y (pick'_eq y hg) (F'.mem_info k g (hmov.mpr hg)))
  -- the relation between strategies
  let R : StratRel (⟨A, F, lab, hF⟩ : LabeledForm N O) ⟨A, F', lab, hF'⟩ := fun k x y =>
    ∀ h, MovesAt F.base k h → (k = i → h ∈ I → F'.ConsistentWith y h) →
      F.pick x (F.info h) = F'.pick y (F'.info h)
  refine IsCorrespondence.sameReducedForm (R := R) ⟨fun k x => ?_, fun k y => ?_, ?_⟩
  · -- from `Γ` to `Γ'`
    refine ⟨fun S => ⟨(x (F.infoOf (hmov.mp S.2.choose_spec.1))).1, fun g hg => ?_⟩, ?_⟩
    · have hS := S.2.choose_spec
      have hsub := hinf.info_subset (hmov.mp hS.1)
      rw [← hS.2] at hg
      exact (hH _).mpr ((x (F.infoOf (hmov.mp hS.1))).2 g (hsub hg))
    · intro h hh _
      rw [F.pick_info x hh]
      have hS : F'.info h ∈ F'.infoSets k := F'.info_mem_infoSets (hmov.mpr hh)
      rw [F'.pick_of_mem _ hS]
      have hg := hS.choose_spec
      have hgh : hS.choose ∈ F.info h := hinf.info_subset hh (F'.choose_mem hS)
      have key : F.infoOf (hmov.mp hS.choose_spec.1) = F.infoOf hh :=
        Subtype.ext (F.info_eq k h hh _ hgh)
      change some (x (F.infoOf hh)).1 = some (x (F.infoOf (hmov.mp hS.choose_spec.1))).1
      rw [key]
  · -- from `Γ'` to `Γ`
    let f : (S : Set (List A)) → S ∈ F.infoSets k → A := fun S hS =>
      if hc : ∃ g ∈ S, F'.ConsistentWith y g then
        act' y hc.choose (F.movesAt_of_mem hS hc.choose_spec.1)
      else act' y hS.choose hS.choose_spec.1
    have hf : ∀ (S : Set (List A)) (hS : S ∈ F.infoSets k),
        ∃ g, ∃ hg : g ∈ S, f S hS = act' y g (F.movesAt_of_mem hS hg) ∧
          ((∃ g ∈ S, F'.ConsistentWith y g) → F'.ConsistentWith y g) := by
      intro S hS
      by_cases hc : ∃ g ∈ S, F'.ConsistentWith y g
      · refine ⟨hc.choose, hc.choose_spec.1, ?_, fun _ => hc.choose_spec.2⟩
        simp only [f, hc, ↓reduceDIte]
      · refine ⟨hS.choose, F.choose_mem hS, ?_, fun h => absurd h hc⟩
        simp only [f, hc, ↓reduceDIte]
    refine ⟨fun S => ⟨f S.1 S.2, fun h hh => ?_⟩, ?_⟩
    · obtain ⟨g, hg, he, -⟩ := hf S.1 S.2
      rw [he]
      have hgm := F.movesAt_of_mem S.2 hg
      have hh' : h ∈ F.info g := by
        rw [F.info_eq_of_mem S.2 hg]
        exact hh
      exact (F.info_actions k g hgm h hh' _).mp (act'_mem y hgm)
    · intro h hh hcons
      have hS : F.info h ∈ F.infoSets k := F.info_mem_infoSets hh
      rw [F.pick_of_mem _ hS, pick'_eq y hh]
      obtain ⟨g, hg, he, hgc⟩ := hf _ hS
      change some (f _ hS) = _
      rw [he]
      congr 1
      refine act'_info y (F.movesAt_of_mem hS hg) hh ?_
      by_cases hI : h ∈ I
      · have hki : k = i := (F.movesAt_of_mem hinf.mem_infoSets hI).unique hh |>.symm
        subst hki
        have hch := hcons rfl hI
        have hgc' := hgc ⟨h, F.mem_info k h hh, hch⟩
        rw [F.info_eq_of_mem hinf.mem_infoSets hI] at hg
        exact hinf.mem_info_of_consistent hg hI hgc' hch
      · rw [hinf.info_eq k h hh hI]
        exact hg
  · -- related profiles give the same lottery of letters
    intro s t hst
    change (F.base.histLottery _ []).map lab = (F'.base.histLottery _ []).map lab
    refine sim_histLottery F.base F'.base
      (LabeledForm.hasFiniteHorizon ⟨A, F, lab, hF⟩)
      (LabeledForm.hasFiniteHorizon ⟨A, F', lab, hF'⟩) _ _ lab lab
      (fun h h' => h' = h ∧ h ∈ F.base.form.H ∧ F'.ConsistentWith (t i) h) ?_
      ⟨rfl, F.base.form.nil_mem, F'.consistentWith_nil _⟩
    intro h h' hq
    obtain ⟨e, hh, hc⟩ := hq
    subst h'
    refine ⟨hh, (hH h).mpr hh, ?_⟩
    by_cases hn : F.base.form.IsNonterminal h
    · by_cases hp : F.base.form.player h = none
      · -- chance
        have hc' : F'.base.IsChanceHistory h := ⟨(hnt h).mpr hn, (hpl h).trans hp⟩
        have key : ∀ (B : ChanceGameForm N A), B = F.base → ∀ hcB : B.IsChanceHistory h,
            B.chance h hcB = F.base.chance h ⟨hn, hp⟩ := by
          rintro _ rfl _
          rfl
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨hn, hp⟩, hc', id, ?_, fun a ha => ?_⟩)))
        · rw [key _ hinf.base_eq hc', PMF.map_id]
        · refine ⟨rfl, F.base.chance_mem h ⟨hn, hp⟩ a ha, hc.append fun hm => ?_⟩
          exact absurd (hm.2.symm.trans ((hpl h).trans hp)) (Option.some_ne_none _)
      · obtain ⟨k, hm⟩ := F.exists_movesAt hn hp
        have hm' := hmov.mpr hm
        have hrel := hst k h hm (fun hki hI => by subst hki; exact hc)
        obtain ⟨c, hpc⟩ : ∃ c, F.pick (s k) (F.info h) = some c :=
          ⟨_, F.pick_info _ hm⟩
        have e1 := F.act_eq_of_pick s hm hpc
        rw [hrel] at hpc
        have e2 := F'.act_eq_of_pick t hm' hpc
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hn, hm'.1, hp, ?_, ?_⟩)))
        · rw [hm'.2]
          exact Option.some_ne_none _
        · rw [e1, e2]
          refine ⟨rfl, ?_, hc.append fun hmi => ?_⟩
          · rw [← e1]
            exact F.base.form.act_mem _ h hn
          · have hki : k = i := hm'.unique hmi
            subst hki
            exact hpc
    · exact Or.inl ⟨hn, fun h' => hn ((hnt h).mp h'), rfl⟩

/-! ### Addition of a superfluous move -/

/-- The history of `Γ` that corresponds to the history `g` of `Γ'` when the move after `h` is
removed: `(h, a, t)` for `g = (h, t)`, and `g` itself for the other histories. -/
def superIns [DecidableEq A] (h : List A) (a : A) (g : List A) : List A :=
  if h <+: g then h ++ a :: g.drop h.length else g

theorem superIns_of_not [DecidableEq A] {h : List A} {a : A} {g : List A} (hg : ¬ h <+: g) :
    superIns h a g = g := by
  simp [superIns, hg]

theorem superIns_append [DecidableEq A] (h : List A) (a : A) (t : List A) :
    superIns h a (h ++ t) = h ++ a :: t := by
  simp [superIns]

theorem superIns_concat [DecidableEq A] {h g : List A} {a c : A} (hg : h <+: g) :
    superIns h a (g ++ [c]) = superIns h a g ++ [c] := by
  obtain ⟨t, rfl⟩ := hg
  rw [List.append_assoc, superIns_append, superIns_append]
  simp

theorem superIns_mem_concat [DecidableEq A] {H : Set (List A)}
    (hpre : ∀ p q : List A, p ++ q ∈ H → p ∈ H) {h : List A} {a : A} (ha : h ++ [a] ∈ H)
    (g : List A) (c : A) : superIns h a (g ++ [c]) ∈ H ↔ superIns h a g ++ [c] ∈ H := by
  by_cases hg : h <+: g
  · rw [superIns_concat hg]
  · rw [superIns_of_not hg]
    by_cases hgc : h <+: g ++ [c]
    · have e : g ++ [c] = h := by
        rcases List.prefix_concat_iff.mp hgc with e | e
        · exact e.symm
        · exact absurd e hg
      have e2 : superIns h a (g ++ [c]) = h ++ [a] := by
        rw [e]
        simpa using superIns_append h a []
      rw [e2, e]
      exact ⟨fun _ => hpre h [a] ha, fun _ => ha⟩
    · rw [superIns_of_not hgc]

variable [DecidableEq A] (F F' : ImperfectGameForm N A) in
/-- **Claim** (O&R, §11.2, pp. 206-207). The principle of *addition of a superfluous move*:
`P(h) = i`, `a ∈ A(h)`, and for every sequence `t` and every `b ∈ A(h)`: `(h, a, t) ∈ H` iff
`(h, b, t) ∈ H`; if `(h, a, t)` is terminal, `(h, a, t)` and `(h, b, t)` have the same letter;
if `(h, a, t)` is nonterminal, it and `(h, b, t)` are in the same information set (or both are
chance histories with the same probabilities). `Γ'` is `Γ` with the move after `h` removed:
`(h, t)` is a history of `Γ'` iff `(h, a, t)` is one of `Γ` (`superIns`), with the player,
information sets, chance probabilities and letters of `(h, a, t)` (items (i)-(v) of the book). -/
structure IsSuperfluous (lab lab' : List A → O) (i : N) (h : List A) (a : A) : Prop where
  /-- `P(h) = i`. -/
  movesAt : MovesAt F.base i h
  /-- `a ∈ A(h)`. -/
  mem : h ++ [a] ∈ F.base.form.H
  /-- `(h, a, t) ∈ H` iff `(h, b, t) ∈ H`. -/
  mem_iff : ∀ b t, h ++ [b] ∈ F.base.form.H →
    (h ++ a :: t ∈ F.base.form.H ↔ h ++ b :: t ∈ F.base.form.H)
  /-- Terminal histories `(h, a, t)` and `(h, b, t)` have the same letter. -/
  lab_eq : ∀ b t, h ++ [b] ∈ F.base.form.H → F.base.form.IsFiniteTerminal (h ++ a :: t) →
    lab (h ++ a :: t) = lab (h ++ b :: t)
  /-- Nonterminal histories `(h, a, t)` and `(h, b, t)` are in one information set. -/
  info_mem : ∀ b t j, h ++ [b] ∈ F.base.form.H → MovesAt F.base j (h ++ a :: t) →
    h ++ b :: t ∈ F.info (h ++ a :: t)
  /-- At chance histories `(h, a, t)` and `(h, b, t)` chance moves with the same
  probabilities. -/
  chance_eq : ∀ b t, h ++ [b] ∈ F.base.form.H → ∀ hc : F.base.IsChanceHistory (h ++ a :: t),
    ∃ hc' : F.base.IsChanceHistory (h ++ b :: t), F.base.chance _ hc' = F.base.chance _ hc
  /-- (i) The histories of `Γ'`. -/
  mem' : ∀ g, g ∈ F'.base.form.H ↔ superIns h a g ∈ F.base.form.H
  /-- (iii) The player function of `Γ'`. -/
  player' : ∀ g, F'.base.form.IsNonterminal g →
    F'.base.form.player g = F.base.form.player (superIns h a g)
  /-- (ii), (iv) The information sets of `Γ'`. -/
  info' : ∀ j g g', MovesAt F'.base j g →
    (g' ∈ F'.info g ↔ MovesAt F'.base j g' ∧ superIns h a g' ∈ F.info (superIns h a g))
  /-- The chance moves of `Γ'`. -/
  chance' : ∀ g (hc' : F'.base.IsChanceHistory g) (hc : F.base.IsChanceHistory (superIns h a g)),
    F'.base.chance g hc' = F.base.chance _ hc
  /-- (v) The letters of `Γ'`. -/
  lab' : ∀ g, F'.base.form.IsFiniteTerminal g → lab' g = lab (superIns h a g)

namespace IsSuperfluous

variable [DecidableEq A] {F F' : ImperfectGameForm N A} {lab lab' : List A → O} {i : N}
  {h : List A} {a : A}

theorem mem_concat_iff (hs : IsSuperfluous F F' lab lab' i h a) (g : List A) (c : A) :
    g ++ [c] ∈ F'.base.form.H ↔ superIns h a g ++ [c] ∈ F.base.form.H := by
  rw [hs.mem']
  exact superIns_mem_concat F.base.form.mem_of_append_mem hs.mem g c

theorem nonterminal_iff (hs : IsSuperfluous F F' lab lab' i h a) (g : List A) :
    F'.base.form.IsNonterminal g ↔ F.base.form.IsNonterminal (superIns h a g) := by
  rw [ExtensiveGameForm.isNonterminal_iff, ExtensiveGameForm.isNonterminal_iff]
  simp only [hs.mem_concat_iff]

theorem movesAt_iff (hs : IsSuperfluous F F' lab lab' i h a) {j : N} (g : List A) :
    MovesAt F'.base j g ↔ MovesAt F.base j (superIns h a g) := by
  constructor
  · intro hm
    exact ⟨(hs.nonterminal_iff g).mp hm.1, (hs.player' g hm.1).symm.trans hm.2⟩
  · intro hm
    have hn := (hs.nonterminal_iff g).mpr hm.1
    exact ⟨hn, (hs.player' g hn).trans hm.2⟩

end IsSuperfluous

/-- **Claim** (O&R, §11.2, pp. 205-209). Addition (or removal) of a superfluous move preserves
the reduced strategic form. -/
theorem claim_11_2_k [Finite N] [DecidableEq A] {F F' : ImperfectGameForm N A}
    {lab lab' : List A → O} {i : N} {h : List A} {a : A}
    (hs : IsSuperfluous F F' lab lab' i h a) (hF : F.base.form.H.Finite)
    (hF' : F'.base.form.H.Finite) :
    SameReducedForm ⟨A, F, lab, hF⟩ ⟨A, F', lab', hF'⟩ := by
  classical
  have hmov : ∀ {k : N} {g : List A}, MovesAt F'.base k g ↔ MovesAt F.base k (superIns h a g) :=
    fun {_ _} => hs.movesAt_iff _
  have hinfo : ∀ {k : N} {g g' : List A}, MovesAt F'.base k g → g' ∈ F'.info g →
      superIns h a g' ∈ F.info (superIns h a g) := fun hm hg => ((hs.info' _ _ _ hm).mp hg).2
  let R : StratRel (⟨A, F, lab, hF⟩ : LabeledForm N O) ⟨A, F', lab', hF'⟩ := fun k x y =>
    ∀ g, MovesAt F'.base k g → F'.pick y (F'.info g) = F.pick x (F.info (superIns h a g))
  refine IsCorrespondence.sameReducedForm (R := R) ⟨fun k x => ?_, fun k y => ?_, ?_⟩
  · -- from `Γ` to `Γ'`
    refine ⟨fun S => ⟨(x (F.infoOf (hmov.mp (F'.choose_mem S.2 |> F'.movesAt_of_mem S.2)))).1,
      fun g hg => ?_⟩, ?_⟩
    · have hS := S.2
      have hg0 := F'.choose_mem hS
      have hm0 := F'.movesAt_of_mem hS hg0
      have hgm := F'.movesAt_of_mem hS hg
      have hgi : g ∈ F'.info S.2.choose := by
        rw [F'.info_eq_of_mem hS hg0]
        exact hg
      have h1 := hinfo hm0 hgi
      have h2 := (x (F.infoOf (hmov.mp hm0))).2 (superIns h a g) h1
      exact (hs.mem_concat_iff g _).mpr h2
    · intro g hg
      have hS : F'.info g ∈ F'.infoSets k := F'.info_mem_infoSets hg
      rw [F'.pick_of_mem _ hS, F.pick_info x (hmov.mp hg)]
      have hg0 := F'.choose_mem hS
      have key : F.infoOf (hmov.mp (F'.movesAt_of_mem hS hg0)) = F.infoOf (hmov.mp hg) :=
        Subtype.ext (F.info_eq k _ (hmov.mp hg) _ (hinfo hg hg0))
      change some (x (F.infoOf (hmov.mp (F'.movesAt_of_mem hS hg0)))).1 = _
      rw [key]
  · -- from `Γ'` to `Γ`
    let act' : ∀ g, MovesAt F'.base k g → A := fun g hg => (y (F'.infoOf hg)).1
    have act'_info : ∀ {g g'} (hg : MovesAt F'.base k g) (hg' : MovesAt F'.base k g'),
        g' ∈ F'.info g → act' g' hg' = act' g hg := by
      intro g g' hg hg' hgg
      have e : F'.infoOf hg' = F'.infoOf hg := Subtype.ext (F'.info_eq k g hg g' hgg)
      exact congrArg (fun S => (y S).1) e
    let f : (S : Set (List A)) → S ∈ F.infoSets k → A := fun S hS =>
      if hc : ∃ g, MovesAt F'.base k g ∧ superIns h a g ∈ S then act' hc.choose hc.choose_spec.1
      else (F.actionsAt_nonempty hS).some
    refine ⟨fun S => ⟨f S.1 S.2, ?_⟩, ?_⟩
    · by_cases hc : ∃ g, MovesAt F'.base k g ∧ superIns h a g ∈ S.1
      · simp only [f, hc, ↓reduceDIte]
        intro g' hg'
        have hm := hc.choose_spec
        have h1 := F'.pick_mem y (F'.pick_info y hm.1) (F'.mem_info k _ hm.1)
        rw [hs.mem_concat_iff] at h1
        have hS := S.2
        have h2 : g' ∈ F.info (superIns h a hc.choose) := by
          rw [F.info_eq_of_mem hS hm.2]
          exact hg'
        exact (F.info_actions k _ (hmov.mp hm.1) g' h2 _).mp h1
      · simp only [f, hc, ↓reduceDIte]
        exact (F.actionsAt_nonempty S.2).some_mem
    · intro g hg
      have hS : F.info (superIns h a g) ∈ F.infoSets k := F.info_mem_infoSets (hmov.mp hg)
      rw [F'.pick_info y hg, F.pick_of_mem _ hS]
      have hc : ∃ g', MovesAt F'.base k g' ∧ superIns h a g' ∈ F.info (superIns h a g) :=
        ⟨g, hg, F.mem_info k _ (hmov.mp hg)⟩
      change some (act' g hg) = some (f _ hS)
      simp only [f, hc, ↓reduceDIte]
      congr 1
      refine (act'_info hg hc.choose_spec.1 ?_).symm
      exact (hs.info' k g _ hg).mpr ⟨hc.choose_spec.1, hc.choose_spec.2⟩
  · -- related profiles give the same lottery of letters
    intro s s' hst
    change (F.base.histLottery _ []).map lab = (F'.base.histLottery _ []).map lab'
    have hpre : ∀ {p q : List A}, p ++ q ∈ F.base.form.H → p ∈ F.base.form.H :=
      fun {p q} hpq => F.base.form.mem_of_append_mem p q hpq
    have hpre' : ∀ {p q : List A}, p ++ q ∈ F'.base.form.H → p ∈ F'.base.form.H :=
      fun {p q} hpq => F'.base.form.mem_of_append_mem p q hpq
    have hnil : ([] : List A) ∈ F'.base.form.H := F'.base.form.nil_mem
    let Q : List A → List A → Prop := fun k g => g ∈ F'.base.form.H ∧ k ∈ F.base.form.H ∧
      ((¬ h <+: g ∧ k = g) ∨ (k = h ∧ g = h) ∨ (∃ b t, g = h ++ t ∧ k = h ++ b :: t))
    -- the successor of an unaffected history
    have succ1 : ∀ g c, ¬ h <+: g → g ++ [c] ∈ F.base.form.H → Q (g ++ [c]) (g ++ [c]) := by
      intro g c hg hgc
      refine ⟨(hs.mem_concat_iff g c).mpr (by rw [superIns_of_not hg]; exact hgc), hgc, ?_⟩
      by_cases hgc' : h <+: g ++ [c]
      · have e : g ++ [c] = h := by
          rcases List.prefix_concat_iff.mp hgc' with e | e
          · exact e.symm
          · exact absurd e hg
        exact Or.inr (Or.inl ⟨e, e⟩)
      · exact Or.inl ⟨hgc', rfl⟩
    refine sim_histLottery F.base F'.base
      (LabeledForm.hasFiniteHorizon ⟨A, F, lab, hF⟩)
      (LabeledForm.hasFiniteHorizon ⟨A, F', lab', hF'⟩) _ _ lab lab' Q ?_
      ⟨hnil, F.base.form.nil_mem, ?_⟩
    · intro k g hq
      obtain ⟨hg, hk, hcase⟩ := hq
      refine ⟨hk, hg, ?_⟩
      rcases hcase with ⟨hng, e⟩ | ⟨e1, e2⟩ | ⟨b, t, rfl, rfl⟩
      · -- an unaffected history
        subst e
        have eins : superIns h a k = k := superIns_of_not hng
        have hnt : F'.base.form.IsNonterminal k ↔ F.base.form.IsNonterminal k := by
          rw [hs.nonterminal_iff, eins]
        by_cases hn : F.base.form.IsNonterminal k
        · by_cases hp : F.base.form.player k = none
          · have hc : F.base.IsChanceHistory k := ⟨hn, hp⟩
            have hc' : F'.base.IsChanceHistory k :=
              ⟨hnt.mpr hn, (hs.player' k (hnt.mpr hn)).trans (by rw [eins]; exact hp)⟩
            have key : ∀ g2 (e : g2 = k) (hc2 : F.base.IsChanceHistory g2),
                F.base.chance g2 hc2 = F.base.chance k hc := by
              rintro _ rfl _
              rfl
            refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hc, hc', id, ?_, fun c hc2 => ?_⟩)))
            · have hcI : F.base.IsChanceHistory (superIns h a k) := by rw [eins]; exact hc
              rw [hs.chance' k hc' hcI, key _ eins, PMF.map_id]
            · exact succ1 k c hng (F.base.chance_mem k hc c hc2)
          · obtain ⟨j, hm⟩ := F.exists_movesAt hn hp
            have hm' : MovesAt F'.base j k := hmov.mpr (by rw [eins]; exact hm)
            have hrel := hst j k hm'
            rw [eins] at hrel
            obtain ⟨c, hpc⟩ : ∃ c, F.pick (s j) (F.info k) = some c := ⟨_, F.pick_info _ hm⟩
            have e1 := F.act_eq_of_pick s hm hpc
            rw [← hrel] at hpc
            have e2 := F'.act_eq_of_pick s' hm' hpc
            refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hn, hm'.1, hp, ?_, ?_⟩)))
            · rw [hm'.2]
              exact Option.some_ne_none _
            · rw [e1, e2]
              refine succ1 k c hng ?_
              rw [← e1]
              exact F.base.form.act_mem _ k hn
        · have hn' : ¬ F'.base.form.IsNonterminal k := fun h' => hn (hnt.mp h')
          exact Or.inl ⟨hn, hn', by rw [hs.lab' k ⟨hg, fun c hc => hn' ⟨hg, c, hc⟩⟩, eins]⟩
      · -- the history `h`: player `i` makes the superfluous move
        rw [e1, e2]
        have hm := hs.movesAt
        refine Or.inr (Or.inl ⟨hm.1, by rw [hm.2]; exact Option.some_ne_none _, ?_⟩)
        refine ⟨e2 ▸ hg, F.base.form.act_mem _ h hm.1, Or.inr (Or.inr ⟨_, [], ?_, rfl⟩)⟩
        simp
      · -- a history `(h, b, t)` after the superfluous move
        have hb : h ++ [b] ∈ F.base.form.H := hpre (q := t) (by simpa using hk)
        have eins : superIns h a (h ++ t) = h ++ a :: t := superIns_append h a t
        have hiff : ∀ t', h ++ a :: t' ∈ F.base.form.H ↔ h ++ b :: t' ∈ F.base.form.H :=
          fun t' => hs.mem_iff b t' hb
        have hntab : F.base.form.IsNonterminal (h ++ a :: t) ↔
            F.base.form.IsNonterminal (h ++ b :: t) := by
          rw [ExtensiveGameForm.isNonterminal_iff, ExtensiveGameForm.isNonterminal_iff]
          refine exists_congr fun c => ?_
          have := hiff (t ++ [c])
          simpa using this
        have hnt : F'.base.form.IsNonterminal (h ++ t) ↔
            F.base.form.IsNonterminal (h ++ b :: t) := by
          rw [hs.nonterminal_iff, eins, hntab]
        have succ3 : ∀ c, h ++ b :: t ++ [c] ∈ F.base.form.H →
            Q (h ++ b :: t ++ [c]) (h ++ t ++ [c]) := by
          intro c hc
          refine ⟨(hs.mem_concat_iff _ c).mpr ?_, hc, Or.inr (Or.inr ⟨b, t ++ [c], by simp,
            by simp⟩)⟩
          rw [eins]
          have := (hiff (t ++ [c])).mpr (by simpa using hc)
          simpa using this
        by_cases hn : F.base.form.IsNonterminal (h ++ b :: t)
        · have hna := hntab.mpr hn
          by_cases hp : F.base.form.player (h ++ a :: t) = none
          · obtain ⟨hcb, hceq⟩ := hs.chance_eq b t hb ⟨hna, hp⟩
            have hc' : F'.base.IsChanceHistory (h ++ t) :=
              ⟨hnt.mpr hn, (hs.player' _ (hnt.mpr hn)).trans (by rw [eins]; exact hp)⟩
            have key : ∀ g2 (e : g2 = h ++ a :: t) (hc2 : F.base.IsChanceHistory g2),
                F.base.chance g2 hc2 = F.base.chance _ ⟨hna, hp⟩ := by
              rintro _ rfl _
              rfl
            refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hcb, hc', id, ?_, fun c hc2 => ?_⟩)))
            · rw [hs.chance' _ hc' (eins ▸ ⟨hna, hp⟩), key _ eins, hceq, PMF.map_id]
            · exact succ3 c (F.base.chance_mem _ hcb c hc2)
          · obtain ⟨j, hm⟩ := F.exists_movesAt hna hp
            have hmb : MovesAt F.base j (h ++ b :: t) :=
              F.info_movesAt j _ hm _ (hs.info_mem b t j hb hm)
            have hm' : MovesAt F'.base j (h ++ t) := hmov.mpr (eins ▸ hm)
            have hrel := hst j _ hm'
            rw [eins, ← F.info_eq j _ hm _ (hs.info_mem b t j hb hm)] at hrel
            obtain ⟨c, hpc⟩ : ∃ c, F.pick (s j) (F.info (h ++ b :: t)) = some c :=
              ⟨_, F.pick_info _ hmb⟩
            have e1 := F.act_eq_of_pick s hmb hpc
            rw [← hrel] at hpc
            have e2 := F'.act_eq_of_pick s' hm' hpc
            refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hn, hm'.1, hmb.2 ▸ Option.some_ne_none _,
              hm'.2 ▸ Option.some_ne_none _, ?_⟩)))
            rw [e1, e2]
            refine succ3 c ?_
            rw [← e1]
            exact F.base.form.act_mem _ _ hn
        · have hn' : ¬ F'.base.form.IsNonterminal (h ++ t) := fun h' => hn (hnt.mp h')
          refine Or.inl ⟨hn, hn', ?_⟩
          rw [hs.lab' _ ⟨hg, fun c hc => hn' ⟨hg, c, hc⟩⟩, eins]
          exact (hs.lab_eq b t hb ⟨(hiff t).mpr hk, fun c hc =>
            hn (hntab.mp ⟨(hiff t).mpr hk, c, hc⟩)⟩).symm
    · by_cases hh : h = []
      · exact Or.inr (Or.inl ⟨hh.symm, hh.symm⟩)
      · refine Or.inl ⟨fun hp => hh (List.prefix_nil.mp hp), rfl⟩

/-! ### Coalescing of moves -/

/-- The actions of `Γ` that an action of the coalesced game stands for: an old action `c` is
`Sum.inl c`; the new action `ab` is `Sum.inr b` (the move `a` followed by `b`). -/
def coalDec (a : A) : A ⊕ A → List A := Sum.elim (fun c => [c]) (fun b => [a, b])

/-- The history of `Γ` that corresponds to a history of the coalesced game. -/
def coalExp (a : A) (g : List (A ⊕ A)) : List A := g.flatMap (coalDec a)

@[simp] theorem coalExp_nil (a : A) : coalExp a [] = [] := rfl

@[simp] theorem coalExp_concat (a : A) (g : List (A ⊕ A)) (x : A ⊕ A) :
    coalExp a (g ++ [x]) = coalExp a g ++ coalDec a x := by
  simp [coalExp]

@[simp] theorem coalDec_inl (a c : A) : coalDec a (Sum.inl c) = [c] := rfl

@[simp] theorem coalDec_inr (a b : A) : coalDec a (Sum.inr b) = [a, b] := rfl

/-- The histories of the coalesced game are well formed: a new action `ab` is taken only after a
history whose image lies in `I`, and the old action `a` never is. -/
def CoalWF (I : Set (List A)) (a : A) (g : List (A ⊕ A)) : Prop :=
  ∀ p x, p ++ [x] <+: g → (coalExp a p ∈ I → x ≠ Sum.inl a) ∧
    (∀ b, x = Sum.inr b → coalExp a p ∈ I)

theorem coalWF_concat {I : Set (List A)} {a : A} {g : List (A ⊕ A)} {x : A ⊕ A} :
    CoalWF I a (g ++ [x]) ↔ CoalWF I a g ∧ (coalExp a g ∈ I → x ≠ Sum.inl a) ∧
      (∀ b, x = Sum.inr b → coalExp a g ∈ I) := by
  constructor
  · intro hw
    refine ⟨fun p y hp => hw p y (hp.trans (List.prefix_append _ _)),
      hw g x List.prefix_rfl⟩
  · rintro ⟨hw, h1, h2⟩ p y hp
    rcases ImperfectGameForm.concat_prefix_concat hp with hp | ⟨rfl, rfl⟩
    · exact hw p y hp
    · exact ⟨h1, h2⟩

variable (F : ImperfectGameForm N A) (F' : ImperfectGameForm N (A ⊕ A)) (lab : List A → O)
  (lab' : List (A ⊕ A) → O) in
/-- **Claim** (O&R, §11.2, pp. 207-208). The principle of *coalescing of moves*: `I` is an
information set of player `i`, `a ∈ A(I)`, and `{(h', a) : h' ∈ I}` is an information set of
`i`. `Γ'` deletes the histories `(h', a)` for `h' ∈ I` and replaces every `(h', a, b, h'')` by
`(h', ab, h'')`, with `ab` a new action (`Sum.inr b`); the information sets, player function,
chance moves and letters change accordingly (all are those of the corresponding history of `Γ`,
`coalExp`). -/
structure IsCoalescing (i : N) (I : Set (List A)) (a : A) : Prop where
  /-- `I` is an information set of `i`. -/
  mem_infoSets : I ∈ F.infoSets i
  /-- `a ∈ A(I)`. -/
  mem_actions : a ∈ F.actionsAt I
  /-- `{(h', a) : h' ∈ I}` is an information set of `i`. -/
  next_infoSets : (fun g => g ++ [a]) '' I ∈ F.infoSets i
  /-- The histories of `Γ'`. -/
  mem' : ∀ g, g ∈ F'.base.form.H ↔ coalExp a g ∈ F.base.form.H ∧ CoalWF I a g
  /-- The player function of `Γ'`. -/
  player' : ∀ g, F'.base.form.IsNonterminal g →
    F'.base.form.player g = F.base.form.player (coalExp a g)
  /-- The information sets of `Γ'`. -/
  info' : ∀ j g g', MovesAt F'.base j g →
    (g' ∈ F'.info g ↔ MovesAt F'.base j g' ∧ coalExp a g' ∈ F.info (coalExp a g))
  /-- The chance moves of `Γ'`. -/
  chance' : ∀ g (hc' : F'.base.IsChanceHistory g) (hc : F.base.IsChanceHistory (coalExp a g)),
    F'.base.chance g hc' = (F.base.chance _ hc).map Sum.inl
  /-- The letters of `Γ'`. -/
  lab_eq : ∀ g, F'.base.form.IsFiniteTerminal g → lab' g = lab (coalExp a g)

namespace IsCoalescing

variable {F : ImperfectGameForm N A} {F' : ImperfectGameForm N (A ⊕ A)} {lab : List A → O}
  {lab' : List (A ⊕ A) → O} {i : N} {I : Set (List A)} {a : A}

theorem mem_concat_iff (hc : IsCoalescing F F' lab lab' i I a) {g : List (A ⊕ A)}
    (hg : g ∈ F'.base.form.H) (x : A ⊕ A) : g ++ [x] ∈ F'.base.form.H ↔
      coalExp a g ++ coalDec a x ∈ F.base.form.H ∧ (coalExp a g ∈ I → x ≠ Sum.inl a) ∧
        (∀ b, x = Sum.inr b → coalExp a g ∈ I) := by
  rw [hc.mem', coalExp_concat, coalWF_concat]
  have hw := ((hc.mem' g).mp hg).2
  tauto

/-- The information set `{(h', a) : h' ∈ I}` is not `I` (the game is finite). -/
theorem next_ne (hc : IsCoalescing F F' lab lab' i I a) (hF : F.base.form.H.Finite) :
    (fun g => g ++ [a]) '' I ≠ I := by
  intro e
  have hne : I.Nonempty := by
    obtain ⟨g, hg, rfl⟩ := hc.mem_infoSets
    exact ⟨g, F.mem_info i g hg⟩
  obtain ⟨h0, hh0⟩ := hne
  have hall : ∀ n, h0 ++ List.replicate n a ∈ I := by
    intro n
    induction n with
    | zero => simpa using hh0
    | succ n ih =>
      have : h0 ++ List.replicate n a ++ [a] ∈ (fun g => g ++ [a]) '' I := ⟨_, ih, rfl⟩
      rw [e] at this
      simpa [List.replicate_succ', List.append_assoc] using this
  have hinj : Injective fun n => h0 ++ List.replicate n a := by
    intro m n hmn
    have := congrArg List.length hmn
    simpa using this
  exact Set.infinite_of_injective_forall_mem hinj
    (fun n => (F.movesAt_of_mem hc.mem_infoSets (hall n)).mem) hF

/-- No history is both in `I` and of the form `(h', a)` with `h' ∈ I`. -/
theorem not_mem_of_mem_next (hc : IsCoalescing F F' lab lab' i I a) (hF : F.base.form.H.Finite)
    {g : List A} (hg : g ∈ (fun g => g ++ [a]) '' I) : g ∉ I := by
  intro hgI
  apply hc.next_ne hF
  rw [← F.info_eq_of_mem hc.next_infoSets hg, F.info_eq_of_mem hc.mem_infoSets hgI]

/-- The image of a history of `Γ'` is never a deleted history `(h', a)`. -/
theorem coalExp_not_mem_next (hc : IsCoalescing F F' lab lab' i I a)
    (hF : F.base.form.H.Finite) {g : List (A ⊕ A)} (hg : g ∈ F'.base.form.H) :
    coalExp a g ∉ (fun g => g ++ [a]) '' I := by
  rintro ⟨h', hh', he⟩
  rcases List.eq_nil_or_concat g with rfl | ⟨p, x, rfl⟩
  · simp at he
  · simp only [List.concat_eq_append] at hg he
    have hp : p ∈ F'.base.form.H := F'.base.form.mem_of_append_mem p [x] hg
    obtain ⟨-, h1, h2⟩ := (hc.mem_concat_iff hp x).mp hg
    rw [coalExp_concat] at he
    rcases x with c | b
    · obtain ⟨e1, e2⟩ := ImperfectGameForm.concat_eq_concat he
      subst e1
      exact h1 hh' (by rw [e2])
    · have he' : h' ++ [a] = coalExp a p ++ [a] ++ [b] := by simpa using he
      obtain ⟨e1, e2⟩ := ImperfectGameForm.concat_eq_concat he'
      subst e2
      exact hc.not_mem_of_mem_next hF ⟨_, h2 _ rfl, e1.symm⟩ (e1 ▸ hh')

theorem nonterminal_iff (hc : IsCoalescing F F' lab lab' i I a) {g : List (A ⊕ A)}
    (hg : g ∈ F'.base.form.H) :
    F'.base.form.IsNonterminal g ↔ F.base.form.IsNonterminal (coalExp a g) := by
  rw [ExtensiveGameForm.isNonterminal_iff, ExtensiveGameForm.isNonterminal_iff]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨h1, -, -⟩ := (hc.mem_concat_iff hg x).mp hx
    rcases x with c | b
    · exact ⟨c, h1⟩
    · exact ⟨a, F.base.form.mem_of_append_mem _ [b] (by simpa using h1)⟩
  · rintro ⟨c, hcm⟩
    by_cases hca : coalExp a g ∈ I ∧ c = a
    · obtain ⟨hI, e⟩ := hca
      have hJ : coalExp a g ++ [a] ∈ (fun g => g ++ [a]) '' I := ⟨_, hI, rfl⟩
      obtain ⟨b, hb⟩ := (F.movesAt_of_mem hc.next_infoSets hJ).1.2
      refine ⟨Sum.inr b, (hc.mem_concat_iff hg _).mpr ⟨by simpa using hb, fun _ => by simp,
        fun _ _ => hI⟩⟩
    · refine ⟨Sum.inl c, (hc.mem_concat_iff hg _).mpr ⟨by simpa using hcm, fun hI e => ?_,
        fun _ e => by simp at e⟩⟩
      exact hca ⟨hI, Sum.inl_injective e⟩

theorem movesAt_iff (hc : IsCoalescing F F' lab lab' i I a) {j : N} {g : List (A ⊕ A)}
    (hg : g ∈ F'.base.form.H) : MovesAt F'.base j g ↔ MovesAt F.base j (coalExp a g) := by
  constructor
  · intro hm
    exact ⟨(hc.nonterminal_iff hg).mp hm.1, (hc.player' g hm.1).symm.trans hm.2⟩
  · intro hm
    have hn := (hc.nonterminal_iff hg).mpr hm.1
    exact ⟨hn, (hc.player' g hn).trans hm.2⟩

end IsCoalescing

/-- **Claim** (O&R, §11.2, pp. 205-209). Coalescing of moves preserves the reduced strategic
form. -/
theorem claim_11_2_l [Finite N] {F : ImperfectGameForm N A} {F' : ImperfectGameForm N (A ⊕ A)}
    {lab : List A → O} {lab' : List (A ⊕ A) → O} {i : N} {I : Set (List A)} {a : A}
    (hc : IsCoalescing F F' lab lab' i I a) (hF : F.base.form.H.Finite)
    (hF' : F'.base.form.H.Finite) :
    SameReducedForm ⟨A, F, lab, hF⟩ ⟨A ⊕ A, F', lab', hF'⟩ := by
  classical
  set J : Set (List A) := (fun g => g ++ [a]) '' I with hJdef
  have hJ : J ∈ F.infoSets i := hc.next_infoSets
  have hmov : ∀ {k g}, MovesAt F'.base k g → MovesAt F.base k (coalExp a g) :=
    fun hm => (hc.movesAt_iff hm.mem).mp hm
  have hki : ∀ {k g}, MovesAt F.base k g → g ∈ I → k = i :=
    fun hm hI => hm.unique (F.movesAt_of_mem hc.mem_infoSets hI)
  have hIiff : ∀ {k g g'}, MovesAt F.base k g → g' ∈ F.info g → (g' ∈ I ↔ g ∈ I) := by
    intro k g g' hm hg'
    constructor
    · intro hI
      rw [← F.info_eq_of_mem hc.mem_infoSets hI, F.info_eq k g hm g' hg']
      exact F.mem_info k g hm
    · intro hI
      rw [F.info_eq_of_mem hc.mem_infoSets hI] at hg'
      exact hg'
  have hinfo : ∀ {k g g'}, MovesAt F'.base k g → g' ∈ F'.info g →
      coalExp a g' ∈ F.info (coalExp a g) := fun hm hg => ((hc.info' _ _ _ hm).mp hg).2
  have hpickJ : ∀ {k} (x : F.PureStrategy k) {g}, MovesAt F.base k g → g ∈ I →
      ∃ b, F.pick x J = some b ∧ ∀ g' ∈ I, g' ++ [a, b] ∈ F.base.form.H := by
    intro k x g hm hI
    have hJk : J ∈ F.infoSets k := (hki hm hI) ▸ hJ
    refine ⟨_, F.pick_of_mem x hJk, fun g' hg' => ?_⟩
    have := (x ⟨J, hJk⟩).2 (g' ++ [a]) ⟨g', hg', rfl⟩
    simpa using this
  let R : StratRel (⟨A, F, lab, hF⟩ : LabeledForm N O) ⟨A ⊕ A, F', lab', hF'⟩ := fun k x y =>
    ∀ g, MovesAt F'.base k g → (F'.pick y (F'.info g)).map (coalDec a) =
      if coalExp a g ∈ I ∧ F.pick x (F.info (coalExp a g)) = some a
      then (F.pick x J).map (fun b => [a, b])
      else (F.pick x (F.info (coalExp a g))).map (fun c => [c])
  refine IsCorrespondence.sameReducedForm (R := R) ⟨fun k x => ?_, fun k y => ?_, ?_⟩
  · -- from `Γ` to `Γ'`
    let c0 : List (A ⊕ A) → A := fun g => (F.pick x (F.info (coalExp a g))).getD a
    have hc0 : ∀ {g}, MovesAt F'.base k g → F.pick x (F.info (coalExp a g)) = some (c0 g) := by
      intro g hg
      simp only [c0, F.pick_info x (hmov hg), Option.getD_some]
    have hc0eq : ∀ {g g'}, MovesAt F'.base k g → g' ∈ F'.info g → c0 g' = c0 g := by
      intro g g' hg hg'
      simp only [c0, F.info_eq k _ (hmov hg) _ (hinfo hg hg')]
    let act : List (A ⊕ A) → A ⊕ A := fun g =>
      if coalExp a g ∈ I ∧ c0 g = a then Sum.inr ((F.pick x J).getD a) else Sum.inl (c0 g)
    have hacteq : ∀ {g g'}, MovesAt F'.base k g → g' ∈ F'.info g → act g' = act g := by
      intro g g' hg hg'
      simp only [act, hc0eq hg hg', hIiff (hmov hg) (hinfo hg hg')]
    have hactmem : ∀ {g}, MovesAt F'.base k g → g ++ [act g] ∈ F'.base.form.H := by
      intro g hg
      refine (hc.mem_concat_iff hg.mem _).mpr ?_
      by_cases hif : coalExp a g ∈ I ∧ c0 g = a
      · obtain ⟨b, hb, hbm⟩ := hpickJ x (hmov hg) hif.1
        have hact : act g = Sum.inr b := by
          simp only [act, hif, and_self, ↓reduceIte, hb, Option.getD_some]
        rw [hact]
        exact ⟨by simpa using hbm _ hif.1, fun _ e => Sum.inr_ne_inl e, fun _ _ => hif.1⟩
      · have hact : act g = Sum.inl (c0 g) := by simp only [act, hif, ↓reduceIte]
        rw [hact, coalDec_inl]
        refine ⟨F.pick_mem x (hc0 hg) (F.mem_info k _ (hmov hg)), fun hI e => ?_,
          fun _ e => Sum.inl_ne_inr e |>.elim⟩
        exact hif ⟨hI, Sum.inl_injective e⟩
    refine ⟨fun S => ⟨act S.2.choose, fun g hg => ?_⟩, ?_⟩
    · have hS := S.2
      have hg0 := S.2.choose_spec.1
      have hgS : g ∈ F'.info S.2.choose := by
        rw [S.2.choose_spec.2]
        exact hg
      rw [← hacteq hg0 hgS]
      exact hactmem (F'.movesAt_of_mem hS hg)
    · intro g hg
      have hS : F'.info g ∈ F'.infoSets k := F'.info_mem_infoSets hg
      rw [F'.pick_of_mem _ hS]
      change some (coalDec a (act hS.choose)) = _
      rw [hacteq hg (F'.choose_mem hS), hc0 hg]
      by_cases hif : coalExp a g ∈ I ∧ c0 g = a
      · obtain ⟨b, hb, -⟩ := hpickJ x (hmov hg) hif.1
        simp only [act, hif, and_self, ↓reduceIte, hb, Option.getD_some, coalDec_inr,
          Option.map_some]
      · have hif' : ¬ (coalExp a g ∈ I ∧ some (c0 g) = some a) := by
          rw [Option.some_inj]
          exact hif
        simp only [act, hif, hif', ↓reduceIte, coalDec_inl, Option.map_some]
  · -- from `Γ'` to `Γ`
    have hpy : ∀ {g}, MovesAt F'.base k g → ∃ x0, F'.pick y (F'.info g) = some x0 :=
      fun hg => ⟨_, F'.pick_info y hg⟩
    have hpyeq : ∀ {g g'}, MovesAt F'.base k g → g' ∈ F'.info g →
        F'.pick y (F'.info g') = F'.pick y (F'.info g) := by
      intro g g' hg hg'
      rw [F'.info_eq k g hg g' hg']
    have hpymem : ∀ {g x0}, MovesAt F'.base k g → F'.pick y (F'.info g) = some x0 →
        g ++ [x0] ∈ F'.base.form.H :=
      fun hg hx => F'.pick_mem y hx (F'.mem_info k _ hg)
    let f : (S : Set (List A)) → S ∈ F.infoSets k → A := fun S hS =>
      if S = J then
        (if hcj : ∃ b g, MovesAt F'.base k g ∧ coalExp a g ∈ I ∧
            F'.pick y (F'.info g) = some (Sum.inr b) then hcj.choose
          else (F.actionsAt_nonempty hS).some)
      else
        (if hc2 : ∃ x0 g, MovesAt F'.base k g ∧ coalExp a g ∈ S ∧
            F'.pick y (F'.info g) = some x0 then Sum.elim id (fun _ => a) hc2.choose
          else (F.actionsAt_nonempty hS).some)
    have hfmem : ∀ S (hS : S ∈ F.infoSets k), f S hS ∈ F.actionsAt S := by
      intro S hS
      by_cases hSJ : S = J
      · subst hSJ
        by_cases hcj : ∃ b g, MovesAt F'.base k g ∧ coalExp a g ∈ I ∧
            F'.pick y (F'.info g) = some (Sum.inr b)
        · simp only [f, hcj, ↓reduceIte, ↓reduceDIte]
          obtain ⟨g, hg, hI, hpg⟩ := hcj.choose_spec
          have h1 := hpymem hg hpg
          obtain ⟨h2, -, -⟩ := (hc.mem_concat_iff hg.mem _).mp h1
          have hgJ : coalExp a g ++ [a] ∈ J := ⟨_, hI, rfl⟩
          have hm := F.movesAt_of_mem hJ hgJ
          intro h' hh'
          rw [← F.info_eq_of_mem hJ hgJ] at hh'
          exact (F.info_actions i _ hm h' hh' _).mp (by simpa using h2)
        · simp only [f, hcj, ↓reduceIte, ↓reduceDIte]
          exact (F.actionsAt_nonempty hS).some_mem
      · by_cases hc2 : ∃ x0 g, MovesAt F'.base k g ∧ coalExp a g ∈ S ∧
            F'.pick y (F'.info g) = some x0
        · simp only [f, hSJ, hc2, ↓reduceIte, ↓reduceDIte]
          obtain ⟨g, hg, hgS, hpg⟩ := hc2.choose_spec
          have h1 := hpymem hg hpg
          obtain ⟨h2, -, -⟩ := (hc.mem_concat_iff hg.mem _).mp h1
          have hm := hmov hg
          intro h' hh'
          rw [← F.info_eq_of_mem hS hgS] at hh'
          refine (F.info_actions k _ hm h' hh' _).mp ?_
          generalize hc2.choose = x0 at h2 ⊢
          rcases x0 with c | b
          · simpa using h2
          · exact F.base.form.mem_of_append_mem _ [b] (by simpa using h2)
        · simp only [f, hSJ, hc2, ↓reduceIte, ↓reduceDIte]
          exact (F.actionsAt_nonempty hS).some_mem
    let xs : F.PureStrategy k := F.mkStrategy
      (fun S => if hS : S ∈ F.infoSets k then f S hS else a)
      (fun S hS => by simp only [hS, ↓reduceDIte]; exact hfmem S hS)
    refine ⟨xs, ?_⟩
    intro g hg
    have hgm := hmov hg
    have hS : F.info (coalExp a g) ∈ F.infoSets k := F.info_mem_infoSets hgm
    have hSJ : F.info (coalExp a g) ≠ J := by
      intro e
      have := F.mem_info k _ hgm
      rw [e] at this
      exact hc.coalExp_not_mem_next hF hg.mem this
    obtain ⟨x0, hx0⟩ := hpy hg
    have hc2 : ∃ x0 g', MovesAt F'.base k g' ∧ coalExp a g' ∈ F.info (coalExp a g) ∧
        F'.pick y (F'.info g') = some x0 := ⟨x0, g, hg, F.mem_info k _ hgm, hx0⟩
    have hval : F.pick xs (F.info (coalExp a g)) = some (Sum.elim id (fun _ => a) x0) := by
      rw [F.pick_mkStrategy _ _ hS]
      simp only [hS, ↓reduceDIte, f, hSJ, ↓reduceIte, hc2]
      obtain ⟨g', hg', hgS, hpg⟩ := hc2.choose_spec
      have hgg : g' ∈ F'.info g := (hc.info' k g g' hg).mpr ⟨hg', hgS⟩
      rw [hpyeq hg hgg, hx0] at hpg
      rw [Option.some_injective _ hpg]
    have hxm := hpymem hg hx0
    obtain ⟨-, hw1, hw2⟩ := (hc.mem_concat_iff hg.mem _).mp hxm
    rw [hx0, hval]
    rcases x0 with c | b
    · have hif : ¬ (coalExp a g ∈ I ∧ some c = some a) := by
        rintro ⟨hI, e⟩
        exact hw1 hI (by rw [Option.some_injective _ e])
      simp only [Option.map_some, coalDec_inl, Sum.elim_inl, id]
      exact (ite_eq_right_iff.mpr fun h => (hif h).elim).symm
    · have hI := hw2 b rfl
      have hJk : J ∈ F.infoSets k := (hki hgm hI) ▸ hJ
      have hcj : ∃ b g, MovesAt F'.base k g ∧ coalExp a g ∈ I ∧
          F'.pick y (F'.info g) = some (Sum.inr b) := ⟨b, g, hg, hI, hx0⟩
      have hb : F.pick xs J = some b := by
        rw [F.pick_mkStrategy _ _ hJk]
        simp only [hJk, ↓reduceDIte, f, ↓reduceIte, hcj]
        obtain ⟨g', hg', hgI, hpg⟩ := hcj.choose_spec
        have hgg : g' ∈ F'.info g := by
          refine (hc.info' k g g' hg).mpr ⟨hg', ?_⟩
          rw [F.info_eq_of_mem hc.mem_infoSets hI]
          exact hgI
        rw [hpyeq hg hgg, hx0] at hpg
        rw [Sum.inr_injective (Option.some_injective _ hpg)]
      simp only [Option.map_some, coalDec_inr, Sum.elim_inr]
      split_ifs with h1
      · rw [hb]
        rfl
      · exact (h1 (by simp [hI])).elim
  · -- related profiles give the same lottery of letters
    intro s s' hst
    change (F.base.histLottery _ []).map lab = (F'.base.histLottery _ []).map lab'
    let act' : (p : List (A ⊕ A)) → F'.base.form.IsNonterminal p → A ⊕ A :=
      fun p hp => F'.base.form.act (F'.base.fillChance (F'.toHistProfile s')) p hp
    let Q : List A → List (A ⊕ A) → Prop := fun k g => g ∈ F'.base.form.H ∧
      k ∈ F.base.form.H ∧ (k = coalExp a g ∨ ∃ p b, ∃ hp : MovesAt F'.base i p,
        g = p ++ [Sum.inr b] ∧ act' p hp.1 = Sum.inr b ∧ k = coalExp a p ++ [a])
    refine sim_histLottery F.base F'.base
      (LabeledForm.hasFiniteHorizon ⟨A, F, lab, hF⟩)
      (LabeledForm.hasFiniteHorizon ⟨A ⊕ A, F', lab', hF'⟩) _ _ lab lab' Q ?_
      ⟨(hc.mem' []).mpr ⟨F.base.form.nil_mem, fun p x hp => by simpa using hp.length_le⟩,
        F.base.form.nil_mem, Or.inl rfl⟩
    intro k g hq
    obtain ⟨hg, hk, hcase⟩ := hq
    refine ⟨hk, hg, ?_⟩
    rcases hcase with e | ⟨p, b, hp, e1, hact, e2⟩
    · subst e
      have hnt := hc.nonterminal_iff hg
      by_cases hn : F.base.form.IsNonterminal (coalExp a g)
      · have hn' := hnt.mpr hn
        by_cases hp : F.base.form.player (coalExp a g) = none
        · -- chance
          have hch : F.base.IsChanceHistory (coalExp a g) := ⟨hn, hp⟩
          have hch' : F'.base.IsChanceHistory g := ⟨hn', (hc.player' g hn').trans hp⟩
          refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hch, hch', Sum.inl, hc.chance' g hch' hch,
            fun c hcs => ?_⟩)))
          have hcm := F.base.chance_mem _ hch c hcs
          refine ⟨(hc.mem_concat_iff hg _).mpr ⟨by simpa using hcm, fun hI => ?_,
            fun _ e => (Sum.inl_ne_inr e).elim⟩, hcm, Or.inl (by simp)⟩
          have hmi := F.movesAt_of_mem hc.mem_infoSets hI
          exact (Option.some_ne_none _ (hmi.2.symm.trans hp)).elim
        · -- a player moves
          obtain ⟨j, hm⟩ := F.exists_movesAt hn hp
          have hm' : MovesAt F'.base j g := (hc.movesAt_iff hg).mpr hm
          have hrel := hst j g hm'
          rw [F'.pick_act s' hm', F.pick_act s hm] at hrel
          have hmemA := F.base.form.act_mem (F.base.fillChance (F.toHistProfile s)) _ hn
          have hmemB := F'.base.form.act_mem (F'.base.fillChance (F'.toHistProfile s')) _ hn'
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hn, hn', hp, hm'.2 ▸ Option.some_ne_none _,
            hmemB, hmemA, ?_⟩)))
          generalize hx : F'.base.form.act (F'.base.fillChance (F'.toHistProfile s')) g hn' = x
            at hrel hmemB
          rcases x with c | b
          · by_cases hif : coalExp a g ∈ I ∧
                some (F.base.form.act (F.base.fillChance (F.toHistProfile s)) _ hn) = some a
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hif)] at hrel
              obtain ⟨b', hb', -⟩ := hpickJ (s j) hm hif.1
              rw [hb'] at hrel
              simp at hrel
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hif)] at hrel
              simp only [Option.map_some, coalDec_inl, Option.some_inj,
                List.cons.injEq, and_true] at hrel
              left
              rw [hrel]
              simp
          · by_cases hif : coalExp a g ∈ I ∧
                some (F.base.form.act (F.base.fillChance (F.toHistProfile s)) _ hn) = some a
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hif)] at hrel
              have hia := Option.some_injective _ hif.2
              right
              have hji : j = i := hki hm hif.1
              subst hji
              exact ⟨g, b, hm', rfl, hx, by rw [hia]⟩
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hif)] at hrel
              simp at hrel
      · refine Or.inl ⟨hn, fun h' => hn (hnt.mp h'), ?_⟩
        exact (hc.lab_eq g ⟨hg, fun c hc' => hn (hnt.mp ⟨hg, c, hc'⟩)⟩).symm
    · -- the second half of a coalesced move: `i` plays `b` at `(h', a)`
      subst e1
      subst e2
      have hpm : p ∈ F'.base.form.H := F'.base.form.mem_of_append_mem p _ hg
      obtain ⟨hpb, -, hw2⟩ := (hc.mem_concat_iff hpm _).mp hg
      have hI := hw2 b rfl
      have hJm : coalExp a p ++ [a] ∈ J := ⟨_, hI, rfl⟩
      have hmJ := F.movesAt_of_mem hJ hJm
      have hrel := hst i p hp
      rw [F'.pick_act s' hp] at hrel
      change (some (act' p hp.1)).map (coalDec a) = _ at hrel
      rw [hact, F.pick_act s (hmov hp)] at hrel
      by_cases hif : coalExp a p ∈ I ∧
          some (F.base.form.act (F.base.fillChance (F.toHistProfile s)) _ (hmov hp).1) = some a
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hif)] at hrel
        have hJinfo : F.info (coalExp a p ++ [a]) = J := F.info_eq_of_mem hJ hJm
        rw [← hJinfo, F.pick_act s hmJ] at hrel
        simp only [Option.map_some, coalDec_inr, Option.some_inj, List.cons.injEq,
          true_and, and_true] at hrel
        refine Or.inr (Or.inl ⟨hmJ.1, hmJ.2 ▸ Option.some_ne_none _, ?_⟩)
        rw [← hrel]
        refine ⟨hg, by simpa using hpb, Or.inl (by simp)⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hif)] at hrel
        simp at hrel

/-! ### Interchange of moves -/

/-- `(b, a, t)` for a list `(a, b, t)`; shorter lists unchanged. -/
def swap2 : List A → List A
  | x :: y :: t => y :: x :: t
  | r => r

theorem swap2_concat {r : List A} (hr : 2 ≤ r.length) (c : A) :
    swap2 (r ++ [c]) = swap2 r ++ [c] := by
  match r, hr with
  | x :: y :: t, _ => rfl

theorem swap2_swap2 (r : List A) : swap2 (swap2 r) = r := by
  match r with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

/-- The history of `Γ` corresponding to the history `g` of the game with interchanged moves:
`(h', a, b, t) ↦ (h', b, a, t)` for `h'` in the list `H0` (the book's `H'`). -/
def interSw [DecidableEq A] (H0 : List (List A)) (g : List A) : List A :=
  match H0.find? (fun h0 => decide (h0 <+: g)) with
  | some h0 => h0 ++ swap2 (g.drop h0.length)
  | none => g

/-- The histories `(h', b)` with `h' ∈ H0` (where `i` moves after the interchange). -/
abbrev InterMid (H0 : List (List A)) (g : List A) : Prop := g ≠ [] ∧ g.dropLast ∈ H0

theorem interMid_iff {H0 : List (List A)} {g : List A} :
    InterMid H0 g ↔ ∃ h0 ∈ H0, ∃ c, g = h0 ++ [c] := by
  constructor
  · rintro ⟨hne, hmem⟩
    exact ⟨_, hmem, g.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  · rintro ⟨h0, hh0, c, rfl⟩
    exact ⟨by simp, by simpa using hh0⟩

/-- `H0` has no member that is a proper initial segment of another. -/
def PrefixFree (H0 : List (List A)) : Prop := ∀ h1 ∈ H0, ∀ h2 ∈ H0, h1 <+: h2 → h1 = h2

theorem interSw_of_mem [DecidableEq A] {H0 : List (List A)} (hpf : PrefixFree H0)
    {h0 : List A} (hh0 : h0 ∈ H0) (r : List A) : interSw H0 (h0 ++ r) = h0 ++ swap2 r := by
  unfold interSw
  cases hf : H0.find? (fun h1 => decide (h1 <+: h0 ++ r)) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf h0 hh0)
  | some h1 =>
    have hm := List.mem_of_find?_eq_some hf
    have hp : h1 <+: h0 ++ r := by simpa using List.find?_some hf
    have e : h1 = h0 := by
      rcases le_total h1.length h0.length with hl | hl
      · exact hpf h1 hm h0 hh0 (List.prefix_of_prefix_length_le hp (List.prefix_append h0 r) hl)
      · exact (hpf h0 hh0 h1 hm
          (List.prefix_of_prefix_length_le (List.prefix_append h0 r) hp hl)).symm
    subst e
    simp

theorem interSw_of_not [DecidableEq A] {H0 : List (List A)} {g : List A}
    (hg : ∀ h0 ∈ H0, ¬ h0 <+: g) : interSw H0 g = g := by
  unfold interSw
  cases hf : H0.find? (fun h1 => decide (h1 <+: g)) with
  | none => rfl
  | some h1 =>
    have hm := List.mem_of_find?_eq_some hf
    have hp : h1 <+: g := by simpa using List.find?_some hf
    exact absurd hp (hg h1 hm)

/-- An *ordinary* history of the game with interchanged moves: neither a history `h'` of `H0`
(where `j` now moves) nor a history `(h', b)` (where `i` now moves). -/
def InterOrd (H0 : List (List A)) (g : List A) : Prop := g ∉ H0 ∧ ¬ InterMid H0 g

theorem interSw_concat [DecidableEq A] {H0 : List (List A)} (hpf : PrefixFree H0)
    {g : List A} (hg : InterOrd H0 g) (c : A) :
    interSw H0 (g ++ [c]) = interSw H0 g ++ [c] := by
  by_cases hex : ∃ h0 ∈ H0, h0 <+: g
  · obtain ⟨h0, hh0, r, rfl⟩ := hex
    have hr : 2 ≤ r.length := by
      match r with
      | [] => exact absurd (by simpa using hh0) hg.1
      | [x] => exact absurd (interMid_iff.mpr ⟨h0, hh0, x, rfl⟩) hg.2
      | _ :: _ :: _ => simp
    rw [List.append_assoc, interSw_of_mem hpf hh0, interSw_of_mem hpf hh0, swap2_concat hr,
      List.append_assoc]
  · simp only [not_exists, not_and] at hex
    rw [interSw_of_not hex]
    by_cases hex' : ∃ h0 ∈ H0, h0 <+: g ++ [c]
    · obtain ⟨h0, hh0, hp⟩ := hex'
      have e : h0 = g ++ [c] := by
        rcases List.prefix_concat_iff.mp hp with e | e
        · exact e
        · exact absurd e (hex h0 hh0)
      rw [← List.append_nil (g ++ [c]), ← e, interSw_of_mem hpf hh0]
      rfl
    · simp only [not_exists, not_and] at hex'
      rw [interSw_of_not hex']

/-- The history of `Γ` whose information set the history `g` of the game with interchanged
moves belongs to: `hj` (in `Iⱼ`) for `g ∈ H0`, `hi` (in `Iᵢ`) for `g = (h', b)`, and the
corresponding history `interSw H0 g` otherwise. -/
def interRep [DecidableEq A] (H0 : List (List A)) (hi hj g : List A) : List A :=
  if g ∈ H0 then hj else if InterMid H0 g then hi else interSw H0 g

variable [DecidableEq A] (F F' : ImperfectGameForm N A) (lab lab' : List A → O) in
/-- **Claim** (O&R, §11.2, p. 208). The principle of *interchange of moves*: `H0` (the book's
`H'`) is a set of histories in the information set `Iᵢ = info hi` of player `i`, and after every
`h' ∈ H0` player `j ≠ i` moves at the information set `Iⱼ = info hj`, not informed of `i`'s
action (`(h', a) ∈ Iⱼ`). `Γ'` replaces every `(h', a, b, t)` by `(h', b, a, t)` (`interSw`):
`j` moves after `h'`, `i` after `(h', b)`; the information set `Iᵢ` becomes
`(Iᵢ \ H0) ∪ {(h', b)}` and `Iⱼ` becomes `(Iⱼ \ H'') ∪ H0`, every other information set, the
chance moves and the letters are carried over (`rep` gives the history of `Γ` whose
information set a history of `Γ'` belongs to). -/
structure IsInterchange (i j : N) (hi hj : List A) (H0 : List (List A)) : Prop where
  /-- `j ≠ i`. -/
  ne : i ≠ j
  /-- `hi` is a history of `i`. -/
  movesAt_i : MovesAt F.base i hi
  /-- `hj` is a history of `j`. -/
  movesAt_j : MovesAt F.base j hj
  /-- `H0 ⊆ Iᵢ`. -/
  sub : ∀ h0 ∈ H0, h0 ∈ F.info hi
  /-- `(h', a) ∈ Iⱼ` for `h' ∈ H0`. -/
  next : ∀ h0 ∈ H0, ∀ c, h0 ++ [c] ∈ F.base.form.H → h0 ++ [c] ∈ F.info hj
  /-- No history of `H0` is a proper initial segment of another. -/
  prefixFree : PrefixFree H0
  /-- The histories of `Γ'`. -/
  mem' : ∀ g, g ∈ F'.base.form.H ↔ (¬ InterMid H0 g ∧ interSw H0 g ∈ F.base.form.H) ∨
    ∃ h0 ∈ H0, ∃ b c, g = h0 ++ [b] ∧ h0 ++ [c, b] ∈ F.base.form.H
  /-- The player function of `Γ'`. -/
  player' : ∀ g, F'.base.form.IsNonterminal g → F'.base.form.player g =
    if g ∈ H0 then some j else if InterMid H0 g then some i else F.base.form.player (interSw H0 g)
  /-- The information sets of `Γ'`. -/
  info' : ∀ k g g', MovesAt F'.base k g → (g' ∈ F'.info g ↔ MovesAt F'.base k g' ∧
    interRep H0 hi hj g' ∈ F.info (interRep H0 hi hj g))
  /-- The chance moves of `Γ'`. -/
  chance' : ∀ g (hc' : F'.base.IsChanceHistory g) (hc : F.base.IsChanceHistory (interSw H0 g)),
    F'.base.chance g hc' = F.base.chance _ hc
  /-- The letters of `Γ'`. -/
  lab_eq : ∀ g, F'.base.form.IsFiniteTerminal g → lab' g = lab (interSw H0 g)

/-- Strategies of two game forms whose information sets correspond through a map `ρ` of
histories (with the same available actions) correspond: every strategy of either form has a
partner prescribing the same actions at corresponding information sets. -/
theorem relabel_total {F F' : ImperfectGameForm N A} (ρ : List A → List A)
    (hmov : ∀ {k g}, MovesAt F'.base k g → MovesAt F.base k (ρ g))
    (hact : ∀ {k g}, MovesAt F'.base k g →
      ∀ c, g ++ [c] ∈ F'.base.form.H ↔ ρ g ++ [c] ∈ F.base.form.H)
    (hinfo : ∀ {k g g'}, MovesAt F'.base k g →
      (g' ∈ F'.info g ↔ MovesAt F'.base k g' ∧ ρ g' ∈ F.info (ρ g))) (k : N) :
    (∀ x : F.PureStrategy k, ∃ y : F'.PureStrategy k,
      ∀ g, MovesAt F'.base k g → F'.pick y (F'.info g) = F.pick x (F.info (ρ g))) ∧
    (∀ y : F'.PureStrategy k, ∃ x : F.PureStrategy k,
      ∀ g, MovesAt F'.base k g → F'.pick y (F'.info g) = F.pick x (F.info (ρ g))) := by
  classical
  constructor
  · intro x
    refine ⟨fun S => ⟨(x (F.infoOf (hmov (F'.movesAt_of_mem S.2 (F'.choose_mem S.2))))).1,
      fun g hg => ?_⟩, ?_⟩
    · have hS := S.2
      have hg0 := F'.choose_mem hS
      have hm0 := F'.movesAt_of_mem hS hg0
      have hgi : g ∈ F'.info S.2.choose := by
        rw [F'.info_eq_of_mem hS hg0]
        exact hg
      have h1 := ((hinfo hm0).mp hgi)
      have h2 := (x (F.infoOf (hmov hm0))).2 (ρ g) h1.2
      exact (hact h1.1 _).mpr h2
    · intro g hg
      have hS : F'.info g ∈ F'.infoSets k := F'.info_mem_infoSets hg
      rw [F'.pick_of_mem _ hS, F.pick_info x (hmov hg)]
      have hg0 := F'.choose_mem hS
      have key : F.infoOf (hmov (F'.movesAt_of_mem hS hg0)) = F.infoOf (hmov hg) :=
        Subtype.ext (F.info_eq k _ (hmov hg) _ ((hinfo hg).mp hg0).2)
      change some (x (F.infoOf (hmov (F'.movesAt_of_mem hS hg0)))).1 = _
      rw [key]
  · intro y
    let act' : ∀ g, MovesAt F'.base k g → A := fun g hg => (y (F'.infoOf hg)).1
    have act'_info : ∀ {g g'} (hg : MovesAt F'.base k g) (hg' : MovesAt F'.base k g'),
        g' ∈ F'.info g → act' g' hg' = act' g hg := by
      intro g g' hg hg' hgg
      have e : F'.infoOf hg' = F'.infoOf hg := Subtype.ext (F'.info_eq k g hg g' hgg)
      exact congrArg (fun S => (y S).1) e
    let f : (S : Set (List A)) → S ∈ F.infoSets k → A := fun S hS =>
      if hc : ∃ g, MovesAt F'.base k g ∧ ρ g ∈ S then act' hc.choose hc.choose_spec.1
      else (F.actionsAt_nonempty hS).some
    refine ⟨fun S => ⟨f S.1 S.2, ?_⟩, ?_⟩
    · by_cases hc : ∃ g, MovesAt F'.base k g ∧ ρ g ∈ S.1
      · simp only [f, hc, ↓reduceDIte]
        intro g' hg'
        have hm := hc.choose_spec
        have h1 := F'.pick_mem y (F'.pick_info y hm.1) (F'.mem_info k _ hm.1)
        rw [hact hm.1] at h1
        have hS := S.2
        have h2 : g' ∈ F.info (ρ hc.choose) := by
          rw [F.info_eq_of_mem hS hm.2]
          exact hg'
        exact (F.info_actions k _ (hmov hm.1) g' h2 _).mp h1
      · simp only [f, hc, ↓reduceDIte]
        exact (F.actionsAt_nonempty S.2).some_mem
    · intro g hg
      have hS : F.info (ρ g) ∈ F.infoSets k := F.info_mem_infoSets (hmov hg)
      rw [F'.pick_info y hg, F.pick_of_mem _ hS]
      have hc : ∃ g', MovesAt F'.base k g' ∧ ρ g' ∈ F.info (ρ g) :=
        ⟨g, hg, F.mem_info k _ (hmov hg)⟩
      change some (act' g hg) = some (f _ hS)
      simp only [f, hc, ↓reduceDIte]
      congr 1
      exact (act'_info hg hc.choose_spec.1 ((hinfo hg).mpr hc.choose_spec)).symm

namespace IsInterchange

variable [DecidableEq A] {F F' : ImperfectGameForm N A} {lab lab' : List A → O} {i j : N}
  {hi hj : List A} {H0 : List (List A)}

theorem not_mid_of_mem (hx : IsInterchange F F' lab lab' i j hi hj H0) {h0 : List A}
    (hh0 : h0 ∈ H0) : ¬ InterMid H0 h0 := by
  rw [interMid_iff]
  rintro ⟨h1, hh1, c, rfl⟩
  have := hx.prefixFree h1 hh1 _ hh0 (List.prefix_append _ _)
  simpa using congrArg List.length this

theorem movesAt_of_mem (hx : IsInterchange F F' lab lab' i j hi hj H0) {h0 : List A}
    (hh0 : h0 ∈ H0) : MovesAt F.base i h0 :=
  F.info_movesAt i hi hx.movesAt_i h0 (hx.sub h0 hh0)

theorem mem_ord (hx : IsInterchange F F' lab lab' i j hi hj H0) {g : List A}
    (hg : ¬ InterMid H0 g) : g ∈ F'.base.form.H ↔ interSw H0 g ∈ F.base.form.H := by
  rw [hx.mem']
  constructor
  · rintro (⟨-, h⟩ | ⟨h0, hh0, b, c, rfl, -⟩)
    · exact h
    · exact absurd (interMid_iff.mpr ⟨h0, hh0, b, rfl⟩) hg
  · exact fun h => Or.inl ⟨hg, h⟩

theorem mem_ord_concat (hx : IsInterchange F F' lab lab' i j hi hj H0) {g : List A}
    (hg : InterOrd H0 g) (c : A) :
    g ++ [c] ∈ F'.base.form.H ↔ interSw H0 g ++ [c] ∈ F.base.form.H := by
  have hmid : ¬ InterMid H0 (g ++ [c]) := by
    rw [interMid_iff]
    rintro ⟨h0, hh0, b, e⟩
    obtain ⟨rfl, -⟩ := ImperfectGameForm.concat_eq_concat e
    exact hg.1 hh0
  rw [hx.mem_ord hmid, interSw_concat hx.prefixFree hg]

theorem mem_mid (hx : IsInterchange F F' lab lab' i j hi hj H0) {h0 : List A} (hh0 : h0 ∈ H0)
    (b : A) : h0 ++ [b] ∈ F'.base.form.H ↔ ∃ c, h0 ++ [c, b] ∈ F.base.form.H := by
  rw [hx.mem']
  constructor
  · rintro (⟨hm, -⟩ | ⟨h1, hh1, b', c, e, hc⟩)
    · exact absurd (interMid_iff.mpr ⟨h0, hh0, b, rfl⟩) hm
    · obtain ⟨rfl, rfl⟩ := ImperfectGameForm.concat_eq_concat e
      exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    exact Or.inr ⟨h0, hh0, b, c, rfl, hc⟩

theorem mem_after (hx : IsInterchange F F' lab lab' i j hi hj H0) {h0 : List A} (hh0 : h0 ∈ H0)
    (b c : A) : h0 ++ [b, c] ∈ F'.base.form.H ↔ h0 ++ [c, b] ∈ F.base.form.H := by
  have hnm : h0 ++ [b] ∉ H0 := fun h => by
    have := hx.prefixFree h0 hh0 _ h (List.prefix_append _ _)
    simpa using congrArg List.length this
  have hmid : ¬ InterMid H0 (h0 ++ [b, c]) := by
    rw [interMid_iff]
    rintro ⟨h1, hh1, d, e⟩
    have e' : h0 ++ [b] ++ [c] = h1 ++ [d] := by simpa using e
    obtain ⟨rfl, -⟩ := ImperfectGameForm.concat_eq_concat e'
    exact hnm hh1
  rw [hx.mem_ord hmid, interSw_of_mem hx.prefixFree hh0]
  rfl

theorem ord_of_mid_concat (hx : IsInterchange F F' lab lab' i j hi hj H0) {h0 : List A}
    (hh0 : h0 ∈ H0) (b c : A) : InterOrd H0 (h0 ++ [b, c]) := by
  constructor
  · intro h
    have := hx.prefixFree h0 hh0 _ h (List.prefix_append _ _)
    simpa using congrArg List.length this
  · rw [interMid_iff]
    rintro ⟨h1, hh1, d, e⟩
    have e' : h0 ++ [b] ++ [c] = h1 ++ [d] := by simpa using e
    obtain ⟨rfl, -⟩ := ImperfectGameForm.concat_eq_concat e'
    have := hx.prefixFree h0 hh0 _ hh1 (List.prefix_append _ _)
    simpa using congrArg List.length this

theorem movesAt_ord (hx : IsInterchange F F' lab lab' i j hi hj H0) {k : N} {g : List A}
    (hg : InterOrd H0 g) : MovesAt F'.base k g ↔ MovesAt F.base k (interSw H0 g) := by
  have hnt : F'.base.form.IsNonterminal g ↔ F.base.form.IsNonterminal (interSw H0 g) := by
    unfold ExtensiveGameForm.IsNonterminal
    rw [hx.mem_ord hg.2]
    simp only [hx.mem_ord_concat hg]
  have hpl : F'.base.form.IsNonterminal g →
      F'.base.form.player g = F.base.form.player (interSw H0 g) := by
    intro hn
    rw [hx.player' g hn]
    simp [hg.1, hg.2]
  constructor
  · intro hm
    exact ⟨hnt.mp hm.1, (hpl hm.1).symm.trans hm.2⟩
  · intro hm
    exact ⟨hnt.mpr hm.1, (hpl (hnt.mpr hm.1)).trans hm.2⟩

theorem movesAt_h0 (hx : IsInterchange F F' lab lab' i j hi hj H0) {h0 : List A}
    (hh0 : h0 ∈ H0) : MovesAt F'.base j h0 := by
  have hm := hx.movesAt_of_mem hh0
  obtain ⟨c, hc⟩ := hm.1.2
  have hcj := hx.next h0 hh0 c hc
  obtain ⟨b, hb⟩ := (F.info_movesAt j hj hx.movesAt_j _ hcj).1.2
  have hn : F'.base.form.IsNonterminal h0 :=
    ⟨(hx.mem_ord (hx.not_mid_of_mem hh0)).mpr (by
      rw [← List.append_nil h0, interSw_of_mem hx.prefixFree hh0]
      simpa [swap2] using hm.1.1), b, (hx.mem_mid hh0 b).mpr ⟨c, by simpa using hb⟩⟩
  refine ⟨hn, ?_⟩
  rw [hx.player' h0 hn]
  simp [hh0]

theorem movesAt_mid (hx : IsInterchange F F' lab lab' i j hi hj H0) {h0 : List A}
    (hh0 : h0 ∈ H0) {b : A} (hb : h0 ++ [b] ∈ F'.base.form.H) :
    MovesAt F'.base i (h0 ++ [b]) := by
  obtain ⟨c, hc⟩ := (hx.mem_mid hh0 b).mp hb
  have hn : F'.base.form.IsNonterminal (h0 ++ [b]) :=
    ⟨hb, c, by
      have := (hx.mem_after hh0 b c).mpr hc
      simpa using this⟩
  refine ⟨hn, ?_⟩
  have hnm : h0 ++ [b] ∉ H0 := fun h => by
    have := hx.prefixFree h0 hh0 _ h (List.prefix_append _ _)
    simpa using congrArg List.length this
  rw [hx.player' _ hn]
  simp [hnm, hh0]

/-- The histories of `Γ'` at which a player moves and their representatives in `Γ`. -/
theorem movesAt_rep (hx : IsInterchange F F' lab lab' i j hi hj H0) {k : N} {g : List A}
    (hm : MovesAt F'.base k g) : MovesAt F.base k (interRep H0 hi hj g) ∧
      ∀ c, g ++ [c] ∈ F'.base.form.H ↔ interRep H0 hi hj g ++ [c] ∈ F.base.form.H := by
  by_cases hg0 : g ∈ H0
  · have hk : k = j := hm.unique (hx.movesAt_h0 hg0)
    subst hk
    have hrep : interRep H0 hi hj g = hj := by simp [interRep, hg0]
    rw [hrep]
    refine ⟨hx.movesAt_j, fun b => ?_⟩
    rw [hx.mem_mid hg0]
    obtain ⟨c, hc⟩ := (hx.movesAt_of_mem hg0).1.2
    constructor
    · rintro ⟨c', hc'⟩
      have hc'm : g ++ [c'] ∈ F.base.form.H :=
        F.base.form.mem_of_append_mem _ [b] (by simpa using hc')
      exact (F.info_actions _ hj hx.movesAt_j _ (hx.next g hg0 c' hc'm) b).mpr
        (by simpa using hc')
    · intro hb
      exact ⟨c, by simpa using (F.info_actions _ hj hx.movesAt_j _ (hx.next g hg0 c hc) b).mp hb⟩
  · by_cases hmid : InterMid H0 g
    · obtain ⟨h0, hh0, b, rfl⟩ := interMid_iff.mp hmid
      have hk : k = i := hm.unique (hx.movesAt_mid hh0 hm.mem)
      subst hk
      have hrep : interRep H0 hi hj (h0 ++ [b]) = hi := by simp [interRep, hg0, hh0]
      rw [hrep]
      refine ⟨hx.movesAt_i, fun c => ?_⟩
      have e : h0 ++ [b] ++ [c] = h0 ++ [b, c] := by simp
      rw [e, hx.mem_after hh0]
      obtain ⟨c', hc'⟩ := (hx.mem_mid hh0 b).mp hm.mem
      have hinf := hx.sub h0 hh0
      rw [F.info_actions k hi hx.movesAt_i h0 hinf c]
      constructor
      · intro h
        exact F.base.form.mem_of_append_mem _ [b] (by simpa using h)
      · intro h
        have h1 := hx.next h0 hh0 c h
        have h2 := hx.next h0 hh0 c' (F.base.form.mem_of_append_mem _ [b] (by simpa using hc'))
        have := (F.info_actions j hj hx.movesAt_j _ h1 b).mp
          ((F.info_actions j hj hx.movesAt_j _ h2 b).mpr (by simpa using hc'))
        simpa using this
    · have hord : InterOrd H0 g := ⟨hg0, hmid⟩
      have hrep : interRep H0 hi hj g = interSw H0 g := by simp [interRep, hg0, hmid]
      rw [hrep]
      exact ⟨(hx.movesAt_ord hord).mp hm, fun c => hx.mem_ord_concat hord c⟩

end IsInterchange

/-- **Claim** (O&R, §11.2, pp. 205-209). Interchange of moves preserves the reduced strategic
form. -/
theorem claim_11_2_m [Finite N] [DecidableEq A] {F F' : ImperfectGameForm N A}
    {lab lab' : List A → O} {i j : N} {hi hj : List A} {H0 : List (List A)}
    (hx : IsInterchange F F' lab lab' i j hi hj H0) (hF : F.base.form.H.Finite)
    (hF' : F'.base.form.H.Finite) :
    SameReducedForm ⟨A, F, lab, hF⟩ ⟨A, F', lab', hF'⟩ := by
  classical
  have htot := relabel_total (F := F) (F' := F') (interRep H0 hi hj)
    (fun hm => (hx.movesAt_rep hm).1) (fun hm => (hx.movesAt_rep hm).2)
    (fun hm => hx.info' _ _ _ hm)
  let R : StratRel (⟨A, F, lab, hF⟩ : LabeledForm N O) ⟨A, F', lab', hF'⟩ := fun k x y =>
    ∀ g, MovesAt F'.base k g → F'.pick y (F'.info g) = F.pick x (F.info (interRep H0 hi hj g))
  refine IsCorrespondence.sameReducedForm (R := R)
    ⟨fun k x => (htot k).1 x, fun k y => (htot k).2 y, ?_⟩
  intro s s' hst
  change (F.base.histLottery _ []).map lab = (F'.base.histLottery _ []).map lab'
  have hrep0 : ∀ {h0}, h0 ∈ H0 → interRep H0 hi hj h0 = hj := fun hh0 => by
    simp [interRep, hh0]
  have hnm : ∀ {h0}, h0 ∈ H0 → ∀ b, h0 ++ [b] ∉ H0 := fun hh0 b h => by
    have := hx.prefixFree _ hh0 _ h (List.prefix_append _ _)
    simpa using congrArg List.length this
  have hrep1 : ∀ {h0}, h0 ∈ H0 → ∀ b, interRep H0 hi hj (h0 ++ [b]) = hi := fun hh0 b => by
    simp [interRep, hnm hh0 b, hh0]
  have hrepo : ∀ {g}, InterOrd H0 g → interRep H0 hi hj g = interSw H0 g := fun hg => by
    simp [interRep, hg.1, hg.2]
  have hinfoi : ∀ {h0}, h0 ∈ H0 → F.info h0 = F.info hi := fun hh0 =>
    F.info_eq i hi hx.movesAt_i _ (hx.sub _ hh0)
  have hpl0 : ∀ {h0}, h0 ∈ H0 → interSw H0 h0 = h0 := fun {h0} hh0 => by
    rw [← List.append_nil h0, interSw_of_mem hx.prefixFree hh0]
    rfl
  let pi := F.pick (s i) (F.info hi)
  let pj := F.pick (s j) (F.info hj)
  let Q : List A → List A → Prop := fun k g => g ∈ F'.base.form.H ∧ k ∈ F.base.form.H ∧
    ((InterOrd H0 g ∧ k = interSw H0 g) ∨ (g ∈ H0 ∧ k = g) ∨
      (∃ h0 ∈ H0, ∃ c, g = h0 ∧ k = h0 ++ [c] ∧ pi = some c) ∨
      (∃ h0 ∈ H0, ∃ c b, g = h0 ++ [b] ∧ k = h0 ++ [c] ∧ pi = some c ∧ pj = some b) ∨
      (∃ h0 ∈ H0, ∃ c b, g = h0 ++ [b] ∧ k = h0 ++ [c, b] ∧ pi = some c))
  have succ1 : ∀ g c, InterOrd H0 g → g ++ [c] ∈ F'.base.form.H →
      Q (interSw H0 g ++ [c]) (g ++ [c]) := by
    intro g c hg hgc
    refine ⟨hgc, (hx.mem_ord_concat hg c).mp hgc, ?_⟩
    by_cases h0 : g ++ [c] ∈ H0
    · refine Or.inr (Or.inl ⟨h0, ?_⟩)
      rw [← interSw_concat hx.prefixFree hg, hpl0 h0]
    · refine Or.inl ⟨⟨h0, fun hm => ?_⟩, (interSw_concat hx.prefixFree hg c).symm⟩
      obtain ⟨h1, hh1, d, e⟩ := interMid_iff.mp hm
      obtain ⟨rfl, -⟩ := ImperfectGameForm.concat_eq_concat e
      exact hg.1 hh1
  have hnil : ([] : List A) ∈ F'.base.form.H := F'.base.form.nil_mem
  refine sim_histLottery F.base F'.base
    (LabeledForm.hasFiniteHorizon ⟨A, F, lab, hF⟩)
    (LabeledForm.hasFiniteHorizon ⟨A, F', lab', hF'⟩) _ _ lab lab' Q ?_
    ⟨hnil, F.base.form.nil_mem, ?_⟩
  · intro k g hq
    obtain ⟨hg, hk, hcase⟩ := hq
    refine ⟨hk, hg, ?_⟩
    rcases hcase with ⟨hord, e⟩ | ⟨hg0, e⟩ | ⟨h0, hh0, c, e1, e2, hpi⟩ |
        ⟨h0, hh0, c, b, e1, e2, hpi, hpj⟩ | ⟨h0, hh0, c, b, e1, e2, hpi⟩
    · -- an ordinary history
      subst e
      have hnt : F'.base.form.IsNonterminal g ↔ F.base.form.IsNonterminal (interSw H0 g) := by
        unfold ExtensiveGameForm.IsNonterminal
        rw [hx.mem_ord hord.2]
        simp only [hx.mem_ord_concat hord]
      by_cases hn : F.base.form.IsNonterminal (interSw H0 g)
      · have hn' := hnt.mpr hn
        have hpl : F'.base.form.player g = F.base.form.player (interSw H0 g) := by
          rw [hx.player' g hn']
          simp [hord.1, hord.2]
        by_cases hp : F.base.form.player (interSw H0 g) = none
        · have hch : F.base.IsChanceHistory (interSw H0 g) := ⟨hn, hp⟩
          have hch' : F'.base.IsChanceHistory g := ⟨hn', hpl.trans hp⟩
          refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hch, hch', id, ?_, fun c hcs => ?_⟩)))
          · rw [hx.chance' g hch' hch, PMF.map_id]
          · have hcm := F.base.chance_mem _ hch c hcs
            exact succ1 g c hord ((hx.mem_ord_concat hord c).mpr hcm)
        · obtain ⟨k, hm⟩ := F.exists_movesAt hn hp
          have hm' : MovesAt F'.base k g := (hx.movesAt_ord hord).mpr hm
          have hrel := hst k g hm'
          rw [hrepo hord] at hrel
          obtain ⟨c, hpc⟩ : ∃ c, F.pick (s k) (F.info (interSw H0 g)) = some c :=
            ⟨_, F.pick_info _ hm⟩
          have e1 := F.act_eq_of_pick s hm hpc
          rw [← hrel] at hpc
          have e2 := F'.act_eq_of_pick s' hm' hpc
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hn, hn', hp, hm'.2 ▸ Option.some_ne_none _,
            ?_⟩)))
          rw [e1, e2]
          refine succ1 g c hord ?_
          rw [← e2]
          exact F'.base.form.act_mem _ g hn'
      · have hn' : ¬ F'.base.form.IsNonterminal g := fun h' => hn (hnt.mp h')
        exact Or.inl ⟨hn, hn', (hx.lab_eq g ⟨hg, fun c hc => hn' ⟨hg, c, hc⟩⟩).symm⟩
    · -- `h' ∈ H0`: player `i` moves in `Γ`
      subst e
      have hm := hx.movesAt_of_mem hg0
      obtain ⟨c, hpc⟩ : ∃ c, F.pick (s i) (F.info k) = some c := ⟨_, F.pick_info _ hm⟩
      have e1 := F.act_eq_of_pick s hm hpc
      rw [hinfoi hg0] at hpc
      refine Or.inr (Or.inl ⟨hm.1, hm.2 ▸ Option.some_ne_none _, ?_⟩)
      rw [e1]
      refine ⟨hg, ?_, Or.inr (Or.inr (Or.inl ⟨k, hg0, c, rfl, rfl, hpc⟩))⟩
      rw [← e1]
      exact F.base.form.act_mem _ k hm.1
    · -- `(h', a)` against `h'`: player `j` moves in `Γ'`
      subst g k
      have hm' := hx.movesAt_h0 hh0
      have hrel := hst j _ hm'
      rw [hrep0 hh0] at hrel
      obtain ⟨b, hpb⟩ : ∃ b, F'.pick (s' j) (F'.info h0) = some b := ⟨_, F'.pick_info _ hm'⟩
      have e2 := F'.act_eq_of_pick s' hm' hpb
      rw [hrel] at hpb
      refine Or.inr (Or.inr (Or.inl ⟨hm'.1, hm'.2 ▸ Option.some_ne_none _, ?_⟩))
      rw [e2]
      refine ⟨?_, hk, Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, hh0, c, b, rfl, rfl, hpi, hpb⟩)))⟩
      rw [← e2]
      exact F'.base.form.act_mem _ h0 hm'.1
    · -- `(h', a)` against `(h', b)`: player `j` moves in `Γ`
      subst e1 e2
      have hmj : MovesAt F.base j (h0 ++ [c]) :=
        F.info_movesAt j hj hx.movesAt_j _ (hx.next h0 hh0 c hk)
      have hinfoj : F.info (h0 ++ [c]) = F.info hj :=
        F.info_eq j hj hx.movesAt_j _ (hx.next h0 hh0 c hk)
      obtain ⟨b', hpb⟩ : ∃ b', F.pick (s j) (F.info (h0 ++ [c])) = some b' :=
        ⟨_, F.pick_info _ hmj⟩
      have e1 := F.act_eq_of_pick s hmj hpb
      rw [hinfoj] at hpb
      have hbb : b' = b := Option.some_injective _ (hpb.symm.trans hpj)
      subst hbb
      refine Or.inr (Or.inl ⟨hmj.1, hmj.2 ▸ Option.some_ne_none _, ?_⟩)
      rw [e1]
      refine ⟨hg, ?_, Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, hh0, c, b', rfl, by simp, hpi⟩)))⟩
      rw [← e1]
      exact F.base.form.act_mem _ _ hmj.1
    · -- `(h', a, b)` against `(h', b)`: player `i` moves in `Γ'`
      subst e1 e2
      have hm' := hx.movesAt_mid hh0 hg
      have hrel := hst i _ hm'
      rw [hrep1 hh0] at hrel
      obtain ⟨c', hpc⟩ : ∃ c', F'.pick (s' i) (F'.info (h0 ++ [b])) = some c' :=
        ⟨_, F'.pick_info _ hm'⟩
      have e2 := F'.act_eq_of_pick s' hm' hpc
      rw [hrel] at hpc
      have hcc : c' = c := Option.some_injective _ (hpc.symm.trans hpi)
      subst hcc
      refine Or.inr (Or.inr (Or.inl ⟨hm'.1, hm'.2 ▸ Option.some_ne_none _, ?_⟩))
      rw [e2]
      have hmem : h0 ++ [b] ++ [c'] ∈ F'.base.form.H := by
        rw [← e2]
        exact F'.base.form.act_mem _ _ hm'.1
      refine ⟨hmem, hk, Or.inl ⟨?_, ?_⟩⟩
      · have := hx.ord_of_mid_concat hh0 b c'
        simpa using this
      · have e3 : h0 ++ [b] ++ [c'] = h0 ++ [b, c'] := by simp
        rw [e3, interSw_of_mem hx.prefixFree hh0]
        rfl
  · by_cases h0 : ([] : List A) ∈ H0
    · exact Or.inr (Or.inl ⟨h0, rfl⟩)
    · refine Or.inl ⟨⟨h0, fun hm => hm.1 rfl⟩, ?_⟩
      rw [interSw_of_not]
      intro h1 hh1 hp
      rw [List.prefix_nil.mp hp] at hh1
      exact h0 hh1

/-! ### The equivalence generated by the four principles -/

/-- One application of one of the four principles of Thompson (O&R, §11.2): `Y` is obtained from
`X` by inflation-deflation, by removing a superfluous move, by coalescing two moves, or by
interchanging two moves. -/
def PrincipleStep (X Y : LabeledForm.{u} N O) : Prop :=
  (∃ (A : Type u) (F F' : ImperfectGameForm N A) (lab : List A → O)
    (hF : F.base.form.H.Finite) (hF' : F'.base.form.H.Finite) (i : N) (I : Set (List A)),
    IsInflation F F' i I ∧ X = ⟨A, F, lab, hF⟩ ∧ Y = ⟨A, F', lab, hF'⟩) ∨
  (∃ (A : Type u) (_ : DecidableEq A) (F F' : ImperfectGameForm N A) (lab lab' : List A → O)
    (hF : F.base.form.H.Finite) (hF' : F'.base.form.H.Finite) (i : N) (h : List A) (a : A),
    IsSuperfluous F F' lab lab' i h a ∧ X = ⟨A, F, lab, hF⟩ ∧ Y = ⟨A, F', lab', hF'⟩) ∨
  (∃ (A : Type u) (F : ImperfectGameForm N A) (F' : ImperfectGameForm N (A ⊕ A))
    (lab : List A → O) (lab' : List (A ⊕ A) → O) (hF : F.base.form.H.Finite)
    (hF' : F'.base.form.H.Finite) (i : N) (I : Set (List A)) (a : A),
    IsCoalescing F F' lab lab' i I a ∧ X = ⟨A, F, lab, hF⟩ ∧ Y = ⟨A ⊕ A, F', lab', hF'⟩) ∨
  (∃ (A : Type u) (_ : DecidableEq A) (F F' : ImperfectGameForm N A) (lab lab' : List A → O)
    (hF : F.base.form.H.Finite) (hF' : F'.base.form.H.Finite) (i j : N) (hi hj : List A)
    (H0 : List (List A)),
    IsInterchange F F' lab lab' i j hi hj H0 ∧ X = ⟨A, F, lab, hF⟩ ∧ Y = ⟨A, F', lab', hF'⟩)

/-- **Claims 11.2.b, d, f, h** (O&R, §11.2, pp. 205-208). Two games are *equivalent according
to the principles* if one is obtained from the other by a finite sequence of the four
transformations (in either direction): the equivalence relation generated by `PrincipleStep`. -/
def Equivalent (X Y : LabeledForm.{u} N O) : Prop := Relation.EqvGen PrincipleStep X Y

theorem PrincipleStep.sameReducedForm [Finite N] {X Y : LabeledForm.{u} N O}
    (h : PrincipleStep X Y) : SameReducedForm X Y := by
  rcases h with ⟨A, F, F', lab, hF, hF', i, I, hs, rfl, rfl⟩ |
      ⟨A, _, F, F', lab, lab', hF, hF', i, h, a, hs, rfl, rfl⟩ |
      ⟨A, F, F', lab, lab', hF, hF', i, I, a, hs, rfl, rfl⟩ |
      ⟨A, _, F, F', lab, lab', hF, hF', i, j, hi, hj, H0, hs, rfl, rfl⟩
  · exact claim_11_2_j hs lab hF hF'
  · exact claim_11_2_k hs hF hF'
  · exact claim_11_2_l hs hF hF'
  · exact claim_11_2_m hs hF hF'

/-- **Claims 11.2.j-m** (O&R, §11.2, pp. 205 and 209; Thompson 1952). Games that are equivalent
according to the four principles have the same reduced strategic form (finitely many
players). -/
theorem Equivalent.sameReducedForm [Finite N] {X Y : LabeledForm.{u} N O} (h : Equivalent X Y) :
    SameReducedForm X Y := by
  induction h with
  | rel x y hxy => exact hxy.sameReducedForm
  | refl x => exact SameReducedForm.refl x
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- No information set contains a history `h` and a proper continuation `(h, t)` (Thompson's
standing assumption, O&R p. 209). -/
def NoSubhistoryInfo (F : ImperfectGameForm N A) : Prop :=
  ∀ i h t, t ≠ [] → MovesAt F.base i h → h ++ t ∉ F.info h

/-- **Claim** (O&R, §11.2, p. 209; Thompson 1952): the converse, stated as a proposition. Any two
finite games in which no information set contains a history and one of its subhistories and
which have the same reduced strategic form are equivalent according to the four principles.
O&R: "We are not aware of any elegant proof of this result." Not proved here (OPEN). -/
def ThompsonConverse (N O : Type*) [Finite N] : Prop :=
  ∀ X Y : LabeledForm.{u} N O, NoSubhistoryInfo X.form → NoSubhistoryInfo Y.form →
    SameReducedForm X Y → Equivalent X Y

end OR.ImperfectInformation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Equivalence of extensive games: one-player games and examples (O&R §11.2, pp. 204-209)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 11, §11.2, continued.

## Exercise 208.1

* (a) For one-player games, inflation-deflation and coalescing of moves are the relations
  `OneInflation` and `OneCoalescing` (the principles with `N = Unit`). Without chance moves the
  separation condition of inflation-deflation is automatic: every refinement of an information
  set that contains no history together with a subhistory is an inflation-deflation
  (`exercise_208_1_a`).
* (b) `exercise_208_1_b`: every finite one-player game without chance moves in which no
  information set contains a history and a subhistory is equivalent, by a finite sequence of
  inflations-deflations and coalescings of moves, to a game with (at most) one nonterminal
  history, the empty history; hence it has the same reduced strategic form
  (`exercise_208_1_b_sameReducedForm`). The proof splits the information sets into singletons
  (`splitInfo`) and then coalesces the moves at the root one at a time (`rootCoalForm`), by
  induction on the number of histories.

## The examples of §11.2

* `claim_11_2_a`: Figure 204.1, the left-hand game coalesced at the root is the right-hand game
  (three actions `o¹, o², o³`); same reduced strategic form.
* `claim_11_2_c`: `Γ₁` (Figure 205.1, `gam1Form`) from `Γ₂` (Figure 205.2, `gam2Form`) by
  inflation-deflation.
* `claim_11_2_e`: `Γ₁` from `Γ₃` (Figure 206.1, `gam3Form`) by removing a superfluous move.
* `claim_11_2_g`: `Γ₄` (Figure 207.1, `gam4Form`) from `Γ₁` by coalescing of moves.
* `claim_11_2_i`: `Γ₅` (Figure 208.1, `gam5Form`) from `Γ₁` by interchange of moves.

Each example checks every condition of the principle on the explicit lists of histories and
information sets of the figures, and concludes the equality of the reduced strategic forms from
`claim_11_2_j`-`claim_11_2_m`. Actions are numbered: in `Γ₁` `ℓ = 0`, `r = 1`, `ℓ' = 2`, `r' = 3`,
and player 1's actions `A`, `B` after `ℓ` are named `2`, `3` (so that `Γ₂` can merge the
information sets); players 1, 2 are `0`, `1`; the letters `o¹, …, o⁶` are `0, …, 5`.
-/

namespace OR.ImperfectInformation

universe u

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation Function

variable {N A O : Type*}

/-- No chance moves. -/
def NoChance (F : ImperfectGameForm N A) : Prop := ∀ h, ¬ F.base.IsChanceHistory h

/-- Perfect information: every information set is a singleton. -/
def PerfectInfo (F : ImperfectGameForm N A) : Prop := ∀ i h, MovesAt F.base i h → F.info h = {h}

/-! ### Exercise 208.1(a) -/

/-- **Exercise 208.1(a)** (O&R, p. 208). Inflation-deflation for one-player games: `Γ'` differs
from `Γ` only in that an information set `I` of `Γ` is a union of information sets of `Γ'`, any
two histories in different members having initial segments in one information set of `Γ'` at
which the player's actions differ. -/
abbrev OneInflation (F F' : ImperfectGameForm Unit A) (I : Set (List A)) : Prop :=
  IsInflation F F' () I

/-- **Exercise 208.1(a)** (O&R, p. 208). Coalescing of moves for one-player games: `I` is an
information set, `a ∈ A(I)` and `{(h, a) : h ∈ I}` is an information set; `Γ'` replaces the two
moves `a`, `b` by the single move `ab` (`Sum.inr b`). -/
abbrev OneCoalescing (F : ImperfectGameForm Unit A) (F' : ImperfectGameForm Unit (A ⊕ A))
    (lab : List A → O) (lab' : List (A ⊕ A) → O) (I : Set (List A)) (a : A) : Prop :=
  IsCoalescing F F' lab lab' () I a

/-- Two lists neither of which is an initial segment of the other fork: they agree up to some
point and then take different actions. -/
theorem exists_fork : ∀ {h h' : List A}, ¬ h <+: h' → ¬ h' <+: h →
    ∃ p c c', p ++ [c] <+: h ∧ p ++ [c'] <+: h' ∧ c ≠ c'
  | [], _, h1, _ => absurd (List.nil_prefix) h1
  | _ :: _, [], _, h2 => absurd (List.nil_prefix) h2
  | x :: r, y :: r', h1, h2 => by
    by_cases hxy : x = y
    · subst hxy
      have h1' : ¬ r <+: r' := fun h => h1 (List.prefix_cons_inj x |>.mpr h)
      have h2' : ¬ r' <+: r := fun h => h2 (List.prefix_cons_inj x |>.mpr h)
      obtain ⟨p, c, c', hp, hp', hne⟩ := exists_fork h1' h2'
      exact ⟨x :: p, c, c', (List.prefix_cons_inj x).mpr hp, (List.prefix_cons_inj x).mpr hp',
        hne⟩
    · exact ⟨[], x, y, by simp, by simp, hxy⟩

/-- **Exercise 208.1(a)** (O&R, p. 208). In a one-player game without chance moves, the
separation condition of inflation-deflation holds automatically: if `Γ'` differs from `Γ` only
in that an information set `I` (containing no history together with a subhistory) is a union of
information sets of `Γ'`, then `Γ'` is obtained from `Γ` by inflation-deflation. (Two
different histories of `I` fork after a common initial segment `p`, a history of the player at
which they take different actions.) -/
theorem exercise_208_1_a {F F' : ImperfectGameForm Unit A} {I : Set (List A)}
    (hnc : NoChance F) (hI : I ∈ F.infoSets ())
    (hns : ∀ h ∈ I, ∀ t, t ≠ [] → h ++ t ∉ I) (hb : F'.base = F.base)
    (heq : ∀ h, MovesAt F.base () h → h ∉ I → F'.info h = F.info h)
    (hsub : ∀ h ∈ I, F'.info h ⊆ I) : OneInflation F F' I := by
  refine ⟨hb, hI, fun j h hm hh => ?_, hsub, fun h hh h' hh' hn => ?_⟩
  · exact heq h hm hh
  have hmov : ∀ {g}, MovesAt F'.base () g ↔ MovesAt F.base () g := by rw [hb]
  have hne : h ≠ h' := by
    rintro rfl
    exact hn (F'.mem_info () h (hmov.mpr (F.movesAt_of_mem hI hh)))
  have h1 : ¬ h <+: h' := by
    rintro ⟨t, rfl⟩
    exact hns h hh t (by rintro rfl; simp at hne) hh'
  have h2 : ¬ h' <+: h := by
    rintro ⟨t, rfl⟩
    exact hns h' hh' t (by rintro rfl; simp at hne) hh
  obtain ⟨p, c, c', hp, hp', hcc⟩ := exists_fork h1 h2
  have hpH : p ++ [c] ∈ F.base.form.H :=
    F.base.form.mem_of_prefix_mem hp (F.movesAt_of_mem hI hh).mem
  have hmp : MovesAt F.base () p := by
    have hn : F.base.form.IsNonterminal p := ⟨F.base.form.mem_of_append_mem p _ hpH, c, hpH⟩
    refine ⟨hn, ?_⟩
    cases hpl : F.base.form.player p with
    | none => exact absurd ⟨hn, hpl⟩ (hnc p)
    | some u => rfl
  exact ⟨p, c, p, c', hp, hp', hmp, F'.mem_info () p (hmov.mpr hmp), hcc⟩

/-- **Exercise 208.1(a)** (O&R, p. 208): coalescing of moves for one-player games is the general
principle with a single player. -/
theorem exercise_208_1_a_coalescing (F : ImperfectGameForm Unit A)
    (F' : ImperfectGameForm Unit (A ⊕ A)) (lab : List A → O) (lab' : List (A ⊕ A) → O)
    (I : Set (List A)) (a : A) :
    OneCoalescing F F' lab lab' I a ↔ IsCoalescing F F' lab lab' () I a :=
  Iff.rfl

/-! ### Splitting an information set into singletons -/

open Classical in
/-- The game form in which the information set `I` of `F` is split into singletons. -/
noncomputable def splitInfo (F : ImperfectGameForm N A) {i : N} (I : Set (List A))
    (hI : I ∈ F.infoSets i) : ImperfectGameForm N A where
  base := F.base
  info g := if g ∈ I then {g} else F.info g
  mem_info j h hm := by
    by_cases hh : h ∈ I
    · simp [hh]
    · simp only [hh, ↓reduceIte]
      exact F.mem_info j h hm
  info_movesAt j h hm h' hh' := by
    by_cases hh : h ∈ I
    · simp only [hh, ↓reduceIte, Set.mem_singleton_iff] at hh'
      rw [hh']
      exact hm
    · simp only [hh, ↓reduceIte] at hh'
      exact F.info_movesAt j h hm h' hh'
  info_eq j h hm h' hh' := by
    by_cases hh : h ∈ I
    · simp only [hh, ↓reduceIte, Set.mem_singleton_iff] at hh'
      rw [hh']
    · simp only [hh, ↓reduceIte] at hh' ⊢
      have hh'I : h' ∉ I := fun h'I => hh (by
        rw [← F.info_eq_of_mem hI h'I, F.info_eq j h hm h' hh']
        exact F.mem_info j h hm)
      simp only [hh'I, ↓reduceIte]
      exact F.info_eq j h hm h' hh'
  info_actions j h hm h' hh' a := by
    by_cases hh : h ∈ I
    · simp only [hh, ↓reduceIte, Set.mem_singleton_iff] at hh'
      rw [hh']
    · simp only [hh, ↓reduceIte] at hh'
      exact F.info_actions j h hm h' hh' a

theorem splitInfo_info_of_mem (F : ImperfectGameForm N A) {i : N} {I : Set (List A)}
    (hI : I ∈ F.infoSets i) {g : List A} (hg : g ∈ I) : (splitInfo F I hI).info g = {g} := by
  simp [splitInfo, hg]

theorem splitInfo_info_of_not (F : ImperfectGameForm N A) {i : N} {I : Set (List A)}
    (hI : I ∈ F.infoSets i) {g : List A} (hg : g ∉ I) :
    (splitInfo F I hI).info g = F.info g := by
  simp [splitInfo, hg]

/-- The histories whose information set is not a singleton. -/
def nonSingletons (F : ImperfectGameForm N A) : Set (List A) :=
  {g | ∃ i, MovesAt F.base i g ∧ F.info g ≠ {g}}

/-- One step of inflation-deflation or of coalescing of moves. -/
def InflCoalStep (X Y : LabeledForm.{u} N O) : Prop :=
  (∃ (A : Type u) (F F' : ImperfectGameForm N A) (lab : List A → O)
    (hF : F.base.form.H.Finite) (hF' : F'.base.form.H.Finite) (i : N) (I : Set (List A)),
    IsInflation F F' i I ∧ X = ⟨A, F, lab, hF⟩ ∧ Y = ⟨A, F', lab, hF'⟩) ∨
  (∃ (A : Type u) (F : ImperfectGameForm N A) (F' : ImperfectGameForm N (A ⊕ A))
    (lab : List A → O) (lab' : List (A ⊕ A) → O) (hF : F.base.form.H.Finite)
    (hF' : F'.base.form.H.Finite) (i : N) (I : Set (List A)) (a : A),
    IsCoalescing F F' lab lab' i I a ∧ X = ⟨A, F, lab, hF⟩ ∧ Y = ⟨A ⊕ A, F', lab', hF'⟩)

/-- Equivalence by inflation-deflation and coalescing of moves only. -/
def EquivalentIC (X Y : LabeledForm.{u} N O) : Prop := Relation.EqvGen InflCoalStep X Y

theorem EquivalentIC.equivalent {X Y : LabeledForm.{u} N O} (h : EquivalentIC X Y) :
    Equivalent X Y :=
  Relation.EqvGen.mono (r := InflCoalStep) (p := PrincipleStep)
    (fun _ _ (h : InflCoalStep _ _) => h.elim Or.inl fun h => Or.inr (Or.inr (Or.inl h))) X Y h

/-- Splitting the information sets of a one-player game without chance moves (no information
set containing a history and a subhistory) into singletons, by inflations-deflations. -/
theorem deflate_exists {A : Type u} : ∀ n, ∀ (F : ImperfectGameForm Unit A) (lab : List A → O)
    (hF : F.base.form.H.Finite), NoChance F → NoSubhistoryInfo F →
    (nonSingletons F).ncard = n → ∃ (F' : ImperfectGameForm Unit A)
      (hF' : F'.base.form.H.Finite), F'.base = F.base ∧ PerfectInfo F' ∧
        EquivalentIC (⟨A, F, lab, hF⟩ : LabeledForm.{u} Unit O) ⟨A, F', lab, hF'⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F lab hF hnc hns hn
    by_cases hps : PerfectInfo F
    · exact ⟨F, hF, rfl, hps, Relation.EqvGen.refl _⟩
    · have hex : ∃ g, MovesAt F.base () g ∧ F.info g ≠ {g} := by
        by_contra hno
        apply hps
        intro i g hm
        by_contra hne
        exact hno ⟨g, hm, hne⟩
      obtain ⟨g0, hm0, hne0⟩ := hex
      set I := F.info g0 with hIdef
      have hI : I ∈ F.infoSets () := F.info_mem_infoSets hm0
      set F1 := splitInfo F I hI with hF1
      have hns1 : NoSubhistoryInfo F1 := by
        intro i h t ht hm hmem
        by_cases hh : h ∈ I
        · rw [splitInfo_info_of_mem F hI hh] at hmem
          have := congrArg List.length hmem
          simp only [List.length_append] at this
          exact ht (List.eq_nil_of_length_eq_zero (by omega))
        · rw [splitInfo_info_of_not F hI hh] at hmem
          exact hns i h t ht hm hmem
      have hinf : IsInflation F F1 () I := by
        refine exercise_208_1_a hnc hI (fun h hh t ht hht => ?_) rfl (fun h _ hh => ?_)
          (fun h hh => ?_)
        · have hmh := F.movesAt_of_mem hI hh
          rw [← F.info_eq_of_mem hI hh] at hht
          exact hns () h t ht hmh hht
        · exact splitInfo_info_of_not F hI hh
        · rw [splitInfo_info_of_mem F hI hh]
          exact Set.singleton_subset_iff.mpr hh
      have hsub : nonSingletons F1 ⊆ nonSingletons F \ {g0} := by
        rintro g ⟨i, hm, hne⟩
        have hgI : g ∉ I := fun hg => hne (splitInfo_info_of_mem F hI hg)
        rw [splitInfo_info_of_not F hI hgI] at hne
        refine ⟨⟨i, hm, hne⟩, fun e => hgI ?_⟩
        rw [Set.mem_singleton_iff.mp e]
        exact F.mem_info () g0 hm0
      have hfinNS : (nonSingletons F).Finite := hF.subset fun g ⟨_, hm, _⟩ => hm.mem
      have hlt : (nonSingletons F1).ncard < n := by
        rw [← hn]
        calc (nonSingletons F1).ncard ≤ (nonSingletons F \ {g0}).ncard :=
              Set.ncard_le_ncard hsub (hfinNS.subset Set.sdiff_subset)
          _ < (nonSingletons F).ncard :=
              Set.ncard_sdiff_singleton_lt_of_mem ⟨(), hm0, hne0⟩ hfinNS
      obtain ⟨F', hF', hb, hpi, heq⟩ := ih _ hlt F1 lab hF hnc hns1 rfl
      refine ⟨F', hF', hb, hpi, Relation.EqvGen.trans _ _ _ ?_ heq⟩
      exact Relation.EqvGen.rel _ _ (Or.inl ⟨A, F, F1, lab, hF, hF, (), I, hinf, rfl, rfl⟩)

/-! ### Coalescing the moves at the root of a one-player game with perfect information -/

theorem coalExp_append (a : A) (g g' : List (A ⊕ A)) :
    coalExp a (g ++ g') = coalExp a g ++ coalExp a g' := by
  simp [coalExp]

theorem coalExp_eq_nil {a : A} {g : List (A ⊕ A)} : coalExp a g = [] ↔ g = [] := by
  constructor
  · intro h
    cases g with
    | nil => rfl
    | cons x r => cases x <;> simp [coalExp, coalDec] at h
  · rintro rfl
    rfl

theorem CoalWF.of_append {I : Set (List A)} {a : A} {g g' : List (A ⊕ A)}
    (hw : CoalWF I a (g ++ g')) : CoalWF I a g :=
  fun p x hp => hw p x (hp.trans (List.prefix_append _ _))

theorem CoalWF.head_ne {a c : A} {r : List (A ⊕ A)} (hw : CoalWF {[]} a (Sum.inl c :: r)) :
    c ≠ a := by
  intro e
  exact (hw [] (Sum.inl c) (by simp)).1 rfl (by rw [e])

theorem CoalWF.tail_inl {a : A} {x : A ⊕ A} {r : List (A ⊕ A)} (hw : CoalWF {[]} a (x :: r)) :
    ∀ y ∈ r, ∃ c, y = Sum.inl c := by
  intro y hy
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hy
  rcases y with c | b
  · exact ⟨c, rfl⟩
  · have := (hw (x :: s) (Sum.inr b) (by simp)).2 b rfl
    rw [Set.mem_singleton_iff, coalExp_eq_nil] at this
    simp at this

theorem eq_map_inl_coalExp (a : A) :
    ∀ {r : List (A ⊕ A)}, (∀ y ∈ r, ∃ c, y = Sum.inl c) → r = (coalExp a r).map Sum.inl
  | [], _ => rfl
  | y :: r, h => by
    obtain ⟨c, rfl⟩ := h y (by simp)
    have := eq_map_inl_coalExp a (r := r) fun y hy => h y (by simp [hy])
    change Sum.inl c :: r = (c :: coalExp a r).map Sum.inl
    rw [List.map_cons, ← this]

/-- On well-formed histories the corresponding history of `Γ` determines the history. -/
theorem coalExp_injective_root {a : A} {g g' : List (A ⊕ A)} (hw : CoalWF {[]} a g)
    (hw' : CoalWF {[]} a g') (e : coalExp a g = coalExp a g') : g = g' := by
  cases g with
  | nil => exact (coalExp_eq_nil.mp e.symm).symm
  | cons x r =>
    cases g' with
    | nil => exact absurd (coalExp_eq_nil.mp e) (by simp)
    | cons x' r' =>
      have hr := eq_map_inl_coalExp a hw.tail_inl
      have hr' := eq_map_inl_coalExp a hw'.tail_inl
      have e' : coalDec a x ++ coalExp a r = coalDec a x' ++ coalExp a r' := by
        simpa [coalExp] using e
      rcases x with c | b <;> rcases x' with c' | b'
      · simp only [coalDec_inl, List.singleton_append, List.cons.injEq] at e'
        rw [hr, hr', e'.1, e'.2]
      · simp only [coalDec_inl, coalDec_inr, List.cons_append, List.cons.injEq] at e'
        exact absurd e'.1 hw.head_ne
      · simp only [coalDec_inl, coalDec_inr, List.cons_append, List.cons.injEq] at e'
        exact absurd e'.1.symm hw'.head_ne
      · simp only [coalDec_inr, List.cons_append, List.cons.injEq, List.nil_append] at e'
        rw [hr, hr', e'.2.1, e'.2.2]

/-- The game form with perfect information obtained by coalescing the move `a` at the root with
the move that follows it. -/
def rootCoalBase (B : ChanceGameForm Unit A) (a : A) : ChanceGameForm Unit (A ⊕ A) where
  form :=
    { H := {g | coalExp a g ∈ B.form.H ∧ CoalWF {[]} a g}
      nil_mem := ⟨B.form.nil_mem, fun p x hp => absurd (List.prefix_nil.mp hp) (by simp)⟩
      mem_of_append_mem := fun g g' hg =>
        ⟨B.form.mem_of_append_mem _ _ (by rw [← coalExp_append]; exact hg.1), hg.2.of_append⟩
      player := fun _ => some () }
  chance _ hc := (Option.some_ne_none () hc.2).elim
  chance_mem _ hc := (Option.some_ne_none () hc.2).elim

/-- The coalesced game form (perfect information). -/
def rootCoalForm (F : ImperfectGameForm Unit A) (a : A) : ImperfectGameForm Unit (A ⊕ A) :=
  ofChance (rootCoalBase F.base a)

theorem player_eq_some {F : ImperfectGameForm Unit A} (hnc : NoChance F) {h : List A}
    (hn : F.base.form.IsNonterminal h) : F.base.form.player h = some () := by
  cases hp : F.base.form.player h with
  | none => exact absurd ⟨hn, hp⟩ (hnc h)
  | some u => rfl

theorem movesAt_of_nonterminal {F : ImperfectGameForm Unit A} (hnc : NoChance F) {h : List A}
    (hn : F.base.form.IsNonterminal h) : MovesAt F.base () h :=
  ⟨hn, player_eq_some hnc hn⟩

theorem rootCoal_nonterminal {F : ImperfectGameForm Unit A} {a : A} {g : List (A ⊕ A)}
    (hn : (rootCoalForm F a).base.form.IsNonterminal g) :
    F.base.form.IsNonterminal (coalExp a g) := by
  obtain ⟨hg, x, hx⟩ := hn
  have h1 : coalExp a g ++ coalDec a x ∈ F.base.form.H := by
    have := hx.1
    rwa [coalExp_concat] at this
  refine ⟨hg.1, ?_⟩
  rcases x with c | b
  · exact ⟨c, h1⟩
  · exact ⟨a, F.base.form.mem_of_append_mem _ [b] (by simpa using h1)⟩

/-- Coalescing at the root is a case of the principle of coalescing of moves. -/
theorem rootCoal_isCoalescing {F : ImperfectGameForm Unit A} (lab : List A → O)
    (hnc : NoChance F) (hpi : PerfectInfo F) {a : A} (ha : F.base.form.IsNonterminal [a]) :
    IsCoalescing F (rootCoalForm F a) lab (fun g => lab (coalExp a g)) () {[]} a := by
  have hnil : F.base.form.IsNonterminal [] := ⟨F.base.form.nil_mem, a, ha.1⟩
  have hm0 := movesAt_of_nonterminal hnc hnil
  refine ⟨⟨[], hm0, hpi () [] hm0⟩, fun h hh => ?_, ?_, fun g => Iff.rfl, fun g hn => ?_,
    fun j g g' hm => ?_, fun g hc' _ => ?_, fun g _ => rfl⟩
  · rw [Set.mem_singleton_iff.mp hh]
    exact ha.1
  · rw [Set.image_singleton]
    have hma := movesAt_of_nonterminal hnc ha
    exact ⟨[a], hma, by simpa using hpi () [a] hma⟩
  · exact (player_eq_some hnc (rootCoal_nonterminal hn)).symm
  · have hmg := movesAt_of_nonterminal hnc (rootCoal_nonterminal hm.1)
    change g' ∈ ({g} : Set _) ↔ _
    rw [hpi () _ hmg, Set.mem_singleton_iff, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      exact ⟨hm, rfl⟩
    · rintro ⟨hm', e⟩
      exact coalExp_injective_root hm'.mem.2 hm.mem.2 e
  · exact (Option.some_ne_none () hc'.2).elim

theorem rootCoal_finite {F : ImperfectGameForm Unit A} (hF : F.base.form.H.Finite) (a : A) :
    (rootCoalForm F a).base.form.H.Finite := by
  refine Set.Finite.of_finite_image (f := coalExp a) (hF.subset ?_) ?_
  · rintro _ ⟨g, hg, rfl⟩
    exact hg.1
  · intro g hg g' hg' e
    exact coalExp_injective_root hg.2 hg'.2 e

theorem rootCoal_ncard_lt {F : ImperfectGameForm Unit A} (hF : F.base.form.H.Finite) {a : A}
    (ha : F.base.form.IsNonterminal [a]) :
    (rootCoalForm F a).base.form.H.ncard < F.base.form.H.ncard := by
  calc (rootCoalForm F a).base.form.H.ncard ≤ (F.base.form.H \ {[a]}).ncard := by
        refine Set.ncard_le_ncard_of_injOn (coalExp a) (fun g hg => ⟨hg.1, ?_⟩)
          (fun g hg g' hg' e => coalExp_injective_root hg.2 hg'.2 e) (hF.subset Set.sdiff_subset)
        intro e
        have e' : coalExp a g = [a] := e
        obtain ⟨hgH, hw⟩ := hg
        cases g with
        | nil => simp at e'
        | cons x r =>
          rcases x with c | b
          · simp only [coalExp, List.flatMap_cons, coalDec_inl, List.singleton_append,
              List.cons.injEq] at e'
            exact hw.head_ne e'.1
          · simp [coalExp, coalDec] at e'
    _ < F.base.form.H.ncard := Set.ncard_sdiff_singleton_lt_of_mem ha.1 hF

/-- A nonterminal history `(c, r)` makes `(c)` nonterminal. -/
theorem nonterminal_head {B : ChanceGameForm N A} {c : A} {r : List A}
    (hn : B.form.IsNonterminal (c :: r)) : B.form.IsNonterminal [c] := by
  obtain ⟨hH, d, hd⟩ := hn
  obtain ⟨e, t, he⟩ : ∃ e t, r ++ [d] = e :: t := List.exists_cons_of_ne_nil (by simp)
  have h2 : [c] ++ [e] ++ t ∈ B.form.H := by
    have : c :: r ++ [d] = [c] ++ [e] ++ t := by simp [he]
    rw [← this]
    exact hd
  exact ⟨B.form.mem_of_append_mem _ [e] (B.form.mem_of_append_mem _ t h2), e,
    B.form.mem_of_append_mem _ t h2⟩

/-- Coalescing the moves at the root of a one-player game with perfect information and no
chance moves, until the root is the only nonterminal history. -/
theorem coalesce_exists : ∀ n, ∀ (A : Type u) (F : ImperfectGameForm Unit A) (lab : List A → O)
    (hF : F.base.form.H.Finite), NoChance F → PerfectInfo F → F.base.form.H.ncard = n →
    ∃ Y : LabeledForm.{u} Unit O, EquivalentIC (⟨A, F, lab, hF⟩ : LabeledForm.{u} Unit O) Y ∧
      ∀ g, Y.form.base.form.IsNonterminal g → g = [] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A F lab hF hnc hpi hn
    by_cases hex : ∃ a, F.base.form.IsNonterminal [a]
    · obtain ⟨a, ha⟩ := hex
      have hlt := rootCoal_ncard_lt hF ha
      rw [hn] at hlt
      have hnc' : NoChance (rootCoalForm F a) := fun h hc => Option.some_ne_none () hc.2
      have hpi' : PerfectInfo (rootCoalForm F a) := fun _ _ _ => rfl
      obtain ⟨Y, hY, hY'⟩ := ih _ hlt (A ⊕ A) (rootCoalForm F a) (fun g => lab (coalExp a g))
        (rootCoal_finite hF a) hnc' hpi' rfl
      refine ⟨Y, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ?_)) hY, hY'⟩
      exact ⟨A, F, rootCoalForm F a, lab, fun g => lab (coalExp a g), hF,
        rootCoal_finite hF a, (), {[]}, a, rootCoal_isCoalescing lab hnc hpi ha, rfl, rfl⟩
    · refine ⟨⟨A, F, lab, hF⟩, Relation.EqvGen.refl _, fun g hg => ?_⟩
      cases g with
      | nil => rfl
      | cons c r => exact absurd ⟨c, nonterminal_head hg⟩ hex

/-- **Exercise 208.1(b)** (O&R, pp. 208-209). Every finite one-player game without chance moves
in which no information set contains a history and a subhistory (imperfect recall allowed) is
equivalent, by a finite sequence of inflations-deflations and coalescings of moves, to a
decision problem whose only nonterminal history (if any) is the empty history. -/
theorem exercise_208_1_b (X : LabeledForm.{u} Unit O) (hnc : NoChance X.form)
    (hns : NoSubhistoryInfo X.form) :
    ∃ Y : LabeledForm.{u} Unit O, EquivalentIC X Y ∧
      ∀ g, Y.form.base.form.IsNonterminal g → g = [] := by
  obtain ⟨A, F, lab, hF⟩ := X
  obtain ⟨F', hF', hb, hpi, h1⟩ := deflate_exists _ F lab hF hnc hns rfl
  have hnc' : NoChance F' := fun h hc => hnc h (by rw [← hb]; exact hc)
  obtain ⟨Y, h2, hY⟩ := coalesce_exists _ A F' lab hF' hnc' hpi rfl
  exact ⟨Y, Relation.EqvGen.trans _ _ _ h1 h2, hY⟩

/-- **Exercise 208.1(b)** (O&R, pp. 208-209): the game and the decision problem have the same
reduced strategic form. -/
theorem exercise_208_1_b_sameReducedForm (X : LabeledForm.{u} Unit O) (hnc : NoChance X.form)
    (hns : NoSubhistoryInfo X.form) :
    ∃ Y : LabeledForm.{u} Unit O, Equivalent X Y ∧ SameReducedForm X Y ∧
      ∀ g, Y.form.base.form.IsNonterminal g → g = [] := by
  obtain ⟨Y, h, hY⟩ := exercise_208_1_b X hnc hns
  exact ⟨Y, h.equivalent, h.equivalent.sameReducedForm, hY⟩

/-! ### The games `Γ₁` and `Γ₂` of Figures 205.1 and 205.2 -/

/-- The histories of `Γ₁` (Figure 205.1): actions `ℓ = 0`, `r = 1`, `ℓ' = 2`, `r' = 3`; after
`ℓ` player 1 chooses `A = 2` or `B = 3` (named like `ℓ'`, `r'` so that `Γ₂` can merge the
information sets). -/
def gam1Hist : List (List (Fin 4)) :=
  [[], [0], [1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 0, 2], [1, 0, 3], [1, 1, 2], [1, 1, 3]]

/-- The player function of `Γ₁` (player 1 is `0`, player 2 is `1`). -/
def gam1Player : List (Fin 4) → Fin 2
  | [1] => 1
  | _ => 0

/-- The histories and player function of `Γ₁`. -/
noncomputable abbrev gam1Base : ChanceGameForm (Fin 2) (Fin 4) :=
  ofListNoChance gam1Hist (by decide) (by decide) gam1Player

/-- The information sets of `Γ₁`: `{∅}`, `{ℓ}`, `{r}`, `{(r, ℓ), (r, r)}`. -/
def gam1Info : List (Fin 4) → List (List (Fin 4))
  | [] => [[]]
  | [0] => [[0]]
  | [1] => [[1]]
  | [1, 0] => [[1, 0], [1, 1]]
  | [1, 1] => [[1, 0], [1, 1]]
  | _ => []

/-- **Figure 205.1** (O&R, p. 205): the game form `Γ₁`. -/
noncomputable abbrev gam1Form : ImperfectGameForm (Fin 2) (Fin 4) :=
  ofLists gam1Base gam1Hist (fun h => some (gam1Player h)) (fun _ => Iff.rfl) (fun _ => rfl)
    gam1Info (by decide)

/-- The letters `o¹, …, o⁶` (as `0, …, 5`) of the terminal histories of `Γ₁`. -/
def gam1Lab : List (Fin 4) → Fin 6
  | [0, 2] => 0
  | [0, 3] => 1
  | [1, 0, 2] => 2
  | [1, 0, 3] => 3
  | [1, 1, 2] => 4
  | [1, 1, 3] => 5
  | _ => 0

/-- The information sets of `Γ₂`: player 1's second information set is
`{ℓ, (r, ℓ), (r, r)}`. -/
def gam2Info : List (Fin 4) → List (List (Fin 4))
  | [] => [[]]
  | [0] => [[0], [1, 0], [1, 1]]
  | [1] => [[1]]
  | [1, 0] => [[0], [1, 0], [1, 1]]
  | [1, 1] => [[0], [1, 0], [1, 1]]
  | _ => []

/-- **Figure 205.2** (O&R, p. 205): the game form `Γ₂`. -/
noncomputable abbrev gam2Form : ImperfectGameForm (Fin 2) (Fin 4) :=
  ofLists gam1Base gam1Hist (fun h => some (gam1Player h)) (fun _ => Iff.rfl) (fun _ => rfl)
    gam2Info (by decide)

theorem gam1_movesAt_iff {j : Fin 2} {h : List (Fin 4)} :
    MovesAt gam1Base j h ↔ h ∈ [[], [0], [1], [1, 0], [1, 1]] ∧ gam1Player h = j := by
  rw [movesAt_iff_list (L := gam1Hist) (P := fun h => some (gam1Player h)) (fun _ => Iff.rfl)
    (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, e⟩, ha, hp⟩
    subst e
    have key : ∀ h ∈ gam1Hist, ∀ j : Fin 2, (∃ a, ∃ y ∈ gam1Hist, h ++ [a] = y) →
        some (gam1Player h) = some j → h ∈ [[], [0], [1], [1, 0], [1, 1]] ∧ gam1Player h = j := by
      decide
    exact key _ hy j ha hp
  · rintro ⟨hh, rfl⟩
    revert hh
    revert h
    decide

theorem gam1_finite : gam1Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite gam1Hist (by decide) (by decide) _)

/-- The labelled game `Γ₁`. -/
noncomputable abbrev gam1 : LabeledForm (Fin 2) (Fin 6) := ⟨Fin 4, gam1Form, gam1Lab, gam1_finite⟩

/-- The labelled game `Γ₂`. -/
noncomputable abbrev gam2 : LabeledForm (Fin 2) (Fin 6) := ⟨Fin 4, gam2Form, gam1Lab, gam1_finite⟩

/-- Player 1's information set `{ℓ, (r, ℓ), (r, r)}` of `Γ₂`. -/
def gam2I : Set (List (Fin 4)) := {g | g ∈ [[0], [1, 0], [1, 1]]}

/-- **Claim** (O&R, §11.2, pp. 205-206). `Γ₁` is obtained from `Γ₂` by inflation-deflation
(`Γ = Γ₂`, `Γ' = Γ₁`, `i = 1`), so the two games have the same reduced strategic form. -/
theorem claim_11_2_c : IsInflation gam2Form gam1Form 0 gam2I ∧ SameReducedForm gam2 gam1 := by
  have hinf : IsInflation gam2Form gam1Form 0 gam2I := by
    refine ⟨rfl, ⟨[0], gam1_movesAt_iff.mpr (by decide), ?_⟩, fun j h hm hh => ?_,
      fun h hh => ?_, fun h hh h' hh' hn => ?_⟩
    · ext x
      simp [mem_info_ofLists, gam2Info, gam2I]
    · obtain ⟨hl, -⟩ := gam1_movesAt_iff.mp hm
      have key : ∀ y ∈ [[], [0], [1], [1, 0], [1, 1]], y ∉ [[0], [1, 0], [1, 1]] →
          gam1Info y = gam2Info y := by decide
      ext x
      simp only [mem_info_ofLists, key h hl hh]
    · have key : ∀ y ∈ [[0], [1, 0], [1, 1]], ∀ x ∈ gam1Info y,
          x ∈ ([[0], [1, 0], [1, 1]] : List (List (Fin 4))) := by decide
      intro x hx
      exact key h hh x (mem_info_ofLists.mp hx)
    · have h1 : h ∈ ([[0], [1, 0], [1, 1]] : List (List (Fin 4))) := hh
      have h2 : h' ∈ ([[0], [1, 0], [1, 1]] : List (List (Fin 4))) := hh'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      have hn' : h' ∉ gam1Info h := fun hx => hn (mem_info_ofLists.mpr hx)
      have hm0 : MovesAt gam1Base 0 [] := gam1_movesAt_iff.mpr (by decide)
      have hnil : ([] : List (Fin 4)) ∈ gam1Form.info [] := mem_info_ofLists.mpr (by decide)
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
        first
        | exact absurd (by decide) hn'
        | exact ⟨[], 0, [], 1, by decide, by decide, hm0, hnil, by decide⟩
        | exact ⟨[], 1, [], 0, by decide, by decide, hm0, hnil, by decide⟩
  exact ⟨hinf, claim_11_2_j hinf gam1Lab gam1_finite gam1_finite⟩

/-! ### Coalescing at the root: decidable descriptions -/

/-- A history of a game coalesced at the root is well formed iff it does not start with the old
action `a` and every action after the first is an old one. -/
theorem coalWF_root_iff {a : A} {g : List (A ⊕ A)} :
    CoalWF {[]} a g ↔ (∀ c, g.head? = some (Sum.inl c) → c ≠ a) ∧
      ∀ y ∈ g.tail, y.isLeft = true := by
  constructor
  · intro hw
    cases g with
    | nil => simp
    | cons x r =>
      refine ⟨fun c hc => ?_, fun y hy => ?_⟩
      · simp only [List.head?_cons, Option.some.injEq] at hc
        subst hc
        exact hw.head_ne
      · obtain ⟨c, rfl⟩ := hw.tail_inl y hy
        rfl
  · rintro ⟨h1, h2⟩ p x hp
    by_cases hp0 : p = []
    · subst hp0
      refine ⟨fun _ e => ?_, fun _ _ => rfl⟩
      subst e
      obtain ⟨t, rfl⟩ := hp
      exact h1 a (by simp) rfl
    · have hne : coalExp a p ∉ ({[]} : Set (List A)) := by
        rw [Set.mem_singleton_iff, coalExp_eq_nil]
        exact hp0
      refine ⟨fun h => absurd h hne, fun b e => ?_⟩
      subst e
      obtain ⟨t, rfl⟩ := hp
      obtain ⟨p0, p', rfl⟩ := List.exists_cons_of_ne_nil hp0
      have := h2 (Sum.inr b) (by simp)
      simp at this

/-- Decoding a history of `Γ` into the coalesced game (at the root, with the move `a`). -/
def rootDec [DecidableEq A] (a : A) : List A → List (A ⊕ A)
  | [] => []
  | c :: t => if c = a then
      (match t with
        | b :: t' => Sum.inr b :: t'.map Sum.inl
        | [] => [Sum.inl a])
    else Sum.inl c :: t.map Sum.inl

theorem rootDec_coalExp [DecidableEq A] {a : A} {g : List (A ⊕ A)} (hw : CoalWF {[]} a g) :
    rootDec a (coalExp a g) = g := by
  cases g with
  | nil => rfl
  | cons x r =>
    have hr := eq_map_inl_coalExp a hw.tail_inl
    rcases x with c | b
    · have hc := hw.head_ne
      change rootDec a (c :: coalExp a r) = _
      simp only [rootDec, hc, ↓reduceIte]
      rw [← hr]
    · change rootDec a (a :: b :: coalExp a r) = _
      simp only [rootDec, ↓reduceIte]
      rw [← hr]

/-- The histories of a game coalesced at the root, from finite lists. -/
theorem mem_iff_rootDec [DecidableEq A] {a : A} {L : List (List A)} {L' : List (List (A ⊕ A))}
    (h1 : ∀ y ∈ L', coalExp a y ∈ L ∧ (∀ c, y.head? = some (Sum.inl c) → c ≠ a) ∧
      ∀ z ∈ y.tail, z.isLeft = true)
    (h2 : ∀ y ∈ L, ((∀ c, (rootDec a y).head? = some (Sum.inl c) → c ≠ a) ∧
      ∀ z ∈ (rootDec a y).tail, z.isLeft = true) → coalExp a (rootDec a y) = y →
        rootDec a y ∈ L') (g : List (A ⊕ A)) :
    g ∈ L' ↔ coalExp a g ∈ L ∧ CoalWF {[]} a g := by
  constructor
  · intro hg
    obtain ⟨hL, hw⟩ := h1 g hg
    exact ⟨hL, coalWF_root_iff.mpr hw⟩
  · rintro ⟨hL, hw⟩
    have e := rootDec_coalExp hw
    have := h2 _ hL (by rw [e]; exact coalWF_root_iff.mp hw) (by rw [e])
    rwa [e] at this

/-! ### Figure 204.1 -/

/-- The histories of the left-hand game of Figure 204.1: `0` leads to a second decision
(`0 ↦ o¹`, `1 ↦ o²`), `1` ends the game (`o³`). -/
def fig204Hist : List (List (Fin 2)) := [[], [0], [1], [0, 0], [0, 1]]

/-- **Figure 204.1, left** (O&R, p. 204): a one-player game with perfect information. -/
noncomputable abbrev fig204Left : ImperfectGameForm Unit (Fin 2) :=
  ofChance (ofListNoChance fig204Hist (by decide) (by decide) fun _ => ())

/-- The letters of the left-hand game of Figure 204.1. -/
def fig204Lab : List (Fin 2) → Fin 3
  | [0, 0] => 0
  | [0, 1] => 1
  | _ => 2

theorem fig204_finite : fig204Left.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite fig204Hist (by decide) (by decide) _)

theorem fig204_noChance : NoChance fig204Left := fun _ hc => Option.some_ne_none () hc.2

/-- **Claim** (O&R, §11.2, p. 204). The two games of Figure 204.1 model the same situation:
coalescing the two moves of the left-hand game (`Γ = left`, `h = ∅`, `a = 0`) gives the
right-hand game, whose histories are `∅` and the three actions `o¹ = 0·0`, `o² = 0·1`, `o³ = 1`
(so `∅` is its only nonterminal history), and the two games have the same reduced strategic
form. -/
theorem claim_11_2_a :
    IsCoalescing fig204Left (rootCoalForm fig204Left 0) fig204Lab
      (fun g => fig204Lab (coalExp 0 g)) () {[]} 0 ∧
    (∀ g, g ∈ (rootCoalForm fig204Left 0).base.form.H ↔
      g ∈ ([[], [Sum.inr 0], [Sum.inr 1], [Sum.inl 1]] : List (List (Fin 2 ⊕ Fin 2)))) ∧
    (∀ g, (rootCoalForm fig204Left 0).base.form.IsNonterminal g → g = []) ∧
    SameReducedForm (⟨Fin 2, fig204Left, fig204Lab, fig204_finite⟩ : LabeledForm Unit (Fin 3))
      ⟨Fin 2 ⊕ Fin 2, rootCoalForm fig204Left 0, fun g => fig204Lab (coalExp 0 g),
        rootCoal_finite fig204_finite 0⟩ := by
  have ha : fig204Left.base.form.IsNonterminal [0] :=
    ⟨⟨[0], by decide, rfl⟩, 0, ⟨[0, 0], by decide, rfl⟩⟩
  have hc := rootCoal_isCoalescing fig204Lab fig204_noChance (fun _ _ _ => rfl) ha
  have hH : ∀ g, g ∈ (rootCoalForm fig204Left 0).base.form.H ↔
      g ∈ ([[], [Sum.inr 0], [Sum.inr 1], [Sum.inl 1]] : List (List (Fin 2 ⊕ Fin 2))) := by
    intro g
    let _ : BEq (Fin 2 ⊕ Fin 2) := instBEqOfDecidableEq
    rw [mem_iff_rootDec (a := (0 : Fin 2)) (L := fig204Hist) (by decide) (by decide) g]
    exact ⟨fun ⟨⟨y, hy, e⟩, h2⟩ => ⟨e ▸ hy, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨_, h1, rfl⟩, h2⟩⟩
  refine ⟨hc, hH, fun g hg => ?_, claim_11_2_l hc fig204_finite _⟩
  obtain ⟨hg, x, hx⟩ := hg
  rw [hH] at hg hx
  let _ : BEq (Fin 2 ⊕ Fin 2) := instBEqOfDecidableEq
  have key : ∀ g ∈ ([[], [Sum.inr 0], [Sum.inr 1], [Sum.inl 1]] : List (List (Fin 2 ⊕ Fin 2))),
      ∀ x : Fin 2 ⊕ Fin 2,
        g ++ [x] ∈ ([[], [Sum.inr 0], [Sum.inr 1], [Sum.inl 1]] : List (List (Fin 2 ⊕ Fin 2))) →
          g = [] := by decide
  exact key g hg x hx

/-! ### `Γ₄` (Figure 207.1): coalescing of moves -/

theorem movesAt_ofListNoChance [Inhabited A] {L : List (List A)} {hnil : ∃ y ∈ L, [] = y}
    {hL : ∀ x ∈ L, ∀ p ∈ x.inits, ∃ y ∈ L, p = y} {P : List A → N} {j : N} {h : List A} :
    MovesAt (ofListNoChance L hnil hL P) j h ↔
      (∃ y ∈ L, h = y) ∧ (∃ a, ∃ y ∈ L, h ++ [a] = y) ∧ some (P h) = some j :=
  movesAt_iff_list (fun _ => Iff.rfl) (fun _ => rfl)

theorem not_isChance_ofListNoChance [Inhabited A] {L : List (List A)} {hnil : ∃ y ∈ L, [] = y}
    {hL : ∀ x ∈ L, ∀ p ∈ x.inits, ∃ y ∈ L, p = y} {P : List A → N} (h : List A) :
    ¬ (ofListNoChance L hnil hL P).IsChanceHistory h :=
  fun hc => Option.some_ne_none _ hc.2

/-- The histories of `Γ₄` (Figure 207.1): `ℓA = Sum.inr 2`, `ℓB = Sum.inr 3`, and the old actions
`r`, `ℓ`, `ℓ'`, `r'` as `Sum.inl`. -/
def gam4Hist : List (List (Fin 4 ⊕ Fin 4)) :=
  [[], [.inr 2], [.inr 3], [.inl 1], [.inl 1, .inl 0], [.inl 1, .inl 1],
    [.inl 1, .inl 0, .inl 2], [.inl 1, .inl 0, .inl 3], [.inl 1, .inl 1, .inl 2],
    [.inl 1, .inl 1, .inl 3]]

/-- The player function of `Γ₄`. -/
def gam4Player : List (Fin 4 ⊕ Fin 4) → Fin 2
  | [.inl 1] => 1
  | _ => 0

/-- The histories and player function of `Γ₄`. -/
noncomputable abbrev gam4Base : ChanceGameForm (Fin 2) (Fin 4 ⊕ Fin 4) :=
  ofListNoChance gam4Hist (by decide) (by decide) gam4Player

/-- The information sets of `Γ₄`. -/
def gam4Info : List (Fin 4 ⊕ Fin 4) → List (List (Fin 4 ⊕ Fin 4))
  | [] => [[]]
  | [.inl 1] => [[.inl 1]]
  | [.inl 1, .inl 0] => [[.inl 1, .inl 0], [.inl 1, .inl 1]]
  | [.inl 1, .inl 1] => [[.inl 1, .inl 0], [.inl 1, .inl 1]]
  | _ => []

/-- **Figure 207.1** (O&R, p. 207): the game form `Γ₄`. -/
noncomputable abbrev gam4Form : ImperfectGameForm (Fin 2) (Fin 4 ⊕ Fin 4) :=
  ofLists gam4Base gam4Hist (fun h => some (gam4Player h)) (fun _ => Iff.rfl) (fun _ => rfl)
    gam4Info (by let _ : BEq (Fin 4 ⊕ Fin 4) := instBEqOfDecidableEq; decide)

/-- The letters of `Γ₄` (Figure 207.1). -/
def gam4Lab : List (Fin 4 ⊕ Fin 4) → Fin 6
  | [.inr 2] => 0
  | [.inr 3] => 1
  | [.inl 1, .inl 0, .inl 2] => 2
  | [.inl 1, .inl 0, .inl 3] => 3
  | [.inl 1, .inl 1, .inl 2] => 4
  | [.inl 1, .inl 1, .inl 3] => 5
  | _ => 0

theorem gam4_finite : gam4Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite gam4Hist (by decide) (by decide) _)

/-- **Claim** (O&R, §11.2, pp. 207-208). `Γ₄` is obtained from `Γ₁` by coalescing of moves
(`Γ = Γ₁`, `Γ' = Γ₄`, `h = ∅`, `i = 1`, `a = ℓ`), so the two games have the same reduced
strategic form. -/
theorem claim_11_2_g : IsCoalescing gam1Form gam4Form gam1Lab gam4Lab 0 {[]} 0 ∧
    SameReducedForm gam1 ⟨Fin 4 ⊕ Fin 4, gam4Form, gam4Lab, gam4_finite⟩ := by
  let _ : BEq (Fin 4 ⊕ Fin 4) := instBEqOfDecidableEq
  have hm0 : MovesAt gam1Base 0 [] := gam1_movesAt_iff.mpr (by decide)
  have hmA : MovesAt gam1Base 0 [0] := gam1_movesAt_iff.mpr (by decide)
  have hc : IsCoalescing gam1Form gam4Form gam1Lab gam4Lab 0 {[]} 0 := by
    refine ⟨⟨[], hm0, ?_⟩, fun h hh => ?_, ?_, fun g => ?_, fun g hn => ?_,
      fun j g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
      fun g hg => ?_⟩
    · ext x
      simp [mem_info_ofLists, gam1Info]
    · rw [Set.mem_singleton_iff.mp hh]
      exact ⟨[0], by decide, rfl⟩
    · rw [Set.image_singleton]
      refine ⟨[0], hmA, ?_⟩
      ext x
      simp [mem_info_ofLists, gam1Info]
    · change (∃ y ∈ gam4Hist, g = y) ↔ (∃ y ∈ gam1Hist, coalExp 0 g = y) ∧ _
      simp only [exists_eq_right']
      exact mem_iff_rootDec (by decide) (by decide) g
    · obtain ⟨⟨y, hy, e⟩, -⟩ := hn
      have key : ∀ y ∈ gam4Hist, some (gam4Player y) = some (gam1Player (coalExp 0 y)) := by
        decide
      rw [e]
      exact key y hy
    · have hmv : ∀ j g', MovesAt gam4Form.base j g' ↔ (∃ y ∈ gam4Hist, g' = y) ∧
          (∃ a, ∃ y ∈ gam4Hist, g' ++ [a] = y) ∧ some (gam4Player g') = some j :=
        fun _ _ => movesAt_ofListNoChance
      obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmv j g).mp hm
      rw [e] at ha hp ⊢
      rw [mem_info_ofLists, hmv, mem_info_ofLists]
      constructor
      · intro hg'
        have k1 : ∀ y ∈ gam4Hist, ∀ g' ∈ gam4Info y,
            (∃ z ∈ gam4Hist, g' = z) ∧ (∃ a, ∃ z ∈ gam4Hist, g' ++ [a] = z) := by decide
        have k2 : ∀ y ∈ gam4Hist, ∀ g' ∈ gam4Info y, gam4Player g' = gam4Player y := by decide
        have k3 : ∀ y ∈ gam4Hist, ∀ g' ∈ gam4Info y, coalExp 0 g' ∈ gam1Info (coalExp 0 y) := by
          decide
        exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
          k3 y hy g' hg'⟩
      · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
        rw [e'] at ha' hp' hin ⊢
        have key : ∀ y ∈ gam4Hist, ∀ z ∈ gam4Hist, (∃ a, ∃ w ∈ gam4Hist, y ++ [a] = w) →
            (∃ a, ∃ w ∈ gam4Hist, z ++ [a] = w) → gam4Player z = gam4Player y →
            coalExp 0 z ∈ gam1Info (coalExp 0 y) → z ∈ gam4Info y := by
          decide
        exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin
    · obtain ⟨⟨y, hy, e⟩, hy'⟩ := hg
      have key : ∀ y ∈ gam4Hist, (∀ a, ¬ ∃ z ∈ gam4Hist, y ++ [a] = z) →
          gam4Lab y = gam1Lab (coalExp 0 y) := by
        decide
      rw [e] at hy' ⊢
      exact key y hy hy'
  exact ⟨hc, claim_11_2_l hc gam1_finite gam4_finite⟩

/-! ### `Γ₃` (Figure 206.1): addition of a superfluous move -/

/-- The continuations of `q` in the list `L`. -/
def contsIn [DecidableEq A] (q : List A) (L : List (List A)) : List (List A) :=
  L.filterMap fun y => if q <+: y then some (y.drop q.length) else none

theorem mem_contsIn [DecidableEq A] {q t : List A} {L : List (List A)} :
    t ∈ contsIn q L ↔ q ++ t ∈ L := by
  simp only [contsIn, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨y, hy, hq, rfl⟩
    rwa [List.prefix_iff_eq_append.mp hq]
  · intro h
    exact ⟨_, h, List.prefix_append q t, by simp⟩

/-- The inverse of `superIns`. -/
def superDel [DecidableEq A] (h : List A) (a : A) (k : List A) : List A :=
  if h ++ [a] <+: k then h ++ k.drop (h.length + 1) else k

theorem superDel_superIns [DecidableEq A] (h : List A) (a : A) (g : List A) :
    superDel h a (superIns h a g) = g := by
  by_cases hg : h <+: g
  · obtain ⟨t, rfl⟩ := hg
    rw [superIns_append]
    simp [superDel]
  · rw [superIns_of_not hg]
    have : ¬ h ++ [a] <+: g := fun h' => hg ((List.prefix_append h [a]).trans h')
    simp [superDel, this]

/-- Membership in the histories of a game given by a list, through a map with a left inverse. -/
theorem mem_iff_of_leftInv {X Y : Type*} {L : List (List X)} {L' : List (List Y)}
    (φ : List Y → List X) (ψ : List X → List Y) (hψ : ∀ g, ψ (φ g) = g)
    (h1 : ∀ y ∈ L', φ y ∈ L) (h2 : ∀ y ∈ L, φ (ψ y) = y → ψ y ∈ L') (g : List Y) :
    g ∈ L' ↔ φ g ∈ L := by
  refine ⟨h1 g, fun hg => ?_⟩
  have := h2 _ hg (by rw [hψ])
  rwa [hψ] at this

/-- The histories of `Γ₃` (Figure 206.1). -/
def gam3Hist : List (List (Fin 4)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [0, 0, 2], [0, 0, 3], [0, 1, 2], [0, 1, 3],
    [1, 0, 2], [1, 0, 3], [1, 1, 2], [1, 1, 3]]

/-- The player function of `Γ₃`: player 2 moves after `ℓ` and after `r`. -/
def gam3Player : List (Fin 4) → Fin 2
  | [0] => 1
  | [1] => 1
  | _ => 0

/-- The histories and player function of `Γ₃`. -/
noncomputable abbrev gam3Base : ChanceGameForm (Fin 2) (Fin 4) :=
  ofListNoChance gam3Hist (by decide) (by decide) gam3Player

/-- The information sets of `Γ₃`: player 2 is not informed of player 1's first move. -/
def gam3Info : List (Fin 4) → List (List (Fin 4))
  | [] => [[]]
  | [0] => [[0], [1]]
  | [1] => [[0], [1]]
  | [0, 0] => [[0, 0], [0, 1]]
  | [0, 1] => [[0, 0], [0, 1]]
  | [1, 0] => [[1, 0], [1, 1]]
  | [1, 1] => [[1, 0], [1, 1]]
  | _ => []

/-- **Figure 206.1** (O&R, p. 206): the game form `Γ₃`. -/
noncomputable abbrev gam3Form : ImperfectGameForm (Fin 2) (Fin 4) :=
  ofLists gam3Base gam3Hist (fun h => some (gam3Player h)) (fun _ => Iff.rfl) (fun _ => rfl)
    gam3Info (by decide)

/-- The letters of `Γ₃` (Figure 206.1): after `ℓ` the move of player 2 does not matter. -/
def gam3Lab : List (Fin 4) → Fin 6
  | [0, _, 2] => 0
  | [0, _, 3] => 1
  | [1, 0, 2] => 2
  | [1, 0, 3] => 3
  | [1, 1, 2] => 4
  | [1, 1, 3] => 5
  | _ => 0

theorem gam3_finite : gam3Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite gam3Hist (by decide) (by decide) _)

/-- **Claim** (O&R, §11.2, pp. 206-207). `Γ₁` is obtained from `Γ₃` by removing the superfluous
move of player 2 after `ℓ` (`Γ = Γ₃`, `Γ' = Γ₁`, `i = 2`, `h = ℓ`, `a = ℓ`), so the two games
have the same reduced strategic form. -/
theorem claim_11_2_e : IsSuperfluous gam3Form gam1Form gam3Lab gam1Lab 1 [0] 0 ∧
    SameReducedForm ⟨Fin 4, gam3Form, gam3Lab, gam3_finite⟩ gam1 := by
  have hmv3 : ∀ j g, MovesAt gam3Form.base j g ↔ (∃ y ∈ gam3Hist, g = y) ∧
      (∃ a, ∃ y ∈ gam3Hist, g ++ [a] = y) ∧ some (gam3Player g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hmv1 : ∀ j g, MovesAt gam1Form.base j g ↔ (∃ y ∈ gam1Hist, g = y) ∧
      (∃ a, ∃ y ∈ gam1Hist, g ++ [a] = y) ∧ some (gam1Player g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hH3 : ∀ g, g ∈ gam3Form.base.form.H ↔ g ∈ gam3Hist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hH1 : ∀ g, g ∈ gam1Form.base.form.H ↔ g ∈ gam1Hist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hc0 : ∀ t : List (Fin 4), [0] ++ (0 : Fin 4) :: t = [0, 0] ++ t := fun _ => rfl
  have hcb : ∀ (b : Fin 4) (t : List (Fin 4)), [0] ++ b :: t = [0, b] ++ t := fun _ _ => rfl
  have hs : IsSuperfluous gam3Form gam1Form gam3Lab gam1Lab 1 [0] 0 := by
    refine ⟨(hmv3 1 [0]).mpr (by decide), (hH3 _).mpr (by decide), fun b t hb => ?_,
      fun b t hb ht => ?_, fun b t j hb hm => ?_,
      fun b t hb hc => (not_isChance_ofListNoChance _ hc).elim, fun g => ?_, fun g hn => ?_,
      fun j g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
      fun g hg => ?_⟩
    · rw [hH3, hH3, hc0, hcb, ← mem_contsIn, ← mem_contsIn]
      rw [hH3] at hb
      have key : ∀ b : Fin 4, [0] ++ [b] ∈ gam3Hist → contsIn [0, 0] gam3Hist =
          contsIn [0, b] gam3Hist := by decide
      rw [key b hb]
    · rw [hH3] at hb
      have hmem := (hH3 _).mp ht.1
      rw [hc0, ← mem_contsIn] at hmem
      rw [hc0, hcb]
      have key : ∀ t ∈ contsIn [0, 0] gam3Hist, ∀ b : Fin 4, [0] ++ [b] ∈ gam3Hist →
          gam3Lab ([0, 0] ++ t) = gam3Lab ([0, b] ++ t) := by decide
      exact key t hmem b hb
    · rw [hH3] at hb
      obtain ⟨⟨y, hy, e⟩, -, -⟩ := (hmv3 j _).mp hm
      have hmem : [0, 0] ++ t ∈ gam3Hist := by rw [← hc0, e]; exact hy
      rw [← mem_contsIn] at hmem
      rw [mem_info_ofLists, hc0, hcb]
      have key : ∀ t ∈ contsIn [0, 0] gam3Hist, ∀ b : Fin 4, [0] ++ [b] ∈ gam3Hist →
          (∃ a, ∃ y ∈ gam3Hist, [0, 0] ++ t ++ [a] = y) →
            [0, b] ++ t ∈ gam3Info ([0, 0] ++ t) := by decide
      exact key t hmem b hb (by simpa [hc0] using (hmv3 j _).mp hm |>.2.1)
    · rw [hH1, hH3]
      exact mem_iff_of_leftInv (superIns [0] 0) (superDel [0] 0) (superDel_superIns [0] 0)
        (by decide) (by decide) g
    · obtain ⟨hg, -⟩ := hn
      rw [hH1] at hg
      have key : ∀ y ∈ gam1Hist, some (gam1Player y) = some (gam3Player (superIns [0] 0 y)) := by
        decide
      exact key g hg
    · obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmv1 j g).mp hm
      rw [e] at ha hp ⊢
      rw [mem_info_ofLists, hmv1, mem_info_ofLists]
      constructor
      · intro hg'
        have k1 : ∀ y ∈ gam1Hist, ∀ g' ∈ gam1Info y,
            (∃ z ∈ gam1Hist, g' = z) ∧ (∃ a, ∃ z ∈ gam1Hist, g' ++ [a] = z) := by decide
        have k2 : ∀ y ∈ gam1Hist, ∀ g' ∈ gam1Info y, gam1Player g' = gam1Player y := by decide
        have k3 : ∀ y ∈ gam1Hist, ∀ g' ∈ gam1Info y,
            superIns [0] 0 g' ∈ gam3Info (superIns [0] 0 y) := by decide
        exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
          k3 y hy g' hg'⟩
      · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
        rw [e'] at ha' hp' hin ⊢
        have key : ∀ y ∈ gam1Hist, ∀ z ∈ gam1Hist, (∃ a, ∃ w ∈ gam1Hist, y ++ [a] = w) →
            (∃ a, ∃ w ∈ gam1Hist, z ++ [a] = w) → gam1Player z = gam1Player y →
            superIns [0] 0 z ∈ gam3Info (superIns [0] 0 y) → z ∈ gam1Info y := by
          decide
        exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin
    · obtain ⟨⟨y, hy, e⟩, hy'⟩ := hg
      have key : ∀ y ∈ gam1Hist, (∀ a, ¬ ∃ z ∈ gam1Hist, y ++ [a] = z) →
          gam1Lab y = gam3Lab (superIns [0] 0 y) := by
        decide
      rw [e] at hy' ⊢
      exact key y hy hy'
  exact ⟨hs, claim_11_2_k hs gam3_finite gam1_finite⟩

/-! ### `Γ₅` (Figure 208.1): interchange of moves -/

theorem interSw_interSw [DecidableEq A] {H0 : List (List A)} (hpf : PrefixFree H0)
    (g : List A) : interSw H0 (interSw H0 g) = g := by
  by_cases hex : ∃ h0 ∈ H0, h0 <+: g
  · obtain ⟨h0, hh0, r, rfl⟩ := hex
    rw [interSw_of_mem hpf hh0, interSw_of_mem hpf hh0, swap2_swap2]
  · simp only [not_exists, not_and] at hex
    rw [interSw_of_not hex, interSw_of_not hex]

/-- The histories of `Γ₅` (Figure 208.1): after `r` player 1 chooses `ℓ'`/`r'` first, then
player 2 chooses `ℓ`/`r` without knowing it. -/
def gam5Hist : List (List (Fin 4)) :=
  [[], [0], [1], [0, 2], [0, 3], [1, 2], [1, 3], [1, 2, 0], [1, 2, 1], [1, 3, 0], [1, 3, 1]]

/-- The player function of `Γ₅`. -/
def gam5Player : List (Fin 4) → Fin 2
  | [1, 2] => 1
  | [1, 3] => 1
  | _ => 0

/-- The histories and player function of `Γ₅`. -/
noncomputable abbrev gam5Base : ChanceGameForm (Fin 2) (Fin 4) :=
  ofListNoChance gam5Hist (by decide) (by decide) gam5Player

/-- The information sets of `Γ₅`. -/
def gam5Info : List (Fin 4) → List (List (Fin 4))
  | [] => [[]]
  | [0] => [[0]]
  | [1] => [[1]]
  | [1, 2] => [[1, 2], [1, 3]]
  | [1, 3] => [[1, 2], [1, 3]]
  | _ => []

/-- **Figure 208.1** (O&R, p. 208): the game form `Γ₅`. -/
noncomputable abbrev gam5Form : ImperfectGameForm (Fin 2) (Fin 4) :=
  ofLists gam5Base gam5Hist (fun h => some (gam5Player h)) (fun _ => Iff.rfl) (fun _ => rfl)
    gam5Info (by decide)

/-- The letters of `Γ₅` (Figure 208.1): `(r, ℓ', ℓ) = o³`, `(r, ℓ', r) = o⁵`, `(r, r', ℓ) = o⁴`,
`(r, r', r) = o⁶`. -/
def gam5Lab : List (Fin 4) → Fin 6
  | [0, 2] => 0
  | [0, 3] => 1
  | [1, 2, 0] => 2
  | [1, 3, 0] => 3
  | [1, 2, 1] => 4
  | [1, 3, 1] => 5
  | _ => 0

theorem gam5_finite : gam5Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite gam5Hist (by decide) (by decide) _)

/-- **Claim** (O&R, §11.2, p. 208). `Γ₅` is obtained from `Γ₁` by interchange of moves
(`Γ = Γ₁`, `Γ' = Γ₅`, `h = r`, `i = 2`, `j = 1`, `H' = I₂ = {r}`,
`H'' = I₁ = {(r, ℓ), (r, r)}`), so the two games have the same reduced strategic form. -/
theorem claim_11_2_i : IsInterchange gam1Form gam5Form gam1Lab gam5Lab 1 0 [1] [1, 0] [[1]] ∧
    SameReducedForm gam1 ⟨Fin 4, gam5Form, gam5Lab, gam5_finite⟩ := by
  have hmv5 : ∀ j g, MovesAt gam5Form.base j g ↔ (∃ y ∈ gam5Hist, g = y) ∧
      (∃ a, ∃ y ∈ gam5Hist, g ++ [a] = y) ∧ some (gam5Player g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hmv1 : ∀ j g, MovesAt gam1Form.base j g ↔ (∃ y ∈ gam1Hist, g = y) ∧
      (∃ a, ∃ y ∈ gam1Hist, g ++ [a] = y) ∧ some (gam1Player g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hH5 : ∀ g, g ∈ gam5Form.base.form.H ↔ g ∈ gam5Hist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hH1 : ∀ g, g ∈ gam1Form.base.form.H ↔ g ∈ gam1Hist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hpf : PrefixFree ([[1]] : List (List (Fin 4))) := by
    unfold PrefixFree
    decide
  have hx : IsInterchange gam1Form gam5Form gam1Lab gam5Lab 1 0 [1] [1, 0] [[1]] := by
    refine ⟨by decide, (hmv1 1 [1]).mpr (by decide), (hmv1 0 [1, 0]).mpr (by decide),
      fun h0 hh0 => ?_, fun h0 hh0 c hc => ?_, hpf, fun g => ?_, fun g hn => ?_,
      fun k g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
      fun g hg => ?_⟩
    · rw [mem_info_ofLists]
      revert h0
      decide
    · rw [hH1] at hc
      rw [mem_info_ofLists]
      revert hc c
      revert h0
      decide
    · rw [hH5, hH1]
      constructor
      · intro hg
        have key : ∀ y ∈ gam5Hist, (¬ InterMid [[1]] y ∧ interSw [[1]] y ∈ gam1Hist) ∨
            ∃ h0 ∈ ([[1]] : List (List (Fin 4))), ∃ b c : Fin 4, y = h0 ++ [b] ∧
              h0 ++ [c, b] ∈ gam1Form.base.form.H := by
          simp only [hH1]
          decide
        exact key g hg
      · rintro (⟨hm, hg⟩ | ⟨h0, hh0, b, c, rfl, hc⟩)
        · have key : ∀ y ∈ gam1Hist, ¬ InterMid [[1]] (interSw [[1]] y) →
              interSw [[1]] y ∈ gam5Hist := by decide
          have := key _ hg (by rw [interSw_interSw hpf]; exact hm)
          rwa [interSw_interSw hpf] at this
        · rw [hH1] at hc
          revert hc c b
          revert h0
          decide
    · obtain ⟨hg, -⟩ := hn
      rw [hH5] at hg
      have key : ∀ y ∈ gam5Hist, some (gam5Player y) = if y ∈ ([[1]] : List (List (Fin 4)))
          then some 0 else if InterMid [[1]] y then some 1 else
            some (gam1Player (interSw [[1]] y)) := by decide
      exact key g hg
    · obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmv5 k g).mp hm
      rw [e] at ha hp ⊢
      rw [mem_info_ofLists, hmv5, mem_info_ofLists]
      constructor
      · intro hg'
        have k1 : ∀ y ∈ gam5Hist, ∀ g' ∈ gam5Info y,
            (∃ z ∈ gam5Hist, g' = z) ∧ (∃ a, ∃ z ∈ gam5Hist, g' ++ [a] = z) := by decide
        have k2 : ∀ y ∈ gam5Hist, ∀ g' ∈ gam5Info y, gam5Player g' = gam5Player y := by decide
        have k3 : ∀ y ∈ gam5Hist, ∀ g' ∈ gam5Info y,
            interRep [[1]] [1] [1, 0] g' ∈ gam1Info (interRep [[1]] [1] [1, 0] y) := by
          decide
        exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
          k3 y hy g' hg'⟩
      · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
        rw [e'] at ha' hp' hin ⊢
        have key : ∀ y ∈ gam5Hist, ∀ z ∈ gam5Hist, (∃ a, ∃ w ∈ gam5Hist, y ++ [a] = w) →
            (∃ a, ∃ w ∈ gam5Hist, z ++ [a] = w) → gam5Player z = gam5Player y →
            interRep [[1]] [1] [1, 0] z ∈ gam1Info (interRep [[1]] [1] [1, 0] y) →
              z ∈ gam5Info y := by
          decide
        exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin
    · obtain ⟨⟨y, hy, e⟩, hy'⟩ := hg
      have key : ∀ y ∈ gam5Hist, (∀ a, ¬ ∃ z ∈ gam5Hist, y ++ [a] = z) →
          gam5Lab y = gam1Lab (interSw [[1]] y) := by
        decide
      rw [e] at hy' ⊢
      exact key y hy hy'
  exact ⟨hx, claim_11_2_m hx gam1_finite gam5_finite⟩

end OR.ImperfectInformation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Closing §11.2: chance moves, Thompson's converse, Figures 210.1 and 211.1

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 11, §11.2, pp. 208-211.

## Main results

* Claim 11.2 (n), p. 209 ("the result [Exercise 208.1(b)] holds even for games with chance
  moves") is false: in the one-player game `chGame` (chance chooses `x ∈ {0, 1}` with equal
  probabilities, then the informed player chooses `y ∈ {0, 1}`, letter `y`) the strategies
  `y ≡ 0`, `y = x`, `y ≡ 1` have expected payoffs `0`, `1/2`, `1` (payoff = letter), while every
  strategy of a game whose only nonterminal history is `∅` yields a sure letter or is the only
  strategy. So no such game has the reduced strategic form of `chGame` (`claim_11_2_n`), and by
  `Equivalent.sameReducedForm` none is equivalent to it (`claim_11_2_n_printed_false`).
* No principle creates or removes a chance move (`PrincipleStep.hasChance_iff`,
  `Equivalent.hasChance_iff`; for coalescing through `IsCoalescing.exists_coalExp`).
* Claim 11.2 (o), p. 209 (Thompson's converse) is false as formalised when chance moves are
  allowed: a fair coin toss whose outcomes carry one letter and the game with no move have the
  same reduced strategic form but are not equivalent (`claim_11_2_o_printed_false`). The
  converse for games without chance moves is stated as `ThompsonConverseNoChance` and not
  proved (OPEN: O&R know no elegant proof).
-/

namespace OR.ImperfectInformation

universe u

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation Function

variable {O : Type*}

/-! ### Values in one-player games -/

/-- The expected payoff `w` of the lottery of letters of a strategy of the single player. -/
noncomputable def oneVal (X : LabeledForm Unit O) (w : O → ℝ) (x : X.form.PureStrategy ()) : ℝ :=
  lotteryExpect (X.out fun _ => x) w

/-- Equivalent strategies (Definition 95.1) of the single player have the same value. -/
theorem oneVal_eq_of_equiv {X : LabeledForm Unit O} (w : O → ℝ) {x y : X.form.PureStrategy ()}
    (h : IsEquivalentStrategy (X.sGame fun _ => w) () x y) : oneVal X w x = oneVal X w y := by
  have hi := h (fun _ => x) (fun _ => y) (funext fun j => absurd rfl j.2) rfl rfl ()
  exact (X.indifferent_iff (fun _ => w) () _ _).mp hi

/-- Two one-player games with the same reduced strategic form: if the first has three strategies
with pairwise different values, so has the second. -/
theorem sameReducedForm_three {X Y : LabeledForm Unit O} (hXY : SameReducedForm X Y)
    (w : O → ℝ) {x₁ x₂ x₃ : X.form.PureStrategy ()} (h12 : oneVal X w x₁ ≠ oneVal X w x₂)
    (h13 : oneVal X w x₁ ≠ oneVal X w x₃) (h23 : oneVal X w x₂ ≠ oneVal X w x₃) :
    ∃ y₁ y₂ y₃ : Y.form.PureStrategy (), oneVal Y w y₁ ≠ oneVal Y w y₂ ∧
      oneVal Y w y₁ ≠ oneVal Y w y₃ ∧ oneVal Y w y₂ ≠ oneVal Y w y₃ := by
  obtain ⟨T, hT⟩ := exists_isRepresentativeSet (X.sGame fun _ => w)
  obtain ⟨T', hT'⟩ := exists_isRepresentativeSet (Y.sGame fun _ => w)
  obtain ⟨e, he⟩ := hXY (fun _ => w) T T' hT hT'
  have hr : ∀ x, oneVal X w (repOf hT () x).1 = oneVal X w x :=
    fun x => (oneVal_eq_of_equiv w (repOf_equiv hT () x)).symm
  have key : ∀ x x', oneVal X w x ≠ oneVal X w x' →
      oneVal Y w (e () (repOf hT () x)).1 ≠ oneVal Y w (e () (repOf hT () x')).1 := by
    intro x x' hne heq
    apply hne
    rw [← hr x, ← hr x']
    have hY : Indifferent ((reducedForm (Y.sGame fun _ => w) T').pref ())
        (fun j => e j (repOf hT () x)) (fun j => e j (repOf hT () x')) :=
      (Y.indifferent_iff (fun _ => w) () _ _).mpr heq
    have hX : Indifferent ((reducedForm (X.sGame fun _ => w) T).pref ())
        (fun _ => repOf hT () x) (fun _ => repOf hT () x') :=
      ⟨(he () _ _).mpr hY.1, (he () _ _).mpr hY.2⟩
    exact (X.indifferent_iff (fun _ => w) () _ _).mp hX
  exact ⟨_, _, _, key _ _ h12, key _ _ h13, key _ _ h23⟩

/-- In a one-player game whose only nonterminal history is `∅`, either every strategy yields a
sure letter, or the player has a single strategy. -/
theorem root_only_out (Y : LabeledForm Unit O)
    (hY : ∀ g, Y.form.base.form.IsNonterminal g → g = []) :
    (∀ y : Y.form.PureStrategy (), ∃ o, Y.out (fun _ => y) = PMF.pure o) ∨
      ∀ y y' : Y.form.PureStrategy (), y = y' := by
  by_cases hm : MovesAt Y.form.base () []
  · refine Or.inl fun y => ?_
    have hF := Y.hasFiniteHorizon
    set σ := Y.form.toHistProfile fun _ => y
    set c := Y.form.base.form.act (Y.form.base.fillChance σ) [] hm.1
    refine ⟨Y.lab [c], ?_⟩
    change (Y.form.base.histLottery σ []).map Y.lab = _
    rw [Y.form.base.histLottery_player hF σ hm.1 (by rw [hm.2]; exact Option.some_ne_none _)]
    have hn : ¬ Y.form.base.form.IsNonterminal ([] ++ [c]) := fun h => by
      simpa using hY _ h
    rw [Y.form.base.histLottery_of_not_isNonterminal σ hn, PMF.pure_map]
    rfl
  · refine Or.inr fun y y' => funext fun S => ?_
    obtain ⟨S, h, hh, rfl⟩ := S
    have e := hY h hh.1
    subst e
    exact absurd hh hm

/-! ### The counterexample: chance, then an informed choice -/

/-- The histories of `chGame`: chance chooses `x = 0` or `1`, then the player chooses `y`. -/
def chHist : List (List (Fin 2)) := [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1]]

/-- Chance moves at the root; the player after each move of chance. -/
def chPlayer : List (Fin 2) → Option Unit
  | [] => none
  | _ => some ()

/-- The histories, player function and chance probabilities (`1/2` each) of `chGame`. -/
noncomputable abbrev chBase : ChanceGameForm Unit (Fin 2) where
  form := ExtensiveGameForm.ofList chHist (by decide) (by decide) chPlayer
  chance _ _ := PMF.uniformOfFintype (Fin 2)
  chance_mem h hc a ha := by
    clear ha
    obtain ⟨⟨⟨y, hy, rfl⟩, -⟩, hp⟩ := hc
    have key : ∀ a, ∀ h ∈ chHist, chPlayer h = none → h ++ [a] ∈ chHist := by decide
    exact ExtensiveGameForm.mem_ofList.mpr (key a h hy hp)

/-- The player is informed of the move of chance. -/
def chInfo : List (Fin 2) → List (List (Fin 2))
  | [0] => [[0]]
  | [1] => [[1]]
  | _ => []

/-- The game form of `chGame`. -/
noncomputable abbrev chForm : ImperfectGameForm Unit (Fin 2) :=
  ofLists chBase chHist chPlayer (fun _ => Iff.rfl) (fun _ => rfl) chInfo (by decide)

/-- The letter of `(x, y)` is the player's choice `y`. -/
def chLab : List (Fin 2) → Fin 2
  | [_, y] => y
  | _ => 0

theorem ch_finite : chBase.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite chHist (by decide) (by decide) _)

/-- The one-player game with a chance move of claim 11.2 (n). -/
noncomputable abbrev chGame : LabeledForm.{0} Unit (Fin 2) := ⟨Fin 2, chForm, chLab, ch_finite⟩

theorem ch_movesAt_iff {h : List (Fin 2)} : MovesAt chForm.base () h ↔ h = [0] ∨ h = [1] := by
  rw [movesAt_iff_list (L := chHist) (P := chPlayer) (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    decide
  · rintro (rfl | rfl) <;> decide

theorem ch_isChance : chForm.base.IsChanceHistory [] :=
  ⟨⟨⟨[], by decide, rfl⟩, 0, ⟨[0], by decide, rfl⟩⟩, rfl⟩

/-- `chGame` has a chance move. -/
theorem ch_not_noChance : ¬ NoChance chForm := fun h => h [] ch_isChance

/-- `chGame` has perfect information, so no information set contains a history and a
subhistory. -/
theorem ch_noSubhistoryInfo : NoSubhistoryInfo chForm := by
  intro i h t ht hm hmem
  rcases ch_movesAt_iff.mp hm with rfl | rfl <;>
  · rw [mem_info_ofLists] at hmem
    revert hmem
    rcases t with _ | ⟨x, t⟩
    · exact absurd rfl ht
    · simp [chInfo]

/-- Every action is available at every information set of `chGame`. -/
theorem ch_actionsAt {S : Set (List (Fin 2))} (hS : S ∈ chForm.infoSets ()) (a : Fin 2) :
    a ∈ chForm.actionsAt S := by
  obtain ⟨h, hm, rfl⟩ := hS
  intro g hg
  rw [mem_info_ofLists] at hg
  rcases ch_movesAt_iff.mp hm with rfl | rfl <;>
  · simp only [chInfo, List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    refine ⟨_, ?_, rfl⟩
    revert a
    decide

open Classical in
/-- The strategy choosing `f x` after the move `x` of chance. -/
noncomputable def chStrat (f : Fin 2 → Fin 2) : chForm.PureStrategy () :=
  chForm.mkStrategy (fun S => if [1] ∈ S then f 1 else f 0) fun _ hS => ch_actionsAt hS _

/-- The lottery of letters of `chStrat f`: `f x` with `x` uniform. -/
theorem ch_out (f : Fin 2 → Fin 2) :
    chGame.out (fun _ => chStrat f) =
      (PMF.uniformOfFintype (Fin 2)).bind fun x => PMF.pure (f x) := by
  have hF := chGame.hasFiniteHorizon
  set σ := chForm.toHistProfile fun _ => chStrat f
  change (chForm.base.histLottery σ []).map chLab = _
  rw [chForm.base.histLottery_chance hF σ ch_isChance, PMF.map_bind]
  refine congrArg _ (funext fun x => ?_)
  have hm : MovesAt chForm.base () ([] ++ [x]) := ch_movesAt_iff.mpr (by revert x; decide)
  have hact : chForm.base.form.act (chForm.base.fillChance σ) ([] ++ [x]) hm.1 = f x := by
    refine chForm.act_eq_of_pick _ hm ?_
    unfold chStrat
    rw [chForm.pick_mkStrategy _ _ (chForm.info_mem_infoSets hm)]
    congr 1
    simp only [mem_info_ofLists]
    fin_cases x <;> simp [chInfo]
  rw [chForm.base.histLottery_player hF σ hm.1 (by rw [hm.2]; exact Option.some_ne_none _), hact]
  have hn : ¬ chForm.base.form.IsNonterminal ([] ++ [x] ++ [f x]) := by
    rintro ⟨-, c, ⟨y, hy, e⟩⟩
    have key : ∀ x d c : Fin 2, ∀ y ∈ chHist, [] ++ [x] ++ [d] ++ [c] = y → False := by decide
    exact key x (f x) c y hy e
  rw [chForm.base.histLottery_of_not_isNonterminal σ hn, PMF.pure_map]
  rfl

/-- The payoff `w(o) = o` of the letters. -/
def chW (o : Fin 2) : ℝ := (o : ℕ)

theorem ch_val_const (d : Fin 2) : oneVal chGame chW (chStrat fun _ => d) = chW d := by
  unfold oneVal
  rw [ch_out, PMF.bind_const, lotteryExpect_pure]

theorem ch_val_id : oneVal chGame chW (chStrat id) = 1 / 2 := by
  unfold oneVal
  rw [ch_out]
  simp only [id, PMF.bind_pure]
  rw [lotteryExpect_eq_sum (S := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  simp [Fin.sum_univ_two, PMF.uniformOfFintype_apply, chW]

/-- **Claim** (O&R, §11.2, p. 209), corrected. With chance moves, Exercise 208.1(b) fails
already for the reduced strategic form: the one-player game `chGame` (chance chooses
`x ∈ {0, 1}`, the informed player then chooses the letter `y`), which has perfect information,
has the same reduced strategic form as no game whose only nonterminal history (if any) is `∅`. -/
theorem claim_11_2_n :
    ¬ NoChance chForm ∧ NoSubhistoryInfo chForm ∧
      ¬ ∃ Y : LabeledForm Unit (Fin 2), SameReducedForm chGame Y ∧
        ∀ g, Y.form.base.form.IsNonterminal g → g = [] := by
  refine ⟨ch_not_noChance, ch_noSubhistoryInfo, ?_⟩
  rintro ⟨Y, hXY, hY⟩
  have h0 := ch_val_const 0
  have h1 := ch_val_const 1
  have hid := ch_val_id
  simp only [chW, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at h0 h1
  obtain ⟨y₁, y₂, y₃, h12, h13, h23⟩ := sameReducedForm_three hXY chW
    (x₁ := chStrat fun _ => 0) (x₂ := chStrat id) (x₃ := chStrat fun _ => 1)
    (by rw [h0, hid]; norm_num) (by rw [h0, h1]; norm_num) (by rw [hid, h1]; norm_num)
  rcases root_only_out Y hY with hp | hs
  · obtain ⟨o₁, e₁⟩ := hp y₁
    obtain ⟨o₂, e₂⟩ := hp y₂
    obtain ⟨o₃, e₃⟩ := hp y₃
    simp only [oneVal, e₁, e₂, e₃, lotteryExpect_pure] at h12 h13 h23
    have : ∀ a b c : Fin 2, a = b ∨ a = c ∨ b = c := by decide
    rcases this o₁ o₂ o₃ with e | e | e
    · exact h12 (by rw [e])
    · exact h13 (by rw [e])
    · exact h23 (by rw [e])
  · exact h12 (by rw [hs y₁ y₂])

/-- **Claim** (O&R, §11.2, p. 209): "The result holds even for games with chance moves" is false
as printed. `chGame` is a one-player game with a chance move in which no information set contains
a history and a subhistory, but it is equivalent (by the four principles) to no game whose only
nonterminal history is `∅`: equivalent games have the same reduced strategic form
(`Equivalent.sameReducedForm`), and `claim_11_2_n`. -/
theorem claim_11_2_n_printed_false :
    ¬ NoChance chForm ∧ NoSubhistoryInfo chForm ∧
      ¬ ∃ Y : LabeledForm.{0} Unit (Fin 2), Equivalent chGame Y ∧
        ∀ g, Y.form.base.form.IsNonterminal g → g = [] := by
  refine ⟨ch_not_noChance, ch_noSubhistoryInfo, ?_⟩
  rintro ⟨Y, hXY, hY⟩
  exact claim_11_2_n.2.2 ⟨Y, hXY.sameReducedForm, hY⟩

/-! ### No principle creates or removes a chance move -/

variable {N : Type*}

/-- The game has a history after which chance moves. -/
def HasChance (X : LabeledForm N O) : Prop := ∃ h, X.form.base.IsChanceHistory h

/-- Removing a superfluous move keeps the existence of a chance history. -/
theorem IsSuperfluous.hasChance_iff {A : Type*} [DecidableEq A] {F F' : ImperfectGameForm N A}
    {lab lab' : List A → O} {i : N} {h : List A} {a : A}
    (hs : IsSuperfluous F F' lab lab' i h a) :
    (∃ g, F.base.IsChanceHistory g) ↔ ∃ g, F'.base.IsChanceHistory g := by
  constructor
  · rintro ⟨k, hk⟩
    have toF' : ∀ g, F.base.IsChanceHistory (superIns h a g) → F'.base.IsChanceHistory g := by
      intro g hg
      have hn := (hs.nonterminal_iff g).mpr hg.1
      exact ⟨hn, (hs.player' g hn).trans hg.2⟩
    by_cases hp : h <+: k
    · obtain ⟨t, rfl⟩ := hp
      rcases t with _ | ⟨b, t⟩
      · exact absurd (by simpa using hk) hs.movesAt.not_chance
      · have hb : h ++ [b] ∈ F.base.form.H :=
          F.base.form.mem_of_append_mem _ t (by simpa using hk.1.1)
        have hn : F.base.form.IsNonterminal (h ++ a :: t) := by
          obtain ⟨c, hc⟩ := (ExtensiveGameForm.isNonterminal_iff _).mp hk.1
          refine ⟨(hs.mem_iff b t hb).mpr hk.1.1, c, ?_⟩
          have := (hs.mem_iff b (t ++ [c]) hb).mpr (by simpa using hc)
          simpa using this
        have hpl : F.base.form.player (h ++ a :: t) = none := by
          cases hq : F.base.form.player (h ++ a :: t) with
          | none => rfl
          | some j =>
            have hm : MovesAt F.base j (h ++ a :: t) := ⟨hn, hq⟩
            exact absurd hk (F.info_movesAt j _ hm _ (hs.info_mem b t j hb hm)).not_chance
        refine ⟨h ++ t, toF' _ ?_⟩
        rw [superIns_append]
        exact ⟨hn, hpl⟩
    · exact ⟨k, toF' k (by rw [superIns_of_not hp]; exact hk)⟩
  · rintro ⟨g, hg⟩
    exact ⟨_, (hs.nonterminal_iff g).mp hg.1, (hs.player' g hg.1).symm.trans hg.2⟩

/-- Every history of `Γ` other than the deleted `(h', a)` is the image of a history of the
coalesced game. -/
theorem IsCoalescing.exists_coalExp {A : Type*} {F : ImperfectGameForm N A}
    {F' : ImperfectGameForm N (A ⊕ A)} {lab : List A → O} {lab' : List (A ⊕ A) → O} {i : N}
    {I : Set (List A)} {a : A} (hc : IsCoalescing F F' lab lab' i I a)
    (hF : F.base.form.H.Finite) :
    ∀ n (k : List A), k.length ≤ n → k ∈ F.base.form.H → k ∉ (fun g => g ++ [a]) '' I →
      ∃ g, g ∈ F'.base.form.H ∧ coalExp a g = k := by
  intro n
  induction n with
  | zero =>
    intro k hl _ _
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)]
    refine ⟨[], (hc.mem' []).mpr ⟨F.base.form.nil_mem, fun p x hp => ?_⟩, rfl⟩
    simp at hp
  | succ n ih =>
    intro k hl hk hJ
    rcases List.eq_nil_or_concat k with rfl | ⟨k0, c, rfl⟩
    · exact ih [] (Nat.zero_le _) hk hJ
    · simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hl hk hJ ⊢
      have hk0 : k0 ∈ F.base.form.H := F.base.form.mem_of_append_mem _ _ hk
      by_cases hk0J : k0 ∈ (fun g => g ++ [a]) '' I
      · obtain ⟨p, hpI, rfl⟩ := hk0J
        have hpJ : p ∉ (fun g => g ++ [a]) '' I := fun h => hc.not_mem_of_mem_next hF h hpI
        obtain ⟨gp, hgp, e⟩ := ih p (by simp at hl; omega)
          (F.base.form.mem_of_append_mem _ _ hk0) hpJ
        refine ⟨gp ++ [Sum.inr c], (hc.mem_concat_iff hgp _).mpr ⟨?_, fun _ e' => ?_,
          fun _ _ => e ▸ hpI⟩, ?_⟩
        · rw [e]; simpa using hk
        · exact Sum.inr_ne_inl e'
        · rw [coalExp_concat, e]; simp
      · obtain ⟨g0, hg0, e⟩ := ih k0 (by omega) hk0 hk0J
        refine ⟨g0 ++ [Sum.inl c], (hc.mem_concat_iff hg0 _).mpr ⟨by rw [e]; exact hk,
          fun hI e' => hJ ⟨k0, e ▸ hI, ?_⟩, fun _ e' => (Sum.inl_ne_inr e').elim⟩, ?_⟩
        · rw [Sum.inl_injective e']
        · rw [coalExp_concat, e]; rfl

/-- Coalescing keeps the existence of a chance history. -/
theorem IsCoalescing.hasChance_iff {A : Type*} {F : ImperfectGameForm N A}
    {F' : ImperfectGameForm N (A ⊕ A)} {lab : List A → O} {lab' : List (A ⊕ A) → O} {i : N}
    {I : Set (List A)} {a : A} (hc : IsCoalescing F F' lab lab' i I a)
    (hF : F.base.form.H.Finite) :
    (∃ g, F.base.IsChanceHistory g) ↔ ∃ g, F'.base.IsChanceHistory g := by
  constructor
  · rintro ⟨k, hk⟩
    have hJ : k ∉ (fun g => g ++ [a]) '' I := fun h =>
      (F.movesAt_of_mem hc.next_infoSets h).not_chance hk
    obtain ⟨g, hg, rfl⟩ := hc.exists_coalExp hF _ k le_rfl hk.1.1 hJ
    have hn := (hc.nonterminal_iff hg).mpr hk.1
    exact ⟨g, hn, (hc.player' g hn).trans hk.2⟩
  · rintro ⟨g, hg⟩
    exact ⟨_, (hc.nonterminal_iff hg.1.1).mp hg.1, (hc.player' g hg.1).symm.trans hg.2⟩

/-- Interchange of moves keeps the existence of a chance history. -/
theorem IsInterchange.hasChance_iff {A : Type*} [DecidableEq A] {F F' : ImperfectGameForm N A}
    {lab lab' : List A → O} {i j : N} {hi hj : List A} {H0 : List (List A)}
    (hx : IsInterchange F F' lab lab' i j hi hj H0) :
    (∃ g, F.base.IsChanceHistory g) ↔ ∃ g, F'.base.IsChanceHistory g := by
  have hnt : ∀ g, InterOrd H0 g →
      (F'.base.form.IsNonterminal g ↔ F.base.form.IsNonterminal (interSw H0 g)) := by
    intro g hg
    unfold ExtensiveGameForm.IsNonterminal
    rw [hx.mem_ord hg.2]
    simp only [hx.mem_ord_concat hg]
  have hpl : ∀ g, InterOrd H0 g → F'.base.form.IsNonterminal g →
      F'.base.form.player g = F.base.form.player (interSw H0 g) := by
    intro g hg hn
    rw [hx.player' g hn]
    simp [hg.1, hg.2]
  constructor
  · rintro ⟨k, hk⟩
    have hinv := interSw_interSw hx.prefixFree k
    have hord : InterOrd H0 (interSw H0 k) := by
      constructor
      · intro hm
        have e1 : interSw H0 (interSw H0 k) = interSw H0 k := by
          have := interSw_of_mem hx.prefixFree hm []
          simpa [swap2] using this
        have e : k = interSw H0 k := hinv.symm.trans e1
        exact (hx.movesAt_of_mem (e ▸ hm)).not_chance hk
      · intro hm
        obtain ⟨h0, hh0, b, e⟩ := interMid_iff.mp hm
        have e' : k = h0 ++ [b] := by
          rw [← hinv, e]
          have := interSw_of_mem hx.prefixFree hh0 [b]
          simpa [swap2] using this
        have hmem : h0 ++ [b] ∈ F.base.form.H := e' ▸ hk.1.1
        exact (F.info_movesAt j hj hx.movesAt_j _ (hx.next h0 hh0 b hmem)).not_chance (e' ▸ hk)
    have hn : F'.base.form.IsNonterminal (interSw H0 k) :=
      (hnt _ hord).mpr (by rw [hinv]; exact hk.1)
    exact ⟨_, hn, (hpl _ hord hn).trans (by rw [hinv]; exact hk.2)⟩
  · rintro ⟨g, hg⟩
    have hord : InterOrd H0 g := by
      constructor
      · intro hm
        exact (hx.movesAt_h0 hm).not_chance hg
      · intro hm
        obtain ⟨h0, hh0, b, rfl⟩ := interMid_iff.mp hm
        exact (hx.movesAt_mid hh0 hg.1.1).not_chance hg
    exact ⟨_, (hnt g hord).mp hg.1, ((hpl g hord hg.1).symm.trans hg.2)⟩

/-- **Claim** (O&R, §11.2, pp. 205-209). None of the four principles creates or removes a chance
move: one step keeps the existence of a chance history. -/
theorem PrincipleStep.hasChance_iff {X Y : LabeledForm.{u} N O} (h : PrincipleStep X Y) :
    HasChance X ↔ HasChance Y := by
  rcases h with ⟨A, F, F', lab, hF, hF', i, I, hs, rfl, rfl⟩ |
      ⟨A, _, F, F', lab, lab', hF, hF', i, h, a, hs, rfl, rfl⟩ |
      ⟨A, F, F', lab, lab', hF, hF', i, I, a, hs, rfl, rfl⟩ |
      ⟨A, _, F, F', lab, lab', hF, hF', i, j, hi, hj, H0, hs, rfl, rfl⟩
  · change (∃ g, F.base.IsChanceHistory g) ↔ ∃ g, F'.base.IsChanceHistory g
    rw [hs.base_eq]
  · exact hs.hasChance_iff
  · exact hs.hasChance_iff hF
  · exact hs.hasChance_iff

/-- Games equivalent according to the principles both have, or both lack, a chance move. -/
theorem Equivalent.hasChance_iff {X Y : LabeledForm.{u} N O} (h : Equivalent X Y) :
    HasChance X ↔ HasChance Y := by
  induction h with
  | rel x y hxy => exact hxy.hasChance_iff
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-! ### Thompson's converse fails with chance moves -/

/-- The histories of `coinGame`: chance chooses `0` or `1`, and the game ends. -/
def coinHist : List (List (Fin 2)) := [[], [0], [1]]

/-- Chance moves at the root. -/
def coinPlayer : List (Fin 2) → Option Unit
  | _ => none

/-- The game form in which chance tosses a fair coin and nothing else happens. -/
noncomputable abbrev coinBase : ChanceGameForm Unit (Fin 2) where
  form := ExtensiveGameForm.ofList coinHist (by decide) (by decide) coinPlayer
  chance _ _ := PMF.uniformOfFintype (Fin 2)
  chance_mem h hc a ha := by
    clear ha
    obtain ⟨⟨⟨y, hy, e0⟩, b, ⟨z, hz, e⟩⟩, -⟩ := hc
    subst e0
    have key : ∀ a b, ∀ h ∈ coinHist, ∀ z ∈ coinHist, h ++ [b] = z → h ++ [a] ∈ coinHist := by
      decide
    exact ExtensiveGameForm.mem_ofList.mpr (key a b h hy z hz e)

/-- `coinGame` as a game form with (empty) information sets. -/
noncomputable abbrev coinForm : ImperfectGameForm Unit (Fin 2) :=
  ofLists coinBase coinHist coinPlayer (fun _ => Iff.rfl) (fun _ => rfl) (fun _ => [])
    (by decide)

theorem coin_finite : coinBase.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite coinHist (by decide) (by decide) _)

/-- A fair coin toss whose two outcomes are the same event. -/
noncomputable abbrev coinGame : LabeledForm.{0} Unit Unit :=
  ⟨Fin 2, coinForm, fun _ => (), coin_finite⟩

/-- The game with no move. -/
noncomputable abbrev emptyBase : ChanceGameForm Unit (Fin 2) :=
  ofListNoChance [[]] (by decide) (by decide) fun _ => ()

/-- The game with no move, as a game form. -/
noncomputable abbrev emptyForm : ImperfectGameForm Unit (Fin 2) :=
  ofLists emptyBase [[]] (fun _ => some ()) (fun _ => Iff.rfl) (fun _ => rfl) (fun _ => [])
    (by decide)

theorem empty_finite : emptyBase.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite [[]] (by decide) (by decide) _)

/-- The game with no move and the single letter `()`. -/
noncomputable abbrev emptyGame : LabeledForm.{0} Unit Unit :=
  ⟨Fin 2, emptyForm, fun _ => (), empty_finite⟩

theorem coin_not_movesAt (h : List (Fin 2)) : ¬ MovesAt coinForm.base () h :=
  fun hm => Option.some_ne_none _ (hm.2.symm.trans rfl)

theorem empty_not_movesAt (h : List (Fin 2)) : ¬ MovesAt emptyForm.base () h := by
  rintro ⟨⟨⟨y, hy, e0⟩, c, ⟨z, hz, e⟩⟩, -⟩
  subst e0
  revert e
  revert z
  revert c
  revert h
  decide

/-- Two lotteries over a single letter are equal. -/
theorem pmf_unit_eq (p q : PMF Unit) : p = q := by
  ext x
  have hp := p.tsum_coe
  have hq := q.tsum_coe
  rw [tsum_fintype, Fintype.sum_unique] at hp hq
  rw [Subsingleton.elim x default, hp, hq]

/-- **Claim** (O&R, §11.2, p. 209; Thompson 1952), false as stated when chance moves are
allowed. The fair coin toss `coinGame` (both outcomes the same letter) and the game `emptyGame`
with no move have the same reduced strategic form, no information set of either contains a
history and a subhistory, but they are not equivalent according to the four principles: none of
them creates or removes a chance move (`Equivalent.hasChance_iff`). So `ThompsonConverse` fails;
the converse is meant for games without chance moves (`ThompsonConverseNoChance`, OPEN). -/
theorem claim_11_2_o_printed_false : ¬ ThompsonConverse.{0, 0, 0} Unit Unit := by
  intro hT
  have hc : HasChance coinGame :=
    ⟨[], ⟨⟨[], by decide, rfl⟩, 0, ⟨[0], by decide, rfl⟩⟩, rfl⟩
  have he : ¬ HasChance emptyGame := by
    rintro ⟨h, ⟨⟨y, hy, e0⟩, c, ⟨z, hz, e⟩⟩, -⟩
    subst e0
    revert e
    revert z
    revert c
    revert h
    decide
  have hR : SameReducedForm coinGame emptyGame := by
    have x0 : coinForm.PureStrategy () := fun S => absurd S.2.choose_spec.1
      (coin_not_movesAt _)
    have y0 : emptyForm.PureStrategy () := fun S => absurd S.2.choose_spec.1
      (empty_not_movesAt _)
    exact IsCorrespondence.sameReducedForm (R := fun _ _ _ => True)
      ⟨fun _ _ => ⟨y0, trivial⟩, fun _ _ => ⟨x0, trivial⟩, fun _ _ _ => pmf_unit_eq _ _⟩
  have hns : ∀ F : ImperfectGameForm Unit (Fin 2), (∀ h, ¬ MovesAt F.base () h) →
      NoSubhistoryInfo F := fun F hF i h _ _ hm => absurd hm (hF h)
  exact he ((hT coinGame emptyGame (hns _ coin_not_movesAt) (hns _ empty_not_movesAt)
    hR).hasChance_iff.mp hc)

/-- Thompson's converse for games without chance moves (the setting in which O&R's four
principles, which never act on chance moves, can apply): any two finite games without chance
moves in which no information set contains a history and a subhistory, and which have the same
reduced strategic form, are equivalent according to the principles. Not proved (OPEN). -/
def ThompsonConverseNoChance (N O : Type*) [Finite N] : Prop :=
  ∀ X Y : LabeledForm.{u} N O, NoChance X.form → NoChance Y.form → NoSubhistoryInfo X.form →
    NoSubhistoryInfo Y.form → SameReducedForm X Y → Equivalent X Y

end OR.ImperfectInformation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The chain of transformations of Figures 210.1 and 211.1 (O&R §11.2, pp. 209-211)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 11, §11.2, claim 11.2 (p): starting
with the game at the top of Figure 210.1, a series of transformations, each an instance of one of
the four principles, leads to the game with simultaneous moves at the bottom of Figure 211.1.

## The games

Actions are `0` (left) and `1` (right); player 1 is `0`, player 2 is `1`; the letters
`o¹, …, o⁵` are `0, …, 4`. `f210G1` is the top game of Figure 210.1, `f210G2`, `f210G3`,
`f210G4` the next three games of Figure 210.1, `f210G5` the top game of Figure 211.1,
`f210G6` the middle one, and `f210G9` the bottom one. `f210G5a`, `f210G5b` are the games after
removing one and two of the "three superfluous moves" (at `(r, r)`, then at `(ℓ, ℓ)`; the third
is at `(ℓ, r)`), and `f210G7`, `f210G8` the games after the first and second coalescing
(player 1's two moves; then player 2's moves after `ℓ`, then after `r`). Coalescing names the
new actions `Sum.inr b`, so the action types of `f210G7`, `f210G8`, `f210G9` are
`Fin 2 ⊕ Fin 2` and its iterates.

## Main result

* `f210_step1`-`f210_step8c`: each of the ten transformations is an instance of a principle:
  superfluous moves (`f210_step1`, `f210_step3`, `f210_step4a`, `f210_step4b`, `f210_step4c`),
  interchange (`f210_step2`), inflation-deflation (`f210_step5`), coalescing (`f210_step6`,
  `f210_step7`, `f210_step8`).
* `claim_11_2_p`: the top game of Figure 210.1 and the bottom game of Figure 211.1 are
  equivalent according to the principles and have the same reduced strategic form; in the
  latter player 2 moves once, not informed of player 1's move.

## Departures

The book counts thirteen transformations ("coalescing moves (six times)"). Coalescing as the
book defines it (p. 208) acts on a whole information set: player 1's two moves are coalesced in
one step and player 2's two moves in two steps (one for each of her first actions), so three
coalescings suffice and the chain has ten steps.
-/

namespace OR.ImperfectInformation

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation Function

variable {A : Type*}

/-! ### Building blocks -/

/-- The information sets given by a list: the member containing `h` (empty if none). -/
def setsInfo [DecidableEq A] (sets : List (List (List A))) (h : List A) : List (List A) :=
  (sets.find? fun S => S.any fun x => decide (x = h)).getD []

/-- The player function of the first two games: player 2 after `ℓ` and after `r`. -/
def f210PA : List (Fin 2) → Fin 2
  | [0] => 1
  | [1] => 1
  | _ => 0

/-- The player function of the third game: player 2 after `ℓ` and after `(r, ·)`. -/
def f210PB : List (Fin 2) → Fin 2
  | [0] => 1
  | [1, 0] => 1
  | [1, 1] => 1
  | _ => 0

/-- The player function of the fourth to sixth games: player 1 at `∅` and after `r`. -/
def f210PC : List (Fin 2) → Fin 2
  | [] => 0
  | [1] => 0
  | _ => 1

/-- The player function of the coalesced games: player 1 at `∅`, player 2 elsewhere. -/
def f210PR : List A → Fin 2
  | [] => 0
  | _ :: _ => 1

/-- The actions after the first coalescing. -/
abbrev f210T1 : Type := Fin 2 ⊕ Fin 2

/-- The actions after the second coalescing. -/
abbrev f210T2 : Type := f210T1 ⊕ f210T1

/-- The actions after the third coalescing. -/
abbrev f210T3 : Type := f210T2 ⊕ f210T2

/-! ### Coalescing at an information set given by a list: decidable descriptions -/

/-- Decoding a history of `Γ` into the game coalesced at the information set listed by `L` with
the move `a` (`p` is the part already read; `pend` says that it ends with `a` at a member of
`L`, so the next action `b` is the new action `ab`). -/
def coalDecodeAux [DecidableEq A] (L : List (List A)) (a : A) :
    Bool → List A → List A → List (A ⊕ A)
  | pend, _, [] => if pend then [Sum.inl a] else []
  | pend, p, c :: r =>
    if pend then Sum.inr c :: coalDecodeAux L a false (p ++ [c]) r
    else if p ∈ L ∧ c = a then coalDecodeAux L a true (p ++ [c]) r
    else Sum.inl c :: coalDecodeAux L a false (p ++ [c]) r

/-- Well-formedness of a history of the coalesced game, computably (`p` the part read). -/
def coalWFb [DecidableEq A] (L : List (List A)) (a : A) : List A → List (A ⊕ A) → Bool
  | _, [] => true
  | p, Sum.inl c :: g => !(decide (p ∈ L) && decide (c = a)) && coalWFb L a (p ++ [c]) g
  | p, Sum.inr b :: g => decide (p ∈ L) && coalWFb L a (p ++ [a, b]) g

theorem coalExp_cons (a : A) (x : A ⊕ A) (g : List (A ⊕ A)) :
    coalExp a (x :: g) = coalDec a x ++ coalExp a g := by
  simp [coalExp]

theorem coalDecodeAux_coalExp [DecidableEq A] {L : List (List A)} {a : A} :
    ∀ (g g0 : List (A ⊕ A)), CoalWF {x | x ∈ L} a (g0 ++ g) →
      coalDecodeAux L a false (coalExp a g0) (coalExp a g) = g
  | [], _, _ => by simp [coalDecodeAux]
  | Sum.inl c :: g, g0, hw => by
    have h1 := (hw g0 (Sum.inl c) (by simp)).1
    have hne : ¬ (coalExp a g0 ∈ L ∧ c = a) := fun ⟨hL, e⟩ => h1 hL (by rw [e])
    have ih := coalDecodeAux_coalExp g (g0 ++ [Sum.inl c]) (by simpa using hw)
    rw [coalExp_concat, coalDec_inl] at ih
    simp only [coalExp_cons, coalDec_inl, List.singleton_append, coalDecodeAux,
      Bool.false_eq_true, ↓reduceIte, hne, ih]
  | Sum.inr b :: g, g0, hw => by
    have h2 : coalExp a g0 ∈ L := (hw g0 (Sum.inr b) (by simp)).2 b rfl
    have ih := coalDecodeAux_coalExp g (g0 ++ [Sum.inr b]) (by simpa using hw)
    rw [coalExp_concat, coalDec_inr] at ih
    have e : coalExp a (Sum.inr b :: g) = a :: b :: coalExp a g := by
      simp [coalExp_cons]
    rw [e]
    simp only [coalDecodeAux, Bool.false_eq_true, ↓reduceIte, h2, and_self, List.append_assoc,
      List.singleton_append, ih]

theorem coalWFb_inl [DecidableEq A] (L : List (List A)) (a : A) (p : List A) (c : A)
    (g : List (A ⊕ A)) : coalWFb L a p (Sum.inl c :: g) = true ↔
      ¬ (p ∈ L ∧ c = a) ∧ coalWFb L a (p ++ [c]) g = true := by
  simp only [coalWFb, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, not_and_or]

theorem coalWFb_inr [DecidableEq A] (L : List (List A)) (a : A) (p : List A) (b : A)
    (g : List (A ⊕ A)) : coalWFb L a p (Sum.inr b :: g) = true ↔
      p ∈ L ∧ coalWFb L a (p ++ [a, b]) g = true := by
  simp [coalWFb]

theorem coalWF_append_iff [DecidableEq A] {L : List (List A)} {a : A} :
    ∀ (g g0 : List (A ⊕ A)), CoalWF {x | x ∈ L} a (g0 ++ g) ↔
      CoalWF {x | x ∈ L} a g0 ∧ coalWFb L a (coalExp a g0) g = true
  | [], g0 => by simp [coalWFb]
  | x :: g, g0 => by
    have e : g0 ++ x :: g = (g0 ++ [x]) ++ g := by simp
    rw [e, coalWF_append_iff g (g0 ++ [x]), coalWF_concat, coalExp_concat]
    rcases x with c | b
    · rw [coalWFb_inl, coalDec_inl]
      constructor
      · rintro ⟨⟨hw, h1, -⟩, h3⟩
        exact ⟨hw, fun ⟨hL, e⟩ => h1 hL (by rw [e]), h3⟩
      · rintro ⟨hw, h1, h3⟩
        exact ⟨⟨hw, fun hL e => h1 ⟨hL, Sum.inl_injective e⟩, fun _ e => by simp at e⟩, h3⟩
    · rw [coalWFb_inr, coalDec_inr]
      constructor
      · rintro ⟨⟨hw, -, h2⟩, h3⟩
        exact ⟨hw, h2 b rfl, h3⟩
      · rintro ⟨hw, h1, h3⟩
        exact ⟨⟨hw, fun _ e => by simp at e, fun _ _ => h1⟩, h3⟩

theorem coalWF_iff_coalWFb [DecidableEq A] {L : List (List A)} {a : A} (g : List (A ⊕ A)) :
    CoalWF {x | x ∈ L} a g ↔ coalWFb L a [] g = true := by
  have h := coalWF_append_iff (L := L) (a := a) g []
  simp only [List.nil_append, coalExp_nil] at h
  rw [h]
  have h0 : CoalWF {x | x ∈ L} a [] := fun p x hp => by simp at hp
  simp [h0]

/-- The histories of a game coalesced at the information set listed by `L`, from finite
lists. -/
theorem mem_iff_coalDecode [DecidableEq A] {a : A} {L : List (List A)} {HL : List (List A)}
    {HL' : List (List (A ⊕ A))}
    (h1 : ∀ y ∈ HL', coalExp a y ∈ HL ∧ coalWFb L a [] y = true)
    (h2 : ∀ y ∈ HL, coalWFb L a [] (coalDecodeAux L a false [] y) = true →
      coalExp a (coalDecodeAux L a false [] y) = y → coalDecodeAux L a false [] y ∈ HL')
    (g : List (A ⊕ A)) :
    g ∈ HL' ↔ coalExp a g ∈ HL ∧ CoalWF {x | x ∈ L} a g := by
  rw [coalWF_iff_coalWFb]
  constructor
  · exact h1 g
  · rintro ⟨hL, hw⟩
    have e : coalDecodeAux L a false [] (coalExp a g) = g :=
      coalDecodeAux_coalExp g [] (by simpa using (coalWF_iff_coalWFb g).mpr hw)
    have := h2 _ hL (by rw [e]; exact hw) (by rw [e])
    rwa [e] at this

/-! ### The games -/

/-- The histories of the game `f210G1` (Figures 210.1/211.1). -/
def f210G1Hist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 1, 0], [1, 1, 1]]

/-- The histories and player function of `f210G1`. -/
noncomputable abbrev f210G1Base : ChanceGameForm (Fin 2) (Fin 2) :=
  ofListNoChance f210G1Hist (by decide) (by decide) f210PA

/-- An information set of `f210G1`. -/
def f210G1S0 : List (List (Fin 2)) :=
  [[]]

/-- An information set of `f210G1`. -/
def f210G1S1 : List (List (Fin 2)) :=
  [[0]]

/-- An information set of `f210G1`. -/
def f210G1S2 : List (List (Fin 2)) :=
  [[1]]

/-- An information set of `f210G1`. -/
def f210G1S3 : List (List (Fin 2)) :=
  [[1, 1]]

/-- The information sets of `f210G1`. -/
def f210G1Info : List (Fin 2) → List (List (Fin 2)) :=
  setsInfo [f210G1S0, f210G1S1, f210G1S2, f210G1S3]

/-- The game form `f210G1`. -/
noncomputable abbrev f210G1Form : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists f210G1Base f210G1Hist (fun h => some (f210PA h)) (fun _ => Iff.rfl)
    (fun _ => rfl) f210G1Info (by decide)

/-- The letters of `f210G1` (`o¹, …, o⁵` as `0, …, 4`). -/
def f210G1Lab : List (Fin 2) → Fin 5
  | [0, 0] => 0
  | [0, 1] => 1
  | [1, 0] => 2
  | [1, 1, 0] => 3
  | [1, 1, 1] => 4
  | _ => 0

theorem f210G1_finite : f210G1Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite f210G1Hist (by decide) (by decide) _)

/-- The labelled game `f210G1`. -/
noncomputable abbrev f210G1L : LabeledForm.{0} (Fin 2) (Fin 5) :=
  ⟨Fin 2, f210G1Form, f210G1Lab, f210G1_finite⟩

/-- The histories of the game `f210G2` (Figures 210.1/211.1). -/
def f210G2Hist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]

/-- The histories and player function of `f210G2`. -/
noncomputable abbrev f210G2Base : ChanceGameForm (Fin 2) (Fin 2) :=
  ofListNoChance f210G2Hist (by decide) (by decide) f210PA

/-- An information set of `f210G2`. -/
def f210G2S0 : List (List (Fin 2)) :=
  [[]]

/-- An information set of `f210G2`. -/
def f210G2S1 : List (List (Fin 2)) :=
  [[0]]

/-- An information set of `f210G2`. -/
def f210G2S2 : List (List (Fin 2)) :=
  [[1]]

/-- An information set of `f210G2`. -/
def f210G2S3 : List (List (Fin 2)) :=
  [[1, 0], [1, 1]]

/-- The information sets of `f210G2`. -/
def f210G2Info : List (Fin 2) → List (List (Fin 2)) :=
  setsInfo [f210G2S0, f210G2S1, f210G2S2, f210G2S3]

/-- The game form `f210G2`. -/
noncomputable abbrev f210G2Form : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists f210G2Base f210G2Hist (fun h => some (f210PA h)) (fun _ => Iff.rfl)
    (fun _ => rfl) f210G2Info (by decide)

/-- The letters of `f210G2` (`o¹, …, o⁵` as `0, …, 4`). -/
def f210G2Lab : List (Fin 2) → Fin 5
  | [0, 0] => 0
  | [0, 1] => 1
  | [1, 0, 0] => 2
  | [1, 0, 1] => 2
  | [1, 1, 0] => 3
  | [1, 1, 1] => 4
  | _ => 0

theorem f210G2_finite : f210G2Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite f210G2Hist (by decide) (by decide) _)

/-- The labelled game `f210G2`. -/
noncomputable abbrev f210G2L : LabeledForm.{0} (Fin 2) (Fin 5) :=
  ⟨Fin 2, f210G2Form, f210G2Lab, f210G2_finite⟩

/-- The histories of the game `f210G3` (Figures 210.1/211.1). -/
def f210G3Hist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]

/-- The histories and player function of `f210G3`. -/
noncomputable abbrev f210G3Base : ChanceGameForm (Fin 2) (Fin 2) :=
  ofListNoChance f210G3Hist (by decide) (by decide) f210PB

/-- An information set of `f210G3`. -/
def f210G3S0 : List (List (Fin 2)) :=
  [[]]

/-- An information set of `f210G3`. -/
def f210G3S1 : List (List (Fin 2)) :=
  [[0]]

/-- An information set of `f210G3`. -/
def f210G3S2 : List (List (Fin 2)) :=
  [[1]]

/-- An information set of `f210G3`. -/
def f210G3S3 : List (List (Fin 2)) :=
  [[1, 0], [1, 1]]

/-- The information sets of `f210G3`. -/
def f210G3Info : List (Fin 2) → List (List (Fin 2)) :=
  setsInfo [f210G3S0, f210G3S1, f210G3S2, f210G3S3]

/-- The game form `f210G3`. -/
noncomputable abbrev f210G3Form : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists f210G3Base f210G3Hist (fun h => some (f210PB h)) (fun _ => Iff.rfl)
    (fun _ => rfl) f210G3Info (by decide)

/-- The letters of `f210G3` (`o¹, …, o⁵` as `0, …, 4`). -/
def f210G3Lab : List (Fin 2) → Fin 5
  | [0, 0] => 0
  | [0, 1] => 1
  | [1, 0, 0] => 2
  | [1, 0, 1] => 3
  | [1, 1, 0] => 2
  | [1, 1, 1] => 4
  | _ => 0

theorem f210G3_finite : f210G3Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite f210G3Hist (by decide) (by decide) _)

/-- The labelled game `f210G3`. -/
noncomputable abbrev f210G3L : LabeledForm.{0} (Fin 2) (Fin 5) :=
  ⟨Fin 2, f210G3Form, f210G3Lab, f210G3_finite⟩

/-- The histories of the game `f210G4` (Figures 210.1/211.1). -/
def f210G4Hist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1],
    [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 1, 0], [1, 0, 1, 1]]

/-- The histories and player function of `f210G4`. -/
noncomputable abbrev f210G4Base : ChanceGameForm (Fin 2) (Fin 2) :=
  ofListNoChance f210G4Hist (by decide) (by decide) f210PC

/-- An information set of `f210G4`. -/
def f210G4S0 : List (List (Fin 2)) :=
  [[]]

/-- An information set of `f210G4`. -/
def f210G4S1 : List (List (Fin 2)) :=
  [[1]]

/-- An information set of `f210G4`. -/
def f210G4S2 : List (List (Fin 2)) :=
  [[0], [1, 0]]

/-- An information set of `f210G4`. -/
def f210G4S3 : List (List (Fin 2)) :=
  [[1, 0, 0], [1, 0, 1], [1, 1]]

/-- The information sets of `f210G4`. -/
def f210G4Info : List (Fin 2) → List (List (Fin 2)) :=
  setsInfo [f210G4S0, f210G4S1, f210G4S2, f210G4S3]

/-- The game form `f210G4`. -/
noncomputable abbrev f210G4Form : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists f210G4Base f210G4Hist (fun h => some (f210PC h)) (fun _ => Iff.rfl)
    (fun _ => rfl) f210G4Info (by decide)

/-- The letters of `f210G4` (`o¹, …, o⁵` as `0, …, 4`). -/
def f210G4Lab : List (Fin 2) → Fin 5
  | [0, 0] => 0
  | [0, 1] => 1
  | [1, 0, 0, 0] => 2
  | [1, 0, 0, 1] => 3
  | [1, 0, 1, 0] => 2
  | [1, 0, 1, 1] => 3
  | [1, 1, 0] => 2
  | [1, 1, 1] => 4
  | _ => 0

theorem f210G4_finite : f210G4Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite f210G4Hist (by decide) (by decide) _)

/-- The labelled game `f210G4`. -/
noncomputable abbrev f210G4L : LabeledForm.{0} (Fin 2) (Fin 5) :=
  ⟨Fin 2, f210G4Form, f210G4Lab, f210G4_finite⟩

/-- The histories of the game `f210G5` (Figures 210.1/211.1). -/
def f210G5Hist : List (List (Fin 2)) :=
  [[], [0], [1], [1, 0], [1, 1], [0, 0], [0, 1], [0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1],
    [1, 0, 0], [1, 0, 1], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 1, 0], [1, 0, 1, 1], [1, 1, 0],
    [1, 1, 1], [1, 1, 0, 0], [1, 1, 0, 1], [1, 1, 1, 0], [1, 1, 1, 1]]

/-- The histories and player function of `f210G5`. -/
noncomputable abbrev f210G5Base : ChanceGameForm (Fin 2) (Fin 2) :=
  ofListNoChance f210G5Hist (by decide) (by decide) f210PC

/-- An information set of `f210G5`. -/
def f210G5S0 : List (List (Fin 2)) :=
  [[]]

/-- An information set of `f210G5`. -/
def f210G5S1 : List (List (Fin 2)) :=
  [[1]]

/-- An information set of `f210G5`. -/
def f210G5S2 : List (List (Fin 2)) :=
  [[0], [1, 0], [1, 1]]

/-- An information set of `f210G5`. -/
def f210G5S3 : List (List (Fin 2)) :=
  [[0, 0], [0, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]

/-- The information sets of `f210G5`. -/
def f210G5Info : List (Fin 2) → List (List (Fin 2)) :=
  setsInfo [f210G5S0, f210G5S1, f210G5S2, f210G5S3]

/-- The game form `f210G5`. -/
noncomputable abbrev f210G5Form : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists f210G5Base f210G5Hist (fun h => some (f210PC h)) (fun _ => Iff.rfl)
    (fun _ => rfl) f210G5Info (by decide)

/-- The letters of `f210G5` (`o¹, …, o⁵` as `0, …, 4`). -/
def f210G5Lab : List (Fin 2) → Fin 5
  | [0, 0, 0] => 0
  | [0, 0, 1] => 0
  | [0, 1, 0] => 1
  | [0, 1, 1] => 1
  | [1, 0, 0, 0] => 2
  | [1, 0, 0, 1] => 3
  | [1, 0, 1, 0] => 2
  | [1, 0, 1, 1] => 3
  | [1, 1, 0, 0] => 2
  | [1, 1, 0, 1] => 4
  | [1, 1, 1, 0] => 2
  | [1, 1, 1, 1] => 4
  | _ => 0

theorem f210G5_finite : f210G5Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite f210G5Hist (by decide) (by decide) _)

/-- The labelled game `f210G5`. -/
noncomputable abbrev f210G5L : LabeledForm.{0} (Fin 2) (Fin 5) :=
  ⟨Fin 2, f210G5Form, f210G5Lab, f210G5_finite⟩

/-- The histories of the game `f210G5a` (Figures 210.1/211.1). -/
def f210G5aHist : List (List (Fin 2)) :=
  [[], [0], [1], [1, 0], [1, 1], [0, 0], [0, 1], [0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1],
    [1, 0, 0], [1, 0, 1], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 1, 0], [1, 0, 1, 1], [1, 1, 0],
    [1, 1, 1]]

/-- The histories and player function of `f210G5a`. -/
noncomputable abbrev f210G5aBase : ChanceGameForm (Fin 2) (Fin 2) :=
  ofListNoChance f210G5aHist (by decide) (by decide) f210PC

/-- An information set of `f210G5a`. -/
def f210G5aS0 : List (List (Fin 2)) :=
  [[]]

/-- An information set of `f210G5a`. -/
def f210G5aS1 : List (List (Fin 2)) :=
  [[1]]

/-- An information set of `f210G5a`. -/
def f210G5aS2 : List (List (Fin 2)) :=
  [[0], [1, 0]]

/-- An information set of `f210G5a`. -/
def f210G5aS3 : List (List (Fin 2)) :=
  [[0, 0], [0, 1], [1, 0, 0], [1, 0, 1], [1, 1]]

/-- The information sets of `f210G5a`. -/
def f210G5aInfo : List (Fin 2) → List (List (Fin 2)) :=
  setsInfo [f210G5aS0, f210G5aS1, f210G5aS2, f210G5aS3]

/-- The game form `f210G5a`. -/
noncomputable abbrev f210G5aForm : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists f210G5aBase f210G5aHist (fun h => some (f210PC h)) (fun _ => Iff.rfl)
    (fun _ => rfl) f210G5aInfo (by decide)

/-- The letters of `f210G5a` (`o¹, …, o⁵` as `0, …, 4`). -/
def f210G5aLab : List (Fin 2) → Fin 5
  | [0, 0, 0] => 0
  | [0, 0, 1] => 0
  | [0, 1, 0] => 1
  | [0, 1, 1] => 1
  | [1, 0, 0, 0] => 2
  | [1, 0, 0, 1] => 3
  | [1, 0, 1, 0] => 2
  | [1, 0, 1, 1] => 3
  | [1, 1, 0] => 2
  | [1, 1, 1] => 4
  | _ => 0

theorem f210G5a_finite : f210G5aBase.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite f210G5aHist (by decide) (by decide) _)

/-- The labelled game `f210G5a`. -/
noncomputable abbrev f210G5aL : LabeledForm.{0} (Fin 2) (Fin 5) :=
  ⟨Fin 2, f210G5aForm, f210G5aLab, f210G5a_finite⟩

/-- The histories of the game `f210G5b` (Figures 210.1/211.1). -/
def f210G5bHist : List (List (Fin 2)) :=
  [[], [0], [1], [1, 0], [1, 1], [0, 0], [0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1],
    [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 1, 0], [1, 0, 1, 1], [1, 1, 0], [1, 1, 1]]

/-- The histories and player function of `f210G5b`. -/
noncomputable abbrev f210G5bBase : ChanceGameForm (Fin 2) (Fin 2) :=
  ofListNoChance f210G5bHist (by decide) (by decide) f210PC

/-- An information set of `f210G5b`. -/
def f210G5bS0 : List (List (Fin 2)) :=
  [[]]

/-- An information set of `f210G5b`. -/
def f210G5bS1 : List (List (Fin 2)) :=
  [[1]]

/-- An information set of `f210G5b`. -/
def f210G5bS2 : List (List (Fin 2)) :=
  [[0], [1, 0]]

/-- An information set of `f210G5b`. -/
def f210G5bS3 : List (List (Fin 2)) :=
  [[0, 1], [1, 0, 0], [1, 0, 1], [1, 1]]

/-- The information sets of `f210G5b`. -/
def f210G5bInfo : List (Fin 2) → List (List (Fin 2)) :=
  setsInfo [f210G5bS0, f210G5bS1, f210G5bS2, f210G5bS3]

/-- The game form `f210G5b`. -/
noncomputable abbrev f210G5bForm : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists f210G5bBase f210G5bHist (fun h => some (f210PC h)) (fun _ => Iff.rfl)
    (fun _ => rfl) f210G5bInfo (by decide)

/-- The letters of `f210G5b` (`o¹, …, o⁵` as `0, …, 4`). -/
def f210G5bLab : List (Fin 2) → Fin 5
  | [0, 1, 0] => 1
  | [0, 1, 1] => 1
  | [1, 0, 0, 0] => 2
  | [1, 0, 0, 1] => 3
  | [1, 0, 1, 0] => 2
  | [1, 0, 1, 1] => 3
  | [1, 1, 0] => 2
  | [1, 1, 1] => 4
  | [0, 0] => 0
  | _ => 0

theorem f210G5b_finite : f210G5bBase.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite f210G5bHist (by decide) (by decide) _)

/-- The labelled game `f210G5b`. -/
noncomputable abbrev f210G5bL : LabeledForm.{0} (Fin 2) (Fin 5) :=
  ⟨Fin 2, f210G5bForm, f210G5bLab, f210G5b_finite⟩

/-- An information set of `f210G6`. -/
def f210G6S0 : List (List (Fin 2)) :=
  [[]]

/-- An information set of `f210G6`. -/
def f210G6S1 : List (List (Fin 2)) :=
  [[1]]

/-- An information set of `f210G6`. -/
def f210G6S2 : List (List (Fin 2)) :=
  [[0], [1, 0], [1, 1]]

/-- An information set of `f210G6`. -/
def f210G6S3 : List (List (Fin 2)) :=
  [[0, 0], [1, 0, 0], [1, 1, 0]]

/-- An information set of `f210G6`. -/
def f210G6S4 : List (List (Fin 2)) :=
  [[0, 1], [1, 0, 1], [1, 1, 1]]

/-- The information sets of `f210G6`. -/
def f210G6Info : List (Fin 2) → List (List (Fin 2)) :=
  setsInfo [f210G6S0, f210G6S1, f210G6S2, f210G6S3, f210G6S4]

/-- The game form `f210G6`. -/
noncomputable abbrev f210G6Form : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists f210G5Base f210G5Hist (fun h => some (f210PC h)) (fun _ => Iff.rfl)
    (fun _ => rfl) f210G6Info (by decide)

/-- The labelled game `f210G6`. -/
noncomputable abbrev f210G6L : LabeledForm.{0} (Fin 2) (Fin 5) :=
  ⟨Fin 2, f210G6Form, f210G5Lab, f210G5_finite⟩

/-- The histories of the game `f210G7` (Figures 210.1/211.1). -/
def f210G7Hist : List (List (f210T1)) :=
  [[], [(.inl 0)], [(.inr 0)], [(.inr 1)], [(.inl 0), (.inl 0)], [(.inl 0), (.inl 1)],
    [(.inl 0), (.inl 0), (.inl 0)], [(.inl 0), (.inl 0), (.inl 1)], [(.inl 0), (.inl 1), (.inl 0)],
    [(.inl 0), (.inl 1), (.inl 1)], [(.inr 0), (.inl 0)], [(.inr 0), (.inl 1)],
    [(.inr 0), (.inl 0), (.inl 0)], [(.inr 0), (.inl 0), (.inl 1)], [(.inr 0), (.inl 1), (.inl 0)],
    [(.inr 0), (.inl 1), (.inl 1)], [(.inr 1), (.inl 0)], [(.inr 1), (.inl 1)],
    [(.inr 1), (.inl 0), (.inl 0)], [(.inr 1), (.inl 0), (.inl 1)], [(.inr 1), (.inl 1), (.inl 0)],
    [(.inr 1), (.inl 1), (.inl 1)]]

/-- The histories and player function of `f210G7`. -/
noncomputable abbrev f210G7Base : ChanceGameForm (Fin 2) (f210T1) :=
  ofListNoChance f210G7Hist (by decide)
    (by let _ : BEq (f210T1) := instBEqOfDecidableEq; decide) f210PR

/-- An information set of `f210G7`. -/
def f210G7S0 : List (List (f210T1)) :=
  [[]]

/-- An information set of `f210G7`. -/
def f210G7S1 : List (List (f210T1)) :=
  [[(.inl 0)], [(.inr 0)], [(.inr 1)]]

/-- An information set of `f210G7`. -/
def f210G7S2 : List (List (f210T1)) :=
  [[(.inl 0), (.inl 0)], [(.inr 0), (.inl 0)], [(.inr 1), (.inl 0)]]

/-- An information set of `f210G7`. -/
def f210G7S3 : List (List (f210T1)) :=
  [[(.inl 0), (.inl 1)], [(.inr 0), (.inl 1)], [(.inr 1), (.inl 1)]]

/-- The information sets of `f210G7`. -/
def f210G7Info : List (f210T1) → List (List (f210T1)) :=
  setsInfo [f210G7S0, f210G7S1, f210G7S2, f210G7S3]

set_option synthInstance.maxSize 2048 in
/-- The game form `f210G7`. -/
noncomputable abbrev f210G7Form : ImperfectGameForm (Fin 2) (f210T1) :=
  ofLists f210G7Base f210G7Hist (fun h => some (f210PR h)) (fun _ => Iff.rfl)
    (fun _ => rfl) f210G7Info (by let _ : BEq (f210T1) := instBEqOfDecidableEq; decide)

/-- The letters of `f210G7` (`o¹, …, o⁵` as `0, …, 4`). -/
def f210G7Lab (g : List (f210T1)) : Fin 5 := f210G5Lab (coalExp 1 g)

theorem f210G7_finite : f210G7Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite f210G7Hist (by decide)
      (by let _ : BEq (f210T1) := instBEqOfDecidableEq; decide) _)

/-- The labelled game `f210G7`. -/
noncomputable abbrev f210G7L : LabeledForm.{0} (Fin 2) (Fin 5) :=
  ⟨f210T1, f210G7Form, f210G7Lab, f210G7_finite⟩

/-- The histories of the game `f210G8` (Figures 210.1/211.1). -/
def f210G8Hist : List (List (f210T2)) :=
  [[], [(.inl (.inl 0))], [(.inl (.inr 0))], [(.inl (.inr 1))], [(.inl (.inl 0)), (.inl (.inl 1))],
    [(.inl (.inl 0)), (.inr (.inl 0))], [(.inl (.inl 0)), (.inr (.inl 1))],
    [(.inl (.inl 0)), (.inl (.inl 1)), (.inl (.inl 0))],
    [(.inl (.inl 0)), (.inl (.inl 1)), (.inl (.inl 1))], [(.inl (.inr 0)), (.inl (.inl 1))],
    [(.inl (.inr 0)), (.inr (.inl 0))], [(.inl (.inr 0)), (.inr (.inl 1))],
    [(.inl (.inr 0)), (.inl (.inl 1)), (.inl (.inl 0))],
    [(.inl (.inr 0)), (.inl (.inl 1)), (.inl (.inl 1))], [(.inl (.inr 1)), (.inl (.inl 1))],
    [(.inl (.inr 1)), (.inr (.inl 0))], [(.inl (.inr 1)), (.inr (.inl 1))],
    [(.inl (.inr 1)), (.inl (.inl 1)), (.inl (.inl 0))],
    [(.inl (.inr 1)), (.inl (.inl 1)), (.inl (.inl 1))]]

/-- The histories and player function of `f210G8`. -/
noncomputable abbrev f210G8Base : ChanceGameForm (Fin 2) (f210T2) :=
  ofListNoChance f210G8Hist (by decide)
    (by let _ : BEq (f210T2) := instBEqOfDecidableEq; decide) f210PR

/-- An information set of `f210G8`. -/
def f210G8S0 : List (List (f210T2)) :=
  [[]]

/-- An information set of `f210G8`. -/
def f210G8S1 : List (List (f210T2)) :=
  [[(.inl (.inl 0))], [(.inl (.inr 0))], [(.inl (.inr 1))]]

/-- An information set of `f210G8`. -/
def f210G8S2 : List (List (f210T2)) :=
  [[(.inl (.inl 0)), (.inl (.inl 1))], [(.inl (.inr 0)), (.inl (.inl 1))],
    [(.inl (.inr 1)), (.inl (.inl 1))]]

/-- The information sets of `f210G8`. -/
def f210G8Info : List (f210T2) → List (List (f210T2)) :=
  setsInfo [f210G8S0, f210G8S1, f210G8S2]

set_option synthInstance.maxSize 2048 in
/-- The game form `f210G8`. -/
noncomputable abbrev f210G8Form : ImperfectGameForm (Fin 2) (f210T2) :=
  ofLists f210G8Base f210G8Hist (fun h => some (f210PR h)) (fun _ => Iff.rfl)
    (fun _ => rfl) f210G8Info (by let _ : BEq (f210T2) := instBEqOfDecidableEq; decide)

/-- The letters of `f210G8` (`o¹, …, o⁵` as `0, …, 4`). -/
def f210G8Lab (g : List (f210T2)) : Fin 5 := f210G7Lab (coalExp (.inl 0) g)

theorem f210G8_finite : f210G8Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite f210G8Hist (by decide)
      (by let _ : BEq (f210T2) := instBEqOfDecidableEq; decide) _)

/-- The labelled game `f210G8`. -/
noncomputable abbrev f210G8L : LabeledForm.{0} (Fin 2) (Fin 5) :=
  ⟨f210T2, f210G8Form, f210G8Lab, f210G8_finite⟩

/-- The histories of the game `f210G9` (Figures 210.1/211.1). -/
def f210G9Hist : List (List (f210T3)) :=
  [[], [(.inl (.inl (.inl 0)))], [(.inl (.inl (.inr 0)))], [(.inl (.inl (.inr 1)))],
    [(.inl (.inl (.inl 0))), (.inl (.inr (.inl 0)))],
    [(.inl (.inl (.inl 0))), (.inl (.inr (.inl 1)))],
    [(.inl (.inl (.inl 0))), (.inr (.inl (.inl 0)))],
    [(.inl (.inl (.inl 0))), (.inr (.inl (.inl 1)))],
    [(.inl (.inl (.inr 0))), (.inl (.inr (.inl 0)))],
    [(.inl (.inl (.inr 0))), (.inl (.inr (.inl 1)))],
    [(.inl (.inl (.inr 0))), (.inr (.inl (.inl 0)))],
    [(.inl (.inl (.inr 0))), (.inr (.inl (.inl 1)))],
    [(.inl (.inl (.inr 1))), (.inl (.inr (.inl 0)))],
    [(.inl (.inl (.inr 1))), (.inl (.inr (.inl 1)))],
    [(.inl (.inl (.inr 1))), (.inr (.inl (.inl 0)))],
    [(.inl (.inl (.inr 1))), (.inr (.inl (.inl 1)))]]

/-- The histories and player function of `f210G9`. -/
noncomputable abbrev f210G9Base : ChanceGameForm (Fin 2) (f210T3) :=
  ofListNoChance f210G9Hist (by decide)
    (by let _ : BEq (f210T3) := instBEqOfDecidableEq; decide) f210PR

/-- An information set of `f210G9`. -/
def f210G9S0 : List (List (f210T3)) :=
  [[]]

/-- An information set of `f210G9`. -/
def f210G9S1 : List (List (f210T3)) :=
  [[(.inl (.inl (.inl 0)))], [(.inl (.inl (.inr 0)))], [(.inl (.inl (.inr 1)))]]

/-- The information sets of `f210G9`. -/
def f210G9Info : List (f210T3) → List (List (f210T3)) :=
  setsInfo [f210G9S0, f210G9S1]

set_option synthInstance.maxSize 2048 in
/-- The game form `f210G9`. -/
noncomputable abbrev f210G9Form : ImperfectGameForm (Fin 2) (f210T3) :=
  ofLists f210G9Base f210G9Hist (fun h => some (f210PR h)) (fun _ => Iff.rfl)
    (fun _ => rfl) f210G9Info (by let _ : BEq (f210T3) := instBEqOfDecidableEq; decide)

/-- The letters of `f210G9` (`o¹, …, o⁵` as `0, …, 4`). -/
def f210G9Lab (g : List (f210T3)) : Fin 5 := f210G8Lab (coalExp (.inl (.inl 1)) g)

theorem f210G9_finite : f210G9Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite f210G9Hist (by decide)
      (by let _ : BEq (f210T3) := instBEqOfDecidableEq; decide) _)

/-- The labelled game `f210G9`. -/
noncomputable abbrev f210G9L : LabeledForm.{0} (Fin 2) (Fin 5) :=
  ⟨f210T3, f210G9Form, f210G9Lab, f210G9_finite⟩
/-! ### The ten transformations -/

/-- **Claim** (O&R, §11.2, pp. 209-211). Figure 210.1, first step: the top game `f210G1` is `f210G2`
with the superfluous move of player 1 after `(r, ℓ)` removed. -/
theorem f210_step1 : IsSuperfluous f210G2Form f210G1Form f210G2Lab f210G1Lab 0 [1, 0] 0 := by
  have hmvX : ∀ j g, MovesAt f210G2Form.base j g ↔ (∃ y ∈ f210G2Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G2Hist, g ++ [a] = y) ∧ some (f210PA g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hmvY : ∀ j g, MovesAt f210G1Form.base j g ↔ (∃ y ∈ f210G1Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G1Hist, g ++ [a] = y) ∧ some (f210PA g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hHX : ∀ g, g ∈ f210G2Form.base.form.H ↔ g ∈ f210G2Hist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hHY : ∀ g, g ∈ f210G1Form.base.form.H ↔ g ∈ f210G1Hist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hc0 : ∀ t : List (Fin 2), [1, 0] ++ (0 : Fin 2) :: t = [1, 0, 0] ++ t := fun _ => rfl
  have hcb : ∀ (b : Fin 2) (t : List (Fin 2)), [1, 0] ++ b :: t = [1, 0, b] ++ t := fun _ _ => rfl
  refine ⟨(hmvX 0 [1, 0]).mpr (by decide), (hHX _).mpr (by decide), fun b t hb => ?_,
    fun b t hb ht => ?_, fun b t j hb hm => ?_,
    fun b t hb hc => (not_isChance_ofListNoChance _ hc).elim, fun g => ?_, fun g hn => ?_,
    fun j g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
    fun g hg => ?_⟩
  · rw [hHX, hHX, hc0, hcb, ← mem_contsIn, ← mem_contsIn]
    rw [hHX] at hb
    have key : ∀ b : Fin 2, [1, 0] ++ [b] ∈ f210G2Hist → contsIn [1, 0, 0] f210G2Hist =
        contsIn [1, 0, b] f210G2Hist := by decide
    rw [key b hb]
  · rw [hHX] at hb
    have hmem := (hHX _).mp ht.1
    rw [hc0, ← mem_contsIn] at hmem
    rw [hc0, hcb]
    have key : ∀ t ∈ contsIn [1, 0, 0] f210G2Hist, ∀ b : Fin 2, [1, 0] ++ [b] ∈ f210G2Hist →
        f210G2Lab ([1, 0, 0] ++ t) = f210G2Lab ([1, 0, b] ++ t) := by decide
    exact key t hmem b hb
  · rw [hHX] at hb
    obtain ⟨⟨y, hy, e⟩, -, -⟩ := (hmvX j _).mp hm
    have hmem : [1, 0, 0] ++ t ∈ f210G2Hist := by rw [← hc0, e]; exact hy
    rw [← mem_contsIn] at hmem
    rw [mem_info_ofLists, hc0, hcb]
    have key : ∀ t ∈ contsIn [1, 0, 0] f210G2Hist, ∀ b : Fin 2, [1, 0] ++ [b] ∈ f210G2Hist →
        (∃ a, ∃ y ∈ f210G2Hist, [1, 0, 0] ++ t ++ [a] = y) →
          [1, 0, b] ++ t ∈ f210G2Info ([1, 0, 0] ++ t) := by decide
    exact key t hmem b hb (by simpa [hc0] using (hmvX j _).mp hm |>.2.1)
  · rw [hHY, hHX]
    exact mem_iff_of_leftInv (superIns [1, 0] 0) (superDel [1, 0] 0) (superDel_superIns [1, 0] 0)
      (by decide) (by decide) g
  · obtain ⟨hg, ha⟩ := hn
    rw [hHY] at hg
    have key : ∀ y ∈ f210G1Hist, (∃ a, ∃ z ∈ f210G1Hist, y ++ [a] = z) →
        some (f210PA y) = some (f210PA (superIns [1, 0] 0 y)) := by
      decide
    exact key g hg ha
  · obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmvY j g).mp hm
    rw [e] at ha hp ⊢
    rw [mem_info_ofLists, hmvY, mem_info_ofLists]
    constructor
    · intro hg'
      have k1 : ∀ y ∈ f210G1Hist, ∀ g' ∈ f210G1Info y,
          (∃ z ∈ f210G1Hist, g' = z) ∧ (∃ a, ∃ z ∈ f210G1Hist, g' ++ [a] = z) := by decide
      have k2 : ∀ y ∈ f210G1Hist, ∀ g' ∈ f210G1Info y, f210PA g' = f210PA y := by decide
      have k3 : ∀ y ∈ f210G1Hist, ∀ g' ∈ f210G1Info y,
          superIns [1, 0] 0 g' ∈ f210G2Info (superIns [1, 0] 0 y) := by decide
      exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
        k3 y hy g' hg'⟩
    · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
      rw [e'] at ha' hp' hin ⊢
      have key : ∀ y ∈ f210G1Hist, ∀ z ∈ f210G1Hist, (∃ a, ∃ w ∈ f210G1Hist, y ++ [a] = w) →
          (∃ a, ∃ w ∈ f210G1Hist, z ++ [a] = w) → f210PA z = f210PA y →
          superIns [1, 0] 0 z ∈ f210G2Info (superIns [1, 0] 0 y) → z ∈ f210G1Info y := by
        decide
      exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin
  · obtain ⟨⟨y, hy, e⟩, hy'⟩ := hg
    have key : ∀ y ∈ f210G1Hist, (∀ a, ¬ ∃ z ∈ f210G1Hist, y ++ [a] = z) →
        f210G1Lab y = f210G2Lab (superIns [1, 0] 0 y) := by
      decide
    rw [e] at hy' ⊢
    exact key y hy hy'

/-- **Claim** (O&R, §11.2, pp. 209-211). Figure 210.1, second step: `f210G3` is obtained from
`f210G2` by interchanging player 2's move after `r` and player 1's following move. -/
theorem f210_step2 :
    IsInterchange f210G2Form f210G3Form f210G2Lab f210G3Lab 1 0 [1] [1, 0] [[1]] := by
  have hmvY : ∀ j g, MovesAt f210G3Form.base j g ↔ (∃ y ∈ f210G3Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G3Hist, g ++ [a] = y) ∧ some (f210PB g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hmvX : ∀ j g, MovesAt f210G2Form.base j g ↔ (∃ y ∈ f210G2Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G2Hist, g ++ [a] = y) ∧ some (f210PA g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hHY : ∀ g, g ∈ f210G3Form.base.form.H ↔ g ∈ f210G3Hist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hHX : ∀ g, g ∈ f210G2Form.base.form.H ↔ g ∈ f210G2Hist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hpf : PrefixFree ([[1]] : List (List (Fin 2))) := by
    unfold PrefixFree
    decide
  refine ⟨by decide, (hmvX 1 [1]).mpr (by decide), (hmvX 0 [1, 0]).mpr (by decide),
    fun h0 hh0 => ?_, fun h0 hh0 c hc => ?_, hpf, fun g => ?_, fun g hn => ?_,
    fun k g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
    fun g hg => ?_⟩
  · rw [mem_info_ofLists]
    revert h0
    decide
  · rw [hHX] at hc
    rw [mem_info_ofLists]
    revert hc c
    revert h0
    decide
  · rw [hHY, hHX]
    constructor
    · intro hg
      have key : ∀ y ∈ f210G3Hist, (¬ InterMid [[1]] y ∧ interSw [[1]] y ∈ f210G2Hist) ∨
          ∃ h0 ∈ ([[1]] : List (List (Fin 2))), ∃ b c : Fin 2, y = h0 ++ [b] ∧
            h0 ++ [c, b] ∈ f210G2Form.base.form.H := by
        simp only [hHX]
        decide
      exact key g hg
    · rintro (⟨hm, hg⟩ | ⟨h0, hh0, b, c, rfl, hc⟩)
      · have key : ∀ y ∈ f210G2Hist, ¬ InterMid [[1]] (interSw [[1]] y) →
            interSw [[1]] y ∈ f210G3Hist := by decide
        have := key _ hg (by rw [interSw_interSw hpf]; exact hm)
        rwa [interSw_interSw hpf] at this
      · rw [hHX] at hc
        revert hc c b
        revert h0
        decide
  · obtain ⟨hg, ha⟩ := hn
    rw [hHY] at hg
    have key : ∀ y ∈ f210G3Hist, (∃ a, ∃ z ∈ f210G3Hist, y ++ [a] = z) →
        some (f210PB y) = if y ∈ ([[1]] : List (List (Fin 2)))
        then some 0 else if InterMid [[1]] y then some 1 else
          some (f210PA (interSw [[1]] y)) := by decide
    exact key g hg ha
  · obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmvY k g).mp hm
    rw [e] at ha hp ⊢
    rw [mem_info_ofLists, hmvY, mem_info_ofLists]
    constructor
    · intro hg'
      have k1 : ∀ y ∈ f210G3Hist, ∀ g' ∈ f210G3Info y,
          (∃ z ∈ f210G3Hist, g' = z) ∧ (∃ a, ∃ z ∈ f210G3Hist, g' ++ [a] = z) := by decide
      have k2 : ∀ y ∈ f210G3Hist, ∀ g' ∈ f210G3Info y, f210PB g' = f210PB y := by decide
      have k3 : ∀ y ∈ f210G3Hist, ∀ g' ∈ f210G3Info y,
          interRep [[1]] [1] [1, 0] g' ∈ f210G2Info (interRep [[1]] [1] [1, 0] y) := by
        decide
      exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
        k3 y hy g' hg'⟩
    · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
      rw [e'] at ha' hp' hin ⊢
      have key : ∀ y ∈ f210G3Hist, ∀ z ∈ f210G3Hist, (∃ a, ∃ w ∈ f210G3Hist, y ++ [a] = w) →
          (∃ a, ∃ w ∈ f210G3Hist, z ++ [a] = w) → f210PB z = f210PB y →
          interRep [[1]] [1] [1, 0] z ∈ f210G2Info (interRep [[1]] [1] [1, 0] y) →
            z ∈ f210G3Info y := by
        decide
      exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin
  · obtain ⟨⟨y, hy, e⟩, hy'⟩ := hg
    have key : ∀ y ∈ f210G3Hist, (∀ a, ¬ ∃ z ∈ f210G3Hist, y ++ [a] = z) →
        f210G3Lab y = f210G2Lab (interSw [[1]] y) := by
      decide
    rw [e] at hy' ⊢
    exact key y hy hy'

/-- **Claim** (O&R, §11.2, pp. 209-211). Figure 210.1, third step: `f210G3` is `f210G4` with player
2's superfluous move after `(r, ℓ)` removed. -/
theorem f210_step3 : IsSuperfluous f210G4Form f210G3Form f210G4Lab f210G3Lab 1 [1, 0] 0 := by
  have hmvX : ∀ j g, MovesAt f210G4Form.base j g ↔ (∃ y ∈ f210G4Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G4Hist, g ++ [a] = y) ∧ some (f210PC g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hmvY : ∀ j g, MovesAt f210G3Form.base j g ↔ (∃ y ∈ f210G3Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G3Hist, g ++ [a] = y) ∧ some (f210PB g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hHX : ∀ g, g ∈ f210G4Form.base.form.H ↔ g ∈ f210G4Hist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hHY : ∀ g, g ∈ f210G3Form.base.form.H ↔ g ∈ f210G3Hist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hc0 : ∀ t : List (Fin 2), [1, 0] ++ (0 : Fin 2) :: t = [1, 0, 0] ++ t := fun _ => rfl
  have hcb : ∀ (b : Fin 2) (t : List (Fin 2)), [1, 0] ++ b :: t = [1, 0, b] ++ t := fun _ _ => rfl
  refine ⟨(hmvX 1 [1, 0]).mpr (by decide), (hHX _).mpr (by decide), fun b t hb => ?_,
    fun b t hb ht => ?_, fun b t j hb hm => ?_,
    fun b t hb hc => (not_isChance_ofListNoChance _ hc).elim, fun g => ?_, fun g hn => ?_,
    fun j g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
    fun g hg => ?_⟩
  · rw [hHX, hHX, hc0, hcb, ← mem_contsIn, ← mem_contsIn]
    rw [hHX] at hb
    have key : ∀ b : Fin 2, [1, 0] ++ [b] ∈ f210G4Hist → contsIn [1, 0, 0] f210G4Hist =
        contsIn [1, 0, b] f210G4Hist := by decide
    rw [key b hb]
  · rw [hHX] at hb
    have hmem := (hHX _).mp ht.1
    rw [hc0, ← mem_contsIn] at hmem
    rw [hc0, hcb]
    have key : ∀ t ∈ contsIn [1, 0, 0] f210G4Hist, ∀ b : Fin 2, [1, 0] ++ [b] ∈ f210G4Hist →
        f210G4Lab ([1, 0, 0] ++ t) = f210G4Lab ([1, 0, b] ++ t) := by decide
    exact key t hmem b hb
  · rw [hHX] at hb
    obtain ⟨⟨y, hy, e⟩, -, -⟩ := (hmvX j _).mp hm
    have hmem : [1, 0, 0] ++ t ∈ f210G4Hist := by rw [← hc0, e]; exact hy
    rw [← mem_contsIn] at hmem
    rw [mem_info_ofLists, hc0, hcb]
    have key : ∀ t ∈ contsIn [1, 0, 0] f210G4Hist, ∀ b : Fin 2, [1, 0] ++ [b] ∈ f210G4Hist →
        (∃ a, ∃ y ∈ f210G4Hist, [1, 0, 0] ++ t ++ [a] = y) →
          [1, 0, b] ++ t ∈ f210G4Info ([1, 0, 0] ++ t) := by decide
    exact key t hmem b hb (by simpa [hc0] using (hmvX j _).mp hm |>.2.1)
  · rw [hHY, hHX]
    exact mem_iff_of_leftInv (superIns [1, 0] 0) (superDel [1, 0] 0) (superDel_superIns [1, 0] 0)
      (by decide) (by decide) g
  · obtain ⟨hg, ha⟩ := hn
    rw [hHY] at hg
    have key : ∀ y ∈ f210G3Hist, (∃ a, ∃ z ∈ f210G3Hist, y ++ [a] = z) →
        some (f210PB y) = some (f210PC (superIns [1, 0] 0 y)) := by
      decide
    exact key g hg ha
  · obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmvY j g).mp hm
    rw [e] at ha hp ⊢
    rw [mem_info_ofLists, hmvY, mem_info_ofLists]
    constructor
    · intro hg'
      have k1 : ∀ y ∈ f210G3Hist, ∀ g' ∈ f210G3Info y,
          (∃ z ∈ f210G3Hist, g' = z) ∧ (∃ a, ∃ z ∈ f210G3Hist, g' ++ [a] = z) := by decide
      have k2 : ∀ y ∈ f210G3Hist, ∀ g' ∈ f210G3Info y, f210PB g' = f210PB y := by decide
      have k3 : ∀ y ∈ f210G3Hist, ∀ g' ∈ f210G3Info y,
          superIns [1, 0] 0 g' ∈ f210G4Info (superIns [1, 0] 0 y) := by decide
      exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
        k3 y hy g' hg'⟩
    · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
      rw [e'] at ha' hp' hin ⊢
      have key : ∀ y ∈ f210G3Hist, ∀ z ∈ f210G3Hist, (∃ a, ∃ w ∈ f210G3Hist, y ++ [a] = w) →
          (∃ a, ∃ w ∈ f210G3Hist, z ++ [a] = w) → f210PB z = f210PB y →
          superIns [1, 0] 0 z ∈ f210G4Info (superIns [1, 0] 0 y) → z ∈ f210G3Info y := by
        decide
      exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin
  · obtain ⟨⟨y, hy, e⟩, hy'⟩ := hg
    have key : ∀ y ∈ f210G3Hist, (∀ a, ¬ ∃ z ∈ f210G3Hist, y ++ [a] = z) →
        f210G3Lab y = f210G4Lab (superIns [1, 0] 0 y) := by
      decide
    rw [e] at hy' ⊢
    exact key y hy hy'

/-- **Claim** (O&R, §11.2, pp. 209-211). Figure 211.1, first of the three superfluous moves:
`f210G5a` is `f210G5` with player 2's superfluous move after `(r, r)` removed. -/
theorem f210_step4a : IsSuperfluous f210G5Form f210G5aForm f210G5Lab f210G5aLab 1 [1, 1] 0 := by
  have hmvX : ∀ j g, MovesAt f210G5Form.base j g ↔ (∃ y ∈ f210G5Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G5Hist, g ++ [a] = y) ∧ some (f210PC g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hmvY : ∀ j g, MovesAt f210G5aForm.base j g ↔ (∃ y ∈ f210G5aHist, g = y) ∧
      (∃ a, ∃ y ∈ f210G5aHist, g ++ [a] = y) ∧ some (f210PC g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hHX : ∀ g, g ∈ f210G5Form.base.form.H ↔ g ∈ f210G5Hist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hHY : ∀ g, g ∈ f210G5aForm.base.form.H ↔ g ∈ f210G5aHist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hc0 : ∀ t : List (Fin 2), [1, 1] ++ (0 : Fin 2) :: t = [1, 1, 0] ++ t := fun _ => rfl
  have hcb : ∀ (b : Fin 2) (t : List (Fin 2)), [1, 1] ++ b :: t = [1, 1, b] ++ t := fun _ _ => rfl
  refine ⟨(hmvX 1 [1, 1]).mpr (by decide), (hHX _).mpr (by decide), fun b t hb => ?_,
    fun b t hb ht => ?_, fun b t j hb hm => ?_,
    fun b t hb hc => (not_isChance_ofListNoChance _ hc).elim, fun g => ?_, fun g hn => ?_,
    fun j g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
    fun g hg => ?_⟩
  · rw [hHX, hHX, hc0, hcb, ← mem_contsIn, ← mem_contsIn]
    rw [hHX] at hb
    have key : ∀ b : Fin 2, [1, 1] ++ [b] ∈ f210G5Hist → contsIn [1, 1, 0] f210G5Hist =
        contsIn [1, 1, b] f210G5Hist := by decide
    rw [key b hb]
  · rw [hHX] at hb
    have hmem := (hHX _).mp ht.1
    rw [hc0, ← mem_contsIn] at hmem
    rw [hc0, hcb]
    have key : ∀ t ∈ contsIn [1, 1, 0] f210G5Hist, ∀ b : Fin 2, [1, 1] ++ [b] ∈ f210G5Hist →
        f210G5Lab ([1, 1, 0] ++ t) = f210G5Lab ([1, 1, b] ++ t) := by decide
    exact key t hmem b hb
  · rw [hHX] at hb
    obtain ⟨⟨y, hy, e⟩, -, -⟩ := (hmvX j _).mp hm
    have hmem : [1, 1, 0] ++ t ∈ f210G5Hist := by rw [← hc0, e]; exact hy
    rw [← mem_contsIn] at hmem
    rw [mem_info_ofLists, hc0, hcb]
    have key : ∀ t ∈ contsIn [1, 1, 0] f210G5Hist, ∀ b : Fin 2, [1, 1] ++ [b] ∈ f210G5Hist →
        (∃ a, ∃ y ∈ f210G5Hist, [1, 1, 0] ++ t ++ [a] = y) →
          [1, 1, b] ++ t ∈ f210G5Info ([1, 1, 0] ++ t) := by decide
    exact key t hmem b hb (by simpa [hc0] using (hmvX j _).mp hm |>.2.1)
  · rw [hHY, hHX]
    exact mem_iff_of_leftInv (superIns [1, 1] 0) (superDel [1, 1] 0) (superDel_superIns [1, 1] 0)
      (by decide) (by decide) g
  · obtain ⟨hg, ha⟩ := hn
    rw [hHY] at hg
    have key : ∀ y ∈ f210G5aHist, (∃ a, ∃ z ∈ f210G5aHist, y ++ [a] = z) →
        some (f210PC y) = some (f210PC (superIns [1, 1] 0 y)) := by
      decide
    exact key g hg ha
  · obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmvY j g).mp hm
    rw [e] at ha hp ⊢
    rw [mem_info_ofLists, hmvY, mem_info_ofLists]
    constructor
    · intro hg'
      have k1 : ∀ y ∈ f210G5aHist, ∀ g' ∈ f210G5aInfo y,
          (∃ z ∈ f210G5aHist, g' = z) ∧ (∃ a, ∃ z ∈ f210G5aHist, g' ++ [a] = z) := by decide
      have k2 : ∀ y ∈ f210G5aHist, ∀ g' ∈ f210G5aInfo y, f210PC g' = f210PC y := by decide
      have k3 : ∀ y ∈ f210G5aHist, ∀ g' ∈ f210G5aInfo y,
          superIns [1, 1] 0 g' ∈ f210G5Info (superIns [1, 1] 0 y) := by decide
      exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
        k3 y hy g' hg'⟩
    · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
      rw [e'] at ha' hp' hin ⊢
      have key : ∀ y ∈ f210G5aHist, ∀ z ∈ f210G5aHist, (∃ a, ∃ w ∈ f210G5aHist, y ++ [a] = w) →
          (∃ a, ∃ w ∈ f210G5aHist, z ++ [a] = w) → f210PC z = f210PC y →
          superIns [1, 1] 0 z ∈ f210G5Info (superIns [1, 1] 0 y) → z ∈ f210G5aInfo y := by
        decide
      exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin
  · obtain ⟨⟨y, hy, e⟩, hy'⟩ := hg
    have key : ∀ y ∈ f210G5aHist, (∀ a, ¬ ∃ z ∈ f210G5aHist, y ++ [a] = z) →
        f210G5aLab y = f210G5Lab (superIns [1, 1] 0 y) := by
      decide
    rw [e] at hy' ⊢
    exact key y hy hy'

/-- **Claim** (O&R, §11.2, pp. 209-211). Figure 211.1, second superfluous move: `f210G5b` is
`f210G5a` with player 2's superfluous move after `(ℓ, ℓ)` removed. -/
theorem f210_step4b : IsSuperfluous f210G5aForm f210G5bForm f210G5aLab f210G5bLab 1 [0, 0] 0 := by
  have hmvX : ∀ j g, MovesAt f210G5aForm.base j g ↔ (∃ y ∈ f210G5aHist, g = y) ∧
      (∃ a, ∃ y ∈ f210G5aHist, g ++ [a] = y) ∧ some (f210PC g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hmvY : ∀ j g, MovesAt f210G5bForm.base j g ↔ (∃ y ∈ f210G5bHist, g = y) ∧
      (∃ a, ∃ y ∈ f210G5bHist, g ++ [a] = y) ∧ some (f210PC g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hHX : ∀ g, g ∈ f210G5aForm.base.form.H ↔ g ∈ f210G5aHist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hHY : ∀ g, g ∈ f210G5bForm.base.form.H ↔ g ∈ f210G5bHist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hc0 : ∀ t : List (Fin 2), [0, 0] ++ (0 : Fin 2) :: t = [0, 0, 0] ++ t := fun _ => rfl
  have hcb : ∀ (b : Fin 2) (t : List (Fin 2)), [0, 0] ++ b :: t = [0, 0, b] ++ t := fun _ _ => rfl
  refine ⟨(hmvX 1 [0, 0]).mpr (by decide), (hHX _).mpr (by decide), fun b t hb => ?_,
    fun b t hb ht => ?_, fun b t j hb hm => ?_,
    fun b t hb hc => (not_isChance_ofListNoChance _ hc).elim, fun g => ?_, fun g hn => ?_,
    fun j g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
    fun g hg => ?_⟩
  · rw [hHX, hHX, hc0, hcb, ← mem_contsIn, ← mem_contsIn]
    rw [hHX] at hb
    have key : ∀ b : Fin 2, [0, 0] ++ [b] ∈ f210G5aHist → contsIn [0, 0, 0] f210G5aHist =
        contsIn [0, 0, b] f210G5aHist := by decide
    rw [key b hb]
  · rw [hHX] at hb
    have hmem := (hHX _).mp ht.1
    rw [hc0, ← mem_contsIn] at hmem
    rw [hc0, hcb]
    have key : ∀ t ∈ contsIn [0, 0, 0] f210G5aHist, ∀ b : Fin 2, [0, 0] ++ [b] ∈ f210G5aHist →
        f210G5aLab ([0, 0, 0] ++ t) = f210G5aLab ([0, 0, b] ++ t) := by decide
    exact key t hmem b hb
  · rw [hHX] at hb
    obtain ⟨⟨y, hy, e⟩, -, -⟩ := (hmvX j _).mp hm
    have hmem : [0, 0, 0] ++ t ∈ f210G5aHist := by rw [← hc0, e]; exact hy
    rw [← mem_contsIn] at hmem
    rw [mem_info_ofLists, hc0, hcb]
    have key : ∀ t ∈ contsIn [0, 0, 0] f210G5aHist, ∀ b : Fin 2, [0, 0] ++ [b] ∈ f210G5aHist →
        (∃ a, ∃ y ∈ f210G5aHist, [0, 0, 0] ++ t ++ [a] = y) →
          [0, 0, b] ++ t ∈ f210G5aInfo ([0, 0, 0] ++ t) := by decide
    exact key t hmem b hb (by simpa [hc0] using (hmvX j _).mp hm |>.2.1)
  · rw [hHY, hHX]
    exact mem_iff_of_leftInv (superIns [0, 0] 0) (superDel [0, 0] 0) (superDel_superIns [0, 0] 0)
      (by decide) (by decide) g
  · obtain ⟨hg, ha⟩ := hn
    rw [hHY] at hg
    have key : ∀ y ∈ f210G5bHist, (∃ a, ∃ z ∈ f210G5bHist, y ++ [a] = z) →
        some (f210PC y) = some (f210PC (superIns [0, 0] 0 y)) := by
      decide
    exact key g hg ha
  · obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmvY j g).mp hm
    rw [e] at ha hp ⊢
    rw [mem_info_ofLists, hmvY, mem_info_ofLists]
    constructor
    · intro hg'
      have k1 : ∀ y ∈ f210G5bHist, ∀ g' ∈ f210G5bInfo y,
          (∃ z ∈ f210G5bHist, g' = z) ∧ (∃ a, ∃ z ∈ f210G5bHist, g' ++ [a] = z) := by decide
      have k2 : ∀ y ∈ f210G5bHist, ∀ g' ∈ f210G5bInfo y, f210PC g' = f210PC y := by decide
      have k3 : ∀ y ∈ f210G5bHist, ∀ g' ∈ f210G5bInfo y,
          superIns [0, 0] 0 g' ∈ f210G5aInfo (superIns [0, 0] 0 y) := by decide
      exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
        k3 y hy g' hg'⟩
    · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
      rw [e'] at ha' hp' hin ⊢
      have key : ∀ y ∈ f210G5bHist, ∀ z ∈ f210G5bHist, (∃ a, ∃ w ∈ f210G5bHist, y ++ [a] = w) →
          (∃ a, ∃ w ∈ f210G5bHist, z ++ [a] = w) → f210PC z = f210PC y →
          superIns [0, 0] 0 z ∈ f210G5aInfo (superIns [0, 0] 0 y) → z ∈ f210G5bInfo y := by
        decide
      exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin
  · obtain ⟨⟨y, hy, e⟩, hy'⟩ := hg
    have key : ∀ y ∈ f210G5bHist, (∀ a, ¬ ∃ z ∈ f210G5bHist, y ++ [a] = z) →
        f210G5bLab y = f210G5aLab (superIns [0, 0] 0 y) := by
      decide
    rw [e] at hy' ⊢
    exact key y hy hy'

/-- **Claim** (O&R, §11.2, pp. 209-211). Figure 211.1, third superfluous move: `f210G4` is `f210G5b`
with player 2's superfluous move after `(ℓ, r)` removed. -/
theorem f210_step4c : IsSuperfluous f210G5bForm f210G4Form f210G5bLab f210G4Lab 1 [0, 1] 0 := by
  have hmvX : ∀ j g, MovesAt f210G5bForm.base j g ↔ (∃ y ∈ f210G5bHist, g = y) ∧
      (∃ a, ∃ y ∈ f210G5bHist, g ++ [a] = y) ∧ some (f210PC g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hmvY : ∀ j g, MovesAt f210G4Form.base j g ↔ (∃ y ∈ f210G4Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G4Hist, g ++ [a] = y) ∧ some (f210PC g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hHX : ∀ g, g ∈ f210G5bForm.base.form.H ↔ g ∈ f210G5bHist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hHY : ∀ g, g ∈ f210G4Form.base.form.H ↔ g ∈ f210G4Hist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hc0 : ∀ t : List (Fin 2), [0, 1] ++ (0 : Fin 2) :: t = [0, 1, 0] ++ t := fun _ => rfl
  have hcb : ∀ (b : Fin 2) (t : List (Fin 2)), [0, 1] ++ b :: t = [0, 1, b] ++ t := fun _ _ => rfl
  refine ⟨(hmvX 1 [0, 1]).mpr (by decide), (hHX _).mpr (by decide), fun b t hb => ?_,
    fun b t hb ht => ?_, fun b t j hb hm => ?_,
    fun b t hb hc => (not_isChance_ofListNoChance _ hc).elim, fun g => ?_, fun g hn => ?_,
    fun j g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
    fun g hg => ?_⟩
  · rw [hHX, hHX, hc0, hcb, ← mem_contsIn, ← mem_contsIn]
    rw [hHX] at hb
    have key : ∀ b : Fin 2, [0, 1] ++ [b] ∈ f210G5bHist → contsIn [0, 1, 0] f210G5bHist =
        contsIn [0, 1, b] f210G5bHist := by decide
    rw [key b hb]
  · rw [hHX] at hb
    have hmem := (hHX _).mp ht.1
    rw [hc0, ← mem_contsIn] at hmem
    rw [hc0, hcb]
    have key : ∀ t ∈ contsIn [0, 1, 0] f210G5bHist, ∀ b : Fin 2, [0, 1] ++ [b] ∈ f210G5bHist →
        f210G5bLab ([0, 1, 0] ++ t) = f210G5bLab ([0, 1, b] ++ t) := by decide
    exact key t hmem b hb
  · rw [hHX] at hb
    obtain ⟨⟨y, hy, e⟩, -, -⟩ := (hmvX j _).mp hm
    have hmem : [0, 1, 0] ++ t ∈ f210G5bHist := by rw [← hc0, e]; exact hy
    rw [← mem_contsIn] at hmem
    rw [mem_info_ofLists, hc0, hcb]
    have key : ∀ t ∈ contsIn [0, 1, 0] f210G5bHist, ∀ b : Fin 2, [0, 1] ++ [b] ∈ f210G5bHist →
        (∃ a, ∃ y ∈ f210G5bHist, [0, 1, 0] ++ t ++ [a] = y) →
          [0, 1, b] ++ t ∈ f210G5bInfo ([0, 1, 0] ++ t) := by decide
    exact key t hmem b hb (by simpa [hc0] using (hmvX j _).mp hm |>.2.1)
  · rw [hHY, hHX]
    exact mem_iff_of_leftInv (superIns [0, 1] 0) (superDel [0, 1] 0) (superDel_superIns [0, 1] 0)
      (by decide) (by decide) g
  · obtain ⟨hg, ha⟩ := hn
    rw [hHY] at hg
    have key : ∀ y ∈ f210G4Hist, (∃ a, ∃ z ∈ f210G4Hist, y ++ [a] = z) →
        some (f210PC y) = some (f210PC (superIns [0, 1] 0 y)) := by
      decide
    exact key g hg ha
  · obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmvY j g).mp hm
    rw [e] at ha hp ⊢
    rw [mem_info_ofLists, hmvY, mem_info_ofLists]
    constructor
    · intro hg'
      have k1 : ∀ y ∈ f210G4Hist, ∀ g' ∈ f210G4Info y,
          (∃ z ∈ f210G4Hist, g' = z) ∧ (∃ a, ∃ z ∈ f210G4Hist, g' ++ [a] = z) := by decide
      have k2 : ∀ y ∈ f210G4Hist, ∀ g' ∈ f210G4Info y, f210PC g' = f210PC y := by decide
      have k3 : ∀ y ∈ f210G4Hist, ∀ g' ∈ f210G4Info y,
          superIns [0, 1] 0 g' ∈ f210G5bInfo (superIns [0, 1] 0 y) := by decide
      exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
        k3 y hy g' hg'⟩
    · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
      rw [e'] at ha' hp' hin ⊢
      have key : ∀ y ∈ f210G4Hist, ∀ z ∈ f210G4Hist, (∃ a, ∃ w ∈ f210G4Hist, y ++ [a] = w) →
          (∃ a, ∃ w ∈ f210G4Hist, z ++ [a] = w) → f210PC z = f210PC y →
          superIns [0, 1] 0 z ∈ f210G5bInfo (superIns [0, 1] 0 y) → z ∈ f210G4Info y := by
        decide
      exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin
  · obtain ⟨⟨y, hy, e⟩, hy'⟩ := hg
    have key : ∀ y ∈ f210G4Hist, (∀ a, ¬ ∃ z ∈ f210G4Hist, y ++ [a] = z) →
        f210G4Lab y = f210G5bLab (superIns [0, 1] 0 y) := by
      decide
    rw [e] at hy' ⊢
    exact key y hy hy'
/-- **Claim** (O&R, §11.2, pp. 209-211). Figure 211.1, inflation-deflation: player 2's second
information set of `f210G5` is split according to her first action in `f210G6`; histories in
different members are separated by her different actions at her first information set. -/
theorem f210_step5 : IsInflation f210G5Form f210G6Form 1 {x | x ∈ f210G5S3} := by
  have hmv : ∀ j g, MovesAt f210G5Form.base j g ↔ (∃ y ∈ f210G5Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G5Hist, g ++ [a] = y) ∧ some (f210PC g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  refine ⟨rfl, ⟨[0, 0], (hmv 1 [0, 0]).mpr (by decide), ?_⟩, fun j h hm hh => ?_,
    fun h hh => ?_, fun h hh h' hh' hn => ?_⟩
  · ext x
    change x ∈ f210G5Info [0, 0] ↔ x ∈ f210G5S3
    rw [(by decide : f210G5Info [0, 0] = f210G5S3)]
  · obtain ⟨⟨y, hy, e⟩, -⟩ := hm.1
    have key : ∀ y ∈ f210G5Hist, y ∉ f210G5S3 → f210G6Info y = f210G5Info y := by decide
    rw [e] at hh ⊢
    ext x
    change x ∈ f210G6Info y ↔ x ∈ f210G5Info y
    rw [key y hy hh]
  · have key : ∀ y ∈ f210G5S3, ∀ x ∈ f210G6Info y, x ∈ f210G5S3 := by decide
    intro x hx
    exact key h hh x hx
  · have key : ∀ y ∈ f210G5S3, ∀ z ∈ f210G5S3, z ∉ f210G6Info y →
        ∃ p ∈ f210G5S2, ∃ c : Fin 2, ∃ p' ∈ f210G5S2, ∃ c' : Fin 2,
          p ++ [c] <+: y ∧ p' ++ [c'] <+: z ∧ p' ∈ f210G6Info p ∧ c ≠ c' := by decide
    have hm2 : ∀ p ∈ f210G5S2, (∃ y ∈ f210G5Hist, p = y) ∧
        (∃ a, ∃ y ∈ f210G5Hist, p ++ [a] = y) ∧ some (f210PC p) = some 1 := by decide
    obtain ⟨p, hp, c, p', hp', c', h1, h2, h3, h4⟩ := key h hh h' hh' hn
    exact ⟨p, c, p', c', h1, h2, (hmv 1 p).mpr (hm2 p hp), h3, h4⟩

set_option synthInstance.maxSize 2048 in
/-- **Claim** (O&R, §11.2, pp. 209-211). Figure 211.1, coalescing player 1's two moves: `f210G7` is
`f210G6` coalesced at `{∅}` with the move `r`. -/
theorem f210_step6 :
    IsCoalescing f210G6Form f210G7Form f210G5Lab f210G7Lab 0 {x | x ∈ f210G6S0} 1 := by
  let _ : BEq (f210T1) := instBEqOfDecidableEq
  have hmvX : ∀ j g, MovesAt f210G6Form.base j g ↔ (∃ y ∈ f210G5Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G5Hist, g ++ [a] = y) ∧ some (f210PC g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hmvY : ∀ j g', MovesAt f210G7Form.base j g' ↔ (∃ y ∈ f210G7Hist, g' = y) ∧
      (∃ a, ∃ y ∈ f210G7Hist, g' ++ [a] = y) ∧ some (f210PR g') = some j :=
    fun _ _ => movesAt_ofListNoChance
  refine ⟨⟨[], (hmvX 0 []).mpr (by decide), ?_⟩, fun h hh => ?_,
    ⟨[1], (hmvX 0 [1]).mpr (by decide), ?_⟩, fun g => ?_, fun g hn => ?_,
    fun j g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
    fun g _ => rfl⟩
  · ext x
    change x ∈ f210G6Info [] ↔ x ∈ f210G6S0
    rw [(by decide : f210G6Info [] = f210G6S0)]
  · have key : ∀ h ∈ f210G6S0, h ++ [1] ∈ f210G5Hist := by decide
    exact ⟨_, key h hh, rfl⟩
  · ext x
    change x ∈ f210G6Info [1] ↔ x ∈ (fun g => g ++ [1]) '' {x | x ∈ f210G6S0}
    rw [(by decide : f210G6Info [1] = f210G6S1)]
    constructor
    · intro hx
      have key : ∀ x ∈ f210G6S1, ∃ y ∈ f210G6S0, y ++ [1] = x := by decide
      exact key x hx
    · rintro ⟨y, hy, rfl⟩
      have key : ∀ y ∈ f210G6S0, y ++ [1] ∈ f210G6S1 := by decide
      exact key y hy
  · change (∃ y ∈ f210G7Hist, g = y) ↔ (∃ y ∈ f210G5Hist, coalExp 1 g = y) ∧ _
    simp only [exists_eq_right']
    exact mem_iff_coalDecode (by decide) (by decide) g
  · obtain ⟨⟨y, hy, e⟩, ha⟩ := hn
    have key : ∀ y ∈ f210G7Hist, (∃ a, ∃ z ∈ f210G7Hist, y ++ [a] = z) →
        some (f210PR y) = some (f210PC (coalExp 1 y)) := by
      decide
    rw [e] at ha ⊢
    exact key y hy ha
  · obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmvY j g).mp hm
    rw [e] at ha hp ⊢
    rw [mem_info_ofLists, hmvY, mem_info_ofLists]
    constructor
    · intro hg'
      have k1 : ∀ y ∈ f210G7Hist, ∀ g' ∈ f210G7Info y,
          (∃ z ∈ f210G7Hist, g' = z) ∧ (∃ a, ∃ z ∈ f210G7Hist, g' ++ [a] = z) := by decide
      have k2 : ∀ y ∈ f210G7Hist, ∀ g' ∈ f210G7Info y, f210PR g' = f210PR y := by decide
      have k3 : ∀ y ∈ f210G7Hist, ∀ g' ∈ f210G7Info y,
          coalExp 1 g' ∈ f210G6Info (coalExp 1 y) := by decide
      exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
        k3 y hy g' hg'⟩
    · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
      rw [e'] at ha' hp' hin ⊢
      have key : ∀ y ∈ f210G7Hist, ∀ z ∈ f210G7Hist, (∃ a, ∃ w ∈ f210G7Hist, y ++ [a] = w) →
          (∃ a, ∃ w ∈ f210G7Hist, z ++ [a] = w) → f210PR z = f210PR y →
          coalExp 1 z ∈ f210G6Info (coalExp 1 y) → z ∈ f210G7Info y := by
        decide
      exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin

set_option synthInstance.maxSize 2048 in
/-- **Claim** (O&R, §11.2, pp. 209-211). Figure 211.1, coalescing player 2's moves after her first
action `ℓ`: `f210G8` is `f210G7` coalesced at her information set with the move `ℓ`. -/
theorem f210_step7 :
    IsCoalescing f210G7Form f210G8Form f210G7Lab f210G8Lab 1 {x | x ∈ f210G7S1} (.inl 0) := by
  let _ : BEq (f210T2) := instBEqOfDecidableEq
  let _ : BEq (f210T1) := instBEqOfDecidableEq
  have hmvX : ∀ j g, MovesAt f210G7Form.base j g ↔ (∃ y ∈ f210G7Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G7Hist, g ++ [a] = y) ∧ some (f210PR g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hmvY : ∀ j g', MovesAt f210G8Form.base j g' ↔ (∃ y ∈ f210G8Hist, g' = y) ∧
      (∃ a, ∃ y ∈ f210G8Hist, g' ++ [a] = y) ∧ some (f210PR g') = some j :=
    fun _ _ => movesAt_ofListNoChance
  refine ⟨⟨[.inl 0], (hmvX 1 [.inl 0]).mpr (by decide), ?_⟩, fun h hh => ?_,
    ⟨[.inl 0, .inl 0], (hmvX 1 [.inl 0, .inl 0]).mpr (by decide), ?_⟩, fun g => ?_, fun g hn => ?_,
    fun j g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
    fun g _ => rfl⟩
  · ext x
    change x ∈ f210G7Info [.inl 0] ↔ x ∈ f210G7S1
    rw [(by decide : f210G7Info [.inl 0] = f210G7S1)]
  · have key : ∀ h ∈ f210G7S1, h ++ [(.inl 0)] ∈ f210G7Hist := by decide
    exact ⟨_, key h hh, rfl⟩
  · ext x
    change x ∈ f210G7Info [.inl 0, .inl 0] ↔ x ∈ (fun g => g ++ [(.inl 0)]) '' {x | x ∈ f210G7S1}
    rw [(by decide : f210G7Info [.inl 0, .inl 0] = f210G7S2)]
    constructor
    · intro hx
      have key : ∀ x ∈ f210G7S2, ∃ y ∈ f210G7S1, y ++ [(.inl 0)] = x := by decide
      exact key x hx
    · rintro ⟨y, hy, rfl⟩
      have key : ∀ y ∈ f210G7S1, y ++ [(.inl 0)] ∈ f210G7S2 := by decide
      exact key y hy
  · change (∃ y ∈ f210G8Hist, g = y) ↔ (∃ y ∈ f210G7Hist, coalExp (.inl 0) g = y) ∧ _
    simp only [exists_eq_right']
    exact mem_iff_coalDecode (by decide) (by decide) g
  · obtain ⟨⟨y, hy, e⟩, ha⟩ := hn
    have key : ∀ y ∈ f210G8Hist, (∃ a, ∃ z ∈ f210G8Hist, y ++ [a] = z) →
        some (f210PR y) = some (f210PR (coalExp (.inl 0) y)) := by
      decide
    rw [e] at ha ⊢
    exact key y hy ha
  · obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmvY j g).mp hm
    rw [e] at ha hp ⊢
    rw [mem_info_ofLists, hmvY, mem_info_ofLists]
    constructor
    · intro hg'
      have k1 : ∀ y ∈ f210G8Hist, ∀ g' ∈ f210G8Info y,
          (∃ z ∈ f210G8Hist, g' = z) ∧ (∃ a, ∃ z ∈ f210G8Hist, g' ++ [a] = z) := by decide
      have k2 : ∀ y ∈ f210G8Hist, ∀ g' ∈ f210G8Info y, f210PR g' = f210PR y := by decide
      have k3 : ∀ y ∈ f210G8Hist, ∀ g' ∈ f210G8Info y,
          coalExp (.inl 0) g' ∈ f210G7Info (coalExp (.inl 0) y) := by decide
      exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
        k3 y hy g' hg'⟩
    · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
      rw [e'] at ha' hp' hin ⊢
      have key : ∀ y ∈ f210G8Hist, ∀ z ∈ f210G8Hist, (∃ a, ∃ w ∈ f210G8Hist, y ++ [a] = w) →
          (∃ a, ∃ w ∈ f210G8Hist, z ++ [a] = w) → f210PR z = f210PR y →
          coalExp (.inl 0) z ∈ f210G7Info (coalExp (.inl 0) y) → z ∈ f210G8Info y := by
        decide
      exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin

set_option synthInstance.maxSize 2048 in
/-- **Claim** (O&R, §11.2, pp. 209-211). Figure 211.1, coalescing player 2's moves after her first
action `r`: `f210G9` is `f210G8` coalesced at her information set with the move `r`. -/
theorem f210_step8 :
    IsCoalescing f210G8Form f210G9Form f210G8Lab f210G9Lab 1 {x | x ∈ f210G8S1}
      (.inl (.inl 1)) := by
  let _ : BEq (f210T3) := instBEqOfDecidableEq
  let _ : BEq (f210T2) := instBEqOfDecidableEq
  have hmvX : ∀ j g, MovesAt f210G8Form.base j g ↔ (∃ y ∈ f210G8Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G8Hist, g ++ [a] = y) ∧ some (f210PR g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hmvY : ∀ j g', MovesAt f210G9Form.base j g' ↔ (∃ y ∈ f210G9Hist, g' = y) ∧
      (∃ a, ∃ y ∈ f210G9Hist, g' ++ [a] = y) ∧ some (f210PR g') = some j :=
    fun _ _ => movesAt_ofListNoChance
  refine ⟨⟨[.inl (.inl 0)], (hmvX 1 [.inl (.inl 0)]).mpr (by decide), ?_⟩, fun h hh => ?_,
    ⟨[.inl (.inl 0), .inl (.inl 1)], (hmvX 1 [.inl (.inl 0), .inl (.inl 1)]).mpr (by decide), ?_⟩,
    fun g => ?_, fun g hn => ?_,
    fun j g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
    fun g _ => rfl⟩
  · ext x
    change x ∈ f210G8Info [.inl (.inl 0)] ↔ x ∈ f210G8S1
    rw [(by decide : f210G8Info [.inl (.inl 0)] = f210G8S1)]
  · have key : ∀ h ∈ f210G8S1, h ++ [(.inl (.inl 1))] ∈ f210G8Hist := by decide
    exact ⟨_, key h hh, rfl⟩
  · ext x
    change x ∈ f210G8Info [.inl (.inl 0), .inl (.inl 1)] ↔
      x ∈ (fun g => g ++ [(.inl (.inl 1))]) '' {x | x ∈ f210G8S1}
    rw [(by decide : f210G8Info [.inl (.inl 0), .inl (.inl 1)] = f210G8S2)]
    constructor
    · intro hx
      have key : ∀ x ∈ f210G8S2, ∃ y ∈ f210G8S1, y ++ [(.inl (.inl 1))] = x := by decide
      exact key x hx
    · rintro ⟨y, hy, rfl⟩
      have key : ∀ y ∈ f210G8S1, y ++ [(.inl (.inl 1))] ∈ f210G8S2 := by decide
      exact key y hy
  · change (∃ y ∈ f210G9Hist, g = y) ↔ (∃ y ∈ f210G8Hist, coalExp (.inl (.inl 1)) g = y) ∧ _
    simp only [exists_eq_right']
    exact mem_iff_coalDecode (by decide) (by decide) g
  · obtain ⟨⟨y, hy, e⟩, ha⟩ := hn
    have key : ∀ y ∈ f210G9Hist, (∃ a, ∃ z ∈ f210G9Hist, y ++ [a] = z) →
        some (f210PR y) = some (f210PR (coalExp (.inl (.inl 1)) y)) := by
      decide
    rw [e] at ha ⊢
    exact key y hy ha
  · obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmvY j g).mp hm
    rw [e] at ha hp ⊢
    rw [mem_info_ofLists, hmvY, mem_info_ofLists]
    constructor
    · intro hg'
      have k1 : ∀ y ∈ f210G9Hist, ∀ g' ∈ f210G9Info y,
          (∃ z ∈ f210G9Hist, g' = z) ∧ (∃ a, ∃ z ∈ f210G9Hist, g' ++ [a] = z) := by decide
      have k2 : ∀ y ∈ f210G9Hist, ∀ g' ∈ f210G9Info y, f210PR g' = f210PR y := by decide
      have k3 : ∀ y ∈ f210G9Hist, ∀ g' ∈ f210G9Info y,
          coalExp (.inl (.inl 1)) g' ∈ f210G8Info (coalExp (.inl (.inl 1)) y) := by decide
      exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
        k3 y hy g' hg'⟩
    · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
      rw [e'] at ha' hp' hin ⊢
      have key : ∀ y ∈ f210G9Hist, ∀ z ∈ f210G9Hist, (∃ a, ∃ w ∈ f210G9Hist, y ++ [a] = w) →
          (∃ a, ∃ w ∈ f210G9Hist, z ++ [a] = w) → f210PR z = f210PR y →
          coalExp (.inl (.inl 1)) z ∈ f210G8Info (coalExp (.inl (.inl 1)) y) →
            z ∈ f210G9Info y := by
        decide
      exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin
/-! ### The chain -/

set_option synthInstance.maxSize 2048 in
/-- **Claim** (O&R, §11.2, pp. 209-211). The series of transformations of Figures 210.1 and
211.1 turns the top game of Figure 210.1 (`f210G1`) into the bottom game of Figure 211.1
(`f210G9`): the two games are equivalent according to the principles (each of the ten steps
`f210_step1`-`f210_step8` is an instance of one of them), hence have the same reduced strategic
form; in `f210G9` player 1 moves only at `∅`, and player 2 moves once, at an information set
that contains all her histories (she is not informed of player 1's move: simultaneous moves). -/
theorem claim_11_2_p :
    Equivalent f210G1L f210G9L ∧ SameReducedForm f210G1L f210G9L ∧
      (∀ g, MovesAt f210G9Form.base 0 g → g = []) ∧
      ∀ g g', MovesAt f210G9Form.base 1 g → MovesAt f210G9Form.base 1 g' →
        g' ∈ f210G9Form.info g := by
  have s1 : PrincipleStep f210G2L f210G1L :=
    Or.inr (Or.inl ⟨_, inferInstance, _, _, _, _, _, _, _, _, _, f210_step1, rfl, rfl⟩)
  have s2 : PrincipleStep f210G2L f210G3L :=
    Or.inr (Or.inr (Or.inr ⟨_, inferInstance, _, _, _, _, _, _, _, _, _, _, _,
      f210_step2, rfl, rfl⟩))
  have s3 : PrincipleStep f210G4L f210G3L :=
    Or.inr (Or.inl ⟨_, inferInstance, _, _, _, _, _, _, _, _, _, f210_step3, rfl, rfl⟩)
  have s4a : PrincipleStep f210G5L f210G5aL :=
    Or.inr (Or.inl ⟨_, inferInstance, _, _, _, _, _, _, _, _, _, f210_step4a, rfl, rfl⟩)
  have s4b : PrincipleStep f210G5aL f210G5bL :=
    Or.inr (Or.inl ⟨_, inferInstance, _, _, _, _, _, _, _, _, _, f210_step4b, rfl, rfl⟩)
  have s4c : PrincipleStep f210G5bL f210G4L :=
    Or.inr (Or.inl ⟨_, inferInstance, _, _, _, _, _, _, _, _, _, f210_step4c, rfl, rfl⟩)
  have s5 : PrincipleStep f210G5L f210G6L :=
    Or.inl ⟨_, _, _, _, _, _, _, _, f210_step5, rfl, rfl⟩
  have s6 : PrincipleStep f210G6L f210G7L :=
    Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, f210_step6, rfl, rfl⟩))
  have s7 : PrincipleStep f210G7L f210G8L :=
    Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, f210_step7, rfl, rfl⟩))
  have s8 : PrincipleStep f210G8L f210G9L :=
    Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, f210_step8, rfl, rfl⟩))
  have R := @Relation.EqvGen.rel
  have S := @Relation.EqvGen.symm
  have T := @Relation.EqvGen.trans
  have e : Equivalent f210G1L f210G9L := by
    refine T _ _ _ (S _ _ (R _ _ s1)) ?_
    refine T _ _ _ (R _ _ s2) ?_
    refine T _ _ _ (S _ _ (R _ _ s3)) ?_
    refine T _ _ _ (S _ _ (R _ _ s4c)) ?_
    refine T _ _ _ (S _ _ (R _ _ s4b)) ?_
    refine T _ _ _ (S _ _ (R _ _ s4a)) ?_
    refine T _ _ _ (R _ _ s5) ?_
    refine T _ _ _ (R _ _ s6) ?_
    exact T _ _ _ (R _ _ s7) (R _ _ s8)
  have hmv : ∀ j g, MovesAt f210G9Form.base j g ↔ (∃ y ∈ f210G9Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G9Hist, g ++ [a] = y) ∧ some (f210PR g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  refine ⟨e, e.sameReducedForm, fun g hg => ?_, fun g g' hg hg' => ?_⟩
  · obtain ⟨-, -, hp⟩ := (hmv 0 g).mp hg
    cases g with
    | nil => rfl
    | cons x t => exact absurd (Option.some_injective _ hp) (by simp [f210PR])
  · let _ : BEq f210T3 := instBEqOfDecidableEq
    obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmv 1 g).mp hg
    obtain ⟨⟨z, hz, e'⟩, ha', hp'⟩ := (hmv 1 g').mp hg'
    subst e e'
    have key : ∀ y ∈ f210G9Hist, ∀ z ∈ f210G9Hist, (∃ a, ∃ w ∈ f210G9Hist, y ++ [a] = w) →
        (∃ a, ∃ w ∈ f210G9Hist, z ++ [a] = w) → f210PR y = 1 → f210PR z = 1 →
          z ∈ f210G9Info y := by
      decide
    exact key _ hy _ hz ha ha' (Option.some_injective _ hp) (Option.some_injective _ hp')

end OR.ImperfectInformation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Framing effects and the equivalence of extensive games (O&R §11.3, pp. 209-212)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 11, §11.3 and Figure 212.1.

## The games of Figure 212.1

Actions are numbered `left = ℓ = 0`, `right = r = 1`; players 1, 2 are `0`, `1`; the letter of a
terminal history is player 1's payoff (a natural number; player 2's payoff is its negative,
`fig212Pay`).

* `fig212TopForm` (top game): chance chooses `left` or `right` with probability `1/2` each;
  after `right` player 1, informed, chooses `ℓ` or `r`; player 2, who learns nothing, chooses
  `ℓ` or `r` (one information set `{left, (right, ℓ), (right, r)}`).
* `fig212MidForm` (middle game): as the top game, but player 1 also moves after `left`, with
  the information set `{left, right}` (she is not informed of chance's move), and her move after
  `left` does not affect the outcome.
* `fig212Bottom` (bottom game): the strategic game `[[(4, -4), (0, 0)], [(3, -3), (1, -1)]]`.

## Results

* **Claim 11.3.a.** The middle game is the top game with a superfluous move added
  (`IsSuperfluous`, Equivalence.lean), so the two are equivalent according to the principles of
  §11.2 and have the same reduced strategic form; the bottom game is the strategic form of each
  (`IsIsomorphic`, strategies identified with the action at the player's single information
  set), and it is zero-sum (strictly competitive).
* **Claim 11.3.b.** In the mixed extension of the bottom game the security level of player 1's
  mixed strategy `x` is `1 - x(ℓ)`: the pure strategy `r` is the unique maxminimizer, with
  value `1`; among pure strategies too `r` is the only maxminimizer.
* **Claim 11.3.c.** In the top game, from the history `right` player 1's expected payoff is
  that of the conditional zero-sum game `[[2, 0], [0, 2]]` (`fig212Cond`), and her overall
  payoff is `½ · (6 or 0) + ½ · (conditional payoff)`. In the conditional game the security
  level of `x` is `1 - |2 x(ℓ) - 1|`: `(1/2, 1/2)` is the unique maxminimizer. This
  prescription differs from that of the strategic form: there `(1/2, 1/2)` guarantees only
  `1/2 < 1`.
* **Claim 11.3.d** (framing effects, Tversky and Kahneman) is verbal.
-/

namespace OR.ImperfectInformation

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation Function

variable {N A : Type*}

/-! ### Two general facts used for explicit games -/

/-- At a history `h` of player `i` the expected value under a pure profile continues from
`(h, sᵢ(Iᵢ(h)))`. -/
theorem framing_expectFrom_movesAt (F : ImperfectGameForm N A)
    (hF : F.base.form.HasFiniteHorizon) (s : Profile F.PureStrategy) (w : List A → ℝ) {i : N}
    {h : List A} (hm : MovesAt F.base i h) :
    F.base.expectFrom (F.toHistProfile s) w h =
      F.base.expectFrom (F.toHistProfile s) w (h ++ [(s i (F.infoOf hm)).1]) := by
  rw [F.base.expectFrom_player hF _ w hm.1 (by rw [hm.2]; exact Option.some_ne_none _),
    F.act_toHistProfile s hm]

/-- The expected value of a function of the letters is computed by the recursion
`expectFrom` from the empty history. -/
theorem framing_expect_out {O : Type*} (X : LabeledForm N O) (s : Profile X.form.PureStrategy)
    (w : O → ℝ) :
    lotteryExpect (X.out s) w =
      X.form.base.expectFrom (X.form.toHistProfile s) (fun l => w (X.lab l)) [] := by
  change lotteryExpect ((X.form.base.histLottery (X.form.toHistProfile s) []).map X.lab) w = _
  rw [lotteryExpect_map (S := X.finite.toFinset) fun l hl => X.finite.mem_toFinset.mpr
    (X.form.base.mem_support_histLottery _ X.form.base.form.nil_mem hl).1]
  rfl

/-- A player with a single information set `Iᵢ(h₀)`, after which every action is available:
her pure strategies are the actions. -/
def framingStrategyEquiv (F : ImperfectGameForm N A) {i : N} {h₀ : List A}
    (hm : MovesAt F.base i h₀) (hu : ∀ h, MovesAt F.base i h → F.info h = F.info h₀)
    (hall : ∀ a, h₀ ++ [a] ∈ F.base.form.H) : F.PureStrategy i ≃ A where
  toFun s := (s (F.infoOf hm)).1
  invFun a S := ⟨a, by
    obtain ⟨S, h, hh, rfl⟩ := S
    change a ∈ F.actionsAt (F.info h)
    rw [hu h hh, F.actionsAt_info hm]
    exact hall a⟩
  left_inv s := by
    funext S
    obtain ⟨S, h, hh, rfl⟩ := S
    exact Subtype.ext (congrArg (fun S => (s S).1) (Subtype.ext (hu h hh).symm))
  right_inv _ := rfl

/-- Under `framingStrategyEquiv`, the action at any history of the player is the strategy's
image. -/
theorem framingStrategyEquiv_apply (F : ImperfectGameForm N A) {i : N} {h₀ : List A}
    (hm : MovesAt F.base i h₀) (hu : ∀ h, MovesAt F.base i h → F.info h = F.info h₀)
    (hall : ∀ a, h₀ ++ [a] ∈ F.base.form.H) (s : F.PureStrategy i) {h : List A}
    (hm' : MovesAt F.base i h) :
    (s (F.infoOf hm')).1 = framingStrategyEquiv F hm hu hall s :=
  congrArg (fun S => (s S).1) (Subtype.ext (hu h hm'))

/-! ### The top game of Figure 212.1 -/

/-- The histories of the top game of Figure 212.1 (`left = ℓ = 0`, `right = r = 1`). -/
def fig212TopHist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]

/-- The player function of the top game: chance at the root, player 1 (`0`) after `right`,
player 2 (`1`) after `left`, `(right, ℓ)` and `(right, r)`. -/
def fig212TopPlayer : List (Fin 2) → Option (Fin 2)
  | [] => none
  | [1] => some 0
  | _ => some 1

/-- The top game of Figure 212.1 as a game form with chance moves: chance chooses `left` and
`right` with probability `1/2` each. -/
noncomputable abbrev fig212TopBase : ChanceGameForm (Fin 2) (Fin 2) where
  form := ExtensiveGameForm.ofList fig212TopHist (by decide) (by decide) fig212TopPlayer
  chance _ _ := PMF.uniformOfFintype (Fin 2)
  chance_mem h hc a ha := by
    clear ha
    obtain ⟨⟨⟨y, hy, rfl⟩, -⟩, hp⟩ := hc
    have key : ∀ a, ∀ h ∈ fig212TopHist, fig212TopPlayer h = none →
        h ++ [a] ∈ fig212TopHist := by decide
    exact ExtensiveGameForm.mem_ofList.mpr (key a h hy hp)

/-- The information sets of the top game: `{right}` for player 1, and
`{left, (right, ℓ), (right, r)}` for player 2. -/
def fig212TopInfo : List (Fin 2) → List (List (Fin 2))
  | [1] => [[1]]
  | [0] => [[0], [1, 0], [1, 1]]
  | [1, 0] => [[0], [1, 0], [1, 1]]
  | [1, 1] => [[0], [1, 0], [1, 1]]
  | _ => []

/-- **Figure 212.1, top** (O&R, p. 212): the game form. -/
noncomputable abbrev fig212TopForm : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists fig212TopBase fig212TopHist fig212TopPlayer (fun _ => Iff.rfl) (fun _ => rfl)
    fig212TopInfo (by decide)

/-- The letters of the top game: player 1's payoff `6` after `(left, ℓ)`, `2` after
`(right, ℓ, ℓ)` and `(right, r, r)`, `0` otherwise. -/
def fig212TopLab : List (Fin 2) → ℕ
  | [0, 0] => 6
  | [1, 0, 0] => 2
  | [1, 1, 1] => 2
  | _ => 0

theorem fig212Top_finite : fig212TopBase.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite fig212TopHist (by decide) (by decide) _)

/-- **Figure 212.1, top** (O&R, p. 212), with its letters. -/
noncomputable abbrev fig212Top : LabeledForm (Fin 2) ℕ :=
  ⟨Fin 2, fig212TopForm, fig212TopLab, fig212Top_finite⟩

/-! ### The middle game of Figure 212.1 -/

/-- The histories of the middle game of Figure 212.1. -/
def fig212MidHist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1],
    [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]

/-- The player function of the middle game: chance at the root, player 1 after each move of
chance, player 2 after each move of player 1. -/
def fig212MidPlayer : List (Fin 2) → Option (Fin 2)
  | [] => none
  | [_] => some 0
  | _ => some 1

/-- The middle game of Figure 212.1 as a game form with chance moves. -/
noncomputable abbrev fig212MidBase : ChanceGameForm (Fin 2) (Fin 2) where
  form := ExtensiveGameForm.ofList fig212MidHist (by decide) (by decide) fig212MidPlayer
  chance _ _ := PMF.uniformOfFintype (Fin 2)
  chance_mem h hc a ha := by
    clear ha
    obtain ⟨⟨⟨y, hy, rfl⟩, -⟩, hp⟩ := hc
    have key : ∀ a, ∀ h ∈ fig212MidHist, fig212MidPlayer h = none →
        h ++ [a] ∈ fig212MidHist := by decide
    exact ExtensiveGameForm.mem_ofList.mpr (key a h hy hp)

/-- The information sets of the middle game: `{left, right}` for player 1 (she is not informed
of chance's move) and all four histories of length two for player 2. -/
def fig212MidInfo : List (Fin 2) → List (List (Fin 2))
  | [_] => [[0], [1]]
  | [_, _] => [[0, 0], [0, 1], [1, 0], [1, 1]]
  | _ => []

/-- **Figure 212.1, middle** (O&R, p. 212): the game form. -/
noncomputable abbrev fig212MidForm : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists fig212MidBase fig212MidHist fig212MidPlayer (fun _ => Iff.rfl) (fun _ => rfl)
    fig212MidInfo (by decide)

/-- The letters of the middle game: after `left` player 1's move does not matter. -/
def fig212MidLab : List (Fin 2) → ℕ
  | [0, _, 0] => 6
  | [1, 0, 0] => 2
  | [1, 1, 1] => 2
  | _ => 0

theorem fig212Mid_finite : fig212MidBase.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite fig212MidHist (by decide) (by decide) _)

/-- **Figure 212.1, middle** (O&R, p. 212), with its letters. -/
noncomputable abbrev fig212Mid : LabeledForm (Fin 2) ℕ :=
  ⟨Fin 2, fig212MidForm, fig212MidLab, fig212Mid_finite⟩

/-! ### The middle game is the top game with a superfluous move -/

/-- The middle game is obtained from the top game by adding a superfluous move of player 1
after `left` (`Γ` = middle, `Γ'` = top, `h = left`, `a = ℓ`). -/
theorem fig212_isSuperfluous :
    IsSuperfluous fig212MidForm fig212TopForm fig212MidLab fig212TopLab 0 [0] 0 := by
  have hmvM : ∀ j g, MovesAt fig212MidForm.base j g ↔ (∃ y ∈ fig212MidHist, g = y) ∧
      (∃ a, ∃ y ∈ fig212MidHist, g ++ [a] = y) ∧ fig212MidPlayer g = some j :=
    fun _ _ => movesAt_iff_list (fun _ => Iff.rfl) (fun _ => rfl)
  have hmvT : ∀ j g, MovesAt fig212TopForm.base j g ↔ (∃ y ∈ fig212TopHist, g = y) ∧
      (∃ a, ∃ y ∈ fig212TopHist, g ++ [a] = y) ∧ fig212TopPlayer g = some j :=
    fun _ _ => movesAt_iff_list (fun _ => Iff.rfl) (fun _ => rfl)
  have hHM : ∀ g, g ∈ fig212MidForm.base.form.H ↔ g ∈ fig212MidHist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hHT : ∀ g, g ∈ fig212TopForm.base.form.H ↔ g ∈ fig212TopHist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hc0 : ∀ t : List (Fin 2), [0] ++ (0 : Fin 2) :: t = [0, 0] ++ t := fun _ => rfl
  have hcb : ∀ (b : Fin 2) (t : List (Fin 2)), [0] ++ b :: t = [0, b] ++ t := fun _ _ => rfl
  refine ⟨(hmvM 0 [0]).mpr (by decide), (hHM _).mpr (by decide), fun b t hb => ?_,
    fun b t hb ht => ?_, fun b t j hb hm => ?_, fun b t hb hc => ?_, fun g => ?_,
    fun g hn => ?_, fun j g g' hm => ?_, fun g hc' hc => rfl, fun g hg => ?_⟩
  · rw [hHM, hHM, hc0, hcb, ← mem_contsIn, ← mem_contsIn]
    rw [hHM] at hb
    have key : ∀ b : Fin 2, [0] ++ [b] ∈ fig212MidHist → contsIn [0, 0] fig212MidHist =
        contsIn [0, b] fig212MidHist := by decide
    rw [key b hb]
  · rw [hHM] at hb
    have hmem := (hHM _).mp ht.1
    rw [hc0, ← mem_contsIn] at hmem
    rw [hc0, hcb]
    have key : ∀ t ∈ contsIn [0, 0] fig212MidHist, ∀ b : Fin 2, [0] ++ [b] ∈ fig212MidHist →
        fig212MidLab ([0, 0] ++ t) = fig212MidLab ([0, b] ++ t) := by decide
    exact key t hmem b hb
  · rw [hHM] at hb
    obtain ⟨⟨y, hy, e⟩, -, -⟩ := (hmvM j _).mp hm
    have hmem : [0, 0] ++ t ∈ fig212MidHist := by rw [← hc0, e]; exact hy
    rw [← mem_contsIn] at hmem
    rw [mem_info_ofLists, hc0, hcb]
    have key : ∀ t ∈ contsIn [0, 0] fig212MidHist, ∀ b : Fin 2, [0] ++ [b] ∈ fig212MidHist →
        (∃ a, ∃ y ∈ fig212MidHist, [0, 0] ++ t ++ [a] = y) →
          [0, b] ++ t ∈ fig212MidInfo ([0, 0] ++ t) := by decide
    exact key t hmem b hb (by simpa [hc0] using (hmvM j _).mp hm |>.2.1)
  · exfalso
    have key : ∀ y ∈ fig212MidHist, fig212MidPlayer y = none → y = [] := by decide
    have := key _ ((hHM _).mp hc.1.1) hc.2
    simp at this
  · rw [hHT, hHM]
    exact mem_iff_of_leftInv (superIns [0] 0) (superDel [0] 0) (superDel_superIns [0] 0)
      (by decide) (by decide) g
  · obtain ⟨hg, -⟩ := hn
    rw [hHT] at hg
    have key : ∀ y ∈ fig212TopHist, fig212TopPlayer y = fig212MidPlayer (superIns [0] 0 y) := by
      decide
    exact key g hg
  · obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmvT j g).mp hm
    rw [e] at ha hp ⊢
    rw [mem_info_ofLists, hmvT, mem_info_ofLists]
    constructor
    · intro hg'
      have k1 : ∀ y ∈ fig212TopHist, ∀ g' ∈ fig212TopInfo y,
          (∃ z ∈ fig212TopHist, g' = z) ∧ (∃ a, ∃ z ∈ fig212TopHist, g' ++ [a] = z) := by
        decide
      have k2 : ∀ y ∈ fig212TopHist, ∀ g' ∈ fig212TopInfo y,
          fig212TopPlayer g' = fig212TopPlayer y := by decide
      have k3 : ∀ y ∈ fig212TopHist, ∀ g' ∈ fig212TopInfo y,
          superIns [0] 0 g' ∈ fig212MidInfo (superIns [0] 0 y) := by decide
      exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
        k3 y hy g' hg'⟩
    · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
      rw [e'] at ha' hp' hin ⊢
      have key : ∀ y ∈ fig212TopHist, ∀ z ∈ fig212TopHist,
          (∃ a, ∃ w ∈ fig212TopHist, y ++ [a] = w) →
          (∃ a, ∃ w ∈ fig212TopHist, z ++ [a] = w) → fig212TopPlayer z = fig212TopPlayer y →
          superIns [0] 0 z ∈ fig212MidInfo (superIns [0] 0 y) → z ∈ fig212TopInfo y := by
        decide
      exact key y hy z hz ha ha' (hp'.trans hp.symm) hin
  · obtain ⟨⟨y, hy, e⟩, hy'⟩ := hg
    have key : ∀ y ∈ fig212TopHist, (∀ a, ¬ ∃ z ∈ fig212TopHist, y ++ [a] = z) →
        fig212TopLab y = fig212MidLab (superIns [0] 0 y) := by
      decide
    rw [e] at hy' ⊢
    exact key y hy hy'

/-! ### Pure strategies of the two games -/

/-- The history at which player `i` moves first in the top game: `right` for player 1, `left`
for player 2. -/
def fig212TopRoot (i : Fin 2) : List (Fin 2) := if i = 0 then [1] else [0]

theorem fig212Top_movesAt_iff {j : Fin 2} {g : List (Fin 2)} :
    MovesAt fig212TopForm.base j g ↔ (∃ y ∈ fig212TopHist, g = y) ∧
      (∃ a, ∃ y ∈ fig212TopHist, g ++ [a] = y) ∧ fig212TopPlayer g = some j :=
  movesAt_iff_list (fun _ => Iff.rfl) (fun _ => rfl)

theorem fig212Top_hm (i : Fin 2) : MovesAt fig212TopForm.base i (fig212TopRoot i) :=
  fig212Top_movesAt_iff.mpr (by revert i; decide)

/-- Each player has a single information set in the top game. -/
theorem fig212Top_hu (i : Fin 2) (h : List (Fin 2)) (hm : MovesAt fig212TopForm.base i h) :
    fig212TopForm.info h = fig212TopForm.info (fig212TopRoot i) := by
  obtain ⟨⟨y, hy, rfl⟩, ha, hp⟩ := fig212Top_movesAt_iff.mp hm
  have key : ∀ i : Fin 2, ∀ y ∈ fig212TopHist, (∃ a, ∃ z ∈ fig212TopHist, y ++ [a] = z) →
      fig212TopPlayer y = some i → fig212TopInfo y = fig212TopInfo (fig212TopRoot i) := by
    decide
  ext x
  rw [mem_info_ofLists, mem_info_ofLists, key i _ hy ha hp]

theorem fig212Top_hall (i : Fin 2) (a : Fin 2) :
    fig212TopRoot i ++ [a] ∈ fig212TopForm.base.form.H :=
  show ∃ y ∈ fig212TopHist, fig212TopRoot i ++ [a] = y by revert i a; decide

/-- In the top game each player's pure strategies are her two actions. -/
noncomputable def fig212TopEquiv (i : Fin 2) : fig212TopForm.PureStrategy i ≃ Fin 2 :=
  framingStrategyEquiv fig212TopForm (fig212Top_hm i) (fig212Top_hu i) (fig212Top_hall i)

theorem fig212TopEquiv_apply {i : Fin 2} (s : fig212TopForm.PureStrategy i) {h : List (Fin 2)}
    (hm : MovesAt fig212TopForm.base i h) : (s (fig212TopForm.infoOf hm)).1 = fig212TopEquiv i s :=
  framingStrategyEquiv_apply fig212TopForm (fig212Top_hm i) (fig212Top_hu i) (fig212Top_hall i)
    s hm

/-- The history at which player `i` moves first in the middle game: `left` for player 1,
`(left, ℓ)` for player 2. -/
def fig212MidRoot (i : Fin 2) : List (Fin 2) := if i = 0 then [0] else [0, 0]

theorem fig212Mid_movesAt_iff {j : Fin 2} {g : List (Fin 2)} :
    MovesAt fig212MidForm.base j g ↔ (∃ y ∈ fig212MidHist, g = y) ∧
      (∃ a, ∃ y ∈ fig212MidHist, g ++ [a] = y) ∧ fig212MidPlayer g = some j :=
  movesAt_iff_list (fun _ => Iff.rfl) (fun _ => rfl)

theorem fig212Mid_hm (i : Fin 2) : MovesAt fig212MidForm.base i (fig212MidRoot i) :=
  fig212Mid_movesAt_iff.mpr (by revert i; decide)

/-- Each player has a single information set in the middle game. -/
theorem fig212Mid_hu (i : Fin 2) (h : List (Fin 2)) (hm : MovesAt fig212MidForm.base i h) :
    fig212MidForm.info h = fig212MidForm.info (fig212MidRoot i) := by
  obtain ⟨⟨y, hy, rfl⟩, ha, hp⟩ := fig212Mid_movesAt_iff.mp hm
  have key : ∀ i : Fin 2, ∀ y ∈ fig212MidHist, (∃ a, ∃ z ∈ fig212MidHist, y ++ [a] = z) →
      fig212MidPlayer y = some i → fig212MidInfo y = fig212MidInfo (fig212MidRoot i) := by
    decide
  ext x
  rw [mem_info_ofLists, mem_info_ofLists, key i _ hy ha hp]

theorem fig212Mid_hall (i : Fin 2) (a : Fin 2) :
    fig212MidRoot i ++ [a] ∈ fig212MidForm.base.form.H :=
  show ∃ y ∈ fig212MidHist, fig212MidRoot i ++ [a] = y by revert i a; decide

/-- In the middle game each player's pure strategies are her two actions. -/
noncomputable def fig212MidEquiv (i : Fin 2) : fig212MidForm.PureStrategy i ≃ Fin 2 :=
  framingStrategyEquiv fig212MidForm (fig212Mid_hm i) (fig212Mid_hu i) (fig212Mid_hall i)

theorem fig212MidEquiv_apply {i : Fin 2} (s : fig212MidForm.PureStrategy i) {h : List (Fin 2)}
    (hm : MovesAt fig212MidForm.base i h) : (s (fig212MidForm.infoOf hm)).1 = fig212MidEquiv i s :=
  framingStrategyEquiv_apply fig212MidForm (fig212Mid_hm i) (fig212Mid_hu i) (fig212Mid_hall i)
    s hm

/-! ### Expected values in the two games -/

/-- The expected value of `w` in the top game: from `right` the history `(right, a₁, a₂)` is
reached, and from the root `(left, a₂)` and `(right, a₁, a₂)` with probability `1/2` each. -/
theorem fig212Top_expect (s : Profile fig212TopForm.PureStrategy) (w : List (Fin 2) → ℝ) :
    fig212TopForm.base.expectFrom (fig212TopForm.toHistProfile s) w [1] =
      w [1, fig212TopEquiv 0 (s 0), fig212TopEquiv 1 (s 1)] ∧
    fig212TopForm.base.expectFrom (fig212TopForm.toHistProfile s) w [] =
      1 / 2 * w [0, fig212TopEquiv 1 (s 1)] +
        1 / 2 * w [1, fig212TopEquiv 0 (s 0), fig212TopEquiv 1 (s 1)] := by
  have hF : fig212TopForm.base.form.HasFiniteHorizon :=
    fig212TopForm.base.form.hasFiniteHorizon_of_isFinite
      ((ExtensiveGameForm.isFinite_iff _).mpr fig212Top_finite)
  have ht1 : ∀ c : Fin 2, ¬ fig212TopForm.base.form.IsNonterminal ([0] ++ [c]) := by
    rintro c ⟨-, b, hb⟩
    have key : ∀ c b : Fin 2, ¬ ∃ y ∈ fig212TopHist, [0] ++ [c] ++ [b] = y := by decide
    exact key c b hb
  have ht2 : ∀ c d : Fin 2, ¬ fig212TopForm.base.form.IsNonterminal ([1] ++ [c] ++ [d]) := by
    rintro c d ⟨-, b, hb⟩
    have key : ∀ c d b : Fin 2, ¬ ∃ y ∈ fig212TopHist, [1] ++ [c] ++ [d] ++ [b] = y := by
      decide
    exact key c d b hb
  have e1 : fig212TopForm.base.expectFrom (fig212TopForm.toHistProfile s) w [1] =
      w [1, fig212TopEquiv 0 (s 0), fig212TopEquiv 1 (s 1)] := by
    rw [framing_expectFrom_movesAt _ hF s w (fig212Top_movesAt_iff (j := 0).mpr (by decide)),
      fig212TopEquiv_apply (s 0)]
    generalize fig212TopEquiv 0 (s 0) = c
    have hmc : MovesAt fig212TopForm.base 1 ([1] ++ [c]) :=
      fig212Top_movesAt_iff.mpr (by revert c; decide)
    rw [framing_expectFrom_movesAt _ hF s w hmc, fig212TopEquiv_apply (s 1)]
    generalize fig212TopEquiv 1 (s 1) = d
    exact fig212TopForm.base.expectFrom_of_not_isNonterminal _ w (ht2 c d)
  refine ⟨e1, ?_⟩
  have hc : fig212TopForm.base.IsChanceHistory [] :=
    ⟨⟨fig212TopForm.base.form.nil_mem, 0,
      show ∃ y ∈ fig212TopHist, ([] : List (Fin 2)) ++ [0] = y by decide⟩, rfl⟩
  rw [fig212TopForm.base.expectFrom_chance fig212Top_finite _ w hc (S := Finset.univ)
    fun _ _ => Finset.mem_univ _, Fin.sum_univ_two]
  have hp : ∀ a, (PMF.uniformOfFintype (Fin 2) a).toReal = 1 / 2 := by
    intro a
    simp [PMF.uniformOfFintype_apply]
  change (PMF.uniformOfFintype (Fin 2) 0).toReal * _ +
    (PMF.uniformOfFintype (Fin 2) 1).toReal * _ = _
  simp only [List.nil_append]
  rw [hp, hp, e1, framing_expectFrom_movesAt _ hF s w
    (fig212Top_movesAt_iff (j := 1).mpr (by decide)),
    fig212TopEquiv_apply (s 1),
    fig212TopForm.base.expectFrom_of_not_isNonterminal _ w (ht1 _)]
  rfl

/-- The expected value of `w` in the middle game: after chance's move `c` the history
`(c, a₁, a₂)` is reached. -/
theorem fig212Mid_expect (s : Profile fig212MidForm.PureStrategy) (w : List (Fin 2) → ℝ) :
    fig212MidForm.base.expectFrom (fig212MidForm.toHistProfile s) w [] =
      1 / 2 * w [0, fig212MidEquiv 0 (s 0), fig212MidEquiv 1 (s 1)] +
        1 / 2 * w [1, fig212MidEquiv 0 (s 0), fig212MidEquiv 1 (s 1)] := by
  have hF : fig212MidForm.base.form.HasFiniteHorizon :=
    fig212MidForm.base.form.hasFiniteHorizon_of_isFinite
      ((ExtensiveGameForm.isFinite_iff _).mpr fig212Mid_finite)
  have ht : ∀ c d e : Fin 2, ¬ fig212MidForm.base.form.IsNonterminal ([c] ++ [d] ++ [e]) := by
    rintro c d e ⟨-, b, hb⟩
    have key : ∀ c d e b : Fin 2, ¬ ∃ y ∈ fig212MidHist, [c] ++ [d] ++ [e] ++ [b] = y := by
      decide
    exact key c d e b hb
  have e1 : ∀ c : Fin 2, fig212MidForm.base.expectFrom (fig212MidForm.toHistProfile s) w [c] =
      w [c, fig212MidEquiv 0 (s 0), fig212MidEquiv 1 (s 1)] := by
    intro c
    have hm : MovesAt fig212MidForm.base 0 [c] := fig212Mid_movesAt_iff.mpr (by revert c; decide)
    rw [framing_expectFrom_movesAt _ hF s w hm, fig212MidEquiv_apply (s 0)]
    generalize fig212MidEquiv 0 (s 0) = d
    have hmd : MovesAt fig212MidForm.base 1 ([c] ++ [d]) :=
      fig212Mid_movesAt_iff.mpr (by clear hm; revert c d; decide)
    rw [framing_expectFrom_movesAt _ hF s w hmd, fig212MidEquiv_apply (s 1)]
    generalize fig212MidEquiv 1 (s 1) = e
    exact fig212MidForm.base.expectFrom_of_not_isNonterminal _ w (ht c d e)
  have hc : fig212MidForm.base.IsChanceHistory [] :=
    ⟨⟨fig212MidForm.base.form.nil_mem, 0,
      show ∃ y ∈ fig212MidHist, ([] : List (Fin 2)) ++ [0] = y by decide⟩, rfl⟩
  rw [fig212MidForm.base.expectFrom_chance fig212Mid_finite _ w hc (S := Finset.univ)
    fun _ _ => Finset.mem_univ _, Fin.sum_univ_two]
  have hp : ∀ a, (PMF.uniformOfFintype (Fin 2) a).toReal = 1 / 2 := by
    intro a
    simp [PMF.uniformOfFintype_apply]
  change (PMF.uniformOfFintype (Fin 2) 0).toReal * _ +
    (PMF.uniformOfFintype (Fin 2) 1).toReal * _ = _
  rw [hp, hp]
  exact congrArg₂ (fun u v => 1 / 2 * u + 1 / 2 * v) (e1 0) (e1 1)

/-! ### The bottom game: the strategic form of both -/

/-- The payoffs on the letters: player 1 receives the letter, player 2 its negative (the games
are zero-sum). -/
def fig212Pay (i : Fin 2) (o : ℕ) : ℝ := if i = 0 then (o : ℝ) else -(o : ℝ)

/-- Player 1's payoffs in the bottom game of Figure 212.1 (rows `ℓ`, `r` of player 1, columns
`ℓ`, `r` of player 2). -/
def fig212U₁ : Fin 2 → Fin 2 → ℝ := ![![4, 0], ![3, 1]]

/-- Player 2's payoffs in the bottom game of Figure 212.1. -/
def fig212U₂ : Fin 2 → Fin 2 → ℝ := ![![-4, 0], ![-3, -1]]

/-- **Figure 212.1, bottom** (O&R, p. 212): the strategic game
`[[(4, -4), (0, 0)], [(3, -3), (1, -1)]]`. -/
def fig212Bottom : MWG.NoncooperativeGames.NormalForm (Fin 2) fun _ => Fin 2 :=
  payoffTable fig212U₁ fig212U₂

/-- The expected payoff of a pure profile of the top game is the payoff of the corresponding
action profile in the bottom game. -/
theorem fig212Top_payoff (s : Profile fig212TopForm.PureStrategy) (i : Fin 2) :
    lotteryExpect (fig212Top.out s) (fig212Pay i) =
      fig212Bottom.payoff i fun j => fig212TopEquiv j (s j) := by
  rw [framing_expect_out, (fig212Top_expect s _).2]
  change _ = if i = 0 then fig212U₁ (fig212TopEquiv 0 (s 0)) (fig212TopEquiv 1 (s 1))
    else fig212U₂ (fig212TopEquiv 0 (s 0)) (fig212TopEquiv 1 (s 1))
  generalize fig212TopEquiv 0 (s 0) = c
  generalize fig212TopEquiv 1 (s 1) = d
  fin_cases i <;> fin_cases c <;> fin_cases d <;>
    norm_num [fig212Pay, fig212TopLab, fig212U₁, fig212U₂]

/-- The expected payoff of a pure profile of the middle game is the payoff of the
corresponding action profile in the bottom game. -/
theorem fig212Mid_payoff (s : Profile fig212MidForm.PureStrategy) (i : Fin 2) :
    lotteryExpect (fig212Mid.out s) (fig212Pay i) =
      fig212Bottom.payoff i fun j => fig212MidEquiv j (s j) := by
  rw [framing_expect_out, fig212Mid_expect s _]
  change _ = if i = 0 then fig212U₁ (fig212MidEquiv 0 (s 0)) (fig212MidEquiv 1 (s 1))
    else fig212U₂ (fig212MidEquiv 0 (s 0)) (fig212MidEquiv 1 (s 1))
  generalize fig212MidEquiv 0 (s 0) = c
  generalize fig212MidEquiv 1 (s 1) = d
  fin_cases i <;> fin_cases c <;> fin_cases d <;>
    norm_num [fig212Pay, fig212MidLab, fig212U₁, fig212U₂]

/-- **Claim** (O&R, §11.3, pp. 209, 212). Figure 212.1: the middle game is obtained from the
top game by adding a superfluous move (of player 1 after `left`), so the two are equivalent
according to the principles of §11.2 and have the same reduced strategic form; the bottom game
is the strategic form of each extensive game (each player's pure strategies are identified with
her actions at her single information set); and the games are strictly competitive (zero-sum).
-/
theorem claim_11_3_a :
    IsSuperfluous fig212MidForm fig212TopForm fig212MidLab fig212TopLab 0 [0] 0 ∧
    Equivalent fig212Mid fig212Top ∧ SameReducedForm fig212Mid fig212Top ∧
    IsIsomorphic (fig212Top.sGame fig212Pay) (StrategicGame.ofPayoff fig212Bottom) ∧
    IsIsomorphic (fig212Mid.sGame fig212Pay) (StrategicGame.ofPayoff fig212Bottom) ∧
    ∀ a, fig212Bottom.payoff 0 a + fig212Bottom.payoff 1 a = 0 := by
  refine ⟨fig212_isSuperfluous, Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨Fin 2, inferInstance,
    fig212MidForm, fig212TopForm, fig212MidLab, fig212TopLab, fig212Mid_finite,
    fig212Top_finite, 0, [0], 0, fig212_isSuperfluous, rfl, rfl⟩)),
    claim_11_2_k fig212_isSuperfluous fig212Mid_finite fig212Top_finite,
    ⟨fig212TopEquiv, fun i a b => ?_⟩, ⟨fig212MidEquiv, fun i a b => ?_⟩, fun a => ?_⟩
  · rw [LabeledForm.sGame_pref, fig212Top_payoff, fig212Top_payoff]
    rfl
  · rw [LabeledForm.sGame_pref, fig212Mid_payoff, fig212Mid_payoff]
    rfl
  · change (if (0 : Fin 2) = 0 then fig212U₁ (a 0) (a 1) else fig212U₂ (a 0) (a 1)) +
      (if (1 : Fin 2) = 0 then fig212U₁ (a 0) (a 1) else fig212U₂ (a 0) (a 1)) = 0
    generalize a 0 = c
    generalize a 1 = d
    fin_cases c <;> fin_cases d <;> norm_num [fig212U₁, fig212U₂]

/-! ### Claim 11.3.b: maxminimizing in the strategic form -/

/-- Player 1's expected payoff in the bottom game when she plays `ℓ` with probability
`x(ℓ)` and player 2 plays `ℓ` with probability `y(ℓ)`: `1 - x(ℓ) + 2 y(ℓ) (1 + x(ℓ))`. -/
theorem fig212Bottom_pay2 (x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2)
    (y : MWG.SimultaneousMoveGames.Δ₂ fun _ : Fin 2 => Fin 2) :
    MWG.SimultaneousMoveGames.pay2 fig212Bottom 0 x y = 1 - x.1 0 + 2 * y.1 0 * (1 + x.1 0) := by
  have hx := MixedCorrelatedEvolutionary.mixedStrategy_fin_two_one ⟨x.1, x.2⟩
  have hy := MixedCorrelatedEvolutionary.mixedStrategy_fin_two_one ⟨y.1, y.2⟩
  simp only at hx hy
  simp only [MWG.SimultaneousMoveGames.pay2, MWG.SimultaneousMoveGames.mixedPayoff_fin_two,
    Fin.sum_univ_two]
  change x.1 0 * y.1 0 * fig212U₁ 0 0 + x.1 0 * y.1 1 * fig212U₁ 0 1 +
    (x.1 1 * y.1 0 * fig212U₁ 1 0 + x.1 1 * y.1 1 * fig212U₁ 1 1) = _
  simp only [fig212U₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hx, hy]
  ring

/-- In the mixed extension of the bottom game the security level of player 1's mixed strategy
`x` is `1 - x(ℓ)` (player 2's worst reply is `r`). -/
theorem fig212Bottom_securityLevel (x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2) :
    securityLevel₁ (mixedExt fig212Bottom) x = ((1 - x.1 0 : ℝ) : EReal) := by
  refine eInf_eq_of_isLeast ⟨?_, ?_⟩
  · refine ⟨⟨(MixedCorrelatedEvolutionary.mix2 0 le_rfl zero_le_one).1,
      (MixedCorrelatedEvolutionary.mix2 0 le_rfl zero_le_one).2⟩, ?_⟩
    simp only [game2_payoff_zero, mixedExt]
    rw [fig212Bottom_pay2]
    simp only [MixedCorrelatedEvolutionary.mix2_apply_zero]
    ring
  · rintro _ ⟨y, rfl⟩
    change 1 - x.1 0 ≤ MWG.SimultaneousMoveGames.pay2 fig212Bottom 0 x y
    rw [fig212Bottom_pay2 x y]
    have hy0 := y.2.1 0
    have hx0 := x.2.1 0
    nlinarith

/-- **Claim** (O&R, §11.3, p. 209). In the bottom game of Figure 212.1 player 1's maxminimizer
is the pure strategy `r`: in the mixed extension the security level of `x` is `1 - x(ℓ)`, so a
mixed strategy is a maxminimizer iff it plays `r` with probability one, and the maxmin value is
`1`; among pure strategies too `r` is the only maxminimizer. -/
theorem claim_11_3_b :
    (∀ x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2,
      securityLevel₁ (mixedExt fig212Bottom) x = ((1 - x.1 0 : ℝ) : EReal)) ∧
    (∀ x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2,
      IsMaxminimizer₁ (mixedExt fig212Bottom) x ↔ x.1 1 = 1) ∧
    (∀ x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2, x.1 1 = 1 →
      securityLevel₁ (mixedExt fig212Bottom) x = ((1 : ℝ) : EReal)) ∧
    ∀ xs : Fin 2, IsMaxminimizer₁ fig212Bottom xs ↔ xs = 1 := by
  have hone : ∀ x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2, x.1 1 = 1 - x.1 0 :=
    fun x => MixedCorrelatedEvolutionary.mixedStrategy_fin_two_one ⟨x.1, x.2⟩
  refine ⟨fig212Bottom_securityLevel, fun x => ?_, fun x hx => ?_, fun xs => ?_⟩
  · rw [hone x]
    constructor
    · intro h
      have := h ⟨(MixedCorrelatedEvolutionary.mix2 0 le_rfl zero_le_one).1,
        (MixedCorrelatedEvolutionary.mix2 0 le_rfl zero_le_one).2⟩
      rw [fig212Bottom_securityLevel, fig212Bottom_securityLevel, EReal.coe_le_coe_iff] at this
      have h0 : (⟨(MixedCorrelatedEvolutionary.mix2 0 le_rfl zero_le_one).1,
        (MixedCorrelatedEvolutionary.mix2 0 le_rfl zero_le_one).2⟩ :
          MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2).1 0 = 0 := rfl
      rw [h0] at this
      have := x.2.1 0
      linarith
    · intro h x'
      rw [fig212Bottom_securityLevel x', fig212Bottom_securityLevel x, EReal.coe_le_coe_iff]
      have := x'.2.1 0
      linarith
  · rw [fig212Bottom_securityLevel]
    rw [hone x] at hx
    rw [hx]
  · have hmin : ∀ x : Fin 2, ∃ y₀ : Fin 2, ∀ y : Fin 2,
        fig212Bottom.payoff 0 (prof2 x y₀) ≤ fig212Bottom.payoff 0 (prof2 x y) := by
      intro x
      refine ⟨1, fun y => ?_⟩
      fin_cases x <;> fin_cases y <;> norm_num [fig212Bottom, fig212U₁]
    rw [isMaxminimizer₁_iff_forall_exists_le _ _ hmin]
    fin_cases xs
    · simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, iff_false, not_forall, not_exists,
        not_le]
      refine ⟨1, 1, fun y => ?_⟩
      fin_cases y <;> norm_num [fig212Bottom, fig212U₁]
    · simp only [Fin.mk_one, Fin.isValue, iff_true]
      intro x y'
      refine ⟨1, ?_⟩
      fin_cases x <;> fin_cases y' <;> norm_num [fig212Bottom, fig212U₁]

/-! ### Claim 11.3.c: maxminimizing after chance plays `right` -/

/-- Player 1's payoffs in the game that remains after chance plays `right` in the top game. -/
def fig212CondU₁ : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![0, 2]]

/-- Player 2's payoffs in the game that remains after chance plays `right`. -/
def fig212CondU₂ : Fin 2 → Fin 2 → ℝ := ![![-2, 0], ![0, -2]]

/-- The zero-sum game that player 1 faces in the top game of Figure 212.1 once she is informed
that chance played `right`: `[[(2, -2), (0, 0)], [(0, 0), (2, -2)]]`. -/
def fig212Cond : MWG.NoncooperativeGames.NormalForm (Fin 2) fun _ => Fin 2 :=
  payoffTable fig212CondU₁ fig212CondU₂

/-- In the top game, from the history `right` the expected payoff is that of the conditional
game, and from the root it is `½ · (payoff after left) + ½ · (conditional payoff)`. -/
theorem fig212Top_payoff_cond (s : Profile fig212TopForm.PureStrategy) (i : Fin 2) :
    fig212TopForm.base.expectFrom (fig212TopForm.toHistProfile s)
        (fun l => fig212Pay i (fig212TopLab l)) [1] =
      fig212Cond.payoff i (fun j => fig212TopEquiv j (s j)) ∧
    lotteryExpect (fig212Top.out s) (fig212Pay i) =
      1 / 2 * fig212Pay i (fig212TopLab [0, fig212TopEquiv 1 (s 1)]) +
        1 / 2 * fig212Cond.payoff i (fun j => fig212TopEquiv j (s j)) := by
  have hc : fig212TopForm.base.expectFrom (fig212TopForm.toHistProfile s)
      (fun l => fig212Pay i (fig212TopLab l)) [1] =
        fig212Cond.payoff i (fun j => fig212TopEquiv j (s j)) := by
    rw [(fig212Top_expect s _).1]
    change _ = if i = 0 then fig212CondU₁ (fig212TopEquiv 0 (s 0)) (fig212TopEquiv 1 (s 1))
      else fig212CondU₂ (fig212TopEquiv 0 (s 0)) (fig212TopEquiv 1 (s 1))
    generalize fig212TopEquiv 0 (s 0) = c
    generalize fig212TopEquiv 1 (s 1) = d
    fin_cases i <;> fin_cases c <;> fin_cases d <;>
      norm_num [fig212Pay, fig212TopLab, fig212CondU₁, fig212CondU₂]
  refine ⟨hc, ?_⟩
  rw [framing_expect_out, (fig212Top_expect s _).2, ← hc, (fig212Top_expect s _).1]

/-- Player 1's expected payoff in the conditional game: `1 + (2x(ℓ) - 1)(2y(ℓ) - 1)`. -/
theorem fig212Cond_pay2 (x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2)
    (y : MWG.SimultaneousMoveGames.Δ₂ fun _ : Fin 2 => Fin 2) :
    MWG.SimultaneousMoveGames.pay2 fig212Cond 0 x y = 1 + (2 * x.1 0 - 1) * (2 * y.1 0 - 1) := by
  have hx := MixedCorrelatedEvolutionary.mixedStrategy_fin_two_one ⟨x.1, x.2⟩
  have hy := MixedCorrelatedEvolutionary.mixedStrategy_fin_two_one ⟨y.1, y.2⟩
  simp only at hx hy
  simp only [MWG.SimultaneousMoveGames.pay2, MWG.SimultaneousMoveGames.mixedPayoff_fin_two,
    Fin.sum_univ_two]
  change x.1 0 * y.1 0 * fig212CondU₁ 0 0 + x.1 0 * y.1 1 * fig212CondU₁ 0 1 +
    (x.1 1 * y.1 0 * fig212CondU₁ 1 0 + x.1 1 * y.1 1 * fig212CondU₁ 1 1) = _
  simp only [fig212CondU₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hx, hy]
  ring

/-- In the mixed extension of the conditional game the security level of player 1's mixed
strategy `x` is `1 - |2 x(ℓ) - 1|`. -/
theorem fig212Cond_securityLevel (x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2) :
    securityLevel₁ (mixedExt fig212Cond) x = ((1 - |2 * x.1 0 - 1| : ℝ) : EReal) := by
  refine eInf_eq_of_isLeast ⟨?_, ?_⟩
  · rcases le_or_gt (1 / 2) (x.1 0) with hx | hx
    · refine ⟨⟨(MixedCorrelatedEvolutionary.mix2 0 le_rfl zero_le_one).1,
        (MixedCorrelatedEvolutionary.mix2 0 le_rfl zero_le_one).2⟩, ?_⟩
      simp only [game2_payoff_zero, mixedExt]
      rw [fig212Cond_pay2, abs_of_nonneg (by linarith)]
      simp only [MixedCorrelatedEvolutionary.mix2_apply_zero]
      ring
    · refine ⟨⟨(MixedCorrelatedEvolutionary.mix2 1 zero_le_one le_rfl).1,
        (MixedCorrelatedEvolutionary.mix2 1 zero_le_one le_rfl).2⟩, ?_⟩
      simp only [game2_payoff_zero, mixedExt]
      rw [fig212Cond_pay2, abs_of_neg (by linarith)]
      simp only [MixedCorrelatedEvolutionary.mix2_apply_zero]
      ring
  · rintro _ ⟨y, rfl⟩
    change 1 - |2 * x.1 0 - 1| ≤ MWG.SimultaneousMoveGames.pay2 fig212Cond 0 x y
    rw [fig212Cond_pay2 x y]
    have hy0 := y.2.1 0
    have hy1 : y.1 0 ≤ 1 := by
      linarith [y.2.1 1, MixedCorrelatedEvolutionary.mixedStrategy_fin_two_one ⟨y.1, y.2⟩]
    rcases le_or_gt 0 (2 * x.1 0 - 1) with hx | hx
    · rw [abs_of_nonneg hx]
      nlinarith
    · rw [abs_of_neg hx]
      nlinarith

/-- **Claim** (O&R, §11.3, p. 209). In the top game of Figure 212.1, once player 1 is informed
that chance played `right`, her expected payoff is that of the conditional zero-sum game
`[[2, 0], [0, 2]]` (and her overall payoff is `½ · (payoff after left) + ½ ·` that payoff); in
that game the security level of `x` is `1 - |2 x(ℓ) - 1|`, so the logic of maxminimizing directs
her to the mixed strategy `(1/2, 1/2)`, its unique maxminimizer (value `1`). The prescription
differs from that of the strategic form (`claim_11_3_b`): there `(1/2, 1/2)` guarantees only
`1/2`, less than the `1` guaranteed by `r`, and `r` guarantees only `0` in the conditional
game. -/
theorem claim_11_3_c :
    (∀ (s : Profile fig212TopForm.PureStrategy) (i : Fin 2),
      fig212TopForm.base.expectFrom (fig212TopForm.toHistProfile s)
          (fun l => fig212Pay i (fig212TopLab l)) [1] =
        fig212Cond.payoff i (fun j => fig212TopEquiv j (s j)) ∧
      lotteryExpect (fig212Top.out s) (fig212Pay i) =
        1 / 2 * fig212Pay i (fig212TopLab [0, fig212TopEquiv 1 (s 1)]) +
          1 / 2 * fig212Cond.payoff i (fun j => fig212TopEquiv j (s j))) ∧
    (∀ x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2,
      securityLevel₁ (mixedExt fig212Cond) x = ((1 - |2 * x.1 0 - 1| : ℝ) : EReal)) ∧
    (∀ x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2,
      IsMaxminimizer₁ (mixedExt fig212Cond) x ↔ x.1 0 = 1 / 2) ∧
    (∀ x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2, x.1 0 = 1 / 2 →
      securityLevel₁ (mixedExt fig212Cond) x = ((1 : ℝ) : EReal) ∧
      securityLevel₁ (mixedExt fig212Bottom) x = ((1 / 2 : ℝ) : EReal) ∧
      ¬ IsMaxminimizer₁ (mixedExt fig212Bottom) x) ∧
    ∀ x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2, x.1 1 = 1 →
      securityLevel₁ (mixedExt fig212Cond) x = ((0 : ℝ) : EReal) ∧
      ¬ IsMaxminimizer₁ (mixedExt fig212Cond) x := by
  have hone : ∀ x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2, x.1 1 = 1 - x.1 0 :=
    fun x => MixedCorrelatedEvolutionary.mixedStrategy_fin_two_one ⟨x.1, x.2⟩
  have hmax : ∀ x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2,
      IsMaxminimizer₁ (mixedExt fig212Cond) x ↔ x.1 0 = 1 / 2 := by
    intro x
    have hhalf := (MixedCorrelatedEvolutionary.mix2 (1 / 2) (by norm_num) (by norm_num)).2
    constructor
    · intro h
      have := h ⟨_, hhalf⟩
      rw [fig212Cond_securityLevel, fig212Cond_securityLevel, EReal.coe_le_coe_iff] at this
      have h0 : (⟨_, hhalf⟩ : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2).1 0 =
        1 / 2 := rfl
      have h4 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
      rw [h0, h4, abs_zero] at this
      have := abs_nonneg (2 * x.1 0 - 1)
      have h2 : |2 * x.1 0 - 1| = 0 := by linarith
      rw [abs_eq_zero] at h2
      linarith
    · intro h x'
      rw [fig212Cond_securityLevel x', fig212Cond_securityLevel x, EReal.coe_le_coe_iff, h]
      norm_num
  refine ⟨fun s i => fig212Top_payoff_cond s i, fig212Cond_securityLevel, hmax,
    fun x hx => ⟨?_, ?_, fun h => ?_⟩, fun x hx => ⟨?_, fun h => ?_⟩⟩
  · rw [fig212Cond_securityLevel, hx]
    norm_num
  · rw [fig212Bottom_securityLevel, hx]
    norm_num
  · rw [(claim_11_3_b.2.1 x), hone x, hx] at h
    norm_num at h
  · rw [hone x] at hx
    rw [fig212Cond_securityLevel]
    have h0 : x.1 0 = 0 := by linarith
    rw [h0]
    norm_num
  · rw [hmax, (by rw [hone x] at hx; linarith : x.1 0 = 0)] at h
    norm_num at h

/-! ### Claim 11.3.d: framing effects -/

/-- **Claim** (O&R, §11.3, pp. 209, 212). The top and middle games of Figure 212.1 are
equivalent according to the principles of §11.2 and have the bottom game as their common
strategic form, yet the maxminimizing reasoning they invite differs: in the strategic form the
unique maxminimizer of player 1 is `r`, while after being informed that chance played `right`
the unique maxminimizer of the conditional game is `(1/2, 1/2)`, which is not a maxminimizer in
the strategic form. (The interpretation, framing effects in the sense of Tversky and
Kahneman, is verbal.) -/
theorem claim_11_3_d :
    Equivalent fig212Mid fig212Top ∧
    IsIsomorphic (fig212Top.sGame fig212Pay) (StrategicGame.ofPayoff fig212Bottom) ∧
    IsIsomorphic (fig212Mid.sGame fig212Pay) (StrategicGame.ofPayoff fig212Bottom) ∧
    ∃ x x' : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2,
      IsMaxminimizer₁ (mixedExt fig212Bottom) x ∧ ¬ IsMaxminimizer₁ (mixedExt fig212Cond) x ∧
      IsMaxminimizer₁ (mixedExt fig212Cond) x' ∧ ¬ IsMaxminimizer₁ (mixedExt fig212Bottom) x' := by
  have hx := (MixedCorrelatedEvolutionary.mix2 0 le_rfl zero_le_one).2
  have hx' := (MixedCorrelatedEvolutionary.mix2 (1 / 2) (by norm_num) (by norm_num)).2
  obtain ⟨-, he, -, ht, hm, -⟩ := claim_11_3_a
  obtain ⟨-, -, -, hh, hr⟩ := claim_11_3_c
  refine ⟨he, ht, hm, ⟨_, hx⟩, ⟨_, hx'⟩, (claim_11_3_b.2.1 _).mpr ?_, (hr _ ?_).2,
    (claim_11_3_c.2.2.1 _).mpr rfl, (hh _ rfl).2.2⟩
  · change 1 - (0 : ℝ) = 1
    norm_num
  · change 1 - (0 : ℝ) = 1
    norm_num

end OR.ImperfectInformation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Mixed and behavioral strategies (O&R §11.4, pp. 212-216)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 11, §11.4. Throughout, the game form
is finite (`hfin : H` finite, a finite type of actions, the empty history nonterminal) and
`T = F.toMWG hfin h0 u` is its MWG tree (Recall.lean; `u` are the payoffs, used only by
expected payoffs).

## Definitions

* **Definition 212.1.** A *mixed strategy* of player `i` is, following the project's decision to
  use MWG's representation for finite games, a probability vector `σ` on the pure strategies of
  the MWG tree (`MWG.NoncooperativeGames.IsMixedStrategy`), which correspond to O&R's pure
  strategies (`toMWGStrategy`); `definition_212_1_mixed` restates it as a probability on O&R's
  pure strategies. A *behavioral strategy* is a family `β : F.InfoSet i → A → ℝ` of
  probability vectors on `A(Iᵢ)`, one for each information set (`IsBehavioral`;
  "independent" is built into the product formula for outcomes), with `βᵢ(h)(a)` = `behavAt`.
  `toMWGBeh`/`fromMWGBeh` translate them to and from MWG behaviour strategies
  (`isBehavioral_iff_toMWGBeh`, `isBehavioral_fromMWGBeh`).
* **Outcomes.** `outcomeProb s z` is `O(s)(z)` for a pure profile (the O&R outcome lottery,
  Basic.lean). The link to MWG: `outcomeProb_eq_reach`, the probability of a terminal history
  under a pure profile is MWG's reach probability of the reversed history
  (`reach_mul_expectFrom` is the induction). `mixedOutcome σ z` (MWG's `mixedOutcome`) is
  `O(σ)(z)` for a mixed profile, `behavOutcome β z` for a behavioral profile; `mixedWeight σ h`
  is `πᵢ(h)` and `behavWeight i β h` is player `i`'s own factor `∏ βᵢ(h')(a)` along `h`.
  Expected payoffs: `mixedPayoff`, `behavPayoff` (sums over the terminal histories `termSet`).
* **Claim 11.4.e.** `OutcomeEquivalent i σ β` (mixed and behavioral; also
  `MixedOutcomeEquivalent` and `BehavOutcomeEquivalent`): the same outcome against every
  collection of pure strategies of the other players (`mixedAgainst` is `O(σᵢ, s₋ᵢ)`).
  `outcomeEquivalent_of_realizationEquivalent` and `outcomeEquivalent_of_weight` obtain it from
  MWG; conversely `OutcomeEquivalent.weight_mul` (through the factorisation
  `O = (i's own factor) · othersWeight`, `behavOutcome_update_eq`, `mixedAgainst_eq`) recovers
  equal weights where the others reach the history.

## Results

* `claim_11_4_b` (`πᵢ(h)` is the total probability of the pure strategies consistent with `h`,
  and `1` if `i` never moves in `h`), `claim_11_4_c` (`O(σ)(z) = ∏_{i ∈ N ∪ {c}} πᵢ(z)`, the
  definition through pure profiles, and a probability distribution on `Z`), `claim_11_4_d`
  (the product formula for `O(β)`, and a probability distribution on `Z`).
* `claim_11_4_g`: without absent-mindedness every behavioral strategy has the outcome-equivalent
  mixed strategy `σᵢ(sᵢ) = ∏_{Iᵢ} βᵢ(Iᵢ)(sᵢ(Iᵢ))` (MWG `kuhn_behavior_to_mixed` through the
  bridge).
* **Proposition 214.1** (`proposition_214_1`): with perfect recall every mixed strategy has an
  outcome-equivalent behavioral strategy (MWG `kuhn_mixed_to_behavior` through the bridge; not
  re-proved). The steps of the printed proof: `claim_11_4_i` (`πᵢ(h) = πᵢ(h')` and
  `πᵢ(h, a) = πᵢ(h', a)` within an information set), `claim_11_4_j` (`βᵢ(Iᵢ)(a) =
  πᵢ(h, a)/πᵢ(h)` is well defined, sums to one, and its value when `πᵢ(h) = 0` is immaterial),
  `claim_11_4_k` (the product telescopes to `πᵢ(z)`).
-/

namespace OR.ImperfectInformation

open OR.StrategicGames OR.PerfectInformation Function

variable {N A : Type*}

/-- Along a path, a zero reach probability stays zero. -/
theorem reach_eq_zero_of_suffix {I H : Type*} (G : MWG.NoncooperativeGames.ExtensiveForm I A H)
    {f : H → A → ℝ} {x y : List A} (hxy : x <:+ y) (h : G.reach f x = 0) : G.reach f y = 0 := by
  obtain ⟨t, rfl⟩ := hxy
  induction t with
  | nil => simpa using h
  | cons a t ih => rw [List.cons_append, MWG.NoncooperativeGames.ExtensiveForm.reach_cons, ih,
      zero_mul]

/-- Two one-step extensions of `h` that are both initial segments of `k` coincide. -/
theorem eq_of_append_singleton_prefix {h k : List A} {a b : A} (ha : h ++ [a] <+: k)
    (hb : h ++ [b] <+: k) : a = b := by
  have e : h ++ [a] = h ++ [b] := by
    refine (List.prefix_of_prefix_length_le ha hb (by simp)).eq_of_length (by simp)
  simpa using e

theorem reverse_append_singleton (h : List A) (a : A) : (h ++ [a]).reverse = a :: h.reverse := by
  simp

namespace ImperfectGameForm

variable (F : ImperfectGameForm N A)

/-! ### Definition 212.1: behavioral strategies -/

/-- **Definition 212.1** (O&R, p. 212), behavioral strategies. A *behavioral strategy* of player
`i` is a collection `(βᵢ(Iᵢ))_{Iᵢ ∈ 𝓘ᵢ}` of probability measures, `βᵢ(Iᵢ)` on `A(Iᵢ)`: here
`β S a ≥ 0` is the probability of `a` at the information set `S`, zero off `A(S)`, summing to
one (the measures are independent: outcomes multiply them, `claim_11_4_d`). -/
def IsBehavioral [Fintype A] (i : N) (β : F.InfoSet i → A → ℝ) : Prop :=
  ∀ S : F.InfoSet i, (∀ a, 0 ≤ β S a) ∧ (∀ a, a ∉ F.actionsAt S.1 → β S a = 0) ∧
    ∑ a, β S a = 1

/-- **Definition 212.1** (O&R, p. 212), notation: `βᵢ(h)(a)` is the probability `βᵢ(Iᵢ)(a)`
for the information set `Iᵢ` containing the history `h`. -/
def behavAt {i : N} (β : F.InfoSet i → A → ℝ) {h : List A} (hm : MovesAt F.base i h) (a : A) :
    ℝ :=
  β (F.infoOf hm) a

/-- `βᵢ(h)(a) = βᵢ(h')(a)` for `h, h'` in one information set. -/
theorem behavAt_info {i : N} (β : F.InfoSet i → A → ℝ) {h h' : List A}
    (hm : MovesAt F.base i h) (hh' : h' ∈ F.info h) (a : A) :
    F.behavAt β (F.info_movesAt i h hm h' hh') a = F.behavAt β hm a := by
  unfold behavAt
  rw [show F.infoOf (F.info_movesAt i h hm h' hh') = F.infoOf hm from
    Subtype.ext (F.info_eq i h hm h' hh')]

/-- A pure strategy `s` is consistent with the history `h` (O&R, p. 213; `ConsistentWith`,
Equivalence.lean): at every initial segment `(a¹, …, aˡ)` of `h` after which `i` moves, `s`
prescribes `aˡ⁺¹`. -/
theorem consistentWith_iff {i : N} (s : F.PureStrategy i) (h : List A) :
    F.ConsistentWith s h ↔
      ∀ p a, p ++ [a] <+: h → ∀ hm : MovesAt F.base i p, (s (F.infoOf hm)).1 = a := by
  refine ⟨fun hc p a hpa hm => ?_, fun hc p a hpa hm => ?_⟩
  · have := hc p a hpa hm
    rw [F.pick_info s hm] at this
    exact Option.some_injective _ this
  · rw [F.pick_info s hm, hc p a hpa hm]

/-- Every information set has an available action. -/
theorem exists_mem_actionsAt {j : N} (S : F.InfoSet j) : ∃ a, a ∈ F.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  obtain ⟨a, ha⟩ := hm.1.2
  exact ⟨a, by rw [F.actionsAt_info hm]; exact ha⟩

/-- Some pure strategy of player `j` (an available action at each information set). -/
noncomputable def somePure (j : N) : F.PureStrategy j :=
  fun S => ⟨_, (F.exists_mem_actionsAt S).choose_spec⟩

variable [DecidableEq A] [Fintype A]

/-- A pure strategy as the degenerate behavioral strategy. -/
def pureBehav {i : N} (s : F.PureStrategy i) : F.InfoSet i → A → ℝ :=
  fun S a => if (s S).1 = a then 1 else 0

/-- A pure strategy is a behavioral strategy. -/
theorem isBehavioral_pureBehav {i : N} (s : F.PureStrategy i) :
    F.IsBehavioral i (F.pureBehav s) := by
  intro S
  refine ⟨fun a => ?_, fun a ha => ?_, ?_⟩
  · unfold pureBehav
    split_ifs <;> norm_num
  · have hne : (s S).1 ≠ a := fun e => ha (e ▸ (s S).2)
    simp [pureBehav, hne]
  · simp [pureBehav]

/-! ### The bridge: behavioral strategies and pure strategies of the MWG tree -/

variable (hfin : F.base.form.H.Finite) (h0 : F.base.form.IsNonterminal [])
  (u : N → F.base.form.Terminal → ℝ)

/-- The MWG pure strategy corresponding to `s` takes at the MWG information set `k` the action
`s` prescribes at the corresponding O&R information set. -/
theorem toMWGStrategy_apply {i : N} (s : F.PureStrategy i)
    (k : (F.toMWG hfin h0 u).InfoSetOf i) :
    (F.toMWGStrategy hfin h0 u i s k).1 = (s ((F.toMWGInfoSet hfin h0 u i).symm k)).1 := by
  obtain ⟨S, rfl⟩ := (F.toMWGInfoSet hfin h0 u i).surjective k
  simp only [toMWGStrategy, Equiv.piCongr_apply_apply, Equiv.subtypeEquivRight_apply_coe]
  rw [Equiv.symm_apply_apply]

open Classical in
/-- A behavioral strategy of `i` as MWG move probabilities at the MWG information sets (`0` at
the information sets of other players). -/
noncomputable def toMWGBeh {i : N} (β : F.InfoSet i → A → ℝ) : F.BridgeLabel hfin → A → ℝ :=
  fun k a => if hk : (F.toMWG hfin h0 u).player k = some i then
    β ((F.toMWGInfoSet hfin h0 u i).symm ⟨k, hk⟩) a else 0

theorem toMWGBeh_of {i : N} (β : F.InfoSet i → A → ℝ) {k : F.BridgeLabel hfin}
    (hk : (F.toMWG hfin h0 u).player k = some i) (a : A) :
    F.toMWGBeh hfin h0 u β k a = β ((F.toMWGInfoSet hfin h0 u i).symm ⟨k, hk⟩) a := by
  simp only [toMWGBeh, hk, ↓reduceDIte]

theorem toMWGBeh_toMWGInfoSet {i : N} (β : F.InfoSet i → A → ℝ) (S : F.InfoSet i) (a : A) :
    F.toMWGBeh hfin h0 u β (F.toMWGInfoSet hfin h0 u i S).1 a = β S a := by
  rw [F.toMWGBeh_of hfin h0 u β (F.toMWGInfoSet hfin h0 u i S).2]
  simp

/-- A MWG behaviour strategy of `i` read on O&R's information sets. -/
noncomputable def fromMWGBeh {i : N} (β : F.BridgeLabel hfin → A → ℝ) : F.InfoSet i → A → ℝ :=
  fun S a => β (F.toMWGInfoSet hfin h0 u i S).1 a

theorem toMWGBeh_fromMWGBeh {i : N} (β : F.BridgeLabel hfin → A → ℝ) {k : F.BridgeLabel hfin}
    (hk : (F.toMWG hfin h0 u).player k = some i) (a : A) :
    F.toMWGBeh hfin h0 u (F.fromMWGBeh hfin h0 u (i := i) β) k a = β k a := by
  rw [F.toMWGBeh_of hfin h0 u _ hk]
  simp [fromMWGBeh]

/-- **Definition 212.1** (O&R, p. 212) and MWG's Definition 7.E.2 agree: `β` is a behavioral
strategy iff its translation is a MWG behaviour strategy. -/
theorem isBehavioral_iff_toMWGBeh {i : N} (β : F.InfoSet i → A → ℝ) :
    F.IsBehavioral i β ↔ (F.toMWG hfin h0 u).IsBehaviorStrategy i (F.toMWGBeh hfin h0 u β) := by
  constructor
  · intro hβ k hk
    obtain ⟨S, hS⟩ := (F.toMWGInfoSet hfin h0 u i).surjective ⟨k, hk⟩
    have hk' : k = (F.toMWGInfoSet hfin h0 u i S).1 := by rw [hS]
    subst hk'
    simp only [F.toMWGBeh_toMWGInfoSet]
    obtain ⟨hnn, hz, hs⟩ := hβ S
    refine ⟨hnn, fun a ha => hz a fun ha' => ha ((F.actionsAt_iff_avail hfin h0 u S a).mp ha'),
      ?_⟩
    rw [← hs]
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hz a fun ha' => ha ?_
    exact (F.actionsAt_iff_avail hfin h0 u S a).mp ha'
  · intro hβ S
    obtain ⟨hnn, hz, hs⟩ := hβ _ (F.toMWGInfoSet hfin h0 u i S).2
    simp only [F.toMWGBeh_toMWGInfoSet] at hnn hz hs
    refine ⟨hnn, fun a ha => hz a fun ha' => ha ((F.actionsAt_iff_avail hfin h0 u S a).mpr ha'),
      ?_⟩
    rw [← hs]
    refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hz a ha).symm

/-- A MWG behaviour strategy read on O&R's information sets is a behavioral strategy. -/
theorem isBehavioral_fromMWGBeh {i : N} {β : F.BridgeLabel hfin → A → ℝ}
    (hβ : (F.toMWG hfin h0 u).IsBehaviorStrategy i β) :
    F.IsBehavioral i (F.fromMWGBeh hfin h0 u β) := by
  rw [F.isBehavioral_iff_toMWGBeh hfin h0 u]
  intro k hk
  simp only [F.toMWGBeh_fromMWGBeh hfin h0 u β hk]
  exact hβ k hk

/-- The MWG tree's move probabilities `assemble` depend on each player's plan only at that
player's information sets. -/
theorem assemble_congr {G₁ G₂ : N → F.BridgeLabel hfin → A → ℝ}
    (h : ∀ k j, (F.toMWG hfin h0 u).player k = some j → G₁ j k = G₂ j k) :
    (F.toMWG hfin h0 u).assemble G₁ = (F.toMWG hfin h0 u).assemble G₂ := by
  funext k
  cases hk : (F.toMWG hfin h0 u).player k with
  | none => rw [MWG.NoncooperativeGames.ExtensiveForm.assemble_of_none _ _ hk,
      MWG.NoncooperativeGames.ExtensiveForm.assemble_of_none _ _ hk]
  | some j => rw [MWG.NoncooperativeGames.ExtensiveForm.assemble_of_some _ _ hk,
      MWG.NoncooperativeGames.ExtensiveForm.assemble_of_some _ _ hk, h k j hk]

/-- A pure strategy and its degenerate behavioral strategy give the same MWG move
probabilities at the player's information sets. -/
theorem toMWGBeh_pureBehav [DecidableEq N] {i : N} (s : F.PureStrategy i)
    {k : F.BridgeLabel hfin} (hk : (F.toMWG hfin h0 u).player k = some i) (a : A) :
    F.toMWGBeh hfin h0 u (F.pureBehav s) k a =
      (F.toMWG hfin h0 u).pureBeh (F.toMWGStrategy hfin h0 u i s) k a := by
  rw [F.toMWGBeh_of hfin h0 u _ hk, MWG.NoncooperativeGames.ExtensiveForm.pureBeh_of_mem _ _ hk,
    F.toMWGStrategy_apply hfin h0 u]
  rfl

/-! ### The outcome of a pure profile as a reach probability -/

/-- The MWG pure profile of a profile of O&R pure strategies. -/
noncomputable def toMWGProfile (s : Profile F.PureStrategy) :
    (i : N) → (F.toMWG hfin h0 u).PureStrategy i :=
  fun i => F.toMWGStrategy hfin h0 u i (s i)

open Classical in
/-- `O(s)(z)`: the probability that the outcome of the pure profile `s` (a lottery over the
terminal histories when there are chance moves, Basic.lean) is the finite terminal history `z`
(`0` at any other list). -/
noncomputable def outcomeProb (s : Profile F.PureStrategy) (z : List A) : ℝ :=
  if hz : F.base.form.IsFiniteTerminal z then (F.outcome s ⟨Sum.inl z, hz⟩).toReal else 0

omit [Fintype A] in
/-- The expected value of the indicator of `k` from a history `g` that is not an initial segment
of `k` is zero. -/
theorem expectFrom_indicator_eq_zero (s : Profile F.base.Strategy) {k g : List A}
    (hg : ¬ g <+: k) : F.base.expectFrom s (fun l => if l = k then 1 else 0) g = 0 := by
  by_cases hgH : g ∈ F.base.form.H
  · unfold ChanceGameForm.expectFrom
    rw [lotteryExpect_congr (w' := fun _ => (0 : ℝ)) fun l hl => ?_]
    · simp [lotteryExpect]
    · have hl' := (F.base.mem_support_histLottery s hgH hl).2
      have hne : l ≠ k := fun e => hg (e ▸ hl')
      simp [hne]
  · rw [F.base.expectFrom_of_not_isNonterminal s _ fun hn => hgH hn.1]
    have hne : g ≠ k := fun e => hg (e ▸ List.prefix_refl g)
    simp [hne]

/-- The induction behind `outcomeProb_eq_reach`: along the terminal history `k = h ++ t`, the
reach probability of `h` times the probability of reaching `k` from `h` is the reach
probability of `k`. -/
theorem reach_mul_expectFrom [DecidableEq N] (s : Profile F.PureStrategy) {k : List A}
    (hk : F.base.form.IsFiniteTerminal k) :
    ∀ t h, h ++ t = k →
      (F.toMWG hfin h0 u).reach ((F.toMWG hfin h0 u).pureProfile (F.toMWGProfile hfin h0 u s))
          h.reverse *
        F.base.expectFrom (F.toHistProfile s) (fun l => if l = k then 1 else 0) h =
      (F.toMWG hfin h0 u).reach ((F.toMWG hfin h0 u).pureProfile (F.toMWGProfile hfin h0 u s))
        k.reverse := by
  have hF := F.base.form.hasFiniteHorizon_of_isFinite (F.base.form.isFinite_iff.mpr hfin)
  intro t
  induction t with
  | nil =>
    intro h e
    rw [List.append_nil] at e
    subst e
    rw [F.base.expectFrom_of_not_isNonterminal _ _ fun hn => ?_]
    · simp
    · obtain ⟨a, ha⟩ := hn.2
      exact hk.2 a ha
  | cons b t ih =>
    intro h e
    have hb : h ++ [b] <+: k := ⟨t, by rw [← e]; simp⟩
    have hbH : h ++ [b] ∈ F.base.form.H := F.base.form.mem_of_prefix_mem hb hk.1
    have hn : F.base.form.IsNonterminal h := ⟨F.base.form.mem_of_append_mem _ _ hbH, b, hbH⟩
    have ih' := ih (h ++ [b]) (by rw [← e]; simp)
    set P := (F.toMWG hfin h0 u).pureProfile (F.toMWGProfile hfin h0 u s) with hPdef
    have hr : ∀ a, (F.toMWG hfin h0 u).reach P (h ++ [a]).reverse =
        (F.toMWG hfin h0 u).reach P h.reverse * P ((F.toMWG hfin h0 u).info h.reverse) a := by
      intro a
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
        MWG.NoncooperativeGames.ExtensiveForm.reach_cons]
    have hpl := F.toMWG_player_info hfin h0 u hn
    rcases F.nonterminal_cases hn with ⟨j, hm⟩ | hc
    · have hp : F.base.form.player h ≠ none := by rw [hm.2]; simp
      rw [F.base.expectFrom_player hF _ _ hn hp]
      have hact : F.base.form.act (F.base.fillChance (F.toHistProfile s)) h hn =
          (F.toHistStrategy (s j) ⟨h, hm⟩).1 := F.base.act_fillChance _ hn hm.2
      have hk' : (F.toMWG hfin h0 u).player ((F.toMWG hfin h0 u).info h.reverse) = some j := by
        rw [hpl, hm.2]
      have hP : ∀ a, P ((F.toMWG hfin h0 u).info h.reverse) a =
          if (F.toHistStrategy (s j) ⟨h, hm⟩).1 = a then 1 else 0 := by
        intro a
        rw [hPdef, MWG.NoncooperativeGames.ExtensiveForm.pureProfile_apply _ _ hk']
        rw [show (F.toMWGProfile hfin h0 u s j ⟨_, hk'⟩).1 = (F.toHistStrategy (s j) ⟨h, hm⟩).1
          from F.toMWGStrategy_info hfin h0 u (s j) hm _ rfl]
      rw [hact]
      by_cases hcb : (F.toHistStrategy (s j) ⟨h, hm⟩).1 = b
      · rw [hcb, ← ih', hr b, hP b, hcb]
        simp
      · have hz : ¬ h ++ [(F.toHistStrategy (s j) ⟨h, hm⟩).1] <+: k :=
          fun hck => hcb (eq_of_append_singleton_prefix hck hb)
        rw [F.expectFrom_indicator_eq_zero _ hz, mul_zero]
        refine (reach_eq_zero_of_suffix _ (List.reverse_suffix.mpr hb) ?_).symm
        rw [hr b, hP b]
        simp [hcb]
    · have hk' : (F.toMWG hfin h0 u).player ((F.toMWG hfin h0 u).info h.reverse) = none := by
        rw [hpl, hc.2]
      have hP : ∀ a, P ((F.toMWG hfin h0 u).info h.reverse) a =
          (F.base.chance h hc a).toReal := by
        intro a
        rw [hPdef, MWG.NoncooperativeGames.ExtensiveForm.pureProfile,
          MWG.NoncooperativeGames.ExtensiveForm.assemble_of_none _ _ hk',
          F.toMWG_natureProb hfin h0 u hc]
      rw [F.base.expectFrom_chance hfin _ _ hc (S := Finset.univ) fun a _ => Finset.mem_univ a,
        Finset.mul_sum, Finset.sum_eq_single b]
      · rw [← ih', hr b, hP b]
        ring
      · intro a _ hab
        rw [F.expectFrom_indicator_eq_zero _ fun hak => hab (eq_of_append_singleton_prefix hak hb)]
        ring
      · simp

/-- **The outcome of a pure profile as a reach probability.** In a finite game the probability
`O(s)(z)` that the outcome of the pure profile `s` is the terminal history `z` (the O&R outcome
lottery, through project 05's `outcomeLottery`) is the MWG reach probability of the node
`z.reverse` under the induced pure profile. -/
theorem outcomeProb_eq_reach [DecidableEq N] (s : Profile F.PureStrategy) {z : List A}
    (hz : F.base.form.IsFiniteTerminal z) :
    F.outcomeProb s z =
      (F.toMWG hfin h0 u).reach ((F.toMWG hfin h0 u).pureProfile (F.toMWGProfile hfin h0 u s))
        z.reverse := by
  have key := F.reach_mul_expectFrom hfin h0 u s hz z [] (List.nil_append z)
  rw [List.reverse_nil, MWG.NoncooperativeGames.ExtensiveForm.reach_nil, one_mul] at key
  rw [← key]
  simp only [outcomeProb, hz, ↓reduceDIte, ImperfectGameForm.outcome]
  exact F.base.toReal_outcomeLottery_apply hfin _ _ hz

/-! ### Terminal histories -/

open Classical in
/-- The (finite) set `Z` of terminal histories of a finite game form. -/
noncomputable def termSet : Finset (List A) := hfin.toFinset.filter F.base.form.IsFiniteTerminal

omit [DecidableEq A] [Fintype A] in
theorem mem_termSet {z : List A} : z ∈ F.termSet hfin ↔ F.base.form.IsFiniteTerminal z := by
  classical
  simp only [termSet, Finset.mem_filter, Set.Finite.mem_toFinset, and_iff_right_iff_imp]
  exact fun hz => hz.1

/-- Sums over the terminal histories are sums over the terminal nodes of the MWG tree. -/
theorem sum_termSet_reverse (g : List A → ℝ) :
    ∑ z ∈ F.termSet hfin, g z.reverse = ∑ x ∈ (F.toMWG hfin h0 u).terminals, g x := by
  refine Finset.sum_nbij' List.reverse List.reverse (fun z hz => ?_) (fun x hx => ?_)
    (fun z _ => List.reverse_reverse z) (fun x _ => List.reverse_reverse x) fun _ _ => rfl
  · rw [MWG.NoncooperativeGames.ExtensiveForm.mem_terminals, F.toMWG_isTerminal_iff hfin h0 u,
      List.reverse_reverse]
    exact (F.mem_termSet hfin).mp hz
  · rw [MWG.NoncooperativeGames.ExtensiveForm.mem_terminals, F.toMWG_isTerminal_iff hfin h0 u]
      at hx
    exact (F.mem_termSet hfin).mpr hx

theorem reverse_mem_terminals {z : List A} (hz : F.base.form.IsFiniteTerminal z) :
    z.reverse ∈ (F.toMWG hfin h0 u).terminals := by
  rw [MWG.NoncooperativeGames.ExtensiveForm.mem_terminals, F.toMWG_isTerminal_iff hfin h0 u,
    List.reverse_reverse]
  exact hz

/-! ### Information sets through the bridge -/

/-- The O&R information set of the MWG information set of a history `h` of `j` is `Iⱼ(h)`. -/
theorem toMWGInfoSet_symm_info {j : N} {h : List A} (hm : MovesAt F.base j h)
    (hk : (F.toMWG hfin h0 u).player ((F.toMWG hfin h0 u).info h.reverse) = some j) :
    (F.toMWGInfoSet hfin h0 u j).symm ⟨(F.toMWG hfin h0 u).info h.reverse, hk⟩ = F.infoOf hm := by
  apply Subtype.ext
  change F.cell ((F.toMWG hfin h0 u).info h.reverse).1 = F.info h
  rw [F.toMWG_info_reverse hfin h0 u hm.1]
  change F.cell (rep (F.cell h)) = F.info h
  rw [(F.cell_spec hm.1 (F.rep_cell hm.1)).2.2.1, F.cell_of_movesAt hm]

/-- The MWG information set of `Iⱼ(h)` is that of the node `h.reverse`. -/
theorem toMWGInfoSet_infoOf {j : N} {h : List A} (hm : MovesAt F.base j h) :
    (F.toMWGInfoSet hfin h0 u j (F.infoOf hm)).1 = (F.toMWG hfin h0 u).info h.reverse := by
  rw [F.toMWG_info_reverse hfin h0 u hm.1]
  apply Subtype.ext
  change rep (F.info h) = rep (F.cell h)
  rw [F.cell_of_movesAt hm]

theorem toMWG_player_info_of_movesAt {j : N} {h : List A} (hm : MovesAt F.base j h) :
    (F.toMWG hfin h0 u).player ((F.toMWG hfin h0 u).info h.reverse) = some j := by
  rw [F.toMWG_player_info hfin h0 u hm.1, hm.2]

theorem toMWG_player_info_of_chance {h : List A} (hc : F.base.IsChanceHistory h) :
    (F.toMWG hfin h0 u).player ((F.toMWG hfin h0 u).info h.reverse) = none := by
  rw [F.toMWG_player_info hfin h0 u hc.1, hc.2]

/-! ### Outcomes of behavioral profiles (Claim 11.4.d) -/

/-- `O(β)(z)`: the probability of the history `z` under the profile `β` of behavioral strategies
(chance moving by `f_c`), the MWG reach probability of `z.reverse`. -/
noncomputable def behavOutcome (β : (j : N) → F.InfoSet j → A → ℝ) (z : List A) : ℝ :=
  (F.toMWG hfin h0 u).reach ((F.toMWG hfin h0 u).assemble fun j => F.toMWGBeh hfin h0 u (β j))
    z.reverse

theorem behavOutcome_nil (β : (j : N) → F.InfoSet j → A → ℝ) :
    F.behavOutcome hfin h0 u β [] = 1 :=
  rfl

/-- **Claim 11.4.d**, a move of a player: `O(β)(h, a) = O(β)(h) · β_{P(h)}(h)(a)`. -/
theorem behavOutcome_append_movesAt (β : (j : N) → F.InfoSet j → A → ℝ) {j : N} {h : List A}
    (hm : MovesAt F.base j h) (a : A) :
    F.behavOutcome hfin h0 u β (h ++ [a]) =
      F.behavOutcome hfin h0 u β h * F.behavAt (β j) hm a := by
  have hk := F.toMWG_player_info_of_movesAt hfin h0 u hm
  rw [behavOutcome, behavOutcome, reverse_append_singleton,
    MWG.NoncooperativeGames.ExtensiveForm.reach_cons,
    MWG.NoncooperativeGames.ExtensiveForm.assemble_of_some _ _ hk, F.toMWGBeh_of hfin h0 u _ hk,
    F.toMWGInfoSet_symm_info hfin h0 u hm]
  rfl

/-- **Claim 11.4.d**, a move of chance: `O(β)(h, a) = O(β)(h) · f_c(a | h)`. -/
theorem behavOutcome_append_chance (β : (j : N) → F.InfoSet j → A → ℝ) {h : List A}
    (hc : F.base.IsChanceHistory h) (a : A) :
    F.behavOutcome hfin h0 u β (h ++ [a]) =
      F.behavOutcome hfin h0 u β h * (F.base.chance h hc a).toReal := by
  have hk := F.toMWG_player_info_of_chance hfin h0 u hc
  rw [behavOutcome, behavOutcome, reverse_append_singleton,
    MWG.NoncooperativeGames.ExtensiveForm.reach_cons,
    MWG.NoncooperativeGames.ExtensiveForm.assemble_of_none _ _ hk,
    F.toMWG_natureProb hfin h0 u hc]

/-- **Claim 11.4.d** (O&R, p. 213). For a profile `β` of behavioral strategies,
`O(β)(a¹, …, aᴷ) = ∏_{k=0}^{K-1} β_{P(a¹,…,aᵏ)}(a¹, …, aᵏ)(aᵏ⁺¹)` (chance moving by `f_c`): the
empty product at `∅` and one factor per move; and `O(β)` is a probability distribution on the
terminal histories `Z`. -/
theorem claim_11_4_d (β : (j : N) → F.InfoSet j → A → ℝ) :
    F.behavOutcome hfin h0 u β [] = 1 ∧
    (∀ j h (hm : MovesAt F.base j h) a,
      F.behavOutcome hfin h0 u β (h ++ [a]) =
        F.behavOutcome hfin h0 u β h * F.behavAt (β j) hm a) ∧
    (∀ h (hc : F.base.IsChanceHistory h) a,
      F.behavOutcome hfin h0 u β (h ++ [a]) =
        F.behavOutcome hfin h0 u β h * (F.base.chance h hc a).toReal) ∧
    ((∀ j, F.IsBehavioral j (β j)) →
      (∀ z, 0 ≤ F.behavOutcome hfin h0 u β z) ∧
        ∑ z ∈ F.termSet hfin, F.behavOutcome hfin h0 u β z = 1) := by
  refine ⟨rfl, fun j h hm a => F.behavOutcome_append_movesAt hfin h0 u β hm a,
    fun h hc a => F.behavOutcome_append_chance hfin h0 u β hc a, fun hβ => ⟨fun z => ?_, ?_⟩⟩
  · refine (F.toMWG hfin h0 u).reach_nonneg (fun k a => ?_) _
    cases hk : (F.toMWG hfin h0 u).player k with
    | none =>
      rw [MWG.NoncooperativeGames.ExtensiveForm.assemble_of_none _ _ hk]
      exact (F.toMWG hfin h0 u).nature_nonneg k hk a
    | some j =>
      rw [MWG.NoncooperativeGames.ExtensiveForm.assemble_of_some _ _ hk,
        F.toMWGBeh_of hfin h0 u _ hk]
      exact (hβ j _).1 a
  · unfold behavOutcome
    rw [F.sum_termSet_reverse hfin h0 u (fun x => (F.toMWG hfin h0 u).reach
      ((F.toMWG hfin h0 u).assemble fun j => F.toMWGBeh hfin h0 u (β j)) x)]
    refine (F.toMWG hfin h0 u).sum_reach_terminals fun k => ?_
    cases hk : (F.toMWG hfin h0 u).player k with
    | none =>
      rw [MWG.NoncooperativeGames.ExtensiveForm.assemble_of_none _ _ hk]
      exact (F.toMWG hfin h0 u).nature_sum k hk
    | some j =>
      rw [MWG.NoncooperativeGames.ExtensiveForm.assemble_of_some _ _ hk]
      exact (((F.isBehavioral_iff_toMWGBeh hfin h0 u (β j)).mp (hβ j)) k hk).2.2

/-- For a profile of pure strategies the behavioral outcome (degenerate behavioral strategies)
is the O&R outcome `O(s)`. -/
theorem behavOutcome_pureBehav (s : Profile F.PureStrategy) {z : List A}
    (hz : F.base.form.IsFiniteTerminal z) :
    F.behavOutcome hfin h0 u (fun j => F.pureBehav (s j)) z = F.outcomeProb s z := by
  classical
  rw [F.outcomeProb_eq_reach hfin h0 u s hz, behavOutcome,
    MWG.NoncooperativeGames.ExtensiveForm.pureProfile]
  congr 1
  refine F.assemble_congr hfin h0 u fun k j hk => ?_
  funext a
  exact F.toMWGBeh_pureBehav hfin h0 u (s j) hk a

/-! ### Player `i`'s own factor and the weights of mixed strategies -/

/-- Player `i`'s own factor of `O(β)(h)`: the product of `βᵢ(h')(a)` over the moves `(h', a)` of
`i` along `h`. -/
noncomputable def behavWeight [DecidableEq N] (i : N) (β : F.InfoSet i → A → ℝ) (h : List A) : ℝ :=
  (F.toMWG hfin h0 u).weight (some i) (F.toMWGBeh hfin h0 u β) h.reverse

theorem behavWeight_nil [DecidableEq N] (i : N) (β : F.InfoSet i → A → ℝ) :
    F.behavWeight hfin h0 u i β [] = 1 :=
  rfl

theorem behavWeight_append_movesAt [DecidableEq N] {i : N} (β : F.InfoSet i → A → ℝ)
    {h : List A} (hm : MovesAt F.base i h) (a : A) :
    F.behavWeight hfin h0 u i β (h ++ [a]) = F.behavWeight hfin h0 u i β h * F.behavAt β hm a := by
  have hk := F.toMWG_player_info_of_movesAt hfin h0 u hm
  rw [behavWeight, behavWeight, reverse_append_singleton,
    (F.toMWG hfin h0 u).weight_cons_of_eq _ _ hk, F.toMWGBeh_of hfin h0 u _ hk,
    F.toMWGInfoSet_symm_info hfin h0 u hm]
  rfl

theorem behavWeight_append_of_not [DecidableEq N] {i : N} (β : F.InfoSet i → A → ℝ)
    {h : List A} (hn : F.base.form.IsNonterminal h) (hm : ¬ MovesAt F.base i h) (a : A) :
    F.behavWeight hfin h0 u i β (h ++ [a]) = F.behavWeight hfin h0 u i β h := by
  have hk : (F.toMWG hfin h0 u).player ((F.toMWG hfin h0 u).info h.reverse) ≠ some i := by
    rw [F.toMWG_player_info hfin h0 u hn]
    exact fun e => hm ⟨hn, e⟩
  rw [behavWeight, behavWeight, reverse_append_singleton,
    (F.toMWG hfin h0 u).weight_cons_of_ne _ _ hk]

/-- `πᵢ(h)` (O&R, p. 213) for the mixed strategy `σ` of `i`: the MWG realization weight of the
node `h.reverse` (`claim_11_4_b`: the total probability of the pure strategies consistent
with `h`). -/
noncomputable def mixedWeight [DecidableEq N] {i : N}
    (σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ) (h : List A) : ℝ :=
  (F.toMWG hfin h0 u).mixedWeight σ h.reverse

/-- `π_c(h)`: the product of chance's probabilities `f_c(a | h')` along `h`. -/
noncomputable def chanceWeight [DecidableEq N] (h : List A) : ℝ :=
  (F.toMWG hfin h0 u).weight none (F.toMWG hfin h0 u).natureProb h.reverse

/-- `O(σ)(z)` for a profile `σ` of mixed strategies: MWG's `mixedOutcome` at `z.reverse` (the
probability of each pure profile times the probability that it leads to `z`,
`claim_11_4_c`). -/
noncomputable def mixedOutcome [DecidableEq N] [Fintype N]
    (σ : (j : N) → (F.toMWG hfin h0 u).PureStrategy j → ℝ) (z : List A) : ℝ :=
  (F.toMWG hfin h0 u).mixedOutcome σ z.reverse

/-- The MWG pure strategy `t` is consistent with the path to `h.reverse` iff the O&R pure
strategy corresponding to `t` is consistent with `h` (O&R, p. 213). -/
theorem consistent_iff_consistentWith {i : N}
    (t : (F.toMWG hfin h0 u).PureStrategy i) {h : List A} (hh : h ∈ F.base.form.H) :
    (F.toMWG hfin h0 u).Consistent t h.reverse ↔
      F.ConsistentWith ((F.toMWGStrategy hfin h0 u i).symm t) h := by
  rw [consistentWith_iff]
  have key : ∀ (p : List A) (hm : MovesAt F.base i p)
      (hy : (F.toMWG hfin h0 u).player ((F.toMWG hfin h0 u).info p.reverse) = some i),
      (t ⟨(F.toMWG hfin h0 u).info p.reverse, hy⟩).1 =
        ((F.toMWGStrategy hfin h0 u i).symm t (F.infoOf hm)).1 := by
    intro p hm hy
    have := F.toMWGStrategy_info hfin h0 u ((F.toMWGStrategy hfin h0 u i).symm t) hm
      ⟨(F.toMWG hfin h0 u).info p.reverse, hy⟩ rfl
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    rfl
  constructor
  · intro hc p a hpa hm
    have hy := F.toMWG_player_info_of_movesAt hfin h0 u hm
    rw [← key p hm hy]
    refine hc p.reverse a hy ?_
    rw [← reverse_append_singleton]
    exact List.reverse_suffix.mpr hpa
  · intro hc y a hy hya
    obtain ⟨p, rfl⟩ : ∃ p, y = p.reverse := ⟨y.reverse, (List.reverse_reverse y).symm⟩
    have hpa : p ++ [a] <+: h := by
      rw [← reverse_append_singleton] at hya
      exact List.reverse_suffix.mp hya
    have hpH : p ++ [a] ∈ F.base.form.H := F.base.form.mem_of_prefix_mem hpa hh
    have hpn : F.base.form.IsNonterminal p := ⟨F.base.form.mem_of_append_mem _ _ hpH, a, hpH⟩
    have hm : MovesAt F.base i p := ⟨hpn, by rw [← F.toMWG_player_info hfin h0 u hpn]; exact hy⟩
    rw [key p hm hy]
    exact hc p a hpa hm

open Classical in
/-- **Claim** (O&R, §11.4, p. 213). `πᵢ(h)` is the sum of the probabilities, according to the
mixed strategy `σᵢ`, of the pure strategies of `i` consistent with `h`; if `i` never moves in
`h` then `πᵢ(h) = 1`. -/
theorem claim_11_4_b [DecidableEq N] {i : N} (σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ)
    {h : List A} (hh : h ∈ F.base.form.H) :
    F.mixedWeight hfin h0 u σ h =
      ∑ t, σ t * (if F.ConsistentWith ((F.toMWGStrategy hfin h0 u i).symm t) h then 1 else 0) ∧
    ((∀ p, p <+: h → p ≠ h → ¬ MovesAt F.base i p) → ∑ t, σ t = 1 →
      F.mixedWeight hfin h0 u σ h = 1) := by
  have e1 : F.mixedWeight hfin h0 u σ h =
      ∑ t, σ t * (if F.ConsistentWith ((F.toMWGStrategy hfin h0 u i).symm t) h then 1 else 0) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    by_cases hc : (F.toMWG hfin h0 u).Consistent t h.reverse
    · have hc' := (F.consistent_iff_consistentWith hfin h0 u t hh).mp hc
      rw [(F.toMWG hfin h0 u).weight_pureBeh_of_consistent t hc]
      simp only [hc', ↓reduceIte]
    · have hc' : ¬ F.ConsistentWith ((F.toMWGStrategy hfin h0 u i).symm t) h :=
        fun h' => hc ((F.consistent_iff_consistentWith hfin h0 u t hh).mpr h')
      rw [(F.toMWG hfin h0 u).weight_pureBeh_of_not_consistent t hc]
      simp only [hc', ↓reduceIte]
  refine ⟨e1, fun hno hσ => ?_⟩
  have hne : ∀ p a, p ++ [a] <+: h → p ≠ h := by
    rintro p a hpa rfl
    have := hpa.length_le
    simp at this
  have hall : ∀ t, F.ConsistentWith ((F.toMWGStrategy hfin h0 u i).symm t) h :=
    fun _ p a hpa hm => absurd hm (hno p ((List.prefix_append p [a]).trans hpa) (hne p a hpa))
  rw [e1]
  simp only [hall, ↓reduceIte, mul_one]
  exact hσ

/-- **Definition 212.1** (O&R, p. 212), mixed strategies. A mixed strategy of player `i` (MWG's
representation for finite games: a probability vector `σ` on the pure strategies of the MWG
tree) is a probability measure over player `i`'s pure strategies of Definition 203.1: its
values on them, through `toMWGStrategy`, are nonnegative and sum to one. -/
theorem definition_212_1_mixed [DecidableEq N] {i : N}
    (σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ) :
    MWG.NoncooperativeGames.IsMixedStrategy σ ↔
      (∀ s, 0 ≤ σ (F.toMWGStrategy hfin h0 u i s)) ∧
        HasSum (σ ∘ F.toMWGStrategy hfin h0 u i) 1 := by
  rw [(F.toMWGStrategy hfin h0 u i).hasSum_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun s => h1 _, h2 ▸ hasSum_fintype σ⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun t => ?_, (hasSum_fintype σ).unique h2⟩
    obtain ⟨s, rfl⟩ := (F.toMWGStrategy hfin h0 u i).surjective t
    exact h1 s

/-- **Claim** (O&R, §11.4, p. 213). For a profile `σ` of mixed strategies, `O(σ)` assigns to the
terminal history `z` the probability that the independently drawn pure profile leads to `z`;
this is `∏_{i ∈ N ∪ {c}} πᵢ(z)`; and `O(σ)` is a probability distribution on `Z`. -/
theorem claim_11_4_c [DecidableEq N] [Fintype N]
    (σ : (j : N) → (F.toMWG hfin h0 u).PureStrategy j → ℝ) :
    (∀ z, F.base.form.IsFiniteTerminal z →
      F.mixedOutcome hfin h0 u σ z =
        ∑ t : (j : N) → (F.toMWG hfin h0 u).PureStrategy j, (∏ j, σ j (t j)) *
          F.outcomeProb (fun j : N => (F.toMWGStrategy hfin h0 u j).symm (t j)) z) ∧
    (∀ z, F.mixedOutcome hfin h0 u σ z =
      F.chanceWeight hfin h0 u z * ∏ j, F.mixedWeight hfin h0 u (σ j) z) ∧
    ((∀ j, MWG.NoncooperativeGames.IsMixedStrategy (σ j)) →
      (∀ z, 0 ≤ F.mixedOutcome hfin h0 u σ z) ∧
        ∑ z ∈ F.termSet hfin, F.mixedOutcome hfin h0 u σ z = 1) := by
  refine ⟨fun z hz => ?_, fun z => (F.toMWG hfin h0 u).mixedOutcome_factor σ z.reverse,
    fun hσ => ?_⟩
  · refine Finset.sum_congr rfl fun t _ => ?_
    have e : F.toMWGProfile hfin h0 u (fun j : N => (F.toMWGStrategy hfin h0 u j).symm (t j)) =
        t := funext fun j => (F.toMWGStrategy hfin h0 u j).apply_symm_apply (t j)
    rw [F.outcomeProb_eq_reach hfin h0 u _ hz, e]
  · obtain ⟨h1, h2⟩ := (F.toMWG hfin h0 u).mixedOutcome_distribution hσ
    refine ⟨fun z => h1 _, ?_⟩
    unfold mixedOutcome
    rw [F.sum_termSet_reverse hfin h0 u (fun x => (F.toMWG hfin h0 u).mixedOutcome σ x)]
    exact h2

/-- `π_c` multiplies chance's probabilities: `π_c(h, a) = π_c(h) · f_c(a | h)` after a history of
chance, `π_c(h, a) = π_c(h)` after a history of a player. -/
theorem chanceWeight_append [DecidableEq N] {h : List A} (a : A) :
    (∀ hc : F.base.IsChanceHistory h,
      F.chanceWeight hfin h0 u (h ++ [a]) =
        F.chanceWeight hfin h0 u h * (F.base.chance h hc a).toReal) ∧
    (∀ j, MovesAt F.base j h →
      F.chanceWeight hfin h0 u (h ++ [a]) = F.chanceWeight hfin h0 u h) := by
  refine ⟨fun hc => ?_, fun j hm => ?_⟩
  · rw [chanceWeight, chanceWeight, reverse_append_singleton,
      (F.toMWG hfin h0 u).weight_cons_of_eq _ _ (F.toMWG_player_info_of_chance hfin h0 u hc),
      F.toMWG_natureProb hfin h0 u hc]
  · have hk := F.toMWG_player_info_of_movesAt hfin h0 u hm
    rw [chanceWeight, chanceWeight, reverse_append_singleton,
      (F.toMWG hfin h0 u).weight_cons_of_ne _ _ (by rw [hk]; simp)]

/-- The weight of a degenerate mixed strategy is that of the degenerate behavioral strategy. -/
theorem mixedWeight_pureMixed [DecidableEq N] {i : N} (s : F.PureStrategy i) (h : List A) :
    F.mixedWeight hfin h0 u (MWG.NoncooperativeGames.pureMixed (F.toMWGStrategy hfin h0 u i s)) h =
      F.behavWeight hfin h0 u i (F.pureBehav s) h := by
  unfold mixedWeight MWG.NoncooperativeGames.ExtensiveForm.mixedWeight
    MWG.NoncooperativeGames.pureMixed
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine (F.toMWG hfin h0 u).weight_congr _ (fun k hk => ?_) _
  funext a
  exact (F.toMWGBeh_pureBehav hfin h0 u s hk a).symm

/-- `πᵢ(h) = ∑ₜ σ(t) · (weight of the pure strategy t at h)`, in O&R terms. -/
theorem mixedWeight_eq_sum [DecidableEq N] {i : N} (σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ)
    (h : List A) :
    F.mixedWeight hfin h0 u σ h =
      ∑ t, σ t *
        F.behavWeight hfin h0 u i (F.pureBehav ((F.toMWGStrategy hfin h0 u i).symm t)) h := by
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  refine (F.toMWG hfin h0 u).weight_congr _ (fun k hk => ?_) _
  funext a
  rw [F.toMWGBeh_pureBehav hfin h0 u _ hk, Equiv.apply_symm_apply]

/-! ### Outcome equivalence (Claim 11.4.e) -/

/-- **Claim** (O&R, §11.4, p. 214), definition. A mixed strategy `σ` and a behavioral strategy
`β` of player `i` are *outcome-equivalent* if for every collection `s₋ᵢ` of pure strategies of
the other players they induce the same outcome: `O(σ, s₋ᵢ)(z) = ∑ₜ σ(t) O(t, s₋ᵢ)(z)` equals
`O(β, s₋ᵢ)(z)` for every terminal history `z` (the `i`-th component of `s` is ignored). -/
def OutcomeEquivalent [DecidableEq N] (i : N) (σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ)
    (β : F.InfoSet i → A → ℝ) : Prop :=
  ∀ s : Profile F.PureStrategy, ∀ z, F.base.form.IsFiniteTerminal z →
    ∑ t, σ t * F.outcomeProb (update s i ((F.toMWGStrategy hfin h0 u i).symm t)) z =
      F.behavOutcome hfin h0 u (update (fun j => F.pureBehav (s j)) i β) z

/-- `O(σ, s₋ᵢ)(z) = ∑ₜ σ(t) O(t, s₋ᵢ)(z)`: the outcome when `i` plays the mixed strategy `σ`
and the others the pure strategies `s₋ᵢ` (the `i`-th component of `s` is ignored). -/
noncomputable def mixedAgainst [DecidableEq N] (i : N)
    (σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ) (s : Profile F.PureStrategy) (z : List A) : ℝ :=
  ∑ t, σ t * F.outcomeProb (update s i ((F.toMWGStrategy hfin h0 u i).symm t)) z

theorem outcomeEquivalent_iff [DecidableEq N] (i : N)
    (σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ) (β : F.InfoSet i → A → ℝ) :
    F.OutcomeEquivalent hfin h0 u i σ β ↔ ∀ s z, F.base.form.IsFiniteTerminal z →
      F.mixedAgainst hfin h0 u i σ s z =
        F.behavOutcome hfin h0 u (update (fun j => F.pureBehav (s j)) i β) z :=
  Iff.rfl

/-- **Claim** (O&R, §11.4, p. 214), definition: two mixed strategies of `i` are
outcome-equivalent if they induce the same outcome against every `s₋ᵢ`. -/
def MixedOutcomeEquivalent [DecidableEq N] (i : N)
    (σ σ' : (F.toMWG hfin h0 u).PureStrategy i → ℝ) : Prop :=
  ∀ s : Profile F.PureStrategy, ∀ z, F.base.form.IsFiniteTerminal z →
    ∑ t, σ t * F.outcomeProb (update s i ((F.toMWGStrategy hfin h0 u i).symm t)) z =
      ∑ t, σ' t * F.outcomeProb (update s i ((F.toMWGStrategy hfin h0 u i).symm t)) z

/-- **Claim** (O&R, §11.4, p. 214), definition: two behavioral strategies of `i` are
outcome-equivalent if they induce the same outcome against every `s₋ᵢ`. -/
def BehavOutcomeEquivalent [DecidableEq N] (i : N) (β β' : F.InfoSet i → A → ℝ) : Prop :=
  ∀ s : Profile F.PureStrategy, ∀ z, F.base.form.IsFiniteTerminal z →
    F.behavOutcome hfin h0 u (update (fun j => F.pureBehav (s j)) i β) z =
      F.behavOutcome hfin h0 u (update (fun j => F.pureBehav (s j)) i β') z

/-- MWG's realization equivalence (against arbitrary move probabilities of the others) gives
O&R's outcome equivalence (against pure strategies of the others). -/
theorem outcomeEquivalent_of_realizationEquivalent [DecidableEq N] {i : N}
    {σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ} {β : F.InfoSet i → A → ℝ}
    (hre : (F.toMWG hfin h0 u).RealizationEquivalent i σ (F.toMWGBeh hfin h0 u β)) :
    F.OutcomeEquivalent hfin h0 u i σ β := by
  intro s z hz
  have key := hre (fun j => (F.toMWG hfin h0 u).pureBeh (F.toMWGProfile hfin h0 u s j)) z.reverse
    (F.reverse_mem_terminals hfin h0 u hz)
  refine Eq.trans ?_ (key.trans ?_)
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [F.outcomeProb_eq_reach hfin h0 u _ hz, MWG.NoncooperativeGames.ExtensiveForm.pureProfile]
    congr 3
    funext j
    by_cases hj : j = i
    · subst hj
      simp [toMWGProfile]
    · simp [toMWGProfile, update_of_ne hj]
  · rw [behavOutcome]
    congr 1
    refine F.assemble_congr hfin h0 u fun k j hk => ?_
    by_cases hj : j = i
    · subst hj
      simp
    · simp only [update_of_ne hj]
      funext a
      exact (F.toMWGBeh_pureBehav hfin h0 u (s j) hk a).symm

/-- MWG's realization equivalence depends on the behaviour strategy only at the player's own
information sets. -/
theorem realizationEquivalent_congr [DecidableEq N] {i : N}
    {σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ} {β₁ β₂ : F.BridgeLabel hfin → A → ℝ}
    (h : ∀ k, (F.toMWG hfin h0 u).player k = some i → β₁ k = β₂ k)
    (hre : (F.toMWG hfin h0 u).RealizationEquivalent i σ β₁) :
    (F.toMWG hfin h0 u).RealizationEquivalent i σ β₂ := by
  intro G z hz
  rw [hre G z hz]
  congr 1
  refine F.assemble_congr hfin h0 u fun k j hk => ?_
  by_cases hj : j = i
  · subst hj
    simp only [update_self]
    exact h k hk
  · simp only [update_of_ne hj]

/-- If `σ` and `β` give player `i` the same weight at every terminal history, they are
outcome-equivalent (MWG `realizationEquivalent_of_weight`). -/
theorem outcomeEquivalent_of_weight [DecidableEq N] [Finite N] {i : N}
    {σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ} {β : F.InfoSet i → A → ℝ}
    (h : ∀ z, F.base.form.IsFiniteTerminal z →
      F.mixedWeight hfin h0 u σ z = F.behavWeight hfin h0 u i β z) :
    F.OutcomeEquivalent hfin h0 u i σ β := by
  refine F.outcomeEquivalent_of_realizationEquivalent hfin h0 u
    ((F.toMWG hfin h0 u).realizationEquivalent_of_weight fun x hx => ?_)
  rw [MWG.NoncooperativeGames.ExtensiveForm.mem_terminals, F.toMWG_isTerminal_iff hfin h0 u] at hx
  have := h x.reverse hx
  rwa [mixedWeight, behavWeight, List.reverse_reverse] at this

/-- The factor of the outcome due to chance and to the pure strategies `s₋ᵢ` of the players
other than `i`. -/
noncomputable def othersWeight [DecidableEq N] [Fintype N] (i : N) (s : Profile F.PureStrategy)
    (z : List A) : ℝ :=
  F.chanceWeight hfin h0 u z *
    ∏ j, if j = i then 1 else F.behavWeight hfin h0 u j (F.pureBehav (s j)) z

/-- `O(β, s₋ᵢ)(z) = (i's own factor) · (the others' factor)`. -/
theorem behavOutcome_update_eq [DecidableEq N] [Fintype N] (i : N) (s : Profile F.PureStrategy)
    (β : F.InfoSet i → A → ℝ) (z : List A) :
    F.behavOutcome hfin h0 u (update (fun j => F.pureBehav (s j)) i β) z =
      F.behavWeight hfin h0 u i β z * F.othersWeight hfin h0 u i s z := by
  have e : (fun j => F.toMWGBeh hfin h0 u (update (fun j => F.pureBehav (s j)) i β j)) =
      update (fun j => F.toMWGBeh hfin h0 u (F.pureBehav (s j))) i (F.toMWGBeh hfin h0 u β) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [update_of_ne hj]
  rw [behavOutcome, e, (F.toMWG hfin h0 u).reach_update_factor]
  rfl

/-- `O(σ, s₋ᵢ)(z) = πᵢ(z) · (the others' factor)`. -/
theorem mixedAgainst_eq [DecidableEq N] [Fintype N] (i : N)
    (σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ) (s : Profile F.PureStrategy) {z : List A}
    (hz : F.base.form.IsFiniteTerminal z) :
    F.mixedAgainst hfin h0 u i σ s z =
      F.mixedWeight hfin h0 u σ z * F.othersWeight hfin h0 u i s z := by
  rw [F.mixedWeight_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← F.behavOutcome_pureBehav hfin h0 u _ hz, mul_assoc,
    ← F.behavOutcome_update_eq hfin h0 u i s]
  congr 2
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [update_of_ne hj]

/-- Outcome-equivalent strategies give player `i` the same weight at every terminal history
that the others' pure strategies (and chance) reach with positive probability. -/
theorem OutcomeEquivalent.weight_mul [DecidableEq N] [Fintype N] {i : N}
    {σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ} {β : F.InfoSet i → A → ℝ}
    (he : F.OutcomeEquivalent hfin h0 u i σ β) (s : Profile F.PureStrategy) {z : List A}
    (hz : F.base.form.IsFiniteTerminal z) :
    F.mixedWeight hfin h0 u σ z * F.othersWeight hfin h0 u i s z =
      F.behavWeight hfin h0 u i β z * F.othersWeight hfin h0 u i s z := by
  rw [← F.mixedAgainst_eq hfin h0 u i σ s hz, ← F.behavOutcome_update_eq hfin h0 u i s]
  exact he s z hz

/-! ### Behavioral to mixed (Claim 11.4.g) -/

/-- **Claim** (O&R, §11.4, p. 214). In a game in which no information set contains both a
history `h` and a history `(h, h')` with `h' ≠ ∅` (this holds with perfect recall,
`claim_11_4_f`), for every behavioral strategy `βᵢ` the mixed strategy
`σᵢ(sᵢ) = ∏_{Iᵢ ∈ 𝓘ᵢ} βᵢ(Iᵢ)(sᵢ(Iᵢ))` is outcome-equivalent to it (MWG
`kuhn_behavior_to_mixed` through the bridge; the information sets are indexed through
`toMWGInfoSet`). -/
theorem claim_11_4_g [DecidableEq N] [Finite N] (hNA : F.NoAbsentMindedness) {i : N}
    {β : F.InfoSet i → A → ℝ} (hβ : F.IsBehavioral i β) :
    ∃ σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ, MWG.NoncooperativeGames.IsMixedStrategy σ ∧
      (∀ s : F.PureStrategy i, σ (F.toMWGStrategy hfin h0 u i s) =
        ∏ k : (F.toMWG hfin h0 u).InfoSetOf i,
          β ((F.toMWGInfoSet hfin h0 u i).symm k) (s ((F.toMWGInfoSet hfin h0 u i).symm k)).1) ∧
      F.OutcomeEquivalent hfin h0 u i σ β := by
  have hβ' := (F.isBehavioral_iff_toMWGBeh hfin h0 u β).mp hβ
  have hNA' := (F.toMWG_noAbsentMindedness_iff hfin h0 u).mpr hNA
  refine ⟨(F.toMWG hfin h0 u).mixedOfBehavior (F.toMWGBeh hfin h0 u β),
    (F.toMWG hfin h0 u).isMixedStrategy_mixedOfBehavior hβ', fun s => ?_,
    F.outcomeEquivalent_of_realizationEquivalent hfin h0 u
      ((F.toMWG hfin h0 u).realizationEquivalent_of_weight fun z hz =>
        (F.toMWG hfin h0 u).mixedWeight_mixedOfBehavior hNA' hβ' z
          ((F.toMWG hfin h0 u).mem_terminals.1 hz).1)⟩
  unfold MWG.NoncooperativeGames.ExtensiveForm.mixedOfBehavior
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [F.toMWGBeh_of hfin h0 u β k.2, F.toMWGStrategy_apply hfin h0 u]

/-! ### Proposition 214.1 (Kuhn) -/

/-- **Proposition 214.1** (O&R, p. 214; Kuhn), under the hypothesis its proof uses: if player `i`
remembers his information sets and actions (`RecallFor i`), every mixed strategy of `i` has an
outcome-equivalent behavioral strategy (MWG `kuhn_mixed_to_behavior` through the bridge). -/
theorem proposition_214_1_of_recallFor [DecidableEq N] [Finite N] {i : N} (hR : F.RecallFor i)
    {σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ} (hσ : MWG.NoncooperativeGames.IsMixedStrategy σ) :
    ∃ β, F.IsBehavioral i β ∧ F.OutcomeEquivalent hfin h0 u i σ β := by
  obtain ⟨β', hβ', hre⟩ := (F.toMWG hfin h0 u).kuhn_mixed_to_behavior
    ((F.toMWG_recallFor_iff hfin h0 u i).mpr hR) hσ
  refine ⟨F.fromMWGBeh hfin h0 u β', F.isBehavioral_fromMWGBeh hfin h0 u hβ',
    F.outcomeEquivalent_of_realizationEquivalent hfin h0 u
      (F.realizationEquivalent_congr hfin h0 u (fun k hk => ?_) hre)⟩
  funext a
  exact (F.toMWGBeh_fromMWGBeh hfin h0 u β' hk a).symm

/-- **Proposition 214.1** (O&R, p. 214; Kuhn's theorem). In a finite extensive game with perfect
recall, for any mixed strategy of a player there is an outcome-equivalent behavioral strategy
(MWG `kuhn_theorem` through the bridge `toMWG_kuhn`; not re-proved). -/
theorem proposition_214_1 [DecidableEq N] [Finite N] (hPR : F.HasPerfectRecall) (i : N)
    {σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ} (hσ : MWG.NoncooperativeGames.IsMixedStrategy σ) :
    ∃ β, F.IsBehavioral i β ∧ F.OutcomeEquivalent hfin h0 u i σ β := by
  obtain ⟨β', hβ', hre⟩ := (F.toMWG_kuhn hfin h0 u hPR i).2 σ hσ
  refine ⟨F.fromMWGBeh hfin h0 u β', F.isBehavioral_fromMWGBeh hfin h0 u hβ',
    F.outcomeEquivalent_of_realizationEquivalent hfin h0 u
      (F.realizationEquivalent_congr hfin h0 u (fun k hk => ?_) hre)⟩
  funext a
  exact (F.toMWGBeh_fromMWGBeh hfin h0 u β' hk a).symm

/-- **Kuhn's theorem**, the alias of Proposition 214.1 together with Claim 11.4.g: in a finite
game with perfect recall, mixed and behavioral strategies are outcome-equivalent both ways. -/
theorem kuhn_theorem [DecidableEq N] [Finite N] (hPR : F.HasPerfectRecall) (i : N) :
    (∀ σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ, MWG.NoncooperativeGames.IsMixedStrategy σ →
      ∃ β, F.IsBehavioral i β ∧ F.OutcomeEquivalent hfin h0 u i σ β) ∧
    (∀ β, F.IsBehavioral i β → ∃ σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ,
      MWG.NoncooperativeGames.IsMixedStrategy σ ∧ F.OutcomeEquivalent hfin h0 u i σ β) :=
  ⟨fun _ hσ => F.proposition_214_1 hfin h0 u hPR i hσ, fun _ hβ =>
    let ⟨σ, hσ, _, he⟩ := F.claim_11_4_g hfin h0 u (HasPerfectRecall.noAbsentMindedness F hPR) hβ
    ⟨σ, hσ, he⟩⟩

/-! ### The steps of the printed proof of Proposition 214.1 -/

/-- **Claim** (O&R, §11.4, p. 215; proof of Proposition 214.1). With perfect recall, for `h, h'`
in one information set of `i` and any action `a`, `πᵢ(h) = πᵢ(h')` and `πᵢ(h, a) = πᵢ(h', a)`. -/
theorem claim_11_4_i [DecidableEq N] (hPR : F.HasPerfectRecall) {i : N}
    (σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ) {h h' : List A} (hm : MovesAt F.base i h)
    (hh' : h' ∈ F.info h) (a : A) :
    F.mixedWeight hfin h0 u σ h = F.mixedWeight hfin h0 u σ h' ∧
      F.mixedWeight hfin h0 u σ (h ++ [a]) = F.mixedWeight hfin h0 u σ (h' ++ [a]) := by
  have hm' := F.info_movesAt i h hm h' hh'
  have hR := (F.toMWG_recallFor_iff hfin h0 u i).mpr (HasPerfectRecall.recallFor F hPR i)
  have he : (F.toMWG hfin h0 u).info h.reverse = (F.toMWG hfin h0 u).info h'.reverse := by
    rw [F.toMWG_info_eq_iff hfin h0 u hm.1 hm'.1, F.cell_of_movesAt hm, F.cell_of_movesAt hm',
      F.info_eq i h hm h' hh']
  have := (F.toMWG hfin h0 u).mixedWeight_eq_of_recall hR σ
    ((F.toMWG_isDecision_reverse hfin h0 u).mpr hm.1)
    ((F.toMWG_isDecision_reverse hfin h0 u).mpr hm'.1)
    (F.toMWG_player_info_of_movesAt hfin h0 u hm) he a
  simpa only [mixedWeight, reverse_append_singleton] using this

/-- The behavioral strategy of the proof of Proposition 214.1: `βᵢ(Iᵢ)(a) = πᵢ(h, a)/πᵢ(h)`
(MWG's `behaviorOfMixed`, uniform on `A(Iᵢ)` where `πᵢ(h) = 0`). -/
noncomputable def behavOfMixed [DecidableEq N] {i : N}
    (σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ) : F.InfoSet i → A → ℝ :=
  F.fromMWGBeh hfin h0 u ((F.toMWG hfin h0 u).behaviorOfMixed σ)

open Classical in
/-- **Claim** (O&R, §11.4, p. 215; proof of Proposition 214.1). With perfect recall,
`βᵢ(Iᵢ)(a) = πᵢ(h, a)/πᵢ(h)` for any `h ∈ Iᵢ` with `πᵢ(h) > 0` is well defined (it is
`behavOfMixed`, whatever `h ∈ Iᵢ` is used), `∑_{a ∈ A(h)} πᵢ(h, a)/πᵢ(h) = 1`, and how
`βᵢ(Iᵢ)` is defined when `πᵢ(h) = 0` is immaterial: then `πᵢ(h, a) = 0` for every `a`. The
result is a behavioral strategy. -/
theorem claim_11_4_j [DecidableEq N] (hPR : F.HasPerfectRecall) {i : N}
    {σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ} (hσ : MWG.NoncooperativeGames.IsMixedStrategy σ) :
    F.IsBehavioral i (F.behavOfMixed hfin h0 u σ) ∧
    (∀ h (hm : MovesAt F.base i h), F.mixedWeight hfin h0 u σ h ≠ 0 → ∀ a,
      F.behavAt (F.behavOfMixed hfin h0 u σ) hm a =
        F.mixedWeight hfin h0 u σ (h ++ [a]) / F.mixedWeight hfin h0 u σ h) ∧
    (∀ h, MovesAt F.base i h → F.mixedWeight hfin h0 u σ h ≠ 0 →
      ∑ a ∈ Finset.univ.filter (fun a => h ++ [a] ∈ F.base.form.H),
        F.mixedWeight hfin h0 u σ (h ++ [a]) / F.mixedWeight hfin h0 u σ h = 1) ∧
    (∀ h, MovesAt F.base i h → F.mixedWeight hfin h0 u σ h = 0 → ∀ a,
      F.mixedWeight hfin h0 u σ (h ++ [a]) = 0) := by
  have hR := (F.toMWG_recallFor_iff hfin h0 u i).mpr (HasPerfectRecall.recallFor F hPR i)
  refine ⟨F.isBehavioral_fromMWGBeh hfin h0 u
    ((F.toMWG hfin h0 u).isBehaviorStrategy_behaviorOfMixed hσ), fun h hm h0' a => ?_,
    fun h hm h0' => ?_, fun h _ h0' a => ?_⟩
  · have hown := F.toMWG_player_info_of_movesAt hfin h0 u hm
    set k := (F.toMWG hfin h0 u).info h.reverse with hk
    have hd := (F.toMWG_isDecision_reverse hfin h0 u).mpr hm.1
    obtain ⟨e1, e2⟩ := (F.toMWG hfin h0 u).mixedWeight_eq_of_recall hR σ hd
      ((F.toMWG hfin h0 u).rep_isDecision k) hown ((F.toMWG hfin h0 u).info_rep k).symm a
    have h0'' : (F.toMWG hfin h0 u).mixedWeight σ ((F.toMWG hfin h0 u).rep k) ≠ 0 := by
      rw [← e1]
      exact h0'
    unfold behavAt behavOfMixed fromMWGBeh
    rw [F.toMWGInfoSet_infoOf hfin h0 u hm, ← hk]
    unfold MWG.NoncooperativeGames.ExtensiveForm.behaviorOfMixed
    simp only [h0'', ↓reduceIte, mixedWeight, reverse_append_singleton]
    rw [e1, e2]
  · have hd := (F.toMWG_isDecision_reverse hfin h0 u).mpr hm.1
    have hs := (F.toMWG hfin h0 u).sum_mixedWeight_cons σ
      (F.toMWG_player_info_of_movesAt hfin h0 u hm)
    have hav : (F.toMWG hfin h0 u).avail ((F.toMWG hfin h0 u).info h.reverse) =
        Finset.univ.filter (fun a => h ++ [a] ∈ F.base.form.H) := by
      ext a
      rw [Finset.mem_filter, ← (F.toMWG hfin h0 u).avail_spec _ hd.1 hd.2 a,
        F.mem_toMWG_nodes hfin h0 u]
      simp
    rw [hav] at hs
    rw [← Finset.sum_div]
    simp only [mixedWeight, reverse_append_singleton]
    rw [hs]
    exact div_self h0'
  · have := (F.toMWG hfin h0 u).mixedWeight_cons_eq_zero (a := a) hσ.1 h0'
    simpa only [mixedWeight, reverse_append_singleton] using this

/-- **Claim** (O&R, §11.4, p. 215; proof of Proposition 214.1). With perfect recall, along any
history `z` the product of the factors `πᵢ(h', a)/πᵢ(h')` over the moves `(h', a)` of `i`
(`behavWeight` of `behavOfMixed σ`, built by `behavWeight_append_movesAt`) telescopes to
`πᵢ(z)`; hence `behavOfMixed σ` is outcome-equivalent to `σ`. -/
theorem claim_11_4_k [DecidableEq N] [Finite N] (hPR : F.HasPerfectRecall) {i : N}
    {σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ} (hσ : MWG.NoncooperativeGames.IsMixedStrategy σ) :
    (∀ z ∈ F.base.form.H,
      F.behavWeight hfin h0 u i (F.behavOfMixed hfin h0 u σ) z = F.mixedWeight hfin h0 u σ z) ∧
    F.OutcomeEquivalent hfin h0 u i σ (F.behavOfMixed hfin h0 u σ) := by
  have hR := (F.toMWG_recallFor_iff hfin h0 u i).mpr (HasPerfectRecall.recallFor F hPR i)
  have key : ∀ z ∈ F.base.form.H,
      F.behavWeight hfin h0 u i (F.behavOfMixed hfin h0 u σ) z = F.mixedWeight hfin h0 u σ z := by
    intro z hz
    rw [mixedWeight, (F.toMWG hfin h0 u).mixedWeight_eq_weight_behaviorOfMixed hR hσ z.reverse
      ((F.mem_toMWG_nodes hfin h0 u).mpr (by simpa using hz)), behavWeight]
    refine (F.toMWG hfin h0 u).weight_congr _ (fun k hk => ?_) _
    funext a
    exact F.toMWGBeh_fromMWGBeh hfin h0 u _ hk a
  exact ⟨key, F.outcomeEquivalent_of_weight hfin h0 u fun z hz => (key z hz.1).symm⟩

/-! ### Expected payoffs -/

/-- Player `i`'s expected payoff `∑_{z ∈ Z} O(σ)(z) uᵢ(z)` from a profile of mixed strategies. -/
noncomputable def mixedPayoff [DecidableEq N] [Fintype N]
    (σ : (j : N) → (F.toMWG hfin h0 u).PureStrategy j → ℝ) (i : N) : ℝ :=
  ∑ z ∈ F.termSet hfin, F.mixedOutcome hfin h0 u σ z * F.base.liftPayoff (u i) z

/-- Player `i`'s expected payoff `∑_{z ∈ Z} O(β)(z) uᵢ(z)` from a profile of behavioral
strategies. -/
noncomputable def behavPayoff (β : (j : N) → F.InfoSet j → A → ℝ) (i : N) : ℝ :=
  ∑ z ∈ F.termSet hfin, F.behavOutcome hfin h0 u β z * F.base.liftPayoff (u i) z

/-- The expected payoff of a mixed profile is MWG's mixed payoff in the induced normal form. -/
theorem mixedPayoff_eq_toNormalForm [DecidableEq N] [Fintype N]
    (σ : (j : N) → (F.toMWG hfin h0 u).PureStrategy j → ℝ) (i : N) :
    F.mixedPayoff hfin h0 u σ i = (F.toMWG hfin h0 u).toNormalForm.mixedPayoff σ i := by
  rw [MWG.NoncooperativeGames.ExtensiveForm.mixedPayoff_toNormalForm,
    ← F.sum_termSet_reverse hfin h0 u
      (fun x => (F.toMWG hfin h0 u).mixedOutcome σ x * (F.toMWG hfin h0 u).payoff i x)]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz' := (F.mem_termSet hfin).mp hz
  rw [F.toMWG_payoff_reverse hfin h0 u hz' i]
  simp [mixedOutcome, ChanceGameForm.liftPayoff, hz']

end ImperfectGameForm

end OR.ImperfectInformation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Mixed and behavioral strategies: the examples of §11.4 (O&R, pp. 213-216)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 11, §11.4.

* **Claim 11.4.a** (Figure 202.1, `claim_11_4_a`): player 1 has the two information sets `{∅}`
  and `{(L, A), (L, B)}` with actions `L, R` and `ℓ, r`, exactly one pure strategy for each pair
  of actions (four), and a behavioral strategy is a pair of distributions on `{L, R}` and
  `{ℓ, r}`.
* **Figure 214.1** (`fig214_1Form`, Basic.lean; actions `a = 0`, `b = 1`): the behavioral
  strategy `fig214_1Beh p` choosing `a` with probability `p` gives the outcomes `(a, a)`,
  `(a, b)`, `b` the probabilities `p²`, `p(1 - p)`, `1 - p`, while under every pure strategy, so
  under every mixed strategy, `(a, b)` has probability zero: no mixed strategy is
  outcome-equivalent to it when `0 < p < 1` (`claim_11_4_h`). With the payoffs `0, 1, 0` the
  behavioral payoff is `p²·0 + p(1-p)·1 + (1-p)·0 = p(1-p)` (`fig214_1_behavPayoff`; the book's
  p. 216 prints the weights `p`, `p(1-p)`, `(1-p)²`, which are not the outcome probabilities:
  `fig214_1_payoff_weights_printed_false`), and every mixed profile yields `0`
  (`fig214_1_mixedPayoff`).
* **Figure 215.1** (= the right game of Figure 203.1, `fig203_1RightForm`): the mixed strategy
  `½ LL + ½ RR` (`fig215Mixed`) has the outcome `(½, 0, 0, ½)`, which no behavioral strategy
  achieves (`claim_11_4_l`).
* **Exercise 216.1** (Figure 216.1, `fig216Form`): the behavioral strategy equivalent to
  `0.4 (B, r) + 0.1 (B, ℓ) + 0.5 (A, ℓ)` plays `A` and `B` with probability `1/2` each and `ℓ`
  with probability `1` (`exercise_216_1`), and it is the only one (`exercise_216_1_unique`, from
  the outcome against player 2's `M`).
-/

namespace OR.ImperfectInformation

open OR.StrategicGames OR.PerfectInformation Function

/-! ### Claim 11.4.a: Figure 202.1 -/

theorem fig202_1_mem_H {h : List (Fin 6)} : h ∈ fig202_1Form.base.form.H ↔ h ∈ fig202_1Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem fig202_1_hm0 : MovesAt fig202_1Form.base 0 [] :=
  fig202_1_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem fig202_1_hmLA : MovesAt fig202_1Form.base 0 [0, 2] :=
  fig202_1_movesAt_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

theorem fig202_1_nil_mem : ([] : List (Fin 6)) ∈ (fig202_1Form.infoOf fig202_1_hm0).1 := by
  change ([] : List (Fin 6)) ∈ fig202_1Info []
  decide

theorem fig202_1_nil_not_mem : ([] : List (Fin 6)) ∉ (fig202_1Form.infoOf fig202_1_hmLA).1 :=
  fun h => absurd (show ([] : List (Fin 6)) ∈ fig202_1Info [0, 2] from h) (by decide)

/-- Player 1's information sets in Figure 202.1: `{∅}` and `{(L, A), (L, B)}`. -/
theorem fig202_1_infoSet (S : fig202_1Form.InfoSet 0) :
    S = fig202_1Form.infoOf fig202_1_hm0 ∨ S = fig202_1Form.infoOf fig202_1_hmLA := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases fig202_1_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨-, h1⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Or.inl rfl
  · exact absurd h1 (by decide)
  · exact Or.inr rfl
  · exact Or.inr (Subtype.ext rfl)

theorem fig202_1_actionsAt0 (a : Fin 6) :
    a ∈ fig202_1Form.actionsAt (fig202_1Form.infoOf fig202_1_hm0).1 ↔ a = 0 ∨ a = 1 := by
  change a ∈ fig202_1Form.actionsAt (fig202_1Form.info []) ↔ _
  rw [fig202_1Form.actionsAt_info fig202_1_hm0, ExtensiveGameForm.mem_actionSet, fig202_1_mem_H]
  revert a
  decide

theorem fig202_1_actionsAt1 (a : Fin 6) :
    a ∈ fig202_1Form.actionsAt (fig202_1Form.infoOf fig202_1_hmLA).1 ↔ a = 4 ∨ a = 5 := by
  change a ∈ fig202_1Form.actionsAt (fig202_1Form.info [0, 2]) ↔ _
  rw [fig202_1Form.actionsAt_info fig202_1_hmLA, ExtensiveGameForm.mem_actionSet,
    fig202_1_mem_H]
  revert a
  decide

open Classical in
/-- Player 1's pure strategy taking `x ∈ {L, R}` at `{∅}` and `y ∈ {ℓ, r}` at
`{(L, A), (L, B)}`. -/
noncomputable def fig202_1Pure (x y : Fin 6) (hx : x = 0 ∨ x = 1) (hy : y = 4 ∨ y = 5) :
    fig202_1Form.PureStrategy 0 :=
  fun S => if h : [] ∈ S.1 then ⟨x, by
      rcases fig202_1_infoSet S with rfl | rfl
      · exact (fig202_1_actionsAt0 x).mpr hx
      · exact absurd h fig202_1_nil_not_mem⟩
    else ⟨y, by
      rcases fig202_1_infoSet S with rfl | rfl
      · exact absurd fig202_1_nil_mem h
      · exact (fig202_1_actionsAt1 y).mpr hy⟩

/-- **Claim** (O&R, §11.4, p. 213). In the game of Figure 202.1 player 1 has two information sets,
`{∅}` and `{(L, A), (L, B)}`, at each of which she has two actions (`L, R` and `ℓ, r`); thus she
has four pure strategies, one for each pair `(L or R, ℓ or r)`; a behavioral strategy of player 1
is a pair of probability distributions, on `{L, R}` and on `{ℓ, r}` (a mixed strategy is a
distribution over the four pure strategies, `definition_212_1_mixed`). -/
theorem claim_11_4_a :
    (∀ S : fig202_1Form.InfoSet 0,
      S = fig202_1Form.infoOf fig202_1_hm0 ∨ S = fig202_1Form.infoOf fig202_1_hmLA) ∧
    fig202_1Form.infoOf fig202_1_hm0 ≠ fig202_1Form.infoOf fig202_1_hmLA ∧
    (∀ a, a ∈ fig202_1Form.actionsAt (fig202_1Form.infoOf fig202_1_hm0).1 ↔ a = 0 ∨ a = 1) ∧
    (∀ a, a ∈ fig202_1Form.actionsAt (fig202_1Form.infoOf fig202_1_hmLA).1 ↔ a = 4 ∨ a = 5) ∧
    (∀ x y, (x = 0 ∨ x = 1) → (y = 4 ∨ y = 5) → ∃! s : fig202_1Form.PureStrategy 0,
      (s (fig202_1Form.infoOf fig202_1_hm0)).1 = x ∧
        (s (fig202_1Form.infoOf fig202_1_hmLA)).1 = y) ∧
    (∀ s : fig202_1Form.PureStrategy 0,
      ((s (fig202_1Form.infoOf fig202_1_hm0)).1 = 0 ∨ (s (fig202_1Form.infoOf fig202_1_hm0)).1 = 1)
      ∧ ((s (fig202_1Form.infoOf fig202_1_hmLA)).1 = 4 ∨
        (s (fig202_1Form.infoOf fig202_1_hmLA)).1 = 5)) ∧
    (∀ β, fig202_1Form.IsBehavioral 0 β ↔
      ((∀ a, 0 ≤ β (fig202_1Form.infoOf fig202_1_hm0) a) ∧
        (∀ a, a ≠ 0 → a ≠ 1 → β (fig202_1Form.infoOf fig202_1_hm0) a = 0) ∧
        β (fig202_1Form.infoOf fig202_1_hm0) 0 + β (fig202_1Form.infoOf fig202_1_hm0) 1 = 1) ∧
      ((∀ a, 0 ≤ β (fig202_1Form.infoOf fig202_1_hmLA) a) ∧
        (∀ a, a ≠ 4 → a ≠ 5 → β (fig202_1Form.infoOf fig202_1_hmLA) a = 0) ∧
        β (fig202_1Form.infoOf fig202_1_hmLA) 4 + β (fig202_1Form.infoOf fig202_1_hmLA) 5 = 1))
    := by
  have b0 := fig202_1_nil_mem
  have b1 := fig202_1_nil_not_mem
  refine ⟨fig202_1_infoSet, fun e => b1 (e ▸ b0), fig202_1_actionsAt0, fig202_1_actionsAt1,
    fun x y hx hy => ⟨fig202_1Pure x y hx hy, ⟨?_, ?_⟩, fun s ⟨h1, h2⟩ => ?_⟩,
    fun s => ⟨(fig202_1_actionsAt0 _).mp (s _).2, (fig202_1_actionsAt1 _).mp (s _).2⟩,
    fun β => ⟨fun hβ => ?_, fun ⟨⟨n0, z0, s0⟩, ⟨n1, z1, s1⟩⟩ S => ?_⟩⟩
  · simp [fig202_1Pure, b0]
  · simp [fig202_1Pure, b1]
  · funext S
    apply Subtype.ext
    rcases fig202_1_infoSet S with rfl | rfl
    · simp [fig202_1Pure, b0, h1]
    · simp [fig202_1Pure, b1, h2]
  · obtain ⟨n0, z0, s0⟩ := hβ (fig202_1Form.infoOf fig202_1_hm0)
    obtain ⟨n1, z1, s1⟩ := hβ (fig202_1Form.infoOf fig202_1_hmLA)
    have z0' : ∀ a, a ≠ 0 → a ≠ 1 → β (fig202_1Form.infoOf fig202_1_hm0) a = 0 :=
      fun a h0 h1 => z0 a fun h => by rcases (fig202_1_actionsAt0 a).mp h with h | h <;> simp_all
    have z1' : ∀ a, a ≠ 4 → a ≠ 5 → β (fig202_1Form.infoOf fig202_1_hmLA) a = 0 :=
      fun a h4 h5 => z1 a fun h => by rcases (fig202_1_actionsAt1 a).mp h with h | h <;> simp_all
    rw [Fin.sum_univ_six, z0' 2 (by decide) (by decide), z0' 3 (by decide) (by decide),
      z0' 4 (by decide) (by decide), z0' 5 (by decide) (by decide)] at s0
    rw [Fin.sum_univ_six, z1' 0 (by decide) (by decide), z1' 1 (by decide) (by decide),
      z1' 2 (by decide) (by decide), z1' 3 (by decide) (by decide)] at s1
    refine ⟨⟨n0, z0', ?_⟩, ⟨n1, z1', ?_⟩⟩
    · simpa using s0
    · simpa using s1
  · rcases fig202_1_infoSet S with rfl | rfl
    · refine ⟨n0, fun a ha => ?_, ?_⟩
      · rw [fig202_1_actionsAt0] at ha
        exact z0 a (fun h => ha (Or.inl h)) (fun h => ha (Or.inr h))
      · rw [Fin.sum_univ_six, z0 2 (by decide) (by decide), z0 3 (by decide) (by decide),
          z0 4 (by decide) (by decide), z0 5 (by decide) (by decide)]
        simpa using s0
    · refine ⟨n1, fun a ha => ?_, ?_⟩
      · rw [fig202_1_actionsAt1] at ha
        exact z1 a (fun h => ha (Or.inl h)) (fun h => ha (Or.inr h))
      · rw [Fin.sum_univ_six, z1 0 (by decide) (by decide), z1 1 (by decide) (by decide),
          z1 2 (by decide) (by decide), z1 3 (by decide) (by decide)]
        simpa using s1

/-! ### Figure 214.1 -/

theorem fig214_1_h0 : fig214_1Form.base.form.IsNonterminal [] :=
  (fig214_1_movesAt_iff.mpr (Or.inl rfl)).1

theorem fig214_1_mem_H {h : List (Fin 2)} : h ∈ fig214_1Form.base.form.H ↔ h ∈ fig214_1Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem fig214_1_terminal_iff {z : List (Fin 2)} :
    fig214_1Form.base.form.IsFiniteTerminal z ↔ z = [0, 0] ∨ z = [0, 1] ∨ z = [1] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [fig214_1_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ fig214_1Hist, (∀ a : Fin 2, z ++ [a] ∉ fig214_1Hist) →
        z = [0, 0] ∨ z = [0, 1] ∨ z = [1] := by decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl) <;> decide

theorem fig214_1_termSet : fig214_1Form.termSet fig214_1_H_finite = {[0, 0], [0, 1], [1]} := by
  ext z
  rw [ImperfectGameForm.mem_termSet, fig214_1_terminal_iff]
  simp

/-- Both actions are available at the single information set of Figure 214.1. -/
theorem fig214_1_actionsAt (S : fig214_1Form.InfoSet ()) (a : Fin 2) :
    a ∈ fig214_1Form.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  intro h' hh'
  rw [mem_info_ofLists] at hh'
  rw [fig214_1_mem_H]
  rcases fig214_1_movesAt_iff.mp hm with rfl | rfl
  · revert hh' h' a
    decide
  · revert hh' h' a
    decide

theorem fig214_1_hm0 : MovesAt fig214_1Form.base () [] := fig214_1_movesAt_iff.mpr (Or.inl rfl)

theorem fig214_1_hm1 : MovesAt fig214_1Form.base () [0] := fig214_1_movesAt_iff.mpr (Or.inr rfl)

/-- The root and `(a)` have the same information set. -/
theorem fig214_1_infoOf : fig214_1Form.infoOf fig214_1_hm1 = fig214_1Form.infoOf fig214_1_hm0 :=
  Subtype.ext rfl

/-- The behavioral strategy of Figure 214.1 choosing `a` with probability `p`. -/
def fig214_1Beh (p : ℝ) : fig214_1Form.InfoSet () → Fin 2 → ℝ :=
  fun _ a => if a = 0 then p else 1 - p

theorem fig214_1Beh_isBehavioral {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    fig214_1Form.IsBehavioral () (fig214_1Beh p) := by
  intro S
  refine ⟨fun a => ?_, fun a ha => absurd (fig214_1_actionsAt S a) ha, ?_⟩
  · unfold fig214_1Beh
    split_ifs <;> linarith
  · simp [fig214_1Beh, Fin.sum_univ_two]

variable (u : Unit → fig214_1Form.base.form.Terminal → ℝ)

/-- The behavioral outcome in Figure 214.1 of any behavioral strategy `β`: `(a, a)`, `(a, b)` and
`b` have probabilities `β(a)²`, `β(a)β(b)` and `β(b)`. -/
theorem fig214_1_behavOutcome (β : fig214_1Form.InfoSet () → Fin 2 → ℝ) :
    fig214_1Form.behavOutcome fig214_1_H_finite fig214_1_h0 u (fun _ => β) [0, 0] =
        β (fig214_1Form.infoOf fig214_1_hm0) 0 * β (fig214_1Form.infoOf fig214_1_hm0) 0 ∧
    fig214_1Form.behavOutcome fig214_1_H_finite fig214_1_h0 u (fun _ => β) [0, 1] =
        β (fig214_1Form.infoOf fig214_1_hm0) 0 * β (fig214_1Form.infoOf fig214_1_hm0) 1 ∧
    fig214_1Form.behavOutcome fig214_1_H_finite fig214_1_h0 u (fun _ => β) [1] =
        β (fig214_1Form.infoOf fig214_1_hm0) 1 := by
  have e0 := fig214_1Form.behavOutcome_append_movesAt fig214_1_H_finite fig214_1_h0 u
    (fun _ => β) fig214_1_hm0 0
  have e1 := fig214_1Form.behavOutcome_append_movesAt fig214_1_H_finite fig214_1_h0 u
    (fun _ => β) fig214_1_hm0 1
  have e00 := fig214_1Form.behavOutcome_append_movesAt fig214_1_H_finite fig214_1_h0 u
    (fun _ => β) fig214_1_hm1 0
  have e01 := fig214_1Form.behavOutcome_append_movesAt fig214_1_H_finite fig214_1_h0 u
    (fun _ => β) fig214_1_hm1 1
  simp only [List.nil_append, List.cons_append, ImperfectGameForm.behavOutcome_nil, one_mul,
    ImperfectGameForm.behavAt, fig214_1_infoOf] at e0 e1 e00 e01
  refine ⟨?_, ?_, e1⟩
  · rw [e00, e0]
  · rw [e01, e0]

/-- Under every pure strategy profile of Figure 214.1 the outcome `(a, b)` has probability zero
(a pure strategy takes the same action at the root and at `(a)`). -/
theorem fig214_1_outcomeProb_ab (s : Profile fig214_1Form.PureStrategy) :
    fig214_1Form.outcomeProb s [0, 1] = 0 := by
  rw [← fig214_1Form.behavOutcome_pureBehav fig214_1_H_finite fig214_1_h0 (fun _ _ => 0) s
    (fig214_1_terminal_iff.mpr (Or.inr (Or.inl rfl)))]
  have hβ : (fun j => fig214_1Form.pureBehav (s j)) = fun _ => fig214_1Form.pureBehav (s ()) := by
    funext j
    rfl
  rw [hβ, (fig214_1_behavOutcome (fun _ _ => 0) _).2.1]
  unfold ImperfectGameForm.pureBehav
  split_ifs with h1 h2 <;> simp_all

/-- A pure strategy of Figure 214.1: always `a`. -/
def fig214_1PureA : fig214_1Form.PureStrategy () := fun S => ⟨0, fig214_1_actionsAt S 0⟩

/-- **Claim** (O&R, §11.4, p. 214). In the game of Figure 214.1 (an information set contains `h`
and `(h, a)`), the behavioral strategy assigning probability `p ∈ (0, 1)` to `a` generates the
outcomes `(a, a)`, `(a, b)` and `b` with probabilities `p²`, `p(1 - p)` and `1 - p`, a
distribution that cannot be duplicated by any mixed strategy: under every mixed strategy
(indeed every weighting of the pure strategies) `(a, b)` has probability `0`, so no mixed
strategy is outcome-equivalent to it. -/
theorem claim_11_4_h {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    fig214_1Form.IsBehavioral () (fig214_1Beh p) ∧
    fig214_1Form.behavOutcome fig214_1_H_finite fig214_1_h0 u (fun _ => fig214_1Beh p) [0, 0] =
      p ^ 2 ∧
    fig214_1Form.behavOutcome fig214_1_H_finite fig214_1_h0 u (fun _ => fig214_1Beh p) [0, 1] =
      p * (1 - p) ∧
    fig214_1Form.behavOutcome fig214_1_H_finite fig214_1_h0 u (fun _ => fig214_1Beh p) [1] =
      1 - p ∧
    (∀ σ s, fig214_1Form.mixedAgainst fig214_1_H_finite fig214_1_h0 u () σ s [0, 1] = 0) ∧
    ∀ σ, ¬ fig214_1Form.OutcomeEquivalent fig214_1_H_finite fig214_1_h0 u () σ (fig214_1Beh p) := by
  obtain ⟨e00, e01, e1⟩ := fig214_1_behavOutcome u (fig214_1Beh p)
  simp only [fig214_1Beh, ↓reduceIte, one_ne_zero] at e00 e01 e1
  have hab : ∀ σ s, fig214_1Form.mixedAgainst fig214_1_H_finite fig214_1_h0 u () σ s [0, 1] = 0 :=
    fun σ s => Finset.sum_eq_zero fun t _ => by rw [fig214_1_outcomeProb_ab, mul_zero]
  refine ⟨fig214_1Beh_isBehavioral hp0.le hp1.le, by rw [e00]; ring, e01, e1, hab,
    fun σ he => ?_⟩
  have h := he (fun _ => fig214_1PureA) [0, 1] (fig214_1_terminal_iff.mpr (Or.inr (Or.inl rfl)))
  have hu : update (fun j => fig214_1Form.pureBehav ((fun _ => fig214_1PureA) j)) ()
      (fig214_1Beh p) = fun _ => fig214_1Beh p := by
    funext j
    cases j
    exact update_self _ _ _
  rw [hu, e01] at h
  have := hab σ (fun _ => fig214_1PureA)
  unfold ImperfectGameForm.mixedAgainst at this
  rw [this] at h
  have : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  linarith

open Classical in
/-- The payoffs of Figure 214.1: `1` after `(a, b)`, `0` after `(a, a)` and `b`. -/
noncomputable def fig214_1Pay : Unit → fig214_1Form.base.form.Terminal → ℝ :=
  fun _ z => if z.1 = Sum.inl [0, 1] then 1 else 0

theorem fig214_1_liftPayoff :
    fig214_1Form.base.liftPayoff (fig214_1Pay ()) [0, 0] = 0 ∧
    fig214_1Form.base.liftPayoff (fig214_1Pay ()) [0, 1] = 1 ∧
    fig214_1Form.base.liftPayoff (fig214_1Pay ()) [1] = 0 := by
  have h1 := fig214_1_terminal_iff.mpr (Or.inl rfl)
  have h2 := fig214_1_terminal_iff.mpr (Or.inr (Or.inl rfl))
  have h3 := fig214_1_terminal_iff.mpr (Or.inr (Or.inr rfl))
  refine ⟨?_, ?_, ?_⟩ <;> simp [ChanceGameForm.liftPayoff, fig214_1Pay, h1, h2, h3]

/-- **Figure 214.1, the payoff of a behavioral strategy** (O&R, p. 216, corrected). With the
payoffs `0`, `1`, `0` of `(a, a)`, `(a, b)`, `b`, the behavioral strategy assigning probability
`p` to `a` yields `p² · 0 + p(1 - p) · 1 + (1 - p) · 0 = p(1 - p)`. -/
theorem fig214_1_behavPayoff (p : ℝ) :
    fig214_1Form.behavPayoff fig214_1_H_finite fig214_1_h0 fig214_1Pay
        (fun _ => fig214_1Beh p) () = p ^ 2 * 0 + p * (1 - p) * 1 + (1 - p) * 0 ∧
    fig214_1Form.behavPayoff fig214_1_H_finite fig214_1_h0 fig214_1Pay
        (fun _ => fig214_1Beh p) () = p * (1 - p) := by
  obtain ⟨e00, e01, e1⟩ := fig214_1_behavOutcome fig214_1Pay (fig214_1Beh p)
  simp only [fig214_1Beh, ↓reduceIte, one_ne_zero] at e00 e01 e1
  obtain ⟨l00, l01, l1⟩ := fig214_1_liftPayoff
  have key : fig214_1Form.behavPayoff fig214_1_H_finite fig214_1_h0 fig214_1Pay
      (fun _ => fig214_1Beh p) () = p ^ 2 * 0 + p * (1 - p) * 1 + (1 - p) * 0 := by
    unfold ImperfectGameForm.behavPayoff
    rw [fig214_1_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, e00, e01, e1, l00, l01, l1]
    ring
  exact ⟨key, by rw [key]; ring⟩

/-- **Figure 214.1, the printed payoff formula** (O&R, p. 216): the book writes the payoff of the
behavioral strategy as `p · 0 + p · (1 - p) · 1 + (1 - p)² · 0`, but `p` and `(1 - p)²` are not
the probabilities of `(a, a)` and `b` (they are `p²` and `1 - p`, p. 214) when `0 < p < 1`. The
value `p(1 - p)` is unaffected (`fig214_1_behavPayoff`). -/
theorem fig214_1_payoff_weights_printed_false {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    fig214_1Form.behavOutcome fig214_1_H_finite fig214_1_h0 fig214_1Pay
        (fun _ => fig214_1Beh p) [0, 0] ≠ p ∧
    fig214_1Form.behavOutcome fig214_1_H_finite fig214_1_h0 fig214_1Pay
        (fun _ => fig214_1Beh p) [1] ≠ (1 - p) ^ 2 := by
  obtain ⟨e00, -, e1⟩ := fig214_1_behavOutcome fig214_1Pay (fig214_1Beh p)
  simp only [fig214_1Beh, ↓reduceIte, one_ne_zero] at e00 e1
  have hpos : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [e00] at h
    nlinarith
  · rw [e1] at h
    nlinarith

/-- In Figure 214.1 every profile of mixed strategies yields the payoff `0` (`(a, b)` has
probability zero under every pure strategy). -/
theorem fig214_1_mixedPayoff
    (σ : (j : Unit) →
      (fig214_1Form.toMWG fig214_1_H_finite fig214_1_h0 fig214_1Pay).PureStrategy j → ℝ) :
    fig214_1Form.mixedPayoff fig214_1_H_finite fig214_1_h0 fig214_1Pay σ () = 0 := by
  obtain ⟨l00, -, l1⟩ := fig214_1_liftPayoff
  have h01 : fig214_1Form.mixedOutcome fig214_1_H_finite fig214_1_h0 fig214_1Pay σ [0, 1] = 0 := by
    rw [(fig214_1Form.claim_11_4_c fig214_1_H_finite fig214_1_h0 fig214_1Pay σ).1 [0, 1]
      (fig214_1_terminal_iff.mpr (Or.inr (Or.inl rfl)))]
    exact Finset.sum_eq_zero fun t _ => by rw [fig214_1_outcomeProb_ab, mul_zero]
  unfold ImperfectGameForm.mixedPayoff
  rw [fig214_1_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, l00, l1, h01]
  ring

/-! ### Figure 215.1 (= the right game of Figure 203.1) -/

theorem fig215_mem_H {h : List (Fin 2)} :
    h ∈ fig203_1RightForm.base.form.H ↔ h ∈ fig203_1RightHist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem fig215_finite : fig203_1RightForm.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite fig203_1RightHist (by decide) (by decide) _)

theorem fig215_hm0 : MovesAt fig203_1RightForm.base () [] :=
  fig203_1Right_movesAt_iff.mpr (Or.inl rfl)

theorem fig215_hm1 : MovesAt fig203_1RightForm.base () [0] :=
  fig203_1Right_movesAt_iff.mpr (Or.inr (Or.inl rfl))

theorem fig215_hm2 : MovesAt fig203_1RightForm.base () [1] :=
  fig203_1Right_movesAt_iff.mpr (Or.inr (Or.inr rfl))

theorem fig215_h0 : fig203_1RightForm.base.form.IsNonterminal [] := fig215_hm0.1

theorem fig215_infoOf :
    fig203_1RightForm.infoOf fig215_hm2 = fig203_1RightForm.infoOf fig215_hm1 :=
  Subtype.ext rfl

theorem fig215_terminal_iff {z : List (Fin 2)} :
    fig203_1RightForm.base.form.IsFiniteTerminal z ↔
      z = [0, 0] ∨ z = [0, 1] ∨ z = [1, 0] ∨ z = [1, 1] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [fig215_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ fig203_1RightHist, (∀ a : Fin 2, z ++ [a] ∉ fig203_1RightHist) →
        z = [0, 0] ∨ z = [0, 1] ∨ z = [1, 0] ∨ z = [1, 1] := by decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- Both actions are available at both information sets of Figure 215.1. -/
theorem fig215_actionsAt (S : fig203_1RightForm.InfoSet ()) (a : Fin 2) :
    a ∈ fig203_1RightForm.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  intro h' hh'
  rw [mem_info_ofLists] at hh'
  rw [fig215_mem_H]
  rcases fig203_1Right_movesAt_iff.mp hm with rfl | rfl | rfl <;>
  · revert hh' h' a
    decide

variable (u' : Unit → fig203_1RightForm.base.form.Terminal → ℝ)

/-- The outcome in Figure 215.1 of the behavioral strategy `β`: the history `(x, y)` has
probability `β(∅)(x) · β({L, R})(y)`. -/
theorem fig215_behavOutcome (β : fig203_1RightForm.InfoSet () → Fin 2 → ℝ) (x y : Fin 2) :
    fig203_1RightForm.behavOutcome fig215_finite fig215_h0 u' (fun _ => β) [x, y] =
      β (fig203_1RightForm.infoOf fig215_hm0) x * β (fig203_1RightForm.infoOf fig215_hm1) y := by
  have ex := fig203_1RightForm.behavOutcome_append_movesAt fig215_finite fig215_h0 u'
    (fun _ => β) fig215_hm0 x
  simp only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
    ImperfectGameForm.behavAt] at ex
  fin_cases x
  · have e := fig203_1RightForm.behavOutcome_append_movesAt fig215_finite fig215_h0 u'
      (fun _ => β) fig215_hm1 y
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    simp only [Fin.zero_eta, Fin.isValue] at ex ⊢
    rw [e, ex]
  · have e := fig203_1RightForm.behavOutcome_append_movesAt fig215_finite fig215_h0 u'
      (fun _ => β) fig215_hm2 y
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt, fig215_infoOf] at e
    simp only [Fin.mk_one, Fin.isValue] at ex ⊢
    rw [e, ex]

/-- The pure strategy of Figure 215.1 taking the action `c` at both information sets (`LL` for
`c = 0`, `RR` for `c = 1`). -/
def fig215Const (c : Fin 2) : fig203_1RightForm.PureStrategy () :=
  fun S => ⟨c, fig215_actionsAt S c⟩

/-- The outcome of the pure strategy `cc`: the history `(c, c)` with probability one. -/
theorem fig215_outcomeProb_const (c x y : Fin 2) :
    fig203_1RightForm.outcomeProb (fun _ => fig215Const c) [x, y] =
      (if c = x then 1 else 0) * (if c = y then 1 else 0) := by
  rw [← fig203_1RightForm.behavOutcome_pureBehav fig215_finite fig215_h0 (fun _ _ => 0) _
    (fig215_terminal_iff.mpr (by fin_cases x <;> fin_cases y <;> simp))]
  exact fig215_behavOutcome (fun _ _ => 0) _ x y

/-- The mixed strategy of Figure 215.1 choosing `LL` and `RR` with probability `1/2` each. -/
noncomputable def fig215Mixed :
    (fig203_1RightForm.toMWG fig215_finite fig215_h0 u').PureStrategy () → ℝ :=
  fun t => 1 / 2 * MWG.NoncooperativeGames.pureMixed
      (fig203_1RightForm.toMWGStrategy fig215_finite fig215_h0 u' () (fig215Const 0)) t +
    1 / 2 * MWG.NoncooperativeGames.pureMixed
      (fig203_1RightForm.toMWGStrategy fig215_finite fig215_h0 u' () (fig215Const 1)) t

theorem fig215Mixed_isMixed : MWG.NoncooperativeGames.IsMixedStrategy (fig215Mixed u') := by
  have h0 := MWG.NoncooperativeGames.isMixedStrategy_pureMixed
    (fig203_1RightForm.toMWGStrategy fig215_finite fig215_h0 u' () (fig215Const 0))
  have h1 := MWG.NoncooperativeGames.isMixedStrategy_pureMixed
    (fig203_1RightForm.toMWGStrategy fig215_finite fig215_h0 u' () (fig215Const 1))
  refine ⟨fun t => ?_, ?_⟩
  · have := h0.1 t
    have := h1.1 t
    unfold fig215Mixed
    positivity
  · unfold fig215Mixed
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0.2, h1.2]
    norm_num

/-- The outcome of `½ LL + ½ RR` (against the empty collection of other players' strategies). -/
theorem fig215_mixedAgainst (s : Profile fig203_1RightForm.PureStrategy) (x y : Fin 2) :
    fig203_1RightForm.mixedAgainst fig215_finite fig215_h0 u' () (fig215Mixed u') s [x, y] =
      1 / 2 * ((if 0 = x then 1 else 0) * (if 0 = y then 1 else 0)) +
        1 / 2 * ((if 1 = x then 1 else 0) * (if 1 = y then 1 else 0)) := by
  have hupd : ∀ c : fig203_1RightForm.PureStrategy (), update s () c = fun _ => c :=
    fun c => funext fun j => by cases j; exact update_self _ _ _
  unfold ImperfectGameForm.mixedAgainst fig215Mixed MWG.NoncooperativeGames.pureMixed
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply, hupd,
    fig215_outcomeProb_const]

/-- **Claim** (O&R, §11.4, pp. 215-216). In the game of Figure 215.1 (imperfect recall) the
mixed strategy choosing `LL` and `RR` with probability `1/2` each has the outcome
`(1/2, 0, 0, 1/2)` over `(LL, LR, RL, RR)`. Under a behavioral strategy `((p, 1-p), (q, 1-q))`
the probabilities are `pq`, `p(1-q)`, `(1-p)q`, `(1-p)(1-q)`; `LR` has probability zero only if
`p = 0` or `q = 1`, and then `LL` or `RR` has probability zero. So no behavioral strategy is
outcome-equivalent to the mixed strategy. -/
theorem claim_11_4_l :
    MWG.NoncooperativeGames.IsMixedStrategy (fig215Mixed u') ∧
    (∀ s, fig203_1RightForm.mixedAgainst fig215_finite fig215_h0 u' () (fig215Mixed u') s [0, 0] =
        1 / 2 ∧
      fig203_1RightForm.mixedAgainst fig215_finite fig215_h0 u' () (fig215Mixed u') s [0, 1] = 0 ∧
      fig203_1RightForm.mixedAgainst fig215_finite fig215_h0 u' () (fig215Mixed u') s [1, 0] = 0 ∧
      fig203_1RightForm.mixedAgainst fig215_finite fig215_h0 u' () (fig215Mixed u') s [1, 1] =
        1 / 2) ∧
    (∀ (β : fig203_1RightForm.InfoSet () → Fin 2 → ℝ) x y,
      fig203_1RightForm.behavOutcome fig215_finite fig215_h0 u' (fun _ => β) [x, y] =
      β (fig203_1RightForm.infoOf fig215_hm0) x * β (fig203_1RightForm.infoOf fig215_hm1) y) ∧
    (∀ β, fig203_1RightForm.IsBehavioral () β →
      fig203_1RightForm.behavOutcome fig215_finite fig215_h0 u' (fun _ => β) [0, 1] = 0 →
        fig203_1RightForm.behavOutcome fig215_finite fig215_h0 u' (fun _ => β) [0, 0] = 0 ∨
          fig203_1RightForm.behavOutcome fig215_finite fig215_h0 u' (fun _ => β) [1, 1] = 0) ∧
    ∀ β, fig203_1RightForm.IsBehavioral () β →
      ¬ fig203_1RightForm.OutcomeEquivalent fig215_finite fig215_h0 u' () (fig215Mixed u') β := by
  have hLR : ∀ β, fig203_1RightForm.IsBehavioral () β →
      fig203_1RightForm.behavOutcome fig215_finite fig215_h0 u' (fun _ => β) [0, 1] = 0 →
        fig203_1RightForm.behavOutcome fig215_finite fig215_h0 u' (fun _ => β) [0, 0] = 0 ∨
          fig203_1RightForm.behavOutcome fig215_finite fig215_h0 u' (fun _ => β) [1, 1] = 0 := by
    intro β _ h01
    rw [fig215_behavOutcome] at h01
    rw [fig215_behavOutcome, fig215_behavOutcome]
    rcases mul_eq_zero.mp h01 with h | h
    · left
      rw [h, zero_mul]
    · right
      rw [h, mul_zero]
  have hmix := fun s => fig215_mixedAgainst u' s
  refine ⟨fig215Mixed_isMixed u', fun s => ?_, fig215_behavOutcome u', hLR, fun β hβ he => ?_⟩
  · simp only [hmix]
    norm_num
  · let s0 : Profile fig203_1RightForm.PureStrategy := fun _ => fig215Const 0
    have hu : update (fun j => fig203_1RightForm.pureBehav (s0 j)) () β = fun _ => β :=
      funext fun j => by cases j; exact update_self _ _ _
    have e : ∀ x y : Fin 2,
        fig203_1RightForm.mixedAgainst fig215_finite fig215_h0 u' () (fig215Mixed u') s0 [x, y] =
          fig203_1RightForm.behavOutcome fig215_finite fig215_h0 u' (fun _ => β) [x, y] := by
      intro x y
      rw [← hu]
      exact he s0 [x, y] (fig215_terminal_iff.mpr (by fin_cases x <;> fin_cases y <;> simp))
    have e00 := e 0 0
    have e01 := e 0 1
    have e11 := e 1 1
    simp only [hmix] at e00 e01 e11
    norm_num at e00 e01 e11
    rcases hLR β hβ e01.symm with h | h
    · rw [h] at e00
      norm_num at e00
    · rw [h] at e11
      norm_num at e11

/-! ### Exercise 216.1 -/

/-- The histories of Figure 216.1 (`A = 0`, `B = 1`, `L = 2`, `M = 3`, `R = 4`, `ℓ = 5`,
`r = 6`): player 1 chooses `A` or `B` (`B` ends the game); after `A` player 2 chooses `L` (end),
`M` or `R`; after `(A, M)` and `(A, R)` player 1 chooses `ℓ` or `r`. -/
def fig216Hist : List (List (Fin 7)) :=
  [[], [0], [1], [0, 2], [0, 3], [0, 4], [0, 3, 5], [0, 3, 6], [0, 4, 5], [0, 4, 6]]

/-- The player function of Figure 216.1: player 2 (`1`) moves after `A`, player 1 (`0`)
elsewhere. -/
def fig216Player : List (Fin 7) → Fin 2
  | [0] => 1
  | _ => 0

/-- The histories and player function of Figure 216.1 (no chance moves). -/
noncomputable abbrev fig216Base : ChanceGameForm (Fin 2) (Fin 7) :=
  ofListNoChance fig216Hist (by decide) (by decide) fig216Player

/-- The information sets of Figure 216.1: `{∅}`, `{A}` and `{(A, M), (A, R)}`. -/
def fig216Info : List (Fin 7) → List (List (Fin 7))
  | [] => [[]]
  | [0] => [[0]]
  | [0, 3] => [[0, 3], [0, 4]]
  | [0, 4] => [[0, 3], [0, 4]]
  | _ => []

/-- **Figure 216.1** (O&R, p. 216): the extensive game form of Exercise 216.1. -/
noncomputable abbrev fig216Form : ImperfectGameForm (Fin 2) (Fin 7) :=
  ofLists fig216Base fig216Hist (fun h => some (fig216Player h)) (fun _ => Iff.rfl)
    (fun _ => rfl) fig216Info (by decide)

theorem fig216_mem_H {h : List (Fin 7)} : h ∈ fig216Form.base.form.H ↔ h ∈ fig216Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem fig216_finite : fig216Form.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite fig216Hist (by decide) (by decide) _)

theorem fig216_movesAt_iff {i : Fin 2} {h : List (Fin 7)} :
    MovesAt fig216Form.base i h ↔
      (h = [] ∧ i = 0) ∨ (h = [0] ∧ i = 1) ∨ (h = [0, 3] ∧ i = 0) ∨ (h = [0, 4] ∧ i = 0) := by
  rw [movesAt_iff_list (L := fig216Hist) (P := fun h => some (fig216Player h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

theorem fig216_hm0 : MovesAt fig216Form.base 0 [] := fig216_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem fig216_hmA : MovesAt fig216Form.base 1 [0] :=
  fig216_movesAt_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem fig216_hmM : MovesAt fig216Form.base 0 [0, 3] :=
  fig216_movesAt_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

theorem fig216_hmR : MovesAt fig216Form.base 0 [0, 4] :=
  fig216_movesAt_iff.mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))

theorem fig216_h0 : fig216Form.base.form.IsNonterminal [] := fig216_hm0.1

theorem fig216_infoOf : fig216Form.infoOf fig216_hmR = fig216Form.infoOf fig216_hmM :=
  Subtype.ext rfl

theorem fig216_terminal_iff {z : List (Fin 7)} :
    fig216Form.base.form.IsFiniteTerminal z ↔
      z = [1] ∨ z = [0, 2] ∨ z = [0, 3, 5] ∨ z = [0, 3, 6] ∨ z = [0, 4, 5] ∨ z = [0, 4, 6] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [fig216_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ fig216Hist, (∀ a : Fin 7, z ++ [a] ∉ fig216Hist) →
        z = [1] ∨ z = [0, 2] ∨ z = [0, 3, 5] ∨ z = [0, 3, 6] ∨ z = [0, 4, 5] ∨
          z = [0, 4, 6] := by decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

theorem fig216_nil_mem : ([] : List (Fin 7)) ∈ (fig216Form.infoOf fig216_hm0).1 := by
  change ([] : List (Fin 7)) ∈ fig216Info []
  decide

theorem fig216_nil_not_mem : ([] : List (Fin 7)) ∉ (fig216Form.infoOf fig216_hmM).1 :=
  fun h => absurd (show ([] : List (Fin 7)) ∈ fig216Info [0, 3] from h) (by decide)

/-- Player 1's information sets: `{∅}` (where `A(∅) = {A, B}`) and `{(A, M), (A, R)}` (where the
actions are `ℓ` and `r`); the first contains `∅`, the second does not. -/
theorem fig216_infoSet (S : fig216Form.InfoSet 0) :
    S = fig216Form.infoOf fig216_hm0 ∨ S = fig216Form.infoOf fig216_hmM := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases fig216_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨-, h1⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Or.inl rfl
  · exact absurd h1 (by decide)
  · exact Or.inr rfl
  · exact Or.inr (Subtype.ext rfl)

theorem fig216_actionsAt_iff (S : fig216Form.InfoSet 0) (a : Fin 7) :
    a ∈ fig216Form.actionsAt S.1 ↔
      ([] ∈ S.1 ∧ (a = 0 ∨ a = 1)) ∨ ([] ∉ S.1 ∧ (a = 5 ∨ a = 6)) := by
  rcases fig216_infoSet S with rfl | rfl
  · have hm := fig216_nil_mem
    simp only [hm, true_and, not_true_eq_false, false_and, or_false]
    change a ∈ fig216Form.actionsAt (fig216Form.info []) ↔ _
    rw [fig216Form.actionsAt_info fig216_hm0, ExtensiveGameForm.mem_actionSet, fig216_mem_H]
    revert a
    decide
  · have hm := fig216_nil_not_mem
    simp only [hm, false_and, not_false_eq_true, true_and, false_or]
    change a ∈ fig216Form.actionsAt (fig216Form.info [0, 3]) ↔ _
    rw [fig216Form.actionsAt_info fig216_hmM, ExtensiveGameForm.mem_actionSet, fig216_mem_H]
    revert a
    decide

/-- Player 1's own factor along the terminal histories of Figure 216.1, for any behavioral
strategy `β`: `β(∅)(B)` at `B`, `β(∅)(A)` at `(A, L)`, and `β(∅)(A) · β({(A,M),(A,R)})(d)` at
`(A, M, d)` and `(A, R, d)`. -/
theorem fig216_behavWeight (u : Fin 2 → fig216Form.base.form.Terminal → ℝ)
    (β : fig216Form.InfoSet 0 → Fin 7 → ℝ) :
    fig216Form.behavWeight fig216_finite fig216_h0 u 0 β [1] =
        β (fig216Form.infoOf fig216_hm0) 1 ∧
    fig216Form.behavWeight fig216_finite fig216_h0 u 0 β [0, 2] =
        β (fig216Form.infoOf fig216_hm0) 0 ∧
    (∀ d, fig216Form.behavWeight fig216_finite fig216_h0 u 0 β [0, 3, d] =
        β (fig216Form.infoOf fig216_hm0) 0 * β (fig216Form.infoOf fig216_hmM) d) ∧
    (∀ d, fig216Form.behavWeight fig216_finite fig216_h0 u 0 β [0, 4, d] =
        β (fig216Form.infoOf fig216_hm0) 0 * β (fig216Form.infoOf fig216_hmM) d) := by
  have hn1 : ¬ MovesAt fig216Form.base 0 [0] := fun h => by
    have := (fig216_hmA.unique h)
    exact absurd this (by decide)
  have w : ∀ a, fig216Form.behavWeight fig216_finite fig216_h0 u 0 β [a] =
      β (fig216Form.infoOf fig216_hm0) a := by
    intro a
    have := fig216Form.behavWeight_append_movesAt fig216_finite fig216_h0 u β fig216_hm0 a
    simpa [ImperfectGameForm.behavWeight_nil, ImperfectGameForm.behavAt] using this
  have w0 : ∀ c, fig216Form.behavWeight fig216_finite fig216_h0 u 0 β [0, c] =
      β (fig216Form.infoOf fig216_hm0) 0 := by
    intro c
    have := fig216Form.behavWeight_append_of_not fig216_finite fig216_h0 u β fig216_hmA.1 hn1 c
    simp only [List.cons_append, List.nil_append] at this
    rw [this, w]
  refine ⟨w 1, w0 2, fun d => ?_, fun d => ?_⟩
  · have := fig216Form.behavWeight_append_movesAt fig216_finite fig216_h0 u β fig216_hmM d
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at this
    rw [this, w0]
  · have := fig216Form.behavWeight_append_movesAt fig216_finite fig216_h0 u β fig216_hmR d
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt, fig216_infoOf]
      at this
    rw [this, w0]

open Classical in
/-- Player 1's pure strategy taking `x ∈ {A, B}` at `∅` and `y ∈ {ℓ, r}` at
`{(A, M), (A, R)}`. -/
noncomputable def fig216Pure (x y : Fin 7) (hx : x = 0 ∨ x = 1) (hy : y = 5 ∨ y = 6) :
    fig216Form.PureStrategy 0 :=
  fun S => if h : [] ∈ S.1 then ⟨x, (fig216_actionsAt_iff S x).mpr (Or.inl ⟨h, hx⟩)⟩
    else ⟨y, (fig216_actionsAt_iff S y).mpr (Or.inr ⟨h, hy⟩)⟩

theorem fig216Pure_apply (x y : Fin 7) (hx : x = 0 ∨ x = 1) (hy : y = 5 ∨ y = 6) :
    (fig216Pure x y hx hy (fig216Form.infoOf fig216_hm0)).1 = x ∧
      (fig216Pure x y hx hy (fig216Form.infoOf fig216_hmM)).1 = y := by
  constructor
  · simp [fig216Pure, fig216_nil_mem]
  · simp [fig216Pure, fig216_nil_not_mem]

open Classical in
/-- The behavioral strategy of player 1 answering Exercise 216.1: `A` and `B` with probability
`1/2` each at `∅`, and `ℓ` with probability `1` at `{(A, M), (A, R)}`. -/
noncomputable def fig216Beh : fig216Form.InfoSet 0 → Fin 7 → ℝ :=
  fun S a => if [] ∈ S.1 then (if a = 0 ∨ a = 1 then 1 / 2 else 0) else (if a = 5 then 1 else 0)

theorem fig216Beh_isBehavioral : fig216Form.IsBehavioral 0 fig216Beh := by
  intro S
  refine ⟨fun a => ?_, fun a ha => ?_, ?_⟩
  · unfold fig216Beh
    split_ifs <;> norm_num
  · rw [fig216_actionsAt_iff] at ha
    unfold fig216Beh
    by_cases hS : [] ∈ S.1
    · have : ¬ (a = 0 ∨ a = 1) := fun h => ha (Or.inl ⟨hS, h⟩)
      simp only [hS, this, ↓reduceIte]
    · have : ¬ a = 5 := fun h => ha (Or.inr ⟨hS, Or.inl h⟩)
      simp only [hS, this, ↓reduceIte]
  · unfold fig216Beh
    by_cases hS : [] ∈ S.1
    · simp only [hS, ↓reduceIte]
      rw [Fin.sum_univ_seven]
      norm_num
    · simp only [hS, ↓reduceIte]
      rw [Fin.sum_univ_seven]
      norm_num

variable (u'' : Fin 2 → fig216Form.base.form.Terminal → ℝ)

/-- Player 1's mixed strategy of Exercise 216.1: `(B, r)` with probability `0.4`, `(B, ℓ)` with
probability `0.1` and `(A, ℓ)` with probability `0.5`. -/
noncomputable def fig216Mixed :
    (fig216Form.toMWG fig216_finite fig216_h0 u'').PureStrategy 0 → ℝ :=
  fun t => 2 / 5 * MWG.NoncooperativeGames.pureMixed (fig216Form.toMWGStrategy fig216_finite
      fig216_h0 u'' 0 (fig216Pure 1 6 (Or.inr rfl) (Or.inr rfl))) t +
    (1 / 10 * MWG.NoncooperativeGames.pureMixed (fig216Form.toMWGStrategy fig216_finite
      fig216_h0 u'' 0 (fig216Pure 1 5 (Or.inr rfl) (Or.inl rfl))) t +
    1 / 2 * MWG.NoncooperativeGames.pureMixed (fig216Form.toMWGStrategy fig216_finite
      fig216_h0 u'' 0 (fig216Pure 0 5 (Or.inl rfl) (Or.inl rfl))) t)

theorem fig216Mixed_isMixed : MWG.NoncooperativeGames.IsMixedStrategy (fig216Mixed u'') := by
  have h1 := MWG.NoncooperativeGames.isMixedStrategy_pureMixed (fig216Form.toMWGStrategy
    fig216_finite fig216_h0 u'' 0 (fig216Pure 1 6 (Or.inr rfl) (Or.inr rfl)))
  have h2 := MWG.NoncooperativeGames.isMixedStrategy_pureMixed (fig216Form.toMWGStrategy
    fig216_finite fig216_h0 u'' 0 (fig216Pure 1 5 (Or.inr rfl) (Or.inl rfl)))
  have h3 := MWG.NoncooperativeGames.isMixedStrategy_pureMixed (fig216Form.toMWGStrategy
    fig216_finite fig216_h0 u'' 0 (fig216Pure 0 5 (Or.inl rfl) (Or.inl rfl)))
  refine ⟨fun t => ?_, ?_⟩
  · have := h1.1 t
    have := h2.1 t
    have := h3.1 t
    unfold fig216Mixed
    positivity
  · unfold fig216Mixed
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, h1.2, h2.2, h3.2]
    norm_num

/-- The weight `π₁(z)` of the mixed strategy of Exercise 216.1. -/
theorem fig216Mixed_weight (z : List (Fin 7)) :
    fig216Form.mixedWeight fig216_finite fig216_h0 u'' (fig216Mixed u'') z =
      2 / 5 * fig216Form.behavWeight fig216_finite fig216_h0 u'' 0
          (fig216Form.pureBehav (fig216Pure 1 6 (Or.inr rfl) (Or.inr rfl))) z +
        (1 / 10 * fig216Form.behavWeight fig216_finite fig216_h0 u'' 0
          (fig216Form.pureBehav (fig216Pure 1 5 (Or.inr rfl) (Or.inl rfl))) z +
        1 / 2 * fig216Form.behavWeight fig216_finite fig216_h0 u'' 0
          (fig216Form.pureBehav (fig216Pure 0 5 (Or.inl rfl) (Or.inl rfl))) z) := by
  rw [fig216Form.mixedWeight_eq_sum]
  unfold fig216Mixed MWG.NoncooperativeGames.pureMixed
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply]

/-- **Exercise 216.1** (O&R, p. 216). In the game form of Figure 216.1, the behavioral strategy of
player 1 equivalent to her mixed strategy `0.4 (B, r) + 0.1 (B, ℓ) + 0.5 (A, ℓ)` assigns
probability `1/2` to each of `A` and `B` at the start and probability `1` to `ℓ` at her
information set `{(A, M), (A, R)}`: it is a behavioral strategy, outcome-equivalent to the mixed
strategy (the same outcome against every pure strategy of player 2). -/
theorem exercise_216_1 :
    MWG.NoncooperativeGames.IsMixedStrategy (fig216Mixed u'') ∧
    fig216Form.IsBehavioral 0 fig216Beh ∧
    fig216Form.OutcomeEquivalent fig216_finite fig216_h0 u'' 0 (fig216Mixed u'') fig216Beh ∧
    fig216Beh (fig216Form.infoOf fig216_hm0) 0 = 1 / 2 ∧
    fig216Beh (fig216Form.infoOf fig216_hm0) 1 = 1 / 2 ∧
    fig216Beh (fig216Form.infoOf fig216_hmM) 5 = 1 ∧
    fig216Beh (fig216Form.infoOf fig216_hmM) 6 = 0 := by
  have b0 := fig216_nil_mem
  have b1 := fig216_nil_not_mem
  refine ⟨fig216Mixed_isMixed u'', fig216Beh_isBehavioral,
    fig216Form.outcomeEquivalent_of_weight fig216_finite fig216_h0 u'' fun z hz => ?_,
    by simp [fig216Beh, b0], by simp [fig216Beh, b0], by simp [fig216Beh, b1],
    by simp [fig216Beh, b1]⟩
  rw [fig216Mixed_weight]
  obtain ⟨p1, p2, p3, p4⟩ := fig216_behavWeight u'' fig216Beh
  obtain ⟨a1, a2, a3, a4⟩ := fig216_behavWeight u''
    (fig216Form.pureBehav (fig216Pure 1 6 (Or.inr rfl) (Or.inr rfl)))
  obtain ⟨c1, c2, c3, c4⟩ := fig216_behavWeight u''
    (fig216Form.pureBehav (fig216Pure 1 5 (Or.inr rfl) (Or.inl rfl)))
  obtain ⟨d1, d2, d3, d4⟩ := fig216_behavWeight u''
    (fig216Form.pureBehav (fig216Pure 0 5 (Or.inl rfl) (Or.inl rfl)))
  obtain ⟨x1, y1⟩ := fig216Pure_apply 1 6 (Or.inr rfl) (Or.inr rfl)
  obtain ⟨x2, y2⟩ := fig216Pure_apply 1 5 (Or.inr rfl) (Or.inl rfl)
  obtain ⟨x3, y3⟩ := fig216Pure_apply 0 5 (Or.inl rfl) (Or.inl rfl)
  rcases fig216_terminal_iff.mp hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [p1, p2, p3, p4, a1, a2, a3, a4, c1, c2, c3, c4, d1, d2, d3, d4,
    ImperfectGameForm.pureBehav, x1, y1, x2, y2, x3, y3, fig216Beh, b0, b1] <;> norm_num

/-- Player 2's pure strategy `M` in Figure 216.1. -/
def fig216P2M : fig216Form.PureStrategy 1 := fun S => ⟨3, by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases fig216_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨rfl, -⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
  · exact absurd h1 (by decide)
  · intro h' hh'
    rw [mem_info_ofLists] at hh'
    rw [fig216_mem_H]
    revert hh' h'
    decide
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)⟩

/-- A profile in which player 2 plays `M`. -/
noncomputable def fig216ProfM : Profile fig216Form.PureStrategy :=
  update (fun j => fig216Form.somePure j) 1 fig216P2M

/-- Against `M`, the others' factor is `1` along `B`, `(A, M, ℓ)` and `(A, M, r)`. -/
theorem fig216_othersWeight (z : List (Fin 7)) (hz : z = [1] ∨ z = [0, 3, 5] ∨ z = [0, 3, 6]) :
    fig216Form.othersWeight fig216_finite fig216_h0 u'' 0 fig216ProfM z = 1 := by
  have hs1 : fig216ProfM 1 = fig216P2M := update_self _ _ _
  have n1 : ¬ MovesAt fig216Form.base 1 [] := fun h => absurd (fig216_hm0.unique h) (by decide)
  have n13 : ¬ MovesAt fig216Form.base 1 [0, 3] :=
    fun h => absurd (fig216_hmM.unique h) (by decide)
  have c1 := (fig216Form.chanceWeight_append fig216_finite fig216_h0 u'' (h := []) 1).2 0
    fig216_hm0
  have c0 := (fig216Form.chanceWeight_append fig216_finite fig216_h0 u'' (h := []) 0).2 0
    fig216_hm0
  have c03 := (fig216Form.chanceWeight_append fig216_finite fig216_h0 u'' (h := [0]) 3).2 1
    fig216_hmA
  have c035 := fun d => (fig216Form.chanceWeight_append fig216_finite fig216_h0 u''
    (h := [0, 3]) d).2 0 fig216_hmM
  have w1 := fig216Form.behavWeight_append_of_not fig216_finite fig216_h0 u''
    (fig216Form.pureBehav (fig216ProfM 1)) fig216_h0 n1 1
  have w0 := fig216Form.behavWeight_append_of_not fig216_finite fig216_h0 u''
    (fig216Form.pureBehav (fig216ProfM 1)) fig216_h0 n1 0
  have w03 := fig216Form.behavWeight_append_movesAt fig216_finite fig216_h0 u''
    (fig216Form.pureBehav (fig216ProfM 1)) fig216_hmA 3
  have w035 := fun d => fig216Form.behavWeight_append_of_not fig216_finite fig216_h0 u''
    (fig216Form.pureBehav (fig216ProfM 1)) fig216_hmM.1 n13 d
  simp only [List.nil_append, List.cons_append] at c1 c0 c03 c035 w1 w0 w03 w035
  have cnil : fig216Form.chanceWeight fig216_finite fig216_h0 u'' [] = 1 := rfl
  have wnil := fig216Form.behavWeight_nil fig216_finite fig216_h0 u'' 1
    (fig216Form.pureBehav (fig216ProfM 1))
  have hp : (fig216Form.pureBehav (fig216ProfM 1)) (fig216Form.infoOf fig216_hmA) 3 = 1 := by
    rw [hs1]
    simp [ImperfectGameForm.pureBehav, fig216P2M]
  unfold ImperfectGameForm.othersWeight
  rw [Fin.prod_univ_two]
  simp only [Fin.isValue, ↓reduceIte, one_mul, one_ne_zero]
  rcases hz with rfl | rfl | rfl
  · rw [c1, cnil, w1, wnil, one_mul]
  · rw [c035, c03, c0, cnil, w035, w03, w0, wnil, ImperfectGameForm.behavAt, hp]
    norm_num
  · rw [c035, c03, c0, cnil, w035, w03, w0, wnil, ImperfectGameForm.behavAt, hp]
    norm_num

/-- **Exercise 216.1** (O&R, p. 216), uniqueness: the behavioral strategy of `exercise_216_1` is
the only behavioral strategy of player 1 outcome-equivalent to the mixed strategy
`0.4 (B, r) + 0.1 (B, ℓ) + 0.5 (A, ℓ)` (already against player 2's `M`). -/
theorem exercise_216_1_unique {β : fig216Form.InfoSet 0 → Fin 7 → ℝ}
    (hβ : fig216Form.IsBehavioral 0 β)
    (he : fig216Form.OutcomeEquivalent fig216_finite fig216_h0 u'' 0 (fig216Mixed u'') β) :
    β = fig216Beh := by
  have b0 := fig216_nil_mem
  have b1 := fig216_nil_not_mem
  have key : ∀ z, (z = [1] ∨ z = [0, 3, 5] ∨ z = [0, 3, 6]) →
      fig216Form.mixedWeight fig216_finite fig216_h0 u'' (fig216Mixed u'') z =
        fig216Form.behavWeight fig216_finite fig216_h0 u'' 0 β z := by
    intro z hz
    have hz' : fig216Form.base.form.IsFiniteTerminal z := fig216_terminal_iff.mpr (by
      rcases hz with rfl | rfl | rfl <;> simp)
    have := ImperfectGameForm.OutcomeEquivalent.weight_mul _ _ _ _ he fig216ProfM hz'
    rwa [fig216_othersWeight u'' z hz, mul_one, mul_one] at this
  obtain ⟨p1, -, p3, -⟩ := fig216_behavWeight u'' β
  obtain ⟨a1, -, a3, -⟩ := fig216_behavWeight u''
    (fig216Form.pureBehav (fig216Pure 1 6 (Or.inr rfl) (Or.inr rfl)))
  obtain ⟨c1, -, c3, -⟩ := fig216_behavWeight u''
    (fig216Form.pureBehav (fig216Pure 1 5 (Or.inr rfl) (Or.inl rfl)))
  obtain ⟨d1, -, d3, -⟩ := fig216_behavWeight u''
    (fig216Form.pureBehav (fig216Pure 0 5 (Or.inl rfl) (Or.inl rfl)))
  obtain ⟨x1, y1⟩ := fig216Pure_apply 1 6 (Or.inr rfl) (Or.inr rfl)
  obtain ⟨x2, y2⟩ := fig216Pure_apply 1 5 (Or.inr rfl) (Or.inl rfl)
  obtain ⟨x3, y3⟩ := fig216Pure_apply 0 5 (Or.inl rfl) (Or.inl rfl)
  have k1 := key [1] (Or.inl rfl)
  have k5 := key [0, 3, 5] (Or.inr (Or.inl rfl))
  have k6 := key [0, 3, 6] (Or.inr (Or.inr rfl))
  rw [fig216Mixed_weight] at k1 k5 k6
  simp only [p1, p3, a1, a3, c1, c3, d1, d3, ImperfectGameForm.pureBehav, x1, y1, x2, y2, x3,
    y3] at k1 k5 k6
  norm_num at k1 k5 k6
  have z0 : ∀ a, ¬ (a = 0 ∨ a = 1) → β (fig216Form.infoOf fig216_hm0) a = 0 :=
    fun a ha => (hβ _).2.1 a fun h => ha (by
      rcases (fig216_actionsAt_iff _ a).mp h with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd b0 h)
  have z1 : ∀ a, ¬ (a = 5 ∨ a = 6) → β (fig216Form.infoOf fig216_hmM) a = 0 :=
    fun a ha => (hβ _).2.1 a fun h => ha (by
      rcases (fig216_actionsAt_iff _ a).mp h with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h b1
      · exact h)
  have sum0 := (hβ (fig216Form.infoOf fig216_hm0)).2.2
  rw [Fin.sum_univ_seven, z0 2 (by decide), z0 3 (by decide), z0 4 (by decide),
    z0 5 (by decide), z0 6 (by decide)] at sum0
  have e0 : β (fig216Form.infoOf fig216_hm0) 0 = 1 / 2 := by linarith
  rw [e0] at k5 k6
  have e5 : β (fig216Form.infoOf fig216_hmM) 5 = 1 := by linarith
  have e6 : β (fig216Form.infoOf fig216_hmM) 6 = 0 := k6.resolve_left (by norm_num)
  funext S a
  rcases fig216_infoSet S with rfl | rfl
  · simp only [fig216Beh, b0, ↓reduceIte]
    fin_cases a <;> simp [e0, z0, ← k1]
  · simp only [fig216Beh, b1, ↓reduceIte]
    fin_cases a <;> simp [e5, e6, z1]

end OR.ImperfectInformation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Nash equilibrium (O&R §11.5, pp. 216-217)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 11, §11.5. Throughout, the game form
is finite (`hfin`, a finite type of actions, `h0`), `T = F.toMWG hfin h0 u` is its MWG tree and
`u` are the payoffs (the expected-payoff representation of the preferences that Definition 200.1
requires): `mixedPayoff`, `behavPayoff` (MixedBehavioral.lean) are the expected payoffs of
mixed and behavioral profiles.

* **Claim 11.5.a** (definition): `IsMixedNE σ`, a profile of mixed strategies from which no
  player gains by deviating to another mixed strategy. `claim_11_5_a`: this is MWG's mixed Nash
  equilibrium (Definition 8.D.2) of the strategic form of the game (MWG's induced normal form,
  `mixedPayoff_eq_toNormalForm`), i.e. a Nash equilibrium of its mixed extension.
* **Claim 11.5.b**: for finite games, `σ` is a mixed equilibrium iff every pure strategy in the
  support of each `σᵢ` is a best response to `σ₋ᵢ` (`claim_11_5_b`, from MWG's
  `isBestResponse_iff_support`).
* **Claim 11.5.c** (definition): `IsBehavNE β`, Nash equilibrium in behavioral strategies.
* **Claim 11.5.d**: with perfect recall the two notions are equivalent: from a mixed equilibrium
  one obtains a behavioral equilibrium with outcome-equivalent strategies and the same outcome,
  and conversely (`claim_11_5_d`). The engine is `isMixedNE_iff_isBehavNE_of_weight`: profiles
  whose strategies give each player the same weights at every terminal history
  (Proposition 214.1, Claim 11.4.g) have the same outcome (`mixedOutcome_eq_behavOutcome`) and
  are equilibria together.
* Existence: every finite game has a mixed equilibrium (`exists_isMixedNE`, MWG Proposition
  8.D.2 through the bridge), and with perfect recall a behavioral one
  (`exists_isBehavNE_of_perfectRecall`).
* **Claims 11.5.e, 11.5.f** (Figure 214.1, imperfect recall): every mixed profile yields `0`, so
  every mixed profile is a mixed equilibrium (`claim_11_5_e`); the behavioral strategy `p`
  yields `p(1 - p)`, at most `1/4` with equality only at `p = 1/2`, which is the unique
  behavioral equilibrium; the pure strategy `a` is a mixed but not a behavioral equilibrium, and
  no mixed equilibrium has the payoff of a behavioral one (`claim_11_5_f`). The book's formula
  for the behavioral payoff has wrong weights (B4 correction, `fig214_1_behavPayoff`).
* **Claim 11.5.g** (pp. 216-217, extending subgame perfection to imperfect information requires
  beliefs at non-singleton information sets): verbal; Chapter 12.
-/

namespace OR.ImperfectInformation

open OR.StrategicGames OR.PerfectInformation Function

variable {N A : Type*}

namespace ImperfectGameForm

variable (F : ImperfectGameForm N A) [DecidableEq A] [Fintype A]
  (hfin : F.base.form.H.Finite) (h0 : F.base.form.IsNonterminal [])
  (u : N → F.base.form.Terminal → ℝ)

/-! ### Definitions (Claims 11.5.a, 11.5.c) -/

/-- **Claim** (O&R, §11.5, p. 216), definition. A *Nash equilibrium in mixed strategies*: a
profile `σ*` of mixed strategies such that `O(σ*₋ᵢ, σ*ᵢ) ≿ᵢ O(σ*₋ᵢ, σᵢ)` for every mixed
strategy `σᵢ` of every player `i` (the preferences represented by the expected payoffs). -/
def IsMixedNE [DecidableEq N] [Fintype N] (σ : (j : N) → (F.toMWG hfin h0 u).PureStrategy j → ℝ) :
    Prop :=
  (∀ j, MWG.NoncooperativeGames.IsMixedStrategy (σ j)) ∧
    ∀ i τ, MWG.NoncooperativeGames.IsMixedStrategy τ →
      F.mixedPayoff hfin h0 u (update σ i τ) i ≤ F.mixedPayoff hfin h0 u σ i

/-- **Claim** (O&R, §11.5, p. 216), definition. A *Nash equilibrium in behavioral strategies*,
defined analogously: a profile `β*` of behavioral strategies such that no player gains by
deviating to another behavioral strategy. -/
def IsBehavNE [DecidableEq N] (β : (j : N) → F.InfoSet j → A → ℝ) : Prop :=
  (∀ j, F.IsBehavioral j (β j)) ∧
    ∀ i β', F.IsBehavioral i β' →
      F.behavPayoff hfin h0 u (update β i β') i ≤ F.behavPayoff hfin h0 u β i

/-- **Claim** (O&R, §11.5, p. 216). A Nash equilibrium in mixed strategies of the extensive game
is (as before) a mixed Nash equilibrium of its strategic form: MWG's Definition 8.D.2 for the
induced normal form, equivalently a Nash equilibrium (Definition 8.D.1) of the mixed extension
`[N, {Δ(Sᵢ)}, {uᵢ}]`. -/
theorem claim_11_5_a [DecidableEq N] [Fintype N]
    (σ : (j : N) → (F.toMWG hfin h0 u).PureStrategy j → ℝ) :
    (F.IsMixedNE hfin h0 u σ ↔
      MWG.SimultaneousMoveGames.IsMixedNash (F.toMWG hfin h0 u).toNormalForm σ) ∧
    ∀ hσ : MWG.SimultaneousMoveGames.IsMixedProfile σ,
      (F.IsMixedNE hfin h0 u σ ↔ MWG.SimultaneousMoveGames.IsNashEquilibrium
        (F.toMWG hfin h0 u).toNormalForm.mixedExtensionGame fun i => ⟨σ i, hσ i⟩) := by
  have e : F.IsMixedNE hfin h0 u σ ↔
      MWG.SimultaneousMoveGames.IsMixedNash (F.toMWG hfin h0 u).toNormalForm σ := by
    simp only [IsMixedNE, MWG.SimultaneousMoveGames.IsMixedNash,
      MWG.SimultaneousMoveGames.IsMixedProfile, mixedPayoff_eq_toNormalForm]
  exact ⟨e, fun hσ => e.trans
    (MWG.SimultaneousMoveGames.isMixedNash_iff_mixedExtensionGame _ σ hσ)⟩

/-- **Claim** (O&R, §11.5, p. 216; cf. Definition 44.1). For finite games, a profile of mixed
strategies is a Nash equilibrium iff every pure strategy in the support of each player's mixed
strategy is a best response to the strategies of the other players (no mixed strategy does
better against `σ₋ᵢ`). -/
theorem claim_11_5_b [DecidableEq N] [Fintype N]
    (σ : (j : N) → (F.toMWG hfin h0 u).PureStrategy j → ℝ) :
    F.IsMixedNE hfin h0 u σ ↔ (∀ j, MWG.NoncooperativeGames.IsMixedStrategy (σ j)) ∧
      ∀ i t, 0 < σ i t → ∀ τ, MWG.NoncooperativeGames.IsMixedStrategy τ →
        F.mixedPayoff hfin h0 u (update σ i τ) i ≤
          F.mixedPayoff hfin h0 u (update σ i (MWG.NoncooperativeGames.pureMixed t)) i := by
  rw [(F.claim_11_5_a hfin h0 u σ).1, MWG.SimultaneousMoveGames.isMixedNash_iff_bestResponse]
  simp only [mixedPayoff_eq_toNormalForm]
  refine and_congr_right fun hσ => ⟨fun h i t ht τ hτ => ?_, fun h i => ?_⟩
  · have hb := (MWG.SimultaneousMoveGames.isBestResponse_iff_support _ i (hσ i) σ).mp (h i)
    exact MWG.SimultaneousMoveGames.mixedPayoff_le_of_pure_le _ σ i hτ i (hb t ht)
  · refine (MWG.SimultaneousMoveGames.isBestResponse_iff_support _ i (hσ i) σ).mpr
      fun t ht b => h i t ht _ (MWG.NoncooperativeGames.isMixedStrategy_pureMixed b)

/-! ### Outcomes from weights -/

/-- `O(β)(z) = π_c(z) · ∏ⱼ (j's own factor of β at z)`. -/
theorem behavOutcome_eq_prod [DecidableEq N] [Fintype N] (β : (j : N) → F.InfoSet j → A → ℝ)
    (z : List A) :
    F.behavOutcome hfin h0 u β z =
      F.chanceWeight hfin h0 u z * ∏ j, F.behavWeight hfin h0 u j (β j) z :=
  (F.toMWG hfin h0 u).reach_assemble_factor _ _

/-- A mixed and a behavioral profile whose strategies give every player the same weight at
every terminal history induce the same outcome. -/
theorem mixedOutcome_eq_behavOutcome [DecidableEq N] [Fintype N]
    {σ : (j : N) → (F.toMWG hfin h0 u).PureStrategy j → ℝ} {β : (j : N) → F.InfoSet j → A → ℝ}
    (h : ∀ j z, F.base.form.IsFiniteTerminal z →
      F.mixedWeight hfin h0 u (σ j) z = F.behavWeight hfin h0 u j (β j) z)
    {z : List A} (hz : F.base.form.IsFiniteTerminal z) :
    F.mixedOutcome hfin h0 u σ z = F.behavOutcome hfin h0 u β z := by
  rw [(F.claim_11_4_c hfin h0 u σ).2.1, behavOutcome_eq_prod]
  congr 1
  exact Finset.prod_congr rfl fun j _ => h j z hz

/-- The same weights give the same expected payoffs. -/
theorem mixedPayoff_eq_behavPayoff [DecidableEq N] [Fintype N]
    {σ : (j : N) → (F.toMWG hfin h0 u).PureStrategy j → ℝ} {β : (j : N) → F.InfoSet j → A → ℝ}
    (h : ∀ j z, F.base.form.IsFiniteTerminal z →
      F.mixedWeight hfin h0 u (σ j) z = F.behavWeight hfin h0 u j (β j) z) (i : N) :
    F.mixedPayoff hfin h0 u σ i = F.behavPayoff hfin h0 u β i := by
  unfold mixedPayoff behavPayoff
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [F.mixedOutcome_eq_behavOutcome hfin h0 u h ((F.mem_termSet hfin).mp hz)]

/-- Without absent-mindedness every behavioral strategy has a mixed strategy with the same
weights at the terminal histories (MWG `mixedOfBehavior`). -/
theorem exists_mixed_weight_eq [DecidableEq N] (hNA : F.NoAbsentMindedness) {i : N}
    {β : F.InfoSet i → A → ℝ} (hβ : F.IsBehavioral i β) :
    ∃ τ : (F.toMWG hfin h0 u).PureStrategy i → ℝ, MWG.NoncooperativeGames.IsMixedStrategy τ ∧
      ∀ z, F.base.form.IsFiniteTerminal z →
        F.mixedWeight hfin h0 u τ z = F.behavWeight hfin h0 u i β z := by
  have hβ' := (F.isBehavioral_iff_toMWGBeh hfin h0 u β).mp hβ
  have hNA' := (F.toMWG_noAbsentMindedness_iff hfin h0 u).mpr hNA
  refine ⟨(F.toMWG hfin h0 u).mixedOfBehavior (F.toMWGBeh hfin h0 u β),
    (F.toMWG hfin h0 u).isMixedStrategy_mixedOfBehavior hβ', fun z hz => ?_⟩
  exact (F.toMWG hfin h0 u).mixedWeight_mixedOfBehavior hNA' hβ' z.reverse
    ((F.toMWG hfin h0 u).mem_terminals.1 (F.reverse_mem_terminals hfin h0 u hz)).1

/-- With perfect recall every mixed strategy has a behavioral strategy with the same weights at
the histories (`behavOfMixed`, Proposition 214.1). -/
theorem exists_behav_weight_eq [DecidableEq N] [Finite N] (hPR : F.HasPerfectRecall) {i : N}
    {σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ} (hσ : MWG.NoncooperativeGames.IsMixedStrategy σ) :
    ∃ β, F.IsBehavioral i β ∧ ∀ z, F.base.form.IsFiniteTerminal z →
      F.mixedWeight hfin h0 u σ z = F.behavWeight hfin h0 u i β z :=
  ⟨F.behavOfMixed hfin h0 u σ, (F.claim_11_4_j hfin h0 u hPR hσ).1,
    fun z hz => ((F.claim_11_4_k hfin h0 u hPR hσ).1 z hz.1).symm⟩

/-- The weight hypothesis survives replacing player `i`'s strategies by another pair with the
same weights. -/
theorem weight_update [DecidableEq N]
    {σ : (j : N) → (F.toMWG hfin h0 u).PureStrategy j → ℝ} {β : (j : N) → F.InfoSet j → A → ℝ}
    (h : ∀ j z, F.base.form.IsFiniteTerminal z →
      F.mixedWeight hfin h0 u (σ j) z = F.behavWeight hfin h0 u j (β j) z) {i : N}
    {τ : (F.toMWG hfin h0 u).PureStrategy i → ℝ} {β' : F.InfoSet i → A → ℝ}
    (hi : ∀ z, F.base.form.IsFiniteTerminal z →
      F.mixedWeight hfin h0 u τ z = F.behavWeight hfin h0 u i β' z) :
    ∀ j z, F.base.form.IsFiniteTerminal z →
      F.mixedWeight hfin h0 u (update σ i τ j) z =
        F.behavWeight hfin h0 u j (update β i β' j) z := by
  intro j z hz
  by_cases hj : j = i
  · subst hj
    simp only [update_self]
    exact hi z hz
  · simp only [update_of_ne hj]
    exact h j z hz

/-- With perfect recall, a mixed profile and a behavioral profile whose strategies give every
player the same weights at the terminal histories are Nash equilibria together. -/
theorem isMixedNE_iff_isBehavNE_of_weight [DecidableEq N] [Fintype N]
    (hPR : F.HasPerfectRecall)
    {σ : (j : N) → (F.toMWG hfin h0 u).PureStrategy j → ℝ} {β : (j : N) → F.InfoSet j → A → ℝ}
    (hσ : ∀ j, MWG.NoncooperativeGames.IsMixedStrategy (σ j)) (hβ : ∀ j, F.IsBehavioral j (β j))
    (h : ∀ j z, F.base.form.IsFiniteTerminal z →
      F.mixedWeight hfin h0 u (σ j) z = F.behavWeight hfin h0 u j (β j) z) :
    F.IsMixedNE hfin h0 u σ ↔ F.IsBehavNE hfin h0 u β := by
  refine ⟨fun hne => ⟨hβ, fun i β' hβ' => ?_⟩, fun hne => ⟨hσ, fun i τ hτ => ?_⟩⟩
  · obtain ⟨τ, hτ, hw⟩ := F.exists_mixed_weight_eq hfin h0 u
      (HasPerfectRecall.noAbsentMindedness F hPR) hβ'
    rw [← F.mixedPayoff_eq_behavPayoff hfin h0 u (F.weight_update hfin h0 u h hw),
      ← F.mixedPayoff_eq_behavPayoff hfin h0 u h]
    exact hne.2 i τ hτ
  · obtain ⟨β', hβ', hw⟩ := F.exists_behav_weight_eq hfin h0 u hPR hτ
    rw [F.mixedPayoff_eq_behavPayoff hfin h0 u (F.weight_update hfin h0 u h hw),
      F.mixedPayoff_eq_behavPayoff hfin h0 u h]
    exact hne.2 i β' hβ'

/-! ### Claim 11.5.d: the two notions agree under perfect recall -/

/-- **Claim** (O&R, §11.5, p. 216). Given Proposition 214.1 (and Claim 11.4.g), in a finite game
with perfect recall the two definitions of Nash equilibrium are equivalent: for every Nash
equilibrium in mixed strategies there is a Nash equilibrium in behavioral strategies whose
strategies are outcome-equivalent to it and which has the same outcome, and conversely. -/
theorem claim_11_5_d [DecidableEq N] [Fintype N] (hPR : F.HasPerfectRecall) :
    (∀ σ, F.IsMixedNE hfin h0 u σ → ∃ β, F.IsBehavNE hfin h0 u β ∧
      (∀ j, F.OutcomeEquivalent hfin h0 u j (σ j) (β j)) ∧
      ∀ z, F.base.form.IsFiniteTerminal z →
        F.mixedOutcome hfin h0 u σ z = F.behavOutcome hfin h0 u β z) ∧
    (∀ β, F.IsBehavNE hfin h0 u β → ∃ σ, F.IsMixedNE hfin h0 u σ ∧
      (∀ j, F.OutcomeEquivalent hfin h0 u j (σ j) (β j)) ∧
      ∀ z, F.base.form.IsFiniteTerminal z →
        F.mixedOutcome hfin h0 u σ z = F.behavOutcome hfin h0 u β z) := by
  refine ⟨fun σ hne => ?_, fun β hne => ?_⟩
  · choose β hβ hw using fun j => F.exists_behav_weight_eq hfin h0 u hPR (hne.1 j)
    exact ⟨β, (F.isMixedNE_iff_isBehavNE_of_weight hfin h0 u hPR hne.1 hβ hw).mp hne,
      fun j => F.outcomeEquivalent_of_weight hfin h0 u (hw j),
      fun z hz => F.mixedOutcome_eq_behavOutcome hfin h0 u hw hz⟩
  · choose σ hσ hw using fun j => F.exists_mixed_weight_eq hfin h0 u
      (HasPerfectRecall.noAbsentMindedness F hPR) (hne.1 j)
    exact ⟨σ, (F.isMixedNE_iff_isBehavNE_of_weight hfin h0 u hPR hσ hne.1 hw).mpr hne,
      fun j => F.outcomeEquivalent_of_weight hfin h0 u (hw j),
      fun z hz => F.mixedOutcome_eq_behavOutcome hfin h0 u hw hz⟩

/-! ### Existence -/

/-- Every finite extensive game has a Nash equilibrium in mixed strategies (MWG Proposition
8.D.2 for its strategic form, through `claim_11_5_a`). -/
theorem exists_isMixedNE [DecidableEq N] [Fintype N] : ∃ σ, F.IsMixedNE hfin h0 u σ := by
  have : ∀ j, Nonempty ((F.toMWG hfin h0 u).PureStrategy j) :=
    fun j => ⟨F.toMWGStrategy hfin h0 u j (F.somePure j)⟩
  obtain ⟨σ, hσ⟩ := MWG.SimultaneousMoveGames.proposition_8_D_2 (F.toMWG hfin h0 u).toNormalForm
  exact ⟨σ, (F.claim_11_5_a hfin h0 u σ).1.mpr hσ⟩

/-- Every finite extensive game with perfect recall has a Nash equilibrium in behavioral
strategies (`exists_isMixedNE` and `claim_11_5_d`). -/
theorem exists_isBehavNE_of_perfectRecall [DecidableEq N] [Finite N]
    (hPR : F.HasPerfectRecall) : ∃ β, F.IsBehavNE hfin h0 u β := by
  have := Fintype.ofFinite N
  obtain ⟨σ, hσ⟩ := F.exists_isMixedNE hfin h0 u
  obtain ⟨β, hβ, -⟩ := (F.claim_11_5_d hfin h0 u hPR).1 σ hσ
  exact ⟨β, hβ⟩

end ImperfectGameForm

/-! ### Claims 11.5.e, 11.5.f: Figure 214.1 -/

/-- In Figure 214.1 every behavioral strategy is `fig214_1Beh p` for `p = β(a)`. -/
theorem fig214_1_beh_eq {β : fig214_1Form.InfoSet () → Fin 2 → ℝ}
    (hβ : fig214_1Form.IsBehavioral () β) :
    β = fig214_1Beh (β (fig214_1Form.infoOf fig214_1_hm0) 0) := by
  have hS : ∀ S : fig214_1Form.InfoSet (), S = fig214_1Form.infoOf fig214_1_hm0 := by
    rintro ⟨_, h, hm, rfl⟩
    rcases fig214_1_movesAt_iff.mp hm with rfl | rfl
    · rfl
    · exact fig214_1_infoOf
  funext S a
  rw [hS S]
  have hsum := (hβ (fig214_1Form.infoOf fig214_1_hm0)).2.2
  rw [Fin.sum_univ_two] at hsum
  unfold fig214_1Beh
  fin_cases a
  · rfl
  · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
    linarith

/-- The behavioral payoff in Figure 214.1 of any behavioral strategy: `p(1 - p)` for
`p = β(a)`. -/
theorem fig214_1_behavPayoff_of {β : fig214_1Form.InfoSet () → Fin 2 → ℝ}
    (hβ : fig214_1Form.IsBehavioral () β) :
    fig214_1Form.behavPayoff fig214_1_H_finite fig214_1_h0 fig214_1Pay (fun _ => β) () =
      β (fig214_1Form.infoOf fig214_1_hm0) 0 * (1 - β (fig214_1Form.infoOf fig214_1_hm0) 0) := by
  have e := fig214_1_beh_eq hβ
  rw [e]
  exact (fig214_1_behavPayoff _).2

/-- The profile updated at the single player is the new strategy. -/
theorem fig214_1_update {X : Unit → Type*} (x : (j : Unit) → X j) (y : X ()) :
    update x () y = fun _ => y :=
  funext fun j => by cases j; exact update_self _ _ _

/-- **Claim** (O&R, §11.5, p. 216). In the game of Figure 214.1 the player is indifferent among
all her mixed strategies, which yield her a payoff of `0`: every mixed profile yields `0` and
every profile of mixed strategies is a Nash equilibrium in mixed strategies. -/
theorem claim_11_5_e :
    (∀ σ, fig214_1Form.mixedPayoff fig214_1_H_finite fig214_1_h0 fig214_1Pay σ () = 0) ∧
    ∀ σ, (∀ j, MWG.NoncooperativeGames.IsMixedStrategy (σ j)) →
      fig214_1Form.IsMixedNE fig214_1_H_finite fig214_1_h0 fig214_1Pay σ :=
  ⟨fig214_1_mixedPayoff, fun σ hσ => ⟨hσ, fun i τ _ => by
    rw [fig214_1_mixedPayoff, fig214_1_mixedPayoff]⟩⟩

/-- **Claim** (O&R, §11.5, p. 216). In the game of Figure 214.1 (imperfect recall) the two
notions of equilibrium differ: the behavioral strategy assigning probability `p` to `a` yields
`p(1 - p)` (the book's displayed weights are corrected in `fig214_1_behavPayoff`), so the best
behavioral strategy has `p = 1/2` and yields `1/4`; the behavioral Nash equilibria are exactly
the behavioral strategies with `p = 1/2`; the pure strategy `a` (always `a`) is a Nash
equilibrium in mixed strategies but not in behavioral strategies; and no mixed equilibrium has
the payoff of a behavioral one. -/
theorem claim_11_5_f :
    (∀ p, fig214_1Form.behavPayoff fig214_1_H_finite fig214_1_h0 fig214_1Pay
      (fun _ => fig214_1Beh p) () = p * (1 - p)) ∧
    (∀ p : ℝ, p * (1 - p) ≤ 1 / 4 ∧ (p * (1 - p) = 1 / 4 ↔ p = 1 / 2)) ∧
    (∀ β, fig214_1Form.IsBehavNE fig214_1_H_finite fig214_1_h0 fig214_1Pay (fun _ => β) ↔
      fig214_1Form.IsBehavioral () β ∧ β (fig214_1Form.infoOf fig214_1_hm0) 0 = 1 / 2) ∧
    fig214_1Form.IsMixedNE fig214_1_H_finite fig214_1_h0 fig214_1Pay
      (fun _ => MWG.NoncooperativeGames.pureMixed
        (fig214_1Form.toMWGStrategy fig214_1_H_finite fig214_1_h0 fig214_1Pay () fig214_1PureA)) ∧
    ¬ fig214_1Form.IsBehavNE fig214_1_H_finite fig214_1_h0 fig214_1Pay
      (fun _ => fig214_1Form.pureBehav fig214_1PureA) ∧
    ∀ σ β, fig214_1Form.IsMixedNE fig214_1_H_finite fig214_1_h0 fig214_1Pay σ →
      fig214_1Form.IsBehavNE fig214_1_H_finite fig214_1_h0 fig214_1Pay β →
      fig214_1Form.mixedPayoff fig214_1_H_finite fig214_1_h0 fig214_1Pay σ () ≠
        fig214_1Form.behavPayoff fig214_1_H_finite fig214_1_h0 fig214_1Pay β () := by
  have hq : ∀ p : ℝ, p * (1 - p) ≤ 1 / 4 ∧ (p * (1 - p) = 1 / 4 ↔ p = 1 / 2) := fun p =>
    ⟨by nlinarith [sq_nonneg (p - 1 / 2)], ⟨fun h => by nlinarith [sq_nonneg (p - 1 / 2)],
      fun h => by subst h; norm_num⟩⟩
  have half : fig214_1Form.IsBehavioral () (fig214_1Beh (1 / 2)) :=
    fig214_1Beh_isBehavioral (by norm_num) (by norm_num)
  have hNE : ∀ β, fig214_1Form.IsBehavNE fig214_1_H_finite fig214_1_h0 fig214_1Pay
      (fun _ => β) ↔
      fig214_1Form.IsBehavioral () β ∧ β (fig214_1Form.infoOf fig214_1_hm0) 0 = 1 / 2 := by
    intro β
    constructor
    · rintro ⟨hβ, hdev⟩
      have hβ' := hβ ()
      refine ⟨hβ', ?_⟩
      have := hdev () _ half
      rw [fig214_1_update, fig214_1_behavPayoff_of half, fig214_1_behavPayoff_of hβ'] at this
      simp only [fig214_1Beh, ↓reduceIte] at this
      exact ((hq _).2).mp (le_antisymm ((hq _).1) (by linarith))
    · rintro ⟨hβ, hp⟩
      refine ⟨fun _ => hβ, fun i β' hβ' => ?_⟩
      cases i
      rw [fig214_1_update, fig214_1_behavPayoff_of hβ', fig214_1_behavPayoff_of hβ, hp]
      linarith [(hq (β' (fig214_1Form.infoOf fig214_1_hm0) 0)).1]
  refine ⟨fun p => (fig214_1_behavPayoff p).2, hq, hNE,
    (claim_11_5_e).2 _ fun _ => MWG.NoncooperativeGames.isMixedStrategy_pureMixed _,
    fun h => ?_, fun σ β _ hβ e => ?_⟩
  · have hβ := (hNE (fig214_1Form.pureBehav fig214_1PureA)).mp h
    have : (fig214_1Form.pureBehav fig214_1PureA) (fig214_1Form.infoOf fig214_1_hm0) 0 = 1 := by
      simp [ImperfectGameForm.pureBehav, fig214_1PureA]
    rw [this] at hβ
    norm_num at hβ
  · have hb : β = fun _ => β () := funext fun j => by cases j; rfl
    rw [hb] at hβ e
    obtain ⟨hβ', hp⟩ := (hNE _).mp hβ
    rw [(claim_11_5_e).1, fig214_1_behavPayoff_of hβ', hp] at e
    norm_num at e

end OR.ImperfectInformation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercise 217.2: splitting an information set (O&R, p. 217)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 11, Exercise 217.2: `Γ₂` has no
chance moves and `Γ₁` differs from `Γ₂` only in that one information set of player 1 in `Γ₂` is
split into two information sets in `Γ₁`; every Nash equilibrium in pure strategies of `Γ₂`
corresponds to a Nash equilibrium of `Γ₁`, and the requirement that there be no chance moves is
essential.

Finite games, payoffs `v i z` on terminal histories (lists); `purePayoff`, `IsPureNE`.

* `Follows s z`: the pure profile `s` takes, at every history along `z`, the action `z` takes.
  Without chance moves `O(s)(z)` is `1` if `s` follows `z` and `0` otherwise
  (`outcomeProb_eq_follows`), and some terminal history is followed (`exists_follows`).
* `Refines F₁ F₂` (same histories and players, every information set of `F₁` inside one of
  `F₂`) and `SplitsInfoSet F₁ F₂ i S₁ S₂` (Exercise 217.2's situation: `S₁ ∪ S₂` is an
  information set of `i` in `F₂`, `S₁` and `S₂` are information sets of `F₁`, all other
  information sets agree; `SplitsInfoSet.refines`).
* `isPureNE_of_refines`: without chance moves, if no history of a split information set is a
  proper initial segment of another one of it, every pure equilibrium `s` of `F₂` is, read in
  `F₁` (`refineStrategy`, the same action at every history), a pure equilibrium of `F₁` with the
  same outcome. A deviation of `F₁` is copied along its (deterministic) path by a strategy of
  `F₂` (`pathStrategy`).
* **Exercise 217.2 (a)** (`exercise_217_2_a`, corrected): the hypothesis that no history of the
  split information set is a proper initial segment of another one is needed and is added; it
  holds without absent-mindedness, e.g. under perfect recall (`noPrefix_of_noAbsentMindedness`).
  As printed the claim is false (`exercise_217_2_a_printed_false`): in Figure 214.1 (`Γ₂`, no
  chance moves) split into `{∅}` and `{a}` (`Γ₁`), payoff `1` after `(a, b)` and `0` otherwise,
  every pure profile of `Γ₂` is an equilibrium with payoff `0`, while every pure equilibrium of
  `Γ₁` has payoff `1`.
* **Exercise 217.2 (b)** (`exercise_217_2_b`): with a chance move the result fails even without
  absent-mindedness: chance chooses `H` or `T`, the player then guesses; in `Γ₂` she does not
  observe chance (both guesses are equilibria with payoff `1/2`), in `Γ₁` she does, and every
  pure equilibrium of `Γ₁` has payoff `1`.
-/

namespace OR.ImperfectInformation

open OR.StrategicGames OR.PerfectInformation Function

variable {N A : Type*}

namespace ImperfectGameForm

variable (F : ImperfectGameForm N A) (hfin : F.base.form.H.Finite)

/-! ### Pure profiles: payoffs, equilibria and the path they follow -/

/-- Player `i`'s expected payoff `∑_{z ∈ Z} O(s)(z) vᵢ(z)` from the pure profile `s`, for
payoffs `v` on the terminal histories. -/
noncomputable def purePayoff (v : N → List A → ℝ) (s : Profile F.PureStrategy) (i : N) : ℝ :=
  ∑ z ∈ F.termSet hfin, F.outcomeProb s z * v i z

/-- A Nash equilibrium in pure strategies: no player gains by deviating to another pure
strategy. -/
def IsPureNE [DecidableEq N] (v : N → List A → ℝ) (s : Profile F.PureStrategy) : Prop :=
  ∀ i t, F.purePayoff hfin v (update s i t) i ≤ F.purePayoff hfin v s i

theorem outcomeProb_nonneg (s : Profile F.PureStrategy) (z : List A) : 0 ≤ F.outcomeProb s z := by
  unfold outcomeProb
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

variable (h0 : F.base.form.IsNonterminal [])

include h0 in
/-- The outcome of a pure profile is a probability distribution on `Z`. -/
theorem sum_outcomeProb [Finite A] (s : Profile F.PureStrategy) :
    ∑ z ∈ F.termSet hfin, F.outcomeProb s z = 1 := by
  classical
  have := Fintype.ofFinite A
  rw [← ((F.claim_11_4_d hfin h0 (fun _ _ => 0) (fun j => F.pureBehav (s j))).2.2.2
    fun j => F.isBehavioral_pureBehav (s j)).2]
  exact Finset.sum_congr rfl fun z hz =>
    (F.behavOutcome_pureBehav hfin h0 _ s ((F.mem_termSet hfin).mp hz)).symm

include h0 in
/-- If the outcome of `s` is the terminal history `z₀` for sure, the payoff is `vᵢ(z₀)`. -/
theorem purePayoff_of_outcomeProb_eq_one [Finite A] {s : Profile F.PureStrategy} {z₀ : List A}
    (hz₀ : z₀ ∈ F.termSet hfin) (h1 : F.outcomeProb s z₀ = 1) (v : N → List A → ℝ) (i : N) :
    F.purePayoff hfin v s i = v i z₀ := by
  classical
  have hsum := F.sum_outcomeProb hfin h0 s
  rw [← Finset.add_sum_erase _ _ hz₀, h1] at hsum
  have hz : ∀ z ∈ (F.termSet hfin).erase z₀, F.outcomeProb s z = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun z _ => F.outcomeProb_nonneg s z).mp (by linarith)
  unfold purePayoff
  rw [← Finset.add_sum_erase _ _ hz₀, h1, one_mul,
    Finset.sum_eq_zero fun z hz' => by rw [hz z hz', zero_mul], add_zero]

/-- The pure profile `s` follows the history `z`: at every history `q` along `z` after which a
player moves, that player's strategy takes the action `z` takes after `q`. -/
def Follows (s : Profile F.PureStrategy) (z : List A) : Prop :=
  ∀ q a, q ++ [a] <+: z → ∀ j (hm : MovesAt F.base j q), (s j (F.infoOf hm)).1 = a

/-- `q ++ [a] <+: z ++ [b]` iff `q ++ [a] = z ++ [b]` or `q ++ [a] <+: z`. -/
theorem append_singleton_prefix_iff {q z : List A} {a b : A} :
    q ++ [a] <+: z ++ [b] ↔ (q = z ∧ a = b) ∨ q ++ [a] <+: z := by
  rw [List.prefix_concat_iff]
  refine or_congr ⟨fun e => ?_, fun ⟨e1, e2⟩ => by rw [e1, e2]⟩ Iff.rfl
  obtain ⟨e1, e2⟩ := List.append_inj' e rfl
  exact ⟨e1, by simpa using e2⟩

theorem follows_nil (s : Profile F.PureStrategy) : F.Follows s [] := fun q a h => by
  have := List.prefix_nil.mp h
  simp at this

theorem follows_append {s : Profile F.PureStrategy} {j : N} {q : List A}
    (hm : MovesAt F.base j q) (a : A) :
    F.Follows s (q ++ [a]) ↔ F.Follows s q ∧ (s j (F.infoOf hm)).1 = a := by
  refine ⟨fun H => ⟨fun q' a' hp => H q' a' (hp.trans (List.prefix_append _ _)),
    H q a (List.prefix_refl _) j hm⟩, fun ⟨H1, H2⟩ q' a' hp j' hm' => ?_⟩
  rcases append_singleton_prefix_iff.mp hp with ⟨rfl, rfl⟩ | hp'
  · obtain rfl := hm'.unique hm
    exact H2
  · exact H1 q' a' hp' j' hm'

/-- Without chance moves every nonterminal history is a history of some player. -/
theorem exists_movesAt_of_noChance (hnc : ∀ h, ¬ F.base.IsChanceHistory h) {q : List A}
    (hn : F.base.form.IsNonterminal q) : ∃ j, MovesAt F.base j q := by
  cases hp : F.base.form.player q with
  | none => exact absurd ⟨hn, hp⟩ (hnc q)
  | some j => exact ⟨j, hn, hp⟩

open Classical in
/-- Without chance moves the behavioral outcome of a pure profile at a history `z` is `1` if the
profile follows `z` and `0` otherwise. -/
theorem behavOutcome_pure_eq [DecidableEq A] [Fintype A] (hnc : ∀ h, ¬ F.base.IsChanceHistory h)
    (u : N → F.base.form.Terminal → ℝ) (s : Profile F.PureStrategy) :
    ∀ z ∈ F.base.form.H, F.behavOutcome hfin h0 u (fun j => F.pureBehav (s j)) z =
      if F.Follows s z then 1 else 0 := by
  intro z
  induction z using List.reverseRecOn with
  | nil =>
    intro _
    simp only [F.follows_nil s, ↓reduceIte, behavOutcome_nil]
  | append_singleton q a ih =>
    intro hq
    have hn : F.base.form.IsNonterminal q := F.base.form.isNonterminal_iff.mpr ⟨a, hq⟩
    obtain ⟨j, hm⟩ := F.exists_movesAt_of_noChance hnc hn
    rw [F.behavOutcome_append_movesAt hfin h0 u _ hm a, ih hn.1, F.follows_append hm a]
    simp only [behavAt, pureBehav]
    by_cases h1 : F.Follows s q <;> by_cases h2 : (s j (F.infoOf hm)).1 = a <;> simp [h1, h2]

include hfin h0 in
open Classical in
/-- Without chance moves `O(s)(z)` is `1` if `s` follows the terminal history `z`, else `0`. -/
theorem outcomeProb_eq_follows [Finite A] (hnc : ∀ h, ¬ F.base.IsChanceHistory h)
    (s : Profile F.PureStrategy) {z : List A} (hz : F.base.form.IsFiniteTerminal z) :
    F.outcomeProb s z = if F.Follows s z then 1 else 0 := by
  have := Fintype.ofFinite A
  rw [← F.behavOutcome_pureBehav hfin h0 (fun _ _ => 0) s hz]
  exact F.behavOutcome_pure_eq hfin h0 hnc _ s z hz.1

include h0 in
/-- Without chance moves a pure profile follows some terminal history, its outcome. -/
theorem exists_follows [Finite A] (hnc : ∀ h, ¬ F.base.IsChanceHistory h)
    (s : Profile F.PureStrategy) :
    ∃ z ∈ F.termSet hfin, F.Follows s z ∧ F.outcomeProb s z = 1 := by
  classical
  obtain ⟨z, hz, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [F.sum_outcomeProb hfin h0 s]; exact one_ne_zero)
  rw [F.outcomeProb_eq_follows hfin h0 hnc s ((F.mem_termSet hfin).mp hz)] at hne
  by_cases hf : F.Follows s z
  · refine ⟨z, hz, hf, ?_⟩
    rw [F.outcomeProb_eq_follows hfin h0 hnc s ((F.mem_termSet hfin).mp hz)]
    simp [hf]
  · simp [hf] at hne

include h0 in
/-- Without chance moves the payoff of a pure profile is the payoff of the terminal history it
follows. -/
theorem purePayoff_of_follows [Finite A] (hnc : ∀ h, ¬ F.base.IsChanceHistory h)
    {s : Profile F.PureStrategy} {z : List A} (hz : z ∈ F.termSet hfin) (hf : F.Follows s z)
    (v : N → List A → ℝ) (i : N) : F.purePayoff hfin v s i = v i z := by
  classical
  refine F.purePayoff_of_outcomeProb_eq_one hfin h0 hz ?_ v i
  rw [F.outcomeProb_eq_follows hfin h0 hnc s ((F.mem_termSet hfin).mp hz)]
  simp [hf]

/-- A member of an information set of `j` is a history of `j` whose information set it is. -/
theorem infoSet_spec {j : N} (S : F.InfoSet j) {h : List A} (hh : h ∈ S.1) :
    MovesAt F.base j h ∧ F.info h = S.1 := by
  obtain ⟨g, hg, e⟩ := S.2
  rw [← e] at hh ⊢
  exact ⟨F.info_movesAt j g hg h hh, F.info_eq j g hg h hh⟩

end ImperfectGameForm

/-! ### Refinements of the information partitions -/

/-- `F₁` refines `F₂`: the same histories, player function and chance moves, and every
information set of `F₁` lies inside an information set of `F₂`. -/
def Refines (F₁ F₂ : ImperfectGameForm N A) : Prop :=
  F₁.base = F₂.base ∧ ∀ j h, MovesAt F₂.base j h → F₁.info h ⊆ F₂.info h

/-- **Exercise 217.2** (O&R, p. 217), the situation. `Γ₁` (`F₁`) differs from `Γ₂` (`F₂`) only
in that the information set `S₁ ∪ S₂` of player `i` in `Γ₂` is split into the two information
sets `S₁` and `S₂` (nonempty, disjoint) in `Γ₁`. -/
def SplitsInfoSet (F₁ F₂ : ImperfectGameForm N A) (i : N) (S₁ S₂ : Set (List A)) : Prop :=
  F₁.base = F₂.base ∧ S₁.Nonempty ∧ S₂.Nonempty ∧ Disjoint S₁ S₂ ∧ S₁ ∪ S₂ ∈ F₂.infoSets i ∧
    (∀ h ∈ S₁, F₁.info h = S₁) ∧ (∀ h ∈ S₂, F₁.info h = S₂) ∧
    ∀ j h, MovesAt F₂.base j h → h ∉ S₁ ∪ S₂ → F₁.info h = F₂.info h

/-- Splitting an information set refines the partition; only histories of the split set change
their information set, and there `F₂`'s information set is `S₁ ∪ S₂`. -/
theorem SplitsInfoSet.refines {F₁ F₂ : ImperfectGameForm N A} {i : N} {S₁ S₂ : Set (List A)}
    (hS : SplitsInfoSet F₁ F₂ i S₁ S₂) :
    Refines F₁ F₂ ∧ ∀ j h, MovesAt F₂.base j h → F₁.info h ≠ F₂.info h →
      F₂.info h = S₁ ∪ S₂ := by
  obtain ⟨hb, -, -, -, ⟨g, hg, hgS⟩, h1, h2, hrest⟩ := hS
  have hS2 : ∀ h ∈ S₁ ∪ S₂, F₂.info h = S₁ ∪ S₂ := fun h hh => by
    rw [← hgS] at hh ⊢
    exact F₂.info_eq i g hg h hh
  refine ⟨⟨hb, fun j h hm => ?_⟩, fun j h hm hne => ?_⟩
  · by_cases hh : h ∈ S₁ ∪ S₂
    · rw [hS2 h hh]
      rcases hh with hh | hh
      · rw [h1 h hh]
        exact Set.subset_union_left
      · rw [h2 h hh]
        exact Set.subset_union_right
    · rw [hrest j h hm hh]
  · by_contra hne'
    exact hne (hrest j h hm fun hh => hne' (hS2 h hh))

namespace ImperfectGameForm

/-- Without absent-mindedness no history of an information set is a proper initial segment of
another one. -/
theorem noPrefix_of_noAbsentMindedness {F : ImperfectGameForm N A} (hNA : F.NoAbsentMindedness)
    {i : N} {g : List A} (hg : MovesAt F.base i g) :
    ∀ h₁ ∈ F.info g, ∀ h₂ ∈ F.info g, h₁ <+: h₂ → h₁ = h₂ := by
  intro h₁ hh₁ h₂ hh₂ hp
  have hm₁ := F.info_movesAt i g hg h₁ hh₁
  refine hNA i h₁ hm₁ h₂ ?_ hp
  rw [F.info_eq i g hg h₁ hh₁]
  exact hh₂

open Classical in
/-- A pure strategy of `F₂` read in a refinement `F₁`: the action at an information set of `F₁`
is the one taken at the information set of `F₂` containing it. -/
noncomputable def refineStrategy {F₁ F₂ : ImperfectGameForm N A} (hR : Refines F₁ F₂) {j : N}
    (s : F₂.PureStrategy j) : F₁.PureStrategy j := fun S =>
  ⟨(s (F₂.infoOf (hR.1 ▸ S.2.choose_spec.1 : MovesAt F₂.base j S.2.choose))).1, by
    intro h hh
    have hg := S.2.choose_spec
    have hm₂ : MovesAt F₂.base j S.2.choose := hR.1 ▸ hg.1
    have hh₂ : h ∈ F₂.info S.2.choose := hR.2 j _ hm₂ (by rw [hg.2]; exact hh)
    have ha := (s (F₂.infoOf hm₂)).2 _ hh₂
    have hH : F₁.base.form.H = F₂.base.form.H := by rw [hR.1]
    exact (Set.ext_iff.mp hH _).mpr ha⟩

/-- `refineStrategy s` takes at every history the action `s` takes there. -/
theorem refineStrategy_apply {F₁ F₂ : ImperfectGameForm N A} (hR : Refines F₁ F₂) {j : N}
    (s : F₂.PureStrategy j) {h : List A} (hm₁ : MovesAt F₁.base j h) (hm₂ : MovesAt F₂.base j h) :
    (refineStrategy hR s (F₁.infoOf hm₁)).1 = (s (F₂.infoOf hm₂)).1 := by
  have hg := (F₁.infoOf hm₁).2.choose_spec
  have hm₂' : MovesAt F₂.base j (F₁.infoOf hm₁).2.choose := hR.1 ▸ hg.1
  have hhg : h ∈ F₁.info (F₁.infoOf hm₁).2.choose := by
    rw [hg.2]
    exact F₁.mem_info j h hm₁
  have e : F₂.infoOf hm₂' = F₂.infoOf hm₂ :=
    Subtype.ext (F₂.info_eq j _ hm₂' h (hR.2 j _ hm₂' hhg)).symm
  change (s (F₂.infoOf hm₂')).1 = _
  rw [e]

open Classical in
/-- A pure strategy of `F₂` copying the pure strategy `t` of the refinement `F₁` along the
history `z`: at an information set of `F₂` met along `z` it takes the action `t` takes at (a
chosen) one of its histories along `z`. -/
noncomputable def pathStrategy {F₁ F₂ : ImperfectGameForm N A} (hR : Refines F₁ F₂) {j : N}
    (t : F₁.PureStrategy j) (z : List A) : F₂.PureStrategy j := fun S =>
  if hS : ∃ h' ∈ S.1, ∃ b, h' ++ [b] <+: z then
    ⟨(t (F₁.infoOf (hR.1 ▸ (F₂.infoSet_spec S hS.choose_spec.1).1 :
        MovesAt F₁.base j hS.choose))).1, by
      have hsp := F₂.infoSet_spec S hS.choose_spec.1
      have hm₁ : MovesAt F₁.base j hS.choose := hR.1 ▸ hsp.1
      have ha := (t (F₁.infoOf hm₁)).2 _ (F₁.mem_info j _ hm₁)
      rw [hR.1] at ha
      intro h hh
      rw [← hsp.2] at hh
      exact (F₂.info_actions j _ hsp.1 h hh _).mp ha⟩
  else F₂.somePure j S

/-- Along `z`, `pathStrategy t z` takes the action of `t`, provided that the information sets of
`F₂` that `F₁` splits contain no history that is a proper initial segment of another. -/
theorem pathStrategy_apply {F₁ F₂ : ImperfectGameForm N A} (hR : Refines F₁ F₂)
    (hpre : ∀ j h, MovesAt F₂.base j h → F₁.info h ≠ F₂.info h →
      ∀ h₁ ∈ F₂.info h, ∀ h₂ ∈ F₂.info h, h₁ <+: h₂ → h₁ = h₂)
    {j : N} (t : F₁.PureStrategy j) {z q : List A} {a : A} (hqa : q ++ [a] <+: z)
    (hm₁ : MovesAt F₁.base j q) (hm₂ : MovesAt F₂.base j q) :
    (pathStrategy hR t z (F₂.infoOf hm₂)).1 = (t (F₁.infoOf hm₁)).1 := by
  have hS : ∃ h' ∈ (F₂.infoOf hm₂).1, ∃ b, h' ++ [b] <+: z :=
    ⟨q, F₂.mem_info j q hm₂, a, hqa⟩
  unfold pathStrategy
  split_ifs
  have hsp := F₂.infoSet_spec (F₂.infoOf hm₂) hS.choose_spec.1
  set h' := hS.choose with hh'
  have hh'q : h' ∈ F₂.info q := hS.choose_spec.1
  have hm₁h : MovesAt F₁.base j h' := hR.1 ▸ hsp.1
  change (t (F₁.infoOf hm₁h)).1 = _
  suffices e : F₁.info h' = F₁.info q by
    rw [show F₁.infoOf hm₁h = F₁.infoOf hm₁ from Subtype.ext e]
  by_cases hq : F₁.info q = F₂.info q
  · rw [← hq] at hh'q
    exact F₁.info_eq j q hm₁ h' hh'q
  · obtain ⟨b, hb⟩ := hS.choose_spec.2
    have hp1 : h' <+: z := (List.prefix_append _ _).trans hb
    have hp2 : q <+: z := (List.prefix_append _ _).trans hqa
    have hq' := hpre j q hm₂ hq
    rcases le_total h'.length q.length with hl | hl
    · rw [hq' h' hh'q q (F₂.mem_info j q hm₂) (List.prefix_of_prefix_length_le hp1 hp2 hl)]
    · rw [hq' q (F₂.mem_info j q hm₂) h' hh'q (List.prefix_of_prefix_length_le hp2 hp1 hl)]

/-- **Exercise 217.2 (a)**, general form. Let `F₁` refine `F₂`, with no chance moves, and
suppose no information set of `F₂` that `F₁` splits contains a history that is a proper
initial segment of another one of it. Then every Nash equilibrium `s` in pure strategies of `F₂`
corresponds to a Nash equilibrium of `F₁`: the profile taking the same action at every history
(`refineStrategy`), which has the same outcome. -/
theorem isPureNE_of_refines [DecidableEq N] [Finite A] {F₁ F₂ : ImperfectGameForm N A}
    (hR : Refines F₁ F₂)
    (hfin₁ : F₁.base.form.H.Finite) (hfin₂ : F₂.base.form.H.Finite)
    (h0 : F₂.base.form.IsNonterminal []) (hnc : ∀ h, ¬ F₂.base.IsChanceHistory h)
    (hpre : ∀ j h, MovesAt F₂.base j h → F₁.info h ≠ F₂.info h →
      ∀ h₁ ∈ F₂.info h, ∀ h₂ ∈ F₂.info h, h₁ <+: h₂ → h₁ = h₂)
    (v : N → List A → ℝ) {s : Profile F₂.PureStrategy} (hs : F₂.IsPureNE hfin₂ v s) :
    ∃ s₁ : Profile F₁.PureStrategy,
      (∀ j h (hm₁ : MovesAt F₁.base j h) (hm₂ : MovesAt F₂.base j h),
        (s₁ j (F₁.infoOf hm₁)).1 = (s j (F₂.infoOf hm₂)).1) ∧
      (∀ z, F₁.base.form.IsFiniteTerminal z → F₁.outcomeProb s₁ z = F₂.outcomeProb s z) ∧
      F₁.IsPureNE hfin₁ v s₁ := by
  classical
  have hb := hR.1
  have h01 : F₁.base.form.IsNonterminal [] := hb ▸ h0
  have hnc1 : ∀ h, ¬ F₁.base.IsChanceHistory h := fun h hc => hnc h (hb ▸ hc)
  have hmv : ∀ j h, MovesAt F₁.base j h → MovesAt F₂.base j h := fun j h hm => hb ▸ hm
  have hterm : ∀ z, z ∈ F₁.termSet hfin₁ ↔ z ∈ F₂.termSet hfin₂ := fun z => by
    rw [F₁.mem_termSet, F₂.mem_termSet, hb]
  -- a profile of `F₁` and one of `F₂` that agree along `z` follow `z` together
  have hfol : ∀ (s₁ : Profile F₁.PureStrategy) (s₂ : Profile F₂.PureStrategy) (z : List A),
      (∀ q a, q ++ [a] <+: z → ∀ j (hm₁ : MovesAt F₁.base j q) (hm₂ : MovesAt F₂.base j q),
        (s₁ j (F₁.infoOf hm₁)).1 = (s₂ j (F₂.infoOf hm₂)).1) →
      (F₁.Follows s₁ z ↔ F₂.Follows s₂ z) := by
    intro s₁ s₂ z hag
    refine ⟨fun H q a hqa j hm₂ => ?_, fun H q a hqa j hm₁ => ?_⟩
    · have hm₁ : MovesAt F₁.base j q := hb ▸ hm₂
      rw [← hag q a hqa j hm₁ hm₂]
      exact H q a hqa j hm₁
    · rw [hag q a hqa j hm₁ (hmv j q hm₁)]
      exact H q a hqa j (hmv j q hm₁)
  let s₁ : Profile F₁.PureStrategy := fun j => refineStrategy hR (s j)
  have hag₁ : ∀ j h (hm₁ : MovesAt F₁.base j h) (hm₂ : MovesAt F₂.base j h),
      (s₁ j (F₁.infoOf hm₁)).1 = (s j (F₂.infoOf hm₂)).1 := fun j h hm₁ hm₂ =>
    refineStrategy_apply hR (s j) hm₁ hm₂
  have hout : ∀ z, F₁.base.form.IsFiniteTerminal z → F₁.outcomeProb s₁ z = F₂.outcomeProb s z := by
    intro z hz
    have hz₂ : F₂.base.form.IsFiniteTerminal z := hb ▸ hz
    rw [F₁.outcomeProb_eq_follows hfin₁ h01 hnc1 s₁ hz,
      F₂.outcomeProb_eq_follows hfin₂ h0 hnc s hz₂,
      hfol s₁ s z fun q a _ j hm₁ hm₂ => hag₁ j q hm₁ hm₂]
  -- the payoff of `s₁` in `F₁` is that of `s` in `F₂`
  obtain ⟨z₀, hz₀, hf₀, -⟩ := F₂.exists_follows hfin₂ h0 hnc s
  have hpay₀ : ∀ i, F₁.purePayoff hfin₁ v s₁ i = F₂.purePayoff hfin₂ v s i := fun i => by
    rw [F₂.purePayoff_of_follows hfin₂ h0 hnc hz₀ hf₀,
      F₁.purePayoff_of_follows hfin₁ h01 hnc1 ((hterm z₀).mpr hz₀)
        ((hfol s₁ s z₀ fun q a _ j hm₁ hm₂ => hag₁ j q hm₁ hm₂).mpr hf₀)]
  refine ⟨s₁, hag₁, hout, fun j t => ?_⟩
  -- a deviation `t` of `j` in `F₁` is copied along its path by `pathStrategy t z`
  obtain ⟨z, hz, hf, -⟩ := F₁.exists_follows hfin₁ h01 hnc1 (update s₁ j t)
  have hf₂ : F₂.Follows (update s j (pathStrategy hR t z)) z := by
    refine (hfol _ _ z fun q a hqa j' hm₁ hm₂ => ?_).mp hf
    by_cases hj : j' = j
    · subst hj
      rw [update_self, update_self, pathStrategy_apply hR hpre t hqa hm₁ hm₂]
    · rw [update_of_ne hj, update_of_ne hj]
      exact hag₁ j' q hm₁ hm₂
  rw [F₁.purePayoff_of_follows hfin₁ h01 hnc1 hz hf, hpay₀,
    ← F₂.purePayoff_of_follows hfin₂ h0 hnc ((hterm z).mp hz) hf₂ v j]
  exact hs j _

/-- **Exercise 217.2 (a)** (O&R, p. 217), corrected. Let `Γ₂` (`F₂`) have no chance moves and let
`Γ₁` (`F₁`) differ from it only in that the information set `S₁ ∪ S₂` of player `i` is split into
`S₁` and `S₂`. If no history of `S₁ ∪ S₂` is a proper initial segment of another one (added
hypothesis; without it the claim is false, `exercise_217_2_a_printed_false`), every Nash
equilibrium in pure strategies of `Γ₂` corresponds to a Nash equilibrium of `Γ₁`: the profile
taking the same action at every history is a pure Nash equilibrium of `Γ₁` with the same
outcome. -/
theorem exercise_217_2_a [DecidableEq N] [Finite A] {F₁ F₂ : ImperfectGameForm N A} {i : N}
    {S₁ S₂ : Set (List A)} (hS : SplitsInfoSet F₁ F₂ i S₁ S₂)
    (hfin₁ : F₁.base.form.H.Finite) (hfin₂ : F₂.base.form.H.Finite)
    (h0 : F₂.base.form.IsNonterminal []) (hnc : ∀ h, ¬ F₂.base.IsChanceHistory h)
    (hpre : ∀ h₁ ∈ S₁ ∪ S₂, ∀ h₂ ∈ S₁ ∪ S₂, h₁ <+: h₂ → h₁ = h₂)
    (v : N → List A → ℝ) {s : Profile F₂.PureStrategy} (hs : F₂.IsPureNE hfin₂ v s) :
    ∃ s₁ : Profile F₁.PureStrategy,
      (∀ j h (hm₁ : MovesAt F₁.base j h) (hm₂ : MovesAt F₂.base j h),
        (s₁ j (F₁.infoOf hm₁)).1 = (s j (F₂.infoOf hm₂)).1) ∧
      (∀ z, F₁.base.form.IsFiniteTerminal z → F₁.outcomeProb s₁ z = F₂.outcomeProb s z) ∧
      F₁.IsPureNE hfin₁ v s₁ :=
  isPureNE_of_refines hS.refines.1 hfin₁ hfin₂ h0 hnc
    (fun j h hm hne => by rw [hS.refines.2 j h hm hne]; exact hpre) v hs

/-- **Exercise 217.2 (a)** (O&R, p. 217) when `Γ₂` has no absent-mindedness (in particular when it
has perfect recall): the added hypothesis of `exercise_217_2_a` then holds. -/
theorem exercise_217_2_a_of_noAbsentMindedness [DecidableEq N] [Finite A]
    {F₁ F₂ : ImperfectGameForm N A} {i : N} {S₁ S₂ : Set (List A)}
    (hS : SplitsInfoSet F₁ F₂ i S₁ S₂) (hfin₁ : F₁.base.form.H.Finite)
    (hfin₂ : F₂.base.form.H.Finite) (h0 : F₂.base.form.IsNonterminal [])
    (hnc : ∀ h, ¬ F₂.base.IsChanceHistory h) (hNA : F₂.NoAbsentMindedness)
    (v : N → List A → ℝ) {s : Profile F₂.PureStrategy} (hs : F₂.IsPureNE hfin₂ v s) :
    ∃ s₁ : Profile F₁.PureStrategy,
      (∀ j h (hm₁ : MovesAt F₁.base j h) (hm₂ : MovesAt F₂.base j h),
        (s₁ j (F₁.infoOf hm₁)).1 = (s j (F₂.infoOf hm₂)).1) ∧
      (∀ z, F₁.base.form.IsFiniteTerminal z → F₁.outcomeProb s₁ z = F₂.outcomeProb s z) ∧
      F₁.IsPureNE hfin₁ v s₁ := by
  obtain ⟨g, hg, hgS⟩ := hS.2.2.2.2.1
  refine exercise_217_2_a hS hfin₁ hfin₂ h0 hnc ?_ v hs
  rw [← hgS]
  exact noPrefix_of_noAbsentMindedness hNA hg

end ImperfectGameForm

/-! ### Exercise 217.2 (a) as printed: Figure 214.1 split -/

/-- The game form of Figure 214.1 has no chance moves. -/
theorem fig214_1_noChance : ∀ h, ¬ fig214_1Form.base.IsChanceHistory h :=
  fun _ hc => absurd hc.2 (Option.some_ne_none _)

/-- The payoffs of Exercise 217.2's first counterexample: `1` after `(a, b)` in Figure 214.1. -/
noncomputable def ex217_2aPay : Unit → List (Fin 2) → ℝ :=
  fun _ z => if z = [0, 1] then 1 else 0

/-- Figure 214.1 with its information set `{∅, a}` split into `{∅}` and `{a}`: the one-player
game with perfect information (`ofChance`). -/
noncomputable abbrev fig214_1Split : ImperfectGameForm Unit (Fin 2) := ofChance fig214_1Base

theorem fig214_1Split_hm0 : MovesAt fig214_1Split.base () [] := fig214_1_hm0

theorem fig214_1Split_hm1 : MovesAt fig214_1Split.base () [0] := fig214_1_hm1

theorem fig214_1Split_actionsAt (S : fig214_1Split.InfoSet ()) (a : Fin 2) :
    a ∈ fig214_1Split.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  intro h' hh'
  rw [Set.mem_singleton_iff.mp hh']
  refine fig214_1_mem_H.mpr ?_
  rcases fig214_1_movesAt_iff.mp hm with rfl | rfl
  · revert a
    decide
  · revert a
    decide

/-- The payoff of a pure profile in the split game: `1` iff it takes `a` at `∅` and `b` at `a`. -/
theorem fig214_1Split_purePayoff (s : Profile fig214_1Split.PureStrategy) :
    fig214_1Split.purePayoff fig214_1_H_finite ex217_2aPay s () =
      if (s () (fig214_1Split.infoOf fig214_1Split_hm0)).1 = 0 ∧
        (s () (fig214_1Split.infoOf fig214_1Split_hm1)).1 = 1 then 1 else 0 := by
  classical
  have hT : fig214_1Split.termSet fig214_1_H_finite = {[0, 0], [0, 1], [1]} := fig214_1_termSet
  have e1 := fig214_1Split.follows_append (s := s) fig214_1Split_hm1 1
  have e0 := fig214_1Split.follows_append (s := s) fig214_1Split_hm0 0
  simp only [List.nil_append, List.cons_append] at e0 e1
  have hf : fig214_1Split.Follows s [0, 1] ↔
      (s () (fig214_1Split.infoOf fig214_1Split_hm0)).1 = 0 ∧
        (s () (fig214_1Split.infoOf fig214_1Split_hm1)).1 = 1 := by
    rw [e1, e0]
    simp [fig214_1Split.follows_nil s]
  have v00 : ex217_2aPay () [0, 0] = 0 := by simp [ex217_2aPay]
  have v01 : ex217_2aPay () [0, 1] = 1 := by simp [ex217_2aPay]
  have v1 : ex217_2aPay () [1] = 0 := by simp [ex217_2aPay]
  unfold ImperfectGameForm.purePayoff
  rw [hT, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    fig214_1Split.outcomeProb_eq_follows fig214_1_H_finite fig214_1_h0 fig214_1_noChance s
      (fig214_1_terminal_iff.mpr (Or.inr (Or.inl rfl))), v00, v01, v1]
  by_cases hc : (s () (fig214_1Split.infoOf fig214_1Split_hm0)).1 = 0 ∧
      (s () (fig214_1Split.infoOf fig214_1Split_hm1)).1 = 1
  · have := hf.mpr hc
    simp [this, hc]
  · have : ¬ fig214_1Split.Follows s [0, 1] := fun h => hc (hf.mp h)
    simp [this, hc]

/-- In Figure 214.1 every pure profile yields `0` (`(a, b)` has probability zero). -/
theorem fig214_1_purePayoff (s : Profile fig214_1Form.PureStrategy) :
    fig214_1Form.purePayoff fig214_1_H_finite ex217_2aPay s () = 0 := by
  unfold ImperfectGameForm.purePayoff
  rw [fig214_1_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, fig214_1_outcomeProb_ab]
  simp [ex217_2aPay]

/-- **Exercise 217.2 (a) as printed is false** (O&R, p. 217). Take `Γ₂` = Figure 214.1 (no chance
moves; payoff `1` after `(a, b)`, `0` otherwise) and let `Γ₁` split its information set
`{∅, a}` into `{∅}` and `{a}`. Every pure profile of `Γ₂` is a Nash equilibrium (all yield `0`),
but every pure Nash equilibrium of `Γ₁` yields `1`, so no equilibrium of `Γ₂` corresponds to one
of `Γ₁` with the same outcome; in particular the equilibrium "always `a`" of `Γ₂`, read in `Γ₁`
(the same action at every history), is not an equilibrium of `Γ₁`. The information set split
contains `∅` and its continuation `a`, which the corrected `exercise_217_2_a` excludes. -/
theorem exercise_217_2_a_printed_false :
    SplitsInfoSet fig214_1Split fig214_1Form () {[]} {[0]} ∧
    (∀ h, ¬ fig214_1Form.base.IsChanceHistory h) ∧
    (∀ s, fig214_1Form.IsPureNE fig214_1_H_finite ex217_2aPay s ∧
      fig214_1Form.purePayoff fig214_1_H_finite ex217_2aPay s () = 0) ∧
    (∀ s₁, fig214_1Split.IsPureNE fig214_1_H_finite ex217_2aPay s₁ →
      fig214_1Split.purePayoff fig214_1_H_finite ex217_2aPay s₁ () = 1) ∧
    ¬ ∀ s : Profile fig214_1Form.PureStrategy,
      fig214_1Form.IsPureNE fig214_1_H_finite ex217_2aPay s →
      ∃ s₁ : Profile fig214_1Split.PureStrategy,
        (∀ j h (hm₁ : MovesAt fig214_1Split.base j h) (hm₂ : MovesAt fig214_1Form.base j h),
          (s₁ j (fig214_1Split.infoOf hm₁)).1 = (s j (fig214_1Form.infoOf hm₂)).1) ∧
        fig214_1Split.IsPureNE fig214_1_H_finite ex217_2aPay s₁ := by
  classical
  have hsplit : SplitsInfoSet fig214_1Split fig214_1Form () {[]} {[0]} := by
    refine ⟨rfl, ⟨[], rfl⟩, ⟨[0], rfl⟩, Set.disjoint_singleton.mpr (by decide),
      ⟨[], fig214_1_hm0, ?_⟩, fun h hh => ?_, fun h hh => ?_, fun j h hm hh => ?_⟩
    · ext x
      simp only [mem_info_ofLists, fig214_1Info, List.mem_cons, List.not_mem_nil, or_false,
        Set.mem_union, Set.mem_singleton_iff]
    · rw [Set.mem_singleton_iff.mp hh]
      rfl
    · rw [Set.mem_singleton_iff.mp hh]
      rfl
    · rcases fig214_1_movesAt_iff.mp hm with rfl | rfl <;> simp at hh
  have hall : ∀ s, fig214_1Form.IsPureNE fig214_1_H_finite ex217_2aPay s ∧
      fig214_1Form.purePayoff fig214_1_H_finite ex217_2aPay s () = 0 := fun s =>
    ⟨fun i t => by rw [fig214_1_purePayoff, fig214_1_purePayoff], fig214_1_purePayoff s⟩
  -- the deviation taking `a` at `∅` and `b` at `a`
  let t : fig214_1Split.PureStrategy () := fun S =>
    if [] ∈ S.1 then ⟨0, fig214_1Split_actionsAt S 0⟩ else ⟨1, fig214_1Split_actionsAt S 1⟩
  have ht0 : (t (fig214_1Split.infoOf fig214_1Split_hm0)).1 = 0 := by
    simp [t, ImperfectGameForm.infoOf, ofChance]
  have ht1 : (t (fig214_1Split.infoOf fig214_1Split_hm1)).1 = 1 := by
    simp [t, ImperfectGameForm.infoOf, ofChance]
  have hne1 : ∀ s₁, fig214_1Split.IsPureNE fig214_1_H_finite ex217_2aPay s₁ →
      fig214_1Split.purePayoff fig214_1_H_finite ex217_2aPay s₁ () = 1 := by
    intro s₁ hs₁
    have hd := hs₁ () t
    rw [fig214_1_update, fig214_1Split_purePayoff, fig214_1Split_purePayoff] at hd
    simp only [ht0, ht1, and_self, ↓reduceIte] at hd
    rw [fig214_1Split_purePayoff]
    split_ifs at hd ⊢ <;> first | rfl | (norm_num at hd)
  refine ⟨hsplit, fig214_1_noChance, hall, hne1, fun H => ?_⟩
  obtain ⟨s₁, hag, hs₁⟩ := H (fun _ => fig214_1PureA) (hall _).1
  have h1 := hne1 s₁ hs₁
  rw [fig214_1Split_purePayoff, hag () [0] fig214_1Split_hm1 fig214_1_hm1] at h1
  simp [fig214_1PureA] at h1

/-! ### Exercise 217.2 (b): chance moves are essential -/

/-- The histories of the counterexample of Exercise 217.2 (b): chance chooses `H = 0` or `T = 1`,
then the player guesses `0` or `1`. -/
def ex217_2Hist : List (List (Fin 2)) := [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1]]

/-- Chance moves at the root, the player after it. -/
def ex217_2Player : List (Fin 2) → Option Unit
  | [] => none
  | _ => some ()

/-- The game form with chance moves of Exercise 217.2 (b) (a fair coin). -/
noncomputable abbrev ex217_2Base : ChanceGameForm Unit (Fin 2) where
  form := ExtensiveGameForm.ofList ex217_2Hist (by decide) (by decide) ex217_2Player
  chance _ _ := PMF.uniformOfFintype (Fin 2)
  chance_mem h hc a ha := by
    clear ha
    obtain ⟨⟨⟨y, hy, rfl⟩, -⟩, hp⟩ := hc
    have key : ∀ a, ∀ h ∈ ex217_2Hist, ex217_2Player h = none →
        h ++ [a] ∈ ex217_2Hist := by decide
    exact ExtensiveGameForm.mem_ofList.mpr (key a h hy hp)

/-- The information sets of `Γ₂` in Exercise 217.2 (b): the player does not observe chance. -/
def ex217_2Info : List (Fin 2) → List (List (Fin 2))
  | [0] => [[0], [1]]
  | [1] => [[0], [1]]
  | _ => []

/-- `Γ₂` of Exercise 217.2 (b): one information set `{H, T}`. -/
noncomputable abbrev ex217_2Form : ImperfectGameForm Unit (Fin 2) :=
  ofLists ex217_2Base ex217_2Hist ex217_2Player (fun _ => Iff.rfl) (fun _ => rfl) ex217_2Info
    (by decide)

/-- `Γ₁` of Exercise 217.2 (b): the information set split into `{H}` and `{T}`. -/
noncomputable abbrev ex217_2Split : ImperfectGameForm Unit (Fin 2) := ofChance ex217_2Base

/-- The payoff of Exercise 217.2 (b): `1` for a correct guess. -/
noncomputable def ex217_2bPay : Unit → List (Fin 2) → ℝ :=
  fun _ z => if z = [0, 0] ∨ z = [1, 1] then 1 else 0

theorem ex217_2_movesAt_iff {h : List (Fin 2)} :
    MovesAt ex217_2Base () h ↔ h = [0] ∨ h = [1] := by
  rw [movesAt_iff_list (L := ex217_2Hist) (P := ex217_2Player) (fun _ => Iff.rfl)
    (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    decide
  · rintro (rfl | rfl) <;> decide

theorem ex217_2_mem_H {h : List (Fin 2)} : h ∈ ex217_2Base.form.H ↔ h ∈ ex217_2Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem ex217_2_finite : ex217_2Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite ex217_2Hist (by decide) (by decide) _)

theorem ex217_2_chance : ex217_2Base.IsChanceHistory [] := ⟨⟨by decide, 0, by decide⟩, rfl⟩

theorem ex217_2_half (c : Fin 2) : (ex217_2Base.chance [] ex217_2_chance c).toReal = 1 / 2 := by
  simp

theorem ex217_2_h0 : ex217_2Base.form.IsNonterminal [] := ex217_2_chance.1

theorem ex217_2_hm0 : MovesAt ex217_2Base () [0] := ex217_2_movesAt_iff.mpr (Or.inl rfl)

theorem ex217_2_hm1 : MovesAt ex217_2Base () [1] := ex217_2_movesAt_iff.mpr (Or.inr rfl)

theorem ex217_2Form_hm0 : MovesAt ex217_2Form.base () [0] := ex217_2_hm0

theorem ex217_2Form_hm1 : MovesAt ex217_2Form.base () [1] := ex217_2_hm1

theorem ex217_2Split_hm0 : MovesAt ex217_2Split.base () [0] := ex217_2_hm0

theorem ex217_2Split_hm1 : MovesAt ex217_2Split.base () [1] := ex217_2_hm1

theorem ex217_2_terminal_iff {z : List (Fin 2)} :
    ex217_2Base.form.IsFiniteTerminal z ↔ z = [0, 0] ∨ z = [0, 1] ∨ z = [1, 0] ∨ z = [1, 1] := by
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ ex217_2Hist, (∀ a : Fin 2, z ++ [a] ∉ ex217_2Hist) →
        z = [0, 0] ∨ z = [0, 1] ∨ z = [1, 0] ∨ z = [1, 1] := by decide
    exact key z (ex217_2_mem_H.mp hz) fun a h => ht a (ex217_2_mem_H.mpr h)
  · intro hz
    refine ⟨ex217_2_mem_H.mpr ?_, fun a ha => ?_⟩
    · rcases hz with rfl | rfl | rfl | rfl <;> decide
    · have h := ex217_2_mem_H.mp ha
      rcases hz with rfl | rfl | rfl | rfl <;> fin_cases a <;> simp [ex217_2Hist] at h

/-- The payoff of a pure profile in a game form with the histories, chance move and payoffs of
Exercise 217.2 (b): `1/2` for a correct guess after `H` plus `1/2` for a correct guess after
`T`. -/
theorem ex217_2_purePayoff (F : ImperfectGameForm Unit (Fin 2)) (hfin : F.base.form.H.Finite)
    (h0 : F.base.form.IsNonterminal []) (hc : F.base.IsChanceHistory [])
    (hhalf : ∀ c, (F.base.chance [] hc c).toReal = 1 / 2)
    (hterm : ∀ z, F.base.form.IsFiniteTerminal z ↔
      z = [0, 0] ∨ z = [0, 1] ∨ z = [1, 0] ∨ z = [1, 1])
    (hm0 : MovesAt F.base () [0]) (hm1 : MovesAt F.base () [1]) (s : Profile F.PureStrategy) :
    F.purePayoff hfin ex217_2bPay s () =
      1 / 2 * (if (s () (F.infoOf hm0)).1 = 0 then 1 else 0) +
        1 / 2 * (if (s () (F.infoOf hm1)).1 = 1 then 1 else 0) := by
  classical
  have hT : F.termSet hfin = {[0, 0], [0, 1], [1, 0], [1, 1]} := by
    ext z
    rw [F.mem_termSet hfin, hterm]
    simp
  have hcw : ∀ c : Fin 2, F.behavOutcome hfin h0 (fun _ _ => 0)
      (fun j => F.pureBehav (s j)) [c] = 1 / 2 := by
    intro c
    have := F.behavOutcome_append_chance hfin h0 (fun _ _ => 0) (fun j => F.pureBehav (s j))
      hc c
    rw [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul, hhalf] at this
    exact this
  have ho : ∀ c x : Fin 2, (hm : MovesAt F.base () [c]) →
      F.outcomeProb s [c, x] = 1 / 2 * (if (s () (F.infoOf hm)).1 = x then 1 else 0) := by
    intro c x hm
    rw [← F.behavOutcome_pureBehav hfin h0 (fun _ _ => 0) s
      ((hterm _).mpr (by fin_cases c <;> fin_cases x <;> simp))]
    have := F.behavOutcome_append_movesAt hfin h0 (fun _ _ => 0) (fun j => F.pureBehav (s j)) hm x
    simp only [List.cons_append, List.nil_append] at this
    rw [this, hcw c]
    simp [ImperfectGameForm.behavAt, ImperfectGameForm.pureBehav]
  unfold ImperfectGameForm.purePayoff
  rw [hT, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, ho 0 0 hm0, ho 0 1 hm0, ho 1 0 hm1,
    ho 1 1 hm1]
  simp [ex217_2bPay]

/-- **Exercise 217.2 (b)** (O&R, p. 217). The requirement that there be no chance moves is
essential. In `Γ₂` chance chooses `H` or `T` with probability `1/2` and the player, not
observing it, guesses (payoff `1` for a correct guess); `Γ₁` differs only in that her
information set `{H, T}` is split into `{H}` and `{T}`; `Γ₂` has no absent-mindedness, so the
hypothesis added in `exercise_217_2_a` holds. Every pure profile of `Γ₂` is a Nash equilibrium
with payoff `1/2`, while every pure Nash equilibrium of `Γ₁` yields `1`: no equilibrium of `Γ₂`
corresponds to one of `Γ₁` (with the same outcome, or taking the same actions). -/
theorem exercise_217_2_b :
    SplitsInfoSet ex217_2Split ex217_2Form () {[0]} {[1]} ∧ ex217_2Base.IsChanceHistory [] ∧
    ex217_2Form.NoAbsentMindedness ∧
    (∀ s, ex217_2Form.IsPureNE ex217_2_finite ex217_2bPay s ∧
      ex217_2Form.purePayoff ex217_2_finite ex217_2bPay s () = 1 / 2) ∧
    (∀ s₁, ex217_2Split.IsPureNE ex217_2_finite ex217_2bPay s₁ →
      ex217_2Split.purePayoff ex217_2_finite ex217_2bPay s₁ () = 1) ∧
    ∀ s : Profile ex217_2Form.PureStrategy, ∀ s₁ : Profile ex217_2Split.PureStrategy,
      (∀ j h (hm₁ : MovesAt ex217_2Split.base j h) (hm₂ : MovesAt ex217_2Form.base j h),
        (s₁ j (ex217_2Split.infoOf hm₁)).1 = (s j (ex217_2Form.infoOf hm₂)).1) →
      ¬ ex217_2Split.IsPureNE ex217_2_finite ex217_2bPay s₁ := by
  classical
  have hsplit : SplitsInfoSet ex217_2Split ex217_2Form () {[0]} {[1]} := by
    refine ⟨rfl, ⟨[0], rfl⟩, ⟨[1], rfl⟩, Set.disjoint_singleton.mpr (by decide),
      ⟨[0], ex217_2_hm0, ?_⟩, fun h hh => ?_, fun h hh => ?_, fun j h hm hh => ?_⟩
    · ext x
      simp only [mem_info_ofLists, ex217_2Info, List.mem_cons, List.not_mem_nil, or_false,
        Set.mem_union, Set.mem_singleton_iff]
    · rw [Set.mem_singleton_iff.mp hh]
      rfl
    · rw [Set.mem_singleton_iff.mp hh]
      rfl
    · rcases ex217_2_movesAt_iff.mp hm with rfl | rfl <;> simp at hh
  have hinfo : ex217_2Form.infoOf ex217_2Form_hm1 = ex217_2Form.infoOf ex217_2Form_hm0 :=
    Subtype.ext rfl
  have hpay₂ : ∀ s, ex217_2Form.purePayoff ex217_2_finite ex217_2bPay s () = 1 / 2 := by
    intro s
    rw [ex217_2_purePayoff ex217_2Form ex217_2_finite ex217_2_h0 ex217_2_chance ex217_2_half
      (fun _ => ex217_2_terminal_iff) ex217_2Form_hm0 ex217_2Form_hm1, hinfo]
    generalize (s () (ex217_2Form.infoOf ex217_2Form_hm0)).1 = x
    rcases (by fin_cases x <;> simp : x = 0 ∨ x = 1) with rfl | rfl <;> norm_num
  have hact : ∀ (S : ex217_2Split.InfoSet ()) (a : Fin 2), a ∈ ex217_2Split.actionsAt S.1 := by
    rintro ⟨_, h, hm, rfl⟩ a h' hh'
    rw [Set.mem_singleton_iff.mp hh']
    refine ex217_2_mem_H.mpr ?_
    rcases ex217_2_movesAt_iff.mp hm with rfl | rfl
    · revert a
      decide
    · revert a
      decide
  let t : ex217_2Split.PureStrategy () := fun S =>
    if [0] ∈ S.1 then ⟨0, hact S 0⟩ else ⟨1, hact S 1⟩
  have ht0 : (t (ex217_2Split.infoOf ex217_2Split_hm0)).1 = 0 := by
    simp [t, ImperfectGameForm.infoOf, ofChance]
  have ht1 : (t (ex217_2Split.infoOf ex217_2Split_hm1)).1 = 1 := by
    simp [t, ImperfectGameForm.infoOf, ofChance]
  have hpay₁ := ex217_2_purePayoff ex217_2Split ex217_2_finite ex217_2_h0 ex217_2_chance
    ex217_2_half (fun _ => ex217_2_terminal_iff) ex217_2Split_hm0 ex217_2Split_hm1
  have hne₁ : ∀ s₁, ex217_2Split.IsPureNE ex217_2_finite ex217_2bPay s₁ →
      ex217_2Split.purePayoff ex217_2_finite ex217_2bPay s₁ () = 1 := by
    intro s₁ hs₁
    have hd := hs₁ () t
    rw [fig214_1_update, hpay₁, hpay₁] at hd
    simp only [ht0, ht1, ↓reduceIte] at hd
    rw [hpay₁]
    generalize (s₁ () (ex217_2Split.infoOf ex217_2Split_hm0)).1 = x at hd ⊢
    generalize (s₁ () (ex217_2Split.infoOf ex217_2Split_hm1)).1 = y at hd ⊢
    rcases (by fin_cases x <;> simp : x = 0 ∨ x = 1) with rfl | rfl <;>
      rcases (by fin_cases y <;> simp : y = 0 ∨ y = 1) with rfl | rfl <;>
      first | (norm_num [Fin.ext_iff] at hd; done) | norm_num [Fin.ext_iff]
  refine ⟨hsplit, ex217_2_chance, fun i h hm h' hh' hp => ?_,
    fun s => ⟨fun i t => by rw [hpay₂, hpay₂], hpay₂ s⟩, hne₁, fun s s₁ hag hs₁ => ?_⟩
  · have hh2 : h' = [0] ∨ h' = [1] := by
      rcases ex217_2_movesAt_iff.mp hm with rfl | rfl <;>
        simpa [mem_info_ofLists, ex217_2Info] using hh'
    rcases ex217_2_movesAt_iff.mp hm with rfl | rfl <;> rcases hh2 with rfl | rfl <;>
      first | rfl | exact absurd hp (by decide)
  · have h1 := hne₁ s₁ hs₁
    rw [hpay₁, hag () [0] ex217_2Split_hm0 ex217_2Form_hm0,
      hag () [1] ex217_2Split_hm1 ex217_2Form_hm1, hinfo] at h1
    generalize (s () (ex217_2Form.infoOf ex217_2Form_hm0)).1 = x at h1
    rcases (by fin_cases x <;> simp : x = 0 ∨ x = 1) with rfl | rfl <;> norm_num at h1

end OR.ImperfectInformation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercises 217.1 and 217.3 (O&R, p. 217)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 11, end of §11.5.

* **Exercise 217.1** (Figure 217.1, `fig217Form`; actions `ℓ = 0`, `r = 1`): player 1 chooses,
  player 2 chooses without observing her, player 1 chooses again without remembering anything;
  she wins (`1, -1`) iff the three actions agree. A behavioral strategy of player 1 assures her
  winning probability `1/4` and no more (`exercise_217_1_a`: `min(pq, (1-p)(1-q)) ≤ 1/4`), while
  the mixed strategy `½ (ℓ, ℓ) + ½ (r, r)` assures her `1/2` (`exercise_217_1_b`).
* **Exercise 217.3** (the card game, `cardForm`): formulation as an extensive game with imperfect
  information (`exercise_217_3_a`: chance deals `H` or `L`, player 1 observes it, player 2 does
  not, perfect recall), and its Nash equilibria (`exercise_217_3_b`, `exercise_217_3_b_mixed`):
  the unique behavioral equilibrium has player 1 claim `H` with probability `1` holding `H` and
  `3/5` holding `L`, and player 2 insist with probability `2/5`; the unique mixed equilibrium is
  `3/5 (claim, claim) + 2/5 (claim, announce)` against `2/5 insist + 3/5 concede`; player 1's
  expected payoff is `3/5`.
-/

namespace OR.ImperfectInformation

open OR.StrategicGames OR.PerfectInformation Function

/-! ### Figure 217.1 -/

/-- The histories of Figure 217.1 (`ℓ = 0`, `r = 1`): three moves. -/
def fig217Hist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1],
    [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]

/-- Player 2 (`1`) moves after one move, player 1 (`0`) otherwise. -/
def fig217Player : List (Fin 2) → Fin 2
  | [_] => 1
  | _ => 0

/-- The histories and player function of Figure 217.1 (no chance moves). -/
noncomputable abbrev fig217Base : ChanceGameForm (Fin 2) (Fin 2) :=
  ofListNoChance fig217Hist (by decide) (by decide) fig217Player

/-- The information sets of Figure 217.1: `{∅}`, `{ℓ, r}` and the four histories of length two. -/
def fig217Info : List (Fin 2) → List (List (Fin 2))
  | [] => [[]]
  | [_] => [[0], [1]]
  | [_, _] => [[0, 0], [0, 1], [1, 0], [1, 1]]
  | _ => []

/-- **Figure 217.1** (O&R, p. 217): the game form of Exercise 217.1. -/
noncomputable abbrev fig217Form : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists fig217Base fig217Hist (fun h => some (fig217Player h)) (fun _ => Iff.rfl)
    (fun _ => rfl) fig217Info (by decide)

open Classical in
/-- The payoffs of Figure 217.1: `(1, -1)` after `(ℓ, ℓ, ℓ)` and `(r, r, r)`, `(0, 0)`
otherwise. -/
noncomputable def fig217Pay : Fin 2 → fig217Form.base.form.Terminal → ℝ :=
  fun i z => if z.1 = Sum.inl [0, 0, 0] ∨ z.1 = Sum.inl [1, 1, 1] then
    (if i = 0 then 1 else -1) else 0

theorem fig217_mem_H {h : List (Fin 2)} : h ∈ fig217Form.base.form.H ↔ h ∈ fig217Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem fig217_finite : fig217Form.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite fig217Hist (by decide) (by decide) _)

theorem fig217_movesAt_iff {i : Fin 2} {h : List (Fin 2)} :
    MovesAt fig217Form.base i h ↔ (h = [] ∧ i = 0) ∨ ((h = [0] ∨ h = [1]) ∧ i = 1) ∨
      ((h = [0, 0] ∨ h = [0, 1] ∨ h = [1, 0] ∨ h = [1, 1]) ∧ i = 0) := by
  rw [movesAt_iff_list (L := fig217Hist) (P := fun h => some (fig217Player h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl | rfl | rfl, rfl⟩) <;> decide

theorem fig217_hm0 : MovesAt fig217Form.base 0 [] := fig217_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem fig217_hmA (x : Fin 2) : MovesAt fig217Form.base 1 [x] := by
  refine fig217_movesAt_iff.mpr (Or.inr (Or.inl ⟨?_, rfl⟩))
  fin_cases x <;> simp

theorem fig217_hmB (x y : Fin 2) : MovesAt fig217Form.base 0 [x, y] := by
  refine fig217_movesAt_iff.mpr (Or.inr (Or.inr ⟨?_, rfl⟩))
  fin_cases x <;> fin_cases y <;> simp

theorem fig217_h0 : fig217Form.base.form.IsNonterminal [] := fig217_hm0.1

theorem fig217_infoOfA (x : Fin 2) : fig217Form.infoOf (fig217_hmA x) =
    fig217Form.infoOf (fig217_hmA 0) := by
  fin_cases x <;> exact Subtype.ext rfl

theorem fig217_infoOfB (x y : Fin 2) : fig217Form.infoOf (fig217_hmB x y) =
    fig217Form.infoOf (fig217_hmB 0 0) := by
  fin_cases x <;> fin_cases y <;> exact Subtype.ext rfl

theorem fig217_terminal_iff {z : List (Fin 2)} :
    fig217Form.base.form.IsFiniteTerminal z ↔ ∃ x y w : Fin 2, z = [x, y, w] := by
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ fig217Hist, (∀ a : Fin 2, z ++ [a] ∉ fig217Hist) →
        ∃ x y w : Fin 2, z = [x, y, w] := by decide
    exact key z (fig217_mem_H.mp hz) fun a h => ht a (fig217_mem_H.mpr h)
  · rintro ⟨x, y, w, rfl⟩
    refine ⟨fig217_mem_H.mpr ?_, fun a ha => ?_⟩
    · fin_cases x <;> fin_cases y <;> fin_cases w <;> decide
    · have h := fig217_mem_H.mp ha
      fin_cases x <;> fin_cases y <;> fin_cases w <;> fin_cases a <;> simp [fig217Hist] at h

theorem fig217_termSet : fig217Form.termSet fig217_finite =
    {[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]} := by
  ext z
  rw [fig217Form.mem_termSet, fig217_terminal_iff]
  constructor
  · rintro ⟨x, y, w, rfl⟩
    fin_cases x <;> fin_cases y <;> fin_cases w <;> simp
  · intro hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, rfl⟩

/-- Both actions are available at every information set of Figure 217.1. -/
theorem fig217_actionsAt {j : Fin 2} (S : fig217Form.InfoSet j) (a : Fin 2) :
    a ∈ fig217Form.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rw [fig217Form.actionsAt_info hm, ExtensiveGameForm.mem_actionSet, fig217_mem_H]
  rcases fig217_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨rfl | rfl, -⟩ |
      ⟨rfl | rfl | rfl | rfl, -⟩ <;>
    · revert a
      decide

/-- The payoffs of Figure 217.1 on the terminal histories. -/
theorem fig217_liftPayoff (x y w : Fin 2) :
    fig217Form.base.liftPayoff (fig217Pay 0) [x, y, w] =
      if [x, y, w] = [0, 0, 0] ∨ [x, y, w] = [1, 1, 1] then 1 else 0 := by
  have hz := fig217_terminal_iff.mpr ⟨x, y, w, rfl⟩
  simp only [ChanceGameForm.liftPayoff, hz, ↓reduceDIte, fig217Pay, Sum.inl.injEq, ↓reduceIte]

theorem fig217_n0 : ¬ MovesAt fig217Form.base 1 [] := fun h => by
  have := fig217_hm0.unique h
  exact absurd this (by decide)

theorem fig217_nA (x : Fin 2) : ¬ MovesAt fig217Form.base 0 [x] := fun h => by
  have := (fig217_hmA x).unique h
  exact absurd this (by decide)

theorem fig217_nB (x y : Fin 2) : ¬ MovesAt fig217Form.base 1 [x, y] := fun h => by
  have := (fig217_hmB x y).unique h
  exact absurd this (by decide)

/-- Player 1's factor of a behavioral strategy at `(x, y, w)` in Figure 217.1:
`β(∅)(x) · β(I)(w)` (`I` her second information set). -/
theorem fig217_weight0 (u : Fin 2 → fig217Form.base.form.Terminal → ℝ)
    (β : fig217Form.InfoSet 0 → Fin 2 → ℝ) (x y w : Fin 2) :
    fig217Form.behavWeight fig217_finite fig217_h0 u 0 β [x, y, w] =
      β (fig217Form.infoOf fig217_hm0) x * β (fig217Form.infoOf (fig217_hmB 0 0)) w := by
  have e1 := fig217Form.behavWeight_append_movesAt fig217_finite fig217_h0 u β fig217_hm0 x
  have e2 := fig217Form.behavWeight_append_of_not fig217_finite fig217_h0 u β
    (fig217_hmA x).1 (fig217_nA x) y
  have e3 := fig217Form.behavWeight_append_movesAt fig217_finite fig217_h0 u β
    (fig217_hmB x y) w
  simp only [List.nil_append, List.cons_append, ImperfectGameForm.behavWeight_nil, one_mul,
    ImperfectGameForm.behavAt, fig217_infoOfB] at e1 e2 e3
  rw [e3, e2, e1]

/-- Player 2's factor of a behavioral strategy at `(x, y, w)` in Figure 217.1: `β(J)(y)`. -/
theorem fig217_weight1 (u : Fin 2 → fig217Form.base.form.Terminal → ℝ)
    (β : fig217Form.InfoSet 1 → Fin 2 → ℝ) (x y w : Fin 2) :
    fig217Form.behavWeight fig217_finite fig217_h0 u 1 β [x, y, w] =
      β (fig217Form.infoOf (fig217_hmA 0)) y := by
  have e1 := fig217Form.behavWeight_append_of_not fig217_finite fig217_h0 u β fig217_h0
    fig217_n0 x
  have e2 := fig217Form.behavWeight_append_movesAt fig217_finite fig217_h0 u β
    (fig217_hmA x) y
  have e3 := fig217Form.behavWeight_append_of_not fig217_finite fig217_h0 u β
    (fig217_hmB x y).1 (fig217_nB x y) w
  simp only [List.nil_append, List.cons_append, ImperfectGameForm.behavWeight_nil,
    ImperfectGameForm.behavAt, fig217_infoOfA] at e1 e2 e3
  rw [e3, e2, e1, one_mul]

/-- There are no chance moves in Figure 217.1: chance's factor is `1`. -/
theorem fig217_chanceWeight (u : Fin 2 → fig217Form.base.form.Terminal → ℝ) (x y w : Fin 2) :
    fig217Form.chanceWeight fig217_finite fig217_h0 u [x, y, w] = 1 := by
  have e1 := (fig217Form.chanceWeight_append fig217_finite fig217_h0 u x).2 0 fig217_hm0
  have e2 := (fig217Form.chanceWeight_append fig217_finite fig217_h0 u y).2 1 (fig217_hmA x)
  have e3 := (fig217Form.chanceWeight_append fig217_finite fig217_h0 u w).2 0 (fig217_hmB x y)
  simp only [List.nil_append, List.cons_append] at e1 e2 e3
  rw [e3, e2, e1]
  rfl

/-- The behavioral outcome in Figure 217.1: `O(β)(x, y, w) = β₁(∅)(x) · β₂(J)(y) · β₁(I)(w)`. -/
theorem fig217_behavOutcome (β : (j : Fin 2) → fig217Form.InfoSet j → Fin 2 → ℝ)
    (x y w : Fin 2) :
    fig217Form.behavOutcome fig217_finite fig217_h0 fig217Pay β [x, y, w] =
      β 0 (fig217Form.infoOf fig217_hm0) x * β 1 (fig217Form.infoOf (fig217_hmA 0)) y *
        β 0 (fig217Form.infoOf (fig217_hmB 0 0)) w := by
  rw [fig217Form.behavOutcome_eq_prod, Fin.prod_univ_two, fig217_weight0, fig217_weight1,
    fig217_chanceWeight]
  ring

/-- Player 1's payoff from a behavioral profile is her probability of winning,
`O(β)(ℓ, ℓ, ℓ) + O(β)(r, r, r)`. -/
theorem fig217_behavPayoff (β : (j : Fin 2) → fig217Form.InfoSet j → Fin 2 → ℝ) :
    fig217Form.behavPayoff fig217_finite fig217_h0 fig217Pay β 0 =
      fig217Form.behavOutcome fig217_finite fig217_h0 fig217Pay β [0, 0, 0] +
        fig217Form.behavOutcome fig217_finite fig217_h0 fig217Pay β [1, 1, 1] := by
  unfold ImperfectGameForm.behavPayoff
  rw [fig217_termSet]
  simp only [Finset.mem_insert, Finset.mem_singleton, List.cons.injEq, and_true, Fin.isValue,
    zero_ne_one, one_ne_zero, and_false, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, fig217_liftPayoff, true_or, or_true, ↓reduceIte,
    mul_one, mul_zero, zero_add]

/-- A behavioral strategy of Figure 217.1 puts `1 - β(0)` on `r`. -/
theorem fig217_beh_one {j : Fin 2} {β : fig217Form.InfoSet j → Fin 2 → ℝ}
    (hβ : fig217Form.IsBehavioral j β) (S : fig217Form.InfoSet j) : β S 1 = 1 - β S 0 := by
  have := (hβ S).2.2
  rw [Fin.sum_univ_two] at this
  linarith

/-- The behavioral strategy choosing `ℓ` with probability `p` at every information set. -/
def fig217Beh {j : Fin 2} (p : ℝ) : fig217Form.InfoSet j → Fin 2 → ℝ :=
  fun _ a => if a = 0 then p else 1 - p

theorem fig217Beh_isBehavioral {j : Fin 2} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    fig217Form.IsBehavioral j (fig217Beh p) := by
  intro S
  refine ⟨fun a => ?_, fun a ha => absurd (fig217_actionsAt S a) ha, ?_⟩
  · unfold fig217Beh
    split_ifs <;> linarith
  · simp [fig217Beh, Fin.sum_univ_two]

/-- **Exercise 217.1** (O&R, p. 217), behavioral strategies. In the strictly competitive game of
Figure 217.1 player 1's payoff is her probability of winning (`O(β)(ℓℓℓ) + O(β)(rrr)`); her
best behavioral strategy assures her a payoff of `1` with probability `1/4`: some behavioral
strategy (`ℓ` with probability `1/2` at both information sets) wins with probability at least
`1/4` whatever player 2 does, and against every behavioral strategy of player 1 player 2 has a
behavioral (indeed pure) strategy holding her winning probability to at most `1/4`. -/
theorem exercise_217_1_a :
    (∀ β, fig217Form.behavPayoff fig217_finite fig217_h0 fig217Pay β 0 =
      fig217Form.behavOutcome fig217_finite fig217_h0 fig217Pay β [0, 0, 0] +
        fig217Form.behavOutcome fig217_finite fig217_h0 fig217Pay β [1, 1, 1]) ∧
    (∃ β₁, fig217Form.IsBehavioral 0 β₁ ∧ ∀ β, β 0 = β₁ → fig217Form.IsBehavioral 1 (β 1) →
      1 / 4 ≤ fig217Form.behavPayoff fig217_finite fig217_h0 fig217Pay β 0) ∧
    ∀ β, fig217Form.IsBehavioral 0 (β 0) → ∃ β₂, fig217Form.IsBehavioral 1 β₂ ∧
      fig217Form.behavPayoff fig217_finite fig217_h0 fig217Pay (update β 1 β₂) 0 ≤ 1 / 4 := by
  have hpay : ∀ β : (j : Fin 2) → fig217Form.InfoSet j → Fin 2 → ℝ,
      fig217Form.IsBehavioral 0 (β 0) → fig217Form.IsBehavioral 1 (β 1) →
      fig217Form.behavPayoff fig217_finite fig217_h0 fig217Pay β 0 =
        β 0 (fig217Form.infoOf fig217_hm0) 0 * β 1 (fig217Form.infoOf (fig217_hmA 0)) 0 *
            β 0 (fig217Form.infoOf (fig217_hmB 0 0)) 0 +
          (1 - β 0 (fig217Form.infoOf fig217_hm0) 0) *
            (1 - β 1 (fig217Form.infoOf (fig217_hmA 0)) 0) *
              (1 - β 0 (fig217Form.infoOf (fig217_hmB 0 0)) 0) := by
    intro β h0 h1
    rw [fig217_behavPayoff, fig217_behavOutcome, fig217_behavOutcome, fig217_beh_one h0,
      fig217_beh_one h1, fig217_beh_one h0]
  refine ⟨fig217_behavPayoff, ⟨fig217Beh (1 / 2), fig217Beh_isBehavioral (by norm_num)
    (by norm_num), fun β hβ0 hβ1 => ?_⟩, fun β hβ0 => ?_⟩
  · have h0 : fig217Form.IsBehavioral 0 (β 0) := by
      rw [hβ0]
      exact fig217Beh_isBehavioral (by norm_num) (by norm_num)
    rw [hpay β h0 hβ1, hβ0]
    simp only [fig217Beh, ↓reduceIte]
    nlinarith
  · set p := β 0 (fig217Form.infoOf fig217_hm0) 0
    set q := β 0 (fig217Form.infoOf (fig217_hmB 0 0)) 0
    have hp := ((hβ0 (fig217Form.infoOf fig217_hm0)).1 0)
    have hp1 := ((hβ0 (fig217Form.infoOf fig217_hm0)).1 1)
    have hq := ((hβ0 (fig217Form.infoOf (fig217_hmB 0 0))).1 0)
    have hq1 := ((hβ0 (fig217Form.infoOf (fig217_hmB 0 0))).1 1)
    rw [fig217_beh_one hβ0] at hp1 hq1
    have hupd0 : ∀ β₂ : fig217Form.InfoSet 1 → Fin 2 → ℝ, update β 1 β₂ 0 = β 0 :=
      fun β₂ => update_of_ne (by decide) _ _
    have key : ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
        fig217Form.behavPayoff fig217_finite fig217_h0 fig217Pay (update β 1 (fig217Beh c)) 0 =
          p * c * q + (1 - p) * (1 - c) * (1 - q) := by
      intro c hc0 hc1
      have b0 : fig217Form.IsBehavioral 0 (update β 1 (fig217Beh c) 0) := by
        rw [hupd0]
        exact hβ0
      have b1 : fig217Form.IsBehavioral 1 (update β 1 (fig217Beh c) 1) := by
        rw [update_self]
        exact fig217Beh_isBehavioral hc0 hc1
      rw [hpay _ b0 b1, hupd0, update_self]
      simp [fig217Beh, p, q]
    by_cases hpq : p * q ≤ 1 / 4
    · refine ⟨fig217Beh 1, fig217Beh_isBehavioral (by norm_num) le_rfl, ?_⟩
      rw [key 1 (by norm_num) le_rfl]
      nlinarith
    · refine ⟨fig217Beh 0, fig217Beh_isBehavioral le_rfl (by norm_num), ?_⟩
      rw [key 0 le_rfl (by norm_num)]
      push Not at hpq
      have a1 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
      have a2 : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
      have a3 : (p * (1 - p)) * (q * (1 - q)) ≤ 1 / 16 := by
        have := mul_le_mul a1 a2 (by nlinarith) (by norm_num)
        linarith
      by_contra hc
      push Not at hc
      have : 1 / 16 < (p * q) * ((1 - p) * (1 - q)) := by
        have := mul_lt_mul'' hpq (by linarith : 1 / 4 < 1 * (1 - p) * (1 - q)) (by norm_num)
          (by norm_num)
        linarith
      nlinarith

/-- Player 1's pure strategy taking the action `c` at both her information sets. -/
def fig217Pure (c : Fin 2) : fig217Form.PureStrategy 0 := fun S => ⟨c, fig217_actionsAt S c⟩

/-- The mixed strategy `½ (ℓ, ℓ) + ½ (r, r)` of player 1 in Figure 217.1. -/
noncomputable def fig217Mixed :
    (fig217Form.toMWG fig217_finite fig217_h0 fig217Pay).PureStrategy 0 → ℝ :=
  fun t => 1 / 2 * MWG.NoncooperativeGames.pureMixed
      (fig217Form.toMWGStrategy fig217_finite fig217_h0 fig217Pay 0 (fig217Pure 0)) t +
    1 / 2 * MWG.NoncooperativeGames.pureMixed
      (fig217Form.toMWGStrategy fig217_finite fig217_h0 fig217Pay 0 (fig217Pure 1)) t

theorem fig217Mixed_isMixed : MWG.NoncooperativeGames.IsMixedStrategy fig217Mixed := by
  have h0 := MWG.NoncooperativeGames.isMixedStrategy_pureMixed
    (fig217Form.toMWGStrategy fig217_finite fig217_h0 fig217Pay 0 (fig217Pure 0))
  have h1 := MWG.NoncooperativeGames.isMixedStrategy_pureMixed
    (fig217Form.toMWGStrategy fig217_finite fig217_h0 fig217Pay 0 (fig217Pure 1))
  refine ⟨fun t => ?_, ?_⟩
  · have := h0.1 t
    have := h1.1 t
    unfold fig217Mixed
    positivity
  · unfold fig217Mixed
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0.2, h1.2]
    norm_num

/-- **Exercise 217.1** (O&R, p. 217), mixed strategies. The mixed strategy `½ (ℓ, ℓ) + ½ (r, r)`
of player 1 assures her the payoff `1` with probability `1/2`: against every mixed strategy of
player 2 her expected payoff (her probability of winning) is `1/2`. -/
theorem exercise_217_1_b :
    MWG.NoncooperativeGames.IsMixedStrategy fig217Mixed ∧
    ∀ σ, σ 0 = fig217Mixed → MWG.NoncooperativeGames.IsMixedStrategy (σ 1) →
      fig217Form.mixedPayoff fig217_finite fig217_h0 fig217Pay σ 0 = 1 / 2 := by
  refine ⟨fig217Mixed_isMixed, fun σ hσ0 hσ1 => ?_⟩
  have w0 : ∀ x y w : Fin 2,
      fig217Form.mixedWeight fig217_finite fig217_h0 fig217Pay (σ 0) [x, y, w] =
        1 / 2 * ((if x = 0 then 1 else 0) * (if w = 0 then 1 else 0)) +
          1 / 2 * ((if x = 1 then 1 else 0) * (if w = 1 then 1 else 0)) := by
    intro x y w
    rw [hσ0, fig217Form.mixedWeight_eq_sum]
    unfold fig217Mixed MWG.NoncooperativeGames.pureMixed
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply,
      fig217_weight0]
    rcases (by fin_cases x <;> simp : x = 0 ∨ x = 1) with rfl | rfl <;>
      rcases (by fin_cases w <;> simp : w = 0 ∨ w = 1) with rfl | rfl <;>
      simp [ImperfectGameForm.pureBehav, fig217Pure]
  set R : Fin 2 → ℝ := fun y => ∑ t, σ 1 t * (if
    ((fig217Form.toMWGStrategy fig217_finite fig217_h0 fig217Pay 1).symm t
      (fig217Form.infoOf (fig217_hmA 0))).1 = y then 1 else 0) with hR
  have w1 : ∀ x y w : Fin 2,
      fig217Form.mixedWeight fig217_finite fig217_h0 fig217Pay (σ 1) [x, y, w] = R y := by
    intro x y w
    rw [fig217Form.mixedWeight_eq_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [fig217_weight1]
    rfl
  have hR1 : R 0 + R 1 = 1 := by
    have hc : ∀ c : Fin 2, ((if c = 0 then 1 else 0) + (if c = 1 then 1 else 0) : ℝ) = 1 := by
      intro c
      fin_cases c <;> simp
    rw [hR]
    simp only
    rw [← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) hσ1.2
    rw [← mul_add, hc, mul_one]
  have hO : ∀ x y w : Fin 2,
      fig217Form.mixedOutcome fig217_finite fig217_h0 fig217Pay σ [x, y, w] =
        fig217Form.mixedWeight fig217_finite fig217_h0 fig217Pay (σ 0) [x, y, w] * R y := by
    intro x y w
    rw [(fig217Form.claim_11_4_c fig217_finite fig217_h0 fig217Pay σ).2.1, Fin.prod_univ_two,
      fig217_chanceWeight, w1, one_mul]
  unfold ImperfectGameForm.mixedPayoff
  rw [fig217_termSet]
  simp only [Finset.mem_insert, Finset.mem_singleton, List.cons.injEq, and_true, Fin.isValue,
    zero_ne_one, one_ne_zero, and_false, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, fig217_liftPayoff, true_or, or_true, ↓reduceIte,
    mul_one, mul_zero, add_zero, zero_add, hO, w0]
  norm_num
  linarith

/-! ### Exercise 217.3: the card game -/

/-- The histories of the card game (`H = 0`, `L = 1` dealt by chance; player 1 announces `L`
(`2`) or claims `H` (`3`); after a claim player 2 concedes (`4`) or insists (`5`)). -/
def cardHist : List (List (Fin 6)) :=
  [[], [0], [1], [0, 2], [0, 3], [1, 2], [1, 3], [0, 3, 4], [0, 3, 5], [1, 3, 4], [1, 3, 5]]

/-- Chance deals the card, then player 1 (`0`) moves, then player 2 (`1`). -/
def cardPlayer : List (Fin 6) → Option (Fin 2)
  | [] => none
  | [_] => some 0
  | _ => some 1

/-- The deal: `H` and `L` with probability `1/2` each. -/
noncomputable def cardDeal : PMF (Fin 6) :=
  PMF.ofFintype (fun a => if a = 0 ∨ a = 1 then 2⁻¹ else 0) (by
    simp [Fin.sum_univ_succ, ENNReal.inv_two_add_inv_two])

theorem cardDeal_ne_zero {a : Fin 6} (ha : cardDeal a ≠ 0) : a = 0 ∨ a = 1 := by
  revert ha
  fin_cases a <;> simp [cardDeal]

/-- The histories, player function and chance move of the card game. -/
noncomputable abbrev cardBase : ChanceGameForm (Fin 2) (Fin 6) where
  form := ExtensiveGameForm.ofList cardHist (by decide) (by decide) cardPlayer
  chance _ _ := cardDeal
  chance_mem h hc a ha := by
    obtain ⟨⟨⟨y, hy, rfl⟩, -⟩, hp⟩ := hc
    have key : ∀ a : Fin 6, a = 0 ∨ a = 1 → ∀ h ∈ cardHist, cardPlayer h = none →
        h ++ [a] ∈ cardHist := by decide
    exact ExtensiveGameForm.mem_ofList.mpr (key a (cardDeal_ne_zero ha) h hy hp)

/-- The information sets of the card game: player 1 sees her card (`{H}`, `{L}`), player 2 does
not (`{(H, claim), (L, claim)}`). -/
def cardInfo : List (Fin 6) → List (List (Fin 6))
  | [0] => [[0]]
  | [1] => [[1]]
  | [0, 3] => [[0, 3], [1, 3]]
  | [1, 3] => [[0, 3], [1, 3]]
  | _ => []

/-- **Exercise 217.3** (O&R, p. 217): the card game as an extensive game form with imperfect
information. -/
noncomputable abbrev cardForm : ImperfectGameForm (Fin 2) (Fin 6) :=
  ofLists cardBase cardHist cardPlayer (fun _ => Iff.rfl) (fun _ => rfl) cardInfo (by decide)

open Classical in
/-- Player 1's payoff after a terminal history of the card game: `-1` after announcing `L`, `1`
if player 2 concedes, `4` or `-4` if he insists and the card is `H` or `L`. -/
noncomputable def cardValue (z : List (Fin 6)) : ℝ :=
  if z = [0, 2] ∨ z = [1, 2] then -1 else if z = [0, 3, 4] ∨ z = [1, 3, 4] then 1
    else if z = [0, 3, 5] then 4 else if z = [1, 3, 5] then -4 else 0

/-- The payoffs of the card game (zero-sum: player 2 gets `-cardValue`). -/
noncomputable def cardPay : Fin 2 → cardForm.base.form.Terminal → ℝ :=
  fun i z => (if i = 0 then 1 else -1) * Sum.elim cardValue (fun _ => 0) z.1

theorem card_mem_H {h : List (Fin 6)} : h ∈ cardForm.base.form.H ↔ h ∈ cardHist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem card_finite : cardForm.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite cardHist (by decide) (by decide) _)

theorem card_movesAt_iff {i : Fin 2} {h : List (Fin 6)} :
    MovesAt cardForm.base i h ↔ ((h = [0] ∨ h = [1]) ∧ i = 0) ∨
      ((h = [0, 3] ∨ h = [1, 3]) ∧ i = 1) := by
  rw [movesAt_iff_list (L := cardHist) (P := cardPlayer) (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) <;> decide

theorem card_chance : cardForm.base.IsChanceHistory [] :=
  ⟨⟨card_mem_H.mpr (by decide), 0, card_mem_H.mpr (by decide)⟩, rfl⟩

theorem card_h0 : cardForm.base.form.IsNonterminal [] := card_chance.1

theorem card_deal (c : Fin 6) (hc : c = 0 ∨ c = 1) :
    (cardForm.base.chance [] card_chance c).toReal = 1 / 2 := by
  rcases hc with rfl | rfl <;> change (cardDeal _).toReal = _ <;> simp [cardDeal]

theorem card_hmH : MovesAt cardForm.base 0 [0] := card_movesAt_iff.mpr (Or.inl ⟨Or.inl rfl, rfl⟩)

theorem card_hmL : MovesAt cardForm.base 0 [1] := card_movesAt_iff.mpr (Or.inl ⟨Or.inr rfl, rfl⟩)

theorem card_hmC0 : MovesAt cardForm.base 1 [0, 3] :=
  card_movesAt_iff.mpr (Or.inr ⟨Or.inl rfl, rfl⟩)

theorem card_hmC1 : MovesAt cardForm.base 1 [1, 3] :=
  card_movesAt_iff.mpr (Or.inr ⟨Or.inr rfl, rfl⟩)

/-- Player 1's information set `{H}`. -/
noncomputable abbrev cardIH : cardForm.InfoSet 0 := cardForm.infoOf card_hmH

/-- Player 1's information set `{L}`. -/
noncomputable abbrev cardIL : cardForm.InfoSet 0 := cardForm.infoOf card_hmL

/-- Player 2's information set `{(H, claim), (L, claim)}`. -/
noncomputable abbrev cardJ : cardForm.InfoSet 1 := cardForm.infoOf card_hmC0

theorem card_infoOfC1 : cardForm.infoOf card_hmC1 = cardJ := Subtype.ext rfl

theorem card_nil_mem_IH : [0] ∈ cardIH.1 := by
  change [0] ∈ cardInfo [0]
  decide

theorem card_nil_not_mem_IL : [0] ∉ cardIL.1 := fun h =>
  absurd (show [0] ∈ cardInfo [1] from h) (by decide)

/-- Player 1 has the two information sets `{H}` and `{L}`. -/
theorem card_infoSet0 (S : cardForm.InfoSet 0) : S = cardIH ∨ S = cardIL := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases card_movesAt_iff.mp hm with ⟨rfl | rfl, -⟩ | ⟨-, h1⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd h1 (by decide)

/-- Player 2 has the single information set `{(H, claim), (L, claim)}`. -/
theorem card_infoSet1 (S : cardForm.InfoSet 1) : S = cardJ := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases card_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨rfl | rfl, -⟩
  · exact absurd h1 (by decide)
  · rfl
  · exact card_infoOfC1

theorem card_actionsAt0 (S : cardForm.InfoSet 0) (a : Fin 6) :
    a ∈ cardForm.actionsAt S.1 ↔ a = 2 ∨ a = 3 := by
  rcases card_infoSet0 S with rfl | rfl
  · change a ∈ cardForm.actionsAt (cardForm.info [0]) ↔ _
    rw [cardForm.actionsAt_info card_hmH, ExtensiveGameForm.mem_actionSet, card_mem_H]
    revert a
    decide
  · change a ∈ cardForm.actionsAt (cardForm.info [1]) ↔ _
    rw [cardForm.actionsAt_info card_hmL, ExtensiveGameForm.mem_actionSet, card_mem_H]
    revert a
    decide

theorem card_actionsAt1 (S : cardForm.InfoSet 1) (a : Fin 6) :
    a ∈ cardForm.actionsAt S.1 ↔ a = 4 ∨ a = 5 := by
  rw [card_infoSet1 S]
  change a ∈ cardForm.actionsAt (cardForm.info [0, 3]) ↔ _
  rw [cardForm.actionsAt_info card_hmC0, ExtensiveGameForm.mem_actionSet, card_mem_H]
  revert a
  decide

theorem card_terminal_iff {z : List (Fin 6)} :
    cardForm.base.form.IsFiniteTerminal z ↔ z = [0, 2] ∨ z = [1, 2] ∨ z = [0, 3, 4] ∨
      z = [0, 3, 5] ∨ z = [1, 3, 4] ∨ z = [1, 3, 5] := by
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ cardHist, (∀ a : Fin 6, z ++ [a] ∉ cardHist) →
        z = [0, 2] ∨ z = [1, 2] ∨ z = [0, 3, 4] ∨ z = [0, 3, 5] ∨ z = [1, 3, 4] ∨
          z = [1, 3, 5] := by decide
    exact key z (card_mem_H.mp hz) fun a h => ht a (card_mem_H.mpr h)
  · intro hz
    refine ⟨card_mem_H.mpr ?_, fun a ha => ?_⟩
    · rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have h := card_mem_H.mp ha
      clear ha
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> revert h <;> revert a <;> decide

theorem card_termSet : cardForm.termSet card_finite =
    {[0, 2], [1, 2], [0, 3, 4], [0, 3, 5], [1, 3, 4], [1, 3, 5]} := by
  ext z
  rw [cardForm.mem_termSet, card_terminal_iff]
  simp

/-- The payoffs on the terminal histories: `vᵢ(z) = ± cardValue z`. -/
theorem card_liftPayoff (i : Fin 2) {z : List (Fin 6)}
    (hz : cardForm.base.form.IsFiniteTerminal z) :
    cardForm.base.liftPayoff (cardPay i) z = (if i = 0 then 1 else -1) * cardValue z := by
  simp only [ChanceGameForm.liftPayoff, hz, ↓reduceDIte, cardPay, Sum.elim_inl]

/-- The behavioral outcome of the card game: each card has probability `1/2`, then player 1's
and player 2's choices multiply. -/
theorem card_behavOutcome (β : (j : Fin 2) → cardForm.InfoSet j → Fin 6 → ℝ) :
    (∀ d, cardForm.behavOutcome card_finite card_h0 cardPay β [0, d] = 1 / 2 * β 0 cardIH d) ∧
    (∀ d, cardForm.behavOutcome card_finite card_h0 cardPay β [1, d] = 1 / 2 * β 0 cardIL d) ∧
    (∀ e, cardForm.behavOutcome card_finite card_h0 cardPay β [0, 3, e] =
      1 / 2 * β 0 cardIH 3 * β 1 cardJ e) ∧
    (∀ e, cardForm.behavOutcome card_finite card_h0 cardPay β [1, 3, e] =
      1 / 2 * β 0 cardIL 3 * β 1 cardJ e) := by
  have hc : ∀ c : Fin 6, c = 0 ∨ c = 1 →
      cardForm.behavOutcome card_finite card_h0 cardPay β [c] = 1 / 2 := by
    intro c hc
    have := cardForm.behavOutcome_append_chance card_finite card_h0 cardPay β card_chance c
    rw [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul, card_deal c hc] at this
    exact this
  have h1 : ∀ d, cardForm.behavOutcome card_finite card_h0 cardPay β [0, d] =
      1 / 2 * β 0 cardIH d := by
    intro d
    have := cardForm.behavOutcome_append_movesAt card_finite card_h0 cardPay β card_hmH d
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at this
    rw [this, hc 0 (Or.inl rfl)]
  have h2 : ∀ d, cardForm.behavOutcome card_finite card_h0 cardPay β [1, d] =
      1 / 2 * β 0 cardIL d := by
    intro d
    have := cardForm.behavOutcome_append_movesAt card_finite card_h0 cardPay β card_hmL d
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at this
    rw [this, hc 1 (Or.inr rfl)]
  refine ⟨h1, h2, fun e => ?_, fun e => ?_⟩
  · have := cardForm.behavOutcome_append_movesAt card_finite card_h0 cardPay β card_hmC0 e
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at this
    rw [this, h1]
  · have := cardForm.behavOutcome_append_movesAt card_finite card_h0 cardPay β card_hmC1 e
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
      card_infoOfC1] at this
    rw [this, h2]

/-- Player 1's expected payoff in the card game when she claims `H` with probability `a` holding
`H` and `b` holding `L` and player 2 insists with probability `c`. -/
noncomputable def cardF (a b c : ℝ) : ℝ :=
  1 / 2 * (a * (2 + 3 * c) - 1) + 1 / 2 * (b * (2 - 5 * c) - 1)

/-- A behavioral strategy of player 1 announces `L` with the remaining probability. -/
theorem card_beh0 {β : cardForm.InfoSet 0 → Fin 6 → ℝ} (hβ : cardForm.IsBehavioral 0 β)
    (S : cardForm.InfoSet 0) : β S 2 = 1 - β S 3 := by
  obtain ⟨-, hz, hs⟩ := hβ S
  have z : ∀ a : Fin 6, a ≠ 2 → a ≠ 3 → β S a = 0 := fun a h2 h3 =>
    hz a fun h => by rcases (card_actionsAt0 S a).mp h with h | h <;> contradiction
  rw [Fin.sum_univ_six, z 0 (by decide) (by decide), z 1 (by decide) (by decide),
    z 4 (by decide) (by decide), z 5 (by decide) (by decide)] at hs
  linarith

/-- A behavioral strategy of player 2 concedes with the remaining probability. -/
theorem card_beh1 {β : cardForm.InfoSet 1 → Fin 6 → ℝ} (hβ : cardForm.IsBehavioral 1 β)
    (S : cardForm.InfoSet 1) : β S 4 = 1 - β S 5 := by
  obtain ⟨-, hz, hs⟩ := hβ S
  have z : ∀ a : Fin 6, a ≠ 4 → a ≠ 5 → β S a = 0 := fun a h4 h5 =>
    hz a fun h => by rcases (card_actionsAt1 S a).mp h with h | h <;> contradiction
  rw [Fin.sum_univ_six, z 0 (by decide) (by decide), z 1 (by decide) (by decide),
    z 2 (by decide) (by decide), z 3 (by decide) (by decide)] at hs
  linarith

/-- The expected payoffs of a behavioral profile of the card game: `cardF a b c` to player 1 and
its negative to player 2. -/
theorem card_behavPayoff {β : (j : Fin 2) → cardForm.InfoSet j → Fin 6 → ℝ}
    (hβ0 : cardForm.IsBehavioral 0 (β 0)) (hβ1 : cardForm.IsBehavioral 1 (β 1)) :
    cardForm.behavPayoff card_finite card_h0 cardPay β 0 =
        cardF (β 0 cardIH 3) (β 0 cardIL 3) (β 1 cardJ 5) ∧
      cardForm.behavPayoff card_finite card_h0 cardPay β 1 =
        -cardF (β 0 cardIH 3) (β 0 cardIL 3) (β 1 cardJ 5) := by
  obtain ⟨h1, h2, h3, h4⟩ := card_behavOutcome β
  have key : ∀ i : Fin 2, cardForm.behavPayoff card_finite card_h0 cardPay β i =
      (if i = 0 then 1 else -1) * cardF (β 0 cardIH 3) (β 0 cardIL 3) (β 1 cardJ 5) := by
    intro i
    unfold ImperfectGameForm.behavPayoff
    rw [card_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have hl : ∀ z, cardForm.base.form.IsFiniteTerminal z →
        cardForm.base.liftPayoff (cardPay i) z = (if i = 0 then 1 else -1) * cardValue z :=
      fun z hz => card_liftPayoff i hz
    rw [hl [0, 2] (card_terminal_iff.mpr (by simp)), hl [1, 2] (card_terminal_iff.mpr (by simp)),
      hl [0, 3, 4] (card_terminal_iff.mpr (by simp)),
      hl [0, 3, 5] (card_terminal_iff.mpr (by simp)),
      hl [1, 3, 4] (card_terminal_iff.mpr (by simp)),
      hl [1, 3, 5] (card_terminal_iff.mpr (by simp))]
    rw [h1, h2, h3, h3, h4, h4, card_beh0 hβ0, card_beh0 hβ0, card_beh1 hβ1]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp only [cardValue, cardF] <;> norm_num <;> linarith
  exact ⟨by rw [key 0]; simp, by rw [key 1]; simp⟩

open Classical in
/-- Player 1's behavioral strategy claiming `H` with probability `a` holding `H` and `b`
holding `L`. -/
noncomputable def cardBeh0 (a b : ℝ) : cardForm.InfoSet 0 → Fin 6 → ℝ := fun S x =>
  if [0] ∈ S.1 then (if x = 3 then a else if x = 2 then 1 - a else 0)
  else (if x = 3 then b else if x = 2 then 1 - b else 0)

/-- Player 2's behavioral strategy insisting with probability `c`. -/
noncomputable def cardBeh1 (c : ℝ) : cardForm.InfoSet 1 → Fin 6 → ℝ := fun _ x =>
  if x = 5 then c else if x = 4 then 1 - c else 0

theorem cardBeh0_apply (a b : ℝ) : cardBeh0 a b cardIH 3 = a ∧ cardBeh0 a b cardIL 3 = b := by
  simp [cardBeh0, card_nil_mem_IH, card_nil_not_mem_IL]

theorem cardBeh0_isBehavioral {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    cardForm.IsBehavioral 0 (cardBeh0 a b) := by
  intro S
  refine ⟨fun x => ?_, fun x hx => ?_, ?_⟩
  · unfold cardBeh0
    split_ifs <;> linarith
  · have h2 : x ≠ 2 := fun h => hx ((card_actionsAt0 S x).mpr (Or.inl h))
    have h3 : x ≠ 3 := fun h => hx ((card_actionsAt0 S x).mpr (Or.inr h))
    simp [cardBeh0, h2, h3]
  · unfold cardBeh0
    split_ifs <;> simp [Fin.sum_univ_six]

theorem cardBeh1_isBehavioral {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    cardForm.IsBehavioral 1 (cardBeh1 c) := by
  intro S
  refine ⟨fun x => ?_, fun x hx => ?_, ?_⟩
  · unfold cardBeh1
    split_ifs <;> linarith
  · have h4 : x ≠ 4 := fun h => hx ((card_actionsAt1 S x).mpr (Or.inl h))
    have h5 : x ≠ 5 := fun h => hx ((card_actionsAt1 S x).mpr (Or.inr h))
    simp [cardBeh1, h4, h5]
  · simp [cardBeh1, Fin.sum_univ_six]

/-- The card game has perfect recall: player 1's information sets are singletons, and neither
player has moved before reaching any of his information sets. -/
theorem card_perfectRecall : cardForm.HasPerfectRecall := by
  refine cardForm.hasPerfectRecall_iff.mpr ⟨fun i h hm h' hh' hp => ?_,
    fun i h hm h' _ p a hpa hmp => ?_⟩
  · change h' ∈ cardInfo h at hh'
    rcases card_movesAt_iff.mp hm with ⟨rfl | rfl, -⟩ | ⟨rfl | rfl, -⟩
    · obtain rfl : h' = [0] := by simpa [cardInfo] using hh'
      rfl
    · obtain rfl : h' = [1] := by simpa [cardInfo] using hh'
      rfl
    · rcases (by simpa [cardInfo] using hh' : h' = [0, 3] ∨ h' = [1, 3]) with rfl | rfl
      · rfl
      · exact absurd hp (by decide)
    · rcases (by simpa [cardInfo] using hh' : h' = [0, 3] ∨ h' = [1, 3]) with rfl | rfl
      · exact absurd hp (by decide)
      · rfl
  · exfalso
    have hl := hpa.length_le
    rw [List.length_append, List.length_singleton] at hl
    rcases card_movesAt_iff.mp hm with ⟨hh, rfl⟩ | ⟨hh, rfl⟩ <;>
      rcases card_movesAt_iff.mp hmp with ⟨hq, hi⟩ | ⟨hq, hi⟩ <;>
      first
      | exact absurd hi (by decide)
      | (rcases hh with rfl | rfl <;> rcases hq with rfl | rfl <;> simp at hl)

/-- **Exercise 217.3 (a)** (O&R, p. 217). The parlor game as an extensive game with imperfect
information (`cardForm`, payoffs `cardPay`): chance deals `H` or `L` with probability `1/2`
each; player 1 sees her card (information sets `{H}` and `{L}`) and announces `L` or claims
`H`; after a claim player 2, who does not see the card (information set
`{(H, claim), (L, claim)}`), concedes or insists; player 1 receives `-1` after announcing `L`,
`1` if player 2 concedes, `4` if he insists and the card is `H`, `-4` if it is `L`, and player 2
the negative. The game has perfect recall. -/
theorem exercise_217_3_a :
    cardForm.base.IsChanceHistory [] ∧
    (∀ c, c = 0 ∨ c = 1 → (cardForm.base.chance [] card_chance c).toReal = 1 / 2) ∧
    (∀ i h, MovesAt cardForm.base i h ↔ ((h = [0] ∨ h = [1]) ∧ i = 0) ∨
      ((h = [0, 3] ∨ h = [1, 3]) ∧ i = 1)) ∧
    cardForm.info [0] = {[0]} ∧ cardForm.info [1] = {[1]} ∧
    cardForm.info [0, 3] = {[0, 3], [1, 3]} ∧ cardForm.info [1, 3] = {[0, 3], [1, 3]} ∧
    (∀ z, cardForm.base.form.IsFiniteTerminal z ↔ z = [0, 2] ∨ z = [1, 2] ∨ z = [0, 3, 4] ∨
      z = [0, 3, 5] ∨ z = [1, 3, 4] ∨ z = [1, 3, 5]) ∧
    (cardValue [0, 2] = -1 ∧ cardValue [1, 2] = -1 ∧ cardValue [0, 3, 4] = 1 ∧
      cardValue [1, 3, 4] = 1 ∧ cardValue [0, 3, 5] = 4 ∧ cardValue [1, 3, 5] = -4) ∧
    (∀ i z, cardForm.base.form.IsFiniteTerminal z →
      cardForm.base.liftPayoff (cardPay i) z = (if i = 0 then 1 else -1) * cardValue z) ∧
    cardForm.HasPerfectRecall := by
  refine ⟨card_chance, card_deal, fun _ _ => card_movesAt_iff, ?_, ?_, ?_, ?_,
    fun _ => card_terminal_iff, ?_, fun i _ hz => card_liftPayoff i hz, card_perfectRecall⟩
  · ext x
    change x ∈ cardInfo [0] ↔ _
    simp [cardInfo]
  · ext x
    change x ∈ cardInfo [1] ↔ _
    simp [cardInfo]
  · ext x
    change x ∈ cardInfo [0, 3] ↔ _
    simp [cardInfo]
  · ext x
    change x ∈ cardInfo [1, 3] ↔ _
    simp [cardInfo]
  · simp [cardValue]

/-- The behavioral equilibrium of the card game: player 1 claims `H` for sure holding `H` and with
probability `3/5` holding `L`; player 2 insists with probability `2/5`. -/
noncomputable def cardNE : (j : Fin 2) → cardForm.InfoSet j → Fin 6 → ℝ :=
  update (update (fun j => cardForm.pureBehav (cardForm.somePure j)) 0 (cardBeh0 1 (3 / 5))) 1
    (cardBeh1 (2 / 5))

theorem cardNE_zero : cardNE 0 = cardBeh0 1 (3 / 5) := by
  simp [cardNE]

theorem cardNE_one : cardNE 1 = cardBeh1 (2 / 5) := by
  simp [cardNE]

/-- **Exercise 217.3 (b)** (O&R, p. 217), behavioral strategies. The Nash equilibria in
behavioral strategies of the card game are exactly the profiles in which player 1 claims `H`
with probability `1` holding `H` and with probability `3/5` holding `L`, and player 2 insists
with probability `2/5` (`cardNE`); player 1's expected payoff in equilibrium is `3/5`. -/
theorem exercise_217_3_b :
    (∀ β, cardForm.IsBehavNE card_finite card_h0 cardPay β ↔
      (cardForm.IsBehavioral 0 (β 0) ∧ cardForm.IsBehavioral 1 (β 1)) ∧
        β 0 cardIH 3 = 1 ∧ β 0 cardIL 3 = 3 / 5 ∧ β 1 cardJ 5 = 2 / 5) ∧
    cardForm.IsBehavNE card_finite card_h0 cardPay cardNE ∧
    ∀ β, cardForm.IsBehavNE card_finite card_h0 cardPay β →
      cardForm.behavPayoff card_finite card_h0 cardPay β 0 = 3 / 5 := by
  have hu0 : ∀ (β : (j : Fin 2) → cardForm.InfoSet j → Fin 6 → ℝ) X, update β 0 X 1 = β 1 :=
    fun β X => update_of_ne (by decide) _ _
  have hu1 : ∀ (β : (j : Fin 2) → cardForm.InfoSet j → Fin 6 → ℝ) X, update β 1 X 0 = β 0 :=
    fun β X => update_of_ne (by decide) _ _
  -- payoffs after a deviation
  have pay0 : ∀ (β : (j : Fin 2) → cardForm.InfoSet j → Fin 6 → ℝ),
      cardForm.IsBehavioral 1 (β 1) → ∀ β', cardForm.IsBehavioral 0 β' →
      cardForm.behavPayoff card_finite card_h0 cardPay (update β 0 β') 0 =
        cardF (β' cardIH 3) (β' cardIL 3) (β 1 cardJ 5) := by
    intro β h1 β' h0
    have b0 : cardForm.IsBehavioral 0 (update β 0 β' 0) := by rw [update_self]; exact h0
    have b1 : cardForm.IsBehavioral 1 (update β 0 β' 1) := by rw [hu0]; exact h1
    rw [(card_behavPayoff b0 b1).1, update_self, hu0]
  have pay1 : ∀ (β : (j : Fin 2) → cardForm.InfoSet j → Fin 6 → ℝ),
      cardForm.IsBehavioral 0 (β 0) → ∀ β', cardForm.IsBehavioral 1 β' →
      cardForm.behavPayoff card_finite card_h0 cardPay (update β 1 β') 1 =
        -cardF (β 0 cardIH 3) (β 0 cardIL 3) (β' cardJ 5) := by
    intro β h0 β' h1
    have b0 : cardForm.IsBehavioral 0 (update β 1 β' 0) := by rw [hu1]; exact h0
    have b1 : cardForm.IsBehavioral 1 (update β 1 β' 1) := by rw [update_self]; exact h1
    rw [(card_behavPayoff b0 b1).2, update_self, hu1]
  -- the range of the probabilities
  have r0 : ∀ {β : cardForm.InfoSet 0 → Fin 6 → ℝ}, cardForm.IsBehavioral 0 β →
      ∀ S, 0 ≤ β S 3 ∧ β S 3 ≤ 1 := fun hβ S => by
    have h2 := (hβ S).1 2
    rw [card_beh0 hβ S] at h2
    exact ⟨(hβ S).1 3, by linarith⟩
  have r1 : ∀ {β : cardForm.InfoSet 1 → Fin 6 → ℝ}, cardForm.IsBehavioral 1 β →
      ∀ S, 0 ≤ β S 5 ∧ β S 5 ≤ 1 := fun hβ S => by
    have h4 := (hβ S).1 4
    rw [card_beh1 hβ S] at h4
    exact ⟨(hβ S).1 5, by linarith⟩
  have hchar : ∀ β, cardForm.IsBehavNE card_finite card_h0 cardPay β ↔
      (cardForm.IsBehavioral 0 (β 0) ∧ cardForm.IsBehavioral 1 (β 1)) ∧
        β 0 cardIH 3 = 1 ∧ β 0 cardIL 3 = 3 / 5 ∧ β 1 cardJ 5 = 2 / 5 := by
    intro β
    constructor
    · rintro ⟨hβ, hdev⟩
      obtain ⟨ha0, ha1⟩ := r0 (hβ 0) cardIH
      obtain ⟨hb0, hb1⟩ := r0 (hβ 0) cardIL
      obtain ⟨hc0, hc1⟩ := r1 (hβ 1) cardJ
      set a := β 0 cardIH 3
      set b := β 0 cardIL 3
      set c := β 1 cardJ 5
      have hF : cardForm.behavPayoff card_finite card_h0 cardPay β 0 = cardF a b c :=
        (card_behavPayoff (hβ 0) (hβ 1)).1
      have hF1 : cardForm.behavPayoff card_finite card_h0 cardPay β 1 = -cardF a b c :=
        (card_behavPayoff (hβ 0) (hβ 1)).2
      have dev0 : ∀ a' b', 0 ≤ a' → a' ≤ 1 → 0 ≤ b' → b' ≤ 1 → cardF a' b' c ≤ cardF a b c := by
        intro a' b' h1 h2 h3 h4
        have := hdev 0 _ (cardBeh0_isBehavioral h1 h2 h3 h4)
        rwa [pay0 β (hβ 1) _ (cardBeh0_isBehavioral h1 h2 h3 h4), (cardBeh0_apply a' b').1,
          (cardBeh0_apply a' b').2, hF] at this
      have dev1 : ∀ c', 0 ≤ c' → c' ≤ 1 → cardF a b c ≤ cardF a b c' := by
        intro c' h1 h2
        have := hdev 1 _ (cardBeh1_isBehavioral h1 h2)
        rw [pay1 β (hβ 0) _ (cardBeh1_isBehavioral h1 h2), hF1] at this
        simp only [cardBeh1, ↓reduceIte] at this
        linarith
      have ea : a = 1 := by
        have := dev0 1 b (by norm_num) le_rfl hb0 hb1
        unfold cardF at this
        nlinarith
      have eb : b = 3 / 5 := by
        rcases lt_trichotomy b (3 / 5) with hb | hb | hb
        · have h1 := dev1 0 le_rfl (by norm_num)
          unfold cardF at h1
          rw [ea] at h1
          have ec : c = 0 := by nlinarith
          have h2 := dev0 1 1 (by norm_num) le_rfl (by norm_num) le_rfl
          unfold cardF at h2
          rw [ea, ec] at h2
          nlinarith
        · exact hb
        · have h1 := dev1 1 (by norm_num) le_rfl
          unfold cardF at h1
          rw [ea] at h1
          have ec : c = 1 := by nlinarith
          have h2 := dev0 1 0 (by norm_num) le_rfl le_rfl (by norm_num)
          unfold cardF at h2
          rw [ea, ec] at h2
          nlinarith
      have ec : c = 2 / 5 := by
        have h1 := dev0 1 1 (by norm_num) le_rfl (by norm_num) le_rfl
        have h2 := dev0 1 0 (by norm_num) le_rfl le_rfl (by norm_num)
        unfold cardF at h1 h2
        rw [ea, eb] at h1 h2
        linarith
      exact ⟨⟨hβ 0, hβ 1⟩, ea, eb, ec⟩
    · rintro ⟨⟨h0, h1⟩, ea, eb, ec⟩
      refine ⟨fun j => ?_, fun i β' hβ' => ?_⟩
      · fin_cases j
        · exact h0
        · exact h1
      · have hF : cardForm.behavPayoff card_finite card_h0 cardPay β 0 =
            cardF 1 (3 / 5) (2 / 5) := by
          rw [(card_behavPayoff h0 h1).1, ea, eb, ec]
        have hF1 : cardForm.behavPayoff card_finite card_h0 cardPay β 1 =
            -cardF 1 (3 / 5) (2 / 5) := by
          rw [(card_behavPayoff h0 h1).2, ea, eb, ec]
        fin_cases i
        · simp only [Fin.zero_eta]
          rw [pay0 β h1 β' hβ', hF, ec]
          obtain ⟨-, ha1⟩ := r0 hβ' cardIH
          unfold cardF
          nlinarith
        · simp only [Fin.mk_one]
          rw [pay1 β h0 β' hβ', hF1, ea, eb]
          unfold cardF
          nlinarith
  refine ⟨hchar, (hchar cardNE).mpr ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, fun β hβ => ?_⟩
  · rw [cardNE_zero]
    exact cardBeh0_isBehavioral (by norm_num) le_rfl (by norm_num) (by norm_num)
  · rw [cardNE_one]
    exact cardBeh1_isBehavioral (by norm_num) (by norm_num)
  · rw [cardNE_zero]
    exact (cardBeh0_apply _ _).1
  · rw [cardNE_zero]
    exact (cardBeh0_apply _ _).2
  · rw [cardNE_one]
    simp [cardBeh1]
  · obtain ⟨⟨h0, h1⟩, ea, eb, ec⟩ := (hchar β).mp hβ
    rw [(card_behavPayoff h0 h1).1, ea, eb, ec]
    unfold cardF
    norm_num

/-! #### Mixed strategies in the card game -/

/-- Player 1's factor in the card game: `β(I_c)(d)` after `(c, d)`, `β(I_c)(claim)` after
`(c, claim, e)`. -/
theorem card_weight0 (β : cardForm.InfoSet 0 → Fin 6 → ℝ) :
    (∀ d, cardForm.behavWeight card_finite card_h0 cardPay 0 β [0, d] = β cardIH d) ∧
    (∀ d, cardForm.behavWeight card_finite card_h0 cardPay 0 β [1, d] = β cardIL d) ∧
    (∀ e, cardForm.behavWeight card_finite card_h0 cardPay 0 β [1, 3, e] = β cardIL 3) := by
  have n0 : ¬ MovesAt cardForm.base 0 [] := fun h => h.not_chance card_chance
  have w : ∀ c : Fin 6, cardForm.behavWeight card_finite card_h0 cardPay 0 β [c] = 1 := by
    intro c
    have := cardForm.behavWeight_append_of_not card_finite card_h0 cardPay β card_h0 n0 c
    rwa [List.nil_append, ImperfectGameForm.behavWeight_nil] at this
  have wH : ∀ d, cardForm.behavWeight card_finite card_h0 cardPay 0 β [0, d] = β cardIH d := by
    intro d
    have := cardForm.behavWeight_append_movesAt card_finite card_h0 cardPay β card_hmH d
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at this
    rw [this, w, one_mul]
  have wL : ∀ d, cardForm.behavWeight card_finite card_h0 cardPay 0 β [1, d] = β cardIL d := by
    intro d
    have := cardForm.behavWeight_append_movesAt card_finite card_h0 cardPay β card_hmL d
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at this
    rw [this, w, one_mul]
  refine ⟨wH, wL, fun e => ?_⟩
  have n1 : ¬ MovesAt cardForm.base 0 [1, 3] := fun h => by
    have := card_hmC1.unique h
    exact absurd this (by decide)
  have := cardForm.behavWeight_append_of_not card_finite card_h0 cardPay β card_hmC1.1 n1 e
  simp only [List.cons_append, List.nil_append] at this
  rw [this, wL]

/-- Player 2's factor in the card game: `β(J)(e)` after `(H, claim, e)`. -/
theorem card_weight1 (β : cardForm.InfoSet 1 → Fin 6 → ℝ) (e : Fin 6) :
    cardForm.behavWeight card_finite card_h0 cardPay 1 β [0, 3, e] = β cardJ e := by
  have n0 : ¬ MovesAt cardForm.base 1 [] := fun h => h.not_chance card_chance
  have nH : ¬ MovesAt cardForm.base 1 [0] := fun h => by
    have := card_hmH.unique h
    exact absurd this (by decide)
  have e1 := cardForm.behavWeight_append_of_not card_finite card_h0 cardPay β card_h0 n0 0
  have e2 := cardForm.behavWeight_append_of_not card_finite card_h0 cardPay β card_hmH.1 nH 3
  have e3 := cardForm.behavWeight_append_movesAt card_finite card_h0 cardPay β card_hmC0 e
  simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavWeight_nil,
    ImperfectGameForm.behavAt] at e1 e2 e3
  rw [e3, e2, e1, one_mul]

/-- A pure strategy of player 1 is determined by her actions at `{H}` and `{L}`. -/
theorem card_pure0_ext {s s' : cardForm.PureStrategy 0} (h1 : (s cardIH).1 = (s' cardIH).1)
    (h2 : (s cardIL).1 = (s' cardIL).1) : s = s' := by
  funext S
  rcases card_infoSet0 S with rfl | rfl
  · exact Subtype.ext h1
  · exact Subtype.ext h2

/-- A pure strategy of player 2 is determined by his action at his information set. -/
theorem card_pure1_ext {s s' : cardForm.PureStrategy 1} (h : (s cardJ).1 = (s' cardJ).1) :
    s = s' := by
  funext S
  rw [card_infoSet1 S]
  exact Subtype.ext h

/-- In every Nash equilibrium in mixed strategies of the card game, player 1 plays
`(claim, claim)` with probability `3/5` and `(claim, announce)` with probability `2/5`, player 2
insists with probability `2/5`, and player 1's payoff is `3/5`. -/
theorem card_mixedNE_values
    {σ : (j : Fin 2) → (cardForm.toMWG card_finite card_h0 cardPay).PureStrategy j → ℝ}
    (hne : cardForm.IsMixedNE card_finite card_h0 cardPay σ) :
    (∀ t : cardForm.PureStrategy 0,
      σ 0 (cardForm.toMWGStrategy card_finite card_h0 cardPay 0 t) =
        (if (t cardIH).1 = 3 then 1 else 0) * (if (t cardIL).1 = 3 then 3 / 5 else 2 / 5)) ∧
    (∀ t : cardForm.PureStrategy 1,
      σ 1 (cardForm.toMWGStrategy card_finite card_h0 cardPay 1 t) =
        if (t cardJ).1 = 5 then 2 / 5 else 3 / 5) ∧
    cardForm.mixedPayoff card_finite card_h0 cardPay σ 0 = 3 / 5 := by
  classical
  choose β hβ hw using fun j => cardForm.exists_behav_weight_eq card_finite card_h0 cardPay
    card_perfectRecall (hne.1 j)
  have hbne := (cardForm.isMixedNE_iff_isBehavNE_of_weight card_finite card_h0 cardPay
    card_perfectRecall hne.1 hβ hw).mp hne
  obtain ⟨-, ea, eb, ec⟩ := (exercise_217_3_b.1 β).mp hbne
  set e0 := cardForm.toMWGStrategy card_finite card_h0 cardPay 0
  set e1 := cardForm.toMWGStrategy card_finite card_h0 cardPay 1
  let : Fintype (cardForm.PureStrategy 0) := Fintype.ofEquiv _ e0.symm
  let : Fintype (cardForm.PureStrategy 1) := Fintype.ofEquiv _ e1.symm
  have nn0 : ∀ t, 0 ≤ σ 0 (e0 t) := fun t => (hne.1 0).1 _
  have nn1 : ∀ t, 0 ≤ σ 1 (e1 t) := fun t => (hne.1 1).1 _
  have sum0 : ∀ z, cardForm.mixedWeight card_finite card_h0 cardPay (σ 0) z =
      ∑ t, σ 0 (e0 t) * cardForm.behavWeight card_finite card_h0 cardPay 0
        (cardForm.pureBehav t) z := by
    intro z
    rw [cardForm.mixedWeight_eq_sum, ← Equiv.sum_comp e0]
    simp only [e0, Equiv.symm_apply_apply]
  have sum1 : ∀ z, cardForm.mixedWeight card_finite card_h0 cardPay (σ 1) z =
      ∑ t, σ 1 (e1 t) * cardForm.behavWeight card_finite card_h0 cardPay 1
        (cardForm.pureBehav t) z := by
    intro z
    rw [cardForm.mixedWeight_eq_sum, ← Equiv.sum_comp e1]
    simp only [e1, Equiv.symm_apply_apply]
  have term : ∀ z, z = [0, 2] ∨ z = [1, 2] ∨ z = [0, 3, 4] ∨ z = [0, 3, 5] ∨ z = [1, 3, 4] ∨
      z = [1, 3, 5] → cardForm.base.form.IsFiniteTerminal z := fun z hz => card_terminal_iff.mpr hz
  -- the three sums for player 1 and two for player 2
  have hH2 : ∑ t : cardForm.PureStrategy 0, σ 0 (e0 t) * (if (t cardIH).1 = 2 then 1 else 0) =
      0 := by
    have := hw 0 [0, 2] (term _ (by simp))
    rw [sum0, (card_weight0 _).1, card_beh0 (hβ 0), ea] at this
    simp only [(card_weight0 _).1, ImperfectGameForm.pureBehav] at this
    linarith
  have hL3 : ∑ t : cardForm.PureStrategy 0, σ 0 (e0 t) * (if (t cardIL).1 = 3 then 1 else 0) =
      3 / 5 := by
    have := hw 0 [1, 3, 4] (term _ (by simp))
    rw [sum0, (card_weight0 _).2.2, eb] at this
    simp only [(card_weight0 _).2.2, ImperfectGameForm.pureBehav] at this
    linarith
  have hL2 : ∑ t : cardForm.PureStrategy 0, σ 0 (e0 t) * (if (t cardIL).1 = 2 then 1 else 0) =
      2 / 5 := by
    have := hw 0 [1, 2] (term _ (by simp))
    rw [sum0, (card_weight0 _).2.1, card_beh0 (hβ 0), eb] at this
    simp only [(card_weight0 _).2.1, ImperfectGameForm.pureBehav] at this
    linarith
  have hJ5 : ∑ t : cardForm.PureStrategy 1, σ 1 (e1 t) * (if (t cardJ).1 = 5 then 1 else 0) =
      2 / 5 := by
    have := hw 1 [0, 3, 5] (term _ (by simp))
    rw [sum1, card_weight1, ec] at this
    simp only [card_weight1, ImperfectGameForm.pureBehav] at this
    linarith
  have hJ4 : ∑ t : cardForm.PureStrategy 1, σ 1 (e1 t) * (if (t cardJ).1 = 4 then 1 else 0) =
      3 / 5 := by
    have := hw 1 [0, 3, 4] (term _ (by simp))
    rw [sum1, card_weight1, card_beh1 (hβ 1), ec] at this
    simp only [card_weight1, ImperfectGameForm.pureBehav] at this
    linarith
  -- strategies announcing `L` holding `H` have probability zero
  have z2 : ∀ t : cardForm.PureStrategy 0, (t cardIH).1 = 2 → σ 0 (e0 t) = 0 := by
    intro t ht
    have := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => mul_nonneg (nn0 t)
      (by split_ifs <;> norm_num)).mp hH2 t (Finset.mem_univ t)
    simpa [ht] using this
  have act0 : ∀ (t : cardForm.PureStrategy 0) S, (t S).1 = 2 ∨ (t S).1 = 3 :=
    fun t S => (card_actionsAt0 S _).mp (t S).2
  have act1 : ∀ (t : cardForm.PureStrategy 1) S, (t S).1 = 4 ∨ (t S).1 = 5 :=
    fun t S => (card_actionsAt1 S _).mp (t S).2
  -- the sum over the strategies taking `x` at `{L}` reduces to the one claiming at `{H}`
  have single0 : ∀ (t : cardForm.PureStrategy 0) (x : Fin 6), (t cardIH).1 = 3 →
      (t cardIL).1 = x →
      ∑ t' : cardForm.PureStrategy 0, σ 0 (e0 t') * (if (t' cardIL).1 = x then 1 else 0) =
        σ 0 (e0 t) := by
    intro t x hH hL
    rw [Finset.sum_eq_single t (fun t' _ hne' => ?_) (fun h => absurd (Finset.mem_univ t) h)]
    · simp [hL]
    · by_cases hx : (t' cardIL).1 = x
      · rcases act0 t' cardIH with h2 | h3
        · rw [z2 t' h2, zero_mul]
        · exact absurd (card_pure0_ext (h3.trans hH.symm) (hx.trans hL.symm)) hne'
      · simp [hx]
  have single1 : ∀ (t : cardForm.PureStrategy 1) (x : Fin 6), (t cardJ).1 = x →
      ∑ t' : cardForm.PureStrategy 1, σ 1 (e1 t') * (if (t' cardJ).1 = x then 1 else 0) =
        σ 1 (e1 t) := by
    intro t x hx
    rw [Finset.sum_eq_single t (fun t' _ hne' => ?_) (fun h => absurd (Finset.mem_univ t) h)]
    · simp [hx]
    · by_cases hx' : (t' cardJ).1 = x
      · exact absurd (card_pure1_ext (hx'.trans hx.symm)) hne'
      · simp [hx']
  refine ⟨fun t => ?_, fun t => ?_, ?_⟩
  · rcases act0 t cardIH with h2 | h3
    · rw [z2 t h2, h2]
      norm_num
    · rcases act0 t cardIL with l2 | l3
      · rw [← single0 t 2 h3 l2, hL2, h3, l2]
        norm_num
      · rw [← single0 t 3 h3 l3, hL3, h3, l3]
        norm_num
  · rcases act1 t cardJ with j4 | j5
    · rw [← single1 t 4 j4, hJ4, j4]
      norm_num
    · rw [← single1 t 5 j5, hJ5, j5]
      norm_num
  · rw [cardForm.mixedPayoff_eq_behavPayoff card_finite card_h0 cardPay hw]
    exact exercise_217_3_b.2.2 β hbne

/-- **Exercise 217.3 (b)** (O&R, p. 217), mixed strategies. The card game has a unique Nash
equilibrium in mixed strategies: player 1 claims `H` whatever her card with probability `3/5`
and claims `H` holding `H` but announces `L` holding `L` with probability `2/5` (she never
announces `L` holding `H`); player 2 insists with probability `2/5`. Player 1's expected payoff
is `3/5`. (Its outcome is that of the behavioral equilibrium `cardNE`, by perfect recall.) -/
theorem exercise_217_3_b_mixed :
    (∀ σ, cardForm.IsMixedNE card_finite card_h0 cardPay σ ↔
      (∀ t : cardForm.PureStrategy 0,
        σ 0 (cardForm.toMWGStrategy card_finite card_h0 cardPay 0 t) =
          (if (t cardIH).1 = 3 then 1 else 0) * (if (t cardIL).1 = 3 then 3 / 5 else 2 / 5)) ∧
      (∀ t : cardForm.PureStrategy 1,
        σ 1 (cardForm.toMWGStrategy card_finite card_h0 cardPay 1 t) =
          if (t cardJ).1 = 5 then 2 / 5 else 3 / 5)) ∧
    (∃ σ, cardForm.IsMixedNE card_finite card_h0 cardPay σ) ∧
    ∀ σ, cardForm.IsMixedNE card_finite card_h0 cardPay σ →
      cardForm.mixedPayoff card_finite card_h0 cardPay σ 0 = 3 / 5 := by
  obtain ⟨σs, hσs⟩ := cardForm.exists_isMixedNE card_finite card_h0 cardPay
  refine ⟨fun σ => ⟨fun h => ⟨(card_mixedNE_values h).1, (card_mixedNE_values h).2.1⟩,
    fun ⟨h0, h1⟩ => ?_⟩, ⟨σs, hσs⟩, fun σ h => (card_mixedNE_values h).2.2⟩
  obtain ⟨s0, s1, -⟩ := card_mixedNE_values hσs
  have e : σ = σs := by
    funext j t
    fin_cases j
    · obtain ⟨t', rfl⟩ := (cardForm.toMWGStrategy card_finite card_h0 cardPay 0).surjective t
      exact (h0 t').trans (s0 t').symm
    · obtain ⟨t', rfl⟩ := (cardForm.toMWGStrategy card_finite card_h0 cardPay 1).surjective t
      exact (h1 t').trans (s1 t').symm
  rw [e]
  exact hσs

end OR.ImperfectInformation

set_option linter.style.longLine false
#print axioms OR.ImperfectInformation.MovesAt
#print axioms OR.ImperfectInformation.MovesAt.mem
#print axioms OR.ImperfectInformation.MovesAt.unique
#print axioms OR.ImperfectInformation.MovesAt.not_chance
#print axioms OR.ImperfectInformation.ImperfectGameForm
#print axioms OR.ImperfectInformation.ImperfectGameForm.mk
#print axioms OR.ImperfectInformation.ImperfectGameForm.base
#print axioms OR.ImperfectInformation.ImperfectGameForm.info
#print axioms OR.ImperfectInformation.ImperfectGameForm.mem_info
#print axioms OR.ImperfectInformation.ImperfectGameForm.info_movesAt
#print axioms OR.ImperfectInformation.ImperfectGameForm.info_eq
#print axioms OR.ImperfectInformation.ImperfectGameForm.info_actions
#print axioms OR.ImperfectInformation.ImperfectGameForm.infoSets
#print axioms OR.ImperfectInformation.ImperfectGameForm.InfoSet
#print axioms OR.ImperfectInformation.ImperfectGameForm.actionsAt
#print axioms OR.ImperfectInformation.ImperfectGameForm.info_mem_infoSets
#print axioms OR.ImperfectInformation.ImperfectGameForm.infoOf
#print axioms OR.ImperfectInformation.ImperfectGameForm.info_symm
#print axioms OR.ImperfectInformation.ImperfectGameForm.actionsAt_info
#print axioms OR.ImperfectInformation.ImperfectGameForm.definition_200_1
#print axioms OR.ImperfectInformation.ImperfectGameForm.sameInfoSet_iff
#print axioms OR.ImperfectInformation.partitionInfo
#print axioms OR.ImperfectInformation.partitionInfo_spec
#print axioms OR.ImperfectInformation.partitionInfo_eq
#print axioms OR.ImperfectInformation.ofPartition
#print axioms OR.ImperfectInformation.infoSets_ofPartition
#print axioms OR.ImperfectInformation.ImperfectGame
#print axioms OR.ImperfectInformation.ImperfectGame.mk
#print axioms OR.ImperfectInformation.ImperfectGame.form
#print axioms OR.ImperfectInformation.ImperfectGame.pref
#print axioms OR.ImperfectInformation.ImperfectGame.exists_payoff
#print axioms OR.ImperfectInformation.ImperfectGame.ofPayoff
#print axioms OR.ImperfectInformation.ImperfectGame.isPreference
#print axioms OR.ImperfectInformation.ImperfectGame.toChanceGame
#print axioms OR.ImperfectInformation.claim_11_1_a
#print axioms OR.ImperfectInformation.ImperfectGameForm.PureStrategy
#print axioms OR.ImperfectInformation.ImperfectGameForm.definition_203_1
#print axioms OR.ImperfectInformation.ImperfectGameForm.toHistStrategy
#print axioms OR.ImperfectInformation.ImperfectGameForm.toHistStrategy_apply
#print axioms OR.ImperfectInformation.ImperfectGameForm.toHistStrategy_info
#print axioms OR.ImperfectInformation.ImperfectGameForm.toHistStrategy_injective
#print axioms OR.ImperfectInformation.ImperfectGameForm.exists_toHistStrategy_eq
#print axioms OR.ImperfectInformation.ImperfectGameForm.toHistProfile
#print axioms OR.ImperfectInformation.ImperfectGameForm.outcome
#print axioms OR.ImperfectInformation.ImperfectGame.strategicForm
#print axioms OR.ImperfectInformation.ImperfectGame.claim_11_1_e
#print axioms OR.ImperfectInformation.ofChance
#print axioms OR.ImperfectInformation.toHistStrategy_ofChance_bijective
#print axioms OR.ImperfectInformation.ofChanceStrategyEquiv
#print axioms OR.ImperfectInformation.claim_11_1_c
#print axioms OR.ImperfectInformation.movesAt_iff_list
#print axioms OR.ImperfectInformation.ofLists
#print axioms OR.ImperfectInformation.mem_info_ofLists
#print axioms OR.ImperfectInformation.ofListNoChance
#print axioms OR.ImperfectInformation.fig214_1Hist
#print axioms OR.ImperfectInformation.fig214_1Base
#print axioms OR.ImperfectInformation.fig214_1Info
#print axioms OR.ImperfectInformation.fig214_1Form
#print axioms OR.ImperfectInformation.fig214_1_movesAt_iff
#print axioms OR.ImperfectInformation.fig214_1_H_finite
#print axioms OR.ImperfectInformation.claim_11_1_b
#print axioms OR.ImperfectInformation.fig202_1Hist
#print axioms OR.ImperfectInformation.fig202_1Player
#print axioms OR.ImperfectInformation.fig202_1Base
#print axioms OR.ImperfectInformation.fig202_1Info
#print axioms OR.ImperfectInformation.fig202_1Form
#print axioms OR.ImperfectInformation.fig202_1Payoff
#print axioms OR.ImperfectInformation.fig202_1Game
#print axioms OR.ImperfectInformation.fig202_1_movesAt_iff
#print axioms OR.ImperfectInformation.fig202_1_H_finite
#print axioms OR.ImperfectInformation.example_202_1
#print axioms OR.ImperfectInformation.fig203_1MidHist
#print axioms OR.ImperfectInformation.fig203_1MidPlayer
#print axioms OR.ImperfectInformation.fig203_1MidBase
#print axioms OR.ImperfectInformation.fig203_1MidInfo
#print axioms OR.ImperfectInformation.fig203_1MidForm
#print axioms OR.ImperfectInformation.fig203_1Mid_movesAt_iff
#print axioms OR.ImperfectInformation.fig203_1RightHist
#print axioms OR.ImperfectInformation.fig203_1RightInfo
#print axioms OR.ImperfectInformation.fig203_1RightBase
#print axioms OR.ImperfectInformation.fig203_1RightForm
#print axioms OR.ImperfectInformation.fig203_1Right_movesAt_iff
#print axioms OR.ImperfectInformation.flatMap_pair_injective
#print axioms OR.ImperfectInformation.ImperfectGameForm.pastRev
#print axioms OR.ImperfectInformation.ImperfectGameForm.past
#print axioms OR.ImperfectInformation.ImperfectGameForm.experience
#print axioms OR.ImperfectInformation.ImperfectGameForm.past_nil
#print axioms OR.ImperfectInformation.ImperfectGameForm.past_append_singleton
#print axioms OR.ImperfectInformation.ImperfectGameForm.past_append_singleton_of_movesAt
#print axioms OR.ImperfectInformation.ImperfectGameForm.past_append_singleton_of_not
#print axioms OR.ImperfectInformation.ImperfectGameForm.exercise_203_2
#print axioms OR.ImperfectInformation.ImperfectGameForm.mem_past_iff
#print axioms OR.ImperfectInformation.ImperfectGameForm.past_prefix
#print axioms OR.ImperfectInformation.ImperfectGameForm.past_append_prefix
#print axioms OR.ImperfectInformation.ImperfectGameForm.past_last
#print axioms OR.ImperfectInformation.ImperfectGameForm.HasPerfectRecall
#print axioms OR.ImperfectInformation.ImperfectGameForm.definition_203_3
#print axioms OR.ImperfectInformation.ImperfectGameForm.experience_eq_iff_past
#print axioms OR.ImperfectInformation.ImperfectGameForm.NoAbsentMindedness
#print axioms OR.ImperfectInformation.ImperfectGameForm.RecallFor
#print axioms OR.ImperfectInformation.ImperfectGameForm.exists_append_prefix
#print axioms OR.ImperfectInformation.ImperfectGameForm.HasPerfectRecall.noAbsentMindedness
#print axioms OR.ImperfectInformation.ImperfectGameForm.HasPerfectRecall.recallFor
#print axioms OR.ImperfectInformation.ImperfectGameForm.past_eq_of_recall
#print axioms OR.ImperfectInformation.ImperfectGameForm.hasPerfectRecall_iff
#print axioms OR.ImperfectInformation.ImperfectGameForm.claim_11_4_f
#print axioms OR.ImperfectInformation.ImperfectGameForm.cell
#print axioms OR.ImperfectInformation.ImperfectGameForm.cell_of_movesAt
#print axioms OR.ImperfectInformation.ImperfectGameForm.cell_of_chance
#print axioms OR.ImperfectInformation.ImperfectGameForm.nonterminal_cases
#print axioms OR.ImperfectInformation.ImperfectGameForm.mem_cell
#print axioms OR.ImperfectInformation.ImperfectGameForm.cell_spec
#print axioms OR.ImperfectInformation.ImperfectGameForm.rep
#print axioms OR.ImperfectInformation.ImperfectGameForm.rep_mem
#print axioms OR.ImperfectInformation.ImperfectGameForm.rep_cell
#print axioms OR.ImperfectInformation.ImperfectGameForm.bridgeLabels
#print axioms OR.ImperfectInformation.ImperfectGameForm.mem_bridgeLabels
#print axioms OR.ImperfectInformation.ImperfectGameForm.BridgeLabel
#print axioms OR.ImperfectInformation.ImperfectGameForm.rep_cell_mem_bridgeLabels
#print axioms OR.ImperfectInformation.ImperfectGameForm.labelOf
#print axioms OR.ImperfectInformation.ImperfectGameForm.labelOf_eq_iff
#print axioms OR.ImperfectInformation.ImperfectGameForm.chance_congr
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWG
#print axioms OR.ImperfectInformation.ImperfectGameForm.mem_toMWG_nodes
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWG_isDecision_iff
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWG_isDecision_reverse
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWG_isTerminal_iff
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWG_info_reverse
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWG_info_eq_iff
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWG_player_info
#print axioms OR.ImperfectInformation.ImperfectGameForm.mem_toMWG_avail
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWG_natureProb
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWG_payoff_reverse
#print axioms OR.ImperfectInformation.ImperfectGameForm.infoSet_rep
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWGInfoSet
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWGInfoSet_val
#print axioms OR.ImperfectInformation.ImperfectGameForm.actionsAt_iff_avail
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWGStrategy
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWGStrategy_info
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWG_noAbsentMindedness_iff
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWG_recallFor_iff
#print axioms OR.ImperfectInformation.ImperfectGameForm.hasPerfectRecall_iff_toMWG
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWG_kuhn
#print axioms OR.ImperfectInformation.fig202_1_info_nil
#print axioms OR.ImperfectInformation.fig202_1_info_LA
#print axioms OR.ImperfectInformation.fig202_1_info_LB
#print axioms OR.ImperfectInformation.fig202_1_experience_L
#print axioms OR.ImperfectInformation.claim_11_1_f
#print axioms OR.ImperfectInformation.claim_11_1_g
#print axioms OR.ImperfectInformation.claim_11_1_h
#print axioms OR.ImperfectInformation.claim_11_1_i
#print axioms OR.ImperfectInformation.claim_11_1_j
#print axioms OR.ImperfectInformation.ImperfectGameForm.pick
#print axioms OR.ImperfectInformation.ImperfectGameForm.pick_of_mem
#print axioms OR.ImperfectInformation.ImperfectGameForm.pick_info
#print axioms OR.ImperfectInformation.ImperfectGameForm.pick_mem
#print axioms OR.ImperfectInformation.ImperfectGameForm.act_toHistProfile
#print axioms OR.ImperfectInformation.ImperfectGameForm.pick_act
#print axioms OR.ImperfectInformation.ImperfectGameForm.act_eq_of_pick
#print axioms OR.ImperfectInformation.ImperfectGameForm.exists_movesAt
#print axioms OR.ImperfectInformation.ImperfectGameForm.pureStrategy_ext
#print axioms OR.ImperfectInformation.ImperfectGameForm.mkStrategy
#print axioms OR.ImperfectInformation.ImperfectGameForm.pick_mkStrategy
#print axioms OR.ImperfectInformation.ImperfectGameForm.actionsAt_nonempty
#print axioms OR.ImperfectInformation.ImperfectGameForm.choose_mem
#print axioms OR.ImperfectInformation.ImperfectGameForm.info_eq_of_mem
#print axioms OR.ImperfectInformation.ImperfectGameForm.movesAt_of_mem
#print axioms OR.ImperfectInformation.ImperfectGameForm.labOutcome
#print axioms OR.ImperfectInformation.LabeledForm
#print axioms OR.ImperfectInformation.LabeledForm.mk
#print axioms OR.ImperfectInformation.LabeledForm.Act
#print axioms OR.ImperfectInformation.LabeledForm.form
#print axioms OR.ImperfectInformation.LabeledForm.lab
#print axioms OR.ImperfectInformation.LabeledForm.finite
#print axioms OR.ImperfectInformation.LabeledForm.hasFiniteHorizon
#print axioms OR.ImperfectInformation.LabeledForm.labT
#print axioms OR.ImperfectInformation.LabeledForm.game
#print axioms OR.ImperfectInformation.LabeledForm.sGame
#print axioms OR.ImperfectInformation.LabeledForm.out
#print axioms OR.ImperfectInformation.LabeledForm.map_outcome
#print axioms OR.ImperfectInformation.LabeledForm.expect_outcome
#print axioms OR.ImperfectInformation.LabeledForm.sGame_pref
#print axioms OR.ImperfectInformation.LabeledForm.indifferent_iff
#print axioms OR.ImperfectInformation.SameReducedForm
#print axioms OR.ImperfectInformation.StratRel
#print axioms OR.ImperfectInformation.IsCorrespondence
#print axioms OR.ImperfectInformation.IsCorrespondence.mk
#print axioms OR.ImperfectInformation.IsCorrespondence.total
#print axioms OR.ImperfectInformation.IsCorrespondence.total'
#print axioms OR.ImperfectInformation.IsCorrespondence.out_eq
#print axioms OR.ImperfectInformation.IsCorrespondence.symm
#print axioms OR.ImperfectInformation.IsCorrespondence.equiv_of
#print axioms OR.ImperfectInformation.repOf
#print axioms OR.ImperfectInformation.repOf_equiv
#print axioms OR.ImperfectInformation.eq_repOf
#print axioms OR.ImperfectInformation.corrMap
#print axioms OR.ImperfectInformation.corrMap_symm
#print axioms OR.ImperfectInformation.IsCorrespondence.sameReducedForm
#print axioms OR.ImperfectInformation.SameReducedForm.symm
#print axioms OR.ImperfectInformation.SameReducedForm.trans
#print axioms OR.ImperfectInformation.SameReducedForm.refl
#print axioms OR.ImperfectInformation.SimStep
#print axioms OR.ImperfectInformation.sim_histLottery
#print axioms OR.ImperfectInformation.ImperfectGameForm.ConsistentWith
#print axioms OR.ImperfectInformation.ImperfectGameForm.concat_eq_concat
#print axioms OR.ImperfectInformation.ImperfectGameForm.concat_prefix_concat
#print axioms OR.ImperfectInformation.ImperfectGameForm.consistentWith_nil
#print axioms OR.ImperfectInformation.ImperfectGameForm.ConsistentWith.append
#print axioms OR.ImperfectInformation.IsInflation
#print axioms OR.ImperfectInformation.IsInflation.mk
#print axioms OR.ImperfectInformation.IsInflation.base_eq
#print axioms OR.ImperfectInformation.IsInflation.mem_infoSets
#print axioms OR.ImperfectInformation.IsInflation.info_eq
#print axioms OR.ImperfectInformation.IsInflation.info_sub
#print axioms OR.ImperfectInformation.IsInflation.separated
#print axioms OR.ImperfectInformation.IsInflation.movesAt_iff
#print axioms OR.ImperfectInformation.IsInflation.info_subset
#print axioms OR.ImperfectInformation.IsInflation.mem_info_of_consistent
#print axioms OR.ImperfectInformation.claim_11_2_j
#print axioms OR.ImperfectInformation.superIns
#print axioms OR.ImperfectInformation.superIns_of_not
#print axioms OR.ImperfectInformation.superIns_append
#print axioms OR.ImperfectInformation.superIns_concat
#print axioms OR.ImperfectInformation.superIns_mem_concat
#print axioms OR.ImperfectInformation.IsSuperfluous
#print axioms OR.ImperfectInformation.IsSuperfluous.mk
#print axioms OR.ImperfectInformation.IsSuperfluous.movesAt
#print axioms OR.ImperfectInformation.IsSuperfluous.mem
#print axioms OR.ImperfectInformation.IsSuperfluous.mem_iff
#print axioms OR.ImperfectInformation.IsSuperfluous.lab_eq
#print axioms OR.ImperfectInformation.IsSuperfluous.info_mem
#print axioms OR.ImperfectInformation.IsSuperfluous.chance_eq
#print axioms OR.ImperfectInformation.IsSuperfluous.mem'
#print axioms OR.ImperfectInformation.IsSuperfluous.player'
#print axioms OR.ImperfectInformation.IsSuperfluous.info'
#print axioms OR.ImperfectInformation.IsSuperfluous.chance'
#print axioms OR.ImperfectInformation.IsSuperfluous.lab'
#print axioms OR.ImperfectInformation.IsSuperfluous.mem_concat_iff
#print axioms OR.ImperfectInformation.IsSuperfluous.nonterminal_iff
#print axioms OR.ImperfectInformation.IsSuperfluous.movesAt_iff
#print axioms OR.ImperfectInformation.claim_11_2_k
#print axioms OR.ImperfectInformation.coalDec
#print axioms OR.ImperfectInformation.coalExp
#print axioms OR.ImperfectInformation.coalExp_nil
#print axioms OR.ImperfectInformation.coalExp_concat
#print axioms OR.ImperfectInformation.coalDec_inl
#print axioms OR.ImperfectInformation.coalDec_inr
#print axioms OR.ImperfectInformation.CoalWF
#print axioms OR.ImperfectInformation.coalWF_concat
#print axioms OR.ImperfectInformation.IsCoalescing
#print axioms OR.ImperfectInformation.IsCoalescing.mk
#print axioms OR.ImperfectInformation.IsCoalescing.mem_infoSets
#print axioms OR.ImperfectInformation.IsCoalescing.mem_actions
#print axioms OR.ImperfectInformation.IsCoalescing.next_infoSets
#print axioms OR.ImperfectInformation.IsCoalescing.mem'
#print axioms OR.ImperfectInformation.IsCoalescing.player'
#print axioms OR.ImperfectInformation.IsCoalescing.info'
#print axioms OR.ImperfectInformation.IsCoalescing.chance'
#print axioms OR.ImperfectInformation.IsCoalescing.lab_eq
#print axioms OR.ImperfectInformation.IsCoalescing.mem_concat_iff
#print axioms OR.ImperfectInformation.IsCoalescing.next_ne
#print axioms OR.ImperfectInformation.IsCoalescing.not_mem_of_mem_next
#print axioms OR.ImperfectInformation.IsCoalescing.coalExp_not_mem_next
#print axioms OR.ImperfectInformation.IsCoalescing.nonterminal_iff
#print axioms OR.ImperfectInformation.IsCoalescing.movesAt_iff
#print axioms OR.ImperfectInformation.claim_11_2_l
#print axioms OR.ImperfectInformation.swap2
#print axioms OR.ImperfectInformation.swap2_concat
#print axioms OR.ImperfectInformation.swap2_swap2
#print axioms OR.ImperfectInformation.interSw
#print axioms OR.ImperfectInformation.InterMid
#print axioms OR.ImperfectInformation.interMid_iff
#print axioms OR.ImperfectInformation.PrefixFree
#print axioms OR.ImperfectInformation.interSw_of_mem
#print axioms OR.ImperfectInformation.interSw_of_not
#print axioms OR.ImperfectInformation.InterOrd
#print axioms OR.ImperfectInformation.interSw_concat
#print axioms OR.ImperfectInformation.interRep
#print axioms OR.ImperfectInformation.IsInterchange
#print axioms OR.ImperfectInformation.IsInterchange.mk
#print axioms OR.ImperfectInformation.IsInterchange.ne
#print axioms OR.ImperfectInformation.IsInterchange.movesAt_i
#print axioms OR.ImperfectInformation.IsInterchange.movesAt_j
#print axioms OR.ImperfectInformation.IsInterchange.sub
#print axioms OR.ImperfectInformation.IsInterchange.next
#print axioms OR.ImperfectInformation.IsInterchange.prefixFree
#print axioms OR.ImperfectInformation.IsInterchange.mem'
#print axioms OR.ImperfectInformation.IsInterchange.player'
#print axioms OR.ImperfectInformation.IsInterchange.info'
#print axioms OR.ImperfectInformation.IsInterchange.chance'
#print axioms OR.ImperfectInformation.IsInterchange.lab_eq
#print axioms OR.ImperfectInformation.relabel_total
#print axioms OR.ImperfectInformation.IsInterchange.not_mid_of_mem
#print axioms OR.ImperfectInformation.IsInterchange.movesAt_of_mem
#print axioms OR.ImperfectInformation.IsInterchange.mem_ord
#print axioms OR.ImperfectInformation.IsInterchange.mem_ord_concat
#print axioms OR.ImperfectInformation.IsInterchange.mem_mid
#print axioms OR.ImperfectInformation.IsInterchange.mem_after
#print axioms OR.ImperfectInformation.IsInterchange.ord_of_mid_concat
#print axioms OR.ImperfectInformation.IsInterchange.movesAt_ord
#print axioms OR.ImperfectInformation.IsInterchange.movesAt_h0
#print axioms OR.ImperfectInformation.IsInterchange.movesAt_mid
#print axioms OR.ImperfectInformation.IsInterchange.movesAt_rep
#print axioms OR.ImperfectInformation.claim_11_2_m
#print axioms OR.ImperfectInformation.PrincipleStep
#print axioms OR.ImperfectInformation.Equivalent
#print axioms OR.ImperfectInformation.PrincipleStep.sameReducedForm
#print axioms OR.ImperfectInformation.Equivalent.sameReducedForm
#print axioms OR.ImperfectInformation.NoSubhistoryInfo
#print axioms OR.ImperfectInformation.ThompsonConverse
#print axioms OR.ImperfectInformation.NoChance
#print axioms OR.ImperfectInformation.PerfectInfo
#print axioms OR.ImperfectInformation.OneInflation
#print axioms OR.ImperfectInformation.OneCoalescing
#print axioms OR.ImperfectInformation.exists_fork
#print axioms OR.ImperfectInformation.exercise_208_1_a
#print axioms OR.ImperfectInformation.exercise_208_1_a_coalescing
#print axioms OR.ImperfectInformation.splitInfo
#print axioms OR.ImperfectInformation.splitInfo_info_of_mem
#print axioms OR.ImperfectInformation.splitInfo_info_of_not
#print axioms OR.ImperfectInformation.nonSingletons
#print axioms OR.ImperfectInformation.InflCoalStep
#print axioms OR.ImperfectInformation.EquivalentIC
#print axioms OR.ImperfectInformation.EquivalentIC.equivalent
#print axioms OR.ImperfectInformation.deflate_exists
#print axioms OR.ImperfectInformation.coalExp_append
#print axioms OR.ImperfectInformation.coalExp_eq_nil
#print axioms OR.ImperfectInformation.CoalWF.of_append
#print axioms OR.ImperfectInformation.CoalWF.head_ne
#print axioms OR.ImperfectInformation.CoalWF.tail_inl
#print axioms OR.ImperfectInformation.eq_map_inl_coalExp
#print axioms OR.ImperfectInformation.coalExp_injective_root
#print axioms OR.ImperfectInformation.rootCoalBase
#print axioms OR.ImperfectInformation.rootCoalForm
#print axioms OR.ImperfectInformation.player_eq_some
#print axioms OR.ImperfectInformation.movesAt_of_nonterminal
#print axioms OR.ImperfectInformation.rootCoal_nonterminal
#print axioms OR.ImperfectInformation.rootCoal_isCoalescing
#print axioms OR.ImperfectInformation.rootCoal_finite
#print axioms OR.ImperfectInformation.rootCoal_ncard_lt
#print axioms OR.ImperfectInformation.nonterminal_head
#print axioms OR.ImperfectInformation.coalesce_exists
#print axioms OR.ImperfectInformation.exercise_208_1_b
#print axioms OR.ImperfectInformation.exercise_208_1_b_sameReducedForm
#print axioms OR.ImperfectInformation.gam1Hist
#print axioms OR.ImperfectInformation.gam1Player
#print axioms OR.ImperfectInformation.gam1Base
#print axioms OR.ImperfectInformation.gam1Info
#print axioms OR.ImperfectInformation.gam1Form
#print axioms OR.ImperfectInformation.gam1Lab
#print axioms OR.ImperfectInformation.gam2Info
#print axioms OR.ImperfectInformation.gam2Form
#print axioms OR.ImperfectInformation.gam1_movesAt_iff
#print axioms OR.ImperfectInformation.gam1_finite
#print axioms OR.ImperfectInformation.gam1
#print axioms OR.ImperfectInformation.gam2
#print axioms OR.ImperfectInformation.gam2I
#print axioms OR.ImperfectInformation.claim_11_2_c
#print axioms OR.ImperfectInformation.coalWF_root_iff
#print axioms OR.ImperfectInformation.rootDec
#print axioms OR.ImperfectInformation.rootDec_coalExp
#print axioms OR.ImperfectInformation.mem_iff_rootDec
#print axioms OR.ImperfectInformation.fig204Hist
#print axioms OR.ImperfectInformation.fig204Left
#print axioms OR.ImperfectInformation.fig204Lab
#print axioms OR.ImperfectInformation.fig204_finite
#print axioms OR.ImperfectInformation.fig204_noChance
#print axioms OR.ImperfectInformation.claim_11_2_a
#print axioms OR.ImperfectInformation.movesAt_ofListNoChance
#print axioms OR.ImperfectInformation.not_isChance_ofListNoChance
#print axioms OR.ImperfectInformation.gam4Hist
#print axioms OR.ImperfectInformation.gam4Player
#print axioms OR.ImperfectInformation.gam4Base
#print axioms OR.ImperfectInformation.gam4Info
#print axioms OR.ImperfectInformation.gam4Form
#print axioms OR.ImperfectInformation.gam4Lab
#print axioms OR.ImperfectInformation.gam4_finite
#print axioms OR.ImperfectInformation.claim_11_2_g
#print axioms OR.ImperfectInformation.contsIn
#print axioms OR.ImperfectInformation.mem_contsIn
#print axioms OR.ImperfectInformation.superDel
#print axioms OR.ImperfectInformation.superDel_superIns
#print axioms OR.ImperfectInformation.mem_iff_of_leftInv
#print axioms OR.ImperfectInformation.gam3Hist
#print axioms OR.ImperfectInformation.gam3Player
#print axioms OR.ImperfectInformation.gam3Base
#print axioms OR.ImperfectInformation.gam3Info
#print axioms OR.ImperfectInformation.gam3Form
#print axioms OR.ImperfectInformation.gam3Lab
#print axioms OR.ImperfectInformation.gam3_finite
#print axioms OR.ImperfectInformation.claim_11_2_e
#print axioms OR.ImperfectInformation.interSw_interSw
#print axioms OR.ImperfectInformation.gam5Hist
#print axioms OR.ImperfectInformation.gam5Player
#print axioms OR.ImperfectInformation.gam5Base
#print axioms OR.ImperfectInformation.gam5Info
#print axioms OR.ImperfectInformation.gam5Form
#print axioms OR.ImperfectInformation.gam5Lab
#print axioms OR.ImperfectInformation.gam5_finite
#print axioms OR.ImperfectInformation.claim_11_2_i
#print axioms OR.ImperfectInformation.oneVal
#print axioms OR.ImperfectInformation.oneVal_eq_of_equiv
#print axioms OR.ImperfectInformation.sameReducedForm_three
#print axioms OR.ImperfectInformation.root_only_out
#print axioms OR.ImperfectInformation.chHist
#print axioms OR.ImperfectInformation.chPlayer
#print axioms OR.ImperfectInformation.chBase
#print axioms OR.ImperfectInformation.chInfo
#print axioms OR.ImperfectInformation.chForm
#print axioms OR.ImperfectInformation.chLab
#print axioms OR.ImperfectInformation.ch_finite
#print axioms OR.ImperfectInformation.chGame
#print axioms OR.ImperfectInformation.ch_movesAt_iff
#print axioms OR.ImperfectInformation.ch_isChance
#print axioms OR.ImperfectInformation.ch_not_noChance
#print axioms OR.ImperfectInformation.ch_noSubhistoryInfo
#print axioms OR.ImperfectInformation.ch_actionsAt
#print axioms OR.ImperfectInformation.chStrat
#print axioms OR.ImperfectInformation.ch_out
#print axioms OR.ImperfectInformation.chW
#print axioms OR.ImperfectInformation.ch_val_const
#print axioms OR.ImperfectInformation.ch_val_id
#print axioms OR.ImperfectInformation.claim_11_2_n
#print axioms OR.ImperfectInformation.claim_11_2_n_printed_false
#print axioms OR.ImperfectInformation.HasChance
#print axioms OR.ImperfectInformation.IsSuperfluous.hasChance_iff
#print axioms OR.ImperfectInformation.IsCoalescing.exists_coalExp
#print axioms OR.ImperfectInformation.IsCoalescing.hasChance_iff
#print axioms OR.ImperfectInformation.IsInterchange.hasChance_iff
#print axioms OR.ImperfectInformation.PrincipleStep.hasChance_iff
#print axioms OR.ImperfectInformation.Equivalent.hasChance_iff
#print axioms OR.ImperfectInformation.coinHist
#print axioms OR.ImperfectInformation.coinPlayer
#print axioms OR.ImperfectInformation.coinBase
#print axioms OR.ImperfectInformation.coinForm
#print axioms OR.ImperfectInformation.coin_finite
#print axioms OR.ImperfectInformation.coinGame
#print axioms OR.ImperfectInformation.emptyBase
#print axioms OR.ImperfectInformation.emptyForm
#print axioms OR.ImperfectInformation.empty_finite
#print axioms OR.ImperfectInformation.emptyGame
#print axioms OR.ImperfectInformation.coin_not_movesAt
#print axioms OR.ImperfectInformation.empty_not_movesAt
#print axioms OR.ImperfectInformation.pmf_unit_eq
#print axioms OR.ImperfectInformation.claim_11_2_o_printed_false
#print axioms OR.ImperfectInformation.ThompsonConverseNoChance
#print axioms OR.ImperfectInformation.setsInfo
#print axioms OR.ImperfectInformation.f210PA
#print axioms OR.ImperfectInformation.f210PB
#print axioms OR.ImperfectInformation.f210PC
#print axioms OR.ImperfectInformation.f210PR
#print axioms OR.ImperfectInformation.f210T1
#print axioms OR.ImperfectInformation.f210T2
#print axioms OR.ImperfectInformation.f210T3
#print axioms OR.ImperfectInformation.coalDecodeAux
#print axioms OR.ImperfectInformation.coalWFb
#print axioms OR.ImperfectInformation.coalExp_cons
#print axioms OR.ImperfectInformation.coalDecodeAux_coalExp
#print axioms OR.ImperfectInformation.coalWFb_inl
#print axioms OR.ImperfectInformation.coalWFb_inr
#print axioms OR.ImperfectInformation.coalWF_append_iff
#print axioms OR.ImperfectInformation.coalWF_iff_coalWFb
#print axioms OR.ImperfectInformation.mem_iff_coalDecode
#print axioms OR.ImperfectInformation.f210G1Hist
#print axioms OR.ImperfectInformation.f210G1Base
#print axioms OR.ImperfectInformation.f210G1S0
#print axioms OR.ImperfectInformation.f210G1S1
#print axioms OR.ImperfectInformation.f210G1S2
#print axioms OR.ImperfectInformation.f210G1S3
#print axioms OR.ImperfectInformation.f210G1Info
#print axioms OR.ImperfectInformation.f210G1Form
#print axioms OR.ImperfectInformation.f210G1Lab
#print axioms OR.ImperfectInformation.f210G1_finite
#print axioms OR.ImperfectInformation.f210G1L
#print axioms OR.ImperfectInformation.f210G2Hist
#print axioms OR.ImperfectInformation.f210G2Base
#print axioms OR.ImperfectInformation.f210G2S0
#print axioms OR.ImperfectInformation.f210G2S1
#print axioms OR.ImperfectInformation.f210G2S2
#print axioms OR.ImperfectInformation.f210G2S3
#print axioms OR.ImperfectInformation.f210G2Info
#print axioms OR.ImperfectInformation.f210G2Form
#print axioms OR.ImperfectInformation.f210G2Lab
#print axioms OR.ImperfectInformation.f210G2_finite
#print axioms OR.ImperfectInformation.f210G2L
#print axioms OR.ImperfectInformation.f210G3Hist
#print axioms OR.ImperfectInformation.f210G3Base
#print axioms OR.ImperfectInformation.f210G3S0
#print axioms OR.ImperfectInformation.f210G3S1
#print axioms OR.ImperfectInformation.f210G3S2
#print axioms OR.ImperfectInformation.f210G3S3
#print axioms OR.ImperfectInformation.f210G3Info
#print axioms OR.ImperfectInformation.f210G3Form
#print axioms OR.ImperfectInformation.f210G3Lab
#print axioms OR.ImperfectInformation.f210G3_finite
#print axioms OR.ImperfectInformation.f210G3L
#print axioms OR.ImperfectInformation.f210G4Hist
#print axioms OR.ImperfectInformation.f210G4Base
#print axioms OR.ImperfectInformation.f210G4S0
#print axioms OR.ImperfectInformation.f210G4S1
#print axioms OR.ImperfectInformation.f210G4S2
#print axioms OR.ImperfectInformation.f210G4S3
#print axioms OR.ImperfectInformation.f210G4Info
#print axioms OR.ImperfectInformation.f210G4Form
#print axioms OR.ImperfectInformation.f210G4Lab
#print axioms OR.ImperfectInformation.f210G4_finite
#print axioms OR.ImperfectInformation.f210G4L
#print axioms OR.ImperfectInformation.f210G5Hist
#print axioms OR.ImperfectInformation.f210G5Base
#print axioms OR.ImperfectInformation.f210G5S0
#print axioms OR.ImperfectInformation.f210G5S1
#print axioms OR.ImperfectInformation.f210G5S2
#print axioms OR.ImperfectInformation.f210G5S3
#print axioms OR.ImperfectInformation.f210G5Info
#print axioms OR.ImperfectInformation.f210G5Form
#print axioms OR.ImperfectInformation.f210G5Lab
#print axioms OR.ImperfectInformation.f210G5_finite
#print axioms OR.ImperfectInformation.f210G5L
#print axioms OR.ImperfectInformation.f210G5aHist
#print axioms OR.ImperfectInformation.f210G5aBase
#print axioms OR.ImperfectInformation.f210G5aS0
#print axioms OR.ImperfectInformation.f210G5aS1
#print axioms OR.ImperfectInformation.f210G5aS2
#print axioms OR.ImperfectInformation.f210G5aS3
#print axioms OR.ImperfectInformation.f210G5aInfo
#print axioms OR.ImperfectInformation.f210G5aForm
#print axioms OR.ImperfectInformation.f210G5aLab
#print axioms OR.ImperfectInformation.f210G5a_finite
#print axioms OR.ImperfectInformation.f210G5aL
#print axioms OR.ImperfectInformation.f210G5bHist
#print axioms OR.ImperfectInformation.f210G5bBase
#print axioms OR.ImperfectInformation.f210G5bS0
#print axioms OR.ImperfectInformation.f210G5bS1
#print axioms OR.ImperfectInformation.f210G5bS2
#print axioms OR.ImperfectInformation.f210G5bS3
#print axioms OR.ImperfectInformation.f210G5bInfo
#print axioms OR.ImperfectInformation.f210G5bForm
#print axioms OR.ImperfectInformation.f210G5bLab
#print axioms OR.ImperfectInformation.f210G5b_finite
#print axioms OR.ImperfectInformation.f210G5bL
#print axioms OR.ImperfectInformation.f210G6S0
#print axioms OR.ImperfectInformation.f210G6S1
#print axioms OR.ImperfectInformation.f210G6S2
#print axioms OR.ImperfectInformation.f210G6S3
#print axioms OR.ImperfectInformation.f210G6S4
#print axioms OR.ImperfectInformation.f210G6Info
#print axioms OR.ImperfectInformation.f210G6Form
#print axioms OR.ImperfectInformation.f210G6L
#print axioms OR.ImperfectInformation.f210G7Hist
#print axioms OR.ImperfectInformation.f210G7Base
#print axioms OR.ImperfectInformation.f210G7S0
#print axioms OR.ImperfectInformation.f210G7S1
#print axioms OR.ImperfectInformation.f210G7S2
#print axioms OR.ImperfectInformation.f210G7S3
#print axioms OR.ImperfectInformation.f210G7Info
#print axioms OR.ImperfectInformation.f210G7Form
#print axioms OR.ImperfectInformation.f210G7Lab
#print axioms OR.ImperfectInformation.f210G7_finite
#print axioms OR.ImperfectInformation.f210G7L
#print axioms OR.ImperfectInformation.f210G8Hist
#print axioms OR.ImperfectInformation.f210G8Base
#print axioms OR.ImperfectInformation.f210G8S0
#print axioms OR.ImperfectInformation.f210G8S1
#print axioms OR.ImperfectInformation.f210G8S2
#print axioms OR.ImperfectInformation.f210G8Info
#print axioms OR.ImperfectInformation.f210G8Form
#print axioms OR.ImperfectInformation.f210G8Lab
#print axioms OR.ImperfectInformation.f210G8_finite
#print axioms OR.ImperfectInformation.f210G8L
#print axioms OR.ImperfectInformation.f210G9Hist
#print axioms OR.ImperfectInformation.f210G9Base
#print axioms OR.ImperfectInformation.f210G9S0
#print axioms OR.ImperfectInformation.f210G9S1
#print axioms OR.ImperfectInformation.f210G9Info
#print axioms OR.ImperfectInformation.f210G9Form
#print axioms OR.ImperfectInformation.f210G9Lab
#print axioms OR.ImperfectInformation.f210G9_finite
#print axioms OR.ImperfectInformation.f210G9L
#print axioms OR.ImperfectInformation.f210_step1
#print axioms OR.ImperfectInformation.f210_step2
#print axioms OR.ImperfectInformation.f210_step3
#print axioms OR.ImperfectInformation.f210_step4a
#print axioms OR.ImperfectInformation.f210_step4b
#print axioms OR.ImperfectInformation.f210_step4c
#print axioms OR.ImperfectInformation.f210_step5
#print axioms OR.ImperfectInformation.f210_step6
#print axioms OR.ImperfectInformation.f210_step7
#print axioms OR.ImperfectInformation.f210_step8
#print axioms OR.ImperfectInformation.claim_11_2_p
#print axioms OR.ImperfectInformation.framing_expectFrom_movesAt
#print axioms OR.ImperfectInformation.framing_expect_out
#print axioms OR.ImperfectInformation.framingStrategyEquiv
#print axioms OR.ImperfectInformation.framingStrategyEquiv_apply
#print axioms OR.ImperfectInformation.fig212TopHist
#print axioms OR.ImperfectInformation.fig212TopPlayer
#print axioms OR.ImperfectInformation.fig212TopBase
#print axioms OR.ImperfectInformation.fig212TopInfo
#print axioms OR.ImperfectInformation.fig212TopForm
#print axioms OR.ImperfectInformation.fig212TopLab
#print axioms OR.ImperfectInformation.fig212Top_finite
#print axioms OR.ImperfectInformation.fig212Top
#print axioms OR.ImperfectInformation.fig212MidHist
#print axioms OR.ImperfectInformation.fig212MidPlayer
#print axioms OR.ImperfectInformation.fig212MidBase
#print axioms OR.ImperfectInformation.fig212MidInfo
#print axioms OR.ImperfectInformation.fig212MidForm
#print axioms OR.ImperfectInformation.fig212MidLab
#print axioms OR.ImperfectInformation.fig212Mid_finite
#print axioms OR.ImperfectInformation.fig212Mid
#print axioms OR.ImperfectInformation.fig212_isSuperfluous
#print axioms OR.ImperfectInformation.fig212TopRoot
#print axioms OR.ImperfectInformation.fig212Top_movesAt_iff
#print axioms OR.ImperfectInformation.fig212Top_hm
#print axioms OR.ImperfectInformation.fig212Top_hu
#print axioms OR.ImperfectInformation.fig212Top_hall
#print axioms OR.ImperfectInformation.fig212TopEquiv
#print axioms OR.ImperfectInformation.fig212TopEquiv_apply
#print axioms OR.ImperfectInformation.fig212MidRoot
#print axioms OR.ImperfectInformation.fig212Mid_movesAt_iff
#print axioms OR.ImperfectInformation.fig212Mid_hm
#print axioms OR.ImperfectInformation.fig212Mid_hu
#print axioms OR.ImperfectInformation.fig212Mid_hall
#print axioms OR.ImperfectInformation.fig212MidEquiv
#print axioms OR.ImperfectInformation.fig212MidEquiv_apply
#print axioms OR.ImperfectInformation.fig212Top_expect
#print axioms OR.ImperfectInformation.fig212Mid_expect
#print axioms OR.ImperfectInformation.fig212Pay
#print axioms OR.ImperfectInformation.fig212U₁
#print axioms OR.ImperfectInformation.fig212U₂
#print axioms OR.ImperfectInformation.fig212Bottom
#print axioms OR.ImperfectInformation.fig212Top_payoff
#print axioms OR.ImperfectInformation.fig212Mid_payoff
#print axioms OR.ImperfectInformation.claim_11_3_a
#print axioms OR.ImperfectInformation.fig212Bottom_pay2
#print axioms OR.ImperfectInformation.fig212Bottom_securityLevel
#print axioms OR.ImperfectInformation.claim_11_3_b
#print axioms OR.ImperfectInformation.fig212CondU₁
#print axioms OR.ImperfectInformation.fig212CondU₂
#print axioms OR.ImperfectInformation.fig212Cond
#print axioms OR.ImperfectInformation.fig212Top_payoff_cond
#print axioms OR.ImperfectInformation.fig212Cond_pay2
#print axioms OR.ImperfectInformation.fig212Cond_securityLevel
#print axioms OR.ImperfectInformation.claim_11_3_c
#print axioms OR.ImperfectInformation.claim_11_3_d
#print axioms OR.ImperfectInformation.reach_eq_zero_of_suffix
#print axioms OR.ImperfectInformation.eq_of_append_singleton_prefix
#print axioms OR.ImperfectInformation.reverse_append_singleton
#print axioms OR.ImperfectInformation.ImperfectGameForm.IsBehavioral
#print axioms OR.ImperfectInformation.ImperfectGameForm.behavAt
#print axioms OR.ImperfectInformation.ImperfectGameForm.behavAt_info
#print axioms OR.ImperfectInformation.ImperfectGameForm.consistentWith_iff
#print axioms OR.ImperfectInformation.ImperfectGameForm.exists_mem_actionsAt
#print axioms OR.ImperfectInformation.ImperfectGameForm.somePure
#print axioms OR.ImperfectInformation.ImperfectGameForm.pureBehav
#print axioms OR.ImperfectInformation.ImperfectGameForm.isBehavioral_pureBehav
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWGStrategy_apply
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWGBeh
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWGBeh_of
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWGBeh_toMWGInfoSet
#print axioms OR.ImperfectInformation.ImperfectGameForm.fromMWGBeh
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWGBeh_fromMWGBeh
#print axioms OR.ImperfectInformation.ImperfectGameForm.isBehavioral_iff_toMWGBeh
#print axioms OR.ImperfectInformation.ImperfectGameForm.isBehavioral_fromMWGBeh
#print axioms OR.ImperfectInformation.ImperfectGameForm.assemble_congr
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWGBeh_pureBehav
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWGProfile
#print axioms OR.ImperfectInformation.ImperfectGameForm.outcomeProb
#print axioms OR.ImperfectInformation.ImperfectGameForm.expectFrom_indicator_eq_zero
#print axioms OR.ImperfectInformation.ImperfectGameForm.reach_mul_expectFrom
#print axioms OR.ImperfectInformation.ImperfectGameForm.outcomeProb_eq_reach
#print axioms OR.ImperfectInformation.ImperfectGameForm.termSet
#print axioms OR.ImperfectInformation.ImperfectGameForm.mem_termSet
#print axioms OR.ImperfectInformation.ImperfectGameForm.sum_termSet_reverse
#print axioms OR.ImperfectInformation.ImperfectGameForm.reverse_mem_terminals
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWGInfoSet_symm_info
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWGInfoSet_infoOf
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWG_player_info_of_movesAt
#print axioms OR.ImperfectInformation.ImperfectGameForm.toMWG_player_info_of_chance
#print axioms OR.ImperfectInformation.ImperfectGameForm.behavOutcome
#print axioms OR.ImperfectInformation.ImperfectGameForm.behavOutcome_nil
#print axioms OR.ImperfectInformation.ImperfectGameForm.behavOutcome_append_movesAt
#print axioms OR.ImperfectInformation.ImperfectGameForm.behavOutcome_append_chance
#print axioms OR.ImperfectInformation.ImperfectGameForm.claim_11_4_d
#print axioms OR.ImperfectInformation.ImperfectGameForm.behavOutcome_pureBehav
#print axioms OR.ImperfectInformation.ImperfectGameForm.behavWeight
#print axioms OR.ImperfectInformation.ImperfectGameForm.behavWeight_nil
#print axioms OR.ImperfectInformation.ImperfectGameForm.behavWeight_append_movesAt
#print axioms OR.ImperfectInformation.ImperfectGameForm.behavWeight_append_of_not
#print axioms OR.ImperfectInformation.ImperfectGameForm.mixedWeight
#print axioms OR.ImperfectInformation.ImperfectGameForm.chanceWeight
#print axioms OR.ImperfectInformation.ImperfectGameForm.mixedOutcome
#print axioms OR.ImperfectInformation.ImperfectGameForm.consistent_iff_consistentWith
#print axioms OR.ImperfectInformation.ImperfectGameForm.claim_11_4_b
#print axioms OR.ImperfectInformation.ImperfectGameForm.definition_212_1_mixed
#print axioms OR.ImperfectInformation.ImperfectGameForm.claim_11_4_c
#print axioms OR.ImperfectInformation.ImperfectGameForm.chanceWeight_append
#print axioms OR.ImperfectInformation.ImperfectGameForm.mixedWeight_pureMixed
#print axioms OR.ImperfectInformation.ImperfectGameForm.mixedWeight_eq_sum
#print axioms OR.ImperfectInformation.ImperfectGameForm.OutcomeEquivalent
#print axioms OR.ImperfectInformation.ImperfectGameForm.mixedAgainst
#print axioms OR.ImperfectInformation.ImperfectGameForm.outcomeEquivalent_iff
#print axioms OR.ImperfectInformation.ImperfectGameForm.MixedOutcomeEquivalent
#print axioms OR.ImperfectInformation.ImperfectGameForm.BehavOutcomeEquivalent
#print axioms OR.ImperfectInformation.ImperfectGameForm.outcomeEquivalent_of_realizationEquivalent
#print axioms OR.ImperfectInformation.ImperfectGameForm.realizationEquivalent_congr
#print axioms OR.ImperfectInformation.ImperfectGameForm.outcomeEquivalent_of_weight
#print axioms OR.ImperfectInformation.ImperfectGameForm.othersWeight
#print axioms OR.ImperfectInformation.ImperfectGameForm.behavOutcome_update_eq
#print axioms OR.ImperfectInformation.ImperfectGameForm.mixedAgainst_eq
#print axioms OR.ImperfectInformation.ImperfectGameForm.OutcomeEquivalent.weight_mul
#print axioms OR.ImperfectInformation.ImperfectGameForm.claim_11_4_g
#print axioms OR.ImperfectInformation.ImperfectGameForm.proposition_214_1_of_recallFor
#print axioms OR.ImperfectInformation.ImperfectGameForm.proposition_214_1
#print axioms OR.ImperfectInformation.ImperfectGameForm.kuhn_theorem
#print axioms OR.ImperfectInformation.ImperfectGameForm.claim_11_4_i
#print axioms OR.ImperfectInformation.ImperfectGameForm.behavOfMixed
#print axioms OR.ImperfectInformation.ImperfectGameForm.claim_11_4_j
#print axioms OR.ImperfectInformation.ImperfectGameForm.claim_11_4_k
#print axioms OR.ImperfectInformation.ImperfectGameForm.mixedPayoff
#print axioms OR.ImperfectInformation.ImperfectGameForm.behavPayoff
#print axioms OR.ImperfectInformation.ImperfectGameForm.mixedPayoff_eq_toNormalForm
#print axioms OR.ImperfectInformation.fig202_1_mem_H
#print axioms OR.ImperfectInformation.fig202_1_hm0
#print axioms OR.ImperfectInformation.fig202_1_hmLA
#print axioms OR.ImperfectInformation.fig202_1_nil_mem
#print axioms OR.ImperfectInformation.fig202_1_nil_not_mem
#print axioms OR.ImperfectInformation.fig202_1_infoSet
#print axioms OR.ImperfectInformation.fig202_1_actionsAt0
#print axioms OR.ImperfectInformation.fig202_1_actionsAt1
#print axioms OR.ImperfectInformation.fig202_1Pure
#print axioms OR.ImperfectInformation.claim_11_4_a
#print axioms OR.ImperfectInformation.fig214_1_h0
#print axioms OR.ImperfectInformation.fig214_1_mem_H
#print axioms OR.ImperfectInformation.fig214_1_terminal_iff
#print axioms OR.ImperfectInformation.fig214_1_termSet
#print axioms OR.ImperfectInformation.fig214_1_actionsAt
#print axioms OR.ImperfectInformation.fig214_1_hm0
#print axioms OR.ImperfectInformation.fig214_1_hm1
#print axioms OR.ImperfectInformation.fig214_1_infoOf
#print axioms OR.ImperfectInformation.fig214_1Beh
#print axioms OR.ImperfectInformation.fig214_1Beh_isBehavioral
#print axioms OR.ImperfectInformation.fig214_1_behavOutcome
#print axioms OR.ImperfectInformation.fig214_1_outcomeProb_ab
#print axioms OR.ImperfectInformation.fig214_1PureA
#print axioms OR.ImperfectInformation.claim_11_4_h
#print axioms OR.ImperfectInformation.fig214_1Pay
#print axioms OR.ImperfectInformation.fig214_1_liftPayoff
#print axioms OR.ImperfectInformation.fig214_1_behavPayoff
#print axioms OR.ImperfectInformation.fig214_1_payoff_weights_printed_false
#print axioms OR.ImperfectInformation.fig214_1_mixedPayoff
#print axioms OR.ImperfectInformation.fig215_mem_H
#print axioms OR.ImperfectInformation.fig215_finite
#print axioms OR.ImperfectInformation.fig215_hm0
#print axioms OR.ImperfectInformation.fig215_hm1
#print axioms OR.ImperfectInformation.fig215_hm2
#print axioms OR.ImperfectInformation.fig215_h0
#print axioms OR.ImperfectInformation.fig215_infoOf
#print axioms OR.ImperfectInformation.fig215_terminal_iff
#print axioms OR.ImperfectInformation.fig215_actionsAt
#print axioms OR.ImperfectInformation.fig215_behavOutcome
#print axioms OR.ImperfectInformation.fig215Const
#print axioms OR.ImperfectInformation.fig215_outcomeProb_const
#print axioms OR.ImperfectInformation.fig215Mixed
#print axioms OR.ImperfectInformation.fig215Mixed_isMixed
#print axioms OR.ImperfectInformation.fig215_mixedAgainst
#print axioms OR.ImperfectInformation.claim_11_4_l
#print axioms OR.ImperfectInformation.fig216Hist
#print axioms OR.ImperfectInformation.fig216Player
#print axioms OR.ImperfectInformation.fig216Base
#print axioms OR.ImperfectInformation.fig216Info
#print axioms OR.ImperfectInformation.fig216Form
#print axioms OR.ImperfectInformation.fig216_mem_H
#print axioms OR.ImperfectInformation.fig216_finite
#print axioms OR.ImperfectInformation.fig216_movesAt_iff
#print axioms OR.ImperfectInformation.fig216_hm0
#print axioms OR.ImperfectInformation.fig216_hmA
#print axioms OR.ImperfectInformation.fig216_hmM
#print axioms OR.ImperfectInformation.fig216_hmR
#print axioms OR.ImperfectInformation.fig216_h0
#print axioms OR.ImperfectInformation.fig216_infoOf
#print axioms OR.ImperfectInformation.fig216_terminal_iff
#print axioms OR.ImperfectInformation.fig216_nil_mem
#print axioms OR.ImperfectInformation.fig216_nil_not_mem
#print axioms OR.ImperfectInformation.fig216_infoSet
#print axioms OR.ImperfectInformation.fig216_actionsAt_iff
#print axioms OR.ImperfectInformation.fig216_behavWeight
#print axioms OR.ImperfectInformation.fig216Pure
#print axioms OR.ImperfectInformation.fig216Pure_apply
#print axioms OR.ImperfectInformation.fig216Beh
#print axioms OR.ImperfectInformation.fig216Beh_isBehavioral
#print axioms OR.ImperfectInformation.fig216Mixed
#print axioms OR.ImperfectInformation.fig216Mixed_isMixed
#print axioms OR.ImperfectInformation.fig216Mixed_weight
#print axioms OR.ImperfectInformation.exercise_216_1
#print axioms OR.ImperfectInformation.fig216P2M
#print axioms OR.ImperfectInformation.fig216ProfM
#print axioms OR.ImperfectInformation.fig216_othersWeight
#print axioms OR.ImperfectInformation.exercise_216_1_unique
#print axioms OR.ImperfectInformation.ImperfectGameForm.IsMixedNE
#print axioms OR.ImperfectInformation.ImperfectGameForm.IsBehavNE
#print axioms OR.ImperfectInformation.ImperfectGameForm.claim_11_5_a
#print axioms OR.ImperfectInformation.ImperfectGameForm.claim_11_5_b
#print axioms OR.ImperfectInformation.ImperfectGameForm.behavOutcome_eq_prod
#print axioms OR.ImperfectInformation.ImperfectGameForm.mixedOutcome_eq_behavOutcome
#print axioms OR.ImperfectInformation.ImperfectGameForm.mixedPayoff_eq_behavPayoff
#print axioms OR.ImperfectInformation.ImperfectGameForm.exists_mixed_weight_eq
#print axioms OR.ImperfectInformation.ImperfectGameForm.exists_behav_weight_eq
#print axioms OR.ImperfectInformation.ImperfectGameForm.weight_update
#print axioms OR.ImperfectInformation.ImperfectGameForm.isMixedNE_iff_isBehavNE_of_weight
#print axioms OR.ImperfectInformation.ImperfectGameForm.claim_11_5_d
#print axioms OR.ImperfectInformation.ImperfectGameForm.exists_isMixedNE
#print axioms OR.ImperfectInformation.ImperfectGameForm.exists_isBehavNE_of_perfectRecall
#print axioms OR.ImperfectInformation.fig214_1_beh_eq
#print axioms OR.ImperfectInformation.fig214_1_behavPayoff_of
#print axioms OR.ImperfectInformation.fig214_1_update
#print axioms OR.ImperfectInformation.claim_11_5_e
#print axioms OR.ImperfectInformation.claim_11_5_f
#print axioms OR.ImperfectInformation.ImperfectGameForm.purePayoff
#print axioms OR.ImperfectInformation.ImperfectGameForm.IsPureNE
#print axioms OR.ImperfectInformation.ImperfectGameForm.outcomeProb_nonneg
#print axioms OR.ImperfectInformation.ImperfectGameForm.sum_outcomeProb
#print axioms OR.ImperfectInformation.ImperfectGameForm.purePayoff_of_outcomeProb_eq_one
#print axioms OR.ImperfectInformation.ImperfectGameForm.Follows
#print axioms OR.ImperfectInformation.ImperfectGameForm.append_singleton_prefix_iff
#print axioms OR.ImperfectInformation.ImperfectGameForm.follows_nil
#print axioms OR.ImperfectInformation.ImperfectGameForm.follows_append
#print axioms OR.ImperfectInformation.ImperfectGameForm.exists_movesAt_of_noChance
#print axioms OR.ImperfectInformation.ImperfectGameForm.behavOutcome_pure_eq
#print axioms OR.ImperfectInformation.ImperfectGameForm.outcomeProb_eq_follows
#print axioms OR.ImperfectInformation.ImperfectGameForm.exists_follows
#print axioms OR.ImperfectInformation.ImperfectGameForm.purePayoff_of_follows
#print axioms OR.ImperfectInformation.ImperfectGameForm.infoSet_spec
#print axioms OR.ImperfectInformation.Refines
#print axioms OR.ImperfectInformation.SplitsInfoSet
#print axioms OR.ImperfectInformation.SplitsInfoSet.refines
#print axioms OR.ImperfectInformation.ImperfectGameForm.noPrefix_of_noAbsentMindedness
#print axioms OR.ImperfectInformation.ImperfectGameForm.refineStrategy
#print axioms OR.ImperfectInformation.ImperfectGameForm.refineStrategy_apply
#print axioms OR.ImperfectInformation.ImperfectGameForm.pathStrategy
#print axioms OR.ImperfectInformation.ImperfectGameForm.pathStrategy_apply
#print axioms OR.ImperfectInformation.ImperfectGameForm.isPureNE_of_refines
#print axioms OR.ImperfectInformation.ImperfectGameForm.exercise_217_2_a
#print axioms OR.ImperfectInformation.ImperfectGameForm.exercise_217_2_a_of_noAbsentMindedness
#print axioms OR.ImperfectInformation.fig214_1_noChance
#print axioms OR.ImperfectInformation.ex217_2aPay
#print axioms OR.ImperfectInformation.fig214_1Split
#print axioms OR.ImperfectInformation.fig214_1Split_hm0
#print axioms OR.ImperfectInformation.fig214_1Split_hm1
#print axioms OR.ImperfectInformation.fig214_1Split_actionsAt
#print axioms OR.ImperfectInformation.fig214_1Split_purePayoff
#print axioms OR.ImperfectInformation.fig214_1_purePayoff
#print axioms OR.ImperfectInformation.exercise_217_2_a_printed_false
#print axioms OR.ImperfectInformation.ex217_2Hist
#print axioms OR.ImperfectInformation.ex217_2Player
#print axioms OR.ImperfectInformation.ex217_2Base
#print axioms OR.ImperfectInformation.ex217_2Info
#print axioms OR.ImperfectInformation.ex217_2Form
#print axioms OR.ImperfectInformation.ex217_2Split
#print axioms OR.ImperfectInformation.ex217_2bPay
#print axioms OR.ImperfectInformation.ex217_2_movesAt_iff
#print axioms OR.ImperfectInformation.ex217_2_mem_H
#print axioms OR.ImperfectInformation.ex217_2_finite
#print axioms OR.ImperfectInformation.ex217_2_chance
#print axioms OR.ImperfectInformation.ex217_2_half
#print axioms OR.ImperfectInformation.ex217_2_h0
#print axioms OR.ImperfectInformation.ex217_2_hm0
#print axioms OR.ImperfectInformation.ex217_2_hm1
#print axioms OR.ImperfectInformation.ex217_2Form_hm0
#print axioms OR.ImperfectInformation.ex217_2Form_hm1
#print axioms OR.ImperfectInformation.ex217_2Split_hm0
#print axioms OR.ImperfectInformation.ex217_2Split_hm1
#print axioms OR.ImperfectInformation.ex217_2_terminal_iff
#print axioms OR.ImperfectInformation.ex217_2_purePayoff
#print axioms OR.ImperfectInformation.exercise_217_2_b
#print axioms OR.ImperfectInformation.fig217Hist
#print axioms OR.ImperfectInformation.fig217Player
#print axioms OR.ImperfectInformation.fig217Base
#print axioms OR.ImperfectInformation.fig217Info
#print axioms OR.ImperfectInformation.fig217Form
#print axioms OR.ImperfectInformation.fig217Pay
#print axioms OR.ImperfectInformation.fig217_mem_H
#print axioms OR.ImperfectInformation.fig217_finite
#print axioms OR.ImperfectInformation.fig217_movesAt_iff
#print axioms OR.ImperfectInformation.fig217_hm0
#print axioms OR.ImperfectInformation.fig217_hmA
#print axioms OR.ImperfectInformation.fig217_hmB
#print axioms OR.ImperfectInformation.fig217_h0
#print axioms OR.ImperfectInformation.fig217_infoOfA
#print axioms OR.ImperfectInformation.fig217_infoOfB
#print axioms OR.ImperfectInformation.fig217_terminal_iff
#print axioms OR.ImperfectInformation.fig217_termSet
#print axioms OR.ImperfectInformation.fig217_actionsAt
#print axioms OR.ImperfectInformation.fig217_liftPayoff
#print axioms OR.ImperfectInformation.fig217_n0
#print axioms OR.ImperfectInformation.fig217_nA
#print axioms OR.ImperfectInformation.fig217_nB
#print axioms OR.ImperfectInformation.fig217_weight0
#print axioms OR.ImperfectInformation.fig217_weight1
#print axioms OR.ImperfectInformation.fig217_chanceWeight
#print axioms OR.ImperfectInformation.fig217_behavOutcome
#print axioms OR.ImperfectInformation.fig217_behavPayoff
#print axioms OR.ImperfectInformation.fig217_beh_one
#print axioms OR.ImperfectInformation.fig217Beh
#print axioms OR.ImperfectInformation.fig217Beh_isBehavioral
#print axioms OR.ImperfectInformation.exercise_217_1_a
#print axioms OR.ImperfectInformation.fig217Pure
#print axioms OR.ImperfectInformation.fig217Mixed
#print axioms OR.ImperfectInformation.fig217Mixed_isMixed
#print axioms OR.ImperfectInformation.exercise_217_1_b
#print axioms OR.ImperfectInformation.cardHist
#print axioms OR.ImperfectInformation.cardPlayer
#print axioms OR.ImperfectInformation.cardDeal
#print axioms OR.ImperfectInformation.cardDeal_ne_zero
#print axioms OR.ImperfectInformation.cardBase
#print axioms OR.ImperfectInformation.cardInfo
#print axioms OR.ImperfectInformation.cardForm
#print axioms OR.ImperfectInformation.cardValue
#print axioms OR.ImperfectInformation.cardPay
#print axioms OR.ImperfectInformation.card_mem_H
#print axioms OR.ImperfectInformation.card_finite
#print axioms OR.ImperfectInformation.card_movesAt_iff
#print axioms OR.ImperfectInformation.card_chance
#print axioms OR.ImperfectInformation.card_h0
#print axioms OR.ImperfectInformation.card_deal
#print axioms OR.ImperfectInformation.card_hmH
#print axioms OR.ImperfectInformation.card_hmL
#print axioms OR.ImperfectInformation.card_hmC0
#print axioms OR.ImperfectInformation.card_hmC1
#print axioms OR.ImperfectInformation.cardIH
#print axioms OR.ImperfectInformation.cardIL
#print axioms OR.ImperfectInformation.cardJ
#print axioms OR.ImperfectInformation.card_infoOfC1
#print axioms OR.ImperfectInformation.card_nil_mem_IH
#print axioms OR.ImperfectInformation.card_nil_not_mem_IL
#print axioms OR.ImperfectInformation.card_infoSet0
#print axioms OR.ImperfectInformation.card_infoSet1
#print axioms OR.ImperfectInformation.card_actionsAt0
#print axioms OR.ImperfectInformation.card_actionsAt1
#print axioms OR.ImperfectInformation.card_terminal_iff
#print axioms OR.ImperfectInformation.card_termSet
#print axioms OR.ImperfectInformation.card_liftPayoff
#print axioms OR.ImperfectInformation.card_behavOutcome
#print axioms OR.ImperfectInformation.cardF
#print axioms OR.ImperfectInformation.card_beh0
#print axioms OR.ImperfectInformation.card_beh1
#print axioms OR.ImperfectInformation.card_behavPayoff
#print axioms OR.ImperfectInformation.cardBeh0
#print axioms OR.ImperfectInformation.cardBeh1
#print axioms OR.ImperfectInformation.cardBeh0_apply
#print axioms OR.ImperfectInformation.cardBeh0_isBehavioral
#print axioms OR.ImperfectInformation.cardBeh1_isBehavioral
#print axioms OR.ImperfectInformation.card_perfectRecall
#print axioms OR.ImperfectInformation.exercise_217_3_a
#print axioms OR.ImperfectInformation.cardNE
#print axioms OR.ImperfectInformation.cardNE_zero
#print axioms OR.ImperfectInformation.cardNE_one
#print axioms OR.ImperfectInformation.exercise_217_3_b
#print axioms OR.ImperfectInformation.card_weight0
#print axioms OR.ImperfectInformation.card_weight1
#print axioms OR.ImperfectInformation.card_pure0_ext
#print axioms OR.ImperfectInformation.card_pure1_ext
#print axioms OR.ImperfectInformation.card_mixedNE_values
#print axioms OR.ImperfectInformation.exercise_217_3_b_mixed
