/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectInformation.Extensions
import ORPerfectInformation.FiniteBridge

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
