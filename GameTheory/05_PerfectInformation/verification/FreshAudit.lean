import ORStrategicGames.NashEquilibrium
import MWGDynamicGames.Zermelo
import MWGDynamicGames.StrictBI
import MWGDynamicGames.DominanceBI
import ORStrategicGames.StrictlyCompetitive
import Mathlib.Topology.Order.Compact
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import MWGSimultaneousMoveGames.Examples8B
import ORRationalizability.WeakDominance
import Mathlib.Data.Nat.Notation
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Extensive games with perfect information (O&R §6.1-6.2, pp. 89-97)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 6, §6.1.1 "Definition", §6.1.2
"Strategies", §6.1.3 "Nash Equilibrium" and the definitions of §6.2 "Subgame Perfect
Equilibrium" (pp. 89-97). This module is the reusable core of the extensive-game projects
(this chapter, bargaining, repeated games, chance moves and imperfect information): it makes no
finiteness assumption anywhere, the player type `N` and the action type `A` are arbitrary, and
infinite histories are first-class.

## Design

* **Histories in book order.** A finite history `(a¹, …, aᴷ)` is the list `[a¹, …, aᴷ]`, and
  `(h, a)` is `h ++ [a]`. An infinite history is a sequence `x : ℕ → A` (`x 0 = a¹`), with
  first `n` terms `seqPrefix x n`. A finite *or* infinite sequence is an `ActionSeq A`
  (`List A ⊕ (ℕ → A)`); `IsSeqPrefix p z` says that the finite sequence `p` is an initial
  segment of `z`. (MWG's finite trees store histories latest-first; the bridge reverses lists.)
* **Game forms** (`ExtensiveGameForm N A`): the set `H : Set (List A)` of FINITE histories,
  containing `[]` and closed under initial segments, and a player function
  `player : List A → N`, whose values off the nonterminal histories are irrelevant. The infinite
  histories are not stored: they are DEFINED as the sequences all of whose finite initial
  segments lie in `H` (`IsInfiniteHistory`), so the book's limit condition (iii) holds by
  construction. `histories` is the book's `H` as a set of finite or infinite sequences, and
  `definition_89_1` proves that the sets so obtained are exactly the sets satisfying the printed
  conditions (i)-(iii).
* **Terminal histories.** `IsTerminal z` (finite with no extension, or infinite) and the type
  `Terminal = {z // IsTerminal z}` of terminal histories (the book's `Z`).
  `actionSet h` is `A(h) = {a | (h, a) ∈ H}`; `IsNonterminal h` means `h ∈ H \ Z`.
* **Games** (`ExtensiveGame N A`): a game form `form` and, for each player, a preference
  relation `pref i` on `form.Terminal`, with OR1's `IsPreference` (preferences are the primitive,
  proposal decision 1). `ExtensiveGame.ofPayoff F u` is the game whose preferences are
  represented by payoffs `u : N → F.Terminal → ℝ`; `IsPayoffRep` is Kreps/MWG `Represents` for
  each player; a game with finitely many terminal histories has a payoff representation (Kreps
  Proposition 1.8).
* **Strategies** (Definition 92.1). `F.Strategy i` is the type of functions assigning to each
  nonterminal history `h` with `player h = i` an action in `A(h)`; a profile is OR1's
  `Profile F.Strategy`. `F.act s h hh` is the action that the mover at `h` takes under `s`.
* **Plays and outcomes** (Definition 93.1). `F.step s h` extends a nonterminal `h` by the action
  `s` prescribes there; `F.playFrom s h n` iterates it `n` times from `h`. `Reaches s h z`
  means that every `playFrom s h n` is an initial segment of `z`. A unique terminal history is
  reached (`exists_reaches`, `reaches_unique`); `F.outcomeFrom s h hh` is it and
  `F.outcome s = F.outcomeFrom s [] _` is the book's `O(s)`. `claim_6_1_j` proves existence
  and uniqueness in the book's printed form (`IsOutcome`).
* **Strategic form and Nash equilibrium** (Definitions 93.1, 94.1): `G.strategicForm` is an OR1
  `StrategicGame N G.form.Strategy`, `G.IsNashEquilibrium s` is Definition 93.1, equal to OR1's
  `IsNashEquilibrium` of the strategic form (`claim_6_1_l`).
* **Subgames** (Definition 97.1). `F.subform h hh` is the game form `⟨N, H|h, P|h⟩` with
  `H|h = {h' | h ++ h' ∈ H}`; `embedSeq h` prepends `h` to finite and infinite sequences and
  `F.embed h hh` maps the terminal histories of the subgame into those of the game;
  `G.subgame h hh` is `Γ(h)`, itself an `ExtensiveGame`. `subform_subform` and
  `subgame_subgame` prove `Γ(h)(h') = Γ(h ++ h')`.
* **Restriction of strategies** (§6.2, p. 97). `F.restrict h hh σ` is `σ|h` and
  `F.restrictProfile h hh s` is `s|h`; `F.extend h hh σ τ` pastes a strategy `τ` of the
  subgame onto `σ` (`restrict_extend`, `extend_restrict`). `outcomeFrom_eq_embed` identifies
  `(h, O_h(s|h))` with the terminal history reached from `h`, and `claim_6_2_a` proves
  `O(s) = (h, O_h(s|h))` whenever `h` is an initial segment of `O(s)`.
* **Subgame perfect equilibrium** (Definition 97.2): `G.IsSubgamePerfect s`, its printed form
  `definition_97_2`, the form without subgames `isSubgamePerfect_iff_outcomeFrom`, the
  equivalence with "Nash equilibrium in every subgame" (`claim_6_2_b`) and
  `IsSubgamePerfect.isNashEquilibrium`.
* **Instance.** `oneMoveGame` (one player chooses `true` or `false`) is finite and choosing
  `true` is a subgame perfect equilibrium (`oneMoveGame_isSubgamePerfect`).

## Departures

* The player function is total on `List A` (values off `H \ Z` are irrelevant). The only game
  this excludes is one with no players and no nonterminal history.
* "Finite horizon" (p. 90: "the longest history is finite") is `HasFiniteHorizon`: a bound on
  the lengths of the histories. The printed phrase presupposes a longest history;
  `claim_6_1_b_horizon_gap` gives a game with no infinite history and no longest history.
-/

namespace OR.PerfectInformation

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function

/-! ### Finite and infinite sequences of actions -/

/-- A finite or infinite sequence of actions in the book's order: `Sum.inl [a¹, …, aᴷ]` or
`Sum.inr x` with `x k = a^{k+1}` (O&R, Definition 89.1, p. 89). -/
abbrev ActionSeq (A : Type*) := List A ⊕ (ℕ → A)

variable {N A : Type*}

/-- The first `n` terms `(x 0, …, x (n - 1))` of an infinite sequence, the book's
`(aᵏ)_{k=1,…,n}`. -/
def seqPrefix (x : ℕ → A) (n : ℕ) : List A := (List.range n).map x

@[simp] theorem length_seqPrefix (x : ℕ → A) (n : ℕ) : (seqPrefix x n).length = n := by
  simp [seqPrefix]

@[simp] theorem seqPrefix_zero (x : ℕ → A) : seqPrefix x 0 = [] := rfl

theorem seqPrefix_succ (x : ℕ → A) (n : ℕ) : seqPrefix x (n + 1) = seqPrefix x n ++ [x n] := by
  simp [seqPrefix, List.range_succ]

theorem getElem_opt_seqPrefix (x : ℕ → A) {m n : ℕ} (h : m < n) :
    (seqPrefix x n)[m]? = some (x m) := by
  simp [seqPrefix, h]

theorem take_seqPrefix (x : ℕ → A) {m n : ℕ} (h : m ≤ n) :
    (seqPrefix x n).take m = seqPrefix x m := by
  rw [seqPrefix, seqPrefix, ← List.map_take, List.take_range, Nat.min_eq_left h]

theorem seqPrefix_prefix (x : ℕ → A) {m n : ℕ} (h : m ≤ n) : seqPrefix x m <+: seqPrefix x n := by
  rw [← take_seqPrefix x h]
  exact List.take_prefix _ _

theorem seqPrefix_injective (x : ℕ → A) : Injective (seqPrefix x) := fun m n h => by
  simpa using congrArg List.length h

/-- The infinite sequence `(h, x)`: the finite sequence `h` followed by `x` (O&R, §6.2, p. 97,
writes `(h, h')`). -/
def prependSeq (h : List A) (x : ℕ → A) : ℕ → A :=
  fun n => if hn : n < h.length then h[n] else x (n - h.length)

theorem seqPrefix_prependSeq (h : List A) (x : ℕ → A) (n : ℕ) :
    seqPrefix (prependSeq h x) (h.length + n) = h ++ seqPrefix x n := by
  induction n with
  | zero =>
    apply List.ext_getElem (by simp)
    intro k hk _
    simp only [length_seqPrefix, Nat.add_zero] at hk
    simp [seqPrefix, prependSeq, hk]
  | succ n ih =>
    rw [← Nat.add_assoc, seqPrefix_succ, ih, seqPrefix_succ, List.append_assoc]
    simp [prependSeq]

theorem prependSeq_append (h h' : List A) (x : ℕ → A) :
    prependSeq h (prependSeq h' x) = prependSeq (h ++ h') x := by
  funext n
  simp only [prependSeq, List.length_append]
  by_cases h1 : n < h.length
  · simp [h1, List.getElem_append_left, Nat.lt_add_right h'.length h1]
  · by_cases h2 : n - h.length < h'.length
    · have h3 : n < h.length + h'.length := by omega
      simp [h1, h2, h3, List.getElem_append_right (Nat.le_of_not_lt h1)]
    · have h3 : ¬n < h.length + h'.length := by omega
      simp [h1, h2, h3, Nat.sub_sub]

/-- `p` is a finite initial segment of the finite or infinite sequence `z`. -/
def IsSeqPrefix (p : List A) : ActionSeq A → Prop :=
  Sum.elim (fun k => p <+: k) (fun x => seqPrefix x p.length = p)

theorem isSeqPrefix_inl {p k : List A} : IsSeqPrefix p (Sum.inl k) ↔ p <+: k := Iff.rfl

theorem isSeqPrefix_inr {p : List A} {x : ℕ → A} :
    IsSeqPrefix p (Sum.inr x) ↔ seqPrefix x p.length = p := Iff.rfl

theorem isSeqPrefix_seqPrefix (x : ℕ → A) (n : ℕ) : IsSeqPrefix (seqPrefix x n) (Sum.inr x) := by
  rw [isSeqPrefix_inr, length_seqPrefix]

/-- An initial segment of an initial segment of `z` is an initial segment of `z`. -/
theorem IsSeqPrefix.of_prefix {p q : List A} {z : ActionSeq A} (hq : q <+: p)
    (hp : IsSeqPrefix p z) : IsSeqPrefix q z := by
  cases z with
  | inl k => exact hq.trans hp
  | inr x =>
    rw [isSeqPrefix_inr] at hp ⊢
    rw [← take_seqPrefix x hq.length_le, hp]
    exact (List.prefix_iff_eq_take.mp hq).symm

/-- Two initial segments of the same length are equal. -/
theorem IsSeqPrefix.eq_of_length {p q : List A} {z : ActionSeq A} (hp : IsSeqPrefix p z)
    (hq : IsSeqPrefix q z) (hl : p.length = q.length) : p = q := by
  cases z with
  | inl k =>
    rw [isSeqPrefix_inl] at hp hq
    rw [List.prefix_iff_eq_take.mp hp, List.prefix_iff_eq_take.mp hq, hl]
  | inr x =>
    rw [isSeqPrefix_inr] at hp hq
    rw [← hp, ← hq, hl]

/-- `(h, z)`: the finite sequence `h` followed by the finite or infinite sequence `z`. -/
def embedSeq (h : List A) : ActionSeq A → ActionSeq A := Sum.map (h ++ ·) (prependSeq h)

theorem embedSeq_append (h h' : List A) (z : ActionSeq A) :
    embedSeq h (embedSeq h' z) = embedSeq (h ++ h') z := by
  cases z with
  | inl k => simp [embedSeq]
  | inr x => simp [embedSeq, prependSeq_append]

theorem embedSeq_nil (z : ActionSeq A) : embedSeq [] z = z := by
  cases z with
  | inl k => rfl
  | inr x =>
    simp only [embedSeq, Sum.map_inr, Sum.inr.injEq]
    funext n
    simp [prependSeq]

theorem isSeqPrefix_embedSeq (h : List A) {p : List A} {z : ActionSeq A} (hp : IsSeqPrefix p z) :
    IsSeqPrefix (h ++ p) (embedSeq h z) := by
  cases z with
  | inl k => exact (List.prefix_append_right_inj h).mpr hp
  | inr x =>
    rw [isSeqPrefix_inr] at hp
    change seqPrefix (prependSeq h x) (h ++ p).length = h ++ p
    rw [List.length_append, seqPrefix_prependSeq, hp]

/-! ### Definition 89.1: extensive game forms and games -/

/-- **Definition 89.1** (O&R, pp. 89-90). An *extensive game form with perfect information*
`⟨N, H, P⟩`: the FINITE histories `H` (a set of lists of actions in book order containing the
empty history and closed under initial segments) and the player function `P`. The infinite
histories are the infinite sequences all of whose finite initial segments are in `H`
(`IsInfiniteHistory`); the value of `player` matters only at nonterminal histories. -/
@[ext]
structure ExtensiveGameForm (N A : Type*) where
  /-- The finite histories, in book order: `(h, a)` is `h ++ [a]`. -/
  H : Set (List A)
  /-- (i) The empty sequence is a history. -/
  nil_mem : [] ∈ H
  /-- (ii) Every initial segment of a history is a history. -/
  mem_of_append_mem : ∀ h h' : List A, h ++ h' ∈ H → h ∈ H
  /-- The player function: `player h` moves after the nonterminal history `h`. -/
  player : List A → N

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A)

theorem mem_of_prefix_mem {p h : List A} (hp : p <+: h) (hh : h ∈ F.H) : p ∈ F.H := by
  obtain ⟨t, rfl⟩ := hp
  exact F.mem_of_append_mem p t hh

/-- An infinite history: every finite initial segment is a history (O&R, Definition 89.1 (iii),
p. 90). -/
def IsInfiniteHistory (x : ℕ → A) : Prop := ∀ n, seqPrefix x n ∈ F.H

/-- `z` is a (finite or infinite) history. -/
def IsHistory : ActionSeq A → Prop := Sum.elim (· ∈ F.H) F.IsInfiniteHistory

/-- The book's set `H` of finite and infinite histories. -/
def histories : Set (ActionSeq A) := {z | F.IsHistory z}

/-- `A(h) = {a : (h, a) ∈ H}`, the actions available after `h` (O&R, p. 90). -/
def actionSet (h : List A) : Set A := {a | h ++ [a] ∈ F.H}

theorem mem_actionSet {h : List A} {a : A} : a ∈ F.actionSet h ↔ h ++ [a] ∈ F.H := Iff.rfl

/-- A nonterminal history: a finite history `h ∈ H \ Z`, i.e. one with an extension
`(h, a) ∈ H`. -/
def IsNonterminal (h : List A) : Prop := h ∈ F.H ∧ ∃ a, h ++ [a] ∈ F.H

theorem isNonterminal_iff {h : List A} : F.IsNonterminal h ↔ ∃ a, h ++ [a] ∈ F.H :=
  ⟨fun hh => hh.2, fun ⟨a, ha⟩ => ⟨F.mem_of_append_mem h [a] ha, a, ha⟩⟩

/-- A finite terminal history: a history with no extension `(h, a) ∈ H`. -/
def IsFiniteTerminal (h : List A) : Prop := h ∈ F.H ∧ ∀ a, h ++ [a] ∉ F.H

/-- A terminal history (O&R, p. 90): an infinite history, or a finite one with no
extension. -/
def IsTerminal : ActionSeq A → Prop := Sum.elim F.IsFiniteTerminal F.IsInfiniteHistory

theorem isTerminal_inl {h : List A} : F.IsTerminal (Sum.inl h) ↔ F.IsFiniteTerminal h :=
  Iff.rfl

theorem isTerminal_inr {x : ℕ → A} : F.IsTerminal (Sum.inr x) ↔ F.IsInfiniteHistory x :=
  Iff.rfl

theorem isHistory_of_isTerminal {z : ActionSeq A} (hz : F.IsTerminal z) : F.IsHistory z := by
  cases z with
  | inl h => exact hz.1
  | inr x => exact hz

/-- The set `Z` of terminal histories, as a type. -/
abbrev Terminal : Type _ := {z : ActionSeq A // F.IsTerminal z}

/-- The game is *finite* if its set of histories is finite (O&R, p. 90). -/
def IsFinite : Prop := F.histories.Finite

/-- The game has a *finite horizon* (O&R, p. 90): the lengths of its histories are bounded. -/
def HasFiniteHorizon : Prop := ∃ L : ℕ, ∀ h ∈ F.H, h.length ≤ L

/-- Every finite initial segment of a history is a finite history. -/
theorem mem_of_isSeqPrefix {p : List A} {z : ActionSeq A} (hz : F.IsHistory z)
    (hp : IsSeqPrefix p z) : p ∈ F.H := by
  cases z with
  | inl k => exact F.mem_of_prefix_mem hp hz
  | inr x =>
    rw [isSeqPrefix_inr] at hp
    rw [← hp]
    exact hz _

/-- The printed conditions (i)-(iii) of Definition 89.1 on a set `S` of finite and infinite
sequences: (i) `∅ ∈ S`; (ii) every initial segment of a member (finite or infinite) is in `S`;
(iii) an infinite sequence whose initial segments of every positive length are in `S` is in
`S`. -/
def IsHistorySet (S : Set (ActionSeq A)) : Prop :=
  Sum.inl [] ∈ S ∧
    (∀ h, Sum.inl h ∈ S → ∀ L < h.length, Sum.inl (h.take L) ∈ S) ∧
    (∀ x, Sum.inr x ∈ S → ∀ L, Sum.inl (seqPrefix x L) ∈ S) ∧
    ∀ x : ℕ → A, (∀ L, 0 < L → Sum.inl (seqPrefix x L) ∈ S) → Sum.inr x ∈ S

/-- The histories of a game form satisfy the printed conditions (i)-(iii). -/
theorem histories_isHistorySet : IsHistorySet F.histories := by
  refine ⟨F.nil_mem, fun h hh L _ => F.mem_of_prefix_mem (List.take_prefix L h) hh,
    fun x hx L => hx L, fun x hx n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact F.nil_mem
  · exact hx n hn

end ExtensiveGameForm

/-- **Definition 89.1** (O&R, pp. 89-90). The sets of finite and infinite histories of extensive
game forms (with any player function `P`) are exactly the sets of sequences satisfying the
printed conditions (i)-(iii). -/
theorem definition_89_1 (S : Set (ActionSeq A)) (P : List A → N) :
    ExtensiveGameForm.IsHistorySet S ↔
      ∃ F : ExtensiveGameForm N A, F.player = P ∧ F.histories = S := by
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨⟨{h | Sum.inl h ∈ S}, h0, fun h h' hm => ?_, P⟩, rfl, ?_⟩
    · rcases eq_or_ne h' [] with rfl | hne
      · simpa using hm
      · have := h1 _ hm h.length (by simp [List.length_pos_iff.mpr hne])
        simpa using this
    · ext z
      cases z with
      | inl h => rfl
      | inr x =>
        exact ⟨fun hx => h3 x fun L _ => hx L, fun hx L => h2 x hx L⟩
  · rintro ⟨F, -, rfl⟩
    exact F.histories_isHistorySet

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A)

/-- **Claim** (O&R, §6.1.1, p. 90). The game is finite iff its set of FINITE histories is
finite (a finite game has no infinite history). -/
theorem isFinite_iff : F.IsFinite ↔ F.H.Finite := by
  constructor
  · intro hF
    have hF' : F.histories.Finite := hF
    exact Set.Finite.preimage (f := Sum.inl) Sum.inl_injective.injOn hF'
  · intro hH
    refine (hH.image Sum.inl).subset fun z hz => ?_
    cases z with
    | inl h => exact ⟨h, hz, rfl⟩
    | inr x =>
      exact absurd hH (Set.infinite_of_injective_forall_mem (seqPrefix_injective x) hz)

/-- **Claim** (O&R, §6.1.1, p. 90). A finite game has a finite horizon. -/
theorem hasFiniteHorizon_of_isFinite (hF : F.IsFinite) : F.HasFiniteHorizon := by
  obtain ⟨L, hL⟩ := (((F.isFinite_iff).mp hF).image List.length).bddAbove
  exact ⟨L, fun h hh => hL ⟨h, hh, rfl⟩⟩

/-- **Claim** (O&R, §6.1.1, p. 90). A game with a finite horizon has no infinite history. -/
theorem not_isInfiniteHistory_of_hasFiniteHorizon (hF : F.HasFiniteHorizon) (x : ℕ → A) :
    ¬F.IsInfiniteHistory x := by
  obtain ⟨L, hL⟩ := hF
  intro hx
  have := hL _ (hx (L + 1))
  simp at this

/-- **Claim** (O&R, §6.1.1, p. 90). The notions introduced after Definition 89.1: a finite game
(finite set of histories, equivalently of finite histories) has a finite horizon, a game with a
finite horizon has no infinite history, and `a ∈ A(h)` iff `(h, a) ∈ H`. -/
theorem claim_6_1_b :
    (F.IsFinite ↔ F.H.Finite) ∧ (F.IsFinite → F.HasFiniteHorizon) ∧
      (F.HasFiniteHorizon → ∀ x, ¬F.IsInfiniteHistory x) ∧
      ∀ h a, a ∈ F.actionSet h ↔ h ++ [a] ∈ F.H :=
  ⟨F.isFinite_iff, F.hasFiniteHorizon_of_isFinite, F.not_isInfiniteHistory_of_hasFiniteHorizon,
    fun _ _ => Iff.rfl⟩

/-- **Claim** (O&R, §6.1.1, p. 90). After a nonterminal history `h` player `P(h)` chooses from
`A(h)`: a finite history is nonterminal iff `A(h)` is nonempty, and terminal iff `A(h)` is
empty; the members of `A(∅)` are the histories of length one. -/
theorem claim_6_1_c {h : List A} (hh : h ∈ F.H) :
    (F.IsNonterminal h ↔ (F.actionSet h).Nonempty) ∧
      (F.IsFiniteTerminal h ↔ F.actionSet h = ∅) ∧ ∀ a, a ∈ F.actionSet [] ↔ [a] ∈ F.H := by
  refine ⟨⟨fun h' => h'.2, fun h' => ⟨hh, h'⟩⟩, ⟨fun h' => ?_, fun h' => ⟨hh, fun a ha => ?_⟩⟩,
    fun _ => Iff.rfl⟩
  · exact Set.eq_empty_iff_forall_notMem.mpr h'.2
  · have : a ∈ F.actionSet h := ha
    rw [h'] at this
    exact this

/-- **Claim** (O&R, §6.1.1, p. 90). No action is taken after an infinite history: every
infinite history is terminal (built into `IsTerminal`). -/
theorem claim_6_1_d (x : ℕ → A) : F.IsHistory (Sum.inr x) → F.IsTerminal (Sum.inr x) :=
  fun hx => hx

end ExtensiveGameForm

/-- The game form behind `claim_6_1_b_horizon_gap`: one player chooses `n ∈ ℕ` and then the game
continues for at most `n` further moves (`h ∈ H` iff `length h ≤ head h + 1`). -/
def horizonGapForm : ExtensiveGameForm Unit ℕ where
  H := {h | h.length ≤ h.headI + 1}
  nil_mem := by simp
  mem_of_append_mem h h' hm := by
    cases h with
    | nil => simp
    | cons a t =>
      have hm' : (a :: t ++ h').length ≤ (a :: t ++ h').headI + 1 := hm
      change (a :: t).length ≤ (a :: t).headI + 1
      simp only [List.cons_append, List.length_cons, List.length_append, List.headI_cons] at hm' ⊢
      omega
  player _ := ()

/-- **Claim** (O&R, §6.1.1, p. 90), correction. "The game has a finite horizon if the longest
history is finite" presupposes a longest history: in `horizonGapForm` every history is finite
(there is no infinite history) but there is no longest one, so the game has neither a finite
nor an infinite horizon in the book's sense. -/
theorem claim_6_1_b_horizon_gap :
    (∀ x, ¬horizonGapForm.IsInfiniteHistory x) ∧ ¬horizonGapForm.HasFiniteHorizon := by
  refine ⟨fun x hx => ?_, fun ⟨L, hL⟩ => ?_⟩
  · have h1 : seqPrefix x (x 0 + 2) ∈ horizonGapForm.H := hx _
    have h2 : (seqPrefix x (x 0 + 2)).headI = x 0 := by
      simp [seqPrefix, List.range_succ_eq_map]
    change (seqPrefix x (x 0 + 2)).length ≤ (seqPrefix x (x 0 + 2)).headI + 1 at h1
    rw [h2, length_seqPrefix] at h1
    omega
  · have h1 : L :: List.replicate L 0 ∈ horizonGapForm.H := by
      change (L :: List.replicate L 0).length ≤ (L :: List.replicate L 0).headI + 1
      simp
    have := hL _ h1
    simp at this

/-- **Definition 89.1** (O&R, p. 90). An *extensive game with perfect information*
`⟨N, H, P, (≿ᵢ)⟩`: a game form `⟨N, H, P⟩` and for each player `i` a preference relation `≿ᵢ`
on the set `Z` of terminal histories. -/
structure ExtensiveGame (N A : Type*) where
  /-- The game form `⟨N, H, P⟩`. -/
  form : ExtensiveGameForm N A
  /-- Player `i`'s preference `≿ᵢ` on terminal histories; `pref i z z'` reads `z ≿ᵢ z'`. -/
  pref : N → form.Terminal → form.Terminal → Prop
  /-- Each `≿ᵢ` is a preference relation. -/
  isPreference : ∀ i, IsPreference (pref i)

namespace ExtensiveGame

/-- The game in which the preferences over terminal histories are given by payoff functions
`u i` (O&R, p. 90): `z ≿ᵢ z'` iff `uᵢ(z) ≥ uᵢ(z')`. -/
def ofPayoff (F : ExtensiveGameForm N A) (u : N → F.Terminal → ℝ) : ExtensiveGame N A where
  form := F
  pref i := UtilityPref (u i)
  isPreference i := (claim_1_4_b (u i)).1

/-- The payoff functions `u` represent the preferences of `G`. -/
def IsPayoffRep (G : ExtensiveGame N A) (u : N → G.form.Terminal → ℝ) : Prop :=
  ∀ i, Represents (u i) (G.pref i)

theorem ofPayoff_isPayoffRep (F : ExtensiveGameForm N A) (u : N → F.Terminal → ℝ) :
    (ofPayoff F u).IsPayoffRep u :=
  fun _ _ _ => Iff.rfl

/-- A game with finitely many terminal histories has a payoff representation (Kreps
Proposition 1.8). -/
theorem exists_isPayoffRep (G : ExtensiveGame N A) [Finite G.form.Terminal] :
    ∃ u, G.IsPayoffRep u :=
  ⟨fun i => FiniteUtility (G.pref i),
    fun i => proposition_1_8 (isPreference_iff_rational.mp (G.isPreference i))⟩

end ExtensiveGame

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A)

/-- A finite game has finitely many terminal histories. -/
theorem finite_terminal (hF : F.IsFinite) : Finite F.Terminal := by
  have hsub : {z | F.IsTerminal z} ⊆ F.histories := fun z hz => F.isHistory_of_isTerminal hz
  exact (hF.subset hsub).to_subtype

end ExtensiveGameForm

/-- **Claim** (O&R, §6.1.1, p. 90). Preferences may be given by payoff functions representing
them: the payoffs of `ofPayoff F u` represent its preferences, and in a finite game every
preference profile has a payoff representation. -/
theorem claim_6_1_e (F : ExtensiveGameForm N A) (u : N → F.Terminal → ℝ) :
    (ExtensiveGame.ofPayoff F u).IsPayoffRep u ∧
      ∀ G : ExtensiveGame N A, G.form.IsFinite → ∃ v, G.IsPayoffRep v := by
  refine ⟨ExtensiveGame.ofPayoff_isPayoffRep F u, fun G hG => ?_⟩
  have := G.form.finite_terminal hG
  exact G.exists_isPayoffRep

/-! ### Definition 92.1: strategies; Definition 93.1: outcomes -/

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A)

/-- **Definition 92.1** (O&R, p. 92). A *strategy* of player `i`: a function assigning an
action in `A(h)` to each nonterminal history `h` with `P(h) = i`. It depends only on the game
form. -/
abbrev Strategy (i : N) : Type _ :=
  (h : {h : List A // F.IsNonterminal h ∧ F.player h = i}) → {a : A // a ∈ F.actionSet h.1}

/-- **Definition 92.1** (O&R, p. 92). A strategy prescribes an action in `A(h)` at every
nonterminal history `h` of its player. -/
theorem definition_92_1 {i : N} (σ : F.Strategy i) {h : List A} (hh : F.IsNonterminal h)
    (hp : F.player h = i) : (σ ⟨h, hh, hp⟩).1 ∈ F.actionSet h :=
  (σ ⟨h, hh, hp⟩).2

/-- Two arguments with the same history give the same action. -/
theorem strategy_congr {i : N} (σ : F.Strategy i) {g g' : {h : List A // F.IsNonterminal h ∧
    F.player h = i}} (e : g.1 = g'.1) : (σ g).1 = (σ g').1 := by
  have : g = g' := Subtype.ext e
  subst this
  rfl

/-- The action taken after the nonterminal history `h` under the profile `s`: the one
prescribed by the strategy of the mover `P(h)`. -/
def act (s : Profile F.Strategy) (h : List A) (hh : F.IsNonterminal h) : A :=
  (s (F.player h) ⟨h, hh, rfl⟩).1

theorem act_mem (s : Profile F.Strategy) (h : List A) (hh : F.IsNonterminal h) :
    h ++ [F.act s h hh] ∈ F.H :=
  (s (F.player h) ⟨h, hh, rfl⟩).2

open Classical in
/-- One step of play under `s`: a nonterminal history `h` becomes `(h, a)` with `a` the action
prescribed by `s`; any other list is left unchanged. -/
noncomputable def step (s : Profile F.Strategy) (h : List A) : List A :=
  if hh : F.IsNonterminal h then h ++ [F.act s h hh] else h

theorem step_of_isNonterminal (s : Profile F.Strategy) {h : List A} (hh : F.IsNonterminal h) :
    F.step s h = h ++ [F.act s h hh] := by
  simp [step, hh]

theorem step_of_not_isNonterminal (s : Profile F.Strategy) {h : List A}
    (hh : ¬F.IsNonterminal h) : F.step s h = h := by
  simp [step, hh]

theorem prefix_step (s : Profile F.Strategy) (h : List A) : h <+: F.step s h := by
  by_cases hh : F.IsNonterminal h
  · rw [F.step_of_isNonterminal s hh]
    exact List.prefix_append _ _
  · rw [F.step_of_not_isNonterminal s hh]

theorem step_mem (s : Profile F.Strategy) {h : List A} (hh : h ∈ F.H) : F.step s h ∈ F.H := by
  by_cases hn : F.IsNonterminal h
  · rw [F.step_of_isNonterminal s hn]
    exact F.act_mem s h hn
  · rwa [F.step_of_not_isNonterminal s hn]

/-- The history after `n` steps of play under `s`, starting from `h`. -/
noncomputable def playFrom (s : Profile F.Strategy) (h : List A) (n : ℕ) : List A :=
  (F.step s)^[n] h

@[simp] theorem playFrom_zero (s : Profile F.Strategy) (h : List A) : F.playFrom s h 0 = h :=
  rfl

theorem playFrom_succ (s : Profile F.Strategy) (h : List A) (n : ℕ) :
    F.playFrom s h (n + 1) = F.step s (F.playFrom s h n) :=
  Function.iterate_succ_apply' _ _ _

theorem playFrom_add (s : Profile F.Strategy) (h : List A) (m n : ℕ) :
    F.playFrom s (F.playFrom s h m) n = F.playFrom s h (n + m) :=
  (Function.iterate_add_apply _ _ _ _).symm

theorem playFrom_mem (s : Profile F.Strategy) {h : List A} (hh : h ∈ F.H) (n : ℕ) :
    F.playFrom s h n ∈ F.H := by
  induction n with
  | zero => exact hh
  | succ n ih =>
    rw [playFrom_succ]
    exact F.step_mem s ih

theorem playFrom_prefix (s : Profile F.Strategy) (h : List A) {m n : ℕ} (hmn : m ≤ n) :
    F.playFrom s h m <+: F.playFrom s h n := by
  induction n, hmn using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih =>
    rw [playFrom_succ]
    exact ih.trans (F.prefix_step s _)

/-- Once play reaches a history that is not nonterminal, it stays there. -/
theorem playFrom_stable (s : Profile F.Strategy) (h : List A) {m n : ℕ}
    (hn : ¬F.IsNonterminal (F.playFrom s h n)) (hmn : n ≤ m) :
    F.playFrom s h m = F.playFrom s h n := by
  induction m, hmn using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    rw [playFrom_succ, ih, F.step_of_not_isNonterminal s hn]

theorem length_playFrom (s : Profile F.Strategy) (h : List A) {n : ℕ}
    (hall : ∀ k < n, F.IsNonterminal (F.playFrom s h k)) :
    (F.playFrom s h n).length = h.length + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [playFrom_succ, F.step_of_isNonterminal s (hall n (Nat.lt_succ_self n)), List.length_append,
      ih fun k hk => hall k (Nat.lt_succ_of_lt hk)]
    simp [Nat.add_assoc]

/-- `z` is reached by `s` from `h`: every history `playFrom s h n` along the play is an initial
segment of `z`. -/
def Reaches (s : Profile F.Strategy) (h : List A) (z : ActionSeq A) : Prop :=
  ∀ n, IsSeqPrefix (F.playFrom s h n) z

/-- If play stops at a history, the only terminal history reached is that history. -/
theorem eq_inl_of_reaches (s : Profile F.Strategy) {h : List A} {z : ActionSeq A} {n : ℕ}
    (hz : F.IsTerminal z) (hr : F.Reaches s h z) (hn : ¬F.IsNonterminal (F.playFrom s h n)) :
    z = Sum.inl (F.playFrom s h n) := by
  have hg : IsSeqPrefix (F.playFrom s h n) z := hr n
  have gH : F.playFrom s h n ∈ F.H := F.mem_of_isSeqPrefix (F.isHistory_of_isTerminal hz) hg
  have hno : ∀ a, F.playFrom s h n ++ [a] ∉ F.H := fun a ha => hn ⟨gH, a, ha⟩
  cases z with
  | inl k =>
    rw [isTerminal_inl] at hz
    obtain ⟨t, rfl⟩ := hg
    cases t with
    | nil => simp
    | cons b t =>
      exact absurd (F.mem_of_append_mem _ t (by simpa using hz.1)) (hno b)
  | inr x =>
    rw [isSeqPrefix_inr] at hg
    rw [isTerminal_inr] at hz
    have := hz ((F.playFrom s h n).length + 1)
    rw [seqPrefix_succ, hg] at this
    exact absurd this (hno _)

/-- If play never stops, the terminal history reached is infinite and its initial segments are
the histories along the play. -/
theorem exists_eq_inr_of_reaches (s : Profile F.Strategy) {h : List A} {z : ActionSeq A}
    (hr : F.Reaches s h z) (hall : ∀ n, F.IsNonterminal (F.playFrom s h n)) :
    ∃ x, z = Sum.inr x ∧ ∀ n, seqPrefix x (h.length + n) = F.playFrom s h n := by
  have hlen : ∀ n, (F.playFrom s h n).length = h.length + n :=
    fun n => F.length_playFrom s h fun k _ => hall k
  cases z with
  | inl k =>
    have h1 : F.playFrom s h (k.length + 1) <+: k := hr _
    have := h1.length_le
    rw [hlen] at this
    omega
  | inr x =>
    refine ⟨x, rfl, fun n => ?_⟩
    have h1 : seqPrefix x (F.playFrom s h n).length = F.playFrom s h n := hr n
    rwa [hlen] at h1

/-- At most one terminal history is reached by `s` from `h`. -/
theorem reaches_unique (s : Profile F.Strategy) {h : List A} {z z' : ActionSeq A}
    (hz : F.IsTerminal z) (hz' : F.IsTerminal z') (hr : F.Reaches s h z)
    (hr' : F.Reaches s h z') : z = z' := by
  by_cases hstop : ∃ n, ¬F.IsNonterminal (F.playFrom s h n)
  · obtain ⟨n, hn⟩ := hstop
    rw [F.eq_inl_of_reaches s hz hr hn, F.eq_inl_of_reaches s hz' hr' hn]
  · have hall : ∀ n, F.IsNonterminal (F.playFrom s h n) :=
      fun n => not_not.mp fun hn => hstop ⟨n, hn⟩
    obtain ⟨x, rfl, hx⟩ := F.exists_eq_inr_of_reaches s hr hall
    obtain ⟨x', rfl, hx'⟩ := F.exists_eq_inr_of_reaches s hr' hall
    congr 1
    funext m
    have e1 := getElem_opt_seqPrefix x (Nat.lt_add_left h.length (Nat.lt_succ_self m))
    have e2 := getElem_opt_seqPrefix x' (Nat.lt_add_left h.length (Nat.lt_succ_self m))
    rw [hx] at e1
    rw [hx'] at e2
    exact Option.some_injective _ (e1.symm.trans e2)

/-- Some terminal history is reached by `s` from any history `h`: the history at which play
stops, or the infinite sequence of actions along the play. -/
theorem exists_reaches (s : Profile F.Strategy) {h : List A} (hh : h ∈ F.H) :
    ∃ z : F.Terminal, F.Reaches s h z.1 := by
  by_cases hstop : ∃ n, ¬F.IsNonterminal (F.playFrom s h n)
  · obtain ⟨n, hn⟩ := hstop
    have gH := F.playFrom_mem s hh n
    refine ⟨⟨Sum.inl (F.playFrom s h n), gH, fun a ha => hn ⟨gH, a, ha⟩⟩, fun m => ?_⟩
    change F.playFrom s h m <+: F.playFrom s h n
    rcases le_total m n with hmn | hnm
    · exact F.playFrom_prefix s h hmn
    · rw [F.playFrom_stable s h hn hnm]
  · have hall : ∀ n, F.IsNonterminal (F.playFrom s h n) :=
      fun n => not_not.mp fun hn => hstop ⟨n, hn⟩
    let x : ℕ → A := fun m =>
      if hm : m < h.length then h[m] else F.act s (F.playFrom s h (m - h.length)) (hall _)
    have hx : ∀ n, seqPrefix x (h.length + n) = F.playFrom s h n := by
      intro n
      induction n with
      | zero =>
        apply List.ext_getElem (by simp)
        intro k hk _
        simp only [length_seqPrefix, Nat.add_zero] at hk
        simp [x, seqPrefix, hk]
      | succ n ih =>
        rw [← Nat.add_assoc, seqPrefix_succ, ih, F.playFrom_succ,
          F.step_of_isNonterminal s (hall n)]
        simp [x]
    have hlen : ∀ n, (F.playFrom s h n).length = h.length + n :=
      fun n => F.length_playFrom s h fun k _ => hall k
    refine ⟨⟨Sum.inr x, fun m => ?_⟩, fun n => ?_⟩
    · exact F.mem_of_prefix_mem (seqPrefix_prefix x (Nat.le_add_left m h.length))
        (by rw [hx]; exact F.playFrom_mem s hh m)
    · change seqPrefix x (F.playFrom s h n).length = F.playFrom s h n
      rw [hlen, hx]

/-- The terminal history reached by `s` from the history `h`. -/
noncomputable def outcomeFrom (s : Profile F.Strategy) (h : List A) (hh : h ∈ F.H) :
    F.Terminal :=
  Classical.choose (F.exists_reaches s hh)

theorem reaches_outcomeFrom (s : Profile F.Strategy) (h : List A) (hh : h ∈ F.H) :
    F.Reaches s h (F.outcomeFrom s h hh).1 :=
  Classical.choose_spec (F.exists_reaches s hh)

theorem outcomeFrom_eq_iff (s : Profile F.Strategy) {h : List A} (hh : h ∈ F.H)
    {z : F.Terminal} : F.outcomeFrom s h hh = z ↔ F.Reaches s h z.1 := by
  constructor
  · rintro rfl
    exact F.reaches_outcomeFrom s h hh
  · intro hz
    exact Subtype.ext (F.reaches_unique s (F.outcomeFrom s h hh).2 z.2
      (F.reaches_outcomeFrom s h hh) hz)

theorem outcomeFrom_congr (s : Profile F.Strategy) {h h' : List A} (e : h = h') (hh : h ∈ F.H)
    (hh' : h' ∈ F.H) : F.outcomeFrom s h hh = F.outcomeFrom s h' hh' := by
  subst e
  rfl

/-- Moving along the play does not change the terminal history reached. -/
theorem outcomeFrom_playFrom (s : Profile F.Strategy) {h : List A} (hh : h ∈ F.H) (n : ℕ) :
    F.outcomeFrom s (F.playFrom s h n) (F.playFrom_mem s hh n) = F.outcomeFrom s h hh := by
  rw [outcomeFrom_eq_iff]
  intro m
  rw [playFrom_add]
  exact F.reaches_outcomeFrom s h hh (m + n)

/-- Two profiles with the same play from `h` reach the same terminal history. -/
theorem outcomeFrom_eq_of_playFrom_eq {s t : Profile F.Strategy} {h : List A} (hh : h ∈ F.H)
    (hst : ∀ n, F.playFrom s h n = F.playFrom t h n) :
    F.outcomeFrom s h hh = F.outcomeFrom t h hh := by
  rw [outcomeFrom_eq_iff]
  intro n
  rw [hst n]
  exact F.reaches_outcomeFrom t h hh n

/-- **Definition 93.1** (O&R, p. 93). The *outcome* `O(s)` of the profile `s`: the terminal
history that results when every player follows his strategy, starting from `∅`. -/
noncomputable def outcome (s : Profile F.Strategy) : F.Terminal :=
  F.outcomeFrom s [] F.nil_mem

/-- The condition of Definition 93.1 as printed: the (finite or infinite) sequence
`(a¹, …, aᴷ)` satisfies `s_{P(a¹,…,aᵏ)}(a¹, …, aᵏ) = a^{k+1}` for `0 ≤ k < K` (each initial
segment is nonterminal and the next action is the one prescribed). -/
def IsOutcome (s : Profile F.Strategy) : ActionSeq A → Prop :=
  Sum.elim
    (fun k => ∀ j (hj : j < k.length),
      ∃ hn : F.IsNonterminal (k.take j), F.act s (k.take j) hn = k[j])
    (fun x => ∀ j, ∃ hn : F.IsNonterminal (seqPrefix x j), F.act s (seqPrefix x j) hn = x j)

/-- If `playFrom s h (j + 1) = (q, a)` and `playFrom s h j = q` with `(q, a)` a history, then
`q` is nonterminal and `s` prescribes `a` there. -/
theorem exists_act_eq (s : Profile F.Strategy) {h q : List A} {a : A} {j : ℕ}
    (hq : F.playFrom s h j = q) (hp : F.playFrom s h (j + 1) = q ++ [a]) (hmem : q ++ [a] ∈ F.H) :
    ∃ hn : F.IsNonterminal q, F.act s q hn = a := by
  have hn : F.IsNonterminal q := ⟨F.mem_of_append_mem q [a] hmem, a, hmem⟩
  rw [playFrom_succ, hq, F.step_of_isNonterminal s hn] at hp
  exact ⟨hn, by simpa using hp⟩

/-- The initial segments of a terminal history reached from `∅` are the histories along the
play. -/
theorem playFrom_nil_eq_of_isSeqPrefix (s : Profile F.Strategy) {z : ActionSeq A}
    (hz : F.IsTerminal z) (hr : F.Reaches s [] z) :
    ∀ p : List A, IsSeqPrefix p z → F.playFrom s [] p.length = p := by
  have key : ∀ n (p : List A), p.length = n → IsSeqPrefix p z → F.playFrom s [] n = p := by
    intro n
    induction n with
    | zero =>
      intro p hp _
      rw [List.length_eq_zero_iff.mp hp]
      rfl
    | succ n ih =>
      intro p hp hpz
      have hn : n < p.length := by omega
      have htake : p.take (n + 1) = p := List.take_of_length_le (by omega)
      have hsplit : p.take n ++ [p[n]] = p := (List.take_append_getElem hn).trans htake
      have hq : F.playFrom s [] n = p.take n :=
        ih _ (by simp [List.length_take]; omega) (hpz.of_prefix (List.take_prefix n p))
      have hpH : p ∈ F.H := F.mem_of_isSeqPrefix (F.isHistory_of_isTerminal hz) hpz
      have hnt : F.IsNonterminal (p.take n) :=
        ⟨F.mem_of_append_mem _ [p[n]] (hsplit ▸ hpH), p[n], hsplit ▸ hpH⟩
      have hstep : F.playFrom s [] (n + 1) = p.take n ++ [F.act s (p.take n) hnt] := by
        rw [playFrom_succ, hq, F.step_of_isNonterminal s hnt]
      refine (hr (n + 1)).eq_of_length hpz ?_
      rw [hstep]
      simp [List.length_take]
      omega
  exact fun p hp => key _ p rfl hp

/-- The printed condition of Definition 93.1 characterises the terminal histories reached from
`∅`. -/
theorem isOutcome_iff_reaches (s : Profile F.Strategy) {z : ActionSeq A} (hz : F.IsTerminal z) :
    F.IsOutcome s z ↔ F.Reaches s [] z := by
  constructor
  · intro ho
    cases z with
    | inl k =>
      rw [isTerminal_inl] at hz
      have hk : ∀ j ≤ k.length, F.playFrom s [] j = k.take j := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ j ih =>
          intro hj
          obtain ⟨hn, ha⟩ := ho j (by omega)
          rw [playFrom_succ, ih (by omega), F.step_of_isNonterminal s hn, ha, List.take_add_one,
            List.getElem?_eq_getElem (by omega)]
          rfl
      intro n
      change F.playFrom s [] n <+: k
      rcases le_total n k.length with hn | hn
      · rw [hk n hn]
        exact List.take_prefix _ _
      · have hkk : F.playFrom s [] k.length = k := by rw [hk _ le_rfl, List.take_length]
        have hst : ¬F.IsNonterminal (F.playFrom s [] k.length) := by
          rw [hkk]
          exact fun hnt => hz.2 _ hnt.2.choose_spec
        rw [F.playFrom_stable s [] hst hn, hkk]
    | inr x =>
      have hx : ∀ j, F.playFrom s [] j = seqPrefix x j := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih =>
          obtain ⟨hn, ha⟩ := ho j
          rw [playFrom_succ, ih, F.step_of_isNonterminal s hn, ha, seqPrefix_succ]
      intro n
      rw [hx]
      exact isSeqPrefix_seqPrefix x n
  · intro hr
    have hp := F.playFrom_nil_eq_of_isSeqPrefix s hz hr
    have hzH := F.isHistory_of_isTerminal hz
    cases z with
    | inl k =>
      intro j hj
      have hsplit : k.take j ++ [k[j]] = k.take (j + 1) := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj]
        rfl
      have h1 := hp _ (List.take_prefix j k)
      have h2 := hp _ (List.take_prefix (j + 1) k)
      rw [List.length_take, Nat.min_eq_left hj.le] at h1
      rw [List.length_take, Nat.min_eq_left hj] at h2
      exact F.exists_act_eq s h1 (h2.trans hsplit.symm)
        (hsplit ▸ F.mem_of_isSeqPrefix hzH (List.take_prefix (j + 1) k))
    | inr x =>
      intro j
      have h1 := hp _ (isSeqPrefix_seqPrefix x j)
      have h2 := hp _ (isSeqPrefix_seqPrefix x (j + 1))
      rw [length_seqPrefix] at h1 h2
      rw [seqPrefix_succ] at h2
      exact F.exists_act_eq s h1 h2 (seqPrefix_succ x j ▸ hzH (j + 1))

/-- **Claim** (O&R, §6.1.2, p. 93). The outcome `O(s)` exists and is unique: exactly one
terminal history (possibly infinite) satisfies the printed condition of Definition 93.1. -/
theorem claim_6_1_j (s : Profile F.Strategy) : ∃! z : F.Terminal, F.IsOutcome s z.1 := by
  refine ⟨F.outcome s, (F.isOutcome_iff_reaches s (F.outcome s).2).mpr
    (F.reaches_outcomeFrom s [] F.nil_mem), fun z hz => ?_⟩
  exact ((F.outcomeFrom_eq_iff s F.nil_mem).mpr ((F.isOutcome_iff_reaches s z.2).mp hz)).symm

/-- **Definition 93.1** (O&R, p. 93). `O(s)` is the terminal history satisfying the printed
condition. -/
theorem definition_93_1_outcome (s : Profile F.Strategy) (z : F.Terminal) :
    F.IsOutcome s z.1 ↔ z = F.outcome s := by
  constructor
  · intro hz
    exact (F.claim_6_1_j s).unique hz ((F.isOutcome_iff_reaches s (F.outcome s).2).mpr
      (F.reaches_outcomeFrom s [] F.nil_mem))
  · rintro rfl
    exact (F.isOutcome_iff_reaches s (F.outcome s).2).mpr (F.reaches_outcomeFrom s [] F.nil_mem)

end ExtensiveGameForm

/-! ### Definitions 93.1 and 94.1: Nash equilibrium and the strategic form -/

namespace ExtensiveGame

variable (G : ExtensiveGame N A)

/-- **Definition 94.1** (O&R, p. 94). The *strategic form* of `G`: the strategic game (OR1)
with strategy sets `Sᵢ` and `s ≿'ᵢ s'` iff `O(s) ≿ᵢ O(s')`. -/
def strategicForm : StrategicGame N G.form.Strategy where
  pref i s s' := G.pref i (G.form.outcome s) (G.form.outcome s')
  isPreference i := (claim_2_1_b G.form.outcome (G.isPreference i)).1

/-- **Definition 94.1** (O&R, p. 94), as printed. -/
theorem definition_94_1 (i : N) (s s' : Profile G.form.Strategy) :
    G.strategicForm.pref i s s' ↔ G.pref i (G.form.outcome s) (G.form.outcome s') :=
  Iff.rfl

/-- A payoff representation of `G` gives one of its strategic form: `uᵢ(O(s))`. -/
theorem IsPayoffRep.strategicForm {G : ExtensiveGame N A} {u : N → G.form.Terminal → ℝ}
    (hu : G.IsPayoffRep u) : G.strategicForm.IsPayoffRep fun i s => u i (G.form.outcome s) :=
  fun i _ _ => hu i _ _

/-- **Definition 93.1** (O&R, p. 93). A *Nash equilibrium* of `G`: a profile `s*` such that
for every player `i`, `O(s*) ≿ᵢ O(t)` for every profile `t` that differs from `s*` at most in
player `i`'s strategy (see `definition_93_1` for the printed form). -/
def IsNashEquilibrium (s : Profile G.form.Strategy) : Prop :=
  ∀ i (t : Profile G.form.Strategy), others t i = others s i →
    G.pref i (G.form.outcome s) (G.form.outcome t)

/-- **Claim** (O&R, §6.1.3, p. 93). The Nash equilibria of `G` are the Nash equilibria (OR1,
Definition 14.1) of its strategic form. -/
theorem claim_6_1_l (s : Profile G.form.Strategy) :
    G.IsNashEquilibrium s ↔ G.strategicForm.IsNashEquilibrium s :=
  Iff.rfl

/-- **Definition 93.1** (O&R, p. 93), as printed: `O(s*₋ᵢ, s*ᵢ) ≿ᵢ O(s*₋ᵢ, sᵢ)` for every
player `i` and every strategy `sᵢ` of `i`. -/
theorem definition_93_1 [DecidableEq N] (s : Profile G.form.Strategy) :
    G.IsNashEquilibrium s ↔
      ∀ i (si : G.form.Strategy i), G.pref i (G.form.outcome s) (G.form.outcome (update s i si)) :=
  (G.claim_6_1_l s).trans (G.strategicForm.isNashEquilibrium_iff_update s)

end ExtensiveGame

/-! ### Definition 97.1: subgames -/

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A)

/-- **Definition 97.1** (O&R, p. 97). The game form `⟨N, H|h, P|h⟩` of the subgame following the
history `h`: `H|h = {h' | (h, h') ∈ H}` and `P|h(h') = P(h, h')`. -/
def subform (h : List A) (hh : h ∈ F.H) : ExtensiveGameForm N A where
  H := {k | h ++ k ∈ F.H}
  nil_mem := by simpa using hh
  mem_of_append_mem k k' hk := F.mem_of_append_mem (h ++ k) k' (by simpa using hk)
  player k := F.player (h ++ k)

variable {F}

theorem mem_subform {h : List A} {hh : h ∈ F.H} {k : List A} :
    k ∈ (F.subform h hh).H ↔ h ++ k ∈ F.H := Iff.rfl

theorem player_subform {h : List A} {hh : h ∈ F.H} (k : List A) :
    (F.subform h hh).player k = F.player (h ++ k) := rfl

theorem isNonterminal_subform {h : List A} {hh : h ∈ F.H} {k : List A} :
    (F.subform h hh).IsNonterminal k ↔ F.IsNonterminal (h ++ k) := by
  simp only [IsNonterminal, mem_subform, List.append_assoc]

theorem isTerminal_subform {h : List A} {hh : h ∈ F.H} {z : ActionSeq A} :
    (F.subform h hh).IsTerminal z ↔ F.IsTerminal (embedSeq h z) := by
  cases z with
  | inl k =>
    simp only [embedSeq, Sum.map_inl, isTerminal_inl, IsFiniteTerminal, mem_subform,
      List.append_assoc]
  | inr x =>
    simp only [embedSeq, Sum.map_inr, isTerminal_inr, IsInfiniteHistory, mem_subform]
    constructor
    · intro hx m
      exact F.mem_of_prefix_mem (seqPrefix_prefix _ (Nat.le_add_left m h.length))
        (by rw [seqPrefix_prependSeq]; exact hx m)
    · intro hx n
      rw [← seqPrefix_prependSeq]
      exact hx _

/-- The subgame following `[]` has the same form as the game. -/
theorem subform_nil : F.subform [] F.nil_mem = F := by
  ext <;> simp [subform]

/-- **Definition 97.1** (O&R, p. 97). `Γ(h)(h') = Γ(h, h')`: the subgame of a subgame is a
subgame. -/
theorem subform_subform {h h' : List A} (hh : h ∈ F.H) (hh' : h' ∈ (F.subform h hh).H) :
    (F.subform h hh).subform h' hh' = F.subform (h ++ h') hh' := by
  ext k
  · simp [subform, List.append_assoc]
  · simp [subform, List.append_assoc]

variable (F)

/-- The terminal history `(h, z)` of the game determined by the terminal history `z` of the
subgame `Γ(h)`. -/
def embed (h : List A) (hh : h ∈ F.H) (z : (F.subform h hh).Terminal) : F.Terminal :=
  ⟨embedSeq h z.1, isTerminal_subform.mp z.2⟩

/-- `σᵢ|h`, the strategy induced by `σ` in the subgame `Γ(h)`: `σ|h(h') = σ(h, h')`
(O&R, §6.2, p. 97). -/
def restrict (h : List A) (hh : h ∈ F.H) {i : N} (σ : F.Strategy i) :
    (F.subform h hh).Strategy i :=
  fun g => ⟨(σ ⟨h ++ g.1, isNonterminal_subform.mp g.2.1, g.2.2⟩).1, by
    have h1 : h ++ g.1 ++ [(σ ⟨h ++ g.1, isNonterminal_subform.mp g.2.1, g.2.2⟩).1] ∈ F.H :=
      (σ ⟨h ++ g.1, isNonterminal_subform.mp g.2.1, g.2.2⟩).2
    rw [List.append_assoc] at h1
    exact h1⟩

/-- `s|h`, the profile induced by `s` in `Γ(h)`. -/
def restrictProfile (h : List A) (hh : h ∈ F.H) (s : Profile F.Strategy) :
    Profile (F.subform h hh).Strategy :=
  fun j => F.restrict h hh (s j)

open Classical in
/-- The strategy that follows the strategy `τ` of the subgame `Γ(h)` after histories extending
`h`, and `σ` elsewhere. -/
noncomputable def extend (h : List A) (hh : h ∈ F.H) {i : N} (σ : F.Strategy i)
    (τ : (F.subform h hh).Strategy i) : F.Strategy i :=
  fun k => if hk : h <+: k.1 then
      let g : {g : List A // (F.subform h hh).IsNonterminal g ∧ (F.subform h hh).player g = i} :=
        ⟨k.1.drop h.length, isNonterminal_subform.mpr
          (by rw [List.prefix_iff_eq_append.mp hk]; exact k.2.1), by
          rw [player_subform, List.prefix_iff_eq_append.mp hk]; exact k.2.2⟩
      ⟨(τ g).1, by
        have h2 : h ++ (k.1.drop h.length ++ [(τ g).1]) ∈ F.H := (τ g).2
        rw [← List.append_assoc, List.prefix_iff_eq_append.mp hk] at h2
        exact h2⟩
    else σ k

theorem restrict_extend (h : List A) (hh : h ∈ F.H) {i : N} (σ : F.Strategy i)
    (τ : (F.subform h hh).Strategy i) : F.restrict h hh (F.extend h hh σ τ) = τ := by
  funext g
  apply Subtype.ext
  simp only [restrict, extend, List.prefix_append, ↓reduceDIte]
  exact (F.subform h hh).strategy_congr τ (by simp)

theorem extend_restrict (h : List A) (hh : h ∈ F.H) {i : N} (σ : F.Strategy i) :
    F.extend h hh σ (F.restrict h hh σ) = σ := by
  funext k
  apply Subtype.ext
  by_cases hk : h <+: k.1
  · simp only [extend, hk, ↓reduceDIte, restrict]
    exact F.strategy_congr σ (List.prefix_iff_eq_append.mp hk)
  · simp only [extend, hk, ↓reduceDIte]

/-- The action of `s|h` at `h'` is the action of `s` at `(h, h')`. -/
theorem act_restrictProfile (h : List A) (hh : h ∈ F.H) (s : Profile F.Strategy) (g : List A)
    (hg : (F.subform h hh).IsNonterminal g) :
    (F.subform h hh).act (F.restrictProfile h hh s) g hg =
      F.act s (h ++ g) (isNonterminal_subform.mp hg) :=
  rfl

theorem step_append (h : List A) (hh : h ∈ F.H) (s : Profile F.Strategy) (g : List A) :
    F.step s (h ++ g) = h ++ (F.subform h hh).step (F.restrictProfile h hh s) g := by
  by_cases hg : (F.subform h hh).IsNonterminal g
  · rw [F.step_of_isNonterminal s (isNonterminal_subform.mp hg),
      (F.subform h hh).step_of_isNonterminal _ hg, List.append_assoc]
    rfl
  · rw [F.step_of_not_isNonterminal s (mt isNonterminal_subform.mpr hg),
      (F.subform h hh).step_of_not_isNonterminal _ hg]

/-- Play from `(h, g)` under `s` is `h` followed by play from `g` under `s|h` in `Γ(h)`. -/
theorem playFrom_append (h : List A) (hh : h ∈ F.H) (s : Profile F.Strategy) (g : List A)
    (n : ℕ) :
    F.playFrom s (h ++ g) n = h ++ (F.subform h hh).playFrom (F.restrictProfile h hh s) g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [playFrom_succ, ih, F.step_append h hh, playFrom_succ]

/-- The terminal history reached from `h` under `s` is `(h, O_h(s|h))`. -/
theorem outcomeFrom_eq_embed (s : Profile F.Strategy) (h : List A) (hh : h ∈ F.H) :
    F.outcomeFrom s h hh =
      F.embed h hh ((F.subform h hh).outcome (F.restrictProfile h hh s)) := by
  rw [outcomeFrom_eq_iff]
  intro n
  have e := F.playFrom_append h hh s [] n
  rw [List.append_nil] at e
  rw [e]
  exact isSeqPrefix_embedSeq h ((F.subform h hh).reaches_outcomeFrom _ [] _ n)

/-- **Claim** (O&R, §6.2, p. 97). Notation for subgames: `sᵢ|h(h') = sᵢ(h, h')`, and
`O(s) = (h, O_h(s|h))` whenever the history `h` is an initial segment of `O(s)`. -/
theorem claim_6_2_a (s : Profile F.Strategy) (h : List A) (hh : h ∈ F.H) :
    (∀ (i : N) (g : {g : List A // (F.subform h hh).IsNonterminal g ∧
        (F.subform h hh).player g = i}),
      (F.restrict h hh (s i) g).1 = (s i ⟨h ++ g.1, isNonterminal_subform.mp g.2.1, g.2.2⟩).1) ∧
    (IsSeqPrefix h (F.outcome s).1 →
      F.outcome s = F.embed h hh ((F.subform h hh).outcome (F.restrictProfile h hh s))) := by
  refine ⟨fun _ _ => rfl, fun hp => ?_⟩
  have e := F.playFrom_nil_eq_of_isSeqPrefix s (F.outcome s).2
    (F.reaches_outcomeFrom s [] F.nil_mem) h hp
  rw [← F.outcomeFrom_eq_embed, ← F.outcomeFrom_congr s e (F.playFrom_mem s F.nil_mem _) hh,
    F.outcomeFrom_playFrom s F.nil_mem]
  rfl

end ExtensiveGameForm

namespace ExtensiveGame

variable (G : ExtensiveGame N A)

/-- **Definition 97.1** (O&R, p. 97). The *subgame* `Γ(h) = ⟨N, H|h, P|h, (≿ᵢ|h)⟩` following
the history `h`, itself an extensive game: `h' ≿ᵢ|h h''` iff `(h, h') ≿ᵢ (h, h'')`. -/
def subgame (h : List A) (hh : h ∈ G.form.H) : ExtensiveGame N A where
  form := G.form.subform h hh
  pref i z z' := G.pref i (G.form.embed h hh z) (G.form.embed h hh z')
  isPreference i := (claim_2_1_b (G.form.embed h hh) (G.isPreference i)).1

/-- **Definition 97.1** (O&R, p. 97), componentwise: `H|h = {h' | (h, h') ∈ H}`,
`P|h(h') = P(h, h')`, the terminal histories of `Γ(h)` are the `h'` with `(h, h')` terminal,
and `h' ≿ᵢ|h h''` iff `(h, h') ≿ᵢ (h, h'')`. -/
theorem definition_97_1 (h : List A) (hh : h ∈ G.form.H) :
    (G.subgame h hh).form.H = {h' | h ++ h' ∈ G.form.H} ∧
      (∀ h', (G.subgame h hh).form.player h' = G.form.player (h ++ h')) ∧
      (∀ z, (G.subgame h hh).form.IsTerminal z ↔ G.form.IsTerminal (embedSeq h z)) ∧
      ∀ i z z', (G.subgame h hh).pref i z z' ↔
        G.pref i (G.form.embed h hh z) (G.form.embed h hh z') :=
  ⟨rfl, fun _ => rfl, fun _ => ExtensiveGameForm.isTerminal_subform (hh := hh),
    fun _ _ _ => Iff.rfl⟩

/-- **Definition 97.1** (O&R, p. 97). `Γ(h)(h') = Γ(h, h')`: the forms coincide and, terminal
histories being identified, so do the preferences. -/
theorem subgame_subgame (h h' : List A) (hh : h ∈ G.form.H)
    (hh' : h' ∈ (G.subgame h hh).form.H) :
    ((G.subgame h hh).subgame h' hh').form = (G.subgame (h ++ h') hh').form ∧
      ∀ i (z z' : ((G.subgame h hh).subgame h' hh').form.Terminal)
        (hz : (G.subgame (h ++ h') hh').form.IsTerminal z.1)
        (hz' : (G.subgame (h ++ h') hh').form.IsTerminal z'.1),
        ((G.subgame h hh).subgame h' hh').pref i z z' ↔
          (G.subgame (h ++ h') hh').pref i ⟨z.1, hz⟩ ⟨z'.1, hz'⟩ := by
  refine ⟨G.form.subform_subform hh hh', fun i z z' hz hz' => ?_⟩
  have e : ∀ (w : ((G.subgame h hh).subgame h' hh').form.Terminal)
      (hw : (G.subgame (h ++ h') hh').form.IsTerminal w.1),
      G.form.embed h hh ((G.form.subform h hh).embed h' hh' w) =
        G.form.embed (h ++ h') hh' ⟨w.1, hw⟩ :=
    fun w _ => Subtype.ext (embedSeq_append h h' w.1)
  change G.pref i (G.form.embed h hh ((G.form.subform h hh).embed h' hh' z))
      (G.form.embed h hh ((G.form.subform h hh).embed h' hh' z')) ↔
    G.pref i (G.form.embed (h ++ h') hh' ⟨z.1, hz⟩) (G.form.embed (h ++ h') hh' ⟨z'.1, hz'⟩)
  rw [e z hz, e z' hz']

/-! ### Definition 97.2: subgame perfect equilibrium -/

/-- **Definition 97.2** (O&R, p. 97). A *subgame perfect equilibrium*: a profile `s*` such that
for every player `i` and every nonterminal history `h` with `P(h) = i`,
`O_h(s*₋ᵢ|h, s*ᵢ|h) ≿ᵢ|h O_h(s*₋ᵢ|h, sᵢ)` for every strategy `sᵢ` of `i` in `Γ(h)` (stated
with profiles `t` of `Γ(h)` that differ from `s*|h` at most in `i`'s strategy; see
`definition_97_2`). -/
def IsSubgamePerfect (s : Profile G.form.Strategy) : Prop :=
  ∀ (i : N) (h : List A) (hh : G.form.IsNonterminal h), G.form.player h = i →
    ∀ t : Profile (G.form.subform h hh.1).Strategy,
      others t i = others (G.form.restrictProfile h hh.1 s) i →
        (G.subgame h hh.1).pref i
          ((G.form.subform h hh.1).outcome (G.form.restrictProfile h hh.1 s))
          ((G.form.subform h hh.1).outcome t)

/-- **Definition 97.2** (O&R, p. 97), as printed, with `(s*₋ᵢ|h, sᵢ)` written as
`update (s*|h) i sᵢ`. -/
theorem definition_97_2 [DecidableEq N] (s : Profile G.form.Strategy) :
    G.IsSubgamePerfect s ↔
      ∀ (i : N) (h : List A) (hh : G.form.IsNonterminal h), G.form.player h = i →
        ∀ si : (G.form.subform h hh.1).Strategy i,
          (G.subgame h hh.1).pref i
            ((G.form.subform h hh.1).outcome (G.form.restrictProfile h hh.1 s))
            ((G.form.subform h hh.1).outcome
              (update (G.form.restrictProfile h hh.1 s) i si)) := by
  constructor
  · intro hs i h hh hp si
    exact hs i h hh hp _ (others_update _ i si)
  · intro hs i h hh hp t ht
    have := hs i h hh hp (t i)
    rwa [← eq_update_of_others_eq ht] at this

/-- Subgame perfection without subgames: at every nonterminal history `h`, the mover `P(h)`
prefers the terminal history reached from `h` under `s*` to the one reached under any profile
that differs from `s*` at most in his strategy. -/
theorem isSubgamePerfect_iff_outcomeFrom (s : Profile G.form.Strategy) :
    G.IsSubgamePerfect s ↔
      ∀ (h : List A) (hh : G.form.IsNonterminal h) (t : Profile G.form.Strategy),
        others t (G.form.player h) = others s (G.form.player h) →
          G.pref (G.form.player h) (G.form.outcomeFrom s h hh.1)
            (G.form.outcomeFrom t h hh.1) := by
  constructor
  · intro hs h hh t ht
    have hrt : others (G.form.restrictProfile h hh.1 t) (G.form.player h) =
        others (G.form.restrictProfile h hh.1 s) (G.form.player h) := by
      funext j
      have htj : t j = s j := congrFun ht j
      simp only [others_apply, ExtensiveGameForm.restrictProfile, htj]
    have := hs _ h hh rfl _ hrt
    rw [G.form.outcomeFrom_eq_embed s, G.form.outcomeFrom_eq_embed t]
    exact this
  · intro hs i h hh hp t ht
    subst hp
    let t' : Profile G.form.Strategy := fun j => G.form.extend h hh.1 (s j) (t j)
    have ht' : others t' (G.form.player h) = others s (G.form.player h) := by
      funext j
      have htj : t j = G.form.restrict h hh.1 (s j) := congrFun ht j
      simp only [others_apply, t', htj, ExtensiveGameForm.extend_restrict]
    have hr : G.form.restrictProfile h hh.1 t' = t :=
      funext fun j => G.form.restrict_extend h hh.1 (s j) (t j)
    have := hs h hh t' ht'
    rw [G.form.outcomeFrom_eq_embed s, G.form.outcomeFrom_eq_embed t', hr] at this
    exact this

/-- In a subgame perfect equilibrium no player gains from a deviation in the play starting at
any history `h`: the first history at which the deviation changes the play is one of the
deviator's, where Definition 97.2 applies. -/
theorem pref_outcomeFrom_of_isSubgamePerfect {s : Profile G.form.Strategy}
    (hs : G.IsSubgamePerfect s) {h : List A} (hh : h ∈ G.form.H) {i : N}
    {t : Profile G.form.Strategy} (ht : others t i = others s i) :
    G.pref i (G.form.outcomeFrom s h hh) (G.form.outcomeFrom t h hh) := by
  rw [isSubgamePerfect_iff_outcomeFrom] at hs
  by_cases hsame : ∀ n, G.form.playFrom s h n = G.form.playFrom t h n
  · rw [G.form.outcomeFrom_eq_of_playFrom_eq hh hsame]
    exact (G.isPreference i).refl _
  · classical
    have hex : ∃ n, G.form.playFrom s h n ≠ G.form.playFrom t h n := not_forall.mp hsame
    have hn : G.form.playFrom s h (Nat.find hex) ≠ G.form.playFrom t h (Nat.find hex) :=
      Nat.find_spec hex
    obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h0 => hn (by rw [h0]; rfl)
    have hgm : G.form.playFrom s h m = G.form.playFrom t h m :=
      not_not.mp (Nat.find_min hex (by omega))
    rw [hm, G.form.playFrom_succ, G.form.playFrom_succ, ← hgm] at hn
    have hgn : G.form.IsNonterminal (G.form.playFrom s h m) := by
      by_contra hc
      apply hn
      rw [G.form.step_of_not_isNonterminal s hc, G.form.step_of_not_isNonterminal t hc]
    have hpi : G.form.player (G.form.playFrom s h m) = i := by
      by_contra hc
      apply hn
      have htj : t (G.form.player (G.form.playFrom s h m)) =
          s (G.form.player (G.form.playFrom s h m)) := congrFun ht ⟨_, hc⟩
      rw [G.form.step_of_isNonterminal s hgn, G.form.step_of_isNonterminal t hgn]
      simp only [ExtensiveGameForm.act, htj]
    have hgmem := G.form.playFrom_mem s hh m
    have e1 := G.form.outcomeFrom_playFrom s hh m
    have e2 : G.form.outcomeFrom t (G.form.playFrom s h m) hgmem = G.form.outcomeFrom t h hh := by
      rw [G.form.outcomeFrom_congr t hgm hgmem (G.form.playFrom_mem t hh m)]
      exact G.form.outcomeFrom_playFrom t hh m
    rw [← e1, ← e2]
    subst hpi
    exact hs _ hgn t ht

/-- **Claim** (O&R, §6.2, p. 97). Equivalently, `s*` is a subgame perfect equilibrium iff for
every history `h` the profile `s*|h` is a Nash equilibrium of the subgame `Γ(h)`. -/
theorem claim_6_2_b (s : Profile G.form.Strategy) :
    G.IsSubgamePerfect s ↔
      ∀ (h : List A) (hh : h ∈ G.form.H),
        (G.subgame h hh).IsNashEquilibrium (G.form.restrictProfile h hh s) := by
  constructor
  · intro hs h hh i t ht
    let t' : Profile G.form.Strategy := fun j => G.form.extend h hh (s j) (t j)
    have ht' : others t' i = others s i := by
      funext j
      have htj : t j = G.form.restrict h hh (s j) := congrFun ht j
      simp only [others_apply, t', htj, ExtensiveGameForm.extend_restrict]
    have hr : G.form.restrictProfile h hh t' = t :=
      funext fun j => G.form.restrict_extend h hh (s j) (t j)
    have := G.pref_outcomeFrom_of_isSubgamePerfect hs hh ht'
    rw [G.form.outcomeFrom_eq_embed s, G.form.outcomeFrom_eq_embed t', hr] at this
    exact this
  · intro hne i h hh hp t ht
    subst hp
    exact hne h hh.1 _ t ht

/-- A subgame perfect equilibrium is a Nash equilibrium. -/
theorem IsSubgamePerfect.isNashEquilibrium {s : Profile G.form.Strategy}
    (hs : G.IsSubgamePerfect s) : G.IsNashEquilibrium s :=
  fun _ _ ht => G.pref_outcomeFrom_of_isSubgamePerfect hs G.form.nil_mem ht

end ExtensiveGame

/-! ### A concrete instance -/

/-- A one-move game form: one player chooses `true` or `false` (`H` = lists of length at most
one). -/
def oneMoveForm : ExtensiveGameForm Unit Bool where
  H := {h | h.length ≤ 1}
  nil_mem := by simp
  mem_of_append_mem h h' hm := by
    have hm' : (h ++ h').length ≤ 1 := hm
    change h.length ≤ 1
    simp only [List.length_append] at hm'
    omega
  player _ := ()

theorem oneMoveForm_isNonterminal {h : List Bool} :
    oneMoveForm.IsNonterminal h ↔ h = [] := by
  rw [ExtensiveGameForm.isNonterminal_iff]
  constructor
  · rintro ⟨a, ha⟩
    have ha' : (h ++ [a]).length ≤ 1 := ha
    simp only [List.length_append, List.length_singleton] at ha'
    exact List.length_eq_zero_iff.mp (by omega)
  · rintro rfl
    have h1 : ([] ++ [true] : List Bool).length ≤ 1 := by simp
    exact ⟨true, h1⟩

/-- The one-move game in which the player prefers `true` (payoff 1) to `false` (payoff 0). -/
abbrev oneMoveGame : ExtensiveGame Unit Bool where
  form := oneMoveForm
  pref _ := UtilityPref fun z => Sum.elim (fun k => if k = [true] then (1 : ℝ) else 0)
    (fun _ => 0) z.1
  isPreference _ := (claim_1_4_b _).1

/-- The strategy profile choosing `true`. -/
def oneMoveChooseTrue : Profile oneMoveForm.Strategy :=
  fun _ g => ⟨true, by
    have hg : g.1 = [] := oneMoveForm_isNonterminal.mp g.2.1
    have h1 : ([] ++ [true] : List Bool).length ≤ 1 := by simp
    rw [hg]
    exact h1⟩

/-- The one-move game is finite, and choosing `true` is a subgame perfect equilibrium, hence a
Nash equilibrium (a concrete instance of `IsFinite`, `HasFiniteHorizon`,
`IsSubgamePerfect` and `IsNashEquilibrium`). -/
theorem oneMoveGame_isSubgamePerfect :
    oneMoveForm.IsFinite ∧ oneMoveForm.HasFiniteHorizon ∧
      oneMoveGame.IsSubgamePerfect oneMoveChooseTrue ∧
      oneMoveGame.IsNashEquilibrium oneMoveChooseTrue := by
  have hfin : oneMoveForm.IsFinite :=
    oneMoveForm.isFinite_iff.mpr (List.finite_length_le Bool 1)
  have hspe : oneMoveGame.IsSubgamePerfect oneMoveChooseTrue := by
    refine (oneMoveGame.isSubgamePerfect_iff_outcomeFrom oneMoveChooseTrue).mpr ?_
    intro h hh t _
    have h0 : h = [] := oneMoveForm_isNonterminal.mp hh
    subst h0
    replace hh : oneMoveForm.IsNonterminal [] := hh
    change Profile oneMoveForm.Strategy at t
    have hz : oneMoveForm.IsTerminal (Sum.inl [true]) :=
      ⟨by change [true].length ≤ 1; simp, fun a ha => by
        have ha' : ([true] ++ [a]).length ≤ 1 := ha
        simp at ha'⟩
    have hout : oneMoveForm.outcomeFrom oneMoveChooseTrue [] hh.1 = ⟨Sum.inl [true], hz⟩ := by
      rw [ExtensiveGameForm.outcomeFrom_eq_iff]
      have h1 : oneMoveForm.playFrom oneMoveChooseTrue [] 1 = [true] := by
        rw [ExtensiveGameForm.playFrom_succ, ExtensiveGameForm.playFrom_zero,
          oneMoveForm.step_of_isNonterminal _ hh]
        rfl
      have hst : ¬oneMoveForm.IsNonterminal (oneMoveForm.playFrom oneMoveChooseTrue [] 1) := by
        rw [h1, oneMoveForm_isNonterminal]
        simp
      intro n
      change oneMoveForm.playFrom oneMoveChooseTrue [] n <+: [true]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact List.nil_prefix
      · rw [oneMoveForm.playFrom_stable _ [] hst hn, h1]
    change Sum.elim (fun k => if k = [true] then (1 : ℝ) else 0) (fun _ => 0)
        (oneMoveForm.outcomeFrom t [] hh.1).1 ≤
      Sum.elim (fun k => if k = [true] then (1 : ℝ) else 0) (fun _ => 0)
        (oneMoveForm.outcomeFrom oneMoveChooseTrue [] hh.1).1
    rw [hout]
    rcases (oneMoveForm.outcomeFrom t [] hh.1).1 with k | x
    · simp only [Sum.elim_inl]
      split_ifs <;> norm_num
    · simp
  exact ⟨hfin, oneMoveForm.hasFiniteHorizon_of_isFinite hfin, hspe,
    hspe.isNashEquilibrium⟩

end OR.PerfectInformation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Strategic forms, reduced strategies and the examples of §6.1 (O&R, pp. 91-97)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 6, §6.1 "Extensive Games with
Perfect Information": Example 91.1 (Figure 91.1), the strategies of Figures 91.1 and 93.1, the
reduced strategies and the outcome-equivalence claims of §6.1.3, Definition 95.1 (equivalent
strategies, reduced strategic form), Figure 96.1, Example 95.2 (Figure 96.2), Example 96.1 and
Exercise 94.2.

## Contents

* **Tools for concrete games.** `ExtensiveGameForm.ofList` builds a game form from an explicit
  list of histories (membership `∃ y ∈ L, h = y`, decidable with decidable equality of actions);
  `ofChoice` builds a strategy from a choice function; `outcome_eq_of_playFrom` and
  `outcome_eq_of_isOutcome` compute outcomes; `exists_first_divergence` locates the first
  history at which two plays differ.
* **Reduced strategies** (§6.1.3, p. 94). `IsConsistent σ h` (every action of `i` in `h` is
  the one `σ` prescribes), `IsReducedStrategy` (the book's conditions (i), (ii), with partial
  functions `List A → Option A`), `ReducedStrategy`, the reduction `reduce σ`. The outcome of a
  profile depends only on its reduced strategies (`outcome_eq_of_reduce_eq`); `claim_6_1_m`,
  `claim_6_1_n` and, with the reduced-strategy game `ExtensiveGame.reducedStrategyGame`, the
  Nash-equilibrium correspondence `claim_6_1_o`.
* **Definition 95.1** for any OR1 strategic game: `IsEquivalentStrategy` (an equivalence
  relation), `IsRepresentativeSet`, `reducedForm` (`definition_95_1` for extensive games),
  `exists_isRepresentativeSet`, `IsIsomorphic`; `claim_6_1_r` (independence of the choice of
  representatives up to isomorphism, finitely many players) and
  `claim_6_1_r_infinite_players` (it fails for strategic games with infinitely many players).
* **Figure 91.1** (`fig91_1Form`, `fig91_1Game`, players `0, 1` for the book's 1, 2, proposal
  `Sum.inl j` = `(2 - j, j)`, `Sum.inr true` = `y`): `example_91_1`, `claim_6_1_f` (the
  printed preference relations determine the preferences and the figure's payoffs represent
  them), `claim_6_1_h` (3 and 8 strategies), `example_96_1` (the nine Nash equilibria),
  `example_96_1_divisions`, `claim_6_1_u`.
* **Figure 93.1** (`fig93_1Form`, `fig93_1Game r hr` for arbitrary preferences `r` over the
  outcomes `a, b, c, d`): `claim_6_1_i` (four strategies), `figure_96_1` (the strategic form),
  `claim_6_1_p` (three reduced strategies), `claim_6_1_q`, `claim_6_1_s` (the reduced strategic
  form of Figure 96.1 and its variant when `a ∼ b`), `claim_6_1_s_instances`.
* **Figure 96.2** (`fig96_2Form`, `fig96_2Game`): `example_95_2` (exactly two Nash equilibria)
  and `claim_6_1_t`.
* **Exercise 94.2**: `exercise_94_2_1` (only if, any extensive game), `exercise_94_2_2` (if,
  via the three-terminal game `ex94_2Form`), `exercise_94_2` (the equivalence).

## Departures

* "`G` is the strategic form of an extensive game" (Exercise 94.2) is read up to renaming of
  the actions (`IsIsomorphic`), as the book itself allows on p. 95.
* `claim_6_1_r` assumes finitely many players; `claim_6_1_r_infinite_players` shows that the
  statement fails for strategic games with infinitely many players.
* `claim_6_1_q`: the book's "`a = b`" is read as "every player is indifferent between `a` and
  `b`"; `claim_6_1_s` states the genericity the reduced form of Figure 96.1 presupposes.
-/

namespace OR.PerfectInformation

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function

variable {N A : Type*}

/-! ### Tools for concrete games -/

namespace ExtensiveGameForm

/-- The game form whose finite histories are the members of an explicit list `L` closed under
initial segments (all the games of §6.1 are of this kind). -/
abbrev ofList (L : List (List A)) (hnil : ∃ y ∈ L, [] = y)
    (hL : ∀ x ∈ L, ∀ p ∈ x.inits, ∃ y ∈ L, p = y) (P : List A → N) :
    ExtensiveGameForm N A where
  H := {h | ∃ y ∈ L, h = y}
  nil_mem := hnil
  mem_of_append_mem h h' hm := by
    obtain ⟨y, hy, e⟩ := hm
    rw [← e] at hy
    exact hL _ hy h ((List.mem_inits _ _).mpr (List.prefix_append h h'))
  player := P

/-- The histories of `ofList L` are the members of `L` (membership is stated as `∃ y ∈ L, h = y`
so that it is decidable with only decidable equality of actions). -/
theorem mem_ofList {L : List (List A)} {hnil : ∃ y ∈ L, [] = y}
    {hL : ∀ x ∈ L, ∀ p ∈ x.inits, ∃ y ∈ L, p = y} {P : List A → N} {h : List A} :
    h ∈ (ofList L hnil hL P).H ↔ h ∈ L :=
  ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun hh => ⟨h, hh, rfl⟩⟩

/-- A game form given by a list of histories is finite. -/
theorem ofList_isFinite (L : List (List A)) (hnil : ∃ y ∈ L, [] = y)
    (hL : ∀ x ∈ L, ∀ p ∈ x.inits, ∃ y ∈ L, p = y) (P : List A → N) :
    (ofList L hnil hL P).IsFinite :=
  (ofList L hnil hL P).isFinite_iff.mpr (L.finite_toSet.subset fun _ hh => mem_ofList.mp hh)

variable (F : ExtensiveGameForm N A)

/-- The strategy of player `i` that chooses `c h` after each nonterminal history `h` of `i`. -/
def ofChoice {i : N} (c : List A → A)
    (hc : ∀ h, F.IsNonterminal h → F.player h = i → h ++ [c h] ∈ F.H) : F.Strategy i :=
  fun g => ⟨c g.1, hc g.1 g.2.1 g.2.2⟩

/-- Two strategies are equal if they prescribe the same action at every history. -/
theorem strategy_ext {i : N} {σ σ' : F.Strategy i}
    (h : ∀ (k : List A) (hk : F.IsNonterminal k) (hp : F.player k = i),
      (σ ⟨k, hk, hp⟩).1 = (σ' ⟨k, hk, hp⟩).1) : σ = σ' :=
  funext fun g => Subtype.ext (h g.1 g.2.1 g.2.2)

/-- The terminal history reached from a finite terminal history is that history. -/
theorem outcomeFrom_of_isFiniteTerminal (s : Profile F.Strategy) {h : List A}
    (ht : F.IsFiniteTerminal h) : F.outcomeFrom s h ht.1 = ⟨Sum.inl h, ht⟩ := by
  rw [outcomeFrom_eq_iff]
  intro n
  have hn : ¬F.IsNonterminal (F.playFrom s h 0) := fun hnt => ht.2 _ hnt.2.choose_spec
  change F.playFrom s h n <+: h
  rw [F.playFrom_stable s h hn (Nat.zero_le n)]
  exact List.prefix_refl h

/-- If play under `s` reaches the finite terminal history `h`, then `O(s) = h`. -/
theorem outcome_eq_of_playFrom (s : Profile F.Strategy) {n : ℕ} {h : List A}
    (hp : F.playFrom s [] n = h) (ht : F.IsFiniteTerminal h) :
    F.outcome s = ⟨Sum.inl h, ht⟩ := by
  rw [← F.outcomeFrom_of_isFiniteTerminal s ht]
  change F.outcomeFrom s [] F.nil_mem = _
  rw [← F.outcomeFrom_playFrom s F.nil_mem n]
  exact F.outcomeFrom_congr s hp _ _

/-- `O(s) = h` for a finite terminal history `h` satisfying the printed condition of
Definition 93.1. -/
theorem outcome_eq_of_isOutcome (s : Profile F.Strategy) {k : List A}
    (hk : F.IsFiniteTerminal k) (ho : F.IsOutcome s (Sum.inl k)) :
    F.outcome s = ⟨Sum.inl k, hk⟩ :=
  ((F.definition_93_1_outcome s (⟨Sum.inl k, hk⟩ : F.Terminal)).mp ho).symm

/-- If two profiles have different outcomes, their plays agree up to a nonterminal history
after which they take different actions. -/
theorem exists_first_divergence {s t : Profile F.Strategy} (hst : F.outcome s ≠ F.outcome t) :
    ∃ m, (∀ k ≤ m, F.playFrom s [] k = F.playFrom t [] k) ∧
      F.IsNonterminal (F.playFrom s [] m) ∧
        F.step s (F.playFrom s [] m) ≠ F.step t (F.playFrom s [] m) := by
  classical
  have hex : ∃ n, F.playFrom s [] n ≠ F.playFrom t [] n := by
    by_contra hc
    exact hst (F.outcomeFrom_eq_of_playFrom_eq F.nil_mem fun n => not_not.mp
      fun hn => hc ⟨n, hn⟩)
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h0 => Nat.find_spec hex (by rw [h0]; rfl)
  have hle : ∀ k ≤ m, F.playFrom s [] k = F.playFrom t [] k :=
    fun k hk => not_not.mp (Nat.find_min hex (by omega))
  have hn := Nat.find_spec hex
  rw [hm, F.playFrom_succ, F.playFrom_succ, ← hle m le_rfl] at hn
  refine ⟨m, hle, ?_, hn⟩
  by_contra hc
  exact hn (by rw [F.step_of_not_isNonterminal s hc, F.step_of_not_isNonterminal t hc])

/-! ### Reduced strategies (§6.1.3, p. 94) -/

/-- The history `h` is *consistent* with the strategy `σ` of player `i` (O&R, §6.1.3, p. 94):
whenever `(p, a)` is an initial segment of `h` and `i` moves after `p`, `σ(p) = a`. -/
def IsConsistent {i : N} (σ : F.Strategy i) (h : List A) : Prop :=
  ∀ (p : List A) (a : A), p ++ [a] <+: h →
    ∀ (hp : F.IsNonterminal p) (hi : F.player p = i), (σ ⟨p, hp, hi⟩).1 = a

variable {F}

theorem IsConsistent.of_prefix {i : N} {σ : F.Strategy i} {h h' : List A} (hh : h' <+: h)
    (hc : F.IsConsistent σ h) : F.IsConsistent σ h' :=
  fun p a hp => hc p a (hp.trans hh)

theorem isConsistent_nil {i : N} (σ : F.Strategy i) : F.IsConsistent σ [] := by
  intro p a hp
  have := hp.length_le
  simp at this

theorem isConsistent_append_singleton {i : N} (σ : F.Strategy i) (h : List A) (b : A) :
    F.IsConsistent σ (h ++ [b]) ↔
      F.IsConsistent σ h ∧ ∀ (hp : F.IsNonterminal h) (hi : F.player h = i),
        (σ ⟨h, hp, hi⟩).1 = b := by
  constructor
  · intro hc
    exact ⟨hc.of_prefix (List.prefix_append h [b]),
      fun hp hi => hc h b (List.prefix_refl _) hp hi⟩
  · rintro ⟨hc, hb⟩ p a hpa hp hi
    rcases List.prefix_concat_iff.mp hpa with e | e
    · obtain ⟨rfl, e2⟩ := List.append_inj' e rfl
      cases e2
      exact hb hp hi
    · exact hc p a e hp hi

variable (F)

/-- A *reduced strategy* of player `i` (O&R, §6.1.3, p. 94): a partial function `f` (`f h =
none` off its domain) such that (i) every history `h` in the domain is a nonterminal history
of `i` and `f(h) ∈ A(h)`, and (ii) a nonterminal history `h` of `i` is in the domain iff all
of `i`'s actions in `h` are those dictated by `f` (for every initial segment `(p, a)` of `h`
with `P(p) = i`, `f(p) = a`). -/
def IsReducedStrategy (i : N) (f : List A → Option A) : Prop :=
  (∀ h a, f h = some a → F.IsNonterminal h ∧ F.player h = i ∧ a ∈ F.actionSet h) ∧
    ∀ h, F.IsNonterminal h → F.player h = i →
      (f h ≠ none ↔ ∀ p a, p ++ [a] <+: h → F.player p = i → f p = some a)

/-- The reduced strategies of player `i`. -/
abbrev ReducedStrategy (i : N) : Type _ := {f : List A → Option A // F.IsReducedStrategy i f}

open Classical in
/-- The function of the reduced strategy induced by `σ`: `σ` restricted to the nonterminal
histories of `i` consistent with `σ`. -/
noncomputable def reduceFn {i : N} (σ : F.Strategy i) (h : List A) : Option A :=
  if hh : F.IsNonterminal h ∧ F.player h = i ∧ F.IsConsistent σ h then
    some (σ ⟨h, hh.1, hh.2.1⟩).1 else none

theorem reduceFn_eq_some {i : N} (σ : F.Strategy i) {h : List A} {a : A} :
    F.reduceFn σ h = some a ↔ ∃ (hh : F.IsNonterminal h) (hi : F.player h = i),
      F.IsConsistent σ h ∧ (σ ⟨h, hh, hi⟩).1 = a := by
  unfold reduceFn
  split_ifs with hh
  · rw [Option.some.injEq]
    exact ⟨fun e => ⟨hh.1, hh.2.1, hh.2.2, e⟩, fun ⟨_, _, _, e⟩ => e⟩
  · refine ⟨fun e => (by simp at e), ?_⟩
    rintro ⟨h1, h2, h3, -⟩
    exact absurd ⟨h1, h2, h3⟩ hh

theorem reduceFn_ne_none {i : N} (σ : F.Strategy i) {h : List A} :
    F.reduceFn σ h ≠ none ↔ F.IsNonterminal h ∧ F.player h = i ∧ F.IsConsistent σ h := by
  rw [Option.ne_none_iff_exists']
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨h1, h2, h3, -⟩ := (F.reduceFn_eq_some σ).mp ha
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨_, (F.reduceFn_eq_some σ).mpr ⟨h1, h2, h3, rfl⟩⟩

theorem isReducedStrategy_reduceFn {i : N} (σ : F.Strategy i) :
    F.IsReducedStrategy i (F.reduceFn σ) := by
  refine ⟨fun h a ha => ?_, fun h hh hi => ?_⟩
  · obtain ⟨h1, h2, -, rfl⟩ := (F.reduceFn_eq_some σ).mp ha
    exact ⟨h1, h2, (σ ⟨h, h1, h2⟩).2⟩
  · rw [F.reduceFn_ne_none σ]
    constructor
    · rintro ⟨-, -, hc⟩ p a hpa hpi
      have hpH : p ++ [a] ∈ F.H := F.mem_of_prefix_mem hpa hh.1
      have hpn : F.IsNonterminal p := ⟨F.mem_of_append_mem p [a] hpH, a, hpH⟩
      exact (F.reduceFn_eq_some σ).mpr ⟨hpn, hpi,
        hc.of_prefix ((List.prefix_append p [a]).trans hpa), hc p a hpa hpn hpi⟩
    · intro hall
      refine ⟨hh, hi, fun p a hpa hp hpi => ?_⟩
      obtain ⟨_, _, _, e⟩ := (F.reduceFn_eq_some σ).mp (hall p a hpa hpi)
      exact e

/-- The reduced strategy induced by the strategy `σ`. -/
noncomputable def reduce {i : N} (σ : F.Strategy i) : F.ReducedStrategy i :=
  ⟨F.reduceFn σ, F.isReducedStrategy_reduceFn σ⟩

/-- Two strategies induce the same reduced strategy iff they agree at every history of their
player that is consistent with the first. -/
theorem reduce_eq_reduce_iff {i : N} (σ σ' : F.Strategy i) :
    F.reduce σ = F.reduce σ' ↔
      ∀ (h : List A) (hh : F.IsNonterminal h) (hi : F.player h = i), F.IsConsistent σ h →
        (σ ⟨h, hh, hi⟩).1 = (σ' ⟨h, hh, hi⟩).1 := by
  constructor
  · intro e h hh hi hc
    have h1 : F.reduceFn σ h = some (σ ⟨h, hh, hi⟩).1 :=
      (F.reduceFn_eq_some σ).mpr ⟨hh, hi, hc, rfl⟩
    have h2 : F.reduceFn σ' h = some (σ ⟨h, hh, hi⟩).1 := by
      rw [← h1]
      exact (congrArg (fun ρ : F.ReducedStrategy i => ρ.1 h) e).symm
    obtain ⟨_, _, _, e'⟩ := (F.reduceFn_eq_some σ').mp h2
    exact e'.symm
  · intro hag
    have hcons : ∀ h, F.IsConsistent σ' h → F.IsConsistent σ h := by
      intro h
      induction h using List.reverseRecOn with
      | nil => exact fun _ => isConsistent_nil σ
      | append_singleton h b ih =>
        intro hc
        rw [isConsistent_append_singleton] at hc ⊢
        refine ⟨ih hc.1, fun hp hi => ?_⟩
        rw [hag h hp hi (ih hc.1)]
        exact hc.2 hp hi
    have hcons' : ∀ h, F.IsConsistent σ h → F.IsConsistent σ' h := by
      intro h hc p a hpa hp hi
      rw [← hag p hp hi (hc.of_prefix ((List.prefix_append p [a]).trans hpa))]
      exact hc p a hpa hp hi
    apply Subtype.ext
    funext h
    change F.reduceFn σ h = F.reduceFn σ' h
    by_cases hh : F.IsNonterminal h ∧ F.player h = i ∧ F.IsConsistent σ h
    · rw [(F.reduceFn_eq_some σ).mpr ⟨hh.1, hh.2.1, hh.2.2, rfl⟩, eq_comm,
        F.reduceFn_eq_some σ']
      exact ⟨hh.1, hh.2.1, hcons' h hh.2.2, (hag h hh.1 hh.2.1 hh.2.2).symm⟩
    · have h1 : F.reduceFn σ h = none := by
        by_contra hc
        exact hh ((F.reduceFn_ne_none σ).mp hc)
      have h2 : F.reduceFn σ' h = none := by
        by_contra hc
        obtain ⟨h1, h2, h3⟩ := (F.reduceFn_ne_none σ').mp hc
        exact hh ⟨h1, h2, hcons h h3⟩
      rw [h1, h2]

/-- The outcome of a profile depends only on the reduced strategies it induces: along the play
of `s` every player's moves follow his strategy, so the histories reached are consistent with
every strategy of `s`. -/
theorem outcome_eq_of_reduce_eq {s t : Profile F.Strategy}
    (hst : ∀ j, F.reduce (s j) = F.reduce (t j)) : F.outcome s = F.outcome t := by
  have key : ∀ n, F.playFrom s [] n = F.playFrom t [] n ∧
      ∀ j, F.IsConsistent (s j) (F.playFrom s [] n) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, fun j => isConsistent_nil (s j)⟩
    | succ n ih =>
      obtain ⟨he, hc⟩ := ih
      rw [F.playFrom_succ, F.playFrom_succ, ← he]
      by_cases hq : F.IsNonterminal (F.playFrom s [] n)
      · rw [F.step_of_isNonterminal s hq, F.step_of_isNonterminal t hq]
        have hact : F.act s _ hq = F.act t _ hq :=
          (F.reduce_eq_reduce_iff _ _).mp (hst (F.player (F.playFrom s [] n))) _ hq rfl
            (hc _)
        refine ⟨by rw [hact], fun j => ?_⟩
        rw [isConsistent_append_singleton]
        refine ⟨hc j, fun hp hi => ?_⟩
        subst hi
        rfl
      · rw [F.step_of_not_isNonterminal s hq, F.step_of_not_isNonterminal t hq]
        exact ⟨rfl, hc⟩
  exact F.outcomeFrom_eq_of_playFrom_eq F.nil_mem fun n => (key n).1

/-- **Claim** (O&R, §6.1.3, p. 94). The outcome `O(s)` is not affected by the actions that the
strategy of player `i` prescribes after histories inconsistent with it: if `σ` and `σ'` agree
at every history of `i` consistent with `σ`, then `O(s₋ᵢ, σ) = O(s₋ᵢ, σ')` for every `s`. -/
theorem claim_6_1_m [DecidableEq N] {i : N} (σ σ' : F.Strategy i)
    (h : ∀ (k : List A) (hk : F.IsNonterminal k) (hi : F.player k = i), F.IsConsistent σ k →
      (σ ⟨k, hk, hi⟩).1 = (σ' ⟨k, hk, hi⟩).1) (s : Profile F.Strategy) :
    F.outcome (update s i σ) = F.outcome (update s i σ') := by
  apply F.outcome_eq_of_reduce_eq
  intro j
  by_cases hj : j = i
  · subst hj
    rw [update_self, update_self]
    exact (F.reduce_eq_reduce_iff σ σ').mpr h
  · rw [update_of_ne hj, update_of_ne hj]

/-- A reduced strategy takes the value of any strategy agreeing with it on its domain at every
history of `i` consistent with that strategy. -/
theorem reducedStrategy_eq_some {i : N} (ρ : F.ReducedStrategy i) (σ : F.Strategy i)
    (hag : ∀ h a, ρ.1 h = some a → ∀ hh hi, (σ ⟨h, hh, hi⟩).1 = a) :
    ∀ (h : List A) (hh : F.IsNonterminal h) (hi : F.player h = i), F.IsConsistent σ h →
      ρ.1 h = some (σ ⟨h, hh, hi⟩).1 := by
  have key : ∀ n (h : List A), h.length ≤ n → ∀ (hh : F.IsNonterminal h)
      (hi : F.player h = i), F.IsConsistent σ h → ρ.1 h = some (σ ⟨h, hh, hi⟩).1 := by
    intro n
    induction n with
    | zero =>
      intro h hl hh hi _
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp ((ρ.2.2 h hh hi).mpr
        fun p a hpa => absurd (hpa.length_le.trans hl) (by simp))
      rw [ha, hag h a ha hh hi]
    | succ n ih =>
      intro h hl hh hi hc
      have hdom : ρ.1 h ≠ none := (ρ.2.2 h hh hi).mpr fun p a hpa hpi => by
        have hpH : p ++ [a] ∈ F.H := F.mem_of_prefix_mem hpa hh.1
        have hpn : F.IsNonterminal p := ⟨F.mem_of_append_mem p [a] hpH, a, hpH⟩
        have hl' : p.length ≤ n := by
          have := hpa.length_le
          simp only [List.length_append, List.length_singleton] at this
          omega
        rw [ih p hl' hpn hpi (hc.of_prefix ((List.prefix_append p [a]).trans hpa)),
          hc p a hpa hpn hpi]
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hdom
      rw [ha, hag h a ha hh hi]
  exact fun h => key h.length h le_rfl

/-- **Claim** (O&R, §6.1.3, p. 94). Each reduced strategy `ρ` of player `i` corresponds to the
set of strategies agreeing with it on its domain: these are exactly the strategies whose
reduction is `ρ`; the set is nonempty; and its members are outcome-equivalent (they give the
same outcome against every profile of the other players). -/
theorem claim_6_1_n [DecidableEq N] {i : N} (ρ : F.ReducedStrategy i) :
    (∀ σ : F.Strategy i, F.reduce σ = ρ ↔
      ∀ h a, ρ.1 h = some a → ∀ hh hi, (σ ⟨h, hh, hi⟩).1 = a) ∧
    (∃ σ : F.Strategy i, F.reduce σ = ρ) ∧
    ∀ σ σ' : F.Strategy i, F.reduce σ = ρ → F.reduce σ' = ρ →
      ∀ s : Profile F.Strategy, F.outcome (update s i σ) = F.outcome (update s i σ') := by
  have hchar : ∀ σ : F.Strategy i, F.reduce σ = ρ ↔
      ∀ h a, ρ.1 h = some a → ∀ hh hi, (σ ⟨h, hh, hi⟩).1 = a := by
    intro σ
    constructor
    · rintro rfl h a ha hh hi
      obtain ⟨_, _, _, e⟩ := (F.reduceFn_eq_some σ).mp ha
      exact e
    · intro hag
      apply Subtype.ext
      funext h
      change F.reduceFn σ h = ρ.1 h
      by_cases hh : F.IsNonterminal h ∧ F.player h = i ∧ F.IsConsistent σ h
      · rw [(F.reduceFn_eq_some σ).mpr ⟨hh.1, hh.2.1, hh.2.2, rfl⟩,
          F.reducedStrategy_eq_some ρ σ hag h hh.1 hh.2.1 hh.2.2]
      · have h1 : F.reduceFn σ h = none := by
          by_contra hc
          exact hh ((F.reduceFn_ne_none σ).mp hc)
        rw [h1, eq_comm]
        by_contra hc
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hc
        obtain ⟨h2, h3, -⟩ := ρ.2.1 h a ha
        refine hh ⟨h2, h3, fun p b hpb hp hpi => ?_⟩
        exact hag p b ((ρ.2.2 h h2 h3).mp hc p b hpb hpi) hp hpi
  refine ⟨hchar, ?_, fun σ σ' hσ hσ' s => ?_⟩
  · classical
    let σ : F.Strategy i := fun g =>
      ⟨(ρ.1 g.1).getD (Classical.choose g.2.1.2), by
        rcases hρ : ρ.1 g.1 with _ | a
        · exact Classical.choose_spec g.2.1.2
        · exact (ρ.2.1 g.1 a hρ).2.2⟩
    refine ⟨σ, (hchar σ).mpr fun h a ha hh hi => ?_⟩
    change (ρ.1 h).getD _ = a
    rw [ha]
    rfl
  · apply F.outcome_eq_of_reduce_eq
    intro j
    by_cases hj : j = i
    · subst hj
      rw [update_self, update_self, hσ, hσ']
    · rw [update_of_ne hj, update_of_ne hj]

theorem exists_reduce_eq {i : N} (ρ : F.ReducedStrategy i) : ∃ σ : F.Strategy i, F.reduce σ = ρ :=
  by classical exact (F.claim_6_1_n ρ).2.1

/-- A strategy whose reduction is the reduced strategy `ρ`. -/
noncomputable def liftReduced {i : N} (ρ : F.ReducedStrategy i) : F.Strategy i :=
  Classical.choose (F.exists_reduce_eq ρ)

@[simp] theorem reduce_liftReduced {i : N} (ρ : F.ReducedStrategy i) :
    F.reduce (F.liftReduced ρ) = ρ :=
  Classical.choose_spec (F.exists_reduce_eq ρ)

end ExtensiveGameForm

namespace ExtensiveGame

/-- The strategic game in which the actions of each player are his reduced strategies (O&R,
§6.1.3, p. 94): a profile of reduced strategies is ranked by the outcome of any profile of
strategies inducing it (well defined by `outcome_eq_of_reduce_eq`). -/
noncomputable def reducedStrategyGame (G : ExtensiveGame N A) :
    StrategicGame N G.form.ReducedStrategy where
  pref i ρ ρ' := G.pref i (G.form.outcome fun j => G.form.liftReduced (ρ j))
    (G.form.outcome fun j => G.form.liftReduced (ρ' j))
  isPreference i := (claim_2_1_b (fun ρ : Profile G.form.ReducedStrategy =>
    G.form.outcome fun j => G.form.liftReduced (ρ j)) (G.isPreference i)).1

/-- The ranking of a profile of reduced strategies is that of any profile inducing it. -/
theorem outcome_liftReduced (G : ExtensiveGame N A) (s : Profile G.form.Strategy) :
    (G.form.outcome fun j => G.form.liftReduced (G.form.reduce (s j))) = G.form.outcome s :=
  G.form.outcome_eq_of_reduce_eq fun _ => G.form.reduce_liftReduced _

open Classical in
/-- **Claim** (O&R, §6.1.3, p. 94). The Nash equilibria of an extensive game correspond to the
Nash equilibria of the strategic game whose actions are reduced strategies: `s` is a Nash
equilibrium iff its profile of reduced strategies is one, and every Nash equilibrium of the
reduced-strategy game is the reduction of a Nash equilibrium. -/
theorem claim_6_1_o (G : ExtensiveGame N A) :
    (∀ s : Profile G.form.Strategy, G.IsNashEquilibrium s ↔
      G.reducedStrategyGame.IsNashEquilibrium fun j => G.form.reduce (s j)) ∧
    ∀ ρ : Profile G.form.ReducedStrategy, G.reducedStrategyGame.IsNashEquilibrium ρ →
      ∃ s : Profile G.form.Strategy, G.IsNashEquilibrium s ∧
        (fun j => G.form.reduce (s j)) = ρ := by
  have hiff : ∀ s : Profile G.form.Strategy, G.IsNashEquilibrium s ↔
      G.reducedStrategyGame.IsNashEquilibrium fun j => G.form.reduce (s j) := by
    intro s
    constructor
    · intro hs i ρ' hρ'
      let t : Profile G.form.Strategy := update s i (G.form.liftReduced (ρ' i))
      have ht : others t i = others s i := others_update s i _
      have hout : G.form.outcome t = G.form.outcome fun j => G.form.liftReduced (ρ' j) := by
        apply G.form.outcome_eq_of_reduce_eq
        intro j
        rw [G.form.reduce_liftReduced]
        by_cases hj : j = i
        · subst hj
          simp only [t, update_self, G.form.reduce_liftReduced]
        · simp only [t, update_of_ne hj]
          exact (congrFun hρ' ⟨j, hj⟩).symm
      change G.pref i _ _
      rw [G.outcome_liftReduced s, ← hout]
      exact hs i t ht
    · intro hs i t ht
      have h1 := hs i (fun j => G.form.reduce (t j)) (by
        funext j
        have htj := congrFun ht j
        simp only [others_apply] at htj ⊢
        rw [htj])
      change G.pref i _ _ at h1
      rwa [G.outcome_liftReduced s, G.outcome_liftReduced t] at h1
  refine ⟨hiff, fun ρ hρ => ⟨fun j => G.form.liftReduced (ρ j), ?_, ?_⟩⟩
  · rw [hiff]
    convert hρ using 1
    funext j
    exact G.form.reduce_liftReduced (ρ j)
  · funext j
    exact G.form.reduce_liftReduced (ρ j)

end ExtensiveGame

/-! ### Payoff representations -/

theorem strict_utilityPref_iff {X : Type*} (u : X → ℝ) (x y : X) :
    Strict (UtilityPref u) x y ↔ u y < u x := by
  simp only [Strict, UtilityPref, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

theorem indifferent_utilityPref_iff {X : Type*} (u : X → ℝ) (x y : X) :
    Indifferent (UtilityPref u) x y ↔ u x = u y := by
  simp only [Indifferent, UtilityPref]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-! ### Definition 95.1: equivalent strategies and the reduced strategic form -/

variable {ι : Type*} {S S' : ι → Type*}

/-- **Definition 95.1** (O&R, p. 95). The strategies `x` and `y` of player `i` in a strategic
game are *equivalent* if for every `s₋ᵢ` and every player `j`, `(s₋ᵢ, x) ∼ⱼ (s₋ᵢ, y)` (stated
with profiles `a`, `b` that agree except at `i`). -/
def IsEquivalentStrategy (G : StrategicGame ι S) (i : ι) (x y : S i) : Prop :=
  ∀ a b : Profile S, others a i = others b i → a i = x → b i = y →
    ∀ j, Indifferent (G.pref j) a b

/-- Equivalence of strategies (Definition 95.1) is an equivalence relation. -/
theorem isEquivalentStrategy_equivalence (G : StrategicGame ι S) (i : ι) :
    Equivalence (IsEquivalentStrategy G i) := by
  constructor
  · intro x a b hab ha hb j
    have : a = b := eq_of_others_eq_of_apply_eq hab (ha.trans hb.symm)
    subst this
    exact ⟨(G.isPreference j).refl a, (G.isPreference j).refl a⟩
  · intro x y hxy a b hab ha hb j
    have h := hxy b a hab.symm hb ha j
    exact ⟨h.2, h.1⟩
  · intro x y z hxy hyz a c hac ha hc j
    classical
    have h1 := hxy a (update a i y) (others_update a i y).symm ha (update_self i y a) j
    have h2 := hyz (update a i y) c ((others_update a i y).trans hac) (update_self i y a) hc j
    exact ⟨(G.isPreference j).trans _ _ _ h1.1 h2.1, (G.isPreference j).trans _ _ _ h2.2 h1.2⟩

/-- **Definition 95.1** (O&R, p. 95). The sets `T i ⊆ Sᵢ` contain exactly one member of each
set of equivalent strategies of player `i`. -/
def IsRepresentativeSet (G : StrategicGame ι S) (T : ∀ i, Set (S i)) : Prop :=
  ∀ i (x : S i), ∃! y, y ∈ T i ∧ IsEquivalentStrategy G i x y

/-- **Definition 95.1** (O&R, p. 95). The *reduced strategic form* determined by the sets `T`
of representatives: the strategic game with action sets `T i` and the preferences of `G`
restricted to `×ⱼ Tⱼ`. -/
def reducedForm (G : StrategicGame ι S) (T : ∀ i, Set (S i)) :
    StrategicGame ι fun i => ↥(T i) where
  pref i a b := G.pref i (fun j => (a j).1) (fun j => (b j).1)
  isPreference i := (claim_2_1_b (fun (a : Profile fun i => ↥(T i)) (j : ι) => (a j).1)
    (G.isPreference i)).1

/-- **Definition 95.1** (O&R, p. 95), for an extensive game: in the reduced strategic form of
`G`, built from representatives `T` for the equivalence of strategies in the strategic form,
`a ≿''ᵢ b` iff `O(a) ≿ᵢ O(b)`. -/
theorem definition_95_1 (G : ExtensiveGame N A) (T : ∀ i, Set (G.form.Strategy i)) (i : N)
    (a b : Profile fun i => ↥(T i)) :
    (reducedForm G.strategicForm T).pref i a b ↔
      G.pref i (G.form.outcome fun j => (a j).1) (G.form.outcome fun j => (b j).1) :=
  Iff.rfl

/-- Every strategic game has a reduced strategic form: representatives exist (choice). -/
theorem exists_isRepresentativeSet (G : StrategicGame ι S) : ∃ T, IsRepresentativeSet G T := by
  let st : ∀ i, Setoid (S i) := fun i =>
    ⟨IsEquivalentStrategy G i, isEquivalentStrategy_equivalence G i⟩
  refine ⟨fun i => Set.range fun q : Quotient (st i) => q.out, fun i x =>
    ⟨(Quotient.mk'' x : Quotient (st i)).out, ⟨⟨_, rfl⟩, ?_⟩, ?_⟩⟩
  · exact (isEquivalentStrategy_equivalence G i).symm (Quotient.mk_out' (s₁ := st i) x)
  · rintro y ⟨⟨q, rfl⟩, hy⟩
    have hq : q = Quotient.mk'' x := by
      rw [← Quotient.out_eq' q]
      exact Quotient.sound ((isEquivalentStrategy_equivalence G i).symm hy)
    rw [hq]

/-- Representatives: every strategy is equivalent to a member of `T i`, and distinct members
of `T i` are not equivalent. -/
theorem isRepresentativeSet_of (G : StrategicGame ι S) (T : ∀ i, Set (S i))
    (hex : ∀ i (x : S i), ∃ y ∈ T i, IsEquivalentStrategy G i x y)
    (huniq : ∀ i (y y' : S i), y ∈ T i → y' ∈ T i → IsEquivalentStrategy G i y y' → y = y') :
    IsRepresentativeSet G T := fun i x => by
  have E := isEquivalentStrategy_equivalence G i
  obtain ⟨y, hy, hxy⟩ := hex i x
  exact ⟨y, ⟨hy, hxy⟩, fun y' hy' => huniq i y' y hy'.1 hy (E.trans (E.symm hy'.2) hxy)⟩

/-- Two strategic games with the same players are *isomorphic* if bijections between the action
sets carry the preferences of one onto those of the other (O&R, p. 95: "the names of the
actions do not matter"). -/
def IsIsomorphic (G : StrategicGame ι S) (G' : StrategicGame ι S') : Prop :=
  ∃ e : ∀ i, S i ≃ S' i, ∀ i a b,
    G.pref i a b ↔ G'.pref i (fun j => e j (a j)) (fun j => e j (b j))

/-- With finitely many players, replacing every player's strategy by an equivalent one gives
a profile that every player finds indifferent (one player at a time). -/
theorem indifferent_of_isEquivalentStrategy [Finite ι] (G : StrategicGame ι S)
    {a b : Profile S} (h : ∀ j, IsEquivalentStrategy G j (a j) (b j)) (k : ι) :
    Indifferent (G.pref k) a b := by
  classical
  have := Fintype.ofFinite ι
  let mix : Finset ι → Profile S := fun T j => if j ∈ T then b j else a j
  have hmix : ∀ T : Finset ι, Indifferent (G.pref k) a (mix T) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have e : mix ∅ = a := funext fun j => by simp [mix]
      rw [e]
      exact ⟨(G.isPreference k).refl a, (G.isPreference k).refl a⟩
    | @insert j T hj ih =>
      have hoth : others (mix T) j = others (mix (insert j T)) j := by
        funext l
        simp only [others_apply, mix, Finset.mem_insert, l.2, false_or]
      have h1 := h j (mix T) (mix (insert j T)) hoth (by simp [mix, hj])
        (by simp [mix]) k
      exact ⟨(G.isPreference k).trans _ _ _ ih.1 h1.1,
        (G.isPreference k).trans _ _ _ h1.2 ih.2⟩
  have e : mix Finset.univ = b := funext fun j => by simp [mix]
  rw [← e]
  exact hmix _

/-- **Claim** (O&R, §6.1.3, p. 95). The reduced strategic form depends on the choice of
representatives only through the names of the actions: with finitely many players, any two
choices give isomorphic strategic games (each representative is renamed as the equivalent
representative of the other choice). -/
theorem claim_6_1_r [Finite ι] (G : StrategicGame ι S) {T₁ T₂ : ∀ i, Set (S i)}
    (h₁ : IsRepresentativeSet G T₁) (h₂ : IsRepresentativeSet G T₂) :
    IsIsomorphic (reducedForm G T₁) (reducedForm G T₂) := by
  have E := isEquivalentStrategy_equivalence G
  choose f hf using fun i (x : T₁ i) => (h₂ i x.1).exists
  choose g hg using fun i (y : T₂ i) => (h₁ i y.1).exists
  have fg : ∀ i (x : T₁ i), g i ⟨f i x, (hf i x).1⟩ = x.1 := fun i x =>
    (h₁ i (f i x)).unique (hg i ⟨f i x, (hf i x).1⟩) ⟨x.2, (E i).symm (hf i x).2⟩
  have gf : ∀ i (y : T₂ i), f i ⟨g i y, (hg i y).1⟩ = y.1 := fun i y =>
    (h₂ i (g i y)).unique (hf i ⟨g i y, (hg i y).1⟩) ⟨y.2, (E i).symm (hg i y).2⟩
  refine ⟨fun i => ⟨fun x => ⟨f i x, (hf i x).1⟩, fun y => ⟨g i y, (hg i y).1⟩,
    fun x => Subtype.ext (fg i x), fun y => Subtype.ext (gf i y)⟩, fun i a b => ?_⟩
  have ha := indifferent_of_isEquivalentStrategy G (a := fun j => (a j).1)
    (b := fun j => f j (a j)) (fun j => (hf j (a j)).2) i
  have hb := indifferent_of_isEquivalentStrategy G (a := fun j => (b j).1)
    (b := fun j => f j (b j)) (fun j => (hf j (b j)).2) i
  change G.pref i (fun j => (a j).1) (fun j => (b j).1) ↔
    G.pref i (fun j => f j (a j)) (fun j => f j (b j))
  have T := (G.isPreference i).trans
  exact ⟨fun h => T _ _ _ (T _ _ _ ha.2 h) hb.1, fun h => T _ _ _ (T _ _ _ ha.1 h) hb.2⟩

/-! #### Claim 6.1.r needs finitely many players -/

open Classical in
/-- The payoffs of the game behind `claim_6_1_r_infinite_players`: players `ℕ`, actions
`Bool`; player 0 gets 1 iff "`a 0 = true`" agrees with "infinitely many players choose
`true`", player 1 gets 1 iff `a 0 = true`, and the others get 0. -/
noncomputable def infPlayersPayoff (i : ℕ) (a : ℕ → Bool) : ℝ :=
  if i = 0 then (if (a 0 = true ↔ {n | a n = true}.Infinite) then 1 else 0)
  else if i = 1 then (if a 0 = true then 1 else 0) else 0

/-- The game behind `claim_6_1_r_infinite_players`. -/
noncomputable def infPlayersGame : StrategicGame ℕ fun _ => Bool where
  pref i := UtilityPref (infPlayersPayoff i)
  isPreference _ := (claim_1_4_b _).1

theorem infinite_iff_of_eq_off {a b : ℕ → Bool} {i : ℕ} (h : ∀ n, n ≠ i → a n = b n) :
    {n | a n = true}.Infinite ↔ {n | b n = true}.Infinite := by
  have key : ∀ {a b : ℕ → Bool}, (∀ n, n ≠ i → a n = b n) →
      {n | a n = true}.Infinite → {n | b n = true}.Infinite := by
    intro a b h ha
    have hsub : {n | a n = true} ⊆ {n | b n = true} ∪ {i} := by
      intro n hn
      by_cases hni : n = i
      · exact Or.inr hni
      · exact Or.inl (by change b n = true; rw [← h n hni]; exact hn)
    rcases Set.infinite_union.mp (ha.mono hsub) with h1 | h1
    · exact h1
    · exact absurd (Set.finite_singleton i) h1
  exact ⟨key h, key fun n hn => (h n hn).symm⟩

/-- **Claim** (O&R, §6.1.3, p. 95), correction: `claim_6_1_r` needs finitely many players. With
players `ℕ` there is a strategic game with two choices of representatives whose reduced
strategic forms are not isomorphic: every action of every player `i ≥ 1` is equivalent to every
other (changing one coordinate changes no payoff), but choosing `true` for all of them makes
players 0 and 1 agree, and choosing `false` makes them disagree. -/
theorem claim_6_1_r_infinite_players :
    ∃ (G : StrategicGame ℕ fun _ => Bool) (T₁ T₂ : ∀ _ : ℕ, Set Bool),
      IsRepresentativeSet G T₁ ∧ IsRepresentativeSet G T₂ ∧
        ¬IsIsomorphic (reducedForm G T₁) (reducedForm G T₂) := by
  classical
  let G := infPlayersGame
  have E := isEquivalentStrategy_equivalence G
  -- all actions of a player `i ≠ 0` are equivalent
  have heq : ∀ i, i ≠ 0 → ∀ x y, IsEquivalentStrategy G i x y := by
    intro i hi x y a b hab _ _ j
    have hoff : ∀ n, n ≠ i → a n = b n := fun n hn => congrFun hab ⟨n, hn⟩
    have h0 : a 0 = b 0 := hoff 0 (Ne.symm hi)
    have hinf := infinite_iff_of_eq_off hoff
    change Indifferent (UtilityPref (infPlayersPayoff j)) a b
    rw [indifferent_utilityPref_iff]
    simp only [infPlayersPayoff, h0, hinf]
  -- player 0's two actions are not equivalent (player 1 cares)
  have hne0 : ¬IsEquivalentStrategy G 0 true false := by
    intro h
    have := (h (fun n => decide (n = 0)) (fun _ => false) (by
      funext n
      simp only [others_apply, decide_eq_false_iff_not]
      exact n.2) rfl rfl 1).2
    change infPlayersPayoff 1 _ ≤ infPlayersPayoff 1 _ at this
    norm_num [infPlayersPayoff] at this
  have hrep : ∀ c : Bool, IsRepresentativeSet G fun i => if i = 0 then Set.univ else {c} := by
    intro c
    apply isRepresentativeSet_of
    · intro i x
      by_cases hi : i = 0
      · exact ⟨x, by simp [hi], E i |>.refl x⟩
      · exact ⟨c, by simp [hi], heq i hi x c⟩
    · intro i y y' hy hy' hyy'
      by_cases hi : i = 0
      · subst hi
        cases y <;> cases y'
        · rfl
        · exact absurd ((E 0).symm hyy') hne0
        · exact absurd hyy' hne0
        · rfl
      · simp only [hi, ↓reduceIte, Set.mem_singleton_iff] at hy hy'
        rw [hy, hy']
  refine ⟨G, _, _, hrep true, hrep false, fun ⟨e, he⟩ => ?_⟩
  -- in the first reduced form players 0 and 1 have the same preferences
  have hsame : ∀ a b : Profile fun i => ↥((fun i => if i = 0 then Set.univ else {true} :
      ℕ → Set Bool) i),
      (reducedForm G _).pref 0 a b ↔ (reducedForm G _).pref 1 a b := by
    intro a b
    have hu : ∀ a : Profile fun i => ↥((fun i => if i = 0 then Set.univ else {true} :
        ℕ → Set Bool) i), infPlayersPayoff 0 (fun j => (a j).1) =
          infPlayersPayoff 1 (fun j => (a j).1) := by
      intro a
      have hinf : {n | (a n).1 = true}.Infinite := by
        refine (Set.Ioi_infinite 0).mono fun n hn => ?_
        have := (a n).2
        simp only [Set.mem_Ioi] at hn
        simp only [Nat.ne_of_gt hn, ↓reduceIte, Set.mem_singleton_iff] at this
        exact this
      simp only [infPlayersPayoff, hinf, iff_true, ↓reduceIte, one_ne_zero]
    change infPlayersPayoff 0 _ ≤ infPlayersPayoff 0 _ ↔ infPlayersPayoff 1 _ ≤ infPlayersPayoff 1 _
    rw [hu a, hu b]
  -- in the second they disagree
  let p : Profile fun i => ↥((fun i => if i = 0 then Set.univ else {false} : ℕ → Set Bool) i) :=
    fun i => ⟨false, by by_cases hi : i = 0 <;> simp [hi]⟩
  let q : Profile fun i => ↥((fun i => if i = 0 then Set.univ else {false} : ℕ → Set Bool) i) :=
    fun i => ⟨decide (i = 0), by by_cases hi : i = 0 <;> simp [hi]⟩
  have hp0 : (reducedForm G _).pref 0 p q := by
    change infPlayersPayoff 0 _ ≤ infPlayersPayoff 0 _
    simp [infPlayersPayoff, p, q]
  have hp1 : ¬(reducedForm G _).pref 1 p q := by
    change ¬infPlayersPayoff 1 _ ≤ infPlayersPayoff 1 _
    simp [infPlayersPayoff, p, q]
  have hback : ∀ x : Profile fun i => ↥((fun i => if i = 0 then Set.univ else {false} :
      ℕ → Set Bool) i), (fun j => e j ((e j).symm (x j))) = x :=
    fun x => funext fun j => (e j).apply_symm_apply (x j)
  have h0 := he 0 (fun j => (e j).symm (p j)) (fun j => (e j).symm (q j))
  have h1 := he 1 (fun j => (e j).symm (p j)) (fun j => (e j).symm (q j))
  rw [hback, hback] at h0 h1
  exact hp1 (h1.mp ((hsame _ _).mp (h0.mpr hp0)))

/-- In a two-player game, `x` and `x'` are equivalent strategies of player 1 iff against every
strategy `y` of player 2 the profiles `(x, y)` and `(x', y)` are indifferent for both. -/
theorem isEquivalentStrategy_zero_iff {B : Fin 2 → Type*} (G : StrategicGame (Fin 2) B)
    (x x' : B 0) :
    IsEquivalentStrategy G 0 x x' ↔ ∀ y j, Indifferent (G.pref j) (prof2 x y) (prof2 x' y) := by
  constructor
  · intro h y j
    refine h _ _ ?_ rfl rfl j
    funext ⟨k, hk⟩
    fin_cases k
    · exact absurd rfl hk
    · rfl
  · intro h a b hab ha hb j
    have hb1 : b 1 = a 1 := (congrFun hab ⟨1, by decide⟩).symm
    rw [eq_prof2 a, eq_prof2 b, ha, hb, hb1]
    exact h (a 1) j

/-- In a two-player game, `y` and `y'` are equivalent strategies of player 2 iff against every
strategy `x` of player 1 the profiles `(x, y)` and `(x, y')` are indifferent for both. -/
theorem isEquivalentStrategy_one_iff {B : Fin 2 → Type*} (G : StrategicGame (Fin 2) B)
    (y y' : B 1) :
    IsEquivalentStrategy G 1 y y' ↔ ∀ x j, Indifferent (G.pref j) (prof2 x y) (prof2 x y') := by
  constructor
  · intro h x j
    refine h _ _ ?_ rfl rfl j
    funext ⟨k, hk⟩
    fin_cases k
    · rfl
    · exact absurd rfl hk
  · intro h a b hab ha hb j
    have hb0 : b 0 = a 0 := (congrFun hab ⟨0, by decide⟩).symm
    rw [eq_prof2 a, eq_prof2 b, ha, hb, hb0]
    exact h (a 0) j

/-! ### Example 91.1 and Figure 91.1 -/

/-- A preference relation that is indifferent between each `x` and a representative `c x`
with the same payoff, and is represented by `u` on representatives, is represented by `u`. -/
theorem represents_of_canon {X : Type*} {r : X → X → Prop} (hr : IsPreference r) (u : X → ℝ)
    (c : X → X) (hc : ∀ x, Indifferent r x (c x)) (hu : ∀ x, u (c x) = u x)
    (hrep : ∀ x y, r (c x) (c y) ↔ u (c y) ≤ u (c x)) : Represents u r := by
  intro x y
  rw [← hu x, ← hu y, ← hrep]
  exact ⟨fun h => hr.trans _ _ _ (hc x).2 (hr.trans _ _ _ h (hc y).1),
    fun h => hr.trans _ _ _ (hc x).1 (hr.trans _ _ _ h (hc y).2)⟩

/-- The histories of Example 91.1 (Figure 91.1), in book order. The action `Sum.inl j` is the
proposal `(2 - j, j)` (`j = 0, 1, 2` for the book's `(2, 0)`, `(1, 1)`, `(0, 2)`: `2 - j`
objects to player 1 and `j` to player 2); `Sum.inr true` is `y` (accept) and `Sum.inr false`
is `n` (reject). -/
def fig91_1Histories : List (List (Fin 3 ⊕ Bool)) :=
  [[], [.inl 0], [.inl 1], [.inl 2], [.inl 0, .inr true], [.inl 0, .inr false],
    [.inl 1, .inr true], [.inl 1, .inr false], [.inl 2, .inr true], [.inl 2, .inr false]]

/-- The player function of Example 91.1: player 1 (`0`) moves at `∅`, player 2 (`1`) after
every other history. -/
def fig91_1Player : List (Fin 3 ⊕ Bool) → Fin 2
  | [] => 0
  | _ :: _ => 1

/-- The game form of Example 91.1 (Figure 91.1). -/
abbrev fig91_1Form : ExtensiveGameForm (Fin 2) (Fin 3 ⊕ Bool) :=
  ExtensiveGameForm.ofList fig91_1Histories (by decide) (by decide) fig91_1Player

/-- The payoffs of Figure 91.1 (numbers of objects): an accepted proposal `(2 - j, j)` gives
`2 - j` to player 1 and `j` to player 2; a rejected one gives `0` to both. -/
def fig91_1Pay (i : Fin 2) (j : Fin 3) (b : Bool) : ℕ :=
  if b then (if i = 0 then 2 - j.val else j.val) else 0

/-- The payoff of player `i` at a terminal history of Figure 91.1. -/
def fig91_1Payoff (i : Fin 2) : ActionSeq (Fin 3 ⊕ Bool) → ℕ
  | .inl [.inl j, .inr b] => fig91_1Pay i j b
  | _ => 0

/-- **Example 91.1** (O&R, p. 91). The game of Figure 91.1: player 1 proposes a division of two
identical indivisible objects, player 2 accepts or rejects; the preferences are those
represented by the numbers of objects received (`claim_6_1_f`). -/
abbrev fig91_1Game : ExtensiveGame (Fin 2) (Fin 3 ⊕ Bool) where
  form := fig91_1Form
  pref i := UtilityPref fun z => (fig91_1Payoff i z.1 : ℝ)
  isPreference _ := (claim_1_4_b _).1

theorem fig91_1_isFiniteTerminal (j : Fin 3) (b : Bool) :
    fig91_1Form.IsFiniteTerminal [.inl j, .inr b] := by
  refine ⟨?_, fun a => ?_⟩
  · change ∃ y ∈ fig91_1Histories, [Sum.inl j, Sum.inr b] = y
    revert j b
    decide
  · change ¬∃ y ∈ fig91_1Histories, [Sum.inl j, Sum.inr b] ++ [a] = y
    revert j b a
    decide

/-- The terminal history `((2 - j, j), b)` of Figure 91.1 (`b = true` for `y`). -/
def fig91_1Terminal (j : Fin 3) (b : Bool) : fig91_1Form.Terminal :=
  ⟨.inl [.inl j, .inr b], fig91_1_isFiniteTerminal j b⟩

theorem fig91_1_isFinite : fig91_1Form.IsFinite := ExtensiveGameForm.ofList_isFinite _ _ _ _

/-- The six terminal histories of Figure 91.1 are `((2 - j, j), b)`. -/
theorem fig91_1_terminal_cases (z : fig91_1Form.Terminal) : ∃ j b, z = fig91_1Terminal j b := by
  obtain ⟨z, hz⟩ := z
  cases z with
  | inr x =>
    exact absurd hz (fig91_1Form.not_isInfiniteHistory_of_hasFiniteHorizon
      (fig91_1Form.hasFiniteHorizon_of_isFinite fig91_1_isFinite) x)
  | inl k =>
    have key : ∀ k ∈ fig91_1Histories, (∀ a, ¬∃ y ∈ fig91_1Histories, k ++ [a] = y) →
        ∃ j b, k = [Sum.inl j, Sum.inr b] := by decide
    obtain ⟨j, b, rfl⟩ := key k (ExtensiveGameForm.mem_ofList.mp hz.1) hz.2
    exact ⟨j, b, rfl⟩

theorem fig91_1Payoff_terminal (i : Fin 2) (j : Fin 3) (b : Bool) :
    fig91_1Payoff i (fig91_1Terminal j b).1 = fig91_1Pay i j b := rfl

/-- **Example 91.1** (O&R, p. 91). `N = {1, 2}`; `H` consists of the ten listed histories;
`P(∅) = 1` and `P(h) = 2` for every nonterminal `h ≠ ∅`; the game is finite and its terminal
histories are the six `((2 - j, j), b)`; and the preferences are as printed:
`((2,0),y) ≻₁ ((1,1),y) ≻₁ ((0,2),y) ∼₁ ((2,0),n) ∼₁ ((1,1),n) ∼₁ ((0,2),n)` and
`((0,2),y) ≻₂ ((1,1),y) ≻₂ ((2,0),y) ∼₂ ((0,2),n) ∼₂ ((1,1),n) ∼₂ ((2,0),n)`. -/
theorem example_91_1 :
    fig91_1Form.H = {h | h ∈ fig91_1Histories} ∧ fig91_1Histories.length = 10 ∧
    fig91_1Form.player [] = 0 ∧
    (∀ h, fig91_1Form.IsNonterminal h → h ≠ [] → fig91_1Form.player h = 1) ∧
    fig91_1Form.IsFinite ∧ (∀ z : fig91_1Form.Terminal, ∃ j b, z = fig91_1Terminal j b) ∧
    (Strict (fig91_1Game.pref 0) (fig91_1Terminal 0 true) (fig91_1Terminal 1 true) ∧
      Strict (fig91_1Game.pref 0) (fig91_1Terminal 1 true) (fig91_1Terminal 2 true) ∧
      Indifferent (fig91_1Game.pref 0) (fig91_1Terminal 2 true) (fig91_1Terminal 0 false) ∧
      Indifferent (fig91_1Game.pref 0) (fig91_1Terminal 0 false) (fig91_1Terminal 1 false) ∧
      Indifferent (fig91_1Game.pref 0) (fig91_1Terminal 1 false) (fig91_1Terminal 2 false)) ∧
    (Strict (fig91_1Game.pref 1) (fig91_1Terminal 2 true) (fig91_1Terminal 1 true) ∧
      Strict (fig91_1Game.pref 1) (fig91_1Terminal 1 true) (fig91_1Terminal 0 true) ∧
      Indifferent (fig91_1Game.pref 1) (fig91_1Terminal 0 true) (fig91_1Terminal 2 false) ∧
      Indifferent (fig91_1Game.pref 1) (fig91_1Terminal 2 false) (fig91_1Terminal 1 false) ∧
      Indifferent (fig91_1Game.pref 1) (fig91_1Terminal 1 false) (fig91_1Terminal 0 false)) := by
  refine ⟨Set.ext fun _ => ExtensiveGameForm.mem_ofList, rfl, rfl, fun h hh hne => ?_,
    fig91_1_isFinite, fig91_1_terminal_cases, ?_, ?_⟩
  · cases h with
    | nil => exact absurd rfl hne
    | cons a t => rfl
  · simp only [strict_utilityPref_iff, indifferent_utilityPref_iff, Nat.cast_lt, Nat.cast_inj]
    decide
  · simp only [strict_utilityPref_iff, indifferent_utilityPref_iff, Nat.cast_lt, Nat.cast_inj]
    decide

/-- **Claim** (O&R, §6.1.1, p. 91). Figure 91.1 represents Example 91.1: the payoffs `(k, 2 - k)`
for an accepted proposal `(k, 2 - k)` and `(0, 0)` for a rejection represent the printed
preferences. Precisely, ANY preference relations on the terminal histories satisfying the
printed relations of Example 91.1 are represented by these payoffs (so the printed relations
determine the preferences, and they are those of `fig91_1Game`). -/
theorem claim_6_1_f (r : Fin 2 → fig91_1Form.Terminal → fig91_1Form.Terminal → Prop)
    (hr : ∀ i, IsPreference (r i))
    (h0 : Strict (r 0) (fig91_1Terminal 0 true) (fig91_1Terminal 1 true) ∧
      Strict (r 0) (fig91_1Terminal 1 true) (fig91_1Terminal 2 true) ∧
      Indifferent (r 0) (fig91_1Terminal 2 true) (fig91_1Terminal 0 false) ∧
      Indifferent (r 0) (fig91_1Terminal 0 false) (fig91_1Terminal 1 false) ∧
      Indifferent (r 0) (fig91_1Terminal 1 false) (fig91_1Terminal 2 false))
    (h1 : Strict (r 1) (fig91_1Terminal 2 true) (fig91_1Terminal 1 true) ∧
      Strict (r 1) (fig91_1Terminal 1 true) (fig91_1Terminal 0 true) ∧
      Indifferent (r 1) (fig91_1Terminal 0 true) (fig91_1Terminal 2 false) ∧
      Indifferent (r 1) (fig91_1Terminal 2 false) (fig91_1Terminal 1 false) ∧
      Indifferent (r 1) (fig91_1Terminal 1 false) (fig91_1Terminal 0 false)) :
    (∀ i, Represents (fun z => (fig91_1Payoff i z.1 : ℝ)) (r i)) ∧
      ∀ i, r i = fig91_1Game.pref i := by
  have hrepr : ∀ i, Represents (fun z => (fig91_1Payoff i z.1 : ℝ)) (r i) := by
    intro i
    -- the representative of each terminal history: itself if accepted, else the worst
    -- accepted proposal for `i`
    let w : Fin 3 := if i = 0 then 2 else 0
    let c : fig91_1Form.Terminal → fig91_1Form.Terminal := fun z =>
      Sum.elim (fun k => match k with
        | [.inl j, .inr true] => fig91_1Terminal j true
        | _ => fig91_1Terminal w true) (fun _ => fig91_1Terminal w true) z.1
    have hr' := hr i
    have ind : ∀ {x y z}, Indifferent (r i) x y → Indifferent (r i) y z →
        Indifferent (r i) x z := fun hxy hyz =>
      ⟨hr'.trans _ _ _ hxy.1 hyz.1, hr'.trans _ _ _ hyz.2 hxy.2⟩
    have isymm : ∀ {x y}, Indifferent (r i) x y → Indifferent (r i) y x := fun h => ⟨h.2, h.1⟩
    have irefl : ∀ x, Indifferent (r i) x x := fun x => ⟨hr'.refl x, hr'.refl x⟩
    -- every rejection is indifferent to the worst accepted proposal
    have hrej : ∀ j, Indifferent (r i) (fig91_1Terminal j false) (fig91_1Terminal w true) := by
      fin_cases i
      · obtain ⟨-, -, a, b, c'⟩ := h0
        intro j
        fin_cases j
        · exact isymm a
        · exact isymm (ind a b)
        · exact isymm (ind (ind a b) c')
      · obtain ⟨-, -, a, b, c'⟩ := h1
        intro j
        fin_cases j
        · exact isymm (ind (ind a b) c')
        · exact isymm (ind a b)
        · exact isymm a
    refine represents_of_canon hr' _ c (fun z => ?_) (fun z => ?_) (fun x y => ?_)
    · obtain ⟨j, b, rfl⟩ := fig91_1_terminal_cases z
      cases b
      · exact hrej j
      · exact irefl _
    · obtain ⟨j, b, rfl⟩ := fig91_1_terminal_cases z
      fin_cases i <;> cases b <;> fin_cases j <;> rfl
    · obtain ⟨j, b, rfl⟩ := fig91_1_terminal_cases x
      obtain ⟨j', b', rfl⟩ := fig91_1_terminal_cases y
      have key : ∀ k k' : Fin 3, r i (fig91_1Terminal k true) (fig91_1Terminal k' true) ↔
          (fig91_1Pay i k' true : ℝ) ≤ fig91_1Pay i k true := by
        intro k k'
        rw [Nat.cast_le]
        have st : ∀ {x y z}, Strict (r i) x y → Strict (r i) y z → Strict (r i) x z :=
          fun h1 h2 => ⟨hr'.trans _ _ _ h1.1 h2.1, fun h => h1.2 (hr'.trans _ _ _ h2.1 h)⟩
        fin_cases i
        · obtain ⟨s1, s2, -⟩ := h0
          have s3 := st s1 s2
          fin_cases k <;> fin_cases k' <;> first
            | exact iff_of_true (hr'.refl _) (by decide)
            | exact iff_of_true s1.1 (by decide)
            | exact iff_of_true s2.1 (by decide)
            | exact iff_of_true s3.1 (by decide)
            | exact iff_of_false s1.2 (by decide)
            | exact iff_of_false s2.2 (by decide)
            | exact iff_of_false s3.2 (by decide)
        · obtain ⟨s1, s2, -⟩ := h1
          have s3 := st s1 s2
          fin_cases k <;> fin_cases k' <;> first
            | exact iff_of_true (hr'.refl _) (by decide)
            | exact iff_of_true s1.1 (by decide)
            | exact iff_of_true s2.1 (by decide)
            | exact iff_of_true s3.1 (by decide)
            | exact iff_of_false s1.2 (by decide)
            | exact iff_of_false s2.2 (by decide)
            | exact iff_of_false s3.2 (by decide)
      cases b <;> cases b' <;> exact key _ _
  refine ⟨hrepr, fun i => ?_⟩
  funext z z'
  apply propext
  rw [hrepr i z z']
  rfl
/-! ### Strategies and Nash equilibria of Figure 91.1 (claim 6.1.h, Example 96.1) -/

theorem fig91_1_isNonterminal_iff {h : List (Fin 3 ⊕ Bool)} :
    fig91_1Form.IsNonterminal h ↔ h = [] ∨ ∃ j, h = [.inl j] := by
  rw [ExtensiveGameForm.isNonterminal_iff]
  constructor
  · rintro ⟨a, ha⟩
    have key : ∀ k ∈ fig91_1Histories, ∀ a, (∃ y ∈ fig91_1Histories, k ++ [a] = y) →
        k = [] ∨ ∃ j, k = [Sum.inl j] := by decide
    exact key h (ExtensiveGameForm.mem_ofList.mp (fig91_1Form.mem_of_append_mem h [a] ha)) a ha
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨.inl 0, by decide⟩
    · refine ⟨.inr true, ?_⟩
      change ∃ y ∈ fig91_1Histories, [Sum.inl j, Sum.inr true] = y
      revert j
      decide

theorem fig91_1_nonterminal_nil : fig91_1Form.IsNonterminal [] :=
  fig91_1_isNonterminal_iff.mpr (Or.inl rfl)

theorem fig91_1_nonterminal_single (j : Fin 3) : fig91_1Form.IsNonterminal [.inl j] :=
  fig91_1_isNonterminal_iff.mpr (Or.inr ⟨j, rfl⟩)

/-- Player 1's strategy in Figure 91.1 that proposes `(2 - j, j)`. -/
def fig91_1Proposal (j : Fin 3) : fig91_1Form.Strategy 0 :=
  fig91_1Form.ofChoice (fun _ => .inl j) fun h hh hp => by
    rcases fig91_1_isNonterminal_iff.mp hh with rfl | ⟨k, rfl⟩
    · change ∃ y ∈ fig91_1Histories, [Sum.inl j] = y
      revert j
      decide
    · exact absurd hp (by change (1 : Fin 2) ≠ 0; decide)

/-- The proposal `j` of a history `[(2 - j, j)]`. -/
def fig91_1Offer : List (Fin 3 ⊕ Bool) → Fin 3
  | [.inl j] => j
  | _ => 0

/-- Player 2's strategy in Figure 91.1 that answers the proposal `(2 - j, j)` with `r j`
(`true` = `y`). The book's triple `a₂b₂c₂` is `r = ![a₂, b₂, c₂]`. -/
def fig91_1Response (r : Fin 3 → Bool) : fig91_1Form.Strategy 1 :=
  fig91_1Form.ofChoice (fun h => .inr (r (fig91_1Offer h))) fun h hh hp => by
    rcases fig91_1_isNonterminal_iff.mp hh with rfl | ⟨k, rfl⟩
    · exact absurd hp (by change (0 : Fin 2) ≠ 1; decide)
    · change ∃ y ∈ fig91_1Histories, [Sum.inl k, Sum.inr (r k)] = y
      clear hh hp
      generalize r k = b
      revert k b
      decide

theorem fig91_1Proposal_bijective : Bijective fig91_1Proposal := by
  constructor
  · intro j j' h
    exact Sum.inl_injective (congrArg (fun σ : fig91_1Form.Strategy 0 =>
      (σ ⟨[], fig91_1_nonterminal_nil, rfl⟩).1) h)
  · intro σ
    have key : ∀ a, (∃ y ∈ fig91_1Histories, [a] = y) → ∃ j, a = Sum.inl j := by decide
    obtain ⟨j, hj⟩ := key _ (σ ⟨[], fig91_1_nonterminal_nil, rfl⟩).2
    refine ⟨j, fig91_1Form.strategy_ext fun k hk hp => ?_⟩
    rcases fig91_1_isNonterminal_iff.mp hk with rfl | ⟨l, rfl⟩
    · exact hj.symm
    · exact absurd hp (by change (1 : Fin 2) ≠ 0; decide)

theorem fig91_1Response_bijective : Bijective fig91_1Response := by
  constructor
  · intro r r' h
    funext j
    exact Sum.inr_injective (congrArg (fun σ : fig91_1Form.Strategy 1 =>
      (σ ⟨[.inl j], fig91_1_nonterminal_single j, rfl⟩).1) h)
  · intro τ
    have key : ∀ j a, (∃ y ∈ fig91_1Histories, [Sum.inl j] ++ [a] = y) →
        ∃ b, a = Sum.inr b := by decide
    choose b hb using fun j => key j _ (τ ⟨[.inl j], fig91_1_nonterminal_single j, rfl⟩).2
    refine ⟨b, fig91_1Form.strategy_ext fun k hk hp => ?_⟩
    rcases fig91_1_isNonterminal_iff.mp hk with rfl | ⟨l, rfl⟩
    · exact absurd hp (by change (0 : Fin 2) ≠ 1; decide)
    · exact (hb l).symm

/-- **Claim** (O&R, §6.1.2, p. 92). In Figure 91.1 player 1's strategies correspond to her
three proposals and player 2's strategies to the triples `a₂b₂c₂` of answers after `(2, 0)`,
`(1, 1)` and `(0, 2)`: both correspondences are bijections, so the players have 3 and 8
strategies. -/
theorem claim_6_1_h :
    Bijective fig91_1Proposal ∧ Bijective fig91_1Response ∧
      Nat.card (fig91_1Form.Strategy 0) = 3 ∧ Nat.card (fig91_1Form.Strategy 1) = 8 := by
  refine ⟨fig91_1Proposal_bijective, fig91_1Response_bijective, ?_, ?_⟩
  · rw [← Nat.card_congr (Equiv.ofBijective _ fig91_1Proposal_bijective)]
    simp
  · rw [← Nat.card_congr (Equiv.ofBijective _ fig91_1Response_bijective)]
    simp

/-- Every strategy profile of Figure 91.1 is `(proposal j, answers r)`. -/
theorem fig91_1_profile_cases (s : Profile fig91_1Form.Strategy) :
    ∃ j r, s = prof2 (fig91_1Proposal j) (fig91_1Response r) := by
  obtain ⟨j, hj⟩ := fig91_1Proposal_bijective.2 (s 0)
  obtain ⟨r, hr⟩ := fig91_1Response_bijective.2 (s 1)
  exact ⟨j, r, by rw [hj, hr]; exact eq_prof2 s⟩

/-- The outcome of `(proposal j, answers r)` is `((2 - j, j), r j)`. -/
theorem fig91_1_outcome (j : Fin 3) (r : Fin 3 → Bool) :
    fig91_1Form.outcome (prof2 (fig91_1Proposal j) (fig91_1Response r)) =
      fig91_1Terminal j (r j) := by
  refine fig91_1Form.outcome_eq_of_playFrom _ (n := 2) ?_ _
  rw [ExtensiveGameForm.playFrom_succ, ExtensiveGameForm.playFrom_succ,
    ExtensiveGameForm.playFrom_zero, fig91_1Form.step_of_isNonterminal _ fig91_1_nonterminal_nil]
  change fig91_1Form.step _ [Sum.inl j] = _
  rw [fig91_1Form.step_of_isNonterminal _ (fig91_1_nonterminal_single j)]
  rfl

/-- The strategic form of Figure 91.1 in numbers: `(j, r) ≿'ᵢ (j', r')` iff player `i` receives
at least as many objects under `(j, r)`. -/
theorem fig91_1_pref_iff (i : Fin 2) (j j' : Fin 3) (r r' : Fin 3 → Bool) :
    fig91_1Game.strategicForm.pref i (prof2 (fig91_1Proposal j) (fig91_1Response r))
        (prof2 (fig91_1Proposal j') (fig91_1Response r')) ↔
      fig91_1Pay i j' (r' j') ≤ fig91_1Pay i j (r j) := by
  change ((fig91_1Payoff i (fig91_1Form.outcome _).1 : ℝ)) ≤
    fig91_1Payoff i (fig91_1Form.outcome _).1 ↔ _
  rw [fig91_1_outcome, fig91_1_outcome, Nat.cast_le]
  rfl

/-- The nine Nash equilibria of Example 96.1, as `(j, r)`: `((2,0),yyy)`, `((2,0),yyn)`,
`((2,0),yny)`, `((2,0),ynn)`, `((1,1),nyy)`, `((1,1),nyn)`, `((0,2),nny)`, `((2,0),nny)`,
`((2,0),nnn)`. -/
def fig91_1NashList : List (Fin 3 × (Fin 3 → Bool)) :=
  [(0, ![true, true, true]), (0, ![true, true, false]), (0, ![true, false, true]),
    (0, ![true, false, false]), (1, ![false, true, true]), (1, ![false, true, false]),
    (2, ![false, false, true]), (0, ![false, false, true]), (0, ![false, false, false])]

/-- **Example 96.1** (O&R, p. 96). The Nash equilibria of the game of Figure 91.1 are exactly
the nine profiles listed in the book. -/
theorem example_96_1 (j : Fin 3) (r : Fin 3 → Bool) :
    fig91_1Game.IsNashEquilibrium (prof2 (fig91_1Proposal j) (fig91_1Response r)) ↔
      (j, r) ∈ fig91_1NashList := by
  rw [ExtensiveGame.claim_6_1_l, StrategicGame.isNashEquilibrium_prof2_iff]
  have e0 := (fig91_1Proposal_bijective.2.forall (p := fun x' =>
    fig91_1Game.strategicForm.pref 0 (prof2 (fig91_1Proposal j) (fig91_1Response r))
      (prof2 x' (fig91_1Response r))))
  have e1 := (fig91_1Response_bijective.2.forall (p := fun y' =>
    fig91_1Game.strategicForm.pref 1 (prof2 (fig91_1Proposal j) (fig91_1Response r))
      (prof2 (fig91_1Proposal j) y')))
  rw [e0, e1]
  simp only [fig91_1_pref_iff]
  clear e0 e1
  revert j r
  decide

/-- **Example 96.1** (O&R, p. 96), all profiles: a profile is a Nash equilibrium iff it is one
of the nine listed. -/
theorem example_96_1_profiles (s : Profile fig91_1Form.Strategy) :
    fig91_1Game.IsNashEquilibrium s ↔
      ∃ p ∈ fig91_1NashList, s = prof2 (fig91_1Proposal p.1) (fig91_1Response p.2) := by
  obtain ⟨j, r, rfl⟩ := fig91_1_profile_cases s
  rw [example_96_1]
  constructor
  · exact fun h => ⟨(j, r), h, rfl⟩
  · rintro ⟨⟨j', r'⟩, hp, e⟩
    have hj : fig91_1Proposal j = fig91_1Proposal j' := by
      simpa using congrFun e 0
    have hr : fig91_1Response r = fig91_1Response r' := by
      simpa using congrFun e 1
    rw [fig91_1Proposal_bijective.1 hj, fig91_1Response_bijective.1 hr]
    exact hp

/-- **Example 96.1** (O&R, p. 96). The divisions of the objects in the nine equilibria: the
first four give `(2, 0)`, the next two `(1, 1)`, the next one `(0, 2)` and the last two
`(0, 0)`. -/
theorem example_96_1_divisions :
    fig91_1NashList.map (fun p => (fig91_1Pay 0 p.1 (p.2 p.1), fig91_1Pay 1 p.1 (p.2 p.1))) =
      [(2, 0), (2, 0), (2, 0), (2, 0), (1, 1), (1, 1), (0, 2), (0, 0), (0, 0)] := by
  decide

/-- **Claim** (O&R, §6.1.3, pp. 96-97). All the Nash equilibria of Figure 91.1 except
`((2, 0), yyy)` and `((1, 1), nyy)` involve player 2 rejecting a proposal that gives him at
least one object, while those two accept every such proposal. (That these seven are not
subgame perfect is part of `claim_6_2_c`, §6.2.) -/
theorem claim_6_1_u :
    (∀ p ∈ fig91_1NashList, p ≠ (0, ![true, true, true]) → p ≠ (1, ![false, true, true]) →
      ∃ k : Fin 3, 1 ≤ k.val ∧ p.2 k = false) ∧
    (∀ k : Fin 3, 1 ≤ k.val → ![true, true, true] k = true ∧ ![false, true, true] k = true) := by
  decide

/-! ### Figure 93.1: strategies, reduced strategies and the strategic form (Figure 96.1) -/

/-- A condition on all initial segments `(p, a)` of `h` is a condition on the `(h₁…hₙ, hₙ₊₁)`
for `n < length h`. -/
theorem forall_prefix_concat_iff {h : List A} {Q : List A → A → Prop} :
    (∀ p a, p ++ [a] <+: h → Q p a) ↔ ∀ n (hn : n < h.length), Q (h.take n) h[n] := by
  constructor
  · intro H n hn
    refine H _ _ ?_
    rw [List.take_append_getElem hn]
    exact List.take_prefix _ _
  · rintro H p a ⟨t, rfl⟩
    have := H p.length (by simp)
    simpa using this

/-- The histories of Figure 93.1, with the actions coded `A = 0`, `B = 1`, `C = 2`, `D = 3`,
`E = 4`, `F = 5`. -/
def fig93_1Histories : List (List (Fin 6)) :=
  [[], [0], [1], [0, 2], [0, 3], [0, 2, 4], [0, 2, 5]]

/-- The player function of Figure 93.1: player 2 (`1`) moves after `A`, player 1 (`0`) at `∅`
and after `(A, C)`. -/
def fig93_1Player : List (Fin 6) → Fin 2
  | [_] => 1
  | _ => 0

/-- The game form of Figure 93.1 (player 1 moves both before and after player 2). -/
abbrev fig93_1Form : ExtensiveGameForm (Fin 2) (Fin 6) :=
  ExtensiveGameForm.ofList fig93_1Histories (by decide) (by decide) fig93_1Player

/-- The outcome labels of Figure 93.1: `a = 0` after `(A, C, E)`, `b = 1` after `(A, C, F)`,
`c = 2` after `(A, D)` and `d = 3` after `B`. -/
def fig93_1Label (z : ActionSeq (Fin 6)) : Fin 4 :=
  Sum.elim (fun k => if k = [0, 2, 4] then 0 else if k = [0, 2, 5] then 1 else
    if k = [0, 3] then 2 else 3) (fun _ => 3) z

/-- The game of Figure 93.1 in which the players' preferences over the outcomes `a, b, c, d`
are the arbitrary preference relations `r i` on `Fin 4`. -/
abbrev fig93_1Game (r : Fin 2 → Fin 4 → Fin 4 → Prop) (hr : ∀ i, IsPreference (r i)) :
    ExtensiveGame (Fin 2) (Fin 6) where
  form := fig93_1Form
  pref i z z' := r i (fig93_1Label z.1) (fig93_1Label z'.1)
  isPreference i := (claim_2_1_b (fun z : fig93_1Form.Terminal => fig93_1Label z.1) (hr i)).1

theorem fig93_1_isNonterminal_iff {h : List (Fin 6)} :
    fig93_1Form.IsNonterminal h ↔ h = [] ∨ h = [0] ∨ h = [0, 2] := by
  rw [ExtensiveGameForm.isNonterminal_iff]
  constructor
  · rintro ⟨a, ha⟩
    have key : ∀ k ∈ fig93_1Histories, ∀ a, (∃ y ∈ fig93_1Histories, k ++ [a] = y) →
        k = [] ∨ k = [0] ∨ k = [0, 2] := by decide
    exact key h (ExtensiveGameForm.mem_ofList.mp (fig93_1Form.mem_of_append_mem h [a] ha)) a ha
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨4, by decide⟩

/-- Player 1's strategy in Figure 93.1 choosing `A` (if `x`) or `B` at `∅`, and `E` (if `y`)
or `F` after `(A, C)`: `AE, AF, BE, BF` are `(true, true), (true, false), (false, true),
(false, false)`. -/
def fig93_1Strat1 (x y : Bool) : fig93_1Form.Strategy 0 :=
  fig93_1Form.ofChoice (fun h => if h = [] then (if x then 0 else 1) else (if y then 4 else 5))
    fun h hh hp => by
      rcases fig93_1_isNonterminal_iff.mp hh with rfl | rfl | rfl
      · revert x y
        decide
      · exact absurd hp (by decide)
      · revert x y
        decide

/-- Player 2's strategy in Figure 93.1 choosing `C` (if `c`) or `D` after `A`. -/
def fig93_1Strat2 (c : Bool) : fig93_1Form.Strategy 1 :=
  fig93_1Form.ofChoice (fun _ => if c then 2 else 3) fun h hh hp => by
    rcases fig93_1_isNonterminal_iff.mp hh with rfl | rfl | rfl
    · exact absurd hp (by decide)
    · revert c
      decide
    · exact absurd hp (by decide)

theorem fig93_1_mem_actionSet {h : List (Fin 6)} {a : Fin 6} :
    a ∈ fig93_1Form.actionSet h ↔ ∃ k ∈ fig93_1Histories, h ++ [a] = k := Iff.rfl

theorem fig93_1_nt_nil : fig93_1Form.IsNonterminal [] :=
  fig93_1_isNonterminal_iff.mpr (Or.inl rfl)

theorem fig93_1_nt_A : fig93_1Form.IsNonterminal [0] :=
  fig93_1_isNonterminal_iff.mpr (Or.inr (Or.inl rfl))

theorem fig93_1_nt_AC : fig93_1Form.IsNonterminal [0, 2] :=
  fig93_1_isNonterminal_iff.mpr (Or.inr (Or.inr rfl))

theorem fig93_1Strat1_bijective : Bijective fun p : Bool × Bool => fig93_1Strat1 p.1 p.2 := by
  constructor
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    have h1 := congrArg (fun σ : fig93_1Form.Strategy 0 => (σ ⟨[], fig93_1_nt_nil, rfl⟩).1) h
    have h2 := congrArg (fun σ : fig93_1Form.Strategy 0 => (σ ⟨[0, 2], fig93_1_nt_AC, rfl⟩).1) h
    clear h
    revert h1 h2
    simp only [fig93_1Strat1, ExtensiveGameForm.ofChoice]
    revert x y x' y'
    decide
  · intro σ
    have key0 : ∀ a, (∃ y ∈ fig93_1Histories, [] ++ [a] = y) → a = 0 ∨ a = 1 := by decide
    have key1 : ∀ a, (∃ y ∈ fig93_1Histories, [0, 2] ++ [a] = y) → a = 4 ∨ a = 5 := by decide
    obtain ⟨x, hx⟩ : ∃ x : Bool, (σ ⟨[], fig93_1_nt_nil, rfl⟩).1 = if x then 0 else 1 := by
      rcases key0 _ (σ ⟨[], fig93_1_nt_nil, rfl⟩).2 with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    obtain ⟨y, hy⟩ : ∃ y : Bool, (σ ⟨[0, 2], fig93_1_nt_AC, rfl⟩).1 = if y then 4 else 5 := by
      rcases key1 _ (σ ⟨[0, 2], fig93_1_nt_AC, rfl⟩).2 with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    refine ⟨(x, y), fig93_1Form.strategy_ext fun k hk hp => ?_⟩
    rcases fig93_1_isNonterminal_iff.mp hk with rfl | rfl | rfl
    · exact hx.symm
    · exact absurd hp (by decide)
    · exact hy.symm

theorem fig93_1Strat2_bijective : Bijective fig93_1Strat2 := by
  constructor
  · intro c c' h
    have h1 := congrArg (fun σ : fig93_1Form.Strategy 1 => (σ ⟨[0], fig93_1_nt_A, rfl⟩).1) h
    clear h
    revert h1
    simp only [fig93_1Strat2, ExtensiveGameForm.ofChoice]
    revert c c'
    decide
  · intro τ
    have key : ∀ a, (∃ y ∈ fig93_1Histories, [0] ++ [a] = y) → a = 2 ∨ a = 3 := by decide
    obtain ⟨c, hc⟩ : ∃ c : Bool, (τ ⟨[0], fig93_1_nt_A, rfl⟩).1 = if c then 2 else 3 := by
      rcases key _ (τ ⟨[0], fig93_1_nt_A, rfl⟩).2 with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    refine ⟨c, fig93_1Form.strategy_ext fun k hk hp => ?_⟩
    rcases fig93_1_isNonterminal_iff.mp hk with rfl | rfl | rfl
    · exact absurd hp (by decide)
    · exact hc.symm
    · exact absurd hp (by decide)

/-- **Claim** (O&R, §6.1.2, pp. 92-93). In Figure 93.1 player 1 has exactly four strategies,
`AE`, `AF`, `BE` and `BF`: a strategy specifies an action after `(A, C)` even when it chooses
`B` at the start (`BE ≠ BF`); player 2 has two, `C` and `D`. -/
theorem claim_6_1_i :
    Bijective (fun p : Bool × Bool => fig93_1Strat1 p.1 p.2) ∧
      Nat.card (fig93_1Form.Strategy 0) = 4 ∧ fig93_1Strat1 false true ≠ fig93_1Strat1 false false ∧
      Bijective fig93_1Strat2 ∧ Nat.card (fig93_1Form.Strategy 1) = 2 := by
  refine ⟨fig93_1Strat1_bijective, ?_, fun h => ?_, fig93_1Strat2_bijective, ?_⟩
  · rw [← Nat.card_congr (Equiv.ofBijective _ fig93_1Strat1_bijective)]
    simp
  · have := fig93_1Strat1_bijective.1 (a₁ := (false, true)) (a₂ := (false, false)) h
    simp at this
  · rw [← Nat.card_congr (Equiv.ofBijective _ fig93_1Strat2_bijective)]
    simp

/-- The terminal history reached under `(x y, c)` in Figure 93.1. -/
def fig93_1Path (x y c : Bool) : List (Fin 6) :=
  if x then (if c then [0, 2, if y then 4 else 5] else [0, 3]) else [1]

theorem fig93_1Path_isFiniteTerminal (x y c : Bool) :
    fig93_1Form.IsFiniteTerminal (fig93_1Path x y c) := by
  refine ⟨?_, fun a => ?_⟩
  · change ∃ k ∈ fig93_1Histories, fig93_1Path x y c = k
    revert x y c
    decide
  · change ¬∃ k ∈ fig93_1Histories, fig93_1Path x y c ++ [a] = k
    revert x y c a
    decide

/-- The outcome of `(x y, c)` in Figure 93.1. -/
theorem fig93_1_outcome (x y c : Bool) :
    fig93_1Form.outcome (prof2 (fig93_1Strat1 x y) (fig93_1Strat2 c)) =
      ⟨.inl (fig93_1Path x y c), fig93_1Path_isFiniteTerminal x y c⟩ := by
  apply fig93_1Form.outcome_eq_of_isOutcome
  intro j hj
  cases x <;> cases y <;> cases c <;>
    simp only [fig93_1Path, Bool.false_eq_true, ↓reduceIte, List.length_cons,
      List.length_nil] at hj <;> interval_cases j <;>
    exact ⟨fig93_1_isNonterminal_iff.mpr (by decide), rfl⟩

/-- The strategic form of Figure 93.1 in terms of the outcome labels: rows `AE, AF, BE, BF`,
columns `C, D` (`fig96_1Table x y c`). -/
def fig96_1Table (x y c : Bool) : Fin 4 :=
  if x then (if c then (if y then 0 else 1) else 2) else 3

/-- **Figure 96.1** (O&R, p. 96), left: the strategic form of Figure 93.1. `AE: a, c`;
`AF: b, c`; `BE: d, d`; `BF: d, d`. -/
theorem figure_96_1 (x y c : Bool) :
    fig93_1Label (fig93_1Form.outcome (prof2 (fig93_1Strat1 x y) (fig93_1Strat2 c))).1 =
      fig96_1Table x y c := by
  rw [fig93_1_outcome]
  revert x y c
  decide

theorem fig93_1_pref_iff (r : Fin 2 → Fin 4 → Fin 4 → Prop) (hr : ∀ i, IsPreference (r i))
    (i : Fin 2) (x y c x' y' c' : Bool) :
    (fig93_1Game r hr).strategicForm.pref i (prof2 (fig93_1Strat1 x y) (fig93_1Strat2 c))
        (prof2 (fig93_1Strat1 x' y') (fig93_1Strat2 c')) ↔
      r i (fig96_1Table x y c) (fig96_1Table x' y' c') := by
  change r i (fig93_1Label (fig93_1Form.outcome _).1) (fig93_1Label (fig93_1Form.outcome _).1) ↔ _
  rw [figure_96_1, figure_96_1]

/-! #### Reduced strategies of Figure 93.1 (claim 6.1.p) -/

/-- The reduced strategy `{∅ ↦ B}` of player 1 in Figure 93.1. -/
def fig93_1RedB : List (Fin 6) → Option (Fin 6) := fun h => if h = [] then some 1 else none

/-- The reduced strategy `{∅ ↦ A, (A, C) ↦ e}` of player 1 in Figure 93.1 (`e = E` or `F`). -/
def fig93_1RedA (e : Fin 6) : List (Fin 6) → Option (Fin 6) := fun h =>
  if h = [] then some 0 else if h = [0, 2] then some e else none

theorem fig93_1_isReducedStrategy_redB : fig93_1Form.IsReducedStrategy 0 fig93_1RedB := by
  refine ⟨fun h a ha => ?_, fun h hh hp => ?_⟩
  · unfold fig93_1RedB at ha
    split_ifs at ha with h1
    cases ha
    subst h1
    exact ⟨fig93_1_nt_nil, rfl, fig93_1_mem_actionSet.mpr (by decide)⟩
  · rw [forall_prefix_concat_iff]
    rcases fig93_1_isNonterminal_iff.mp hh with rfl | rfl | rfl
    · decide
    · exact absurd hp (by decide)
    · decide

theorem fig93_1_isReducedStrategy_redA {e : Fin 6} (he : e = 4 ∨ e = 5) :
    fig93_1Form.IsReducedStrategy 0 (fig93_1RedA e) := by
  refine ⟨fun h a ha => ?_, fun h hh hp => ?_⟩
  · unfold fig93_1RedA at ha
    split_ifs at ha with h1 h2
    · cases ha
      subst h1
      exact ⟨fig93_1_nt_nil, rfl, fig93_1_mem_actionSet.mpr (by decide)⟩
    · cases ha
      subst h2
      refine ⟨fig93_1_nt_AC, rfl, fig93_1_mem_actionSet.mpr ?_⟩
      rcases he with rfl | rfl <;> decide
  · rw [forall_prefix_concat_iff]
    rcases fig93_1_isNonterminal_iff.mp hh with rfl | rfl | rfl
    · revert e
      decide
    · exact absurd hp (by decide)
    · revert e
      decide

/-- **Claim** (O&R, §6.1.3, p. 94). In Figure 93.1 player 1 has exactly three reduced
strategies: `{∅ ↦ B}` (domain `{∅}`), `{∅ ↦ A, (A, C) ↦ E}` and `{∅ ↦ A, (A, C) ↦ F}`
(domain `{∅, (A, C)}`). `BE` and `BF` both reduce to the first, `AE` and `AF` to the others. -/
theorem claim_6_1_p :
    (∀ ρ : fig93_1Form.ReducedStrategy 0,
      ρ.1 = fig93_1RedB ∨ ρ.1 = fig93_1RedA 4 ∨ ρ.1 = fig93_1RedA 5) ∧
    fig93_1Form.IsReducedStrategy 0 fig93_1RedB ∧ fig93_1Form.IsReducedStrategy 0 (fig93_1RedA 4) ∧
    fig93_1Form.IsReducedStrategy 0 (fig93_1RedA 5) ∧
    fig93_1RedB ≠ fig93_1RedA 4 ∧ fig93_1RedB ≠ fig93_1RedA 5 ∧ fig93_1RedA 4 ≠ fig93_1RedA 5 ∧
    (∀ y, (fig93_1Form.reduce (fig93_1Strat1 false y)).1 = fig93_1RedB) ∧
    (fig93_1Form.reduce (fig93_1Strat1 true true)).1 = fig93_1RedA 4 ∧
    (fig93_1Form.reduce (fig93_1Strat1 true false)).1 = fig93_1RedA 5 := by
  have hclass : ∀ ρ : fig93_1Form.ReducedStrategy 0,
      ρ.1 = fig93_1RedB ∨ ρ.1 = fig93_1RedA 4 ∨ ρ.1 = fig93_1RedA 5 := by
    intro ρ
    have hnone : ∀ h, h ≠ [] → h ≠ [0, 2] → ρ.1 h = none := by
      intro h h1 h2
      by_contra hc
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hc
      obtain ⟨hh, hp, -⟩ := ρ.2.1 h a ha
      rcases fig93_1_isNonterminal_iff.mp hh with rfl | rfl | rfl
      · exact h1 rfl
      · exact absurd hp (by decide)
      · exact h2 rfl
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp ((ρ.2.2 [] fig93_1_nt_nil rfl).mpr
      fun p b hpb => absurd hpb.length_le (by simp))
    have hAC := ρ.2.2 [0, 2] fig93_1_nt_AC rfl
    rw [forall_prefix_concat_iff] at hAC
    have hAC' : ρ.1 [0, 2] ≠ none ↔ ρ.1 [] = some 0 := by
      rw [hAC]
      constructor
      · intro H
        exact H 0 (by decide) rfl
      · intro H n hn hp
        simp only [List.length_cons, List.length_nil] at hn
        interval_cases n
        · exact H
        · exact absurd hp (by decide)
    have key0 : ∀ a, (∃ y ∈ fig93_1Histories, [] ++ [a] = y) → a = 0 ∨ a = 1 := by decide
    have key1 : ∀ a, (∃ y ∈ fig93_1Histories, [0, 2] ++ [a] = y) → a = 4 ∨ a = 5 := by decide
    rcases key0 a (ρ.2.1 [] a ha).2.2 with rfl | rfl
    · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp (hAC'.mpr ha)
      have hval : ρ.1 = fig93_1RedA e := by
        funext h
        by_cases h1 : h = []
        · subst h1
          rw [ha]
          rfl
        · by_cases h2 : h = [0, 2]
          · subst h2
            rw [he]
            rfl
          · rw [hnone h h1 h2]
            simp [fig93_1RedA, h1, h2]
      rcases key1 e (ρ.2.1 [0, 2] e he).2.2 with rfl | rfl
      · exact Or.inr (Or.inl hval)
      · exact Or.inr (Or.inr hval)
    · have hAC0 : ρ.1 [0, 2] = none := by
        by_contra hc
        rw [hAC'.mp hc] at ha
        exact absurd ha (by decide)
      left
      funext h
      by_cases h1 : h = []
      · subst h1
        rw [ha]
        rfl
      · by_cases h2 : h = [0, 2]
        · subst h2
          rw [hAC0]
          rfl
        · rw [hnone h h1 h2]
          simp [fig93_1RedB, h1]
  have hnil : ∀ x y, (fig93_1Form.reduce (fig93_1Strat1 x y)).1 [] = some (if x then 0 else 1) :=
    fun x y => (fig93_1Form.reduceFn_eq_some _).mpr
      ⟨fig93_1_nt_nil, rfl, ExtensiveGameForm.isConsistent_nil _, rfl⟩
  have hAC : ∀ y, (fig93_1Form.reduce (fig93_1Strat1 true y)).1 [0, 2] =
      some (if y then 4 else 5) := by
    intro y
    refine (fig93_1Form.reduceFn_eq_some _).mpr ⟨fig93_1_nt_AC, rfl, ?_, rfl⟩
    unfold ExtensiveGameForm.IsConsistent
    rw [forall_prefix_concat_iff]
    intro n hn hp hi
    simp only [List.length_cons, List.length_nil] at hn
    interval_cases n
    · rfl
    · exact absurd hi (by decide)
  refine ⟨hclass, fig93_1_isReducedStrategy_redB, fig93_1_isReducedStrategy_redA (Or.inl rfl),
    fig93_1_isReducedStrategy_redA (Or.inr rfl), fun h => ?_, fun h => ?_, fun h => ?_,
    fun y => ?_, ?_, ?_⟩
  · exact absurd (congrFun h []) (by decide)
  · exact absurd (congrFun h []) (by decide)
  · exact absurd (congrFun h [0, 2]) (by decide)
  · rcases hclass (fig93_1Form.reduce (fig93_1Strat1 false y)) with h | h | h
    · exact h
    · exact absurd ((hnil false y).symm.trans (congrFun h [])) (by decide)
    · exact absurd ((hnil false y).symm.trans (congrFun h [])) (by decide)
  · rcases hclass (fig93_1Form.reduce (fig93_1Strat1 true true)) with h | h | h
    · exact absurd ((hnil true true).symm.trans (congrFun h [])) (by decide)
    · exact h
    · exact absurd ((hAC true).symm.trans (congrFun h [0, 2])) (by decide)
  · rcases hclass (fig93_1Form.reduce (fig93_1Strat1 true false)) with h | h | h
    · exact absurd ((hnil true false).symm.trans (congrFun h [])) (by decide)
    · exact absurd ((hAC false).symm.trans (congrFun h [0, 2])) (by decide)
    · exact h

/-! #### Equivalent strategies and the reduced strategic form of Figure 93.1 (claims 6.1.q, s) -/

/-- The strategic form of the game of Figure 93.1 with preferences `r` over `a, b, c, d`. -/
abbrev fig93_1Strategic (r : Fin 2 → Fin 4 → Fin 4 → Prop) (hr : ∀ i, IsPreference (r i)) :
    StrategicGame (Fin 2) fig93_1Form.Strategy :=
  (fig93_1Game r hr).strategicForm

/-- Representative sets for Figure 93.1: `T₀` for player 1 and all strategies of player 2. -/
def fig93_1Reps (T₀ : Set (fig93_1Form.Strategy 0)) : ∀ i, Set (fig93_1Form.Strategy i) :=
  prof2 (B := fun i => Set (fig93_1Form.Strategy i)) T₀ Set.univ

variable (r : Fin 2 → Fin 4 → Fin 4 → Prop) (hr : ∀ i, IsPreference (r i))

/-- Player 1's strategies `x y` and `x' y'` in Figure 93.1 are equivalent iff the two rows of
Figure 96.1 are indifferent for both players in each column. -/
theorem fig93_1_equiv1_iff (x y x' y' : Bool) :
    IsEquivalentStrategy (fig93_1Strategic r hr) 0 (fig93_1Strat1 x y) (fig93_1Strat1 x' y') ↔
      ∀ c j, Indifferent (r j) (fig96_1Table x y c) (fig96_1Table x' y' c) := by
  rw [isEquivalentStrategy_zero_iff]
  constructor
  · intro h c j
    have h' := h (fig93_1Strat2 c) j
    exact ⟨(fig93_1_pref_iff r hr j _ _ _ _ _ _).mp h'.1,
      (fig93_1_pref_iff r hr j _ _ _ _ _ _).mp h'.2⟩
  · intro h τ j
    obtain ⟨c, rfl⟩ := fig93_1Strat2_bijective.2 τ
    exact ⟨(fig93_1_pref_iff r hr j _ _ _ _ _ _).mpr (h c j).1,
      (fig93_1_pref_iff r hr j _ _ _ _ _ _).mpr (h c j).2⟩

/-- Player 2's strategies `c` and `c'` in Figure 93.1 are equivalent iff the two columns of
Figure 96.1 are indifferent for both players in each row. -/
theorem fig93_1_equiv2_iff (c c' : Bool) :
    IsEquivalentStrategy (fig93_1Strategic r hr) 1 (fig93_1Strat2 c) (fig93_1Strat2 c') ↔
      ∀ x y j, Indifferent (r j) (fig96_1Table x y c) (fig96_1Table x y c') := by
  rw [isEquivalentStrategy_one_iff]
  constructor
  · intro h x y j
    have h' := h (fig93_1Strat1 x y) j
    exact ⟨(fig93_1_pref_iff r hr j _ _ _ _ _ _).mp h'.1,
      (fig93_1_pref_iff r hr j _ _ _ _ _ _).mp h'.2⟩
  · intro h σ j
    obtain ⟨⟨x, y⟩, rfl⟩ := fig93_1Strat1_bijective.2 σ
    exact ⟨(fig93_1_pref_iff r hr j _ _ _ _ _ _).mpr (h x y j).1,
      (fig93_1_pref_iff r hr j _ _ _ _ _ _).mpr (h x y j).2⟩

/-- `BE` and `BF` are always equivalent (both give `d` against `C` and `D`). -/
theorem fig93_1_BE_equiv_BF :
    IsEquivalentStrategy (fig93_1Strategic r hr) 0 (fig93_1Strat1 false true)
      (fig93_1Strat1 false false) :=
  (fig93_1_equiv1_iff r hr _ _ _ _).mpr fun _ j => ⟨(hr j).refl 3, (hr j).refl 3⟩

/-- **Claim** (O&R, §6.1.3, p. 95). Reduced strategies may still be redundant: in Figure 93.1
the strategies `AE` and `AF` are equivalent (Definition 95.1: same payoffs for all players
against every strategy of player 2) iff every player is indifferent between `a` and `b`
(the book's "`a = b`"), although they are different reduced strategies and give different
outcomes against `C`. -/
theorem claim_6_1_q :
    (IsEquivalentStrategy (fig93_1Strategic r hr) 0 (fig93_1Strat1 true true)
        (fig93_1Strat1 true false) ↔ ∀ j, Indifferent (r j) 0 1) ∧
      fig93_1Form.reduce (fig93_1Strat1 true true) ≠ fig93_1Form.reduce (fig93_1Strat1 true false) ∧
      fig93_1Form.outcome (prof2 (fig93_1Strat1 true true) (fig93_1Strat2 true)) ≠
        fig93_1Form.outcome (prof2 (fig93_1Strat1 true false) (fig93_1Strat2 true)) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [fig93_1_equiv1_iff]
    constructor
    · intro h j
      exact h true j
    · intro h c j
      cases c
      · exact ⟨(hr j).refl 2, (hr j).refl 2⟩
      · exact h j
  · have h1 := congrArg Subtype.val h
    rw [claim_6_1_p.2.2.2.2.2.2.2.2.1, claim_6_1_p.2.2.2.2.2.2.2.2.2] at h1
    exact claim_6_1_p.2.2.2.2.2.2.1 h1
  · have h1 := congrArg (fun z : fig93_1Form.Terminal => fig93_1Label z.1) h
    simp only [figure_96_1] at h1
    exact absurd h1 (by decide)

/-- **Claim** (O&R, §6.1.3, pp. 95-96) with **Figure 96.1**. The strategic form of
Figure 93.1 is the table `fig96_1Table` (rows `AE, AF, BE, BF`, columns `C, D`); `BE` and `BF`
are always equivalent; when no two of `AE`, `AF`, `BE` are equivalent and `C`, `D` are not,
the rows `AE, AF, B` (with `B = BE`) and both columns form a reduced strategic form (Figure 96.1,
right); and if `AE` and `AF` are equivalent (`a ∼ⱼ b` for all `j`, `claim_6_1_q`) player 1 has
only two actions, `AE` and `B`. -/
theorem claim_6_1_s :
    (∀ x y c, fig93_1Label
      (fig93_1Form.outcome (prof2 (fig93_1Strat1 x y) (fig93_1Strat2 c))).1 =
        fig96_1Table x y c) ∧
    IsEquivalentStrategy (fig93_1Strategic r hr) 0 (fig93_1Strat1 false true)
      (fig93_1Strat1 false false) ∧
    (¬IsEquivalentStrategy (fig93_1Strategic r hr) 0 (fig93_1Strat1 true true)
        (fig93_1Strat1 true false) →
      ¬IsEquivalentStrategy (fig93_1Strategic r hr) 0 (fig93_1Strat1 true true)
        (fig93_1Strat1 false true) →
      ¬IsEquivalentStrategy (fig93_1Strategic r hr) 0 (fig93_1Strat1 true false)
        (fig93_1Strat1 false true) →
      ¬IsEquivalentStrategy (fig93_1Strategic r hr) 1 (fig93_1Strat2 true) (fig93_1Strat2 false) →
      IsRepresentativeSet (fig93_1Strategic r hr) (fig93_1Reps
        {fig93_1Strat1 true true, fig93_1Strat1 true false, fig93_1Strat1 false true})) ∧
    (IsEquivalentStrategy (fig93_1Strategic r hr) 0 (fig93_1Strat1 true true)
        (fig93_1Strat1 true false) →
      ¬IsEquivalentStrategy (fig93_1Strategic r hr) 0 (fig93_1Strat1 true true)
        (fig93_1Strat1 false true) →
      ¬IsEquivalentStrategy (fig93_1Strategic r hr) 1 (fig93_1Strat2 true) (fig93_1Strat2 false) →
      IsRepresentativeSet (fig93_1Strategic r hr) (fig93_1Reps
        {fig93_1Strat1 true true, fig93_1Strat1 false true})) := by
  have E0 := isEquivalentStrategy_equivalence (fig93_1Strategic r hr) 0
  have E1 := isEquivalentStrategy_equivalence (fig93_1Strategic r hr) 1
  have hBF := fig93_1_BE_equiv_BF r hr
  -- player 2: all strategies are representatives when `C` and `D` are not equivalent
  have hp2 : ¬IsEquivalentStrategy (fig93_1Strategic r hr) 1 (fig93_1Strat2 true)
      (fig93_1Strat2 false) → ∀ y y' : fig93_1Form.Strategy 1,
      IsEquivalentStrategy (fig93_1Strategic r hr) 1 y y' → y = y' := by
    intro hCD y y' hyy'
    obtain ⟨c, rfl⟩ := fig93_1Strat2_bijective.2 y
    obtain ⟨c', rfl⟩ := fig93_1Strat2_bijective.2 y'
    cases c <;> cases c'
    · rfl
    · exact absurd (E1.symm hyy') hCD
    · exact absurd hyy' hCD
    · rfl
  refine ⟨figure_96_1, hBF, fun h1 h2 h3 hCD => ?_, fun h1 h2 hCD => ?_⟩
  · apply isRepresentativeSet_of
    · intro i x
      fin_cases i
      · obtain ⟨⟨a, b⟩, rfl⟩ := fig93_1Strat1_bijective.2 x
        cases a <;> cases b
        · exact ⟨fig93_1Strat1 false true, by simp [fig93_1Reps], E0.symm hBF⟩
        · exact ⟨fig93_1Strat1 false true, by simp [fig93_1Reps], E0.refl _⟩
        · exact ⟨fig93_1Strat1 true false, by simp [fig93_1Reps], E0.refl _⟩
        · exact ⟨fig93_1Strat1 true true, by simp [fig93_1Reps], E0.refl _⟩
      · exact ⟨x, Set.mem_univ x, E1.refl x⟩
    · intro i y y' hy hy'
      fin_cases i
      · change y ∈ ({fig93_1Strat1 true true, fig93_1Strat1 true false,
          fig93_1Strat1 false true} : Set _) at hy
        change y' ∈ ({fig93_1Strat1 true true, fig93_1Strat1 true false,
          fig93_1Strat1 false true} : Set _) at hy'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy hy'
        rcases hy with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;> first
          | exact fun _ => rfl
          | exact fun h => absurd h h1
          | exact fun h => absurd h h2
          | exact fun h => absurd h h3
          | exact fun h => absurd (E0.symm h) h1
          | exact fun h => absurd (E0.symm h) h2
          | exact fun h => absurd (E0.symm h) h3
      · exact hp2 hCD y y'
  · apply isRepresentativeSet_of
    · intro i x
      fin_cases i
      · obtain ⟨⟨a, b⟩, rfl⟩ := fig93_1Strat1_bijective.2 x
        cases a <;> cases b
        · exact ⟨fig93_1Strat1 false true, by simp [fig93_1Reps], E0.symm hBF⟩
        · exact ⟨fig93_1Strat1 false true, by simp [fig93_1Reps], E0.refl _⟩
        · exact ⟨fig93_1Strat1 true true, by simp [fig93_1Reps], E0.symm h1⟩
        · exact ⟨fig93_1Strat1 true true, by simp [fig93_1Reps], E0.refl _⟩
      · exact ⟨x, Set.mem_univ x, E1.refl x⟩
    · intro i y y' hy hy'
      fin_cases i
      · change y ∈ ({fig93_1Strat1 true true, fig93_1Strat1 false true} : Set _) at hy
        change y' ∈ ({fig93_1Strat1 true true, fig93_1Strat1 false true} : Set _) at hy'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy hy'
        rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl <;> first
          | exact fun _ => rfl
          | exact fun h => absurd h h2
          | exact fun h => absurd (E0.symm h) h2
      · exact hp2 hCD y y'

/-- Payoff profiles for the outcomes `a, b, c, d` of Figure 93.1: those of Figure 104.1
(`a = (0, 0)`, `b = (1, 2)`, `c = (0, 1)`, `d = (2, 1)`) and a variant with `a = b = (1, 1)`,
`c = (0, 0)`, `d = (2, 2)`. -/
def fig93_1ExamplePay (v : Bool) (i : Fin 2) (k : Fin 4) : ℕ :=
  if v then ![![0, 1, 0, 2], ![0, 2, 1, 1]] i k else ![![1, 1, 0, 2], ![1, 1, 0, 2]] i k

/-- The hypotheses of `claim_6_1_s` are satisfiable: with the payoffs of Figure 104.1 no two
of `AE`, `AF`, `BE` are equivalent and neither are `C`, `D`; with `a = b = (1, 1)`,
`c = (0, 0)`, `d = (2, 2)`, `AE ∼ AF` while `AE ≁ BE` and `C ≁ D`. -/
theorem claim_6_1_s_instances :
    (¬IsEquivalentStrategy (fig93_1Strategic _ fun i => (claim_1_4_b fun k =>
        (fig93_1ExamplePay true i k : ℝ)).1) 0 (fig93_1Strat1 true true)
        (fig93_1Strat1 true false) ∧
      ¬IsEquivalentStrategy (fig93_1Strategic _ fun i => (claim_1_4_b fun k =>
        (fig93_1ExamplePay true i k : ℝ)).1) 0 (fig93_1Strat1 true true)
        (fig93_1Strat1 false true) ∧
      ¬IsEquivalentStrategy (fig93_1Strategic _ fun i => (claim_1_4_b fun k =>
        (fig93_1ExamplePay true i k : ℝ)).1) 0 (fig93_1Strat1 true false)
        (fig93_1Strat1 false true) ∧
      ¬IsEquivalentStrategy (fig93_1Strategic _ fun i => (claim_1_4_b fun k =>
        (fig93_1ExamplePay true i k : ℝ)).1) 1 (fig93_1Strat2 true) (fig93_1Strat2 false)) ∧
    (IsEquivalentStrategy (fig93_1Strategic _ fun i => (claim_1_4_b fun k =>
        (fig93_1ExamplePay false i k : ℝ)).1) 0 (fig93_1Strat1 true true)
        (fig93_1Strat1 true false) ∧
      ¬IsEquivalentStrategy (fig93_1Strategic _ fun i => (claim_1_4_b fun k =>
        (fig93_1ExamplePay false i k : ℝ)).1) 0 (fig93_1Strat1 true true)
        (fig93_1Strat1 false true) ∧
      ¬IsEquivalentStrategy (fig93_1Strategic _ fun i => (claim_1_4_b fun k =>
        (fig93_1ExamplePay false i k : ℝ)).1) 1 (fig93_1Strat2 true)
        (fig93_1Strat2 false)) := by
  simp only [fig93_1_equiv1_iff, fig93_1_equiv2_iff, indifferent_utilityPref_iff, Nat.cast_inj]
  decide

/-! ### Figure 96.2 and Example 95.2 -/

/-- The histories of Figure 96.2, with the actions coded `A = 0`, `B = 1`, `L = 2`, `R = 3`. -/
def fig96_2Histories : List (List (Fin 4)) :=
  [[], [0], [1], [0, 2], [0, 3]]

/-- The player function of Figure 96.2: player 1 (`0`) at `∅`, player 2 (`1`) after `A`. -/
def fig96_2Player : List (Fin 4) → Fin 2
  | [] => 0
  | _ :: _ => 1

/-- The game form of Figure 96.2. -/
abbrev fig96_2Form : ExtensiveGameForm (Fin 2) (Fin 4) :=
  ExtensiveGameForm.ofList fig96_2Histories (by decide) (by decide) fig96_2Player

/-- The payoffs of Figure 96.2: `(A, L) ↦ (0, 0)`, `(A, R) ↦ (2, 1)`, `B ↦ (1, 2)`. -/
def fig96_2Pay (i : Fin 2) (k : List (Fin 4)) : ℕ :=
  if k = [0, 3] then (if i = 0 then 2 else 1) else if k = [1] then (if i = 0 then 1 else 2) else 0

/-- The payoff of player `i` at a terminal history of Figure 96.2. -/
def fig96_2Payoff (i : Fin 2) : ActionSeq (Fin 4) → ℕ := Sum.elim (fig96_2Pay i) fun _ => 0

/-- **Example 95.2** (O&R, pp. 95-96). The two-player game of Figure 96.2: player 1 chooses `A`
or `B`; after `A` player 2 chooses `L` or `R`. -/
abbrev fig96_2Game : ExtensiveGame (Fin 2) (Fin 4) where
  form := fig96_2Form
  pref i := UtilityPref fun z => (fig96_2Payoff i z.1 : ℝ)
  isPreference _ := (claim_1_4_b _).1

theorem fig96_2_isNonterminal_iff {h : List (Fin 4)} :
    fig96_2Form.IsNonterminal h ↔ h = [] ∨ h = [0] := by
  rw [ExtensiveGameForm.isNonterminal_iff]
  constructor
  · rintro ⟨a, ha⟩
    have key : ∀ k ∈ fig96_2Histories, ∀ a, (∃ y ∈ fig96_2Histories, k ++ [a] = y) →
        k = [] ∨ k = [0] := by decide
    exact key h (ExtensiveGameForm.mem_ofList.mp (fig96_2Form.mem_of_append_mem h [a] ha)) a ha
  · rintro (rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩

theorem fig96_2_nt_nil : fig96_2Form.IsNonterminal [] :=
  fig96_2_isNonterminal_iff.mpr (Or.inl rfl)

theorem fig96_2_nt_A : fig96_2Form.IsNonterminal [0] :=
  fig96_2_isNonterminal_iff.mpr (Or.inr rfl)

/-- Player 1's strategy in Figure 96.2: `A` if `x`, else `B`. -/
def fig96_2Strat1 (x : Bool) : fig96_2Form.Strategy 0 :=
  fig96_2Form.ofChoice (fun _ => if x then 0 else 1) fun h hh hp => by
    rcases fig96_2_isNonterminal_iff.mp hh with rfl | rfl
    · revert x
      decide
    · exact absurd hp (by decide)

/-- Player 2's strategy in Figure 96.2: `L` if `y`, else `R`. -/
def fig96_2Strat2 (y : Bool) : fig96_2Form.Strategy 1 :=
  fig96_2Form.ofChoice (fun _ => if y then 2 else 3) fun h hh hp => by
    rcases fig96_2_isNonterminal_iff.mp hh with rfl | rfl
    · exact absurd hp (by decide)
    · revert y
      decide

theorem fig96_2Strat1_bijective : Bijective fig96_2Strat1 := by
  constructor
  · intro x x' h
    have h1 := congrArg (fun σ : fig96_2Form.Strategy 0 => (σ ⟨[], fig96_2_nt_nil, rfl⟩).1) h
    clear h
    revert h1
    simp only [fig96_2Strat1, ExtensiveGameForm.ofChoice]
    revert x x'
    decide
  · intro σ
    have key : ∀ a, (∃ y ∈ fig96_2Histories, [] ++ [a] = y) → a = 0 ∨ a = 1 := by decide
    obtain ⟨x, hx⟩ : ∃ x : Bool, (σ ⟨[], fig96_2_nt_nil, rfl⟩).1 = if x then 0 else 1 := by
      rcases key _ (σ ⟨[], fig96_2_nt_nil, rfl⟩).2 with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    refine ⟨x, fig96_2Form.strategy_ext fun k hk hp => ?_⟩
    rcases fig96_2_isNonterminal_iff.mp hk with rfl | rfl
    · exact hx.symm
    · exact absurd hp (by decide)

theorem fig96_2Strat2_bijective : Bijective fig96_2Strat2 := by
  constructor
  · intro y y' h
    have h1 := congrArg (fun σ : fig96_2Form.Strategy 1 => (σ ⟨[0], fig96_2_nt_A, rfl⟩).1) h
    clear h
    revert h1
    simp only [fig96_2Strat2, ExtensiveGameForm.ofChoice]
    revert y y'
    decide
  · intro τ
    have key : ∀ a, (∃ y ∈ fig96_2Histories, [0] ++ [a] = y) → a = 2 ∨ a = 3 := by decide
    obtain ⟨y, hy⟩ : ∃ y : Bool, (τ ⟨[0], fig96_2_nt_A, rfl⟩).1 = if y then 2 else 3 := by
      rcases key _ (τ ⟨[0], fig96_2_nt_A, rfl⟩).2 with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    refine ⟨y, fig96_2Form.strategy_ext fun k hk hp => ?_⟩
    rcases fig96_2_isNonterminal_iff.mp hk with rfl | rfl
    · exact absurd hp (by decide)
    · exact hy.symm

/-- The terminal history reached under `(x, y)` in Figure 96.2. -/
def fig96_2Path (x y : Bool) : List (Fin 4) :=
  if x then [0, if y then 2 else 3] else [1]

theorem fig96_2Path_isFiniteTerminal (x y : Bool) :
    fig96_2Form.IsFiniteTerminal (fig96_2Path x y) := by
  refine ⟨?_, fun a => ?_⟩
  · change ∃ k ∈ fig96_2Histories, fig96_2Path x y = k
    revert x y
    decide
  · change ¬∃ k ∈ fig96_2Histories, fig96_2Path x y ++ [a] = k
    revert x y a
    decide

/-- The outcome of `(x, y)` in Figure 96.2. -/
theorem fig96_2_outcome (x y : Bool) :
    fig96_2Form.outcome (prof2 (fig96_2Strat1 x) (fig96_2Strat2 y)) =
      ⟨.inl (fig96_2Path x y), fig96_2Path_isFiniteTerminal x y⟩ := by
  apply fig96_2Form.outcome_eq_of_isOutcome
  intro j hj
  cases x <;> cases y <;>
    simp only [fig96_2Path, Bool.false_eq_true, ↓reduceIte, List.length_cons,
      List.length_nil] at hj <;> interval_cases j <;>
    exact ⟨fig96_2_isNonterminal_iff.mpr (by decide), rfl⟩

theorem fig96_2_pref_iff (i : Fin 2) (x y x' y' : Bool) :
    fig96_2Game.strategicForm.pref i (prof2 (fig96_2Strat1 x) (fig96_2Strat2 y))
        (prof2 (fig96_2Strat1 x') (fig96_2Strat2 y')) ↔
      fig96_2Pay i (fig96_2Path x' y') ≤ fig96_2Pay i (fig96_2Path x y) := by
  change ((fig96_2Payoff i (fig96_2Form.outcome _).1 : ℕ) : ℝ) ≤
    (fig96_2Payoff i (fig96_2Form.outcome _).1 : ℕ) ↔ _
  rw [fig96_2_outcome, fig96_2_outcome, Nat.cast_le]
  rfl

/-- **Example 95.2** (O&R, pp. 95-96). The game of Figure 96.2 has exactly two Nash equilibria,
`(A, R)` and `(B, L)`, with payoff profiles `(2, 1)` and `(1, 2)`. -/
theorem example_95_2 :
    (∀ x y, fig96_2Game.IsNashEquilibrium (prof2 (fig96_2Strat1 x) (fig96_2Strat2 y)) ↔
      (x = true ∧ y = false) ∨ (x = false ∧ y = true)) ∧
    (fig96_2Pay 0 (fig96_2Path true false), fig96_2Pay 1 (fig96_2Path true false)) = (2, 1) ∧
    (fig96_2Pay 0 (fig96_2Path false true), fig96_2Pay 1 (fig96_2Path false true)) = (1, 2) := by
  refine ⟨fun x y => ?_, by decide, by decide⟩
  rw [ExtensiveGame.claim_6_1_l, StrategicGame.isNashEquilibrium_prof2_iff]
  have e0 := (fig96_2Strat1_bijective.2.forall (p := fun x' =>
    fig96_2Game.strategicForm.pref 0 (prof2 (fig96_2Strat1 x) (fig96_2Strat2 y))
      (prof2 x' (fig96_2Strat2 y))))
  have e1 := (fig96_2Strat2_bijective.2.forall (p := fun y' =>
    fig96_2Game.strategicForm.pref 1 (prof2 (fig96_2Strat1 x) (fig96_2Strat2 y))
      (prof2 (fig96_2Strat1 x) y')))
  rw [e0, e1]
  simp only [fig96_2_pref_iff]
  clear e0 e1
  revert x y
  decide

/-- **Claim** (O&R, §6.1.3, pp. 95-96). The discussion of Example 95.2: `(B, L)` is a Nash
equilibrium because player 1 obtains `0 < 1` from `A` against `L`, and player 2's choice makes
no difference to the outcome `B`; but after the history `A` player 2 strictly prefers `R` to
`L` (the "threat" `L` is not credible), and player 1 strictly prefers the outcome of `(A, R)`
to the equilibrium outcome `B`. -/
theorem claim_6_1_t :
    Strict (fig96_2Game.strategicForm.pref 0) (prof2 (fig96_2Strat1 false) (fig96_2Strat2 true))
      (prof2 (fig96_2Strat1 true) (fig96_2Strat2 true)) ∧
    fig96_2Form.outcome (prof2 (fig96_2Strat1 false) (fig96_2Strat2 true)) =
      fig96_2Form.outcome (prof2 (fig96_2Strat1 false) (fig96_2Strat2 false)) ∧
    Strict (fig96_2Game.strategicForm.pref 1) (prof2 (fig96_2Strat1 true) (fig96_2Strat2 false))
      (prof2 (fig96_2Strat1 true) (fig96_2Strat2 true)) ∧
    Strict (fig96_2Game.strategicForm.pref 0) (prof2 (fig96_2Strat1 true) (fig96_2Strat2 false))
      (prof2 (fig96_2Strat1 false) (fig96_2Strat2 true)) := by
  refine ⟨?_, by rw [fig96_2_outcome, fig96_2_outcome]; rfl, ?_, ?_⟩ <;>
  · simp only [Strict, fig96_2_pref_iff]
    decide

/-! ### Exercise 94.2: two-by-two strategic forms -/

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A)

/-- If replacing player `j`'s strategy by `τ` changes the step taken at the nonterminal
history `q`, then `j` moves at `q` and `τ` prescribes a different action there. -/
theorem exists_ne_of_step_update_ne [DecidableEq N] {s : Profile F.Strategy} {j : N}
    {τ : F.Strategy j} {q : List A} (hq : F.IsNonterminal q)
    (h : F.step s q ≠ F.step (update s j τ) q) :
    ∃ hj : F.player q = j, (s j ⟨q, hq, hj⟩).1 ≠ (τ ⟨q, hq, hj⟩).1 := by
  by_cases hj : F.player q = j
  · refine ⟨hj, fun he => h ?_⟩
    subst hj
    rw [F.step_of_isNonterminal s hq, F.step_of_isNonterminal _ hq]
    simp only [act, update_self]
    exact congrArg (fun a => q ++ [a]) he
  · exfalso
    apply h
    rw [F.step_of_isNonterminal s hq, F.step_of_isNonterminal _ hq]
    simp only [act, update_of_ne hj]

/-- The key step of Exercise 94.2 [1]. Let `s₁ = (s₋ᵢ, σ)` and `s₂ = (s₋ⱼ, τ)` (`i ≠ j`)
both change the outcome of `s`, the play of `s₁` first leaving that of `s` (at the `m₁`-th
history) before the play of `s₂` does (at the `m₂`-th). If replacing `j`'s strategy by `τ` also
changes the outcome of `s₁`, the history `q₃` where it does differs from the history `q₂` where
`τ` deviates on the play of `s`, so `j` has a third strategy (`τ` at `q₃`, `sⱼ` elsewhere). -/
theorem exists_third_strategy [DecidableEq N] {i j : N} (hij : i ≠ j) (s : Profile F.Strategy)
    (σ : F.Strategy i) (τ : F.Strategy j) {m₁ m₂ : ℕ} (hlt : m₁ < m₂)
    (hm₁ : (∀ k ≤ m₁, F.playFrom s [] k = F.playFrom (update s i σ) [] k) ∧
      F.IsNonterminal (F.playFrom s [] m₁) ∧
      F.step s (F.playFrom s [] m₁) ≠ F.step (update s i σ) (F.playFrom s [] m₁))
    (hm₂ : F.IsNonterminal (F.playFrom s [] m₂) ∧
      F.step s (F.playFrom s [] m₂) ≠ F.step (update s j τ) (F.playFrom s [] m₂))
    (h₃ : F.outcome (update s i σ) ≠ F.outcome (update (update s i σ) j τ)) :
    ∃ τ'' : F.Strategy j, τ'' ≠ s j ∧ τ'' ≠ τ := by
  classical
  obtain ⟨m₃, -, hq₃, hst₃⟩ := F.exists_first_divergence h₃
  obtain ⟨hj₂, hne₂⟩ := F.exists_ne_of_step_update_ne hm₂.1 hm₂.2
  obtain ⟨hj₃, hne₃⟩ := F.exists_ne_of_step_update_ne hq₃ hst₃
  have hsj : update s i σ j = s j := update_of_ne hij.symm σ s
  rw [hsj] at hne₃
  set s₁ := update s i σ with hs₁
  set q₁ := F.playFrom s [] m₁ with hq₁
  set q₂ := F.playFrom s [] m₂ with hq₂
  set q₃ := F.playFrom s₁ [] m₃ with hq₃'
  have hne : q₃ ≠ q₂ := by
    intro e
    have hrs : F.step s q₁ <+: q₂ := by
      rw [hq₁, ← F.playFrom_succ, hq₂]
      exact F.playFrom_prefix s [] (by omega)
    have hr1 : F.step s₁ q₁ = F.playFrom s₁ [] (m₁ + 1) := by
      rw [F.playFrom_succ, ← hm₁.1 m₁ le_rfl]
    have hnt₁ : F.IsNonterminal q₁ := hm₁.2.1
    have l1 : (F.step s q₁).length = q₁.length + 1 := by
      rw [F.step_of_isNonterminal s hnt₁]
      simp
    have l2 : (F.step s₁ q₁).length = q₁.length + 1 := by
      rw [F.step_of_isNonterminal s₁ hnt₁]
      simp
    have hlen : (F.step s q₁).length = (F.step s₁ q₁).length := l1.trans l2.symm
    apply hm₁.2.2
    rcases le_total (m₁ + 1) m₃ with hle | hle
    · have h1 : F.step s₁ q₁ <+: q₂ := by
        rw [← e, hr1]
        exact F.playFrom_prefix s₁ [] hle
      exact (List.prefix_of_prefix_length_le hrs h1 hlen.le).eq_of_length hlen
    · have h1 : q₂ <+: F.step s₁ q₁ := by
        rw [← e, hr1]
        exact F.playFrom_prefix s₁ [] hle
      exact (hrs.trans h1).eq_of_length hlen
  let τ'' : F.Strategy j := fun g => if g.1 = q₃ then τ g else s j g
  refine ⟨τ'', fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (fun f : F.Strategy j => (f ⟨q₃, hq₃, hj₃⟩).1) h
    simp only [τ'', ↓reduceIte] at h1
    exact hne₃ h1.symm
  · have h1 := congrArg (fun f : F.Strategy j => (f ⟨q₂, hm₂.1, hj₂⟩).1) h
    simp only [τ'', hne.symm, ↓reduceIte] at h1
    exact hne₂ h1

end ExtensiveGameForm

/-- **Exercise 94.2** [1] (O&R, p. 94), "only if". Let `G` be a two-player strategic game in
which each player has two actions, `A₁ = {x₁, x₂}` and `A₂ = {y₁, y₂}`. If `G` is (isomorphic
to) the strategic form of an extensive game with perfect information, then for some `a₁` the
profiles `(a₁, y₁)` and `(a₁, y₂)` are indifferent for both players, or for some `a₂` the
profiles `(x₁, a₂)` and `(x₂, a₂)` are. (The book's `aᵢ' ≠ aᵢ''` is not needed here.) -/
theorem exercise_94_2_1 {B : Fin 2 → Type*} (G : StrategicGame (Fin 2) B) (x₁ x₂ : B 0)
    (y₁ y₂ : B 1) (hB0 : ∀ x, x = x₁ ∨ x = x₂) (hB1 : ∀ y, y = y₁ ∨ y = y₂)
    (Γ : ExtensiveGame (Fin 2) A) (hiso : IsIsomorphic Γ.strategicForm G) :
    (∃ x, ∀ i, Indifferent (G.pref i) (prof2 x y₁) (prof2 x y₂)) ∨
      ∃ y, ∀ i, Indifferent (G.pref i) (prof2 x₁ y) (prof2 x₂ y) := by
  obtain ⟨e, he⟩ := hiso
  let F := Γ.form
  have hep : ∀ (σ : F.Strategy 0) (τ : F.Strategy 1),
      (fun j => e j (prof2 (B := F.Strategy) σ τ j)) = prof2 (e 0 σ) (e 1 τ) := by
    intro σ τ
    funext k
    fin_cases k <;> rfl
  have hO : ∀ (σ σ' : F.Strategy 0) (τ τ' : F.Strategy 1),
      F.outcome (prof2 σ τ) = F.outcome (prof2 σ' τ') →
        ∀ i, Indifferent (G.pref i) (prof2 (e 0 σ) (e 1 τ)) (prof2 (e 0 σ') (e 1 τ')) := by
    intro σ σ' τ τ' hst i
    rw [← hep, ← hep]
    refine ⟨(he i _ _).mp ?_, (he i _ _).mp ?_⟩ <;>
    · change Γ.pref i _ _
      rw [hst]
      exact (Γ.isPreference i).refl _
  by_contra hcon
  rw [not_or, not_exists, not_exists] at hcon
  obtain ⟨hrow, hcol⟩ := hcon
  let σ₁ := (e 0).symm x₁
  let σ₂ := (e 0).symm x₂
  let τ₁ := (e 1).symm y₁
  let τ₂ := (e 1).symm y₂
  have hrow' : ∀ σ : F.Strategy 0, F.outcome (prof2 σ τ₁) ≠ F.outcome (prof2 σ τ₂) := by
    intro σ hst
    have := hO σ σ τ₁ τ₂ hst
    simp only [τ₁, τ₂, Equiv.apply_symm_apply] at this
    exact hrow _ this
  have hcol' : ∀ τ : F.Strategy 1, F.outcome (prof2 σ₁ τ) ≠ F.outcome (prof2 σ₂ τ) := by
    intro τ hst
    have := hO σ₁ σ₂ τ τ hst
    simp only [σ₁, σ₂, Equiv.apply_symm_apply] at this
    exact hcol _ this
  -- two strategies only
  have two0 : ∀ σ'' : F.Strategy 0, σ'' = σ₁ ∨ σ'' = σ₂ := by
    intro σ''
    rcases hB0 (e 0 σ'') with h | h
    · exact Or.inl ((e 0).symm_apply_eq.mpr h.symm).symm
    · exact Or.inr ((e 0).symm_apply_eq.mpr h.symm).symm
  have two1 : ∀ τ'' : F.Strategy 1, τ'' = τ₁ ∨ τ'' = τ₂ := by
    intro τ''
    rcases hB1 (e 1 τ'') with h | h
    · exact Or.inl ((e 1).symm_apply_eq.mpr h.symm).symm
    · exact Or.inr ((e 1).symm_apply_eq.mpr h.symm).symm
  set s := prof2 (B := F.Strategy) σ₁ τ₁ with hs
  have hs1 : update s 0 σ₂ = prof2 σ₂ τ₁ := update_prof2_zero _ _ _
  have hs2 : update s 1 τ₂ = prof2 σ₁ τ₂ := update_prof2_one _ _ _
  have hs12 : update (update s 0 σ₂) 1 τ₂ = prof2 σ₂ τ₂ := by
    rw [hs1, update_prof2_one]
  have hs21 : update (update s 1 τ₂) 0 σ₂ = prof2 σ₂ τ₂ := by
    rw [hs2, update_prof2_zero]
  obtain ⟨m₁, hm₁⟩ := F.exists_first_divergence (s := s) (t := update s 0 σ₂)
    (by rw [hs1]; exact hcol' τ₁)
  obtain ⟨m₂, hm₂⟩ := F.exists_first_divergence (s := s) (t := update s 1 τ₂)
    (by rw [hs2]; exact hrow' σ₁)
  obtain ⟨hp₁, -⟩ := F.exists_ne_of_step_update_ne hm₁.2.1 hm₁.2.2
  obtain ⟨hp₂, -⟩ := F.exists_ne_of_step_update_ne hm₂.2.1 hm₂.2.2
  rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
  · obtain ⟨τ'', h1, h2⟩ := F.exists_third_strategy (by decide) s σ₂ τ₂ hlt hm₁ hm₂.2
      (by rw [hs12, hs1]; exact hrow' σ₂)
    rcases two1 τ'' with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
  · subst heq
    rw [hp₁] at hp₂
    exact absurd hp₂ (by decide)
  · obtain ⟨σ'', h1, h2⟩ := F.exists_third_strategy (by decide) s τ₂ σ₂ hgt hm₂ hm₁.2
      (by rw [hs21, hs2]; exact hcol' τ₂)
    rcases two0 σ'' with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl

/-! #### Exercise 94.2 [2]: the converse construction -/

/-- The histories of the game used in Exercise 94.2 [2]: the first mover chooses `true`
(ending the game) or `false`, after which the second mover chooses `true` or `false`. -/
def ex94_2Histories : List (List Bool) :=
  [[], [true], [false], [false, true], [false, false]]

/-- The player function of the game of Exercise 94.2 [2]: `p` at `∅`, `q` afterwards. -/
def ex94_2Player (p q : Fin 2) : List Bool → Fin 2
  | [] => p
  | _ :: _ => q

/-- The game form of Exercise 94.2 [2]. -/
abbrev ex94_2Form (p q : Fin 2) : ExtensiveGameForm (Fin 2) Bool :=
  ExtensiveGameForm.ofList ex94_2Histories (by decide) (by decide) (ex94_2Player p q)

theorem ex94_2_isNonterminal_iff {p q : Fin 2} {h : List Bool} :
    (ex94_2Form p q).IsNonterminal h ↔ h = [] ∨ h = [false] := by
  rw [ExtensiveGameForm.isNonterminal_iff]
  constructor
  · rintro ⟨a, ha⟩
    have key : ∀ k ∈ ex94_2Histories, ∀ a, (∃ y ∈ ex94_2Histories, k ++ [a] = y) →
        k = [] ∨ k = [false] := by decide
    exact key h (ExtensiveGameForm.mem_ofList.mp
      ((ex94_2Form p q).mem_of_append_mem h [a] ha)) a ha
  · rintro (rfl | rfl)
    · exact ⟨true, by change ∃ y ∈ ex94_2Histories, [] ++ [true] = y; decide⟩
    · exact ⟨true, by change ∃ y ∈ ex94_2Histories, [false] ++ [true] = y; decide⟩

theorem ex94_2_nt_nil (p q : Fin 2) : (ex94_2Form p q).IsNonterminal [] :=
  ex94_2_isNonterminal_iff.mpr (Or.inl rfl)

theorem ex94_2_nt_false (p q : Fin 2) : (ex94_2Form p q).IsNonterminal [false] :=
  ex94_2_isNonterminal_iff.mpr (Or.inr rfl)

/-- The first mover's strategy choosing `b` at `∅`. -/
def ex94_2First {p q : Fin 2} (hpq : p ≠ q) (b : Bool) : (ex94_2Form p q).Strategy p :=
  (ex94_2Form p q).ofChoice (fun _ => b) fun h hh hp => by
    rcases ex94_2_isNonterminal_iff.mp hh with rfl | rfl
    · change ∃ y ∈ ex94_2Histories, [] ++ [b] = y
      revert b
      decide
    · exact absurd hp hpq.symm

/-- The second mover's strategy choosing `b` after `false`. -/
def ex94_2Second {p q : Fin 2} (hpq : p ≠ q) (b : Bool) : (ex94_2Form p q).Strategy q :=
  (ex94_2Form p q).ofChoice (fun _ => b) fun h hh hp => by
    rcases ex94_2_isNonterminal_iff.mp hh with rfl | rfl
    · exact absurd hp hpq
    · change ∃ y ∈ ex94_2Histories, [false] ++ [b] = y
      revert b
      decide

theorem ex94_2First_bijective {p q : Fin 2} (hpq : p ≠ q) : Bijective (ex94_2First hpq) := by
  constructor
  · intro b b' h
    exact congrArg (fun σ : (ex94_2Form p q).Strategy p =>
      (σ ⟨[], ex94_2_nt_nil p q, rfl⟩).1) h
  · intro σ
    refine ⟨(σ ⟨[], ex94_2_nt_nil p q, rfl⟩).1,
      (ex94_2Form p q).strategy_ext fun k hk hp => ?_⟩
    rcases ex94_2_isNonterminal_iff.mp hk with rfl | rfl
    · rfl
    · exact absurd hp hpq.symm

theorem ex94_2Second_bijective {p q : Fin 2} (hpq : p ≠ q) : Bijective (ex94_2Second hpq) := by
  constructor
  · intro b b' h
    exact congrArg (fun σ : (ex94_2Form p q).Strategy q =>
      (σ ⟨[false], ex94_2_nt_false p q, rfl⟩).1) h
  · intro σ
    refine ⟨(σ ⟨[false], ex94_2_nt_false p q, rfl⟩).1,
      (ex94_2Form p q).strategy_ext fun k hk hp => ?_⟩
    rcases ex94_2_isNonterminal_iff.mp hk with rfl | rfl
    · exact absurd hp hpq
    · rfl

/-- The terminal history reached when the first mover chooses `a` and the second `b`. -/
def ex94_2Path (a b : Bool) : List Bool := if a then [true] else [false, b]

theorem ex94_2Path_isFiniteTerminal (p q : Fin 2) (a b : Bool) :
    (ex94_2Form p q).IsFiniteTerminal (ex94_2Path a b) := by
  refine ⟨?_, fun c => ?_⟩
  · change ∃ k ∈ ex94_2Histories, ex94_2Path a b = k
    revert a b
    decide
  · change ¬∃ k ∈ ex94_2Histories, ex94_2Path a b ++ [c] = k
    revert a b c
    decide

theorem ex94_2_outcome {p q : Fin 2} (hpq : p ≠ q) (s : Profile (ex94_2Form p q).Strategy)
    {a b : Bool} (ha : s p = ex94_2First hpq a) (hb : s q = ex94_2Second hpq b) :
    (ex94_2Form p q).outcome s = ⟨.inl (ex94_2Path a b), ex94_2Path_isFiniteTerminal p q a b⟩ := by
  apply (ex94_2Form p q).outcome_eq_of_isOutcome
  have h0 : ∀ hn, (ex94_2Form p q).act s [] hn = a := fun hn => by
    change (s p ⟨[], hn, rfl⟩).1 = a
    rw [ha]
    rfl
  have h1 : ∀ hn, (ex94_2Form p q).act s [false] hn = b := fun hn => by
    change (s q ⟨[false], hn, rfl⟩).1 = b
    rw [hb]
    rfl
  intro j hj
  cases a
  · simp only [ex94_2Path, Bool.false_eq_true, ↓reduceIte, List.length_cons,
      List.length_nil] at hj
    interval_cases j
    · exact ⟨ex94_2_nt_nil p q, h0 _⟩
    · exact ⟨ex94_2_nt_false p q, h1 _⟩
  · simp only [ex94_2Path, ↓reduceIte, List.length_cons, List.length_nil] at hj
    interval_cases j
    exact ⟨ex94_2_nt_nil p q, h0 _⟩

/-- The profile of `G` attached to a terminal history of the game of Exercise 94.2 [2]: `u`
after `[true]`, `v b` after `[false, b]`. -/
def ex94_2Prof {B : Fin 2 → Type*} (u : Profile B) (v : Bool → Profile B) :
    ActionSeq Bool → Profile B
  | .inl [false, b] => v b
  | _ => u

/-- The extensive game whose terminal histories are ranked as the profiles of `G` they are
attached to by `g`. -/
abbrev gameOfProfiles {B : Fin 2 → Type*} (G : StrategicGame (Fin 2) B)
    (F : ExtensiveGameForm (Fin 2) A) (g : F.Terminal → Profile B) : ExtensiveGame (Fin 2) A where
  form := F
  pref i z z' := G.pref i (g z) (g z')
  isPreference i := (claim_2_1_b g (G.isPreference i)).1

/-- If the profile attached to the outcome of every `s` is indifferent, for every player, to
the image of `s` under bijections `e`, the strategic form of `gameOfProfiles G F g` is
isomorphic to `G`. -/
theorem isIsomorphic_gameOfProfiles {B : Fin 2 → Type*} (G : StrategicGame (Fin 2) B)
    (F : ExtensiveGameForm (Fin 2) A) (g : F.Terminal → Profile B) (e : ∀ i, F.Strategy i ≃ B i)
    (h : ∀ s k, Indifferent (G.pref k) (g (F.outcome s)) fun j => e j (s j)) :
    IsIsomorphic (gameOfProfiles G F g).strategicForm G := by
  refine ⟨e, fun i s t => ?_⟩
  change G.pref i (g (F.outcome s)) (g (F.outcome t)) ↔ _
  have T := (G.isPreference i).trans
  exact ⟨fun h' => T _ _ _ (T _ _ _ (h s i).2 h') (h t i).1,
    fun h' => T _ _ _ (T _ _ _ (h s i).1 h') (h t i).2⟩

/-- The bijection `Bool ≃ X` onto a two-element set `{x, y}` (`true ↦ x`). -/
noncomputable def boolEquivPair {X : Type*} (x y : X) (hxy : x ≠ y) (hall : ∀ z, z = x ∨ z = y) :
    Bool ≃ X :=
  Equiv.ofBijective (fun b => if b then x else y) ⟨fun b b' h => by
    cases b <;> cases b' <;> simp_all [eq_comm], fun z => by
    rcases hall z with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩⟩

/-- **Exercise 94.2** [2] (O&R, p. 94), "if". Let `G` be a two-player strategic game with
`A₁ = {x₁, x₂}`, `A₂ = {y₁, y₂}`, `x₁ ≠ x₂`, `y₁ ≠ y₂`. If for some `a₁` the profiles
`(a₁, y₁)`, `(a₁, y₂)` are indifferent for both players, or for some `a₂` the profiles
`(x₁, a₂)`, `(x₂, a₂)` are, then `G` is (isomorphic to) the strategic form of an extensive game
with perfect information: in the first case player 1 chooses `a₁` (ending the game) or the
other action (after which player 2 chooses); in the second the roles are exchanged. -/
theorem exercise_94_2_2 {B : Fin 2 → Type*} (G : StrategicGame (Fin 2) B) (x₁ x₂ : B 0)
    (y₁ y₂ : B 1) (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) (hB0 : ∀ x, x = x₁ ∨ x = x₂)
    (hB1 : ∀ y, y = y₁ ∨ y = y₂)
    (h : (∃ x, ∀ i, Indifferent (G.pref i) (prof2 x y₁) (prof2 x y₂)) ∨
      ∃ y, ∀ i, Indifferent (G.pref i) (prof2 x₁ y) (prof2 x₂ y)) :
    ∃ Γ : ExtensiveGame (Fin 2) Bool, IsIsomorphic Γ.strategicForm G := by
  have irefl : ∀ (a : Profile B) k, Indifferent (G.pref k) a a :=
    fun a k => ⟨(G.isPreference k).refl a, (G.isPreference k).refl a⟩
  rcases h with ⟨x, hxi⟩ | ⟨y, hyi⟩
  · -- player 1 moves first: `x` ends the game, the other action `x'` lets player 2 choose
    obtain ⟨x', hx', hall⟩ : ∃ x', x ≠ x' ∧ ∀ z, z = x ∨ z = x' := by
      rcases hB0 x with rfl | rfl
      · exact ⟨x₂, hx, hB0⟩
      · exact ⟨x₁, hx.symm, fun z => (hB0 z).symm⟩
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    let F := ex94_2Form 0 1
    let g : F.Terminal → Profile B := fun z =>
      ex94_2Prof (prof2 x y₁) (fun b => prof2 x' (if b then y₁ else y₂)) z.1
    let e₀ : F.Strategy 0 ≃ B 0 :=
      (Equiv.ofBijective _ (ex94_2First_bijective h01)).symm.trans (boolEquivPair x x' hx' hall)
    let e₁ : F.Strategy 1 ≃ B 1 :=
      (Equiv.ofBijective _ (ex94_2Second_bijective h01)).symm.trans
        (boolEquivPair y₁ y₂ hy hB1)
    refine ⟨gameOfProfiles G F g, isIsomorphic_gameOfProfiles G F g
      (prof2 (B := fun i => F.Strategy i ≃ B i) e₀ e₁) fun s k => ?_⟩
    obtain ⟨a, ha⟩ := (ex94_2First_bijective h01).2 (s 0)
    obtain ⟨b, hb⟩ := (ex94_2Second_bijective h01).2 (s 1)
    have hes : (fun j => prof2 (B := fun i => F.Strategy i ≃ B i) e₀ e₁ j (s j)) =
        prof2 (if a then x else x') (if b then y₁ else y₂) := by
      funext j
      fin_cases j
      · change e₀ (s 0) = _
        rw [← ha]
        simp only [e₀, Equiv.trans_apply, Equiv.ofBijective_symm_apply_apply]
        rfl
      · change e₁ (s 1) = _
        rw [← hb]
        simp only [e₁, Equiv.trans_apply, Equiv.ofBijective_symm_apply_apply]
        rfl
    rw [hes, show g (F.outcome s) = ex94_2Prof (prof2 x y₁)
      (fun b => prof2 x' (if b then y₁ else y₂)) (.inl (ex94_2Path a b)) by
        rw [ex94_2_outcome h01 s ha.symm hb.symm]]
    cases a <;> cases b
    · exact irefl _ k
    · exact irefl _ k
    · exact hxi k
    · exact irefl _ k
  · -- player 2 moves first: `y` ends the game, the other action `y'` lets player 1 choose
    obtain ⟨y', hy', hall⟩ : ∃ y', y ≠ y' ∧ ∀ z, z = y ∨ z = y' := by
      rcases hB1 y with rfl | rfl
      · exact ⟨y₂, hy, hB1⟩
      · exact ⟨y₁, hy.symm, fun z => (hB1 z).symm⟩
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    let F := ex94_2Form 1 0
    let g : F.Terminal → Profile B := fun z =>
      ex94_2Prof (prof2 x₁ y) (fun b => prof2 (if b then x₁ else x₂) y') z.1
    let e₀ : F.Strategy 0 ≃ B 0 :=
      (Equiv.ofBijective _ (ex94_2Second_bijective h10)).symm.trans
        (boolEquivPair x₁ x₂ hx hB0)
    let e₁ : F.Strategy 1 ≃ B 1 :=
      (Equiv.ofBijective _ (ex94_2First_bijective h10)).symm.trans (boolEquivPair y y' hy' hall)
    refine ⟨gameOfProfiles G F g, isIsomorphic_gameOfProfiles G F g
      (prof2 (B := fun i => F.Strategy i ≃ B i) e₀ e₁) fun s k => ?_⟩
    obtain ⟨a, ha⟩ := (ex94_2First_bijective h10).2 (s 1)
    obtain ⟨b, hb⟩ := (ex94_2Second_bijective h10).2 (s 0)
    have hes : (fun j => prof2 (B := fun i => F.Strategy i ≃ B i) e₀ e₁ j (s j)) =
        prof2 (if b then x₁ else x₂) (if a then y else y') := by
      funext j
      fin_cases j
      · change e₀ (s 0) = _
        rw [← hb]
        simp only [e₀, Equiv.trans_apply, Equiv.ofBijective_symm_apply_apply]
        rfl
      · change e₁ (s 1) = _
        rw [← ha]
        simp only [e₁, Equiv.trans_apply, Equiv.ofBijective_symm_apply_apply]
        rfl
    rw [hes, show g (F.outcome s) = ex94_2Prof (prof2 x₁ y)
      (fun b => prof2 (if b then x₁ else x₂) y') (.inl (ex94_2Path a b)) by
        rw [ex94_2_outcome h10 s ha.symm hb.symm]]
    cases a <;> cases b
    · exact irefl _ k
    · exact irefl _ k
    · exact hyi k
    · exact irefl _ k

/-- **Exercise 94.2** (O&R, p. 94). A two-player strategic game in which each player has two
(distinct) actions is isomorphic to the strategic form of an extensive game with perfect
information iff one row or one column is indifferent for both players. -/
theorem exercise_94_2 {B : Fin 2 → Type} (G : StrategicGame (Fin 2) B) (x₁ x₂ : B 0)
    (y₁ y₂ : B 1) (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) (hB0 : ∀ x, x = x₁ ∨ x = x₂)
    (hB1 : ∀ y, y = y₁ ∨ y = y₂) :
    (∃ (A : Type) (Γ : ExtensiveGame (Fin 2) A), IsIsomorphic Γ.strategicForm G) ↔
      (∃ x, ∀ i, Indifferent (G.pref i) (prof2 x y₁) (prof2 x y₂)) ∨
        ∃ y, ∀ i, Indifferent (G.pref i) (prof2 x₁ y) (prof2 x₂ y) := by
  constructor
  · rintro ⟨A, Γ, hΓ⟩
    exact exercise_94_2_1 G x₁ x₂ y₁ y₂ hB0 hB1 Γ hΓ
  · intro h
    obtain ⟨Γ, hΓ⟩ := exercise_94_2_2 G x₁ x₂ y₁ y₂ hx hy hB0 hB1 h
    exact ⟨Bool, Γ, hΓ⟩

/-- An instance of the hypotheses of Exercise 94.2 [1]: the strategic form of Figure 96.2 is
(isomorphic to) the strategic form of an extensive game, each player having two strategies;
the condition holds with the row `B`. -/
theorem exercise_94_2_instance :
    IsIsomorphic fig96_2Game.strategicForm fig96_2Game.strategicForm ∧
      ∀ i, Indifferent (fig96_2Game.strategicForm.pref i)
        (prof2 (fig96_2Strat1 false) (fig96_2Strat2 true))
        (prof2 (fig96_2Strat1 false) (fig96_2Strat2 false)) := by
  refine ⟨⟨fun i => Equiv.refl _, fun i a b => Iff.rfl⟩, fun i => ?_⟩
  simp only [Indifferent, fig96_2_pref_iff]
  revert i
  decide

end OR.PerfectInformation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The bridge from finite O&R games to MWG's finite trees (O&R §6.1-6.2, pp. 89-100)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 6, §6.1-6.2. This module connects a
FINITE extensive game with perfect information in O&R's form (`ExtensiveGame`, histories in
book order, preferences over terminal histories) to the finite game trees of Mas-Colell,
Whinston and Green, Chapters 7 and 9 (`MWG.NoncooperativeGames.ExtensiveForm`, histories stored
latest-first, real payoffs), so that MWG's results on backward induction transfer to O&R's
games: Kuhn's theorem (MWG `exists_backwardInduction`), the one-deviation property (MWG
`isSPNE_iff_oneShotOptimal`), uniqueness without indifference (MWG `proposition_9_B_2`) and
backward induction versus iterated weak dominance (MWG `exercise_9_D_1`).

## The bridge

Given a game form `F` whose set of finite histories `F.H` is finite (`hfin : F.H.Finite`), in
which the empty history is nonterminal (`h0`; otherwise the game has no move at all), a finite
type of actions (`[Fintype A]`, which MWG's trees require) and payoff functions
`u : N → F.Terminal → ℝ`, `F.toMWG hfin h0 u` is the MWG extensive form with

* nodes: the reversed histories `h.reverse` (`mem_toMWG_nodes`);
* information sets: the nonterminal histories themselves (`BridgeInfo`), one per decision node,
  so the tree has perfect information (`toMWG_perfectInformation`) and no moves of nature
  (`toMWG_player_ne_none`);
* `C(h) = A(h)` (`mem_toMWG_avail`), mover `P(h)`, and payoff `uᵢ(h)` at the terminal node
  `h.reverse` (`toMWG_payoff_reverse`).

Decision and terminal nodes are the reversed nonterminal and terminal histories
(`toMWG_isDecision_iff`, `toMWG_isTerminal_iff`).

## Transfer results

* Strategies: `toMWGStrategy i : F.Strategy i ≃ (F.toMWG hfin h0 u).PureStrategy i`, and on
  profiles `toMWGProfile`, which commutes with unilateral changes (`toMWGProfile_update`).
* Outcomes: the continuation payoff of the MWG tree from `h.reverse` under the induced pure
  profile is `uᵢ` of the terminal history reached from `h` (`toMWG_cont`); the outcome `O(s)`
  is a finite terminal history whose reverse is the terminal node reached with probability one
  (`toMWG_outcome_reach`), and the induced normal-form payoff is `uᵢ(O(s))`
  (`toMWG_toNormalForm_payoff`).
* Nash equilibrium: `toMWG_isNashEquilibrium_iff` (O&R Definition 93.1 ↔ MWG's Nash
  equilibrium of the induced normal form).
* Subgame perfection and one deviation: `NoProfitableOneDeviation` is the condition of Lemma
  98.2 (no player gains by changing only his action at a history `h`, written with the terminal
  histories reached from `h` and from `(h, a)`); `toMWG_oneShotOptimalAt_iff` identifies it,
  node by node, with MWG's one-shot optimality, `toMWG_isSPNE_iff_noProfitableOneDeviation`
  with MWG `IsSPNE` of the induced pure profile, and `toMWG_isSubgamePerfect_iff_isSPNE` proves
  O&R subgame perfection ⟺ MWG `IsSPNE`; `toMWG_isBackwardInduction_iff` adds MWG's
  `IsBackwardInduction`.
* Corollaries for every finite game with finitely many actions (no payoff representation in
  the statements: one exists by Kreps Proposition 1.8): `bridge_isSubgamePerfect_iff_oneDeviation`
  (Lemma 98.2 for finite games), `bridge_exists_isSubgamePerfect` (Kuhn's theorem, Proposition
  99.2), `bridge_exists_isNashEquilibrium`, `bridge_isSubgamePerfect_unique` and
  `bridge_existsUnique_isSubgamePerfect` (uniqueness when no player is indifferent between two
  terminal histories), `bridge_act_eq_of_strict` (MWG's strict backward induction below a
  history `h₀`) and `bridge_dominanceBI` (an order of iterated elimination of weakly dominated
  strategies, MWG's pure `WDDeletionStep`, in the strategic form `outcomeNormalForm u` leaving
  only the subgame perfect outcome).
* Instance: Figure 96.2 (`fig96_2Game`) through the bridge: `bridge_fig96_2` (`(A, R)` is the
  unique subgame perfect equilibrium; the bridge tree and the induced MWG SPNE),
  `bridge_fig96_2_strict`, `bridge_fig96_2_dominance`.

## Hypotheses

The transfer corollaries assume `F.H.Finite` and `[Finite A]` (MWG's trees need a finite type of
actions; every finite game of the chapter has one). A finite game whose action type is
infinite is not covered: it would need a further re-encoding of the actions that occur in `H`
(not done here).

General lemmas used by the bridge and valid in every game (no finiteness): `act_update_self`,
`act_update_of_ne`, `playFrom_eq_of_act_eq`, `deviateAt`, `outcomeFrom_update_of_agree` and
`IsSubgamePerfect.noProfitableOneDeviation`.
-/

namespace OR.PerfectInformation

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function
open MWG.NoncooperativeGames MWG.DynamicGames

variable {N A : Type*}

/-! ### General lemmas: unilateral changes and deviations at one history -/

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A)

/-- If player `i` moves at `h`, the action at `h` under `(s₋ᵢ, σ)` is the one `σ` prescribes. -/
theorem act_update_self [DecidableEq N] (s : Profile F.Strategy) {i : N} (σ : F.Strategy i)
    {h : List A} (hh : F.IsNonterminal h) (hp : F.player h = i) :
    F.act (update s i σ) h hh = (σ ⟨h, hh, hp⟩).1 := by
  subst hp
  simp only [act, update_self]

/-- If player `i` does not move at `h`, changing his strategy does not change the action
at `h`. -/
theorem act_update_of_ne [DecidableEq N] (s : Profile F.Strategy) {i : N} (σ : F.Strategy i)
    {h : List A} (hh : F.IsNonterminal h) (hp : F.player h ≠ i) :
    F.act (update s i σ) h hh = F.act s h hh := by
  simp only [act, update_of_ne hp]

/-- Two profiles prescribing the same actions at every nonterminal history extending `g` have
the same play from `g`. -/
theorem playFrom_eq_of_act_eq {s t : Profile F.Strategy} {g : List A}
    (hst : ∀ q (hq : F.IsNonterminal q), g <+: q → F.act s q hq = F.act t q hq) (n : ℕ) :
    F.playFrom s g n = F.playFrom t g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [F.playFrom_succ, F.playFrom_succ, ← ih]
    by_cases hq : F.IsNonterminal (F.playFrom s g n)
    · rw [F.step_of_isNonterminal s hq, F.step_of_isNonterminal t hq,
        hst _ hq (F.playFrom_prefix s g (Nat.zero_le n))]
    · rw [F.step_of_not_isNonterminal s hq, F.step_of_not_isNonterminal t hq]

/-- If the empty history is not nonterminal, no history is (the game has no move). -/
theorem not_isNonterminal_of_nil (h0 : ¬F.IsNonterminal []) (h : List A) :
    ¬F.IsNonterminal h := by
  rintro ⟨-, a, ha⟩
  apply h0
  cases h with
  | nil => exact ⟨F.nil_mem, a, ha⟩
  | cons b t => exact ⟨F.nil_mem, b, F.mem_of_append_mem [b] (t ++ [a]) ha⟩

/-- The strategy of player `i` that takes the action `a` at the history `h` and follows `σ`
at every other history (a deviation "at one history only", O&R Lemma 98.2, p. 98). -/
def deviateAt [DecidableEq A] {i : N} (σ : F.Strategy i) (h : List A) (a : A)
    (ha : h ++ [a] ∈ F.H) : F.Strategy i :=
  fun g => if hg : g.1 = h then ⟨a, by rw [mem_actionSet, hg]; exact ha⟩ else σ g

/-- A deviation by the mover `i = P(h)` at the history `h` only: the terminal history reached
from `h` under `(s₋ᵢ, σ)` is the one reached under `s` from `(h, σ(h))`. -/
theorem outcomeFrom_update_of_agree [DecidableEq N] (s : Profile F.Strategy) {i : N}
    {h : List A} (hh : F.IsNonterminal h) (hp : F.player h = i) (σ : F.Strategy i)
    (hσ : ∀ g : {g : List A // F.IsNonterminal g ∧ F.player g = i}, g.1 ≠ h → σ g = s i g) :
    F.outcomeFrom (update s i σ) h hh.1 =
      F.outcomeFrom s (h ++ [(σ ⟨h, hh, hp⟩).1]) (σ ⟨h, hh, hp⟩).2 := by
  have h1 : F.playFrom (update s i σ) h 1 = h ++ [(σ ⟨h, hh, hp⟩).1] := by
    rw [F.playFrom_succ, F.playFrom_zero, F.step_of_isNonterminal _ hh,
      F.act_update_self s σ hh hp]
  have hagree : ∀ q (hq : F.IsNonterminal q), h ++ [(σ ⟨h, hh, hp⟩).1] <+: q →
      F.act (update s i σ) q hq = F.act s q hq := by
    intro q hq hpre
    by_cases hqi : F.player q = i
    · rw [F.act_update_self s σ hq hqi]
      have hne : q ≠ h := by
        rintro rfl
        have := hpre.length_le
        simp at this
      rw [hσ ⟨q, hq, hqi⟩ hne]
      subst hqi
      rfl
    · exact F.act_update_of_ne s σ hq hqi
  rw [← F.outcomeFrom_playFrom (update s i σ) hh.1 1,
    F.outcomeFrom_congr (update s i σ) h1 _ (σ ⟨h, hh, hp⟩).2]
  exact F.outcomeFrom_eq_of_playFrom_eq _ (F.playFrom_eq_of_act_eq hagree)

/-- Deviating at `h` to `a` only: the terminal history reached from `h` is the one reached
under `s` from `(h, a)`. -/
theorem outcomeFrom_update_deviateAt [DecidableEq N] [DecidableEq A] (s : Profile F.Strategy)
    {h : List A} (hh : F.IsNonterminal h) {a : A} (ha : h ++ [a] ∈ F.H) :
    F.outcomeFrom (update s (F.player h) (F.deviateAt (s (F.player h)) h a ha)) h hh.1 =
      F.outcomeFrom s (h ++ [a]) ha := by
  rw [F.outcomeFrom_update_of_agree s hh rfl _ fun g hg => by simp [deviateAt, hg]]
  exact F.outcomeFrom_congr s (by simp [deviateAt]) _ ha

end ExtensiveGameForm

namespace ExtensiveGame

variable (G : ExtensiveGame N A)

/-- The condition of the one deviation property (O&R Lemma 98.2, p. 98): at every nonterminal
history `h`, the mover `P(h)` does not gain by changing only his action at `h`. With
`O_h(s)` the terminal history reached from `h`, this says that `O_h(s) ≿_{P(h)} O_{(h,a)}(s)`
for every `a ∈ A(h)` (`outcomeFrom_update_deviateAt` identifies `O_{(h,a)}(s)` with the
outcome from `h` of the deviation that plays `a` at `h` only). -/
def NoProfitableOneDeviation (s : Profile G.form.Strategy) : Prop :=
  ∀ (h : List A) (hh : G.form.IsNonterminal h) (a : A) (ha : h ++ [a] ∈ G.form.H),
    G.pref (G.form.player h) (G.form.outcomeFrom s h hh.1) (G.form.outcomeFrom s (h ++ [a]) ha)

/-- The one deviation condition, stated with deviant strategies: for every history `h` and
every strategy `σ` of the mover `i = P(h)` that differs from `sᵢ` at most at `h`,
`O_h(s) ≿ᵢ O_h(s₋ᵢ, σ)`. -/
theorem noProfitableOneDeviation_iff [DecidableEq N] (s : Profile G.form.Strategy) :
    G.NoProfitableOneDeviation s ↔
      ∀ (i : N) (h : List A) (hh : G.form.IsNonterminal h), G.form.player h = i →
        ∀ σ : G.form.Strategy i,
          (∀ g : {g : List A // G.form.IsNonterminal g ∧ G.form.player g = i},
            g.1 ≠ h → σ g = s i g) →
          G.pref i (G.form.outcomeFrom s h hh.1) (G.form.outcomeFrom (update s i σ) h hh.1) := by
  classical
  constructor
  · intro hs i h hh hp σ hσ
    rw [G.form.outcomeFrom_update_of_agree s hh hp σ hσ]
    subst hp
    exact hs h hh _ _
  · intro hs h hh a ha
    have := hs _ h hh rfl (G.form.deviateAt (s (G.form.player h)) h a ha)
      fun g hg => by simp [ExtensiveGameForm.deviateAt, hg]
    rwa [G.form.outcomeFrom_update_deviateAt s hh ha] at this

/-- A subgame perfect equilibrium has no profitable deviation at a single history (the easy
half of O&R Lemma 98.2, valid in every game). -/
theorem IsSubgamePerfect.noProfitableOneDeviation {G : ExtensiveGame N A}
    {s : Profile G.form.Strategy} (hs : G.IsSubgamePerfect s) :
    G.NoProfitableOneDeviation s := by
  classical
  rw [isSubgamePerfect_iff_outcomeFrom] at hs
  intro h hh a ha
  have := hs h hh _ (others_update s _ (G.form.deviateAt (s (G.form.player h)) h a ha))
  rwa [G.form.outcomeFrom_update_deviateAt s hh ha] at this

end ExtensiveGame

/-! ### Finite game forms: plays end -/

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A)

/-- In a game form with finitely many histories every play stops at a terminal history. -/
theorem exists_not_isNonterminal_playFrom (hfin : F.H.Finite) (s : Profile F.Strategy)
    (h : List A) : ∃ n, ¬F.IsNonterminal (F.playFrom s h n) := by
  obtain ⟨L, hL⟩ := F.hasFiniteHorizon_of_isFinite (F.isFinite_iff.mpr hfin)
  by_contra hc
  have hall : ∀ n, F.IsNonterminal (F.playFrom s h n) := fun n => not_not.mp fun hn => hc ⟨n, hn⟩
  have hlen := F.length_playFrom s h (n := L + 1) fun k _ => hall k
  have := hL _ (hall (L + 1)).1
  omega

/-- In a game form with finitely many histories the terminal history reached from `h` is the
finite history at which the play stops. -/
theorem exists_outcomeFrom_eq_inl (hfin : F.H.Finite) (s : Profile F.Strategy) {h : List A}
    (hh : h ∈ F.H) :
    ∃ n, ¬F.IsNonterminal (F.playFrom s h n) ∧
      (F.outcomeFrom s h hh).1 = Sum.inl (F.playFrom s h n) := by
  obtain ⟨n, hn⟩ := F.exists_not_isNonterminal_playFrom hfin s h
  exact ⟨n, hn, F.eq_inl_of_reaches s (F.outcomeFrom s h hh).2 (F.reaches_outcomeFrom s h hh) hn⟩

/-! ### The MWG tree of a finite game form -/

variable (hfin : F.H.Finite)

open Classical in
/-- The nonterminal histories of a finite game form, as a finite set (book order). -/
noncomputable def bridgeDecisions : Finset (List A) := hfin.toFinset.filter F.IsNonterminal

theorem mem_bridgeDecisions {h : List A} : h ∈ F.bridgeDecisions hfin ↔ F.IsNonterminal h := by
  classical
  simp only [bridgeDecisions, Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun hh => hh.2, fun hh => ⟨hh.1, hh⟩⟩

/-- The information sets of the MWG tree of a finite game form: its nonterminal histories
(perfect information: one decision node per information set). -/
abbrev BridgeInfo : Type _ := {h : List A // h ∈ F.bridgeDecisions hfin}

theorem mem_image_reverse [DecidableEq A] {x : List A} :
    x ∈ hfin.toFinset.image List.reverse ↔ x.reverse ∈ F.H := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨h, hh, rfl⟩
    rw [List.reverse_reverse]
    exact hfin.mem_toFinset.mp hh
  · intro hx
    exact ⟨x.reverse, hfin.mem_toFinset.mpr hx, List.reverse_reverse x⟩

variable [DecidableEq A] [Fintype A] (h0 : F.IsNonterminal []) (u : N → F.Terminal → ℝ)

open Classical in
/-- **The bridge.** The MWG extensive form (MWG §7.C) of a finite O&R game form `F` with
payoffs `u`: nodes are the reversed histories (MWG stores the latest action first), the
information sets are the nonterminal histories (perfect information), `C(h) = A(h)`, player
`P(h)` moves at `h`, there are no moves of nature, and the payoff at the terminal node
`h.reverse` is `u(h)`. The hypothesis `h0` (the empty history is nonterminal) only supplies a
default information set; a game without it has no move. -/
noncomputable def toMWG : ExtensiveForm N A (F.BridgeInfo hfin) where
  nodes := hfin.toFinset.image List.reverse
  nil_mem := (F.mem_image_reverse hfin).mpr F.nil_mem
  tail_mem x hx := by
    rw [F.mem_image_reverse hfin] at hx ⊢
    cases x with
    | nil => exact hx
    | cons a t =>
      rw [List.reverse_cons] at hx
      exact F.mem_of_append_mem _ _ hx
  info x := if hx : x.reverse ∈ F.bridgeDecisions hfin then ⟨x.reverse, hx⟩
    else ⟨[], (F.mem_bridgeDecisions hfin).mpr h0⟩
  avail k := Finset.univ.filter fun a => k.1 ++ [a] ∈ F.H
  avail_spec x hx hb a := by
    obtain ⟨b, hb⟩ := hb
    rw [F.mem_image_reverse hfin, List.reverse_cons] at hb
    have hmem : x.reverse ∈ F.bridgeDecisions hfin :=
      (F.mem_bridgeDecisions hfin).mpr ⟨F.mem_of_append_mem _ _ hb, b, hb⟩
    rw [F.mem_image_reverse hfin, List.reverse_cons]
    simp [hmem]
  info_surj k := by
    have hk := (F.mem_bridgeDecisions hfin).mp k.2
    obtain ⟨b, hb⟩ := hk.2
    refine ⟨k.1.reverse, (F.mem_image_reverse hfin).mpr (by simpa using hk.1), ⟨b, ?_⟩, ?_⟩
    · rw [F.mem_image_reverse hfin, List.reverse_cons, List.reverse_reverse]
      exact hb
    · have hmem : k.1.reverse.reverse ∈ F.bridgeDecisions hfin := by
        rw [List.reverse_reverse]
        exact k.2
      simp only [hmem, ↓reduceDIte]
      exact Subtype.ext (List.reverse_reverse _)
  player k := some (F.player k.1)
  natureProb _ _ := 0
  nature_nonneg _ hk := absurd hk (Option.some_ne_none _)
  nature_zero _ hk := absurd hk (Option.some_ne_none _)
  nature_sum _ hk := absurd hk (Option.some_ne_none _)
  payoff i x := if hx : F.IsFiniteTerminal x.reverse then u i ⟨Sum.inl x.reverse, hx⟩ else 0

theorem mem_toMWG_nodes {x : List A} : x ∈ (F.toMWG hfin h0 u).nodes ↔ x.reverse ∈ F.H :=
  F.mem_image_reverse hfin

theorem toMWG_player (k : F.BridgeInfo hfin) : (F.toMWG hfin h0 u).player k = some (F.player k.1) :=
  rfl

theorem toMWG_player_ne_none (k : F.BridgeInfo hfin) : (F.toMWG hfin h0 u).player k ≠ none :=
  Option.some_ne_none _

theorem mem_toMWG_avail (k : F.BridgeInfo hfin) {a : A} :
    a ∈ (F.toMWG hfin h0 u).avail k ↔ k.1 ++ [a] ∈ F.H := by
  classical
  simp [toMWG]

theorem toMWG_info_reverse {h : List A} (hh : F.IsNonterminal h) :
    (F.toMWG hfin h0 u).info h.reverse = ⟨h, (F.mem_bridgeDecisions hfin).mpr hh⟩ := by
  have hmem : h.reverse.reverse ∈ F.bridgeDecisions hfin := by
    rw [List.reverse_reverse]
    exact (F.mem_bridgeDecisions hfin).mpr hh
  simp only [toMWG, hmem, ↓reduceDIte]
  exact Subtype.ext (List.reverse_reverse h)

theorem toMWG_payoff_reverse {z : List A} (hz : F.IsFiniteTerminal z) (i : N) :
    (F.toMWG hfin h0 u).payoff i z.reverse = u i ⟨Sum.inl z, hz⟩ := by
  have hz' : F.IsFiniteTerminal z.reverse.reverse := by rwa [List.reverse_reverse]
  simp only [toMWG, hz', ↓reduceDIte]
  exact congrArg (u i) (Subtype.ext (by simp))

theorem toMWG_isDecision_iff {x : List A} :
    (F.toMWG hfin h0 u).IsDecision x ↔ F.IsNonterminal x.reverse := by
  simp only [ExtensiveForm.IsDecision, mem_toMWG_nodes, List.reverse_cons, IsNonterminal]

theorem toMWG_isTerminal_iff {x : List A} :
    (F.toMWG hfin h0 u).IsTerminal x ↔ F.IsFiniteTerminal x.reverse := by
  simp only [ExtensiveForm.IsTerminal, mem_toMWG_nodes, List.reverse_cons, IsFiniteTerminal]

/-- The MWG tree of a finite O&R game has perfect information (MWG Definition 7.C.1). -/
theorem toMWG_perfectInformation : (F.toMWG hfin h0 u).PerfectInformation := by
  intro x hx x' hx' hb hb' he
  have hd : F.IsNonterminal x.reverse := (F.toMWG_isDecision_iff hfin h0 u).mp ⟨hx, hb⟩
  have hd' : F.IsNonterminal x'.reverse := (F.toMWG_isDecision_iff hfin h0 u).mp ⟨hx', hb'⟩
  have e := F.toMWG_info_reverse hfin h0 u hd
  have e' := F.toMWG_info_reverse hfin h0 u hd'
  rw [List.reverse_reverse] at e e'
  rw [e, e'] at he
  exact List.reverse_injective (congrArg Subtype.val he)

end ExtensiveGameForm

/-! ### Strategies, outcomes and payoffs through the bridge -/

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A) (hfin : F.H.Finite) [DecidableEq A] [Fintype A]
  (h0 : F.IsNonterminal []) (u : N → F.Terminal → ℝ)

/-- **Strategy equivalence.** O&R strategies of player `i` (Definition 92.1: an action in
`A(h)` at each nonterminal history `h` with `P(h) = i`) are exactly the MWG pure strategies
(Definition 7.D.1) of player `i` in the bridge tree. -/
def toMWGStrategy (i : N) : F.Strategy i ≃ (F.toMWG hfin h0 u).PureStrategy i where
  toFun σ k :=
    ⟨(σ ⟨k.1.1, (F.mem_bridgeDecisions hfin).mp k.1.2, Option.some_injective _ k.2⟩).1,
      (F.mem_toMWG_avail hfin h0 u k.1).mpr
        (σ ⟨k.1.1, (F.mem_bridgeDecisions hfin).mp k.1.2, Option.some_injective _ k.2⟩).2⟩
  invFun τ g :=
    ⟨(τ ⟨⟨g.1, (F.mem_bridgeDecisions hfin).mpr g.2.1⟩, congrArg some g.2.2⟩).1,
      (F.mem_toMWG_avail hfin h0 u ⟨g.1, (F.mem_bridgeDecisions hfin).mpr g.2.1⟩).mp
        (τ ⟨⟨g.1, (F.mem_bridgeDecisions hfin).mpr g.2.1⟩, congrArg some g.2.2⟩).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The MWG pure strategy profile induced by an O&R strategy profile. -/
def toMWGProfile (s : Profile F.Strategy) : (i : N) → (F.toMWG hfin h0 u).PureStrategy i :=
  fun i => F.toMWGStrategy hfin h0 u i (s i)

theorem toMWGProfile_bijective : Bijective (F.toMWGProfile hfin h0 u) := by
  constructor
  · intro s t hst
    funext i
    exact (F.toMWGStrategy hfin h0 u i).injective (congrFun hst i)
  · intro s'
    exact ⟨fun i => (F.toMWGStrategy hfin h0 u i).symm (s' i),
      funext fun i => (F.toMWGStrategy hfin h0 u i).apply_symm_apply (s' i)⟩

/-- Changing one player's strategy commutes with the bridge. -/
theorem toMWGProfile_update [DecidableEq N] (s : Profile F.Strategy) (i : N) (σ : F.Strategy i) :
    F.toMWGProfile hfin h0 u (update s i σ) =
      update (F.toMWGProfile hfin h0 u s) i (F.toMWGStrategy hfin h0 u i σ) := by
  funext j
  exact apply_update (fun j => F.toMWGStrategy hfin h0 u j) s i σ j

/-- The move probabilities of the induced pure profile at the decision node `h.reverse`: one
on the action `s` prescribes at `h`. -/
theorem toMWG_pureProfile_apply [DecidableEq N] (s : Profile F.Strategy) {h : List A}
    (hh : F.IsNonterminal h) (a : A) :
    (F.toMWG hfin h0 u).pureProfile (F.toMWGProfile hfin h0 u s)
        ((F.toMWG hfin h0 u).info h.reverse) a = if F.act s h hh = a then 1 else 0 := by
  rw [F.toMWG_info_reverse hfin h0 u hh,
    ExtensiveForm.pureProfile_apply _ _ (j := F.player h) rfl]
  rfl

/-- **Outcomes through the bridge.** The MWG continuation payoff (MWG §9.B) from the node
`h.reverse` under the induced pure profile is `uᵢ` of the terminal history reached from `h`
under `s`. -/
theorem toMWG_cont [DecidableEq N] (s : Profile F.Strategy) (i : N) {h : List A}
    (hh : h ∈ F.H) :
    cont (F.toMWG hfin h0 u) ((F.toMWG hfin h0 u).pureProfile (F.toMWGProfile hfin h0 u s))
        h.reverse i = u i (F.outcomeFrom s h hh) := by
  obtain ⟨L, hL⟩ := F.hasFiniteHorizon_of_isFinite (F.isFinite_iff.mpr hfin)
  have hterm : ∀ h (hh : h ∈ F.H), ¬F.IsNonterminal h →
      cont (F.toMWG hfin h0 u) ((F.toMWG hfin h0 u).pureProfile (F.toMWGProfile hfin h0 u s))
        h.reverse i = u i (F.outcomeFrom s h hh) := by
    intro h hh hnt
    have ht : F.IsFiniteTerminal h := ⟨hh, fun a ha => hnt ⟨hh, a, ha⟩⟩
    have ht' : (F.toMWG hfin h0 u).IsTerminal h.reverse :=
      (F.toMWG_isTerminal_iff hfin h0 u).mpr (by rwa [List.reverse_reverse])
    rw [cont_terminal _ _ ht' i, F.toMWG_payoff_reverse hfin h0 u ht,
      F.outcomeFrom_of_isFiniteTerminal s ht]
  suffices key : ∀ n, ∀ h (hh : h ∈ F.H), L - h.length ≤ n →
      cont (F.toMWG hfin h0 u) ((F.toMWG hfin h0 u).pureProfile (F.toMWGProfile hfin h0 u s))
        h.reverse i = u i (F.outcomeFrom s h hh) from key _ h hh le_rfl
  intro n
  induction n with
  | zero =>
    intro h hh hn
    refine hterm h hh fun hnt => ?_
    obtain ⟨a, ha⟩ := hnt.2
    have := hL _ ha
    simp only [List.length_append, List.length_singleton] at this
    omega
  | succ n ih =>
    intro h hh hn
    by_cases hnt : F.IsNonterminal h
    · have hd : (F.toMWG hfin h0 u).IsDecision h.reverse :=
        (F.toMWG_isDecision_iff hfin h0 u).mpr (by rwa [List.reverse_reverse])
      have hmem := F.act_mem s h hnt
      have hav : F.act s h hnt ∈
          (F.toMWG hfin h0 u).avail ((F.toMWG hfin h0 u).info h.reverse) := by
        rw [F.toMWG_info_reverse hfin h0 u hnt, mem_toMWG_avail]
        exact hmem
      rw [cont_decision _ _ hd i, Finset.sum_eq_single (F.act s h hnt)]
      · rw [F.toMWG_pureProfile_apply hfin h0 u s hnt]
        simp only [↓reduceIte, one_mul]
        have e : F.act s h hnt :: h.reverse = (h ++ [F.act s h hnt]).reverse := by simp
        have hlen := hL _ hmem
        simp only [List.length_append, List.length_singleton] at hlen
        rw [e, ih _ hmem (by simp only [List.length_append, List.length_singleton]; omega)]
        have h1 : F.playFrom s h 1 = h ++ [F.act s h hnt] := by
          rw [F.playFrom_succ, F.playFrom_zero, F.step_of_isNonterminal s hnt]
        rw [← F.outcomeFrom_playFrom s hh 1, F.outcomeFrom_congr s h1 _ hmem]
      · intro b _ hb
        rw [F.toMWG_pureProfile_apply hfin h0 u s hnt]
        simp [Ne.symm hb]
      · intro hn'
        exact absurd hav hn'
    · exact hterm h hh hnt

/-- The induced pure profile reaches every history along the play of `s` with probability
one. -/
theorem toMWG_reach_playFrom [DecidableEq N] (s : Profile F.Strategy) (n : ℕ) :
    (F.toMWG hfin h0 u).reach ((F.toMWG hfin h0 u).pureProfile (F.toMWGProfile hfin h0 u s))
      (F.playFrom s [] n).reverse = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [F.playFrom_succ]
    by_cases hq : F.IsNonterminal (F.playFrom s [] n)
    · rw [F.step_of_isNonterminal s hq, List.reverse_append, List.reverse_singleton,
        List.singleton_append, ExtensiveForm.reach_cons, ih,
        F.toMWG_pureProfile_apply hfin h0 u s hq]
      simp
    · rw [F.step_of_not_isNonterminal s hq, ih]

/-- **Outcome ↔ terminal node reached.** In a finite game the outcome `O(s)` (Definition 93.1)
is a finite terminal history `z`; its reverse is a terminal node of the bridge tree, reached
with probability one by the induced pure profile (so it is MWG's unique terminal node reached,
`pureProfile_outcome_degenerate`), and the MWG payoff there is `uᵢ(O(s))`. -/
theorem toMWG_outcome_reach [DecidableEq N] (s : Profile F.Strategy) :
    ∃ z : List A, (F.outcome s).1 = Sum.inl z ∧ z.reverse ∈ (F.toMWG hfin h0 u).terminals ∧
      (F.toMWG hfin h0 u).reach ((F.toMWG hfin h0 u).pureProfile (F.toMWGProfile hfin h0 u s))
        z.reverse = 1 ∧
      ∀ i, (F.toMWG hfin h0 u).payoff i z.reverse = u i (F.outcome s) := by
  obtain ⟨n, hn, he⟩ := F.exists_outcomeFrom_eq_inl hfin s F.nil_mem
  have ht : F.IsFiniteTerminal (F.playFrom s [] n) :=
    ⟨F.playFrom_mem s F.nil_mem n, fun a ha => hn ⟨F.playFrom_mem s F.nil_mem n, a, ha⟩⟩
  have hout : F.outcome s = ⟨Sum.inl (F.playFrom s [] n), ht⟩ := Subtype.ext he
  refine ⟨F.playFrom s [] n, he, ?_, F.toMWG_reach_playFrom hfin h0 u s n, fun i => ?_⟩
  · rw [ExtensiveForm.mem_terminals, F.toMWG_isTerminal_iff hfin h0 u, List.reverse_reverse]
    exact ht
  · rw [hout, F.toMWG_payoff_reverse hfin h0 u ht]

/-- The payoff of the induced pure profile in MWG's induced normal form (MWG §7.D) is
`uᵢ(O(s))`. -/
theorem toMWG_toNormalForm_payoff [DecidableEq N] (s : Profile F.Strategy) (i : N) :
    (F.toMWG hfin h0 u).toNormalForm.payoff i (F.toMWGProfile hfin h0 u s) = u i (F.outcome s) := by
  rw [toNormalForm_payoff_eq_cont]
  exact F.toMWG_cont hfin h0 u s i F.nil_mem

/-- The induced pure profile is one-shot optimal (MWG §9.B) at the decision node `h.reverse`
iff no deviation of the mover at `h` alone raises his payoff `u`. -/
theorem toMWG_oneShotOptimalAt_iff [DecidableEq N] (s : Profile F.Strategy) {h : List A}
    (hh : F.IsNonterminal h) :
    OneShotOptimalAt (F.toMWG hfin h0 u) (pureB (F.toMWG hfin h0 u) (F.toMWGProfile hfin h0 u s))
        h.reverse ↔
      ∀ (a : A) (ha : h ++ [a] ∈ F.H),
        u (F.player h) (F.outcomeFrom s (h ++ [a]) ha) ≤
          u (F.player h) (F.outcomeFrom s h hh.1) := by
  have hinfo := F.toMWG_info_reverse hfin h0 u hh
  rw [OneShotOptimalAt, assemble_pureB, hinfo]
  constructor
  · intro hopt a ha
    have := hopt (F.player h) rfl a ((F.mem_toMWG_avail hfin h0 u _).mpr ha)
    have e : a :: h.reverse = (h ++ [a]).reverse := by simp
    rwa [e, F.toMWG_cont hfin h0 u s _ ha, F.toMWG_cont hfin h0 u s _ hh.1] at this
  · intro hdev j hj a ha
    have hj' : F.player h = j := Option.some_injective _ hj
    subst hj'
    have ha' := (F.mem_toMWG_avail hfin h0 u _).mp ha
    have e : a :: h.reverse = (h ++ [a]).reverse := by simp
    rw [e, F.toMWG_cont hfin h0 u s _ ha', F.toMWG_cont hfin h0 u s _ hh.1]
    exact hdev a ha'

end ExtensiveGameForm

/-! ### Nash equilibrium and subgame perfection through the bridge -/

namespace ExtensiveGame

variable (G : ExtensiveGame N A) (hfin : G.form.H.Finite) [DecidableEq A] [Fintype A]
  (h0 : G.form.IsNonterminal []) {u : N → G.form.Terminal → ℝ}

/-- **Nash equilibrium through the bridge.** For a finite game with payoff representation `u`,
`s` is a Nash equilibrium (O&R Definition 93.1) iff the induced pure profile is a Nash
equilibrium (MWG Definition 8.D.2) of the normal form induced by the bridge tree. -/
theorem toMWG_isNashEquilibrium_iff [DecidableEq N] (hu : G.IsPayoffRep u)
    (s : Profile G.form.Strategy) :
    G.IsNashEquilibrium s ↔
      MWG.SimultaneousMoveGames.IsNashEquilibrium (G.form.toMWG hfin h0 u).toNormalForm
        (G.form.toMWGProfile hfin h0 u s) := by
  rw [G.definition_93_1]
  constructor
  · intro h i t
    have := (hu i _ _).mp (h i ((G.form.toMWGStrategy hfin h0 u i).symm t))
    have e := G.form.toMWG_toNormalForm_payoff hfin h0 u
      (update s i ((G.form.toMWGStrategy hfin h0 u i).symm t)) i
    rw [G.form.toMWGProfile_update, Equiv.apply_symm_apply] at e
    rw [e, G.form.toMWG_toNormalForm_payoff]
    exact this
  · intro h i si
    refine (hu i _ _).mpr ?_
    have := h i (G.form.toMWGStrategy hfin h0 u i si)
    rwa [← G.form.toMWGProfile_update, G.form.toMWG_toNormalForm_payoff,
      G.form.toMWG_toNormalForm_payoff] at this

/-- **One deviation ↔ one-shot optimality.** For a finite game with payoff representation `u`,
the one deviation condition of Lemma 98.2 holds for `s` iff the induced pure profile is a
subgame perfect Nash equilibrium of the bridge tree (MWG `isSPNE_iff_oneShotOptimal`: one-shot
optimality at every decision node). -/
theorem toMWG_isSPNE_iff_noProfitableOneDeviation [DecidableEq N] (hu : G.IsPayoffRep u)
    (s : Profile G.form.Strategy) :
    IsSPNE (G.form.toMWG hfin h0 u) (pureB _ (G.form.toMWGProfile hfin h0 u s)) ↔
      G.NoProfitableOneDeviation s := by
  rw [isSPNE_iff_oneShotOptimal _ (G.form.toMWG_perfectInformation hfin h0 u)
    (isBehaviorProfile_pureB _ _)]
  constructor
  · intro hopt h hh a ha
    have hd : (G.form.toMWG hfin h0 u).IsDecision h.reverse :=
      (G.form.toMWG_isDecision_iff hfin h0 u).mpr (by rwa [List.reverse_reverse])
    exact (hu _ _ _).mpr (((G.form.toMWG_oneShotOptimalAt_iff hfin h0 u s hh).mp
      (hopt _ hd)) a ha)
  · intro hs x hx
    have hh : G.form.IsNonterminal x.reverse := (G.form.toMWG_isDecision_iff hfin h0 u).mp hx
    have := (G.form.toMWG_oneShotOptimalAt_iff hfin h0 u s hh).mpr
      fun a ha => (hu _ _ _).mp (hs _ hh a ha)
    rwa [List.reverse_reverse] at this

/-- **Subgame perfection through the bridge.** For a finite game with payoff representation
`u`, `s` is a subgame perfect equilibrium (O&R Definition 97.2) iff the induced pure profile is a
subgame perfect Nash equilibrium (MWG Definition 9.B.2) of the bridge tree. -/
theorem toMWG_isSubgamePerfect_iff_isSPNE [DecidableEq N] (hu : G.IsPayoffRep u)
    (s : Profile G.form.Strategy) :
    G.IsSubgamePerfect s ↔
      IsSPNE (G.form.toMWG hfin h0 u) (pureB _ (G.form.toMWGProfile hfin h0 u s)) := by
  constructor
  · intro hs
    exact (G.toMWG_isSPNE_iff_noProfitableOneDeviation hfin h0 hu s).mpr
      hs.noProfitableOneDeviation
  · intro hspne
    rw [isSubgamePerfect_iff_outcomeFrom]
    intro h hh t ht
    have hd : (G.form.toMWG hfin h0 u).IsDecision h.reverse :=
      (G.form.toMWG_isDecision_iff hfin h0 u).mpr (by rwa [List.reverse_reverse])
    have hroot := isSubgameRoot_of_perfectInformation _
      (G.form.toMWG_perfectInformation hfin h0 u) hd
    have hdev := hspne.2 _ hroot (G.form.player h)
      ((G.form.toMWG hfin h0 u).pureBeh (G.form.toMWGStrategy hfin h0 u _ (t (G.form.player h))))
      ((G.form.toMWG hfin h0 u).isBehaviorStrategy_pureBeh _)
    rw [← pureB_update, ← G.form.toMWGProfile_update, assemble_pureB, assemble_pureB,
      G.form.toMWG_cont hfin h0 u _ _ hh.1, G.form.toMWG_cont hfin h0 u _ _ hh.1,
      ← eq_update_of_others_eq ht] at hdev
    exact (hu _ _ _).mpr hdev

/-- **Backward induction through the bridge.** The induced pure profile is derived by
backward induction in the bridge tree (MWG `IsBackwardInduction`) iff `s` satisfies the one
deviation condition, iff `s` is a subgame perfect equilibrium. -/
theorem toMWG_isBackwardInduction_iff [DecidableEq N] (hu : G.IsPayoffRep u)
    (s : Profile G.form.Strategy) :
    IsBackwardInduction (G.form.toMWG hfin h0 u) (G.form.toMWGProfile hfin h0 u s) ↔
      G.IsSubgamePerfect s := by
  rw [G.toMWG_isSubgamePerfect_iff_isSPNE hfin h0 hu,
    isSPNE_iff_oneShotOptimal _ (G.form.toMWG_perfectInformation hfin h0 u)
      (isBehaviorProfile_pureB _ _)]
  rfl

omit [DecidableEq A] [Fintype A] in
/-- A representation of preferences without indifference is injective. -/
theorem IsPayoffRep.injective {G : ExtensiveGame N A} {u : N → G.form.Terminal → ℝ}
    (hu : G.IsPayoffRep u) (hni : ∀ i z z', G.pref i z z' → G.pref i z' z → z = z') (i : N) :
    Injective (u i) := fun z z' he =>
  hni i z z' ((hu i _ _).mpr he.ge) ((hu i _ _).mpr he.le)

/-- Without indifference (no player is indifferent between two terminal histories), no player
has equal payoffs at two terminal nodes of the bridge tree (MWG's hypothesis in Propositions
9.B.1 and 9.B.2). -/
theorem toMWG_payoff_injective (hu : G.IsPayoffRep u)
    (hni : ∀ i z z', G.pref i z z' → G.pref i z' z → z = z') :
    ∀ i, ∀ z ∈ (G.form.toMWG hfin h0 u).terminals, ∀ z' ∈ (G.form.toMWG hfin h0 u).terminals,
      (G.form.toMWG hfin h0 u).payoff i z = (G.form.toMWG hfin h0 u).payoff i z' → z = z' := by
  intro i z hz z' hz' he
  rw [ExtensiveForm.mem_terminals, G.form.toMWG_isTerminal_iff hfin h0 u] at hz hz'
  have e := G.form.toMWG_payoff_reverse hfin h0 u hz i
  have e' := G.form.toMWG_payoff_reverse hfin h0 u hz' i
  rw [List.reverse_reverse] at e e'
  rw [e, e'] at he
  have := congrArg Subtype.val (hu.injective hni i he)
  exact List.reverse_injective (Sum.inl_injective this)

end ExtensiveGame

/-! ### Transfer corollaries for finite games -/

namespace ExtensiveGame

variable (G : ExtensiveGame N A) (hfin : G.form.H.Finite) [Finite A]

include hfin in
/-- **Lemma 98.2 for finite games, through the bridge.** In a finite extensive game with
perfect information (finitely many histories, a finite type of actions), a strategy profile is a
subgame perfect equilibrium iff no player can gain by changing his action at a single history
(MWG `isSPNE_iff_oneShotOptimal`, with any payoff representation, which exists by Kreps
Proposition 1.8). -/
theorem bridge_isSubgamePerfect_iff_oneDeviation (s : Profile G.form.Strategy) :
    G.IsSubgamePerfect s ↔ G.NoProfitableOneDeviation s := by
  classical
  have : Fintype A := Fintype.ofFinite A
  by_cases h0 : G.form.IsNonterminal []
  · have : Finite G.form.Terminal := G.form.finite_terminal (G.form.isFinite_iff.mpr hfin)
    obtain ⟨u, hu⟩ := G.exists_isPayoffRep
    rw [G.toMWG_isSubgamePerfect_iff_isSPNE hfin h0 hu,
      G.toMWG_isSPNE_iff_noProfitableOneDeviation hfin h0 hu]
  · constructor
    · intro _ h hh
      exact absurd hh (G.form.not_isNonterminal_of_nil h0 h)
    · intro _ _ h hh
      exact absurd hh (G.form.not_isNonterminal_of_nil h0 h)

include hfin in
/-- **Kuhn's theorem (Proposition 99.2) for finite games, through the bridge.** Every finite
extensive game with perfect information (with a finite type of actions) has a subgame perfect
equilibrium (MWG `exists_backwardInduction`). -/
theorem bridge_exists_isSubgamePerfect : ∃ s, G.IsSubgamePerfect s := by
  classical
  have : Fintype A := Fintype.ofFinite A
  by_cases h0 : G.form.IsNonterminal []
  · have : Finite G.form.Terminal := G.form.finite_terminal (G.form.isFinite_iff.mpr hfin)
    obtain ⟨u, hu⟩ := G.exists_isPayoffRep
    obtain ⟨s', hs'⟩ := exists_backwardInduction _ (G.form.toMWG_perfectInformation hfin h0 u)
    obtain ⟨s, rfl⟩ := (G.form.toMWGProfile_bijective hfin h0 u).2 s'
    exact ⟨s, (G.toMWG_isSubgamePerfect_iff_isSPNE hfin h0 hu s).mpr
      (isSPNE_of_oneShotOptimal _ (isBehaviorProfile_pureB _ _) hs')⟩
  · exact ⟨fun _ g => absurd g.2.1 (G.form.not_isNonterminal_of_nil h0 g.1),
      fun _ h hh => absurd hh (G.form.not_isNonterminal_of_nil h0 h)⟩

include hfin in
/-- **Uniqueness without indifference, through the bridge.** In a finite extensive game with
perfect information in which no player is indifferent between two distinct terminal histories,
there is exactly one subgame perfect equilibrium (MWG `proposition_9_B_2`). -/
theorem bridge_isSubgamePerfect_unique
    (hni : ∀ i z z', G.pref i z z' → G.pref i z' z → z = z') {s t : Profile G.form.Strategy}
    (hs : G.IsSubgamePerfect s) (ht : G.IsSubgamePerfect t) : s = t := by
  classical
  have : Fintype A := Fintype.ofFinite A
  by_cases h0 : G.form.IsNonterminal []
  · have : Finite G.form.Terminal := G.form.finite_terminal (G.form.isFinite_iff.mpr hfin)
    obtain ⟨u, hu⟩ := G.exists_isPayoffRep
    have hS := (G.toMWG_isSubgamePerfect_iff_isSPNE hfin h0 hu s).mp hs
    have hT := (G.toMWG_isSubgamePerfect_iff_isSPNE hfin h0 hu t).mp ht
    have hk := (proposition_9_B_2 _ (G.form.toMWG_perfectInformation hfin h0 u)).2
      (G.form.toMWG_player_ne_none hfin h0 u) (G.toMWG_payoff_injective hfin h0 hu hni) _ _ hS hT
    exact (G.form.toMWGProfile_bijective hfin h0 u).1 (pure_eq_of_assemble_eq _ hk)
  · funext i
    funext g
    exact absurd g.2.1 (G.form.not_isNonterminal_of_nil h0 g.1)

include hfin in
/-- **Existence and uniqueness without indifference.** A finite game with perfect information
in which no player is indifferent between two distinct terminal histories has a unique subgame
perfect equilibrium. -/
theorem bridge_existsUnique_isSubgamePerfect
    (hni : ∀ i z z', G.pref i z z' → G.pref i z' z → z = z') :
    ∃! s, G.IsSubgamePerfect s := by
  obtain ⟨s, hs⟩ := G.bridge_exists_isSubgamePerfect hfin
  exact ⟨s, hs, fun t ht => G.bridge_isSubgamePerfect_unique hfin hni ht hs⟩

include hfin in
/-- Every finite game with perfect information (with a finite type of actions) has a Nash
equilibrium (a subgame perfect equilibrium is one; MWG
`exists_pure_nash_of_perfectInformation`). -/
theorem bridge_exists_isNashEquilibrium : ∃ s, G.IsNashEquilibrium s := by
  obtain ⟨s, hs⟩ := G.bridge_exists_isSubgamePerfect hfin
  exact ⟨s, hs.isNashEquilibrium⟩

end ExtensiveGame


/-! ### Strict backward induction and iterated weak dominance through the bridge -/

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A)

/-- At a nonterminal history the terminal history reached is the one reached after the action
prescribed there. -/
theorem outcomeFrom_eq_append_act (s : Profile F.Strategy) {h : List A}
    (hh : F.IsNonterminal h) :
    F.outcomeFrom s h hh.1 = F.outcomeFrom s (h ++ [F.act s h hh]) (F.act_mem s h hh) := by
  have h1 : F.playFrom s h 1 = h ++ [F.act s h hh] := by
    rw [F.playFrom_succ, F.playFrom_zero, F.step_of_isNonterminal s hh]
  rw [← F.outcomeFrom_playFrom s hh.1 1, F.outcomeFrom_congr s h1 _ (F.act_mem s h hh)]

/-- The profile in which every player takes the action `c h` at each of his nonterminal
histories `h`. -/
def ofChoiceProfile (c : List A → A) (hc : ∀ h, F.IsNonterminal h → h ++ [c h] ∈ F.H) :
    Profile F.Strategy :=
  fun _ => F.ofChoice c fun h hh _ => hc h hh

/-- O&R's strategic form with the payoffs `uᵢ(O(s))`, as an MWG normal form (Definition
7.D.2), on which MWG's iterated deletion of weakly dominated strategies (`WDDeletionStep`)
operates. -/
noncomputable def outcomeNormalForm (u : N → F.Terminal → ℝ) : NormalForm N F.Strategy :=
  ⟨fun i s => u i (F.outcome s)⟩

variable (hfin : F.H.Finite) [DecidableEq A] [Fintype A] (h0 : F.IsNonterminal [])
  (u : N → F.Terminal → ℝ)

/-- Weak dominance (within remaining sets) in the induced normal form of the bridge tree
transfers to the strategic form `outcomeNormalForm u`. -/
theorem toMWG_isWDominatedIn [DecidableEq N]
    (T : (i : N) → Set ((F.toMWG hfin h0 u).PureStrategy i)) (i : N) (σ : F.Strategy i)
    (hd : IsWDominatedIn (F.toMWG hfin h0 u).toNormalForm T i (F.toMWGStrategy hfin h0 u i σ)) :
    IsWDominatedIn (F.outcomeNormalForm u) (fun j => F.toMWGStrategy hfin h0 u j ⁻¹' T j) i σ := by
  obtain ⟨s', hs', hle, r, hr, hlt⟩ := hd
  have key : ∀ (r : Profile F.Strategy) (τ : F.Strategy i),
      (F.outcomeNormalForm u).payoff i (update r i τ) =
        (F.toMWG hfin h0 u).toNormalForm.payoff i
          (update (F.toMWGProfile hfin h0 u r) i (F.toMWGStrategy hfin h0 u i τ)) := by
    intro r τ
    rw [← F.toMWGProfile_update, F.toMWG_toNormalForm_payoff]
    rfl
  refine ⟨(F.toMWGStrategy hfin h0 u i).symm s', by simpa using hs', fun r' hr' => ?_, ?_⟩
  · rw [key, key, Equiv.apply_symm_apply]
    exact hle _ hr'
  · obtain ⟨r', rfl⟩ := (F.toMWGProfile_bijective hfin h0 u).2 r
    refine ⟨r', hr, ?_⟩
    rw [key, key, Equiv.apply_symm_apply]
    exact hlt

/-- A deletion step of MWG's iterated weak dominance in the bridge tree's normal form is one in
the strategic form `outcomeNormalForm u` (sets pulled back along `toMWGStrategy`). -/
theorem toMWG_wdDeletionStep [DecidableEq N]
    {T T' : (i : N) → Set ((F.toMWG hfin h0 u).PureStrategy i)}
    (h : WDDeletionStep (F.toMWG hfin h0 u).toNormalForm T T') :
    WDDeletionStep (F.outcomeNormalForm u) (fun j => F.toMWGStrategy hfin h0 u j ⁻¹' T j)
      (fun j => F.toMWGStrategy hfin h0 u j ⁻¹' T' j) :=
  ⟨fun i => Set.preimage_mono (h.1 i),
    fun i σ hσ hσ' => F.toMWG_isWDominatedIn hfin h0 u T i σ (h.2 i _ hσ hσ')⟩

end ExtensiveGameForm

namespace ExtensiveGame

variable (G : ExtensiveGame N A) (hfin : G.form.H.Finite) [Finite A]

include hfin in
/-- **Strict backward induction, through the bridge** (MWG `eq_dirac_of_strict_bi`). In a
finite game, let `c` choose an action `c(h) ∈ A(h)` at every nonterminal history and let `sᶜ`
be the profile playing `c`. If at every nonterminal history `h` extending `h₀` the mover
`P(h)` strictly prefers the terminal history reached by `sᶜ` from `(h, c(h))` to the one reached
from `(h, a)`, for every other `a ∈ A(h)`, then every subgame perfect equilibrium takes the
action `c(h)` at every nonterminal history `h` extending `h₀`. -/
theorem bridge_act_eq_of_strict (c : List A → A)
    (hc : ∀ h, G.form.IsNonterminal h → h ++ [c h] ∈ G.form.H) {h₀ : List A}
    (hstrict : ∀ h (hh : G.form.IsNonterminal h), h₀ <+: h → ∀ a (ha : h ++ [a] ∈ G.form.H),
      a ≠ c h → Strict (G.pref (G.form.player h))
        (G.form.outcomeFrom (G.form.ofChoiceProfile c hc) (h ++ [c h]) (hc h hh))
        (G.form.outcomeFrom (G.form.ofChoiceProfile c hc) (h ++ [a]) ha))
    {s : Profile G.form.Strategy} (hs : G.IsSubgamePerfect s) :
    ∀ h (hh : G.form.IsNonterminal h), h₀ <+: h → G.form.act s h hh = c h := by
  classical
  have : Fintype A := Fintype.ofFinite A
  intro h hh hpre
  have h0 : G.form.IsNonterminal [] :=
    not_not.mp fun h0 => G.form.not_isNonterminal_of_nil h0 h hh
  have : Finite G.form.Terminal := G.form.finite_terminal (G.form.isFinite_iff.mpr hfin)
  obtain ⟨u, hu⟩ := G.exists_isPayoffRep
  set M := G.form.toMWG hfin h0 u with hM
  let c' : G.form.BridgeInfo hfin → A := fun k => c k.1
  have hc' : ∀ k, c' k ∈ M.avail k :=
    fun k => (G.form.mem_toMWG_avail hfin h0 u k).mpr
      (hc k.1 ((G.form.mem_bridgeDecisions hfin).mp k.2))
  have hdirac : (fun k => dirac (c' k)) =
      M.pureProfile (G.form.toMWGProfile hfin h0 u (G.form.ofChoiceProfile c hc)) := by
    funext k a
    rw [ExtensiveForm.pureProfile_apply _ _ (j := G.form.player k.1) rfl]
    change (if a = c k.1 then (1 : ℝ) else 0) = if c k.1 = a then 1 else 0
    simp only [eq_comm]
  have hstrict' : ∀ x, M.IsDecision x → h₀.reverse <:+ x → ∀ j, M.player (M.info x) = some j →
      ∀ a ∈ M.avail (M.info x), a ≠ c' (M.info x) →
        cont M (fun k => dirac (c' k)) (a :: x) j <
          cont M (fun k => dirac (c' k)) (c' (M.info x) :: x) j := by
    intro x hx hx₀ j hj a ha hne
    obtain ⟨g, rfl⟩ : ∃ g, x = g.reverse := ⟨x.reverse, (List.reverse_reverse x).symm⟩
    have hg : G.form.IsNonterminal g := by
      have := (G.form.toMWG_isDecision_iff hfin h0 u).mp hx
      rwa [List.reverse_reverse] at this
    rw [List.reverse_suffix] at hx₀
    rw [G.form.toMWG_info_reverse hfin h0 u hg] at hj ha hne ⊢
    have hj' : G.form.player g = j := Option.some_injective _ hj
    subst hj'
    have ha' := (G.form.mem_toMWG_avail hfin h0 u _).mp ha
    have e1 : a :: g.reverse = (g ++ [a]).reverse := by simp
    have e2 : c g :: g.reverse = (g ++ [c g]).reverse := by simp
    change cont M (fun k => dirac (c' k)) (a :: g.reverse) (G.form.player g) <
      cont M (fun k => dirac (c' k)) (c g :: g.reverse) (G.form.player g)
    rw [hdirac, e1, e2, G.form.toMWG_cont hfin h0 u _ _ ha',
      G.form.toMWG_cont hfin h0 u _ _ (hc g hg)]
    obtain ⟨-, hnot⟩ := hstrict g hg hx₀ a ha' hne
    exact lt_of_not_ge fun hge => hnot ((hu _ _ _).mpr hge)
  have hF := (G.toMWG_isSubgamePerfect_iff_isSPNE hfin h0 hu s).mp hs
  have hd : M.IsDecision h.reverse :=
    (G.form.toMWG_isDecision_iff hfin h0 u).mpr (by rwa [List.reverse_reverse])
  have key := eq_dirac_of_strict_bi M (G.form.toMWG_perfectInformation hfin h0 u)
    (G.form.toMWG_player_ne_none hfin h0 u) hc' hstrict' hF h.reverse hd
    (List.reverse_suffix.mpr hpre)
  have e := congrFun key (G.form.act s h hh)
  rw [assemble_pureB, G.form.toMWG_pureProfile_apply hfin h0 u s hh,
    G.form.toMWG_info_reverse hfin h0 u hh] at e
  simp only [dirac, ↓reduceIte] at e
  split_ifs at e with hc
  · exact hc
  · exact absurd e one_ne_zero

include hfin in
/-- **Backward induction and iterated weak dominance, through the bridge** (MWG
`exercise_9_D_1`, O&R §6.6, p. 109). In a finite game in which no player is indifferent
between two distinct terminal histories, with payoff representation `u`, some subgame perfect
equilibrium `s` survives an order of iterated elimination of weakly dominated strategies (MWG's
`WDDeletionStep`, pure dominance within the remaining sets) in the strategic form with payoffs
`u`, and every profile surviving that order has the outcome `O(s)`. -/
theorem bridge_dominanceBI [DecidableEq N] (u : N → G.form.Terminal → ℝ) (hu : G.IsPayoffRep u)
    (hni : ∀ i z z', G.pref i z z' → G.pref i z' z → z = z') :
    ∃ s, G.IsSubgamePerfect s ∧ ∃ T : (i : N) → Set (G.form.Strategy i),
      Relation.ReflTransGen (WDDeletionStep (G.form.outcomeNormalForm u))
        (MWG.SimultaneousMoveGames.fullSets G.form.Strategy) T ∧ (∀ i, s i ∈ T i) ∧
      ∀ t : Profile G.form.Strategy, (∀ i, t i ∈ T i) → G.form.outcome t = G.form.outcome s := by
  classical
  have : Fintype A := Fintype.ofFinite A
  by_cases h0 : G.form.IsNonterminal []
  · obtain ⟨s', hs', T, hT, hsT, hall⟩ := exercise_9_D_1 (G.form.toMWG hfin h0 u)
      (G.form.toMWG_perfectInformation hfin h0 u) (G.form.toMWG_player_ne_none hfin h0 u)
      (G.toMWG_payoff_injective hfin h0 hu hni)
    obtain ⟨s, rfl⟩ := (G.form.toMWGProfile_bijective hfin h0 u).2 s'
    refine ⟨s, (G.toMWG_isSubgamePerfect_iff_isSPNE hfin h0 hu s).mpr hs',
      fun j => G.form.toMWGStrategy hfin h0 u j ⁻¹' T j, ?_, fun i => hsT i, fun t ht => ?_⟩
    · exact Relation.ReflTransGen.lift
        (fun (T' : (i : N) → Set ((G.form.toMWG hfin h0 u).PureStrategy i)) j =>
          G.form.toMWGStrategy hfin h0 u j ⁻¹' T' j)
        (fun _ _ h => G.form.toMWG_wdDeletionStep hfin h0 u h) _ _ hT
    · have he := (hall (G.form.toMWGProfile hfin h0 u t) ht).2 (G.form.player [])
      rw [G.form.toMWG_toNormalForm_payoff, G.form.toMWG_toNormalForm_payoff] at he
      exact hu.injective hni _ he
  · let s : Profile G.form.Strategy :=
      fun _ g => absurd g.2.1 (G.form.not_isNonterminal_of_nil h0 g.1)
    have hsub : ∀ t : Profile G.form.Strategy, t = s := fun t => by
      funext i
      funext g
      exact absurd g.2.1 (G.form.not_isNonterminal_of_nil h0 g.1)
    exact ⟨s, fun _ h hh => absurd hh (G.form.not_isNonterminal_of_nil h0 h), _,
      Relation.ReflTransGen.refl, fun _ => Set.mem_univ _, fun t _ => by rw [hsub t]⟩

end ExtensiveGame

/-! ### Figure 96.2 through the bridge -/

/-- The game of Figure 96.2 has finitely many histories. -/
theorem fig96_2_H_finite : fig96_2Form.H.Finite :=
  fig96_2Form.isFinite_iff.mp (ExtensiveGameForm.ofList_isFinite _ _ _ _)

/-- The terminal histories of Figure 96.2 are `B`, `(A, L)` and `(A, R)`. -/
theorem fig96_2_terminal_cases (z : fig96_2Form.Terminal) :
    z.1 = Sum.inl [1] ∨ z.1 = Sum.inl [0, 2] ∨ z.1 = Sum.inl [0, 3] := by
  obtain ⟨z, hz⟩ := z
  cases z with
  | inl k =>
    have key : ∀ k ∈ fig96_2Histories, (∀ a : Fin 4, ¬∃ y ∈ fig96_2Histories, k ++ [a] = y) →
        k = [1] ∨ k = [0, 2] ∨ k = [0, 3] := by decide
    rcases key k (ExtensiveGameForm.mem_ofList.mp hz.1) hz.2 with h | h | h <;> simp [h]
  | inr x =>
    exact absurd hz (fig96_2Form.not_isInfiniteHistory_of_hasFiniteHorizon
      (fig96_2Form.hasFiniteHorizon_of_isFinite (fig96_2Form.isFinite_iff.mpr fig96_2_H_finite)) x)

/-- No player of Figure 96.2 is indifferent between two distinct terminal histories. -/
theorem fig96_2_no_indifference (i : Fin 2) (z z' : fig96_2Form.Terminal)
    (h1 : fig96_2Game.pref i z z') (h2 : fig96_2Game.pref i z' z) : z = z' := by
  have he : (fig96_2Payoff i z.1 : ℝ) = fig96_2Payoff i z'.1 := le_antisymm h2 h1
  have he' : fig96_2Payoff i z.1 = fig96_2Payoff i z'.1 := by exact_mod_cast he
  have key : ∀ i : Fin 2, ∀ k ∈ [[1], [0, 2], [0, 3]], ∀ k' ∈ [[1], [0, 2], [0, 3]],
      fig96_2Pay i k = fig96_2Pay i k' → k = k' := by decide
  apply Subtype.ext
  rcases fig96_2_terminal_cases z with hz | hz | hz <;>
    rcases fig96_2_terminal_cases z' with hz' | hz' | hz' <;>
    rw [hz, hz'] at he' ⊢ <;>
    exact congrArg Sum.inl (key i _ (by simp) _ (by simp) he')

/-- **Figure 96.2 through the bridge** (O&R, p. 97). The profile `(A, R)` is a subgame perfect
equilibrium (checked with the one deviation property for finite games,
`bridge_isSubgamePerfect_iff_oneDeviation`), and it is the only one (no player is indifferent
between two terminal histories, `bridge_isSubgamePerfect_unique`). The bridge tree has perfect
information and no moves of nature, and `(A, R)` induces a subgame perfect Nash equilibrium of
it (MWG Definition 9.B.2). -/
theorem bridge_fig96_2 :
    fig96_2Game.IsSubgamePerfect (prof2 (fig96_2Strat1 true) (fig96_2Strat2 false)) ∧
      (∀ s, fig96_2Game.IsSubgamePerfect s →
        s = prof2 (fig96_2Strat1 true) (fig96_2Strat2 false)) ∧
      (fig96_2Form.toMWG fig96_2_H_finite fig96_2_nt_nil
        (fun i z => (fig96_2Payoff i z.1 : ℝ))).PerfectInformation ∧
      IsSPNE (fig96_2Form.toMWG fig96_2_H_finite fig96_2_nt_nil
          (fun i z => (fig96_2Payoff i z.1 : ℝ)))
        (pureB _ (fig96_2Form.toMWGProfile fig96_2_H_finite fig96_2_nt_nil
          (fun i z => (fig96_2Payoff i z.1 : ℝ))
          (prof2 (fig96_2Strat1 true) (fig96_2Strat2 false)))) := by
  set s := prof2 (fig96_2Strat1 true) (fig96_2Strat2 false) with hs_def
  have t1 : fig96_2Form.IsFiniteTerminal [1] := by
    refine ⟨⟨[1], by decide, rfl⟩, fun a => ?_⟩
    change ¬∃ k ∈ fig96_2Histories, [1] ++ [a] = k
    revert a
    decide
  have t2 : fig96_2Form.IsFiniteTerminal [0, 2] := by
    refine ⟨⟨[0, 2], by decide, rfl⟩, fun a => ?_⟩
    change ¬∃ k ∈ fig96_2Histories, [0, 2] ++ [a] = k
    revert a
    decide
  have t3 : fig96_2Form.IsFiniteTerminal [0, 3] := by
    refine ⟨⟨[0, 3], by decide, rfl⟩, fun a => ?_⟩
    change ¬∃ k ∈ fig96_2Histories, [0, 3] ++ [a] = k
    revert a
    decide
  have eA : fig96_2Form.outcomeFrom s [0] fig96_2_nt_A.1 = ⟨Sum.inl [0, 3], t3⟩ := by
    rw [fig96_2Form.outcomeFrom_eq_append_act s fig96_2_nt_A]
    exact fig96_2Form.outcomeFrom_of_isFiniteTerminal s t3
  have eN : fig96_2Form.outcomeFrom s [] fig96_2_nt_nil.1 = ⟨Sum.inl [0, 3], t3⟩ := by
    rw [fig96_2Form.outcomeFrom_eq_append_act s fig96_2_nt_nil]
    exact eA
  have hspe : fig96_2Game.IsSubgamePerfect s := by
    refine (fig96_2Game.bridge_isSubgamePerfect_iff_oneDeviation fig96_2_H_finite s).mpr ?_
    intro h hh a ha
    rcases fig96_2_isNonterminal_iff.mp hh with rfl | rfl
    · have key : ∀ a, (∃ y ∈ fig96_2Histories, [] ++ [a] = y) → a = 0 ∨ a = 1 := by decide
      rcases key a ha with rfl | rfl
      · change (fig96_2Payoff 0 (fig96_2Form.outcomeFrom s [0] fig96_2_nt_A.1).1 : ℝ) ≤
          fig96_2Payoff 0 (fig96_2Form.outcomeFrom s [] fig96_2_nt_nil.1).1
        rw [eA, eN]
      · change (fig96_2Payoff 0 (fig96_2Form.outcomeFrom s [1] t1.1).1 : ℝ) ≤
          fig96_2Payoff 0 (fig96_2Form.outcomeFrom s [] fig96_2_nt_nil.1).1
        rw [eN, fig96_2Form.outcomeFrom_of_isFiniteTerminal s t1]
        norm_num [fig96_2Payoff, fig96_2Pay]
    · have key : ∀ a, (∃ y ∈ fig96_2Histories, [0] ++ [a] = y) → a = 2 ∨ a = 3 := by decide
      rcases key a ha with rfl | rfl
      · change (fig96_2Payoff 1 (fig96_2Form.outcomeFrom s [0, 2] t2.1).1 : ℝ) ≤
          fig96_2Payoff 1 (fig96_2Form.outcomeFrom s [0] fig96_2_nt_A.1).1
        rw [eA, fig96_2Form.outcomeFrom_of_isFiniteTerminal s t2]
        norm_num [fig96_2Payoff, fig96_2Pay]
      · change (fig96_2Payoff 1 (fig96_2Form.outcomeFrom s [0, 3] t3.1).1 : ℝ) ≤
          fig96_2Payoff 1 (fig96_2Form.outcomeFrom s [0] fig96_2_nt_A.1).1
        rw [eA, fig96_2Form.outcomeFrom_of_isFiniteTerminal s t3]
  have hu : fig96_2Game.IsPayoffRep fun i z => (fig96_2Payoff i z.1 : ℝ) := fun _ _ _ => Iff.rfl
  refine ⟨hspe, fun t ht => fig96_2Game.bridge_isSubgamePerfect_unique fig96_2_H_finite
    fig96_2_no_indifference ht hspe,
    fig96_2Form.toMWG_perfectInformation _ _ _, ?_⟩
  exact (fig96_2Game.toMWG_isSubgamePerfect_iff_isSPNE fig96_2_H_finite fig96_2_nt_nil hu s).mp
    hspe

/-- **Figure 96.2, strict backward induction through the bridge.** With `c` choosing `A` at
`∅` and `R` after `A`, the movers strictly prefer `c` at both nonterminal histories, so every
subgame perfect equilibrium plays `A` at `∅` and `R` after `A` (`bridge_act_eq_of_strict`,
with its strictness hypothesis verified). -/
theorem bridge_fig96_2_strict (s : Profile fig96_2Form.Strategy)
    (hs : fig96_2Game.IsSubgamePerfect s) :
    fig96_2Form.act s [] fig96_2_nt_nil = 0 ∧ fig96_2Form.act s [0] fig96_2_nt_A = 3 := by
  let c : List (Fin 4) → Fin 4 := fun h => if h = [] then 0 else 3
  have hc : ∀ h, fig96_2Form.IsNonterminal h → h ++ [c h] ∈ fig96_2Form.H := by
    intro h hh
    rcases fig96_2_isNonterminal_iff.mp hh with rfl | rfl
    · exact ⟨[0], by decide, rfl⟩
    · exact ⟨[0, 3], by decide, rfl⟩
  have t1 : fig96_2Form.IsFiniteTerminal [1] := by
    refine ⟨⟨[1], by decide, rfl⟩, fun a => ?_⟩
    change ¬∃ k ∈ fig96_2Histories, [1] ++ [a] = k
    revert a
    decide
  have t2 : fig96_2Form.IsFiniteTerminal [0, 2] := by
    refine ⟨⟨[0, 2], by decide, rfl⟩, fun a => ?_⟩
    change ¬∃ k ∈ fig96_2Histories, [0, 2] ++ [a] = k
    revert a
    decide
  have t3 : fig96_2Form.IsFiniteTerminal [0, 3] := by
    refine ⟨⟨[0, 3], by decide, rfl⟩, fun a => ?_⟩
    change ¬∃ k ∈ fig96_2Histories, [0, 3] ++ [a] = k
    revert a
    decide
  set sc := fig96_2Form.ofChoiceProfile c hc
  have eA : fig96_2Form.outcomeFrom sc [0] fig96_2_nt_A.1 = ⟨Sum.inl [0, 3], t3⟩ := by
    rw [fig96_2Form.outcomeFrom_eq_append_act sc fig96_2_nt_A]
    exact fig96_2Form.outcomeFrom_of_isFiniteTerminal sc t3
  have hstrict : ∀ h (hh : fig96_2Form.IsNonterminal h), [] <+: h →
      ∀ a (ha : h ++ [a] ∈ fig96_2Form.H), a ≠ c h →
        Strict (fig96_2Game.pref (fig96_2Form.player h))
          (fig96_2Form.outcomeFrom sc (h ++ [c h]) (hc h hh))
          (fig96_2Form.outcomeFrom sc (h ++ [a]) ha) := by
    intro h hh _ a ha hne
    rcases fig96_2_isNonterminal_iff.mp hh with rfl | rfl
    · have key : ∀ a, (∃ y ∈ fig96_2Histories, [] ++ [a] = y) → a = 0 ∨ a = 1 := by decide
      rcases key a ha with rfl | rfl
      · exact absurd rfl hne
      · change (fig96_2Payoff 0 (fig96_2Form.outcomeFrom sc [1] t1.1).1 : ℝ) ≤
            fig96_2Payoff 0 (fig96_2Form.outcomeFrom sc [0] fig96_2_nt_A.1).1 ∧
          ¬(fig96_2Payoff 0 (fig96_2Form.outcomeFrom sc [0] fig96_2_nt_A.1).1 : ℝ) ≤
            fig96_2Payoff 0 (fig96_2Form.outcomeFrom sc [1] t1.1).1
        rw [eA, fig96_2Form.outcomeFrom_of_isFiniteTerminal sc t1]
        norm_num [fig96_2Payoff, fig96_2Pay]
    · have key : ∀ a, (∃ y ∈ fig96_2Histories, [0] ++ [a] = y) → a = 2 ∨ a = 3 := by decide
      rcases key a ha with rfl | rfl
      · change (fig96_2Payoff 1 (fig96_2Form.outcomeFrom sc [0, 2] t2.1).1 : ℝ) ≤
            fig96_2Payoff 1 (fig96_2Form.outcomeFrom sc [0, 3] t3.1).1 ∧
          ¬(fig96_2Payoff 1 (fig96_2Form.outcomeFrom sc [0, 3] t3.1).1 : ℝ) ≤
            fig96_2Payoff 1 (fig96_2Form.outcomeFrom sc [0, 2] t2.1).1
        rw [fig96_2Form.outcomeFrom_of_isFiniteTerminal sc t2,
          fig96_2Form.outcomeFrom_of_isFiniteTerminal sc t3]
        norm_num [fig96_2Payoff, fig96_2Pay]
      · exact absurd rfl hne
  have key := fig96_2Game.bridge_act_eq_of_strict fig96_2_H_finite c hc hstrict hs
  exact ⟨key [] fig96_2_nt_nil List.nil_prefix, key [0] fig96_2_nt_A List.nil_prefix⟩

/-- **Figure 96.2, iterated weak dominance through the bridge** (an instance of
`bridge_dominanceBI`): some order of iterated elimination of weakly dominated strategies in the
strategic form of Figure 96.2 leaves only profiles with the subgame perfect outcome `(A, R)`. -/
theorem bridge_fig96_2_dominance :
    ∃ T : (i : Fin 2) → Set (fig96_2Form.Strategy i),
      Relation.ReflTransGen
        (WDDeletionStep (fig96_2Form.outcomeNormalForm fun i z => (fig96_2Payoff i z.1 : ℝ)))
        (MWG.SimultaneousMoveGames.fullSets fig96_2Form.Strategy) T ∧
      (∀ i, prof2 (fig96_2Strat1 true) (fig96_2Strat2 false) i ∈ T i) ∧
      ∀ t : Profile fig96_2Form.Strategy, (∀ i, t i ∈ T i) →
        fig96_2Form.outcome t = ⟨Sum.inl [0, 3], fig96_2Path_isFiniteTerminal true false⟩ := by
  obtain ⟨s, hs, T, hT, hsT, hall⟩ := fig96_2Game.bridge_dominanceBI fig96_2_H_finite
    (fun i z => (fig96_2Payoff i z.1 : ℝ)) (fun _ _ _ => Iff.rfl) fig96_2_no_indifference
  have e := bridge_fig96_2.2.1 s hs
  subst e
  refine ⟨T, hT, hsT, fun t ht => ?_⟩
  rw [hall t ht, fig96_2_outcome]
  rfl

end OR.PerfectInformation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Subgame perfect equilibrium: one deviation property and Kuhn's theorem (O&R §6.2, pp. 97-100)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 6, §6.2 "Subgame Perfect
Equilibrium" (pp. 97-100): the one deviation property (Lemma 98.2), Kuhn's theorem
(Proposition 99.2), backward induction as the set of subgame perfect equilibria, uniqueness
without indifference, Stackelberg games (Example 97.3, Exercise 98.1), Exercises 99.1 and 100.1,
the subgame perfect equilibria of Figures 96.2 and 91.1, and chess.

## Reusable results (for the later extensive-game projects)

* `ExtensiveGameForm.hasFiniteHorizon_induction`: induction on the length of subgames in a
  finite horizon game form; `existsUnique_isLength` (the length `ℓ(Γ)`, `IsLength`);
  `actionSet_finite` (finite games have finite `A(h)`); `outcomeFrom_of_not_isNonterminal`,
  `isSeqPrefix_outcomeFrom`, `exists_not_isNonterminal_playFrom_of_finite` (plays stop when
  there is no infinite history).
* `ExtensiveGame.isSubgamePerfect_iff_oneDeviation`: **one deviation property** for every game
  with no infinite history (all terminal histories finite), any action sets, preferences as the
  primitive; `isSubgamePerfect_iff_oneDeviation_of_hasFiniteHorizon` / `one_deviation_property`
  for finite horizon games; the key step `pref_outcomeFrom_of_noProfitableOneDeviation` (an
  induction along the play of the deviating profile).
* `ExtensiveGame.exists_isSubgamePerfect_of_hasFiniteHorizon`: **backward induction** gives a
  subgame perfect equilibrium in every finite horizon game with finitely many actions after
  each history (any action type, preferences); built by well-founded recursion
  (`LongerHistory`, `biChoice`, `biProfile`, `biProfile_noProfitableOneDeviation`).
* `ExtensiveGame.outcomeFrom_eq_of_isSubgamePerfect`, `isSubgamePerfect_unique`: in a finite
  horizon game without indifference all subgame perfect equilibria coincide.
* `exists_pref_best`: a preference relation has a best element on a finite nonempty set.

## Book items

* **Lemma 98.2**: `lemma_98_2` (as printed, with subgames and deviations at the initial history
  only), `one_deviation_property`; the bridge cross-check `lemma_98_2_bridge` (MWG
  `isSPNE_iff_oneShotOptimal`).
* **Proposition 99.2** (Kuhn): `proposition_99_2` (direct, book hypotheses), alias
  `kuhn_theorem`, and `proposition_99_2_bridge` (MWG `exists_backwardInduction`, finite action
  type).
* **Example 97.3**: `stackelbergGame`, `IsStackelbergSolution`, `example_97_3_a` (with the
  needed best-reply hypothesis; `example_97_3_a_printed_false`), `example_97_3_c` (with the
  needed nonemptiness; `example_97_3_c_printed_false`), instances `example_97_3_instance`;
  **Exercise 98.1**: `exercise_98_1`.
* **Exercise 99.1**: `exercise_99_1` (stop-or-continue game, `stopForm`); **Exercise 100.1**:
  `exercise_100_1_1` (choose a number in `[0, 1)`), `exercise_100_1_2` (stop-or-continue with
  increasing payoffs).
* Claims: `claim_6_2_c` (Figures 96.2 and 91.1), `claim_6_1_u_spe`, `claim_6_2_e`,
  `claim_6_2_f` (backward induction = set of SPE), `claim_6_2_h` (chess; instance
  `claim_6_2_h_instance`), `claim_6_2_j`, `claim_6_2_k` (direct, any action type),
  `claim_6_2_k_bridge`, `claim_6_2_k_fig96_2`.

## Departures

* Lemma 98.2 is proved by induction along the deviating play instead of the book's minimal
  counterexample (whose first step is asserted without proof); it needs only that every terminal
  history is finite.
* Example 97.3: "some SPE correspond to solutions" needs a best reply of the follower to every
  action of the leader, and "compact action sets and continuous payoffs give a solution" needs
  nonempty action sets.
-/

namespace OR.PerfectInformation

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function

variable {N A : Type*}

/-! ### General tools: plays that stop, induction on the remaining length -/

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A)

/-- A history `h` is an initial segment of the terminal history reached from it. -/
theorem isSeqPrefix_outcomeFrom (s : Profile F.Strategy) {h : List A} (hh : h ∈ F.H) :
    IsSeqPrefix h (F.outcomeFrom s h hh).1 :=
  F.reaches_outcomeFrom s h hh 0

/-- The terminal history reached from a history that is not nonterminal is that history. -/
theorem outcomeFrom_of_not_isNonterminal (s : Profile F.Strategy) {h : List A} (hh : h ∈ F.H)
    (hn : ¬F.IsNonterminal h) :
    F.outcomeFrom s h hh = ⟨Sum.inl h, hh, fun a ha => hn ⟨hh, a, ha⟩⟩ :=
  F.outcomeFrom_of_isFiniteTerminal s ⟨hh, fun a ha => hn ⟨hh, a, ha⟩⟩

/-- If the game form has no infinite history (every terminal history is finite), every play
stops: from every history, some `playFrom s h n` is not nonterminal. -/
theorem exists_not_isNonterminal_playFrom_of_finite
    (hinf : ∀ x, ¬F.IsInfiniteHistory x) (s : Profile F.Strategy) {h : List A} (hh : h ∈ F.H) :
    ∃ n, ¬F.IsNonterminal (F.playFrom s h n) := by
  by_contra hc
  have hall : ∀ n, F.IsNonterminal (F.playFrom s h n) := fun n => not_not.mp fun hn => hc ⟨n, hn⟩
  obtain ⟨x, hx, -⟩ := F.exists_eq_inr_of_reaches s (F.reaches_outcomeFrom s h hh) hall
  have hz := (F.outcomeFrom s h hh).2
  rw [hx] at hz
  exact hinf x hz

/-- A game form with a finite horizon has no infinite history. -/
theorem not_isInfiniteHistory_of_finiteHorizon (hF : F.HasFiniteHorizon) :
    ∀ x, ¬F.IsInfiniteHistory x :=
  F.not_isInfiniteHistory_of_hasFiniteHorizon hF

/-- **Induction on the length of subgames** (the induction of O&R, Proposition 99.2 and
Exercise 100.2). In a game form with a finite horizon, a property of histories holds at every
history if it holds at `h` whenever it holds at every `(h, a) ∈ H`. -/
theorem hasFiniteHorizon_induction (hF : F.HasFiniteHorizon) {P : List A → Prop}
    (step : ∀ h ∈ F.H, (∀ a, h ++ [a] ∈ F.H → P (h ++ [a])) → P h) : ∀ h ∈ F.H, P h := by
  obtain ⟨L, hL⟩ := hF
  have key : ∀ k, ∀ h ∈ F.H, L - h.length ≤ k → P h := by
    intro k
    induction k with
    | zero =>
      intro h hh hk
      refine step h hh fun a ha => absurd (hL _ ha) ?_
      simp only [List.length_append, List.length_singleton]
      omega
    | succ k ih =>
      intro h hh hk
      refine step h hh fun a ha => ih _ ha ?_
      simp only [List.length_append, List.length_singleton]
      omega
  exact fun h hh => key _ h hh le_rfl

/-- In a game form with finitely many histories every set `A(h)` is finite. -/
theorem actionSet_finite (hF : F.H.Finite) (h : List A) : (F.actionSet h).Finite :=
  hF.preimage fun _ _ _ _ e => by simpa using e

/-- `ℓ(Γ) = L`: `L` is the length of the longest history (O&R, p. 98). -/
def IsLength (L : ℕ) : Prop := (∃ h ∈ F.H, h.length = L) ∧ ∀ h ∈ F.H, h.length ≤ L

/-- A game form with a finite horizon has a well-defined length `ℓ(Γ)` (O&R, p. 98). -/
theorem existsUnique_isLength (hF : F.HasFiniteHorizon) : ∃! L, F.IsLength L := by
  classical
  have hex : ∃ L, ∀ h ∈ F.H, h.length ≤ L := hF
  refine ⟨Nat.find hex, ⟨?_, Nat.find_spec hex⟩, fun L hL => ?_⟩
  · by_contra hc
    simp only [not_exists, not_and] at hc
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · exact hc [] F.nil_mem (by simp [h0])
    · have hle : ∀ h ∈ F.H, h.length ≤ Nat.find hex - 1 := fun h hh => by
        have h1 := Nat.find_spec hex h hh
        have h2 := hc h hh
        omega
      exact Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex) hle
  · obtain ⟨⟨h, hh, rfl⟩, hL'⟩ := hL
    exact le_antisymm (Nat.find_spec hex h hh) (Nat.find_min' hex hL')

end ExtensiveGameForm

/-! ### Lemma 98.2: the one deviation property -/

namespace ExtensiveGame

variable (G : ExtensiveGame N A)

/-- The step of the one deviation argument, along the play of the deviating profile `t`: if
`s` has no profitable one-shot deviation and `t` differs from `s` at most in player `i`'s
strategy, then `i` weakly prefers the terminal history reached by `s` from `h` to the one
reached by `t`, whenever the play of `t` from `h` stops (after `n` moves). -/
theorem pref_outcomeFrom_of_noProfitableOneDeviation {s : Profile G.form.Strategy}
    (hd : G.NoProfitableOneDeviation s) {i : N} {t : Profile G.form.Strategy}
    (ht : others t i = others s i) :
    ∀ (n : ℕ) (h : List A) (hh : h ∈ G.form.H), ¬G.form.IsNonterminal (G.form.playFrom t h n) →
      G.pref i (G.form.outcomeFrom s h hh) (G.form.outcomeFrom t h hh) := by
  intro n
  induction n with
  | zero =>
    intro h hh hn
    rw [G.form.outcomeFrom_of_not_isNonterminal s hh hn,
      G.form.outcomeFrom_of_not_isNonterminal t hh hn]
    exact (G.isPreference i).refl _
  | succ n ih =>
    intro h hh hn
    by_cases hnt : G.form.IsNonterminal h
    · set b := G.form.act t h hnt with hb
      have hb' : h ++ [b] ∈ G.form.H := G.form.act_mem t h hnt
      have h1 : G.form.playFrom t h 1 = h ++ [b] := by
        rw [G.form.playFrom_succ, G.form.playFrom_zero, G.form.step_of_isNonterminal t hnt]
      have hn' : ¬G.form.IsNonterminal (G.form.playFrom t (h ++ [b]) n) := by
        rw [← h1, G.form.playFrom_add]
        exact hn
      have hrec := ih (h ++ [b]) hb' hn'
      rw [G.form.outcomeFrom_eq_append_act t hnt]
      refine (G.isPreference i).trans _ _ _ ?_ hrec
      by_cases hpi : G.form.player h = i
      · subst hpi
        exact hd h hnt b hb'
      · have hts : t (G.form.player h) = s (G.form.player h) := congrFun ht ⟨_, hpi⟩
        have hab : G.form.act s h hnt = b := by
          simp only [hb, ExtensiveGameForm.act, hts]
        rw [G.form.outcomeFrom_eq_append_act s hnt]
        have e : G.form.outcomeFrom s (h ++ [G.form.act s h hnt]) (G.form.act_mem s h hnt) =
            G.form.outcomeFrom s (h ++ [b]) hb' :=
          G.form.outcomeFrom_congr s (by rw [hab]) _ _
        rw [e]
        exact (G.isPreference _).refl _
    · rw [G.form.outcomeFrom_of_not_isNonterminal s hh hnt,
        G.form.outcomeFrom_of_not_isNonterminal t hh hnt]
      exact (G.isPreference i).refl _

/-- **The one deviation property for games whose terminal histories are all finite** (general
form of O&R Lemma 98.2, p. 98). If the game has no infinite history, a strategy profile is a
subgame perfect equilibrium iff at every nonterminal history `h` the mover `P(h)` cannot gain
by changing only his action at `h`. No finiteness of the action sets is needed. -/
theorem isSubgamePerfect_iff_oneDeviation (hinf : ∀ x, ¬G.form.IsInfiniteHistory x)
    (s : Profile G.form.Strategy) :
    G.IsSubgamePerfect s ↔ G.NoProfitableOneDeviation s := by
  refine ⟨IsSubgamePerfect.noProfitableOneDeviation, fun hd => ?_⟩
  rw [isSubgamePerfect_iff_outcomeFrom]
  intro h hh t ht
  obtain ⟨n, hn⟩ := G.form.exists_not_isNonterminal_playFrom_of_finite hinf t hh.1
  exact G.pref_outcomeFrom_of_noProfitableOneDeviation hd ht n h hh.1 hn

/-- **The one deviation property for finite horizon games** (O&R, Lemma 98.2, p. 98, in the
book's generality: any action sets, preference relations). A strategy profile of a finite
horizon game is a subgame perfect equilibrium iff no player can gain by changing his action at
a single history. -/
theorem isSubgamePerfect_iff_oneDeviation_of_hasFiniteHorizon
    (hF : G.form.HasFiniteHorizon) (s : Profile G.form.Strategy) :
    G.IsSubgamePerfect s ↔ G.NoProfitableOneDeviation s :=
  G.isSubgamePerfect_iff_oneDeviation (G.form.not_isInfiniteHistory_of_finiteHorizon hF) s

/-- Restricting a unilateral change commutes with restriction to a subgame. -/
theorem restrictProfile_update [DecidableEq N] (h : List A) (hh : h ∈ G.form.H)
    (s : Profile G.form.Strategy) (i : N) (σ : G.form.Strategy i) :
    G.form.restrictProfile h hh (update s i σ) =
      update (G.form.restrictProfile h hh s) i (G.form.restrict h hh σ) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [ExtensiveGameForm.restrictProfile]
  · simp [ExtensiveGameForm.restrictProfile, update_of_ne hj]

/-- **Lemma 98.2** (O&R, p. 98), as printed. Let `Γ` be a finite horizon extensive game with
perfect information. `s*` is a subgame perfect equilibrium iff for every player `i` and every
(nonterminal) history `h` with `P(h) = i`, `O_h(s*₋ᵢ|h, s*ᵢ|h) ≿ᵢ|h O_h(s*₋ᵢ|h, sᵢ)` for every
strategy `sᵢ` of `i` in `Γ(h)` that differs from `s*ᵢ|h` only in the action it prescribes after
the initial history `∅` of `Γ(h)`. (Our proof is by induction along the deviating play,
`pref_outcomeFrom_of_noProfitableOneDeviation`, rather than the book's minimal counterexample;
it needs only that every terminal history is finite.) -/
theorem lemma_98_2 [DecidableEq N] (hF : G.form.HasFiniteHorizon) (s : Profile G.form.Strategy) :
    G.IsSubgamePerfect s ↔
      ∀ (i : N) (h : List A) (hh : G.form.IsNonterminal h), G.form.player h = i →
        ∀ si : (G.form.subform h hh.1).Strategy i,
          (∀ g : {g : List A // (G.form.subform h hh.1).IsNonterminal g ∧
              (G.form.subform h hh.1).player g = i},
            g.1 ≠ [] → si g = G.form.restrict h hh.1 (s i) g) →
          (G.subgame h hh.1).pref i
            ((G.form.subform h hh.1).outcome (G.form.restrictProfile h hh.1 s))
            ((G.form.subform h hh.1).outcome
              (update (G.form.restrictProfile h hh.1 s) i si)) := by
  classical
  constructor
  · intro hs i h hh hp si _
    exact (G.definition_97_2 s).mp hs i h hh hp si
  · intro hp
    refine (G.isSubgamePerfect_iff_oneDeviation_of_hasFiniteHorizon hF s).mpr ?_
    intro h hh a ha
    set σ := G.form.deviateAt (s (G.form.player h)) h a ha with hσ
    have hagree : ∀ g : {g : List A // (G.form.subform h hh.1).IsNonterminal g ∧
        (G.form.subform h hh.1).player g = G.form.player h},
        g.1 ≠ [] → G.form.restrict h hh.1 σ g = G.form.restrict h hh.1 (s _) g := by
      intro g hg
      apply Subtype.ext
      have hne : h ++ g.1 ≠ h := fun e => hg (by simpa using e)
      simp [ExtensiveGameForm.restrict, hσ, ExtensiveGameForm.deviateAt, hne]
    have := hp _ h hh rfl (G.form.restrict h hh.1 σ) hagree
    rw [← G.restrictProfile_update] at this
    change G.pref _ (G.form.embed h hh.1 _) (G.form.embed h hh.1 _) at this
    rw [← G.form.outcomeFrom_eq_embed, ← G.form.outcomeFrom_eq_embed,
      G.form.outcomeFrom_update_deviateAt s hh ha] at this
    exact this

/-- **Lemma 98.2** (O&R, p. 98), alias: the one deviation property. -/
theorem one_deviation_property (hF : G.form.HasFiniteHorizon) (s : Profile G.form.Strategy) :
    G.IsSubgamePerfect s ↔ G.NoProfitableOneDeviation s :=
  G.isSubgamePerfect_iff_oneDeviation_of_hasFiniteHorizon hF s

/-- **Lemma 98.2 for finite games, cross-check through the bridge to MWG.** For a finite game
with a finite type of actions, the direct proof and MWG's `isSPNE_iff_oneShotOptimal` (through
`bridge_isSubgamePerfect_iff_oneDeviation`) give the same characterisation. -/
theorem lemma_98_2_bridge [Finite A] (hF : G.form.IsFinite) (s : Profile G.form.Strategy) :
    (G.IsSubgamePerfect s ↔ G.NoProfitableOneDeviation s) ∧
      (G.IsSubgamePerfect s ↔ G.NoProfitableOneDeviation s) :=
  ⟨G.one_deviation_property (G.form.hasFiniteHorizon_of_isFinite hF) s,
    G.bridge_isSubgamePerfect_iff_oneDeviation (G.form.isFinite_iff.mp hF) s⟩

end ExtensiveGame

/-! ### Proposition 99.2: Kuhn's theorem, by backward induction with preferences -/

/-- A preference relation has a best element of `f` on every nonempty finite set: some
`a ∈ S` with `f a ≿ f b` for all `b ∈ S`. -/
theorem exists_pref_best {ι X : Type*} {r : X → X → Prop} (hr : IsPreference r) {S : Set ι}
    (hS : S.Finite) (hne : S.Nonempty) (f : ι → X) : ∃ a ∈ S, ∀ b ∈ S, r (f a) (f b) := by
  classical
  obtain ⟨T, rfl⟩ : ∃ T : Finset ι, (T : Set ι) = S := ⟨hS.toFinset, hS.coe_toFinset⟩
  simp only [Finset.mem_coe] at *
  induction T using Finset.induction_on with
  | empty => simp at hne
  | insert x T hx ih =>
    rcases T.eq_empty_or_nonempty with rfl | hT
    · exact ⟨x, by simp, fun b hb => by
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact hr.refl _
      · simp at hb'⟩
    · obtain ⟨a, ha, hmax⟩ := ih (Finset.finite_toSet T) (Finset.coe_nonempty.mpr hT)
      rcases hr.complete (f a) (f x) with h | h
      · refine ⟨a, Finset.mem_insert_of_mem ha, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact h
        · exact hmax b hb
      · refine ⟨x, Finset.mem_insert_self x T, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hr.refl _
        · exact hr.trans _ _ _ h (hmax b hb)

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A)

/-- The relation "`h'` is a strictly longer history than `h`", well founded in a finite horizon
game form; backward induction recurses along it. -/
def LongerHistory (h' h : List A) : Prop := h' ∈ F.H ∧ h.length < h'.length

theorem longerHistory_wf (hF : F.HasFiniteHorizon) : WellFounded F.LongerHistory := by
  obtain ⟨L, hL⟩ := hF
  refine Subrelation.wf (r := InvImage (· < ·) fun h : List A => L - h.length) ?_
    (InvImage.wf _ Nat.lt_wfRel.wf)
  intro h' h hh'
  have := hL _ hh'.1
  change L - h'.length < L - h.length
  have := hh'.2
  omega

open Classical in
/-- The choice `c` made admissible: `c g` where `(g, c g)` is a history, the default `d g`
otherwise. -/
noncomputable def admissible (d c : List A → A) (g : List A) : A :=
  if g ++ [c g] ∈ F.H then c g else d g

theorem admissible_mem {d : List A → A} (hd : ∀ g, F.IsNonterminal g → g ++ [d g] ∈ F.H)
    (c : List A → A) {g : List A} (hg : F.IsNonterminal g) : g ++ [F.admissible d c g] ∈ F.H := by
  classical
  unfold admissible
  split_ifs with h
  · exact h
  · exact hd g hg

/-- The profile in which every mover takes the admissible version of the choice `c`. -/
noncomputable def choiceProfile {d : List A → A} (hd : ∀ g, F.IsNonterminal g → g ++ [d g] ∈ F.H)
    (c : List A → A) : Profile F.Strategy :=
  F.ofChoiceProfile (F.admissible d c) fun _ hg => F.admissible_mem hd c hg

end ExtensiveGameForm

namespace ExtensiveGame

variable (G : ExtensiveGame N A)

open Classical in
/-- The backward induction choice at `h` given the profile `s` on the longer histories: a
`≿_{P(h)}`-maximiser of the terminal histories `R(h, a)` reached from `(h, a)`, `a ∈ A(h)`
(O&R, proof of Proposition 99.2), if there is one; the default `d h` otherwise. -/
noncomputable def biBest (d : List A → A) (s : Profile G.form.Strategy) (h : List A) : A :=
  if hex : ∃ a, ∃ ha : h ++ [a] ∈ G.form.H, ∀ b (hb : h ++ [b] ∈ G.form.H),
      G.pref (G.form.player h) (G.form.outcomeFrom s (h ++ [a]) ha)
        (G.form.outcomeFrom s (h ++ [b]) hb)
  then hex.choose else d h

open Classical in
/-- One step of the backward induction recursion: the choice at `h` computed from the choices
`rec` at the longer histories. -/
noncomputable def biStep {d : List A → A} (hd : ∀ g, G.form.IsNonterminal g → g ++ [d g] ∈ G.form.H)
    (h : List A) (rec : (h' : List A) → G.form.LongerHistory h' h → A) : A :=
  G.biBest d (G.form.choiceProfile hd fun g => if hg : G.form.LongerHistory g h then rec g hg
    else d g) h

/-- The backward induction choice function (O&R, proof of Proposition 99.2), defined by
well-founded recursion on the remaining length of the game. -/
noncomputable def biChoice (hwf : WellFounded G.form.LongerHistory) {d : List A → A}
    (hd : ∀ g, G.form.IsNonterminal g → g ++ [d g] ∈ G.form.H) : List A → A :=
  hwf.fix (G.biStep hd)

/-- The backward induction profile. -/
noncomputable def biProfile (hwf : WellFounded G.form.LongerHistory) {d : List A → A}
    (hd : ∀ g, G.form.IsNonterminal g → g ++ [d g] ∈ G.form.H) : Profile G.form.Strategy :=
  G.form.choiceProfile hd (G.biChoice hwf hd)

/-- **Backward induction** (O&R, proof of Proposition 99.2). In a finite horizon game in which
the set `A(h)` is finite after every nonterminal history, the backward induction profile has no
profitable one-shot deviation. -/
theorem biProfile_noProfitableOneDeviation (hwf : WellFounded G.form.LongerHistory)
    {d : List A → A} (hd : ∀ g, G.form.IsNonterminal g → g ++ [d g] ∈ G.form.H)
    (hA : ∀ h, G.form.IsNonterminal h → (G.form.actionSet h).Finite) :
    G.NoProfitableOneDeviation (G.biProfile hwf hd) := by
  classical
  intro h hh a ha
  set c := G.biChoice hwf hd with hc
  set s := G.biProfile hwf hd with hs
  set c' : List A → A := fun g => if hg : G.form.LongerHistory g h then c g else d g with hc'
  set s' := G.form.choiceProfile hd c' with hs'
  have hfix : c h = G.biBest d s' h := by
    rw [hc, biChoice, WellFounded.fix_eq]
    rfl
  -- the outcomes after `(h, b)` are the same under `s'` and `s`
  have hsame : ∀ b (hb : h ++ [b] ∈ G.form.H),
      G.form.outcomeFrom s' (h ++ [b]) hb = G.form.outcomeFrom s (h ++ [b]) hb := by
    intro b hb
    refine G.form.outcomeFrom_eq_of_playFrom_eq hb (G.form.playFrom_eq_of_act_eq ?_)
    intro q hq hpre
    have hlong : G.form.LongerHistory q h := by
      refine ⟨hq.1, ?_⟩
      have := hpre.length_le
      simp only [List.length_append, List.length_singleton] at this
      omega
    change G.form.admissible d c' q = G.form.admissible d c q
    simp only [ExtensiveGameForm.admissible, hc', hlong, ↓reduceDIte]
  -- a best action exists at `h`
  obtain ⟨a₀, ha₀, hbest⟩ := exists_pref_best (G.isPreference (G.form.player h)) (hA h hh)
    ⟨a, ha⟩ fun b => if hb : h ++ [b] ∈ G.form.H then G.form.outcomeFrom s' (h ++ [b]) hb
      else G.form.outcomeFrom s' h hh.1
  have hex : ∃ a, ∃ ha : h ++ [a] ∈ G.form.H, ∀ b (hb : h ++ [b] ∈ G.form.H),
      G.pref (G.form.player h) (G.form.outcomeFrom s' (h ++ [a]) ha)
        (G.form.outcomeFrom s' (h ++ [b]) hb) := by
    refine ⟨a₀, ha₀, fun b hb => ?_⟩
    have := hbest b hb
    simp only [ExtensiveGameForm.mem_actionSet] at ha₀ hb
    simpa [ha₀, hb] using this
  have hch : c h = hex.choose := by
    rw [hfix]
    simp only [biBest, hex, ↓reduceDIte]
  obtain ⟨hmem, hmax⟩ := hex.choose_spec
  -- the action of `s` at `h` is `c h`
  have hact : G.form.act s h hh = c h := by
    change G.form.admissible d c h = c h
    have hm : h ++ [c h] ∈ G.form.H := by rw [hch]; exact hmem
    simp only [ExtensiveGameForm.admissible, hm, ↓reduceIte]
  have e1 : G.form.outcomeFrom s h hh.1 = G.form.outcomeFrom s (h ++ [hex.choose]) hmem := by
    rw [G.form.outcomeFrom_eq_append_act s hh]
    exact G.form.outcomeFrom_congr s (by rw [hact, hch]) _ _
  rw [e1, ← hsame _ hmem, ← hsame a ha]
  exact hmax a ha

/-- **Backward induction gives a subgame perfect equilibrium** (general form of O&R,
Proposition 99.2, p. 99): a finite horizon extensive game with perfect information in which the
set `A(h)` of actions is finite after every nonterminal history has a subgame perfect
equilibrium. Preferences are the primitive; the action type may be infinite. -/
theorem exists_isSubgamePerfect_of_hasFiniteHorizon (hF : G.form.HasFiniteHorizon)
    (hA : ∀ h, G.form.IsNonterminal h → (G.form.actionSet h).Finite) :
    ∃ s, G.IsSubgamePerfect s := by
  classical
  by_cases hne : Nonempty A
  · obtain ⟨a₀⟩ := hne
    let d : List A → A := fun g => if hg : G.form.IsNonterminal g then hg.2.choose else a₀
    have hd : ∀ g, G.form.IsNonterminal g → g ++ [d g] ∈ G.form.H := by
      intro g hg
      simp only [d, hg, ↓reduceDIte]
      exact hg.2.choose_spec
    refine ⟨G.biProfile (G.form.longerHistory_wf hF) hd, ?_⟩
    exact (G.one_deviation_property hF _).mpr
      (G.biProfile_noProfitableOneDeviation _ hd hA)
  · have hno : ∀ h, ¬G.form.IsNonterminal h := fun h hh => hne ⟨hh.2.choose⟩
    exact ⟨fun _ g => absurd g.2.1 (hno g.1), fun _ h hh => absurd hh (hno h)⟩

/-- **Proposition 99.2** (O&R, p. 99; Kuhn's theorem). Every finite extensive game with perfect
information has a subgame perfect equilibrium. Proved directly by backward induction with the
preference relations (no payoff representation, any action type): a finite game has a finite
horizon and finitely many actions after each history. -/
theorem proposition_99_2 (hF : G.form.IsFinite) : ∃ s, G.IsSubgamePerfect s :=
  G.exists_isSubgamePerfect_of_hasFiniteHorizon (G.form.hasFiniteHorizon_of_isFinite hF)
    fun h _ => G.form.actionSet_finite (G.form.isFinite_iff.mp hF) h

/-- **Kuhn's theorem** (O&R, Proposition 99.2, p. 99), alias of `proposition_99_2`. -/
theorem kuhn_theorem (hF : G.form.IsFinite) : ∃ s, G.IsSubgamePerfect s :=
  G.proposition_99_2 hF

/-- **Proposition 99.2 through the bridge** (O&R, p. 99): for a finite game with a finite type
of actions, MWG's backward induction (`exists_backwardInduction`, via
`bridge_exists_isSubgamePerfect`) also gives a subgame perfect equilibrium. -/
theorem proposition_99_2_bridge [Finite A] (hF : G.form.IsFinite) :
    ∃ s, G.IsSubgamePerfect s :=
  G.bridge_exists_isSubgamePerfect (G.form.isFinite_iff.mp hF)

/-- **Claim** (O&R, §6.2, p. 99). Backward induction is an algorithm for the SET of subgame
perfect equilibria of a finite game: a profile is a subgame perfect equilibrium iff at every
nonterminal history `h` the action it prescribes is a `≿_{P(h)}`-maximiser of the terminal
histories `R(h, a)` reached (under the profile) after `(h, a)`, `a ∈ A(h)`. -/
theorem claim_6_2_f (hF : G.form.IsFinite) (s : Profile G.form.Strategy) :
    G.IsSubgamePerfect s ↔
      ∀ (h : List A) (hh : G.form.IsNonterminal h) (a : A) (ha : h ++ [a] ∈ G.form.H),
        G.pref (G.form.player h)
          (G.form.outcomeFrom s (h ++ [G.form.act s h hh]) (G.form.act_mem s h hh))
          (G.form.outcomeFrom s (h ++ [a]) ha) := by
  rw [G.one_deviation_property (G.form.hasFiniteHorizon_of_isFinite hF)]
  refine forall_congr' fun h => forall_congr' fun hh => ?_
  rw [G.form.outcomeFrom_eq_append_act s hh]

/-! ### Uniqueness without indifference -/

/-- In a finite horizon game in which no player is indifferent between two distinct terminal
histories, any two subgame perfect equilibria reach the same terminal history from every
history (induction on the length of subgames). -/
theorem outcomeFrom_eq_of_isSubgamePerfect (hF : G.form.HasFiniteHorizon)
    (hni : ∀ i z z', G.pref i z z' → G.pref i z' z → z = z') {s t : Profile G.form.Strategy}
    (hs : G.IsSubgamePerfect s) (ht : G.IsSubgamePerfect t) :
    ∀ h (hh : h ∈ G.form.H), G.form.outcomeFrom s h hh = G.form.outcomeFrom t h hh := by
  have hds := hs.noProfitableOneDeviation
  have hdt := ht.noProfitableOneDeviation
  suffices key : ∀ h ∈ G.form.H, ∀ hh : h ∈ G.form.H,
      G.form.outcomeFrom s h hh = G.form.outcomeFrom t h hh from fun h hh => key h hh hh
  refine G.form.hasFiniteHorizon_induction hF fun h _ ih => ?_
  intro hh'
  by_cases hnt : G.form.IsNonterminal h
  · rw [G.form.outcomeFrom_eq_append_act s hnt, G.form.outcomeFrom_eq_append_act t hnt]
    set a := G.form.act s h hnt
    set b := G.form.act t h hnt
    have ha := G.form.act_mem s h hnt
    have hb := G.form.act_mem t h hnt
    have h1 := hds h hnt b hb
    rw [G.form.outcomeFrom_eq_append_act s hnt] at h1
    have h2 := hdt h hnt a ha
    rw [G.form.outcomeFrom_eq_append_act t hnt, ← ih b hb hb, ← ih a ha ha] at h2
    exact (hni _ _ _ h1 h2).trans (ih b hb hb)
  · rw [G.form.outcomeFrom_of_not_isNonterminal s hh' hnt,
      G.form.outcomeFrom_of_not_isNonterminal t hh' hnt]

/-- In a finite horizon game in which no player is indifferent between two distinct terminal
histories, there is at most one subgame perfect equilibrium. -/
theorem isSubgamePerfect_unique (hF : G.form.HasFiniteHorizon)
    (hni : ∀ i z z', G.pref i z z' → G.pref i z' z → z = z') {s t : Profile G.form.Strategy}
    (hs : G.IsSubgamePerfect s) (ht : G.IsSubgamePerfect t) : s = t := by
  have ho := G.outcomeFrom_eq_of_isSubgamePerfect hF hni hs ht
  have hdt := ht.noProfitableOneDeviation
  have hds := hs.noProfitableOneDeviation
  -- the actions agree at every nonterminal history
  have hact : ∀ h (hh : G.form.IsNonterminal h), G.form.act s h hh = G.form.act t h hh := by
    intro h hh
    set a := G.form.act s h hh
    set b := G.form.act t h hh
    have ha := G.form.act_mem s h hh
    have hb := G.form.act_mem t h hh
    have h1 := hds h hh b hb
    have h2 := hdt h hh a ha
    rw [G.form.outcomeFrom_eq_append_act s hh] at h1
    rw [G.form.outcomeFrom_eq_append_act t hh, ← ho _ hb, ← ho _ ha] at h2
    have e := hni _ _ _ h1 h2
    have p1 := G.form.isSeqPrefix_outcomeFrom s ha
    have p2 := G.form.isSeqPrefix_outcomeFrom s hb
    rw [e] at p1
    have := IsSeqPrefix.eq_of_length p1 p2 (by simp)
    simpa using this
  funext i
  refine G.form.strategy_ext fun k hk hp => ?_
  subst hp
  exact hact k hk

/-- **Claim** (O&R, §6.2, p. 100). A finite game in which no player is indifferent between any
two (distinct) terminal histories has a unique subgame perfect equilibrium (existence by
Proposition 99.2, uniqueness by induction on the length of subgames; no finiteness of the
action type is needed). -/
theorem claim_6_2_k (hF : G.form.IsFinite)
    (hni : ∀ i z z', G.pref i z z' → G.pref i z' z → z = z') : ∃! s, G.IsSubgamePerfect s := by
  obtain ⟨s, hs⟩ := G.proposition_99_2 hF
  exact ⟨s, hs, fun t ht =>
    G.isSubgamePerfect_unique (G.form.hasFiniteHorizon_of_isFinite hF) hni ht hs⟩

/-- **Claim** (O&R, §6.2, p. 100), through the bridge (finite action type): MWG's
`proposition_9_B_2` gives the same uniqueness (`bridge_existsUnique_isSubgamePerfect`). -/
theorem claim_6_2_k_bridge [Finite A] (hF : G.form.IsFinite)
    (hni : ∀ i z z', G.pref i z z' → G.pref i z' z → z = z') : ∃! s, G.IsSubgamePerfect s :=
  G.bridge_existsUnique_isSubgamePerfect (G.form.isFinite_iff.mp hF) hni

end ExtensiveGame

/-! ### Exercises 99.1 and 100.1: infinite horizon and infinitely many actions -/

/-- The stop-or-continue game form (ours, for Exercises 99.1 and 100.1 [2]): one player, who
at each of the histories `C, CC, …` (`true` = continue) chooses to stop (`false`) or continue;
the histories are the lists with no `false` except possibly as the last entry, and the
infinite history `CCC…` is the only infinite one. -/
def stopForm : ExtensiveGameForm Unit Bool where
  H := {h | false ∉ h.dropLast}
  nil_mem := by simp
  mem_of_append_mem h h' hm := by
    change false ∉ (h ++ h').dropLast at hm
    change false ∉ h.dropLast
    intro hf
    apply hm
    rcases eq_or_ne h' [] with rfl | hne
    · simpa using hf
    · rw [List.dropLast_append_of_ne_nil hne]
      exact List.mem_append_left _ (List.dropLast_subset _ hf)
  player _ := ()

theorem stopForm_mem_append_singleton {h : List Bool} {a : Bool} :
    h ++ [a] ∈ stopForm.H ↔ false ∉ h := by
  change false ∉ (h ++ [a]).dropLast ↔ _
  rw [List.dropLast_concat]

theorem stopForm_isNonterminal_iff {h : List Bool} : stopForm.IsNonterminal h ↔ false ∉ h := by
  rw [ExtensiveGameForm.isNonterminal_iff]
  exact ⟨fun ⟨_, ha⟩ => stopForm_mem_append_singleton.mp ha,
    fun hh => ⟨true, stopForm_mem_append_singleton.mpr hh⟩⟩

/-- The infinite history `CCC…` of the stop-or-continue game form. -/
theorem stopForm_isInfiniteHistory_true : stopForm.IsInfiniteHistory fun _ => true := by
  intro n
  change false ∉ (seqPrefix (fun _ => true) n).dropLast
  intro hf
  have := List.dropLast_subset _ hf
  simp [seqPrefix] at this

theorem stopForm_not_hasFiniteHorizon : ¬stopForm.HasFiniteHorizon := fun hF =>
  stopForm.not_isInfiniteHistory_of_hasFiniteHorizon hF _ stopForm_isInfiniteHistory_true

/-- The profile that always chooses `b` (`false`: stop, `true`: continue). -/
def stopFormConst (b : Bool) : Profile stopForm.Strategy :=
  stopForm.ofChoiceProfile (fun _ => b) fun _ hh =>
    stopForm_mem_append_singleton.mpr (stopForm_isNonterminal_iff.mp hh)

/-- Under any profile, from a history without `false` the play reaches an infinite history if
every action is `true` after histories without `false`. -/
theorem stopForm_outcomeFrom_inr (s : Profile stopForm.Strategy)
    (hs : ∀ h (hh : stopForm.IsNonterminal h), stopForm.act s h hh = true) {g : List Bool}
    (hg : false ∉ g) (hgH : g ∈ stopForm.H) :
    ∃ x, (stopForm.outcomeFrom s g hgH).1 = Sum.inr x := by
  have hall : ∀ n, false ∉ stopForm.playFrom s g n := by
    intro n
    induction n with
    | zero => exact hg
    | succ n ih =>
      have hnt := stopForm_isNonterminal_iff.mpr ih
      rw [stopForm.playFrom_succ, stopForm.step_of_isNonterminal s hnt, hs _ hnt]
      simpa using ih
  obtain ⟨x, hx, -⟩ := stopForm.exists_eq_inr_of_reaches s (stopForm.reaches_outcomeFrom s g hgH)
    fun n => stopForm_isNonterminal_iff.mpr (hall n)
  exact ⟨x, hx⟩

/-- Under "always stop" the terminal history reached from any history is finite. -/
theorem stopForm_outcomeFrom_stop_inl {g : List Bool} (hgH : g ∈ stopForm.H) :
    ∃ k, (stopForm.outcomeFrom (stopFormConst false) g hgH).1 = Sum.inl k := by
  have hn : ¬stopForm.IsNonterminal (stopForm.playFrom (stopFormConst false) g 1) := by
    rw [stopForm.playFrom_succ, stopForm.playFrom_zero]
    by_cases hg : stopForm.IsNonterminal g
    · rw [stopForm.step_of_isNonterminal _ hg, stopForm_isNonterminal_iff]
      change ¬false ∉ g ++ [false]
      simp
    · rwa [stopForm.step_of_not_isNonterminal _ hg]
  exact ⟨_, stopForm.eq_inl_of_reaches _ (stopForm.outcomeFrom _ g hgH).2
    (stopForm.reaches_outcomeFrom _ g hgH) hn⟩

/-- The game of Exercise 99.1 (ours): the stop-or-continue game in which the player gets `1` at
the infinite history `CCC…` and `0` whenever he stops. -/
abbrev stopGameInf : ExtensiveGame Unit Bool where
  form := stopForm
  pref _ := UtilityPref fun z => Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1) z.1
  isPreference _ := (claim_1_4_b _).1

/-- **Exercise 99.1** (O&R, p. 99). An infinite horizon game in which the one deviation property
fails: in `stopGameInf` (no finite horizon) the profile "always stop" has no profitable
deviation at a single history, but it is not a subgame perfect equilibrium ("always continue"
is better). -/
theorem exercise_99_1 :
    ¬stopForm.HasFiniteHorizon ∧ stopGameInf.NoProfitableOneDeviation (stopFormConst false) ∧
      ¬stopGameInf.IsSubgamePerfect (stopFormConst false) := by
  refine ⟨stopForm_not_hasFiniteHorizon, fun h hh a ha => ?_, fun hs => ?_⟩
  · obtain ⟨k, hk⟩ := stopForm_outcomeFrom_stop_inl hh.1
    obtain ⟨k', hk'⟩ := stopForm_outcomeFrom_stop_inl ha
    change Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1) (stopForm.outcomeFrom _ (h ++ [a]) ha).1 ≤
      Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1) (stopForm.outcomeFrom _ h hh.1).1
    rw [hk, hk']
    simp
  · have hne := ExtensiveGame.IsSubgamePerfect.isNashEquilibrium stopGameInf hs ()
      (stopFormConst true) (funext fun j : {j : Unit // j ≠ ()} =>
        absurd (Subsingleton.elim j.1 ()) j.2)
    obtain ⟨k, hk⟩ := stopForm_outcomeFrom_stop_inl stopForm.nil_mem
    obtain ⟨x, hx⟩ := stopForm_outcomeFrom_inr (stopFormConst true) (fun _ _ => rfl)
      (List.not_mem_nil) stopForm.nil_mem
    change Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1) (stopForm.outcomeFrom _ [] _).1 ≤
      Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1) (stopForm.outcomeFrom _ [] _).1 at hne
    rw [hk, hx] at hne
    norm_num at hne

/-- The game of Exercise 100.1 [2] (ours): the stop-or-continue game in which stopping at
`C(t)` (the terminal history `C…CS` of length `t + 1`) gives `t` and the infinite history gives
`0`. -/
abbrev stopGameIncreasing : ExtensiveGame Unit Bool where
  form := stopForm
  pref _ := UtilityPref fun z => Sum.elim (fun k : List Bool => (k.length : ℝ) - 1)
    (fun _ => 0) z.1
  isPreference _ := (claim_1_4_b _).1

/-- **Exercise 100.1 [2]** (O&R, p. 100). The finiteness requirement in Kuhn's theorem cannot be
replaced by the requirement that after every history the player has finitely many actions: in
`stopGameIncreasing` every `A(h)` is finite (at most two actions) but there is no subgame
perfect equilibrium. -/
theorem exercise_100_1_2 :
    (∀ h, (stopForm.actionSet h).Finite) ∧ ¬stopForm.HasFiniteHorizon ∧
      ¬∃ s, stopGameIncreasing.IsSubgamePerfect s := by
  refine ⟨fun h => Set.toFinite _, stopForm_not_hasFiniteHorizon, ?_⟩
  rintro ⟨s, hs⟩
  have hd := hs.noProfitableOneDeviation
  let u : stopForm.Terminal → ℝ := fun z => Sum.elim (fun k : List Bool => (k.length : ℝ) - 1)
    (fun _ => 0) z.1
  have hstop : ∀ (g : List Bool) (hg : false ∉ g),
      u (stopForm.outcomeFrom s (g ++ [false]) (stopForm_mem_append_singleton.mpr hg)) =
        g.length := by
    intro g hg
    have ht : stopForm.IsFiniteTerminal (g ++ [false]) :=
      ⟨stopForm_mem_append_singleton.mpr hg, fun a ha => by
        have := stopForm_mem_append_singleton.mp ha
        simp at this⟩
    rw [stopForm.outcomeFrom_of_isFiniteTerminal s ht]
    simp [u]
  -- every action is `continue`
  have hcont : ∀ h (hh : stopForm.IsNonterminal h), stopForm.act s h hh = true := by
    intro h hh
    by_contra hc
    have hf : stopForm.act s h hh = false := by simpa using hc
    have hg := stopForm_isNonterminal_iff.mp hh
    have hgt : false ∉ h ++ [true] := by simpa using hg
    have e1 : stopForm.outcomeFrom s h hh.1 =
        stopForm.outcomeFrom s (h ++ [false]) (stopForm_mem_append_singleton.mpr hg) := by
      rw [stopForm.outcomeFrom_eq_append_act s hh]
      exact stopForm.outcomeFrom_congr s (by rw [hf]) _ _
    have d1 := hd h hh true (stopForm_mem_append_singleton.mpr hg)
    have d2 := hd (h ++ [true]) (stopForm_isNonterminal_iff.mpr hgt) false
      (stopForm_mem_append_singleton.mpr hgt)
    change u _ ≤ u _ at d1 d2
    rw [e1, hstop h hg] at d1
    rw [hstop _ hgt] at d2
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at d2
    linarith
  have h1 : false ∉ [true] := by simp
  obtain ⟨x, hx⟩ := stopForm_outcomeFrom_inr s hcont h1 (stopForm_mem_append_singleton.mpr
    (List.not_mem_nil (a := false)))
  have d := hd [true] (stopForm_isNonterminal_iff.mpr h1) false
    (stopForm_mem_append_singleton.mpr h1)
  change u _ ≤ u _ at d
  rw [hstop _ h1] at d
  have hu : u (stopForm.outcomeFrom s [true] (stopForm_mem_append_singleton.mpr
      (List.not_mem_nil (a := false)))) = 0 := by
    simp [u, hx]
  rw [hu] at d
  norm_num at d

/-- The game form of Exercise 100.1 [1] (ours): one player chooses a number `a ∈ [0, 1)`. -/
def intervalForm : ExtensiveGameForm Unit ℝ where
  H := {h | h = [] ∨ ∃ a, 0 ≤ a ∧ a < 1 ∧ h = [a]}
  nil_mem := Or.inl rfl
  mem_of_append_mem h h' hm := by
    rcases hm with e | ⟨a, ha0, ha1, e⟩
    · exact Or.inl (List.append_eq_nil_iff.mp e).1
    · rcases List.append_eq_singleton_iff.mp e with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, ha0, ha1, rfl⟩
  player _ := ()

theorem intervalForm_singleton_mem {a : ℝ} : [a] ∈ intervalForm.H ↔ 0 ≤ a ∧ a < 1 := by
  constructor
  · rintro (e | ⟨b, hb0, hb1, e⟩)
    · simp at e
    · simp only [List.cons.injEq, and_true] at e
      exact e ▸ ⟨hb0, hb1⟩
  · exact fun h => Or.inr ⟨a, h.1, h.2, rfl⟩

theorem intervalForm_isFiniteTerminal {a : ℝ} (ha : [a] ∈ intervalForm.H) :
    intervalForm.IsFiniteTerminal [a] := by
  refine ⟨ha, fun b hb => ?_⟩
  rcases hb with e | ⟨c, -, -, e⟩ <;> simp at e

/-- The game of Exercise 100.1 [1]: the player's preference is represented by the number she
chooses. -/
abbrev intervalGame : ExtensiveGame Unit ℝ where
  form := intervalForm
  pref _ := UtilityPref fun z => Sum.elim (fun k : List ℝ => k.headD 0) (fun _ => 0) z.1
  isPreference _ := (claim_1_4_b _).1

/-- **Exercise 100.1 [1]** (O&R, p. 100). The finiteness requirement in Kuhn's theorem cannot be
replaced by the requirement of a finite horizon: `intervalGame` has horizon one but no subgame
perfect equilibrium (there is no best number in `[0, 1)`). -/
theorem exercise_100_1_1 :
    intervalForm.HasFiniteHorizon ∧ ¬∃ s, intervalGame.IsSubgamePerfect s := by
  refine ⟨⟨1, fun h hh => ?_⟩, ?_⟩
  · rcases hh with rfl | ⟨a, -, -, rfl⟩ <;> simp
  rintro ⟨s, hs⟩
  have hd := hs.noProfitableOneDeviation
  have h0 : intervalForm.IsNonterminal [] :=
    ⟨intervalForm.nil_mem, 0, intervalForm_singleton_mem.mpr ⟨le_rfl, one_pos⟩⟩
  set c := intervalForm.act s [] h0 with hc
  have hcm : [c] ∈ intervalForm.H := intervalForm.act_mem s [] h0
  obtain ⟨hc0, hc1⟩ := intervalForm_singleton_mem.mp hcm
  have hm : [(c + 1) / 2] ∈ intervalForm.H :=
    intervalForm_singleton_mem.mpr ⟨by linarith, by linarith⟩
  have d := hd [] h0 ((c + 1) / 2) hm
  have e1 : (intervalForm.outcomeFrom s [] intervalForm.nil_mem).1 = Sum.inl [c] := by
    rw [intervalForm.outcomeFrom_eq_append_act s h0]
    exact congrArg Subtype.val
      (intervalForm.outcomeFrom_of_isFiniteTerminal s (intervalForm_isFiniteTerminal hcm))
  have e2 : (intervalForm.outcomeFrom s ([] ++ [(c + 1) / 2]) hm).1 = Sum.inl [(c + 1) / 2] :=
    congrArg Subtype.val
      (intervalForm.outcomeFrom_of_isFiniteTerminal s (intervalForm_isFiniteTerminal hm))
  change Sum.elim (fun k : List ℝ => k.headD 0) (fun _ => 0)
      (intervalForm.outcomeFrom s ([] ++ [(c + 1) / 2]) hm).1 ≤
    Sum.elim (fun k : List ℝ => k.headD 0) (fun _ => 0)
      (intervalForm.outcomeFrom s [] intervalForm.nil_mem).1 at d
  rw [e1, e2] at d
  simp only [Sum.elim_inl, List.headD_cons] at d
  linarith

/-! ### Example 97.3 and Exercise 98.1: Stackelberg games -/

variable {A₁ A₂ : Type*}

/-- The game form of a Stackelberg game (O&R, Example 97.3, p. 97): the leader (player 1, `0`)
chooses `a₁ ∈ A₁`, then the follower (player 2, `1`), informed of it, chooses `a₂ ∈ A₂`. -/
def stackelbergForm (A₁ A₂ : Type*) : ExtensiveGameForm (Fin 2) (A₁ ⊕ A₂) where
  H := {h | h = [] ∨ (∃ a₁, h = [.inl a₁]) ∨ ∃ a₁ a₂, h = [.inl a₁, .inr a₂]}
  nil_mem := Or.inl rfl
  mem_of_append_mem h h' hm := by
    rcases hm with e | ⟨a₁, e⟩ | ⟨a₁, a₂, e⟩
    · exact Or.inl (List.append_eq_nil_iff.mp e).1
    · rcases List.append_eq_singleton_iff.mp e with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨a₁, rfl⟩)
    · rcases h with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
      · exact Or.inl rfl
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
        exact Or.inr (Or.inl ⟨a₁, by rw [e.1]⟩)
      · simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at e
        exact Or.inr (Or.inr ⟨a₁, a₂, by rw [e.1, e.2.1]⟩)
      · simp at e
  player h := match h with
    | [] => 0
    | _ :: _ => 1

/-- The payoff of player `i` at a terminal history `(a₁, a₂)` of the Stackelberg game with
payoff functions `u i : A₁ → A₂ → ℝ`. -/
def stackelbergPayoff (u : Fin 2 → A₁ → A₂ → ℝ) (i : Fin 2) : ActionSeq (A₁ ⊕ A₂) → ℝ
  | .inl [.inl a₁, .inr a₂] => u i a₁ a₂
  | _ => 0

/-- **Example 97.3** (O&R, p. 97). The Stackelberg game whose preferences are represented by the
payoff functions `uᵢ(a₁, a₂)`. -/
abbrev stackelbergGame (u : Fin 2 → A₁ → A₂ → ℝ) : ExtensiveGame (Fin 2) (A₁ ⊕ A₂) where
  form := stackelbergForm A₁ A₂
  pref i := UtilityPref fun z => stackelbergPayoff u i z.1
  isPreference _ := (claim_1_4_b _).1

/-- A solution of the leader's problem of Example 97.3: `max u₁(a₁, a₂)` subject to
`a₂ ∈ argmax_{a₂'} u₂(a₁, a₂')`. -/
def IsStackelbergSolution (u : Fin 2 → A₁ → A₂ → ℝ) (a₁ : A₁) (a₂ : A₂) : Prop :=
  (∀ b₂, u 1 a₁ b₂ ≤ u 1 a₁ a₂) ∧ ∀ b₁ b₂, (∀ b₂', u 1 b₁ b₂' ≤ u 1 b₁ b₂) → u 0 b₁ b₂ ≤ u 0 a₁ a₂

theorem stackelbergForm_hasFiniteHorizon : (stackelbergForm A₁ A₂).HasFiniteHorizon := by
  refine ⟨2, fun h hh => ?_⟩
  rcases hh with rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp

theorem stackelbergForm_isFiniteTerminal (a₁ : A₁) (a₂ : A₂) :
    (stackelbergForm A₁ A₂).IsFiniteTerminal [.inl a₁, .inr a₂] := by
  refine ⟨Or.inr (Or.inr ⟨a₁, a₂, rfl⟩), fun b hb => ?_⟩
  rcases hb with e | ⟨_, e⟩ | ⟨_, _, e⟩ <;> simp at e

/-- The terminal history `(a₁, a₂)` of the Stackelberg game. -/
def stackelbergTerminal (a₁ : A₁) (a₂ : A₂) : (stackelbergForm A₁ A₂).Terminal :=
  ⟨.inl [.inl a₁, .inr a₂], stackelbergForm_isFiniteTerminal a₁ a₂⟩

theorem stackelbergForm_isNonterminal {h : List (A₁ ⊕ A₂)}
    (hh : (stackelbergForm A₁ A₂).IsNonterminal h) : h = [] ∨ ∃ a₁, h = [.inl a₁] := by
  obtain ⟨-, a, ha⟩ := hh
  rcases ha with e | ⟨a₁, e⟩ | ⟨a₁, a₂, e⟩
  · simp at e
  · exact Or.inl (List.append_eq_singleton_iff.mp e |>.elim (fun h => h.1) fun h => by simp at h)
  · have := List.append_inj' (s₂ := [Sum.inl a₁]) (t₂ := [Sum.inr a₂]) e rfl
    exact Or.inr ⟨a₁, this.1⟩

theorem stackelbergForm_mem_nil {a : A₁ ⊕ A₂} (ha : [] ++ [a] ∈ (stackelbergForm A₁ A₂).H) :
    ∃ a₁, a = .inl a₁ := by
  rcases ha with e | ⟨a₁, e⟩ | ⟨a₁, a₂, e⟩
  · simp at e
  · exact ⟨a₁, by simpa using e⟩
  · simp at e

theorem stackelbergForm_mem_single {a₁ : A₁} {a : A₁ ⊕ A₂}
    (ha : [.inl a₁] ++ [a] ∈ (stackelbergForm A₁ A₂).H) : ∃ a₂, a = .inr a₂ := by
  rcases ha with e | ⟨b, e⟩ | ⟨b, a₂, e⟩
  · simp at e
  · simp at e
  · simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e
    exact ⟨a₂, e.2⟩

/-- The choice function of the profile in which the leader chooses `a₁` and the follower
answers `b₁` with `f b₁`. -/
def stackelbergChoice (a₁ : A₁) (f : A₁ → A₂) : List (A₁ ⊕ A₂) → A₁ ⊕ A₂
  | [.inl b₁] => .inr (f b₁)
  | _ => .inl a₁

/-- The Stackelberg profile: the leader chooses `a₁`, the follower answers `b₁` with `f b₁`. -/
def stackelbergProfile (a₁ : A₁) (f : A₁ → A₂) : Profile (stackelbergForm A₁ A₂).Strategy :=
  (stackelbergForm A₁ A₂).ofChoiceProfile (stackelbergChoice a₁ f) fun h hh => by
    rcases stackelbergForm_isNonterminal hh with rfl | ⟨b₁, rfl⟩
    · exact Or.inr (Or.inl ⟨a₁, rfl⟩)
    · exact Or.inr (Or.inr ⟨b₁, f b₁, rfl⟩)

theorem stackelbergProfile_outcomeFrom_single (a₁ : A₁) (f : A₁ → A₂) (b₁ : A₁)
    (hh : [.inl b₁] ∈ (stackelbergForm A₁ A₂).H) :
    (stackelbergForm A₁ A₂).outcomeFrom (stackelbergProfile a₁ f) [.inl b₁] hh =
      stackelbergTerminal b₁ (f b₁) := by
  have hnt : (stackelbergForm A₁ A₂).IsNonterminal [.inl b₁] :=
    ⟨hh, .inr (f b₁), Or.inr (Or.inr ⟨b₁, f b₁, rfl⟩)⟩
  rw [(stackelbergForm A₁ A₂).outcomeFrom_eq_append_act _ hnt]
  exact (stackelbergForm A₁ A₂).outcomeFrom_of_isFiniteTerminal _
    (stackelbergForm_isFiniteTerminal b₁ (f b₁))

theorem stackelbergProfile_outcomeFrom_nil (a₁ : A₁) (f : A₁ → A₂) :
    (stackelbergForm A₁ A₂).outcomeFrom (stackelbergProfile a₁ f) []
        (stackelbergForm A₁ A₂).nil_mem =
      stackelbergTerminal a₁ (f a₁) := by
  have hnt : (stackelbergForm A₁ A₂).IsNonterminal [] :=
    ⟨(stackelbergForm A₁ A₂).nil_mem, .inl a₁, Or.inr (Or.inl ⟨a₁, rfl⟩)⟩
  rw [(stackelbergForm A₁ A₂).outcomeFrom_eq_append_act _ hnt]
  exact stackelbergProfile_outcomeFrom_single a₁ f a₁ _

/-- The Stackelberg profile `(a₁, f)` is a subgame perfect equilibrium iff `f b₁` is a best
reply to every `b₁` and `a₁` is a best choice of the leader given `f` (one deviation property,
Lemma 98.2). -/
theorem stackelbergProfile_isSubgamePerfect_iff (u : Fin 2 → A₁ → A₂ → ℝ) (a₁ : A₁)
    (f : A₁ → A₂) :
    (stackelbergGame u).IsSubgamePerfect (stackelbergProfile a₁ f) ↔
      (∀ b₁ b₂, u 1 b₁ b₂ ≤ u 1 b₁ (f b₁)) ∧ ∀ b₁, u 0 b₁ (f b₁) ≤ u 0 a₁ (f a₁) := by
  rw [(stackelbergGame u).one_deviation_property stackelbergForm_hasFiniteHorizon]
  constructor
  · intro hd
    refine ⟨fun b₁ b₂ => ?_, fun b₁ => ?_⟩
    · have hnt : (stackelbergForm A₁ A₂).IsNonterminal [.inl b₁] :=
        ⟨Or.inr (Or.inl ⟨b₁, rfl⟩), .inr b₂, Or.inr (Or.inr ⟨b₁, b₂, rfl⟩)⟩
      have d := hd [.inl b₁] hnt (.inr b₂) (Or.inr (Or.inr ⟨b₁, b₂, rfl⟩))
      change stackelbergPayoff u 1 (((stackelbergForm A₁ A₂).outcomeFrom _ _ _).1) ≤
        stackelbergPayoff u 1 (((stackelbergForm A₁ A₂).outcomeFrom _ _ _).1) at d
      simp only [List.nil_append, List.cons_append] at d
      rw [stackelbergProfile_outcomeFrom_single,
        (stackelbergForm A₁ A₂).outcomeFrom_of_isFiniteTerminal _
          (stackelbergForm_isFiniteTerminal b₁ b₂)] at d
      exact d
    · have hnt : (stackelbergForm A₁ A₂).IsNonterminal [] :=
        ⟨(stackelbergForm A₁ A₂).nil_mem, .inl a₁, Or.inr (Or.inl ⟨a₁, rfl⟩)⟩
      have d := hd [] hnt (.inl b₁) (Or.inr (Or.inl ⟨b₁, rfl⟩))
      change stackelbergPayoff u 0 (((stackelbergForm A₁ A₂).outcomeFrom _ _ _).1) ≤
        stackelbergPayoff u 0 (((stackelbergForm A₁ A₂).outcomeFrom _ _ _).1) at d
      simp only [List.nil_append] at d
      rw [stackelbergProfile_outcomeFrom_nil] at d
      rw [stackelbergProfile_outcomeFrom_single] at d
      exact d
  · rintro ⟨hf, ha⟩ h hh a hmem
    rcases stackelbergForm_isNonterminal hh with rfl | ⟨b₁, rfl⟩
    · obtain ⟨c₁, rfl⟩ := stackelbergForm_mem_nil hmem
      change stackelbergPayoff u 0 (((stackelbergForm A₁ A₂).outcomeFrom _ _ _).1) ≤
        stackelbergPayoff u 0 (((stackelbergForm A₁ A₂).outcomeFrom _ _ _).1)
      simp only [List.nil_append]
      rw [stackelbergProfile_outcomeFrom_nil]
      rw [stackelbergProfile_outcomeFrom_single]
      exact ha c₁
    · obtain ⟨c₂, rfl⟩ := stackelbergForm_mem_single hmem
      change stackelbergPayoff u 1 (((stackelbergForm A₁ A₂).outcomeFrom _ _ _).1) ≤
        stackelbergPayoff u 1 (((stackelbergForm A₁ A₂).outcomeFrom _ _ _).1)
      simp only [List.nil_append, List.cons_append]
      rw [stackelbergProfile_outcomeFrom_single,
        (stackelbergForm A₁ A₂).outcomeFrom_of_isFiniteTerminal _
          (stackelbergForm_isFiniteTerminal b₁ c₂)]
      exact hf b₁ c₂

/-- **Example 97.3 (a)** (O&R, pp. 97-98). If the follower has a best reply to every action of
the leader, every solution `(a₁*, a₂*)` of the maximisation problem is the outcome of a subgame
perfect equilibrium of the Stackelberg game ("some subgame perfect equilibria correspond to
solutions"). -/
theorem example_97_3_a (u : Fin 2 → A₁ → A₂ → ℝ)
    (hbr : ∀ b₁, ∃ b₂, ∀ b₂', u 1 b₁ b₂' ≤ u 1 b₁ b₂) {a₁ : A₁} {a₂ : A₂}
    (hsol : IsStackelbergSolution u a₁ a₂) :
    ∃ s, (stackelbergGame u).IsSubgamePerfect s ∧
      (stackelbergForm A₁ A₂).outcome s = stackelbergTerminal a₁ a₂ := by
  classical
  let f : A₁ → A₂ := fun b₁ => if b₁ = a₁ then a₂ else (hbr b₁).choose
  have hf : ∀ b₁ b₂, u 1 b₁ b₂ ≤ u 1 b₁ (f b₁) := by
    intro b₁ b₂
    by_cases hb : b₁ = a₁
    · subst hb
      simp only [f, ↓reduceIte]
      exact hsol.1 b₂
    · simp only [f, hb, ↓reduceIte]
      exact (hbr b₁).choose_spec b₂
  have hfa : f a₁ = a₂ := by simp [f]
  refine ⟨stackelbergProfile a₁ f, (stackelbergProfile_isSubgamePerfect_iff u a₁ f).mpr
    ⟨hf, fun b₁ => ?_⟩, ?_⟩
  · rw [hfa]
    exact hsol.2 b₁ (f b₁) (hf b₁)
  · change (stackelbergForm A₁ A₂).outcomeFrom _ [] _ = _
    rw [stackelbergProfile_outcomeFrom_nil, hfa]

/-- **Example 97.3 (a)**, the hypothesis is needed (ours): if the follower has no best reply to
some action of the leader, the maximisation problem may have a solution while the game has no
subgame perfect equilibrium at all. Leader `A₁ = Bool`, follower `A₂ = ℝ`, `u₂(true, ·) = 0`,
`u₂(false, a₂) = a₂`, `u₁ = 0`: `(true, 0)` solves the problem, there is no SPE. -/
theorem example_97_3_a_printed_false :
    IsStackelbergSolution (fun i (b : Bool) (x : ℝ) => if i = 0 then 0 else if b then 0 else x)
        true 0 ∧
      ¬∃ s, (stackelbergGame fun i (b : Bool) (x : ℝ) =>
        if i = 0 then 0 else if b then 0 else x).IsSubgamePerfect s := by
  refine ⟨⟨fun _ => by simp, fun _ _ _ => by simp⟩, ?_⟩
  rintro ⟨s, hs⟩
  have hd := hs.noProfitableOneDeviation
  have hnt : (stackelbergForm Bool ℝ).IsNonterminal [.inl false] :=
    ⟨Or.inr (Or.inl ⟨false, rfl⟩), .inr 0, Or.inr (Or.inr ⟨false, 0, rfl⟩)⟩
  obtain ⟨c, hc⟩ := stackelbergForm_mem_single ((stackelbergForm Bool ℝ).act_mem s _ hnt)
  have d := hd [.inl false] hnt (.inr (c + 1)) (Or.inr (Or.inr ⟨false, c + 1, rfl⟩))
  have e1 : ((stackelbergForm Bool ℝ).outcomeFrom s [.inl false] hnt.1).1 =
      Sum.inl [.inl false, .inr c] := by
    rw [(stackelbergForm Bool ℝ).outcomeFrom_eq_append_act s hnt]
    exact congrArg Subtype.val (((stackelbergForm Bool ℝ).outcomeFrom_congr s (by rw [hc]; rfl) _
      (stackelbergForm_isFiniteTerminal false c).1).trans
      ((stackelbergForm Bool ℝ).outcomeFrom_of_isFiniteTerminal s
        (stackelbergForm_isFiniteTerminal false c)))
  have e2 := congrArg Subtype.val ((stackelbergForm Bool ℝ).outcomeFrom_of_isFiniteTerminal s
    (stackelbergForm_isFiniteTerminal false (c + 1)))
  change stackelbergPayoff _ 1 (((stackelbergForm Bool ℝ).outcomeFrom _ _ _).1) ≤
    stackelbergPayoff _ 1 (((stackelbergForm Bool ℝ).outcomeFrom _ _ _).1) at d
  rw [e1] at d
  erw [e2] at d
  simp [stackelbergPayoff] at d
  norm_num at d

/-- **Exercise 98.1** (O&R, p. 98). A subgame perfect equilibrium of a Stackelberg game that does
not correspond to a solution of the maximisation problem: `A₁ = A₂ = Bool`, `u₁(a₁, a₂) = 1`
if `a₂ = true` and `0` otherwise, `u₂ = 0`. The follower always choosing `false` (and the leader
`true`) is a subgame perfect equilibrium, with outcome `(true, false)`, which is not a solution;
`(true, true)` is one. -/
theorem exercise_98_1 :
    (stackelbergGame fun i (_ : Bool) (b : Bool) =>
        if i = 0 ∧ b then (1 : ℝ) else 0).IsSubgamePerfect
        (stackelbergProfile true fun _ => false) ∧
      (stackelbergForm Bool Bool).outcome (stackelbergProfile true fun _ => false) =
        stackelbergTerminal true false ∧
      ¬IsStackelbergSolution (fun i (_ : Bool) (b : Bool) => if i = 0 ∧ b then (1 : ℝ) else 0)
        true false ∧
      IsStackelbergSolution (fun i (_ : Bool) (b : Bool) => if i = 0 ∧ b then (1 : ℝ) else 0)
        true true := by
  refine ⟨(stackelbergProfile_isSubgamePerfect_iff _ _ _).mpr ⟨fun _ _ => by simp,
    fun _ => by simp⟩, stackelbergProfile_outcomeFrom_nil _ _, fun h => ?_,
    ⟨fun _ => by simp, fun b₁ b₂ _ => by cases b₂ <;> simp⟩⟩
  have := h.2 true true fun _ => by simp
  norm_num at this

/-- **Example 97.3 (c)** (O&R, p. 98). If the action sets are compact and NONEMPTY (the book omits
nonemptiness, see `example_97_3_c_printed_false`) and the payoff functions are continuous, the
maximisation problem of the Stackelberg leader has a solution. -/
theorem example_97_3_c [TopologicalSpace A₁] [TopologicalSpace A₂] [CompactSpace A₁]
    [CompactSpace A₂] [Nonempty A₁] [Nonempty A₂] (u : Fin 2 → A₁ → A₂ → ℝ)
    (hu0 : Continuous fun p : A₁ × A₂ => u 0 p.1 p.2)
    (hu1 : Continuous fun p : A₁ × A₂ => u 1 p.1 p.2) :
    ∃ a₁ a₂, IsStackelbergSolution u a₁ a₂ := by
  let S : Set (A₁ × A₂) := {p | ∀ b, u 1 p.1 b ≤ u 1 p.1 p.2}
  have hS : IsClosed S := by
    have : S = ⋂ b, {p : A₁ × A₂ | u 1 p.1 b ≤ u 1 p.1 p.2} := by
      ext p
      simp [S]
    rw [this]
    exact isClosed_iInter fun b =>
      isClosed_le (hu1.comp (continuous_fst.prodMk continuous_const)) hu1
  obtain ⟨a₁⟩ := ‹Nonempty A₁›
  obtain ⟨a₂, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (hu1.comp (continuous_const.prodMk continuous_id) : Continuous fun b : A₂ =>
      u 1 a₁ b).continuousOn
  have hne : S.Nonempty := ⟨(a₁, a₂), fun b => hmax (Set.mem_univ b)⟩
  obtain ⟨p, hp, hpmax⟩ := hS.isCompact.exists_isMaxOn hne hu0.continuousOn
  exact ⟨p.1, p.2, hp, fun b₁ b₂ hb => hpmax (show (b₁, b₂) ∈ S from hb)⟩

/-- **Example 97.3 (a), (c)**, instances of the hypotheses (the game of Exercise 98.1, with the
discrete topologies on `Bool`): the problem has a solution (by (c)), and the solution
`(true, true)` is the outcome of a subgame perfect equilibrium (by (a)). -/
theorem example_97_3_instance :
    (∃ a₁ a₂, IsStackelbergSolution
      (fun i (_ : Bool) (b : Bool) => if i = 0 ∧ b then (1 : ℝ) else 0) a₁ a₂) ∧
    ∃ s, (stackelbergGame fun i (_ : Bool) (b : Bool) =>
        if i = 0 ∧ b then (1 : ℝ) else 0).IsSubgamePerfect s ∧
      (stackelbergForm Bool Bool).outcome s = stackelbergTerminal true true :=
  ⟨example_97_3_c _ continuous_of_discreteTopology continuous_of_discreteTopology,
    example_97_3_a _ (fun _ => ⟨true, fun _ => by simp⟩) exercise_98_1.2.2.2⟩

/-- **Example 97.3 (c)**, nonemptiness is needed (ours): with an empty (compact) set of leader
actions the maximisation problem has no solution. -/
theorem example_97_3_c_printed_false :
    CompactSpace Empty ∧ CompactSpace Unit ∧
      Continuous (fun _ : Empty × Unit => (0 : ℝ)) ∧
      ¬∃ (a₁ : Empty) (a₂ : Unit), IsStackelbergSolution (fun _ _ _ => (0 : ℝ)) a₁ a₂ :=
  ⟨inferInstance, inferInstance, continuous_const, fun ⟨a₁, _⟩ => a₁.elim⟩

/-! ### Subgame perfect equilibria of Figures 96.2 and 91.1 (claims 6.2.c, 6.2.j) -/

/-- The terminal history reached in Figure 91.1 after the proposal `(2 - k, k)` under
`(proposal j, answers r)`: `((2 - k, k), r k)`. -/
theorem fig91_1_outcomeFrom_single (j : Fin 3) (r : Fin 3 → Bool) (k : Fin 3) :
    fig91_1Form.outcomeFrom (prof2 (fig91_1Proposal j) (fig91_1Response r)) [.inl k]
      (fig91_1_nonterminal_single k).1 = fig91_1Terminal k (r k) := by
  rw [fig91_1Form.outcomeFrom_eq_append_act _ (fig91_1_nonterminal_single k)]
  exact fig91_1Form.outcomeFrom_of_isFiniteTerminal _ (fig91_1_isFiniteTerminal k (r k))

/-- The profile `(proposal j, answers r)` of Figure 91.1 is a subgame perfect equilibrium iff
player 2's answer to every proposal is a best one and the proposal `j` is a best one for
player 1 given the answers (Lemma 98.2). -/
theorem fig91_1_isSubgamePerfect_iff (j : Fin 3) (r : Fin 3 → Bool) :
    fig91_1Game.IsSubgamePerfect (prof2 (fig91_1Proposal j) (fig91_1Response r)) ↔
      (∀ k b, fig91_1Pay 1 k b ≤ fig91_1Pay 1 k (r k)) ∧
        ∀ k, fig91_1Pay 0 k (r k) ≤ fig91_1Pay 0 j (r j) := by
  set s := prof2 (fig91_1Proposal j) (fig91_1Response r) with hs
  have hnil : fig91_1Form.outcomeFrom s [] fig91_1_nonterminal_nil.1 = fig91_1Terminal j (r j) := by
    rw [fig91_1Form.outcomeFrom_eq_append_act _ fig91_1_nonterminal_nil]
    exact fig91_1_outcomeFrom_single j r j
  have hterm : ∀ k b (hm : [Sum.inl k] ++ [Sum.inr b] ∈ fig91_1Form.H),
      fig91_1Form.outcomeFrom s ([Sum.inl k] ++ [Sum.inr b]) hm = fig91_1Terminal k b :=
    fun k b _ => fig91_1Form.outcomeFrom_of_isFiniteTerminal _ (fig91_1_isFiniteTerminal k b)
  rw [fig91_1Game.one_deviation_property
    (fig91_1Form.hasFiniteHorizon_of_isFinite fig91_1_isFinite)]
  constructor
  · intro hd
    refine ⟨fun k b => ?_, fun k => ?_⟩
    · have d := hd [.inl k] (fig91_1_nonterminal_single k) (.inr b)
        (fig91_1_isFiniteTerminal k b).1
      change (fig91_1Payoff 1 (fig91_1Form.outcomeFrom s _ _).1 : ℝ) ≤
        fig91_1Payoff 1 (fig91_1Form.outcomeFrom s _ _).1 at d
      rw [hterm, fig91_1_outcomeFrom_single, fig91_1Payoff_terminal,
        fig91_1Payoff_terminal, Nat.cast_le] at d
      exact d
    · have d := hd [] fig91_1_nonterminal_nil (.inl k) (fig91_1_nonterminal_single k).1
      change (fig91_1Payoff 0 (fig91_1Form.outcomeFrom s _ _).1 : ℝ) ≤
        fig91_1Payoff 0 (fig91_1Form.outcomeFrom s _ _).1 at d
      rw [hnil] at d
      erw [fig91_1_outcomeFrom_single] at d
      rw [fig91_1Payoff_terminal, fig91_1Payoff_terminal, Nat.cast_le] at d
      exact d
  · rintro ⟨h1, h0⟩ h hh a ha
    rcases fig91_1_isNonterminal_iff.mp hh with rfl | ⟨k, rfl⟩
    · have key : ∀ a, (∃ y ∈ fig91_1Histories, [] ++ [a] = y) → ∃ k, a = Sum.inl k := by
        decide
      obtain ⟨k, rfl⟩ := key a ha
      change (fig91_1Payoff 0 (fig91_1Form.outcomeFrom s _ _).1 : ℝ) ≤
        fig91_1Payoff 0 (fig91_1Form.outcomeFrom s _ _).1
      rw [hnil]
      erw [fig91_1_outcomeFrom_single]
      rw [fig91_1Payoff_terminal, fig91_1Payoff_terminal, Nat.cast_le]
      exact h0 k
    · have key : ∀ k a, (∃ y ∈ fig91_1Histories, [Sum.inl k] ++ [a] = y) →
          ∃ b, a = Sum.inr b := by decide
      obtain ⟨b, rfl⟩ := key k a ha
      change (fig91_1Payoff 1 (fig91_1Form.outcomeFrom s _ _).1 : ℝ) ≤
        fig91_1Payoff 1 (fig91_1Form.outcomeFrom s _ _).1
      rw [hterm, fig91_1_outcomeFrom_single, fig91_1Payoff_terminal,
        fig91_1Payoff_terminal, Nat.cast_le]
      exact h1 k b

/-- The subgame perfect equilibria of Figure 91.1, as `(j, r)`: `((2, 0), yyy)` and
`((1, 1), nyy)`. -/
theorem fig91_1_isSubgamePerfect_iff_mem (j : Fin 3) (r : Fin 3 → Bool) :
    fig91_1Game.IsSubgamePerfect (prof2 (fig91_1Proposal j) (fig91_1Response r)) ↔
      (j, r) = (0, ![true, true, true]) ∨ (j, r) = (1, ![false, true, true]) := by
  rw [fig91_1_isSubgamePerfect_iff]
  revert j r
  decide

/-- **Claim** (O&R, §6.2, p. 97). The only subgame perfect equilibrium of the game of
Figure 96.2 is `(A, R)`, and the only subgame perfect equilibria of the game of Figure 91.1 are
`((2, 0), yyy)` and `((1, 1), nyy)`. -/
theorem claim_6_2_c :
    (∀ s, fig96_2Game.IsSubgamePerfect s ↔
      s = prof2 (fig96_2Strat1 true) (fig96_2Strat2 false)) ∧
    ∀ s, fig91_1Game.IsSubgamePerfect s ↔
      s = prof2 (fig91_1Proposal 0) (fig91_1Response ![true, true, true]) ∨
        s = prof2 (fig91_1Proposal 1) (fig91_1Response ![false, true, true]) := by
  refine ⟨fun s => ⟨bridge_fig96_2.2.1 s, fun e => e ▸ bridge_fig96_2.1⟩, fun s => ?_⟩
  obtain ⟨j, r, rfl⟩ := fig91_1_profile_cases s
  rw [fig91_1_isSubgamePerfect_iff_mem]
  have inj : ∀ j' r', prof2 (fig91_1Proposal j) (fig91_1Response r) =
      prof2 (fig91_1Proposal j') (fig91_1Response r') ↔ (j, r) = (j', r') := by
    intro j' r'
    constructor
    · intro e
      have hj : fig91_1Proposal j = fig91_1Proposal j' := by simpa using congrFun e 0
      have hr : fig91_1Response r = fig91_1Response r' := by simpa using congrFun e 1
      rw [fig91_1Proposal_bijective.1 hj, fig91_1Response_bijective.1 hr]
    · intro e
      simp only [Prod.mk.injEq] at e
      rw [e.1, e.2]
  rw [inj, inj]

/-- **Claim** (O&R, §6.1.3, pp. 96-97; the subgame perfection half of `claim_6_1_u`). Of the nine
Nash equilibria of Figure 91.1 (Example 96.1), all except `((2, 0), yyy)` and `((1, 1), nyy)`
are ruled out by subgame perfection, and those two are subgame perfect. -/
theorem claim_6_1_u_spe :
    ∀ p ∈ fig91_1NashList,
      (fig91_1Game.IsSubgamePerfect (prof2 (fig91_1Proposal p.1) (fig91_1Response p.2)) ↔
        p = (0, ![true, true, true]) ∨ p = (1, ![false, true, true])) := by
  rintro ⟨j, r⟩ -
  exact fig91_1_isSubgamePerfect_iff_mem j r

/-- **Claim** (O&R, §6.2, p. 100). Kuhn's theorem makes no claim of uniqueness: the game of
Figure 91.1 has the two subgame perfect equilibria `((2, 0), yyy)` and `((1, 1), nyy)`, and
they are not equivalent for either player: player 1 strictly prefers the outcome of the first,
player 2 that of the second. -/
theorem claim_6_2_j :
    fig91_1Game.IsSubgamePerfect (prof2 (fig91_1Proposal 0) (fig91_1Response ![true, true, true]))
      ∧ fig91_1Game.IsSubgamePerfect
        (prof2 (fig91_1Proposal 1) (fig91_1Response ![false, true, true])) ∧
      Strict (fig91_1Game.strategicForm.pref 0)
        (prof2 (fig91_1Proposal 0) (fig91_1Response ![true, true, true]))
        (prof2 (fig91_1Proposal 1) (fig91_1Response ![false, true, true])) ∧
      Strict (fig91_1Game.strategicForm.pref 1)
        (prof2 (fig91_1Proposal 1) (fig91_1Response ![false, true, true]))
        (prof2 (fig91_1Proposal 0) (fig91_1Response ![true, true, true])) := by
  refine ⟨(fig91_1_isSubgamePerfect_iff_mem _ _).mpr (Or.inl rfl),
    (fig91_1_isSubgamePerfect_iff_mem _ _).mpr (Or.inr rfl), ?_, ?_⟩ <;>
  · refine ⟨(fig91_1_pref_iff _ _ _ _ _).mpr (by decide), fun h => ?_⟩
    have := (fig91_1_pref_iff _ _ _ _ _).mp h
    revert this
    decide

/-- **Claim** (O&R, §6.2, p. 100), an instance: the game of Figure 96.2 has no indifference
between distinct terminal histories, so it has a unique subgame perfect equilibrium, obtained
here directly (`claim_6_2_k`) and through the bridge (`claim_6_2_k_bridge`). -/
theorem claim_6_2_k_fig96_2 :
    (∃! s, fig96_2Game.IsSubgamePerfect s) ∧ ∃! s, fig96_2Game.IsSubgamePerfect s :=
  ⟨fig96_2Game.claim_6_2_k (fig96_2Form.isFinite_iff.mpr fig96_2_H_finite) fig96_2_no_indifference,
    fig96_2Game.claim_6_2_k_bridge (fig96_2Form.isFinite_iff.mpr fig96_2_H_finite)
      fig96_2_no_indifference⟩

/-! ### Claim 6.2.e: the length of a game and the prose form of Lemma 98.2 -/

/-- **Claim** (O&R, §6.2, p. 98). A finite horizon game has a length `ℓ(Γ)`, the length of its
longest history; and (prose form of Lemma 98.2) a profile is a subgame perfect equilibrium iff in
every subgame the first mover cannot obtain a better outcome by changing only his initial
action (`lemma_98_2`). -/
theorem claim_6_2_e [DecidableEq N] (G : ExtensiveGame N A) (hF : G.form.HasFiniteHorizon)
    (s : Profile G.form.Strategy) :
    (∃! L, G.form.IsLength L) ∧
      (G.IsSubgamePerfect s ↔
        ∀ (i : N) (h : List A) (hh : G.form.IsNonterminal h), G.form.player h = i →
          ∀ si : (G.form.subform h hh.1).Strategy i,
            (∀ g : {g : List A // (G.form.subform h hh.1).IsNonterminal g ∧
                (G.form.subform h hh.1).player g = i},
              g.1 ≠ [] → si g = G.form.restrict h hh.1 (s i) g) →
            (G.subgame h hh.1).pref i
              ((G.form.subform h hh.1).outcome (G.form.restrictProfile h hh.1 s))
              ((G.form.subform h hh.1).outcome
                (update (G.form.restrictProfile h hh.1 s) i si))) :=
  ⟨G.form.existsUnique_isLength hF, G.lemma_98_2 hF s⟩

/-- The length of the game of Figure 91.1 is `2` (an instance of `IsLength`). -/
theorem fig91_1_isLength : fig91_1Form.IsLength 2 := by
  refine ⟨⟨[.inl 0, .inr true], (fig91_1_isFiniteTerminal 0 true).1, rfl⟩, fun h hh => ?_⟩
  have key : ∀ h ∈ fig91_1Histories, h.length ≤ 2 := by decide
  exact key h (ExtensiveGameForm.mem_ofList.mp hh)

/-! ### Claim 6.2.h: chess -/

/-- **Claim** (O&R, §6.2, p. 100): chess. Abstract form: a FINITE two-player extensive game with
perfect information whose terminal histories are wins for White (`v = 1`), draws (`v = 0`) or
wins for Black (`v = -1`), White (player 1) preferring higher `v` and Black lower `v` (strictly
competitive). Then (i) it has a subgame perfect equilibrium, hence a Nash equilibrium
(Proposition 99.2); (ii) the equilibrium payoff is unique (Proposition 22.2 (b), OR1
`proposition_22_2_b_pref`, on the strategic form); (iii) either White has a strategy that
guarantees a win, or Black has one, or each player has a strategy that guarantees at least a
draw. -/
theorem claim_6_2_h (G : ExtensiveGame (Fin 2) A) (hF : G.form.IsFinite)
    (v : G.form.Terminal → ℝ) (hv0 : ∀ z z', G.pref 0 z z' ↔ v z' ≤ v z)
    (hv1 : ∀ z z', G.pref 1 z z' ↔ v z ≤ v z') (hv : ∀ z, v z = 1 ∨ v z = 0 ∨ v z = -1) :
    (∃ s, G.IsSubgamePerfect s ∧ G.IsNashEquilibrium s) ∧
      (∀ s t, G.IsNashEquilibrium s → G.IsNashEquilibrium t →
        v (G.form.outcome s) = v (G.form.outcome t)) ∧
      ((∃ x : G.form.Strategy 0, ∀ y, v (G.form.outcome (prof2 x y)) = 1) ∨
        (∃ y : G.form.Strategy 1, ∀ x, v (G.form.outcome (prof2 x y)) = -1) ∨
        ((∃ x : G.form.Strategy 0, ∀ y, 0 ≤ v (G.form.outcome (prof2 x y))) ∧
          ∃ y : G.form.Strategy 1, ∀ x, v (G.form.outcome (prof2 x y)) ≤ 0)) := by
  obtain ⟨s, hs⟩ := G.proposition_99_2 hF
  have hne := hs.isNashEquilibrium
  have hSC : G.strategicForm.IsStrictlyCompetitive := fun a b => by
    change G.pref 0 _ _ ↔ G.pref 1 _ _
    rw [hv0, hv1]
  have hrep : Represents (fun p => v (G.form.outcome p)) (G.strategicForm.pref 0) :=
    fun a b => hv0 _ _
  have huniq : ∀ s t, G.IsNashEquilibrium s → G.IsNashEquilibrium t →
      v (G.form.outcome s) = v (G.form.outcome t) := by
    intro s t hs ht
    rw [eq_prof2 s] at hs ⊢
    rw [eq_prof2 t] at ht ⊢
    have := proposition_22_2_b_pref hSC hrep hs ht 0
    exact le_antisymm ((hv0 _ _).mp this.2) ((hv0 _ _).mp this.1)
  refine ⟨⟨s, hs, hne⟩, huniq, ?_⟩
  rw [eq_prof2 s] at hne
  rw [ExtensiveGame.claim_6_1_l, StrategicGame.isNashEquilibrium_prof2_iff] at hne
  obtain ⟨hx, hy⟩ := hne
  have hle : ∀ z, v z ≤ 1 := fun z => by rcases hv z with h | h | h <;> rw [h] <;> norm_num
  have hge : ∀ z, -1 ≤ v z := fun z => by rcases hv z with h | h | h <;> rw [h] <;> norm_num
  have hx' : ∀ x, v (G.form.outcome (prof2 x (s 1))) ≤ v (G.form.outcome (prof2 (s 0) (s 1))) :=
    fun x => (hv0 _ _).mp (hx x)
  have hy' : ∀ y, v (G.form.outcome (prof2 (s 0) (s 1))) ≤ v (G.form.outcome (prof2 (s 0) y)) :=
    fun y => (hv1 _ _).mp (hy y)
  rcases hv (G.form.outcome (prof2 (s 0) (s 1))) with h | h | h
  · exact Or.inl ⟨s 0, fun y => le_antisymm (hle _) (h ▸ hy' y)⟩
  · exact Or.inr (Or.inr ⟨⟨s 0, fun y => h ▸ hy' y⟩, ⟨s 1, fun x => h ▸ hx' x⟩⟩)
  · exact Or.inr (Or.inl ⟨s 1, fun x => le_antisymm (h ▸ hx' x) (hge _)⟩)

/-- The outcome classes of the toy "chess" instance on the form of Figure 96.2 (ours): `(A, R)`
is a win for White, `B` a draw, `(A, L)` a win for Black. -/
def toyChessValue (z : fig96_2Form.Terminal) : ℝ :=
  Sum.elim (fun k : List (Fin 4) => if k = [0, 3] then 1 else if k = [1] then 0 else -1)
    (fun _ => 0) z.1

/-- The toy "chess" game: White maximises and Black minimises `toyChessValue`. -/
abbrev toyChessGame : ExtensiveGame (Fin 2) (Fin 4) where
  form := fig96_2Form
  pref i := UtilityPref fun z => if i = 0 then toyChessValue z else -toyChessValue z
  isPreference _ := (claim_1_4_b _).1

/-- **Claim** (O&R, §6.2, p. 100), an instance of the hypotheses of `claim_6_2_h`. -/
theorem claim_6_2_h_instance :
    toyChessGame.form.IsFinite ∧ (∀ z z', toyChessGame.pref 0 z z' ↔
      toyChessValue z' ≤ toyChessValue z) ∧
      (∀ z z', toyChessGame.pref 1 z z' ↔ toyChessValue z ≤ toyChessValue z') ∧
      ∀ z, toyChessValue z = 1 ∨ toyChessValue z = 0 ∨ toyChessValue z = -1 := by
  refine ⟨fig96_2Form.isFinite_iff.mpr fig96_2_H_finite, fun _ _ => Iff.rfl,
    fun z z' => ?_, fun z => ?_⟩
  · change -toyChessValue z' ≤ -toyChessValue z ↔ _
    exact neg_le_neg_iff
  · rcases fig96_2_terminal_cases z with h | h | h <;> simp [toyChessValue, h]

end OR.PerfectInformation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercises on subgame perfect equilibrium (O&R §6.2, pp. 100-101)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 6, the exercises of §6.2 "Subgame
Perfect Equilibrium" (pp. 100-101): Exercises 100.2, 101.1, 101.2 and 101.3, and the claim of
p. 100 that announces Exercise 100.2.

## Reusable results

* `ExtensiveGame.NoIndifferenceCondition` (Exercise 100.2's condition) and, for finite horizon
  games, `indifferent_outcomeFrom_of_isSubgamePerfect` (all subgame perfect equilibria are
  mutually indifferent from every history) and `isSubgamePerfect_of_mix` (interchangeability).
* Deleting histories: a `HistoryFilter` (kept histories: `[]` kept, closed under initial
  segments; instances `HistoryFilter.cut h` and `HistoryFilter.avoidAfter h a'`),
  `ExtensiveGameForm.prune` (the smaller game form), `pruneCont s` (a terminal history of the
  smaller game is ranked as the terminal history `s` reaches from it), `pruneProfile` (the
  induced profile), `pruneLift`, the key identity `pruneCont_outcomeFrom`, and
  `ExtensiveGame.pruneGame`; `ExtensiveGame.isSubgamePerfect_pruneGame`: deleting histories
  preserves subgame perfection, for every game (no finiteness).

## Book items

* **Exercise 100.2**: `exercise_100_2_1`, `exercise_100_2_2` (finite games, as printed; the
  finite horizon versions above); `claim_6_2_l`; instance `exercise_100_2_instance` (a game with
  two subgame perfect equilibria satisfying the condition) and `exercise_100_2_condition_needed`
  (Figure 91.1: without the condition the conclusion fails).
* **Exercise 101.1**: `exercise_101_1` (any history `h`, reached or not; `h` becomes terminal,
  ranked as `(h, O_h(s|h))`, every other terminal history keeps its place) and
  `exercise_101_1_printed` (the subgame is not reached; then the outcome is also unchanged).
* **Exercise 101.2**: `exercise_101_2` (the induced profile is a subgame perfect equilibrium of
  the game without the histories `(h, a', h')`, whose terminal histories are ranked as in `Γ`).
* **Exercise 101.3** (armies): the game `armiesGame K L v` (histories: attack moves `true`,
  possibly ended by `false`; payoff: surviving battalions plus `v` for holding the island,
  `1 < v < 2`); `exercise_101_3`: a unique subgame perfect equilibrium, in which an attacker
  with `m` battalions against `n` attacks iff `m ≥ 2` and `n ≤ 2⌊m/2⌋`, no attack is answered by
  a counterattack, and army 1 wins iff `L < K` or `L = K` with `K` even;
  `exercise_101_3_excluding_occupier` (the reading in which army 2's `L` battalions exclude the
  occupying one: army 1 wins iff `L + 1 ≤ 2⌊K/2⌋`).

## Departures

* Exercise 100.2 is proved for finite horizon games (the book: finite games), Exercises 101.1
  and 101.2 for all games.
* Exercise 101.1: the hypothesis "not reached in the equilibrium" is not needed.
* Exercise 101.3: the book leaves open whether army 2's `L` battalions include the occupying one
  (both readings are proved) and what happens when an attack destroys the attacker's last
  battalion (here the island is left empty and the game ends; an attacker with one battalion
  never attacks, so this does not affect the equilibrium). "Wins" means holds the island at the
  end of the play.
-/

namespace OR.PerfectInformation

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function

variable {N A : Type*}

/-! ### Exercise 100.2: the no indifference condition -/

namespace ExtensiveGame

variable (G : ExtensiveGame N A)

/-- **Exercise 100.2** (O&R, p. 100). The *no indifference condition*: `z ∼ⱼ z'` for all
`j ∈ N` whenever `z ∼ᵢ z'` for some `i ∈ N` (`z`, `z'` terminal histories). -/
def NoIndifferenceCondition : Prop :=
  ∀ (i : N) (z z' : G.form.Terminal), Indifferent (G.pref i) z z' →
    ∀ j, Indifferent (G.pref j) z z'

/-- A game in which no player is indifferent between two distinct terminal histories (the
hypothesis of `claim_6_2_k`) satisfies the no indifference condition. -/
theorem noIndifferenceCondition_of_injective
    (hni : ∀ i z z', G.pref i z z' → G.pref i z' z → z = z') : G.NoIndifferenceCondition := by
  intro i z z' hz j
  obtain rfl := hni i z z' hz.1 hz.2
  exact (G.isPreference j).indifferent_refl z

/-- **Exercise 100.2 [1]**, general form (induction on the length of subgames). In a finite
horizon game satisfying the no indifference condition, any two subgame perfect equilibria reach,
from every history `h`, terminal histories between which every player is indifferent. -/
theorem indifferent_outcomeFrom_of_isSubgamePerfect (hF : G.form.HasFiniteHorizon)
    (hc : G.NoIndifferenceCondition) {s t : Profile G.form.Strategy}
    (hs : G.IsSubgamePerfect s) (ht : G.IsSubgamePerfect t) :
    ∀ h (hh : h ∈ G.form.H) (i : N),
      Indifferent (G.pref i) (G.form.outcomeFrom s h hh) (G.form.outcomeFrom t h hh) := by
  have hds := hs.noProfitableOneDeviation
  have hdt := ht.noProfitableOneDeviation
  suffices key : ∀ h ∈ G.form.H, ∀ (hh : h ∈ G.form.H) (i : N),
      Indifferent (G.pref i) (G.form.outcomeFrom s h hh) (G.form.outcomeFrom t h hh) from
    fun h hh => key h hh hh
  refine G.form.hasFiniteHorizon_induction hF fun h _ ih => ?_
  intro hh' i
  by_cases hnt : G.form.IsNonterminal h
  · have hj : Indifferent (G.pref (G.form.player h)) (G.form.outcomeFrom s h hh')
        (G.form.outcomeFrom t h hh') := by
      have ha := G.form.act_mem s h hnt
      have hb := G.form.act_mem t h hnt
      have h1 := hds h hnt _ hb
      have h2 := hdt h hnt _ ha
      have i1 := (ih _ hb hb (G.form.player h)).1
      have i2 := (ih _ ha ha (G.form.player h)).2
      constructor
      · have := (G.isPreference _).trans _ _ _ h1 i1
        rwa [← G.form.outcomeFrom_eq_append_act t hnt] at this
      · have := (G.isPreference _).trans _ _ _ h2 i2
        rwa [← G.form.outcomeFrom_eq_append_act s hnt] at this
    exact hc _ _ _ hj i
  · rw [G.form.outcomeFrom_of_not_isNonterminal s hh' hnt,
      G.form.outcomeFrom_of_not_isNonterminal t hh' hnt]
    exact (G.isPreference i).indifferent_refl _

/-- **Exercise 100.2 [1]** (O&R, p. 100). In a finite extensive game with perfect information
satisfying the no indifference condition, every player is indifferent among all subgame perfect
equilibrium outcomes. -/
theorem exercise_100_2_1 (hF : G.form.IsFinite) (hc : G.NoIndifferenceCondition)
    {s t : Profile G.form.Strategy} (hs : G.IsSubgamePerfect s) (ht : G.IsSubgamePerfect t)
    (i : N) : Indifferent (G.pref i) (G.form.outcome s) (G.form.outcome t) :=
  G.indifferent_outcomeFrom_of_isSubgamePerfect (G.form.hasFiniteHorizon_of_isFinite hF) hc hs
    ht [] G.form.nil_mem i

/-- **Claim** (O&R, §6.2, p. 100). If all players are indifferent between two outcomes whenever
any one player is, then, although there may be more than one subgame perfect equilibrium, all
players are indifferent between all subgame perfect equilibria (this is Exercise 100.2 [1]). -/
theorem claim_6_2_l (hF : G.form.IsFinite) (hc : G.NoIndifferenceCondition) :
    ∀ s t : Profile G.form.Strategy, G.IsSubgamePerfect s → G.IsSubgamePerfect t →
      ∀ i, Indifferent (G.pref i) (G.form.outcome s) (G.form.outcome t) :=
  fun _ _ hs ht i => G.exercise_100_2_1 hF hc hs ht i

/-- The profile `s''` mixing two subgame perfect equilibria `s`, `s'` reaches from every history
a terminal history between which and the one reached by `s` every player is indifferent
(induction on the length of subgames, using Exercise 100.2 [1] in every subgame). -/
theorem indifferent_outcomeFrom_of_mix (hF : G.form.HasFiniteHorizon)
    (hc : G.NoIndifferenceCondition) {s s' s'' : Profile G.form.Strategy}
    (hs : G.IsSubgamePerfect s) (hs' : G.IsSubgamePerfect s')
    (hmix : ∀ i, s'' i = s i ∨ s'' i = s' i) :
    ∀ h (hh : h ∈ G.form.H) (i : N),
      Indifferent (G.pref i) (G.form.outcomeFrom s'' h hh) (G.form.outcomeFrom s h hh) := by
  have h1 := G.indifferent_outcomeFrom_of_isSubgamePerfect hF hc hs' hs
  suffices key : ∀ h ∈ G.form.H, ∀ (hh : h ∈ G.form.H) (i : N),
      Indifferent (G.pref i) (G.form.outcomeFrom s'' h hh) (G.form.outcomeFrom s h hh) from
    fun h hh => key h hh hh
  refine G.form.hasFiniteHorizon_induction hF fun h _ ih => ?_
  intro hh' i
  by_cases hnt : G.form.IsNonterminal h
  · rcases hmix (G.form.player h) with e | e
    · have hact : G.form.act s'' h hnt = G.form.act s h hnt := by
        simp only [ExtensiveGameForm.act, e]
      have ha := G.form.act_mem s h hnt
      have e1 : G.form.outcomeFrom s'' h hh' = G.form.outcomeFrom s'' (h ++ [G.form.act s h hnt])
          ha := by
        rw [G.form.outcomeFrom_eq_append_act s'' hnt]
        exact G.form.outcomeFrom_congr s'' (by rw [hact]) _ _
      rw [e1, G.form.outcomeFrom_eq_append_act s hnt]
      exact ih _ ha ha i
    · have hact : G.form.act s'' h hnt = G.form.act s' h hnt := by
        simp only [ExtensiveGameForm.act, e]
      have ha := G.form.act_mem s' h hnt
      have e1 : G.form.outcomeFrom s'' h hh' =
          G.form.outcomeFrom s'' (h ++ [G.form.act s' h hnt]) ha := by
        rw [G.form.outcomeFrom_eq_append_act s'' hnt]
        exact G.form.outcomeFrom_congr s'' (by rw [hact]) _ _
      rw [e1]
      refine (G.isPreference i).indifferent_trans (ih _ ha ha i) ?_
      refine (G.isPreference i).indifferent_trans (IsPreference.indifferent_symm (h1 _ ha i)) ?_
      rw [← G.form.outcomeFrom_eq_append_act s' hnt]
      exact h1 h hh' i
  · rw [G.form.outcomeFrom_of_not_isNonterminal s'' hh' hnt,
      G.form.outcomeFrom_of_not_isNonterminal s hh' hnt]
    exact (G.isPreference i).indifferent_refl _

/-- **Exercise 100.2 [2]**, general form: in a finite horizon game satisfying the no
indifference condition the subgame perfect equilibria are interchangeable. -/
theorem isSubgamePerfect_of_mix (hF : G.form.HasFiniteHorizon) (hc : G.NoIndifferenceCondition)
    {s s' s'' : Profile G.form.Strategy} (hs : G.IsSubgamePerfect s)
    (hs' : G.IsSubgamePerfect s') (hmix : ∀ i, s'' i = s i ∨ s'' i = s' i) :
    G.IsSubgamePerfect s'' := by
  have hm := G.indifferent_outcomeFrom_of_mix hF hc hs hs' hmix
  have hds := hs.noProfitableOneDeviation
  refine (G.one_deviation_property hF s'').mpr ?_
  intro h hh a ha
  have pr := G.isPreference (G.form.player h)
  exact pr.trans _ _ _ (hm h hh.1 _).1 (pr.trans _ _ _ (hds h hh a ha) (hm _ ha _).2)

/-- **Exercise 100.2 [2]** (O&R, pp. 100-101). In a finite extensive game with perfect
information satisfying the no indifference condition, if `s` and `s'` are subgame perfect
equilibria then so is every `s''` with `s''ᵢ ∈ {sᵢ, s'ᵢ}` for each player `i` (the equilibria
are interchangeable). -/
theorem exercise_100_2_2 (hF : G.form.IsFinite) (hc : G.NoIndifferenceCondition)
    {s s' s'' : Profile G.form.Strategy} (hs : G.IsSubgamePerfect s)
    (hs' : G.IsSubgamePerfect s') (hmix : ∀ i, s'' i = s i ∨ s'' i = s' i) :
    G.IsSubgamePerfect s'' :=
  G.isSubgamePerfect_of_mix (G.form.hasFiniteHorizon_of_isFinite hF) hc hs hs' hmix

end ExtensiveGame

/-- The one-move game in which the player is indifferent between his two actions (an instance
of the no indifference condition with several subgame perfect equilibria). -/
abbrev oneMoveIndiffGame : ExtensiveGame Unit Bool where
  form := oneMoveForm
  pref _ := UtilityPref fun _ => (0 : ℝ)
  isPreference _ := (claim_1_4_b _).1

/-- The profile of the one-move game form choosing `b`. -/
def oneMoveChoose (b : Bool) : Profile oneMoveForm.Strategy :=
  fun _ g => ⟨b, by
    have hg : g.1 = [] := oneMoveForm_isNonterminal.mp g.2.1
    have h1 : ([] ++ [b] : List Bool).length ≤ 1 := by simp
    rw [hg]
    exact h1⟩

/-- **Exercise 100.2**, an instance: the one-move game with an indifferent player is finite and
satisfies the no indifference condition, and it has two distinct subgame perfect equilibria
(choose `true`, choose `false`), between whose outcomes the player is indifferent. -/
theorem exercise_100_2_instance :
    oneMoveForm.IsFinite ∧ oneMoveIndiffGame.NoIndifferenceCondition ∧
      oneMoveIndiffGame.IsSubgamePerfect (oneMoveChoose true) ∧
      oneMoveIndiffGame.IsSubgamePerfect (oneMoveChoose false) ∧
      oneMoveChoose true ≠ oneMoveChoose false ∧
      Indifferent (oneMoveIndiffGame.pref ()) (oneMoveForm.outcome (oneMoveChoose true))
        (oneMoveForm.outcome (oneMoveChoose false)) := by
  have hfin : oneMoveForm.IsFinite :=
    oneMoveForm.isFinite_iff.mpr (List.finite_length_le Bool 1)
  have hspe : ∀ b, oneMoveIndiffGame.IsSubgamePerfect (oneMoveChoose b) :=
    fun _ _ _ _ _ _ _ => le_refl (0 : ℝ)
  refine ⟨hfin, fun i z z' _ j => ⟨le_refl (0 : ℝ), le_refl (0 : ℝ)⟩, hspe true, hspe false,
    fun e => ?_, ⟨le_refl (0 : ℝ), le_refl (0 : ℝ)⟩⟩
  have hn : oneMoveForm.IsNonterminal [] := oneMoveForm_isNonterminal.mpr rfl
  have := congrArg Subtype.val (congrFun (congrFun e ()) ⟨[], hn, rfl⟩)
  simp [oneMoveChoose] at this

/-- **Exercise 100.2**: the no indifference condition cannot be dropped. The finite game of
Figure 91.1 has two subgame perfect equilibria between whose outcomes player 1 is not
indifferent (`claim_6_2_j`); by Exercise 100.2 [1] it violates the condition. -/
theorem exercise_100_2_condition_needed :
    fig91_1Form.IsFinite ∧ ¬fig91_1Game.NoIndifferenceCondition ∧
      ∃ s t, fig91_1Game.IsSubgamePerfect s ∧ fig91_1Game.IsSubgamePerfect t ∧
        ¬Indifferent (fig91_1Game.pref 0) (fig91_1Form.outcome s) (fig91_1Form.outcome t) := by
  obtain ⟨hs, ht, hst, -⟩ := claim_6_2_j
  have hni : ¬Indifferent (fig91_1Game.pref 0) (fig91_1Form.outcome
      (prof2 (fig91_1Proposal 0) (fig91_1Response ![true, true, true])))
      (fig91_1Form.outcome (prof2 (fig91_1Proposal 1) (fig91_1Response ![false, true, true]))) :=
    fun h => hst.2 h.2
  exact ⟨fig91_1_isFinite, fun hc => hni (fig91_1Game.exercise_100_2_1 fig91_1_isFinite hc hs ht 0),
    _, _, hs, ht, hni⟩

/-! ### Exercises 101.1 and 101.2: deleting histories -/

/-- A rule for deleting histories (ours, for Exercises 101.1 and 101.2): the histories `k` with
`keep k` are kept. The empty history is kept and the kept histories are closed under initial
segments, so deleting the others from a game form gives a game form (`ExtensiveGameForm.prune`).
-/
structure HistoryFilter (A : Type*) where
  /-- The histories that are kept. -/
  keep : List A → Prop
  /-- The empty history is kept. -/
  keep_nil : keep []
  /-- An initial segment of a kept history is kept. -/
  keep_of_append : ∀ k k' : List A, keep (k ++ k') → keep k

/-- Exercise 101.1's rule: delete the histories that strictly extend `h` (the subgame `Γ(h)`
except its initial history), so that `h` becomes terminal. -/
def HistoryFilter.cut (h : List A) : HistoryFilter A where
  keep k := h <+: k → k = h
  keep_nil hp := (List.prefix_nil.mp hp).symm
  keep_of_append k k' hk hp := by
    have e := hk (hp.trans (List.prefix_append k k'))
    have hkh : k <+: h := e ▸ List.prefix_append k k'
    exact (hp.eq_of_length (le_antisymm hp.length_le hkh.length_le)).symm

/-- Exercise 101.2's rule: delete the histories `(p, h')` extending a nonempty list `p` (in the
exercise `p = (h, a')`). -/
def HistoryFilter.avoid (p : List A) (hp : p ≠ []) : HistoryFilter A where
  keep k := ¬p <+: k
  keep_nil h := hp (List.prefix_nil.mp h)
  keep_of_append k k' hk hpk := hk (hpk.trans (List.prefix_append k k'))

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A) (P : HistoryFilter A)

/-- The game form obtained from `F` by deleting the histories not kept by `P` (same player
function). -/
def prune : ExtensiveGameForm N A where
  H := {k | k ∈ F.H ∧ P.keep k}
  nil_mem := ⟨F.nil_mem, P.keep_nil⟩
  mem_of_append_mem k k' hk := ⟨F.mem_of_append_mem k k' hk.1, P.keep_of_append k k' hk.2⟩
  player := F.player

variable {F P}

theorem mem_prune {k : List A} : k ∈ (F.prune P).H ↔ k ∈ F.H ∧ P.keep k := Iff.rfl

theorem isNonterminal_of_prune {k : List A} (hk : (F.prune P).IsNonterminal k) :
    F.IsNonterminal k := by
  obtain ⟨h1, a, ha⟩ := hk
  exact ⟨h1.1, a, ha.1⟩

theorem isInfiniteHistory_of_prune {x : ℕ → A} (hx : (F.prune P).IsInfiniteHistory x) :
    F.IsInfiniteHistory x :=
  fun n => (hx n).1

variable (F P)

/-- The terminal history of `F` assigned by the profile `s` to a terminal history of the pruned
game form: a finite terminal history `k` is sent to the terminal history `(k, O_k(s|k))` reached
from `k` under `s` (`k` itself if `k` was already terminal), an infinite one to itself. -/
noncomputable def pruneCont (s : Profile F.Strategy) : (F.prune P).Terminal → F.Terminal
  | ⟨Sum.inl k, hk⟩ => F.outcomeFrom s k ((F.prune P).isTerminal_inl.mp hk).1.1
  | ⟨Sum.inr x, hx⟩ => ⟨Sum.inr x, F.isTerminal_inr.mpr
      (isInfiniteHistory_of_prune ((F.prune P).isTerminal_inr.mp hx))⟩

theorem pruneCont_inl (s : Profile F.Strategy) (z : (F.prune P).Terminal) {k : List A}
    (hz : z.1 = Sum.inl k) (hk : k ∈ F.H) : F.pruneCont P s z = F.outcomeFrom s k hk := by
  obtain ⟨w, hw⟩ := z
  change w = _ at hz
  subst hz
  rfl

theorem pruneCont_inr (s : Profile F.Strategy) (z : (F.prune P).Terminal) {x : ℕ → A}
    (hz : z.1 = Sum.inr x) : (F.pruneCont P s z).1 = Sum.inr x := by
  obtain ⟨w, hw⟩ := z
  change w = _ at hz
  subst hz
  rfl

/-- The profile of the pruned game form induced by `s`, when the actions `s` prescribes at the
remaining nonterminal histories are not deleted. -/
def pruneProfile (s : Profile F.Strategy)
    (hs : ∀ k (hk : (F.prune P).IsNonterminal k),
      P.keep (k ++ [F.act s k (isNonterminal_of_prune hk)])) :
    Profile (F.prune P).Strategy :=
  fun i g => ⟨(s i ⟨g.1, isNonterminal_of_prune g.2.1, g.2.2⟩).1,
    (s i ⟨g.1, isNonterminal_of_prune g.2.1, g.2.2⟩).2, by
      obtain ⟨k, hk, rfl⟩ := g
      exact hs k hk⟩

theorem act_pruneProfile (s : Profile F.Strategy)
    (hs : ∀ k (hk : (F.prune P).IsNonterminal k),
      P.keep (k ++ [F.act s k (isNonterminal_of_prune hk)]))
    {k : List A} (hk : (F.prune P).IsNonterminal k) :
    (F.prune P).act (F.pruneProfile P s hs) k hk = F.act s k (isNonterminal_of_prune hk) :=
  rfl

open Classical in
/-- The profile of `F` that plays the profile `t` of the pruned game form at its nonterminal
histories and `s` elsewhere. -/
noncomputable def pruneLift (s : Profile F.Strategy) (t : Profile (F.prune P).Strategy) :
    Profile F.Strategy :=
  fun i g => if hg : (F.prune P).IsNonterminal g.1 then
      ⟨(t i ⟨g.1, hg, g.2.2⟩).1, (t i ⟨g.1, hg, g.2.2⟩).2.1⟩
    else s i g

variable {F P}

theorem act_pruneLift_of (s : Profile F.Strategy) (t : Profile (F.prune P).Strategy)
    {k : List A} (hk : (F.prune P).IsNonterminal k) (hk' : F.IsNonterminal k) :
    F.act (F.pruneLift P s t) k hk' = (F.prune P).act t k hk := by
  simp only [act, pruneLift, hk, ↓reduceDIte]
  rfl

theorem act_pruneLift_of_not (s : Profile F.Strategy) (t : Profile (F.prune P).Strategy)
    {k : List A} (hk : ¬(F.prune P).IsNonterminal k) (hk' : F.IsNonterminal k) :
    F.act (F.pruneLift P s t) k hk' = F.act s k hk' := by
  simp only [act, pruneLift, hk, ↓reduceDIte]

theorem pruneLift_pruneProfile (s : Profile F.Strategy)
    (hs : ∀ k (hk : (F.prune P).IsNonterminal k),
      P.keep (k ++ [F.act s k (isNonterminal_of_prune hk)])) :
    F.pruneLift P s (F.pruneProfile P s hs) = s := by
  funext i
  refine F.strategy_ext fun k hk hp => ?_
  subst hp
  by_cases hk2 : (F.prune P).IsNonterminal k
  · exact F.act_pruneLift_of s _ hk2 hk
  · exact F.act_pruneLift_of_not s _ hk2 hk

theorem pruneLift_congr (s : Profile F.Strategy) {t t' : Profile (F.prune P).Strategy} {i : N}
    (h : t i = t' i) : F.pruneLift P s t i = F.pruneLift P s t' i := by
  funext g
  by_cases hg : (F.prune P).IsNonterminal g.1
  · apply Subtype.ext
    simp only [pruneLift, hg, ↓reduceDIte]
    rw [h]
  · simp only [pruneLift, hg, ↓reduceDIte]

theorem others_pruneLift (s : Profile F.Strategy)
    (hs : ∀ k (hk : (F.prune P).IsNonterminal k),
      P.keep (k ++ [F.act s k (isNonterminal_of_prune hk)]))
    {t : Profile (F.prune P).Strategy} {i : N}
    (ht : others t i = others (F.pruneProfile P s hs) i) :
    others (F.pruneLift P s t) i = others s i := by
  funext j
  have htj : t j.1 = F.pruneProfile P s hs j.1 := congrFun ht j
  have e : F.pruneLift P s t j.1 = F.pruneLift P s (F.pruneProfile P s hs) j.1 :=
    pruneLift_congr s htj
  simp only [others_apply]
  rw [e, pruneLift_pruneProfile]

/-- The key identity: the terminal history of `F` assigned (by `pruneCont`) to the terminal
history reached from `k` under a profile `t` of the pruned game form is the terminal history
reached from `k` in `F` when `t` is played at the remaining nonterminal histories and `s`
elsewhere. -/
theorem pruneCont_outcomeFrom (s : Profile F.Strategy) (t : Profile (F.prune P).Strategy)
    {k : List A} (hk : k ∈ (F.prune P).H) :
    F.pruneCont P s ((F.prune P).outcomeFrom t k hk) =
      F.outcomeFrom (F.pruneLift P s t) k hk.1 := by
  classical
  set u := F.pruneLift P s t with hu
  have hstep : ∀ g, (F.prune P).IsNonterminal g → F.step u g = (F.prune P).step t g := by
    intro g hg
    rw [F.step_of_isNonterminal u (isNonterminal_of_prune hg),
      (F.prune P).step_of_isNonterminal t hg, hu, act_pruneLift_of s t hg]
  by_cases hstop : ∃ n, ¬(F.prune P).IsNonterminal ((F.prune P).playFrom t k n)
  · set n0 := Nat.find hstop
    have hz : ¬(F.prune P).IsNonterminal ((F.prune P).playFrom t k n0) := Nat.find_spec hstop
    have hpl : ∀ m ≤ n0, F.playFrom u k m = (F.prune P).playFrom t k m := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hnt : (F.prune P).IsNonterminal ((F.prune P).playFrom t k m) :=
          not_not.mp (Nat.find_min hstop (by omega))
        rw [F.playFrom_succ, (F.prune P).playFrom_succ, ih (by omega), hstep _ hnt]
    set z := (F.prune P).playFrom t k n0 with hzdef
    have hzH : z ∈ (F.prune P).H := (F.prune P).playFrom_mem t hk n0
    rw [← (F.prune P).outcomeFrom_playFrom t hk n0,
      (F.prune P).outcomeFrom_of_not_isNonterminal t hzH hz,
      F.pruneCont_inl P s _ rfl hzH.1, ← F.outcomeFrom_playFrom u hk.1 n0]
    rw [F.outcomeFrom_congr u (hpl n0 le_rfl) (F.playFrom_mem u hk.1 n0) hzH.1]
    refine F.outcomeFrom_eq_of_playFrom_eq hzH.1 (F.playFrom_eq_of_act_eq ?_)
    intro q hq hzq
    have hq' : ¬(F.prune P).IsNonterminal q := by
      intro hq2
      obtain ⟨r, rfl⟩ := hzq
      cases r with
      | nil => exact hz (by simpa using hq2)
      | cons b r =>
        refine hz ⟨hzH, b, (F.prune P).mem_of_append_mem (z ++ [b]) r ?_⟩
        simpa using hq2.1
    exact (act_pruneLift_of_not s t hq' hq).symm
  · have hall : ∀ n, (F.prune P).IsNonterminal ((F.prune P).playFrom t k n) :=
      fun n => not_not.mp fun hn => hstop ⟨n, hn⟩
    have hpl : ∀ n, F.playFrom u k n = (F.prune P).playFrom t k n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [F.playFrom_succ, (F.prune P).playFrom_succ, ih, hstep _ (hall n)]
    obtain ⟨x, hx, -⟩ := (F.prune P).exists_eq_inr_of_reaches t
      ((F.prune P).reaches_outcomeFrom t k hk) hall
    symm
    rw [F.outcomeFrom_eq_iff, F.pruneCont_inr P s _ hx]
    intro n
    rw [hpl n, ← hx]
    exact (F.prune P).reaches_outcomeFrom t k hk n

end ExtensiveGameForm

namespace ExtensiveGame

variable (G : ExtensiveGame N A)

/-- The game obtained from `G` by deleting the histories not kept by `P`, a terminal history `z`
of the new game being ranked as the terminal history `φ z` of `G`. -/
abbrev pruneGame (P : HistoryFilter A) (φ : (G.form.prune P).Terminal → G.form.Terminal) :
    ExtensiveGame N A where
  form := G.form.prune P
  pref i z z' := G.pref i (φ z) (φ z')
  isPreference i := (claim_2_1_b φ (G.isPreference i)).1

/-- **Deleting histories preserves subgame perfection** (the common core of Exercises 101.1
and 101.2; no finiteness assumption). Let `s` be a subgame perfect equilibrium of `G`, delete
histories by a rule `P` that keeps the actions `s` prescribes at the remaining nonterminal
histories, and rank each terminal history `z` of the new game as the terminal history of `G`
that `s` reaches from it. Then the profile induced by `s` is a subgame perfect equilibrium of the
new game. -/
theorem isSubgamePerfect_pruneGame {s : Profile G.form.Strategy} (hs : G.IsSubgamePerfect s)
    (P : HistoryFilter A)
    (hact : ∀ k (hk : (G.form.prune P).IsNonterminal k),
      P.keep (k ++ [G.form.act s k (ExtensiveGameForm.isNonterminal_of_prune hk)]))
    (φ : (G.form.prune P).Terminal → G.form.Terminal)
    (hφ : ∀ z, φ z = G.form.pruneCont P s z) :
    (G.pruneGame P φ).IsSubgamePerfect (G.form.pruneProfile P s hact) := by
  refine ((G.pruneGame P φ).isSubgamePerfect_iff_outcomeFrom _).mpr ?_
  intro k hk t ht
  change G.pref _ (φ _) (φ _)
  rw [hφ, hφ, ExtensiveGameForm.pruneCont_outcomeFrom, ExtensiveGameForm.pruneCont_outcomeFrom,
    ExtensiveGameForm.pruneLift_pruneProfile]
  exact G.pref_outcomeFrom_of_isSubgamePerfect hs hk.1.1
    (ExtensiveGameForm.others_pruneLift s hact ht)

end ExtensiveGame

/-- Exercise 101.2's rule: delete the histories `(h, a', h')` (those extending `(h, a')`). -/
def HistoryFilter.avoidAfter (h : List A) (a' : A) : HistoryFilter A where
  keep k := ¬(h ++ [a']) <+: k
  keep_nil hp := by simpa using List.prefix_nil.mp hp
  keep_of_append k k' hk hpk := hk (hpk.trans (List.prefix_append k k'))

namespace ExtensiveGameForm

variable {F : ExtensiveGameForm N A} {P : HistoryFilter A}

/-- A terminal history of the pruned game form that is already terminal in `F` is assigned to
itself. -/
theorem pruneCont_of_isTerminal (s : Profile F.Strategy) (z : (F.prune P).Terminal)
    (hz : F.IsTerminal z.1) : F.pruneCont P s z = ⟨z.1, hz⟩ := by
  obtain ⟨w, hw⟩ := z
  cases w with
  | inl k =>
    rw [F.pruneCont_inl P s _ rfl ((F.prune P).isTerminal_inl.mp hw).1.1]
    exact F.outcomeFrom_of_isFiniteTerminal s (F.isTerminal_inl.mp hz)
  | inr x => exact Subtype.ext (F.pruneCont_inr P s _ rfl)

/-- Deleting the subgame `Γ(h)`: the actions at the remaining nonterminal histories are kept. -/
theorem cut_keep_append {h k : List A} (hk : (F.prune (HistoryFilter.cut h)).IsNonterminal k)
    (b : A) : (HistoryFilter.cut h).keep (k ++ [b]) := by
  intro hp
  rcases List.prefix_concat_iff.mp hp with e | hpk
  · exact e.symm
  · have hkh : k = h := hk.1.2 hpk
    subst hkh
    obtain ⟨a, ha⟩ := hk.2
    have := ha.2 (List.prefix_append _ _)
    simp at this

/-- Deleting the subgame `Γ(h)` makes `h` a terminal history. -/
theorem cut_isFiniteTerminal {h : List A} (hh : h ∈ F.H) :
    (F.prune (HistoryFilter.cut h)).IsFiniteTerminal h :=
  ⟨⟨hh, fun _ => rfl⟩, fun a ha => by
    have := ha.2 (List.prefix_append _ _)
    simp at this⟩

/-- Deleting the subgame `Γ(h)`: every terminal history other than `h` was terminal in `F`. -/
theorem cut_isTerminal_of_ne {h : List A} (z : (F.prune (HistoryFilter.cut h)).Terminal)
    (hz : z.1 ≠ Sum.inl h) : F.IsTerminal z.1 := by
  obtain ⟨w, hw⟩ := z
  cases w with
  | inl k =>
    have hk := (F.prune _).isTerminal_inl.mp hw
    refine F.isTerminal_inl.mpr ⟨hk.1.1, fun b hb => ?_⟩
    have hkb : ¬(HistoryFilter.cut h).keep (k ++ [b]) := fun hkb => hk.2 b ⟨hb, hkb⟩
    apply hkb
    intro hp
    rcases List.prefix_concat_iff.mp hp with e | hpk
    · exact e.symm
    · exact absurd (congrArg Sum.inl (hk.1.2 hpk)) hz
  | inr x =>
    exact F.isTerminal_inr.mpr (isInfiniteHistory_of_prune ((F.prune _).isTerminal_inr.mp hw))

/-- Deleting the histories `(h, a', h')`: the actions that `s` prescribes are kept when
`s` does not choose `a'` at `h`. -/
theorem avoidAfter_keep_append {s : Profile F.Strategy} {h : List A} {a' : A}
    (hh : F.IsNonterminal h) (hsa : F.act s h hh ≠ a') {k : List A}
    (hk : (F.prune (HistoryFilter.avoidAfter h a')).IsNonterminal k) :
    (HistoryFilter.avoidAfter h a').keep (k ++ [F.act s k (isNonterminal_of_prune hk)]) := by
  intro hp
  rcases List.prefix_concat_iff.mp hp with e | hpk
  · obtain ⟨rfl, e2⟩ := List.append_inj' e rfl
    simp only [List.cons.injEq, and_true] at e2
    exact hsa e2.symm
  · exact hk.1.2 hpk

/-- Deleting the histories `(h, a', h')` when another action `a ≠ a'` remains at `h`: every
terminal history of the new game form is a terminal history of `F`. -/
theorem avoidAfter_isTerminal {h : List A} {a a' : A} (hha : h ++ [a] ∈ F.H) (hne : a' ≠ a)
    (z : (F.prune (HistoryFilter.avoidAfter h a')).Terminal) : F.IsTerminal z.1 := by
  obtain ⟨w, hw⟩ := z
  cases w with
  | inl k =>
    have hk := (F.prune _).isTerminal_inl.mp hw
    refine F.isTerminal_inl.mpr ⟨hk.1.1, fun b hb => ?_⟩
    have hkb : ¬(HistoryFilter.avoidAfter h a').keep (k ++ [b]) := fun hkb => hk.2 b ⟨hb, hkb⟩
    have hp : (h ++ [a']) <+: k ++ [b] := not_not.mp hkb
    rcases List.prefix_concat_iff.mp hp with e | hpk
    · obtain ⟨rfl, -⟩ := List.append_inj' e rfl
      refine hk.2 a ⟨hha, fun hpa => hne ?_⟩
      have := hpa.eq_of_length (by simp)
      simpa using this
    · exact hk.1.2 hpk
  | inr x =>
    exact F.isTerminal_inr.mpr (isInfiniteHistory_of_prune ((F.prune _).isTerminal_inr.mp hw))

end ExtensiveGameForm

namespace ExtensiveGame

variable (G : ExtensiveGame N A)

/-- **Exercise 101.1** (O&R, p. 101), general form. Let `s` be a subgame perfect equilibrium of
`Γ` and `h` a history. Delete the subgame `Γ(h)` (the histories strictly extending `h`), so that
`h` becomes terminal, and assign to `h` the outcome `(h, O_h(s|h))` of the equilibrium in the
deleted subgame (every other terminal history keeps its place in the preferences). Then the
profile induced by `s` is a subgame perfect equilibrium of the new game. The book's hypothesis
that the subgame is not reached in the equilibrium is not needed (see `exercise_101_1_printed`).
-/
theorem exercise_101_1 {s : Profile G.form.Strategy} (hs : G.IsSubgamePerfect s) (h : List A)
    (hh : h ∈ G.form.H) :
    (G.form.prune (HistoryFilter.cut h)).IsFiniteTerminal h ∧
      (∀ z : (G.form.prune (HistoryFilter.cut h)).Terminal, z.1 = Sum.inl h →
        G.form.pruneCont (HistoryFilter.cut h) s z =
          G.form.embed h hh ((G.form.subform h hh).outcome (G.form.restrictProfile h hh s))) ∧
      (∀ z : (G.form.prune (HistoryFilter.cut h)).Terminal, z.1 ≠ Sum.inl h →
        ∃ hz : G.form.IsTerminal z.1, G.form.pruneCont (HistoryFilter.cut h) s z = ⟨z.1, hz⟩) ∧
      (G.pruneGame (HistoryFilter.cut h)
        (G.form.pruneCont (HistoryFilter.cut h) s)).IsSubgamePerfect
        (G.form.pruneProfile (HistoryFilter.cut h) s
          fun _ hk => ExtensiveGameForm.cut_keep_append hk _) := by
  refine ⟨ExtensiveGameForm.cut_isFiniteTerminal hh, fun z hz => ?_, fun z hz => ?_,
    G.isSubgamePerfect_pruneGame hs _ _ _ fun _ => rfl⟩
  · rw [G.form.pruneCont_inl _ s z hz hh]
    exact G.form.outcomeFrom_eq_embed s h hh
  · exact ⟨_, G.form.pruneCont_of_isTerminal s z
      (ExtensiveGameForm.cut_isTerminal_of_ne z hz)⟩

/-- **Exercise 101.1** (O&R, p. 101), as printed: deleting a subgame `Γ(h)` not reached in the
subgame perfect equilibrium `s` (the history `h` is not an initial segment of `O(s)`), and
assigning to `h` the equilibrium outcome of the deleted subgame, the induced profile is a
subgame perfect equilibrium of the new game, with the same outcome as `s`. -/
theorem exercise_101_1_printed {s : Profile G.form.Strategy} (hs : G.IsSubgamePerfect s)
    {h : List A} (hh : G.form.IsNonterminal h) (hnr : ¬IsSeqPrefix h (G.form.outcome s).1) :
    (G.pruneGame (HistoryFilter.cut h)
        (G.form.pruneCont (HistoryFilter.cut h) s)).IsSubgamePerfect
        (G.form.pruneProfile (HistoryFilter.cut h) s
          fun _ hk => ExtensiveGameForm.cut_keep_append hk _) ∧
      ((G.form.prune (HistoryFilter.cut h)).outcome (G.form.pruneProfile (HistoryFilter.cut h) s
          fun _ hk => ExtensiveGameForm.cut_keep_append hk _)).1 = (G.form.outcome s).1 := by
  refine ⟨(G.exercise_101_1 hs h hh.1).2.2.2, ?_⟩
  have e : G.form.pruneCont (HistoryFilter.cut h) s
      ((G.form.prune (HistoryFilter.cut h)).outcome (G.form.pruneProfile (HistoryFilter.cut h) s
        fun _ hk => ExtensiveGameForm.cut_keep_append hk _)) = G.form.outcome s := by
    have := G.form.pruneCont_outcomeFrom s (G.form.pruneProfile (HistoryFilter.cut h) s
      fun _ hk => ExtensiveGameForm.cut_keep_append hk _)
      (G.form.prune (HistoryFilter.cut h)).nil_mem
    rwa [ExtensiveGameForm.pruneLift_pruneProfile] at this
  generalize (G.form.prune (HistoryFilter.cut h)).outcome (G.form.pruneProfile
    (HistoryFilter.cut h) s fun _ hk => ExtensiveGameForm.cut_keep_append hk _) = z at e ⊢
  by_cases hz : z.1 = Sum.inl h
  · exfalso
    rw [G.form.pruneCont_inl _ s z hz hh.1] at e
    have := G.form.isSeqPrefix_outcomeFrom s hh.1
    rw [e] at this
    exact hnr this
  · rw [G.form.pruneCont_of_isTerminal s z (ExtensiveGameForm.cut_isTerminal_of_ne z hz)] at e
    exact congrArg Subtype.val e

/-- **Exercise 101.2** (O&R, p. 101). Let `s` be a subgame perfect equilibrium of `Γ`, `h` a
nonterminal history with `s_{P(h)}(h) = a`, and `a' ≠ a`. Let `Γ'` be the game obtained from `Γ`
by deleting all histories `(h, a', h')`; its terminal histories are terminal histories of `Γ`,
ranked as in `Γ`. Then the profile `s'` of `Γ'` induced by `s` is a subgame perfect equilibrium of
`Γ'`. (The book's `a' ∈ A(h)` is not needed: otherwise nothing is deleted.) -/
theorem exercise_101_2 {s : Profile G.form.Strategy} (hs : G.IsSubgamePerfect s) {h : List A}
    (hh : G.form.IsNonterminal h) {a a' : A} (hsa : G.form.act s h hh = a) (hne : a' ≠ a) :
    (∀ k, k ∈ (G.form.prune (HistoryFilter.avoidAfter h a')).H ↔
        k ∈ G.form.H ∧ ∀ h', k ≠ h ++ [a'] ++ h') ∧
      (G.pruneGame (HistoryFilter.avoidAfter h a') fun z =>
          ⟨z.1, ExtensiveGameForm.avoidAfter_isTerminal (hsa ▸ G.form.act_mem s h hh) hne z⟩
        ).IsSubgamePerfect (G.form.pruneProfile (HistoryFilter.avoidAfter h a') s
          fun _ hk => ExtensiveGameForm.avoidAfter_keep_append hh
            (fun e => hne (e.symm.trans hsa)) hk) := by
  refine ⟨fun k => ?_, G.isSubgamePerfect_pruneGame hs _ _ _ fun z =>
    (G.form.pruneCont_of_isTerminal s z _).symm⟩
  change k ∈ G.form.H ∧ ¬(h ++ [a']) <+: k ↔ _
  exact and_congr_right fun _ => ⟨fun hk t e => hk ⟨t, e.symm⟩, fun hk ⟨t, e⟩ => hk t e.symm⟩

end ExtensiveGame

/-! ### Exercise 101.3: the armies game -/

/-- Exercise 101.3: the battalions army `a` has at the start, army 1 (index `0`) `K`, army 2
(index `1`) `L` (counting the battalion that initially holds the island). -/
def armiesBase (K L : ℕ) (a : Fin 2) : ℕ := if a = 0 then K else L

/-- The army that may attack after `j` attacks (army 1 after an even number). -/
def armiesAttacker (j : ℕ) : Fin 2 := if j % 2 = 0 then 0 else 1

/-- The army that holds the island (if it has a battalion left) after `j` attacks: army 2 after
an even number. -/
def armiesOccupier (j : ℕ) : Fin 2 := if j % 2 = 0 then 1 else 0

/-- After `j` attacks each army has lost `j` battalions: the battalions of the attacker. -/
def armiesM (K L j : ℕ) : ℕ := armiesBase K L (armiesAttacker j) - j

/-- After `j` attacks: the battalions of the occupier (the occupying battalion included). -/
def armiesN (K L j : ℕ) : ℕ := armiesBase K L (armiesOccupier j) - j

/-- The closed form of the attack decision: an attacker with `m` battalions facing an occupier
with `n` battalions attacks iff `m ≥ 2` and `n ≤ 2⌊m/2⌋`. -/
def armiesAttacks (m n : ℕ) : Bool := decide (2 ≤ m ∧ n ≤ 2 * (m / 2))

/-- The attack decision after `j` attacks. -/
def armiesW (K L j : ℕ) : Bool := armiesAttacks (armiesM K L j) (armiesN K L j)

/-- The number of attacks after which the play ends if the attack decisions `armiesW` are
followed from `j` attacks on: one more attack, never answered by a counterattack. -/
def armiesTau (K L j : ℕ) : ℕ := if j < min K L ∧ armiesW K L j = true then j + 1 else j

/-- The payoff of army `a` at the end of the play after `j` attacks: its surviving battalions
`base - j`, plus `v` (`1 < v < 2`) if it holds the island. -/
noncomputable def armiesPay (K L : ℕ) (v : ℝ) (a : Fin 2) (j : ℕ) : ℝ :=
  (armiesBase K L a : ℝ) - j + if armiesOccupier j = a ∧ j < armiesBase K L a then v else 0

/-- Army `a` holds the island at the end of the play after `j` attacks. -/
def armiesHolds (K L : ℕ) (a : Fin 2) (j : ℕ) : Prop :=
  armiesOccupier j = a ∧ j < armiesBase K L a

theorem armiesOccupier_succ (j : ℕ) : armiesOccupier (j + 1) = armiesAttacker j := by
  unfold armiesOccupier armiesAttacker
  split_ifs <;> first | rfl | (exfalso; omega)

theorem armiesAttacker_succ (j : ℕ) : armiesAttacker (j + 1) = armiesOccupier j := by
  unfold armiesOccupier armiesAttacker
  split_ifs <;> first | rfl | (exfalso; omega)

theorem armiesOccupier_ne (j : ℕ) : armiesOccupier j ≠ armiesAttacker j := by
  unfold armiesOccupier armiesAttacker
  split_ifs <;> decide

theorem armiesOccupier_add_two (j : ℕ) : armiesOccupier (j + 1 + 1) = armiesOccupier j := by
  rw [armiesOccupier_succ, armiesAttacker_succ]

theorem armies_min_base (K L j : ℕ) :
    min (armiesBase K L (armiesAttacker j)) (armiesBase K L (armiesOccupier j)) = min K L := by
  rcases Nat.mod_two_eq_zero_or_one j with h | h <;>
    simp [armiesBase, armiesAttacker, armiesOccupier, h, min_comm]

theorem armiesM_succ (K L j : ℕ) : armiesM K L (j + 1) = armiesN K L j - 1 := by
  unfold armiesM armiesN
  rw [armiesAttacker_succ]
  omega

theorem armiesN_succ (K L j : ℕ) : armiesN K L (j + 1) = armiesM K L j - 1 := by
  unfold armiesM armiesN
  rw [armiesOccupier_succ]
  omega

theorem armies_lt_min_iff (K L j : ℕ) :
    j < min K L ↔ 1 ≤ armiesM K L j ∧ 1 ≤ armiesN K L j := by
  have := armies_min_base K L j
  unfold armiesM armiesN
  omega

/-- The recursion behind the closed form: an attacker with `m` battalions attacks iff `m ≥ 2`
and the occupier, left with `n - 1` battalions against `m - 1`, would not counterattack. -/
theorem armiesAttacks_rec (m n : ℕ) :
    armiesAttacks m n = true ↔ 2 ≤ m ∧ armiesAttacks (n - 1) (m - 1) = false := by
  simp only [armiesAttacks, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

theorem armiesW_iff (K L j : ℕ) :
    armiesW K L j = true ↔ 2 ≤ armiesM K L j ∧ armiesW K L (j + 1) = false := by
  unfold armiesW
  rw [armiesM_succ, armiesN_succ]
  exact armiesAttacks_rec _ _

theorem armiesPay_attacker_self {K L j : ℕ} (v : ℝ) (hj : j ≤ armiesBase K L (armiesAttacker j)) :
    armiesPay K L v (armiesAttacker j) j = (armiesM K L j : ℝ) := by
  unfold armiesPay armiesM
  simp only [armiesOccupier_ne j, false_and, ↓reduceIte]
  rw [Nat.cast_sub hj]
  ring

theorem armiesPay_attacker_succ {K L j : ℕ} (v : ℝ)
    (hj : j + 1 ≤ armiesBase K L (armiesAttacker j)) :
    armiesPay K L v (armiesAttacker j) (j + 1) =
      (armiesM K L j : ℝ) - 1 + if 2 ≤ armiesM K L j then v else 0 := by
  unfold armiesPay
  rw [armiesOccupier_succ]
  simp only [true_and]
  unfold armiesM
  rw [Nat.cast_sub (by omega)]
  push_cast
  split_ifs <;> first | (exfalso; omega) | ring

theorem armiesPay_attacker_add_two {K L j : ℕ} (v : ℝ)
    (hj : j + 1 + 1 ≤ armiesBase K L (armiesAttacker j)) :
    armiesPay K L v (armiesAttacker j) (j + 1 + 1) = (armiesM K L j : ℝ) - 2 := by
  unfold armiesPay armiesM
  rw [armiesOccupier_add_two]
  simp only [armiesOccupier_ne j, false_and, ↓reduceIte]
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

/-- The attacker's comparison after `j < min K L` attacks, when the decisions `armiesW` are
followed afterwards: attacking is strictly better iff `armiesW` says attack. -/
theorem armiesPay_compare {K L j : ℕ} {v : ℝ} (hv1 : 1 < v) (hv2 : v < 2) (hj : j < min K L) :
    (armiesW K L j = true →
      armiesPay K L v (armiesAttacker j) j <
        armiesPay K L v (armiesAttacker j) (armiesTau K L (j + 1))) ∧
    (armiesW K L j = false →
      armiesPay K L v (armiesAttacker j) (armiesTau K L (j + 1)) <
        armiesPay K L v (armiesAttacker j) j) := by
  have hmn := (armies_lt_min_iff K L j).mp hj
  have hjb : j < armiesBase K L (armiesAttacker j) := by unfold armiesM at hmn; omega
  have hW := armiesW_iff K L j
  have h1 := armies_lt_min_iff K L (j + 1)
  rw [armiesM_succ, armiesN_succ] at h1
  rw [armiesPay_attacker_self v hjb.le]
  constructor
  · intro hw
    obtain ⟨h2, hw1⟩ := hW.mp hw
    have ht : armiesTau K L (j + 1) = j + 1 := by simp [armiesTau, hw1]
    rw [ht, armiesPay_attacker_succ v (by omega)]
    simp only [h2, ↓reduceIte]
    linarith
  · intro hw
    by_cases h2 : 2 ≤ armiesM K L j
    · have hw1 : armiesW K L (j + 1) = true := by
        by_contra hc
        rw [Bool.not_eq_true] at hc
        rw [hW.mpr ⟨h2, hc⟩] at hw
        exact Bool.noConfusion hw
      have hm1 : 2 ≤ armiesM K L (j + 1) := by
        have := (armiesW_iff K L (j + 1)).mp hw1
        exact this.1
      rw [armiesM_succ] at hm1
      have hj1 : j + 1 < min K L := h1.mpr ⟨by omega, by omega⟩
      have ht : armiesTau K L (j + 1) = j + 1 + 1 := by simp [armiesTau, hw1, hj1]
      have hjb2 : j + 1 + 1 ≤ armiesBase K L (armiesAttacker j) := by unfold armiesM at h2; omega
      rw [ht, armiesPay_attacker_add_two v hjb2]
      linarith
    · have hm : armiesM K L j = 1 := by omega
      have hj1 : ¬j + 1 < min K L := fun h => by have := h1.mp h; omega
      have ht : armiesTau K L (j + 1) = j + 1 := by simp [armiesTau, hj1]
      rw [ht, armiesPay_attacker_succ v (by unfold armiesM at hm; omega)]
      rw [hm]
      norm_num

/-- Exercise 101.3: the game form of the armies game. A history is a list of `true` (attack)
moves, possibly ended by `false` (no attack); the play ends when an army has no battalion left,
that is after `min K L` attacks. -/
def armiesForm (K L : ℕ) : ExtensiveGameForm (Fin 2) Bool where
  H := {h | false ∉ h.dropLast ∧ h.length ≤ min K L}
  nil_mem := by simp
  mem_of_append_mem h h' hm := by
    refine ⟨stopForm.mem_of_append_mem h h' hm.1, ?_⟩
    have := hm.2
    rw [List.length_append] at this
    omega
  player h := armiesAttacker h.length

/-- The number of attacks in a (finite) sequence of moves. -/
def armiesIdx : ActionSeq Bool → ℕ := Sum.elim (fun h => h.count true) fun _ => 0

/-- The payoff of army `a` at a terminal history. -/
noncomputable def armiesU (K L : ℕ) (v : ℝ) (a : Fin 2) (z : (armiesForm K L).Terminal) : ℝ :=
  armiesPay K L v a (armiesIdx z.1)

/-- **Exercise 101.3** (O&R, p. 101): the armies game. Army 1 (`K` battalions) and army 2 (`L`
battalions, one of which holds the island) alternately decide whether to attack the island
(army 1 first); an attack destroys the occupying battalion and one attacking battalion, and the
attacker occupies the island if it has a battalion left. Each army's payoff is its number of
surviving battalions plus `v` if it holds the island, `1 < v < 2`. -/
abbrev armiesGame (K L : ℕ) (v : ℝ) : ExtensiveGame (Fin 2) Bool where
  form := armiesForm K L
  pref a := UtilityPref (armiesU K L v a)
  isPreference _ := (claim_1_4_b _).1

theorem armiesForm_mem_append_singleton {K L : ℕ} {h : List Bool} {b : Bool} :
    h ++ [b] ∈ (armiesForm K L).H ↔ false ∉ h ∧ h.length + 1 ≤ min K L := by
  change false ∉ (h ++ [b]).dropLast ∧ (h ++ [b]).length ≤ min K L ↔ _
  rw [List.dropLast_concat, List.length_append, List.length_singleton]

theorem armiesForm_isNonterminal_iff {K L : ℕ} {h : List Bool} :
    (armiesForm K L).IsNonterminal h ↔ false ∉ h ∧ h.length < min K L := by
  rw [ExtensiveGameForm.isNonterminal_iff]
  constructor
  · rintro ⟨b, hb⟩
    have := armiesForm_mem_append_singleton.mp hb
    exact ⟨this.1, by omega⟩
  · intro hh
    exact ⟨true, armiesForm_mem_append_singleton.mpr ⟨hh.1, by omega⟩⟩

theorem armies_isNonterminal_rep {K L j : ℕ} (hj : j < min K L) :
    (armiesForm K L).IsNonterminal (List.replicate j true) :=
  armiesForm_isNonterminal_iff.mpr ⟨by simp, by simpa using hj⟩

theorem armies_mem_rep {K L j : ℕ} (hj : j ≤ min K L) :
    List.replicate j true ∈ (armiesForm K L).H := by
  refine ⟨fun hf => ?_, by simpa using hj⟩
  have := List.dropLast_subset _ hf
  simp at this

theorem armies_mem_stop {K L j : ℕ} (hj : j < min K L) :
    List.replicate j true ++ [false] ∈ (armiesForm K L).H :=
  armiesForm_mem_append_singleton.mpr ⟨by simp, by simpa using hj⟩

theorem armies_mem_attack {K L j : ℕ} (hj : j < min K L) :
    List.replicate j true ++ [true] ∈ (armiesForm K L).H :=
  armiesForm_mem_append_singleton.mpr ⟨by simp, by simpa using hj⟩

theorem armies_eq_rep {K L : ℕ} {k : List Bool} (hk : (armiesForm K L).IsNonterminal k) :
    ∃ j, k = List.replicate j true ∧ j < min K L := by
  obtain ⟨hf, hl⟩ := armiesForm_isNonterminal_iff.mp hk
  refine ⟨k.length, List.eq_replicate_iff.mpr ⟨rfl, fun b hb => ?_⟩, hl⟩
  cases b
  · exact absurd hb hf
  · rfl

theorem armies_player_rep (K L j : ℕ) :
    (armiesForm K L).player (List.replicate j true) = armiesAttacker j := by
  change armiesAttacker (List.replicate j true).length = _
  rw [List.length_replicate]

theorem armies_idx_stop {K L j : ℕ} (s : Profile (armiesForm K L).Strategy) (hj : j < min K L) :
    armiesIdx ((armiesForm K L).outcomeFrom s (List.replicate j true ++ [false])
      (armies_mem_stop hj)).1 = j := by
  have hn : ¬(armiesForm K L).IsNonterminal (List.replicate j true ++ [false]) := fun h =>
    (armiesForm_isNonterminal_iff.mp h).1 (by simp)
  rw [(armiesForm K L).outcomeFrom_of_not_isNonterminal s _ hn]
  simp [armiesIdx]

theorem armies_idx_end {K L : ℕ} (s : Profile (armiesForm K L).Strategy) :
    armiesIdx ((armiesForm K L).outcomeFrom s (List.replicate (min K L) true)
      (armies_mem_rep le_rfl)).1 = min K L := by
  have hn : ¬(armiesForm K L).IsNonterminal (List.replicate (min K L) true) := fun h => by
    have := (armiesForm_isNonterminal_iff.mp h).2
    simp at this
  rw [(armiesForm K L).outcomeFrom_of_not_isNonterminal s _ hn]
  simp [armiesIdx]

/-- If the attack decisions `armiesW` are taken from `j` attacks on, the play from `j` attacks
ends after `armiesTau K L j` attacks. -/
theorem armies_idx_outcomeFrom {K L j : ℕ} (s : Profile (armiesForm K L).Strategy)
    (hj : j ≤ min K L)
    (hact : ∀ k (hk : k < min K L), j ≤ k →
      (armiesForm K L).act s (List.replicate k true) (armies_isNonterminal_rep hk) =
        armiesW K L k) :
    armiesIdx ((armiesForm K L).outcomeFrom s (List.replicate j true) (armies_mem_rep hj)).1 =
      armiesTau K L j := by
  rcases lt_or_eq_of_le hj with hlt | heq
  · have hnt := armies_isNonterminal_rep hlt
    rw [(armiesForm K L).outcomeFrom_eq_append_act s hnt]
    cases hW : armiesW K L j with
    | false =>
      have ha : (armiesForm K L).act s (List.replicate j true) hnt = false :=
        (hact j hlt le_rfl).trans hW
      rw [(armiesForm K L).outcomeFrom_congr s (by rw [ha]) _ (armies_mem_stop hlt),
        armies_idx_stop s hlt]
      simp [armiesTau, hW]
    | true =>
      have ha : (armiesForm K L).act s (List.replicate j true) hnt = true :=
        (hact j hlt le_rfl).trans hW
      have hτ : armiesTau K L j = j + 1 := by simp [armiesTau, hW, hlt]
      rw [hτ, (armiesForm K L).outcomeFrom_congr s
        (by rw [ha, ← List.replicate_succ']) _ (armies_mem_rep hlt)]
      by_cases h1 : j + 1 < min K L
      · have hnt1 := armies_isNonterminal_rep h1
        have hW1 : armiesW K L (j + 1) = false := ((armiesW_iff K L j).mp hW).2
        have ha1 : (armiesForm K L).act s (List.replicate (j + 1) true) hnt1 = false :=
          (hact (j + 1) h1 (by omega)).trans hW1
        rw [(armiesForm K L).outcomeFrom_eq_append_act s hnt1,
          (armiesForm K L).outcomeFrom_congr s (by rw [ha1]) _ (armies_mem_stop h1),
          armies_idx_stop s h1]
      · have he : j + 1 = min K L := by omega
        have := armies_idx_end s
        rw [(armiesForm K L).outcomeFrom_congr s (by rw [← he]) _ (armies_mem_rep le_rfl), this, he]
  · subst heq
    rw [armies_idx_end s]
    simp [armiesTau]

/-- In every subgame perfect equilibrium of the armies game the attacker after `j` attacks takes
the decision `armiesW K L j` (downward induction on `j`, by the one deviation property). -/
theorem armies_act_of_isSubgamePerfect {K L : ℕ} {v : ℝ} (hv1 : 1 < v) (hv2 : v < 2)
    {s : Profile (armiesForm K L).Strategy} (hs : (armiesGame K L v).IsSubgamePerfect s) :
    ∀ j (hj : j < min K L),
      (armiesForm K L).act s (List.replicate j true) (armies_isNonterminal_rep hj) =
        armiesW K L j := by
  have hd := hs.noProfitableOneDeviation
  suffices key : ∀ d j (hj : j < min K L), min K L - j ≤ d →
      (armiesForm K L).act s (List.replicate j true) (armies_isNonterminal_rep hj) =
        armiesW K L j from
    fun j hj => key _ j hj le_rfl
  intro d
  induction d with
  | zero => intro j hj hd0; omega
  | succ d ih =>
    intro j hj hdj
    have hT := armies_idx_outcomeFrom s (j := j + 1) hj fun k hk hjk => ih k hk (by omega)
    have hnt := armies_isNonterminal_rep hj
    have hc := armiesPay_compare hv1 hv2 hj
    have e1 : (armiesForm K L).outcomeFrom s (List.replicate j true ++ [true])
        (armies_mem_attack hj) =
        (armiesForm K L).outcomeFrom s (List.replicate (j + 1) true) (armies_mem_rep hj) :=
      (armiesForm K L).outcomeFrom_congr s List.replicate_succ'.symm _ _
    have hdf : armiesU K L v (armiesAttacker j) ((armiesForm K L).outcomeFrom s
        (List.replicate j true ++ [false]) (armies_mem_stop hj)) ≤
        armiesU K L v (armiesAttacker j)
          ((armiesForm K L).outcomeFrom s (List.replicate j true) hnt.1) := by
      have := hd _ hnt false (armies_mem_stop hj)
      rw [armies_player_rep] at this
      exact this
    have hdt : armiesU K L v (armiesAttacker j) ((armiesForm K L).outcomeFrom s
        (List.replicate j true ++ [true]) (armies_mem_attack hj)) ≤
        armiesU K L v (armiesAttacker j)
          ((armiesForm K L).outcomeFrom s (List.replicate j true) hnt.1) := by
      have := hd _ hnt true (armies_mem_attack hj)
      rw [armies_player_rep] at this
      exact this
    unfold armiesU at hdf hdt
    rw [armies_idx_stop s hj] at hdf
    rw [e1, hT] at hdt
    rw [(armiesForm K L).outcomeFrom_eq_append_act s hnt] at hdf hdt
    have hgoal : ∀ b, (armiesForm K L).act s (List.replicate j true) hnt = b →
        b = armiesW K L j := by
      intro b hb
      cases b with
      | false =>
        rw [(armiesForm K L).outcomeFrom_congr s (by rw [hb]) _ (armies_mem_stop hj),
          armies_idx_stop s hj] at hdt
        cases hW : armiesW K L j with
        | false => rfl
        | true => exact absurd hdt (not_le.mpr (hc.1 hW))
      | true =>
        rw [(armiesForm K L).outcomeFrom_congr s (by rw [hb]) _ (armies_mem_attack hj), e1,
          hT] at hdf
        cases hW : armiesW K L j with
        | false => exact absurd hdf (not_le.mpr (hc.2 hW))
        | true => rfl
    exact hgoal _ rfl

/-- The profile in which the attacker after `j` attacks takes the decision `armiesW K L j`. -/
def armiesProfile (K L : ℕ) : Profile (armiesForm K L).Strategy :=
  (armiesForm K L).ofChoiceProfile (fun h => armiesW K L h.length) fun _ hh =>
    armiesForm_mem_append_singleton.mpr
      ⟨(armiesForm_isNonterminal_iff.mp hh).1, (armiesForm_isNonterminal_iff.mp hh).2⟩

theorem armiesProfile_act {K L j : ℕ} (hj : j < min K L) :
    (armiesForm K L).act (armiesProfile K L) (List.replicate j true)
      (armies_isNonterminal_rep hj) = armiesW K L j := by
  change armiesW K L (List.replicate j true).length = _
  rw [List.length_replicate]

theorem armiesForm_hasFiniteHorizon (K L : ℕ) : (armiesForm K L).HasFiniteHorizon :=
  ⟨min K L, fun _ hh => hh.2⟩

/-- `armiesProfile` is a subgame perfect equilibrium (one deviation property). -/
theorem armiesProfile_isSubgamePerfect {K L : ℕ} {v : ℝ} (hv1 : 1 < v) (hv2 : v < 2) :
    (armiesGame K L v).IsSubgamePerfect (armiesProfile K L) := by
  refine ((armiesGame K L v).one_deviation_property (armiesForm_hasFiniteHorizon K L)
    _).mpr ?_
  intro k hk b hb
  obtain ⟨j, rfl, hj⟩ := armies_eq_rep hk
  have hT0 := armies_idx_outcomeFrom (armiesProfile K L) hj.le fun i hi _ => armiesProfile_act hi
  have hT1 := armies_idx_outcomeFrom (armiesProfile K L) (j := j + 1) hj
    fun i hi _ => armiesProfile_act hi
  have hc := armiesPay_compare (v := v) hv1 hv2 hj
  change armiesU K L v _ _ ≤ armiesU K L v _ _
  rw [armies_player_rep]
  unfold armiesU
  rw [hT0]
  cases b with
  | false =>
    rw [armies_idx_stop _ hj]
    cases hW : armiesW K L j with
    | false => simp [armiesTau, hW]
    | true =>
      have hW1 : armiesW K L (j + 1) = false := ((armiesW_iff K L j).mp hW).2
      have := hc.1 hW
      have e : armiesTau K L j = armiesTau K L (j + 1) := by simp [armiesTau, hW, hW1, hj]
      rw [e]
      exact this.le
  | true =>
    rw [(armiesForm K L).outcomeFrom_congr _ List.replicate_succ'.symm hb (armies_mem_rep hj),
      hT1]
    cases hW : armiesW K L j with
    | false =>
      have e : armiesTau K L j = j := by simp [armiesTau, hW]
      rw [e]
      exact (hc.2 hW).le
    | true =>
      have hW1 : armiesW K L (j + 1) = false := ((armiesW_iff K L j).mp hW).2
      have e : armiesTau K L j = armiesTau K L (j + 1) := by simp [armiesTau, hW, hW1, hj]
      rw [e]

/-- The armies game has at most one subgame perfect equilibrium. -/
theorem armies_isSubgamePerfect_unique {K L : ℕ} {v : ℝ} (hv1 : 1 < v) (hv2 : v < 2)
    {s t : Profile (armiesForm K L).Strategy} (hs : (armiesGame K L v).IsSubgamePerfect s)
    (ht : (armiesGame K L v).IsSubgamePerfect t) : s = t := by
  funext i
  refine (armiesForm K L).strategy_ext fun k hk hp => ?_
  subst hp
  obtain ⟨j, rfl, hj⟩ := armies_eq_rep hk
  exact (armies_act_of_isSubgamePerfect hv1 hv2 hs j hj).trans
    (armies_act_of_isSubgamePerfect hv1 hv2 ht j hj).symm

theorem armiesTau_zero {K L : ℕ} (hL : 1 ≤ L) :
    armiesTau K L 0 = if 2 ≤ K ∧ L ≤ 2 * (K / 2) then 1 else 0 := by
  have hM : armiesM K L 0 = K := by simp [armiesM, armiesBase, armiesAttacker]
  have hN : armiesN K L 0 = L := by simp [armiesN, armiesBase, armiesOccupier]
  unfold armiesTau armiesW armiesAttacks
  rw [hM, hN]
  by_cases hc : 2 ≤ K ∧ L ≤ 2 * (K / 2)
  · have h0 : 0 < min K L := by omega
    simp [hc, h0]
  · simp [hc]

/-- Army 1 holds the island at the end of the play of the subgame perfect equilibrium iff
`K ≥ 2` and `L ≤ 2⌊K/2⌋`; otherwise army 2 does. -/
theorem armiesHolds_tau_zero {K L : ℕ} (hL : 1 ≤ L) :
    (armiesHolds K L 0 (armiesTau K L 0) ↔ 2 ≤ K ∧ L ≤ 2 * (K / 2)) ∧
      (armiesHolds K L 1 (armiesTau K L 0) ↔ ¬(2 ≤ K ∧ L ≤ 2 * (K / 2))) := by
  rw [armiesTau_zero hL]
  by_cases hc : 2 ≤ K ∧ L ≤ 2 * (K / 2)
  · simp only [hc, and_self, ↓reduceIte, not_true_eq_false, iff_false, iff_true]
    simp [armiesHolds, armiesOccupier, armiesBase]
    omega
  · simp only [hc, ↓reduceIte, iff_false, not_false_eq_true, iff_true]
    simp [armiesHolds, armiesOccupier, armiesBase]
    omega

/-- The closed form of the winner condition: `K ≥ 2` and `L ≤ 2⌊K/2⌋` iff `L < K`, or `L = K`
with `K` even (when `L ≥ 1`). -/
theorem armies_win_iff {K L : ℕ} (hL : 1 ≤ L) :
    (2 ≤ K ∧ L ≤ 2 * (K / 2)) ↔ L < K ∨ (L = K ∧ K % 2 = 0) := by
  omega

/-- **Exercise 101.3** (O&R, p. 101). In the armies game (`armiesGame K L v`, army 2's `L`
battalions including the one holding the island, `L ≥ 1`, `1 < v < 2`):
* there is a unique subgame perfect equilibrium;
* in it the attacker, with `m` battalions against an occupier with `n`, attacks iff `m ≥ 2` and
  `n ≤ 2⌊m/2⌋`; an attack is never answered by a counterattack;
* army 1 wins (holds the island at the end) iff `K ≥ 2` and `L ≤ 2⌊K/2⌋`, that is iff `L < K`,
  or `L = K` with `K` even; otherwise army 2 keeps the island. -/
theorem exercise_101_3 (K L : ℕ) (hL : 1 ≤ L) {v : ℝ} (hv1 : 1 < v) (hv2 : v < 2) :
    (∃! s, (armiesGame K L v).IsSubgamePerfect s) ∧
    (∀ s, (armiesGame K L v).IsSubgamePerfect s → ∀ j (hj : j < min K L),
      ((armiesForm K L).act s (List.replicate j true) (armies_isNonterminal_rep hj) = true ↔
        2 ≤ armiesM K L j ∧ armiesN K L j ≤ 2 * (armiesM K L j / 2)) ∧
      ∀ hj1 : j + 1 < min K L,
        (armiesForm K L).act s (List.replicate j true) (armies_isNonterminal_rep hj) = true →
        (armiesForm K L).act s (List.replicate (j + 1) true) (armies_isNonterminal_rep hj1) =
          false) ∧
    (∀ s, (armiesGame K L v).IsSubgamePerfect s →
      (armiesHolds K L 0 (armiesIdx ((armiesForm K L).outcome s).1) ↔
        L < K ∨ (L = K ∧ K % 2 = 0)) ∧
      (armiesHolds K L 1 (armiesIdx ((armiesForm K L).outcome s).1) ↔
        ¬(L < K ∨ (L = K ∧ K % 2 = 0)))) := by
  refine ⟨⟨armiesProfile K L, armiesProfile_isSubgamePerfect hv1 hv2, fun t ht =>
    armies_isSubgamePerfect_unique hv1 hv2 ht (armiesProfile_isSubgamePerfect hv1 hv2)⟩,
    fun s hs j hj => ⟨?_, fun hj1 ha => ?_⟩, fun s hs => ?_⟩
  · rw [armies_act_of_isSubgamePerfect hv1 hv2 hs j hj]
    simp [armiesW, armiesAttacks]
  · rw [armies_act_of_isSubgamePerfect hv1 hv2 hs j hj] at ha
    rw [armies_act_of_isSubgamePerfect hv1 hv2 hs (j + 1) hj1]
    exact ((armiesW_iff K L j).mp ha).2
  · have hidx : armiesIdx ((armiesForm K L).outcome s).1 = armiesTau K L 0 :=
      armies_idx_outcomeFrom s (Nat.zero_le _) fun k hk _ =>
        armies_act_of_isSubgamePerfect hv1 hv2 hs k hk
    rw [hidx, ← armies_win_iff hL]
    exact armiesHolds_tau_zero hL

/-- **Exercise 101.3** (O&R, p. 101), the other reading of the data: if army 2's `L` battalions
do not include the one initially holding the island (so army 2 has `L + 1`), army 1 wins in the
unique subgame perfect equilibrium iff `K ≥ 2` and `L + 1 ≤ 2⌊K/2⌋`, that is iff `L + 1 < K`,
or `L + 1 = K` with `K` even. -/
theorem exercise_101_3_excluding_occupier (K L : ℕ) {v : ℝ} (hv1 : 1 < v) (hv2 : v < 2) :
    (∃! s, (armiesGame K (L + 1) v).IsSubgamePerfect s) ∧
    ∀ s, (armiesGame K (L + 1) v).IsSubgamePerfect s →
      (armiesHolds K (L + 1) 0 (armiesIdx ((armiesForm K (L + 1)).outcome s).1) ↔
        2 ≤ K ∧ L + 1 ≤ 2 * (K / 2)) := by
  obtain ⟨h1, -, h3⟩ := exercise_101_3 K (L + 1) (by omega) hv1 hv2
  refine ⟨h1, fun s hs => ?_⟩
  rw [(h3 s hs).1, armies_win_iff (by omega)]

end OR.PerfectInformation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Chance moves, simultaneous moves and the interpretation of a strategy (O&R §6.3-6.4)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 6, §6.3 "Two Extensions of the
Definition of a Game" (pp. 101-103), §6.4 "The Interpretation of a Strategy" (pp. 103-104) and
the cheap-talk game of §6.6.2 (p. 114). This module provides the two reusable extensions of the
core `ExtensiveGameForm` (histories in book order, infinite histories allowed, arbitrary action
types, no finiteness in any definition): games with CHANCE MOVES (reused with imperfect
information in later projects) and games with SIMULTANEOUS MOVES (reused by repeated games).

## Chance moves (§6.3.1)

* `ChanceGameForm N A`: an `ExtensiveGameForm (Option N) A` (`player h = none` is chance, the
  book's `c`) and `chance h hc : PMF A`, the measure `f_c(·|h)`, supported in `A(h)`.
  `IsChanceHistory`, strategies `Strategy i` (those of `some i` in the underlying form), and
  `fillChance s` (a profile of the underlying form, arbitrary at chance histories).
* Lotteries: `stepLottery` (one step of play), `playLottery s n h` (the history after `n`
  steps, chance draws independent at each step), `histLottery`, and the OUTCOME LOTTERY
  `outcomeLottery s h hh : PMF F.form.Terminal` (meaningful in finite horizon games, where
  `horizonBound` steps reach a terminal history with probability one;
  `isFiniteTerminal_of_mem_support_histLottery`, `outcomeLottery_eq_map`). Recursions:
  `histLottery_player`, `histLottery_chance`, `outcomeLottery_player`,
  `outcomeLottery_of_isFiniteTerminal`; `claim_6_3_b` collects them. (For infinite plays with
  chance a measure on infinite sequences would be needed; it is not built here.)
* `ChanceGame N A`: preferences `pref i` on LOTTERIES over terminal histories (as printed).
  `IsSubgamePerfect` (Definition 97.2 with `≿ᵢ|h` read as the push-forward along
  `z' ↦ (h, z')`), `NoProfitableOneDeviation`, `IsExpectedPayoffRep u`, `ofExpectedPayoff`.
* Expected values: `lotteryExpect` (with `_pure`, `_eq_sum`, `_bind`, `_map`, `_congr`),
  `liftPayoff`, `expectFrom` and its recursion in finite games (`expectFrom_player`,
  `expectFrom_chance`, `lotteryExpect_outcomeLottery`, `toReal_outcomeLottery_apply`);
  backward induction with chance moves `cbiChoice`, `cbiProfile`, `cbiProfile_oneShot`.
* **Exercise 102.1**: as printed (any preference relation on lotteries) both parts are FALSE:
  `exercise_102_1_1_printed_false`, `exercise_102_1_2_printed_false` (a one-player game,
  `exr102Game`, whose lottery preference `exr102Value` violates independence). Corrected, with
  expected-payoff (vNM) preferences, for finite games: the one deviation property
  `exercise_102_1_1` and Kuhn's theorem `exercise_102_1_2` (direct proofs).

## Simultaneous moves (§6.3.2)

* `SimultaneousGameForm N X B`: histories of action VECTORS `X` (stored as an
  `ExtensiveGameForm Unit X`), the set of movers `players h = P(h)`, components
  `comp i : X → B i`, with `A(h) = ×_{i ∈ P(h)} Aᵢ(h)` (`comp_inj`, `comp_prod`,
  `claim_6_3_c`; `actionSetOf i h = Aᵢ(h)`). Strategies `Strategy i`; the played vector
  `jointAct s h hh` (`comp_jointAct`, `eq_jointAct`, `jointAct_congr`, `profile_ext`);
  `jointProfile`, `outcomeFrom`, `outcome` (finite or infinite terminal histories, as in the
  core).
* `SimultaneousGame N X B`: preferences on terminal histories; `ofPayoff`, `strategicForm`,
  `IsNashEquilibrium`, `IsSubgamePerfect` ("`i ∈ P(h)`"), `NoProfitableOneDeviation`,
  `IsSubgamePerfect.noProfitableOneDeviation`.
* One deviation: the shared step `ExtensiveGameForm.rel_outcomeFrom_of_step` (it re-derives the
  perfect-information case, `ExtensiveGame.isSubgamePerfect_of_noProfitableOneDeviation_step`),
  `SimultaneousGame.isSubgamePerfect_iff_oneDeviation` (no infinite history) and
  **Exercise 103.3 [1]** `exercise_103_3_1` (finite horizon). **Exercise 103.3 [2]**:
  `exercise_103_3_2` (Matching Pennies `mpGame`, finite, no SPE).
* Perfect information as a special case: `ExtensiveGameForm.toSimultaneous`,
  `simStrategyEquiv`, `toSimProfile`, `outcomeFrom_toSimProfile`, `ExtensiveGame.toSimultaneous`,
  `claim_6_3_c_embedding` (same outcomes, same subgame perfect equilibria).
* Two-stage games (one player moves, then simultaneous moves): `twoStageH`, `twoStageTree`,
  `twoStageForm`, `twoStageProfile`. **Exercise 103.1** (`pieGame`): `exercise_103_1` (full
  characterisation of the SPE), `exercise_103_1_outcomes`. **Exercise 103.2**
  (`exr103_2Game`): `exercise_103_2`, `exercise_103_2_unique`. **Cheap talk** (§6.6.2):
  `cheapTalkGame`, `claim_6_6_n`, `claim_6_6_n_both`.

## §6.4

`claim_6_4_a` (a strategy is not a plan of action, Figure 104.1), `claim_6_4_c` (player 1
prefers `B` to every outcome after `A`); `fig104_1Game`.

## Departures

* Exercise 102.1 is false as printed; we prove it for expected-payoff preferences (see above).
  The book does not define `≿ᵢ|h` for lottery preferences; we compare the lotteries over `Z`
  reached from `h`.
* The outcome lottery is defined for finite horizon games (all of §6.3.1's uses).
* Subgame perfection is stated in the subgame-free form (terminal histories reached from `h`),
  equivalent to Definition 97.2 by `ExtensiveGame.isSubgamePerfect_iff_outcomeFrom`.
-/

namespace OR.PerfectInformation

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function

variable {N A : Type*}

/-! ### Expected values of lotteries -/

/-- The expected value `∑ₓ p(x) w(x)` of `w : α → ℝ` under the lottery `p` (a `tsum`; it is a
finite sum when `p` has finite support, `lotteryExpect_eq_sum`). -/
noncomputable def lotteryExpect {α : Type*} (p : PMF α) (w : α → ℝ) : ℝ :=
  ∑' x, (p x).toReal * w x

theorem lotteryExpect_pure {α : Type*} (x : α) (w : α → ℝ) :
    lotteryExpect (PMF.pure x) w = w x := by
  classical
  unfold lotteryExpect
  rw [tsum_eq_single x]
  · simp
  · intro b hb
    simp [PMF.pure_apply, hb]

theorem lotteryExpect_eq_sum {α : Type*} {p : PMF α} {S : Finset α}
    (hS : ∀ x ∈ p.support, x ∈ S) (w : α → ℝ) :
    lotteryExpect p w = ∑ x ∈ S, (p x).toReal * w x := by
  unfold lotteryExpect
  refine tsum_eq_sum fun x hx => ?_
  rw [(p.apply_eq_zero_iff x).mpr fun h => hx (hS x h)]
  simp

theorem lotteryExpect_congr {α : Type*} {p : PMF α} {w w' : α → ℝ}
    (h : ∀ x ∈ p.support, w x = w' x) : lotteryExpect p w = lotteryExpect p w' := by
  unfold lotteryExpect
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · rw [(p.apply_eq_zero_iff x).mpr hx]
    simp

/-- The expected value under a compound lottery `p.bind f` when `p` has finite support:
`E_{p.bind f} w = ∑ₓ p(x) E_{f x} w`. -/
theorem lotteryExpect_bind {α β : Type*} {p : PMF α} {f : α → PMF β} {S : Finset α}
    (hS : ∀ x ∈ p.support, x ∈ S) (w : β → ℝ)
    (hsum : ∀ x ∈ S, Summable fun y => ((f x) y).toReal * w y) :
    lotteryExpect (p.bind f) w = ∑ x ∈ S, (p x).toReal * lotteryExpect (f x) w := by
  unfold lotteryExpect
  have h1 : ∀ y, ((p.bind f) y).toReal = ∑ x ∈ S, (p x).toReal * ((f x) y).toReal := by
    intro y
    rw [PMF.bind_apply, tsum_eq_sum (s := S) fun x hx => by
      rw [(p.apply_eq_zero_iff x).mpr fun h => hx (hS x h), zero_mul]]
    rw [ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top (p.apply_ne_top x)
      ((f x).apply_ne_top y)]
    simp only [ENNReal.toReal_mul]
  simp_rw [h1, Finset.sum_mul]
  rw [Summable.tsum_finsetSum fun x hx => ?_]
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [mul_assoc]
    rw [tsum_mul_left]
  · simp_rw [mul_assoc]
    exact (hsum x hx).mul_left _

/-- The expected value under the image lottery `p.map g` when `p` has finite support. -/
theorem lotteryExpect_map {α β : Type*} {p : PMF α} {S : Finset α}
    (hS : ∀ x ∈ p.support, x ∈ S) (g : α → β) (w : β → ℝ) :
    lotteryExpect (p.map g) w = lotteryExpect p (w ∘ g) := by
  classical
  rw [← PMF.bind_pure_comp, lotteryExpect_bind hS w fun x _ => ?_, lotteryExpect_eq_sum hS]
  · simp [lotteryExpect_pure]
  · refine summable_of_ne_finset_zero (s := {g x}) fun y hy => ?_
    have : y ≠ g x := by simpa using hy
    simp [PMF.pure_apply, this]

/-- Two compound lotteries agree if their continuations agree on the support. -/
theorem lottery_bind_congr {α β : Type*} (p : PMF α) {f g : α → PMF β}
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  ext y
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · rw [(p.apply_eq_zero_iff x).mpr hx, zero_mul, zero_mul]

/-- Two image lotteries agree if the maps agree on the support. -/
theorem lottery_map_congr {α β : Type*} (p : PMF α) {f g : α → β}
    (h : ∀ x ∈ p.support, f x = g x) : p.map f = p.map g := by
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  exact lottery_bind_congr p fun x hx => by simp [h x hx]

/-! ### §6.3.1: extensive games with perfect information and chance moves -/

/-- **Claim** (O&R, §6.3.1, pp. 101-102). An *extensive game form with perfect information and
chance moves* `⟨N, H, P, f_c⟩`: the histories of an `ExtensiveGameForm` whose player function
takes values in `Option N` (`none` is chance, the book's `c`), and for every nonterminal
history `h` with `P(h) = c` a probability measure `f_c(·|h)` on `A(h)` (a `PMF A` whose support
lies in `A(h)`). Nothing is finite: the action type is arbitrary and infinite histories are
allowed. -/
structure ChanceGameForm (N A : Type*) where
  /-- The histories and the player function `P : H \ Z → N ∪ {c}` (`none` = chance). -/
  form : ExtensiveGameForm (Option N) A
  /-- `f_c(·|h)` at the chance histories. -/
  chance : (h : List A) → form.IsNonterminal h ∧ form.player h = none → PMF A
  /-- `f_c(·|h)` is a probability measure on `A(h)`. -/
  chance_mem : ∀ h hc a, chance h hc a ≠ 0 → h ++ [a] ∈ form.H

namespace ChanceGameForm

variable (F : ChanceGameForm N A)

/-- `h` is a history after which chance moves (`P(h) = c`). -/
def IsChanceHistory (h : List A) : Prop := F.form.IsNonterminal h ∧ F.form.player h = none

/-- A strategy of player `i` (O&R, p. 102: "defined as before"): an action in `A(h)` at each
nonterminal history with `P(h) = i`. -/
abbrev Strategy (i : N) : Type _ := F.form.Strategy (some i)

/-- The profile of the underlying game form that completes `s` at the chance histories by an
arbitrary action of `A(h)` (it never matters: chance draws from `f_c` there). -/
noncomputable def fillChance (s : Profile F.Strategy) : Profile F.form.Strategy
  | none => fun g => ⟨g.2.1.2.choose, g.2.1.2.choose_spec⟩
  | some i => s i

theorem act_fillChance (s : Profile F.Strategy) {h : List A} (hh : F.form.IsNonterminal h)
    {i : N} (hp : F.form.player h = some i) :
    F.form.act (F.fillChance s) h hh = (s i ⟨h, hh, hp⟩).1 := by
  have key : ∀ (j : Option N) (hj : F.form.player h = j), j = some i →
      (F.fillChance s j ⟨h, hh, hj⟩).1 = (s i ⟨h, hh, hp⟩).1 := by
    rintro _ hj rfl
    rfl
  exact key _ rfl hp

open Classical in
/-- One step of play under `s` as a lottery over histories: at a chance history `h` the next
history is `(h, a)` with probability `f_c(a|h)`; at a player's history it is `(h, sᵢ(h))`;
any other list stays put. -/
noncomputable def stepLottery (s : Profile F.Strategy) (h : List A) : PMF (List A) :=
  if hc : F.IsChanceHistory h then (F.chance h hc).map (fun a => h ++ [a])
  else PMF.pure (F.form.step (F.fillChance s) h)

/-- The lottery over the history reached after `n` steps of play under `s` from `h` (the draws
of chance at different histories are independent: each step is drawn afresh). -/
noncomputable def playLottery (s : Profile F.Strategy) : ℕ → List A → PMF (List A)
  | 0, h => PMF.pure h
  | n + 1, h => (F.stepLottery s h).bind (playLottery s n)

theorem stepLottery_of_chance (s : Profile F.Strategy) {h : List A} (hc : F.IsChanceHistory h) :
    F.stepLottery s h = (F.chance h hc).map (fun a => h ++ [a]) := by
  simp [stepLottery, hc]

theorem stepLottery_of_not_chance (s : Profile F.Strategy) {h : List A}
    (hc : ¬F.IsChanceHistory h) :
    F.stepLottery s h = PMF.pure (F.form.step (F.fillChance s) h) := by
  simp [stepLottery, hc]

theorem playLottery_zero (s : Profile F.Strategy) (h : List A) :
    F.playLottery s 0 h = PMF.pure h := rfl

theorem playLottery_succ (s : Profile F.Strategy) (n : ℕ) (h : List A) :
    F.playLottery s (n + 1) h = (F.stepLottery s h).bind (F.playLottery s n) := rfl

/-- Play stays at a history that is not nonterminal. -/
theorem stepLottery_of_not_isNonterminal (s : Profile F.Strategy) {h : List A}
    (hh : ¬F.form.IsNonterminal h) : F.stepLottery s h = PMF.pure h := by
  rw [F.stepLottery_of_not_chance s fun hc => hh hc.1,
    F.form.step_of_not_isNonterminal _ hh]

theorem playLottery_of_not_isNonterminal (s : Profile F.Strategy) {h : List A}
    (hh : ¬F.form.IsNonterminal h) (n : ℕ) : F.playLottery s n h = PMF.pure h := by
  induction n with
  | zero => rfl
  | succ n ih => rw [playLottery_succ, F.stepLottery_of_not_isNonterminal s hh, PMF.pure_bind, ih]

/-- The last step of play: `n + 1` steps are `n` steps followed by one more. -/
theorem playLottery_succ' (s : Profile F.Strategy) (n : ℕ) (h : List A) :
    F.playLottery s (n + 1) h = (F.playLottery s n h).bind (F.stepLottery s) := by
  induction n generalizing h with
  | zero => simp [playLottery, PMF.bind_pure]
  | succ n ih =>
    rw [playLottery_succ, playLottery_succ, PMF.bind_bind]
    exact congrArg _ (funext fun g => ih g)

/-- The histories that can follow `h` in one step. -/
theorem mem_support_stepLottery (s : Profile F.Strategy) {h l : List A} (hh : h ∈ F.form.H)
    (hl : l ∈ (F.stepLottery s h).support) :
    l ∈ F.form.H ∧ h <+: l ∧ (F.form.IsNonterminal h → l.length = h.length + 1) ∧
      (¬F.form.IsNonterminal h → l = h) := by
  by_cases hc : F.IsChanceHistory h
  · rw [F.stepLottery_of_chance s hc, PMF.mem_support_map_iff] at hl
    obtain ⟨a, ha, rfl⟩ := hl
    exact ⟨F.chance_mem h hc a ha, List.prefix_append _ _, fun _ => by simp,
      fun hn => absurd hc.1 hn⟩
  · rw [F.stepLottery_of_not_chance s hc, PMF.mem_support_pure_iff] at hl
    subst hl
    refine ⟨F.form.step_mem _ hh, F.form.prefix_step _ _, fun hn => ?_, fun hn => ?_⟩
    · rw [F.form.step_of_isNonterminal _ hn]
      simp
    · rw [F.form.step_of_not_isNonterminal _ hn]

/-- The histories reached after `n` steps from a history `h`: histories extending `h`, which
are terminal or have at least `n` more actions. -/
theorem mem_support_playLottery (s : Profile F.Strategy) (n : ℕ) {h l : List A}
    (hh : h ∈ F.form.H) (hl : l ∈ (F.playLottery s n h).support) :
    l ∈ F.form.H ∧ h <+: l ∧ (¬F.form.IsNonterminal l ∨ h.length + n ≤ l.length) := by
  induction n generalizing h with
  | zero =>
    rw [playLottery_zero, PMF.mem_support_pure_iff] at hl
    subst hl
    exact ⟨hh, List.prefix_refl _, Or.inr le_rfl⟩
  | succ n ih =>
    by_cases hn : F.form.IsNonterminal h
    · rw [playLottery_succ, PMF.mem_support_bind_iff] at hl
      obtain ⟨g, hg, hlg⟩ := hl
      obtain ⟨gH, hpre, hlen, -⟩ := F.mem_support_stepLottery s hh hg
      obtain ⟨lH, hpre', hl'⟩ := ih gH hlg
      refine ⟨lH, hpre.trans hpre', hl'.imp id fun e => ?_⟩
      rw [hlen hn] at e
      omega
    · rw [F.playLottery_of_not_isNonterminal s hn, PMF.mem_support_pure_iff] at hl
      subst hl
      exact ⟨hh, List.prefix_refl _, Or.inl hn⟩

/-- Plays under two profiles that prescribe the same actions at every player's history
extending `g` have the same lotteries from `g`. -/
theorem playLottery_congr {s t : Profile F.Strategy} {g : List A}
    (hst : ∀ q (hq : F.form.IsNonterminal q), F.form.player q ≠ none → g <+: q →
      F.form.act (F.fillChance s) q hq = F.form.act (F.fillChance t) q hq) (n : ℕ) :
    F.playLottery s n g = F.playLottery t n g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    have hstep : F.stepLottery s g = F.stepLottery t g := by
      by_cases hc : F.IsChanceHistory g
      · rw [F.stepLottery_of_chance s hc, F.stepLottery_of_chance t hc]
      · rw [F.stepLottery_of_not_chance s hc, F.stepLottery_of_not_chance t hc]
        by_cases hn : F.form.IsNonterminal g
        · rw [F.form.step_of_isNonterminal _ hn, F.form.step_of_isNonterminal _ hn,
            hst g hn (fun hp => hc ⟨hn, hp⟩) (List.prefix_refl _)]
        · rw [F.form.step_of_not_isNonterminal _ hn, F.form.step_of_not_isNonterminal _ hn]
    rw [playLottery_succ, playLottery_succ, hstep]
    refine lottery_bind_congr _ fun g' hg' => ih fun q hq hp hpre => hst q hq hp ?_
    have : g <+: g' := by
      by_cases hc : F.IsChanceHistory g
      · rw [F.stepLottery_of_chance t hc, PMF.mem_support_map_iff] at hg'
        obtain ⟨a, -, rfl⟩ := hg'
        exact List.prefix_append _ _
      · rw [F.stepLottery_of_not_chance t hc, PMF.mem_support_pure_iff] at hg'
        rw [hg']
        exact F.form.prefix_step _ _
    exact this.trans hpre

open Classical in
/-- A bound on the lengths of the histories when the game has a finite horizon (`0` otherwise):
after this many steps every play has stopped. -/
noncomputable def horizonBound : ℕ :=
  if hF : F.form.HasFiniteHorizon then hF.choose else 0

theorem length_le_horizonBound (hF : F.form.HasFiniteHorizon) {h : List A}
    (hh : h ∈ F.form.H) : h.length ≤ F.horizonBound := by
  simp only [horizonBound, hF, ↓reduceDIte]
  exact hF.choose_spec h hh

/-- In a finite horizon game, after `horizonBound` steps play has reached a (finite) terminal
history with probability one. -/
theorem isFiniteTerminal_of_mem_support (hF : F.form.HasFiniteHorizon) (s : Profile F.Strategy)
    {n : ℕ} {h l : List A} (hh : h ∈ F.form.H) (hn : F.horizonBound ≤ h.length + n)
    (hl : l ∈ (F.playLottery s n h).support) : F.form.IsFiniteTerminal l := by
  obtain ⟨lH, -, hl'⟩ := F.mem_support_playLottery s n hh hl
  refine ⟨lH, fun a ha => ?_⟩
  have h1 := F.length_le_horizonBound hF ha
  simp only [List.length_append, List.length_singleton] at h1
  rcases hl' with hnt | hlen
  · exact hnt ⟨lH, a, ha⟩
  · omega

/-- Once play has stopped with probability one, further steps change nothing. -/
theorem playLottery_eq_of_le (hF : F.form.HasFiniteHorizon) (s : Profile F.Strategy)
    {n m : ℕ} {h : List A} (hh : h ∈ F.form.H) (hn : F.horizonBound ≤ h.length + n)
    (hm : n ≤ m) : F.playLottery s m h = F.playLottery s n h := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    rw [F.playLottery_succ', ih]
    refine (lottery_bind_congr _ fun l hl => ?_).trans (PMF.bind_pure _)
    exact F.stepLottery_of_not_isNonterminal s fun hnt =>
      (F.isFiniteTerminal_of_mem_support hF s hh hn hl).2 _ hnt.2.choose_spec

/-- The lottery over the terminal history reached from `h` under `s`, as a lottery over
histories: the play after `horizonBound` steps (meaningful in finite horizon games). -/
noncomputable def histLottery (s : Profile F.Strategy) (h : List A) : PMF (List A) :=
  F.playLottery s F.horizonBound h

theorem histLottery_eq_playLottery (hF : F.form.HasFiniteHorizon) (s : Profile F.Strategy)
    {n : ℕ} {h : List A} (hh : h ∈ F.form.H) (hn : F.horizonBound ≤ h.length + n) :
    F.histLottery s h = F.playLottery s n h := by
  unfold histLottery
  rw [← F.playLottery_eq_of_le hF s hh hn (le_max_left n F.horizonBound),
    F.playLottery_eq_of_le hF s hh (Nat.le_add_left _ _) (le_max_right n F.horizonBound)]

theorem histLottery_of_not_isNonterminal (s : Profile F.Strategy) {h : List A}
    (hh : ¬F.form.IsNonterminal h) : F.histLottery s h = PMF.pure h :=
  F.playLottery_of_not_isNonterminal s hh _

theorem isFiniteTerminal_of_mem_support_histLottery (hF : F.form.HasFiniteHorizon)
    (s : Profile F.Strategy) {h l : List A} (hh : h ∈ F.form.H)
    (hl : l ∈ (F.histLottery s h).support) : F.form.IsFiniteTerminal l :=
  F.isFiniteTerminal_of_mem_support hF s hh (Nat.le_add_left _ _) hl

theorem mem_support_histLottery (s : Profile F.Strategy) {h l : List A} (hh : h ∈ F.form.H)
    (hl : l ∈ (F.histLottery s h).support) : l ∈ F.form.H ∧ h <+: l :=
  (F.mem_support_playLottery s _ hh hl).imp_right fun h => h.1

theorem horizonBound_pos (hF : F.form.HasFiniteHorizon) {h : List A}
    (hh : F.form.IsNonterminal h) : h.length + 1 ≤ F.horizonBound := by
  have := F.length_le_horizonBound hF hh.2.choose_spec
  simpa using this

/-- At a player's history the play continues from `(h, sᵢ(h))`. -/
theorem histLottery_player (hF : F.form.HasFiniteHorizon) (s : Profile F.Strategy)
    {h : List A} (hh : F.form.IsNonterminal h) (hp : F.form.player h ≠ none) :
    F.histLottery s h = F.histLottery s (h ++ [F.form.act (F.fillChance s) h hh]) := by
  obtain ⟨k, hk⟩ : ∃ k, F.horizonBound = k + 1 :=
    Nat.exists_eq_add_of_le' (by have := F.horizonBound_pos hF hh; omega)
  have hmem := F.form.act_mem (F.fillChance s) h hh
  rw [F.histLottery_eq_playLottery hF s hmem (n := k) (by simp; omega)]
  unfold histLottery
  rw [hk, playLottery_succ, F.stepLottery_of_not_chance s fun hc => hp hc.2,
    F.form.step_of_isNonterminal _ hh, PMF.pure_bind]

/-- At a chance history the play continues from `(h, a)` with probability `f_c(a|h)`. -/
theorem histLottery_chance (hF : F.form.HasFiniteHorizon) (s : Profile F.Strategy)
    {h : List A} (hc : F.IsChanceHistory h) :
    F.histLottery s h = (F.chance h hc).bind fun a => F.histLottery s (h ++ [a]) := by
  obtain ⟨k, hk⟩ : ∃ k, F.horizonBound = k + 1 :=
    Nat.exists_eq_add_of_le' (by have := F.horizonBound_pos hF hc.1; omega)
  unfold histLottery
  rw [hk, playLottery_succ, F.stepLottery_of_chance s hc, PMF.bind_map]
  refine lottery_bind_congr _ fun a ha => ?_
  have hmem := F.chance_mem h hc a ha
  rw [← hk]
  exact (F.histLottery_eq_playLottery hF s hmem (n := k) (by simp; omega)).symm

open Classical in
/-- The terminal history `l` (or the default `z` if `l` is not a finite terminal history). -/
noncomputable def terminalOf (z : F.form.Terminal) (l : List A) : F.form.Terminal :=
  if hl : F.form.IsFiniteTerminal l then ⟨Sum.inl l, hl⟩ else z

theorem terminalOf_of_isFiniteTerminal (z : F.form.Terminal) {l : List A}
    (hl : F.form.IsFiniteTerminal l) : F.terminalOf z l = ⟨Sum.inl l, hl⟩ := by
  simp [terminalOf, hl]

/-- **Claim** (O&R, §6.3.1, p. 102). The *outcome* of a strategy profile is a probability
distribution over terminal histories: `outcomeLottery s h hh` is the lottery over the terminal
histories reached from `h` (the outcome `O(s)` is the one from `∅`, `outcomeLottery s [] _`).
It is defined through the play after `horizonBound` steps, so it is the outcome lottery in
every finite horizon game (`isFiniteTerminal_of_mem_support_histLottery`); the default
terminal history used off the support never matters (`outcomeLottery_eq_map`). -/
noncomputable def outcomeLottery (s : Profile F.Strategy) (h : List A) (hh : h ∈ F.form.H) :
    PMF F.form.Terminal :=
  (F.histLottery s h).map (F.terminalOf (F.form.outcomeFrom (F.fillChance s) h hh))

theorem outcomeLottery_eq_map (hF : F.form.HasFiniteHorizon) (s : Profile F.Strategy)
    {h : List A} (hh : h ∈ F.form.H) (z : F.form.Terminal) :
    F.outcomeLottery s h hh = (F.histLottery s h).map (F.terminalOf z) := by
  refine lottery_map_congr _ fun l hl => ?_
  have ht := F.isFiniteTerminal_of_mem_support_histLottery hF s hh hl
  rw [F.terminalOf_of_isFiniteTerminal _ ht, F.terminalOf_of_isFiniteTerminal _ ht]

/-- At a finite terminal history the outcome is that history for sure. -/
theorem outcomeLottery_of_isFiniteTerminal (s : Profile F.Strategy) {h : List A}
    (ht : F.form.IsFiniteTerminal h) :
    F.outcomeLottery s h ht.1 = PMF.pure ⟨Sum.inl h, ht⟩ := by
  unfold outcomeLottery
  rw [F.histLottery_of_not_isNonterminal s fun hn => ht.2 _ hn.2.choose_spec, PMF.pure_map,
    F.terminalOf_of_isFiniteTerminal _ ht]

/-- At a player's history the outcome is the one from `(h, sᵢ(h))`. -/
theorem outcomeLottery_player (hF : F.form.HasFiniteHorizon) (s : Profile F.Strategy)
    {h : List A} (hh : F.form.IsNonterminal h) (hp : F.form.player h ≠ none) :
    F.outcomeLottery s h hh.1 =
      F.outcomeLottery s (h ++ [F.form.act (F.fillChance s) h hh])
        (F.form.act_mem (F.fillChance s) h hh) := by
  obtain ⟨z⟩ : Nonempty F.form.Terminal := ⟨F.form.outcomeFrom (F.fillChance s) h hh.1⟩
  rw [F.outcomeLottery_eq_map hF s _ z, F.outcomeLottery_eq_map hF s _ z,
    F.histLottery_player hF s hh hp]

/-- The outcome lottery from `h` depends only on the lottery over histories from `h`. -/
theorem outcomeLottery_congr (hF : F.form.HasFiniteHorizon) {s t : Profile F.Strategy}
    {h : List A} (hh : h ∈ F.form.H) (hst : F.histLottery s h = F.histLottery t h) :
    F.outcomeLottery s h hh = F.outcomeLottery t h hh := by
  obtain ⟨z⟩ : Nonempty F.form.Terminal := ⟨F.form.outcomeFrom (F.fillChance s) h hh⟩
  rw [F.outcomeLottery_eq_map hF s _ z, F.outcomeLottery_eq_map hF t _ z, hst]

/-- **Claim** (O&R, §6.3.1, pp. 101-102). In a finite horizon game with chance moves the
outcome of a profile `s` from a history `h` is a lottery over terminal histories extending `h`,
determined recursively: at a player's history it is the outcome from `(h, sᵢ(h))`, at a chance
history it is the compound lottery that continues from `(h, a)` with probability `f_c(a|h)`
(the draws at different histories are independent), and at a terminal history it is that
history for sure. -/
theorem claim_6_3_b (hF : F.form.HasFiniteHorizon) (s : Profile F.Strategy) :
    (∀ h l, h ∈ F.form.H → l ∈ (F.histLottery s h).support →
      F.form.IsFiniteTerminal l ∧ h <+: l) ∧
    (∀ h (hh : F.form.IsNonterminal h), F.form.player h ≠ none →
      F.histLottery s h = F.histLottery s (h ++ [F.form.act (F.fillChance s) h hh])) ∧
    (∀ h (hc : F.IsChanceHistory h),
      F.histLottery s h = (F.chance h hc).bind fun a => F.histLottery s (h ++ [a])) ∧
    (∀ h (ht : F.form.IsFiniteTerminal h),
      F.outcomeLottery s h ht.1 = PMF.pure ⟨Sum.inl h, ht⟩) :=
  ⟨fun _ _ hh hl => ⟨F.isFiniteTerminal_of_mem_support_histLottery hF s hh hl,
      (F.mem_support_histLottery s hh hl).2⟩,
    fun _ hh hp => F.histLottery_player hF s hh hp, fun _ hc => F.histLottery_chance hF s hc,
    fun _ ht => F.outcomeLottery_of_isFiniteTerminal s ht⟩

theorem outcomeLottery_eq_of_eq (s : Profile F.Strategy) {h h' : List A} (e : h = h')
    (hh : h ∈ F.form.H) (hh' : h' ∈ F.form.H) :
    F.outcomeLottery s h hh = F.outcomeLottery s h' hh' := by
  subst e
  rfl

/-- If two profiles prescribe the same action at every player's history extending `g`, their
lotteries from `g` agree. -/
theorem histLottery_congr {s t : Profile F.Strategy} {g : List A}
    (hst : ∀ q (hq : F.form.IsNonterminal q), F.form.player q ≠ none → g <+: q →
      F.form.act (F.fillChance s) q hq = F.form.act (F.fillChance t) q hq) :
    F.histLottery s g = F.histLottery t g :=
  F.playLottery_congr hst _

/-- The action at a player's history depends only on the strategy of that player. -/
theorem act_fillChance_congr {s t : Profile F.Strategy} {q : List A}
    (hq : F.form.IsNonterminal q) (hp : F.form.player q ≠ none)
    (h : ∀ j (hj : F.form.player q = some j), (s j ⟨q, hq, hj⟩).1 = (t j ⟨q, hq, hj⟩).1) :
    F.form.act (F.fillChance s) q hq = F.form.act (F.fillChance t) q hq := by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hp
  rw [F.act_fillChance s hq hj, F.act_fillChance t hq hj, h j hj]

/-! #### Finite games: expected payoffs computed recursively -/

open Classical in
/-- A payoff function on terminal histories read on lists (`0` off the finite terminal
histories). -/
noncomputable def liftPayoff (u : F.form.Terminal → ℝ) (l : List A) : ℝ :=
  if hl : F.form.IsFiniteTerminal l then u ⟨Sum.inl l, hl⟩ else 0

/-- The expected value of `w` over the terminal history reached from `h` under `s`. -/
noncomputable def expectFrom (s : Profile F.Strategy) (w : List A → ℝ) (h : List A) : ℝ :=
  lotteryExpect (F.histLottery s h) w

theorem mem_support_histLottery_or (s : Profile F.Strategy) {g l : List A}
    (hl : l ∈ (F.histLottery s g).support) : l ∈ F.form.H ∨ l = g := by
  by_cases hg : g ∈ F.form.H
  · exact Or.inl (F.mem_support_histLottery s hg hl).1
  · rw [F.histLottery_of_not_isNonterminal s fun hn => hg hn.1,
      PMF.mem_support_pure_iff] at hl
    exact Or.inr hl

theorem summable_histLottery (hfin : F.form.H.Finite) (s : Profile F.Strategy) (g : List A)
    (w : List A → ℝ) : Summable fun l => ((F.histLottery s g) l).toReal * w l := by
  classical
  refine summable_of_ne_finset_zero (s := insert g hfin.toFinset) fun l hl => ?_
  rw [((F.histLottery s g).apply_eq_zero_iff l).mpr fun h => hl ?_]
  · simp
  · rcases F.mem_support_histLottery_or s h with h' | h'
    · exact Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr h')
    · exact h' ▸ Finset.mem_insert_self _ _

theorem expectFrom_of_not_isNonterminal (s : Profile F.Strategy) (w : List A → ℝ)
    {h : List A} (hh : ¬F.form.IsNonterminal h) : F.expectFrom s w h = w h := by
  rw [expectFrom, F.histLottery_of_not_isNonterminal s hh, lotteryExpect_pure]

theorem expectFrom_player (hF : F.form.HasFiniteHorizon) (s : Profile F.Strategy)
    (w : List A → ℝ) {h : List A} (hh : F.form.IsNonterminal h) (hp : F.form.player h ≠ none) :
    F.expectFrom s w h = F.expectFrom s w (h ++ [F.form.act (F.fillChance s) h hh]) := by
  rw [expectFrom, F.histLottery_player hF s hh hp]
  rfl

theorem expectFrom_chance (hfin : F.form.H.Finite) (s : Profile F.Strategy) (w : List A → ℝ)
    {h : List A} (hc : F.IsChanceHistory h) {S : Finset A}
    (hS : ∀ a, F.chance h hc a ≠ 0 → a ∈ S) :
    F.expectFrom s w h = ∑ a ∈ S, (F.chance h hc a).toReal * F.expectFrom s w (h ++ [a]) := by
  have hF := F.form.hasFiniteHorizon_of_isFinite (F.form.isFinite_iff.mpr hfin)
  rw [expectFrom, F.histLottery_chance hF s hc]
  exact lotteryExpect_bind (fun a ha => hS a ha) w fun a _ => F.summable_histLottery hfin s _ w

/-- In a finite game the expected payoff of the outcome lottery from `h` is computed by the
recursion `expectFrom`. -/
theorem lotteryExpect_outcomeLottery (hfin : F.form.H.Finite) (s : Profile F.Strategy)
    {h : List A} (hh : h ∈ F.form.H) (u : F.form.Terminal → ℝ) :
    lotteryExpect (F.outcomeLottery s h hh) u = F.expectFrom s (F.liftPayoff u) h := by
  have hF := F.form.hasFiniteHorizon_of_isFinite (F.form.isFinite_iff.mpr hfin)
  unfold outcomeLottery
  rw [lotteryExpect_map (S := hfin.toFinset)
    (fun l hl => hfin.mem_toFinset.mpr (F.mem_support_histLottery s hh hl).1), expectFrom]
  refine lotteryExpect_congr fun l hl => ?_
  have ht := F.isFiniteTerminal_of_mem_support_histLottery hF s hh hl
  simp only [comp_apply, F.terminalOf_of_isFiniteTerminal _ ht, liftPayoff, ht, ↓reduceDIte]

/-- In a finite game the probability that the outcome from `h` is the finite terminal history
`k` is the expected value of the indicator of `k`. -/
theorem toReal_outcomeLottery_apply [DecidableEq A] (hfin : F.form.H.Finite)
    (s : Profile F.Strategy)
    {h : List A} (hh : h ∈ F.form.H) {k : List A} (hk : F.form.IsFiniteTerminal k) :
    (F.outcomeLottery s h hh ⟨Sum.inl k, hk⟩).toReal =
      F.expectFrom s (fun l => if l = k then 1 else 0) h := by
  classical
  have e1 : (F.outcomeLottery s h hh ⟨Sum.inl k, hk⟩).toReal =
      lotteryExpect (F.outcomeLottery s h hh) fun z => if z = ⟨Sum.inl k, hk⟩ then 1 else 0 := by
    unfold lotteryExpect
    rw [tsum_eq_single ⟨Sum.inl k, hk⟩ fun z hz => by simp [hz]]
    simp
  rw [e1, F.lotteryExpect_outcomeLottery hfin]
  congr 1
  funext l
  unfold liftPayoff
  by_cases hl : F.form.IsFiniteTerminal l
  · by_cases e : l = k
    · subst e
      simp [hl]
    · have hz : (⟨Sum.inl l, hl⟩ : F.form.Terminal) ≠ ⟨Sum.inl k, hk⟩ := fun hz =>
        e (by simpa using congrArg Subtype.val hz)
      simp [hl, e, hz]
  · have hne : l ≠ k := fun e => hl (e ▸ hk)
    simp [hl, hne]

/-- The payoff function of the mover `j ∈ N ∪ {c}` read on lists (`0` for chance). -/
noncomputable def moverLift (u : N → F.form.Terminal → ℝ) : Option N → List A → ℝ
  | none => fun _ => 0
  | some i => F.liftPayoff (u i)

/-- The profile of the players in a profile of the underlying game form. -/
def toChanceProfile (P : Profile F.form.Strategy) : Profile F.Strategy := fun i => P (some i)

theorem act_fillChance_choiceProfile {d : List A → A}
    (hd : ∀ g, F.form.IsNonterminal g → g ++ [d g] ∈ F.form.H) (c : List A → A) {q : List A}
    (hq : F.form.IsNonterminal q) (hp : F.form.player q ≠ none) :
    F.form.act (F.fillChance (F.toChanceProfile (F.form.choiceProfile hd c))) q hq =
      F.form.admissible d c q := by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hp
  rw [F.act_fillChance _ hq hj]
  rfl

open Classical in
/-- The backward induction choice at `h` given the profile `s` on the longer histories: an
action maximising the mover's expected payoff from `(h, a)`, if there is one; `d h` otherwise. -/
noncomputable def cbiBest (u : N → F.form.Terminal → ℝ) (d : List A → A) (s : Profile F.Strategy)
    (h : List A) : A :=
  if hex : ∃ a, h ++ [a] ∈ F.form.H ∧ ∀ b, h ++ [b] ∈ F.form.H →
      F.expectFrom s (F.moverLift u (F.form.player h)) (h ++ [b]) ≤
        F.expectFrom s (F.moverLift u (F.form.player h)) (h ++ [a])
  then hex.choose else d h

open Classical in
/-- One step of the backward induction recursion with chance moves. -/
noncomputable def cbiStep (u : N → F.form.Terminal → ℝ) {d : List A → A}
    (hd : ∀ g, F.form.IsNonterminal g → g ++ [d g] ∈ F.form.H) (h : List A)
    (rec : (h' : List A) → F.form.LongerHistory h' h → A) : A :=
  F.cbiBest u d (F.toChanceProfile (F.form.choiceProfile hd fun g =>
    if hg : F.form.LongerHistory g h then rec g hg else d g)) h

/-- The backward induction choice function with chance moves (well-founded recursion on the
remaining length). -/
noncomputable def cbiChoice (u : N → F.form.Terminal → ℝ) (hwf : WellFounded F.form.LongerHistory)
    {d : List A → A} (hd : ∀ g, F.form.IsNonterminal g → g ++ [d g] ∈ F.form.H) : List A → A :=
  hwf.fix (F.cbiStep u hd)

/-- The backward induction profile with chance moves. -/
noncomputable def cbiProfile (u : N → F.form.Terminal → ℝ) (hwf : WellFounded F.form.LongerHistory)
    {d : List A → A} (hd : ∀ g, F.form.IsNonterminal g → g ++ [d g] ∈ F.form.H) :
    Profile F.Strategy :=
  F.toChanceProfile (F.form.choiceProfile hd (F.cbiChoice u hwf hd))

/-- **Backward induction with chance moves.** In a finite game the backward induction profile
leaves no player a profitable change of his action at any one of his histories (in expected
payoff). -/
theorem cbiProfile_oneShot (hfin : F.form.H.Finite) (u : N → F.form.Terminal → ℝ)
    (hwf : WellFounded F.form.LongerHistory) {d : List A → A}
    (hd : ∀ g, F.form.IsNonterminal g → g ++ [d g] ∈ F.form.H) {h : List A}
    (hh : F.form.IsNonterminal h) {i : N} (hp : F.form.player h = some i) {a : A}
    (ha : h ++ [a] ∈ F.form.H) :
    F.expectFrom (F.cbiProfile u hwf hd) (F.liftPayoff (u i)) (h ++ [a]) ≤
      F.expectFrom (F.cbiProfile u hwf hd) (F.liftPayoff (u i)) h := by
  classical
  have hF := F.form.hasFiniteHorizon_of_isFinite (F.form.isFinite_iff.mpr hfin)
  have hpn : F.form.player h ≠ none := by rw [hp]; exact Option.some_ne_none i
  set c := F.cbiChoice u hwf hd with hc
  set s := F.cbiProfile u hwf hd with hs
  set c' : List A → A := fun g => if hg : F.form.LongerHistory g h then c g else d g with hc'
  set s' := F.toChanceProfile (F.form.choiceProfile hd c') with hs'
  set w := F.liftPayoff (u i) with hw
  have hmw : F.moverLift u (F.form.player h) = w := by rw [hp]; rfl
  have hfix : c h = F.cbiBest u d s' h := by
    rw [hc, cbiChoice, WellFounded.fix_eq]
    rfl
  have hsame : ∀ b, h ++ [b] ∈ F.form.H →
      F.expectFrom s' w (h ++ [b]) = F.expectFrom s w (h ++ [b]) := by
    intro b _
    unfold expectFrom
    rw [F.histLottery_congr fun q hq hpq hpre => ?_]
    rw [F.act_fillChance_choiceProfile hd c' hq hpq, hs, cbiProfile,
      F.act_fillChance_choiceProfile hd _ hq hpq]
    have hlong : F.form.LongerHistory q h := by
      refine ⟨hq.1, ?_⟩
      have := hpre.length_le
      simp only [List.length_append, List.length_singleton] at this
      omega
    simp only [ExtensiveGameForm.admissible, hc', hlong, ↓reduceDIte]
    rfl
  obtain ⟨a₀, ha₀, hbest⟩ := Set.exists_max_image (F.form.actionSet h)
    (fun b => F.expectFrom s' w (h ++ [b])) (F.form.actionSet_finite hfin h) ⟨a, ha⟩
  have hex : ∃ a, h ++ [a] ∈ F.form.H ∧ ∀ b, h ++ [b] ∈ F.form.H →
      F.expectFrom s' (F.moverLift u (F.form.player h)) (h ++ [b]) ≤
        F.expectFrom s' (F.moverLift u (F.form.player h)) (h ++ [a]) := by
    rw [hmw]
    exact ⟨a₀, ha₀, fun b hb => hbest b hb⟩
  have hch : c h = hex.choose := by
    rw [hfix]
    simp only [cbiBest, hex, ↓reduceDIte]
  obtain ⟨hmem, hmax₀⟩ := hex.choose_spec
  have hmax : ∀ b, h ++ [b] ∈ F.form.H →
      F.expectFrom s' w (h ++ [b]) ≤ F.expectFrom s' w (h ++ [hex.choose]) := by
    rw [← hmw]
    exact hmax₀
  have hact : F.form.act (F.fillChance s) h hh = c h := by
    rw [hs, cbiProfile, F.act_fillChance_choiceProfile hd _ hh hpn]
    have hm : h ++ [c h] ∈ F.form.H := by rw [hch]; exact hmem
    change F.form.admissible d c h = c h
    simp only [ExtensiveGameForm.admissible, hm, ↓reduceIte]
  rw [F.expectFrom_player hF s w hh hpn, hact, hch, ← hsame _ hmem, ← hsame a ha]
  exact hmax a ha

end ChanceGameForm

/-- **Claim** (O&R, §6.3.1, pp. 101-102). An *extensive game with perfect information and
chance moves* `⟨N, H, P, f_c, (≿ᵢ)⟩`: a game form with chance moves and, for each player `i`,
a preference relation `≿ᵢ` on LOTTERIES over the set `Z` of terminal histories. -/
structure ChanceGame (N A : Type*) where
  /-- The game form `⟨N, H, P, f_c⟩`. -/
  form : ChanceGameForm N A
  /-- Player `i`'s preference over lotteries on terminal histories. -/
  pref : N → PMF form.form.Terminal → PMF form.form.Terminal → Prop
  /-- Each `≿ᵢ` is a preference relation. -/
  isPreference : ∀ i, IsPreference (pref i)

namespace ChanceGame

variable (G : ChanceGame N A)

/-- **Claim** (O&R, §6.3.1, p. 102): subgame perfect equilibrium of a game with chance moves,
"the same as before (Definition 97.2)": at every nonterminal history `h` with `P(h) = i`,
player `i` prefers the outcome lottery from `h` under `s*` to the one under any profile that
differs from `s*` only in his strategy. (The book does not define `≿ᵢ|h` on lotteries over
the terminal histories of `Γ(h)`; we use the push-forward along `z' ↦ (h, z')`, i.e. we compare
the lotteries over `Z` reached from `h`, as in `isSubgamePerfect_iff_outcomeFrom`.) -/
def IsSubgamePerfect (s : Profile G.form.Strategy) : Prop :=
  ∀ (h : List A) (hh : G.form.form.IsNonterminal h) (i : N), G.form.form.player h = some i →
    ∀ t : Profile G.form.Strategy, others t i = others s i →
      G.pref i (G.form.outcomeLottery s h hh.1) (G.form.outcomeLottery t h hh.1)

/-- The condition of the one deviation property (Lemma 98.2) for a game with chance moves: no
player gains by changing only his action at one of his histories. -/
def NoProfitableOneDeviation (s : Profile G.form.Strategy) : Prop :=
  ∀ (h : List A) (hh : G.form.form.IsNonterminal h) (i : N), G.form.form.player h = some i →
    ∀ (a : A) (ha : h ++ [a] ∈ G.form.form.H),
      G.pref i (G.form.outcomeLottery s h hh.1) (G.form.outcomeLottery s (h ++ [a]) ha)

/-- The payoff functions `u : N → Z → ℝ` represent the preferences by expected payoff (von
Neumann-Morgenstern preferences): `p ≿ᵢ q` iff `E_p uᵢ ≥ E_q uᵢ`. -/
def IsExpectedPayoffRep (u : N → G.form.form.Terminal → ℝ) : Prop :=
  ∀ i p q, G.pref i p q ↔ lotteryExpect q (u i) ≤ lotteryExpect p (u i)

/-- The game with chance moves whose players compare lotteries by the expected value of the
payoff functions `u`. -/
def ofExpectedPayoff (F : ChanceGameForm N A) (u : N → F.form.Terminal → ℝ) : ChanceGame N A where
  form := F
  pref i p q := lotteryExpect q (u i) ≤ lotteryExpect p (u i)
  isPreference i := isPreference_of_represents (u := fun p => lotteryExpect p (u i))
    fun _ _ => Iff.rfl

theorem ofExpectedPayoff_isExpectedPayoffRep (F : ChanceGameForm N A)
    (u : N → F.form.Terminal → ℝ) : (ofExpectedPayoff F u).IsExpectedPayoffRep u :=
  fun _ _ _ => Iff.rfl

/-- In a finite horizon game with chance moves a subgame perfect equilibrium has no profitable
one-shot deviation, whatever the preferences over lotteries. -/
theorem IsSubgamePerfect.noProfitableOneDeviation {G : ChanceGame N A}
    (hF : G.form.form.HasFiniteHorizon) {s : Profile G.form.Strategy} (hs : G.IsSubgamePerfect s) :
    G.NoProfitableOneDeviation s := by
  classical
  intro h hh i hp a ha
  set t := update s i (G.form.form.deviateAt (s i) h a ha) with ht
  have hpn : G.form.form.player h ≠ none := by rw [hp]; exact Option.some_ne_none i
  have := hs h hh i hp t (others_update s i _)
  have hact : G.form.form.act (G.form.fillChance t) h hh = a := by
    rw [G.form.act_fillChance t hh hp, ht, update_self]
    simp [ExtensiveGameForm.deviateAt]
  rw [G.form.outcomeLottery_player hF t hh hpn,
    G.form.outcomeLottery_eq_of_eq t (by rw [hact]) _ ha] at this
  rwa [G.form.outcomeLottery_congr hF ha (G.form.histLottery_congr fun q hq hpq hpre => ?_)]
  refine G.form.act_fillChance_congr hq hpq fun j hj => ?_
  by_cases hji : j = i
  · subst hji
    have hne : q ≠ h := by
      rintro rfl
      have := hpre.length_le
      simp at this
    simp [ht, ExtensiveGameForm.deviateAt, hne]
  · simp [ht, update_of_ne hji]

/-- **Exercise 102.1 [1]** (O&R, p. 102), corrected: the one deviation property for finite
extensive games with perfect information and chance moves when the preferences over lotteries
are represented by expected payoffs (von Neumann-Morgenstern preferences). For arbitrary
preference relations over lotteries the property fails (`exercise_102_1_1_printed_false`). -/
theorem exercise_102_1_1 (hfin : G.form.form.H.Finite) {u : N → G.form.form.Terminal → ℝ}
    (hu : G.IsExpectedPayoffRep u) (s : Profile G.form.Strategy) :
    G.IsSubgamePerfect s ↔ G.NoProfitableOneDeviation s := by
  have hF := G.form.form.hasFiniteHorizon_of_isFinite (G.form.form.isFinite_iff.mpr hfin)
  refine ⟨IsSubgamePerfect.noProfitableOneDeviation hF, fun hd => ?_⟩
  intro h hh i hp t ht
  rw [hu, G.form.lotteryExpect_outcomeLottery hfin, G.form.lotteryExpect_outcomeLottery hfin]
  set w := G.form.liftPayoff (u i)
  have key : ∀ g ∈ G.form.form.H, G.form.expectFrom t w g ≤ G.form.expectFrom s w g := by
    refine G.form.form.hasFiniteHorizon_induction hF fun g _ ih => ?_
    by_cases hn : G.form.form.IsNonterminal g
    · rcases hpg : G.form.form.player g with _ | j
      · have hc : G.form.IsChanceHistory g := ⟨hn, hpg⟩
        have hS : ∀ a, G.form.chance g hc a ≠ 0 →
            a ∈ (G.form.form.actionSet_finite hfin g).toFinset := fun a ha =>
          (Set.Finite.mem_toFinset _).mpr (G.form.chance_mem g hc a ha)
        rw [G.form.expectFrom_chance hfin t w hc hS, G.form.expectFrom_chance hfin s w hc hS]
        refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (ih a ?_)
          ENNReal.toReal_nonneg
        exact G.form.form.mem_actionSet.mp ((Set.Finite.mem_toFinset _).mp ha)
      · have hpn : G.form.form.player g ≠ none := by rw [hpg]; exact Option.some_ne_none j
        rw [G.form.expectFrom_player hF t w hn hpn, G.form.expectFrom_player hF s w hn hpn]
        by_cases hji : j = i
        · subst hji
          refine (ih _ (G.form.form.act_mem _ g hn)).trans ?_
          have hdg := hd g hn j hpg _ (G.form.form.act_mem (G.form.fillChance t) g hn)
          rw [hu, G.form.lotteryExpect_outcomeLottery hfin,
            G.form.lotteryExpect_outcomeLottery hfin,
            G.form.expectFrom_player hF s w hn hpn] at hdg
          exact hdg
        · have he : G.form.form.act (G.form.fillChance t) g hn =
              G.form.form.act (G.form.fillChance s) g hn :=
            G.form.act_fillChance_congr hn hpn fun k hk => by
              have hkj : k = j := Option.some_injective _ (hk.symm.trans hpg)
              subst hkj
              have := congrFun ht ⟨k, hji⟩
              simp only [others_apply] at this
              rw [this]
          rw [he]
          exact ih _ (G.form.form.act_mem _ g hn)
    · rw [G.form.expectFrom_of_not_isNonterminal t w hn,
        G.form.expectFrom_of_not_isNonterminal s w hn]
  exact key h hh.1

/-- **Exercise 102.1 [2]** (O&R, p. 102), corrected: Kuhn's theorem for finite extensive games
with perfect information and chance moves when the preferences over lotteries are represented
by expected payoffs: a subgame perfect equilibrium exists (backward induction, `cbiProfile`).
For arbitrary preference relations over lotteries it fails
(`exercise_102_1_2_printed_false`). -/
theorem exercise_102_1_2 (hfin : G.form.form.H.Finite) {u : N → G.form.form.Terminal → ℝ}
    (hu : G.IsExpectedPayoffRep u) : ∃ s, G.IsSubgamePerfect s := by
  classical
  have hF := G.form.form.hasFiniteHorizon_of_isFinite (G.form.form.isFinite_iff.mpr hfin)
  by_cases hne : Nonempty A
  · obtain ⟨a₀⟩ := hne
    let d : List A → A := fun g => if hg : G.form.form.IsNonterminal g then hg.2.choose else a₀
    have hd : ∀ g, G.form.form.IsNonterminal g → g ++ [d g] ∈ G.form.form.H := by
      intro g hg
      simp only [d, hg, ↓reduceDIte]
      exact hg.2.choose_spec
    refine ⟨G.form.cbiProfile u (G.form.form.longerHistory_wf hF) hd, ?_⟩
    refine (G.exercise_102_1_1 hfin hu _).mpr fun h hh i hp a ha => ?_
    rw [hu, G.form.lotteryExpect_outcomeLottery hfin, G.form.lotteryExpect_outcomeLottery hfin]
    exact G.form.cbiProfile_oneShot hfin u _ hd hh hp ha
  · have hno : ∀ h, ¬G.form.form.IsNonterminal h := fun h hh => hne ⟨hh.2.choose⟩
    exact ⟨fun _ g => absurd g.2.1 (hno g.1), fun h hh => absurd hh (hno h)⟩

end ChanceGame

/-! #### Exercise 102.1 as printed: a counterexample with non-expected-utility preferences -/

/-- The histories of the counterexample to Exercise 102.1 (actions `R = 0`, `L = 1`, chance
outcomes `z₀ = 2` and `X = 3`, then `a = 4`, `b = 5`): player 1 chooses `R` (terminal `z₁`) or
`L`; after `L` chance chooses `z₀` (terminal) or `X` with probability `1/2` each; at `X` player
1 chooses `a` (terminal `x_a`) or `b` (terminal `x_b`). -/
def exr102Histories : List (List (Fin 6)) :=
  [[], [0], [1], [1, 2], [1, 3], [1, 3, 4], [1, 3, 5]]

/-- The player function of the counterexample: chance (`none`) moves after `L`. -/
def exr102Player : List (Fin 6) → Option Unit
  | [1] => none
  | _ => some ()

/-- The histories and player function of the counterexample to Exercise 102.1. -/
abbrev exr102Tree : ExtensiveGameForm (Option Unit) (Fin 6) :=
  ExtensiveGameForm.ofList exr102Histories (by decide) (by decide) exr102Player

theorem exr102_isNonterminal_iff {h : List (Fin 6)} :
    exr102Tree.IsNonterminal h ↔ h = [] ∨ h = [1] ∨ h = [1, 3] := by
  rw [ExtensiveGameForm.isNonterminal_iff]
  constructor
  · rintro ⟨a, ha⟩
    have key : ∀ k ∈ exr102Histories, ∀ a, (∃ y ∈ exr102Histories, k ++ [a] = y) →
        k = [] ∨ k = [1] ∨ k = [1, 3] := by decide
    exact key h (ExtensiveGameForm.mem_ofList.mp (exr102Tree.mem_of_append_mem h [a] ha)) a ha
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨4, by decide⟩

/-- The fair coin of the counterexample: `z₀` and `X` with probability `1/2` each. -/
noncomputable def exr102Coin : PMF (Fin 6) :=
  PMF.ofFintype (fun a => if a = 2 ∨ a = 3 then 2⁻¹ else 0) (by
    simp [Fin.sum_univ_succ, ENNReal.inv_two_add_inv_two])

theorem exr102Coin_ne_zero {a : Fin 6} (ha : exr102Coin a ≠ 0) : a = 2 ∨ a = 3 := by
  revert ha
  fin_cases a <;> simp [exr102Coin]

/-- The game form with chance moves of the counterexample to Exercise 102.1. -/
noncomputable abbrev exr102Form : ChanceGameForm Unit (Fin 6) where
  form := exr102Tree
  chance _ _ := exr102Coin
  chance_mem h hc a ha := by
    obtain ⟨hn, hp⟩ := hc
    rcases exr102_isNonterminal_iff.mp hn with rfl | rfl | rfl
    · exact absurd hp (by decide)
    · rcases exr102Coin_ne_zero ha with rfl | rfl <;> decide
    · exact absurd hp (by decide)

theorem exr102_isFiniteTerminal :
    ∀ l ∈ ([[0], [1, 2], [1, 3, 4], [1, 3, 5]] : List (List (Fin 6))),
      exr102Tree.IsFiniteTerminal l := by
  intro l hl
  refine ⟨?_, fun a => ?_⟩
  · change ∃ y ∈ exr102Histories, l = y
    revert l
    decide
  · change ¬∃ y ∈ exr102Histories, l ++ [a] = y
    revert l a
    decide

/-- The terminal history `l` of the counterexample. -/
def exr102Z (l : List (Fin 6))
    (hl : l ∈ ([[0], [1, 2], [1, 3, 4], [1, 3, 5]] : List (List (Fin 6)))) :
    exr102Tree.Terminal :=
  ⟨Sum.inl l, exr102_isFiniteTerminal l hl⟩

/-- Player 1's (non-expected-utility) evaluation of lotteries over terminal histories:
`V(p) = p(x_a) + p(x_b)/2 - 2 p(x_a) p(z₀)`. It ranks `x_a ≻ x_b` for sure, but
`½ z₀ + ½ x_b ≻ ½ z₀ + ½ x_a` (a violation of the independence property of expected utility). -/
noncomputable def exr102Value (p : PMF exr102Tree.Terminal) : ℝ :=
  (p (exr102Z [1, 3, 4] (by decide))).toReal + (p (exr102Z [1, 3, 5] (by decide))).toReal / 2 -
    2 * (p (exr102Z [1, 3, 4] (by decide))).toReal * (p (exr102Z [1, 2] (by decide))).toReal

/-- The counterexample to Exercise 102.1 as printed: a finite extensive game with perfect
information and chance moves, with a preference relation (represented by `exr102Value`) on the
lotteries over terminal histories. -/
noncomputable abbrev exr102Game : ChanceGame Unit (Fin 6) where
  form := exr102Form
  pref _ p q := exr102Value q ≤ exr102Value p
  isPreference _ := isPreference_of_represents (u := exr102Value) fun _ _ => Iff.rfl

theorem exr102_finite : exr102Form.form.H.Finite := by
  have := ExtensiveGameForm.ofList_isFinite exr102Histories (by decide) (by decide) exr102Player
  exact exr102Tree.isFinite_iff.mp this

theorem exr102_nt_nil : exr102Tree.IsNonterminal [] :=
  exr102_isNonterminal_iff.mpr (Or.inl rfl)

theorem exr102_nt_13 : exr102Tree.IsNonterminal [1, 3] :=
  exr102_isNonterminal_iff.mpr (Or.inr (Or.inr rfl))

theorem exr102_nt_1 : exr102Tree.IsNonterminal [1] :=
  exr102_isNonterminal_iff.mpr (Or.inr (Or.inl rfl))

theorem exr102_not_nt {l : List (Fin 6)}
    (hl : l ∈ ([[0], [1, 2], [1, 3, 4], [1, 3, 5]] : List (List (Fin 6)))) :
    ¬exr102Tree.IsNonterminal l := fun hn =>
  (exr102_isFiniteTerminal l hl).2 _ hn.2.choose_spec

theorem exr102_act_nil (s : Profile exr102Form.Strategy) :
    exr102Form.form.act (exr102Form.fillChance s) [] exr102_nt_nil = 0 ∨
      exr102Form.form.act (exr102Form.fillChance s) [] exr102_nt_nil = 1 := by
  have key : ∀ a : Fin 6, (∃ y ∈ exr102Histories, [] ++ [a] = y) → a = 0 ∨ a = 1 := by decide
  exact key _ (exr102Form.form.act_mem _ [] exr102_nt_nil)

theorem exr102_act_13 (s : Profile exr102Form.Strategy) :
    exr102Form.form.act (exr102Form.fillChance s) [1, 3] exr102_nt_13 = 4 ∨
      exr102Form.form.act (exr102Form.fillChance s) [1, 3] exr102_nt_13 = 5 := by
  have key : ∀ a : Fin 6, (∃ y ∈ exr102Histories, [1, 3] ++ [a] = y) → a = 4 ∨ a = 5 := by
    decide
  exact key _ (exr102Form.form.act_mem _ [1, 3] exr102_nt_13)

theorem exr102_hF : exr102Form.form.HasFiniteHorizon :=
  exr102Form.form.hasFiniteHorizon_of_isFinite (exr102Form.form.isFinite_iff.mpr exr102_finite)

/-- The expected value of `w` from `(L, X)`: player 1's action there decides. -/
theorem exr102_expect_13 (s : Profile exr102Form.Strategy) (w : List (Fin 6) → ℝ) :
    exr102Form.expectFrom s w [1, 3] =
      w ([1, 3] ++ [exr102Form.form.act (exr102Form.fillChance s) [1, 3] exr102_nt_13]) := by
  rw [exr102Form.expectFrom_player exr102_hF s w exr102_nt_13 (by decide)]
  rcases exr102_act_13 s with h | h <;> rw [h] <;>
    exact exr102Form.expectFrom_of_not_isNonterminal s w (exr102_not_nt (by decide))

/-- The expected value of `w` from `L`: the fair coin. -/
theorem exr102_expect_1 (s : Profile exr102Form.Strategy) (w : List (Fin 6) → ℝ) :
    exr102Form.expectFrom s w [1] =
      1 / 2 * w [1, 2] + 1 / 2 * exr102Form.expectFrom s w [1, 3] := by
  have hc : exr102Form.IsChanceHistory [1] := ⟨exr102_nt_1, rfl⟩
  rw [exr102Form.expectFrom_chance exr102_finite s w hc (S := {2, 3})
    fun a ha => by rcases exr102Coin_ne_zero ha with rfl | rfl <;> simp,
    Finset.sum_pair (by decide),
    exr102Form.expectFrom_of_not_isNonterminal s w (exr102_not_nt (by decide))]
  change (exr102Coin 2).toReal * _ + (exr102Coin 3).toReal * _ = _
  simp [exr102Coin]

/-- The expected value of `w` from `∅`. -/
theorem exr102_expect_nil (s : Profile exr102Form.Strategy) (w : List (Fin 6) → ℝ) :
    exr102Form.expectFrom s w [] =
      if exr102Form.form.act (exr102Form.fillChance s) [] exr102_nt_nil = 0 then w [0]
      else 1 / 2 * w [1, 2] + 1 / 2 * exr102Form.expectFrom s w [1, 3] := by
  rw [exr102Form.expectFrom_player exr102_hF s w exr102_nt_nil (by decide)]
  rcases exr102_act_nil s with h | h <;> rw [h]
  · simp only [↓reduceIte]
    exact exr102Form.expectFrom_of_not_isNonterminal s w (exr102_not_nt (by decide))
  · simp only [one_ne_zero, ↓reduceIte]
    exact exr102_expect_1 s w

/-- `exr102Value` of the outcome lottery from `h`, through the probabilities of `x_a`, `x_b`
and `z₀`. -/
theorem exr102Value_outcomeLottery (s : Profile exr102Form.Strategy) {h : List (Fin 6)}
    (hh : h ∈ exr102Form.form.H) :
    exr102Value (exr102Form.outcomeLottery s h hh) =
      exr102Form.expectFrom s (fun l => if l = [1, 3, 4] then 1 else 0) h +
        exr102Form.expectFrom s (fun l => if l = [1, 3, 5] then 1 else 0) h / 2 -
        2 * exr102Form.expectFrom s (fun l => if l = [1, 3, 4] then 1 else 0) h *
          exr102Form.expectFrom s (fun l => if l = [1, 2] then 1 else 0) h := by
  unfold exr102Value exr102Z
  rw [exr102Form.toReal_outcomeLottery_apply exr102_finite s hh,
    exr102Form.toReal_outcomeLottery_apply exr102_finite s hh,
    exr102Form.toReal_outcomeLottery_apply exr102_finite s hh]

/-- Player 1's pure strategies in the counterexample: `L` at `∅` iff `x`, `a` at `X` iff `y`. -/
def exr102Prof (x y : Bool) : Profile exr102Form.Strategy := fun _ =>
  exr102Tree.ofChoice (fun h => if h = [] then (if x then 1 else 0) else (if y then 4 else 5)) (by
    intro h hh hp
    rcases exr102_isNonterminal_iff.mp hh with rfl | rfl | rfl
    · cases x <;> cases y <;> decide
    · cases hp
    · cases x <;> cases y <;> decide)

theorem exr102Prof_act_nil (x y : Bool) :
    exr102Form.form.act (exr102Form.fillChance (exr102Prof x y)) [] exr102_nt_nil =
      if x then 1 else 0 := by
  rw [exr102Form.act_fillChance _ exr102_nt_nil (i := ()) rfl]
  rfl

theorem exr102Prof_act_13 (x y : Bool) :
    exr102Form.form.act (exr102Form.fillChance (exr102Prof x y)) [1, 3] exr102_nt_13 =
      if y then 4 else 5 := by
  rw [exr102Form.act_fillChance _ exr102_nt_13 (i := ()) rfl]
  rfl

theorem exr102_others (s t : Profile exr102Form.Strategy) : others t () = others s () :=
  funext fun j => absurd rfl j.2

/-- **Exercise 102.1 [1]** (O&R, p. 102), as printed, is FALSE: with an arbitrary preference
relation over lotteries (here one violating the independence property) the one deviation property
fails in a finite game with chance moves. The profile `(R, a)` passes every one-shot test
(`R ↦ z₁` and `L ↦ ½ z₀ + ½ x_a` are both worth `0`; `a ≻ b` at `X`) but is not a subgame
perfect equilibrium: `(L, b)` yields `½ z₀ + ½ x_b`, worth `1/4 > 0`. -/
theorem exercise_102_1_1_printed_false :
    exr102Form.form.H.Finite ∧ exr102Game.NoProfitableOneDeviation (exr102Prof false true) ∧
      ¬exr102Game.IsSubgamePerfect (exr102Prof false true) := by
  refine ⟨exr102_finite, fun h hh i hp a ha => ?_, fun hs => ?_⟩
  · change exr102Value _ ≤ exr102Value _
    rw [exr102Value_outcomeLottery, exr102Value_outcomeLottery]
    rcases exr102_isNonterminal_iff.mp hh with rfl | rfl | rfl
    · have key : ∀ a : Fin 6, (∃ y ∈ exr102Histories, [] ++ [a] = y) → a = 0 ∨ a = 1 := by
        decide
      simp only [exr102_expect_nil]
      rw [exr102Prof_act_nil]
      rcases key a ha with rfl | rfl
      · simp only [List.nil_append,
          exr102Form.expectFrom_of_not_isNonterminal _ _ (exr102_not_nt (l := [0]) (by decide))]
        norm_num
      · simp only [List.nil_append, exr102_expect_1, exr102_expect_13]
        rw [exr102Prof_act_13]
        norm_num
    · cases hp
    · have key : ∀ a : Fin 6, (∃ y ∈ exr102Histories, [1, 3] ++ [a] = y) → a = 4 ∨ a = 5 := by
        decide
      simp only [exr102_expect_13]
      rw [exr102Prof_act_13]
      rcases key a ha with rfl | rfl
      · simp only [exr102Form.expectFrom_of_not_isNonterminal _ _
            (exr102_not_nt (l := [1, 3] ++ [4]) (by decide))]
        norm_num
      · simp only [exr102Form.expectFrom_of_not_isNonterminal _ _
            (exr102_not_nt (l := [1, 3] ++ [5]) (by decide))]
        norm_num
  · have := hs [] exr102_nt_nil () rfl (exr102Prof true false) (exr102_others _ _)
    change exr102Value _ ≤ exr102Value _ at this
    rw [exr102Value_outcomeLottery, exr102Value_outcomeLottery] at this
    simp only [exr102_expect_nil, exr102_expect_13] at this
    rw [exr102Prof_act_nil, exr102Prof_act_nil, exr102Prof_act_13] at this
    norm_num at this

/-- **Exercise 102.1 [2]** (O&R, p. 102), as printed, is FALSE: with an arbitrary preference
relation over lotteries a finite game with chance moves need not have a subgame perfect
equilibrium (Kuhn's theorem fails). In the counterexample `a` is forced at `X` (`x_a ≻ x_b`),
and then `(L, b)` beats both `(R, a)` and `(L, a)` at `∅`. -/
theorem exercise_102_1_2_printed_false :
    exr102Form.form.H.Finite ∧ ∀ s, ¬exr102Game.IsSubgamePerfect s := by
  refine ⟨exr102_finite, fun s hs => ?_⟩
  rcases exr102_act_13 s with h13 | h13
  · have := hs [] exr102_nt_nil () rfl (exr102Prof true false) (exr102_others _ _)
    change exr102Value _ ≤ exr102Value _ at this
    rw [exr102Value_outcomeLottery, exr102Value_outcomeLottery] at this
    simp only [exr102_expect_nil, exr102_expect_13] at this
    rw [exr102Prof_act_nil, exr102Prof_act_13, h13] at this
    rcases exr102_act_nil s with h0 | h0
    · rw [h0] at this
      norm_num at this
    · rw [h0] at this
      norm_num at this
  · have := hs [1, 3] exr102_nt_13 () rfl (exr102Prof true true) (exr102_others _ _)
    change exr102Value _ ≤ exr102Value _ at this
    rw [exr102Value_outcomeLottery, exr102Value_outcomeLottery] at this
    simp only [exr102_expect_13] at this
    rw [exr102Prof_act_13, h13] at this
    norm_num at this

/-! ### The one-deviation step, shared by Lemma 98.2 and Exercise 103.3 -/

namespace ExtensiveGameForm

/-- **The step of the one deviation argument** (general form of the induction in Lemma 98.2,
shared with simultaneous moves, Exercise 103.3). Let `r` be a preference relation on terminal
histories and `s, t` two profiles of a game form. If at every nonterminal history `h` the
terminal history reached under `s` from `h` is `r`-preferred to the one reached under `s` from
`(h, a)`, where `a` is the action `t` prescribes at `h`, then the terminal history reached by
`s` from `h` is `r`-preferred to the one reached by `t`, whenever the play of `t` from `h`
stops. -/
theorem rel_outcomeFrom_of_step {M Y : Type*} (F : ExtensiveGameForm M Y)
    {r : F.Terminal → F.Terminal → Prop} (hr : IsPreference r) {s t : Profile F.Strategy}
    (hstep : ∀ h (hh : F.IsNonterminal h),
      r (F.outcomeFrom s h hh.1) (F.outcomeFrom s (h ++ [F.act t h hh]) (F.act_mem t h hh))) :
    ∀ (n : ℕ) (h : List Y) (hh : h ∈ F.H), ¬F.IsNonterminal (F.playFrom t h n) →
      r (F.outcomeFrom s h hh) (F.outcomeFrom t h hh) := by
  intro n
  induction n with
  | zero =>
    intro h hh hn
    rw [F.outcomeFrom_of_not_isNonterminal s hh hn, F.outcomeFrom_of_not_isNonterminal t hh hn]
    exact hr.refl _
  | succ n ih =>
    intro h hh hn
    by_cases hnt : F.IsNonterminal h
    · have h1 : F.playFrom t h 1 = h ++ [F.act t h hnt] := by
        rw [F.playFrom_succ, F.playFrom_zero, F.step_of_isNonterminal t hnt]
      have hn' : ¬F.IsNonterminal (F.playFrom t (h ++ [F.act t h hnt]) n) := by
        rw [← h1, F.playFrom_add]
        exact hn
      rw [F.outcomeFrom_eq_append_act t hnt]
      exact hr.trans _ _ _ (hstep h hnt) (ih _ (F.act_mem t h hnt) hn')
    · rw [F.outcomeFrom_of_not_isNonterminal s hh hnt, F.outcomeFrom_of_not_isNonterminal t hh hnt]
      exact hr.refl _

end ExtensiveGameForm

/-- **Lemma 98.2** (O&R, p. 98) re-derived from the shared step `rel_outcomeFrom_of_step`: in a
game with perfect information and no infinite history, a profile with no profitable one-shot
deviation is a subgame perfect equilibrium. (The direct proof is
`ExtensiveGame.isSubgamePerfect_iff_oneDeviation`; this shows that the simultaneous-move
version, `SimultaneousGame.isSubgamePerfect_iff_oneDeviation`, is the same argument.) -/
theorem ExtensiveGame.isSubgamePerfect_of_noProfitableOneDeviation_step {G : ExtensiveGame N A}
    (hinf : ∀ x, ¬G.form.IsInfiniteHistory x) {s : Profile G.form.Strategy}
    (hd : G.NoProfitableOneDeviation s) : G.IsSubgamePerfect s := by
  rw [ExtensiveGame.isSubgamePerfect_iff_outcomeFrom]
  intro h hh t ht
  obtain ⟨n, hn⟩ := G.form.exists_not_isNonterminal_playFrom_of_finite hinf t hh.1
  refine G.form.rel_outcomeFrom_of_step (G.isPreference _) (fun g hg => ?_) n h hh.1 hn
  by_cases hpg : G.form.player g = G.form.player h
  · rw [← hpg]
    exact hd g hg _ _
  · have hts : t (G.form.player g) = s (G.form.player g) := congrFun ht ⟨_, hpg⟩
    have hab : G.form.act t g hg = G.form.act s g hg := by
      simp only [ExtensiveGameForm.act, hts]
    rw [G.form.outcomeFrom_congr s (h := g ++ [G.form.act t g hg]) (by rw [hab]) _
      (G.form.act_mem s g hg),
      ← G.form.outcomeFrom_eq_append_act s hg]
    exact (G.isPreference _).refl _

/-! ### §6.3.2: extensive games with perfect information and simultaneous moves -/

variable {X : Type*} {B : N → Type*}

/-- **Claim** (O&R, §6.3.2, p. 102). An *extensive game form with perfect information and
simultaneous moves* `⟨N, H, P⟩`. A history is a sequence of action VECTORS (elements of `X`,
in book order, finite or infinite, exactly as in `ExtensiveGameForm`, whose player function is
not used: the history structure is stored as an `ExtensiveGameForm Unit X`); `players h` is the
set `P(h)` of players who move after `h`, and `comp i a ∈ B i` is player `i`'s component of the
vector `a`. The condition `A(h) = ×_{i ∈ P(h)} Aᵢ(h)` is: a vector of `A(h)` is determined by
the components of the movers (`comp_inj`), and every choice of components from the sets `Aᵢ(h)`
of components (`actionSetOf`) is the vector of some member of `A(h)` (`comp_prod`); see
`claim_6_3_c` for the product form. Nothing is finite (repeated games use this structure with
`players h = N` after every history and infinite histories). -/
structure SimultaneousGameForm (N X : Type*) (B : N → Type*) where
  /-- The histories (sequences of action vectors); the player function is unused. -/
  form : ExtensiveGameForm Unit X
  /-- `P(h)`: the set of players who move (simultaneously) after the history `h`. -/
  players : List X → Set N
  /-- Player `i`'s component of an action vector. -/
  comp : (i : N) → X → B i
  /-- A vector in `A(h)` is determined by the components of the players in `P(h)`. -/
  comp_inj : ∀ h a b, h ++ [a] ∈ form.H → h ++ [b] ∈ form.H →
    (∀ i ∈ players h, comp i a = comp i b) → a = b
  /-- Every choice of components from the `Aᵢ(h)`, `i ∈ P(h)`, is the vector of some `a ∈ A(h)`. -/
  comp_prod : ∀ h, form.IsNonterminal h → ∀ x : (i : N) → i ∈ players h → B i,
    (∀ i (hi : i ∈ players h), ∃ a, h ++ [a] ∈ form.H ∧ comp i a = x i hi) →
    ∃ b, h ++ [b] ∈ form.H ∧ ∀ i (hi : i ∈ players h), comp i b = x i hi

namespace SimultaneousGameForm

variable (F : SimultaneousGameForm N X B)

/-- `Aᵢ(h)`: the actions available to player `i` after `h` (the `i`-components of `A(h)`). -/
def actionSetOf (i : N) (h : List X) : Set (B i) :=
  {x | ∃ a, h ++ [a] ∈ F.form.H ∧ F.comp i a = x}

/-- **Claim** (O&R, §6.3.2, p. 102). After every nonterminal history `h`,
`A(h) = ×_{i ∈ P(h)} Aᵢ(h)`: the map sending `a ∈ A(h)` to its components is a bijection onto
the product of the sets `Aᵢ(h)` over the movers. -/
theorem claim_6_3_c (h : List X) (hh : F.form.IsNonterminal h) :
    Bijective fun a : F.form.actionSet h =>
      (fun i : F.players h => ⟨F.comp i a.1, a.1, a.2, rfl⟩ :
        (i : F.players h) → F.actionSetOf i.1 h) := by
  refine ⟨fun a b e => Subtype.ext (F.comp_inj h a.1 b.1 a.2 b.2 fun i hi => ?_), fun x => ?_⟩
  · exact congrArg Subtype.val (congrFun e ⟨i, hi⟩)
  · obtain ⟨b, hb, hc⟩ := F.comp_prod h hh (fun i hi => (x ⟨i, hi⟩).1)
      fun i hi => (x ⟨i, hi⟩).2
    exact ⟨⟨b, hb⟩, funext fun i => Subtype.ext (hc i.1 i.2)⟩

/-- A strategy of player `i` (O&R, p. 102): an action in `Aᵢ(h)` after every nonterminal
history `h` with `i ∈ P(h)`. -/
abbrev Strategy (i : N) : Type _ :=
  (h : {h : List X // F.form.IsNonterminal h ∧ i ∈ F.players h}) →
    {x : B i // x ∈ F.actionSetOf i h.1}

/-- The action vector played after the nonterminal history `h` under the profile `s`: the
member of `A(h)` whose components are the movers' prescribed actions. -/
noncomputable def jointAct (s : Profile F.Strategy) (h : List X)
    (hh : F.form.IsNonterminal h) : X :=
  (F.comp_prod h hh (fun i hi => (s i ⟨h, hh, hi⟩).1) fun i hi => (s i ⟨h, hh, hi⟩).2).choose

theorem jointAct_mem (s : Profile F.Strategy) (h : List X) (hh : F.form.IsNonterminal h) :
    h ++ [F.jointAct s h hh] ∈ F.form.H :=
  (F.comp_prod h hh (fun i hi => (s i ⟨h, hh, hi⟩).1) fun i hi => (s i ⟨h, hh, hi⟩).2).choose_spec.1

theorem comp_jointAct (s : Profile F.Strategy) {h : List X} (hh : F.form.IsNonterminal h)
    {i : N} (hi : i ∈ F.players h) : F.comp i (F.jointAct s h hh) = (s i ⟨h, hh, hi⟩).1 :=
  (F.comp_prod h hh (fun i hi => (s i ⟨h, hh, hi⟩).1)
    fun i hi => (s i ⟨h, hh, hi⟩).2).choose_spec.2 i hi

/-- The vector of `A(h)` with the prescribed components is the played one. -/
theorem eq_jointAct (s : Profile F.Strategy) {h : List X} (hh : F.form.IsNonterminal h) {b : X}
    (hb : h ++ [b] ∈ F.form.H) (hc : ∀ i (hi : i ∈ F.players h), F.comp i b = (s i ⟨h, hh, hi⟩).1) :
    b = F.jointAct s h hh :=
  F.comp_inj h _ _ hb (F.jointAct_mem s h hh) fun i hi => by rw [hc i hi, F.comp_jointAct s hh hi]

theorem jointAct_congr {s t : Profile F.Strategy} {h : List X} (hh : F.form.IsNonterminal h)
    (hst : ∀ i (hi : i ∈ F.players h), (s i ⟨h, hh, hi⟩).1 = (t i ⟨h, hh, hi⟩).1) :
    F.jointAct s h hh = F.jointAct t h hh :=
  F.eq_jointAct t hh (F.jointAct_mem s h hh) fun i hi => by rw [F.comp_jointAct s hh hi, hst i hi]

/-- Profiles with the same action vectors after every nonterminal history are equal. -/
theorem profile_ext {s t : Profile F.Strategy}
    (hst : ∀ h (hh : F.form.IsNonterminal h), F.jointAct s h hh = F.jointAct t h hh) : s = t := by
  funext i g
  apply Subtype.ext
  rw [← F.comp_jointAct s g.2.1 g.2.2, ← F.comp_jointAct t g.2.1 g.2.2, hst]

/-- The joint choice of the movers, as a profile of the underlying (one-mover) game form. -/
noncomputable def jointProfile (s : Profile F.Strategy) : Profile F.form.Strategy :=
  fun _ g => ⟨F.jointAct s g.1 g.2.1, F.jointAct_mem s g.1 g.2.1⟩

theorem act_jointProfile (s : Profile F.Strategy) {h : List X} (hh : F.form.IsNonterminal h) :
    F.form.act (F.jointProfile s) h hh = F.jointAct s h hh := rfl

/-- The (finite or infinite) terminal history reached from `h` when the players follow `s`. -/
noncomputable def outcomeFrom (s : Profile F.Strategy) (h : List X) (hh : h ∈ F.form.H) :
    F.form.Terminal :=
  F.form.outcomeFrom (F.jointProfile s) h hh

/-- The outcome `O(s)` of the profile `s`. -/
noncomputable def outcome (s : Profile F.Strategy) : F.form.Terminal :=
  F.outcomeFrom s [] F.form.nil_mem

theorem outcomeFrom_eq_append (s : Profile F.Strategy) {h : List X}
    (hh : F.form.IsNonterminal h) :
    F.outcomeFrom s h hh.1 = F.outcomeFrom s (h ++ [F.jointAct s h hh]) (F.jointAct_mem s h hh) :=
  F.form.outcomeFrom_eq_append_act (F.jointProfile s) hh

theorem outcomeFrom_eq_append' (s : Profile F.Strategy) {h : List X}
    (hh : F.form.IsNonterminal h) {b : X} (hb : h ++ [b] ∈ F.form.H)
    (e : F.jointAct s h hh = b) : F.outcomeFrom s h hh.1 = F.outcomeFrom s (h ++ [b]) hb := by
  subst e
  exact F.outcomeFrom_eq_append s hh

theorem outcomeFrom_of_isFiniteTerminal (s : Profile F.Strategy) {h : List X}
    (ht : F.form.IsFiniteTerminal h) : F.outcomeFrom s h ht.1 = ⟨Sum.inl h, ht⟩ :=
  F.form.outcomeFrom_of_isFiniteTerminal _ ht

/-- Profiles whose movers act alike at every nonterminal history extending `g` reach the same
terminal history from `g`. -/
theorem outcomeFrom_congr {s t : Profile F.Strategy} {g : List X} (hg : g ∈ F.form.H)
    (hst : ∀ q (hq : F.form.IsNonterminal q), g <+: q → ∀ i (hi : i ∈ F.players q),
      (s i ⟨q, hq, hi⟩).1 = (t i ⟨q, hq, hi⟩).1) :
    F.outcomeFrom s g hg = F.outcomeFrom t g hg :=
  F.form.outcomeFrom_eq_of_playFrom_eq hg (F.form.playFrom_eq_of_act_eq
    fun q hq hpre => F.jointAct_congr hq (hst q hq hpre))

end SimultaneousGameForm

/-- **Claim** (O&R, §6.3.2, p. 102). An *extensive game with perfect information and
simultaneous moves* `⟨N, H, P, (≿ᵢ)⟩`: a simultaneous-move game form and a preference relation
for each player on the terminal histories. -/
structure SimultaneousGame (N X : Type*) (B : N → Type*) where
  /-- The game form `⟨N, H, P⟩`. -/
  form : SimultaneousGameForm N X B
  /-- Player `i`'s preference over terminal histories. -/
  pref : N → form.form.Terminal → form.form.Terminal → Prop
  /-- Each `≿ᵢ` is a preference relation. -/
  isPreference : ∀ i, IsPreference (pref i)

namespace SimultaneousGame

variable (G : SimultaneousGame N X B)

/-- The game with simultaneous moves whose preferences are given by payoff functions. -/
def ofPayoff (F : SimultaneousGameForm N X B) (u : N → F.form.Terminal → ℝ) :
    SimultaneousGame N X B where
  form := F
  pref i := UtilityPref (u i)
  isPreference i := isPreference_of_represents (u := u i) fun _ _ => Iff.rfl

/-- The strategic form: `s ≿ᵢ s'` iff `O(s) ≿ᵢ O(s')`. -/
def strategicForm : StrategicGame N G.form.Strategy where
  pref i s t := G.pref i (G.form.outcome s) (G.form.outcome t)
  isPreference i := (claim_2_1_b G.form.outcome (G.isPreference i)).1

/-- Nash equilibrium of a game with simultaneous moves: a Nash equilibrium of its strategic
form. -/
def IsNashEquilibrium (s : Profile G.form.Strategy) : Prop :=
  G.strategicForm.IsNashEquilibrium s

/-- **Claim** (O&R, §6.3.2, p. 102): subgame perfect equilibrium with simultaneous moves,
Definition 97.2 with "`P(h) = i`" replaced by "`i ∈ P(h)`" (stated, as in
`ExtensiveGame.isSubgamePerfect_iff_outcomeFrom`, with the terminal histories reached from `h`
and profiles that differ from `s*` only in `i`'s strategy). -/
def IsSubgamePerfect (s : Profile G.form.Strategy) : Prop :=
  ∀ (h : List X) (hh : G.form.form.IsNonterminal h) (i : N), i ∈ G.form.players h →
    ∀ t : Profile G.form.Strategy, others t i = others s i →
      G.pref i (G.form.outcomeFrom s h hh.1) (G.form.outcomeFrom t h hh.1)

/-- The one deviation condition with simultaneous moves: no mover `i ∈ P(h)` gains by changing
only his own component of the action vector played after `h`. -/
def NoProfitableOneDeviation (s : Profile G.form.Strategy) : Prop :=
  ∀ (h : List X) (hh : G.form.form.IsNonterminal h) (i : N), i ∈ G.form.players h →
    ∀ (b : X) (hb : h ++ [b] ∈ G.form.form.H),
      (∀ j ∈ G.form.players h, j ≠ i → G.form.comp j b = G.form.comp j (G.form.jointAct s h hh)) →
      G.pref i (G.form.outcomeFrom s h hh.1) (G.form.outcomeFrom s (h ++ [b]) hb)

/-- A subgame perfect equilibrium has no profitable one-shot deviation (any game). -/
theorem IsSubgamePerfect.noProfitableOneDeviation {G : SimultaneousGame N X B}
    {s : Profile G.form.Strategy} (hs : G.IsSubgamePerfect s) : G.NoProfitableOneDeviation s := by
  classical
  intro h hh i hi b hb hoth
  let σ : G.form.Strategy i := fun g =>
    if hg : g.1 = h then ⟨G.form.comp i b, b, by rw [hg]; exact hb, rfl⟩ else s i g
  have hσ : ∀ g, g.1 ≠ h → σ g = s i g := fun g hg => by simp [σ, hg]
  have := hs h hh i hi (update s i σ) (others_update s i σ)
  have hjb : G.form.jointAct (update s i σ) h hh = b := by
    refine (G.form.eq_jointAct _ hh hb fun j hj => ?_).symm
    by_cases hji : j = i
    · subst hji
      simp [σ]
    · rw [update_of_ne hji, hoth j hj hji, G.form.comp_jointAct s hh hj]
  rw [G.form.outcomeFrom_eq_append' _ hh hb hjb] at this
  rwa [G.form.outcomeFrom_congr hb fun q hq hpre j hj => ?_] at this
  by_cases hji : j = i
  · subst hji
    have hne : q ≠ h := by
      rintro rfl
      have := hpre.length_le
      simp at this
    simp [hσ ⟨q, hq, hj⟩ hne]
  · simp [update_of_ne hji]

/-- **The one deviation property with simultaneous moves** for games without infinite
histories (general form of Exercise 103.3 [1]): `s*` is a subgame perfect equilibrium iff no
mover can gain by changing only his own action after a single history. Same argument as Lemma
98.2 (`ExtensiveGameForm.rel_outcomeFrom_of_step`). -/
theorem isSubgamePerfect_iff_oneDeviation (hinf : ∀ x, ¬G.form.form.IsInfiniteHistory x)
    (s : Profile G.form.Strategy) : G.IsSubgamePerfect s ↔ G.NoProfitableOneDeviation s := by
  refine ⟨IsSubgamePerfect.noProfitableOneDeviation, fun hd h hh i hi t ht => ?_⟩
  obtain ⟨n, hn⟩ := G.form.form.exists_not_isNonterminal_playFrom_of_finite hinf
    (G.form.jointProfile t) hh.1
  refine G.form.form.rel_outcomeFrom_of_step (G.isPreference i) (fun g hg => ?_) n h hh.1 hn
  change G.pref i (G.form.outcomeFrom s g hg.1)
    (G.form.outcomeFrom s (g ++ [G.form.jointAct t g hg]) (G.form.jointAct_mem t g hg))
  by_cases hig : i ∈ G.form.players g
  · refine hd g hg i hig _ _ fun j hj hji => ?_
    rw [G.form.comp_jointAct t hg hj, G.form.comp_jointAct s hg hj]
    have := congrFun ht ⟨j, hji⟩
    simp only [others_apply] at this
    rw [this]
  · have he : G.form.jointAct t g hg = G.form.jointAct s g hg :=
      G.form.jointAct_congr hg fun j hj => by
        have hji : j ≠ i := fun e => hig (e ▸ hj)
        have := congrFun ht ⟨j, hji⟩
        simp only [others_apply] at this
        rw [this]
    rw [← G.form.outcomeFrom_eq_append' s hg _ he.symm]
    exact (G.isPreference i).refl _

/-- **Exercise 103.3 [1]** (O&R, p. 103). The one deviation property (Lemma 98.2) holds for
finite horizon extensive games with simultaneous moves. -/
theorem exercise_103_3_1 (hF : G.form.form.HasFiniteHorizon) (s : Profile G.form.Strategy) :
    G.IsSubgamePerfect s ↔ G.NoProfitableOneDeviation s :=
  G.isSubgamePerfect_iff_oneDeviation (G.form.form.not_isInfiniteHistory_of_finiteHorizon hF) s

end SimultaneousGame

/-! #### Games with perfect information as games with simultaneous moves -/

/-- The history structure of a game form, with the trivial player function. -/
abbrev ExtensiveGameForm.toJointForm (F : ExtensiveGameForm N A) : ExtensiveGameForm Unit A where
  H := F.H
  nil_mem := F.nil_mem
  mem_of_append_mem := F.mem_of_append_mem
  player _ := ()

/-- A game form with perfect information is the simultaneous-move game form in which
`P(h) = {player h}` and an action vector is the mover's action. -/
abbrev ExtensiveGameForm.toSimultaneous (F : ExtensiveGameForm N A) :
    SimultaneousGameForm N A (fun _ => A) where
  form := F.toJointForm
  players h := {F.player h}
  comp _ a := a
  comp_inj h a b _ _ hc := hc _ rfl
  comp_prod h _ x hx := by
    obtain ⟨a, ha, e⟩ := hx (F.player h) rfl
    refine ⟨a, ha, fun i hi => ?_⟩
    have hi' : i = F.player h := hi
    subst hi'
    exact e

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A)

/-- A strategy of the game with perfect information as a strategy of the simultaneous-move
game. -/
def toSimStrategy {i : N} (σ : F.Strategy i) : F.toSimultaneous.Strategy i := fun g =>
  ⟨(σ ⟨g.1, g.2.1, (Set.mem_singleton_iff.mp g.2.2).symm⟩).1, _,
    (σ ⟨g.1, g.2.1, (Set.mem_singleton_iff.mp g.2.2).symm⟩).2, rfl⟩

/-- A strategy of the simultaneous-move game as a strategy of the game with perfect
information. -/
def ofSimStrategy {i : N} (τ : F.toSimultaneous.Strategy i) : F.Strategy i := fun g =>
  ⟨(τ ⟨g.1, g.2.1, Set.mem_singleton_iff.mpr g.2.2.symm⟩).1, by
    obtain ⟨a, ha, e⟩ := (τ ⟨g.1, g.2.1, Set.mem_singleton_iff.mpr g.2.2.symm⟩).2
    rw [← e]
    exact ha⟩

/-- The strategies of a player are the same in the two formulations. -/
def simStrategyEquiv (i : N) : F.Strategy i ≃ F.toSimultaneous.Strategy i where
  toFun := F.toSimStrategy
  invFun := F.ofSimStrategy
  left_inv _ := rfl
  right_inv _ := rfl

/-- The profile of the simultaneous-move game corresponding to `s`. -/
def toSimProfile (s : Profile F.Strategy) : Profile F.toSimultaneous.Strategy :=
  fun i => F.toSimStrategy (s i)

theorem jointAct_toSimProfile (s : Profile F.Strategy) {h : List A}
    (hh : F.toSimultaneous.form.IsNonterminal h) :
    F.toSimultaneous.jointAct (F.toSimProfile s) h hh = F.act s h hh :=
  (F.toSimultaneous.eq_jointAct _ hh (F.act_mem s h hh) fun i hi => by
    have hi' : i = F.player h := hi
    subst hi'
    rfl).symm

theorem playFrom_toSimProfile (s : Profile F.Strategy) (h : List A) (n : ℕ) :
    F.toJointForm.playFrom (F.toSimultaneous.jointProfile (F.toSimProfile s)) h n =
      F.playFrom s h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [F.toJointForm.playFrom_succ, F.playFrom_succ, ih]
    by_cases hn : F.IsNonterminal (F.playFrom s h n)
    · rw [F.toJointForm.step_of_isNonterminal _ hn, F.step_of_isNonterminal _ hn]
      exact congrArg (fun a => F.playFrom s h n ++ [a]) (F.jointAct_toSimProfile s hn)
    · rw [F.toJointForm.step_of_not_isNonterminal _ hn, F.step_of_not_isNonterminal _ hn]

/-- The terminal history reached is the same in the two formulations. -/
theorem outcomeFrom_toSimProfile (s : Profile F.Strategy) {h : List A} (hh : h ∈ F.H) :
    (F.toSimultaneous.outcomeFrom (F.toSimProfile s) h hh).1 = (F.outcomeFrom s h hh).1 := by
  have := (F.outcomeFrom_eq_iff s hh
    (z := ⟨(F.toSimultaneous.outcomeFrom (F.toSimProfile s) h hh).1,
      (F.toSimultaneous.outcomeFrom (F.toSimProfile s) h hh).2⟩)).mpr fun n => by
    rw [← F.playFrom_toSimProfile s h n]
    exact F.toJointForm.reaches_outcomeFrom _ h hh n
  exact (congrArg Subtype.val this).symm

theorem outcomeFrom_toSimProfile' (s : Profile F.Strategy) {h : List A} (hh : h ∈ F.H) :
    (⟨(F.toSimultaneous.outcomeFrom (F.toSimProfile s) h hh).1,
      (F.toSimultaneous.outcomeFrom (F.toSimProfile s) h hh).2⟩ : F.Terminal) =
      F.outcomeFrom s h hh :=
  Subtype.ext (F.outcomeFrom_toSimProfile s hh)

end ExtensiveGameForm

/-- A game with perfect information as a game with simultaneous moves (`P(h)` a singleton). -/
abbrev ExtensiveGame.toSimultaneous (G : ExtensiveGame N A) :
    SimultaneousGame N A (fun _ => A) where
  form := G.form.toSimultaneous
  pref i z z' := G.pref i ⟨z.1, z.2⟩ ⟨z'.1, z'.2⟩
  isPreference i := (claim_2_1_b (fun z : G.form.toSimultaneous.form.Terminal =>
    (⟨z.1, z.2⟩ : G.form.Terminal)) (G.isPreference i)).1

/-- **Claim** (O&R, §6.3.2, p. 102). A game with perfect information is the special case of a
game with simultaneous moves in which `P(h)` is a single player after every history: strategies
correspond (`simStrategyEquiv`), outcomes are the same, and a profile is a subgame perfect
equilibrium in one formulation iff it is in the other. -/
theorem claim_6_3_c_embedding (G : ExtensiveGame N A) (s : Profile G.form.Strategy) :
    (∀ h (hh : h ∈ G.form.H),
      (G.form.toSimultaneous.outcomeFrom (G.form.toSimProfile s) h hh).1 =
        (G.form.outcomeFrom s h hh).1) ∧
    (G.IsSubgamePerfect s ↔ G.toSimultaneous.IsSubgamePerfect (G.form.toSimProfile s)) := by
  classical
  refine ⟨fun h hh => G.form.outcomeFrom_toSimProfile s hh, ?_⟩
  rw [ExtensiveGame.isSubgamePerfect_iff_outcomeFrom]
  constructor
  · intro hs h hh i hi t ht
    have hi' : i = G.form.player h := hi
    subst hi'
    let t' : Profile G.form.Strategy := fun j => G.form.ofSimStrategy (t j)
    have htt : G.form.toSimProfile t' = t := rfl
    have ht' : others t' (G.form.player h) = others s (G.form.player h) := by
      funext j
      have := congrFun ht j
      simp only [others_apply] at this ⊢
      change G.form.ofSimStrategy (t j) = s j
      rw [this]
      rfl
    have := hs h hh t' ht'
    rw [← htt]
    change G.pref _ ⟨_, _⟩ ⟨_, _⟩
    rw [G.form.outcomeFrom_toSimProfile' s hh.1, G.form.outcomeFrom_toSimProfile' t' hh.1]
    exact this
  · intro hs h hh t ht
    have := hs h hh (G.form.player h) rfl (G.form.toSimProfile t) (by
      funext j
      have := congrFun ht j
      simp only [others_apply] at this ⊢
      rw [ExtensiveGameForm.toSimProfile, ExtensiveGameForm.toSimProfile, this])
    change G.pref _ ⟨_, _⟩ ⟨_, _⟩ at this
    rw [G.form.outcomeFrom_toSimProfile' s hh.1, G.form.outcomeFrom_toSimProfile' t hh.1] at this
    exact this

/-! #### Exercise 103.3 [2]: Kuhn's theorem fails with simultaneous moves (Matching Pennies) -/

/-- The histories of Matching Pennies played once: the empty history and the one-vector
histories `[(a₁, a₂)]`. -/
abbrev mpTree : ExtensiveGameForm Unit (Bool × Bool) where
  H := {h | h.length ≤ 1}
  nil_mem := by simp
  mem_of_append_mem h h' hm := by
    change (h ++ h').length ≤ 1 at hm
    change h.length ≤ 1
    simp only [List.length_append] at hm
    omega
  player _ := ()

theorem mpTree_isFiniteTerminal (a : Bool × Bool) : mpTree.IsFiniteTerminal [a] :=
  ⟨by simp, fun b hb => by simp at hb⟩

theorem mpTree_nt_nil : mpTree.IsNonterminal [] := ⟨by simp, (true, true), by simp⟩

/-- Matching Pennies as a (one-stage) game form with simultaneous moves: both players move
after `∅`; player 1's component of `(a₁, a₂)` is `a₁`, player 2's is `a₂`. -/
abbrev mpForm : SimultaneousGameForm (Fin 2) (Bool × Bool) (fun _ => Bool) where
  form := mpTree
  players _ := Set.univ
  comp i a := if i = 0 then a.1 else a.2
  comp_inj _ a b _ _ hc := Prod.ext (by simpa using hc 0 trivial) (by simpa using hc 1 trivial)
  comp_prod h hh x _ := by
    refine ⟨(x 0 trivial, x 1 trivial), ?_, fun i _ => by fin_cases i <;> rfl⟩
    obtain ⟨a, ha⟩ := hh.2
    change (h ++ [a]).length ≤ 1 at ha
    change (h ++ [_]).length ≤ 1
    simp only [List.length_append, List.length_singleton] at ha ⊢
    omega

/-- Matching Pennies payoffs: player 1 wins (payoff `1`) if the pennies match, player 2 if they
differ. -/
def mpPay (i : Fin 2) : ActionSeq (Bool × Bool) → ℝ :=
  Sum.elim (fun h => match h with
    | [a] => if i = 0 then (if a.1 = a.2 then 1 else 0) else (if a.1 = a.2 then 0 else 1)
    | _ => 0) fun _ => 0

/-- Matching Pennies as a finite extensive game with simultaneous moves. -/
abbrev mpGame : SimultaneousGame (Fin 2) (Bool × Bool) (fun _ => Bool) where
  form := mpForm
  pref i := UtilityPref fun z => mpPay i z.1
  isPreference i := isPreference_of_represents (u := fun z => mpPay i z.1) fun _ _ => Iff.rfl

/-- **Exercise 103.3 [2]** (O&R, p. 103). Kuhn's theorem (Proposition 99.2) does not hold for
extensive games with simultaneous moves: Matching Pennies, played once, is a finite game with
simultaneous moves that has no subgame perfect equilibrium (at `∅` one of the players gains by
changing his penny). -/
theorem exercise_103_3_2 : mpTree.IsFinite ∧ ∀ s, ¬mpGame.IsSubgamePerfect s := by
  refine ⟨mpTree.isFinite_iff.mpr (List.finite_length_le _ 1), fun s hs => ?_⟩
  have hd := hs.noProfitableOneDeviation
  set a := mpForm.jointAct s [] mpTree_nt_nil with ha
  have hout : mpForm.outcomeFrom s [] mpTree.nil_mem =
      ⟨Sum.inl [a], mpTree_isFiniteTerminal a⟩ := by
    rw [mpForm.outcomeFrom_eq_append s mpTree_nt_nil]
    exact mpForm.outcomeFrom_of_isFiniteTerminal s (mpTree_isFiniteTerminal a)
  by_cases he : a.1 = a.2
  · have := hd [] mpTree_nt_nil 1 trivial (a.1, !a.2) (mpTree_isFiniteTerminal _).1
      fun j _ hj => by
        have : j = 0 := by fin_cases j <;> simp_all
        subst this
        change mpForm.comp 0 (a.1, !a.2) = mpForm.comp 0 a
        simp
    change mpPay 1 (mpForm.outcomeFrom s [(a.1, !a.2)] _).1 ≤
      mpPay 1 (mpForm.outcomeFrom s [] _).1 at this
    rw [hout, mpForm.outcomeFrom_of_isFiniteTerminal s (mpTree_isFiniteTerminal _)] at this
    norm_num [mpPay, he] at this
  · have := hd [] mpTree_nt_nil 0 trivial (a.2, a.2) (mpTree_isFiniteTerminal _).1
      fun j _ hj => by
        have : j = 1 := by fin_cases j <;> simp_all
        subst this
        change mpForm.comp 1 (a.2, a.2) = mpForm.comp 1 a
        simp
    change mpPay 0 (mpForm.outcomeFrom s [(a.2, a.2)] _).1 ≤
      mpPay 0 (mpForm.outcomeFrom s [] _).1 at this
    rw [hout, mpForm.outcomeFrom_of_isFiniteTerminal s (mpTree_isFiniteTerminal _)] at this
    norm_num [mpPay, he] at this

/-! #### Two-stage games: a choice by one player, then simultaneous moves -/

variable {Y Z : Type*}

/-- The histories of a two-stage game: a first move `y ∈ S`; after `y ∈ T` a second move, a
vector `z ∈ Z`. (Exercises 103.1, 103.2 and the cheap-talk game of §6.6.2.) -/
def twoStageH (S T : Set Y) : Set (List (Y ⊕ Z)) :=
  {h | h = [] ∨ (∃ y ∈ S, h = [Sum.inl y]) ∨ ∃ y ∈ T, ∃ z : Z, h = [Sum.inl y, Sum.inr z]}

theorem twoStageH_prefix {S T : Set Y} (hTS : T ⊆ S) (h h' : List (Y ⊕ Z))
    (hm : h ++ h' ∈ twoStageH S T) : h ∈ twoStageH S T := by
  rcases hm with e | ⟨y, hy, e⟩ | ⟨y, hy, z, e⟩
  · exact Or.inl (List.append_eq_nil_iff.mp e).1
  · rcases h with _ | ⟨x, t⟩
    · exact Or.inl rfl
    · simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at e
      obtain ⟨rfl, rfl, -⟩ := e
      exact Or.inr (Or.inl ⟨y, hy, rfl⟩)
  · rcases h with _ | ⟨x, _ | ⟨x₂, t⟩⟩
    · exact Or.inl rfl
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, -⟩ := e
      exact Or.inr (Or.inl ⟨y, hTS hy, rfl⟩)
    · simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at e
      obtain ⟨rfl, rfl, rfl, -⟩ := e
      exact Or.inr (Or.inr ⟨y, hy, z, rfl⟩)

/-- The history structure of a two-stage game. -/
abbrev twoStageTree (S T : Set Y) (hTS : T ⊆ S) : ExtensiveGameForm Unit (Y ⊕ Z) where
  H := twoStageH S T
  nil_mem := Or.inl rfl
  mem_of_append_mem := twoStageH_prefix hTS
  player _ := ()

theorem twoStageTree_mem_nil_append {S T : Set Y} (hTS : T ⊆ S) {a : Y ⊕ Z} :
    [] ++ [a] ∈ (twoStageTree S T hTS).H ↔ ∃ y ∈ S, a = Sum.inl y := by
  change [] ++ [a] ∈ twoStageH S T ↔ _
  simp [twoStageH, eq_comm]

theorem twoStageTree_mem_single_append {S T : Set Y} (hTS : T ⊆ S) {y : Y} {a : Y ⊕ Z} :
    [Sum.inl y] ++ [a] ∈ (twoStageTree S T hTS).H ↔ y ∈ T ∧ ∃ z, a = Sum.inr z := by
  constructor
  · rintro (e | ⟨y', _, e⟩ | ⟨y', hy', z, e⟩)
    · simp at e
    · simp at e
    · simp only [List.cons_append, List.nil_append, List.cons.injEq, Sum.inl.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      exact ⟨hy', z, rfl⟩
  · rintro ⟨hy, z, rfl⟩
    exact Or.inr (Or.inr ⟨y, hy, z, rfl⟩)

theorem twoStageTree_isNonterminal_cases {S T : Set Y} (hTS : T ⊆ S) {h : List (Y ⊕ Z)}
    (hh : (twoStageTree S T hTS).IsNonterminal h) :
    (h = [] ∧ S.Nonempty) ∨ ∃ y ∈ T, h = [Sum.inl y] := by
  obtain ⟨a, ha⟩ := ((twoStageTree S T hTS).isNonterminal_iff).mp hh
  rcases (twoStageTree S T hTS).mem_of_append_mem h [a] ha with e | ⟨y, hy, e⟩ | ⟨y, hy, z, e⟩
  · subst e
    obtain ⟨y, hy, -⟩ := (twoStageTree_mem_nil_append hTS).mp ha
    exact Or.inl ⟨rfl, y, hy⟩
  · subst e
    exact Or.inr ⟨y, ((twoStageTree_mem_single_append hTS).mp ha).1, rfl⟩
  · subst e
    rcases ha with e | ⟨_, _, e⟩ | ⟨_, _, _, e⟩ <;> simp at e

theorem twoStageTree_isNonterminal_iff {S T : Set Y} (hTS : T ⊆ S) [Nonempty Z]
    {h : List (Y ⊕ Z)} :
    (twoStageTree S T hTS).IsNonterminal h ↔ (h = [] ∧ S.Nonempty) ∨ ∃ y ∈ T, h = [Sum.inl y] := by
  refine ⟨twoStageTree_isNonterminal_cases hTS, fun hc => ?_⟩
  rw [ExtensiveGameForm.isNonterminal_iff]
  rcases hc with ⟨rfl, y, hy⟩ | ⟨y, hy, rfl⟩
  · exact ⟨Sum.inl y, (twoStageTree_mem_nil_append hTS).mpr ⟨y, hy, rfl⟩⟩
  · obtain ⟨z⟩ : Nonempty Z := inferInstance
    exact ⟨Sum.inr z, (twoStageTree_mem_single_append hTS).mpr ⟨hy, z, rfl⟩⟩

theorem twoStageTree_isFiniteTerminal_two {S T : Set Y} (hTS : T ⊆ S) {y : Y} (hy : y ∈ T)
    (z : Z) : (twoStageTree S T hTS).IsFiniteTerminal [Sum.inl y, Sum.inr z] := by
  refine ⟨Or.inr (Or.inr ⟨y, hy, z, rfl⟩), fun a ha => ?_⟩
  rcases ha with e | ⟨_, _, e⟩ | ⟨_, _, _, e⟩ <;> simp at e

theorem twoStageTree_isFiniteTerminal_one {S T : Set Y} (hTS : T ⊆ S) {y : Y} (hyS : y ∈ S)
    (hyT : y ∉ T) : (twoStageTree S T hTS).IsFiniteTerminal ([Sum.inl y] : List (Y ⊕ Z)) :=
  ⟨Or.inr (Or.inl ⟨y, hyS, rfl⟩), fun _ ha => hyT ((twoStageTree_mem_single_append hTS).mp ha).1⟩

theorem twoStageTree_hasFiniteHorizon (S T : Set Y) (hTS : T ⊆ S) :
    (twoStageTree S T hTS : ExtensiveGameForm Unit (Y ⊕ Z)).HasFiniteHorizon := by
  refine ⟨2, fun h hh => ?_⟩
  rcases hh with rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp

/-- A two-stage game form with simultaneous moves: player `p₀` chooses `y ∈ S` (his component
is `c₁ p₀ y`); after `y ∈ T` the players in `Q` move simultaneously, the vector `z ∈ Z` having
components `c₂ i z`. The hypotheses say that `c₁ p₀` is injective and that `Z` is the product of
the movers' components. -/
abbrev twoStageForm (S T : Set Y) (hTS : T ⊆ S) (p₀ : N) (Q : Set N) (c₁ : (i : N) → Y → B i)
    (c₂ : (i : N) → Z → B i) (hc₁ : ∀ y y', c₁ p₀ y = c₁ p₀ y' → y = y')
    (hc₂ : ∀ z z', (∀ i ∈ Q, c₂ i z = c₂ i z') → z = z')
    (hprod : ∀ x : (i : N) → i ∈ Q → B i, (∀ i (hi : i ∈ Q), ∃ z, c₂ i z = x i hi) →
      ∃ z, ∀ i (hi : i ∈ Q), c₂ i z = x i hi) :
    SimultaneousGameForm N (Y ⊕ Z) B where
  form := twoStageTree S T hTS
  players h := match h with
    | [] => {p₀}
    | _ => Q
  comp i a := Sum.elim (c₁ i) (c₂ i) a
  comp_inj h a b ha hb hc := by
    rcases (twoStageTree S T hTS).mem_of_append_mem h [a] ha with e | ⟨y, _, e⟩ | ⟨y, _, z, e⟩
    · subst e
      obtain ⟨y, _, rfl⟩ := (twoStageTree_mem_nil_append hTS).mp ha
      obtain ⟨y', _, rfl⟩ := (twoStageTree_mem_nil_append hTS).mp hb
      exact congrArg Sum.inl (hc₁ _ _ (hc p₀ rfl))
    · subst e
      obtain ⟨-, z, rfl⟩ := (twoStageTree_mem_single_append hTS).mp ha
      obtain ⟨-, z', rfl⟩ := (twoStageTree_mem_single_append hTS).mp hb
      exact congrArg Sum.inr (hc₂ _ _ hc)
    · subst e
      rcases ha with e | ⟨_, _, e⟩ | ⟨_, _, _, e⟩ <;> simp at e
  comp_prod h hh x hx := by
    rcases twoStageTree_isNonterminal_cases hTS hh with ⟨rfl, -⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨a, ha, e⟩ := hx p₀ rfl
      refine ⟨a, ha, fun i hi => ?_⟩
      have hi' : i = p₀ := hi
      subst hi'
      exact e
    · have hx' : ∀ i (hi : i ∈ Q), ∃ z, c₂ i z = x i hi := by
        intro i hi
        obtain ⟨a, ha, e⟩ := hx i hi
        obtain ⟨-, z, rfl⟩ := (twoStageTree_mem_single_append hTS).mp ha
        exact ⟨z, e⟩
      obtain ⟨z, hz⟩ := hprod x hx'
      exact ⟨Sum.inr z, (twoStageTree_mem_single_append hTS).mpr ⟨hy, z, rfl⟩, hz⟩

/-- The action of player `i` in a two-stage profile: `c₁ i y₀` at `∅`, `c₂ i (r y)` after
`y`. -/
def twoStageChoice (c₁ : (i : N) → Y → B i) (c₂ : (i : N) → Z → B i) (y₀ : Y) (r : Y → Z)
    (i : N) : List (Y ⊕ Z) → B i
  | [Sum.inl y] => c₂ i (r y)
  | _ => c₁ i y₀

/-- The two-stage profile in which `p₀` chooses `y₀` and the movers play `r y` after `y`. -/
def twoStageProfile {S T : Set Y} {hTS : T ⊆ S} {p₀ : N} {Q : Set N} {c₁ : (i : N) → Y → B i}
    {c₂ : (i : N) → Z → B i} {hc₁ : ∀ y y', c₁ p₀ y = c₁ p₀ y' → y = y'}
    {hc₂ : ∀ z z', (∀ i ∈ Q, c₂ i z = c₂ i z') → z = z'}
    {hprod : ∀ x : (i : N) → i ∈ Q → B i, (∀ i (hi : i ∈ Q), ∃ z, c₂ i z = x i hi) →
      ∃ z, ∀ i (hi : i ∈ Q), c₂ i z = x i hi} (y₀ : Y) (hy₀ : y₀ ∈ S) (r : Y → Z) :
    Profile (twoStageForm S T hTS p₀ Q c₁ c₂ hc₁ hc₂ hprod).Strategy := fun i g =>
  ⟨twoStageChoice c₁ c₂ y₀ r i g.1, by
    obtain ⟨h, hh, hi⟩ := g
    rcases twoStageTree_isNonterminal_cases hTS hh with ⟨rfl, -⟩ | ⟨y, hy, rfl⟩
    · have hi' : i = p₀ := hi
      subst hi'
      exact ⟨Sum.inl y₀, (twoStageTree_mem_nil_append hTS).mpr ⟨y₀, hy₀, rfl⟩, rfl⟩
    · exact ⟨Sum.inr (r y), (twoStageTree_mem_single_append hTS).mpr ⟨hy, _, rfl⟩, rfl⟩⟩

theorem twoStageProfile_jointAct_nil {S T : Set Y} {hTS : T ⊆ S} {p₀ : N} {Q : Set N}
    {c₁ : (i : N) → Y → B i} {c₂ : (i : N) → Z → B i} {hc₁ : ∀ y y', c₁ p₀ y = c₁ p₀ y' → y = y'}
    {hc₂ : ∀ z z', (∀ i ∈ Q, c₂ i z = c₂ i z') → z = z'}
    {hprod : ∀ x : (i : N) → i ∈ Q → B i, (∀ i (hi : i ∈ Q), ∃ z, c₂ i z = x i hi) →
      ∃ z, ∀ i (hi : i ∈ Q), c₂ i z = x i hi} (y₀ : Y) (hy₀ : y₀ ∈ S) (r : Y → Z)
    (hh : (twoStageForm S T hTS p₀ Q c₁ c₂ hc₁ hc₂ hprod).form.IsNonterminal []) :
    (twoStageForm S T hTS p₀ Q c₁ c₂ hc₁ hc₂ hprod).jointAct (twoStageProfile y₀ hy₀ r) [] hh =
      Sum.inl y₀ := by
  refine ((twoStageForm S T hTS p₀ Q c₁ c₂ hc₁ hc₂ hprod).eq_jointAct _ hh
    ((twoStageTree_mem_nil_append hTS).mpr ⟨y₀, hy₀, rfl⟩) fun i hi => ?_).symm
  have hi' : i = p₀ := hi
  subst hi'
  rfl

theorem twoStageProfile_jointAct_single {S T : Set Y} {hTS : T ⊆ S} {p₀ : N} {Q : Set N}
    {c₁ : (i : N) → Y → B i} {c₂ : (i : N) → Z → B i} {hc₁ : ∀ y y', c₁ p₀ y = c₁ p₀ y' → y = y'}
    {hc₂ : ∀ z z', (∀ i ∈ Q, c₂ i z = c₂ i z') → z = z'}
    {hprod : ∀ x : (i : N) → i ∈ Q → B i, (∀ i (hi : i ∈ Q), ∃ z, c₂ i z = x i hi) →
      ∃ z, ∀ i (hi : i ∈ Q), c₂ i z = x i hi} (y₀ : Y) (hy₀ : y₀ ∈ S) (r : Y → Z) {y : Y}
    (hy : y ∈ T)
    (hh : (twoStageForm S T hTS p₀ Q c₁ c₂ hc₁ hc₂ hprod).form.IsNonterminal [Sum.inl y]) :
    (twoStageForm S T hTS p₀ Q c₁ c₂ hc₁ hc₂ hprod).jointAct (twoStageProfile y₀ hy₀ r)
      [Sum.inl y] hh = Sum.inr (r y) :=
  ((twoStageForm S T hTS p₀ Q c₁ c₂ hc₁ hc₂ hprod).eq_jointAct _ hh
    ((twoStageTree_mem_single_append hTS).mpr ⟨hy, _, rfl⟩) fun _ _ => rfl).symm

/-! #### Exercise 103.2: Stop, or announce numbers -/

/-- The two-stage form of Exercise 103.2: player 1 chooses Stop (`false`) or Continue (`true`);
after Continue both players announce numbers `(m, n)` simultaneously. Each player's action is in
`Bool ⊕ ℕ`. -/
theorem exr103_2HTS : ({true} : Set Bool) ⊆ Set.univ := Set.subset_univ _

abbrev exr103_2Form : SimultaneousGameForm (Fin 2) (Bool ⊕ (ℕ × ℕ)) (fun _ => Bool ⊕ ℕ) :=
  twoStageForm Set.univ {true} exr103_2HTS 0 Set.univ (fun _ y => Sum.inl y)
    (fun i z => Sum.inr (if i = 0 then z.1 else z.2)) (fun _ _ e => Sum.inl_injective e)
    (fun z z' hc => Prod.ext (by simpa using hc 0 trivial) (by simpa using hc 1 trivial))
    (fun x hx => by
      obtain ⟨z₀, h₀⟩ := hx 0 trivial
      obtain ⟨z₁, h₁⟩ := hx 1 trivial
      refine ⟨(z₀.1, z₁.2), fun i _ => ?_⟩
      fin_cases i
      · simpa using h₀
      · simpa using h₁)

/-- The payoff (to both players) in Exercise 103.2: `1` after Stop, `mn` after Continue and the
announcements `(m, n)`. -/
def exr103_2Pay : List (Bool ⊕ (ℕ × ℕ)) → ℝ
  | [Sum.inl false] => 1
  | [Sum.inl true, Sum.inr p] => p.1 * p.2
  | _ => 0

/-- The game of Exercise 103.2. -/
abbrev exr103_2Game : SimultaneousGame (Fin 2) (Bool ⊕ (ℕ × ℕ)) (fun _ => Bool ⊕ ℕ) where
  form := exr103_2Form
  pref _ := UtilityPref fun z => Sum.elim exr103_2Pay (fun _ => 0) z.1
  isPreference _ := isPreference_of_represents
    (u := fun z : exr103_2Form.form.Terminal => Sum.elim exr103_2Pay (fun _ => 0) z.1)
    fun _ _ => Iff.rfl

theorem exr103_2_nt_nil : exr103_2Form.form.IsNonterminal [] :=
  (twoStageTree_isNonterminal_iff exr103_2HTS).mpr (Or.inl ⟨rfl, true, trivial⟩)

theorem exr103_2_nt_cont : exr103_2Form.form.IsNonterminal [Sum.inl true] :=
  (twoStageTree_isNonterminal_iff exr103_2HTS).mpr (Or.inr ⟨true, Set.mem_singleton true, rfl⟩)

theorem exr103_2_term2 (p : ℕ × ℕ) :
    exr103_2Form.form.IsFiniteTerminal [Sum.inl true, Sum.inr p] :=
  twoStageTree_isFiniteTerminal_two exr103_2HTS (Set.mem_singleton true) p

theorem exr103_2_stop_terminal : exr103_2Form.form.IsFiniteTerminal [Sum.inl false] :=
  twoStageTree_isFiniteTerminal_one exr103_2HTS trivial (by simp)

theorem exr103_2_outcome_two (s : Profile exr103_2Form.Strategy) (p : ℕ × ℕ)
    (hb : [Sum.inl true] ++ [Sum.inr p] ∈ exr103_2Form.form.H) :
    exr103_2Form.outcomeFrom s ([Sum.inl true] ++ [Sum.inr p]) hb =
      ⟨Sum.inl [Sum.inl true, Sum.inr p], exr103_2_term2 p⟩ :=
  exr103_2Form.outcomeFrom_of_isFiniteTerminal s (exr103_2_term2 p)

theorem exr103_2_outcome_stop (s : Profile exr103_2Form.Strategy)
    (hb : [] ++ [Sum.inl false] ∈ exr103_2Form.form.H) :
    exr103_2Form.outcomeFrom s ([] ++ [Sum.inl false]) hb =
      ⟨Sum.inl [Sum.inl false], exr103_2_stop_terminal⟩ :=
  exr103_2Form.outcomeFrom_of_isFiniteTerminal s exr103_2_stop_terminal

/-- The outcome after Continue: the announcements `(m, n)` end the game. -/
theorem exr103_2_outcome_cont (s : Profile exr103_2Form.Strategy) {p : ℕ × ℕ}
    (hp : exr103_2Form.jointAct s [Sum.inl true] exr103_2_nt_cont = Sum.inr p)
    (hb : [] ++ [Sum.inl true] ∈ exr103_2Form.form.H) :
    exr103_2Form.outcomeFrom s ([] ++ [Sum.inl true]) hb =
      ⟨Sum.inl [Sum.inl true, Sum.inr p], exr103_2_term2 p⟩ := by
  change exr103_2Form.outcomeFrom s [Sum.inl true] exr103_2_nt_cont.1 = _
  rw [exr103_2Form.outcomeFrom_eq_append' s exr103_2_nt_cont (exr103_2_term2 p).1 hp]
  exact exr103_2_outcome_two s p _

theorem exr103_2_jointAct_cont (s : Profile exr103_2Form.Strategy) :
    ∃ p : ℕ × ℕ, exr103_2Form.jointAct s [Sum.inl true] exr103_2_nt_cont = Sum.inr p := by
  obtain ⟨-, p, hp⟩ := (twoStageTree_mem_single_append exr103_2HTS).mp
    (exr103_2Form.jointAct_mem s _ exr103_2_nt_cont)
  exact ⟨p, hp⟩

theorem exr103_2_jointAct_nil (s : Profile exr103_2Form.Strategy) :
    ∃ y : Bool, exr103_2Form.jointAct s [] exr103_2_nt_nil = Sum.inl y := by
  obtain ⟨y, -, hy⟩ := (twoStageTree_mem_nil_append exr103_2HTS).mp
    (exr103_2Form.jointAct_mem s _ exr103_2_nt_nil)
  exact ⟨y, hy⟩

/-- **Exercise 103.2** (O&R, p. 103). In the game in which player 1 chooses Stop (payoffs
`(1, 1)`) or Continue, after which both announce nonnegative integers and each gets their
product, a profile is a subgame perfect equilibrium iff player 1 stops and both announce `0`
after Continue: in the subgame after Continue the only Nash equilibrium is `(0, 0)` (against
`n > 0` no announcement of player 1 is a best response). -/
theorem exercise_103_2 (s : Profile exr103_2Form.Strategy) :
    exr103_2Game.IsSubgamePerfect s ↔
      exr103_2Form.jointAct s [] exr103_2_nt_nil = Sum.inl false ∧
        exr103_2Form.jointAct s [Sum.inl true] exr103_2_nt_cont = Sum.inr (0, 0) := by
  obtain ⟨⟨m, n⟩, hp⟩ := exr103_2_jointAct_cont s
  have hcont : exr103_2Form.outcomeFrom s [Sum.inl true] exr103_2_nt_cont.1 =
      ⟨Sum.inl [Sum.inl true, Sum.inr (m, n)], exr103_2_term2 _⟩ :=
    exr103_2_outcome_cont s hp exr103_2_nt_cont.1
  constructor
  · intro hs
    have hd := hs.noProfitableOneDeviation
    have h0 := hd [Sum.inl true] exr103_2_nt_cont 0 trivial (Sum.inr (m + 1, n))
      (exr103_2_term2 _).1 fun j _ hj => by
        have : j = 1 := by fin_cases j <;> simp_all
        subst this
        rw [hp]
        rfl
    have h1 := hd [Sum.inl true] exr103_2_nt_cont 1 trivial (Sum.inr (m, n + 1))
      (exr103_2_term2 _).1 fun j _ hj => by
        have : j = 0 := by fin_cases j <;> simp_all
        subst this
        rw [hp]
        rfl
    change Sum.elim exr103_2Pay (fun _ => 0) (exr103_2Form.outcomeFrom s _ _).1 ≤
      Sum.elim exr103_2Pay (fun _ => 0) (exr103_2Form.outcomeFrom s _ _).1 at h0 h1
    rw [hcont, exr103_2_outcome_two] at h0 h1
    simp only [Sum.elim_inl, exr103_2Pay, Nat.cast_add, Nat.cast_one] at h0 h1
    have hn : n = 0 := by
      have : (n : ℝ) ≤ 0 := by nlinarith
      exact_mod_cast le_antisymm this (Nat.cast_nonneg n)
    have hm : m = 0 := by
      have : (m : ℝ) ≤ 0 := by nlinarith
      exact_mod_cast le_antisymm this (Nat.cast_nonneg m)
    subst hn hm
    refine ⟨?_, hp⟩
    obtain ⟨y, hy⟩ := exr103_2_jointAct_nil s
    rw [hy]
    cases y
    · rfl
    · exfalso
      have h2 := hd [] exr103_2_nt_nil 0 rfl (Sum.inl false) exr103_2_stop_terminal.1
        fun j hj hj0 => absurd hj hj0
      change Sum.elim exr103_2Pay (fun _ => 0) (exr103_2Form.outcomeFrom s _ _).1 ≤
        Sum.elim exr103_2Pay (fun _ => 0) (exr103_2Form.outcomeFrom s _ _).1 at h2
      rw [exr103_2Form.outcomeFrom_eq_append' s exr103_2_nt_nil exr103_2_nt_cont.1 hy,
        exr103_2_outcome_cont s hp, exr103_2_outcome_stop] at h2
      norm_num [exr103_2Pay] at h2
  · rintro ⟨h0, hc⟩
    refine (exr103_2Game.exercise_103_3_1
      (twoStageTree_hasFiniteHorizon _ _ exr103_2HTS) s).mpr ?_
    intro h hh i hi b hb hoth
    change Sum.elim exr103_2Pay (fun _ => 0) (exr103_2Form.outcomeFrom s _ _).1 ≤
      Sum.elim exr103_2Pay (fun _ => 0) (exr103_2Form.outcomeFrom s _ _).1
    rcases twoStageTree_isNonterminal_cases exr103_2HTS hh with ⟨rfl, -⟩ | ⟨y, hy, rfl⟩
    · rw [exr103_2Form.outcomeFrom_eq_append' s exr103_2_nt_nil exr103_2_stop_terminal.1 h0,
        exr103_2_outcome_stop]
      obtain ⟨y', -, rfl⟩ := (twoStageTree_mem_nil_append exr103_2HTS).mp hb
      cases y'
      · rw [exr103_2_outcome_stop]
      · rw [exr103_2_outcome_cont s hc]
        norm_num [exr103_2Pay]
    · have hyt : y = true := hy
      subst hyt
      obtain ⟨-, ⟨m', n'⟩, rfl⟩ := (twoStageTree_mem_single_append exr103_2HTS).mp hb
      rw [hcont, exr103_2_outcome_two]
      rw [hc] at hp
      cases hp
      simp only [Sum.elim_inl, exr103_2Pay, Nat.cast_zero, mul_zero]
      fin_cases i
      · have := hoth 1 trivial (by decide)
        rw [hc] at this
        simp at this
        simp [this]
      · have := hoth 0 trivial (by decide)
        rw [hc] at this
        simp at this
        simp [this]

/-- **Exercise 103.2** (O&R, p. 103): the game has a unique subgame perfect equilibrium (player
1 stops; `(0, 0)` after Continue), with outcome Stop and payoffs `(1, 1)`. -/
theorem exercise_103_2_unique : ∃! s, exr103_2Game.IsSubgamePerfect s := by
  let s₀ : Profile exr103_2Form.Strategy := twoStageProfile false trivial fun _ => (0, 0)
  have h₀ : exr103_2Form.jointAct s₀ [] exr103_2_nt_nil = Sum.inl false :=
    twoStageProfile_jointAct_nil _ _ _ _
  have h₁ : exr103_2Form.jointAct s₀ [Sum.inl true] exr103_2_nt_cont = Sum.inr (0, 0) :=
    twoStageProfile_jointAct_single _ _ _ (Set.mem_singleton true) _
  refine ⟨s₀, (exercise_103_2 s₀).mpr ⟨h₀, h₁⟩, fun t ht => ?_⟩
  obtain ⟨t₀, t₁⟩ := (exercise_103_2 t).mp ht
  refine exr103_2Form.profile_ext fun h hh => ?_
  rcases twoStageTree_isNonterminal_cases exr103_2HTS hh with ⟨rfl, -⟩ | ⟨y, hy, rfl⟩
  · exact t₀.trans h₀.symm
  · have hyt : y = true := hy
    subst hyt
    exact t₁.trans h₁.symm

/-! #### Cheap talk before Battle of the Sexes (§6.6.2, p. 114) -/

variable {M : Type*}

theorem cheapTalkHTS : (Set.univ : Set M) ⊆ Set.univ := Set.Subset.refl _

/-- The cheap-talk game form (O&R, §6.6.2, p. 114): player 1 sends a message `m ∈ M`, then the
players play BoS simultaneously (`true` = `B`, `false` = `S`). -/
abbrev cheapTalkForm (M : Type*) : SimultaneousGameForm (Fin 2) (M ⊕ (Bool × Bool))
    (fun _ => M ⊕ Bool) :=
  twoStageForm Set.univ Set.univ cheapTalkHTS 0 Set.univ (fun _ m => Sum.inl m)
    (fun i z => Sum.inr (if i = 0 then z.1 else z.2)) (fun _ _ e => Sum.inl_injective e)
    (fun z z' hc => Prod.ext (by simpa using hc 0 trivial) (by simpa using hc 1 trivial))
    (fun x hx => by
      obtain ⟨z₀, h₀⟩ := hx 0 trivial
      obtain ⟨z₁, h₁⟩ := hx 1 trivial
      refine ⟨(z₀.1, z₁.2), fun i _ => ?_⟩
      fin_cases i
      · simpa using h₀
      · simpa using h₁)

/-- BoS payoffs (O&R, Figure 16.1): `(B, B) ↦ (2, 1)`, `(S, S) ↦ (1, 2)`, otherwise `(0, 0)`. -/
def bosPay (i : Fin 2) (z : Bool × Bool) : ℝ :=
  if z.1 = z.2 then (if z.1 = (i = 0) then 2 else 1) else 0

/-- The payoffs of the cheap-talk game: only the outcome of BoS matters, not the message. -/
def cheapTalkPay (i : Fin 2) : List (M ⊕ (Bool × Bool)) → ℝ
  | [Sum.inl _, Sum.inr z] => bosPay i z
  | _ => 0

/-- The cheap-talk game: BoS preceded by a message of player 1, the players caring only about
the outcome of BoS. -/
abbrev cheapTalkGame (M : Type*) : SimultaneousGame (Fin 2) (M ⊕ (Bool × Bool))
    (fun _ => M ⊕ Bool) where
  form := cheapTalkForm M
  pref i := UtilityPref fun z => Sum.elim (cheapTalkPay i) (fun _ => 0) z.1
  isPreference i := isPreference_of_represents
    (u := fun z : (cheapTalkForm M).form.Terminal => Sum.elim (cheapTalkPay i) (fun _ => 0) z.1)
    fun _ _ => Iff.rfl

theorem cheapTalk_term2 (m : M) (z : Bool × Bool) :
    (cheapTalkForm M).form.IsFiniteTerminal [Sum.inl m, Sum.inr z] :=
  twoStageTree_isFiniteTerminal_two (cheapTalkHTS (M := M)) (Set.mem_univ m) z

theorem cheapTalk_nt_single (m : M) : (cheapTalkForm M).form.IsNonterminal [Sum.inl m] :=
  (twoStageTree_isNonterminal_iff (cheapTalkHTS (M := M))).mpr (Or.inr ⟨m, Set.mem_univ m, rfl⟩)

theorem cheapTalk_outcome_two (s : Profile (cheapTalkForm M).Strategy) (m : M) (z : Bool × Bool)
    (hb : [Sum.inl m] ++ [Sum.inr z] ∈ (cheapTalkForm M).form.H) :
    (cheapTalkForm M).outcomeFrom s ([Sum.inl m] ++ [Sum.inr z]) hb =
      ⟨Sum.inl [Sum.inl m, Sum.inr z], cheapTalk_term2 m z⟩ :=
  (cheapTalkForm M).outcomeFrom_of_isFiniteTerminal s (cheapTalk_term2 m z)

/-- The profile in which player 1 sends `m₀` and both players play `c` in BoS after every
message (player 2 ignores the message). -/
abbrev cheapTalkProfile (m₀ : M) (c : Bool) : Profile (cheapTalkForm M).Strategy :=
  twoStageProfile m₀ (Set.mem_univ m₀) fun _ => (c, c)

theorem cheapTalkProfile_single (m₀ : M) (c : Bool) (m : M) :
    (cheapTalkForm M).outcomeFrom (cheapTalkProfile m₀ c) [Sum.inl m] (cheapTalk_nt_single m).1 =
      ⟨Sum.inl [Sum.inl m, Sum.inr (c, c)], cheapTalk_term2 m (c, c)⟩ := by
  rw [(cheapTalkForm M).outcomeFrom_eq_append' _ (cheapTalk_nt_single m)
    (cheapTalk_term2 m (c, c)).1 (twoStageProfile_jointAct_single _ _ _ (Set.mem_univ m) _)]
  exact cheapTalk_outcome_two _ m _ _

/-- **Claim** (O&R, §6.6.2, p. 114; cheap talk). In BoS preceded by a message of player 1 from
any nonempty set `M`, for each of the two pure Nash equilibria `(c, c)` of BoS (`c = B` or
`c = S`) there is a subgame perfect equilibrium in which `(c, c)` is played: player 1 sends any
message `m₀` and both players play `c` after every message. In it player 2 completely ignores the
message (his action is the same after every message), and the outcome is `(m₀, (c, c))`. -/
theorem claim_6_6_n (m₀ : M) (c : Bool) :
    (cheapTalkGame M).IsSubgamePerfect (cheapTalkProfile m₀ c) ∧
      (∀ m m' : M, ((cheapTalkProfile m₀ c) 1 ⟨[Sum.inl m], cheapTalk_nt_single m, trivial⟩).1 =
        ((cheapTalkProfile m₀ c) 1 ⟨[Sum.inl m'], cheapTalk_nt_single m', trivial⟩).1) ∧
      ((cheapTalkForm M).outcome (cheapTalkProfile m₀ c)).1 =
        Sum.inl [Sum.inl m₀, Sum.inr (c, c)] := by
  have hnil : (cheapTalkForm M).form.IsNonterminal [] :=
    (twoStageTree_isNonterminal_iff (cheapTalkHTS (M := M))).mpr (Or.inl ⟨rfl, m₀, Set.mem_univ m₀⟩)
  have hout : (cheapTalkForm M).outcomeFrom (cheapTalkProfile m₀ c) [] hnil.1 =
      ⟨Sum.inl [Sum.inl m₀, Sum.inr (c, c)], cheapTalk_term2 m₀ (c, c)⟩ := by
    rw [(cheapTalkForm M).outcomeFrom_eq_append' _ hnil (cheapTalk_nt_single m₀).1
      (twoStageProfile_jointAct_nil _ _ _ _)]
    exact cheapTalkProfile_single m₀ c m₀
  refine ⟨?_, fun _ _ => rfl, congrArg Subtype.val hout⟩
  refine ((cheapTalkGame M).exercise_103_3_1
    (twoStageTree_hasFiniteHorizon _ _ (cheapTalkHTS (M := M))) _).mpr ?_
  intro h hh i hi b hb hoth
  change Sum.elim (cheapTalkPay i) (fun _ => 0) ((cheapTalkForm M).outcomeFrom _ _ _).1 ≤
    Sum.elim (cheapTalkPay i) (fun _ => 0) ((cheapTalkForm M).outcomeFrom _ _ _).1
  rcases twoStageTree_isNonterminal_cases (cheapTalkHTS (M := M)) hh with ⟨rfl, -⟩ | ⟨m, -, rfl⟩
  · obtain ⟨m, -, rfl⟩ := (twoStageTree_mem_nil_append (cheapTalkHTS (M := M))).mp hb
    change Sum.elim (cheapTalkPay i) (fun _ => 0)
      ((cheapTalkForm M).outcomeFrom _ [Sum.inl m] (cheapTalk_nt_single m).1).1 ≤
      Sum.elim (cheapTalkPay i) (fun _ => 0)
        ((cheapTalkForm M).outcomeFrom _ [] hnil.1).1
    rw [hout, cheapTalkProfile_single]
    simp [cheapTalkPay]
  · obtain ⟨-, z, rfl⟩ := (twoStageTree_mem_single_append (cheapTalkHTS (M := M))).mp hb
    rw [cheapTalk_outcome_two, cheapTalkProfile_single]
    have hj := twoStageProfile_jointAct_single (B := fun _ => M ⊕ Bool) m₀ (Set.mem_univ m₀)
      (fun _ => (c, c)) (Set.mem_univ m) (cheapTalk_nt_single m)
    obtain ⟨z₁, z₂⟩ := z
    simp only [Sum.elim_inl, cheapTalkPay]
    fin_cases i
    · have := hoth 1 trivial (by decide)
      rw [hj] at this
      have h2 : z₂ = c := by simpa using this
      subst h2
      cases z₁ <;> cases z₂ <;> simp [bosPay]
    · have := hoth 0 trivial (by decide)
      rw [hj] at this
      have h1 : z₁ = c := by simpa using this
      subst h1
      cases z₁ <;> cases z₂ <;> simp [bosPay]

/-- **Claim** (O&R, §6.6.2, p. 114): the cheap-talk game has subgame perfect equilibria in
which `(B, B)` is played and ones in which `(S, S)` is played (for any nonempty set of
messages). -/
theorem claim_6_6_n_both [Nonempty M] :
    (∃ s, (cheapTalkGame M).IsSubgamePerfect s ∧ ∃ m : M,
        ((cheapTalkForm M).outcome s).1 = Sum.inl [Sum.inl m, Sum.inr (true, true)]) ∧
      ∃ s, (cheapTalkGame M).IsSubgamePerfect s ∧ ∃ m : M,
        ((cheapTalkForm M).outcome s).1 = Sum.inl [Sum.inl m, Sum.inr (false, false)] := by
  obtain ⟨m⟩ : Nonempty M := inferInstance
  exact ⟨⟨_, (claim_6_6_n m true).1, m, (claim_6_6_n m true).2.2⟩,
    ⟨_, (claim_6_6_n m false).1, m, (claim_6_6_n m false).2.2⟩⟩

/-! #### Exercise 103.1: three players share a pie -/

/-- The divisions of the pie, `Δ = {x ∈ ℝ³ | x ≥ 0, x₁ + x₂ + x₃ = 1}`. -/
def pieDelta : Set (Fin 3 → ℝ) := {x | (∀ k, 0 ≤ x k) ∧ ∑ k, x k = 1}

theorem pieHTS : pieDelta ⊆ pieDelta := Set.Subset.refl _

/-- The game form of Exercise 103.1: player 1 (`0`) proposes a division `x ∈ Δ`, then players 2
and 3 (`1`, `2`) simultaneously say yes (`true`) or no (`false`). -/
abbrev pieForm : SimultaneousGameForm (Fin 3) ((Fin 3 → ℝ) ⊕ (Bool × Bool))
    (fun _ => (Fin 3 → ℝ) ⊕ Bool) :=
  twoStageForm pieDelta pieDelta pieHTS 0 {1, 2} (fun _ x => Sum.inl x)
    (fun i z => Sum.inr (if i = 1 then z.1 else z.2)) (fun _ _ e => Sum.inl_injective e)
    (fun z z' hc => Prod.ext (by simpa using hc 1 (by simp)) (by simpa using hc 2 (by simp)))
    (fun x hx => by
      obtain ⟨z₁, h₁⟩ := hx 1 (by simp)
      obtain ⟨z₂, h₂⟩ := hx 2 (by simp)
      refine ⟨(z₁.1, z₂.2), fun i hi => ?_⟩
      rcases hi with rfl | rfl
      · simpa using h₁
      · simpa using h₂)

/-- The payoffs of Exercise 103.1: each player's share if both responders say yes, `0`
otherwise. -/
def piePay (i : Fin 3) : List ((Fin 3 → ℝ) ⊕ (Bool × Bool)) → ℝ
  | [Sum.inl x, Sum.inr z] => if z = (true, true) then x i else 0
  | _ => 0

/-- The game of Exercise 103.1 (each player prefers more of the pie to less). -/
abbrev pieGame : SimultaneousGame (Fin 3) ((Fin 3 → ℝ) ⊕ (Bool × Bool))
    (fun _ => (Fin 3 → ℝ) ⊕ Bool) where
  form := pieForm
  pref i := UtilityPref fun z => Sum.elim (piePay i) (fun _ => 0) z.1
  isPreference i := isPreference_of_represents
    (u := fun z : pieForm.form.Terminal => Sum.elim (piePay i) (fun _ => 0) z.1)
    fun _ _ => Iff.rfl

/-- The Nash equilibria `(r₂, r₃)` of the responders' simultaneous game after the proposal `x`:
`(yes, yes)` and `(no, no)` always, `(yes, no)` iff `x₃ = 0`, `(no, yes)` iff `x₂ = 0`. -/
def PieResponseNE (x : Fin 3 → ℝ) (p : Bool × Bool) : Prop :=
  p.1 = p.2 ∨ (p = (true, false) ∧ x 2 = 0) ∨ (p = (false, true) ∧ x 1 = 0)

theorem pieDelta_e0 : (![1, 0, 0] : Fin 3 → ℝ) ∈ pieDelta :=
  ⟨fun k => by fin_cases k <;> simp, by simp [Fin.sum_univ_three]⟩

theorem pie_nt_nil : pieForm.form.IsNonterminal [] :=
  (twoStageTree_isNonterminal_iff pieHTS).mpr (Or.inl ⟨rfl, _, pieDelta_e0⟩)

theorem pie_nt_single {x : Fin 3 → ℝ} (hx : x ∈ pieDelta) :
    pieForm.form.IsNonterminal [Sum.inl x] :=
  (twoStageTree_isNonterminal_iff pieHTS).mpr (Or.inr ⟨x, hx, rfl⟩)

theorem pie_term2 {x : Fin 3 → ℝ} (hx : x ∈ pieDelta) (z : Bool × Bool) :
    pieForm.form.IsFiniteTerminal [Sum.inl x, Sum.inr z] :=
  twoStageTree_isFiniteTerminal_two pieHTS hx z

theorem pie_outcome_two (s : Profile pieForm.Strategy) {x : Fin 3 → ℝ} (hx : x ∈ pieDelta)
    (z : Bool × Bool) (hb : [Sum.inl x] ++ [Sum.inr z] ∈ pieForm.form.H) :
    pieForm.outcomeFrom s ([Sum.inl x] ++ [Sum.inr z]) hb =
      ⟨Sum.inl [Sum.inl x, Sum.inr z], pie_term2 hx z⟩ :=
  pieForm.outcomeFrom_of_isFiniteTerminal s (pie_term2 hx z)

theorem pie_outcome_single (s : Profile pieForm.Strategy) {x : Fin 3 → ℝ} (hx : x ∈ pieDelta)
    {z : Bool × Bool} (hz : pieForm.jointAct s [Sum.inl x] (pie_nt_single hx) = Sum.inr z)
    (hh : [] ++ [Sum.inl x] ∈ pieForm.form.H) :
    pieForm.outcomeFrom s ([] ++ [Sum.inl x]) hh =
      ⟨Sum.inl [Sum.inl x, Sum.inr z], pie_term2 hx z⟩ := by
  change pieForm.outcomeFrom s [Sum.inl x] (pie_nt_single hx).1 = _
  rw [pieForm.outcomeFrom_eq_append' s (pie_nt_single hx) (pie_term2 hx z).1 hz]
  exact pie_outcome_two s hx z _

/-- Every profile of Exercise 103.1 is described by a proposal `x₀` and responses `r x`. -/
theorem pie_exists_offer_resp (s : Profile pieForm.Strategy) :
    ∃ x₀ ∈ pieDelta, ∃ r : (Fin 3 → ℝ) → Bool × Bool,
      pieForm.jointAct s [] pie_nt_nil = Sum.inl x₀ ∧
        ∀ x (hx : x ∈ pieDelta),
          pieForm.jointAct s [Sum.inl x] (pie_nt_single hx) = Sum.inr (r x) := by
  classical
  obtain ⟨x₀, hx₀, h₀⟩ := (twoStageTree_mem_nil_append pieHTS).mp
    (pieForm.jointAct_mem s _ pie_nt_nil)
  have hz : ∀ x (hx : x ∈ pieDelta), ∃ z : Bool × Bool,
      pieForm.jointAct s [Sum.inl x] (pie_nt_single hx) = Sum.inr z := fun x hx =>
    ((twoStageTree_mem_single_append pieHTS).mp (pieForm.jointAct_mem s _ (pie_nt_single hx))).2
  refine ⟨x₀, hx₀, fun x => if hx : x ∈ pieDelta then (hz x hx).choose else (false, false),
    h₀, fun x hx => ?_⟩
  simp only [hx, ↓reduceDIte]
  exact (hz x hx).choose_spec

/-- A responder's payoff cannot rise by changing his own answer when the answers form a Nash
equilibrium of the responders' game. -/
theorem pie_response_le {x : Fin 3 → ℝ} (hx : x ∈ pieDelta) {p z : Bool × Bool}
    (hp : PieResponseNE x p) (i : Fin 3) (hi : i = 1 ∧ z.2 = p.2 ∨ i = 2 ∧ z.1 = p.1) :
    (if z = (true, true) then x i else 0) ≤ (if p = (true, true) then x i else 0) := by
  have h0 := hx.1 i
  rcases z with ⟨_ | _, _ | _⟩ <;> rcases p with ⟨_ | _, _ | _⟩ <;>
    rcases hi with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ <;> simp_all [PieResponseNE]

/-- **Exercise 103.1** (O&R, p. 103). In the three-player pie game (player 1 proposes a
division `x ∈ Δ`, players 2 and 3 accept or reject simultaneously, the division is implemented
iff both accept, otherwise nobody gets anything), a profile with proposal `x₀` and responses
`r x` is a subgame perfect equilibrium iff (i) after every proposal the responses are a Nash
equilibrium of the responders' game (`PieResponseNE`: both yes, both no, or a lone "yes" by a
responder whose rival gets `0`) and (ii) `x₀` maximises player 1's payoff given the responses. -/
theorem exercise_103_1 (s : Profile pieForm.Strategy) {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ pieDelta)
    {r : (Fin 3 → ℝ) → Bool × Bool} (h₀ : pieForm.jointAct s [] pie_nt_nil = Sum.inl x₀)
    (hr : ∀ x (hx : x ∈ pieDelta),
      pieForm.jointAct s [Sum.inl x] (pie_nt_single hx) = Sum.inr (r x)) :
    pieGame.IsSubgamePerfect s ↔
      (∀ x ∈ pieDelta, PieResponseNE x (r x)) ∧
        ∀ x ∈ pieDelta, (if r x = (true, true) then x 0 else 0) ≤
          (if r x₀ = (true, true) then x₀ 0 else 0) := by
  have hout0 : pieForm.outcomeFrom s [] pie_nt_nil.1 =
      ⟨Sum.inl [Sum.inl x₀, Sum.inr (r x₀)], pie_term2 hx₀ _⟩ := by
    rw [pieForm.outcomeFrom_eq_append' s pie_nt_nil (pie_nt_single hx₀).1 h₀]
    exact pie_outcome_single s hx₀ (hr x₀ hx₀) _
  constructor
  · intro hs
    have hd := hs.noProfitableOneDeviation
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rcases hrx : r x with ⟨_ | _, _ | _⟩
      · exact Or.inl rfl
      · -- (no, yes): player 2 could say yes
        refine Or.inr (Or.inr ⟨rfl, ?_⟩)
        have := hd [Sum.inl x] (pie_nt_single hx) 1 (by simp) (Sum.inr (true, true))
          (pie_term2 hx _).1 fun j hj hj1 => by
            have : j = 2 := by
              rcases hj with rfl | rfl
              · exact absurd rfl hj1
              · rfl
            subst this
            rw [hr x hx, hrx]
            rfl
        change Sum.elim (piePay 1) (fun _ => 0) (pieForm.outcomeFrom s _ _).1 ≤
          Sum.elim (piePay 1) (fun _ => 0) (pieForm.outcomeFrom s _ _).1 at this
        rw [pie_outcome_two s hx, pieForm.outcomeFrom_eq_append' s (pie_nt_single hx)
          (pie_term2 hx _).1 (hr x hx), pie_outcome_two s hx] at this
        simp only [Sum.elim_inl, piePay, hrx, ↓reduceIte] at this
        norm_num at this
        exact le_antisymm this (hx.1 1)
      · -- (yes, no): player 3 could say yes
        refine Or.inr (Or.inl ⟨rfl, ?_⟩)
        have := hd [Sum.inl x] (pie_nt_single hx) 2 (by simp) (Sum.inr (true, true))
          (pie_term2 hx _).1 fun j hj hj2 => by
            have : j = 1 := by
              rcases hj with rfl | rfl
              · rfl
              · exact absurd rfl hj2
            subst this
            rw [hr x hx, hrx]
            rfl
        change Sum.elim (piePay 2) (fun _ => 0) (pieForm.outcomeFrom s _ _).1 ≤
          Sum.elim (piePay 2) (fun _ => 0) (pieForm.outcomeFrom s _ _).1 at this
        rw [pie_outcome_two s hx, pieForm.outcomeFrom_eq_append' s (pie_nt_single hx)
          (pie_term2 hx _).1 (hr x hx), pie_outcome_two s hx] at this
        simp only [Sum.elim_inl, piePay, hrx, ↓reduceIte] at this
        norm_num at this
        exact le_antisymm this (hx.1 2)
      · exact Or.inl rfl
    · have := hd [] pie_nt_nil 0 rfl (Sum.inl x) (pie_nt_single hx).1
        fun j hj hj0 => absurd hj hj0
      change Sum.elim (piePay 0) (fun _ => 0) (pieForm.outcomeFrom s _ _).1 ≤
        Sum.elim (piePay 0) (fun _ => 0) (pieForm.outcomeFrom s _ _).1 at this
      rw [pie_outcome_single s hx (hr x hx), hout0] at this
      simpa only [Sum.elim_inl, piePay] using this
  · rintro ⟨hne, hopt⟩
    refine (pieGame.exercise_103_3_1 (twoStageTree_hasFiniteHorizon _ _ pieHTS) s).mpr ?_
    intro h hh i hi b hb hoth
    rcases twoStageTree_isNonterminal_cases pieHTS hh with ⟨rfl, -⟩ | ⟨x, hx, rfl⟩
    · have hi0 : i = 0 := hi
      subst hi0
      obtain ⟨x, hx, rfl⟩ := (twoStageTree_mem_nil_append pieHTS).mp hb
      change Sum.elim (piePay 0) (fun _ => 0) (pieForm.outcomeFrom s _ _).1 ≤
        Sum.elim (piePay 0) (fun _ => 0) (pieForm.outcomeFrom s _ _).1
      rw [pie_outcome_single s hx (hr x hx), hout0]
      simpa only [Sum.elim_inl, piePay] using hopt x hx
    · obtain ⟨-, z, rfl⟩ := (twoStageTree_mem_single_append pieHTS).mp hb
      change Sum.elim (piePay i) (fun _ => 0) (pieForm.outcomeFrom s _ _).1 ≤
        Sum.elim (piePay i) (fun _ => 0) (pieForm.outcomeFrom s _ _).1
      rw [pie_outcome_two s hx, pieForm.outcomeFrom_eq_append' s (pie_nt_single hx)
        (pie_term2 hx _).1 (hr x hx), pie_outcome_two s hx]
      simp only [Sum.elim_inl, piePay]
      refine pie_response_le hx (hne x hx) i ?_
      rcases hi with rfl | rfl
      · have := hoth 2 (by simp) (by decide)
        rw [hr x hx] at this
        exact Or.inl ⟨rfl, by simpa using this⟩
      · have := hoth 1 (by simp) (by decide)
        rw [hr x hx] at this
        exact Or.inr ⟨rfl, by simpa using this⟩

/-- **Exercise 103.1** (O&R, p. 103): the subgame perfect equilibrium outcomes. Every division
`x* ∈ Δ` is the (accepted) outcome of some subgame perfect equilibrium (the responders accept
`x*` and reject every other proposal), and disagreement is also a subgame perfect equilibrium
outcome (the responders reject every proposal). -/
theorem exercise_103_1_outcomes :
    (∀ x ∈ pieDelta, ∃ s, pieGame.IsSubgamePerfect s ∧
      (pieForm.outcome s).1 = Sum.inl [Sum.inl x, Sum.inr (true, true)]) ∧
    ∃ s, pieGame.IsSubgamePerfect s ∧
      (pieForm.outcome s).1 = Sum.inl [Sum.inl ![1, 0, 0], Sum.inr (false, false)] := by
  classical
  constructor
  · intro x hx
    let r : (Fin 3 → ℝ) → Bool × Bool := fun y => if y = x then (true, true) else (false, false)
    let s : Profile pieForm.Strategy := twoStageProfile x hx r
    have h₀ : pieForm.jointAct s [] pie_nt_nil = Sum.inl x := twoStageProfile_jointAct_nil _ _ _ _
    have hr : ∀ y (hy : y ∈ pieDelta),
        pieForm.jointAct s [Sum.inl y] (pie_nt_single hy) = Sum.inr (r y) := fun y hy =>
      twoStageProfile_jointAct_single _ _ _ hy _
    refine ⟨s, (exercise_103_1 s hx h₀ hr).mpr ⟨fun y _ => ?_, fun y _ => ?_⟩, ?_⟩
    · left
      simp only [r]
      split_ifs <;> rfl
    · have hrx : r x = (true, true) := by simp [r]
      by_cases hyx : y = x
      · subst hyx
        exact le_rfl
      · have hry : r y = (false, false) := by simp [r, hyx]
        simp only [hrx, hry, ↓reduceIte]
        simpa using hx.1 0
    · change (pieForm.outcomeFrom s [] pie_nt_nil.1).1 = _
      rw [pieForm.outcomeFrom_eq_append' s pie_nt_nil (pie_nt_single hx).1 h₀,
        pie_outcome_single s hx (hr x hx)]
      simp [r]
  · let s : Profile pieForm.Strategy := twoStageProfile ![1, 0, 0] pieDelta_e0
      fun _ => (false, false)
    have h₀ : pieForm.jointAct s [] pie_nt_nil = Sum.inl ![1, 0, 0] :=
      twoStageProfile_jointAct_nil _ _ _ _
    have hr : ∀ y (hy : y ∈ pieDelta),
        pieForm.jointAct s [Sum.inl y] (pie_nt_single hy) = Sum.inr (false, false) :=
      fun y hy => twoStageProfile_jointAct_single _ _ _ hy _
    refine ⟨s, (exercise_103_1 s pieDelta_e0 h₀ hr).mpr
      ⟨fun _ _ => Or.inl rfl, fun _ _ => by simp⟩, ?_⟩
    change (pieForm.outcomeFrom s [] pie_nt_nil.1).1 = _
    rw [pieForm.outcomeFrom_eq_append' s pie_nt_nil (pie_nt_single pieDelta_e0).1 h₀,
      pie_outcome_single s pieDelta_e0 (hr _ pieDelta_e0)]

/-! ### §6.4: the interpretation of a strategy (Figure 104.1) -/

/-- The payoffs of Figure 104.1 (Figure 93.1 with numbers) by outcome label: `(A, C, E) ↦ (0, 0)`,
`(A, C, F) ↦ (1, 2)`, `(A, D) ↦ (0, 1)`, `B ↦ (2, 1)`. -/
def fig104_1Pay (i : Fin 2) (l : Fin 4) : ℝ :=
  (![![0, 0], ![1, 2], ![0, 1], ![2, 1]] : Fin 4 → Fin 2 → ℝ) l i

/-- The game of Figure 104.1. -/
abbrev fig104_1Game : ExtensiveGame (Fin 2) (Fin 6) :=
  fig93_1Game (fun i a b => fig104_1Pay i b ≤ fig104_1Pay i a)
    fun i => isPreference_of_represents (u := fig104_1Pay i) fun _ _ => Iff.rfl

/-- **Claim** (O&R, §6.4, p. 103). A strategy is not a plan of action: in Figure 104.1 a
strategy of player 1 specifies her action after `(A, C)` even if it chooses `B` at the start
(`BE ≠ BF`), although `BE` and `BF` lead to the same outcome against every strategy of
player 2. -/
theorem claim_6_4_a :
    fig93_1Strat1 false true ≠ fig93_1Strat1 false false ∧
      ∀ c, fig104_1Game.form.outcome (prof2 (fig93_1Strat1 false true) (fig93_1Strat2 c)) =
        fig104_1Game.form.outcome (prof2 (fig93_1Strat1 false false) (fig93_1Strat2 c)) := by
  refine ⟨claim_6_1_i.2.2.1, fun c => ?_⟩
  change fig93_1Form.outcome _ = fig93_1Form.outcome _
  rw [fig93_1_outcome, fig93_1_outcome]
  rfl

/-- **Claim** (O&R, §6.4, p. 104). In Figure 104.1 player 1 strictly prefers the history `B` to
every terminal history that can result when she chooses `A` (`2 > 0, 1, 0`): whatever the
strategies, the outcome of a strategy beginning with `B` is strictly better for her than that
of any strategy beginning with `A`. (So player 2 cannot rationalise a choice of `A` within the
game: verbal.) -/
theorem claim_6_4_c (y c y' c' : Bool) :
    Strict (fig104_1Game.strategicForm.pref 0)
      (prof2 (fig93_1Strat1 false y') (fig93_1Strat2 c'))
      (prof2 (fig93_1Strat1 true y) (fig93_1Strat2 c)) := by
  unfold Strict
  rw [fig93_1_pref_iff, fig93_1_pref_iff]
  cases y <;> cases c <;> norm_num [fig96_1Table, fig104_1Pay]

end OR.PerfectInformation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two notable finite horizon games (O&R §6.5, pp. 105-108)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 6, §6.5 "Two Notable Finite Horizon
Games": §6.5.1 the chain-store game, §6.5.2 the centipede game, and Exercise 108.1.

## The centipede game (§6.5.2)

`centipedeForm T` is the game form of p. 107 for any horizon `T`: actions `Bool` (`true` = `C`
continue, `false` = `S` stop), histories `C(t) = replicate t true` (`t ≤ T`) and
`S(m + 1) = replicate m true ++ [false]` (`m < T`), player `centipedeMover t` (player `0` = the
book's player 1 for even `t`, player `1` = the book's player 2 for odd `t`) after `C(t)`.
`centC T` and `centS T m` (the book's `S(m + 1)`) are its terminal histories. The book specifies
the preferences only by ranked triples, so the centipede game is a FAMILY:
`IsCentipedePref T pref` collects the printed strict rankings, and `centipedeGame T pref hp`
is any member. `centipedePayGame T` is the member with the payoffs of Figure 107.1 extended to
every even `T` (`figure_107_1`, `centipedePay_isCentipedePref`). For every member with `T` even
and `T ≥ 2`:
* `claim_6_5_h`: the unique subgame perfect equilibrium is "stop always" (through the finite
  bridge: `bridge_isSubgamePerfect_iff_oneDeviation`, `bridge_act_eq_of_strict`);
* `claim_6_5_i`: every Nash equilibrium has outcome `S(1)` and player 2 stops in period 2;
* `claim_6_5_j`: a profile is a Nash equilibrium iff player 1 stops in period 1 and player 2
  stops in period 2;
* `claim_6_5_k`: the reduced strategic form (Definition 95.1, any choice of representatives)
  has a unique Nash equilibrium.
The general tool is `centipede_outcomeFrom_spec`: the terminal history reached from `C(m)` is
`S(q + 1)` for the first `q ≥ m` at which the mover stops, or `C(T)`.

## Exercise 108.1

`IsEpsEquilibrium u ε a` (no player gains more than `ε` by a unilateral change). The book gives
payoffs only for `T = 6`; we use the extension of Figure 107.1 in which the stopper at `S(t)`
gets `t` and the other player `max(t - 2, 0)`, with `C(T) = (T, T - 1)` (a departure, recorded).
`exercise_108_1`: for every `k ≥ 1` and `ε > 0` there is an even `T ≥ k` such that the strategic
form with payoffs divided by `T` has an `ε`-equilibrium whose first stop is in period `k`
(`exercise_108_1_of_le`: every even `T ≥ max(k, 3/ε)` works).

## The chain-store game (§6.5.1)

The book writes histories as sequences of per-period outcomes `Q = {Out, (In, C), (In, F)}`;
histories are sequences of ACTIONS, so we flatten: `Out ↦ [false]`, `(In, c) ↦ [true, c]`
(`true` = `C`). `chainStoreFlatten q` flattens a list `q : List (Option Bool)` of per-period
outcomes (`none` = `Out`, `some c` = `(In, c)`). `chainStorePos h` is (completed periods,
pending `In`), `chainStoreForm K` the game form, with players `Option (Fin K)` (`none` = `CS`,
`some k` = the book's player `k + 1`). Payoffs: the chain-store's is the sum of its Figure
105.1 payoffs over the cities; player `k`'s preferences are not stated in the book, and we take
its Figure 105.1 payoff in its own city (a departure, recorded).
* `claim_6_5_b_histories`, `claim_6_5_b_player`, `claim_6_5_b_payoff`, `figure_105_1`: the
  printed histories, player function and payoffs;
* `claim_6_5_c`: every terminal history whose outcome in every period is `Out` or `(In, C)` is
  a Nash equilibrium outcome;
* `claim_6_5_d`: in a Nash equilibrium in which player `k` stays out, the chain-store's
  strategy fights if `k` enters;
* `claim_6_5_e`: the unique subgame perfect equilibrium is "every challenger enters, the
  chain-store always cooperates".

Tools: `chainStore_value_le`/`chainStore_value_ge` bound a player's payoff from any history by
backward induction over the state `(completed periods, pending entry)`;
`chainStore_outcome_of_follow` computes the outcome of a profile following given per-period
outcomes; general path lemmas `outcome_eq_outcomeFrom_of_acts`, `acts_of_prefix_outcome`.

Verbal: claims 6_5_a (time is a descriptive device), 6_5_f (reputation), 6_5_l (beliefs).
-/

namespace OR.PerfectInformation

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function

variable {N A : Type*}

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A)

/-- If along the finite history `h` every action is the one `t` prescribes, the terminal history
reached by `t` from `∅` is the one reached from `h`. -/
theorem outcome_eq_outcomeFrom_of_acts (t : Profile F.Strategy) {h : List A} (hh : h ∈ F.H)
    (hact : ∀ j (hj : j < h.length),
      ∃ hn : F.IsNonterminal (h.take j), F.act t (h.take j) hn = h[j]) :
    F.outcome t = F.outcomeFrom t h hh := by
  have key : ∀ m, m ≤ h.length → F.outcomeFrom t (h.take (h.length - m))
      (F.mem_of_prefix_mem (List.take_prefix _ _) hh) = F.outcomeFrom t h hh := by
    intro m
    induction m with
    | zero => intro _; exact F.outcomeFrom_congr t (by simp) _ _
    | succ m ih =>
      intro hm
      obtain ⟨hn, he⟩ := hact (h.length - (m + 1)) (by omega)
      rw [F.outcomeFrom_eq_append_act t hn, ← ih (by omega)]
      refine F.outcomeFrom_congr t ?_ _ _
      have e : h.length - m = h.length - (m + 1) + 1 := by omega
      rw [he, e, List.take_succ_eq_append_getElem (by omega)]
  have := key h.length le_rfl
  simp only [Nat.sub_self, List.take_zero] at this
  exact this

theorem act_congr_hist (s : Profile F.Strategy) {h h' : List A} (e : h = h')
    (hh : F.IsNonterminal h) (hh' : F.IsNonterminal h') : F.act s h hh = F.act s h' hh' := by
  subst e
  rfl

/-- On the path: if the finite history `h` is an initial segment of the (finite) outcome `z` of
`s`, each action along `h` is the one `s` prescribes. -/
theorem acts_of_prefix_outcome (s : Profile F.Strategy) {h z : List A}
    (hz : (F.outcome s).1 = Sum.inl z) (hp : h <+: z) :
    ∀ j (hj : j < h.length), ∃ hn : F.IsNonterminal (h.take j), F.act s (h.take j) hn = h[j] := by
  have ho := (F.definition_93_1_outcome s (F.outcome s)).mpr rfl
  rw [hz] at ho
  obtain ⟨w, rfl⟩ := hp
  intro j hj
  have e1 : (h ++ w).take j = h.take j := List.take_append_of_le_length hj.le
  obtain ⟨hn, he⟩ := ho j (by simp; omega)
  refine ⟨e1 ▸ hn, ?_⟩
  rw [F.act_congr_hist s e1.symm _ hn, he]
  simp [List.getElem_append_left hj]

/-- The action at `h` is the one `sᵢ` prescribes, for any name `i` of the mover. -/
theorem act_eq_strat (s : Profile F.Strategy) {h : List A} (hh : F.IsNonterminal h) {i : N}
    (hp : F.player h = i) : F.act s h hh = (s i ⟨h, hh, hp⟩).1 := by
  subst hp
  rfl

end ExtensiveGameForm

/-! ### The centipede game (§6.5.2): game form -/

/-- The mover after `C(t)`: player `0` (the book's player 1) if `t` is even, player `1` (the
book's player 2) if `t` is odd (O&R, p. 107). -/
def centipedeMover (t : ℕ) : Fin 2 := if t % 2 = 0 then 0 else 1

theorem centipedeMover_succ_ne (t : ℕ) : centipedeMover (t + 1) ≠ centipedeMover t := by
  unfold centipedeMover
  split_ifs with h1 h2 h2 <;> omega

theorem centipedeMover_add_two (t : ℕ) : centipedeMover (t + 2) = centipedeMover t := by
  unfold centipedeMover
  have : (t + 2) % 2 = t % 2 := by omega
  rw [this]

theorem centipedeMover_eq_zero_iff (t : ℕ) : centipedeMover t = 0 ↔ t % 2 = 0 := by
  unfold centipedeMover
  split_ifs with h <;> simp [h]

theorem centipedeMover_eq_one_iff (t : ℕ) : centipedeMover t = 1 ↔ t % 2 = 1 := by
  unfold centipedeMover
  split_ifs with h <;> simp <;> omega

/-- **Claim** (O&R, §6.5.2, p. 107). The game form of the centipede game with horizon `T`:
actions `true` (= `C`, continue) and `false` (= `S`, stop); the histories are
`C(t) = (C, …, C)` of length `t ≤ T` and `S(t) = (C, …, C, S)` of length `t ≤ T`, i.e. the
lists of length at most `T` all of whose entries except the last are `C`; the mover after
`C(t)` is `centipedeMover t`. -/
def centipedeForm (T : ℕ) : ExtensiveGameForm (Fin 2) Bool where
  H := {h | h.length ≤ T ∧ ∀ b ∈ h.dropLast, b = true}
  nil_mem := by simp
  mem_of_append_mem h h' hm := by
    obtain ⟨hl, hd⟩ := hm
    refine ⟨by simp only [List.length_append] at hl; omega, fun b hb => ?_⟩
    by_cases h0 : h' = []
    · subst h0
      exact hd b (by simpa using hb)
    · exact hd b (by
        rw [List.dropLast_append_of_ne_nil h0]
        exact List.mem_append_left _ (List.dropLast_subset _ hb))
  player h := centipedeMover h.length

variable {T : ℕ}

theorem centipede_mem_iff {h : List Bool} :
    h ∈ (centipedeForm T).H ↔ h.length ≤ T ∧ ∀ b ∈ h.dropLast, b = true :=
  Iff.rfl

theorem centipede_mem_append_singleton {h : List Bool} {a : Bool} :
    h ++ [a] ∈ (centipedeForm T).H ↔ h.length < T ∧ ∀ b ∈ h, b = true := by
  rw [centipede_mem_iff, List.dropLast_concat]
  simp only [List.length_append, List.length_singleton]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

theorem centipede_player (h : List Bool) : (centipedeForm T).player h = centipedeMover h.length :=
  rfl

theorem centipede_player_replicate (t : ℕ) :
    (centipedeForm T).player (List.replicate t true) = centipedeMover t := by
  rw [centipede_player, List.length_replicate]

theorem centipede_isNonterminal_iff {h : List Bool} :
    (centipedeForm T).IsNonterminal h ↔ h.length < T ∧ h = List.replicate h.length true := by
  rw [ExtensiveGameForm.isNonterminal_iff]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨h1, h2⟩ := centipede_mem_append_singleton.mp ha
    exact ⟨h1, List.eq_replicate_iff.mpr ⟨rfl, h2⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨true, centipede_mem_append_singleton.mpr ⟨h1, (List.eq_replicate_iff.mp h2).2⟩⟩

theorem centipede_isNonterminal_replicate {t : ℕ} (ht : t < T) :
    (centipedeForm T).IsNonterminal (List.replicate t true) :=
  centipede_isNonterminal_iff.mpr ⟨by simpa using ht, by simp⟩

theorem centipede_replicate_mem {t : ℕ} (ht : t ≤ T) :
    List.replicate t true ∈ (centipedeForm T).H :=
  ⟨by simpa using ht, fun b hb => List.eq_of_mem_replicate (List.dropLast_subset _ hb)⟩

/-- Every action is available after a nonterminal history. -/
theorem centipede_mem_of_isNonterminal {h : List Bool} (hh : (centipedeForm T).IsNonterminal h)
    (a : Bool) : h ++ [a] ∈ (centipedeForm T).H := by
  obtain ⟨h1, h2⟩ := centipede_isNonterminal_iff.mp hh
  exact centipede_mem_append_singleton.mpr ⟨h1, (List.eq_replicate_iff.mp h2).2⟩

theorem centipede_isFiniteTerminal_C (T : ℕ) :
    (centipedeForm T).IsFiniteTerminal (List.replicate T true) :=
  ⟨centipede_replicate_mem le_rfl, fun a ha => by
    have := (centipede_mem_append_singleton.mp ha).1
    simp at this⟩

theorem centipede_isFiniteTerminal_S {m : ℕ} (hm : m < T) :
    (centipedeForm T).IsFiniteTerminal (List.replicate m true ++ [false]) :=
  ⟨centipede_mem_of_isNonterminal (centipede_isNonterminal_replicate hm) false, fun a ha => by
    have := (centipede_mem_append_singleton.mp ha).2 false (by simp)
    simp at this⟩

/-- The terminal history `C(T)` (nobody stops). -/
def centC (T : ℕ) : (centipedeForm T).Terminal :=
  ⟨Sum.inl (List.replicate T true), centipede_isFiniteTerminal_C T⟩

/-- The terminal history `S(m + 1)`: the mover after `C(m)` stops (for `m < T`; `C(T)`
otherwise). -/
def centS (T m : ℕ) : (centipedeForm T).Terminal :=
  if hm : m < T then ⟨Sum.inl (List.replicate m true ++ [false]), centipede_isFiniteTerminal_S hm⟩
  else centC T

theorem centS_val {m : ℕ} (hm : m < T) :
    (centS T m).1 = Sum.inl (List.replicate m true ++ [false]) := by
  simp [centS, hm]

theorem centS_eq {m : ℕ} (hm : m < T) :
    centS T m = ⟨Sum.inl (List.replicate m true ++ [false]), centipede_isFiniteTerminal_S hm⟩ :=
  Subtype.ext (centS_val hm)

theorem centS_ne_centC {m : ℕ} (hm : m < T) : centS T m ≠ centC T := by
  intro he
  have := congrArg Subtype.val he
  rw [centS_val hm] at this
  have h2 := congrArg (fun z => Sum.elim (fun l => false ∈ l) (fun _ => False) z) this
  simp [centC] at h2

theorem centipede_isFinite (T : ℕ) : (centipedeForm T).H.Finite :=
  (List.finite_length_le Bool T).subset fun _ hh => hh.1

/-- The action taken after `C(t)` under `s` (`true` = continue; `true` for `t ≥ T`, where no
action is taken). -/
noncomputable def centipedeAct (T : ℕ) (s : Profile (centipedeForm T).Strategy) (t : ℕ) : Bool :=
  if ht : t < T then (centipedeForm T).act s _ (centipede_isNonterminal_replicate ht) else true

theorem centipedeAct_eq (s : Profile (centipedeForm T).Strategy) {t : ℕ} (ht : t < T) :
    centipedeAct T s t =
      (centipedeForm T).act s (List.replicate t true) (centipede_isNonterminal_replicate ht) := by
  simp [centipedeAct, ht]

/-- The action after `C(t)` depends only on the strategy of the mover. -/
theorem centipedeAct_congr {s s' : Profile (centipedeForm T).Strategy} {t : ℕ}
    (h : s (centipedeMover t) = s' (centipedeMover t)) :
    centipedeAct T s t = centipedeAct T s' t := by
  unfold centipedeAct
  split_ifs with ht
  · rw [(centipedeForm T).act_eq_strat s _ (centipede_player_replicate t),
      (centipedeForm T).act_eq_strat s' _ (centipede_player_replicate t), h]
  · rfl

theorem centipedeAct_of_others {s s' : Profile (centipedeForm T).Strategy} {i : Fin 2}
    (h : others s i = others s' i) {t : ℕ} (hp : centipedeMover t ≠ i) :
    centipedeAct T s t = centipedeAct T s' t :=
  centipedeAct_congr (others_eq_others_iff.mp h _ hp)

/-- The strategy of player `i` that plays `f t` after `C(t)`. -/
def centipedeStrat (T : ℕ) (i : Fin 2) (f : ℕ → Bool) : (centipedeForm T).Strategy i :=
  fun g => ⟨f g.1.length, centipede_mem_of_isNonterminal g.2.1 _⟩

/-- The profile in which player `i` plays `f i t` after `C(t)`. -/
def centipedeProfile (T : ℕ) (f : Fin 2 → ℕ → Bool) : Profile (centipedeForm T).Strategy :=
  fun i => centipedeStrat T i (f i)

theorem centipedeAct_of_strat {s : Profile (centipedeForm T).Strategy} {t : ℕ} (ht : t < T)
    {f : ℕ → Bool} (h : s (centipedeMover t) = centipedeStrat T (centipedeMover t) f) :
    centipedeAct T s t = f t := by
  rw [centipedeAct_eq s ht, (centipedeForm T).act_eq_strat s _ (centipede_player_replicate t), h]
  simp [centipedeStrat]

theorem centipedeAct_profile (f : Fin 2 → ℕ → Bool) {t : ℕ} (ht : t < T) :
    centipedeAct T (centipedeProfile T f) t = f (centipedeMover t) t :=
  centipedeAct_of_strat ht rfl

theorem centipedeAct_update (s : Profile (centipedeForm T).Strategy) (i : Fin 2) (f : ℕ → Bool)
    {t : ℕ} (ht : t < T) :
    centipedeAct T (update s i (centipedeStrat T i f)) t =
      if centipedeMover t = i then f t else centipedeAct T s t := by
  split_ifs with hp
  · subst hp
    exact centipedeAct_of_strat ht (update_self _ _ _)
  · exact centipedeAct_congr (update_of_ne hp _ _)

/-- **The centipede outcome.** The terminal history reached from `C(m)` is `S(q + 1)` for the
first `q ≥ m` after which the mover stops, or `C(T)` if nobody stops. -/
theorem centipede_outcomeFrom_spec (s : Profile (centipedeForm T).Strategy) :
    ∀ m (hm : m ≤ T),
      (∃ q, m ≤ q ∧ q < T ∧ (∀ r, m ≤ r → r < q → centipedeAct T s r = true) ∧
        centipedeAct T s q = false ∧
        (centipedeForm T).outcomeFrom s _ (centipede_replicate_mem hm) = centS T q) ∨
      ((∀ r, m ≤ r → r < T → centipedeAct T s r = true) ∧
        (centipedeForm T).outcomeFrom s _ (centipede_replicate_mem hm) = centC T) := by
  have key : ∀ d m (hm : m ≤ T), T - m = d →
      (∃ q, m ≤ q ∧ q < T ∧ (∀ r, m ≤ r → r < q → centipedeAct T s r = true) ∧
        centipedeAct T s q = false ∧
        (centipedeForm T).outcomeFrom s _ (centipede_replicate_mem hm) = centS T q) ∨
      ((∀ r, m ≤ r → r < T → centipedeAct T s r = true) ∧
        (centipedeForm T).outcomeFrom s _ (centipede_replicate_mem hm) = centC T) := by
    intro d
    induction d with
    | zero =>
      intro m hm hd
      have hmT : m = T := by omega
      subst hmT
      exact Or.inr ⟨fun r h1 h2 => absurd h2 (by omega),
        (centipedeForm m).outcomeFrom_of_isFiniteTerminal s (centipede_isFiniteTerminal_C m)⟩
    | succ d ih =>
      intro m hm hd
      have hmT : m < T := by omega
      have hnt := centipede_isNonterminal_replicate hmT
      have hstep := (centipedeForm T).outcomeFrom_eq_append_act s hnt
      have hact := centipedeAct_eq s hmT
      cases ha : centipedeAct T s m with
      | false =>
        refine Or.inl ⟨m, le_rfl, hmT, fun r h1 h2 => absurd h2 (by omega), ha, ?_⟩
        rw [hstep, centS_eq hmT]
        refine Eq.trans ((centipedeForm T).outcomeFrom_congr s (by rw [← hact, ha]) _
          (centipede_isFiniteTerminal_S hmT).1) ?_
        exact (centipedeForm T).outcomeFrom_of_isFiniteTerminal s _
      | true =>
        have e : List.replicate m true ++ [(centipedeForm T).act s _ hnt] =
            List.replicate (m + 1) true := by
          rw [← hact, ha, List.replicate_succ']
        have hrw : (centipedeForm T).outcomeFrom s _ (centipede_replicate_mem hm) =
            (centipedeForm T).outcomeFrom s _ (centipede_replicate_mem (Nat.succ_le_of_lt hmT)) :=
          hstep.trans ((centipedeForm T).outcomeFrom_congr s e _ _)
        rcases ih (m + 1) (Nat.succ_le_of_lt hmT) (by omega) with
          ⟨q, hq1, hq2, hq3, hq4, hq5⟩ | ⟨h1, h2⟩
        · refine Or.inl ⟨q, by omega, hq2, fun r hr1 hr2 => ?_, hq4, hrw.trans hq5⟩
          rcases Nat.eq_or_lt_of_le hr1 with rfl | hr
          · exact ha
          · exact hq3 r hr hr2
        · refine Or.inr ⟨fun r hr1 hr2 => ?_, hrw.trans h2⟩
          rcases Nat.eq_or_lt_of_le hr1 with rfl | hr
          · exact ha
          · exact h1 r hr hr2
  exact fun m hm => key _ m hm rfl

theorem centipede_outcomeFrom_eq_S (s : Profile (centipedeForm T).Strategy) {m q : ℕ}
    (hm : m ≤ T) (hmq : m ≤ q) (hq : q < T) (hpre : ∀ r, m ≤ r → r < q → centipedeAct T s r = true)
    (hstop : centipedeAct T s q = false) :
    (centipedeForm T).outcomeFrom s _ (centipede_replicate_mem hm) = centS T q := by
  rcases centipede_outcomeFrom_spec s m hm with ⟨q', h1, h2, h3, h4, h5⟩ | ⟨h1, _⟩
  · rcases lt_trichotomy q' q with hlt | rfl | hgt
    · rw [hpre q' h1 hlt] at h4
      exact absurd h4 (by decide)
    · exact h5
    · rw [h3 q hmq hgt] at hstop
      exact absurd hstop (by decide)
  · rw [h1 q hmq hq] at hstop
    exact absurd hstop (by decide)

theorem centipede_outcomeFrom_eq_C (s : Profile (centipedeForm T).Strategy) {m : ℕ}
    (hm : m ≤ T) (hall : ∀ r, m ≤ r → r < T → centipedeAct T s r = true) :
    (centipedeForm T).outcomeFrom s _ (centipede_replicate_mem hm) = centC T := by
  rcases centipede_outcomeFrom_spec s m hm with ⟨q', h1, h2, _, h4, _⟩ | ⟨_, h2⟩
  · rw [hall q' h1 h2] at h4
    exact absurd h4 (by decide)
  · exact h2

theorem centipede_outcome_eq_S (s : Profile (centipedeForm T).Strategy) {q : ℕ} (hq : q < T)
    (hpre : ∀ r, r < q → centipedeAct T s r = true) (hstop : centipedeAct T s q = false) :
    (centipedeForm T).outcome s = centS T q :=
  centipede_outcomeFrom_eq_S s (Nat.zero_le T) (Nat.zero_le q) hq (fun r _ hr => hpre r hr) hstop

theorem centipede_outcome_eq_C (s : Profile (centipedeForm T).Strategy)
    (hall : ∀ r, r < T → centipedeAct T s r = true) : (centipedeForm T).outcome s = centC T :=
  centipede_outcomeFrom_eq_C s (Nat.zero_le T) (fun r _ hr => hall r hr)

theorem centipede_outcome_spec (s : Profile (centipedeForm T).Strategy) :
    (∃ q, q < T ∧ (∀ r, r < q → centipedeAct T s r = true) ∧ centipedeAct T s q = false ∧
      (centipedeForm T).outcome s = centS T q) ∨
    ((∀ r, r < T → centipedeAct T s r = true) ∧ (centipedeForm T).outcome s = centC T) := by
  rcases centipede_outcomeFrom_spec s 0 (Nat.zero_le T) with ⟨q, _, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨q, h2, fun r hr => h3 r (Nat.zero_le r) hr, h4, h5⟩
  · exact Or.inr ⟨fun r hr => h1 r (Nat.zero_le r) hr, h2⟩


/-! ### The centipede game: preferences -/

/-- Preference relations of the two players over the terminal histories of `centipedeForm T`. -/
abbrev CentipedePrefs (T : ℕ) : Type :=
  Fin 2 → (centipedeForm T).Terminal → (centipedeForm T).Terminal → Prop

/-- **Claim** (O&R, §6.5.2, p. 107). The preferences of the centipede game, as printed (only
ranked triples, so the centipede game is a family): for `t ≤ T - 3` the mover `P(C(t))` prefers
`S(t + 3)` to `S(t + 1)` to `S(t + 2)`; player 1 prefers `C(T)` to `S(T - 1)` to `S(T)`; player 2
prefers `S(T)` to `C(T)`. (`centS T m` is the book's `S(m + 1)`.) -/
structure IsCentipedePref (T : ℕ) (pref : CentipedePrefs T) : Prop where
  /-- `S(t + 3) ≻ S(t + 1) ≻ S(t + 2)` for the mover after `C(t)`, `t ≤ T - 3`. -/
  mid : ∀ t, t + 3 ≤ T →
    Strict (pref (centipedeMover t)) (centS T (t + 2)) (centS T t) ∧
      Strict (pref (centipedeMover t)) (centS T t) (centS T (t + 1))
  /-- Player 1: `C(T) ≻ S(T - 1) ≻ S(T)`. -/
  last_one : Strict (pref 0) (centC T) (centS T (T - 2)) ∧
    Strict (pref 0) (centS T (T - 2)) (centS T (T - 1))
  /-- Player 2: `S(T) ≻ C(T)`. -/
  last_two : Strict (pref 1) (centS T (T - 1)) (centC T)

/-- **Claim** (O&R, §6.5.2, p. 107). A centipede game: the game form `centipedeForm T` with any
preference relations `pref` (members of the family satisfy `IsCentipedePref T pref`). -/
abbrev centipedeGame (T : ℕ) (pref : CentipedePrefs T) (hp : ∀ i, IsPreference (pref i)) :
    ExtensiveGame (Fin 2) Bool where
  form := centipedeForm T
  pref := pref
  isPreference := hp

theorem centipedeMover_sub_two (hT : Even T) (h2 : 2 ≤ T) : centipedeMover (T - 2) = 0 := by
  obtain ⟨r, rfl⟩ := hT
  rw [centipedeMover_eq_zero_iff]
  omega

theorem centipedeMover_sub_one (hT : Even T) (h2 : 2 ≤ T) : centipedeMover (T - 1) = 1 := by
  obtain ⟨r, rfl⟩ := hT
  rw [centipedeMover_eq_one_iff]
  omega

variable {pref : CentipedePrefs T}

/-- The mover after `C(m)` strictly prefers stopping, `S(m + 1)`, to the stop of the other
player in the next period, `S(m + 2)` (for `m + 1 < T`). -/
theorem IsCentipedePref.strict_stop (hc : IsCentipedePref T pref) (hT : Even T) (h2 : 2 ≤ T)
    {m : ℕ} (hm : m + 1 < T) :
    Strict (pref (centipedeMover m)) (centS T m) (centS T (m + 1)) := by
  by_cases h3 : m + 3 ≤ T
  · exact (hc.mid m h3).2
  · have hm2 : m = T - 2 := by
      obtain ⟨r, rfl⟩ := hT
      omega
    have e : m + 1 = T - 1 := by omega
    rw [e, hm2, centipedeMover_sub_two hT h2]
    exact hc.last_one.2

/-- The mover after `C(T - 1)` (player 2) strictly prefers `S(T)` to `C(T)`. -/
theorem IsCentipedePref.strict_last (hc : IsCentipedePref T pref) (hT : Even T) (h2 : 2 ≤ T) :
    Strict (pref (centipedeMover (T - 1))) (centS T (T - 1)) (centC T) := by
  rw [centipedeMover_sub_one hT h2]
  exact hc.last_two

/-! ### The centipede game: subgame perfect equilibrium (claim 6_5_h) -/

/-- The profile in which each player stops at every history. -/
def centipedeStopAll (T : ℕ) : Profile (centipedeForm T).Strategy :=
  (centipedeForm T).ofChoiceProfile (fun _ => false)
    fun _ hh => centipede_mem_of_isNonterminal hh false

theorem centipedeStopAll_eq : centipedeStopAll T = centipedeProfile T fun _ _ => false :=
  rfl

theorem centipede_outcomeFrom_stop (s : Profile (centipedeForm T).Strategy) {h : List Bool}
    (hh : (centipedeForm T).IsNonterminal h) :
    (centipedeForm T).outcomeFrom s (h ++ [false]) (centipede_mem_of_isNonterminal hh false) =
      centS T h.length := by
  obtain ⟨h1, h2⟩ := centipede_isNonterminal_iff.mp hh
  rw [centS_eq h1]
  refine Eq.trans ((centipedeForm T).outcomeFrom_congr s (by rw [← h2]) _
    (centipede_isFiniteTerminal_S h1).1) ?_
  exact (centipedeForm T).outcomeFrom_of_isFiniteTerminal s _

theorem centipede_outcomeFrom_stopAll_continue {h : List Bool}
    (hh : (centipedeForm T).IsNonterminal h) :
    (centipedeForm T).outcomeFrom (centipedeStopAll T) (h ++ [true])
        (centipede_mem_of_isNonterminal hh true) =
      centS T (h.length + 1) := by
  obtain ⟨h1, h2⟩ := centipede_isNonterminal_iff.mp hh
  have e : h ++ [true] = List.replicate (h.length + 1) true := by
    rw [List.replicate_succ', ← h2]
  rw [(centipedeForm T).outcomeFrom_congr _ e _ (centipede_replicate_mem (by omega))]
  by_cases h3 : h.length + 1 < T
  · exact centipede_outcomeFrom_eq_S _ (by omega) le_rfl h3 (fun r h4 h5 => absurd h5 (by omega))
      (by rw [centipedeStopAll_eq, centipedeAct_profile _ h3])
  · have e2 : h.length + 1 = T := by omega
    have : centS T (h.length + 1) = centC T := by simp [centS, h3]
    rw [this]
    exact centipede_outcomeFrom_eq_C _ (by omega) fun r h4 h5 => absurd h5 (by omega)

/-- Under "stop always", the mover at every nonterminal history strictly prefers stopping. -/
theorem centipede_stopAll_strict (hc : IsCentipedePref T pref) (hT : Even T) (h2 : 2 ≤ T)
    {h : List Bool} (hh : (centipedeForm T).IsNonterminal h) :
    Strict (pref ((centipedeForm T).player h))
      ((centipedeForm T).outcomeFrom (centipedeStopAll T) (h ++ [false])
        (centipede_mem_of_isNonterminal hh false))
      ((centipedeForm T).outcomeFrom (centipedeStopAll T) (h ++ [true])
        (centipede_mem_of_isNonterminal hh true)) := by
  rw [centipede_outcomeFrom_stop _ hh, centipede_outcomeFrom_stopAll_continue hh,
    centipede_player]
  obtain ⟨h1, _⟩ := centipede_isNonterminal_iff.mp hh
  by_cases h3 : h.length + 1 < T
  · exact hc.strict_stop hT h2 h3
  · have e : h.length = T - 1 := by omega
    have : centS T (h.length + 1) = centC T := by simp [centS, h3]
    rw [this, e]
    exact hc.strict_last hT h2

/-- **Claim** (O&R, §6.5.2, p. 107). Every centipede game (`T` even, `T ≥ 2`, any preferences
with the printed rankings) has a unique subgame perfect equilibrium, in which each player stops
in every period; its outcome is `S(1)`. Existence uses the one deviation property and
uniqueness strict backward induction, both through the finite bridge to MWG. -/
theorem claim_6_5_h (hp : ∀ i, IsPreference (pref i)) (hc : IsCentipedePref T pref)
    (hT : Even T) (h2 : 2 ≤ T) (s : Profile (centipedeForm T).Strategy) :
    ((centipedeGame T pref hp).IsSubgamePerfect s ↔ s = centipedeStopAll T) ∧
      (centipedeForm T).outcome (centipedeStopAll T) = centS T 0 := by
  have hfin := centipede_isFinite T
  have hout : (centipedeForm T).outcome (centipedeStopAll T) = centS T 0 :=
    centipede_outcome_eq_S _ (by omega) (fun r hr => absurd hr (by omega))
      (by rw [centipedeStopAll_eq, centipedeAct_profile _ (by omega)])
  refine ⟨⟨fun hs => ?_, fun hs => ?_⟩, hout⟩
  · have hact := (centipedeGame T pref hp).bridge_act_eq_of_strict hfin (fun _ => false)
      (fun _ hh => centipede_mem_of_isNonterminal hh false) (h₀ := [])
      (fun h hh _ a ha hne => by
        have ha' : a = true := by simpa using hne
        subst ha'
        exact centipede_stopAll_strict hc hT h2 hh) hs
    funext i
    refine (centipedeForm T).strategy_ext fun k hk hpk => ?_
    subst hpk
    exact ((centipedeForm T).act_eq_strat s hk rfl).symm.trans (hact k hk List.nil_prefix)
  · subst hs
    refine ((centipedeGame T pref hp).bridge_isSubgamePerfect_iff_oneDeviation hfin _).mpr ?_
    intro h hh a ha
    have hst := (centipedeForm T).outcomeFrom_eq_append_act (centipedeStopAll T) hh
    have hf : (centipedeForm T).act (centipedeStopAll T) h hh = false := rfl
    change pref _ _ _
    rw [hst, (centipedeForm T).outcomeFrom_congr _ (by rw [hf]) _
      (centipede_mem_of_isNonterminal hh false)]
    cases a with
    | false => exact (hp _).refl _
    | true => exact (centipede_stopAll_strict hc hT h2 hh).1

/-! ### The centipede game: Nash equilibria (claims 6_5_i, 6_5_j) -/

/-- **Claim** (O&R, §6.5.2, p. 107). In every Nash equilibrium of a centipede game the outcome
is `S(1)` (player 1 stops in the first period; in particular no equilibrium has outcome `C(T)`),
and player 2 stops in period 2. (The book's argument: if the outcome is `C(T)` player 2 gains
by stopping in period `T`; if the play ends with a stop in period `t ≥ 2`, the other player
gains by stopping in period `t - 1`; if player 2 continued in period 2, player 1 would gain by
continuing in period 1 and stopping in period 3, or reaching `C(2)` when `T = 2`.) -/
theorem claim_6_5_i (hp : ∀ i, IsPreference (pref i)) (hc : IsCentipedePref T pref)
    (hT : Even T) (h2 : 2 ≤ T) {s : Profile (centipedeForm T).Strategy}
    (hs : (centipedeGame T pref hp).IsNashEquilibrium s) :
    (centipedeForm T).outcome s = centS T 0 ∧ (centipedeForm T).outcome s ≠ centC T ∧
      centipedeAct T s 0 = false ∧ centipedeAct T s 1 = false := by
  have hT1 := centipedeMover_sub_one hT h2
  -- the outcome stops at period 1
  have hq0 : ∃ hq : 0 < T, centipedeAct T s 0 = false ∧
      (centipedeForm T).outcome s = centS T 0 := by
    rcases centipede_outcome_spec s with ⟨q, hq, hpre, hstop, hout⟩ | ⟨hall, hout⟩
    · rcases Nat.eq_zero_or_pos q with rfl | hqpos
      · exact ⟨hq, hstop, hout⟩
      · exfalso
        set j := centipedeMover (q - 1)
        let t := update s j (centipedeStrat T j fun r => decide (r ≠ q - 1))
        have hout' : (centipedeForm T).outcome t = centS T (q - 1) := by
          refine centipede_outcome_eq_S t (by omega) (fun r hr => ?_) ?_
          · rw [centipedeAct_update _ _ _ (by omega)]
            split_ifs
            · simp; omega
            · exact hpre r (by omega)
          · rw [centipedeAct_update _ _ _ (by omega)]
            simp [j]
        have hne := hs j t (others_update s j _)
        change pref j _ _ at hne
        rw [hout, hout'] at hne
        have hstr := hc.strict_stop hT h2 (m := q - 1) (by omega)
        rw [Nat.sub_add_cancel hqpos] at hstr
        exact hstr.2 hne
    · exfalso
      let t := update s 1 (centipedeStrat T 1 fun r => decide (r ≠ T - 1))
      have hout' : (centipedeForm T).outcome t = centS T (T - 1) := by
        refine centipede_outcome_eq_S t (by omega) (fun r hr => ?_) ?_
        · rw [centipedeAct_update _ _ _ (by omega)]
          split_ifs
          · simp; omega
          · exact hall r (by omega)
        · rw [centipedeAct_update _ _ _ (by omega)]
          simp [hT1]
      have hne := hs 1 t (others_update s 1 _)
      change pref 1 _ _ at hne
      rw [hout, hout'] at hne
      have hstr := hc.strict_last hT h2
      rw [hT1] at hstr
      exact hstr.2 hne
  obtain ⟨hq, h0, hout⟩ := hq0
  refine ⟨hout, hout ▸ centS_ne_centC hq, h0, ?_⟩
  -- player 2 stops in period 2
  by_contra h1
  rw [Bool.not_eq_false] at h1
  let t := update s 0 (centipedeStrat T 0 fun r => decide (r ≠ 2))
  have ht0 : centipedeAct T t 0 = true := by
    rw [centipedeAct_update _ _ _ hq]; simp [centipedeMover]
  have ht1 : centipedeAct T t 1 = true := by
    rw [centipedeAct_update _ _ _ (by omega)]; simp [centipedeMover, h1]
  have hne := hs 0 t (others_update s 0 _)
  change pref 0 _ _ at hne
  rw [hout] at hne
  by_cases h4 : 2 < T
  · have hout' : (centipedeForm T).outcome t = centS T 2 := by
      refine centipede_outcome_eq_S t h4 (fun r hr => ?_) ?_
      · interval_cases r
        · exact ht0
        · exact ht1
      · rw [centipedeAct_update _ _ _ h4]; simp [centipedeMover]
    rw [hout'] at hne
    have hstr := (hc.mid 0 (by obtain ⟨r, rfl⟩ := hT; omega)).1
    exact hstr.2 hne
  · have hT2 : T = 2 := by omega
    have hout' : (centipedeForm T).outcome t = centC T :=
      centipede_outcome_eq_C t fun r hr => by
        have hr2 : r < 2 := hT2 ▸ hr
        interval_cases r
        · exact ht0
        · exact ht1
    rw [hout'] at hne
    have hstr := hc.last_one.1
    have e : T - 2 = 0 := by omega
    rw [e] at hstr
    exact hstr.2 hne

/-- **Claim** (O&R, §6.5.2, p. 107). Any pair of strategies in which player 1 stops in period 1
and player 2 stops in period 2 is a Nash equilibrium; with `claim_6_5_i`, these are exactly the
Nash equilibria. -/
theorem claim_6_5_j (hp : ∀ i, IsPreference (pref i)) (hc : IsCentipedePref T pref)
    (hT : Even T) (h2 : 2 ≤ T) (s : Profile (centipedeForm T).Strategy) :
    (centipedeGame T pref hp).IsNashEquilibrium s ↔
      centipedeAct T s 0 = false ∧ centipedeAct T s 1 = false := by
  refine ⟨fun hs => ⟨(claim_6_5_i hp hc hT h2 hs).2.2.1, (claim_6_5_i hp hc hT h2 hs).2.2.2⟩,
    fun ⟨h0, h1⟩ => ?_⟩
  have hout : (centipedeForm T).outcome s = centS T 0 :=
    centipede_outcome_eq_S s (by omega) (fun r hr => absurd hr (by omega)) h0
  intro i t ht
  change pref i _ _
  rw [hout]
  fin_cases i
  · have ht1 : centipedeAct T t 1 = false := by
      rw [centipedeAct_of_others ht (t := 1) (by decide), h1]
    cases ht0 : centipedeAct T t 0 with
    | false =>
      rw [centipede_outcome_eq_S t (by omega) (fun r hr => absurd hr (by omega)) ht0]
      exact (hp _).refl _
    | true =>
      rw [centipede_outcome_eq_S t (q := 1) (by omega) (fun r hr => by
        obtain rfl : r = 0 := by omega
        exact ht0) ht1]
      exact (hc.strict_stop hT h2 (m := 0) (by omega)).1
  · have ht0 : centipedeAct T t 0 = false := by
      rw [centipedeAct_of_others ht (t := 0) (by decide), h0]
    rw [centipede_outcome_eq_S t (by omega) (fun r hr => absurd hr (by omega)) ht0]
    exact (hp _).refl _

/-! ### The centipede game: the reduced strategic form (claim 6_5_k) -/

/-- In any strategic game, a Nash equilibrium of a reduced strategic form (Definition 95.1,
representatives `R`) is a Nash equilibrium of the game. -/
theorem reducedForm_isNashEquilibrium_lift {ι : Type*} {S : ι → Type*}
    (G : StrategicGame ι S) {R : ∀ i, Set (S i)} (hR : IsRepresentativeSet G R)
    {r : Profile fun i => ↥(R i)} (hr : (reducedForm G R).IsNashEquilibrium r) :
    G.IsNashEquilibrium fun i => (r i).1 := by
  classical
  intro i b hb
  obtain ⟨y, ⟨hy, hxy⟩, _⟩ := hR i (b i)
  have h1 := hr i (update r i ⟨y, hy⟩) (others_update r i _)
  have e : (fun j => (update r i ⟨y, hy⟩ j).1) = update (fun j => (r j).1) i y := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [update_of_ne hj]
  change G.pref i (fun j => (r j).1) (fun j => (update r i ⟨y, hy⟩ j).1) at h1
  rw [e] at h1
  have h2 := hxy b (update (fun j => (r j).1) i y) (by rw [others_update]; exact hb) rfl
    (update_self _ _ _) i
  exact (G.isPreference i).trans _ _ _ h1 h2.2

/-- In any strategic game, a Nash equilibrium of the game all of whose strategies are
representatives is a Nash equilibrium of the reduced strategic form. -/
theorem reducedForm_isNashEquilibrium_of {ι : Type*} {S : ι → Type*} (G : StrategicGame ι S)
    {R : ∀ i, Set (S i)} {r : Profile fun i => ↥(R i)}
    (hs : G.IsNashEquilibrium fun i => (r i).1) : (reducedForm G R).IsNashEquilibrium r := by
  intro i r' hr'
  exact hs i _ (funext fun j => congrArg Subtype.val (congrFun hr' j))

theorem centipedeAct_congr_of {s s' : Profile (centipedeForm T).Strategy} {t : ℕ} {i : Fin 2}
    (hp : centipedeMover t = i) (h : s i = s' i) : centipedeAct T s t = centipedeAct T s' t := by
  subst hp
  exact centipedeAct_congr h

/-- Two strategies of player 1 that stop in period 1 are equivalent (Definition 95.1). -/
theorem centipede_isEquivalent_zero (hp : ∀ i, IsPreference (pref i)) (hT : 0 < T)
    {x y : (centipedeForm T).Strategy 0}
    (hx : ∀ a : Profile (centipedeForm T).Strategy, a 0 = x → centipedeAct T a 0 = false)
    (hy : ∀ a : Profile (centipedeForm T).Strategy, a 0 = y → centipedeAct T a 0 = false) :
    IsEquivalentStrategy (centipedeGame T pref hp).strategicForm 0 x y := by
  intro a b _ ha hb j
  change Indifferent (pref j) ((centipedeForm T).outcome a) ((centipedeForm T).outcome b)
  rw [centipede_outcome_eq_S a hT (fun r hr => absurd hr (by omega)) (hx a ha),
    centipede_outcome_eq_S b hT (fun r hr => absurd hr (by omega)) (hy b hb)]
  exact ⟨(hp j).refl _, (hp j).refl _⟩

/-- Two strategies of player 2 that stop in period 2 are equivalent (Definition 95.1). -/
theorem centipede_isEquivalent_one (hp : ∀ i, IsPreference (pref i)) (hT : 1 < T)
    {x y : (centipedeForm T).Strategy 1}
    (hx : ∀ a : Profile (centipedeForm T).Strategy, a 1 = x → centipedeAct T a 1 = false)
    (hy : ∀ a : Profile (centipedeForm T).Strategy, a 1 = y → centipedeAct T a 1 = false) :
    IsEquivalentStrategy (centipedeGame T pref hp).strategicForm 1 x y := by
  intro a b hab ha hb j
  change Indifferent (pref j) ((centipedeForm T).outcome a) ((centipedeForm T).outcome b)
  have h0 : centipedeAct T a 0 = centipedeAct T b 0 :=
    centipedeAct_of_others hab (t := 0) (by decide)
  have hout : (centipedeForm T).outcome a = (centipedeForm T).outcome b := by
    cases ha0 : centipedeAct T a 0 with
    | false =>
      rw [centipede_outcome_eq_S a (by omega) (fun r hr => absurd hr (by omega)) ha0,
        centipede_outcome_eq_S b (by omega) (fun r hr => absurd hr (by omega)) (h0 ▸ ha0)]
    | true =>
      have hb0 : centipedeAct T b 0 = true := h0 ▸ ha0
      rw [centipede_outcome_eq_S a (q := 1) hT (fun r hr => by
          obtain rfl : r = 0 := by omega
          exact ha0) (hx a ha),
        centipede_outcome_eq_S b (q := 1) hT (fun r hr => by
          obtain rfl : r = 0 := by omega
          exact hb0) (hy b hb)]
  rw [hout]
  exact ⟨(hp j).refl _, (hp j).refl _⟩

/-- **Claim** (O&R, §6.5.2, p. 107). The reduced strategic form of a centipede game (Definition
95.1, for every choice `R` of representatives) has a unique Nash equilibrium: the class of
player 1's strategies stopping in period 1 against the class of player 2's strategies stopping
in period 2. -/
theorem claim_6_5_k (hp : ∀ i, IsPreference (pref i)) (hc : IsCentipedePref T pref)
    (hT : Even T) (h2 : 2 ≤ T) {R : ∀ i, Set ((centipedeForm T).Strategy i)}
    (hR : IsRepresentativeSet (centipedeGame T pref hp).strategicForm R) :
    ∃! r : Profile fun i => ↥(R i),
      (reducedForm (centipedeGame T pref hp).strategicForm R).IsNashEquilibrium r := by
  set G := centipedeGame T pref hp with hG
  -- the NE of the reduced form stop in periods 1 and 2
  have hstops : ∀ r : Profile fun i => ↥(R i), (reducedForm G.strategicForm R).IsNashEquilibrium r →
      centipedeAct T (fun i => (r i).1) 0 = false ∧ centipedeAct T (fun i => (r i).1) 1 = false :=
    fun r hr => (claim_6_5_j hp hc hT h2 _).mp
      (reducedForm_isNashEquilibrium_lift G.strategicForm hR hr)
  -- any two NE of the reduced form have equivalent, hence equal, representatives
  have key : ∀ r r' : Profile fun i => ↥(R i),
      (reducedForm G.strategicForm R).IsNashEquilibrium r →
      (reducedForm G.strategicForm R).IsNashEquilibrium r' → r' = r := by
    intro r r' hr hr'
    obtain ⟨h0, h1⟩ := hstops r hr
    obtain ⟨h0', h1'⟩ := hstops r' hr'
    funext i
    apply Subtype.ext
    have heq : IsEquivalentStrategy G.strategicForm i (r i).1 (r' i).1 := by
      fin_cases i
      · exact centipede_isEquivalent_zero hp (by omega)
          (fun a ha => (centipedeAct_congr_of (t := 0) (by decide) ha).trans h0)
          (fun a ha => (centipedeAct_congr_of (t := 0) (by decide) ha).trans h0')
      · exact centipede_isEquivalent_one hp (by omega)
          (fun a ha => (centipedeAct_congr_of (t := 1) (by decide) ha).trans h1)
          (fun a ha => (centipedeAct_congr_of (t := 1) (by decide) ha).trans h1')
    exact ((hR i (r i).1).unique ⟨(r' i).2, heq⟩
      ⟨(r i).2, (isEquivalentStrategy_equivalence _ i).refl _⟩)
  have hex : (reducedForm G.strategicForm R).IsNashEquilibrium fun i =>
      ⟨(hR i (centipedeStopAll T i)).exists.choose,
        (hR i (centipedeStopAll T i)).exists.choose_spec.1⟩ := by
    set y : Profile (centipedeForm T).Strategy := fun i =>
      (hR i (centipedeStopAll T i)).exists.choose with hy
    have hyR : ∀ i, IsEquivalentStrategy G.strategicForm i (centipedeStopAll T i) (y i) :=
      fun i => (hR i (centipedeStopAll T i)).exists.choose_spec.2
    refine reducedForm_isNashEquilibrium_of G.strategicForm
      ((claim_6_5_j hp hc hT h2 y).mpr ⟨?_, ?_⟩)
    · by_contra hne
      rw [Bool.not_eq_false] at hne
      have hind := hyR 0 (centipedeStopAll T) (update (centipedeStopAll T) 0 (y 0))
        (others_update _ _ _).symm rfl (update_self _ _ _) 0
      change Indifferent (pref 0) ((centipedeForm T).outcome _) ((centipedeForm T).outcome _)
        at hind
      have ha : (centipedeForm T).outcome (centipedeStopAll T) = centS T 0 :=
        (claim_6_5_h hp hc hT h2 (centipedeStopAll T)).2
      have hb : (centipedeForm T).outcome (update (centipedeStopAll T) 0 (y 0)) = centS T 1 := by
        refine centipede_outcome_eq_S _ (by omega) (fun r hr => ?_) ?_
        · obtain rfl : r = 0 := by omega
          rw [← hne]
          exact centipedeAct_congr_of (by decide) (update_self _ _ _)
        · rw [centipedeAct_congr_of (t := 1) (i := 1) (by decide)
            (update_of_ne (by decide) _ _), centipedeStopAll_eq,
            centipedeAct_profile _ (by omega)]
      rw [ha, hb] at hind
      exact (hc.strict_stop hT h2 (m := 0) (by omega)).2 hind.2
    · by_contra hne
      rw [Bool.not_eq_false] at hne
      set a := update (centipedeStopAll T) 0 (centipedeStrat T 0 fun r => decide (r ≠ 2)) with ha
      have ha1 : a 1 = centipedeStopAll T 1 := update_of_ne (by decide) _ _
      have hind := hyR 1 a (update a 1 (y 1)) (others_update _ _ _).symm ha1
        (update_self _ _ _) 1
      change Indifferent (pref 1) ((centipedeForm T).outcome _) ((centipedeForm T).outcome _)
        at hind
      have ha0 : centipedeAct T a 0 = true := by
        rw [ha, centipedeAct_update _ _ _ (by omega)]
        simp [centipedeMover]
      have hb0 : centipedeAct T (update a 1 (y 1)) 0 = true := by
        rw [centipedeAct_congr_of (t := 0) (i := 0) (by decide) (update_of_ne (by decide) _ _)]
        exact ha0
      have hb1 : centipedeAct T (update a 1 (y 1)) 1 = true := by
        rw [← hne]
        exact centipedeAct_congr_of (by decide) (update_self _ _ _)
      have hoa : (centipedeForm T).outcome a = centS T 1 := by
        refine centipede_outcome_eq_S _ (by omega) (fun r hr => ?_) ?_
        · obtain rfl : r = 0 := by omega
          exact ha0
        · rw [centipedeAct_congr_of (t := 1) (i := 1) (by decide) ha1, centipedeStopAll_eq,
            centipedeAct_profile _ (by omega)]
      rw [hoa] at hind
      by_cases h4 : 2 < T
      · have hob : (centipedeForm T).outcome (update a 1 (y 1)) = centS T 2 := by
          refine centipede_outcome_eq_S _ h4 (fun r hr => ?_) ?_
          · interval_cases r
            · exact hb0
            · exact hb1
          · rw [centipedeAct_congr_of (t := 2) (i := 0) (by decide)
              (update_of_ne (by decide) _ _), ha, centipedeAct_update _ _ _ h4]
            simp [centipedeMover]
        rw [hob] at hind
        exact (hc.strict_stop hT h2 (m := 1) (by obtain ⟨r, rfl⟩ := hT; omega)).2 hind.2
      · have hT2 : T = 2 := by omega
        have hob : (centipedeForm T).outcome (update a 1 (y 1)) = centC T :=
          centipede_outcome_eq_C _ fun r hr => by
            have hr2 : r < 2 := hT2 ▸ hr
            interval_cases r
            · exact hb0
            · exact hb1
        rw [hob] at hind
        have hstr := hc.strict_last hT h2
        have e : T - 1 = 1 := by omega
        rw [e] at hstr
        exact hstr.2 hind.2
  exact ⟨_, hex, fun r' hr' => key _ r' hex hr'⟩

/-! ### Payoffs: Figure 107.1 and its extension to every even horizon -/

/-- Payoffs on a finite history of the centipede game, extending Figure 107.1 to every `T`: at
a history ending with a stop in period `t` the stopper gets `t` and the other player
`max(t - 2, 0)`; at `C(T)` player 1 gets `T` and player 2 gets `T - 1`. -/
noncomputable def centipedePayList (T : ℕ) (i : Fin 2) (h : List Bool) : ℝ :=
  if false ∈ h then
    (if centipedeMover (h.length - 1) = i then (h.length : ℝ) else max ((h.length : ℝ) - 2) 0)
  else if i = 0 then (T : ℝ) else (T : ℝ) - 1

/-- The payoffs of Figure 107.1, extended to every horizon, on terminal histories. -/
noncomputable def centipedePay (T : ℕ) (i : Fin 2) (z : (centipedeForm T).Terminal) : ℝ :=
  Sum.elim (centipedePayList T i) (fun _ => 0) z.1

theorem centipedePay_S {m : ℕ} (hm : m < T) (i : Fin 2) :
    centipedePay T i (centS T m) =
      if centipedeMover m = i then (m : ℝ) + 1 else max ((m : ℝ) - 1) 0 := by
  simp only [centipedePay, centS_val hm, Sum.elim_inl, centipedePayList, List.mem_append,
    List.mem_singleton, or_true, ↓reduceIte, List.length_append, List.length_replicate,
    List.length_singleton, Nat.add_sub_cancel]
  push_cast
  ring_nf

theorem centipedePay_C (i : Fin 2) :
    centipedePay T i (centC T) = if i = 0 then (T : ℝ) else (T : ℝ) - 1 := by
  simp [centipedePay, centC, centipedePayList, List.mem_replicate]

/-- **Figure 107.1** (O&R, p. 107). The six-period centipede game: `S(1) = (1, 0)`,
`S(2) = (0, 2)`, `S(3) = (3, 1)`, `S(4) = (2, 4)`, `S(5) = (5, 3)`, `S(6) = (4, 6)`,
`C(6) = (6, 5)` (`centS 6 m` is `S(m + 1)`). -/
theorem figure_107_1 :
    (centipedePay 6 0 (centS 6 0) = 1 ∧ centipedePay 6 1 (centS 6 0) = 0) ∧
    (centipedePay 6 0 (centS 6 1) = 0 ∧ centipedePay 6 1 (centS 6 1) = 2) ∧
    (centipedePay 6 0 (centS 6 2) = 3 ∧ centipedePay 6 1 (centS 6 2) = 1) ∧
    (centipedePay 6 0 (centS 6 3) = 2 ∧ centipedePay 6 1 (centS 6 3) = 4) ∧
    (centipedePay 6 0 (centS 6 4) = 5 ∧ centipedePay 6 1 (centS 6 4) = 3) ∧
    (centipedePay 6 0 (centS 6 5) = 4 ∧ centipedePay 6 1 (centS 6 5) = 6) ∧
    (centipedePay 6 0 (centC 6) = 6 ∧ centipedePay 6 1 (centC 6) = 5) := by
  simp only [centipedePay_S (T := 6) (by norm_num : (0 : ℕ) < 6),
    centipedePay_S (T := 6) (by norm_num : (1 : ℕ) < 6),
    centipedePay_S (T := 6) (by norm_num : (2 : ℕ) < 6),
    centipedePay_S (T := 6) (by norm_num : (3 : ℕ) < 6),
    centipedePay_S (T := 6) (by norm_num : (4 : ℕ) < 6),
    centipedePay_S (T := 6) (by norm_num : (5 : ℕ) < 6), centipedePay_C, centipedeMover]
  norm_num

/-- **Claim** (O&R, §6.5.2, p. 107). The payoffs of Figure 107.1 (extended to every even
`T ≥ 2`) satisfy the printed rankings. -/
theorem centipedePay_isCentipedePref (hT : Even T) (h2 : 2 ≤ T) :
    IsCentipedePref T fun i => UtilityPref (centipedePay T i) := by
  have hc2 : ((T - 2 : ℕ) : ℝ) = (T : ℝ) - 2 := by rw [Nat.cast_sub h2]; norm_num
  have hc1 : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  refine ⟨fun t ht => ?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [strict_utilityPref_iff]
    rw [centipedePay_S (by omega), centipedePay_S (by omega), centipedePay_S (by omega),
      centipedeMover_add_two]
    simp only [centipedeMover_succ_ne t, ↓reduceIte]
    push_cast
    constructor
    · linarith
    · rw [max_eq_left (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])]
      linarith
  · rw [strict_utilityPref_iff, centipedePay_S (by omega), centipedePay_C,
      centipedeMover_sub_two hT h2]
    simp only [↓reduceIte]
    rw [hc2]
    linarith
  · rw [strict_utilityPref_iff, centipedePay_S (by omega), centipedePay_S (by omega),
      centipedeMover_sub_two hT h2, centipedeMover_sub_one hT h2]
    simp only [↓reduceIte, Fin.isValue, one_ne_zero]
    rw [hc2, hc1, max_eq_left (by linarith [(by exact_mod_cast h2 : (2 : ℝ) ≤ T)])]
    linarith
  · rw [strict_utilityPref_iff, centipedePay_S (by omega), centipedePay_C,
      centipedeMover_sub_one hT h2]
    simp only [↓reduceIte, Fin.isValue, one_ne_zero]
    rw [hc1]
    linarith

/-- The centipede game with the payoffs of Figure 107.1 (extended to every horizon). -/
abbrev centipedePayGame (T : ℕ) : ExtensiveGame (Fin 2) Bool :=
  centipedeGame T (fun i => UtilityPref (centipedePay T i)) fun _ => (claim_1_4_b _).1

/-- The game of Figure 107.1 (and every even horizon) is a member of the centipede family, so
its unique subgame perfect equilibrium is "stop always", and its Nash equilibria are the
profiles in which player 1 stops in period 1 and player 2 in period 2. -/
theorem centipedePayGame_equilibria (hT : Even T) (h2 : 2 ≤ T)
    (s : Profile (centipedeForm T).Strategy) :
    ((centipedePayGame T).IsSubgamePerfect s ↔ s = centipedeStopAll T) ∧
      ((centipedePayGame T).IsNashEquilibrium s ↔
        centipedeAct T s 0 = false ∧ centipedeAct T s 1 = false) :=
  ⟨(claim_6_5_h _ (centipedePay_isCentipedePref hT h2) hT h2 s).1,
    claim_6_5_j _ (centipedePay_isCentipedePref hT h2) hT h2 s⟩

/-! ### Exercise 108.1: ε-equilibria of the centipede game -/

/-- **Exercise 108.1** (O&R, p. 108). An `ε`-equilibrium of a strategic game with payoffs `u`:
a profile `a` such that no player has an alternative strategy that increases his payoff by
more than `ε`. -/
def IsEpsEquilibrium {ι : Type*} {S : ι → Type*} (u : ι → Profile S → ℝ) (ε : ℝ)
    (a : Profile S) : Prop :=
  ∀ i (b : Profile S), others b i = others a i → u i b ≤ u i a + ε

theorem centipedePay_S_le {m : ℕ} (hm : m < T) (i : Fin 2) :
    centipedePay T i (centS T m) ≤ (m : ℝ) + 1 := by
  rw [centipedePay_S hm]
  split_ifs
  · exact le_rfl
  · exact max_le (by linarith) (by positivity)

theorem centipedePay_S_ge {m : ℕ} (hm : m < T) (i : Fin 2) :
    (m : ℝ) - 1 ≤ centipedePay T i (centS T m) := by
  rw [centipedePay_S hm]
  split_ifs
  · linarith
  · exact le_max_left _ _

theorem centipedePay_C_le (i : Fin 2) : centipedePay T i (centC T) ≤ T := by
  rw [centipedePay_C]
  split_ifs <;> linarith

/-- **Exercise 108.1** (O&R, p. 108), with an explicit horizon: for `1 ≤ k ≤ T` and
`T ≥ 3/ε`, in the strategic form of the centipede game with the payoffs of Figure 107.1
(extended to horizon `T`) divided by `T`, the profile in which both players continue before
period `k` and stop from period `k` on is an `ε`-equilibrium, and the first player to stop does
so in period `k` (outcome `S(k)`). A deviation can only move the first stop to some period
`≤ k + 1`, which gains at most `3` before scaling. -/
theorem exercise_108_1_of_le {k : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T) {ε : ℝ} (hε : 0 < ε)
    (hTε : 3 / ε ≤ T) :
    IsEpsEquilibrium (fun i s => centipedePay T i ((centipedeForm T).outcome s) / T) ε
        (centipedeProfile T fun _ r => decide (r + 1 < k)) ∧
      (centipedeForm T).outcome (centipedeProfile T fun _ r => decide (r + 1 < k)) =
        centS T (k - 1) := by
  set s := centipedeProfile T fun _ r => decide (r + 1 < k) with hs
  have hact : ∀ r, r < T → centipedeAct T s r = decide (r + 1 < k) :=
    fun r hr => centipedeAct_profile _ hr
  have hout : (centipedeForm T).outcome s = centS T (k - 1) :=
    centipede_outcome_eq_S s (by omega) (fun r hr => by rw [hact r (by omega)]; simp; omega)
      (by rw [hact _ (by omega)]; simp; omega)
  refine ⟨fun i b hb => ?_, hout⟩
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hbact : ∀ r, r < T → centipedeMover r ≠ i → centipedeAct T b r = decide (r + 1 < k) :=
    fun r hr hp => (centipedeAct_of_others hb hp).trans (hact r hr)
  -- the deviation payoff is at most `k + 1`
  have hb : centipedePay T i ((centipedeForm T).outcome b) ≤ (k : ℝ) + 1 := by
    rcases centipede_outcome_spec b with ⟨q, hq, hpre, hstop, houtb⟩ | ⟨hall, houtb⟩
    · rw [houtb]
      have hqk : q ≤ k := by
        by_contra hqk
        by_cases hp : centipedeMover (k - 1) = i
        · have hpk : centipedeMover k ≠ i := by
            have := centipedeMover_succ_ne (k - 1)
            rwa [Nat.sub_add_cancel hk, hp] at this
          have := hpre k (by omega)
          rw [hbact k (by omega) hpk] at this
          simp at this
        · have := hpre (k - 1) (by omega)
          rw [hbact (k - 1) (by omega) hp] at this
          simp at this
          omega
      have : (q : ℝ) ≤ k := by exact_mod_cast hqk
      linarith [centipedePay_S_le hq i]
    · rw [houtb]
      have hkT' : k = T := by
        by_contra hkT'
        by_cases hp : centipedeMover (k - 1) = i
        · have hpk : centipedeMover k ≠ i := by
            have := centipedeMover_succ_ne (k - 1)
            rwa [Nat.sub_add_cancel hk, hp] at this
          have := hall k (by omega)
          rw [hbact k (by omega) hpk] at this
          simp at this
        · have := hall (k - 1) (by omega)
          rw [hbact (k - 1) (by omega) hp] at this
          simp at this
          omega
      have e : (T : ℝ) = k := by exact_mod_cast hkT'.symm
      linarith [centipedePay_C_le (T := T) i]
  have hsb : (k : ℝ) - 2 ≤ centipedePay T i ((centipedeForm T).outcome s) := by
    rw [hout]
    have := centipedePay_S_ge (T := T) (m := k - 1) (by omega) i
    rw [Nat.cast_sub hk] at this
    push_cast at this
    linarith
  have h3 : 3 ≤ ε * T := by
    rw [div_le_iff₀ hε] at hTε
    linarith
  change centipedePay T i ((centipedeForm T).outcome b) / T ≤
    centipedePay T i ((centipedeForm T).outcome s) / T + ε
  rw [div_le_iff₀ hTpos, add_mul, div_mul_cancel₀ _ hTpos.ne']
  linarith

/-- **Exercise 108.1** (O&R, p. 108). For every positive integer `k` and every `ε > 0` there is
a horizon `T` (even, `T ≥ k`) such that the strategic form of the centipede game with all payoffs
divided by `T` has an `ε`-equilibrium in which the first player to stop the game does so in
period `k`. (Payoffs: Figure 107.1 extended to horizon `T`; see `centipedePay`.) -/
theorem exercise_108_1 {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, Even T ∧ k ≤ T ∧ ∃ s : Profile (centipedeForm T).Strategy,
      IsEpsEquilibrium (fun i s => centipedePay T i ((centipedeForm T).outcome s) / T) ε s ∧
        (centipedeForm T).outcome s = centS T (k - 1) := by
  refine ⟨2 * (k + ⌈3 / ε⌉₊), ⟨k + ⌈3 / ε⌉₊, two_mul _⟩, by omega, _,
    exercise_108_1_of_le hk (by omega) hε ?_⟩
  have := Nat.le_ceil (3 / ε)
  push_cast
  have : (0 : ℝ) ≤ k := by positivity
  linarith

/-! ### The chain-store game (§6.5.1): game form -/

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A)

/-- If player `i` does not move at `h`, a profile with the same strategies for the others takes
the same action at `h`. -/
theorem act_of_others {s t : Profile F.Strategy} {i : N} (hst : others t i = others s i)
    {h : List A} (hh : F.IsNonterminal h) (hp : F.player h ≠ i) : F.act t h hh = F.act s h hh := by
  unfold act
  rw [others_eq_others_iff.mp hst _ hp]

/-- A deviation at `h` (`deviateAt`) does not change the action at any other history. -/
theorem act_update_deviateAt_of_ne [DecidableEq N] [DecidableEq A] (s : Profile F.Strategy)
    {h : List A} {a : A} (ha : h ++ [a] ∈ F.H) {g : List A} (hg : F.IsNonterminal g)
    (hne : g ≠ h) :
    F.act (update s (F.player h) (F.deviateAt (s (F.player h)) h a ha)) g hg = F.act s g hg := by
  by_cases hp : F.player g = F.player h
  · rw [F.act_update_self s _ hg hp, F.act_eq_strat s hg hp]
    simp [deviateAt, hne]
  · exact F.act_update_of_ne s _ hg hp

end ExtensiveGameForm

/-- One step of the chain-store's state: `(j, p)` means `j` periods completed and, if `p`, the
challenger of period `j + 1` has entered and the chain-store has not yet responded. -/
def chainStoreNext (st : ℕ × Bool) (b : Bool) : ℕ × Bool :=
  if st.2 then (st.1 + 1, false) else if b then (st.1, true) else (st.1 + 1, false)

/-- The state after a history (read in book order). -/
def chainStorePos (h : List Bool) : ℕ × Bool := h.foldl chainStoreNext (0, false)

/-- The number of periods begun after a history. -/
def chainStoreCount (h : List Bool) : ℕ :=
  (chainStorePos h).1 + if (chainStorePos h).2 then 1 else 0

@[simp] theorem chainStorePos_nil : chainStorePos [] = (0, false) := rfl

theorem chainStorePos_append_singleton (h : List Bool) (b : Bool) :
    chainStorePos (h ++ [b]) = chainStoreNext (chainStorePos h) b := by
  simp [chainStorePos, List.foldl_append]

theorem chainStoreCount_append_singleton (h : List Bool) (b : Bool) :
    chainStoreCount (h ++ [b]) = chainStoreCount h + if (chainStorePos h).2 then 0 else 1 := by
  unfold chainStoreCount
  rw [chainStorePos_append_singleton]
  unfold chainStoreNext
  rcases (chainStorePos h) with ⟨j, p⟩
  cases p <;> cases b <;> simp

theorem chainStoreCount_le_append (h h' : List Bool) :
    chainStoreCount h ≤ chainStoreCount (h ++ h') := by
  induction h' using List.reverseRecOn with
  | nil => simp
  | append_singleton l b ih =>
    rw [← List.append_assoc, chainStoreCount_append_singleton]
    omega

/-- **Claim** (O&R, §6.5.1, pp. 105-106). The game form of the chain-store game with `K`
cities, with the per-period outcomes flattened into actions (`Out ↦ [false]`,
`(In, c) ↦ [true, c]`, `c = true` meaning `C`): the histories are those in which at most `K`
periods have begun; the player function gives `CS` (`none`) after an entry and challenger `k`
(`some k`, the book's player `k + 1`) after `k` completed periods. -/
def chainStoreForm (K : ℕ) : ExtensiveGameForm (Option (Fin K)) Bool where
  H := {h | chainStoreCount h ≤ K}
  nil_mem := by simp [chainStoreCount]
  mem_of_append_mem h h' hm := le_trans (chainStoreCount_le_append h h') hm
  player h := if (chainStorePos h).2 then none
    else if hk : (chainStorePos h).1 < K then some ⟨(chainStorePos h).1, hk⟩ else none

variable {K : ℕ}

theorem chainStore_mem_iff {h : List Bool} :
    h ∈ (chainStoreForm K).H ↔ chainStoreCount h ≤ K :=
  Iff.rfl

theorem chainStore_mem_append_singleton {h : List Bool} {b : Bool} :
    h ++ [b] ∈ (chainStoreForm K).H ↔
      chainStoreCount h + (if (chainStorePos h).2 then 0 else 1) ≤ K := by
  rw [chainStore_mem_iff, chainStoreCount_append_singleton]

theorem chainStore_isNonterminal_iff {h : List Bool} :
    (chainStoreForm K).IsNonterminal h ↔
      chainStoreCount h ≤ K ∧ ((chainStorePos h).2 = true ∨ chainStoreCount h < K) := by
  rw [ExtensiveGameForm.isNonterminal_iff]
  constructor
  · rintro ⟨b, hb⟩
    rw [chainStore_mem_append_singleton] at hb
    by_cases hp : (chainStorePos h).2 = true
    · simp only [hp, ↓reduceIte] at hb
      exact ⟨by omega, Or.inl hp⟩
    · simp only [Bool.not_eq_true] at hp
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at hb
      exact ⟨by omega, Or.inr (by omega)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨true, chainStore_mem_append_singleton.mpr ?_⟩
    rcases h2 with h2 | h2
    · simp [h2, h1]
    · split_ifs <;> omega

/-- Every action is available after a nonterminal history. -/
theorem chainStore_mem_of_isNonterminal {h : List Bool}
    (hh : (chainStoreForm K).IsNonterminal h) (b : Bool) : h ++ [b] ∈ (chainStoreForm K).H := by
  obtain ⟨h1, h2⟩ := chainStore_isNonterminal_iff.mp hh
  rw [chainStore_mem_append_singleton]
  rcases h2 with h2 | h2
  · simp [h2, h1]
  · split_ifs <;> omega

/-- After a valid history with a pending entry, fewer than `K` periods are completed. -/
theorem chainStore_lt_of_pending {h : List Bool} (hh : h ∈ (chainStoreForm K).H)
    (hp : (chainStorePos h).2 = true) : (chainStorePos h).1 < K := by
  have : chainStoreCount h ≤ K := hh
  unfold chainStoreCount at this
  simp only [hp, ↓reduceIte] at this
  omega

/-- The terminal (non-nonterminal) histories are those after which all `K` periods are
completed. -/
theorem chainStorePos_of_not_isNonterminal {h : List Bool} (hh : h ∈ (chainStoreForm K).H)
    (hn : ¬(chainStoreForm K).IsNonterminal h) : chainStorePos h = (K, false) := by
  have hc : chainStoreCount h ≤ K := hh
  rw [chainStore_isNonterminal_iff] at hn
  simp only [not_and, not_or, not_lt] at hn
  have h2 := (hn hc).1
  have h3 := (hn hc).2
  simp only [Bool.not_eq_true] at h2
  unfold chainStoreCount at hc h3
  simp only [h2, Bool.false_eq_true, ↓reduceIte, add_zero] at hc h3
  exact Prod.ext (by omega) h2

theorem chainStore_player_of_pending {h : List Bool} (hp : (chainStorePos h).2 = true) :
    (chainStoreForm K).player h = none := by
  simp [chainStoreForm, hp]

theorem chainStore_player_of_not_pending {h : List Bool} (hp : (chainStorePos h).2 = false)
    (hk : (chainStorePos h).1 < K) :
    (chainStoreForm K).player h = some ⟨(chainStorePos h).1, hk⟩ := by
  simp [chainStoreForm, hp, hk]

theorem chainStore_length_le (h : List Bool) :
    h.length ≤ 2 * (chainStorePos h).1 + if (chainStorePos h).2 then 1 else 0 := by
  induction h using List.reverseRecOn with
  | nil => simp
  | append_singleton l b ih =>
    rw [chainStorePos_append_singleton]
    unfold chainStoreNext
    rcases hl : chainStorePos l with ⟨j, p⟩
    rw [hl] at ih
    cases p <;> cases b <;> simp at ih ⊢ <;> omega

theorem chainStore_hasFiniteHorizon (K : ℕ) : (chainStoreForm K).HasFiniteHorizon :=
  ⟨2 * K, fun h hh => by
    have h1 := chainStore_length_le h
    have h2 : chainStoreCount h ≤ K := hh
    unfold chainStoreCount at h2
    split_ifs at h1 h2 <;> omega⟩

theorem chainStore_isFinite (K : ℕ) : (chainStoreForm K).H.Finite := by
  obtain ⟨L, hL⟩ := chainStore_hasFiniteHorizon K
  exact (List.finite_length_le Bool L).subset fun h hh => hL h hh

/-! ### The chain-store game: flattening per-period outcomes -/

/-- The actions of one period: `Out ↦ [false]`, `(In, c) ↦ [true, c]` (`none` = `Out`,
`some c` = `(In, c)`, `c = true` meaning `C`). -/
def chainStoreChunk : Option Bool → List Bool
  | none => [false]
  | some c => [true, c]

/-- The history of a sequence of per-period outcomes (an element of the book's `Qᵏ`). -/
def chainStoreFlatten (q : List (Option Bool)) : List Bool := q.flatMap chainStoreChunk

theorem chainStoreFlatten_append_singleton (q : List (Option Bool)) (x : Option Bool) :
    chainStoreFlatten (q ++ [x]) = chainStoreFlatten q ++ chainStoreChunk x := by
  simp [chainStoreFlatten, List.flatMap_append]

theorem chainStorePos_flatten (q : List (Option Bool)) :
    chainStorePos (chainStoreFlatten q) = (q.length, false) := by
  induction q using List.reverseRecOn with
  | nil => rfl
  | append_singleton q x ih =>
    rw [chainStoreFlatten_append_singleton]
    cases x with
    | none =>
      rw [chainStoreChunk, chainStorePos_append_singleton, ih]
      simp [chainStoreNext]
    | some c =>
      rw [chainStoreChunk, show [true, c] = [true] ++ [c] from rfl, ← List.append_assoc,
        chainStorePos_append_singleton, chainStorePos_append_singleton, ih]
      simp [chainStoreNext]

theorem chainStorePos_flatten_in (q : List (Option Bool)) :
    chainStorePos (chainStoreFlatten q ++ [true]) = (q.length, true) := by
  rw [chainStorePos_append_singleton, chainStorePos_flatten]
  simp [chainStoreNext]

/-- Every history is either a sequence of completed periods or such a sequence followed by an
entry. -/
theorem chainStore_parse (h : List Bool) :
    ∃ q, h = chainStoreFlatten q ∨ h = chainStoreFlatten q ++ [true] := by
  induction h using List.reverseRecOn with
  | nil => exact ⟨[], Or.inl rfl⟩
  | append_singleton l b ih =>
    obtain ⟨q, rfl | rfl⟩ := ih
    · cases b with
      | false => exact ⟨q ++ [none], Or.inl (by rw [chainStoreFlatten_append_singleton]; rfl)⟩
      | true => exact ⟨q, Or.inr rfl⟩
    · exact ⟨q ++ [some b], Or.inl (by
        rw [chainStoreFlatten_append_singleton, List.append_assoc]; rfl)⟩

theorem chainStoreCount_flatten (q : List (Option Bool)) :
    chainStoreCount (chainStoreFlatten q) = q.length := by
  simp [chainStoreCount, chainStorePos_flatten]

theorem chainStoreCount_flatten_in (q : List (Option Bool)) :
    chainStoreCount (chainStoreFlatten q ++ [true]) = q.length + 1 := by
  simp [chainStoreCount, chainStorePos_flatten_in]

/-- **Claim** (O&R, §6.5.1, p. 106). The histories of the chain-store game, as printed:
`H = (∪_{k=0}^{K} Qᵏ) ∪ (∪_{k=0}^{K-1} Qᵏ × {In})`, with the player function `P(h) = k + 1` on
`Qᵏ` (`k < K`) and `P(h) = CS` on `Qᵏ × {In}` (sequences of per-period outcomes flattened into
actions by `chainStoreFlatten`). -/
theorem claim_6_5_b_histories (h : List Bool) :
    h ∈ (chainStoreForm K).H ↔
      ∃ q : List (Option Bool), (h = chainStoreFlatten q ∧ q.length ≤ K) ∨
        (h = chainStoreFlatten q ++ [true] ∧ q.length < K) := by
  constructor
  · intro hh
    obtain ⟨q, rfl | rfl⟩ := chainStore_parse h
    · exact ⟨q, Or.inl ⟨rfl, by
        have : chainStoreCount (chainStoreFlatten q) ≤ K := hh
        rwa [chainStoreCount_flatten] at this⟩⟩
    · exact ⟨q, Or.inr ⟨rfl, by
        have : chainStoreCount (chainStoreFlatten q ++ [true]) ≤ K := hh
        rw [chainStoreCount_flatten_in] at this
        omega⟩⟩
  · rintro ⟨q, ⟨rfl, hq⟩ | ⟨rfl, hq⟩⟩
    · change chainStoreCount _ ≤ K
      rw [chainStoreCount_flatten]
      exact hq
    · change chainStoreCount _ ≤ K
      rw [chainStoreCount_flatten_in]
      omega

/-- **Claim** (O&R, §6.5.1, p. 106). The player function: challenger `k + 1` (`some k`) moves
after `k < K` completed periods, the chain-store (`none`) after an entry. -/
theorem claim_6_5_b_player (q : List (Option Bool)) (hq : q.length < K) :
    (chainStoreForm K).player (chainStoreFlatten q) = some ⟨q.length, hq⟩ ∧
      (chainStoreForm K).player (chainStoreFlatten q ++ [true]) = none := by
  constructor
  · simp [chainStoreForm, chainStorePos_flatten, hq]
  · exact chainStore_player_of_pending (by rw [chainStorePos_flatten_in])

/-! ### The chain-store game: payoffs -/

/-- The chain-store's payoff in one city (Figure 105.1): `Out ↦ 5`, `(In, C) ↦ 2`,
`(In, F) ↦ 0`. -/
noncomputable def chainStoreCityCS : Option Bool → ℝ
  | none => 5
  | some true => 2
  | some false => 0

/-- A challenger's payoff in its city (Figure 105.1): `Out ↦ 1`, `(In, C) ↦ 2`,
`(In, F) ↦ 0`. -/
noncomputable def chainStoreCityEnt : Option Bool → ℝ
  | none => 1
  | some true => 2
  | some false => 0

/-- **Figure 105.1** (O&R, p. 105). The payoffs in city `k`: the chain-store prefers `Out` to
`(In, C)` to `(In, F)`; challenger `k` prefers `(In, C)` to `Out` to `(In, F)`. -/
theorem figure_105_1 :
    chainStoreCityCS (some true) < chainStoreCityCS none ∧
      chainStoreCityCS (some false) < chainStoreCityCS (some true) ∧
      chainStoreCityEnt none < chainStoreCityEnt (some true) ∧
      chainStoreCityEnt (some false) < chainStoreCityEnt none := by
  simp only [chainStoreCityCS, chainStoreCityEnt]
  norm_num

/-- The payoff to player `i` of the action `b` taken in the state `st`: the chain-store gets
its city payoff when an entrant stays out (`5`) or when it responds to an entry (`2` for `C`,
`0` for `F`); challenger `k` gets its city payoff in period `k + 1` only. -/
noncomputable def chainStoreEvent (K : ℕ) (i : Option (Fin K)) (st : ℕ × Bool) (b : Bool) :
    ℝ :=
  match i with
  | none => if st.2 then (if b then 2 else 0) else (if b then 0 else 5)
  | some k => if st.1 = k.1 then
      (if st.2 then (if b then 2 else 0) else (if b then 0 else 1)) else 0

/-- Accumulated payoffs along a list of actions from the state `st`. -/
noncomputable def chainStorePayAux (K : ℕ) (i : Option (Fin K)) :
    ℕ × Bool → List Bool → ℝ
  | _, [] => 0
  | st, b :: r => chainStoreEvent K i st b + chainStorePayAux K i (chainStoreNext st b) r

/-- The payoff of player `i` along a finite history. -/
noncomputable def chainStorePayList (K : ℕ) (i : Option (Fin K)) (h : List Bool) : ℝ :=
  chainStorePayAux K i (0, false) h

theorem chainStorePayAux_append (i : Option (Fin K)) (h w : List Bool) (st : ℕ × Bool) :
    chainStorePayAux K i st (h ++ w) =
      chainStorePayAux K i st h + chainStorePayAux K i (h.foldl chainStoreNext st) w := by
  induction h generalizing st with
  | nil => simp [chainStorePayAux]
  | cons b r ih =>
    simp only [List.cons_append, chainStorePayAux, ih, List.foldl_cons]
    ring

@[simp] theorem chainStorePayList_nil (i : Option (Fin K)) : chainStorePayList K i [] = 0 :=
  rfl

theorem chainStorePayList_append_singleton (i : Option (Fin K)) (h : List Bool) (b : Bool) :
    chainStorePayList K i (h ++ [b]) =
      chainStorePayList K i h + chainStoreEvent K i (chainStorePos h) b := by
  simp [chainStorePayList, chainStorePayAux_append, chainStorePayAux, chainStorePos]

/-- The payoffs in the chain-store game on terminal histories: the chain-store's is the sum of
its city payoffs, challenger `k`'s its payoff in its own city (Figure 105.1). -/
noncomputable def chainStorePay (K : ℕ) (i : Option (Fin K)) (z : (chainStoreForm K).Terminal) :
    ℝ :=
  Sum.elim (chainStorePayList K i) (fun _ => 0) z.1

/-- **Claim** (O&R, §6.5.1, pp. 105-106). The chain-store game with `K` cities: the game form
`chainStoreForm K` with the payoffs `chainStorePay K`. -/
abbrev chainStoreGame (K : ℕ) : ExtensiveGame (Option (Fin K)) Bool where
  form := chainStoreForm K
  pref i := UtilityPref (chainStorePay K i)
  isPreference _ := (claim_1_4_b _).1

theorem chainStorePayList_flatten_cs (q : List (Option Bool)) :
    chainStorePayList K none (chainStoreFlatten q) = (q.map chainStoreCityCS).sum := by
  induction q using List.reverseRecOn with
  | nil => rfl
  | append_singleton q x ih =>
    rw [chainStoreFlatten_append_singleton, List.map_append, List.sum_append, ← ih]
    cases x with
    | none =>
      simp [chainStoreChunk, chainStorePayList_append_singleton, chainStorePos_flatten,
        chainStoreEvent, chainStoreCityCS]
    | some c =>
      rw [chainStoreChunk, show [true, c] = [true] ++ [c] from rfl, ← List.append_assoc,
        chainStorePayList_append_singleton, chainStorePayList_append_singleton,
        chainStorePos_flatten_in, chainStorePos_flatten]
      cases c <;> simp [chainStoreEvent, chainStoreCityCS]

theorem chainStorePayList_flatten_ent (q : List (Option Bool)) (k : Fin K) :
    chainStorePayList K (some k) (chainStoreFlatten q) =
      if hk : k.1 < q.length then chainStoreCityEnt q[k.1] else 0 := by
  induction q using List.reverseRecOn with
  | nil => simp [chainStoreFlatten]
  | append_singleton q x ih =>
    rw [chainStoreFlatten_append_singleton]
    have hev : ∀ (p b : Bool), chainStoreEvent K (some k) (q.length, p) b =
        if q.length = k.1 then
          (if p then (if b then 2 else 0) else (if b then 0 else 1)) else 0 := fun _ _ => rfl
    have hval : chainStorePayList K (some k) (chainStoreFlatten q ++ chainStoreChunk x) =
        chainStorePayList K (some k) (chainStoreFlatten q) +
          if q.length = k.1 then chainStoreCityEnt x else 0 := by
      cases x with
      | none =>
        rw [chainStoreChunk, chainStorePayList_append_singleton, chainStorePos_flatten, hev]
        by_cases hq : q.length = k.1 <;> simp [hq, chainStoreCityEnt]
      | some c =>
        rw [chainStoreChunk, show [true, c] = [true] ++ [c] from rfl, ← List.append_assoc,
          chainStorePayList_append_singleton, chainStorePayList_append_singleton,
          chainStorePos_flatten_in, chainStorePos_flatten, hev, hev]
        cases c <;> by_cases hq : q.length = k.1 <;> simp [hq, chainStoreCityEnt]
    rw [hval, ih]
    simp only [List.length_append, List.length_singleton]
    by_cases h1 : k.1 < q.length
    · have h1' : k.1 < q.length + 1 := by omega
      have h1'' : q.length ≠ k.1 := by omega
      simp only [h1, h1', h1'', ↓reduceDIte, ↓reduceIte, List.getElem_append_left h1]
      ring
    · by_cases h2 : k.1 = q.length
      · simp [h2]
      · have h2' : ¬k.1 < q.length + 1 := by omega
        simp only [h1, h2', Ne.symm h2, ↓reduceDIte, ↓reduceIte]
        ring

/-- **Claim** (O&R, §6.5.1, p. 106). Payoffs: at a terminal history with per-period outcomes
`q` (`|q| = K`), the chain-store's payoff is the sum of its payoffs in the `K` cities and
challenger `k`'s is its payoff in city `k` (Figure 105.1). -/
theorem claim_6_5_b_payoff (q : List (Option Bool)) (hq : q.length = K)
    (hz : (chainStoreForm K).IsTerminal (Sum.inl (chainStoreFlatten q))) :
    chainStorePay K none ⟨_, hz⟩ = (q.map chainStoreCityCS).sum ∧
      ∀ k : Fin K, chainStorePay K (some k) ⟨_, hz⟩ = chainStoreCityEnt (q[k.1]'(hq ▸ k.2)) := by
  refine ⟨chainStorePayList_flatten_cs q, fun k => ?_⟩
  change chainStorePayList K (some k) _ = _
  have hk : k.1 < q.length := hq ▸ k.2
  simp only [chainStorePayList_flatten_ent, hk, ↓reduceDIte]

/-! ### The chain-store game: values of profiles -/

theorem chainStorePay_outcomeFrom_step (s : Profile (chainStoreForm K).Strategy)
    (i : Option (Fin K)) {h : List Bool} (hh : (chainStoreForm K).IsNonterminal h) :
    chainStorePay K i ((chainStoreForm K).outcomeFrom s h hh.1) =
      chainStorePay K i ((chainStoreForm K).outcomeFrom s (h ++ [(chainStoreForm K).act s h hh])
        ((chainStoreForm K).act_mem s h hh)) := by
  rw [(chainStoreForm K).outcomeFrom_eq_append_act s hh]

theorem chainStorePay_outcomeFrom_terminal (s : Profile (chainStoreForm K).Strategy)
    (i : Option (Fin K)) {h : List Bool} (hh : h ∈ (chainStoreForm K).H)
    (hn : ¬(chainStoreForm K).IsNonterminal h) :
    chainStorePay K i ((chainStoreForm K).outcomeFrom s h hh) = chainStorePayList K i h := by
  rw [(chainStoreForm K).outcomeFrom_of_not_isNonterminal s hh hn]
  rfl

/-- Bounding the payoff from a history by backward induction: if a function `B` of the state
dominates, at every nonterminal history (in a region `R` closed under play), the payoff of the
action `s` takes there plus `B` of the next state, and is nonnegative at the end, then the
payoff from `h` under `s` is at most the payoff of `h` plus `B` of its state. -/
theorem chainStore_value_le (s : Profile (chainStoreForm K).Strategy) (i : Option (Fin K))
    (B : ℕ × Bool → ℝ) (R : ℕ × Bool → Prop) (hR : ∀ st b, R st → R (chainStoreNext st b))
    (hstep : ∀ h (hh : (chainStoreForm K).IsNonterminal h), R (chainStorePos h) →
      chainStoreEvent K i (chainStorePos h) ((chainStoreForm K).act s h hh) +
        B (chainStoreNext (chainStorePos h) ((chainStoreForm K).act s h hh)) ≤
          B (chainStorePos h))
    (hend : R (K, false) → 0 ≤ B (K, false)) :
    ∀ h (hh : h ∈ (chainStoreForm K).H), R (chainStorePos h) →
      chainStorePay K i ((chainStoreForm K).outcomeFrom s h hh) ≤
        chainStorePayList K i h + B (chainStorePos h) := by
  have key := (chainStoreForm K).hasFiniteHorizon_induction (chainStore_hasFiniteHorizon K)
    (P := fun h => ∀ hh : h ∈ (chainStoreForm K).H, R (chainStorePos h) →
      chainStorePay K i ((chainStoreForm K).outcomeFrom s h hh) ≤
        chainStorePayList K i h + B (chainStorePos h)) fun h _ ih hh' hRh => by
    by_cases hn : (chainStoreForm K).IsNonterminal h
    · rw [chainStorePay_outcomeFrom_step s i hn]
      have := ih _ ((chainStoreForm K).act_mem s h hn) ((chainStoreForm K).act_mem s h hn)
        (by rw [chainStorePos_append_singleton]; exact hR _ _ hRh)
      rw [chainStorePayList_append_singleton, chainStorePos_append_singleton] at this
      linarith [hstep h hn hRh]
    · rw [chainStorePay_outcomeFrom_terminal s i hh' hn]
      have hp := chainStorePos_of_not_isNonterminal hh' hn
      rw [hp] at hRh ⊢
      linarith [hend hRh]
  exact fun h hh hRh => key h hh hh hRh

/-- The lower-bound version of `chainStore_value_le`. -/
theorem chainStore_value_ge (s : Profile (chainStoreForm K).Strategy) (i : Option (Fin K))
    (B : ℕ × Bool → ℝ) (R : ℕ × Bool → Prop) (hR : ∀ st b, R st → R (chainStoreNext st b))
    (hstep : ∀ h (hh : (chainStoreForm K).IsNonterminal h), R (chainStorePos h) →
      B (chainStorePos h) ≤
        chainStoreEvent K i (chainStorePos h) ((chainStoreForm K).act s h hh) +
          B (chainStoreNext (chainStorePos h) ((chainStoreForm K).act s h hh)))
    (hend : R (K, false) → B (K, false) ≤ 0) :
    ∀ h (hh : h ∈ (chainStoreForm K).H), R (chainStorePos h) →
      chainStorePayList K i h + B (chainStorePos h) ≤
        chainStorePay K i ((chainStoreForm K).outcomeFrom s h hh) := by
  have key := (chainStoreForm K).hasFiniteHorizon_induction (chainStore_hasFiniteHorizon K)
    (P := fun h => ∀ hh : h ∈ (chainStoreForm K).H, R (chainStorePos h) →
      chainStorePayList K i h + B (chainStorePos h) ≤
        chainStorePay K i ((chainStoreForm K).outcomeFrom s h hh)) fun h _ ih hh' hRh => by
    by_cases hn : (chainStoreForm K).IsNonterminal h
    · rw [chainStorePay_outcomeFrom_step s i hn]
      have := ih _ ((chainStoreForm K).act_mem s h hn) ((chainStoreForm K).act_mem s h hn)
        (by rw [chainStorePos_append_singleton]; exact hR _ _ hRh)
      rw [chainStorePayList_append_singleton, chainStorePos_append_singleton] at this
      linarith [hstep h hn hRh]
    · rw [chainStorePay_outcomeFrom_terminal s i hh' hn]
      have hp := chainStorePos_of_not_isNonterminal hh' hn
      rw [hp] at hRh ⊢
      linarith [hend hRh]
  exact fun h hh hRh => key h hh hh hRh

/-- Challenger `k`'s payoff is settled once period `k + 1` is over: from any history after which
more than `k` periods are completed, its payoff is its payoff along that history. -/
theorem chainStore_value_settled (s : Profile (chainStoreForm K).Strategy) (k : Fin K)
    {h : List Bool} (hh : h ∈ (chainStoreForm K).H) (hk : k.1 < (chainStorePos h).1) :
    chainStorePay K (some k) ((chainStoreForm K).outcomeFrom s h hh) =
      chainStorePayList K (some k) h := by
  have hR : ∀ st b, k.1 < st.1 → k.1 < (chainStoreNext st b).1 := by
    intro st b hst
    unfold chainStoreNext
    split_ifs <;> simp <;> omega
  have hev : ∀ st b, k.1 < st.1 → chainStoreEvent K (some k) st b = 0 := by
    intro st b hst
    have : st.1 ≠ k.1 := by omega
    simp only [chainStoreEvent, this, ↓reduceIte]
  have h1 := chainStore_value_le s (some k) (fun _ => 0) (fun st => k.1 < st.1) hR
    (fun h' _ hR' => by rw [hev _ _ hR']; simp) (fun _ => le_rfl) h hh hk
  have h2 := chainStore_value_ge s (some k) (fun _ => 0) (fun st => k.1 < st.1) hR
    (fun h' _ hR' => by rw [hev _ _ hR']; simp) (fun _ => le_rfl) h hh hk
  simp only [add_zero] at h1 h2
  exact le_antisymm h1 h2

/-! ### The chain-store game: plays along a sequence of per-period outcomes -/

theorem chainStore_flatten_mem {q : List (Option Bool)} (hq : q.length ≤ K) :
    chainStoreFlatten q ∈ (chainStoreForm K).H := by
  change chainStoreCount _ ≤ K
  rw [chainStoreCount_flatten]
  exact hq

theorem chainStore_flatten_isNonterminal {q : List (Option Bool)} (hq : q.length < K) :
    (chainStoreForm K).IsNonterminal (chainStoreFlatten q) :=
  chainStore_isNonterminal_iff.mpr ⟨by rw [chainStoreCount_flatten]; omega,
    Or.inr (by rw [chainStoreCount_flatten]; exact hq)⟩

theorem chainStore_flatten_in_isNonterminal {q : List (Option Bool)} (hq : q.length < K) :
    (chainStoreForm K).IsNonterminal (chainStoreFlatten q ++ [true]) :=
  chainStore_isNonterminal_iff.mpr ⟨by rw [chainStoreCount_flatten_in]; omega,
    Or.inl (by rw [chainStorePos_flatten_in])⟩

/-- A profile that, in every period `m + 1`, lets the challenger enter iff the target outcome
`q[m]` is an entry, and then lets the chain-store respond as in `q[m]`, has the terminal history
`chainStoreFlatten q` as outcome. -/
theorem chainStore_outcome_of_follow (t : Profile (chainStoreForm K).Strategy)
    (q : List (Option Bool)) (hq : q.length = K)
    (hin : ∀ m (hm : m < K), (chainStoreForm K).act t (chainStoreFlatten (q.take m))
      (chainStore_flatten_isNonterminal (by simp; omega)) = (q.getD m none).isSome)
    (hresp : ∀ m (hm : m < K) c, q.getD m none = some c →
      (chainStoreForm K).act t (chainStoreFlatten (q.take m) ++ [true])
        (chainStore_flatten_in_isNonterminal (by simp; omega)) = c) :
    ((chainStoreForm K).outcome t).1 = Sum.inl (chainStoreFlatten q) := by
  have key : ∀ d m (hm : m ≤ K), K - m = d →
      (chainStoreForm K).outcomeFrom t _ (chainStore_flatten_mem (q := q.take m) (by simp; omega)) =
        (chainStoreForm K).outcomeFrom t _ (chainStore_flatten_mem (q := q) hq.le) := by
    intro d
    induction d with
    | zero =>
      intro m hm hd
      have hmK : m = K := by omega
      exact (chainStoreForm K).outcomeFrom_congr t (by rw [hmK, ← hq, List.take_length]) _ _
    | succ d ih =>
      intro m hm hd
      have hmK : m < K := by omega
      have hml : m < q.length := by omega
      have hnt := chainStore_flatten_isNonterminal (K := K) (q := q.take m) (by simp; omega)
      rw [(chainStoreForm K).outcomeFrom_eq_append_act t hnt,
        ← ih (m + 1) (by omega) (by omega)]
      have hact := hin m hmK
      have htake : q.take (m + 1) = q.take m ++ [q[m]] := List.take_succ_eq_append_getElem hml
      have hget : q.getD m none = q[m] := by simp [hml]
      rcases hx : q[m] with _ | c
      · refine (chainStoreForm K).outcomeFrom_congr t ?_ _ _
        rw [hact, htake, chainStoreFlatten_append_singleton, hget, hx]
        rfl
      · have hnt' := chainStore_flatten_in_isNonterminal (K := K) (q := q.take m)
          (by simp; omega)
        have e1 : chainStoreFlatten (q.take m) ++ [(chainStoreForm K).act t _ hnt] =
            chainStoreFlatten (q.take m) ++ [true] := by rw [hact, hget, hx]; rfl
        rw [(chainStoreForm K).outcomeFrom_congr t e1 _ hnt'.1,
          (chainStoreForm K).outcomeFrom_eq_append_act t hnt']
        refine (chainStoreForm K).outcomeFrom_congr t ?_ _ _
        rw [hresp m hmK c (by rw [hget, hx]), htake, chainStoreFlatten_append_singleton, hx,
          List.append_assoc]
        rfl
  have h0 := key K 0 (Nat.zero_le K) (by omega)
  have hterm : ¬(chainStoreForm K).IsNonterminal (chainStoreFlatten q) := by
    rw [chainStore_isNonterminal_iff, chainStoreCount_flatten, chainStorePos_flatten]
    simp [hq]
  change ((chainStoreForm K).outcomeFrom t [] _).1 = _
  have e0 : (chainStoreForm K).outcomeFrom t [] (chainStoreForm K).nil_mem =
      (chainStoreForm K).outcomeFrom t _ (chainStore_flatten_mem (q := q.take 0) (by simp)) :=
    (chainStoreForm K).outcomeFrom_congr t (by simp [chainStoreFlatten]) _ _
  rw [e0, h0, (chainStoreForm K).outcomeFrom_of_not_isNonterminal t _ hterm]

/-- The strategy of player `i` that plays `f h` after every history `h` at which it moves. -/
def chainStoreStrat (K : ℕ) (i : Option (Fin K)) (f : List Bool → Bool) :
    (chainStoreForm K).Strategy i :=
  fun g => ⟨f g.1, chainStore_mem_of_isNonterminal g.2.1 _⟩

/-- The profile in which the mover at every history `h` plays `f h`. -/
def chainStoreProfile (K : ℕ) (f : List Bool → Bool) : Profile (chainStoreForm K).Strategy :=
  fun i => chainStoreStrat K i f

theorem chainStore_act_profile (f : List Bool → Bool) {h : List Bool}
    (hh : (chainStoreForm K).IsNonterminal h) :
    (chainStoreForm K).act (chainStoreProfile K f) h hh = f h :=
  rfl

theorem chainStore_pos_of_player_some {h : List Bool} {k : Fin K}
    (hk : (chainStoreForm K).player h = some k) :
    (chainStorePos h).2 = false ∧ (chainStorePos h).1 = k.1 := by
  by_cases h1 : (chainStorePos h).2 = true
  · rw [chainStore_player_of_pending h1] at hk
    cases hk
  · have h1' : (chainStorePos h).2 = false := by simpa using h1
    by_cases h2 : (chainStorePos h).1 < K
    · rw [chainStore_player_of_not_pending h1' h2] at hk
      simp only [Option.some.injEq] at hk
      exact ⟨h1', by rw [← hk]⟩
    · have : (chainStoreForm K).player h = none := by simp [chainStoreForm, h1', h2]
      rw [this] at hk
      cases hk

theorem chainStore_player_of_isNonterminal {h : List Bool}
    (hh : (chainStoreForm K).IsNonterminal h) (hp : (chainStorePos h).2 = false) :
    ∃ hk : (chainStorePos h).1 < K,
      (chainStoreForm K).player h = some ⟨(chainStorePos h).1, hk⟩ := by
  obtain ⟨_, h2⟩ := chainStore_isNonterminal_iff.mp hh
  have hk : (chainStorePos h).1 < K := by
    rcases h2 with h2 | h2
    · rw [hp] at h2
      exact absurd h2 (by decide)
    · unfold chainStoreCount at h2
      simpa [hp] using h2
  exact ⟨hk, chainStore_player_of_not_pending hp hk⟩

/-! ### The chain-store game: Nash equilibria (claims 6_5_c, 6_5_d) -/

/-- **Claim** (O&R, §6.5.1, p. 106). Every terminal history in which the outcome in every period
is `Out` or `(In, C)` is the outcome of a Nash equilibrium. The equilibrium: every challenger
enters iff the target outcome in its period is `(In, C)`; the chain-store cooperates exactly in
those periods and fights elsewhere (its strategy depends only on the period). -/
theorem claim_6_5_c (q : List (Option Bool)) (hq : q.length = K)
    (hno : ∀ x ∈ q, x ≠ some false) :
    ∃ s, (chainStoreGame K).IsNashEquilibrium s ∧
      ((chainStoreForm K).outcome s).1 = Sum.inl (chainStoreFlatten q) := by
  set f : List Bool → Bool := fun h => decide (q.getD (chainStorePos h).1 none = some true)
    with hf
  set s := chainStoreProfile K f with hs
  have hget : ∀ m, q.getD m none = none ∨ q.getD m none = some true := by
    intro m
    by_cases hm : m < q.length
    · have hmem : q.getD m none ∈ q := by simp [hm]
      rcases hx : q.getD m none with _ | c
      · exact Or.inl rfl
      · cases c
        · exact absurd hx (hno _ hmem)
        · exact Or.inr rfl
    · left
      simp [hm]
  have hout : ((chainStoreForm K).outcome s).1 = Sum.inl (chainStoreFlatten q) := by
    refine chainStore_outcome_of_follow s q hq (fun m hm => ?_) (fun m hm c hc => ?_)
    · rw [chainStore_act_profile]
      change decide (q.getD (chainStorePos (chainStoreFlatten (q.take m))).1 none = some true) = _
      rw [chainStorePos_flatten, List.length_take, min_eq_left (by omega)]
      rcases hget m with h1 | h1 <;> rw [h1] <;> rfl
    · rw [chainStore_act_profile]
      change decide (q.getD (chainStorePos (chainStoreFlatten (q.take m) ++ [true])).1 none =
        some true) = _
      rw [chainStorePos_flatten_in, List.length_take, min_eq_left (by omega), hc]
      rcases hget m with h1 | h1
      · rw [h1] at hc
        cases hc
      · rw [h1] at hc
        cases hc
        rfl
  refine ⟨s, fun i t ht => ?_, hout⟩
  change chainStorePay K i _ ≤ chainStorePay K i _
  have hpays : chainStorePay K i ((chainStoreForm K).outcome s) =
      chainStorePayList K i (chainStoreFlatten q) := by
    unfold chainStorePay
    rw [hout]
    rfl
  rw [hpays]
  -- the actions of the players other than `i` are those of `s`
  have hother : ∀ h (hh : (chainStoreForm K).IsNonterminal h), (chainStoreForm K).player h ≠ i →
      (chainStoreForm K).act t h hh = f h :=
    fun h hh hp => (chainStoreForm K).act_of_others ht hh hp
  cases i with
  | none =>
    -- the chain-store
    let B : ℕ × Bool → ℝ := fun st =>
      if st.2 then 2 + ((q.drop (st.1 + 1)).map chainStoreCityCS).sum
      else ((q.drop st.1).map chainStoreCityCS).sum
    have hle := chainStore_value_le t none B (fun _ => True) (fun _ _ _ => trivial)
      (fun h hh _ => ?_) (fun _ => ?_) [] (chainStoreForm K).nil_mem trivial
    · exact hle.trans (le_of_eq (by
        simp [-List.getD_eq_getElem?_getD, B, chainStorePayList_flatten_cs]))
    · rcases hpos : chainStorePos h with ⟨j, p⟩
      cases p with
      | false =>
        obtain ⟨hk, hpl⟩ := chainStore_player_of_isNonterminal hh (by rw [hpos])
        have hjK : j < K := by simpa [hpos] using hk
        rw [hother h hh (by rw [hpl]; simp)]
        have hdrop : q.drop j = q.getD j none :: q.drop (j + 1) := by
          rw [List.drop_eq_getElem_cons (by omega)]
          simp [show j < q.length by omega]
        simp only [hf, hpos, B, hdrop, List.map_cons, List.sum_cons]
        rcases hget j with h1 | h1 <;>
          simp [-List.getD_eq_getElem?_getD, h1, chainStoreEvent, chainStoreNext, chainStoreCityCS]
      | true =>
        simp only [B, chainStoreNext, chainStoreEvent, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> norm_num
    · have : (q.map chainStoreCityCS).drop K = [] := List.drop_eq_nil_of_le (by simp [hq])
      simp [-List.getD_eq_getElem?_getD, B, this]
  | some k =>
    -- challenger `k`
    set g := chainStoreCityEnt (q.getD k.1 none) with hg
    have hg1 : 1 ≤ g := by
      rcases hget k.1 with h1 | h1 <;>
        simp [-List.getD_eq_getElem?_getD, hg, h1, chainStoreCityEnt]
    let B : ℕ × Bool → ℝ := fun st => if st.2 then
        (if st.1 < k.1 then g else if st.1 = k.1 then
          (if q.getD k.1 none = some true then 2 else 0) else 0)
      else (if st.1 ≤ k.1 then g else 0)
    have hle := chainStore_value_le t (some k) B (fun _ => True) (fun _ _ _ => trivial)
      (fun h hh _ => ?_) (fun _ => ?_) [] (chainStoreForm K).nil_mem trivial
    · have hk : k.1 < q.length := hq ▸ k.2
      refine hle.trans (le_of_eq ?_)
      simp only [chainStorePayList_nil, chainStorePos_nil, B, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_le, zero_add, chainStorePayList_flatten_ent, hk, ↓reduceDIte, hg]
      simp [hk]
    · rcases hpos : chainStorePos h with ⟨j, p⟩
      cases p with
      | false =>
        obtain ⟨hk, hpl⟩ := chainStore_player_of_isNonterminal hh (by rw [hpos])
        by_cases hjk : j = k.1
        · simp only [B, chainStoreNext, chainStoreEvent, hjk, ↓reduceIte]
          cases (chainStoreForm K).act t h hh
          · simp [-List.getD_eq_getElem?_getD, hg1]
          · rcases hget k.1 with h1 | h1 <;>
              simp [-List.getD_eq_getElem?_getD, h1, hg, chainStoreCityEnt]
        · have hne : (chainStoreForm K).player h ≠ some k := by
            rw [hpl]
            intro he
            apply hjk
            have := congrArg (fun o => Option.map Fin.val o) he
            simpa [hpos] using this
          rw [hother h hh hne]
          simp only [hf, hpos, B, chainStoreNext, chainStoreEvent, hjk, ↓reduceIte]
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · have h1 : j ≤ k.1 := hlt.le
            have h2 : j + 1 ≤ k.1 := hlt
            split_ifs <;> simp_all [-List.getD_eq_getElem?_getD]
          · have h1 : ¬j ≤ k.1 := by omega
            have h2 : ¬j + 1 ≤ k.1 := by omega
            have h3 : ¬j < k.1 := by omega
            split_ifs <;> simp_all [-List.getD_eq_getElem?_getD]
      | true =>
        rw [hother h hh (by rw [chainStore_player_of_pending (by rw [hpos])]; simp)]
        simp only [hf, hpos, B, chainStoreNext, chainStoreEvent, ↓reduceIte]
        rcases lt_trichotomy j k.1 with hlt | rfl | hgt
        · have h1 : j ≠ k.1 := by omega
          have h2 : j + 1 ≤ k.1 := hlt
          simp [-List.getD_eq_getElem?_getD, h1, h2, hlt]
        · rcases hget k.1 with h1 | h1 <;> simp [-List.getD_eq_getElem?_getD, h1]
        · have h1 : j ≠ k.1 := by omega
          have h2 : ¬j + 1 ≤ k.1 := by omega
          have h3 : ¬j < k.1 := by omega
          simp [-List.getD_eq_getElem?_getD, h1, h2, h3]
    · have : ¬K ≤ k.1 := by omega
      simp [-List.getD_eq_getElem?_getD, B, this]

/-- **Claim** (O&R, §6.5.1, p. 106). In any Nash equilibrium in which challenger `k` chooses
`Out` (on the equilibrium path: `(h, Out)` is an initial segment of the outcome, where `h` is a
history after which `k` moves), the chain-store's strategy specifies that it fights if `k`
enters. (Otherwise `k` would gain by entering: `2 > 1`.) -/
theorem claim_6_5_d {s : Profile (chainStoreForm K).Strategy}
    (hs : (chainStoreGame K).IsNashEquilibrium s) {h : List Bool} {k : Fin K}
    (hk : (chainStoreForm K).player h = some k) {z : List Bool}
    (hz : ((chainStoreForm K).outcome s).1 = Sum.inl z) (hpre : h ++ [false] <+: z)
    (hin : (chainStoreForm K).IsNonterminal (h ++ [true])) :
    (chainStoreForm K).act s (h ++ [true]) hin = false := by
  classical
  obtain ⟨hp2, hp1⟩ := chainStore_pos_of_player_some hk
  have hacts := (chainStoreForm K).acts_of_prefix_outcome s hz hpre
  obtain ⟨hnt, hout⟩ := hacts h.length (by simp)
  have e0 : (h ++ [false]).take h.length = h := by simp
  have hh : (chainStoreForm K).IsNonterminal h := e0 ▸ hnt
  have hsh : (chainStoreForm K).act s h hh = false := by
    rw [(chainStoreForm K).act_congr_hist s e0.symm hh hnt, hout]
    simp
  -- the outcome of `s` is reached through `h`, and gives `k` its payoff for `Out`
  have hpath : ∀ (t : Profile (chainStoreForm K).Strategy),
      (∀ j (hj : j < h.length) (hn : (chainStoreForm K).IsNonterminal (h.take j)),
        (chainStoreForm K).act t (h.take j) hn = (chainStoreForm K).act s (h.take j) hn) →
      (chainStoreForm K).outcome t = (chainStoreForm K).outcomeFrom t h hh.1 := by
    intro t ht
    refine (chainStoreForm K).outcome_eq_outcomeFrom_of_acts t hh.1 fun j hj => ?_
    have hj' : j < (h ++ [false]).length := by simp; omega
    obtain ⟨hn, he⟩ := hacts j hj'
    have e1 : (h ++ [false]).take j = h.take j := List.take_append_of_le_length hj.le
    refine ⟨e1 ▸ hn, ?_⟩
    rw [ht j hj, (chainStoreForm K).act_congr_hist s e1.symm _ hn, he]
    simp [List.getElem_append_left hj]
  have hvs : chainStorePay K (some k) ((chainStoreForm K).outcome s) =
      chainStorePayList K (some k) h + 1 := by
    rw [hpath s fun _ _ _ => rfl, chainStorePay_outcomeFrom_step s _ hh]
    have hm : h ++ [(chainStoreForm K).act s h hh] ∈ (chainStoreForm K).H :=
      (chainStoreForm K).act_mem s h hh
    rw [chainStore_value_settled s k hm (by
      rw [chainStorePos_append_singleton, hsh]
      simp [chainStoreNext, hp2, hp1]), chainStorePayList_append_singleton, hsh]
    simp [chainStoreEvent, hp2, hp1]
  by_contra hc
  rw [Bool.not_eq_false] at hc
  have hmem : h ++ [true] ∈ (chainStoreForm K).H := chainStore_mem_of_isNonterminal hh true
  set t := update s ((chainStoreForm K).player h)
    ((chainStoreForm K).deviateAt (s ((chainStoreForm K).player h)) h true hmem) with ht
  have hvt : chainStorePay K (some k) ((chainStoreForm K).outcome t) =
      chainStorePayList K (some k) h + 2 := by
    rw [hpath t fun j hj hn => (chainStoreForm K).act_update_deviateAt_of_ne s hmem hn (by
      intro he
      have := congrArg List.length he
      simp at this
      omega), ht, (chainStoreForm K).outcomeFrom_update_deviateAt s hh hmem,
      chainStorePay_outcomeFrom_step s _ hin]
    have hm : h ++ [true] ++ [(chainStoreForm K).act s (h ++ [true]) hin] ∈ (chainStoreForm K).H :=
      (chainStoreForm K).act_mem s _ hin
    have hpos1 : chainStorePos (h ++ [true]) = (k.1, true) := by
      rw [chainStorePos_append_singleton]
      simp [chainStoreNext, hp2, hp1]
    rw [chainStore_value_settled s k hm (by
      rw [chainStorePos_append_singleton, hpos1]
      simp [chainStoreNext]), chainStorePayList_append_singleton,
      chainStorePayList_append_singleton, hpos1, hc]
    simp [chainStoreEvent, hp2, hp1]
  have hne := hs _ t (others_update _ _ _)
  rw [hk] at hne
  change chainStorePay K (some k) _ ≤ chainStorePay K (some k) _ at hne
  rw [hvs, hvt] at hne
  linarith

/-! ### The chain-store game: the subgame perfect equilibrium (claim 6_5_e) -/

/-- The profile in which every challenger enters and the chain-store always cooperates. -/
def chainStoreSPE (K : ℕ) : Profile (chainStoreForm K).Strategy :=
  (chainStoreForm K).ofChoiceProfile (fun _ => true)
    fun _ hh => chainStore_mem_of_isNonterminal hh true

theorem chainStoreSPE_value_cs {h : List Bool} (hh : h ∈ (chainStoreForm K).H) :
    chainStorePay K none ((chainStoreForm K).outcomeFrom (chainStoreSPE K) h hh) =
      chainStorePayList K none h + 2 * ((K : ℝ) - (chainStorePos h).1) := by
  have hstep : ∀ st : ℕ × Bool, chainStoreEvent K none st true +
      2 * ((K : ℝ) - (chainStoreNext st true).1) = 2 * ((K : ℝ) - st.1) := by
    rintro ⟨j, p⟩
    cases p
    · simp [chainStoreEvent, chainStoreNext]
    · simp [chainStoreEvent, chainStoreNext]
      ring
  have h1 := chainStore_value_le (chainStoreSPE K) none (fun st => 2 * ((K : ℝ) - st.1))
    (fun _ => True) (fun _ _ _ => trivial) (fun h' _ _ => (hstep _).le) (fun _ => by simp) h hh
    trivial
  have h2 := chainStore_value_ge (chainStoreSPE K) none (fun st => 2 * ((K : ℝ) - st.1))
    (fun _ => True) (fun _ _ _ => trivial) (fun h' _ _ => (hstep _).ge) (fun _ => by simp) h hh
    trivial
  exact le_antisymm h1 h2

theorem chainStoreSPE_value_ent (k : Fin K) {h : List Bool} (hh : h ∈ (chainStoreForm K).H) :
    chainStorePay K (some k) ((chainStoreForm K).outcomeFrom (chainStoreSPE K) h hh) =
      chainStorePayList K (some k) h + if (chainStorePos h).1 ≤ k.1 then 2 else 0 := by
  have hstep : ∀ st : ℕ × Bool, chainStoreEvent K (some k) st true +
      (if (chainStoreNext st true).1 ≤ k.1 then (2 : ℝ) else 0) =
        if st.1 ≤ k.1 then 2 else 0 := by
    rintro ⟨j, p⟩
    rcases lt_trichotomy j k.1 with hlt | rfl | hgt
    · have h1 : j ≠ k.1 := by omega
      have h2 : j + 1 ≤ k.1 := hlt
      cases p <;> simp [chainStoreEvent, chainStoreNext, h1, h2, hlt.le]
    · cases p <;> simp [chainStoreEvent, chainStoreNext]
    · have h1 : j ≠ k.1 := by omega
      have h2 : ¬j + 1 ≤ k.1 := by omega
      have h3 : ¬j ≤ k.1 := by omega
      cases p <;> simp [chainStoreEvent, chainStoreNext, h1, h2, h3]
  have hend : ¬K ≤ k.1 := by omega
  have h1 := chainStore_value_le (chainStoreSPE K) (some k)
    (fun st => if st.1 ≤ k.1 then (2 : ℝ) else 0) (fun _ => True) (fun _ _ _ => trivial)
    (fun h' _ _ => (hstep _).le) (fun _ => by simp [hend]) h hh trivial
  have h2 := chainStore_value_ge (chainStoreSPE K) (some k)
    (fun st => if st.1 ≤ k.1 then (2 : ℝ) else 0) (fun _ => True) (fun _ _ _ => trivial)
    (fun h' _ _ => (hstep _).ge) (fun _ => by simp [hend]) h hh trivial
  exact le_antisymm h1 h2

/-- Under "always enter, always cooperate", the mover at every nonterminal history strictly
prefers its action (`In`, respectively `C`) to the alternative. -/
theorem chainStoreSPE_strict {h : List Bool} (hh : (chainStoreForm K).IsNonterminal h) :
    Strict ((chainStoreGame K).pref ((chainStoreForm K).player h))
      ((chainStoreForm K).outcomeFrom (chainStoreSPE K) (h ++ [true])
        (chainStore_mem_of_isNonterminal hh true))
      ((chainStoreForm K).outcomeFrom (chainStoreSPE K) (h ++ [false])
        (chainStore_mem_of_isNonterminal hh false)) := by
  rw [strict_utilityPref_iff]
  rcases hpos : chainStorePos h with ⟨j, p⟩
  cases p with
  | false =>
    obtain ⟨hk, hpl⟩ := chainStore_player_of_isNonterminal hh (by rw [hpos])
    have hk' : j < K := by rw [hpos] at hk; exact hk
    have hpl' : (chainStoreForm K).player h = some ⟨j, hk'⟩ := by
      rw [hpl]
      congr 1
      ext
      simp [hpos]
    rw [hpl', chainStoreSPE_value_ent, chainStoreSPE_value_ent, chainStorePayList_append_singleton,
      chainStorePayList_append_singleton, chainStorePos_append_singleton,
      chainStorePos_append_singleton, hpos]
    simp [chainStoreEvent, chainStoreNext]
  | true =>
    rw [chainStore_player_of_pending (by rw [hpos]), chainStoreSPE_value_cs,
      chainStoreSPE_value_cs, chainStorePayList_append_singleton,
      chainStorePayList_append_singleton, chainStorePos_append_singleton,
      chainStorePos_append_singleton, hpos]
    simp [chainStoreEvent, chainStoreNext]

/-- **Claim** (O&R, §6.5.1, p. 106). The chain-store game has a unique subgame perfect
equilibrium: every challenger chooses `In` and the chain-store always chooses `C`; its outcome
is `(In, C)` in every period. (The book's argument is backward induction from city `K`; here
existence is the one deviation property and uniqueness strict backward induction, both through
the finite bridge to MWG.) -/
theorem claim_6_5_e (s : Profile (chainStoreForm K).Strategy) :
    ((chainStoreGame K).IsSubgamePerfect s ↔ s = chainStoreSPE K) ∧
      ((chainStoreForm K).outcome (chainStoreSPE K)).1 =
        Sum.inl (chainStoreFlatten (List.replicate K (some true))) := by
  have hfin := chainStore_isFinite K
  refine ⟨⟨fun hs => ?_, fun hs => ?_⟩, ?_⟩
  · have hact := (chainStoreGame K).bridge_act_eq_of_strict hfin (fun _ => true)
      (fun _ hh => chainStore_mem_of_isNonterminal hh true) (h₀ := [])
      (fun h hh _ a ha hne => by
        have ha' : a = false := by simpa using hne
        subst ha'
        exact chainStoreSPE_strict hh) hs
    funext i
    refine (chainStoreForm K).strategy_ext fun k hk hpk => ?_
    subst hpk
    exact ((chainStoreForm K).act_eq_strat s hk rfl).symm.trans (hact k hk List.nil_prefix)
  · subst hs
    refine ((chainStoreGame K).bridge_isSubgamePerfect_iff_oneDeviation hfin _).mpr ?_
    intro h hh a ha
    have hst := (chainStoreForm K).outcomeFrom_eq_append_act (chainStoreSPE K) hh
    have hf : (chainStoreForm K).act (chainStoreSPE K) h hh = true := rfl
    rw [hst, (chainStoreForm K).outcomeFrom_congr _ (by rw [hf]) _
      (chainStore_mem_of_isNonterminal hh true)]
    cases a with
    | false => exact (chainStoreSPE_strict hh).1
    | true => exact ((chainStoreGame K).isPreference _).refl _
  · have hget : ∀ m, m < K → (List.replicate K (some true)).getD m none = some true :=
      fun m hm => by simp [hm]
    refine chainStore_outcome_of_follow _ _ (by simp) (fun m hm => by rw [hget m hm]; rfl)
      (fun m hm c hc => ?_)
    rw [hget m hm] at hc
    cases hc
    rfl

end OR.PerfectInformation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Iterated elimination of weakly dominated strategies (O&R §6.6, pp. 108-114)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 6, §6.6 "Iterated Elimination of
Weakly Dominated Strategies": §6.6.1 the relation with subgame perfect equilibrium, §6.6.2
forward induction (Examples 110.1, 111.1, Exercises 114.1, 114.2).

## O&R's procedure

Iterated elimination is O&R's own (§4.3, claim 4.3 (d), with weak domination by MIXED
strategies, Definition 62.1), from project 03 (`ORRationalizability`): `IsIEWDAStep`,
`IsIEWDATerminal`, `SurvivesIEWDAFamily`, `IsWeaklyDominatedIn`. Bridges:
`isWeaklyDominatedIn_of_isWDominatedIn` (MWG's pure domination implies O&R's) and
`survivesIEWDAFamily_of_reflTransGen` turn MWG's pure procedure (Exercise 9.D.1) into O&R
chains. For integer tables (`iwdGame`, states `iwdFam P`), pure domination is decidable
(`IwdRowDom`, `IwdColDom`; bridges `iwd_isWeaklyDominatedIn_row`, `_col`), and the absence of
mixed domination is certified by a best reply to a belief with full support (`IwdRowFree`,
`IwdColFree`; `iwd_not_dom_row`, `iwd_not_dom_col`). `iwd_survives_of_path` gives a surviving
family from an explicit order; `iwd_chain_mem` and `iwd_survives_final` cover EVERY order from a
certified list of states (entries `IwdEntry`, conditions checked by `decide`).

## Results

* `claim_6_6_d`, `claim_6_6_d_pref`: in a finite game without indifference, some surviving
  family contains the unique subgame perfect equilibrium and only profiles with its outcome
  (MWG's Exercise 9.D.1 through `bridge_dominanceBI`).
* `claim_6_6_a_printed_false`: the parenthesis "a weakly dominated action is a best response to
  some belief" fails for strictly dominated actions; `claim_6_6_a` is the corrected statement
  (weakly but not strictly dominated), through Lemma 60.1.
* `claim_6_6_e` (Figure 109.1), `claim_6_6_f`, `claim_6_6_g` (Figure 110.1 and its modification).
* `example_110_1` (BoS with an outside option, `figure_111_1`), `example_111_1` and
  `example_111_1_mixed` (burning money, `figure_112_1`; mixed domination eliminates more than
  pure domination there), `claim_6_6_h`, `claim_6_6_j`, `claim_6_6_k`, `claim_6_6_l`.
* `exercise_114_1_1`, `exercise_114_1_2` (both players may burn; the `8 × 16` reduced strategic
  form `exercise_114_1_table`), `exercise_114_2` (burning money before a coordination game).
For Examples 110.1, 111.1, Exercise 114.2 and claim 6.6 (g) every order of O&R's procedure is
covered; for Exercise 114.1 one order is given here and every order in
`IteratedDominanceOrders` (`exercise_114_1_1_every_order`).
-/

namespace OR.PerfectInformation

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function
open MWG.NoncooperativeGames MWG.DynamicGames MWG.SimultaneousMoveGames OR.Rationalizability

/-! ### O&R's iterated elimination in any game: bridges from MWG's pure procedure -/

/-- **Bridge** (pure ⇒ mixed). A strategy weakly dominated by a remaining PURE strategy in MWG's
sense (`IsWDominatedIn`, Chapter 9) is weakly dominated in O&R's sense (Definition 62.1 in the
game restricted to the remaining sets, `IsWeaklyDominatedIn` of project 03), by the degenerate
mixed strategy. -/
theorem isWeaklyDominatedIn_of_isWDominatedIn {J : Type*} {S : J → Type*} [DecidableEq J]
    (Nf : NormalForm J S) (T : (i : J) → Set (S i)) (i : J) (s : S i)
    (h : IsWDominatedIn Nf T i s) : IsWeaklyDominatedIn Nf T i s := by
  obtain ⟨s', hs', hle, r, hr, hlt⟩ := h
  refine isWeaklyDominatedIn_of_pure Nf hs' (fun b hb => ?_) ⟨others r i, fun k => hr k k.2, ?_⟩
  · have := hle (combine b s) fun j hj => by
      rw [combine_of_ne b s hj]
      exact hb ⟨j, hj⟩
    simpa only [update_combine] using this
  · simpa only [combine_others] using hlt

/-- A sequence of stages of O&R's procedure (any relation `R` whose steps are stages of the
procedure of O&R §4.3) from the full game to a family at which nothing is weakly dominated is a
chain of O&R's iterated elimination of weakly dominated actions. -/
theorem survivesIEWDAFamily_of_reflTransGen {J : Type*} {S : J → Type*} [DecidableEq J]
    (Nf : NormalForm J S) {R : ((i : J) → Set (S i)) → ((i : J) → Set (S i)) → Prop}
    (hR : ∀ X Y, R X Y → IsIEWDAStep Nf X Y) {X : (i : J) → Set (S i)}
    (hX : Relation.ReflTransGen R (fun _ => Set.univ) X) (hT : IsIEWDATerminal Nf X) :
    SurvivesIEWDAFamily Nf X := by
  have key : ∃ (T : ℕ) (Xs : ℕ → (i : J) → Set (S i)), Xs 0 = (fun _ => Set.univ) ∧
      (∀ t < T, IsIEWDAStep Nf (Xs t) (Xs (t + 1))) ∧ Xs T = X := by
    clear hT
    induction hX with
    | refl => exact ⟨0, fun _ _ => Set.univ, rfl, fun t ht => absurd ht (Nat.not_lt_zero t), rfl⟩
    | @tail Y Z _ hYZ ih =>
      obtain ⟨T, Xs, h0, hs, hXT⟩ := ih
      refine ⟨T + 1, fun t => if t ≤ T then Xs t else Z, by simp [h0], fun t ht => ?_,
        by simp⟩
      rcases Nat.lt_or_ge t T with h | h
      · simp only [show t ≤ T from h.le, show t + 1 ≤ T from h, ↓reduceIte]
        exact hs t h
      · obtain rfl : t = T := by omega
        simp only [le_refl, show ¬t + 1 ≤ t by omega, ↓reduceIte]
        rw [hXT]
        exact hR _ _ hYZ
  obtain ⟨T, Xs, h0, hs, hXT⟩ := key
  exact ⟨T, Xs, ⟨fun j => by rw [h0], hs, hXT ▸ hT⟩, hXT⟩

/-- If, within the remaining sets, every player's payoff does not depend on his own remaining
strategy, nothing remaining is weakly dominated in O&R's sense (no mixed strategy does better
anywhere). -/
theorem isIEWDATerminal_of_payoff_eq {J : Type*} {S : J → Type*} [DecidableEq J]
    (Nf : NormalForm J S) (T : (i : J) → Set (S i))
    (h : ∀ i, ∀ b ∈ othersSet T i, ∀ y ∈ T i, ∀ x ∈ T i,
      Nf.payoff i (combine b y) = Nf.payoff i (combine b x)) :
    IsIEWDATerminal Nf T := by
  rintro i x hx ⟨α, hα, -, b, hb, hlt⟩
  have e : ∀ y, (α y).toReal * Nf.payoff i (combine b y) =
      (α y).toReal * Nf.payoff i (combine b x) := by
    intro y
    by_cases hy : α y = 0
    · simp [hy]
    · rw [h i b hb y (hα ((PMF.mem_support_iff _ _).mpr hy)) x hx]
  have hv : mixedValue Nf i α b = Nf.payoff i (combine b x) := by
    unfold mixedValue
    rw [tsum_congr e, tsum_mul_right,
      ← ENNReal.tsum_toReal_eq (fun y => PMF.apply_ne_top α y), PMF.tsum_coe,
      ENNReal.toReal_one, one_mul]
  rw [hv] at hlt
  exact lt_irrefl _ hlt

/-! ### Claim 6.6 (d): backward induction and iterated weak dominance -/

/-- **Claim** (O&R, §6.6.1, pp. 108-109). Let `Γ` be a finite extensive game with perfect
information in which no player is indifferent between two terminal histories, with payoff
representation `u`. Then `Γ` has a unique subgame perfect equilibrium `s*`, and some family
`(Xⱼ)` of sets of strategies survives O&R's iterated elimination of weakly dominated actions
(§4.3, Definition 62.1: domination by mixed strategies, `SurvivesIEWDAFamily` of project 03) in
its strategic form, contains `s*`, and every profile in it generates the outcome `O(s*)`. The
order is MWG's (Exercise 9.D.1, through `bridge_dominanceBI`): it removes the deviations at
histories from the longest back to `∅` (the book orders by the length `ℓ(Γ(h))` of the
subgame); each of its steps removes strategies weakly dominated by pure strategies, hence a
stage of O&R's procedure (`isWeaklyDominatedIn_of_isWDominatedIn`), and at the end nothing is
weakly dominated even by mixed strategies, since all remaining profiles have the same
outcome. -/
theorem claim_6_6_d {N A : Type*} [DecidableEq N] [Finite A] (G : ExtensiveGame N A)
    (hfin : G.form.H.Finite) (u : N → G.form.Terminal → ℝ) (hu : G.IsPayoffRep u)
    (hni : ∀ i z z', G.pref i z z' → G.pref i z' z → z = z') :
    ∃ s, G.IsSubgamePerfect s ∧ (∀ t, G.IsSubgamePerfect t → t = s) ∧
      ∃ X : (i : N) → Set (G.form.Strategy i),
        SurvivesIEWDAFamily (G.form.outcomeNormalForm u) X ∧ (∀ i, s i ∈ X i) ∧
        ∀ t : Profile G.form.Strategy, (∀ i, t i ∈ X i) →
          G.form.outcome t = G.form.outcome s := by
  obtain ⟨s, hs, X, hX, hsX, hall⟩ := G.bridge_dominanceBI hfin u hu hni
  refine ⟨s, hs, fun t ht => G.bridge_isSubgamePerfect_unique hfin hni ht hs, X, ?_, hsX,
    hall⟩
  refine survivesIEWDAFamily_of_reflTransGen _ (fun Y Z hYZ => ⟨hYZ.1, fun j x hx hx' =>
    isWeaklyDominatedIn_of_isWDominatedIn _ _ _ _ (hYZ.2 j x hx hx')⟩) hX
    (isIEWDATerminal_of_payoff_eq _ _ fun i b hb y hy x hx => ?_)
  have hmem : ∀ z ∈ X i, ∀ j, combine b z j ∈ X j := fun z hz j => by
    by_cases hj : j = i
    · subst hj
      rw [combine_self]
      exact hz
    · rw [combine_of_ne b z hj]
      exact hb ⟨j, hj⟩
  change u i (G.form.outcome (combine b y)) = u i (G.form.outcome (combine b x))
  rw [hall _ (hmem y hy), hall _ (hmem x hx)]

/-- **Claim** (O&R, §6.6.1, pp. 108-109), with the preferences as primitive: some payoff
representation exists (the game is finite) and the conclusion of `claim_6_6_d` holds for it. -/
theorem claim_6_6_d_pref {N A : Type*} [DecidableEq N] [Finite A] (G : ExtensiveGame N A)
    (hfin : G.form.H.Finite) (hni : ∀ i z z', G.pref i z z' → G.pref i z' z → z = z') :
    ∃ u, G.IsPayoffRep u ∧ ∃ s, G.IsSubgamePerfect s ∧ (∀ t, G.IsSubgamePerfect t → t = s) ∧
      ∃ X : (i : N) → Set (G.form.Strategy i),
        SurvivesIEWDAFamily (G.form.outcomeNormalForm u) X ∧ (∀ i, s i ∈ X i) ∧
        ∀ t : Profile G.form.Strategy, (∀ i, t i ∈ X i) →
          G.form.outcome t = G.form.outcome s := by
  have : Finite G.form.Terminal := G.form.finite_terminal (G.form.isFinite_iff.mpr hfin)
  obtain ⟨u, hu⟩ := G.exists_isPayoffRep
  exact ⟨u, hu, claim_6_6_d G hfin u hu hni⟩

/-! ### Finite tables: O&R's procedure, decidable certificates -/

/-- An integer payoff table read as a real one. -/
def iwdTable {m n : ℕ} (U : Fin m → Fin n → ℤ) : Fin m → Fin n → ℝ := fun a b => (U a b : ℝ)

/-- The two-player strategic game of a pair of integer tables. -/
abbrev iwdGame {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ) : NormalForm (Fin 2) (S2 m n) :=
  bimatrix (iwdTable U₁) (iwdTable U₂)

/-- The family `(X₁, X₂)` of a finite state `P` (remaining rows `P.1`, columns `P.2`). -/
def iwdFam {m n : ℕ} (P : Finset (Fin m) × Finset (Fin n)) : (j : Fin 2) → Set (S2 m n j) :=
  sets2 (P.1 : Set (Fin m)) (P.2 : Set (Fin n))

/-- Row `a` is weakly dominated by a remaining row, within the remaining rows `A` and columns
`B` (pure domination, decidable). -/
abbrev IwdRowDom {m n : ℕ} (U : Fin m → Fin n → ℤ) (A : Finset (Fin m)) (B : Finset (Fin n))
    (a : Fin m) : Prop :=
  ∃ a' ∈ A, (∀ b ∈ B, U a b ≤ U a' b) ∧ ∃ b ∈ B, U a b < U a' b

/-- Column `b` is weakly dominated by a remaining column, within `A × B`. -/
abbrev IwdColDom {m n : ℕ} (U : Fin m → Fin n → ℤ) (A : Finset (Fin m)) (B : Finset (Fin n))
    (b : Fin n) : Prop :=
  ∃ b' ∈ B, (∀ a ∈ A, U a b ≤ U a b') ∧ ∃ a ∈ A, U a b < U a b'

/-- The rows weakly dominated by remaining rows in the remaining game `A × B`. -/
abbrev iwdDomRows {m n : ℕ} (U : Fin m → Fin n → ℤ) (P : Finset (Fin m) × Finset (Fin n)) :
    Finset (Fin m) :=
  P.1.filter (IwdRowDom U P.1 P.2)

/-- The columns weakly dominated by remaining columns in the remaining game `A × B`. -/
abbrev iwdDomCols {m n : ℕ} (U : Fin m → Fin n → ℤ) (P : Finset (Fin m) × Finset (Fin n)) :
    Finset (Fin n) :=
  P.2.filter (IwdColDom U P.1 P.2)

/-- Player 1's payoff in the game of a pair of integer tables. -/
theorem iwd_payoff_zero {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ) (b : OthersProfile (S2 m n) 0)
    (x : Fin m) : (iwdGame U₁ U₂).payoff 0 (combine b x) = (U₁ x (b ⟨1, by decide⟩) : ℝ) :=
  bimatrix_payoff_combine_zero _ _ b x

/-- Player 2's payoff in the game of a pair of integer tables. -/
theorem iwd_payoff_one {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ) (b : OthersProfile (S2 m n) 1)
    (y : Fin n) : (iwdGame U₁ U₂).payoff 1 (combine b y) = (U₂ (b ⟨0, by decide⟩) y : ℝ) :=
  bimatrix_payoff_combine_one _ _ b y

/-- Player 1's expected payoff from a mixed strategy. -/
theorem iwd_mixedValue_zero {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ) (α : PMF (S2 m n 0))
    (b : OthersProfile (S2 m n) 0) :
    mixedValue (iwdGame U₁ U₂) 0 α b =
      ∑ y : Fin m, (α y).toReal * (U₁ y (b ⟨1, by decide⟩) : ℝ) :=
  bimatrix_mixedValue_zero _ _ α b

/-- Player 2's expected payoff from a mixed strategy. -/
theorem iwd_mixedValue_one {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ) (α : PMF (S2 m n 1))
    (b : OthersProfile (S2 m n) 1) :
    mixedValue (iwdGame U₁ U₂) 1 α b =
      ∑ z : Fin n, (α z).toReal * (U₂ (b ⟨0, by decide⟩) z : ℝ) := by
  rw [mixedValue_eq_sum]
  exact Finset.sum_congr rfl fun z _ => congrArg _ (iwd_payoff_one U₁ U₂ b z)

/-- Membership in the family of a finite state (rows). -/
theorem mem_iwdFam_zero {m n : ℕ} (P : Finset (Fin m) × Finset (Fin n)) (x : Fin m) :
    x ∈ iwdFam P 0 ↔ x ∈ P.1 :=
  Iff.rfl

/-- Membership in the family of a finite state (columns). -/
theorem mem_iwdFam_one {m n : ℕ} (P : Finset (Fin m) × Finset (Fin n)) (y : Fin n) :
    y ∈ iwdFam P 1 ↔ y ∈ P.2 :=
  Iff.rfl

/-! ### Claim 6.6 (a): the parenthesis on p. 108 -/

/-- **Claim** (O&R, §6.6.1, p. 108), as printed: "a weakly dominated action is a best response
to some belief". FALSE: in the two-player table in which player 1's row `T` gives `1` and row
`B` gives `0` against both columns, `B` is weakly dominated (Definition 62.1) but, being
strictly dominated, is a never-best response (Lemma 60.1 of project 03). -/
theorem claim_6_6_a_printed_false :
    ∃ (N : NormalForm (Fin 2) (S2 2 2)) (x : Fin 2),
      IsWeaklyDominated N 0 x ∧ ¬∃ μ : Belief (S2 2 2) 0, IsBRToBelief N 0 μ x := by
  refine ⟨iwdGame (fun a _ => if a = 0 then 1 else 0) 0, 1, ?_, ?_⟩
  · refine claim_4_3_a (y := (0 : Fin 2)) ⟨fun b => ?_, others (pp (0 : Fin 2) (0 : Fin 2)) 0, ?_⟩
    · rw [iwd_payoff_zero, iwd_payoff_zero]
      norm_num
    · rw [iwd_payoff_zero, iwd_payoff_zero]
      norm_num
  · intro h
    refine (lemma_60_1_exists_belief _ _ _).mp h (isStrictlyDominated_of_lt (0 : Fin 2) fun b => ?_)
    rw [iwd_payoff_zero, iwd_payoff_zero]
    norm_num

/-- **Claim** (O&R, §6.6.1, p. 108), corrected through Lemma 60.1 (project 03's
`claim_4_3_b`): in a finite strategic game an action that is weakly dominated but NOT strictly
dominated is a best response to some belief. -/
theorem claim_6_6_a {ι : Type*} {A : ι → Type*} [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    {N : NormalForm ι A} {i : ι} {x : A i} (hw : IsWeaklyDominated N i x)
    (hs : ¬IsStrictlyDominated N i x) : ∃ μ : Belief A i, IsBRToBelief N i μ x :=
  claim_4_3_b hw hs

/-- **Bridge** (pure ⇒ mixed, tables): a row weakly dominated by a remaining row is weakly
dominated in O&R's sense in the remaining game. -/
theorem iwd_isWeaklyDominatedIn_row {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ)
    (P : Finset (Fin m) × Finset (Fin n)) (x : Fin m) (h : IwdRowDom U₁ P.1 P.2 x) :
    IsWeaklyDominatedIn (iwdGame U₁ U₂) (iwdFam P) 0 x := by
  obtain ⟨a', ha', hle, c, hc, hlt⟩ := h
  exact isWeaklyDominatedIn_bimatrix_zero _ _ _ x a' ((mem_iwdFam_zero P a').mpr ha')
    (fun c hc => by simp only [iwdTable]; exact_mod_cast hle c hc) x c
    ((mem_iwdFam_one P c).mpr hc)
    (by simp only [iwdTable]; exact_mod_cast hlt)

/-- **Bridge** (pure ⇒ mixed, tables): a column weakly dominated by a remaining column is weakly
dominated in O&R's sense in the remaining game. -/
theorem iwd_isWeaklyDominatedIn_col {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ)
    (P : Finset (Fin m) × Finset (Fin n)) (y : Fin n) (h : IwdColDom U₂ P.1 P.2 y) :
    IsWeaklyDominatedIn (iwdGame U₁ U₂) (iwdFam P) 1 y := by
  obtain ⟨b', hb', hle, r, hr, hlt⟩ := h
  exact isWeaklyDominatedIn_bimatrix_one _ _ _ y b' ((mem_iwdFam_one P b').mpr hb')
    (fun r hr => by simp only [iwdTable]; exact_mod_cast hle r hr) r y
    ((mem_iwdFam_zero P r).mpr hr)
    (by simp only [iwdTable]; exact_mod_cast hlt)

/-- Row `x` is a best reply, among the remaining rows, to the belief over the remaining
columns with positive integer weights `w` (a certificate that it is not weakly dominated). -/
abbrev IwdRowFree {m n : ℕ} (U : Fin m → Fin n → ℤ) (P : Finset (Fin m) × Finset (Fin n))
    (x : Fin m) (w : Fin n → ℕ) : Prop :=
  (∀ c ∈ P.2, 0 < w c) ∧
    ∀ y ∈ P.1, ∑ c ∈ P.2, (w c : ℤ) * U y c ≤ ∑ c ∈ P.2, (w c : ℤ) * U x c

/-- Column `y` is a best reply, among the remaining columns, to the belief over the remaining
rows with positive integer weights `w`. -/
abbrev IwdColFree {m n : ℕ} (U : Fin m → Fin n → ℤ) (P : Finset (Fin m) × Finset (Fin n))
    (y : Fin n) (w : Fin m → ℕ) : Prop :=
  (∀ r ∈ P.1, 0 < w r) ∧
    ∀ z ∈ P.2, ∑ r ∈ P.1, (w r : ℤ) * U r z ≤ ∑ r ∈ P.1, (w r : ℤ) * U r y

/-- A row that is a best reply to a belief with full support on the remaining columns is not
weakly dominated (Definition 62.1) by any mixed strategy over the remaining rows. -/
theorem iwd_not_dom_row {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ)
    (P : Finset (Fin m) × Finset (Fin n)) (x : Fin m) (w : Fin n → ℕ)
    (h : IwdRowFree U₁ P x w) : ¬IsWeaklyDominatedIn (iwdGame U₁ U₂) (iwdFam P) 0 x := by
  rintro ⟨α, hα, hle, b, hb, hlt⟩
  obtain ⟨hw, hbest⟩ := h
  have hcol : ∀ c ∈ P.2, (U₁ x c : ℝ) ≤ ∑ y : Fin m, (α y).toReal * (U₁ y c : ℝ) := by
    intro c hc
    have := hle (others (pp x c) 0)
      (others_pp_mem_zero (iwdFam P) x c ((mem_iwdFam_one P c).mpr hc))
    rw [iwd_payoff_zero, iwd_mixedValue_zero] at this
    exact this
  have hc0 : b ⟨1, by decide⟩ ∈ P.2 := (mem_iwdFam_one P _).mp (hb ⟨1, by decide⟩)
  have hstrict : (U₁ x (b ⟨1, by decide⟩) : ℝ) <
      ∑ y : Fin m, (α y).toReal * (U₁ y (b ⟨1, by decide⟩) : ℝ) := by
    rw [iwd_payoff_zero, iwd_mixedValue_zero] at hlt
    exact hlt
  have hsum : ∑ c ∈ P.2, (w c : ℝ) * U₁ x c <
      ∑ c ∈ P.2, (w c : ℝ) * ∑ y : Fin m, (α y).toReal * (U₁ y c : ℝ) :=
    Finset.sum_lt_sum (fun c hc => mul_le_mul_of_nonneg_left (hcol c hc) (Nat.cast_nonneg _))
      ⟨_, hc0, mul_lt_mul_of_pos_left hstrict (Nat.cast_pos.mpr (hw _ hc0))⟩
  have hswap : ∑ c ∈ P.2, (w c : ℝ) * ∑ y : Fin m, (α y).toReal * (U₁ y c : ℝ) =
      ∑ y : Fin m, (α y).toReal * ∑ c ∈ P.2, (w c : ℝ) * U₁ y c := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun c _ => by ring
  have hle2 : ∑ y : Fin m, (α y).toReal * ∑ c ∈ P.2, (w c : ℝ) * U₁ y c ≤
      ∑ y : Fin m, (α y).toReal * ∑ c ∈ P.2, (w c : ℝ) * U₁ x c := by
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : α y = 0
    · simp [hy]
    · have hyP : y ∈ P.1 := (mem_iwdFam_zero P y).mp (hα ((PMF.mem_support_iff _ _).mpr hy))
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact_mod_cast hbest y hyP
  have hone : ∑ y : Fin m, (α y).toReal = 1 := sum_toReal_pmf α
  rw [← Finset.sum_mul, hone, one_mul] at hle2
  linarith

/-- A column that is a best reply to a belief with full support on the remaining rows is not
weakly dominated by any mixed strategy over the remaining columns. -/
theorem iwd_not_dom_col {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ)
    (P : Finset (Fin m) × Finset (Fin n)) (y : Fin n) (w : Fin m → ℕ)
    (h : IwdColFree U₂ P y w) : ¬IsWeaklyDominatedIn (iwdGame U₁ U₂) (iwdFam P) 1 y := by
  rintro ⟨α, hα, hle, b, hb, hlt⟩
  obtain ⟨hw, hbest⟩ := h
  have hrow : ∀ r ∈ P.1, (U₂ r y : ℝ) ≤ ∑ z : Fin n, (α z).toReal * (U₂ r z : ℝ) := by
    intro r hr
    have := hle (others (pp r y) 1)
      (others_pp_mem_one (iwdFam P) r y ((mem_iwdFam_zero P r).mpr hr))
    rw [iwd_payoff_one, iwd_mixedValue_one] at this
    exact this
  have hr0 : b ⟨0, by decide⟩ ∈ P.1 := (mem_iwdFam_zero P _).mp (hb ⟨0, by decide⟩)
  have hstrict : (U₂ (b ⟨0, by decide⟩) y : ℝ) <
      ∑ z : Fin n, (α z).toReal * (U₂ (b ⟨0, by decide⟩) z : ℝ) := by
    rw [iwd_payoff_one, iwd_mixedValue_one] at hlt
    exact hlt
  have hsum : ∑ r ∈ P.1, (w r : ℝ) * U₂ r y <
      ∑ r ∈ P.1, (w r : ℝ) * ∑ z : Fin n, (α z).toReal * (U₂ r z : ℝ) :=
    Finset.sum_lt_sum (fun r hr => mul_le_mul_of_nonneg_left (hrow r hr) (Nat.cast_nonneg _))
      ⟨_, hr0, mul_lt_mul_of_pos_left hstrict (Nat.cast_pos.mpr (hw _ hr0))⟩
  have hswap : ∑ r ∈ P.1, (w r : ℝ) * ∑ z : Fin n, (α z).toReal * (U₂ r z : ℝ) =
      ∑ z : Fin n, (α z).toReal * ∑ r ∈ P.1, (w r : ℝ) * U₂ r z := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun r _ => by ring
  have hle2 : ∑ z : Fin n, (α z).toReal * ∑ r ∈ P.1, (w r : ℝ) * U₂ r z ≤
      ∑ z : Fin n, (α z).toReal * ∑ r ∈ P.1, (w r : ℝ) * U₂ r y := by
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases hz : α z = 0
    · simp [hz]
    · have hzP : z ∈ P.2 := (mem_iwdFam_one P z).mp (hα ((PMF.mem_support_iff _ _).mpr hz))
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact_mod_cast hbest z hzP
  have hone : ∑ z : Fin n, (α z).toReal = 1 := sum_toReal_pmf α
  rw [← Finset.sum_mul, hone, one_mul] at hle2
  linarith

/-- A step between finite states, checked by `decide`: `R ⊆ Q`, and every removed row (column) is
weakly dominated by a remaining row (column) in `Q`. -/
abbrev IwdStepOK {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ) (Q R : Finset (Fin m) × Finset (Fin n)) :
    Prop :=
  R.1 ⊆ Q.1 ∧ R.2 ⊆ Q.2 ∧ Q.1 \ R.1 ⊆ iwdDomRows U₁ Q ∧ Q.2 \ R.2 ⊆ iwdDomCols U₂ Q

/-- A checked step is a stage of O&R's procedure (claim 4.3 (d) of project 03). -/
theorem iwd_isIEWDAStep {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ)
    (Q R : Finset (Fin m) × Finset (Fin n)) (h : IwdStepOK U₁ U₂ Q R) :
    IsIEWDAStep (iwdGame U₁ U₂) (iwdFam Q) (iwdFam R) := by
  obtain ⟨h₁, h₂, hd₁, hd₂⟩ := h
  refine ⟨Fin.forall_fin_two.mpr ⟨Finset.coe_subset.mpr h₁, Finset.coe_subset.mpr h₂⟩,
    Fin.forall_fin_two.mpr ⟨fun x hx hx' => ?_, fun y hy hy' => ?_⟩⟩
  · have hm := hd₁ (Finset.mem_sdiff.mpr ⟨(mem_iwdFam_zero Q x).mp hx,
      fun h => hx' ((mem_iwdFam_zero R x).mpr h)⟩)
    exact iwd_isWeaklyDominatedIn_row U₁ U₂ Q x (Finset.mem_filter.mp hm).2
  · have hm := hd₂ (Finset.mem_sdiff.mpr ⟨(mem_iwdFam_one Q y).mp hy,
      fun h => hy' ((mem_iwdFam_one R y).mpr h)⟩)
    exact iwd_isWeaklyDominatedIn_col U₁ U₂ Q y (Finset.mem_filter.mp hm).2

/-- Certificates for every remaining row and column give O&R's terminal condition. -/
theorem iwd_isIEWDATerminal {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ)
    (P : Finset (Fin m) × Finset (Fin n)) (W₁ : Fin m → Fin n → ℕ) (W₂ : Fin n → Fin m → ℕ)
    (h₁ : ∀ x ∈ P.1, IwdRowFree U₁ P x (W₁ x)) (h₂ : ∀ y ∈ P.2, IwdColFree U₂ P y (W₂ y)) :
    IsIEWDATerminal (iwdGame U₁ U₂) (iwdFam P) :=
  Fin.forall_fin_two.mpr
    ⟨fun x hx => iwd_not_dom_row U₁ U₂ P x _ (h₁ x ((mem_iwdFam_zero P x).mp hx)),
      fun y hy => iwd_not_dom_col U₁ U₂ P y _ (h₂ y ((mem_iwdFam_one P y).mp hy))⟩

/-- A state with a row or column weakly dominated by a remaining one is not terminal. -/
theorem iwd_not_terminal {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ)
    (P : Finset (Fin m) × Finset (Fin n))
    (h : (iwdDomRows U₁ P).Nonempty ∨ (iwdDomCols U₂ P).Nonempty) :
    ¬IsIEWDATerminal (iwdGame U₁ U₂) (iwdFam P) := by
  intro hT
  rcases h with ⟨x, hx⟩ | ⟨y, hy⟩
  · obtain ⟨hxP, hd⟩ := Finset.mem_filter.mp hx
    exact hT 0 x ((mem_iwdFam_zero P x).mpr hxP) (iwd_isWeaklyDominatedIn_row U₁ U₂ P x hd)
  · obtain ⟨hyP, hd⟩ := Finset.mem_filter.mp hy
    exact hT 1 y ((mem_iwdFam_one P y).mpr hyP) (iwd_isWeaklyDominatedIn_col U₁ U₂ P y hd)

/-- **Existence of a surviving family** from an explicit path of checked steps
`path[0] = (Aᵢ), path[1], …, P` with certificates at the end `P`. -/
theorem iwd_survives_of_path {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ)
    (path : List (Finset (Fin m) × Finset (Fin n))) (P : Finset (Fin m) × Finset (Fin n))
    (h0 : path.getD 0 P = (Finset.univ, Finset.univ))
    (hs : ∀ t < path.length, IwdStepOK U₁ U₂ (path.getD t P) (path.getD (t + 1) P))
    (W₁ : Fin m → Fin n → ℕ) (W₂ : Fin n → Fin m → ℕ)
    (h₁ : ∀ x ∈ P.1, IwdRowFree U₁ P x (W₁ x)) (h₂ : ∀ y ∈ P.2, IwdColFree U₂ P y (W₂ y)) :
    SurvivesIEWDAFamily (iwdGame U₁ U₂) (iwdFam P) := by
  have hend : path.getD path.length P = P := List.getD_eq_default _ _ le_rfl
  refine ⟨path.length, fun t => iwdFam (path.getD t P), ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    fun t ht => iwd_isIEWDAStep U₁ U₂ _ _ (hs t ht), ?_⟩, ?_⟩
  · simp only [h0]
    exact Finset.coe_univ
  · simp only [h0]
    exact Finset.coe_univ
  · simp only [hend]
    exact iwd_isIEWDATerminal U₁ U₂ P W₁ W₂ h₁ h₂
  · simp only [hend]

/-- An entry of a certified list of states: a state `P`, sets `D₁`, `D₂` containing every row
and column that may be weakly dominated in `P`, and best-reply weights (certificates) for the
other rows and columns. -/
abbrev IwdEntry (m n : ℕ) : Type :=
  (Finset (Fin m) × Finset (Fin n)) × (Finset (Fin m) × Finset (Fin n)) ×
    (Fin m → Fin n → ℕ) × (Fin n → Fin m → ℕ)

/-- **All orders of elimination at once.** Let `L` be a list of states containing the full game
in which every row (column) outside `D₁` (`D₂`) has a best-reply certificate, and removing any
subsets of `D₁` and `D₂` leads to a state of the list (all checked by `decide`). Then every
family of every chain of O&R's iterated elimination of weakly dominated actions (domination by
mixed strategies, any order, any number of actions at each stage) is a state of the list. -/
theorem iwd_chain_mem {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ) (L : List (IwdEntry m n))
    (hL₁ : ∀ e ∈ L, ∀ x ∈ e.1.1, x ∉ e.2.1.1 → IwdRowFree U₁ e.1 x (e.2.2.1 x))
    (hL₂ : ∀ e ∈ L, ∀ y ∈ e.1.2, y ∉ e.2.1.2 → IwdColFree U₂ e.1 y (e.2.2.2 y))
    (hL₃ : ∀ e ∈ L, ∀ D₁ ∈ e.2.1.1.powerset, ∀ D₂ ∈ e.2.1.2.powerset,
      ∃ e' ∈ L, e'.1 = (e.1.1 \ D₁, e.1.2 \ D₂))
    (h₀ : ∃ e ∈ L, e.1 = (Finset.univ, Finset.univ)) {T : ℕ}
    {Xs : ℕ → (j : Fin 2) → Set (S2 m n j)} (hc : IsIEWDAChain (iwdGame U₁ U₂) T Xs) :
    ∀ t ≤ T, ∃ e ∈ L, Xs t = iwdFam e.1 := by
  intro t
  induction t with
  | zero =>
    intro _
    obtain ⟨e, he, he1⟩ := h₀
    refine ⟨e, he, funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
    · rw [hc.start 0, he1]
      exact Finset.coe_univ.symm
    · rw [hc.start 1, he1]
      exact Finset.coe_univ.symm
  | succ t ih =>
    intro ht
    obtain ⟨e, he, hXt⟩ := ih (by omega)
    have hst := hc.step t (by omega)
    rw [hXt] at hst
    obtain ⟨hsub, hdom⟩ := hst
    have := Classical.decPred (fun x : Fin m => x ∈ Xs (t + 1) 0)
    have := Classical.decPred (fun y : Fin n => y ∈ Xs (t + 1) 1)
    set D₁ := e.1.1.filter (fun x : Fin m => x ∉ Xs (t + 1) 0) with hD₁def
    set D₂ := e.1.2.filter (fun y : Fin n => y ∉ Xs (t + 1) 1) with hD₂def
    have hD₁ : D₁ ∈ e.2.1.1.powerset :=
      Finset.mem_powerset.mpr fun x hx => by
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        by_contra hn
        exact iwd_not_dom_row U₁ U₂ e.1 x _ (hL₁ e he x hx1 hn)
          (hdom 0 x ((mem_iwdFam_zero e.1 x).mpr hx1) hx2)
    have hD₂ : D₂ ∈ e.2.1.2.powerset :=
      Finset.mem_powerset.mpr fun y hy => by
        obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
        by_contra hn
        exact iwd_not_dom_col U₁ U₂ e.1 y _ (hL₂ e he y hy1 hn)
          (hdom 1 y ((mem_iwdFam_one e.1 y).mpr hy1) hy2)
    obtain ⟨e', he', he'1⟩ := hL₃ e he _ hD₁ _ hD₂
    refine ⟨e', he', funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
    · rw [he'1]
      ext x
      refine ⟨fun hx => (mem_iwdFam_zero (e.1.1 \ D₁, e.1.2 \ D₂) x).mpr
        (Finset.mem_sdiff.mpr ⟨(mem_iwdFam_zero e.1 x).mp (hsub 0 hx),
          fun hD => (Finset.mem_filter.mp hD).2 hx⟩), fun hx => ?_⟩
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp ((mem_iwdFam_zero (e.1.1 \ D₁, e.1.2 \ D₂) x).mp hx)
      by_contra hn
      exact h2 (Finset.mem_filter.mpr ⟨h1, hn⟩)
    · rw [he'1]
      ext y
      refine ⟨fun hy => (mem_iwdFam_one (e.1.1 \ D₁, e.1.2 \ D₂) y).mpr
        (Finset.mem_sdiff.mpr ⟨(mem_iwdFam_one e.1 y).mp (hsub 1 hy),
          fun hD => (Finset.mem_filter.mp hD).2 hy⟩), fun hy => ?_⟩
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp ((mem_iwdFam_one (e.1.1 \ D₁, e.1.2 \ D₂) y).mp hy)
      by_contra hn
      exact h2 (Finset.mem_filter.mpr ⟨h1, hn⟩)

/-- **The surviving families, for every order.** With a list of states as in `iwd_chain_mem`,
in which every state outside the list `F` has a row or column weakly dominated by a remaining
one, every family that survives O&R's iterated elimination of weakly dominated actions (any
order) is a state of `F`. -/
theorem iwd_survives_final {m n : ℕ} (U₁ U₂ : Fin m → Fin n → ℤ) (L : List (IwdEntry m n))
    (hL₁ : ∀ e ∈ L, ∀ x ∈ e.1.1, x ∉ e.2.1.1 → IwdRowFree U₁ e.1 x (e.2.2.1 x))
    (hL₂ : ∀ e ∈ L, ∀ y ∈ e.1.2, y ∉ e.2.1.2 → IwdColFree U₂ e.1 y (e.2.2.2 y))
    (hL₃ : ∀ e ∈ L, ∀ D₁ ∈ e.2.1.1.powerset, ∀ D₂ ∈ e.2.1.2.powerset,
      ∃ e' ∈ L, e'.1 = (e.1.1 \ D₁, e.1.2 \ D₂))
    (h₀ : ∃ e ∈ L, e.1 = (Finset.univ, Finset.univ))
    (F : List (Finset (Fin m) × Finset (Fin n)))
    (hF : ∀ e ∈ L, e.1 ∈ F ∨ (iwdDomRows U₁ e.1).Nonempty ∨ (iwdDomCols U₂ e.1).Nonempty)
    {X : (j : Fin 2) → Set (S2 m n j)} (hX : SurvivesIEWDAFamily (iwdGame U₁ U₂) X) :
    ∃ P ∈ F, X = iwdFam P := by
  obtain ⟨T, Xs, hc, rfl⟩ := hX
  obtain ⟨e, he, hXe⟩ := iwd_chain_mem U₁ U₂ L hL₁ hL₂ hL₃ h₀ hc T le_rfl
  have hT := hc.terminal
  rw [hXe] at hT ⊢
  rcases hF e he with h | h | h
  · exact ⟨e.1, h, rfl⟩
  · exact absurd hT (iwd_not_terminal U₁ U₂ e.1 (Or.inl h))
  · exact absurd hT (iwd_not_terminal U₁ U₂ e.1 (Or.inr h))

/-! ### Rows and columns of the `4 × 2` tables of Figures 109.1 and 110.1 -/

/-- The row of a strategy of player 1 that chooses `A` (if `x`) and the action `E`/`C` (if `y`):
`0 = AE/AC`, `1 = AF/AD`, `2 = BE/BC`, `3 = BF/BD`. -/
def iwdRow (x y : Bool) : Fin 4 := if x then (if y then 0 else 1) else (if y then 2 else 3)

/-- The column of player 2's strategy: `0` for `C`/`L` (if `c`), `1` for `D`/`R`. -/
def iwdCol (c : Bool) : Fin 2 := if c then 0 else 1

/-! ### Figure 109.1 (claim 6.6 (e)) -/

/-- The payoffs of Figure 109.1 (the tree of Figure 93.1) by outcome label: `(A, C, E) ↦ (2, 0)`,
`(A, C, F) ↦ (0, 2)`, `(A, D) ↦ (1, 1)`, `B ↦ (3, 3)`. -/
def fig109_1Pay (i : Fin 2) (l : Fin 4) : ℝ :=
  (![![2, 0], ![0, 2], ![1, 1], ![3, 3]] : Fin 4 → Fin 2 → ℝ) l i

/-- The game of Figure 109.1. -/
abbrev fig109_1Game : ExtensiveGame (Fin 2) (Fin 6) :=
  fig93_1Game (fun i a b => fig109_1Pay i b ≤ fig109_1Pay i a)
    fun i => isPreference_of_represents (u := fig109_1Pay i) fun _ _ => Iff.rfl

theorem fig93_1_H_finite : fig93_1Form.H.Finite :=
  fig93_1Form.isFinite_iff.mp (ExtensiveGameForm.ofList_isFinite _ _ _ _)

/-- The terminal histories of Figure 93.1 are `B`, `(A, D)`, `(A, C, E)` and `(A, C, F)`. -/
theorem fig93_1_terminal_cases (z : fig93_1Form.Terminal) :
    z.1 = Sum.inl [1] ∨ z.1 = Sum.inl [0, 3] ∨ z.1 = Sum.inl [0, 2, 4] ∨
      z.1 = Sum.inl [0, 2, 5] := by
  obtain ⟨z, hz⟩ := z
  cases z with
  | inl k =>
    have key : ∀ k ∈ fig93_1Histories, (∀ a : Fin 6, ¬∃ y ∈ fig93_1Histories, k ++ [a] = y) →
        k = [1] ∨ k = [0, 3] ∨ k = [0, 2, 4] ∨ k = [0, 2, 5] := by decide
    rcases key k (ExtensiveGameForm.mem_ofList.mp hz.1) hz.2 with h | h | h | h <;> simp [h]
  | inr x =>
    exact absurd hz (fig93_1Form.not_isInfiniteHistory_of_hasFiniteHorizon
      (fig93_1Form.hasFiniteHorizon_of_isFinite
        (fig93_1Form.isFinite_iff.mpr fig93_1_H_finite)) x)

/-- No player of Figure 109.1 is indifferent between two distinct terminal histories. -/
theorem fig109_1_no_indifference (i : Fin 2) (z z' : fig93_1Form.Terminal)
    (h1 : fig109_1Game.pref i z z') (h2 : fig109_1Game.pref i z' z) : z = z' := by
  have he : fig109_1Pay i (fig93_1Label z.1) = fig109_1Pay i (fig93_1Label z'.1) :=
    le_antisymm h2 h1
  apply Subtype.ext
  rcases fig93_1_terminal_cases z with hz | hz | hz | hz <;>
    rcases fig93_1_terminal_cases z' with hz' | hz' | hz' | hz' <;>
    rw [hz, hz'] at he ⊢ <;> fin_cases i <;> norm_num [fig109_1Pay, fig93_1Label] at he

theorem fig93_1_t_B : fig93_1Form.IsFiniteTerminal [1] :=
  fig93_1Path_isFiniteTerminal false true false

theorem fig93_1_t_AD : fig93_1Form.IsFiniteTerminal [0, 3] :=
  fig93_1Path_isFiniteTerminal true true false

theorem fig93_1_t_ACE : fig93_1Form.IsFiniteTerminal [0, 2, 4] :=
  fig93_1Path_isFiniteTerminal true true true

theorem fig93_1_t_ACF : fig93_1Form.IsFiniteTerminal [0, 2, 5] :=
  fig93_1Path_isFiniteTerminal true false true

/-- In Figure 109.1, `(BE, D)` is a subgame perfect equilibrium (one deviation property). -/
theorem fig109_1_isSubgamePerfect_BE_D :
    fig109_1Game.IsSubgamePerfect (prof2 (fig93_1Strat1 false true) (fig93_1Strat2 false)) := by
  set s := prof2 (fig93_1Strat1 false true) (fig93_1Strat2 false)
  have eE : fig93_1Form.outcomeFrom s [0, 2] fig93_1_nt_AC.1 =
      ⟨Sum.inl [0, 2, 4], fig93_1_t_ACE⟩ := by
    rw [fig93_1Form.outcomeFrom_eq_append_act s fig93_1_nt_AC]
    exact fig93_1Form.outcomeFrom_of_isFiniteTerminal s fig93_1_t_ACE
  have eA : fig93_1Form.outcomeFrom s [0] fig93_1_nt_A.1 = ⟨Sum.inl [0, 3], fig93_1_t_AD⟩ := by
    rw [fig93_1Form.outcomeFrom_eq_append_act s fig93_1_nt_A]
    exact fig93_1Form.outcomeFrom_of_isFiniteTerminal s fig93_1_t_AD
  have eN : fig93_1Form.outcomeFrom s [] fig93_1_nt_nil.1 = ⟨Sum.inl [1], fig93_1_t_B⟩ := by
    rw [fig93_1Form.outcomeFrom_eq_append_act s fig93_1_nt_nil]
    exact fig93_1Form.outcomeFrom_of_isFiniteTerminal s fig93_1_t_B
  refine (fig109_1Game.bridge_isSubgamePerfect_iff_oneDeviation fig93_1_H_finite s).mpr ?_
  intro h hh a ha
  rcases fig93_1_isNonterminal_iff.mp hh with rfl | rfl | rfl
  · have key : ∀ a, (∃ y ∈ fig93_1Histories, [] ++ [a] = y) → a = 0 ∨ a = 1 := by decide
    rcases key a ha with rfl | rfl
    · change fig109_1Pay 0 (fig93_1Label (fig93_1Form.outcomeFrom s [0] fig93_1_nt_A.1).1) ≤
        fig109_1Pay 0 (fig93_1Label (fig93_1Form.outcomeFrom s [] fig93_1_nt_nil.1).1)
      rw [eA, eN]
      norm_num [fig109_1Pay, fig93_1Label]
    · change fig109_1Pay 0 (fig93_1Label (fig93_1Form.outcomeFrom s [1] fig93_1_t_B.1).1) ≤
        fig109_1Pay 0 (fig93_1Label (fig93_1Form.outcomeFrom s [] fig93_1_nt_nil.1).1)
      rw [eN, fig93_1Form.outcomeFrom_of_isFiniteTerminal s fig93_1_t_B]
  · have key : ∀ a, (∃ y ∈ fig93_1Histories, [0] ++ [a] = y) → a = 2 ∨ a = 3 := by decide
    rcases key a ha with rfl | rfl
    · change fig109_1Pay 1 (fig93_1Label (fig93_1Form.outcomeFrom s [0, 2] fig93_1_nt_AC.1).1) ≤
        fig109_1Pay 1 (fig93_1Label (fig93_1Form.outcomeFrom s [0] fig93_1_nt_A.1).1)
      rw [eA, eE]
      norm_num [fig109_1Pay, fig93_1Label]
    · change fig109_1Pay 1 (fig93_1Label (fig93_1Form.outcomeFrom s [0, 3] fig93_1_t_AD.1).1) ≤
        fig109_1Pay 1 (fig93_1Label (fig93_1Form.outcomeFrom s [0] fig93_1_nt_A.1).1)
      rw [eA, fig93_1Form.outcomeFrom_of_isFiniteTerminal s fig93_1_t_AD]
  · have key : ∀ a, (∃ y ∈ fig93_1Histories, [0, 2] ++ [a] = y) → a = 4 ∨ a = 5 := by decide
    rcases key a ha with rfl | rfl
    · change fig109_1Pay 0
          (fig93_1Label (fig93_1Form.outcomeFrom s [0, 2, 4] fig93_1_t_ACE.1).1) ≤
        fig109_1Pay 0 (fig93_1Label (fig93_1Form.outcomeFrom s [0, 2] fig93_1_nt_AC.1).1)
      rw [eE, fig93_1Form.outcomeFrom_of_isFiniteTerminal s fig93_1_t_ACE]
    · change fig109_1Pay 0
          (fig93_1Label (fig93_1Form.outcomeFrom s [0, 2, 5] fig93_1_t_ACF.1).1) ≤
        fig109_1Pay 0 (fig93_1Label (fig93_1Form.outcomeFrom s [0, 2] fig93_1_nt_AC.1).1)
      rw [eE, fig93_1Form.outcomeFrom_of_isFiniteTerminal s fig93_1_t_ACF]
      norm_num [fig109_1Pay, fig93_1Label]

/-- Player 1's payoffs in the strategic form of Figure 109.1 (rows `AE, AF, BE, BF`, columns
`C, D`). -/
def fig109_1U₁ : Fin 4 → Fin 2 → ℤ := ![![2, 1], ![0, 1], ![3, 3], ![3, 3]]

/-- Player 2's payoffs in the strategic form of Figure 109.1. -/
def fig109_1U₂ : Fin 4 → Fin 2 → ℤ := ![![0, 1], ![2, 1], ![3, 3], ![3, 3]]

/-- **Figure 109.1** (O&R, p. 109), right: the strategic form of the game. The payoffs of the
outcome of `(x y, c)` are the entries of the tables `fig109_1U₁`, `fig109_1U₂`. -/
theorem figure_109_1 (x y c : Bool) :
    fig109_1Pay 0 (fig93_1Label
        (fig93_1Form.outcome (prof2 (fig93_1Strat1 x y) (fig93_1Strat2 c))).1) =
      iwdTable fig109_1U₁ (iwdRow x y) (iwdCol c) ∧
    fig109_1Pay 1 (fig93_1Label
        (fig93_1Form.outcome (prof2 (fig93_1Strat1 x y) (fig93_1Strat2 c))).1) =
      iwdTable fig109_1U₂ (iwdRow x y) (iwdCol c) := by
  rw [figure_96_1]
  cases x <;> cases y <;> cases c <;>
    norm_num [fig96_1Table, fig109_1Pay, iwdTable, fig109_1U₁, fig109_1U₂, iwdRow, iwdCol]

set_option maxRecDepth 20000 in
/-- **Claim** (O&R, §6.6.1, p. 109; Figure 109.1). The unique subgame perfect equilibrium is
`(BE, D)`. In the strategic form (O&R's iterated elimination of weakly dominated actions,
Definition 62.1 with mixed dominators): `AE` is weakly dominated; `D` is not weakly dominated
in the full game, but once `AE` is eliminated it is; once `D` is eliminated `AF` is; the family
`{BE, BF} × {C}` survives (nothing in it is weakly dominated), and neither `(BE, C)` nor
`(BF, C)` is a subgame perfect equilibrium: this order of elimination removes the subgame
perfect equilibrium. -/
theorem claim_6_6_e :
    fig109_1Game.IsSubgamePerfect (prof2 (fig93_1Strat1 false true) (fig93_1Strat2 false)) ∧
    (∀ s, fig109_1Game.IsSubgamePerfect s →
      s = prof2 (fig93_1Strat1 false true) (fig93_1Strat2 false)) ∧
    IsIEWDAStep (iwdGame fig109_1U₁ fig109_1U₂) (iwdFam (Finset.univ, Finset.univ))
      (iwdFam ({1, 2, 3}, Finset.univ)) ∧
    ¬IsWeaklyDominatedIn (iwdGame fig109_1U₁ fig109_1U₂) (iwdFam (Finset.univ, Finset.univ)) 1
      (1 : Fin 2) ∧
    IsIEWDAStep (iwdGame fig109_1U₁ fig109_1U₂) (iwdFam ({1, 2, 3}, Finset.univ))
      (iwdFam ({1, 2, 3}, {0})) ∧
    IsIEWDAStep (iwdGame fig109_1U₁ fig109_1U₂) (iwdFam ({1, 2, 3}, {0}))
      (iwdFam ({2, 3}, {0})) ∧
    SurvivesIEWDAFamily (iwdGame fig109_1U₁ fig109_1U₂) (iwdFam ({2, 3}, {0})) ∧
    ¬fig109_1Game.IsSubgamePerfect (prof2 (fig93_1Strat1 false true) (fig93_1Strat2 true)) ∧
    ¬fig109_1Game.IsSubgamePerfect (prof2 (fig93_1Strat1 false false) (fig93_1Strat2 true)) := by
  have hspe := fig109_1_isSubgamePerfect_BE_D
  have huniq : ∀ s, fig109_1Game.IsSubgamePerfect s →
      s = prof2 (fig93_1Strat1 false true) (fig93_1Strat2 false) := fun s hs =>
    fig109_1Game.bridge_isSubgamePerfect_unique fig93_1_H_finite fig109_1_no_indifference hs hspe
  have hne : ∀ y, prof2 (fig93_1Strat1 false y) (fig93_1Strat2 true) ≠
      prof2 (fig93_1Strat1 false true) (fig93_1Strat2 false) := fun y e => by
    have := fig93_1Strat2_bijective.1 (congrArg (fun t : Profile fig93_1Form.Strategy => t 1) e)
    exact absurd this (by decide)
  refine ⟨hspe, huniq, iwd_isIEWDAStep _ _ _ _ (by decide),
    iwd_not_dom_col _ _ _ (1 : Fin 2) (fun _ => 1) (by decide),
    iwd_isIEWDAStep _ _ _ _ (by decide), iwd_isIEWDAStep _ _ _ _ (by decide),
    iwd_survives_of_path _ _ [(Finset.univ, Finset.univ), ({1, 2, 3}, Finset.univ),
      ({1, 2, 3}, {0})] _ rfl (by decide) (fun _ _ => 1) (fun _ _ => 1) (by decide) (by decide),
    fun h => hne true (huniq _ h), fun h => hne false (huniq _ h)⟩

/-! ### Figure 110.1 (claims 6.6 (f), (g)) -/

/-- The histories of Figure 110.1, actions coded `A = 0`, `B = 1`, `L = 2`, `R = 3`, `C = 4`,
`D = 5`. -/
def fig110_1Histories : List (List (Fin 6)) :=
  [[], [0], [1], [0, 2], [0, 3], [1, 4], [1, 5]]

/-- The player function of Figure 110.1: player 2 (`1`) after `A`, player 1 (`0`) at `∅` and
after `B`. -/
def fig110_1Player (h : List (Fin 6)) : Fin 2 := if h = [0] then 1 else 0

/-- The game form of Figure 110.1. -/
abbrev fig110_1Form : ExtensiveGameForm (Fin 2) (Fin 6) :=
  ExtensiveGameForm.ofList fig110_1Histories (by decide) (by decide) fig110_1Player

/-- The outcome labels of Figure 110.1: `(A, L) = 0`, `(A, R) = 1`, `(B, C) = 2`, `(B, D) = 3`. -/
def fig110_1Label (z : ActionSeq (Fin 6)) : Fin 4 :=
  Sum.elim (fun k => if k = [0, 2] then 0 else if k = [0, 3] then 1 else
    if k = [1, 4] then 2 else 3) (fun _ => 3) z

/-- The payoffs of Figure 110.1 by outcome label: `(A, L) ↦ (0, 0)`, `(A, R) ↦ (1, 2)`,
`(B, C) ↦ (1, 1)`, `(B, D) ↦ (0, 0)`; in the modified game (`v = true`) `(A, R) ↦ (2, 0)`. -/
def fig110_1Pay (v : Bool) (i : Fin 2) (l : Fin 4) : ℝ :=
  if v then (![![0, 0], ![2, 0], ![1, 1], ![0, 0]] : Fin 4 → Fin 2 → ℝ) l i
  else (![![0, 0], ![1, 2], ![1, 1], ![0, 0]] : Fin 4 → Fin 2 → ℝ) l i

/-- The game of Figure 110.1 (`v = false`) and its modification with `(1, 2)` replaced by
`(2, 0)` (`v = true`). -/
abbrev fig110_1Game (v : Bool) : ExtensiveGame (Fin 2) (Fin 6) where
  form := fig110_1Form
  pref i z z' := fig110_1Pay v i (fig110_1Label z'.1) ≤ fig110_1Pay v i (fig110_1Label z.1)
  isPreference i := (claim_2_1_b (fun z : fig110_1Form.Terminal => fig110_1Label z.1)
    (isPreference_of_represents (u := fig110_1Pay v i) fun _ _ => Iff.rfl)).1

theorem fig110_1_isNonterminal_iff {h : List (Fin 6)} :
    fig110_1Form.IsNonterminal h ↔ h = [] ∨ h = [0] ∨ h = [1] := by
  rw [ExtensiveGameForm.isNonterminal_iff]
  constructor
  · rintro ⟨a, ha⟩
    have key : ∀ k ∈ fig110_1Histories, ∀ a, (∃ y ∈ fig110_1Histories, k ++ [a] = y) →
        k = [] ∨ k = [0] ∨ k = [1] := by decide
    exact key h (ExtensiveGameForm.mem_ofList.mp (fig110_1Form.mem_of_append_mem h [a] ha)) a ha
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨4, by decide⟩

theorem fig110_1_nt_nil : fig110_1Form.IsNonterminal [] :=
  fig110_1_isNonterminal_iff.mpr (Or.inl rfl)

theorem fig110_1_nt_A : fig110_1Form.IsNonterminal [0] :=
  fig110_1_isNonterminal_iff.mpr (Or.inr (Or.inl rfl))

theorem fig110_1_nt_B : fig110_1Form.IsNonterminal [1] :=
  fig110_1_isNonterminal_iff.mpr (Or.inr (Or.inr rfl))

theorem fig110_1_H_finite : fig110_1Form.H.Finite :=
  fig110_1Form.isFinite_iff.mp (ExtensiveGameForm.ofList_isFinite _ _ _ _)

/-- Player 1's strategy in Figure 110.1 choosing `A` (if `x`) or `B` at `∅`, and `C` (if `y`)
or `D` after `B`: `AC, AD, BC, BD`. -/
def fig110_1Strat1 (x y : Bool) : fig110_1Form.Strategy 0 :=
  fig110_1Form.ofChoice (fun h => if h = [] then (if x then 0 else 1) else (if y then 4 else 5))
    fun h hh hp => by
      rcases fig110_1_isNonterminal_iff.mp hh with rfl | rfl | rfl
      · revert x y
        decide
      · exact absurd hp (by decide)
      · revert x y
        decide

/-- Player 2's strategy in Figure 110.1 choosing `L` (if `l`) or `R` after `A`. -/
def fig110_1Strat2 (l : Bool) : fig110_1Form.Strategy 1 :=
  fig110_1Form.ofChoice (fun _ => if l then 2 else 3) fun h hh hp => by
    rcases fig110_1_isNonterminal_iff.mp hh with rfl | rfl | rfl
    · exact absurd hp (by decide)
    · revert l
      decide
    · exact absurd hp (by decide)

/-- Every profile of Figure 110.1 is `(x y, l)` for some `x y l`. -/
theorem fig110_1_profile_cases (s : Profile fig110_1Form.Strategy) :
    ∃ x y l, s = prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l) := by
  have key0 : ∀ a, (∃ y ∈ fig110_1Histories, [] ++ [a] = y) → a = 0 ∨ a = 1 := by decide
  have key1 : ∀ a, (∃ y ∈ fig110_1Histories, [1] ++ [a] = y) → a = 4 ∨ a = 5 := by decide
  have key2 : ∀ a, (∃ y ∈ fig110_1Histories, [0] ++ [a] = y) → a = 2 ∨ a = 3 := by decide
  obtain ⟨x, hx⟩ : ∃ x : Bool, (s 0 ⟨[], fig110_1_nt_nil, rfl⟩).1 = if x then 0 else 1 := by
    rcases key0 _ (s 0 ⟨[], fig110_1_nt_nil, rfl⟩).2 with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  obtain ⟨y, hy⟩ : ∃ y : Bool, (s 0 ⟨[1], fig110_1_nt_B, rfl⟩).1 = if y then 4 else 5 := by
    rcases key1 _ (s 0 ⟨[1], fig110_1_nt_B, rfl⟩).2 with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  obtain ⟨l, hl⟩ : ∃ l : Bool, (s 1 ⟨[0], fig110_1_nt_A, rfl⟩).1 = if l then 2 else 3 := by
    rcases key2 _ (s 1 ⟨[0], fig110_1_nt_A, rfl⟩).2 with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  refine ⟨x, y, l, ?_⟩
  rw [eq_prof2 s]
  congr 1
  · refine fig110_1Form.strategy_ext fun k hk hp => ?_
    rcases fig110_1_isNonterminal_iff.mp hk with rfl | rfl | rfl
    · exact hx
    · exact absurd hp (by decide)
    · exact hy
  · refine fig110_1Form.strategy_ext fun k hk hp => ?_
    rcases fig110_1_isNonterminal_iff.mp hk with rfl | rfl | rfl
    · exact absurd hp (by decide)
    · exact hl
    · exact absurd hp (by decide)

/-- The terminal history reached under `(x y, l)` in Figure 110.1. -/
def fig110_1Path (x y l : Bool) : List (Fin 6) :=
  if x then [0, if l then 2 else 3] else [1, if y then 4 else 5]

theorem fig110_1Path_isFiniteTerminal (x y l : Bool) :
    fig110_1Form.IsFiniteTerminal (fig110_1Path x y l) := by
  refine ⟨?_, fun a => ?_⟩
  · change ∃ k ∈ fig110_1Histories, fig110_1Path x y l = k
    revert x y l
    decide
  · change ¬∃ k ∈ fig110_1Histories, fig110_1Path x y l ++ [a] = k
    revert x y l a
    decide

/-- The outcome of `(x y, l)` in Figure 110.1. -/
theorem fig110_1_outcome (x y l : Bool) :
    fig110_1Form.outcome (prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l)) =
      ⟨.inl (fig110_1Path x y l), fig110_1Path_isFiniteTerminal x y l⟩ := by
  apply fig110_1Form.outcome_eq_of_isOutcome
  intro j hj
  cases x <;> cases y <;> cases l <;>
    simp only [fig110_1Path, Bool.false_eq_true, ↓reduceIte, List.length_cons,
      List.length_nil] at hj <;> interval_cases j <;>
    exact ⟨fig110_1_isNonterminal_iff.mpr (by decide), rfl⟩

/-- The terminal histories reached from `A`, from `B` and from `∅` under `(x y, l)`. -/
theorem fig110_1_outcomeFrom (x y l : Bool) :
    (fig110_1Form.outcomeFrom (prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l)) [0]
        fig110_1_nt_A.1).1 = .inl [0, if l then 2 else 3] ∧
    (fig110_1Form.outcomeFrom (prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l)) [1]
        fig110_1_nt_B.1).1 = .inl [1, if y then 4 else 5] ∧
    (fig110_1Form.outcomeFrom (prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l)) []
        fig110_1_nt_nil.1).1 = .inl (fig110_1Path x y l) := by
  set s := prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l)
  refine ⟨?_, ?_, congrArg Subtype.val (fig110_1_outcome x y l)⟩
  · rw [fig110_1Form.outcomeFrom_eq_append_act s fig110_1_nt_A]
    exact congrArg Subtype.val (fig110_1Form.outcomeFrom_of_isFiniteTerminal s
      (fig110_1Path_isFiniteTerminal true y l))
  · rw [fig110_1Form.outcomeFrom_eq_append_act s fig110_1_nt_B]
    exact congrArg Subtype.val (fig110_1Form.outcomeFrom_of_isFiniteTerminal s
      (fig110_1Path_isFiniteTerminal false y l))

/-- The terminal histories `(h, a)` for `h = A` or `B`. -/
theorem fig110_1_outcomeFrom_terminal (s : Profile fig110_1Form.Strategy) (h : List (Fin 6))
    (a : Fin 6) (ha : h ++ [a] ∈ fig110_1Form.H) (hh : h = [0] ∨ h = [1]) :
    (fig110_1Form.outcomeFrom s (h ++ [a]) ha).1 = .inl (h ++ [a]) := by
  have ht : fig110_1Form.IsFiniteTerminal (h ++ [a]) := by
    refine ⟨ha, fun b hb => ?_⟩
    have key : ∀ k ∈ fig110_1Histories, ∀ a b, k = [0] ∨ k = [1] →
        (∃ y ∈ fig110_1Histories, k ++ [a] = y) → ¬∃ y ∈ fig110_1Histories, k ++ [a] ++ [b] = y :=
      by decide
    exact key h (ExtensiveGameForm.mem_ofList.mp (fig110_1Form.mem_of_append_mem h [a] ha))
      a b hh ha hb
  exact congrArg Subtype.val (fig110_1Form.outcomeFrom_of_isFiniteTerminal s ht)

/-- Subgame perfection in Figure 110.1 (both versions): after `A` player 2's action is a best
one, after `B` player 1's action is, and at `∅` player 1's choice is a best one given the
continuation. -/
theorem fig110_1_isSubgamePerfect_iff (v x y l : Bool) :
    (fig110_1Game v).IsSubgamePerfect (prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l)) ↔
      (fig110_1Pay v 1 0 ≤ fig110_1Pay v 1 (if l then 0 else 1) ∧
        fig110_1Pay v 1 1 ≤ fig110_1Pay v 1 (if l then 0 else 1)) ∧
      (fig110_1Pay v 0 2 ≤ fig110_1Pay v 0 (if y then 2 else 3) ∧
        fig110_1Pay v 0 3 ≤ fig110_1Pay v 0 (if y then 2 else 3)) ∧
      (fig110_1Pay v 0 (if l then 0 else 1) ≤
          fig110_1Pay v 0 (if x then (if l then 0 else 1) else (if y then 2 else 3)) ∧
        fig110_1Pay v 0 (if y then 2 else 3) ≤
          fig110_1Pay v 0 (if x then (if l then 0 else 1) else (if y then 2 else 3))) := by
  set s := prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l)
  obtain ⟨eA, eB, eN⟩ := fig110_1_outcomeFrom x y l
  have lA : fig110_1Label (fig110_1Form.outcomeFrom s [0] fig110_1_nt_A.1).1 =
      if l then 0 else 1 := by
    rw [eA]
    cases l <;> decide
  have lB : fig110_1Label (fig110_1Form.outcomeFrom s [1] fig110_1_nt_B.1).1 =
      if y then 2 else 3 := by
    rw [eB]
    cases y <;> decide
  have lN : fig110_1Label (fig110_1Form.outcomeFrom s [] fig110_1_nt_nil.1).1 =
      if x then (if l then 0 else 1) else (if y then 2 else 3) := by
    rw [eN]
    cases x <;> cases y <;> cases l <;> decide
  have lT : ∀ h a (ha : h ++ [a] ∈ fig110_1Form.H), (h = [0] ∨ h = [1]) →
      fig110_1Label (fig110_1Form.outcomeFrom s (h ++ [a]) ha).1 =
        fig110_1Label (.inl (h ++ [a])) :=
    fun h a ha hh => by rw [fig110_1_outcomeFrom_terminal s h a ha hh]
  rw [fig110_1Game v |>.bridge_isSubgamePerfect_iff_oneDeviation fig110_1_H_finite s]
  have m : ∀ h a, (∃ y ∈ fig110_1Histories, h ++ [a] = y) → h ++ [a] ∈ fig110_1Form.H :=
    fun _ _ h => h
  constructor
  · intro hd
    have d1 := hd [0] fig110_1_nt_A 2 (m _ _ (by decide))
    have d2 := hd [0] fig110_1_nt_A 3 (m _ _ (by decide))
    have d3 := hd [1] fig110_1_nt_B 4 (m _ _ (by decide))
    have d4 := hd [1] fig110_1_nt_B 5 (m _ _ (by decide))
    have d5 := hd [] fig110_1_nt_nil 0 (m _ _ (by decide))
    have d6 := hd [] fig110_1_nt_nil 1 (m _ _ (by decide))
    change fig110_1Pay v 1 (fig110_1Label (fig110_1Form.outcomeFrom s _ _).1) ≤
      fig110_1Pay v 1 (fig110_1Label (fig110_1Form.outcomeFrom s [0] _).1) at d1 d2
    change fig110_1Pay v 0 (fig110_1Label (fig110_1Form.outcomeFrom s _ _).1) ≤
      fig110_1Pay v 0 (fig110_1Label (fig110_1Form.outcomeFrom s [1] _).1) at d3 d4
    change fig110_1Pay v 0 (fig110_1Label (fig110_1Form.outcomeFrom s [0] _).1) ≤
      fig110_1Pay v 0 (fig110_1Label (fig110_1Form.outcomeFrom s [] _).1) at d5
    change fig110_1Pay v 0 (fig110_1Label (fig110_1Form.outcomeFrom s [1] _).1) ≤
      fig110_1Pay v 0 (fig110_1Label (fig110_1Form.outcomeFrom s [] _).1) at d6
    rw [lT [0] 2 _ (Or.inl rfl), lA] at d1
    rw [lT [0] 3 _ (Or.inl rfl), lA] at d2
    rw [lT [1] 4 _ (Or.inr rfl), lB] at d3
    rw [lT [1] 5 _ (Or.inr rfl), lB] at d4
    rw [lA, lN] at d5
    rw [lB, lN] at d6
    exact ⟨⟨d1, d2⟩, ⟨d3, d4⟩, ⟨d5, d6⟩⟩
  · rintro ⟨⟨d1, d2⟩, ⟨d3, d4⟩, ⟨d5, d6⟩⟩ h hh a ha
    rcases fig110_1_isNonterminal_iff.mp hh with rfl | rfl | rfl
    · have key : ∀ a, (∃ y ∈ fig110_1Histories, [] ++ [a] = y) → a = 0 ∨ a = 1 := by decide
      rcases key a ha with rfl | rfl
      · change fig110_1Pay v 0 (fig110_1Label (fig110_1Form.outcomeFrom s [0] _).1) ≤
          fig110_1Pay v 0 (fig110_1Label (fig110_1Form.outcomeFrom s [] _).1)
        rw [lA, lN]
        exact d5
      · change fig110_1Pay v 0 (fig110_1Label (fig110_1Form.outcomeFrom s [1] _).1) ≤
          fig110_1Pay v 0 (fig110_1Label (fig110_1Form.outcomeFrom s [] _).1)
        rw [lB, lN]
        exact d6
    · have key : ∀ a, (∃ y ∈ fig110_1Histories, [0] ++ [a] = y) → a = 2 ∨ a = 3 := by decide
      change fig110_1Pay v 1 (fig110_1Label (fig110_1Form.outcomeFrom s _ _).1) ≤
        fig110_1Pay v 1 (fig110_1Label (fig110_1Form.outcomeFrom s [0] _).1)
      rw [lT [0] a ha (Or.inl rfl), lA]
      rcases key a ha with rfl | rfl
      · exact d1
      · exact d2
    · have key : ∀ a, (∃ y ∈ fig110_1Histories, [1] ++ [a] = y) → a = 4 ∨ a = 5 := by decide
      change fig110_1Pay v 0 (fig110_1Label (fig110_1Form.outcomeFrom s _ _).1) ≤
        fig110_1Pay v 0 (fig110_1Label (fig110_1Form.outcomeFrom s [1] _).1)
      rw [lT [1] a ha (Or.inr rfl), lB]
      rcases key a ha with rfl | rfl
      · exact d3
      · exact d4

/-! ### Figure 110.1: strategic form and claims 6.6 (f), (g) -/

/-- Player 1's payoffs in the strategic form of Figure 110.1 (rows `AC, AD, BC, BD`, columns
`L, R`); `v = true` is the modified game with `(1, 2)` replaced by `(2, 0)`. -/
def fig110_1U₁ (v : Bool) : Fin 4 → Fin 2 → ℤ :=
  if v then ![![0, 2], ![0, 2], ![1, 1], ![0, 0]] else ![![0, 1], ![0, 1], ![1, 1], ![0, 0]]

/-- Player 2's payoffs in the strategic form of Figure 110.1. -/
def fig110_1U₂ (v : Bool) : Fin 4 → Fin 2 → ℤ :=
  if v then ![![0, 0], ![0, 0], ![1, 1], ![0, 0]] else ![![0, 2], ![0, 2], ![1, 1], ![0, 0]]

/-- **Figure 110.1** (O&R, p. 110), right: the strategic form of the game (and of its
modification). The payoffs of the outcome of `(x y, l)` are the entries of the tables. -/
theorem figure_110_1 (v x y l : Bool) :
    fig110_1Pay v 0 (fig110_1Label
        (fig110_1Form.outcome (prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l))).1) =
      iwdTable (fig110_1U₁ v) (iwdRow x y) (iwdCol l) ∧
    fig110_1Pay v 1 (fig110_1Label
        (fig110_1Form.outcome (prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l))).1) =
      iwdTable (fig110_1U₂ v) (iwdRow x y) (iwdCol l) := by
  rw [fig110_1_outcome]
  cases v <;> cases x <;> cases y <;> cases l <;>
    norm_num [fig110_1Pay, fig110_1Label, fig110_1Path, iwdTable, fig110_1U₁, fig110_1U₂, iwdRow,
      iwdCol]

/-- The row `iwdRow x y` is `BC` only for `x = B`, `y = C`. -/
theorem iwdRow_eq_two (x y : Bool) : iwdRow x y = 2 ↔ x = false ∧ y = true := by
  cases x <;> cases y <;> decide

set_option maxRecDepth 20000 in
/-- **Claim** (O&R, §6.6.1, pp. 109-110; Figure 110.1 (i)). Player 1 is indifferent between
`(A, R)` and `(B, C)`. The subgame perfect equilibria are the profiles `(xC, R)`, so both `(A, R)`
and `(B, C)` are subgame perfect equilibrium outcomes. The strategies `AC`, `AD` and `BD` of
player 1 are weakly dominated by `BC`; eliminating them is a stage of O&R's procedure, the
family `{BC} × {L, R}` survives (nothing in it is weakly dominated), and no remaining profile
yields the subgame perfect equilibrium outcome `(A, R)`: this order of elimination removes a
subgame perfect equilibrium outcome. -/
theorem claim_6_6_f :
    (∀ x y l, (fig110_1Game false).IsSubgamePerfect
        (prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l)) ↔ y = true ∧ l = false) ∧
    (∃ s, (fig110_1Game false).IsSubgamePerfect s ∧ (fig110_1Form.outcome s).1 = .inl [0, 3]) ∧
    (∃ s, (fig110_1Game false).IsSubgamePerfect s ∧ (fig110_1Form.outcome s).1 = .inl [1, 4]) ∧
    (∀ a ∈ ({0, 1, 3} : Finset (Fin 4)), (∀ b, fig110_1U₁ false a b ≤ fig110_1U₁ false 2 b) ∧
      ∃ b, fig110_1U₁ false a b < fig110_1U₁ false 2 b) ∧
    IsIEWDAStep (iwdGame (fig110_1U₁ false) (fig110_1U₂ false))
      (iwdFam (Finset.univ, Finset.univ)) (iwdFam ({2}, Finset.univ)) ∧
    SurvivesIEWDAFamily (iwdGame (fig110_1U₁ false) (fig110_1U₂ false))
      (iwdFam ({2}, Finset.univ)) ∧
    ∀ x y l, iwdRow x y ∈ ({2} : Finset (Fin 4)) →
      (fig110_1Form.outcome (prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l))).1 ≠ .inl [0, 3] := by
  have hspe : ∀ x y l, (fig110_1Game false).IsSubgamePerfect
      (prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l)) ↔ y = true ∧ l = false := by
    intro x y l
    rw [fig110_1_isSubgamePerfect_iff]
    cases x <;> cases y <;> cases l <;> norm_num [fig110_1Pay]
  refine ⟨hspe, ⟨_, (hspe true true false).mpr ⟨rfl, rfl⟩, ?_⟩,
    ⟨_, (hspe false true false).mpr ⟨rfl, rfl⟩, ?_⟩, by decide,
    iwd_isIEWDAStep _ _ _ _ (by decide),
    iwd_survives_of_path _ _ [(Finset.univ, Finset.univ)] _ rfl (by decide) (fun _ _ => 1)
      (fun _ _ => 1)
      (by decide) (by decide), fun x y l hx => ?_⟩
  · rw [fig110_1_outcome]
    rfl
  · rw [fig110_1_outcome]
    rfl
  · obtain ⟨rfl, rfl⟩ := (iwdRow_eq_two x y).mp (Finset.mem_singleton.mp hx)
    rw [fig110_1_outcome]
    cases l <;> simp [fig110_1Path]

/-- The states reachable by O&R's iterated elimination in the modified Figure 110.1 (ii), with
the rows and columns that may be weakly dominated and best-reply certificates for the others. -/
def fig110iiMReach : List (IwdEntry 4 2) :=
  [((Finset.univ, Finset.univ), ({3}, ∅),
      ![![1, 1], ![1, 1], ![1, 1], ![1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1]]),
    (({0, 1, 2}, Finset.univ), (∅, ∅),
      ![![1, 1], ![1, 1], ![1, 1], ![1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1]])]

/-- In the modified game of Figure 110.1, `(A, L)` is not a Nash equilibrium outcome. -/
theorem fig110_1_not_nash_AL (s : Profile fig110_1Form.Strategy)
    (hs : (fig110_1Game true).IsNashEquilibrium s) : (fig110_1Form.outcome s).1 ≠ .inl [0, 2] := by
  obtain ⟨x, y, l, rfl⟩ := fig110_1_profile_cases s
  rw [ExtensiveGame.claim_6_1_l, StrategicGame.isNashEquilibrium_prof2_iff] at hs
  have h := hs.1 (fig110_1Strat1 false true)
  change fig110_1Pay true 0 (fig110_1Label
      (fig110_1Form.outcome (prof2 (fig110_1Strat1 false true) (fig110_1Strat2 l))).1) ≤
    fig110_1Pay true 0 (fig110_1Label
      (fig110_1Form.outcome (prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l))).1) at h
  rw [fig110_1_outcome, fig110_1_outcome] at h
  rw [fig110_1_outcome]
  revert h
  cases x <;> cases y <;> cases l <;> norm_num [fig110_1Path, fig110_1Label, fig110_1Pay]

set_option maxRecDepth 20000 in
/-- **Claim** (O&R, §6.6.1, p. 110; Figure 110.1 (ii)). In the game of Figure 110.1 with the
payoff `(1, 2)` replaced by `(2, 0)`, the outcome `(A, L)` is not a Nash equilibrium outcome
(hence not a subgame perfect equilibrium outcome), but it survives EVERY order of elimination:
the only family that survives O&R's iterated elimination of weakly dominated actions (mixed
dominators, any order, any number of actions at each stage) is `{AC, AD, BC} × {L, R}`, which
contains `(AC, L)` with outcome `(A, L)`. Hence no order of elimination leaves only profiles
that generate subgame perfect equilibrium outcomes. -/
theorem claim_6_6_g :
    (∀ s, (fig110_1Game true).IsNashEquilibrium s → (fig110_1Form.outcome s).1 ≠ .inl [0, 2]) ∧
    (fig110_1Form.outcome (prof2 (fig110_1Strat1 true true) (fig110_1Strat2 true))).1 =
      .inl [0, 2] ∧
    SurvivesIEWDAFamily (iwdGame (fig110_1U₁ true) (fig110_1U₂ true))
      (iwdFam ({0, 1, 2}, Finset.univ)) ∧
    (∀ X, SurvivesIEWDAFamily (iwdGame (fig110_1U₁ true) (fig110_1U₂ true)) X →
      X = iwdFam ({0, 1, 2}, Finset.univ)) ∧
    ∀ X, SurvivesIEWDAFamily (iwdGame (fig110_1U₁ true) (fig110_1U₂ true)) X →
      ∃ x y l, iwdRow x y ∈ X 0 ∧ iwdCol l ∈ X 1 ∧ ∀ s, (fig110_1Game true).IsSubgamePerfect s →
        fig110_1Form.outcome s ≠
          fig110_1Form.outcome (prof2 (fig110_1Strat1 x y) (fig110_1Strat2 l)) := by
  have hout : (fig110_1Form.outcome (prof2 (fig110_1Strat1 true true) (fig110_1Strat2 true))).1 =
      .inl [0, 2] := by
    rw [fig110_1_outcome]
    rfl
  have hall : ∀ X, SurvivesIEWDAFamily (iwdGame (fig110_1U₁ true) (fig110_1U₂ true)) X →
      X = iwdFam ({0, 1, 2}, Finset.univ) := by
    intro X hX
    obtain ⟨P, hP, rfl⟩ := iwd_survives_final _ _ fig110iiMReach (by decide) (by decide)
      (by decide) (by decide)
      [({0, 1, 2}, Finset.univ)] (by decide) hX
    rw [List.mem_singleton.mp hP]
  refine ⟨fig110_1_not_nash_AL, hout,
    iwd_survives_of_path _ _ [(Finset.univ, Finset.univ)] _ rfl (by decide) (fun _ _ => 1)
      (fun _ _ => 1)
      (by decide) (by decide), hall, fun X hX => ⟨true, true, true, ?_, ?_, fun s hs e => ?_⟩⟩
  · rw [hall X hX]
    exact (mem_iwdFam_zero _ _).mpr (by decide)
  · rw [hall X hX]
    exact (mem_iwdFam_one _ _).mpr (by decide)
  · exact fig110_1_not_nash_AL s (hs.isNashEquilibrium) (by rw [e]; exact hout)

/-! ### Forward induction: the extensive games of Examples 110.1, 111.1 and Exercise 114.2 -/

/-- BoS with the payoffs of Figures 111.1 and 112.1 (`true` = `B`, `false` = `S`):
`(B, B) ↦ (3, 1)`, `(S, S) ↦ (1, 3)`, otherwise `(0, 0)`. -/
def bos3Pay (i : Fin 2) (z : Bool × Bool) : ℝ :=
  if z.1 = z.2 then (if z.1 = (i = 0) then 3 else 1) else 0

/-- The coordination game of Figure 114.1 (`true` = `A`, `false` = `B`): `(A, A) ↦ (2, 2)`,
`(B, B) ↦ (1, 1)`, otherwise `(0, 0)`. -/
def coordPay (_ : Fin 2) (z : Bool × Bool) : ℝ :=
  if z.1 = z.2 then (if z.1 then 2 else 1) else 0

/-! #### Example 110.1: BoS with an outside option (Figure 111.1) -/

theorem ex110HTS : ({true} : Set Bool) ⊆ Set.univ := Set.subset_univ _

/-- The game form of Figure 111.1: player 1 chooses Book (`false`) or Concert (`true`); after
Concert the players play BoS simultaneously (`true` = `B`, `false` = `S`). -/
abbrev ex110Form : SimultaneousGameForm (Fin 2) (Bool ⊕ (Bool × Bool)) (fun _ => Bool ⊕ Bool) :=
  twoStageForm Set.univ {true} ex110HTS 0 Set.univ (fun _ y => Sum.inl y)
    (fun i z => Sum.inr (if i = 0 then z.1 else z.2)) (fun _ _ e => Sum.inl_injective e)
    (fun z z' hc => Prod.ext (by simpa using hc 0 trivial) (by simpa using hc 1 trivial))
    (fun x hx => by
      obtain ⟨z₀, h₀⟩ := hx 0 trivial
      obtain ⟨z₁, h₁⟩ := hx 1 trivial
      refine ⟨(z₀.1, z₁.2), fun i _ => ?_⟩
      fin_cases i
      · simpa using h₀
      · simpa using h₁)

/-- The payoffs of Figure 111.1: `Book ↦ (2, 2)`; after Concert the BoS payoffs `bos3Pay`. -/
def ex110Pay (i : Fin 2) : List (Bool ⊕ (Bool × Bool)) → ℝ
  | [Sum.inl false] => 2
  | [Sum.inl true, Sum.inr z] => bos3Pay i z
  | _ => 0

/-- The game of Figure 111.1 (Example 110.1). -/
abbrev ex110Game : SimultaneousGame (Fin 2) (Bool ⊕ (Bool × Bool)) (fun _ => Bool ⊕ Bool) where
  form := ex110Form
  pref i := UtilityPref fun z => Sum.elim (ex110Pay i) (fun _ => 0) z.1
  isPreference i := isPreference_of_represents
    (u := fun z : ex110Form.form.Terminal => Sum.elim (ex110Pay i) (fun _ => 0) z.1)
    fun _ _ => Iff.rfl

theorem ex110_nt_nil : ex110Form.form.IsNonterminal [] :=
  (twoStageTree_isNonterminal_iff ex110HTS).mpr (Or.inl ⟨rfl, true, trivial⟩)

theorem ex110_nt_concert : ex110Form.form.IsNonterminal [Sum.inl true] :=
  (twoStageTree_isNonterminal_iff ex110HTS).mpr (Or.inr ⟨true, Set.mem_singleton true, rfl⟩)

theorem ex110_term2 (z : Bool × Bool) :
    ex110Form.form.IsFiniteTerminal [Sum.inl true, Sum.inr z] :=
  twoStageTree_isFiniteTerminal_two ex110HTS (Set.mem_singleton true) z

theorem ex110_book_terminal : ex110Form.form.IsFiniteTerminal [Sum.inl false] :=
  twoStageTree_isFiniteTerminal_one ex110HTS trivial (by simp)

/-- The profile in which player 1 chooses Concert (`y = true`) or Book, and after Concert player
1 plays `x` and player 2 plays `c`. -/
abbrev ex110Prof (y x c : Bool) : Profile ex110Form.Strategy :=
  twoStageProfile y trivial fun _ => (x, c)

theorem ex110Prof_concert (y x c : Bool) :
    ex110Form.outcomeFrom (ex110Prof y x c) [Sum.inl true] ex110_nt_concert.1 =
      ⟨Sum.inl [Sum.inl true, Sum.inr (x, c)], ex110_term2 (x, c)⟩ := by
  rw [ex110Form.outcomeFrom_eq_append' _ ex110_nt_concert (ex110_term2 (x, c)).1
    (twoStageProfile_jointAct_single _ _ _ (Set.mem_singleton true) _)]
  exact ex110Form.outcomeFrom_of_isFiniteTerminal _ (ex110_term2 (x, c))

theorem ex110Prof_book (x c : Bool) :
    ex110Form.outcomeFrom (ex110Prof false x c) [] ex110_nt_nil.1 =
      ⟨Sum.inl [Sum.inl false], ex110_book_terminal⟩ := by
  exact (ex110Form.outcomeFrom_eq_append' _ ex110_nt_nil ex110_book_terminal.1
    (twoStageProfile_jointAct_nil _ _ _ _)).trans
    (ex110Form.outcomeFrom_of_isFiniteTerminal _ ex110_book_terminal)

theorem ex110Prof_nil_concert (x c : Bool) :
    ex110Form.outcomeFrom (ex110Prof true x c) [] ex110_nt_nil.1 =
      ⟨Sum.inl [Sum.inl true, Sum.inr (x, c)], ex110_term2 (x, c)⟩ := by
  exact (ex110Form.outcomeFrom_eq_append' _ ex110_nt_nil ex110_nt_concert.1
    (twoStageProfile_jointAct_nil _ _ _ _)).trans (ex110Prof_concert true x c)

/-- The outcome of `ex110Prof y x c`: Book, or Concert followed by `(x, c)`. -/
theorem ex110Prof_outcome (y x c : Bool) :
    (ex110Form.outcome (ex110Prof y x c)).1 =
      if y then Sum.inl [Sum.inl true, Sum.inr (x, c)] else Sum.inl [Sum.inl false] := by
  cases y
  · exact congrArg Subtype.val (ex110Prof_book x c)
  · exact congrArg Subtype.val (ex110Prof_nil_concert x c)

theorem ex110Prof_concert' (y x c : Bool) (hb : [] ++ [Sum.inl true] ∈ ex110Form.form.H) :
    ex110Form.outcomeFrom (ex110Prof y x c) ([] ++ [Sum.inl true]) hb =
      ⟨Sum.inl [Sum.inl true, Sum.inr (x, c)], ex110_term2 (x, c)⟩ :=
  ex110Prof_concert y x c

theorem ex110_outcome_book (s : Profile ex110Form.Strategy)
    (hb : [] ++ [Sum.inl false] ∈ ex110Form.form.H) :
    ex110Form.outcomeFrom s ([] ++ [Sum.inl false]) hb =
      ⟨Sum.inl [Sum.inl false], ex110_book_terminal⟩ :=
  ex110Form.outcomeFrom_of_isFiniteTerminal s ex110_book_terminal

theorem ex110_outcome_two (s : Profile ex110Form.Strategy) (z : Bool × Bool)
    (hb : [Sum.inl true] ++ [Sum.inr z] ∈ ex110Form.form.H) :
    ex110Form.outcomeFrom s ([Sum.inl true] ++ [Sum.inr z]) hb =
      ⟨Sum.inl [Sum.inl true, Sum.inr z], ex110_term2 z⟩ :=
  ex110Form.outcomeFrom_of_isFiniteTerminal s (ex110_term2 z)

/-- The row of Figure 111.1 (right) of player 1's (reduced) strategy: `0 = Book`, `1 = B`
(Concert, then `B`), `2 = S`. -/
def ex110Row (y x : Bool) : Fin 3 := if y then (if x then 1 else 2) else 0

/-- Player 1's payoffs in the reduced strategic form of Figure 111.1 (rows `Book, B, S`,
columns `B, S`). -/
def ex110U₁ : Fin 3 → Fin 2 → ℤ := ![![2, 2], ![3, 0], ![0, 1]]

/-- Player 2's payoffs in the reduced strategic form of Figure 111.1. -/
def ex110U₂ : Fin 3 → Fin 2 → ℤ := ![![2, 2], ![1, 0], ![0, 3]]

/-- **Figure 111.1** (O&R, p. 111), right: the reduced strategic form of BoS with an outside
option. The payoffs of the outcome of the profile in which player 1 chooses Concert (`y`) or
Book, then `x`, and player 2 chooses `c` are the entries of the `3 × 2` tables. -/
theorem figure_111_1 (y x c : Bool) :
    Sum.elim (ex110Pay 0) (fun _ => 0) (ex110Form.outcome (ex110Prof y x c)).1 =
      iwdTable ex110U₁ (ex110Row y x) (iwdCol c) ∧
    Sum.elim (ex110Pay 1) (fun _ => 0) (ex110Form.outcome (ex110Prof y x c)).1 =
      iwdTable ex110U₂ (ex110Row y x) (iwdCol c) := by
  rw [ex110Prof_outcome]
  cases y <;> cases x <;> cases c <;>
    norm_num [ex110Pay, bos3Pay, iwdTable, ex110U₁, ex110U₂, ex110Row, iwdCol]

/-- **Claim** (O&R, §6.6.2, p. 110; Example 110.1). The payoffs of Figure 111.1 agree with the
verbal description: each player prefers hearing the music of his favourite composer (`B` for
player 1, `S` for player 2) in the company of the other player to staying at home, and prefers
staying at home to every other outcome of the concert (going alone, or hearing the music of his
less-preferred composer). -/
theorem claim_6_6_h (i : Fin 2) :
    ex110Pay i [Sum.inl false] <
      ex110Pay i [Sum.inl true, Sum.inr (decide (i = 0), decide (i = 0))] ∧
    ∀ z : Bool × Bool, z ≠ (decide (i = 0), decide (i = 0)) →
      ex110Pay i [Sum.inl true, Sum.inr z] < ex110Pay i [Sum.inl false] := by
  refine ⟨?_, fun ⟨z₁, z₂⟩ hz => ?_⟩
  · fin_cases i <;> norm_num [ex110Pay, bos3Pay]
  · fin_cases i <;> cases z₁ <;> cases z₂ <;> simp_all [ex110Pay, bos3Pay]

/-- In Example 110.1 the profile in which player 1 chooses Book and both players choose `S`
after Concert is a subgame perfect equilibrium (with outcome Book). -/
theorem ex110_book_isSubgamePerfect : ex110Game.IsSubgamePerfect (ex110Prof false false false) := by
  refine (ex110Game.exercise_103_3_1 (twoStageTree_hasFiniteHorizon _ _ ex110HTS) _).mpr ?_
  intro h hh i hi b hb hoth
  change Sum.elim (ex110Pay i) (fun _ => 0) (ex110Form.outcomeFrom _ _ _).1 ≤
    Sum.elim (ex110Pay i) (fun _ => 0) (ex110Form.outcomeFrom _ _ _).1
  rcases twoStageTree_isNonterminal_cases ex110HTS hh with ⟨rfl, -⟩ | ⟨y, hy, rfl⟩
  · have e : ex110Form.outcomeFrom (ex110Prof false false false) [] hh.1 =
        ⟨Sum.inl [Sum.inl false], ex110_book_terminal⟩ := ex110Prof_book false false
    rw [e]
    have hi0 : i = 0 := hi
    subst hi0
    obtain ⟨y', -, rfl⟩ := (twoStageTree_mem_nil_append ex110HTS).mp hb
    cases y'
    · rw [ex110_outcome_book]
    · rw [ex110Prof_concert']
      norm_num [ex110Pay, bos3Pay]
  · have hyt : y = true := hy
    subst hyt
    obtain ⟨-, ⟨z₁, z₂⟩, rfl⟩ := (twoStageTree_mem_single_append ex110HTS).mp hb
    rw [ex110_outcome_two, ex110Prof_concert]
    have hj := twoStageProfile_jointAct_single (B := fun _ => Bool ⊕ Bool) false (Set.mem_univ _)
      (fun _ => (false, false)) (Set.mem_singleton true) ex110_nt_concert
    simp only [Sum.elim_inl, ex110Pay]
    fin_cases i
    · have := hoth 1 trivial (by decide)
      rw [hj] at this
      have h2 : z₂ = false := by simpa using this
      subst h2
      cases z₁ <;> norm_num [bos3Pay]
    · have := hoth 0 trivial (by decide)
      rw [hj] at this
      have h1 : z₁ = false := by simpa using this
      subst h1
      cases z₂ <;> norm_num [bos3Pay]

/-! #### Burning money (Example 111.1, Exercise 114.2) -/

/-- The payoffs of the burning-money game built on a two-player game `g` with actions
`Bool × Bool` (O&R, Example 111.1 and Exercise 114.2): player 1 first burns a dollar (`true` =
`D`) or not (`false` = `0`), then the players play `g`; player 1's payoff is reduced by `1` if
she burned the dollar. The game form is the cheap-talk form with messages `Bool`. -/
def burnPay (g : Fin 2 → Bool × Bool → ℝ) (i : Fin 2) : List (Bool ⊕ (Bool × Bool)) → ℝ
  | [Sum.inl y, Sum.inr z] => g i z - if y ∧ i = 0 then 1 else 0
  | _ => 0

/-- The burning-money game built on `g` (Figure 112.1 for `g = bos3Pay`; Exercise 114.2 for
`g = coordPay`). -/
abbrev burnGame (g : Fin 2 → Bool × Bool → ℝ) :
    SimultaneousGame (Fin 2) (Bool ⊕ (Bool × Bool)) (fun _ => Bool ⊕ Bool) where
  form := cheapTalkForm Bool
  pref i := UtilityPref fun z => Sum.elim (burnPay g i) (fun _ => 0) z.1
  isPreference i := isPreference_of_represents
    (u := fun z : (cheapTalkForm Bool).form.Terminal => Sum.elim (burnPay g i) (fun _ => 0) z.1)
    fun _ _ => Iff.rfl

/-- The profile in which player 1 burns (`y`) or not and plays `x` in the second stage, and
player 2 plays `c₀` after `0` and `c₁` after `D`. -/
abbrev burnProf (y x c₀ c₁ : Bool) : Profile (cheapTalkForm Bool).Strategy :=
  twoStageProfile y (Set.mem_univ y) fun y' => (x, if y' then c₁ else c₀)

theorem burnProf_single (y x c₀ c₁ y' : Bool) :
    (cheapTalkForm Bool).outcomeFrom (burnProf y x c₀ c₁) [Sum.inl y']
        (cheapTalk_nt_single y').1 =
      ⟨Sum.inl [Sum.inl y', Sum.inr (x, if y' then c₁ else c₀)], cheapTalk_term2 y' _⟩ :=
  ((cheapTalkForm Bool).outcomeFrom_eq_append' _ (cheapTalk_nt_single y')
    (cheapTalk_term2 y' _).1
    (twoStageProfile_jointAct_single _ _ _ (Set.mem_univ y') _)).trans
    ((cheapTalkForm Bool).outcomeFrom_of_isFiniteTerminal _ (cheapTalk_term2 y' _))

theorem burn_nt_nil : (cheapTalkForm Bool).form.IsNonterminal [] :=
  (twoStageTree_isNonterminal_iff (cheapTalkHTS (M := Bool))).mpr
    (Or.inl ⟨rfl, true, Set.mem_univ _⟩)

theorem burnProf_nil (y x c₀ c₁ : Bool) :
    (cheapTalkForm Bool).outcomeFrom (burnProf y x c₀ c₁) [] burn_nt_nil.1 =
      ⟨Sum.inl [Sum.inl y, Sum.inr (x, if y then c₁ else c₀)], cheapTalk_term2 y _⟩ :=
  ((cheapTalkForm Bool).outcomeFrom_eq_append' _ burn_nt_nil (cheapTalk_nt_single y).1
    (twoStageProfile_jointAct_nil _ _ _ _)).trans (burnProf_single y x c₀ c₁ y)

/-- The outcome of `burnProf y x c₀ c₁`. -/
theorem burnProf_outcome (y x c₀ c₁ : Bool) :
    ((cheapTalkForm Bool).outcome (burnProf y x c₀ c₁)).1 =
      Sum.inl [Sum.inl y, Sum.inr (x, if y then c₁ else c₀)] :=
  congrArg Subtype.val (burnProf_nil y x c₀ c₁)

/-- **Claim** (O&R, §6.6.2, p. 111; Example 111.1). The two subgames that follow player 1's
initial move are strategically identical: after `D` player 1's payoffs are those after `0`
minus `1`, player 2's are the same, so both players have the same preferences over the outcomes
of BoS after `D` as after `0` (for any base game `g`). -/
theorem claim_6_6_j (g : Fin 2 → Bool × Bool → ℝ) (i : Fin 2) (z z' : Bool × Bool) :
    burnPay g i [Sum.inl true, Sum.inr z] =
        burnPay g i [Sum.inl false, Sum.inr z] - (if i = 0 then 1 else 0) ∧
      (burnPay g i [Sum.inl true, Sum.inr z] ≤ burnPay g i [Sum.inl true, Sum.inr z'] ↔
        burnPay g i [Sum.inl false, Sum.inr z] ≤ burnPay g i [Sum.inl false, Sum.inr z']) := by
  fin_cases i <;> simp [burnPay]

/-- In Example 111.1 the profile in which player 1 does not burn and both players play `S` after
either first move is a subgame perfect equilibrium, with outcome `(0, (S, S))`. -/
theorem burn_SS_isSubgamePerfect :
    (burnGame bos3Pay).IsSubgamePerfect (burnProf false false false false) := by
  refine ((burnGame bos3Pay).exercise_103_3_1
    (twoStageTree_hasFiniteHorizon _ _ (cheapTalkHTS (M := Bool))) _).mpr ?_
  intro h hh i hi b hb hoth
  change Sum.elim (burnPay bos3Pay i) (fun _ => 0) ((cheapTalkForm Bool).outcomeFrom _ _ _).1 ≤
    Sum.elim (burnPay bos3Pay i) (fun _ => 0) ((cheapTalkForm Bool).outcomeFrom _ _ _).1
  rcases twoStageTree_isNonterminal_cases (cheapTalkHTS (M := Bool)) hh with
    ⟨rfl, -⟩ | ⟨m, -, rfl⟩
  · have e : (cheapTalkForm Bool).outcomeFrom (burnProf false false false false) [] hh.1 =
        _ := burnProf_nil false false false false
    rw [e]
    have hi0 : i = 0 := hi
    subst hi0
    obtain ⟨m, -, rfl⟩ := (twoStageTree_mem_nil_append (cheapTalkHTS (M := Bool))).mp hb
    have e' : (cheapTalkForm Bool).outcomeFrom (burnProf false false false false)
        ([] ++ [Sum.inl m]) hb = _ := burnProf_single false false false false m
    rw [e']
    cases m <;> norm_num [burnPay, bos3Pay]
  · obtain ⟨-, ⟨z₁, z₂⟩, rfl⟩ := (twoStageTree_mem_single_append (cheapTalkHTS (M := Bool))).mp hb
    rw [cheapTalk_outcome_two, burnProf_single]
    have hj := twoStageProfile_jointAct_single (B := fun _ => Bool ⊕ Bool)
      (hTS := cheapTalkHTS (M := Bool)) (Q := Set.univ) false (Set.mem_univ false)
      (fun y' => (false, if y' then false else false)) (Set.mem_univ m) (cheapTalk_nt_single m)
    simp only [Sum.elim_inl, burnPay]
    fin_cases i
    · have := hoth 1 trivial (by decide)
      rw [hj] at this
      have h2 : z₂ = false := by simpa using this
      subst h2
      cases z₁ <;> cases m <;> norm_num [bos3Pay]
    · have := hoth 0 trivial (by decide)
      rw [hj] at this
      have h1 : z₁ = false := by simpa using this
      subst h1
      cases z₂ <;> cases m <;> norm_num [bos3Pay]

/-! #### Example 110.1: iterated elimination in the reduced strategic form -/

/-- The states reachable by O&R's iterated elimination in Figure 111.1 (Example 110.1), with
certificates. -/
def ex110MReach : List (IwdEntry 3 2) :=
  [((Finset.univ, Finset.univ), ({2}, ∅),
      ![![1, 1], ![2, 1], ![1, 1]],
      ![![1, 3, 1], ![1, 1, 1]]),
    (({0, 1}, Finset.univ), (∅, {1}),
      ![![1, 1], ![2, 1], ![1, 1]],
      ![![1, 1, 1], ![1, 1, 1]]),
    (({0, 1}, {0}), ({0}, ∅),
      ![![1, 1], ![1, 1], ![1, 1]],
      ![![1, 1, 1], ![1, 1, 1]]),
    (({1}, {0}), (∅, ∅),
      ![![1, 1], ![1, 1], ![1, 1]],
      ![![1, 1, 1], ![1, 1, 1]])]

set_option maxRecDepth 20000 in
/-- **Example 110.1** (O&R, pp. 110-111). In the reduced strategic form of BoS with an outside
option (rows `Book, B, S`, columns `B, S`; `figure_111_1`): `S` is strictly dominated for
player 1 by `Book`; once it is eliminated, `S` is weakly dominated for player 2 by `B`; then
`Book` is strictly dominated for player 1 by `B`, leaving `(B, B)`. Each elimination is a stage
of O&R's iterated elimination of weakly dominated actions, and `{B} × {B}` survives. At the
start only player 1's `S` is weakly dominated (even allowing mixed dominators: player 2's
columns and player 1's `Book` and `B` have best-reply certificates), and EVERY order of O&R's
procedure ends at `{B} × {B}`; its outcome is Concert followed by `(B, B)`. -/
theorem example_110_1 :
    (∀ b, ex110U₁ 2 b < ex110U₁ 0 b) ∧
    iwdDomRows ex110U₁ (Finset.univ, Finset.univ) = {2} ∧
    iwdDomCols ex110U₂ (Finset.univ, Finset.univ) = ∅ ∧
    (∀ a ∈ ({0, 1} : Finset (Fin 3)), ex110U₂ a 1 ≤ ex110U₂ a 0) ∧ ex110U₂ 1 1 < ex110U₂ 1 0 ∧
    ex110U₁ 0 0 < ex110U₁ 1 0 ∧
    IsIEWDAStep (iwdGame ex110U₁ ex110U₂) (iwdFam (Finset.univ, Finset.univ))
      (iwdFam ({0, 1}, Finset.univ)) ∧
    IsIEWDAStep (iwdGame ex110U₁ ex110U₂) (iwdFam ({0, 1}, Finset.univ))
      (iwdFam ({0, 1}, {0})) ∧
    IsIEWDAStep (iwdGame ex110U₁ ex110U₂) (iwdFam ({0, 1}, {0})) (iwdFam ({1}, {0})) ∧
    SurvivesIEWDAFamily (iwdGame ex110U₁ ex110U₂) (iwdFam ({1}, {0})) ∧
    (∀ X, SurvivesIEWDAFamily (iwdGame ex110U₁ ex110U₂) X → X = iwdFam ({1}, {0})) ∧
    (ex110Form.outcome (ex110Prof true true true)).1 = Sum.inl [Sum.inl true, Sum.inr (true, true)]
    := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    iwd_isIEWDAStep _ _ _ _ (by decide), iwd_isIEWDAStep _ _ _ _ (by decide),
    iwd_isIEWDAStep _ _ _ _ (by decide),
    iwd_survives_of_path _ _ [(Finset.univ, Finset.univ), ({0, 1}, Finset.univ), ({0, 1}, {0})]
      _ rfl (by decide) (fun _ _ => 1) (fun _ _ => 1) (by decide) (by decide), fun X hX => ?_, ?_⟩
  · obtain ⟨P, hP, rfl⟩ := iwd_survives_final _ _ ex110MReach (by decide) (by decide)
      (by decide) (by decide)
      [({1}, {0})] (by decide) hX
    rw [List.mem_singleton.mp hP]
  · rw [ex110Prof_outcome]
    rfl

/-! #### Example 111.1 and Exercise 114.2: the reduced strategic forms -/

/-- The row of player 1's reduced strategy in Figures 112.1 and 114.1 (burning money): burn
`y` (`true` = `D`), then `x` in the second stage; rows `0X, 0Y, DX, DY` with `X = B` (or `A`)
coded `true`. -/
def burnRow (y x : Bool) : Fin 4 := if y then (if x then 2 else 3) else (if x then 0 else 1)

/-- The column of player 2's strategy: `c₀` after `0`, `c₁` after `D`; columns `XX, XY, YX, YY`
(the first letter after `0`), `X` coded `true`. -/
def burnCol (c₀ c₁ : Bool) : Fin 4 :=
  if c₀ then (if c₁ then 0 else 1) else (if c₁ then 2 else 3)

/-- Player 1's payoffs in the reduced strategic form of Figure 112.1 (Example 111.1). -/
def burnU₁ : Fin 4 → Fin 4 → ℤ :=
  ![![3, 3, 0, 0], ![0, 0, 1, 1], ![2, -1, 2, -1], ![-1, 0, -1, 0]]

/-- Player 2's payoffs in the reduced strategic form of Figure 112.1. -/
def burnU₂ : Fin 4 → Fin 4 → ℤ :=
  ![![1, 1, 0, 0], ![0, 0, 3, 3], ![1, 0, 1, 0], ![0, 3, 0, 3]]

/-- Player 1's payoffs in the reduced strategic form of the game of Exercise 114.2. -/
def coordU₁ : Fin 4 → Fin 4 → ℤ :=
  ![![2, 2, 0, 0], ![0, 0, 1, 1], ![1, -1, 1, -1], ![-1, 0, -1, 0]]

/-- Player 2's payoffs in the reduced strategic form of the game of Exercise 114.2. -/
def coordU₂ : Fin 4 → Fin 4 → ℤ :=
  ![![2, 2, 0, 0], ![0, 0, 1, 1], ![2, 0, 2, 0], ![0, 1, 0, 1]]

/-- **Figure 112.1** (O&R, p. 112), bottom: the reduced strategic form of the burning-money
game. The payoffs of the outcome of `burnProf y x c₀ c₁` are the entries of the `4 × 4`
tables `burnU₁`, `burnU₂`. -/
theorem figure_112_1 (y x c₀ c₁ : Bool) :
    Sum.elim (burnPay bos3Pay 0) (fun _ => 0)
        ((cheapTalkForm Bool).outcome (burnProf y x c₀ c₁)).1 =
      iwdTable burnU₁ (burnRow y x) (burnCol c₀ c₁) ∧
    Sum.elim (burnPay bos3Pay 1) (fun _ => 0)
        ((cheapTalkForm Bool).outcome (burnProf y x c₀ c₁)).1 =
      iwdTable burnU₂ (burnRow y x) (burnCol c₀ c₁) := by
  rw [burnProf_outcome]
  cases y <;> cases x <;> cases c₀ <;> cases c₁ <;>
    norm_num [burnPay, bos3Pay, iwdTable, burnU₁, burnU₂, burnRow, burnCol]

/-- The reduced strategic form of the game of Exercise 114.2 (burning money before the
coordination game of Figure 114.1). -/
theorem figure_114_1_reduced (y x c₀ c₁ : Bool) :
    Sum.elim (burnPay coordPay 0) (fun _ => 0)
        ((cheapTalkForm Bool).outcome (burnProf y x c₀ c₁)).1 =
      iwdTable coordU₁ (burnRow y x) (burnCol c₀ c₁) ∧
    Sum.elim (burnPay coordPay 1) (fun _ => 0)
        ((cheapTalkForm Bool).outcome (burnProf y x c₀ c₁)).1 =
      iwdTable coordU₂ (burnRow y x) (burnCol c₀ c₁) := by
  rw [burnProf_outcome]
  cases y <;> cases x <;> cases c₀ <;> cases c₁ <;>
    norm_num [burnPay, coordPay, iwdTable, coordU₁, coordU₂, burnRow, burnCol]

/-- The states reachable by O&R's iterated elimination in Figure 112.1 (Example 111.1), with
certificates. -/
def burnMReach : List (IwdEntry 4 4) :=
  [((Finset.univ, Finset.univ), ({3}, ∅),
      ![![1, 1, 1, 1], ![1, 1, 1, 5], ![1, 1, 3, 1], ![1, 1, 1, 1]],
      ![![3, 1, 3, 1], ![3, 1, 1, 1], ![1, 1, 3, 1], ![1, 1, 1, 1]]),
    (({0, 1, 2}, Finset.univ), (∅, {1, 3}),
      ![![1, 1, 1, 1], ![1, 1, 1, 5], ![1, 1, 3, 1], ![1, 1, 1, 1]],
      ![![3, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]),
    (({0, 1, 2}, {0, 2, 3}), (∅, {3}),
      ![![1, 1, 1, 1], ![1, 1, 1, 2], ![1, 1, 1, 1], ![1, 1, 1, 1]],
      ![![3, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]),
    (({0, 1, 2}, {0, 1, 2}), ({1}, {1}),
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 3, 1], ![1, 1, 1, 1]],
      ![![3, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]),
    (({0, 1, 2}, {0, 2}), ({1}, ∅),
      ![![2, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]],
      ![![3, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]),
    (({0, 2}, {0, 1, 2}), (∅, {1, 2}),
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 3, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]),
    (({0, 2}, {0, 2}), (∅, {2}),
      ![![2, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]),
    (({0, 2}, {0, 1}), ({2}, {1}),
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]),
    (({0, 2}, {0}), ({2}, ∅),
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]),
    (({0}, {0, 1}), (∅, ∅),
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]),
    (({0}, {0}), (∅, ∅),
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]])]

/-- The states reachable by O&R's iterated elimination in the reduced strategic form of
Exercise 114.2, with certificates. -/
def coordMReach : List (IwdEntry 4 4) :=
  [((Finset.univ, Finset.univ), ({3}, ∅),
      ![![1, 1, 1, 1], ![1, 1, 1, 3], ![3, 1, 7, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 2], ![1, 2, 1, 1], ![1, 2, 1, 2]]),
    (({0, 1, 2}, Finset.univ), (∅, {1, 3}),
      ![![1, 1, 1, 1], ![1, 1, 1, 3], ![3, 1, 7, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 2, 1, 1], ![1, 1, 1, 1]]),
    (({0, 1, 2}, {0, 2, 3}), (∅, {3}),
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![2, 1, 3, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 2, 1, 1], ![1, 1, 1, 1]]),
    (({0, 1, 2}, {0, 1, 2}), (∅, {1}),
      ![![1, 1, 1, 1], ![1, 1, 4, 1], ![1, 1, 4, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 2, 1, 1], ![1, 1, 1, 1]]),
    (({0, 1, 2}, {0, 2}), ({1}, ∅),
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 2, 1, 1], ![1, 1, 1, 1]]),
    (({0, 2}, {0, 2}), (∅, {2}),
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]),
    (({0, 2}, {0}), ({2}, ∅),
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]),
    (({0}, {0}), (∅, ∅),
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]])]

/-- Only the profiles `burnProf false true c₀ c₁` with `c₀ = true` occupy the cells `(0, 0)` and
`(0, 1)`. -/
theorem burnRowCol_zero (y x c₀ c₁ : Bool) (hr : burnRow y x = 0)
    (hc : burnCol c₀ c₁ = 0 ∨ burnCol c₀ c₁ = 1) : y = false ∧ x = true ∧ c₀ = true := by
  revert hr hc
  cases y <;> cases x <;> cases c₀ <;> cases c₁ <;> decide

set_option maxRecDepth 20000 in
/-- **Example 111.1** (O&R, pp. 111-112; burning money). In the reduced strategic form
(`figure_112_1`; rows `0B, 0S, DB, DS`, columns `BB, BS, SB, SS`): 1. `DS` is weakly dominated
by `0B`; 2. `SS` is weakly dominated by `SB`; 3. `BS` by `BB`; 4. `0S` is strictly dominated
by `DB`; 5. `SB` is weakly dominated by `BB`; 6. `DB` is strictly dominated by `0B`. These are
stages of O&R's iterated elimination of weakly dominated actions, and `{0B} × {BB}` survives;
its outcome is `(0, (B, B))` with payoffs `(3, 1)`, player 1's favourite outcome. For EVERY
order of O&R's procedure the surviving family is `{0B} × {BB}` or `{0B} × {BB, BS}` (the latter
after an order that eliminates `0S` by the mixed strategy `⅓ 0B + ⅔ DB` before `BS` is
eliminated: `example_111_1_mixed`), and every surviving profile has the outcome `(0, (B, B))`. -/
theorem example_111_1 :
    ((∀ b, burnU₁ 3 b ≤ burnU₁ 0 b) ∧ ∃ b, burnU₁ 3 b < burnU₁ 0 b) ∧
    ((∀ a ∈ ({0, 1, 2} : Finset (Fin 4)), burnU₂ a 3 ≤ burnU₂ a 2) ∧
      ∃ a ∈ ({0, 1, 2} : Finset (Fin 4)), burnU₂ a 3 < burnU₂ a 2) ∧
    ((∀ a ∈ ({0, 1, 2} : Finset (Fin 4)), burnU₂ a 1 ≤ burnU₂ a 0) ∧
      ∃ a ∈ ({0, 1, 2} : Finset (Fin 4)), burnU₂ a 1 < burnU₂ a 0) ∧
    (∀ b ∈ ({0, 2} : Finset (Fin 4)), burnU₁ 1 b < burnU₁ 2 b) ∧
    ((∀ a ∈ ({0, 2} : Finset (Fin 4)), burnU₂ a 2 ≤ burnU₂ a 0) ∧
      ∃ a ∈ ({0, 2} : Finset (Fin 4)), burnU₂ a 2 < burnU₂ a 0) ∧
    burnU₁ 2 0 < burnU₁ 0 0 ∧
    SurvivesIEWDAFamily (iwdGame burnU₁ burnU₂) (iwdFam ({0}, {0})) ∧
    (∀ X, SurvivesIEWDAFamily (iwdGame burnU₁ burnU₂) X →
      X = iwdFam ({0}, {0}) ∨ X = iwdFam ({0}, {0, 1})) ∧
    (∀ y x c₀ c₁, burnRow y x = 0 → (burnCol c₀ c₁ = 0 ∨ burnCol c₀ c₁ = 1) →
      ((cheapTalkForm Bool).outcome (burnProf y x c₀ c₁)).1 =
        Sum.inl [Sum.inl false, Sum.inr (true, true)]) ∧
    (∀ a b, burnU₁ a b ≤ burnU₁ 0 0) ∧ burnU₁ 0 0 = 3 ∧ burnU₂ 0 0 = 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    iwd_survives_of_path _ _ [(Finset.univ, Finset.univ), ({0, 1, 2}, Finset.univ),
      ({0, 1, 2}, {0, 1, 2}), ({0, 1, 2}, {0, 2}), ({0, 2}, {0, 2}), ({0, 2}, {0})] _ rfl
      (by decide) (fun _ _ => 1) (fun _ _ => 1) (by decide) (by decide), fun X hX => ?_,
    fun y x c₀ c₁ hr hc => ?_, by decide, by decide, by decide⟩
  · obtain ⟨P, hP, rfl⟩ := iwd_survives_final _ _ burnMReach (by decide) (by decide)
      (by decide) (by decide)
      [({0}, {0}), ({0}, {0, 1})] (by decide) hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · obtain ⟨rfl, rfl, rfl⟩ := burnRowCol_zero y x c₀ c₁ hr hc
    rw [burnProf_outcome]
    rfl

/-- The mixed strategy `⅓ 0B + ⅔ DB` of player 1 in Figure 112.1. -/
noncomputable def burnMix : PMF (Fin 4) :=
  vecToPMF ![1 / 3, 0, 2 / 3, 0] ⟨fun y => by fin_cases y <;> norm_num,
    by simp only [Fin.sum_univ_four]; norm_num⟩

/-- **Example 111.1** (O&R, pp. 111-112), mixed domination matters: after `DS`, `SS` and `SB`
have been eliminated (rows `0B, 0S, DB`, columns `BB, BS, SB`), the row `0S` is weakly dominated
by no remaining PURE strategy, but it is strictly (hence weakly) dominated by the mixed strategy
`⅓ 0B + ⅔ DB`. So the pure-dominance procedure and O&R's differ in this game; both end with the
outcome `(0, (B, B))` (`example_111_1`). -/
theorem example_111_1_mixed :
    ¬IwdRowDom burnU₁ {0, 1, 2} {0, 1, 2} 1 ∧
    IsStrictlyDominatedIn (iwdGame burnU₁ burnU₂) (iwdFam ({0, 1, 2}, {0, 1, 2})) 0 (1 : Fin 4) ∧
    IsWeaklyDominatedIn (iwdGame burnU₁ burnU₂) (iwdFam ({0, 1, 2}, {0, 1, 2})) 0 (1 : Fin 4) := by
  have hsupp : burnMix.support ⊆
      iwdFam (({0, 1, 2}, {0, 1, 2}) : Finset (Fin 4) × Finset (Fin 4)) 0 := by
    have key : ∀ y : Fin 4, burnMix y ≠ 0 → y ∈ ({0, 1, 2} : Finset (Fin 4)) := by
      intro y hy
      have ht : (burnMix y).toReal = ![1 / 3, 0, 2 / 3, 0] y := vecToPMF_apply_toReal _ _ y
      fin_cases y
      · decide
      · decide
      · decide
      · exfalso
        refine hy ((ENNReal.toReal_eq_zero_iff _).mp ?_ |>.resolve_right (PMF.apply_ne_top _ _))
        simpa using ht
    exact fun y hy => (mem_iwdFam_zero _ y).mpr (key y ((PMF.mem_support_iff _ _).mp hy))
  have hs : IsStrictlyDominatedIn (iwdGame burnU₁ burnU₂) (iwdFam ({0, 1, 2}, {0, 1, 2})) 0
      (1 : Fin 4) :=
    isStrictlyDominatedIn_bimatrix_zero _ _ _ _ burnMix hsupp ![1 / 3, 0, 2 / 3, 0]
      (vecToPMF_apply_toReal _ _) fun c hc => by
        have hc' : c ∈ ({0, 1, 2} : Finset (Fin 4)) := (mem_iwdFam_one _ c).mp hc
        simp only [Fin.sum_univ_four]
        fin_cases c <;> simp_all <;> norm_num [iwdTable, burnU₁]
  obtain ⟨α, hα, h⟩ := hs
  refine ⟨by decide, ⟨α, hα, h⟩, α, hα, fun b hb => (h b hb).le,
    others (pp (1 : Fin 4) (0 : Fin 4)) 0,
    others_pp_mem_zero _ _ _ ((mem_iwdFam_one _ _).mpr (by decide)), h _
    (others_pp_mem_zero _ _ _ ((mem_iwdFam_one _ _).mpr (by decide)))⟩

set_option maxRecDepth 20000 in
/-- **Exercise 114.2** (O&R, p. 114). Burning money before the coordination game of
Figure 114.1. In the reduced strategic form (`figure_114_1_reduced`; rows `0A, 0B, DA, DB`,
columns `AA, AB, BA, BB`) O&R's iterated elimination of weakly dominated actions can proceed to
`{0A} × {AA}`, which survives, and EVERY order (mixed dominators, any number of actions at each
stage) ends there. The set of surviving outcomes is the single outcome `(0, (A, A))`: no money
is burned and the players coordinate on `A`, payoffs `(2, 2)`. -/
theorem exercise_114_2 :
    SurvivesIEWDAFamily (iwdGame coordU₁ coordU₂) (iwdFam ({0}, {0})) ∧
    (∀ X, SurvivesIEWDAFamily (iwdGame coordU₁ coordU₂) X → X = iwdFam ({0}, {0})) ∧
    (∀ y x c₀ c₁, burnRow y x = 0 → burnCol c₀ c₁ = 0 →
      ((cheapTalkForm Bool).outcome (burnProf y x c₀ c₁)).1 =
        Sum.inl [Sum.inl false, Sum.inr (true, true)]) ∧
    coordU₁ 0 0 = 2 ∧ coordU₂ 0 0 = 2 := by
  refine ⟨iwd_survives_of_path _ _ [(Finset.univ, Finset.univ), ({0, 1, 2}, Finset.univ),
      ({0, 1, 2}, {0, 1, 2}), ({0, 1, 2}, {0, 2}), ({0, 2}, {0, 2}), ({0, 2}, {0})] _ rfl
      (by decide) (fun _ _ => 1) (fun _ _ => 1) (by decide) (by decide), fun X hX => ?_,
    fun y x c₀ c₁ hr hc => ?_, by decide, by decide⟩
  · obtain ⟨P, hP, rfl⟩ := iwd_survives_final _ _ coordMReach (by decide) (by decide)
      (by decide) (by decide)
      [({0}, {0})] (by decide) hX
    rw [List.mem_singleton.mp hP]
  · obtain ⟨rfl, rfl, rfl⟩ := burnRowCol_zero y x c₀ c₁ hr (Or.inl hc)
    rw [burnProf_outcome]
    rfl

/-! #### Claims 6.6 (k), (l): the intuitive argument and the other subgame perfect equilibria -/

/-- **Claim** (O&R, §6.6.2, p. 112; Example 111.1). The bounds used in the intuitive argument:
after `0`, against every belief `p` that player 2 plays `B`, player 1 has an action with
expected payoff at least `3/4` (`max (3p, 1 - p) ≥ 3/4`, with equality at `p = 1/4`); after
`D`, the action `S` yields at most `0` (the book: "not in excess of 3/4"); after `D`, against
`B` the action `B` yields `2`; after `0`, the action `S` yields at most `1 < 2`. -/
theorem claim_6_6_k :
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      3 / 4 ≤ max (p * burnPay bos3Pay 0 [Sum.inl false, Sum.inr (true, true)] +
          (1 - p) * burnPay bos3Pay 0 [Sum.inl false, Sum.inr (true, false)])
        (p * burnPay bos3Pay 0 [Sum.inl false, Sum.inr (false, true)] +
          (1 - p) * burnPay bos3Pay 0 [Sum.inl false, Sum.inr (false, false)])) ∧
    max ((1 / 4 : ℝ) * burnPay bos3Pay 0 [Sum.inl false, Sum.inr (true, true)] +
          (1 - 1 / 4) * burnPay bos3Pay 0 [Sum.inl false, Sum.inr (true, false)])
        ((1 / 4 : ℝ) * burnPay bos3Pay 0 [Sum.inl false, Sum.inr (false, true)] +
          (1 - 1 / 4) * burnPay bos3Pay 0 [Sum.inl false, Sum.inr (false, false)]) = 3 / 4 ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      p * burnPay bos3Pay 0 [Sum.inl true, Sum.inr (false, true)] +
        (1 - p) * burnPay bos3Pay 0 [Sum.inl true, Sum.inr (false, false)] ≤ 0) ∧
    burnPay bos3Pay 0 [Sum.inl true, Sum.inr (true, true)] = 2 ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      p * burnPay bos3Pay 0 [Sum.inl false, Sum.inr (false, true)] +
        (1 - p) * burnPay bos3Pay 0 [Sum.inl false, Sum.inr (false, false)] ≤ 1) ∧
    (1 : ℝ) < 2 := by
  have e1 : burnPay bos3Pay 0 [Sum.inl false, Sum.inr (true, true)] = 3 := by
    norm_num [burnPay, bos3Pay]
  have e2 : burnPay bos3Pay 0 [Sum.inl false, Sum.inr (true, false)] = 0 := by
    norm_num [burnPay, bos3Pay]
  have e3 : burnPay bos3Pay 0 [Sum.inl false, Sum.inr (false, true)] = 0 := by
    norm_num [burnPay, bos3Pay]
  have e4 : burnPay bos3Pay 0 [Sum.inl false, Sum.inr (false, false)] = 1 := by
    norm_num [burnPay, bos3Pay]
  have e5 : burnPay bos3Pay 0 [Sum.inl true, Sum.inr (false, true)] = -1 := by
    norm_num [burnPay, bos3Pay]
  have e6 : burnPay bos3Pay 0 [Sum.inl true, Sum.inr (false, false)] = 0 := by
    norm_num [burnPay, bos3Pay]
  have e7 : burnPay bos3Pay 0 [Sum.inl true, Sum.inr (true, true)] = 2 := by
    norm_num [burnPay, bos3Pay]
  rw [e1, e2, e3, e4, e5, e6, e7]
  refine ⟨fun p _ _ => ?_, by norm_num, fun p hp _ => by linarith, rfl,
    fun p hp _ => by linarith, by norm_num⟩
  rcases le_or_gt p (1 / 4) with h | h
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

/-- **Claim** (O&R, §6.6.2, pp. 112-113). The outcomes excluded by the forward-induction
argument are subgame perfect equilibrium outcomes: Book in Example 110.1 (player 1 chooses Book,
both play `S` after Concert) and `(0, (S, S))` in Example 111.1. -/
theorem claim_6_6_l :
    ex110Game.IsSubgamePerfect (ex110Prof false false false) ∧
    (ex110Form.outcome (ex110Prof false false false)).1 = Sum.inl [Sum.inl false] ∧
    (burnGame bos3Pay).IsSubgamePerfect (burnProf false false false false) ∧
    ((cheapTalkForm Bool).outcome (burnProf false false false false)).1 =
      Sum.inl [Sum.inl false, Sum.inr (false, false)] := by
  refine ⟨ex110_book_isSubgamePerfect, ?_, burn_SS_isSubgamePerfect, ?_⟩
  · rw [ex110Prof_outcome]
    rfl
  · rw [burnProf_outcome]
    rfl

/-! #### Exercise 114.1: both players may burn a dollar -/

/-- Integer BoS payoffs of Figure 112.1 (`true` = `B`). -/
def b114Bos (i : Fin 2) (z : Bool × Bool) : ℤ :=
  if z.1 = z.2 then (if z.1 = decide (i = 0) then 3 else 1) else 0

/-- The outcome of a pair of reduced strategies in the game of Exercise 114.1. Player 1 burns
(`b₁`), then plays `x₀` in BoS if player 2 did not burn and `x₁` if he did; player 2 burns
`c₀` after `0` and `c₁` after `D`, and plays `y₀` in BoS after `0` and `y₁` after `D` (player 1's
strategies are reduced over her unreached first move, player 2's over his unreached burning
decision). The outcome is (player 1 burns, player 2 burns, BoS profile). -/
def b114Outcome (b₁ x₀ x₁ c₀ c₁ y₀ y₁ : Bool) : Bool × Bool × (Bool × Bool) :=
  (b₁, (if b₁ then c₁ else c₀),
    ((if (if b₁ then c₁ else c₀) then x₁ else x₀), (if b₁ then y₁ else y₀)))

/-- The payoffs of an outcome of Exercise 114.1: BoS payoffs, minus one for a player who burned
a dollar. -/
def b114Pay (i : Fin 2) (o : Bool × Bool × (Bool × Bool)) : ℤ :=
  b114Bos i o.2.2 - (if i = 0 then (if o.1 then 1 else 0) else (if o.2.1 then 1 else 0))

/-- The row of player 1's reduced strategy `(b₁, x₀, x₁)` (`8` rows). -/
def b114Row (b₁ x₀ x₁ : Bool) : Fin 8 :=
  (if b₁ then 4 else 0) + (if x₀ then 0 else 2) + (if x₁ then 0 else 1)

/-- The column of player 2's reduced strategy `(c₀, c₁, y₀, y₁)` (`16` columns). -/
def b114Col (c₀ c₁ y₀ y₁ : Bool) : Fin 16 :=
  (if c₀ then 8 else 0) + (if c₁ then 4 else 0) + (if y₀ then 0 else 2) + (if y₁ then 0 else 1)

/-- Player 1's payoffs in the `8 × 16` reduced strategic form of Exercise 114.1. -/
def b114U₁ : Fin 8 → Fin 16 → ℤ :=
  ![![3, 3, 0, 0, 3, 3, 0, 0, 3, 3, 0, 0, 3, 3, 0, 0],
    ![3, 3, 0, 0, 3, 3, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1],
    ![0, 0, 1, 1, 0, 0, 1, 1, 3, 3, 0, 0, 3, 3, 0, 0],
    ![0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1],
    ![2, -1, 2, -1, 2, -1, 2, -1, 2, -1, 2, -1, 2, -1, 2, -1],
    ![2, -1, 2, -1, -1, 0, -1, 0, 2, -1, 2, -1, -1, 0, -1, 0],
    ![-1, 0, -1, 0, 2, -1, 2, -1, -1, 0, -1, 0, 2, -1, 2, -1],
    ![-1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0]]

/-- Player 2's payoffs in the `8 × 16` reduced strategic form of Exercise 114.1. -/
def b114U₂ : Fin 8 → Fin 16 → ℤ :=
  ![![1, 1, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1],
    ![1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 2, 2, -1, -1, 2, 2],
    ![0, 0, 3, 3, 0, 0, 3, 3, 0, 0, -1, -1, 0, 0, -1, -1],
    ![0, 0, 3, 3, 0, 0, 3, 3, -1, -1, 2, 2, -1, -1, 2, 2],
    ![1, 0, 1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, -1, 0, -1],
    ![1, 0, 1, 0, -1, 2, -1, 2, 1, 0, 1, 0, -1, 2, -1, 2],
    ![0, 3, 0, 3, 0, -1, 0, -1, 0, 3, 0, 3, 0, -1, 0, -1],
    ![0, 3, 0, 3, -1, 2, -1, 2, 0, 3, 0, 3, -1, 2, -1, 2]]

/-- The reduced strategic form of Exercise 114.1: the payoffs of the outcome of every pair of
reduced strategies are the entries of `b114U₁`, `b114U₂`. -/
theorem exercise_114_1_table (b₁ x₀ x₁ c₀ c₁ y₀ y₁ : Bool) :
    b114Pay 0 (b114Outcome b₁ x₀ x₁ c₀ c₁ y₀ y₁) = b114U₁ (b114Row b₁ x₀ x₁) (b114Col c₀ c₁ y₀ y₁) ∧
    b114Pay 1 (b114Outcome b₁ x₀ x₁ c₀ c₁ y₀ y₁) =
      b114U₂ (b114Row b₁ x₀ x₁) (b114Col c₀ c₁ y₀ y₁) := by
  revert b₁ x₀ x₁ c₀ c₁ y₀ y₁
  decide

set_option maxRecDepth 20000 in
/-- **Exercise 114.1** (O&R, p. 114), first part. When player 1 may burn a dollar, then player 2
(having observed her choice) may burn a dollar, and then they play BoS, O&R's iterated
elimination of weakly dominated actions in the `8 × 16` reduced strategic form can proceed in
five stages (each removing actions weakly dominated by remaining pure strategies) to
`{(0, S, S)} × {(0, 1, S, S)}` (player 1 does not burn and plays `S`; player 2 does not burn
after `0` and plays `S`), which survives. Every profile remaining has the outcome "nobody burns,
then `(S, S)`", with payoffs `(1, 3)`. (Every order ends with this outcome:
`exercise_114_1_1_every_order_outcome` in `IteratedDominanceOrders`.) -/
theorem exercise_114_1_1 :
    SurvivesIEWDAFamily (iwdGame b114U₁ b114U₂) (iwdFam ({3}, {7})) ∧
    (∀ b₁ x₀ x₁ c₀ c₁ y₀ y₁, b114Row b₁ x₀ x₁ = 3 → b114Col c₀ c₁ y₀ y₁ = 7 →
      b114Outcome b₁ x₀ x₁ c₀ c₁ y₀ y₁ = (false, false, (false, false))) ∧
    b114Pay 0 (false, false, (false, false)) = 1 ∧ b114Pay 1 (false, false, (false, false)) = 3
    := by
  refine ⟨iwd_survives_of_path _ _ [(Finset.univ, Finset.univ),
      ({0, 1, 2, 3, 4, 5, 6}, {0, 1, 2, 3, 5, 7, 10, 11, 15}),
      ({1, 3, 5}, {0, 1, 2, 3, 5, 7, 10, 11, 15}), ({1, 3, 5}, {7, 15}), ({3}, {7, 15})] _ rfl
      (by decide) (fun _ _ => 1) (fun _ _ => 1) (by decide) (by decide), ?_, by decide, by decide⟩
  intro b₁ x₀ x₁ c₀ c₁ y₀ y₁
  revert b₁ x₀ x₁ c₀ c₁ y₀ y₁
  decide

/-- **Exercise 114.1** (O&R, p. 114), second part: the comparison. In Example 111.1 the
surviving outcome `(0, (B, B))` gives player 1 her highest payoff (`3`) among all outcomes; in
the game in which both players may burn, the surviving outcome (nobody burns, `(S, S)`) gives
player 2 his highest payoff (`3`) among all outcomes: the advantage passes to the player who
moves last before BoS. -/
theorem exercise_114_1_2 :
    (∀ a b, burnU₁ a b ≤ burnU₁ 0 0) ∧ burnU₁ 0 0 = 3 ∧
    (∀ a b, b114U₂ a b ≤ b114U₂ 3 7) ∧ b114U₂ 3 7 = 3 ∧
    (∀ o, b114Pay 1 o ≤ b114Pay 1 (false, false, (false, false))) ∧
    b114Pay 0 (false, false, (false, false)) < b114Pay 0 (false, false, (true, true)) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide⟩
  rintro ⟨b₁, b₂, z₁, z₂⟩
  revert b₁ b₂ z₁ z₂
  decide

end OR.PerfectInformation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercise 114.1: a kernel-checked certificate for every order of elimination

Osborne and Rubinstein, *A Course in Game Theory*, §6.6, Exercise 114.1 (p. 114), the `8 × 16`
reduced strategic form `b114U₁`, `b114U₂` of `IteratedDominance`. This module holds the data
and a Boolean checker, evaluated by the kernel (`decide +kernel`, no `native_decide`), for the
proof in `IteratedDominanceOrders` that every order of O&R's iterated elimination of weakly
dominated actions (domination by mixed strategies, any set of actions at each stage) ends at
one of six families, all with the outcome "nobody burns, then `(S, S)`".

A state is a mask `s < 2 ^ 24`: bit `i < 8` is row `i`, bit `8 + j` is column `j`. The data:
* `b114kP1`, `b114kP2`: the payoff tables plus one (`3` bits per entry);
* `b114kW1`, `b114kW2`: for each action one weight vector on the other player's actions (`6`
  bits per entry), a belief with full support under which the action is a best reply in every
  listed state in which it is not weakly dominated;
* `b114kTab`: the 3648 states reached by some order, in a hash table (`b114kSlot`).

`b114kCheckState s`: every submask of the actions that fail their certificate (`b114kDMask`)
can be removed and the result is listed (`b114kAllSub`, `b114kMem`); if no action fails, `s` is
one of the six final states (`b114kGood`), otherwise some action is weakly dominated by a
remaining pure action (`b114kAnyPureDom`). The chunk theorems check every slot.
-/

namespace OR.PerfectInformation

/-- The mask `∑_{q < n, f q} 2 ^ q` of a Boolean predicate on `q < n`. -/
def b114kMaskOf (f : ℕ → Bool) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun q acc => acc ||| (if f q then 2 ^ q else 0)) n

/-- Player 1's payoffs plus one, row-major, `3` bits per entry. -/
def b114kP1Data : ℕ :=
  [0x2082082082080c32,
   0x080c32082080c32080c30c30c30c30c3489489489489264264489489489489264264264264264264]
    |>.foldl (fun acc c => acc * 2 ^ 320 + c) 0

/-- Player 2's payoffs plus one, row-major, `3` bits per entry. -/
def b114kP2Data : ℕ :=
  [0x6188616188610418,
   0x6104186161828a61828a04128a04128a6c06c09099090090099099096c06c0252252009009252252]
    |>.foldl (fun acc c => acc * 2 ^ 320 + c) 0

/-- Player 1's certificate weights, `16` per row, `6` bits per entry. -/
def b114kW1Data : ℕ :=
  [0x4104104104104104104104105d0410c,
   0x104105a0411810c10c10410550411810c10520410420420460410420420470412410412440412410,
   0x41244041041082041082241041244041241041244041041082041082041082041082041041041041]
    |>.foldl (fun acc c => acc * 2 ^ 320 + c) 0

/-- Player 2's certificate weights, `8` per column, `6` bits per entry. -/
def b114kW2Data : ℕ :=
  [0x410c10410c104104104104104104104,
   0x10410410410410410810410410c10410c30410c10410410410410410410410410410c10810410410,
   0x410410410410c10410c30410410410410810410810410410c30810410810410410c30410c30410c3]
    |>.foldl (fun acc c => acc * 2 ^ 320 + c) 0

/-- Player 1's payoff plus one at row `y`, column `c`. -/
def b114kP1 (y c : ℕ) : ℕ := (b114kP1Data >>> (3 * (16 * y + c))) % 8

/-- Player 2's payoff plus one at row `r`, column `z`. -/
def b114kP2 (r z : ℕ) : ℕ := (b114kP2Data >>> (3 * (16 * r + z))) % 8

/-- The weight of column `c` in the certificate of row `x`. -/
def b114kW1 (x c : ℕ) : ℕ := (b114kW1Data >>> (6 * (16 * x + c))) % 64

/-- The weight of row `r` in the certificate of column `y`. -/
def b114kW2 (y r : ℕ) : ℕ := (b114kW2Data >>> (6 * (8 * y + r))) % 64

/-- Row `y`'s payoff (plus one) against the belief of row `x`'s certificate in state `s`. -/
def b114kWSum1 (s x y : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun c acc => acc + (if s.testBit (8 + c) then b114kW1 x c * b114kP1 y c else 0)) 16

/-- Column `z`'s payoff (plus one) against the belief of column `y`'s certificate in state `s`. -/
def b114kWSum2 (s y z : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun r acc => acc + (if s.testBit r then b114kW2 y r * b114kP2 r z else 0)) 8

/-- Row `x` is a best reply among the rows of `s` to its certificate. -/
def b114kFree1 (s x : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun y acc => acc && (!s.testBit y || Nat.ble (b114kWSum1 s x y) (b114kWSum1 s x x))) 8

/-- Column `y` is a best reply among the columns of `s` to its certificate. -/
def b114kFree2 (s y : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun z acc => acc &&
      (!s.testBit (8 + z) || Nat.ble (b114kWSum2 s y z) (b114kWSum2 s y y))) 16

/-- The actions of `s` that fail their certificate. -/
def b114kDMask (s : ℕ) : ℕ :=
  b114kMaskOf (fun q => s.testBit q &&
    !(if q < 8 then b114kFree1 s q else b114kFree2 s (q - 8))) 24

/-- The certified list of states as a hash table: `16384` slots of `25` bits (a state mask
plus one, `0` for an empty slot), `14` slots per number, `34` numbers per block. -/
def b114kTab : List (List ℕ) :=
  [
   [0x4654178000001999efe8ccf7f575fa02a82f411d7e808a0bd01505e80282f40000000000000,
    0x1111c5e00000052d1982168cc00000008ca73b0000000000000000000000000,
    0x445486000000000000000000000000000000010140580000000000000000000000000000000,
    0x8cbf3c4405e60202f300000000000000000002fed5013f6a800000000000000000000000000000000,
    0x1918da0000000000000000000000000000000000000000000000000000000054531822298c000000088896b,
    0x11159d6000000000000000000000000000000000000000000000000008c8c6d,
    0x15752608ba930000000000000101425e00000000000023272fc0000000000000000000000000000000000000,
    0x1dd6000ceb00057580023ac0000000000000000000000000000000000000000000000222a83c11541e000000,
    0x0,
    0x42461f80000015d58608eac3000000020221240110920000000000000000000000000000000,
    0x220202c1010160000000000000000000000000000000,
    0x332bff1195ff80000000000000000000000000000000,
    0x666f7da337bed105716082b8b,
    0x4656160000000000000000000,
    0x2aa2a411515202a8a900545480000001991afe8c8d7f,
    0x8c89af0000002129cac00000000000051529820a94c000000000000000000029e9d010f4e80000000,
    0x808d2b00000000000000000000000000000000000000000000000000,
    0x1111518088a8c0000000000000000000000000465697af2dd01396e800000000000000000000000000000000,
    0x52d418216a0c00000008cac3b,
    0x8ca86b000000000000000000000000000000000000000000000000000000000000001014a58000000,
    0x151566088ab3000000022239ac000000adad4046d6a000000000000000000000000000000000000000000000,
    0x1015216000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x3bfbe019fdf00afef8047f7c000000000000000000004445c78222e3c000000000000,
    0x1575c608bae300000000000001014c5e000000000000000000000000084bf3b,
    0x50d508206a84000000000000000000000000011919520c8ca9,
    0xcc9cfb464e7d80000000000000000000000000000000000000000000,
    0x445525822a92c000000000000,
    0x0,
    0x15356a09dafc044d5a80a6ad401356a000000000000000000000000000000000000000000000000000000000,
    0xbdafc0,
    0x66667ea3333f49999fa0cccfd00000000000000000000000000000000000000000000000000,
    0x0,
    0x8c8eaf000000212b0ac00000000000051551820aa8c0000000000000,
    0x1191b76000000],
   [0x11913d685ad30000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x405516333f3fd19f9fe00000000000000000000000000000000000000000000000000a5ad30,
    0xbfbf404fdfa000000000000008cad6b0000002aaadc11556e00000000000000000000000000000000,
    0x0,
    0x0,
    0x11156d8000000000000000000000000000000000000000000000000000000000000002b6b9c11b5ce0000000,
    0x101565e000000,
    0x888bcb0445e58000000000000000000,
    0x15454208a2a10151508028a8411111dea80b504405a80a02d401016a00000004040078000000000000000000,
    0x424b1f8000000000000000000,
    0x1ff6000dfb0005fd8002aeae413f600088ac6f45d5c80aeae40175720000000,
    0x88842b,
    0x220a8301054180000000000000000000000000000000,
    0x0,
    0x1455e6082af30000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1195f00000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xccde7f466f3fa20ac3c10561e00000000000000000011140160000000000003b2be01995f00acaf80,
    0x15957608cabb040401680200b5191dd6000000000000232d8ec0000000000000000000000000000000000000,
    0x153422089a110000000000000109065e00000040579600000000000000000000000000000000000000000000,
    0x11b6e80000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xafaeb047d75800000000000000000000000000000000000000adb740,
    0x0,
    0x1511420888a1014450802228400000000000000000000000000000000000000,
    0x11417202a0b900505c8000000000000000000000000000000000000000000000000002fab5013d5a80000000,
    0xaa0b90,
    0x1111bde0000000000000000000000000000000,
    0x8ca32b00000000000015542608aa13000000000000000000000000000000000000000000000000000,
    0x22224ac0000000000004405c60202e300000000000000000000000000000000000000,
    0x119185a0c8c2d0000000000000000000ccedfb4676fd8000000000000000000,
    0x2b690c11159568da4300000000000000000000000000,
    0x4454e7822a73c00000000000000000033271fd4740208c9c7f44509620e8040000000000000,
    0xccbfff465fff80000000000000000005757e023abf000000000000000000000000000000000000000,
    0x0,
    0x15d57e08eabf00000002022024011012000000],
   [0x10872000000000000000000000000000000044511780000000000000000000000000000000000000000000,
    0x84873b4415a5820ad2c000000000000000000000000109105e0000000000000000001195f78808439,
    0x8cabec000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1514a084a0300000000000001191a7e00000000000000000000000000000000000000000000000000000000,
    0x55452829280c11514a02a8a50,
    0x8c896f00000000000000000000000000000000000000000000000000,
    0x14f466087a3300000000000000000000aca5404652a00000000000000000000,
    0x101141e888a4c04452600000000000000000004656778000000000000000000,
    0xc8cc7944663c92331e41198f20000000000000000000000000000000,
    0x8ca82b6667bdaaa98c1199ef68aa6300000000000000000000000000,
    0x15155e088aaf000000022238ac0000000000005051082028840000000000000,
    0x888b4f0445a7800000000000000000000000000000000000000000000000000000000000000000000,
    0x1114c580000000000000000000000000000000000000000000000000000000000000000000015b52608da930,
    0x23231a41918d200000000000000000000000000000000000000000000000000000000,
    0x0,
    0x88aa0b045505800000000000000000000000020284ac000000000000464e5d8000000000000000000,
    0x0,
    0x143446081a230000000000000000000000000000000000000000000000000004453978000000000000000000,
    0xfdaf806ed7c02f6be01535620848c3b4ed7c0226ac4053562009ab100000000000001091a5e000000,
    0x0,
    0x1494a6084a53000000000000000000000000000000000000000000000000000,
    0x0,
    0x6646bda3235ec000000beb7404f5ba000000000000008c8e6f0000000000000000000000000,
    0x100119a0008cd00000000000014f506087a8300000000000000000000000000,
    0x119135600000000000000000000000000000000000000000000000000000000,
    0x2beb5011f5a800000000000000000001094a7e0000000000000000000000000000000,
    0x8cad2b00000000000015556608aab30,
    0x1097a8000000000000000000000000000000000000000000001515fe088aff00000000000000000000000000,
    0x56d718236b8c000000000000000000000000000000000000000000000000000000000a4bd40,
    0x28ea84111565883aa1000000000000000000000000000000000000000000000000000,
    0x1111716088b8b000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x199dafe8ced7f000000000000000000000000000000000000015016208888af44058820298ac501620080b10,
    0x111585e2bab5005d5a8000000000000000000000000000000000000000000000000000000000000000000000],
   [0x1434e6081a73000000000000000000000000005fd7e02aead413f5f808bab50,
    0x0,
    0x111021e000000,
    0x149546084aa300000000000001192e7e000000,
    0x0,
    0x2b2bd01195e8000000066667ca3333e49999f20cccf90000000000000000000000000,
    0x110559e082acf00000000000014f5a6087ad30,
    0x111119a0888cd0000000000000000000acab704655b80000001191d560000000000000000000000000000000,
    0xbda5404ed2a0000000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x333f3ed19f9f6afae7047d7380000000000000000000,
    0x0,
    0x46421780000000000000000000000000000000000000000000,
    0x1199dfe0000000000002a82d411416a02a0b500505a800000000000000000000000000000000000000000000,
    0x80ab2b000000000000000000000000000000000000000000000000000000000000000000000ccceff,
    0x888daf,
    0x1010016000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x286b0c11111d681ac300000002202d30101698000000,
    0x84963b,
    0x464e1f80000000000000000000000000000000000000000000000000000000000000088ac6b,
    0x4454c7822a63c0000000000000000000000001495e6084af30,
    0x232fefc000000eeaf806757c02babe011d5f00000000,
    0x11d5760000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xaeabb0,
    0xccaf7c42579fa32bdf0000000000000000000000000000000000000000000000000015742208ba110,
    0xccde7b466f3da20ac2c1056160000000000002bedd011f6e80000000,
    0x119575880802900401480000000000000000000000000000000000000000000,
    0x55450822a28405514200a8a1066467fa120cad1919fe0000000000000000000000000000000,
    0x0,
    0x4644978000000000000000000,
    0x8cacaf0000000000000000000b5bd404adea000000000000000000000000000000000000000000000,
    0x56509823284c00000000000000000000000000000000888a0c0445060000000000000000000,
    0x0,
    0x0],
   [0x57d21823e90c0000000a8aab04455580000001111bd6000000,
    0x888b0f0445878000000000000000000000000000000101045e000000,
    0x42421e81210f40000000000000000000000000000000000000,
    0x23230a41918520000000000000000000000000000000,
    0x19938f68c9c7b00000000000000000000000000000000000000000000000000000000000000151462088a310,
    0x88a9cb0454e580000000000000000000000000000000000000000000,
    0xccbffb465ffd80000000000000000000000000000000000000000000,
    0x425a1f80000000000000000000000000000000000000000000,
    0x17b5e80a9aad04ed7a0226ab405355a009aad0,
    0x1998fa0000000000000000000000000000000000000000000000000088a22b00000000000014d406086a030,
    0x66663ea1220ad1998fa4ccc7d,
    0x1191c5e00000054d1982268cc00000000000000000002ba95011d4a800000000000000000000000000000000,
    0x109405800000000000023234ec0000000000000000000000000000000000000,
    0x80088d0004468000000000000000000,
    0x1194a78000000000000000000000000000000056531823298c00000008c896b0000000000000000000000000,
    0x11959d600000055557822aabc0000000000000000000000000145442082a210000000000000199f8fe8cfc7f,
    0x109425e000000000000000000000000000000000000000000010114160000000000000000000000000000000,
    0x4043978000000000000000000000000000000000000000000057d49823ea4c1515f6088afb0,
    0x1014418000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x88aaec46531f8000000000000000000,
    0x545408222a041111696088b4b00000000000000000000000000000000000000000000000000,
    0x15015a0880ad01405680202b4000000000000000000000000000000000000000000000000000000000000000,
    0x88886f,
    0x1bf5f00bfaf8055d58827ebe011157de8bab1015d58802eac40000000000000405187800000147446083a230,
    0xffaf80,
    0x53529821a94c000000000000000000000000000000000000000000000000000000000000000,
    0x848d2b00000000000000000000000000000000000000000000000000000000000000000000088a72b,
    0x0,
    0x54d418226a0c00000000000000000000000000000000000000,
    0x1094a580000000000000000000000000000000,
    0x666effa3377fd10551e082a8f,
    0x88888d0444468000000000000000000565598232acc00000008c8e6b,
    0x5557f822abfc10011920008c90000000000000000000000000,
    0x15f5c608fae300000000000001094c5e000000000000000000000000000000000000029af5010d7a80000000],
   [0x404617800000000000000000000000021294ec000000000000,
    0x0,
    0x1097a780000000000000000000000000000000000000000000000000088afec,
    0x15416208a0b101505880282c4141486080a430,
    0x22235bc00000000000000000000000000000000000000000000000000000000000000,
    0x101501e00000051d39820e9cc000000000000000000000000000000000000000000000000000000000000000,
    0x1097c7e880b0c040586000000000000000000000000000000000000000000000000000000000000000000000,
    0x199daf68ced7b00000000000000000000000000000000000001111156000000,
    0x222b0ac00000000000053551821aa8c00000000000000000000000000000000000000,
    0x0,
    0x15d5e808eaf4044408580000000000000000000000000000000000000000000000000222a53c11529e000000,
    0x8c973b00000000000000000000000000000000000001997efea9ad30465fbfa26b4c0000000000000,
    0x2baadc11d56e000000000000000000000000000000000000000000001095458000000,
    0x13f4a80000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1195e780000000000000000000000000bfa540,
    0x220ab2c105596000000,
    0x11111920888c90000002d2d50109565e94b5404655b60000000000000000000,
    0x5495e8224af405257a0092bd0000000000000000000000000000000000000000000008c8cbf,
    0x11911de000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x505498202a4c000000000000000000000000000000000000000000000000000000000000000,
    0x8cac6f00000000000000000000000000000000000000000000000000,
    0x8c842b0000000000000000000000000,
    0x3333bed199df600000051d61820eb0c00000000000000000000000000000000000000,
    0x11154e00000004446d5800000000000000000000000000000000000000000000000000000000000000000000,
    0xa8aa70,
    0x14d5e60888acf4357980222b3c000000000000,
    0x0,
    0x1394e80000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x111065e00000042579600000000000008c9c3b00000000000000000000000000000002f29d0109005a04802d,
    0x4454c5822a62c000000000000,
    0x465fdd8000000000000000000,
    0xa9aa9044d5480a6aa4013552000000000000000000000000000000000000000000000000000000000,
    0x76800033400015a00008d0000,
    0x84af3b00000000000000000000000000000000000000000000000000],
   [0x0,
    0x5bdea025ef501191bde0000000000000000001196a7e0000000000000000000000000000000,
    0x109a8ea1300000000000000000000000000505718202b8c000000000000000000033233ed1919f6000000,
    0x15d426080084d,
    0x8c892b,
    0x11959560000000000002aaaac11555600000000000000000000000000000000,
    0x2a2bdc1115ee000000046509600000000000000000000000000000000000000000000,
    0x0,
    0x0,
    0x80822b0000000000000000000000000000000000000000000000000055518822a8c4000000088aaac,
    0x46511780000000000000000000000000000000000000888b0b0445858000000000000000000,
    0x111105ea80a904405480a02a4010152084843902421c8000000000000000000,
    0x44518600000000000000000000000000000000000000ccecff46767f8000000000000000000,
    0xbfaf4055d56827ebd011755a088abaf15d56802eab40000000000000,
    0x54501822280c0000000000000,
    0x2d2fd01297e8000000000000000000000000000000000000000000000000000000000,
    0x15746608ba3300000000000000000000000000000000000000000000084b43b0000000000000000000000000,
    0x0,
    0x14b6a808ccc7942daa013331e41998f200000000000000000000000000000000000000000000000000000000,
    0xaea63042431fa20a93c10549e8ea63000000000000000000000000000000000000000000000cccc79,
    0x15955e08caaf000000023238ac00000000000000000000000000000000000000000000000000000000000000,
    0x88884d0444268000000000000000000,
    0x5557d822abec1001112000889,
    0x667e3da33f1ec00000000000000000000000000000000000004653160000000000000000000,
    0x0,
    0x15550208aa8104457d621284ac00000000000000000000000000000000000000000000000000000000000000,
    0x5415a00a0ad0000000000000000000080872b00000000000000000000000000000000000000000000000000,
    0x4653978000001999cfe8cce7f00000000000015415a08a0ad0,
    0x1111a5e00000052d11821688c00000008ca63b,
    0x44540600000000000000000000000000000000000000000000,
    0x1514a6088a53000000022221ad5b4e808da7404405660202b300000000000000000000000000000000000000,
    0x1014616000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x11157d60000000000000000000000000000000,
    0x88a90f04548780000015750608ba830000000000000101405e0000000000000000000000000000000],
   [0x1bc00008cbf3f4405e78202f3d7c00009e000000000000000000000000000000000000000000000000000000,
    0xfe0000,
    0x15d56608eab300000000000000000000000000,
    0x1595fe08caff000000000000000000000000000000000000000000000000000,
    0x199bbf68cddfb441545820aa2c00000000000000000000000000000000000000000000000000000000000000,
    0x1195658000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x66463fa3231fc00000000000000000000000011111120888890000000000000000000000000,
    0x2a4ae41125720292b900495c80000000000000000000,
    0x8c88af6657ffa1298ad195ffe00000051521820a90c0000000000000,
    0x808c2b0000000000000000000000000,
    0x14b4e6085a730000000000000000000000000000000000000000000000000004656178000000000000000000,
    0x405216000000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x151546088aa3000000022235ac0000000000000000000000000000000000000,
    0x111151e088a8f000000000000101501600000000000000000000000000000000000000000000000000000000,
    0x212f8ec00000000000000000000000000000000000000000000000000000000000000,
    0x1575a608bad300000000000001014a5e000000,
    0x50d488206a440000000000000,
    0x111529608a94b00000000000000000000000000000000000000000000a5bf4042dfa00000000000000000000,
    0x1997ef68cbf7b000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x2dad5015354a096b54044d5280a6a9401354a00000000000000000000000000000000,
    0x15657a08b2bd01595e802caf4000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x145526082a930000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x46465d800000000000000000000000000000000000008c8daf000000212acac000000000000,
    0x100101a00080d00000000000000000000000000000000000000000000000000,
    0x296b0c11911d685ac3000000000000000000000000000000000000000000000000000,
    0x40549600000000000000000000000000000000000000000000,
    0x8cac6b0000002aaa9c11554e0000000,
    0x1515e6088af300000000000000000000000000,
    0x0,
    0x40551780000011154d800000000000000000000000000000000000000000000000000000000,
    0x111596000000000000000000000000000000000000000000000000000000000000002fa9d013d4e80000000],
   [0x888acb,
    0x1092a7e00000000000000000000000000000000000000000000000000a80a504405280a029401014a0000000,
    0x5755200baa9002401480000015317a0898bd014c5e80262f400000000000000000000000000000000000000,
    0x2220cac00000000000077800033c00015e0000abaa9047800022eaa411156de848029,
    0xa4ad404256a000000000000000000000000000000000000000000000,
    0x0,
    0xccfffc467ffe000000000000000000000000000000000000000000000000000000000000000000000,
    0x1455c6082ae3000000000000000000000000000000000000000000000000000,
    0x0,
    0xccdd7f466ebfa20a83c10541e0000000000000000000000000000000,
    0x111101a08880d0000000000000000000acaab04655580000001191bd6000000000000232d4ec000000000000,
    0x1555ee0a9a0104557b8200212400109289a010000000000000109045e0000004057160000000000000000000,
    0x44421e82210f400000000000000000000000000000000000000000000000000000000000000,
    0x1190e7e00000000000000000000000000000000000000000000000000000000,
    0x0,
    0x4057978000001115ed80000000000000000000000000000000,
    0x2a82a411415202a0a9005054800000000000000000000000000000000000000000000,
    0x0,
    0x11119de000000,
    0x8ca22b00000000000015540608aa0300000000000000000000000000,
    0x119d9f6b6bf404b5fa0000000000000000000000000022220ac0000000000004405460202a30000000000000,
    0xccecfb,
    0x1114058000000000000000000000000000000000000000000000000000000000000002b68cc11157568da330,
    0x10f6a800000000000000000000000000000000445467822a33c0000000000000000000000000000000000000,
    0x1997dfe8cbeff4405c78202e3c0000000000000000000000000000000a7b540,
    0x0,
    0x15d55e08eaaf0,
    0x2b2bec1195f6088a12f40421680210b4000000000000,
    0x84863b441525820a92c0000000000000000000000001090e5e000000,
    0x11109200000000000000000000000008caaec00000000000000000000000000000000000000000000000000,
    0x1256a00000000000000000000000000000000000000000000119187e0000000000000000000000000888849,
    0x2a4ad411256a0292b50,
    0x8c886f00000000000000000008cafbf,
    0x11957de000000000000000000000000000000000000000000014f446087a2300000000000000000000000000],
   [0x101121e0000000000000000000000000000000,
    0x2be9d011f4e800000000000000000001093e7e0000000000000000000000000000000,
    0x141422080a110000000000000000000000000000000000000000000008ca72b66673daaa94c1199cf68aa530,
    0x1096e800000000000000000000000000000000000000000000000000000000000000022234ac000000000000,
    0x56d418236a0c0000000888a4f04452780000000000000000000000000000000000000a4b740,
    0x2000000e000006000002800001114a5800000000000000000000000000000000000000000000000000000000,
    0x0,
    0x2d6b5012b5a80000000,
    0x5757f823abfc000000088a90b0454858000000000000c08cfd405015a0233f48119fa008cfd,
    0x1114c5e0000000000000000001197e76880bcb0405e580000000000000000000000000000000000000000000,
    0x424617800000143426081a13000000000000000000000000000000000000000000000000000,
    0xecff80667fc02b3fe0119ff0000000054d508226a84053542009aa10,
    0xab2b904595c80acae401657208cafec0000000000000000000000000,
    0x149486084a4300000000000000000000000000,
    0x0,
    0x66463da3231ec00000000000000000000000000000008c8d6f,
    0x14f4e6087a730,
    0x1191156000000000000332bfed195ff6000000,
    0x55551822aa8c00000000000000000000000000000000000000000000000000109487e000000,
    0x8cac2b,
    0x1515de088aef0,
    0x56d698236b4c00000000000000000000000000000000000000,
    0x28ea44111545883a9100000000000000000000000000,
    0x1111516088a8b00000029efd010f7e800000000000000000000000000000000,
    0x110142080a52b140508020284000000000000000000000000000000000000000000000000000000000000000,
    0x199d8fe8cec7f00000000000000000000000000000000000000000000a80a10,
    0x55d52822ea94111565e2baa5005d5280000000000000a98b9044c5c80a62e40131720000000,
    0x1434c6081a6300000000000000000000000000,
    0x444007800000000000000000000000000000000000000000000000000000000000000000000,
    0x464b1f800000000000000000000000000000000000000000000000000000000000000000000,
    0x149526084a930,
    0x0,
    0x53d61821eb0c000000000000000000000000000000000000000000000000000000000000000,
    0x1f98000dcc0005e6000273000110539e0829cf],
   [0xacaa704655380000001191b56000000,
    0xaaaf3045579820020240010120000000000000000000000000000000,
    0x141562080ab100000000000000000000000000,
    0x0,
    0x111005a08802d0000000000000000000000000,
    0x4641978000001115e58000000,
    0x33337fd199bfeb5b7404adba02a829411414a02a0a500505280000000000000000000,
    0x15717a08b8bd0444657a02a8ac5717a00b8bd000000000000000000000000000000000000000000000000000,
    0x0,
    0x880a4c04052629ab5010d5a8000000000000000000000000000000000000000000000000000000000,
    0x21254ec0000000000000000000000000000000000000000000000000143566081ab30,
    0x222adac00000000000000000000000000000000000000000000000000000000000000,
    0x525718212b8c000000000000000000000000000000000000000000000000000000000000000,
    0x13bff000000000000000000000000000000000000000000000000000088a88f42569e022a23c000000000000,
    0x1fbff00ddff80465f5fa202d3c10169ebdff80,
    0x2baaac11d556000000000000000000000000000000000000000000000000000000000,
    0x1195ee000000055d00822e804000000000000000000000000000000000000000000000000000000000000000,
    0x42571f80000000000000000000000000000000000000acaf70,
    0xccdd7b466ebda20a82c105416000000,
    0x222202411101200000000000000000000000008caaac0000000000000000000000000,
    0x549588224ac40525620092b10000000000000000000000000000000021208ac000000000000,
    0x119105e0000006657bfa32bdfc00000088843904421c80000000000000000000000000000000000000000000,
    0x2321cec0000000000000000000000000000000000000,
    0x8cabaf00000000000000000000000000000000000000000000000000,
    0x56501823280c000000080af2b0000000000000000000000000,
    0x0,
    0x1694a8094a540444675800000000000000000000000000000000000000000000000000000000000000000000,
    0x4040978000000000000000000000000000000000000000000057d19823e8cc0000000000000,
    0x888a0f0445078000000000000000000,
    0x0,
    0x545108222884000000000000000000000000000000000000000000000000000000000000000,
    0x20232f401197a00000000000000000000000000000000000000000000000000000000,
    0x2babec11d5f6088a8cb0454658000000000000000000,
    0x10111da0088ed0000000000001997df68cbefb4405c58202e2c000000000000],
   [0x0,
    0x10852cdc00056e000237000000000000000000000000000000000000000000000000000000000000000000,
    0x84872b000000000000000000000000076e0002acad41195f588b2b504450958acad401656a0808429,
    0x0,
    0x1191a5e00000054d11822688c00000000000000000000000000000000000000,
    0x23230ec000000000000,
    0x4657dd800000000000000000000000000000000000000000000000000000000000000000000,
    0x56529823294c00000008c886b,
    0xecf0006678002b3c0011957d68cf0000000000000000000000000000000000000000145422082a110,
    0x15f50608fa830545758222bac109405e0000000000000000000000000000000535ba021add01011216000000,
    0x40431780000000000008808cd424f9d8202334000000000000,
    0x1194a7e000000000000000000101421800000000000000000000000000000000000000000000000000000000,
    0x1096e780000000000000000000000000b7ad404bd6a00000000000000000000,
    0x1111496088a4b0000000000000000000000000,
    0xacbd40465ea000000000000000000000000000000000000000000000,
    0x101441e298b5004c5a820e84c000000000000000000000000000000000000000000000000000000000000000,
    0x18119f2808cf920467c80233e55dff00abaa10477fc02a62d411155de8baa1015d50802ea841474260898b50,
    0x1ddff00ceff80,
    0x22298ac00000000000053521821a90c00000000000000000000000000000000000000,
    0x848c2b00000000000000000000000000000000000000000000000000,
    0x667fbe233fdf0000000000000,
    0x54d3982269cc0000000000000,
    0x1397f808cdcff4414c7820a63c00000000000000000000000000000000000000000000000001094858000000,
    0x15954608caa3000000023235ac0000000000000000000000000000000000000000000000000199b9febcbfc0,
    0x0,
    0x55577822abbc0000000000000,
    0x84a43b00000000000015f5a608fad300000000000001094a5eb4af404a57a00000000000000000000,
    0x4045978000000000000000000,
    0x222bbb000000000000000000000000000000000000000000000000000000000000000,
    0x5414200a0a105051982028cc000000000000000000029695010b4a800000000000000000000000000000000,
    0x15414208a0a10,
    0x55c5c822231bd1717202b8b9005c5c80000000000000000000,
    0x51d31820e98c00000000000000000000000000000000000000,
    0x1097a7e880a0c04050600000000000000000000000000000001115fde000000],
   [0x199d8f68cec7b0000000000000000000000000,
    0x222acac00000000000053549821aa4c0000000000000,
    0x88a84f045427800000000000000000000000000000000000000000000000000000000000000000000,
    0x1135860880b0f040587800000000000000000044400580000000000000000000000000000000000000000000,
    0x42549600000000000008c963b7f600037b00017d80009ec000000000332f9fd5358608cbe7f,
    0x2baa9c11d54e00000000000000000000000000000000,
    0x1595e608caf3000000000000000000000000000000000000000000000000000,
    0x8829cb0414e5800000000000000000051558820aac400000000000000000000000000000000000000,
    0x11954d8000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x109545e000000,
    0x549568224ab405255a0092ad00000000000000000000000000,
    0x2dedd012f6e800000000000003f7c001195e7eddf0005ef800277c001015618000000,
    0x505418202a0c00000000000000000000000000000000000000,
    0x8cab6f00000022200a4110052000000,
    0x8c832b,
    0x33337ed199bf600000051d59820eacc0000000000000,
    0x44465580000000000000000000000000000000000000000000,
    0x10d5c600889cf000000000000000000000000000000000000000000000000000000002f6f5013b7a80000000,
    0x1193ffe0000000000000000000000000000000000000000000000000000000000000000000014d5c608889cf,
    0xffff806fffc02fffe013fff00cc9fff,
    0x0,
    0x111511608a88b00000030231f511045e84ae2c40463e90231f40118fa0000000000000000000000000000000,
    0x1101696080b4b000000000000000000000000000000000000000000000000000000002babdc11d5ee0000000,
    0x8088ad004456a32faed19087a0c843d,
    0x0,
    0x116562084af2f15958802cac41195ed800000056dfe0236ff000000000000000000000000000000000000000,
    0x84ae3b0000000000000000000ab2b10,
    0x0,
    0xa5af4042d7a0000000000000000000000000000000011919de000000000000000000119687e000000,
    0x15d40608ea0300000000000000000000000000505698202b4c0000000000000,
    0x23220ac0000000000006657bda32bdec0000000000000000000000000000000000000,
    0x12d4a80000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x11957560000000000000000000000000b6a540,
    0x88088d04044680000000000000000000000002a2b9c1115ce00000004650160000000000000000000],
   [0x0,
    0x15544208aa210000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x111416000000000000000000000000080812b00000000000000000000000000000000000000000000000000,
    0x8ca12f42421681210b40000000000000000000000000000000888a0b,
    0x1110e5e0000000000000000000000000000000,
    0x2a62c4113162088a20c14c5880262c400000000000000000000000000000000000000,
    0x15f80008fc000000000000000000000000000040465c80232e4000000000000000000000000000000088aaaf,
    0x1df8000cfc000,
    0x10111d20088e90000000000000000000000000,
    0x44518780000015744608ba23000000000000000000000000000000000000000000000000000,
    0x0,
    0x0,
    0xfcbf806e5fc02f2fe015d4a609cbf8042429fa20a53c10529e8ea5300000000000000000000000000,
    0x1dde000cef00057780023bc00000000000000000000023234ac0000000000000000000000000000000000000,
    0xaaaeb0455758000000000000000000000000000000000000000000000000000000000000000000000,
    0x1194a58000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x333bff119dff80000000000000000000000000000000,
    0x11011920808c900000000000018919fa88aeac425015a1233f48919fa048cfd0000000000000000000000000,
    0x5157a008abd00000002baf5011d7a80000000000000000000000000080862b0000000000000000000000000,
    0x1716a085a13000000023294ec0000000000000000000000000000000cccd7f465317aa2af41199afe88abd0,
    0xab8b5052d09822e2d4111185e2b8b50,
    0x222bebc00000000000000000000000000000000000000000000000000000000000000,
    0x151486088a4300000000000000000000000000465e9e0000000000000000000,
    0x101441600000000000000000000000000000000000000000000000000000000,
    0x11155d6000000,
    0x88a80f0454078000001574e608ba7300000000000000000000000000,
    0x2a6afc1197c7e89abf04405678202b3c00000000000050d1882068c40000000000000,
    0x17d7f809ebfc0,
    0x15d54608eaa30,
    0x1595de08caef00000000000000000000000000,
    0x33373ed6d5e808cdcfb4414c5820a62d2d5e800000000000000000000000000000000,
    0x119545800000000000000000000000000000000000000000000000000000000,
    0x125520000000000000000000000000000000000000000000000000000000000000000000000000000000000],
   [0x145466082a3300000000000000000000a7a54043d2a000000000000000000000000002a4aa41125520292a90,
    0x66577fa1294ad195dfe000000,
    0x119565ebcb5404e5aa0000000000000000000000000000000000000000000000000000000000000000808b2b,
    0x14b4c6085a63000000000000000000000000000000000000000000000000000,
    0x40519600000000000000000000000000000000000000000000,
    0x0,
    0x151526088a93000000022231ac000000000000,
    0x4457f5800000111131e08898f00000000000000000000000000000000000000000000000000,
    0x40521780000000000008c9fbf000000212f4ec0000000000000000000000000000000000000,
    0x143502081a8100000000000000000000000000000000000000000000000000000000000000015758608bac30,
    0x0,
    0x1091e7e00000057579823abcc111509608a84b0000000000000000000000000000000000000101187a008c3d,
    0x110da000000000000332f9ed197cf6880b0b04058580000000000000000000000000000000000000000000,
    0x80886d,
    0x2929d0119005a0c802d4253a000000000000000000000000000000000000000000000,
    0x15655a08b2ad015956802cab41195e58edbf8066dfc02b6fe011b7f00000000,
    0x7ff80037fc0017fe0009ff0000000000000000000000000000,
    0x84aa2b000000000000145506082a83000000000000000000000000000000000000000000000000000,
    0x8c8caf,
    0x0,
    0x14b566085ab30000000232bcec000000000000,
    0x119df00000000000000000000000000000000000000000000000000000000004054160000000000000000000,
    0x1d9df00bfbd404fdea0333be0159df008cab6b,
    0x88084d04042680000000000000000000000000000001515c6088ae30,
    0x0,
    0x40549780000000000000000000000000000000000000000000,
    0x222272c11139600000000000000000000000000000000000000000000000000000000,
    0x3327fed193ff600000000000000000000000000000000000000000000000000000000,
    0x109287e00000000000000000000000000000000000000000000000000000000,
    0x222a9bc00000000000000000000000015315a0898ad014c5680262b40000000000000,
    0x15f7f808fbfc000000022208ac000000c08c7940463c90231e40118f2000000,
    0x8c843906421c800000000000000000000000000000000000000000000000000000000000000000000,
    0x10111520088a9,
    0x10f5e80000000000000000000000000000000000000000000000000000000000000000000000000000000000],
   [0x84af2b0000000000001455a6082ad300000000000000000000a7af40,
    0x0,
    0x8cb43b000000000000000000000000000000033371fd797e809cbf40466e3fa20a43c10521e000000,
    0x1015a58ccffff467fff8000000000000000000000000000000000000000000000000000000011919d6000000,
    0xaaae704557380000000000000000000000000000000109025e000000,
    0x2b6d5011b6a800000000000000000000000000000000,
    0x1190c7e0000000000000000000000000000000,
    0x9197a000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x110111208088900000000000000000000000004057178000001115cd8848cbd,
    0x10911da0488ed5455c8272c00111572028ab900455c800000000000000000000000000000000000000000000,
    0xab8b104445f7a2e2c405716200b8b10000000000000101061e0000000000003f2c001b96000bcb000,
    0x0,
    0x222bdbd1942568484290242148000000000000000000,
    0x2221cac000000000000,
    0xada230445555a3688c000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x0,
    0xfebf806f5fc02fafe013d7f00ccbdff5ad3a02a6aec1197bfe89abb04405478202a3d2b4e80000000,
    0x44518580000000000000000000000000000000000000000000,
    0x111405e000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x424317800000000000000000000000000000000000000000000000000000001595d608caeb0,
    0x84853b4414a5820a52c000000000000,
    0x0,
    0xa92a504495280a4a9401254a000000000000000000000000000000000000000000000000000000000,
    0x7ef7c0232bafdbbdf00bdef804ef7c000000000000000000000000000000000000000000000,
    0x5555e822aaf405557a00aabd0,
    0x11955de000000000000000000000000000000000000000000014f426087a130,
    0xc48cf942467ca02203c8919f2048cf9,
    0x1999af6aaa4304666bda2a90c111579808abcc00000000000000000000000000000000000001093c7e000000,
    0x888c2b000000000000141402080a010000000000000000000000000000000000000000000008ca62b,
    0x0,
    0xada7304457d5a369cc000000088894f0444a78000000000000000000,
    0x55d5f822eafc0000000cc9f7f51d1882327dfd11485883a3100000000000000000000000000,
    0x0],
   [0x0,
    0x57577823abbc000000088a80b0454058000000000000000000,
    0x22294bd01105a00882d0000000000001197c76880acb0405658000000000000000000,
    0x54d488226a440000000000000424597800000143406081a0300000000000000000000000000,
    0x11b7e80890bd01485e80242f4000000000000000000000000000000000000000000000000000000000000000,
    0x2b6fd01565520a90bd04595480acaa401655208caeec,
    0x149466084a330,
    0x13d6a8000000000000023231bc00000000000000000000000000000000000000000000000000000000000000,
    0x53d31821e98c000000000000000000000000000000000000000000000000000000000beb540,
    0xccaefb46577d80000000000000000000000000000001195fde0000000000000000000000000000000,
    0x0,
    0x232acac00000000000055549822aa4c00000000000000000000000000000000000000,
    0x76d800336c0015b60008db0000000000000000000000000000,
    0x4404068202034000000000000,
    0x56d618236b0c0000000000000,
    0x28ea04111525883a810,
    0x111131608898b0000000000000000000000000,
    0x80a42b0000000000001193f760000000000000000000000000000000,
    0x1131520298a9004c548000000000000000000000000000000000000000000000000000000000000000000000,
    0x808c3900461ca9a9d010d4e80000000000000000000111545e0000000000000000000000000a98a90,
    0x2123cec0000000000000000003befe019f7f00afbf8047dfc00000001434a6081a530,
    0x20221a40110d200000000000000000000000000000000000000000000000000000000,
    0x525418212a0c0000000000000464a9f80000000000000000000000000000000000000000000,
    0x23200a419005200000042539e0000000000000000000,
    0x0,
    0x441467820a33c00000000000053d59821eacc00000000000000000002b2b501195a80000000,
    0x464655800000000000000000000000000000000000000000000000000000000000000000000,
    0xeeef806777c02bbbe011ddf00000000,
    0x55571822ab8c0000000000000,
    0x141542080aa10,
    0x6677be233bdf000000000000000000000000000000000000000000000000000000000000000,
    0x119045e88ae2c42463e91231f40918fa00000000000000000000000000000000000000000000000000000000,
    0x8808490404248000000000000c48c7d,
    0xccccff5e57e02a2ad41395f808488ad024456a3333fd1156a028ab500455a80000000000000000000],
   [0x15715a08b8ad04445d7a02a4ac5715a00b8ad00000000000000000000000000,
    0x0,
    0x50d518206a8c000000000000000000000000000000000000000000000000001115e5e000000,
    0x21250ec0000000000000000000000000000000000000,
    0x222a9ac0000000000000000000000000000000000000,
    0x525698212b4c00000000000000000000000000000000000000,
    0x11356e0880a4f040527800000000000000000000000000000000000000000000000000000000000000000000,
    0x2fafd013d7e8000000000000000000015356e08cbdbf,
    0x0,
    0x2b2b9c1195ce000000000000000000000000000000000000000000000000000000000,
    0x119b8f688290b0414858000000000000afb54047daa0000000000000000000042569f8000000000000000000,
    0xccdc7b,
    0x84812b0000000000000000000ccfffb467ffd80000000000000000000000000000000000000000000,
    0x44421682210b4000000000000549508224a840525420092a100000000000000000000000000,
    0x13d60008c872f4555c80aaae4015572000000066573fa32b9fc0000000000000000000000000000000000000,
    0xfeb0006f580023218ed7d6000aaab90,
    0x42465c81232e400000000000000000000000000000008caaaf0000000000000000000000000,
    0x80ae2b,
    0x10911d20488e9000000000000111571808ab8c0000000000000000000000000,
    0x15f44608fa2300000000000000000000a1af304445f5a06bcc00000000000000000000000001010616000000,
    0x11121e000000000000000000000000000000040401780000000000000000000000000000000000000000000,
    0x1193e7e00000000000000000000000000000000000000000000000000000000000000222bdac00000088890f,
    0x2aeaec1175760b7a7404bd3a00000000000000000000,
    0x54508822284400000000000000000000000000000000000000,
    0xacb740465ba000000000000000000000000000000000000000000000,
    0x1101516080a8b000000000000000000000000000000000000000000000000000000002babac11d5d60000000,
    0x1997bf68cbdfb,
    0x2f6b5013b5a8000000000000000000000000000000000000000000000000000000000,
    0x11140562b2a5005952822233f49119fa088cfd4485c80a42e401217200000000000000000000000000000000,
    0x1ffdf00dfef806647ffaffbe013fdf0084862b4647ff8000000000000c88cfd5595282a42e41195d588b2a50,
    0x0,
    0x119185e00000054d09822684c0000000000000,
    0x0,
    0x15948608ca430000000000000000000000000046575d800000000000000000000000000000000000008cafaf],
   [0x51500820a804000000000000000000000000000000000000000000000000000000000000000,
    0x404405800000000000000000000000000000011955d60000000000000000000000000000000,
    0x849e3b00000000000015f4e608fa730000000000000000000000000000000000000015b5f808dafc0,
    0x15b57e08dabf0000000000000000000000000000000000000000000000000004042978000000000000000000,
    0x119487e00000000000000000010140180000000000000000000000000000000,
    0x0,
    0x111129608894b,
    0x1993ef68c9f7b,
    0x15314a08ba91051d018226294101421e298a5004c52820e80c00000000000000000000000000000000000000,
    0x5617a00b0bd00000000000001096e7e000000000000000000000000000000055d488222a7bd0119da008ced,
    0x57dfa02ac2f411f7e808b0bd0,
    0x445295a0220a401105200000053519821a8cc0000000000000,
    0x848b2b0000000000000000000000000,
    0x1534c6089a630000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x425196000000000000000000000000000000000000000000000000000000000000000000000,
    0x441447820a23c0000000000000000000000000000000000000,
    0x15952608ca93000000023231ac0000000000000000000000000000000000000,
    0x1df6000cfb00057d80023ec000000000000000667fbfa33fdfc000000000000,
    0x1195fd6000000,
    0x101145e000000000000000000000000000000000000000000015f58608fac30000000000000109485e000000,
    0x0,
    0x1010120000000000000000000000000000000000000000000109187a048c3d0000000000000000000000000,
    0x51562008ab10000000000000000000000000050511820288c00000000000000000000000000000000880809,
    0x17152000000000000000000000000000000007e57c0372be01795f0084886d024436aa2ac41395f0088ab10,
    0x55c5482222dbd1715202b8a90,
    0x4457778000000000000000000000000000000000000000000051d29820e94c0000000000000,
    0x109787e0000000000000000000000000000000,
    0x14d506086a830000000000000000000000000000000000000000000000000000000002f6dd013b6e80000000,
    0x222a8ac000000000000,
    0x0,
    0xccbd7f54d598232f5fd135660880a0f0405078000000000000aead404756a00000000000000000000,
    0x42541600000000000008c953b0000000000000000000000000,
    0x0,
    0x46569e00000000000000000000000000000001595c608cae300000000000000000000000000],
   [0x8828cb041465800000000000000000051550820aa840000000000000,
    0x425497800000000000000000000000000000000000000000000000000000000000000000000,
    0x1011e5e00000000000000000000000000000000000000000000000000000000,
    0x405506000000000000000000000000000000000000000000000000000000000000000000000,
    0x2fabf015556a09eafc04555a80aaad401556a00000000000000000001195c7e000000,
    0x5053982029cc0000000000000,
    0x23208ac000000c48c7942463c91231e40918f200000000000000000000000008caa6f,
    0x11569883aa30000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x33333ed0911520488a951d51823333ed01561e88ab4c,
    0x4445d58000000000000000000,
    0x88af2b535698222233d0d5a600888cf00000000000000000000000000000000000000000000000000,
    0x3327bfd193dfe00000000000000000000000000000000000000000000000000000000,
    0x2aeadc11756e0000000,
    0x2f29501394a800000000000000000000000000000000,
    0xaeae704757380000000000000000000000000000000111025e0000004256960000000000000000000,
    0x232f6ed101496080a4b00000000000000000000000000000000000000000000000000,
    0x0,
    0x0,
    0xab2a105485a8232b9b116542084ae2f15950802ca8411216a0888cbd04465e8a42d401216a0000000,
    0x404006802003400000000000000000000000000000000000000000002323efc00000084ad3b,
    0x44447682223b4000000000000,
    0x141586080ac300000000000000000000000000000000000000000000000000000000000000011917de000000,
    0x232bdbc00000088842904421480000000000000000000000000000000000000000000,
    0x2321cac00000000000066573da32b9ec000000000000,
    0x1475e6083af3000000000000000000000000000000000000000000000000000,
    0xedaf8066d7c02b6be011b5f0000000000000000000000000000000000000000000001195556000000,
    0x0,
    0xadabb046d5d800000000000000000000000000000000000000000000,
    0x15542208aa11000000000000000000000000000000000000000000000000000,
    0xaeb740475ba0222242c111216000000000000000000000000080802b0000000000000000000000000,
    0x2327cec00000000000000000000000000000000000004650178000000000000000000,
    0x1110c5e000000,
    0x17f5a809fad404454d7a0232b401195a0000000000002a6284113142088a10c14c5080262840000000000000,
    0x2ac2e411617202b0b900585c80000000000000000000465b9e0000000000000000000],
   [0x0,
    0x2d2f501297a80000000,
    0x44510780000015742608ba1300000000000000000000000000,
    0x64467ca2233e49119f2088cf90000000000000000000000000,
    0xcc8ffb4647fd8000000000000000000,
    0xaea43042421fa20a13c10509e8ea430,
    0x23230ac000000000000,
    0x4657d58000000000000000000000000000000000000000000057d7e023ebf00000000000000,
    0x119485800000000000000000000000000000000000000000000000000000000,
    0x15f57e08fabf0,
    0x0,
    0x0,
    0x109105a04882d46663fa22ab405155a008aad00000000000000000000000000000000000000000000080852b,
    0x14b40608b8a504445978ae29401714a085a03000000023290ec000000cccc7f5e57a02a2ab41395e808ca52f,
    0x333bffd19dffe0000000000000000000000000ab8a50,
    0x11b4a800000000000000000000000000000000000000222babc0000000000000000000000000000000000000,
    0x151466088a3300000000000000000000ada540,
    0x88a9eb40467480233a400000000000000000000000010142160000000000000000000000000000000,
    0x212dcec0000000000000000000000000000000000000,
    0x143442081a210000000000000000000000000000000000000000000000000000000000000001574c608ba630,
    0x2a6abc1197a7e89aaf04404e7820273c000000000000,
    0x57549823aa4c000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x0,
    0x441445820a22c000000000000,
    0x199fef68cff7b000000000000000000000000000000000000011952580000000000000000000000000000000,
    0x0,
    0x1995bfe84a42b4656ff800000145446082a23000000000000000000000000000000000000000000000000000,
    0x20228ac0000000000007f57c037abe017d5f00aaab104f57c022aac405556200aab10,
    0x119545e00000000000000000000000000000000000000000000000000000000,
    0x14b4a6085a53000000021230e4091872000000,
    0x910d2000000000000222ac3011561800000000000000000000000000000004051160000000000000000000,
    0x888b6b00000000000000000000000000000000000000000000bfb7404fdba00000000000000848869,
    0x151506088a830],
   [0x445775800000111111e08888f0000000000000000000000000,
    0x55d59822eacc000000000000040519780000000000008c9ebf000000212f0ec000000000000,
    0x0,
    0x296f5010b7a8000000000000000000000000000000000000000000001535fe089aff0,
    0x1091c7e00000057571823ab8c00000000000000000000000000000000000000,
    0x332f5ed197af6880a0b0405058000000000000000000,
    0x0,
    0x1118fa890b101485880242c4000000000000000000000000000000000000000000000000000000000000000,
    0x1991efe8c8f7f00000000000000000000000000000000000000000000c88c7d548588232b8b11118fa488c7d,
    0x8888ad044456800000000000000000000000000000000000000000000000000000000000000000000,
    0x2322ebc00000084a92b0000000000001454e6082a7300000000000000000000000000,
    0x2023cac0000000000000000000000000000000000000,
    0x8cae3b00000000000000000000000000000000000001195e5e0000000000000000000000000000000,
    0x1014e580000000000000000000000000000000000000000000000000000000000000000000014b546085aa30,
    0x232a9ac00000000000000000000000000000000000000000000000000000000000000,
    0x545698222b4c00000000000000000002b6bd011b5e800000000000000000000000000000000,
    0x405585800000000000000000000000000000000000000000000000000000000000000000000,
    0xadab7046d5b80000000000000000000,
    0xbea5404f52a000000000000000000004054178000000000000000000,
    0x222232c1111960000000000000000000000000000000,
    0x3327bed193df60000000000000000000000000000000,
    0x0,
    0xa82bd04454b7a0231b40118da882bd01415e8020af40000000000000,
    0x2ac2d411616a02b0b500585a822204ac000000000000,
    0x119085a0c842d,
    0x0,
    0x0,
    0x1191f760000000000000000000000000000000000000000000000000084ae2b51561822232e5055860088cb9,
    0x110501e0888e9041407800000000000080800900400480000000000000000000000000000000000000000000,
    0xa5af304645f5a16bcc0000000000000000000000000000000000000000000000000000000008888e9,
    0x15f5f008faf804240178000001015858ccfeff467f7f80000000000000000000000000000000000000000000,
    0x232bdac0000000000000000000000001df5f00cfaf80,
    0x2beaec11f576000000000000000000000000000000000000000000000000000000000,
    0x1190a7e000000],
   [0x1015a5e000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x2a2aa4111552028aa900455480000000000000000000,
    0xab8a10444577a2e28405714200b8a10000000000000101041e000000,
    0x9919fa0c8cfd000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x88862b0000000000000000000000000000000000000000000000000066467ea22b9bd1940568c8cfd,
    0xb6bd404b5ea00000000000000000000,
    0x2b684c11b426088a9ab40465480232a40000000000000000000000000000000000000,
    0x0,
    0x110131e08098f000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x665e7faa6aac11979fe89aab0,
    0x4451058000000000000000000,
    0x0,
    0x110509608284b54d1882268c4000000000000042429780000000000000000000000000000000000000000000,
    0xc0ccfd42421da0333f48199fa00ccfd,
    0x0,
    0x0,
    0x13d5e808aaad015556802aab40000000000000000000232b6fc0000000000000000000000000000000000000,
    0x53d01821e80c0000000000000000000000000000000000000000000000000017d5e80aaaad0,
    0x232a7bd0919da048ced0000000000000000000000000,
    0x424e9f800000000000000000000000000000000000000000004447f78000000000000000000,
    0xcccc7b465295a1220a4091052aaa33046663da2a8cc111559808aacc0000002be95011f4a80000000,
    0x888b2b00000000000000000000000000000000000000000000000000,
    0x11109e0000000000000000000000000000000000000292d501096a80000000000000333bfed19dff6000000,
    0xada630445755a3698c000000088884f,
    0x111579e08abcf55d57822eabc0000000cc9e7f51d10823279fd11465883a210,
    0x2a6bec1135f6000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x101396000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x111485e0000000000000000001197a768809cb,
    0x54d408226a0400000000000004245178000000000000000000,
    0x5485682242b4111187a088c3d1485680242b400000000000000000000000000000000000000,
    0x52511821288c000000000000046479f80000000000000000000000000000000000000000000,
    0x88886d04443680000000000000000000000000000000000000000000],
   [0x2322dbc0000000000000000000000000000000000000,
    0x53d29821e94c00000000000000000002b29d01194e80000000,
    0xccadfb4656fd80000000000000000000000000000001195dde000000,
    0x0,
    0x232a8ac00000000000055541822aa0c0000000000000,
    0x1fa0000dd00005e80002740000000000000000,
    0x15b56608dab30000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x445416000000000000000000000000000000000000000000000000000000000000000000000,
    0xa7bd4043dea00000000000000000000000000000000000000000000055d7f822ebfc0000000000000,
    0x111111608888b,
    0x80a32b0000000000001193d76000000,
    0x1105720282b900415c8000000000000000000000000000000000000000000000000000000000000000000000,
    0x5616200b0b1050d21820690c000000000000000000000000000000000000005415c8222a4bd01185a008c2d,
    0x21238ec0000000000000000002ac2c41161620848f2f,
    0x0,
    0x5253982129cc0000000000000464a1f8000000000000000000,
    0xc88c7944463c92231e41118f200000000000000000000000000000000000000000000000000000000,
    0x1991ef68c8f7b00000000000000000000000000000000000000000000000000,
    0x11111520888a9000000000000000000000000053d51821ea8c0000000000000,
    0x4645d580000000000000000000000000000000000000000000,
    0x1555a608aad300000000000000000000afaf4047d7a0000000000000000000042539f8000000000000000000,
    0x505488202a4400000000000000000000000000000000000000000000232bcac000000000000,
    0xa4bf40425fa000000000000000000000000002beadc11f56e00000000000000000000000000000000,
    0x0,
    0x119025e00000044569600000000000000000000000000000000000000000000,
    0x1154a0000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xb5b540545528256d5011154a028aa50,
    0x6677bfa33bdfc0000000000005515e8228af405457a00a2bd00000002222abc00000080a82b,
    0x44571780000000000008c8cbd06465e80000000000000000000000000000000000000000000,
    0x50d498206a4c00000000000000000000000000000000000000,
    0x1105798082bcc000000000000000000000000046447683223b40000000000000000000000000000000000000,
    0x4454b5a0231a40118d288830f,
    0x8c842906421480000000000000000000000000000000000000000000525618212b0c0000000000000,
    0x54d538232f2fd1354e088094f0404a780000000000000000000000000000000000000000000],
   [0x14f5e6087af30000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x109587e000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2f69d013b4e8088280b04140580000000000000000000000000000000000000000000,
    0x0,
    0x84802b0000000000000000000ccfefb467f7d8000000000000000000,
    0x0,
    0x1995afe8c853b57000023800015555208c862f4555480aaaa40155520a88bd04656bfa222f405117a0088bd0,
    0x9195a000000000000000000000000000000000000000000000000000000000000000000001dc0000ce0000,
    0x888faf000000202b4ac0000000000000000000000000000000000000000000000000119535e848cad,
    0x0,
    0x40410580000000000000000000000000000000000000000000000000000000111551808aa8c,
    0x15f42608fa1300000000000000000000a1ae30444575a06b8c0000000000000,
    0x11919f288ae6b44440793233e411101e0c8cf900000000000000000000000000000000000000000000000000,
    0x1193c7e00000000000000000000000000000000000000000000000000cc8cf9,
    0x111571e08ab8f0000002aeaac1175560000000,
    0x2a6bdc1135ee00000005450082228040000000000000,
    0x0,
    0x15746208ba310665e7da32f3ed10131608098b00000000000000000000000000000000000000000000000000,
    0x0,
    0x0,
    0xa90a904485480a42a40121520000000,
    0x18199f280ccf920667c80333e40000000000000000000000001991dfe84852b46477f8000000000000000000,
    0x153406089a0300000000000000000000000000000000000000000000000000044441682220b4000000000000,
    0x119165e000000,
    0x232babc0000000000000000002d6fd012b7e800000000000000000000000000000000,
    0x15946608ca33000000000000000000000000004656dd8000000000000000000,
    0x0,
    0x1111fd60000000000000000000000000a6b540435aa00000000000000000000000000232a7ad0919d2048ce9,
    0x101085e0000000000000000000000000849d3b00000000000015f4c608fa6300000000000000000000000000,
    0x15b55e08daaf000000000000000000000000000000000000000000000000000,
    0xabafb045d7d8000000000000000000000000000000000000000000000000000000000000000000000,
    0x444425822212c00000000000000000000000000000000000000000000000001096a78000000,
    0x664f3da3279ec00000000000000000000000000000000000000000000000000000000000000],
   [0x222af2c1157960000000000000000000000000000000,
    0x1575020a82b50445477a2ea0411056a0282b500415a8000000101401e0000000000000000000000000000000,
    0x55856822c2b405615a00b0ad00000000000001096c7e0000000000000000000000000000000,
    0x14d446086a230000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x22290ac000000000000,
    0x848a2b,
    0x1534a6089a53000000022230e4111872aea7404753a00000000000000000000,
    0x42511600000000000008c8f3b0000000000000000000000000,
    0x8888690444348000000000000000000,
    0x199fcfe8cfe7f46539e000000000000000000000000000000015950608ca8300000002322dac000000000000,
    0x46577580000000000000000007f800037c00017e00009f00000000000000000000000000000,
    0x425197ad2b501295a8000000000000000000000000000000000000000000000000000000000,
    0x101125e000000000000000000000000000000000000000000015f56608fab30,
    0x15b5fe08daff00000000000000000000000000,
    0x0,
    0x545508222a84051542008aa10000000000000000000000000050509820284c0000000000000,
    0x145720888a6f000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x147486083a430000000000000000000000000000000000000000000000000000000002a8ae411457202a2b90,
    0x4456f7b3231f51918fa4c8c7d06463e8000000000000000000,
    0x0,
    0x1115256808c29004614a20ae310d4e60082b8c000000000000000000000000000000023222b419115a000000,
    0x2123cac00000000000000000000000000000000000000000000000000000000a6a730,
    0x0,
    0xccbc7f54d518232f1fd13546088090f0404878000000000000000000,
    0x119bffe0000000000000000000000000000000000000000000000000000000042539600000000000008c943b,
    0xccdfff,
    0x145522082a910000000000000000000000000000000000000000000000000000000000000001595a608cad30,
    0x10d7e800000000000000000000000000c0cc7d40663e90331f40198fa0000000000000000000000000000000,
    0x42541780000000000000000000000000000000000000a6bf40,
    0x1011c5e000000000000000000000000084a73b,
    0x15117208cad3f4445c80a22e4011172000000040548600000000000000000000000000000000000000000000,
    0x1414c6080a6300000000000000000000000000425f9e2ded5015554a097b5404555280aaa9401554a0000000,
    0x4654b7a1231b40918da00000000000000000000000000000000000000000000000000000000,
    0x888f6f00000023204ac0000000000000000000000000000000000000],
   [0xa3a930405507a22a93011549883a93000000000000000000000000000000000000000000000000000,
    0x1111556000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x6677bda33bdec0000000000000000000000000000000000000,
    0x88ae2b53561823232e50d58600c8cb90000000000000000000000000,
    0x11569eabaa7045d538000000000000000000000000033277fd193bfe0000000000000000000000000000000,
    0x1110616000000000000000000000000000000046447483223a400000088ab4f,
    0x1095858000000000000000000000000000000000000000000000000000000000000000000001535e6089af30,
    0x111005e000000,
    0xbfa7404fd3a00000000000000000000000000232f2ed10129608094b0000000000000000000000000,
    0x0,
    0x11214a0290a50048528000000000000000000000000000000000000000000000000000000000000000000000,
    0x8c8ebf000000212b0ec0000000000000000000000000000000000000425697ad2dd01296e80a90a50,
    0x1600000900000000000000000000000000000000000000000015517a08a8bd01545e802a2f40000000000000,
    0x464577800000000000000000000000000000000000000000000000000000001e00000d00000,
    0x141566080ab300000000000000000000a5ad4042d6a00000000000000000000,
    0x1995af68cad7b4445e60222f30000000000000000000232b9bc0000000000000000000000000000000000000,
    0x23218ac000000000000,
    0x8ca9ab42465481232a40000000000000000000000001475c6083ae300000000000000000000000000,
    0x7e7fc0373fe01111f56bcff804e7fc000000000000000000000000000000000000000000000,
    0x0,
    0xadaab046d5580000000000000000000,
    0xabaf7045d7b800000015540208aa0100000000000000000000000000,
    0x222202c1110160000000000000000000000000000000,
    0x444297800000000000000000000000023278ec0000000000000000000000000000000000000,
    0x1114018000000000000000000000000000000062667ea1333f48999fa04ccfd000000000000111571608ab8b,
    0x222a2bd505620882b10141588020ac40000000000000,
    0x2ac2a411615202b0a900585480000000000000000000,
    0x0,
    0x0,
    0x11119da088ced000000000000000000000000044508780000015740608ba030,
    0x1191df600000000000000000016f7e8097bf404647f78000000000000000000465b9f8000000000000000000,
    0x11105200000057519823a8cc000000000000000000000000000000000000000000000000000000000cc8efb,
    0x8c8b2b000000000000000000000000000000000000000000000000000000000000000000000888829,
    0x0],
   [0x46575580000000000000000000000000000000000000000000,
    0x57d57823eabc000000000000000000000000011946580000000000000000000000000000000,
    0x11b5f60000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xadafb0,
    0x20210ac00000000000000000000000000000000000000000000000000000000000000,
    0x119485e00000000000000000000000000000000000000000000000000000000,
    0xaa2b504515a80a8ad401456a0ecc000444517b3300015980008cc0000000000000000000000000000,
    0x119187a0c8c3d00000000000000000000000000000000000000000000000000000000333bbfd19ddfe000000,
    0x222b6bc000000000000,
    0x8c886d06443680000000000000000000000000000000000000000000000000000000151446088a230,
    0x4454758000000000000882b4c0415a60000001014016000000,
    0x55d29822e94c00000000000000000000000000000000000000000000212d8ec000000000000,
    0x110119e0808cf000000000000143422081a11000000000000000000000000000000000000000000000000000,
    0x296dd010b6e80000000000000000000000000000000000000000000000000008cbc3f,
    0x57541823aa0c00000000000000000000000000000000000000,
    0x0,
    0xb6ad404b56a0000000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x199fcf68cfe7b57d7f823ebfc00000000000000000000000001195058000000,
    0x0,
    0x14542608aaa1015550802aa8411959fe84a32b4445a80a22d401116a082a1300000000000000000000000000,
    0x76ffc020224ad9bff00ccacff56ffc02aaa8411bff00a88b50,
    0x232a4bd09185a048c2d0000000000000000000000000,
    0x10142580000000000000000000000000000000000000000000000000000000044479780000014b486085a430,
    0x222a8301154180000000000000000000000000000000,
    0x5453982229cc0000000888a6b00000000000000000000000000000000000000000000000000,
    0x1918f2000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x4456f5b3231e51918f24c8c79,
    0x11911520c88a9000000222ac3c11561e00000055d51822ea8c000000000000040511780000000000008c9dbf,
    0x54d778226bbc000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x10121600000000000000000000000000000000000000000001091a7e00000057569823ab4c0000000000000,
    0x332f1ed1978f688090b,
    0x1094a800000000000003337fed19bff600000000000000000000000000000000000000000000000000000000],
   [0x4656960000001521420890a1014850802428400000000000000000000000000000000a4a540,
    0x11517202a8b900545c80000001991cfe8c8e7f00000000000000000000000000000000000000000000000000,
    0xc0cc7940663c90331e40198f2aa8b90,
    0x2322abc00000084a82b0000000000001454c6082a630,
    0x20238ac000000000000,
    0x52d498216a4c00000008cad3b4445c60222e300000000000000000000000001195c5e000000,
    0x1014c58000000000000000000111001a08800d0000000000000000000000000,
    0x4654b5a1231a40918d20000000000000000000000000000000,
    0x17b80009dc0000000000000000000000000000545618222b0c0000000888f6b0000000000000000000000000,
    0x11b54e0000000000000000000000000000000040550580000000000000000000000000000001fb8000ddc000,
    0x1014e5e000000000000000000000000000000000000000000000000000000000000000000000000000adaa70,
    0x55d79822ebcc0000000000000,
    0x143562081ab10,
    0x4455a5822ad2c000000000000000000000000000000000000000000033277ed193bf6000000,
    0x5055a0082ad0000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1614a088802b5e7800273c0000000000000000000000000000000000000000000000222a1bd5055a0882ad0,
    0x3f3c001b9e000b6b7404b5ba02ac29411614a02b0a50,
    0x0,
    0x0,
    0x51559820aacc000000000000000000029eb5010f5a80888cad0446568000000000000000000,
    0x1191d7600000000000000000000000000000000000002323ebc00000084ad2b,
    0x2f2f501397a8000000000000000000000000000000000000000000000000000000000,
    0xa5ae30464575a16b8c00000000000000000000000000000000000000,
    0xfeff806f7fc02fbfe013dff000000000000000000001015658ccfdff467eff8000000000000000000,
    0x232b9ac000000000000,
    0x46421f80000000000000000000000002beaac11f55600000000000000000000000000000000,
    0x2b6bdc11b5ee000000000000000000000000000000000000000000000000000000000,
    0x101585e00000000000000000000000000000000000000000000000000000000,
    0x0,
    0x404087800000000000000000000000000000000000000000000000000000000000000000000,
    0x424b9f8000000000000000000551588228ac405456200a2b104444f78000001597f808cbfc0,
    0x88ad6f000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x88852b00000000000000000000000000000000000000000000000000,
    0x1056180000000000000000000000000a4af4046441683220b5095e8000000062667ca1333e48999f204ccf9],
   [0xada030445455a3680c0000000882b0c,
    0x101119a0088cd00000000000000000000000000000000000000000000000000,
    0x2d6950110111e08088f4ad2a000000000000000000000000000000000000000000000,
    0x1114216000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x666fbfa337dfd1119d2088ce90000000000000000000000000,
    0x4647f580000000000008cb73b,
    0x54d10822688400000000000004242178000000000000000000,
    0x0,
    0x2bebec11f5f60000000,
    0x0,
    0xa88b1046565fa222c40511620088b10,
    0x1dd8000cec00057600023b00000000000000000000000000000000000000000,
    0x1111dde0000000000000000000000000000000000000000000000000000000000000000000011951de000000,
    0x424e1f80000000000000000000000000000000000000000000,
    0x23290ac00000000000055511822a88c0000000000000,
    0xcceefb46777d80000000000000000000000000000000000000888a2b000000332fff1197ff8000000,
    0x1115b568da53000000023230e419187200000000000000000000000000000000000000000000000000000000,
    0x14742208c9d7f44511620e844000000000000000000000000000000000000000000000000000000000ada530,
    0x1dbe000a7b74043dba0337c0015be0008c8869064434a37c00111559e08aacf0000000000000000000cc9d7f,
    0x2a6bac1135d600000000000000000000000000000000,
    0x0,
    0x465e1da20232c10119600000000000000000000000000000000000000000000000000000000,
    0x109125e00000000000000000000000000000000000000000000000000000000000000000000111465e000000,
    0x0,
    0xadbd4046dea00000000000000000000,
    0x5545a829284c11516a02a8b500545a821284c000000000000046471f8000000000000000000,
    0x3bffe019fff00afff8047ffc00000000000000000000,
    0x23229bc000000000000,
    0x4656f78000000000000000000000000000000000000000000053d21821e90c0000000000000,
    0x19959f68cacfb404587a222d30111698000000,
    0x1554e608aa730000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x5051882028c400000000000000000000000000000000000000465495a1230a4091852000000,
    0x17b7f809dbfc000000000000000000000000005455f8222afc0000000888f2b,
    0x15b54608daa3000000000000000000000000000000000000000000000000000],
   [0x1575de08baef0000000000000000000000000044539600000000000000000000000000000000000000000000,
    0x12b5e80000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x464edd800000000000000000000000000000000000000000000000000000000000000b5af40,
    0xc4cc7d42663e91331f40998fa000000000000222ac2c115616000000000000000000000000080a22b,
    0x445417aa0aa41105520282a9004154800000000000000000000000000000000000000000000,
    0xab0a1045850821238bc5614200b0a1050d1982068cc000000000000000000029a95010d4a80000000,
    0x21234ec000000000000,
    0x0,
    0x1118da0000000000000000001094a78000000000000000000000000000000052531821298c0000000000000,
    0x8c8f6f000000000000000000000000000000000000000000000000000000000000000000000888c6d,
    0x14f526087a93000000000000000000000000000000000000001991cf68c8e7b0000000000000000000000000,
    0x0,
    0x1094c7e000000000000000000000000000000000000000000000000000000004645558000000000000000000,
    0x8cae2b00000000000015558608aac3000000000000000000000000000000000000000000000000000,
    0x505408202a0400000000000007fe00037f00017f80009fc000,
    0xafaa7047d5382220024110012000000,
    0x15b5e608daf300000000000000000000000000,
    0x119005ea3ab1044561620eac40000000000000,
    0x0,
    0x1997f008889af565fc02029cad197f0000000000000000000000000000000000000000000000000000000000,
    0x17de0009ef000000000000000000000000000066773fa33b9fc000000ecbf80551568228ab405455a00a2ad0,
    0x44569780000000000000000000000000000001fde000def000,
    0x50d418206a0c0000000000000,
    0x88a86b000000222083d105598082acc00000000000000000000000000000000000000000000000000,
    0x149566084ab30000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x80888d0044468000000000000000000,
    0xbebd404f5ea00000000000000000000000000000000000000088084f0404278000000000000000000,
    0x110579e082bcf00000000000014f5c6087ae3000000000000000000000000000000000000000000000000000,
    0x1191f56000000000000000000000000000000000000000000000000000000000000000000001111952088ca9,
    0x0,
    0x0,
    0x119fbf6afaf7047d7b8000000000000000000000000000000000000000000000000000000000000000000000,
    0xccfdfb,
    0x11958fe888ad01445680222b4000000000000000000000000000000000000000000000000000000000000000],
   [0xc8ccfd46421da2333f49199fa08ccfd0000000000000000000000000000000332b1fd190a5ea88ad0,
    0x232a2bc000000cccfff4667ff8000000000000000000575fe023aff00000000000000,
    0x888eaf000000202b0ac0000000000000000000000000000000000000,
    0x0,
    0x11113d681ad30000000232fef14d5e8086af4040408580000000000000000000000000000000000000000000,
    0x11919da0c8ced000000000000000000084973b00000000000015f40608fa0300000000000000000000a1ad30,
    0x88ad6b00000000000000000000000000000000000000000000000000,
    0x2de95012f4a800000000000000000001193a7e0000000000000000000000000000000,
    0x8c8829064414a22aa3d095e7808aa8f,
    0x1196a80000000000000000000000000000000000000000000000000000000000000002a6b9c1135ce0000000,
    0x10111920088c90000000000000000000acb540,
    0x15744208ba210000000000000110111608088b0000000000000000000000000,
    0x0,
    0x199bef68cdf7b,
    0x1191bfe000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x15516208a8b1015458802a2c41991bfe84842b,
    0x464517800000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x1195976888b0c0445860000000000000000000000000232b6bc0000000000000000000000000000000000000,
    0x15944608ca2300000000000000000000000000,
    0x465475800000000000000000000000000000000000000000000000000000000000000000000,
    0x1694e80a8abb04455d82529d01111dd600000000000000000000000000000000000000000000000000000000,
    0x101065e0000007edfc0376fe017b7f00849c3b4edfc000000015f4a608fa530,
    0x1dfe000cff00057f80023fc0000000000000000000000000000000000000000,
    0xabaeb045d75800000000000000000000000000000000000000000000,
    0x0,
    0x664ebda3275ec0000000000000000000000000000000000000,
    0x222ab2c115596000000,
    0x2a0a9411054a0282a500415280000000000000000000,
    0x54d5e8226af405357a009abd07e77c02bef5011f7a80dcef805e77c0273be01096a7e000000,
    0x88a32b00000000000014d426086a13000000000000000000000000000000000000000000000000000,
    0x21224ac00000000000000000000000000000000000000000000000000000000000000,
    0x111185a088c2d00000000000000000000000000000000000000000000000000,
    0x464797800000153486089a4300000000000000000000000000],
   [0x42509600000000000008c8e3b,
    0x8c8a6b000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x145462082a310000000000000199fafe8cfd7f00000000000000000000000000000000000001594e608ca730,
    0x10116160000005fdfe027eff000000000000004656f580000015557e08aabf00000000000000000000000000,
    0x57d51823ea8c000000000000042511780000000000000000000000000000000000000000000,
    0x101105e0000000000000000000000000000000,
    0x88abec46539f8000000000000000000405186000000000000000000000000000000015b5de08daef0,
    0x141406080a030000000000000000000000000000000000000000000000000000000002debd012f5e80000000,
    0x151522088a9100000000000000000000000000,
    0x1545520a80bd04515480a8aa4014552088896f465fa02202f405017a0080bd00000000000000000000000000,
    0x147466083a33000000000000000000000000000000000000000000000acbf40,
    0x4456778000000000000000000,
    0x31331e57b6a809db54042663c91331e40998f20000000000000000000000000000000,
    0x88a82b535318220aa310d4c60082a8c0000000000000000000000000,
    0x1109a000000000000000000000000000000000000021238ac0000000000000000000000000000000000000,
    0x10101e00000000000000000000000000000000000000000000000000000000000000000000000000080884d,
    0x1094c588cb000000000000000000000000000000000000000000000000000000000002a6a4c113526088080f,
    0x199bdfe8cdeff444634a20ae3c1118d2082b8f00000000000000000000000000000003b2c001996000acb000,
    0x565618232b0c00000008c8f6b00000000000000000000000000000000000000000000000000,
    0x145502082a81000000000000000000000000000000000000000000000000000,
    0x0,
    0x21298ec00000000000057d79823ebcc00000000000004253978000000000000000000,
    0x1011a5e000000,
    0x15115208cac3f4445480a22a401115200000004054060000000000000000000,
    0x19d7f00aebf80475fc00000001414a6080a5300000000000000000000a5a74042d3a00000000000000000000,
    0x232a1bc0000000000000000000000000000000eebf80,
    0x888e6f00000023200ac000000000000,
    0x405487800000147506083a8300000000000000000000000000,
    0x1111356ccbf7c425f9fa32fdf00000000000000000000000000000000000000,
    0x8c8cad064656800000000000000000066773da33b9ec000000000000,
    0x88ad2b00000000000014d566086ab30,
    0x19bdf00adef8046f7c0222a93c11549e000000000000000000000000000000000000033273fd1939fe000000,
    0x54d718226b8c000000000000000000000000011104160000000000000000000000000edef80,
    0x109565800000000000000000000000000000000000000000000000000000000],
   [0x1011112008889,
    0x110109608084b,
    0x220af2c10579600000000000000000000000000000000000000000000000000000000,
    0x109585e000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x5515a00a8ad000000000000000000008c8dbf00000000000000000000000000000000000000000000000000,
    0x15515a08a8ad0,
    0x4644f780000000000000000000000000000000000000000000,
    0x141546080aa300000000000000000000000000,
    0x8c852b00000000000019958f68cac7b4445660222b30000000000000000000232b5bc000000000000,
    0x64667ca2333e49199f208ccf90000000000000000000000000,
    0x4654558000000000000cccffb4667fd8000001475a6083ad30,
    0x13b7e800000000000000000000000000a8ab704455b80000001111d560000000000000000000000000000000,
    0x4445e78222f3c00000000000000000000000000000000000000000000000000000000bdbf40,
    0x0,
    0x11919d20c8ce90000000000000000000abae7045d7380000000000000000000,
    0x2bad5011d6a80000000,
    0x445545822aa2c000000000000444217800000000000000000000000023274ec000000000000,
    0x505420082a10000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1196a7800000000000000000000000000000000000000000001505420882a10,
    0x3f6c001bb6000bdb00054d5c8276c00113572029ab9004d5c80000000000000000000,
    0x0,
    0x111401e000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1196c7e000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x33237ed191bf600000000000000000000000000000004647778000000000000000000,
    0x57511823a88c00000000000000000000000001415e6080af30,
    0x8c8a2b00000000000000000000000000000000000000000000000000,
    0x1155760b6a7404b53a0000000000000000000000000000000000000000000000000000000000000000000000,
    0xffbf806fdfc02fefe013f7f000000004656d58000000000000aaabb0,
    0x1194458000000,
    0x2b6bac11b5d6000000000000000000000000000000000000000000000000000000000,
    0x88abac00000000000000000000000000000000000000000000000000,
    0x2020cac0000000000000000000000000000000000000,
    0x1017200000000000000000000000000000000000000000000119465ebcad404e56a00000000000000000000,
    0xccedff4676ff8000000000000aa2a504515280a8a9401454a0000000444497aa02e41101720280b90],
   [0x11757a088acaf15d5e802eaf400000000000000000003fbbe01bddf00beef804f77c00000000000000000000,
    0x54509822284c000000000000000000000000000000000000000000000000000000000ababd0,
    0x105498000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x84b53b000000000000000000000000000000000000000000000000000000000000000000000882a4c,
    0x101101a00880d55d21822e90c00000000000000000000000000000000000000,
    0x143402081a0100000000000000000000000000,
    0x1595f808cafc040421e80210f40000000000000000000000000000000000000,
    0xaea730444614a121cfc111852882b4f0415a7a3a9cc0000000000000,
    0x5655f8232afc00000008c8f2b0000000000000000000000000,
    0x0,
    0x465396000000000000000000000000000000000000000000000000000000000000000000000,
    0x199faf68cfd7b57d77823ebbc0000000000000,
    0x0,
    0x1198fa0000000000000000000000000aaa91054452822aa44145406084a22b4445280a229401114a082a030,
    0x64663ea0220ad1198fa48cc7d]
  ]

/-- Slot `i` of the hash table (`0` if empty, else a state plus one). -/
def b114kSlot (i : ℕ) : ℕ :=
  (((b114kTab.getD (i / 476) []).getD (i % 476 / 14) 0) >>> (25 * (i % 14))) % 33554432

/-- The state `t` is found in the hash table within 12 probes. -/
def b114kMem (t : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) false
    (fun j acc => acc || b114kSlot ((((t * 2654435761) >>> 7) + j) % 16384) == t + 1) 12

/-- Every state obtained from `cur` by clearing bits of `d` at positions `pos, …, pos + k - 1`
is found in the table. -/
def b114kAllSub (d k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ cur => b114kMem cur)
    (fun _ ih pos cur => if d.testBit pos then ih (pos + 1) cur && ih (pos + 1) (cur ^^^ 2 ^ pos)
      else ih (pos + 1) cur) k

/-- Row `x` of `s` is weakly dominated by row `y` of `s` (pure domination). -/
def b114kPDom1 (s x y : ℕ) : Bool :=
  s.testBit x && s.testBit y &&
  Nat.rec (motive := fun _ => Bool) true
    (fun c acc => acc && (!s.testBit (8 + c) || Nat.ble (b114kP1 x c) (b114kP1 y c))) 16 &&
  Nat.rec (motive := fun _ => Bool) false
    (fun c acc => acc || (s.testBit (8 + c) && Nat.blt (b114kP1 x c) (b114kP1 y c))) 16

/-- Column `y` of `s` is weakly dominated by column `z` of `s` (pure domination). -/
def b114kPDom2 (s y z : ℕ) : Bool :=
  s.testBit (8 + y) && s.testBit (8 + z) &&
  Nat.rec (motive := fun _ => Bool) true
    (fun r acc => acc && (!s.testBit r || Nat.ble (b114kP2 r y) (b114kP2 r z))) 8 &&
  Nat.rec (motive := fun _ => Bool) false
    (fun r acc => acc || (s.testBit r && Nat.blt (b114kP2 r y) (b114kP2 r z))) 8

/-- Some action of `s` is weakly dominated by a remaining pure action. -/
def b114kAnyPureDom (s : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun x acc => acc ||
    Nat.rec (motive := fun _ => Bool) false (fun y acc' => acc' || b114kPDom1 s x y) 8) 8 ||
  Nat.rec (motive := fun _ => Bool) false (fun y acc => acc ||
    Nat.rec (motive := fun _ => Bool) false (fun z acc' => acc' || b114kPDom2 s y z) 16) 16

/-- The six final states: rows `{3}` or `{2, 3}`, columns `{3}`, `{7}` or `{3, 7}`. -/
def b114kGood (s : ℕ) : Bool :=
  s == 2056 ||
    s == 2060 ||
    s == 32776 ||
    s == 32780 ||
    s == 34824 ||
    s == 34828

/-- The check of one listed state. -/
def b114kCheckState (s : ℕ) : Bool :=
  Nat.blt s 16777216 && b114kAllSub (b114kDMask s) 24 0 s &&
    (if b114kDMask s == 0 then b114kGood s else b114kAnyPureDom s)

/-- The check of the slots `a, …, a + n - 1`. -/
def b114kCheckRange (a n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun i acc => acc && (b114kSlot (a + i) == 0 || b114kCheckState (b114kSlot (a + i) - 1))) n

/-- The whole game (all `24` actions) is listed. -/
theorem b114k_full_slot : b114kSlot 4367 = 16777215 + 1 := by decide +kernel

/-- The table has `35` blocks (slots from `16660` on are empty). -/
theorem b114k_tab_length : b114kTab.length = 35 := by decide +kernel

/-- Slots `0`–`127` pass the check. -/
theorem b114k_chunk_0 : b114kCheckRange 0 128 = true := by decide +kernel

/-- Slots `128`–`255` pass the check. -/
theorem b114k_chunk_1 : b114kCheckRange 128 128 = true := by decide +kernel

/-- Slots `256`–`383` pass the check. -/
theorem b114k_chunk_2 : b114kCheckRange 256 128 = true := by decide +kernel

/-- Slots `384`–`511` pass the check. -/
theorem b114k_chunk_3 : b114kCheckRange 384 128 = true := by decide +kernel

/-- Slots `512`–`639` pass the check. -/
theorem b114k_chunk_4 : b114kCheckRange 512 128 = true := by decide +kernel

/-- Slots `640`–`767` pass the check. -/
theorem b114k_chunk_5 : b114kCheckRange 640 128 = true := by decide +kernel

/-- Slots `768`–`895` pass the check. -/
theorem b114k_chunk_6 : b114kCheckRange 768 128 = true := by decide +kernel

/-- Slots `896`–`1023` pass the check. -/
theorem b114k_chunk_7 : b114kCheckRange 896 128 = true := by decide +kernel

/-- Slots `1024`–`1151` pass the check. -/
theorem b114k_chunk_8 : b114kCheckRange 1024 128 = true := by decide +kernel

/-- Slots `1152`–`1279` pass the check. -/
theorem b114k_chunk_9 : b114kCheckRange 1152 128 = true := by decide +kernel

/-- Slots `1280`–`1407` pass the check. -/
theorem b114k_chunk_10 : b114kCheckRange 1280 128 = true := by decide +kernel

/-- Slots `1408`–`1535` pass the check. -/
theorem b114k_chunk_11 : b114kCheckRange 1408 128 = true := by decide +kernel

/-- Slots `1536`–`1663` pass the check. -/
theorem b114k_chunk_12 : b114kCheckRange 1536 128 = true := by decide +kernel

/-- Slots `1664`–`1791` pass the check. -/
theorem b114k_chunk_13 : b114kCheckRange 1664 128 = true := by decide +kernel

/-- Slots `1792`–`1919` pass the check. -/
theorem b114k_chunk_14 : b114kCheckRange 1792 128 = true := by decide +kernel

/-- Slots `1920`–`2047` pass the check. -/
theorem b114k_chunk_15 : b114kCheckRange 1920 128 = true := by decide +kernel

/-- Slots `2048`–`2175` pass the check. -/
theorem b114k_chunk_16 : b114kCheckRange 2048 128 = true := by decide +kernel

/-- Slots `2176`–`2303` pass the check. -/
theorem b114k_chunk_17 : b114kCheckRange 2176 128 = true := by decide +kernel

/-- Slots `2304`–`2431` pass the check. -/
theorem b114k_chunk_18 : b114kCheckRange 2304 128 = true := by decide +kernel

/-- Slots `2432`–`2559` pass the check. -/
theorem b114k_chunk_19 : b114kCheckRange 2432 128 = true := by decide +kernel

/-- Slots `2560`–`2687` pass the check. -/
theorem b114k_chunk_20 : b114kCheckRange 2560 128 = true := by decide +kernel

/-- Slots `2688`–`2815` pass the check. -/
theorem b114k_chunk_21 : b114kCheckRange 2688 128 = true := by decide +kernel

/-- Slots `2816`–`2943` pass the check. -/
theorem b114k_chunk_22 : b114kCheckRange 2816 128 = true := by decide +kernel

/-- Slots `2944`–`3071` pass the check. -/
theorem b114k_chunk_23 : b114kCheckRange 2944 128 = true := by decide +kernel

/-- Slots `3072`–`3199` pass the check. -/
theorem b114k_chunk_24 : b114kCheckRange 3072 128 = true := by decide +kernel

/-- Slots `3200`–`3327` pass the check. -/
theorem b114k_chunk_25 : b114kCheckRange 3200 128 = true := by decide +kernel

/-- Slots `3328`–`3455` pass the check. -/
theorem b114k_chunk_26 : b114kCheckRange 3328 128 = true := by decide +kernel

/-- Slots `3456`–`3583` pass the check. -/
theorem b114k_chunk_27 : b114kCheckRange 3456 128 = true := by decide +kernel

/-- Slots `3584`–`3711` pass the check. -/
theorem b114k_chunk_28 : b114kCheckRange 3584 128 = true := by decide +kernel

/-- Slots `3712`–`3839` pass the check. -/
theorem b114k_chunk_29 : b114kCheckRange 3712 128 = true := by decide +kernel

/-- Slots `3840`–`3967` pass the check. -/
theorem b114k_chunk_30 : b114kCheckRange 3840 128 = true := by decide +kernel

/-- Slots `3968`–`4095` pass the check. -/
theorem b114k_chunk_31 : b114kCheckRange 3968 128 = true := by decide +kernel

/-- Slots `4096`–`4223` pass the check. -/
theorem b114k_chunk_32 : b114kCheckRange 4096 128 = true := by decide +kernel

/-- Slots `4224`–`4351` pass the check. -/
theorem b114k_chunk_33 : b114kCheckRange 4224 128 = true := by decide +kernel

/-- Slots `4352`–`4479` pass the check. -/
theorem b114k_chunk_34 : b114kCheckRange 4352 128 = true := by decide +kernel

/-- Slots `4480`–`4607` pass the check. -/
theorem b114k_chunk_35 : b114kCheckRange 4480 128 = true := by decide +kernel

/-- Slots `4608`–`4735` pass the check. -/
theorem b114k_chunk_36 : b114kCheckRange 4608 128 = true := by decide +kernel

/-- Slots `4736`–`4863` pass the check. -/
theorem b114k_chunk_37 : b114kCheckRange 4736 128 = true := by decide +kernel

/-- Slots `4864`–`4991` pass the check. -/
theorem b114k_chunk_38 : b114kCheckRange 4864 128 = true := by decide +kernel

/-- Slots `4992`–`5119` pass the check. -/
theorem b114k_chunk_39 : b114kCheckRange 4992 128 = true := by decide +kernel

/-- Slots `5120`–`5247` pass the check. -/
theorem b114k_chunk_40 : b114kCheckRange 5120 128 = true := by decide +kernel

/-- Slots `5248`–`5375` pass the check. -/
theorem b114k_chunk_41 : b114kCheckRange 5248 128 = true := by decide +kernel

/-- Slots `5376`–`5503` pass the check. -/
theorem b114k_chunk_42 : b114kCheckRange 5376 128 = true := by decide +kernel

/-- Slots `5504`–`5631` pass the check. -/
theorem b114k_chunk_43 : b114kCheckRange 5504 128 = true := by decide +kernel

/-- Slots `5632`–`5759` pass the check. -/
theorem b114k_chunk_44 : b114kCheckRange 5632 128 = true := by decide +kernel

/-- Slots `5760`–`5887` pass the check. -/
theorem b114k_chunk_45 : b114kCheckRange 5760 128 = true := by decide +kernel

/-- Slots `5888`–`6015` pass the check. -/
theorem b114k_chunk_46 : b114kCheckRange 5888 128 = true := by decide +kernel

/-- Slots `6016`–`6143` pass the check. -/
theorem b114k_chunk_47 : b114kCheckRange 6016 128 = true := by decide +kernel

/-- Slots `6144`–`6271` pass the check. -/
theorem b114k_chunk_48 : b114kCheckRange 6144 128 = true := by decide +kernel

/-- Slots `6272`–`6399` pass the check. -/
theorem b114k_chunk_49 : b114kCheckRange 6272 128 = true := by decide +kernel

/-- Slots `6400`–`6527` pass the check. -/
theorem b114k_chunk_50 : b114kCheckRange 6400 128 = true := by decide +kernel

/-- Slots `6528`–`6655` pass the check. -/
theorem b114k_chunk_51 : b114kCheckRange 6528 128 = true := by decide +kernel

/-- Slots `6656`–`6783` pass the check. -/
theorem b114k_chunk_52 : b114kCheckRange 6656 128 = true := by decide +kernel

/-- Slots `6784`–`6911` pass the check. -/
theorem b114k_chunk_53 : b114kCheckRange 6784 128 = true := by decide +kernel

/-- Slots `6912`–`7039` pass the check. -/
theorem b114k_chunk_54 : b114kCheckRange 6912 128 = true := by decide +kernel

/-- Slots `7040`–`7167` pass the check. -/
theorem b114k_chunk_55 : b114kCheckRange 7040 128 = true := by decide +kernel

/-- Slots `7168`–`7295` pass the check. -/
theorem b114k_chunk_56 : b114kCheckRange 7168 128 = true := by decide +kernel

/-- Slots `7296`–`7423` pass the check. -/
theorem b114k_chunk_57 : b114kCheckRange 7296 128 = true := by decide +kernel

/-- Slots `7424`–`7551` pass the check. -/
theorem b114k_chunk_58 : b114kCheckRange 7424 128 = true := by decide +kernel

/-- Slots `7552`–`7679` pass the check. -/
theorem b114k_chunk_59 : b114kCheckRange 7552 128 = true := by decide +kernel

/-- Slots `7680`–`7807` pass the check. -/
theorem b114k_chunk_60 : b114kCheckRange 7680 128 = true := by decide +kernel

/-- Slots `7808`–`7935` pass the check. -/
theorem b114k_chunk_61 : b114kCheckRange 7808 128 = true := by decide +kernel

/-- Slots `7936`–`8063` pass the check. -/
theorem b114k_chunk_62 : b114kCheckRange 7936 128 = true := by decide +kernel

/-- Slots `8064`–`8191` pass the check. -/
theorem b114k_chunk_63 : b114kCheckRange 8064 128 = true := by decide +kernel

/-- Slots `8192`–`8319` pass the check. -/
theorem b114k_chunk_64 : b114kCheckRange 8192 128 = true := by decide +kernel

/-- Slots `8320`–`8447` pass the check. -/
theorem b114k_chunk_65 : b114kCheckRange 8320 128 = true := by decide +kernel

/-- Slots `8448`–`8575` pass the check. -/
theorem b114k_chunk_66 : b114kCheckRange 8448 128 = true := by decide +kernel

/-- Slots `8576`–`8703` pass the check. -/
theorem b114k_chunk_67 : b114kCheckRange 8576 128 = true := by decide +kernel

/-- Slots `8704`–`8831` pass the check. -/
theorem b114k_chunk_68 : b114kCheckRange 8704 128 = true := by decide +kernel

/-- Slots `8832`–`8959` pass the check. -/
theorem b114k_chunk_69 : b114kCheckRange 8832 128 = true := by decide +kernel

/-- Slots `8960`–`9087` pass the check. -/
theorem b114k_chunk_70 : b114kCheckRange 8960 128 = true := by decide +kernel

/-- Slots `9088`–`9215` pass the check. -/
theorem b114k_chunk_71 : b114kCheckRange 9088 128 = true := by decide +kernel

/-- Slots `9216`–`9343` pass the check. -/
theorem b114k_chunk_72 : b114kCheckRange 9216 128 = true := by decide +kernel

/-- Slots `9344`–`9471` pass the check. -/
theorem b114k_chunk_73 : b114kCheckRange 9344 128 = true := by decide +kernel

/-- Slots `9472`–`9599` pass the check. -/
theorem b114k_chunk_74 : b114kCheckRange 9472 128 = true := by decide +kernel

/-- Slots `9600`–`9727` pass the check. -/
theorem b114k_chunk_75 : b114kCheckRange 9600 128 = true := by decide +kernel

/-- Slots `9728`–`9855` pass the check. -/
theorem b114k_chunk_76 : b114kCheckRange 9728 128 = true := by decide +kernel

/-- Slots `9856`–`9983` pass the check. -/
theorem b114k_chunk_77 : b114kCheckRange 9856 128 = true := by decide +kernel

/-- Slots `9984`–`10111` pass the check. -/
theorem b114k_chunk_78 : b114kCheckRange 9984 128 = true := by decide +kernel

/-- Slots `10112`–`10239` pass the check. -/
theorem b114k_chunk_79 : b114kCheckRange 10112 128 = true := by decide +kernel

/-- Slots `10240`–`10367` pass the check. -/
theorem b114k_chunk_80 : b114kCheckRange 10240 128 = true := by decide +kernel

/-- Slots `10368`–`10495` pass the check. -/
theorem b114k_chunk_81 : b114kCheckRange 10368 128 = true := by decide +kernel

/-- Slots `10496`–`10623` pass the check. -/
theorem b114k_chunk_82 : b114kCheckRange 10496 128 = true := by decide +kernel

/-- Slots `10624`–`10751` pass the check. -/
theorem b114k_chunk_83 : b114kCheckRange 10624 128 = true := by decide +kernel

/-- Slots `10752`–`10879` pass the check. -/
theorem b114k_chunk_84 : b114kCheckRange 10752 128 = true := by decide +kernel

/-- Slots `10880`–`11007` pass the check. -/
theorem b114k_chunk_85 : b114kCheckRange 10880 128 = true := by decide +kernel

/-- Slots `11008`–`11135` pass the check. -/
theorem b114k_chunk_86 : b114kCheckRange 11008 128 = true := by decide +kernel

/-- Slots `11136`–`11263` pass the check. -/
theorem b114k_chunk_87 : b114kCheckRange 11136 128 = true := by decide +kernel

/-- Slots `11264`–`11391` pass the check. -/
theorem b114k_chunk_88 : b114kCheckRange 11264 128 = true := by decide +kernel

/-- Slots `11392`–`11519` pass the check. -/
theorem b114k_chunk_89 : b114kCheckRange 11392 128 = true := by decide +kernel

/-- Slots `11520`–`11647` pass the check. -/
theorem b114k_chunk_90 : b114kCheckRange 11520 128 = true := by decide +kernel

/-- Slots `11648`–`11775` pass the check. -/
theorem b114k_chunk_91 : b114kCheckRange 11648 128 = true := by decide +kernel

/-- Slots `11776`–`11903` pass the check. -/
theorem b114k_chunk_92 : b114kCheckRange 11776 128 = true := by decide +kernel

/-- Slots `11904`–`12031` pass the check. -/
theorem b114k_chunk_93 : b114kCheckRange 11904 128 = true := by decide +kernel

/-- Slots `12032`–`12159` pass the check. -/
theorem b114k_chunk_94 : b114kCheckRange 12032 128 = true := by decide +kernel

/-- Slots `12160`–`12287` pass the check. -/
theorem b114k_chunk_95 : b114kCheckRange 12160 128 = true := by decide +kernel

/-- Slots `12288`–`12415` pass the check. -/
theorem b114k_chunk_96 : b114kCheckRange 12288 128 = true := by decide +kernel

/-- Slots `12416`–`12543` pass the check. -/
theorem b114k_chunk_97 : b114kCheckRange 12416 128 = true := by decide +kernel

/-- Slots `12544`–`12671` pass the check. -/
theorem b114k_chunk_98 : b114kCheckRange 12544 128 = true := by decide +kernel

/-- Slots `12672`–`12799` pass the check. -/
theorem b114k_chunk_99 : b114kCheckRange 12672 128 = true := by decide +kernel

/-- Slots `12800`–`12927` pass the check. -/
theorem b114k_chunk_100 : b114kCheckRange 12800 128 = true := by decide +kernel

/-- Slots `12928`–`13055` pass the check. -/
theorem b114k_chunk_101 : b114kCheckRange 12928 128 = true := by decide +kernel

/-- Slots `13056`–`13183` pass the check. -/
theorem b114k_chunk_102 : b114kCheckRange 13056 128 = true := by decide +kernel

/-- Slots `13184`–`13311` pass the check. -/
theorem b114k_chunk_103 : b114kCheckRange 13184 128 = true := by decide +kernel

/-- Slots `13312`–`13439` pass the check. -/
theorem b114k_chunk_104 : b114kCheckRange 13312 128 = true := by decide +kernel

/-- Slots `13440`–`13567` pass the check. -/
theorem b114k_chunk_105 : b114kCheckRange 13440 128 = true := by decide +kernel

/-- Slots `13568`–`13695` pass the check. -/
theorem b114k_chunk_106 : b114kCheckRange 13568 128 = true := by decide +kernel

/-- Slots `13696`–`13823` pass the check. -/
theorem b114k_chunk_107 : b114kCheckRange 13696 128 = true := by decide +kernel

/-- Slots `13824`–`13951` pass the check. -/
theorem b114k_chunk_108 : b114kCheckRange 13824 128 = true := by decide +kernel

/-- Slots `13952`–`14079` pass the check. -/
theorem b114k_chunk_109 : b114kCheckRange 13952 128 = true := by decide +kernel

/-- Slots `14080`–`14207` pass the check. -/
theorem b114k_chunk_110 : b114kCheckRange 14080 128 = true := by decide +kernel

/-- Slots `14208`–`14335` pass the check. -/
theorem b114k_chunk_111 : b114kCheckRange 14208 128 = true := by decide +kernel

/-- Slots `14336`–`14463` pass the check. -/
theorem b114k_chunk_112 : b114kCheckRange 14336 128 = true := by decide +kernel

/-- Slots `14464`–`14591` pass the check. -/
theorem b114k_chunk_113 : b114kCheckRange 14464 128 = true := by decide +kernel

/-- Slots `14592`–`14719` pass the check. -/
theorem b114k_chunk_114 : b114kCheckRange 14592 128 = true := by decide +kernel

/-- Slots `14720`–`14847` pass the check. -/
theorem b114k_chunk_115 : b114kCheckRange 14720 128 = true := by decide +kernel

/-- Slots `14848`–`14975` pass the check. -/
theorem b114k_chunk_116 : b114kCheckRange 14848 128 = true := by decide +kernel

/-- Slots `14976`–`15103` pass the check. -/
theorem b114k_chunk_117 : b114kCheckRange 14976 128 = true := by decide +kernel

/-- Slots `15104`–`15231` pass the check. -/
theorem b114k_chunk_118 : b114kCheckRange 15104 128 = true := by decide +kernel

/-- Slots `15232`–`15359` pass the check. -/
theorem b114k_chunk_119 : b114kCheckRange 15232 128 = true := by decide +kernel

/-- Slots `15360`–`15487` pass the check. -/
theorem b114k_chunk_120 : b114kCheckRange 15360 128 = true := by decide +kernel

/-- Slots `15488`–`15615` pass the check. -/
theorem b114k_chunk_121 : b114kCheckRange 15488 128 = true := by decide +kernel

/-- Slots `15616`–`15743` pass the check. -/
theorem b114k_chunk_122 : b114kCheckRange 15616 128 = true := by decide +kernel

/-- Slots `15744`–`15871` pass the check. -/
theorem b114k_chunk_123 : b114kCheckRange 15744 128 = true := by decide +kernel

/-- Slots `15872`–`15999` pass the check. -/
theorem b114k_chunk_124 : b114kCheckRange 15872 128 = true := by decide +kernel

/-- Slots `16000`–`16127` pass the check. -/
theorem b114k_chunk_125 : b114kCheckRange 16000 128 = true := by decide +kernel

/-- Slots `16128`–`16255` pass the check. -/
theorem b114k_chunk_126 : b114kCheckRange 16128 128 = true := by decide +kernel

/-- Slots `16256`–`16383` pass the check. -/
theorem b114k_chunk_127 : b114kCheckRange 16256 128 = true := by decide +kernel

/-- Slots `16384`–`16511` pass the check. -/
theorem b114k_chunk_128 : b114kCheckRange 16384 128 = true := by decide +kernel

/-- Slots `16512`–`16639` pass the check. -/
theorem b114k_chunk_129 : b114kCheckRange 16512 128 = true := by decide +kernel

/-- Slots `16640`–`16767` pass the check. -/
theorem b114k_chunk_130 : b114kCheckRange 16640 128 = true := by decide +kernel

end OR.PerfectInformation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercise 114.1 for every order of elimination (O&R §6.6, p. 114)

Osborne and Rubinstein, *A Course in Game Theory*, §6.6 (§6.6.2, forward induction), Exercise
114.1 (p. 114): player 1 may burn a dollar, then player 2 (having observed her choice) may burn
a dollar, then they play BoS. `IteratedDominance` gives one order of O&R's iterated elimination
of weakly dominated actions (claim 4.3 (d) of project 03, domination by MIXED strategies) in the
`8 × 16` reduced strategic form `b114U₁`, `b114U₂`. Here EVERY order is covered.

## Method

A state is a mask `s < 2 ^ 24` (`b114kState s`: bit `i < 8` is row `i`, bit `8 + j` column
`j`); the listed states (`B114kListed`) are the contents of the hash table of
`B114Certificate`, whose chunk theorems (kernel-checked by `decide +kernel`) say that every
listed state passes `b114kCheckState`. This module proves that check sound:
* an action passing its certificate (`b114kFree1`, `b114kFree2`) is a best reply to a belief
  with full support (`b114k_free1`, `b114k_free2`), hence not weakly dominated by any mixed
  strategy (`iwd_not_dom_row`, `iwd_not_dom_col`);
* so a stage of O&R's procedure from a listed state removes only actions in `b114kDMask`, and
  `b114kAllSub` lists every such removal (`b114k_allSub`, `b114k_step`); by induction every
  family of every chain is a listed state (`b114k_chain`), starting from the whole game;
* a terminal listed state has no failing action (else `b114kAnyPureDom` gives a remaining pure
  action that weakly dominates, `iwd_not_terminal`), so it is one of the six final states
  (`b114k_good`).

## Results

* `exercise_114_1_1_every_order`: every surviving family is one of six: rows `{3}` or `{2, 3}`
  times columns `{3}`, `{7}` or `{3, 7}`.
* `exercise_114_1_1_every_order_outcome`: in every one of them every remaining pair of reduced
  strategies has the outcome "nobody burns, then `(S, S)`".
-/

namespace OR.PerfectInformation

open OR.StrategicGames MWG.SimultaneousMoveGames OR.Rationalizability

/-! ### Folds of `Nat.rec` -/

/-- A conjunction fold of `Nat.rec` holds iff every term holds. -/
theorem b114k_rec_and (g : ℕ → Bool) (n : ℕ) :
    Nat.rec (motive := fun _ => Bool) true (fun y acc => acc && g y) n = true ↔
      ∀ y < n, g y = true := by
  induction n with
  | zero => exact ⟨fun _ y hy => absurd hy (Nat.not_lt_zero y), fun _ => rfl⟩
  | succ n ih =>
    rw [show Nat.rec (motive := fun _ => Bool) true (fun y acc => acc && g y) (n + 1) =
      (Nat.rec (motive := fun _ => Bool) true (fun y acc => acc && g y) n && g n) from rfl,
      Bool.and_eq_true, ih]
    refine ⟨fun h y hy => ?_, fun h => ⟨fun y hy => h y (by omega), h n (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hy with h' | rfl
    · exact h.1 y h'
    · exact h.2

/-- A disjunction fold of `Nat.rec` holds iff some term holds. -/
theorem b114k_rec_or (g : ℕ → Bool) (n : ℕ) :
    Nat.rec (motive := fun _ => Bool) false (fun j acc => acc || g j) n = true ↔
      ∃ j < n, g j = true := by
  induction n with
  | zero =>
    exact ⟨fun h => absurd (h : false = true) Bool.false_ne_true,
      fun ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    rw [show Nat.rec (motive := fun _ => Bool) false (fun j acc => acc || g j) (n + 1) =
      (Nat.rec (motive := fun _ => Bool) false (fun j acc => acc || g j) n || g n) from rfl,
      Bool.or_eq_true, ih]
    refine ⟨fun h => ?_, fun ⟨j, hj, hg⟩ => ?_⟩
    · rcases h with ⟨j, hj, hg⟩ | h
      · exact ⟨j, by omega, hg⟩
      · exact ⟨n, by omega, h⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h' | rfl
      · exact Or.inl ⟨j, h', hg⟩
      · exact Or.inr hg

/-- A sum fold of `Nat.rec` is a finite sum. -/
theorem b114k_rec_sum (f : ℕ → ℕ) (n : ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun c acc => acc + f c) n = ∑ c ∈ Finset.range n, f c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]

/-- The bits of `b114kMaskOf f n`. -/
theorem b114k_maskOf_testBit (f : ℕ → Bool) (n q : ℕ) :
    (b114kMaskOf f n).testBit q = (decide (q < n) && f q) := by
  induction n with
  | zero => simp [b114kMaskOf]
  | succ n ih =>
    rw [show b114kMaskOf f (n + 1) = b114kMaskOf f n ||| (if f n then 2 ^ n else 0) from rfl,
      Nat.testBit_or, ih]
    by_cases hq : q = n
    · subst hq
      cases f q <;> simp
    · have : decide (q < n + 1) = decide (q < n) := by
        simp only [decide_eq_decide]
        omega
      rw [this]
      cases f n <;> simp [Ne.symm hq]

/-! ### The tables -/

/-- Player 1's table plus one. -/
theorem b114k_P1_eq : ∀ (y : Fin 8) (c : Fin 16), (b114kP1 y c : ℤ) = b114U₁ y c + 1 := by
  decide +kernel

/-- Player 2's table plus one. -/
theorem b114k_P2_eq : ∀ (r : Fin 8) (z : Fin 16), (b114kP2 r z : ℤ) = b114U₂ r z + 1 := by
  decide +kernel

/-- Player 1's certificate weights are positive. -/
theorem b114k_W1_pos : ∀ (x : Fin 8) (c : Fin 16), 0 < b114kW1 x c := by
  decide +kernel

/-- Player 2's certificate weights are positive. -/
theorem b114k_W2_pos : ∀ (y : Fin 16) (r : Fin 8), 0 < b114kW2 y r := by
  decide +kernel

/-! ### States and certificates -/

/-- The state (remaining rows, remaining columns) of a mask: bit `i < 8` is row `i`, bit `8 + j`
is column `j`. -/
def b114kState (s : ℕ) : Finset (Fin 8) × Finset (Fin 16) :=
  (Finset.univ.filter (fun i : Fin 8 => s.testBit i = true),
    Finset.univ.filter (fun j : Fin 16 => s.testBit (8 + j) = true))

/-- The mask `s` is a state of the certified list (some slot of the hash table holds `s + 1`). -/
def B114kListed (s : ℕ) : Prop := ∃ i < 16384, b114kSlot i = s + 1

/-- Rows of a state. -/
theorem b114k_mem_state_one (s : ℕ) (x : Fin 8) :
    x ∈ (b114kState s).1 ↔ s.testBit x = true := by
  simp [b114kState]

/-- Columns of a state. -/
theorem b114k_mem_state_two (s : ℕ) (y : Fin 16) :
    y ∈ (b114kState s).2 ↔ s.testBit (8 + y) = true := by
  simp [b114kState]

/-- Row `y`'s weighted payoff against the certificate of row `x`, as a sum over the remaining
columns. -/
theorem b114k_wsum1 (s x y : ℕ) :
    b114kWSum1 s x y = ∑ c ∈ (b114kState s).2, b114kW1 x c * b114kP1 y c := by
  rw [show b114kWSum1 s x y = ∑ c ∈ Finset.range 16,
      (if s.testBit (8 + c) then b114kW1 x c * b114kP1 y c else 0) from
      b114k_rec_sum (fun c => if s.testBit (8 + c) then b114kW1 x c * b114kP1 y c else 0) 16,
    ← Fin.sum_univ_eq_sum_range
      (fun c => if s.testBit (8 + c) then b114kW1 x c * b114kP1 y c else 0) 16,
    b114kState, Finset.sum_filter]

/-- Column `z`'s weighted payoff against the certificate of column `y`, as a sum over the
remaining rows. -/
theorem b114k_wsum2 (s y z : ℕ) :
    b114kWSum2 s y z = ∑ r ∈ (b114kState s).1, b114kW2 y r * b114kP2 r z := by
  rw [show b114kWSum2 s y z = ∑ r ∈ Finset.range 8,
      (if s.testBit r then b114kW2 y r * b114kP2 r z else 0) from
      b114k_rec_sum (fun r => if s.testBit r then b114kW2 y r * b114kP2 r z else 0) 8,
    ← Fin.sum_univ_eq_sum_range
      (fun r => if s.testBit r then b114kW2 y r * b114kP2 r z else 0) 8,
    b114kState, Finset.sum_filter]

/-- A row passing its certificate is a best reply to a belief with full support. -/
theorem b114k_free1 (s : ℕ) (x : Fin 8) (h : b114kFree1 s x = true) :
    IwdRowFree b114U₁ (b114kState s) x (fun c => b114kW1 x c) := by
  refine ⟨fun c _ => b114k_W1_pos x c, fun y hy => ?_⟩
  have hall := (b114k_rec_and (fun y => !s.testBit y ||
    Nat.ble (b114kWSum1 s x y) (b114kWSum1 s x x)) 8).mp h y y.isLt
  simp only [(b114k_mem_state_one s y).mp hy, Bool.not_true, Bool.false_or,
    Nat.ble_eq] at hall
  rw [b114k_wsum1, b114k_wsum1] at hall
  have hz : ((∑ c ∈ (b114kState s).2, b114kW1 x c * b114kP1 y c : ℕ) : ℤ) ≤
      ((∑ c ∈ (b114kState s).2, b114kW1 x c * b114kP1 x c : ℕ) : ℤ) := by
    exact_mod_cast hall
  push_cast at hz
  simp only [b114k_P1_eq, mul_add, mul_one, Finset.sum_add_distrib] at hz
  linarith

/-- A column passing its certificate is a best reply to a belief with full support. -/
theorem b114k_free2 (s : ℕ) (y : Fin 16) (h : b114kFree2 s y = true) :
    IwdColFree b114U₂ (b114kState s) y (fun r => b114kW2 y r) := by
  refine ⟨fun r _ => b114k_W2_pos y r, fun z hz => ?_⟩
  have hall := (b114k_rec_and (fun z => !s.testBit (8 + z) ||
    Nat.ble (b114kWSum2 s y z) (b114kWSum2 s y y)) 16).mp h z z.isLt
  simp only [(b114k_mem_state_two s z).mp hz, Bool.not_true, Bool.false_or,
    Nat.ble_eq] at hall
  rw [b114k_wsum2, b114k_wsum2] at hall
  have hz' : ((∑ r ∈ (b114kState s).1, b114kW2 y r * b114kP2 r z : ℕ) : ℤ) ≤
      ((∑ r ∈ (b114kState s).1, b114kW2 y r * b114kP2 r y : ℕ) : ℤ) := by
    exact_mod_cast hall
  push_cast at hz'
  simp only [b114k_P2_eq, mul_add, mul_one, Finset.sum_add_distrib] at hz'
  linarith

/-- The bits of the mask of actions failing their certificate. -/
theorem b114k_dmask_testBit (s q : ℕ) :
    (b114kDMask s).testBit q = (decide (q < 24) && (s.testBit q &&
      !(if q < 8 then b114kFree1 s q else b114kFree2 s (q - 8)))) :=
  b114k_maskOf_testBit _ _ _

/-! ### The closure check -/

/-- Soundness of `b114kAllSub`: every mask `t` obtained from `cur` by clearing bits of `d` at
positions `pos, …, pos + k - 1` is found in the table. -/
theorem b114k_allSub (d k : ℕ) : ∀ pos cur, b114kAllSub d k pos cur = true → ∀ t : ℕ,
    (∀ q, t.testBit q = true → cur.testBit q = true) →
    (∀ q, cur.testBit q = true → t.testBit q = false →
      pos ≤ q ∧ q < pos + k ∧ d.testBit q = true) → b114kMem t = true := by
  induction k with
  | zero =>
    intro pos cur h t h1 h2
    have : t = cur := Nat.eq_of_testBit_eq fun q => by
      cases ht : t.testBit q
      · cases hc : cur.testBit q
        · rfl
        · have := h2 q hc ht
          omega
      · exact (h1 q ht).symm
    subst this
    exact h
  | succ k ih =>
    intro pos cur h t h1 h2
    have hu : b114kAllSub d (k + 1) pos cur = (if d.testBit pos then
        b114kAllSub d k (pos + 1) cur && b114kAllSub d k (pos + 1) (cur ^^^ 2 ^ pos)
      else b114kAllSub d k (pos + 1) cur) := rfl
    rw [hu] at h
    by_cases hsame : t.testBit pos = cur.testBit pos
    · have hk : b114kAllSub d k (pos + 1) cur = true := by
        split at h
        · exact (Bool.and_eq_true _ _).mp h |>.1
        · exact h
      refine ih (pos + 1) cur hk t h1 fun q hq ht => ?_
      obtain ⟨ha, hb, hc⟩ := h2 q hq ht
      have : q ≠ pos := by
        rintro rfl
        rw [hq, ht] at hsame
        exact absurd hsame (by decide)
      exact ⟨by omega, by omega, hc⟩
    · have hc : cur.testBit pos = true := by
        cases hcp : cur.testBit pos
        · cases htp : t.testBit pos
          · exact absurd (htp.trans hcp.symm) hsame
          · exact absurd (h1 pos htp) (by rw [hcp]; decide)
        · rfl
      have ht : t.testBit pos = false := by
        cases htp : t.testBit pos
        · rfl
        · exact absurd (htp.trans hc.symm) hsame
      have hd := (h2 pos hc ht).2.2
      simp only [hd, ↓reduceIte, Bool.and_eq_true] at h
      refine ih (pos + 1) (cur ^^^ 2 ^ pos) h.2 t (fun q hq => ?_) (fun q hq hq' => ?_)
      · have hqp : q ≠ pos := by
          rintro rfl
          rw [ht] at hq
          exact absurd hq (by decide)
        rw [Nat.testBit_xor, Nat.testBit_two_pow, h1 q hq]
        simp [Ne.symm hqp]
      · have hqp : q ≠ pos := by
          rintro rfl
          rw [Nat.testBit_xor, Nat.testBit_two_pow, hc] at hq
          simp at hq
        rw [Nat.testBit_xor, Nat.testBit_two_pow] at hq
        simp only [Ne.symm hqp, decide_false, Bool.xor_false] at hq
        obtain ⟨ha, hb, hc'⟩ := h2 q hq hq'
        exact ⟨by omega, by omega, hc'⟩

/-- A mask found in the table is listed. -/
theorem b114k_listed_of_mem (t : ℕ) (h : b114kMem t = true) : B114kListed t := by
  obtain ⟨j, -, hj⟩ := (b114k_rec_or (fun j =>
    b114kSlot ((((t * 2654435761) >>> 7) + j) % 16384) == t + 1) 12).mp h
  exact ⟨_, Nat.mod_lt _ (by norm_num), beq_iff_eq.mp hj⟩

/-- The slots of a checked range are empty or pass the check. -/
theorem b114k_range (a n : ℕ) (h : b114kCheckRange a n = true) : ∀ r < n,
    b114kSlot (a + r) = 0 ∨ b114kCheckState (b114kSlot (a + r) - 1) = true := by
  intro r hr
  have := (b114k_rec_and (fun i => b114kSlot (a + i) == 0 ||
    b114kCheckState (b114kSlot (a + i) - 1)) n).mp h r hr
  rwa [Bool.or_eq_true, beq_iff_eq] at this

/-- Every slot of the table is empty or passes the check (from the chunk theorems of
`B114Certificate`). -/
theorem b114k_slots (i : ℕ) (hi : i < 16384) :
    b114kSlot i = 0 ∨ b114kCheckState (b114kSlot i - 1) = true := by
  have key : ∀ k < 128, ∀ r < 128,
      b114kSlot (128 * k + r) = 0 ∨ b114kCheckState (b114kSlot (128 * k + r) - 1) = true := by
    intro k hk
    interval_cases k
    · exact b114k_range _ _ b114k_chunk_0
    · exact b114k_range _ _ b114k_chunk_1
    · exact b114k_range _ _ b114k_chunk_2
    · exact b114k_range _ _ b114k_chunk_3
    · exact b114k_range _ _ b114k_chunk_4
    · exact b114k_range _ _ b114k_chunk_5
    · exact b114k_range _ _ b114k_chunk_6
    · exact b114k_range _ _ b114k_chunk_7
    · exact b114k_range _ _ b114k_chunk_8
    · exact b114k_range _ _ b114k_chunk_9
    · exact b114k_range _ _ b114k_chunk_10
    · exact b114k_range _ _ b114k_chunk_11
    · exact b114k_range _ _ b114k_chunk_12
    · exact b114k_range _ _ b114k_chunk_13
    · exact b114k_range _ _ b114k_chunk_14
    · exact b114k_range _ _ b114k_chunk_15
    · exact b114k_range _ _ b114k_chunk_16
    · exact b114k_range _ _ b114k_chunk_17
    · exact b114k_range _ _ b114k_chunk_18
    · exact b114k_range _ _ b114k_chunk_19
    · exact b114k_range _ _ b114k_chunk_20
    · exact b114k_range _ _ b114k_chunk_21
    · exact b114k_range _ _ b114k_chunk_22
    · exact b114k_range _ _ b114k_chunk_23
    · exact b114k_range _ _ b114k_chunk_24
    · exact b114k_range _ _ b114k_chunk_25
    · exact b114k_range _ _ b114k_chunk_26
    · exact b114k_range _ _ b114k_chunk_27
    · exact b114k_range _ _ b114k_chunk_28
    · exact b114k_range _ _ b114k_chunk_29
    · exact b114k_range _ _ b114k_chunk_30
    · exact b114k_range _ _ b114k_chunk_31
    · exact b114k_range _ _ b114k_chunk_32
    · exact b114k_range _ _ b114k_chunk_33
    · exact b114k_range _ _ b114k_chunk_34
    · exact b114k_range _ _ b114k_chunk_35
    · exact b114k_range _ _ b114k_chunk_36
    · exact b114k_range _ _ b114k_chunk_37
    · exact b114k_range _ _ b114k_chunk_38
    · exact b114k_range _ _ b114k_chunk_39
    · exact b114k_range _ _ b114k_chunk_40
    · exact b114k_range _ _ b114k_chunk_41
    · exact b114k_range _ _ b114k_chunk_42
    · exact b114k_range _ _ b114k_chunk_43
    · exact b114k_range _ _ b114k_chunk_44
    · exact b114k_range _ _ b114k_chunk_45
    · exact b114k_range _ _ b114k_chunk_46
    · exact b114k_range _ _ b114k_chunk_47
    · exact b114k_range _ _ b114k_chunk_48
    · exact b114k_range _ _ b114k_chunk_49
    · exact b114k_range _ _ b114k_chunk_50
    · exact b114k_range _ _ b114k_chunk_51
    · exact b114k_range _ _ b114k_chunk_52
    · exact b114k_range _ _ b114k_chunk_53
    · exact b114k_range _ _ b114k_chunk_54
    · exact b114k_range _ _ b114k_chunk_55
    · exact b114k_range _ _ b114k_chunk_56
    · exact b114k_range _ _ b114k_chunk_57
    · exact b114k_range _ _ b114k_chunk_58
    · exact b114k_range _ _ b114k_chunk_59
    · exact b114k_range _ _ b114k_chunk_60
    · exact b114k_range _ _ b114k_chunk_61
    · exact b114k_range _ _ b114k_chunk_62
    · exact b114k_range _ _ b114k_chunk_63
    · exact b114k_range _ _ b114k_chunk_64
    · exact b114k_range _ _ b114k_chunk_65
    · exact b114k_range _ _ b114k_chunk_66
    · exact b114k_range _ _ b114k_chunk_67
    · exact b114k_range _ _ b114k_chunk_68
    · exact b114k_range _ _ b114k_chunk_69
    · exact b114k_range _ _ b114k_chunk_70
    · exact b114k_range _ _ b114k_chunk_71
    · exact b114k_range _ _ b114k_chunk_72
    · exact b114k_range _ _ b114k_chunk_73
    · exact b114k_range _ _ b114k_chunk_74
    · exact b114k_range _ _ b114k_chunk_75
    · exact b114k_range _ _ b114k_chunk_76
    · exact b114k_range _ _ b114k_chunk_77
    · exact b114k_range _ _ b114k_chunk_78
    · exact b114k_range _ _ b114k_chunk_79
    · exact b114k_range _ _ b114k_chunk_80
    · exact b114k_range _ _ b114k_chunk_81
    · exact b114k_range _ _ b114k_chunk_82
    · exact b114k_range _ _ b114k_chunk_83
    · exact b114k_range _ _ b114k_chunk_84
    · exact b114k_range _ _ b114k_chunk_85
    · exact b114k_range _ _ b114k_chunk_86
    · exact b114k_range _ _ b114k_chunk_87
    · exact b114k_range _ _ b114k_chunk_88
    · exact b114k_range _ _ b114k_chunk_89
    · exact b114k_range _ _ b114k_chunk_90
    · exact b114k_range _ _ b114k_chunk_91
    · exact b114k_range _ _ b114k_chunk_92
    · exact b114k_range _ _ b114k_chunk_93
    · exact b114k_range _ _ b114k_chunk_94
    · exact b114k_range _ _ b114k_chunk_95
    · exact b114k_range _ _ b114k_chunk_96
    · exact b114k_range _ _ b114k_chunk_97
    · exact b114k_range _ _ b114k_chunk_98
    · exact b114k_range _ _ b114k_chunk_99
    · exact b114k_range _ _ b114k_chunk_100
    · exact b114k_range _ _ b114k_chunk_101
    · exact b114k_range _ _ b114k_chunk_102
    · exact b114k_range _ _ b114k_chunk_103
    · exact b114k_range _ _ b114k_chunk_104
    · exact b114k_range _ _ b114k_chunk_105
    · exact b114k_range _ _ b114k_chunk_106
    · exact b114k_range _ _ b114k_chunk_107
    · exact b114k_range _ _ b114k_chunk_108
    · exact b114k_range _ _ b114k_chunk_109
    · exact b114k_range _ _ b114k_chunk_110
    · exact b114k_range _ _ b114k_chunk_111
    · exact b114k_range _ _ b114k_chunk_112
    · exact b114k_range _ _ b114k_chunk_113
    · exact b114k_range _ _ b114k_chunk_114
    · exact b114k_range _ _ b114k_chunk_115
    · exact b114k_range _ _ b114k_chunk_116
    · exact b114k_range _ _ b114k_chunk_117
    · exact b114k_range _ _ b114k_chunk_118
    · exact b114k_range _ _ b114k_chunk_119
    · exact b114k_range _ _ b114k_chunk_120
    · exact b114k_range _ _ b114k_chunk_121
    · exact b114k_range _ _ b114k_chunk_122
    · exact b114k_range _ _ b114k_chunk_123
    · exact b114k_range _ _ b114k_chunk_124
    · exact b114k_range _ _ b114k_chunk_125
    · exact b114k_range _ _ b114k_chunk_126
    · exact b114k_range _ _ b114k_chunk_127
  have := key (i / 128) (by omega) (i % 128) (Nat.mod_lt _ (by norm_num))
  rwa [Nat.div_add_mod] at this

/-- Every listed state passes the check. -/
theorem b114k_listed_check (s : ℕ) (h : B114kListed s) : b114kCheckState s = true := by
  obtain ⟨i, hi, hs⟩ := h
  rcases b114k_slots i hi with h0 | h1
  · omega
  · rwa [hs, Nat.add_sub_cancel] at h1

/-! ### One stage of O&R's procedure from a listed state -/

/-- From a listed state, every stage of O&R's iterated elimination of weakly dominated actions
(domination by mixed strategies, any set of actions removed) leads to a listed state. -/
theorem b114k_step (s : ℕ) (hs : B114kListed s) (Y : (j : Fin 2) → Set (S2 8 16 j))
    (h : IsIEWDAStep (iwdGame b114U₁ b114U₂) (iwdFam (b114kState s)) Y) :
    ∃ s', B114kListed s' ∧ Y = iwdFam (b114kState s') := by
  classical
  have hc := b114k_listed_check s hs
  unfold b114kCheckState at hc
  simp only [Bool.and_eq_true, Nat.blt_eq] at hc
  obtain ⟨⟨hlt, hall⟩, -⟩ := hc
  obtain ⟨hsub, hdom⟩ := h
  let f : ℕ → Bool := fun q => if hq : q < 8 then decide ((⟨q, hq⟩ : Fin 8) ∈ Y 0) else
    if hq' : q - 8 < 16 then decide ((⟨q - 8, hq'⟩ : Fin 16) ∈ Y 1) else false
  have ht : ∀ q, (b114kMaskOf f 24).testBit q = (decide (q < 24) && f q) :=
    fun q => b114k_maskOf_testBit f 24 q
  have hs24 : ∀ q, 24 ≤ q → s.testBit q = false := fun q hq =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hq)))
  have hrow : ∀ x : Fin 8, x ∈ Y 0 ↔ (b114kMaskOf f 24).testBit x = true := by
    intro x
    rw [ht]
    have hx8 : (x : ℕ) < 8 := x.isLt
    have hx24 : (x : ℕ) < 24 := by omega
    simp [f, hx8, hx24]
  have hcol : ∀ y : Fin 16, y ∈ Y 1 ↔ (b114kMaskOf f 24).testBit (8 + y) = true := by
    intro y
    rw [ht]
    have hy8 : ¬(8 + (y : ℕ) < 8) := by omega
    have hy24 : 8 + (y : ℕ) < 24 := by omega
    simp [f, hy8, hy24]
  refine ⟨b114kMaskOf f 24, b114k_listed_of_mem _
    (b114k_allSub _ 24 0 s hall _ (fun q hq => ?_) (fun q hq hq' => ?_)), ?_⟩
  · have hq24 : q < 24 := by
      rw [ht] at hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      exact hq.1
    by_cases h8 : q < 8
    · have hm := hsub 0 ((hrow ⟨q, h8⟩).mpr hq)
      exact (b114k_mem_state_one s ⟨q, h8⟩).mp ((mem_iwdFam_zero _ _).mp hm)
    · have hm := hsub 1 ((hcol ⟨q - 8, by omega⟩).mpr (by
        rw [show 8 + (q - 8) = q by omega]
        exact hq))
      have := (b114k_mem_state_two s ⟨q - 8, by omega⟩).mp ((mem_iwdFam_one _ _).mp hm)
      rwa [show 8 + (q - 8) = q by omega] at this
  · have hq24 : q < 24 := by
      by_contra hn
      rw [hs24 q (by omega)] at hq
      exact absurd hq (by decide)
    refine ⟨Nat.zero_le _, by omega, ?_⟩
    rw [b114k_dmask_testBit]
    by_cases h8 : q < 8
    · have hxY : (⟨q, h8⟩ : Fin 8) ∉ Y 0 := by
        rw [hrow]
        simp only [hq', Bool.false_eq_true, not_false_eq_true]
      have hxX : (⟨q, h8⟩ : Fin 8) ∈ iwdFam (b114kState s) 0 :=
        (mem_iwdFam_zero _ _).mpr ((b114k_mem_state_one s ⟨q, h8⟩).mpr hq)
      have hfree : b114kFree1 s q = false := by
        cases hF : b114kFree1 s q
        · rfl
        · exact absurd (hdom 0 _ hxX hxY)
            (iwd_not_dom_row _ _ _ _ _ (b114k_free1 s ⟨q, h8⟩ hF))
      simp [hq24, hq, h8, hfree]
    · have hq8 : 8 + (q - 8) = q := by omega
      have hyY : (⟨q - 8, by omega⟩ : Fin 16) ∉ Y 1 := by
        rw [hcol]
        simp only [hq8, hq', Bool.false_eq_true, not_false_eq_true]
      have hyX : (⟨q - 8, by omega⟩ : Fin 16) ∈ iwdFam (b114kState s) 1 :=
        (mem_iwdFam_one _ _).mpr ((b114k_mem_state_two s ⟨q - 8, by omega⟩).mpr (by
          simp only [hq8]
          exact hq))
      have hfree : b114kFree2 s (q - 8) = false := by
        cases hF : b114kFree2 s (q - 8)
        · rfl
        · exact absurd (hdom 1 _ hyX hyY)
            (iwd_not_dom_col _ _ _ _ _ (b114k_free2 s ⟨q - 8, by omega⟩ hF))
      simp [hq24, hq, h8, hfree]
  · refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · ext x
      exact (hrow x).trans ((b114k_mem_state_one _ x).symm.trans (mem_iwdFam_zero _ x).symm)
    · ext y
      exact (hcol y).trans ((b114k_mem_state_two _ y).symm.trans (mem_iwdFam_one _ y).symm)

/-- The whole game is the listed state `2 ^ 24 - 1`. -/
theorem b114k_full_listed : B114kListed 16777215 ∧
    b114kState 16777215 = (Finset.univ, Finset.univ) :=
  ⟨⟨4367, by norm_num, b114k_full_slot⟩, by decide⟩

/-- Every family of every chain of O&R's iterated elimination of weakly dominated actions in the
game of Exercise 114.1 is the family of a listed state. -/
theorem b114k_chain {T : ℕ} {Xs : ℕ → (j : Fin 2) → Set (S2 8 16 j)}
    (hc : IsIEWDAChain (iwdGame b114U₁ b114U₂) T Xs) :
    ∀ t ≤ T, ∃ s, B114kListed s ∧ Xs t = iwdFam (b114kState s) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨16777215, b114k_full_listed.1, funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
    · rw [hc.start 0, b114k_full_listed.2]
      exact Finset.coe_univ.symm
    · rw [hc.start 1, b114k_full_listed.2]
      exact Finset.coe_univ.symm
  | succ t ih =>
    intro ht
    obtain ⟨s, hs, hXt⟩ := ih (by omega)
    have hst := hc.step t (by omega)
    rw [hXt] at hst
    exact b114k_step s hs _ hst

/-! ### The terminal states -/

/-- Pure domination between rows, from the checker. -/
theorem b114k_pdom1 (s : ℕ) (x y : Fin 8) (h : b114kPDom1 s x y = true) :
    x ∈ (b114kState s).1 ∧ IwdRowDom b114U₁ (b114kState s).1 (b114kState s).2 x := by
  unfold b114kPDom1 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hx, hy⟩, hle⟩, hlt⟩ := h
  refine ⟨(b114k_mem_state_one s x).mpr hx, y, (b114k_mem_state_one s y).mpr hy,
    fun c hc => ?_, ?_⟩
  · have h1 := (b114k_rec_and (fun c => !s.testBit (8 + c) ||
      Nat.ble (b114kP1 x c) (b114kP1 y c)) 16).mp hle c c.isLt
    simp only [(b114k_mem_state_two s c).mp hc, Bool.not_true, Bool.false_or,
      Nat.ble_eq] at h1
    have h2 : (b114kP1 x c : ℤ) ≤ b114kP1 y c := by exact_mod_cast h1
    rw [b114k_P1_eq, b114k_P1_eq] at h2
    linarith
  · obtain ⟨c, hc, h1⟩ := (b114k_rec_or (fun c => s.testBit (8 + c) &&
      Nat.blt (b114kP1 x c) (b114kP1 y c)) 16).mp hlt
    simp only [Bool.and_eq_true, Nat.blt_eq] at h1
    refine ⟨⟨c, hc⟩, (b114k_mem_state_two s ⟨c, hc⟩).mpr h1.1, ?_⟩
    have h2 : (b114kP1 x c : ℤ) < b114kP1 y c := by exact_mod_cast h1.2
    rw [show c = ((⟨c, hc⟩ : Fin 16) : ℕ) from rfl, b114k_P1_eq, b114k_P1_eq] at h2
    linarith

/-- Pure domination between columns, from the checker. -/
theorem b114k_pdom2 (s : ℕ) (y z : Fin 16) (h : b114kPDom2 s y z = true) :
    y ∈ (b114kState s).2 ∧ IwdColDom b114U₂ (b114kState s).1 (b114kState s).2 y := by
  unfold b114kPDom2 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hy, hz⟩, hle⟩, hlt⟩ := h
  refine ⟨(b114k_mem_state_two s y).mpr hy, z, (b114k_mem_state_two s z).mpr hz,
    fun r hr => ?_, ?_⟩
  · have h1 := (b114k_rec_and (fun r => !s.testBit r ||
      Nat.ble (b114kP2 r y) (b114kP2 r z)) 8).mp hle r r.isLt
    simp only [(b114k_mem_state_one s r).mp hr, Bool.not_true, Bool.false_or,
      Nat.ble_eq] at h1
    have h2 : (b114kP2 r y : ℤ) ≤ b114kP2 r z := by exact_mod_cast h1
    rw [b114k_P2_eq, b114k_P2_eq] at h2
    linarith
  · obtain ⟨r, hr, h1⟩ := (b114k_rec_or (fun r => s.testBit r &&
      Nat.blt (b114kP2 r y) (b114kP2 r z)) 8).mp hlt
    simp only [Bool.and_eq_true, Nat.blt_eq] at h1
    refine ⟨⟨r, hr⟩, (b114k_mem_state_one s ⟨r, hr⟩).mpr h1.1, ?_⟩
    have h2 : (b114kP2 r y : ℤ) < b114kP2 r z := by exact_mod_cast h1.2
    rw [show r = ((⟨r, hr⟩ : Fin 8) : ℕ) from rfl, b114k_P2_eq, b114k_P2_eq] at h2
    linarith

/-- A listed state that is terminal for O&R's procedure is one of the six final states. -/
theorem b114k_good (s : ℕ) (hs : B114kListed s)
    (hT : IsIEWDATerminal (iwdGame b114U₁ b114U₂) (iwdFam (b114kState s))) :
    b114kGood s = true := by
  have hc := b114k_listed_check s hs
  unfold b114kCheckState at hc
  rw [Bool.and_eq_true] at hc
  have h3 := hc.2
  split at h3
  · exact h3
  · exfalso
    unfold b114kAnyPureDom at h3
    rw [Bool.or_eq_true] at h3
    rcases h3 with h | h
    · obtain ⟨x, hx, h'⟩ := (b114k_rec_or (fun x =>
        Nat.rec (motive := fun _ => Bool) false (fun y acc' => acc' || b114kPDom1 s x y) 8)
          8).mp h
      obtain ⟨y, hy, h''⟩ := (b114k_rec_or (fun y => b114kPDom1 s x y) 8).mp h'
      obtain ⟨hxm, hd⟩ := b114k_pdom1 s ⟨x, hx⟩ ⟨y, hy⟩ h''
      exact iwd_not_terminal _ _ _ (Or.inl ⟨_, Finset.mem_filter.mpr ⟨hxm, hd⟩⟩) hT
    · obtain ⟨y, hy, h'⟩ := (b114k_rec_or (fun y =>
        Nat.rec (motive := fun _ => Bool) false (fun z acc' => acc' || b114kPDom2 s y z) 16)
          16).mp h
      obtain ⟨z, hz, h''⟩ := (b114k_rec_or (fun z => b114kPDom2 s y z) 16).mp h'
      obtain ⟨hym, hd⟩ := b114k_pdom2 s ⟨y, hy⟩ ⟨z, hz⟩ h''
      exact iwd_not_terminal _ _ _ (Or.inr ⟨_, Finset.mem_filter.mpr ⟨hym, hd⟩⟩) hT

/-- The six final states. -/
theorem b114k_good_cases (s : ℕ) (h : b114kGood s = true) :
    s = 2056 ∨ s = 2060 ∨ s = 32776 ∨ s = 32780 ∨ s = 34824 ∨ s = 34828 := by
  simp only [b114kGood, Bool.or_eq_true, beq_iff_eq] at h
  omega

/-- **Exercise 114.1** (O&R, p. 114), first part, every order. In the `8 × 16` reduced
strategic form of the game in which player 1 may burn a dollar, then player 2 may burn a dollar,
and then they play BoS, EVERY order of O&R's iterated elimination of weakly dominated actions
(claim 4.3 (d): domination by mixed strategies, any set of weakly dominated actions removed at
each stage) ends at one of six families: player 1 keeps `{(0, S, S)}` or also `(0, S, B)` (rows
`3`, `2`), player 2 keeps `(0, 1, S, S)`, `(0, 0, S, S)` or both (columns `7`, `3`). -/
theorem exercise_114_1_1_every_order {X : (j : Fin 2) → Set (S2 8 16 j)}
    (hX : SurvivesIEWDAFamily (iwdGame b114U₁ b114U₂) X) :
    ∃ P ∈ ([({3}, {3}), ({3}, {7}), ({3}, {3, 7}), ({2, 3}, {3}), ({2, 3}, {7}),
      ({2, 3}, {3, 7})] : List (Finset (Fin 8) × Finset (Fin 16))), X = iwdFam P := by
  obtain ⟨T, Xs, hc, rfl⟩ := hX
  obtain ⟨s, hs, hXs⟩ := b114k_chain hc T le_rfl
  have hT := hc.terminal
  rw [hXs] at hT ⊢
  rcases b114k_good_cases s (b114k_good s hs hT) with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨({3}, {3}), by decide, congrArg iwdFam (by decide)⟩
  · exact ⟨({2, 3}, {3}), by decide, congrArg iwdFam (by decide)⟩
  · exact ⟨({3}, {7}), by decide, congrArg iwdFam (by decide)⟩
  · exact ⟨({2, 3}, {7}), by decide, congrArg iwdFam (by decide)⟩
  · exact ⟨({3}, {3, 7}), by decide, congrArg iwdFam (by decide)⟩
  · exact ⟨({2, 3}, {3, 7}), by decide, congrArg iwdFam (by decide)⟩

/-- **Exercise 114.1** (O&R, p. 114), first part, every order: the outcome. Whatever the order
of O&R's iterated elimination of weakly dominated actions, every pair of remaining reduced
strategies has the outcome "nobody burns, then `(S, S)`" (payoffs `(1, 3)`). -/
theorem exercise_114_1_1_every_order_outcome {X : (j : Fin 2) → Set (S2 8 16 j)}
    (hX : SurvivesIEWDAFamily (iwdGame b114U₁ b114U₂) X) (b₁ x₀ x₁ c₀ c₁ y₀ y₁ : Bool)
    (h₁ : b114Row b₁ x₀ x₁ ∈ X 0) (h₂ : b114Col c₀ c₁ y₀ y₁ ∈ X 1) :
    b114Outcome b₁ x₀ x₁ c₀ c₁ y₀ y₁ = (false, false, (false, false)) := by
  obtain ⟨P, hP, rfl⟩ := exercise_114_1_1_every_order hX
  have key : ∀ P ∈ ([({3}, {3}), ({3}, {7}), ({3}, {3, 7}), ({2, 3}, {3}), ({2, 3}, {7}),
      ({2, 3}, {3, 7})] : List (Finset (Fin 8) × Finset (Fin 16))),
      ∀ b₁ x₀ x₁ c₀ c₁ y₀ y₁, b114Row b₁ x₀ x₁ ∈ P.1 → b114Col c₀ c₁ y₀ y₁ ∈ P.2 →
        b114Outcome b₁ x₀ x₁ c₀ c₁ y₀ y₁ = (false, false, (false, false)) := by
    decide
  exact key P hP b₁ x₀ x₁ c₀ c₁ y₀ y₁ ((mem_iwdFam_zero P _).mp h₁) ((mem_iwdFam_one P _).mp h₂)

end OR.PerfectInformation

set_option linter.style.longLine false
#print axioms OR.PerfectInformation.ActionSeq
#print axioms OR.PerfectInformation.seqPrefix
#print axioms OR.PerfectInformation.length_seqPrefix
#print axioms OR.PerfectInformation.seqPrefix_zero
#print axioms OR.PerfectInformation.seqPrefix_succ
#print axioms OR.PerfectInformation.getElem_opt_seqPrefix
#print axioms OR.PerfectInformation.take_seqPrefix
#print axioms OR.PerfectInformation.seqPrefix_prefix
#print axioms OR.PerfectInformation.seqPrefix_injective
#print axioms OR.PerfectInformation.prependSeq
#print axioms OR.PerfectInformation.seqPrefix_prependSeq
#print axioms OR.PerfectInformation.prependSeq_append
#print axioms OR.PerfectInformation.IsSeqPrefix
#print axioms OR.PerfectInformation.isSeqPrefix_inl
#print axioms OR.PerfectInformation.isSeqPrefix_inr
#print axioms OR.PerfectInformation.isSeqPrefix_seqPrefix
#print axioms OR.PerfectInformation.IsSeqPrefix.of_prefix
#print axioms OR.PerfectInformation.IsSeqPrefix.eq_of_length
#print axioms OR.PerfectInformation.embedSeq
#print axioms OR.PerfectInformation.embedSeq_append
#print axioms OR.PerfectInformation.embedSeq_nil
#print axioms OR.PerfectInformation.isSeqPrefix_embedSeq
#print axioms OR.PerfectInformation.ExtensiveGameForm
#print axioms OR.PerfectInformation.ExtensiveGameForm.mk
#print axioms OR.PerfectInformation.ExtensiveGameForm.H
#print axioms OR.PerfectInformation.ExtensiveGameForm.nil_mem
#print axioms OR.PerfectInformation.ExtensiveGameForm.mem_of_append_mem
#print axioms OR.PerfectInformation.ExtensiveGameForm.player
#print axioms OR.PerfectInformation.ExtensiveGameForm.mem_of_prefix_mem
#print axioms OR.PerfectInformation.ExtensiveGameForm.IsInfiniteHistory
#print axioms OR.PerfectInformation.ExtensiveGameForm.IsHistory
#print axioms OR.PerfectInformation.ExtensiveGameForm.histories
#print axioms OR.PerfectInformation.ExtensiveGameForm.actionSet
#print axioms OR.PerfectInformation.ExtensiveGameForm.mem_actionSet
#print axioms OR.PerfectInformation.ExtensiveGameForm.IsNonterminal
#print axioms OR.PerfectInformation.ExtensiveGameForm.isNonterminal_iff
#print axioms OR.PerfectInformation.ExtensiveGameForm.IsFiniteTerminal
#print axioms OR.PerfectInformation.ExtensiveGameForm.IsTerminal
#print axioms OR.PerfectInformation.ExtensiveGameForm.isTerminal_inl
#print axioms OR.PerfectInformation.ExtensiveGameForm.isTerminal_inr
#print axioms OR.PerfectInformation.ExtensiveGameForm.isHistory_of_isTerminal
#print axioms OR.PerfectInformation.ExtensiveGameForm.Terminal
#print axioms OR.PerfectInformation.ExtensiveGameForm.IsFinite
#print axioms OR.PerfectInformation.ExtensiveGameForm.HasFiniteHorizon
#print axioms OR.PerfectInformation.ExtensiveGameForm.mem_of_isSeqPrefix
#print axioms OR.PerfectInformation.ExtensiveGameForm.IsHistorySet
#print axioms OR.PerfectInformation.ExtensiveGameForm.histories_isHistorySet
#print axioms OR.PerfectInformation.definition_89_1
#print axioms OR.PerfectInformation.ExtensiveGameForm.isFinite_iff
#print axioms OR.PerfectInformation.ExtensiveGameForm.hasFiniteHorizon_of_isFinite
#print axioms OR.PerfectInformation.ExtensiveGameForm.not_isInfiniteHistory_of_hasFiniteHorizon
#print axioms OR.PerfectInformation.ExtensiveGameForm.claim_6_1_b
#print axioms OR.PerfectInformation.ExtensiveGameForm.claim_6_1_c
#print axioms OR.PerfectInformation.ExtensiveGameForm.claim_6_1_d
#print axioms OR.PerfectInformation.horizonGapForm
#print axioms OR.PerfectInformation.claim_6_1_b_horizon_gap
#print axioms OR.PerfectInformation.ExtensiveGame
#print axioms OR.PerfectInformation.ExtensiveGame.mk
#print axioms OR.PerfectInformation.ExtensiveGame.form
#print axioms OR.PerfectInformation.ExtensiveGame.pref
#print axioms OR.PerfectInformation.ExtensiveGame.isPreference
#print axioms OR.PerfectInformation.ExtensiveGame.ofPayoff
#print axioms OR.PerfectInformation.ExtensiveGame.IsPayoffRep
#print axioms OR.PerfectInformation.ExtensiveGame.ofPayoff_isPayoffRep
#print axioms OR.PerfectInformation.ExtensiveGame.exists_isPayoffRep
#print axioms OR.PerfectInformation.ExtensiveGameForm.finite_terminal
#print axioms OR.PerfectInformation.claim_6_1_e
#print axioms OR.PerfectInformation.ExtensiveGameForm.Strategy
#print axioms OR.PerfectInformation.ExtensiveGameForm.definition_92_1
#print axioms OR.PerfectInformation.ExtensiveGameForm.strategy_congr
#print axioms OR.PerfectInformation.ExtensiveGameForm.act
#print axioms OR.PerfectInformation.ExtensiveGameForm.act_mem
#print axioms OR.PerfectInformation.ExtensiveGameForm.step
#print axioms OR.PerfectInformation.ExtensiveGameForm.step_of_isNonterminal
#print axioms OR.PerfectInformation.ExtensiveGameForm.step_of_not_isNonterminal
#print axioms OR.PerfectInformation.ExtensiveGameForm.prefix_step
#print axioms OR.PerfectInformation.ExtensiveGameForm.step_mem
#print axioms OR.PerfectInformation.ExtensiveGameForm.playFrom
#print axioms OR.PerfectInformation.ExtensiveGameForm.playFrom_zero
#print axioms OR.PerfectInformation.ExtensiveGameForm.playFrom_succ
#print axioms OR.PerfectInformation.ExtensiveGameForm.playFrom_add
#print axioms OR.PerfectInformation.ExtensiveGameForm.playFrom_mem
#print axioms OR.PerfectInformation.ExtensiveGameForm.playFrom_prefix
#print axioms OR.PerfectInformation.ExtensiveGameForm.playFrom_stable
#print axioms OR.PerfectInformation.ExtensiveGameForm.length_playFrom
#print axioms OR.PerfectInformation.ExtensiveGameForm.Reaches
#print axioms OR.PerfectInformation.ExtensiveGameForm.eq_inl_of_reaches
#print axioms OR.PerfectInformation.ExtensiveGameForm.exists_eq_inr_of_reaches
#print axioms OR.PerfectInformation.ExtensiveGameForm.reaches_unique
#print axioms OR.PerfectInformation.ExtensiveGameForm.exists_reaches
#print axioms OR.PerfectInformation.ExtensiveGameForm.outcomeFrom
#print axioms OR.PerfectInformation.ExtensiveGameForm.reaches_outcomeFrom
#print axioms OR.PerfectInformation.ExtensiveGameForm.outcomeFrom_eq_iff
#print axioms OR.PerfectInformation.ExtensiveGameForm.outcomeFrom_congr
#print axioms OR.PerfectInformation.ExtensiveGameForm.outcomeFrom_playFrom
#print axioms OR.PerfectInformation.ExtensiveGameForm.outcomeFrom_eq_of_playFrom_eq
#print axioms OR.PerfectInformation.ExtensiveGameForm.outcome
#print axioms OR.PerfectInformation.ExtensiveGameForm.IsOutcome
#print axioms OR.PerfectInformation.ExtensiveGameForm.exists_act_eq
#print axioms OR.PerfectInformation.ExtensiveGameForm.playFrom_nil_eq_of_isSeqPrefix
#print axioms OR.PerfectInformation.ExtensiveGameForm.isOutcome_iff_reaches
#print axioms OR.PerfectInformation.ExtensiveGameForm.claim_6_1_j
#print axioms OR.PerfectInformation.ExtensiveGameForm.definition_93_1_outcome
#print axioms OR.PerfectInformation.ExtensiveGame.strategicForm
#print axioms OR.PerfectInformation.ExtensiveGame.definition_94_1
#print axioms OR.PerfectInformation.ExtensiveGame.IsPayoffRep.strategicForm
#print axioms OR.PerfectInformation.ExtensiveGame.IsNashEquilibrium
#print axioms OR.PerfectInformation.ExtensiveGame.claim_6_1_l
#print axioms OR.PerfectInformation.ExtensiveGame.definition_93_1
#print axioms OR.PerfectInformation.ExtensiveGameForm.subform
#print axioms OR.PerfectInformation.ExtensiveGameForm.mem_subform
#print axioms OR.PerfectInformation.ExtensiveGameForm.player_subform
#print axioms OR.PerfectInformation.ExtensiveGameForm.isNonterminal_subform
#print axioms OR.PerfectInformation.ExtensiveGameForm.isTerminal_subform
#print axioms OR.PerfectInformation.ExtensiveGameForm.subform_nil
#print axioms OR.PerfectInformation.ExtensiveGameForm.subform_subform
#print axioms OR.PerfectInformation.ExtensiveGameForm.embed
#print axioms OR.PerfectInformation.ExtensiveGameForm.restrict
#print axioms OR.PerfectInformation.ExtensiveGameForm.restrictProfile
#print axioms OR.PerfectInformation.ExtensiveGameForm.extend
#print axioms OR.PerfectInformation.ExtensiveGameForm.restrict_extend
#print axioms OR.PerfectInformation.ExtensiveGameForm.extend_restrict
#print axioms OR.PerfectInformation.ExtensiveGameForm.act_restrictProfile
#print axioms OR.PerfectInformation.ExtensiveGameForm.step_append
#print axioms OR.PerfectInformation.ExtensiveGameForm.playFrom_append
#print axioms OR.PerfectInformation.ExtensiveGameForm.outcomeFrom_eq_embed
#print axioms OR.PerfectInformation.ExtensiveGameForm.claim_6_2_a
#print axioms OR.PerfectInformation.ExtensiveGame.subgame
#print axioms OR.PerfectInformation.ExtensiveGame.definition_97_1
#print axioms OR.PerfectInformation.ExtensiveGame.subgame_subgame
#print axioms OR.PerfectInformation.ExtensiveGame.IsSubgamePerfect
#print axioms OR.PerfectInformation.ExtensiveGame.definition_97_2
#print axioms OR.PerfectInformation.ExtensiveGame.isSubgamePerfect_iff_outcomeFrom
#print axioms OR.PerfectInformation.ExtensiveGame.pref_outcomeFrom_of_isSubgamePerfect
#print axioms OR.PerfectInformation.ExtensiveGame.claim_6_2_b
#print axioms OR.PerfectInformation.ExtensiveGame.IsSubgamePerfect.isNashEquilibrium
#print axioms OR.PerfectInformation.oneMoveForm
#print axioms OR.PerfectInformation.oneMoveForm_isNonterminal
#print axioms OR.PerfectInformation.oneMoveGame
#print axioms OR.PerfectInformation.oneMoveChooseTrue
#print axioms OR.PerfectInformation.oneMoveGame_isSubgamePerfect
#print axioms OR.PerfectInformation.ExtensiveGameForm.ofList
#print axioms OR.PerfectInformation.ExtensiveGameForm.mem_ofList
#print axioms OR.PerfectInformation.ExtensiveGameForm.ofList_isFinite
#print axioms OR.PerfectInformation.ExtensiveGameForm.ofChoice
#print axioms OR.PerfectInformation.ExtensiveGameForm.strategy_ext
#print axioms OR.PerfectInformation.ExtensiveGameForm.outcomeFrom_of_isFiniteTerminal
#print axioms OR.PerfectInformation.ExtensiveGameForm.outcome_eq_of_playFrom
#print axioms OR.PerfectInformation.ExtensiveGameForm.outcome_eq_of_isOutcome
#print axioms OR.PerfectInformation.ExtensiveGameForm.exists_first_divergence
#print axioms OR.PerfectInformation.ExtensiveGameForm.IsConsistent
#print axioms OR.PerfectInformation.ExtensiveGameForm.IsConsistent.of_prefix
#print axioms OR.PerfectInformation.ExtensiveGameForm.isConsistent_nil
#print axioms OR.PerfectInformation.ExtensiveGameForm.isConsistent_append_singleton
#print axioms OR.PerfectInformation.ExtensiveGameForm.IsReducedStrategy
#print axioms OR.PerfectInformation.ExtensiveGameForm.ReducedStrategy
#print axioms OR.PerfectInformation.ExtensiveGameForm.reduceFn
#print axioms OR.PerfectInformation.ExtensiveGameForm.reduceFn_eq_some
#print axioms OR.PerfectInformation.ExtensiveGameForm.reduceFn_ne_none
#print axioms OR.PerfectInformation.ExtensiveGameForm.isReducedStrategy_reduceFn
#print axioms OR.PerfectInformation.ExtensiveGameForm.reduce
#print axioms OR.PerfectInformation.ExtensiveGameForm.reduce_eq_reduce_iff
#print axioms OR.PerfectInformation.ExtensiveGameForm.outcome_eq_of_reduce_eq
#print axioms OR.PerfectInformation.ExtensiveGameForm.claim_6_1_m
#print axioms OR.PerfectInformation.ExtensiveGameForm.reducedStrategy_eq_some
#print axioms OR.PerfectInformation.ExtensiveGameForm.claim_6_1_n
#print axioms OR.PerfectInformation.ExtensiveGameForm.exists_reduce_eq
#print axioms OR.PerfectInformation.ExtensiveGameForm.liftReduced
#print axioms OR.PerfectInformation.ExtensiveGameForm.reduce_liftReduced
#print axioms OR.PerfectInformation.ExtensiveGame.reducedStrategyGame
#print axioms OR.PerfectInformation.ExtensiveGame.outcome_liftReduced
#print axioms OR.PerfectInformation.ExtensiveGame.claim_6_1_o
#print axioms OR.PerfectInformation.strict_utilityPref_iff
#print axioms OR.PerfectInformation.indifferent_utilityPref_iff
#print axioms OR.PerfectInformation.IsEquivalentStrategy
#print axioms OR.PerfectInformation.isEquivalentStrategy_equivalence
#print axioms OR.PerfectInformation.IsRepresentativeSet
#print axioms OR.PerfectInformation.reducedForm
#print axioms OR.PerfectInformation.definition_95_1
#print axioms OR.PerfectInformation.exists_isRepresentativeSet
#print axioms OR.PerfectInformation.isRepresentativeSet_of
#print axioms OR.PerfectInformation.IsIsomorphic
#print axioms OR.PerfectInformation.indifferent_of_isEquivalentStrategy
#print axioms OR.PerfectInformation.claim_6_1_r
#print axioms OR.PerfectInformation.infPlayersPayoff
#print axioms OR.PerfectInformation.infPlayersGame
#print axioms OR.PerfectInformation.infinite_iff_of_eq_off
#print axioms OR.PerfectInformation.claim_6_1_r_infinite_players
#print axioms OR.PerfectInformation.isEquivalentStrategy_zero_iff
#print axioms OR.PerfectInformation.isEquivalentStrategy_one_iff
#print axioms OR.PerfectInformation.represents_of_canon
#print axioms OR.PerfectInformation.fig91_1Histories
#print axioms OR.PerfectInformation.fig91_1Player
#print axioms OR.PerfectInformation.fig91_1Form
#print axioms OR.PerfectInformation.fig91_1Pay
#print axioms OR.PerfectInformation.fig91_1Payoff
#print axioms OR.PerfectInformation.fig91_1Game
#print axioms OR.PerfectInformation.fig91_1_isFiniteTerminal
#print axioms OR.PerfectInformation.fig91_1Terminal
#print axioms OR.PerfectInformation.fig91_1_isFinite
#print axioms OR.PerfectInformation.fig91_1_terminal_cases
#print axioms OR.PerfectInformation.fig91_1Payoff_terminal
#print axioms OR.PerfectInformation.example_91_1
#print axioms OR.PerfectInformation.claim_6_1_f
#print axioms OR.PerfectInformation.fig91_1_isNonterminal_iff
#print axioms OR.PerfectInformation.fig91_1_nonterminal_nil
#print axioms OR.PerfectInformation.fig91_1_nonterminal_single
#print axioms OR.PerfectInformation.fig91_1Proposal
#print axioms OR.PerfectInformation.fig91_1Offer
#print axioms OR.PerfectInformation.fig91_1Response
#print axioms OR.PerfectInformation.fig91_1Proposal_bijective
#print axioms OR.PerfectInformation.fig91_1Response_bijective
#print axioms OR.PerfectInformation.claim_6_1_h
#print axioms OR.PerfectInformation.fig91_1_profile_cases
#print axioms OR.PerfectInformation.fig91_1_outcome
#print axioms OR.PerfectInformation.fig91_1_pref_iff
#print axioms OR.PerfectInformation.fig91_1NashList
#print axioms OR.PerfectInformation.example_96_1
#print axioms OR.PerfectInformation.example_96_1_profiles
#print axioms OR.PerfectInformation.example_96_1_divisions
#print axioms OR.PerfectInformation.claim_6_1_u
#print axioms OR.PerfectInformation.forall_prefix_concat_iff
#print axioms OR.PerfectInformation.fig93_1Histories
#print axioms OR.PerfectInformation.fig93_1Player
#print axioms OR.PerfectInformation.fig93_1Form
#print axioms OR.PerfectInformation.fig93_1Label
#print axioms OR.PerfectInformation.fig93_1Game
#print axioms OR.PerfectInformation.fig93_1_isNonterminal_iff
#print axioms OR.PerfectInformation.fig93_1Strat1
#print axioms OR.PerfectInformation.fig93_1Strat2
#print axioms OR.PerfectInformation.fig93_1_mem_actionSet
#print axioms OR.PerfectInformation.fig93_1_nt_nil
#print axioms OR.PerfectInformation.fig93_1_nt_A
#print axioms OR.PerfectInformation.fig93_1_nt_AC
#print axioms OR.PerfectInformation.fig93_1Strat1_bijective
#print axioms OR.PerfectInformation.fig93_1Strat2_bijective
#print axioms OR.PerfectInformation.claim_6_1_i
#print axioms OR.PerfectInformation.fig93_1Path
#print axioms OR.PerfectInformation.fig93_1Path_isFiniteTerminal
#print axioms OR.PerfectInformation.fig93_1_outcome
#print axioms OR.PerfectInformation.fig96_1Table
#print axioms OR.PerfectInformation.figure_96_1
#print axioms OR.PerfectInformation.fig93_1_pref_iff
#print axioms OR.PerfectInformation.fig93_1RedB
#print axioms OR.PerfectInformation.fig93_1RedA
#print axioms OR.PerfectInformation.fig93_1_isReducedStrategy_redB
#print axioms OR.PerfectInformation.fig93_1_isReducedStrategy_redA
#print axioms OR.PerfectInformation.claim_6_1_p
#print axioms OR.PerfectInformation.fig93_1Strategic
#print axioms OR.PerfectInformation.fig93_1Reps
#print axioms OR.PerfectInformation.fig93_1_equiv1_iff
#print axioms OR.PerfectInformation.fig93_1_equiv2_iff
#print axioms OR.PerfectInformation.fig93_1_BE_equiv_BF
#print axioms OR.PerfectInformation.claim_6_1_q
#print axioms OR.PerfectInformation.claim_6_1_s
#print axioms OR.PerfectInformation.fig93_1ExamplePay
#print axioms OR.PerfectInformation.claim_6_1_s_instances
#print axioms OR.PerfectInformation.fig96_2Histories
#print axioms OR.PerfectInformation.fig96_2Player
#print axioms OR.PerfectInformation.fig96_2Form
#print axioms OR.PerfectInformation.fig96_2Pay
#print axioms OR.PerfectInformation.fig96_2Payoff
#print axioms OR.PerfectInformation.fig96_2Game
#print axioms OR.PerfectInformation.fig96_2_isNonterminal_iff
#print axioms OR.PerfectInformation.fig96_2_nt_nil
#print axioms OR.PerfectInformation.fig96_2_nt_A
#print axioms OR.PerfectInformation.fig96_2Strat1
#print axioms OR.PerfectInformation.fig96_2Strat2
#print axioms OR.PerfectInformation.fig96_2Strat1_bijective
#print axioms OR.PerfectInformation.fig96_2Strat2_bijective
#print axioms OR.PerfectInformation.fig96_2Path
#print axioms OR.PerfectInformation.fig96_2Path_isFiniteTerminal
#print axioms OR.PerfectInformation.fig96_2_outcome
#print axioms OR.PerfectInformation.fig96_2_pref_iff
#print axioms OR.PerfectInformation.example_95_2
#print axioms OR.PerfectInformation.claim_6_1_t
#print axioms OR.PerfectInformation.ExtensiveGameForm.exists_ne_of_step_update_ne
#print axioms OR.PerfectInformation.ExtensiveGameForm.exists_third_strategy
#print axioms OR.PerfectInformation.exercise_94_2_1
#print axioms OR.PerfectInformation.ex94_2Histories
#print axioms OR.PerfectInformation.ex94_2Player
#print axioms OR.PerfectInformation.ex94_2Form
#print axioms OR.PerfectInformation.ex94_2_isNonterminal_iff
#print axioms OR.PerfectInformation.ex94_2_nt_nil
#print axioms OR.PerfectInformation.ex94_2_nt_false
#print axioms OR.PerfectInformation.ex94_2First
#print axioms OR.PerfectInformation.ex94_2Second
#print axioms OR.PerfectInformation.ex94_2First_bijective
#print axioms OR.PerfectInformation.ex94_2Second_bijective
#print axioms OR.PerfectInformation.ex94_2Path
#print axioms OR.PerfectInformation.ex94_2Path_isFiniteTerminal
#print axioms OR.PerfectInformation.ex94_2_outcome
#print axioms OR.PerfectInformation.ex94_2Prof
#print axioms OR.PerfectInformation.gameOfProfiles
#print axioms OR.PerfectInformation.isIsomorphic_gameOfProfiles
#print axioms OR.PerfectInformation.boolEquivPair
#print axioms OR.PerfectInformation.exercise_94_2_2
#print axioms OR.PerfectInformation.exercise_94_2
#print axioms OR.PerfectInformation.exercise_94_2_instance
#print axioms OR.PerfectInformation.ExtensiveGameForm.act_update_self
#print axioms OR.PerfectInformation.ExtensiveGameForm.act_update_of_ne
#print axioms OR.PerfectInformation.ExtensiveGameForm.playFrom_eq_of_act_eq
#print axioms OR.PerfectInformation.ExtensiveGameForm.not_isNonterminal_of_nil
#print axioms OR.PerfectInformation.ExtensiveGameForm.deviateAt
#print axioms OR.PerfectInformation.ExtensiveGameForm.outcomeFrom_update_of_agree
#print axioms OR.PerfectInformation.ExtensiveGameForm.outcomeFrom_update_deviateAt
#print axioms OR.PerfectInformation.ExtensiveGame.NoProfitableOneDeviation
#print axioms OR.PerfectInformation.ExtensiveGame.noProfitableOneDeviation_iff
#print axioms OR.PerfectInformation.ExtensiveGame.IsSubgamePerfect.noProfitableOneDeviation
#print axioms OR.PerfectInformation.ExtensiveGameForm.exists_not_isNonterminal_playFrom
#print axioms OR.PerfectInformation.ExtensiveGameForm.exists_outcomeFrom_eq_inl
#print axioms OR.PerfectInformation.ExtensiveGameForm.bridgeDecisions
#print axioms OR.PerfectInformation.ExtensiveGameForm.mem_bridgeDecisions
#print axioms OR.PerfectInformation.ExtensiveGameForm.BridgeInfo
#print axioms OR.PerfectInformation.ExtensiveGameForm.mem_image_reverse
#print axioms OR.PerfectInformation.ExtensiveGameForm.toMWG
#print axioms OR.PerfectInformation.ExtensiveGameForm.mem_toMWG_nodes
#print axioms OR.PerfectInformation.ExtensiveGameForm.toMWG_player
#print axioms OR.PerfectInformation.ExtensiveGameForm.toMWG_player_ne_none
#print axioms OR.PerfectInformation.ExtensiveGameForm.mem_toMWG_avail
#print axioms OR.PerfectInformation.ExtensiveGameForm.toMWG_info_reverse
#print axioms OR.PerfectInformation.ExtensiveGameForm.toMWG_payoff_reverse
#print axioms OR.PerfectInformation.ExtensiveGameForm.toMWG_isDecision_iff
#print axioms OR.PerfectInformation.ExtensiveGameForm.toMWG_isTerminal_iff
#print axioms OR.PerfectInformation.ExtensiveGameForm.toMWG_perfectInformation
#print axioms OR.PerfectInformation.ExtensiveGameForm.toMWGStrategy
#print axioms OR.PerfectInformation.ExtensiveGameForm.toMWGProfile
#print axioms OR.PerfectInformation.ExtensiveGameForm.toMWGProfile_bijective
#print axioms OR.PerfectInformation.ExtensiveGameForm.toMWGProfile_update
#print axioms OR.PerfectInformation.ExtensiveGameForm.toMWG_pureProfile_apply
#print axioms OR.PerfectInformation.ExtensiveGameForm.toMWG_cont
#print axioms OR.PerfectInformation.ExtensiveGameForm.toMWG_reach_playFrom
#print axioms OR.PerfectInformation.ExtensiveGameForm.toMWG_outcome_reach
#print axioms OR.PerfectInformation.ExtensiveGameForm.toMWG_toNormalForm_payoff
#print axioms OR.PerfectInformation.ExtensiveGameForm.toMWG_oneShotOptimalAt_iff
#print axioms OR.PerfectInformation.ExtensiveGame.toMWG_isNashEquilibrium_iff
#print axioms OR.PerfectInformation.ExtensiveGame.toMWG_isSPNE_iff_noProfitableOneDeviation
#print axioms OR.PerfectInformation.ExtensiveGame.toMWG_isSubgamePerfect_iff_isSPNE
#print axioms OR.PerfectInformation.ExtensiveGame.toMWG_isBackwardInduction_iff
#print axioms OR.PerfectInformation.ExtensiveGame.IsPayoffRep.injective
#print axioms OR.PerfectInformation.ExtensiveGame.toMWG_payoff_injective
#print axioms OR.PerfectInformation.ExtensiveGame.bridge_isSubgamePerfect_iff_oneDeviation
#print axioms OR.PerfectInformation.ExtensiveGame.bridge_exists_isSubgamePerfect
#print axioms OR.PerfectInformation.ExtensiveGame.bridge_isSubgamePerfect_unique
#print axioms OR.PerfectInformation.ExtensiveGame.bridge_existsUnique_isSubgamePerfect
#print axioms OR.PerfectInformation.ExtensiveGame.bridge_exists_isNashEquilibrium
#print axioms OR.PerfectInformation.ExtensiveGameForm.outcomeFrom_eq_append_act
#print axioms OR.PerfectInformation.ExtensiveGameForm.ofChoiceProfile
#print axioms OR.PerfectInformation.ExtensiveGameForm.outcomeNormalForm
#print axioms OR.PerfectInformation.ExtensiveGameForm.toMWG_isWDominatedIn
#print axioms OR.PerfectInformation.ExtensiveGameForm.toMWG_wdDeletionStep
#print axioms OR.PerfectInformation.ExtensiveGame.bridge_act_eq_of_strict
#print axioms OR.PerfectInformation.ExtensiveGame.bridge_dominanceBI
#print axioms OR.PerfectInformation.fig96_2_H_finite
#print axioms OR.PerfectInformation.fig96_2_terminal_cases
#print axioms OR.PerfectInformation.fig96_2_no_indifference
#print axioms OR.PerfectInformation.bridge_fig96_2
#print axioms OR.PerfectInformation.bridge_fig96_2_strict
#print axioms OR.PerfectInformation.bridge_fig96_2_dominance
#print axioms OR.PerfectInformation.ExtensiveGameForm.isSeqPrefix_outcomeFrom
#print axioms OR.PerfectInformation.ExtensiveGameForm.outcomeFrom_of_not_isNonterminal
#print axioms OR.PerfectInformation.ExtensiveGameForm.exists_not_isNonterminal_playFrom_of_finite
#print axioms OR.PerfectInformation.ExtensiveGameForm.not_isInfiniteHistory_of_finiteHorizon
#print axioms OR.PerfectInformation.ExtensiveGameForm.hasFiniteHorizon_induction
#print axioms OR.PerfectInformation.ExtensiveGameForm.actionSet_finite
#print axioms OR.PerfectInformation.ExtensiveGameForm.IsLength
#print axioms OR.PerfectInformation.ExtensiveGameForm.existsUnique_isLength
#print axioms OR.PerfectInformation.ExtensiveGame.pref_outcomeFrom_of_noProfitableOneDeviation
#print axioms OR.PerfectInformation.ExtensiveGame.isSubgamePerfect_iff_oneDeviation
#print axioms OR.PerfectInformation.ExtensiveGame.isSubgamePerfect_iff_oneDeviation_of_hasFiniteHorizon
#print axioms OR.PerfectInformation.ExtensiveGame.restrictProfile_update
#print axioms OR.PerfectInformation.ExtensiveGame.lemma_98_2
#print axioms OR.PerfectInformation.ExtensiveGame.one_deviation_property
#print axioms OR.PerfectInformation.ExtensiveGame.lemma_98_2_bridge
#print axioms OR.PerfectInformation.exists_pref_best
#print axioms OR.PerfectInformation.ExtensiveGameForm.LongerHistory
#print axioms OR.PerfectInformation.ExtensiveGameForm.longerHistory_wf
#print axioms OR.PerfectInformation.ExtensiveGameForm.admissible
#print axioms OR.PerfectInformation.ExtensiveGameForm.admissible_mem
#print axioms OR.PerfectInformation.ExtensiveGameForm.choiceProfile
#print axioms OR.PerfectInformation.ExtensiveGame.biBest
#print axioms OR.PerfectInformation.ExtensiveGame.biStep
#print axioms OR.PerfectInformation.ExtensiveGame.biChoice
#print axioms OR.PerfectInformation.ExtensiveGame.biProfile
#print axioms OR.PerfectInformation.ExtensiveGame.biProfile_noProfitableOneDeviation
#print axioms OR.PerfectInformation.ExtensiveGame.exists_isSubgamePerfect_of_hasFiniteHorizon
#print axioms OR.PerfectInformation.ExtensiveGame.proposition_99_2
#print axioms OR.PerfectInformation.ExtensiveGame.kuhn_theorem
#print axioms OR.PerfectInformation.ExtensiveGame.proposition_99_2_bridge
#print axioms OR.PerfectInformation.ExtensiveGame.claim_6_2_f
#print axioms OR.PerfectInformation.ExtensiveGame.outcomeFrom_eq_of_isSubgamePerfect
#print axioms OR.PerfectInformation.ExtensiveGame.isSubgamePerfect_unique
#print axioms OR.PerfectInformation.ExtensiveGame.claim_6_2_k
#print axioms OR.PerfectInformation.ExtensiveGame.claim_6_2_k_bridge
#print axioms OR.PerfectInformation.stopForm
#print axioms OR.PerfectInformation.stopForm_mem_append_singleton
#print axioms OR.PerfectInformation.stopForm_isNonterminal_iff
#print axioms OR.PerfectInformation.stopForm_isInfiniteHistory_true
#print axioms OR.PerfectInformation.stopForm_not_hasFiniteHorizon
#print axioms OR.PerfectInformation.stopFormConst
#print axioms OR.PerfectInformation.stopForm_outcomeFrom_inr
#print axioms OR.PerfectInformation.stopForm_outcomeFrom_stop_inl
#print axioms OR.PerfectInformation.stopGameInf
#print axioms OR.PerfectInformation.exercise_99_1
#print axioms OR.PerfectInformation.stopGameIncreasing
#print axioms OR.PerfectInformation.exercise_100_1_2
#print axioms OR.PerfectInformation.intervalForm
#print axioms OR.PerfectInformation.intervalForm_singleton_mem
#print axioms OR.PerfectInformation.intervalForm_isFiniteTerminal
#print axioms OR.PerfectInformation.intervalGame
#print axioms OR.PerfectInformation.exercise_100_1_1
#print axioms OR.PerfectInformation.stackelbergForm
#print axioms OR.PerfectInformation.stackelbergPayoff
#print axioms OR.PerfectInformation.stackelbergGame
#print axioms OR.PerfectInformation.IsStackelbergSolution
#print axioms OR.PerfectInformation.stackelbergForm_hasFiniteHorizon
#print axioms OR.PerfectInformation.stackelbergForm_isFiniteTerminal
#print axioms OR.PerfectInformation.stackelbergTerminal
#print axioms OR.PerfectInformation.stackelbergForm_isNonterminal
#print axioms OR.PerfectInformation.stackelbergForm_mem_nil
#print axioms OR.PerfectInformation.stackelbergForm_mem_single
#print axioms OR.PerfectInformation.stackelbergChoice
#print axioms OR.PerfectInformation.stackelbergProfile
#print axioms OR.PerfectInformation.stackelbergProfile_outcomeFrom_single
#print axioms OR.PerfectInformation.stackelbergProfile_outcomeFrom_nil
#print axioms OR.PerfectInformation.stackelbergProfile_isSubgamePerfect_iff
#print axioms OR.PerfectInformation.example_97_3_a
#print axioms OR.PerfectInformation.example_97_3_a_printed_false
#print axioms OR.PerfectInformation.exercise_98_1
#print axioms OR.PerfectInformation.example_97_3_c
#print axioms OR.PerfectInformation.example_97_3_instance
#print axioms OR.PerfectInformation.example_97_3_c_printed_false
#print axioms OR.PerfectInformation.fig91_1_outcomeFrom_single
#print axioms OR.PerfectInformation.fig91_1_isSubgamePerfect_iff
#print axioms OR.PerfectInformation.fig91_1_isSubgamePerfect_iff_mem
#print axioms OR.PerfectInformation.claim_6_2_c
#print axioms OR.PerfectInformation.claim_6_1_u_spe
#print axioms OR.PerfectInformation.claim_6_2_j
#print axioms OR.PerfectInformation.claim_6_2_k_fig96_2
#print axioms OR.PerfectInformation.claim_6_2_e
#print axioms OR.PerfectInformation.fig91_1_isLength
#print axioms OR.PerfectInformation.claim_6_2_h
#print axioms OR.PerfectInformation.toyChessValue
#print axioms OR.PerfectInformation.toyChessGame
#print axioms OR.PerfectInformation.claim_6_2_h_instance
#print axioms OR.PerfectInformation.ExtensiveGame.NoIndifferenceCondition
#print axioms OR.PerfectInformation.ExtensiveGame.noIndifferenceCondition_of_injective
#print axioms OR.PerfectInformation.ExtensiveGame.indifferent_outcomeFrom_of_isSubgamePerfect
#print axioms OR.PerfectInformation.ExtensiveGame.exercise_100_2_1
#print axioms OR.PerfectInformation.ExtensiveGame.claim_6_2_l
#print axioms OR.PerfectInformation.ExtensiveGame.indifferent_outcomeFrom_of_mix
#print axioms OR.PerfectInformation.ExtensiveGame.isSubgamePerfect_of_mix
#print axioms OR.PerfectInformation.ExtensiveGame.exercise_100_2_2
#print axioms OR.PerfectInformation.oneMoveIndiffGame
#print axioms OR.PerfectInformation.oneMoveChoose
#print axioms OR.PerfectInformation.exercise_100_2_instance
#print axioms OR.PerfectInformation.exercise_100_2_condition_needed
#print axioms OR.PerfectInformation.HistoryFilter
#print axioms OR.PerfectInformation.HistoryFilter.mk
#print axioms OR.PerfectInformation.HistoryFilter.keep
#print axioms OR.PerfectInformation.HistoryFilter.keep_nil
#print axioms OR.PerfectInformation.HistoryFilter.keep_of_append
#print axioms OR.PerfectInformation.HistoryFilter.cut
#print axioms OR.PerfectInformation.HistoryFilter.avoid
#print axioms OR.PerfectInformation.ExtensiveGameForm.prune
#print axioms OR.PerfectInformation.ExtensiveGameForm.mem_prune
#print axioms OR.PerfectInformation.ExtensiveGameForm.isNonterminal_of_prune
#print axioms OR.PerfectInformation.ExtensiveGameForm.isInfiniteHistory_of_prune
#print axioms OR.PerfectInformation.ExtensiveGameForm.pruneCont
#print axioms OR.PerfectInformation.ExtensiveGameForm.pruneCont_inl
#print axioms OR.PerfectInformation.ExtensiveGameForm.pruneCont_inr
#print axioms OR.PerfectInformation.ExtensiveGameForm.pruneProfile
#print axioms OR.PerfectInformation.ExtensiveGameForm.act_pruneProfile
#print axioms OR.PerfectInformation.ExtensiveGameForm.pruneLift
#print axioms OR.PerfectInformation.ExtensiveGameForm.act_pruneLift_of
#print axioms OR.PerfectInformation.ExtensiveGameForm.act_pruneLift_of_not
#print axioms OR.PerfectInformation.ExtensiveGameForm.pruneLift_pruneProfile
#print axioms OR.PerfectInformation.ExtensiveGameForm.pruneLift_congr
#print axioms OR.PerfectInformation.ExtensiveGameForm.others_pruneLift
#print axioms OR.PerfectInformation.ExtensiveGameForm.pruneCont_outcomeFrom
#print axioms OR.PerfectInformation.ExtensiveGame.pruneGame
#print axioms OR.PerfectInformation.ExtensiveGame.isSubgamePerfect_pruneGame
#print axioms OR.PerfectInformation.HistoryFilter.avoidAfter
#print axioms OR.PerfectInformation.ExtensiveGameForm.pruneCont_of_isTerminal
#print axioms OR.PerfectInformation.ExtensiveGameForm.cut_keep_append
#print axioms OR.PerfectInformation.ExtensiveGameForm.cut_isFiniteTerminal
#print axioms OR.PerfectInformation.ExtensiveGameForm.cut_isTerminal_of_ne
#print axioms OR.PerfectInformation.ExtensiveGameForm.avoidAfter_keep_append
#print axioms OR.PerfectInformation.ExtensiveGameForm.avoidAfter_isTerminal
#print axioms OR.PerfectInformation.ExtensiveGame.exercise_101_1
#print axioms OR.PerfectInformation.ExtensiveGame.exercise_101_1_printed
#print axioms OR.PerfectInformation.ExtensiveGame.exercise_101_2
#print axioms OR.PerfectInformation.armiesBase
#print axioms OR.PerfectInformation.armiesAttacker
#print axioms OR.PerfectInformation.armiesOccupier
#print axioms OR.PerfectInformation.armiesM
#print axioms OR.PerfectInformation.armiesN
#print axioms OR.PerfectInformation.armiesAttacks
#print axioms OR.PerfectInformation.armiesW
#print axioms OR.PerfectInformation.armiesTau
#print axioms OR.PerfectInformation.armiesPay
#print axioms OR.PerfectInformation.armiesHolds
#print axioms OR.PerfectInformation.armiesOccupier_succ
#print axioms OR.PerfectInformation.armiesAttacker_succ
#print axioms OR.PerfectInformation.armiesOccupier_ne
#print axioms OR.PerfectInformation.armiesOccupier_add_two
#print axioms OR.PerfectInformation.armies_min_base
#print axioms OR.PerfectInformation.armiesM_succ
#print axioms OR.PerfectInformation.armiesN_succ
#print axioms OR.PerfectInformation.armies_lt_min_iff
#print axioms OR.PerfectInformation.armiesAttacks_rec
#print axioms OR.PerfectInformation.armiesW_iff
#print axioms OR.PerfectInformation.armiesPay_attacker_self
#print axioms OR.PerfectInformation.armiesPay_attacker_succ
#print axioms OR.PerfectInformation.armiesPay_attacker_add_two
#print axioms OR.PerfectInformation.armiesPay_compare
#print axioms OR.PerfectInformation.armiesForm
#print axioms OR.PerfectInformation.armiesIdx
#print axioms OR.PerfectInformation.armiesU
#print axioms OR.PerfectInformation.armiesGame
#print axioms OR.PerfectInformation.armiesForm_mem_append_singleton
#print axioms OR.PerfectInformation.armiesForm_isNonterminal_iff
#print axioms OR.PerfectInformation.armies_isNonterminal_rep
#print axioms OR.PerfectInformation.armies_mem_rep
#print axioms OR.PerfectInformation.armies_mem_stop
#print axioms OR.PerfectInformation.armies_mem_attack
#print axioms OR.PerfectInformation.armies_eq_rep
#print axioms OR.PerfectInformation.armies_player_rep
#print axioms OR.PerfectInformation.armies_idx_stop
#print axioms OR.PerfectInformation.armies_idx_end
#print axioms OR.PerfectInformation.armies_idx_outcomeFrom
#print axioms OR.PerfectInformation.armies_act_of_isSubgamePerfect
#print axioms OR.PerfectInformation.armiesProfile
#print axioms OR.PerfectInformation.armiesProfile_act
#print axioms OR.PerfectInformation.armiesForm_hasFiniteHorizon
#print axioms OR.PerfectInformation.armiesProfile_isSubgamePerfect
#print axioms OR.PerfectInformation.armies_isSubgamePerfect_unique
#print axioms OR.PerfectInformation.armiesTau_zero
#print axioms OR.PerfectInformation.armiesHolds_tau_zero
#print axioms OR.PerfectInformation.armies_win_iff
#print axioms OR.PerfectInformation.exercise_101_3
#print axioms OR.PerfectInformation.exercise_101_3_excluding_occupier
#print axioms OR.PerfectInformation.lotteryExpect
#print axioms OR.PerfectInformation.lotteryExpect_pure
#print axioms OR.PerfectInformation.lotteryExpect_eq_sum
#print axioms OR.PerfectInformation.lotteryExpect_congr
#print axioms OR.PerfectInformation.lotteryExpect_bind
#print axioms OR.PerfectInformation.lotteryExpect_map
#print axioms OR.PerfectInformation.lottery_bind_congr
#print axioms OR.PerfectInformation.lottery_map_congr
#print axioms OR.PerfectInformation.ChanceGameForm
#print axioms OR.PerfectInformation.ChanceGameForm.mk
#print axioms OR.PerfectInformation.ChanceGameForm.form
#print axioms OR.PerfectInformation.ChanceGameForm.chance
#print axioms OR.PerfectInformation.ChanceGameForm.chance_mem
#print axioms OR.PerfectInformation.ChanceGameForm.IsChanceHistory
#print axioms OR.PerfectInformation.ChanceGameForm.Strategy
#print axioms OR.PerfectInformation.ChanceGameForm.fillChance
#print axioms OR.PerfectInformation.ChanceGameForm.act_fillChance
#print axioms OR.PerfectInformation.ChanceGameForm.stepLottery
#print axioms OR.PerfectInformation.ChanceGameForm.playLottery
#print axioms OR.PerfectInformation.ChanceGameForm.stepLottery_of_chance
#print axioms OR.PerfectInformation.ChanceGameForm.stepLottery_of_not_chance
#print axioms OR.PerfectInformation.ChanceGameForm.playLottery_zero
#print axioms OR.PerfectInformation.ChanceGameForm.playLottery_succ
#print axioms OR.PerfectInformation.ChanceGameForm.stepLottery_of_not_isNonterminal
#print axioms OR.PerfectInformation.ChanceGameForm.playLottery_of_not_isNonterminal
#print axioms OR.PerfectInformation.ChanceGameForm.playLottery_succ'
#print axioms OR.PerfectInformation.ChanceGameForm.mem_support_stepLottery
#print axioms OR.PerfectInformation.ChanceGameForm.mem_support_playLottery
#print axioms OR.PerfectInformation.ChanceGameForm.playLottery_congr
#print axioms OR.PerfectInformation.ChanceGameForm.horizonBound
#print axioms OR.PerfectInformation.ChanceGameForm.length_le_horizonBound
#print axioms OR.PerfectInformation.ChanceGameForm.isFiniteTerminal_of_mem_support
#print axioms OR.PerfectInformation.ChanceGameForm.playLottery_eq_of_le
#print axioms OR.PerfectInformation.ChanceGameForm.histLottery
#print axioms OR.PerfectInformation.ChanceGameForm.histLottery_eq_playLottery
#print axioms OR.PerfectInformation.ChanceGameForm.histLottery_of_not_isNonterminal
#print axioms OR.PerfectInformation.ChanceGameForm.isFiniteTerminal_of_mem_support_histLottery
#print axioms OR.PerfectInformation.ChanceGameForm.mem_support_histLottery
#print axioms OR.PerfectInformation.ChanceGameForm.horizonBound_pos
#print axioms OR.PerfectInformation.ChanceGameForm.histLottery_player
#print axioms OR.PerfectInformation.ChanceGameForm.histLottery_chance
#print axioms OR.PerfectInformation.ChanceGameForm.terminalOf
#print axioms OR.PerfectInformation.ChanceGameForm.terminalOf_of_isFiniteTerminal
#print axioms OR.PerfectInformation.ChanceGameForm.outcomeLottery
#print axioms OR.PerfectInformation.ChanceGameForm.outcomeLottery_eq_map
#print axioms OR.PerfectInformation.ChanceGameForm.outcomeLottery_of_isFiniteTerminal
#print axioms OR.PerfectInformation.ChanceGameForm.outcomeLottery_player
#print axioms OR.PerfectInformation.ChanceGameForm.outcomeLottery_congr
#print axioms OR.PerfectInformation.ChanceGameForm.claim_6_3_b
#print axioms OR.PerfectInformation.ChanceGameForm.outcomeLottery_eq_of_eq
#print axioms OR.PerfectInformation.ChanceGameForm.histLottery_congr
#print axioms OR.PerfectInformation.ChanceGameForm.act_fillChance_congr
#print axioms OR.PerfectInformation.ChanceGameForm.liftPayoff
#print axioms OR.PerfectInformation.ChanceGameForm.expectFrom
#print axioms OR.PerfectInformation.ChanceGameForm.mem_support_histLottery_or
#print axioms OR.PerfectInformation.ChanceGameForm.summable_histLottery
#print axioms OR.PerfectInformation.ChanceGameForm.expectFrom_of_not_isNonterminal
#print axioms OR.PerfectInformation.ChanceGameForm.expectFrom_player
#print axioms OR.PerfectInformation.ChanceGameForm.expectFrom_chance
#print axioms OR.PerfectInformation.ChanceGameForm.lotteryExpect_outcomeLottery
#print axioms OR.PerfectInformation.ChanceGameForm.toReal_outcomeLottery_apply
#print axioms OR.PerfectInformation.ChanceGameForm.moverLift
#print axioms OR.PerfectInformation.ChanceGameForm.toChanceProfile
#print axioms OR.PerfectInformation.ChanceGameForm.act_fillChance_choiceProfile
#print axioms OR.PerfectInformation.ChanceGameForm.cbiBest
#print axioms OR.PerfectInformation.ChanceGameForm.cbiStep
#print axioms OR.PerfectInformation.ChanceGameForm.cbiChoice
#print axioms OR.PerfectInformation.ChanceGameForm.cbiProfile
#print axioms OR.PerfectInformation.ChanceGameForm.cbiProfile_oneShot
#print axioms OR.PerfectInformation.ChanceGame
#print axioms OR.PerfectInformation.ChanceGame.mk
#print axioms OR.PerfectInformation.ChanceGame.form
#print axioms OR.PerfectInformation.ChanceGame.pref
#print axioms OR.PerfectInformation.ChanceGame.isPreference
#print axioms OR.PerfectInformation.ChanceGame.IsSubgamePerfect
#print axioms OR.PerfectInformation.ChanceGame.NoProfitableOneDeviation
#print axioms OR.PerfectInformation.ChanceGame.IsExpectedPayoffRep
#print axioms OR.PerfectInformation.ChanceGame.ofExpectedPayoff
#print axioms OR.PerfectInformation.ChanceGame.ofExpectedPayoff_isExpectedPayoffRep
#print axioms OR.PerfectInformation.ChanceGame.IsSubgamePerfect.noProfitableOneDeviation
#print axioms OR.PerfectInformation.ChanceGame.exercise_102_1_1
#print axioms OR.PerfectInformation.ChanceGame.exercise_102_1_2
#print axioms OR.PerfectInformation.exr102Histories
#print axioms OR.PerfectInformation.exr102Player
#print axioms OR.PerfectInformation.exr102Tree
#print axioms OR.PerfectInformation.exr102_isNonterminal_iff
#print axioms OR.PerfectInformation.exr102Coin
#print axioms OR.PerfectInformation.exr102Coin_ne_zero
#print axioms OR.PerfectInformation.exr102Form
#print axioms OR.PerfectInformation.exr102_isFiniteTerminal
#print axioms OR.PerfectInformation.exr102Z
#print axioms OR.PerfectInformation.exr102Value
#print axioms OR.PerfectInformation.exr102Game
#print axioms OR.PerfectInformation.exr102_finite
#print axioms OR.PerfectInformation.exr102_nt_nil
#print axioms OR.PerfectInformation.exr102_nt_13
#print axioms OR.PerfectInformation.exr102_nt_1
#print axioms OR.PerfectInformation.exr102_not_nt
#print axioms OR.PerfectInformation.exr102_act_nil
#print axioms OR.PerfectInformation.exr102_act_13
#print axioms OR.PerfectInformation.exr102_hF
#print axioms OR.PerfectInformation.exr102_expect_13
#print axioms OR.PerfectInformation.exr102_expect_1
#print axioms OR.PerfectInformation.exr102_expect_nil
#print axioms OR.PerfectInformation.exr102Value_outcomeLottery
#print axioms OR.PerfectInformation.exr102Prof
#print axioms OR.PerfectInformation.exr102Prof_act_nil
#print axioms OR.PerfectInformation.exr102Prof_act_13
#print axioms OR.PerfectInformation.exr102_others
#print axioms OR.PerfectInformation.exercise_102_1_1_printed_false
#print axioms OR.PerfectInformation.exercise_102_1_2_printed_false
#print axioms OR.PerfectInformation.ExtensiveGameForm.rel_outcomeFrom_of_step
#print axioms OR.PerfectInformation.ExtensiveGame.isSubgamePerfect_of_noProfitableOneDeviation_step
#print axioms OR.PerfectInformation.SimultaneousGameForm
#print axioms OR.PerfectInformation.SimultaneousGameForm.mk
#print axioms OR.PerfectInformation.SimultaneousGameForm.form
#print axioms OR.PerfectInformation.SimultaneousGameForm.players
#print axioms OR.PerfectInformation.SimultaneousGameForm.comp
#print axioms OR.PerfectInformation.SimultaneousGameForm.comp_inj
#print axioms OR.PerfectInformation.SimultaneousGameForm.comp_prod
#print axioms OR.PerfectInformation.SimultaneousGameForm.actionSetOf
#print axioms OR.PerfectInformation.SimultaneousGameForm.claim_6_3_c
#print axioms OR.PerfectInformation.SimultaneousGameForm.Strategy
#print axioms OR.PerfectInformation.SimultaneousGameForm.jointAct
#print axioms OR.PerfectInformation.SimultaneousGameForm.jointAct_mem
#print axioms OR.PerfectInformation.SimultaneousGameForm.comp_jointAct
#print axioms OR.PerfectInformation.SimultaneousGameForm.eq_jointAct
#print axioms OR.PerfectInformation.SimultaneousGameForm.jointAct_congr
#print axioms OR.PerfectInformation.SimultaneousGameForm.profile_ext
#print axioms OR.PerfectInformation.SimultaneousGameForm.jointProfile
#print axioms OR.PerfectInformation.SimultaneousGameForm.act_jointProfile
#print axioms OR.PerfectInformation.SimultaneousGameForm.outcomeFrom
#print axioms OR.PerfectInformation.SimultaneousGameForm.outcome
#print axioms OR.PerfectInformation.SimultaneousGameForm.outcomeFrom_eq_append
#print axioms OR.PerfectInformation.SimultaneousGameForm.outcomeFrom_eq_append'
#print axioms OR.PerfectInformation.SimultaneousGameForm.outcomeFrom_of_isFiniteTerminal
#print axioms OR.PerfectInformation.SimultaneousGameForm.outcomeFrom_congr
#print axioms OR.PerfectInformation.SimultaneousGame
#print axioms OR.PerfectInformation.SimultaneousGame.mk
#print axioms OR.PerfectInformation.SimultaneousGame.form
#print axioms OR.PerfectInformation.SimultaneousGame.pref
#print axioms OR.PerfectInformation.SimultaneousGame.isPreference
#print axioms OR.PerfectInformation.SimultaneousGame.ofPayoff
#print axioms OR.PerfectInformation.SimultaneousGame.strategicForm
#print axioms OR.PerfectInformation.SimultaneousGame.IsNashEquilibrium
#print axioms OR.PerfectInformation.SimultaneousGame.IsSubgamePerfect
#print axioms OR.PerfectInformation.SimultaneousGame.NoProfitableOneDeviation
#print axioms OR.PerfectInformation.SimultaneousGame.IsSubgamePerfect.noProfitableOneDeviation
#print axioms OR.PerfectInformation.SimultaneousGame.isSubgamePerfect_iff_oneDeviation
#print axioms OR.PerfectInformation.SimultaneousGame.exercise_103_3_1
#print axioms OR.PerfectInformation.ExtensiveGameForm.toJointForm
#print axioms OR.PerfectInformation.ExtensiveGameForm.toSimultaneous
#print axioms OR.PerfectInformation.ExtensiveGameForm.toSimStrategy
#print axioms OR.PerfectInformation.ExtensiveGameForm.ofSimStrategy
#print axioms OR.PerfectInformation.ExtensiveGameForm.simStrategyEquiv
#print axioms OR.PerfectInformation.ExtensiveGameForm.toSimProfile
#print axioms OR.PerfectInformation.ExtensiveGameForm.jointAct_toSimProfile
#print axioms OR.PerfectInformation.ExtensiveGameForm.playFrom_toSimProfile
#print axioms OR.PerfectInformation.ExtensiveGameForm.outcomeFrom_toSimProfile
#print axioms OR.PerfectInformation.ExtensiveGameForm.outcomeFrom_toSimProfile'
#print axioms OR.PerfectInformation.ExtensiveGame.toSimultaneous
#print axioms OR.PerfectInformation.claim_6_3_c_embedding
#print axioms OR.PerfectInformation.mpTree
#print axioms OR.PerfectInformation.mpTree_isFiniteTerminal
#print axioms OR.PerfectInformation.mpTree_nt_nil
#print axioms OR.PerfectInformation.mpForm
#print axioms OR.PerfectInformation.mpPay
#print axioms OR.PerfectInformation.mpGame
#print axioms OR.PerfectInformation.exercise_103_3_2
#print axioms OR.PerfectInformation.twoStageH
#print axioms OR.PerfectInformation.twoStageH_prefix
#print axioms OR.PerfectInformation.twoStageTree
#print axioms OR.PerfectInformation.twoStageTree_mem_nil_append
#print axioms OR.PerfectInformation.twoStageTree_mem_single_append
#print axioms OR.PerfectInformation.twoStageTree_isNonterminal_cases
#print axioms OR.PerfectInformation.twoStageTree_isNonterminal_iff
#print axioms OR.PerfectInformation.twoStageTree_isFiniteTerminal_two
#print axioms OR.PerfectInformation.twoStageTree_isFiniteTerminal_one
#print axioms OR.PerfectInformation.twoStageTree_hasFiniteHorizon
#print axioms OR.PerfectInformation.twoStageForm
#print axioms OR.PerfectInformation.twoStageChoice
#print axioms OR.PerfectInformation.twoStageProfile
#print axioms OR.PerfectInformation.twoStageProfile_jointAct_nil
#print axioms OR.PerfectInformation.twoStageProfile_jointAct_single
#print axioms OR.PerfectInformation.exr103_2HTS
#print axioms OR.PerfectInformation.exr103_2Form
#print axioms OR.PerfectInformation.exr103_2Pay
#print axioms OR.PerfectInformation.exr103_2Game
#print axioms OR.PerfectInformation.exr103_2_nt_nil
#print axioms OR.PerfectInformation.exr103_2_nt_cont
#print axioms OR.PerfectInformation.exr103_2_term2
#print axioms OR.PerfectInformation.exr103_2_stop_terminal
#print axioms OR.PerfectInformation.exr103_2_outcome_two
#print axioms OR.PerfectInformation.exr103_2_outcome_stop
#print axioms OR.PerfectInformation.exr103_2_outcome_cont
#print axioms OR.PerfectInformation.exr103_2_jointAct_cont
#print axioms OR.PerfectInformation.exr103_2_jointAct_nil
#print axioms OR.PerfectInformation.exercise_103_2
#print axioms OR.PerfectInformation.exercise_103_2_unique
#print axioms OR.PerfectInformation.cheapTalkHTS
#print axioms OR.PerfectInformation.cheapTalkForm
#print axioms OR.PerfectInformation.bosPay
#print axioms OR.PerfectInformation.cheapTalkPay
#print axioms OR.PerfectInformation.cheapTalkGame
#print axioms OR.PerfectInformation.cheapTalk_term2
#print axioms OR.PerfectInformation.cheapTalk_nt_single
#print axioms OR.PerfectInformation.cheapTalk_outcome_two
#print axioms OR.PerfectInformation.cheapTalkProfile
#print axioms OR.PerfectInformation.cheapTalkProfile_single
#print axioms OR.PerfectInformation.claim_6_6_n
#print axioms OR.PerfectInformation.claim_6_6_n_both
#print axioms OR.PerfectInformation.pieDelta
#print axioms OR.PerfectInformation.pieHTS
#print axioms OR.PerfectInformation.pieForm
#print axioms OR.PerfectInformation.piePay
#print axioms OR.PerfectInformation.pieGame
#print axioms OR.PerfectInformation.PieResponseNE
#print axioms OR.PerfectInformation.pieDelta_e0
#print axioms OR.PerfectInformation.pie_nt_nil
#print axioms OR.PerfectInformation.pie_nt_single
#print axioms OR.PerfectInformation.pie_term2
#print axioms OR.PerfectInformation.pie_outcome_two
#print axioms OR.PerfectInformation.pie_outcome_single
#print axioms OR.PerfectInformation.pie_exists_offer_resp
#print axioms OR.PerfectInformation.pie_response_le
#print axioms OR.PerfectInformation.exercise_103_1
#print axioms OR.PerfectInformation.exercise_103_1_outcomes
#print axioms OR.PerfectInformation.fig104_1Pay
#print axioms OR.PerfectInformation.fig104_1Game
#print axioms OR.PerfectInformation.claim_6_4_a
#print axioms OR.PerfectInformation.claim_6_4_c
#print axioms OR.PerfectInformation.ExtensiveGameForm.outcome_eq_outcomeFrom_of_acts
#print axioms OR.PerfectInformation.ExtensiveGameForm.act_congr_hist
#print axioms OR.PerfectInformation.ExtensiveGameForm.acts_of_prefix_outcome
#print axioms OR.PerfectInformation.ExtensiveGameForm.act_eq_strat
#print axioms OR.PerfectInformation.centipedeMover
#print axioms OR.PerfectInformation.centipedeMover_succ_ne
#print axioms OR.PerfectInformation.centipedeMover_add_two
#print axioms OR.PerfectInformation.centipedeMover_eq_zero_iff
#print axioms OR.PerfectInformation.centipedeMover_eq_one_iff
#print axioms OR.PerfectInformation.centipedeForm
#print axioms OR.PerfectInformation.centipede_mem_iff
#print axioms OR.PerfectInformation.centipede_mem_append_singleton
#print axioms OR.PerfectInformation.centipede_player
#print axioms OR.PerfectInformation.centipede_player_replicate
#print axioms OR.PerfectInformation.centipede_isNonterminal_iff
#print axioms OR.PerfectInformation.centipede_isNonterminal_replicate
#print axioms OR.PerfectInformation.centipede_replicate_mem
#print axioms OR.PerfectInformation.centipede_mem_of_isNonterminal
#print axioms OR.PerfectInformation.centipede_isFiniteTerminal_C
#print axioms OR.PerfectInformation.centipede_isFiniteTerminal_S
#print axioms OR.PerfectInformation.centC
#print axioms OR.PerfectInformation.centS
#print axioms OR.PerfectInformation.centS_val
#print axioms OR.PerfectInformation.centS_eq
#print axioms OR.PerfectInformation.centS_ne_centC
#print axioms OR.PerfectInformation.centipede_isFinite
#print axioms OR.PerfectInformation.centipedeAct
#print axioms OR.PerfectInformation.centipedeAct_eq
#print axioms OR.PerfectInformation.centipedeAct_congr
#print axioms OR.PerfectInformation.centipedeAct_of_others
#print axioms OR.PerfectInformation.centipedeStrat
#print axioms OR.PerfectInformation.centipedeProfile
#print axioms OR.PerfectInformation.centipedeAct_of_strat
#print axioms OR.PerfectInformation.centipedeAct_profile
#print axioms OR.PerfectInformation.centipedeAct_update
#print axioms OR.PerfectInformation.centipede_outcomeFrom_spec
#print axioms OR.PerfectInformation.centipede_outcomeFrom_eq_S
#print axioms OR.PerfectInformation.centipede_outcomeFrom_eq_C
#print axioms OR.PerfectInformation.centipede_outcome_eq_S
#print axioms OR.PerfectInformation.centipede_outcome_eq_C
#print axioms OR.PerfectInformation.centipede_outcome_spec
#print axioms OR.PerfectInformation.CentipedePrefs
#print axioms OR.PerfectInformation.IsCentipedePref
#print axioms OR.PerfectInformation.IsCentipedePref.mk
#print axioms OR.PerfectInformation.IsCentipedePref.mid
#print axioms OR.PerfectInformation.IsCentipedePref.last_one
#print axioms OR.PerfectInformation.IsCentipedePref.last_two
#print axioms OR.PerfectInformation.centipedeGame
#print axioms OR.PerfectInformation.centipedeMover_sub_two
#print axioms OR.PerfectInformation.centipedeMover_sub_one
#print axioms OR.PerfectInformation.IsCentipedePref.strict_stop
#print axioms OR.PerfectInformation.IsCentipedePref.strict_last
#print axioms OR.PerfectInformation.centipedeStopAll
#print axioms OR.PerfectInformation.centipedeStopAll_eq
#print axioms OR.PerfectInformation.centipede_outcomeFrom_stop
#print axioms OR.PerfectInformation.centipede_outcomeFrom_stopAll_continue
#print axioms OR.PerfectInformation.centipede_stopAll_strict
#print axioms OR.PerfectInformation.claim_6_5_h
#print axioms OR.PerfectInformation.claim_6_5_i
#print axioms OR.PerfectInformation.claim_6_5_j
#print axioms OR.PerfectInformation.reducedForm_isNashEquilibrium_lift
#print axioms OR.PerfectInformation.reducedForm_isNashEquilibrium_of
#print axioms OR.PerfectInformation.centipedeAct_congr_of
#print axioms OR.PerfectInformation.centipede_isEquivalent_zero
#print axioms OR.PerfectInformation.centipede_isEquivalent_one
#print axioms OR.PerfectInformation.claim_6_5_k
#print axioms OR.PerfectInformation.centipedePayList
#print axioms OR.PerfectInformation.centipedePay
#print axioms OR.PerfectInformation.centipedePay_S
#print axioms OR.PerfectInformation.centipedePay_C
#print axioms OR.PerfectInformation.figure_107_1
#print axioms OR.PerfectInformation.centipedePay_isCentipedePref
#print axioms OR.PerfectInformation.centipedePayGame
#print axioms OR.PerfectInformation.centipedePayGame_equilibria
#print axioms OR.PerfectInformation.IsEpsEquilibrium
#print axioms OR.PerfectInformation.centipedePay_S_le
#print axioms OR.PerfectInformation.centipedePay_S_ge
#print axioms OR.PerfectInformation.centipedePay_C_le
#print axioms OR.PerfectInformation.exercise_108_1_of_le
#print axioms OR.PerfectInformation.exercise_108_1
#print axioms OR.PerfectInformation.ExtensiveGameForm.act_of_others
#print axioms OR.PerfectInformation.ExtensiveGameForm.act_update_deviateAt_of_ne
#print axioms OR.PerfectInformation.chainStoreNext
#print axioms OR.PerfectInformation.chainStorePos
#print axioms OR.PerfectInformation.chainStoreCount
#print axioms OR.PerfectInformation.chainStorePos_nil
#print axioms OR.PerfectInformation.chainStorePos_append_singleton
#print axioms OR.PerfectInformation.chainStoreCount_append_singleton
#print axioms OR.PerfectInformation.chainStoreCount_le_append
#print axioms OR.PerfectInformation.chainStoreForm
#print axioms OR.PerfectInformation.chainStore_mem_iff
#print axioms OR.PerfectInformation.chainStore_mem_append_singleton
#print axioms OR.PerfectInformation.chainStore_isNonterminal_iff
#print axioms OR.PerfectInformation.chainStore_mem_of_isNonterminal
#print axioms OR.PerfectInformation.chainStore_lt_of_pending
#print axioms OR.PerfectInformation.chainStorePos_of_not_isNonterminal
#print axioms OR.PerfectInformation.chainStore_player_of_pending
#print axioms OR.PerfectInformation.chainStore_player_of_not_pending
#print axioms OR.PerfectInformation.chainStore_length_le
#print axioms OR.PerfectInformation.chainStore_hasFiniteHorizon
#print axioms OR.PerfectInformation.chainStore_isFinite
#print axioms OR.PerfectInformation.chainStoreChunk
#print axioms OR.PerfectInformation.chainStoreFlatten
#print axioms OR.PerfectInformation.chainStoreFlatten_append_singleton
#print axioms OR.PerfectInformation.chainStorePos_flatten
#print axioms OR.PerfectInformation.chainStorePos_flatten_in
#print axioms OR.PerfectInformation.chainStore_parse
#print axioms OR.PerfectInformation.chainStoreCount_flatten
#print axioms OR.PerfectInformation.chainStoreCount_flatten_in
#print axioms OR.PerfectInformation.claim_6_5_b_histories
#print axioms OR.PerfectInformation.claim_6_5_b_player
#print axioms OR.PerfectInformation.chainStoreCityCS
#print axioms OR.PerfectInformation.chainStoreCityEnt
#print axioms OR.PerfectInformation.figure_105_1
#print axioms OR.PerfectInformation.chainStoreEvent
#print axioms OR.PerfectInformation.chainStorePayAux
#print axioms OR.PerfectInformation.chainStorePayList
#print axioms OR.PerfectInformation.chainStorePayAux_append
#print axioms OR.PerfectInformation.chainStorePayList_nil
#print axioms OR.PerfectInformation.chainStorePayList_append_singleton
#print axioms OR.PerfectInformation.chainStorePay
#print axioms OR.PerfectInformation.chainStoreGame
#print axioms OR.PerfectInformation.chainStorePayList_flatten_cs
#print axioms OR.PerfectInformation.chainStorePayList_flatten_ent
#print axioms OR.PerfectInformation.claim_6_5_b_payoff
#print axioms OR.PerfectInformation.chainStorePay_outcomeFrom_step
#print axioms OR.PerfectInformation.chainStorePay_outcomeFrom_terminal
#print axioms OR.PerfectInformation.chainStore_value_le
#print axioms OR.PerfectInformation.chainStore_value_ge
#print axioms OR.PerfectInformation.chainStore_value_settled
#print axioms OR.PerfectInformation.chainStore_flatten_mem
#print axioms OR.PerfectInformation.chainStore_flatten_isNonterminal
#print axioms OR.PerfectInformation.chainStore_flatten_in_isNonterminal
#print axioms OR.PerfectInformation.chainStore_outcome_of_follow
#print axioms OR.PerfectInformation.chainStoreStrat
#print axioms OR.PerfectInformation.chainStoreProfile
#print axioms OR.PerfectInformation.chainStore_act_profile
#print axioms OR.PerfectInformation.chainStore_pos_of_player_some
#print axioms OR.PerfectInformation.chainStore_player_of_isNonterminal
#print axioms OR.PerfectInformation.claim_6_5_c
#print axioms OR.PerfectInformation.claim_6_5_d
#print axioms OR.PerfectInformation.chainStoreSPE
#print axioms OR.PerfectInformation.chainStoreSPE_value_cs
#print axioms OR.PerfectInformation.chainStoreSPE_value_ent
#print axioms OR.PerfectInformation.chainStoreSPE_strict
#print axioms OR.PerfectInformation.claim_6_5_e
#print axioms OR.PerfectInformation.isWeaklyDominatedIn_of_isWDominatedIn
#print axioms OR.PerfectInformation.survivesIEWDAFamily_of_reflTransGen
#print axioms OR.PerfectInformation.isIEWDATerminal_of_payoff_eq
#print axioms OR.PerfectInformation.claim_6_6_d
#print axioms OR.PerfectInformation.claim_6_6_d_pref
#print axioms OR.PerfectInformation.iwdTable
#print axioms OR.PerfectInformation.iwdGame
#print axioms OR.PerfectInformation.iwdFam
#print axioms OR.PerfectInformation.IwdRowDom
#print axioms OR.PerfectInformation.IwdColDom
#print axioms OR.PerfectInformation.iwdDomRows
#print axioms OR.PerfectInformation.iwdDomCols
#print axioms OR.PerfectInformation.iwd_payoff_zero
#print axioms OR.PerfectInformation.iwd_payoff_one
#print axioms OR.PerfectInformation.iwd_mixedValue_zero
#print axioms OR.PerfectInformation.iwd_mixedValue_one
#print axioms OR.PerfectInformation.mem_iwdFam_zero
#print axioms OR.PerfectInformation.mem_iwdFam_one
#print axioms OR.PerfectInformation.claim_6_6_a_printed_false
#print axioms OR.PerfectInformation.claim_6_6_a
#print axioms OR.PerfectInformation.iwd_isWeaklyDominatedIn_row
#print axioms OR.PerfectInformation.iwd_isWeaklyDominatedIn_col
#print axioms OR.PerfectInformation.IwdRowFree
#print axioms OR.PerfectInformation.IwdColFree
#print axioms OR.PerfectInformation.iwd_not_dom_row
#print axioms OR.PerfectInformation.iwd_not_dom_col
#print axioms OR.PerfectInformation.IwdStepOK
#print axioms OR.PerfectInformation.iwd_isIEWDAStep
#print axioms OR.PerfectInformation.iwd_isIEWDATerminal
#print axioms OR.PerfectInformation.iwd_not_terminal
#print axioms OR.PerfectInformation.iwd_survives_of_path
#print axioms OR.PerfectInformation.IwdEntry
#print axioms OR.PerfectInformation.iwd_chain_mem
#print axioms OR.PerfectInformation.iwd_survives_final
#print axioms OR.PerfectInformation.iwdRow
#print axioms OR.PerfectInformation.iwdCol
#print axioms OR.PerfectInformation.fig109_1Pay
#print axioms OR.PerfectInformation.fig109_1Game
#print axioms OR.PerfectInformation.fig93_1_H_finite
#print axioms OR.PerfectInformation.fig93_1_terminal_cases
#print axioms OR.PerfectInformation.fig109_1_no_indifference
#print axioms OR.PerfectInformation.fig93_1_t_B
#print axioms OR.PerfectInformation.fig93_1_t_AD
#print axioms OR.PerfectInformation.fig93_1_t_ACE
#print axioms OR.PerfectInformation.fig93_1_t_ACF
#print axioms OR.PerfectInformation.fig109_1_isSubgamePerfect_BE_D
#print axioms OR.PerfectInformation.fig109_1U₁
#print axioms OR.PerfectInformation.fig109_1U₂
#print axioms OR.PerfectInformation.figure_109_1
#print axioms OR.PerfectInformation.claim_6_6_e
#print axioms OR.PerfectInformation.fig110_1Histories
#print axioms OR.PerfectInformation.fig110_1Player
#print axioms OR.PerfectInformation.fig110_1Form
#print axioms OR.PerfectInformation.fig110_1Label
#print axioms OR.PerfectInformation.fig110_1Pay
#print axioms OR.PerfectInformation.fig110_1Game
#print axioms OR.PerfectInformation.fig110_1_isNonterminal_iff
#print axioms OR.PerfectInformation.fig110_1_nt_nil
#print axioms OR.PerfectInformation.fig110_1_nt_A
#print axioms OR.PerfectInformation.fig110_1_nt_B
#print axioms OR.PerfectInformation.fig110_1_H_finite
#print axioms OR.PerfectInformation.fig110_1Strat1
#print axioms OR.PerfectInformation.fig110_1Strat2
#print axioms OR.PerfectInformation.fig110_1_profile_cases
#print axioms OR.PerfectInformation.fig110_1Path
#print axioms OR.PerfectInformation.fig110_1Path_isFiniteTerminal
#print axioms OR.PerfectInformation.fig110_1_outcome
#print axioms OR.PerfectInformation.fig110_1_outcomeFrom
#print axioms OR.PerfectInformation.fig110_1_outcomeFrom_terminal
#print axioms OR.PerfectInformation.fig110_1_isSubgamePerfect_iff
#print axioms OR.PerfectInformation.fig110_1U₁
#print axioms OR.PerfectInformation.fig110_1U₂
#print axioms OR.PerfectInformation.figure_110_1
#print axioms OR.PerfectInformation.iwdRow_eq_two
#print axioms OR.PerfectInformation.claim_6_6_f
#print axioms OR.PerfectInformation.fig110iiMReach
#print axioms OR.PerfectInformation.fig110_1_not_nash_AL
#print axioms OR.PerfectInformation.claim_6_6_g
#print axioms OR.PerfectInformation.bos3Pay
#print axioms OR.PerfectInformation.coordPay
#print axioms OR.PerfectInformation.ex110HTS
#print axioms OR.PerfectInformation.ex110Form
#print axioms OR.PerfectInformation.ex110Pay
#print axioms OR.PerfectInformation.ex110Game
#print axioms OR.PerfectInformation.ex110_nt_nil
#print axioms OR.PerfectInformation.ex110_nt_concert
#print axioms OR.PerfectInformation.ex110_term2
#print axioms OR.PerfectInformation.ex110_book_terminal
#print axioms OR.PerfectInformation.ex110Prof
#print axioms OR.PerfectInformation.ex110Prof_concert
#print axioms OR.PerfectInformation.ex110Prof_book
#print axioms OR.PerfectInformation.ex110Prof_nil_concert
#print axioms OR.PerfectInformation.ex110Prof_outcome
#print axioms OR.PerfectInformation.ex110Prof_concert'
#print axioms OR.PerfectInformation.ex110_outcome_book
#print axioms OR.PerfectInformation.ex110_outcome_two
#print axioms OR.PerfectInformation.ex110Row
#print axioms OR.PerfectInformation.ex110U₁
#print axioms OR.PerfectInformation.ex110U₂
#print axioms OR.PerfectInformation.figure_111_1
#print axioms OR.PerfectInformation.claim_6_6_h
#print axioms OR.PerfectInformation.ex110_book_isSubgamePerfect
#print axioms OR.PerfectInformation.burnPay
#print axioms OR.PerfectInformation.burnGame
#print axioms OR.PerfectInformation.burnProf
#print axioms OR.PerfectInformation.burnProf_single
#print axioms OR.PerfectInformation.burn_nt_nil
#print axioms OR.PerfectInformation.burnProf_nil
#print axioms OR.PerfectInformation.burnProf_outcome
#print axioms OR.PerfectInformation.claim_6_6_j
#print axioms OR.PerfectInformation.burn_SS_isSubgamePerfect
#print axioms OR.PerfectInformation.ex110MReach
#print axioms OR.PerfectInformation.example_110_1
#print axioms OR.PerfectInformation.burnRow
#print axioms OR.PerfectInformation.burnCol
#print axioms OR.PerfectInformation.burnU₁
#print axioms OR.PerfectInformation.burnU₂
#print axioms OR.PerfectInformation.coordU₁
#print axioms OR.PerfectInformation.coordU₂
#print axioms OR.PerfectInformation.figure_112_1
#print axioms OR.PerfectInformation.figure_114_1_reduced
#print axioms OR.PerfectInformation.burnMReach
#print axioms OR.PerfectInformation.coordMReach
#print axioms OR.PerfectInformation.burnRowCol_zero
#print axioms OR.PerfectInformation.example_111_1
#print axioms OR.PerfectInformation.burnMix
#print axioms OR.PerfectInformation.example_111_1_mixed
#print axioms OR.PerfectInformation.exercise_114_2
#print axioms OR.PerfectInformation.claim_6_6_k
#print axioms OR.PerfectInformation.claim_6_6_l
#print axioms OR.PerfectInformation.b114Bos
#print axioms OR.PerfectInformation.b114Outcome
#print axioms OR.PerfectInformation.b114Pay
#print axioms OR.PerfectInformation.b114Row
#print axioms OR.PerfectInformation.b114Col
#print axioms OR.PerfectInformation.b114U₁
#print axioms OR.PerfectInformation.b114U₂
#print axioms OR.PerfectInformation.exercise_114_1_table
#print axioms OR.PerfectInformation.exercise_114_1_1
#print axioms OR.PerfectInformation.exercise_114_1_2
#print axioms OR.PerfectInformation.b114kMaskOf
#print axioms OR.PerfectInformation.b114kP1Data
#print axioms OR.PerfectInformation.b114kP2Data
#print axioms OR.PerfectInformation.b114kW1Data
#print axioms OR.PerfectInformation.b114kW2Data
#print axioms OR.PerfectInformation.b114kP1
#print axioms OR.PerfectInformation.b114kP2
#print axioms OR.PerfectInformation.b114kW1
#print axioms OR.PerfectInformation.b114kW2
#print axioms OR.PerfectInformation.b114kWSum1
#print axioms OR.PerfectInformation.b114kWSum2
#print axioms OR.PerfectInformation.b114kFree1
#print axioms OR.PerfectInformation.b114kFree2
#print axioms OR.PerfectInformation.b114kDMask
#print axioms OR.PerfectInformation.b114kTab
#print axioms OR.PerfectInformation.b114kSlot
#print axioms OR.PerfectInformation.b114kMem
#print axioms OR.PerfectInformation.b114kAllSub
#print axioms OR.PerfectInformation.b114kPDom1
#print axioms OR.PerfectInformation.b114kPDom2
#print axioms OR.PerfectInformation.b114kAnyPureDom
#print axioms OR.PerfectInformation.b114kGood
#print axioms OR.PerfectInformation.b114kCheckState
#print axioms OR.PerfectInformation.b114kCheckRange
#print axioms OR.PerfectInformation.b114k_full_slot
#print axioms OR.PerfectInformation.b114k_tab_length
#print axioms OR.PerfectInformation.b114k_chunk_0
#print axioms OR.PerfectInformation.b114k_chunk_1
#print axioms OR.PerfectInformation.b114k_chunk_2
#print axioms OR.PerfectInformation.b114k_chunk_3
#print axioms OR.PerfectInformation.b114k_chunk_4
#print axioms OR.PerfectInformation.b114k_chunk_5
#print axioms OR.PerfectInformation.b114k_chunk_6
#print axioms OR.PerfectInformation.b114k_chunk_7
#print axioms OR.PerfectInformation.b114k_chunk_8
#print axioms OR.PerfectInformation.b114k_chunk_9
#print axioms OR.PerfectInformation.b114k_chunk_10
#print axioms OR.PerfectInformation.b114k_chunk_11
#print axioms OR.PerfectInformation.b114k_chunk_12
#print axioms OR.PerfectInformation.b114k_chunk_13
#print axioms OR.PerfectInformation.b114k_chunk_14
#print axioms OR.PerfectInformation.b114k_chunk_15
#print axioms OR.PerfectInformation.b114k_chunk_16
#print axioms OR.PerfectInformation.b114k_chunk_17
#print axioms OR.PerfectInformation.b114k_chunk_18
#print axioms OR.PerfectInformation.b114k_chunk_19
#print axioms OR.PerfectInformation.b114k_chunk_20
#print axioms OR.PerfectInformation.b114k_chunk_21
#print axioms OR.PerfectInformation.b114k_chunk_22
#print axioms OR.PerfectInformation.b114k_chunk_23
#print axioms OR.PerfectInformation.b114k_chunk_24
#print axioms OR.PerfectInformation.b114k_chunk_25
#print axioms OR.PerfectInformation.b114k_chunk_26
#print axioms OR.PerfectInformation.b114k_chunk_27
#print axioms OR.PerfectInformation.b114k_chunk_28
#print axioms OR.PerfectInformation.b114k_chunk_29
#print axioms OR.PerfectInformation.b114k_chunk_30
#print axioms OR.PerfectInformation.b114k_chunk_31
#print axioms OR.PerfectInformation.b114k_chunk_32
#print axioms OR.PerfectInformation.b114k_chunk_33
#print axioms OR.PerfectInformation.b114k_chunk_34
#print axioms OR.PerfectInformation.b114k_chunk_35
#print axioms OR.PerfectInformation.b114k_chunk_36
#print axioms OR.PerfectInformation.b114k_chunk_37
#print axioms OR.PerfectInformation.b114k_chunk_38
#print axioms OR.PerfectInformation.b114k_chunk_39
#print axioms OR.PerfectInformation.b114k_chunk_40
#print axioms OR.PerfectInformation.b114k_chunk_41
#print axioms OR.PerfectInformation.b114k_chunk_42
#print axioms OR.PerfectInformation.b114k_chunk_43
#print axioms OR.PerfectInformation.b114k_chunk_44
#print axioms OR.PerfectInformation.b114k_chunk_45
#print axioms OR.PerfectInformation.b114k_chunk_46
#print axioms OR.PerfectInformation.b114k_chunk_47
#print axioms OR.PerfectInformation.b114k_chunk_48
#print axioms OR.PerfectInformation.b114k_chunk_49
#print axioms OR.PerfectInformation.b114k_chunk_50
#print axioms OR.PerfectInformation.b114k_chunk_51
#print axioms OR.PerfectInformation.b114k_chunk_52
#print axioms OR.PerfectInformation.b114k_chunk_53
#print axioms OR.PerfectInformation.b114k_chunk_54
#print axioms OR.PerfectInformation.b114k_chunk_55
#print axioms OR.PerfectInformation.b114k_chunk_56
#print axioms OR.PerfectInformation.b114k_chunk_57
#print axioms OR.PerfectInformation.b114k_chunk_58
#print axioms OR.PerfectInformation.b114k_chunk_59
#print axioms OR.PerfectInformation.b114k_chunk_60
#print axioms OR.PerfectInformation.b114k_chunk_61
#print axioms OR.PerfectInformation.b114k_chunk_62
#print axioms OR.PerfectInformation.b114k_chunk_63
#print axioms OR.PerfectInformation.b114k_chunk_64
#print axioms OR.PerfectInformation.b114k_chunk_65
#print axioms OR.PerfectInformation.b114k_chunk_66
#print axioms OR.PerfectInformation.b114k_chunk_67
#print axioms OR.PerfectInformation.b114k_chunk_68
#print axioms OR.PerfectInformation.b114k_chunk_69
#print axioms OR.PerfectInformation.b114k_chunk_70
#print axioms OR.PerfectInformation.b114k_chunk_71
#print axioms OR.PerfectInformation.b114k_chunk_72
#print axioms OR.PerfectInformation.b114k_chunk_73
#print axioms OR.PerfectInformation.b114k_chunk_74
#print axioms OR.PerfectInformation.b114k_chunk_75
#print axioms OR.PerfectInformation.b114k_chunk_76
#print axioms OR.PerfectInformation.b114k_chunk_77
#print axioms OR.PerfectInformation.b114k_chunk_78
#print axioms OR.PerfectInformation.b114k_chunk_79
#print axioms OR.PerfectInformation.b114k_chunk_80
#print axioms OR.PerfectInformation.b114k_chunk_81
#print axioms OR.PerfectInformation.b114k_chunk_82
#print axioms OR.PerfectInformation.b114k_chunk_83
#print axioms OR.PerfectInformation.b114k_chunk_84
#print axioms OR.PerfectInformation.b114k_chunk_85
#print axioms OR.PerfectInformation.b114k_chunk_86
#print axioms OR.PerfectInformation.b114k_chunk_87
#print axioms OR.PerfectInformation.b114k_chunk_88
#print axioms OR.PerfectInformation.b114k_chunk_89
#print axioms OR.PerfectInformation.b114k_chunk_90
#print axioms OR.PerfectInformation.b114k_chunk_91
#print axioms OR.PerfectInformation.b114k_chunk_92
#print axioms OR.PerfectInformation.b114k_chunk_93
#print axioms OR.PerfectInformation.b114k_chunk_94
#print axioms OR.PerfectInformation.b114k_chunk_95
#print axioms OR.PerfectInformation.b114k_chunk_96
#print axioms OR.PerfectInformation.b114k_chunk_97
#print axioms OR.PerfectInformation.b114k_chunk_98
#print axioms OR.PerfectInformation.b114k_chunk_99
#print axioms OR.PerfectInformation.b114k_chunk_100
#print axioms OR.PerfectInformation.b114k_chunk_101
#print axioms OR.PerfectInformation.b114k_chunk_102
#print axioms OR.PerfectInformation.b114k_chunk_103
#print axioms OR.PerfectInformation.b114k_chunk_104
#print axioms OR.PerfectInformation.b114k_chunk_105
#print axioms OR.PerfectInformation.b114k_chunk_106
#print axioms OR.PerfectInformation.b114k_chunk_107
#print axioms OR.PerfectInformation.b114k_chunk_108
#print axioms OR.PerfectInformation.b114k_chunk_109
#print axioms OR.PerfectInformation.b114k_chunk_110
#print axioms OR.PerfectInformation.b114k_chunk_111
#print axioms OR.PerfectInformation.b114k_chunk_112
#print axioms OR.PerfectInformation.b114k_chunk_113
#print axioms OR.PerfectInformation.b114k_chunk_114
#print axioms OR.PerfectInformation.b114k_chunk_115
#print axioms OR.PerfectInformation.b114k_chunk_116
#print axioms OR.PerfectInformation.b114k_chunk_117
#print axioms OR.PerfectInformation.b114k_chunk_118
#print axioms OR.PerfectInformation.b114k_chunk_119
#print axioms OR.PerfectInformation.b114k_chunk_120
#print axioms OR.PerfectInformation.b114k_chunk_121
#print axioms OR.PerfectInformation.b114k_chunk_122
#print axioms OR.PerfectInformation.b114k_chunk_123
#print axioms OR.PerfectInformation.b114k_chunk_124
#print axioms OR.PerfectInformation.b114k_chunk_125
#print axioms OR.PerfectInformation.b114k_chunk_126
#print axioms OR.PerfectInformation.b114k_chunk_127
#print axioms OR.PerfectInformation.b114k_chunk_128
#print axioms OR.PerfectInformation.b114k_chunk_129
#print axioms OR.PerfectInformation.b114k_chunk_130
#print axioms OR.PerfectInformation.b114k_rec_and
#print axioms OR.PerfectInformation.b114k_rec_or
#print axioms OR.PerfectInformation.b114k_rec_sum
#print axioms OR.PerfectInformation.b114k_maskOf_testBit
#print axioms OR.PerfectInformation.b114k_P1_eq
#print axioms OR.PerfectInformation.b114k_P2_eq
#print axioms OR.PerfectInformation.b114k_W1_pos
#print axioms OR.PerfectInformation.b114k_W2_pos
#print axioms OR.PerfectInformation.b114kState
#print axioms OR.PerfectInformation.B114kListed
#print axioms OR.PerfectInformation.b114k_mem_state_one
#print axioms OR.PerfectInformation.b114k_mem_state_two
#print axioms OR.PerfectInformation.b114k_wsum1
#print axioms OR.PerfectInformation.b114k_wsum2
#print axioms OR.PerfectInformation.b114k_free1
#print axioms OR.PerfectInformation.b114k_free2
#print axioms OR.PerfectInformation.b114k_dmask_testBit
#print axioms OR.PerfectInformation.b114k_allSub
#print axioms OR.PerfectInformation.b114k_listed_of_mem
#print axioms OR.PerfectInformation.b114k_range
#print axioms OR.PerfectInformation.b114k_slots
#print axioms OR.PerfectInformation.b114k_listed_check
#print axioms OR.PerfectInformation.b114k_step
#print axioms OR.PerfectInformation.b114k_full_listed
#print axioms OR.PerfectInformation.b114k_chain
#print axioms OR.PerfectInformation.b114k_pdom1
#print axioms OR.PerfectInformation.b114k_pdom2
#print axioms OR.PerfectInformation.b114k_good
#print axioms OR.PerfectInformation.b114k_good_cases
#print axioms OR.PerfectInformation.exercise_114_1_1_every_order
#print axioms OR.PerfectInformation.exercise_114_1_1_every_order_outcome
