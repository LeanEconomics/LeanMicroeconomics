/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORStrategicGames.NashEquilibrium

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
