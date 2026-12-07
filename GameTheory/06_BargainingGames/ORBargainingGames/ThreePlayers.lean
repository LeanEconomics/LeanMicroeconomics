/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORBargainingGames.OneDeviation
import ORPerfectInformation.Extensions

/-!
# More than two players (O&R §7.4.5, pp. 130-131)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 7, §7.4.5 "More Than Two Players"
and Exercise 131.1.

* **The game** (p. 130): `threeForm X` (actions `X ⊕ Bool`; a period is a proposal by player
  `t mod 3`, considered first by `t + 1 (mod 3)` and, if he accepts, by `t + 2 (mod 3)`; any
  rejection starts period `t + 1`). Histories are tracked by the automaton `tstep`; the
  rejected rounds are `trounds rs` (`rs : List (X × Bool)`, `true` when the first responder
  accepted and the second rejected). Outcomes `threeOutcome` in `(X × T) ∪ {D}`;
  `threeGame pref` (preferences over outcomes) and the book's game `threePieGame δ`
  (`X = Δ` the three-player pie `Pie3`, `uᵢ(x, t) = δᵗ xᵢ`, `uᵢ(D) = 0`).
* **Outcome calculus and subgame perfection**: `tcell`, `tcell_rounds_eq`,
  `tcell_propose_cases`, `tcell_first_cases`, `le_of_tcell_rounds`; the one deviation property
  (`threePieGame_infiniteHistoriesWorst` and OneDeviation's general theorem) and the sufficient
  condition `three_isSubgamePerfect_of_cells`; profiles from parsed histories `tProfile`.
* **The four-state equilibria** (`claim_7_4_o`, `claim_7_4_p`, `claim_7_4_q`): for
  `1/2 ≤ δ < 1` and every agreement `x` the profile `fsProfile δ x` (states `x, e¹, e², e³`) is
  a subgame perfect equilibrium with outcome `(x, 0)`; the threshold `δ ≥ 1/2` is needed by the
  construction (`fsProfile_not_isSubgamePerfect` for `δ < 1/2`).
* **Exercise 131.1**: every stationary subgame perfect equilibrium has outcome `(x*, 0)` with
  `x*ₖ = δᵏ⁻¹/(1 + δ + δ²)` (`exercise_131_1`), the proposals are determined
  (`exercise_131_1_proposals`), one exists (`exercise_131_1_exists`), but the stationary
  equilibrium strategies are not unique (`exercise_131_1_printed_false`).

Departures: `D` is valued `0` (worst, condition C1; the book does not rank it); the
stationary equilibrium is unique only in its proposals and outcome.
-/

namespace OR.BargainingGames

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation

variable {X : Type*}

/-! ### Histories of the three-player game -/

/-- The rejected rounds `rs` of the three-player game as a history: a round `(x, false)` is
`(x, R)` (rejected by the first responder), a round `(x, true)` is `(x, A, R)` (accepted by the
first responder, rejected by the second). A proposal is `Sum.inl x`, `A` is `Sum.inr true`, `R`
is `Sum.inr false`. -/
def trounds : List (X × Bool) → List (X ⊕ Bool)
  | [] => []
  | (x, false) :: rs => Sum.inl x :: Sum.inr false :: trounds rs
  | (x, true) :: rs => Sum.inl x :: Sum.inr true :: Sum.inr false :: trounds rs

@[simp] theorem trounds_nil : trounds ([] : List (X × Bool)) = [] := rfl

@[simp] theorem trounds_cons_false (x : X) (rs : List (X × Bool)) :
    trounds ((x, false) :: rs) = Sum.inl x :: Sum.inr false :: trounds rs := rfl

@[simp] theorem trounds_cons_true (x : X) (rs : List (X × Bool)) :
    trounds ((x, true) :: rs) = Sum.inl x :: Sum.inr true :: Sum.inr false :: trounds rs := rfl

theorem trounds_concat_false (rs : List (X × Bool)) (x : X) :
    trounds (rs ++ [(x, false)]) = trounds rs ++ [Sum.inl x, Sum.inr false] := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨y, b⟩ := r
    cases b <;> simp [ih]

theorem trounds_concat_true (rs : List (X × Bool)) (x : X) :
    trounds (rs ++ [(x, true)]) = trounds rs ++ [Sum.inl x, Sum.inr true, Sum.inr false] := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨y, b⟩ := r
    cases b <;> simp [ih]

/-- The automaton reading a history: the state `some (t, p)` means period `t`, position `p`
(`0`: a proposal is due, `1`: the first responder is to respond, `2`: the second responder is
to respond, `3`: agreement reached); `none` means the sequence is not a history. -/
def tstep : Option (ℕ × ℕ) → X ⊕ Bool → Option (ℕ × ℕ)
  | some (t, 0), Sum.inl _ => some (t, 1)
  | some (t, 1), Sum.inr true => some (t, 2)
  | some (t, 1), Sum.inr false => some (t + 1, 0)
  | some (t, 2), Sum.inr true => some (t, 3)
  | some (t, 2), Sum.inr false => some (t + 1, 0)
  | _, _ => none

/-- The state of the automaton after reading `h` from the initial state (period `0`, a proposal
due). -/
def tfold (h : List (X ⊕ Bool)) : Option (ℕ × ℕ) := h.foldl tstep (some (0, 0))

theorem tstep_none (a : X ⊕ Bool) : tstep none a = none := by
  rcases a with x | b
  · rfl
  · cases b <;> rfl

theorem foldl_tstep_none (h : List (X ⊕ Bool)) : h.foldl tstep none = none := by
  induction h with
  | nil => rfl
  | cons a h ih => rw [List.foldl_cons, tstep_none, ih]

theorem tfold_append (h h' : List (X ⊕ Bool)) : tfold (h ++ h') = h'.foldl tstep (tfold h) := by
  simp only [tfold, List.foldl_append]

theorem foldl_tstep_trounds (rs : List (X × Bool)) (t : ℕ) :
    (trounds rs).foldl tstep (some (t, 0)) = some (t + rs.length, 0) := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨y, b⟩ := r
    cases b
    · rw [trounds_cons_false, List.foldl_cons, List.foldl_cons]
      change (trounds rs).foldl tstep (some (t + 1, 0)) = _
      rw [ih]
      simp only [List.length_cons, Option.some.injEq, Prod.mk.injEq, and_true]
      omega
    · rw [trounds_cons_true, List.foldl_cons, List.foldl_cons, List.foldl_cons]
      change (trounds rs).foldl tstep (some (t + 1, 0)) = _
      rw [ih]
      simp only [List.length_cons, Option.some.injEq, Prod.mk.injEq, and_true]
      omega

theorem tfold_trounds (rs : List (X × Bool)) : tfold (trounds rs) = some (rs.length, 0) := by
  rw [tfold, foldl_tstep_trounds, Nat.zero_add]

theorem tfold_propose (rs : List (X × Bool)) (y : X) :
    tfold (trounds rs ++ [Sum.inl y]) = some (rs.length, 1) := by
  rw [tfold_append, tfold_trounds]
  rfl

theorem tfold_first (rs : List (X × Bool)) (y : X) :
    tfold (trounds rs ++ [Sum.inl y, Sum.inr true]) = some (rs.length, 2) := by
  rw [tfold_append, tfold_trounds]
  rfl

theorem tfold_agree (rs : List (X × Bool)) (y : X) :
    tfold (trounds rs ++ [Sum.inl y, Sum.inr true, Sum.inr true]) = some (rs.length, 3) := by
  rw [tfold_append, tfold_trounds]
  rfl

/-- Every history is of type I (`trounds rs`), type II (a proposal is pending before the first
responder), type III (the first responder has accepted) or an agreement. -/
theorem threeHist_cases (h : List (X ⊕ Bool)) (hh : tfold h ≠ none) :
    (∃ rs, h = trounds rs) ∨ (∃ rs y, h = trounds rs ++ [Sum.inl y]) ∨
      (∃ rs y, h = trounds rs ++ [Sum.inl y, Sum.inr true]) ∨
      ∃ rs y, h = trounds rs ++ [Sum.inl y, Sum.inr true, Sum.inr true] := by
  induction h using List.reverseRecOn with
  | nil => exact Or.inl ⟨[], rfl⟩
  | append_singleton h a ih =>
    have hh0 : tfold h ≠ none := fun e => hh (by rw [tfold_append, e]; exact foldl_tstep_none _)
    rcases ih hh0 with ⟨rs, rfl⟩ | ⟨rs, y, rfl⟩ | ⟨rs, y, rfl⟩ | ⟨rs, y, rfl⟩
    · rcases a with y | b
      · exact Or.inr (Or.inl ⟨rs, y, rfl⟩)
      · exfalso
        apply hh
        rw [tfold_append, tfold_trounds]
        cases b <;> rfl
    · rcases a with z | b
      · exfalso
        apply hh
        rw [tfold_append, tfold_propose]
        rfl
      · cases b
        · exact Or.inl ⟨rs ++ [(y, false)], by rw [trounds_concat_false]; simp⟩
        · exact Or.inr (Or.inr (Or.inl ⟨rs, y, by simp⟩))
    · rcases a with z | b
      · exfalso
        apply hh
        rw [tfold_append, tfold_first]
        rfl
      · cases b
        · exact Or.inl ⟨rs ++ [(y, true)], by rw [trounds_concat_true]; simp⟩
        · exact Or.inr (Or.inr (Or.inr ⟨rs, y, by simp⟩))
    · exfalso
      apply hh
      rw [tfold_append, tfold_agree]
      rcases a with z | b
      · rfl
      · cases b <;> rfl

/-! ### The game form (O&R §7.4.5, p. 130) -/

/-- The residue `t mod 3` as a player (`0` is the book's player 1). -/
def per3 (t : ℕ) : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by norm_num)⟩

theorem per3_succ (t : ℕ) : per3 (t + 1) = per3 t + 1 := by
  ext
  simp only [per3, Fin.val_add, Fin.val_one]
  omega

theorem per3_add_two (t : ℕ) : per3 (t + 2) = per3 t + 2 := by
  ext
  simp only [per3, Fin.val_add, Fin.val_two]
  omega

theorem per3_add_three (t : ℕ) : per3 (t + 3) = per3 t := by
  ext
  simp only [per3]
  omega

theorem per3_val (j : Fin 3) : per3 j.val = j := by
  ext
  simp only [per3]
  omega

/-- **Definition** (O&R, §7.4.5, p. 130). The game form of the three-player bargaining game:
player `t mod 3` (`0` is the book's player 1) proposes in period `t`; the proposal is
considered first by `t + 1 (mod 3)`, who accepts or rejects it, and, if he accepts, by
`t + 2 (mod 3)`; if both accept the game ends, otherwise period `t + 1` starts. The histories
are the sequences accepted by the automaton `tstep`; the mover at state `(t, p)` is
`t + p (mod 3)`. -/
def threeForm (X : Type*) : ExtensiveGameForm (Fin 3) (X ⊕ Bool) where
  H := {h | tfold h ≠ none}
  nil_mem := by simp [tfold]
  mem_of_append_mem h h' hm h0 := by
    apply hm
    rw [tfold_append]
    rw [h0]
    exact foldl_tstep_none h'
  player h := match tfold h with
    | some (t, p) => per3 (t + p)
    | none => 0

theorem mem_threeForm_H {h : List (X ⊕ Bool)} : h ∈ (threeForm X).H ↔ tfold h ≠ none :=
  Iff.rfl

theorem trounds_mem (rs : List (X × Bool)) : trounds rs ∈ (threeForm X).H := by
  simp [mem_threeForm_H, tfold_trounds]

theorem trounds_propose_mem (rs : List (X × Bool)) (y : X) :
    trounds rs ++ [Sum.inl y] ∈ (threeForm X).H := by
  simp [mem_threeForm_H, tfold_propose]

theorem trounds_first_mem (rs : List (X × Bool)) (y : X) :
    trounds rs ++ [Sum.inl y, Sum.inr true] ∈ (threeForm X).H := by
  simp [mem_threeForm_H, tfold_first]

theorem trounds_agree_mem (rs : List (X × Bool)) (y : X) :
    trounds rs ++ [Sum.inl y, Sum.inr true, Sum.inr true] ∈ (threeForm X).H := by
  simp [mem_threeForm_H, tfold_agree]

theorem trounds_reject1_mem (rs : List (X × Bool)) (y : X) :
    trounds rs ++ [Sum.inl y, Sum.inr false] ∈ (threeForm X).H := by
  have := trounds_mem (rs ++ [(y, false)])
  rwa [trounds_concat_false] at this

theorem trounds_reject2_mem (rs : List (X × Bool)) (y : X) :
    trounds rs ++ [Sum.inl y, Sum.inr true, Sum.inr false] ∈ (threeForm X).H := by
  have := trounds_mem (rs ++ [(y, true)])
  rwa [trounds_concat_true] at this

/-- The proposer of period `t` is player `t mod 3`. -/
theorem threeForm_player_rounds (rs : List (X × Bool)) :
    (threeForm X).player (trounds rs) = per3 rs.length := by
  change (match tfold (trounds rs) with
    | some (t, p) => per3 (t + p)
    | none => 0) = _
  rw [tfold_trounds]
  rfl

/-- The first responder of period `t` is player `t + 1 (mod 3)`. -/
theorem threeForm_player_propose (rs : List (X × Bool)) (y : X) :
    (threeForm X).player (trounds rs ++ [Sum.inl y]) = per3 rs.length + 1 := by
  change (match tfold (trounds rs ++ [Sum.inl y]) with
    | some (t, p) => per3 (t + p)
    | none => 0) = _
  rw [tfold_propose]
  exact per3_succ _

/-- The second responder of period `t` is player `t + 2 (mod 3)`. -/
theorem threeForm_player_first (rs : List (X × Bool)) (y : X) :
    (threeForm X).player (trounds rs ++ [Sum.inl y, Sum.inr true]) = per3 rs.length + 2 := by
  change (match tfold (trounds rs ++ [Sum.inl y, Sum.inr true]) with
    | some (t, p) => per3 (t + p)
    | none => 0) = _
  rw [tfold_first]
  exact per3_add_two _

theorem isNonterminal_trounds (rs : List (X × Bool)) (y : X) :
    (threeForm X).IsNonterminal (trounds rs) :=
  ⟨trounds_mem rs, Sum.inl y, trounds_propose_mem rs y⟩

theorem isNonterminal_tpropose (rs : List (X × Bool)) (y : X) :
    (threeForm X).IsNonterminal (trounds rs ++ [Sum.inl y]) :=
  ⟨trounds_propose_mem rs y, Sum.inr true, by simpa using trounds_first_mem rs y⟩

theorem isNonterminal_tfirst (rs : List (X × Bool)) (y : X) :
    (threeForm X).IsNonterminal (trounds rs ++ [Sum.inl y, Sum.inr true]) :=
  ⟨trounds_first_mem rs y, Sum.inr true, by simpa using trounds_agree_mem rs y⟩

theorem isFiniteTerminal_tagree (rs : List (X × Bool)) (y : X) :
    (threeForm X).IsFiniteTerminal (trounds rs ++ [Sum.inl y, Sum.inr true, Sum.inr true]) := by
  refine ⟨trounds_agree_mem rs y, fun a ha => ha ?_⟩
  rw [tfold_append, tfold_agree]
  rcases a with z | b
  · rfl
  · cases b <;> rfl

/-- After a history of type I the mover proposes. -/
theorem threeForm_actionSet_rounds (rs : List (X × Bool)) {a : X ⊕ Bool}
    (ha : trounds rs ++ [a] ∈ (threeForm X).H) : ∃ y, a = Sum.inl y := by
  rcases a with y | b
  · exact ⟨y, rfl⟩
  · exfalso
    apply ha
    rw [tfold_append, tfold_trounds]
    cases b <;> rfl

/-- After a history of type II the mover accepts or rejects. -/
theorem threeForm_actionSet_propose (rs : List (X × Bool)) (y : X) {a : X ⊕ Bool}
    (ha : trounds rs ++ [Sum.inl y] ++ [a] ∈ (threeForm X).H) : ∃ b : Bool, a = Sum.inr b := by
  rcases a with z | b
  · exfalso
    apply ha
    rw [tfold_append, tfold_propose]
    rfl
  · exact ⟨b, rfl⟩

/-- After a history of type III the mover accepts or rejects. -/
theorem threeForm_actionSet_first (rs : List (X × Bool)) (y : X) {a : X ⊕ Bool}
    (ha : trounds rs ++ [Sum.inl y, Sum.inr true] ++ [a] ∈ (threeForm X).H) :
    ∃ b : Bool, a = Sum.inr b := by
  rcases a with z | b
  · exfalso
    apply ha
    rw [tfold_append, tfold_first]
    rfl
  · exact ⟨b, rfl⟩

/-- The nonterminal histories are those of types I, II and III. -/
theorem threeForm_isNonterminal_cases {h : List (X ⊕ Bool)}
    (hh : (threeForm X).IsNonterminal h) :
    (∃ rs, h = trounds rs) ∨ (∃ rs y, h = trounds rs ++ [Sum.inl y]) ∨
      ∃ rs y, h = trounds rs ++ [Sum.inl y, Sum.inr true] := by
  rcases threeHist_cases h hh.1 with hI | hII | hIII | ⟨rs, y, rfl⟩
  · exact Or.inl hI
  · exact Or.inr (Or.inl hII)
  · exact Or.inr (Or.inr hIII)
  · obtain ⟨a, ha⟩ := hh.2
    exact absurd ha ((isFiniteTerminal_tagree rs y).2 a)

/-- The finite terminal histories are the agreements. -/
theorem threeForm_isFiniteTerminal_cases [Nonempty X] {h : List (X ⊕ Bool)}
    (ht : (threeForm X).IsFiniteTerminal h) :
    ∃ rs y, h = trounds rs ++ [Sum.inl y, Sum.inr true, Sum.inr true] := by
  rcases threeHist_cases h ht.1 with ⟨rs, rfl⟩ | ⟨rs, y, rfl⟩ | ⟨rs, y, rfl⟩ | hIV
  · exact absurd (isNonterminal_trounds rs (Classical.arbitrary X)).2.choose_spec (ht.2 _)
  · exact absurd (isNonterminal_tpropose rs y).2.choose_spec (ht.2 _)
  · exact absurd (isNonterminal_tfirst rs y).2.choose_spec (ht.2 _)
  · exact hIV

/-! ### Outcomes -/

/-- The period recorded by the automaton (`0` off the histories). -/
def tperiod (h : List (X ⊕ Bool)) : ℕ :=
  match tfold h with
  | some (t, _) => t
  | none => 0

/-- The outcome of a terminal history: `some (x, t)` for agreement on `x` in period `t`, `none`
for disagreement `D` (an infinite history). -/
def threeOutcome : ActionSeq (X ⊕ Bool) → Option (X × ℕ)
  | Sum.inl h =>
    match h.reverse with
    | Sum.inr true :: Sum.inr true :: Sum.inl x :: _ => some (x, tperiod h)
    | _ => none
  | Sum.inr _ => none

theorem threeOutcome_agree (rs : List (X × Bool)) (y : X) :
    threeOutcome (Sum.inl (trounds rs ++ [Sum.inl y, Sum.inr true, Sum.inr true])) =
      some (y, rs.length) := by
  have hp : tperiod (trounds rs ++ [Sum.inl y, Sum.inr true, Sum.inr true]) = rs.length := by
    unfold tperiod
    rw [tfold_agree]
  simp only [threeOutcome, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, hp]

@[simp] theorem threeOutcome_inr (z : ℕ → X ⊕ Bool) : threeOutcome (Sum.inr z) = none := rfl

/-- **Definition** (O&R, §7.4.5, p. 130). The three-player bargaining game with preferences
`≿ᵢ` over `(X × T) ∪ {D}` (encoded as `Option (X × ℕ)`), induced on terminal histories by
`threeOutcome`. -/
def threeGame (pref : Fin 3 → Option (X × ℕ) → Option (X × ℕ) → Prop)
    (hpref : ∀ i, IsPreference (pref i)) : ExtensiveGame (Fin 3) (X ⊕ Bool) where
  form := threeForm X
  pref i := consequencePref (fun z : (threeForm X).Terminal => threeOutcome z.1) (pref i)
  isPreference i := (claim_2_1_b _ (hpref i)).1

/-! ### Outcome calculus -/

/-- The member of `(X × T) ∪ {D}` reached by `s` from the history `h`. -/
noncomputable def tcell (s : Profile (threeForm X).Strategy) (h : List (X ⊕ Bool))
    (hh : h ∈ (threeForm X).H) : Option (X × ℕ) :=
  threeOutcome ((threeForm X).outcomeFrom s h hh).1

theorem tcell_congr (s : Profile (threeForm X).Strategy) {h h' : List (X ⊕ Bool)} (e : h = h')
    (hh : h ∈ (threeForm X).H) (hh' : h' ∈ (threeForm X).H) : tcell s h hh = tcell s h' hh' := by
  subst e
  rfl

theorem tcell_agree (s : Profile (threeForm X).Strategy) (rs : List (X × Bool)) (y : X) :
    tcell s (trounds rs ++ [Sum.inl y, Sum.inr true, Sum.inr true]) (trounds_agree_mem rs y) =
      some (y, rs.length) := by
  unfold tcell
  rw [(threeForm X).outcomeFrom_of_isFiniteTerminal s (isFiniteTerminal_tagree rs y)]
  exact threeOutcome_agree rs y

theorem tcell_reject1 (s : Profile (threeForm X).Strategy) (rs : List (X × Bool)) (y : X)
    (hh : trounds rs ++ [Sum.inl y, Sum.inr false] ∈ (threeForm X).H) :
    tcell s (trounds rs ++ [Sum.inl y, Sum.inr false]) hh =
      tcell s (trounds (rs ++ [(y, false)])) (trounds_mem _) :=
  tcell_congr s (trounds_concat_false rs y).symm _ _

theorem tcell_reject2 (s : Profile (threeForm X).Strategy) (rs : List (X × Bool)) (y : X)
    (hh : trounds rs ++ [Sum.inl y, Sum.inr true, Sum.inr false] ∈ (threeForm X).H) :
    tcell s (trounds rs ++ [Sum.inl y, Sum.inr true, Sum.inr false]) hh =
      tcell s (trounds (rs ++ [(y, true)])) (trounds_mem _) :=
  tcell_congr s (trounds_concat_true rs y).symm _ _

/-- At a history of type I the proposer proposes some `x`. -/
theorem tcell_rounds_eq (s : Profile (threeForm X).Strategy) (rs : List (X × Bool)) (y : X) :
    ∃ x, (threeForm X).act s (trounds rs) (isNonterminal_trounds rs y) = Sum.inl x ∧
      tcell s (trounds rs) (trounds_mem rs) =
        tcell s (trounds rs ++ [Sum.inl x]) (trounds_propose_mem rs x) := by
  have hn := isNonterminal_trounds rs y
  obtain ⟨x, hx⟩ := threeForm_actionSet_rounds rs ((threeForm X).act_mem s _ hn)
  refine ⟨x, hx, ?_⟩
  have e := (threeForm X).outcomeFrom_eq_append_act s hn
  have e2 : trounds rs ++ [(threeForm X).act s (trounds rs) hn] = trounds rs ++ [Sum.inl x] := by
    rw [hx]
  change threeOutcome _ = threeOutcome _
  rw [e]
  exact tcell_congr s e2 _ _

/-- At a history of type II the first responder accepts (and the second responder moves) or
rejects (and the next period starts). -/
theorem tcell_propose_cases (s : Profile (threeForm X).Strategy) (rs : List (X × Bool))
    (y : X) :
    ((threeForm X).act s (trounds rs ++ [Sum.inl y]) (isNonterminal_tpropose rs y) =
        Sum.inr true ∧
      tcell s (trounds rs ++ [Sum.inl y]) (trounds_propose_mem rs y) =
        tcell s (trounds rs ++ [Sum.inl y, Sum.inr true]) (trounds_first_mem rs y)) ∨
    ((threeForm X).act s (trounds rs ++ [Sum.inl y]) (isNonterminal_tpropose rs y) =
        Sum.inr false ∧
      tcell s (trounds rs ++ [Sum.inl y]) (trounds_propose_mem rs y) =
        tcell s (trounds (rs ++ [(y, false)])) (trounds_mem _)) := by
  have hn := isNonterminal_tpropose rs y
  have hm := (threeForm X).act_mem s _ hn
  have e := (threeForm X).outcomeFrom_eq_append_act s hn
  obtain ⟨b, hb⟩ := threeForm_actionSet_propose rs y hm
  have key : tcell s (trounds rs ++ [Sum.inl y]) (trounds_propose_mem rs y) =
      tcell s (trounds rs ++ [Sum.inl y] ++ [Sum.inr b]) (by rw [← hb]; exact hm) := by
    have e2 : trounds rs ++ [Sum.inl y] ++ [(threeForm X).act s _ hn] =
        trounds rs ++ [Sum.inl y] ++ [Sum.inr b] := by
      rw [hb]
    change threeOutcome _ = threeOutcome _
    rw [e]
    exact tcell_congr s e2 _ _
  cases b
  · refine Or.inr ⟨hb, key.trans ?_⟩
    have hm' : trounds rs ++ [Sum.inl y, Sum.inr false] ∈ (threeForm X).H := by
      have := trounds_mem (rs ++ [(y, false)])
      rwa [trounds_concat_false] at this
    rw [tcell_congr s (by simp) _ hm']
    exact tcell_reject1 s rs y _
  · refine Or.inl ⟨hb, key.trans (tcell_congr s (by simp) _ _)⟩

/-- At a history of type III the second responder accepts (agreement) or rejects (the next
period starts). -/
theorem tcell_first_cases (s : Profile (threeForm X).Strategy) (rs : List (X × Bool)) (y : X) :
    ((threeForm X).act s (trounds rs ++ [Sum.inl y, Sum.inr true]) (isNonterminal_tfirst rs y) =
        Sum.inr true ∧
      tcell s (trounds rs ++ [Sum.inl y, Sum.inr true]) (trounds_first_mem rs y) =
        some (y, rs.length)) ∨
    ((threeForm X).act s (trounds rs ++ [Sum.inl y, Sum.inr true]) (isNonterminal_tfirst rs y) =
        Sum.inr false ∧
      tcell s (trounds rs ++ [Sum.inl y, Sum.inr true]) (trounds_first_mem rs y) =
        tcell s (trounds (rs ++ [(y, true)])) (trounds_mem _)) := by
  have hn := isNonterminal_tfirst rs y
  have hm := (threeForm X).act_mem s _ hn
  have e := (threeForm X).outcomeFrom_eq_append_act s hn
  obtain ⟨b, hb⟩ := threeForm_actionSet_first rs y hm
  have key : tcell s (trounds rs ++ [Sum.inl y, Sum.inr true]) (trounds_first_mem rs y) =
      tcell s (trounds rs ++ [Sum.inl y, Sum.inr true] ++ [Sum.inr b])
        (by rw [← hb]; exact hm) := by
    have e2 : trounds rs ++ [Sum.inl y, Sum.inr true] ++ [(threeForm X).act s _ hn] =
        trounds rs ++ [Sum.inl y, Sum.inr true] ++ [Sum.inr b] := by
      rw [hb]
    change threeOutcome _ = threeOutcome _
    rw [e]
    exact tcell_congr s e2 _ _
  cases b
  · refine Or.inr ⟨hb, key.trans ?_⟩
    have hm' : trounds rs ++ [Sum.inl y, Sum.inr true, Sum.inr false] ∈ (threeForm X).H := by
      have := trounds_mem (rs ++ [(y, true)])
      rwa [trounds_concat_true] at this
    rw [tcell_congr s (by simp) _ hm']
    exact tcell_reject2 s rs y _
  · refine Or.inl ⟨hb, key.trans ?_⟩
    rw [tcell_congr s (by simp) _ (trounds_agree_mem rs y)]
    exact tcell_agree s rs y

/-- Whether an action is a rejection. -/
def isRej : X ⊕ Bool → Bool
  | Sum.inr false => true
  | _ => false

theorem countP_isRej_trounds (rs : List (X × Bool)) :
    (trounds rs).countP isRej = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨y, b⟩ := r
    cases b <;> simp [List.countP_cons, isRej, ih]

/-- An outcome reached from a history of type I in period `t` lies in period `t` or later. -/
theorem le_of_tcell_rounds [Nonempty X] (s : Profile (threeForm X).Strategy)
    (rs : List (X × Bool)) {z : X} {k : ℕ}
    (hc : tcell s (trounds rs) (trounds_mem rs) = some (z, k)) : rs.length ≤ k := by
  have hp := (threeForm X).isSeqPrefix_outcomeFrom s (trounds_mem rs)
  unfold tcell at hc
  generalize (threeForm X).outcomeFrom s (trounds rs) (trounds_mem rs) = w at hc hp
  obtain ⟨w | w, hw⟩ := w
  · obtain ⟨qs, y, rfl⟩ := threeForm_isFiniteTerminal_cases hw
    rw [threeOutcome_agree] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    rw [← hc.2]
    have hpre : trounds rs <+: trounds qs ++ [Sum.inl y, Sum.inr true, Sum.inr true] := hp
    have hle := hpre.sublist.countP_le (p := isRej)
    rw [countP_isRej_trounds, List.countP_append, countP_isRej_trounds] at hle
    simpa [isRej] using hle
  · simp at hc

/-! ### One-shot optimality and a sufficient condition for subgame perfection -/

/-- The member of `(X × T) ∪ {D}` reached after the first responder has accepted `y` (after the
rejected rounds `rs`) when the second responder answers `b`, the cell from the next period being
`V (rs ++ [(y, true)])`. -/
def tAfter2 (V : List (X × Bool) → Option (X × ℕ)) (b : Bool) (rs : List (X × Bool)) (y : X) :
    Option (X × ℕ) :=
  if b then some (y, rs.length) else V (rs ++ [(y, true)])

/-- The member of `(X × T) ∪ {D}` reached after the proposal `y` when the first responder answers
`b₁` and the second `b₂`. -/
def tAfter1 (V : List (X × Bool) → Option (X × ℕ)) (b1 b2 : Bool) (rs : List (X × Bool))
    (y : X) : Option (X × ℕ) :=
  if b1 then tAfter2 V b2 rs y else V (rs ++ [(y, false)])

/-- The cell at a history of type III, given the second responder's answers and the cells from
the histories of type I. -/
theorem tcell_first_of_acts (s : Profile (threeForm X).Strategy)
    (ρ2 : List (X × Bool) → X → Bool) (V : List (X × Bool) → Option (X × ℕ))
    (hρ2 : ∀ rs y, (threeForm X).act s (trounds rs ++ [Sum.inl y, Sum.inr true])
      (isNonterminal_tfirst rs y) = Sum.inr (ρ2 rs y))
    (hV : ∀ rs, tcell s (trounds rs) (trounds_mem rs) = V rs) (rs : List (X × Bool)) (y : X) :
    tcell s (trounds rs ++ [Sum.inl y, Sum.inr true]) (trounds_first_mem rs y) =
      tAfter2 V (ρ2 rs y) rs y := by
  rcases tcell_first_cases s rs y with ⟨ha, h⟩ | ⟨ha, h⟩ <;>
    rw [hρ2, Sum.inr.injEq] at ha <;> simp [tAfter2, ha, h, hV]

/-- The cell at a history of type II, given the responders' answers and the cells from the
histories of type I. -/
theorem tcell_propose_of_acts (s : Profile (threeForm X).Strategy)
    (ρ1 ρ2 : List (X × Bool) → X → Bool) (V : List (X × Bool) → Option (X × ℕ))
    (hρ1 : ∀ rs y, (threeForm X).act s (trounds rs ++ [Sum.inl y])
      (isNonterminal_tpropose rs y) = Sum.inr (ρ1 rs y))
    (hρ2 : ∀ rs y, (threeForm X).act s (trounds rs ++ [Sum.inl y, Sum.inr true])
      (isNonterminal_tfirst rs y) = Sum.inr (ρ2 rs y))
    (hV : ∀ rs, tcell s (trounds rs) (trounds_mem rs) = V rs) (rs : List (X × Bool)) (y : X) :
    tcell s (trounds rs ++ [Sum.inl y]) (trounds_propose_mem rs y) =
      tAfter1 V (ρ1 rs y) (ρ2 rs y) rs y := by
  rcases tcell_propose_cases s rs y with ⟨ha, h⟩ | ⟨ha, h⟩ <;>
    rw [hρ1, Sum.inr.injEq] at ha
  · rw [h, tcell_first_of_acts s ρ2 V hρ2 hV, tAfter1, ha]
    rfl
  · rw [h, hV, tAfter1, ha]
    rfl

/-- A sufficient condition for subgame perfection in the three-player game (whose preferences
are continuous at infinity): the responders' answers to `y` after `rs` are `ρ₁ rs y` and
`ρ₂ rs y`, the cell from every history of type I is `V`, and no one-shot deviation pays (the
proposer `t mod 3`, the first responder `t + 1`, the second responder `t + 2`). -/
theorem three_isSubgamePerfect_of_cells [Nonempty X]
    {pref : Fin 3 → Option (X × ℕ) → Option (X × ℕ) → Prop}
    {hpref : ∀ i, IsPreference (pref i)}
    (hc : IsContinuousAtInfinity (threeGame pref hpref)) (s : Profile (threeForm X).Strategy)
    (ρ1 ρ2 : List (X × Bool) → X → Bool) (V : List (X × Bool) → Option (X × ℕ))
    (hρ1 : ∀ rs y, (threeForm X).act s (trounds rs ++ [Sum.inl y])
      (isNonterminal_tpropose rs y) = Sum.inr (ρ1 rs y))
    (hρ2 : ∀ rs y, (threeForm X).act s (trounds rs ++ [Sum.inl y, Sum.inr true])
      (isNonterminal_tfirst rs y) = Sum.inr (ρ2 rs y))
    (hV : ∀ rs, tcell s (trounds rs) (trounds_mem rs) = V rs)
    (hP : ∀ rs y, pref (per3 rs.length) (V rs) (tAfter1 V (ρ1 rs y) (ρ2 rs y) rs y))
    (hA1 : ∀ rs y, pref (per3 rs.length + 1) (tAfter1 V (ρ1 rs y) (ρ2 rs y) rs y)
      (tAfter2 V (ρ2 rs y) rs y))
    (hR1 : ∀ rs y, pref (per3 rs.length + 1) (tAfter1 V (ρ1 rs y) (ρ2 rs y) rs y)
      (V (rs ++ [(y, false)])))
    (hA2 : ∀ rs y, pref (per3 rs.length + 2) (tAfter2 V (ρ2 rs y) rs y) (some (y, rs.length)))
    (hR2 : ∀ rs y, pref (per3 rs.length + 2) (tAfter2 V (ρ2 rs y) rs y)
      (V (rs ++ [(y, true)]))) :
    (threeGame pref hpref).IsSubgamePerfect s := by
  have hc2 := tcell_first_of_acts s ρ2 V hρ2 hV
  have hc1 := tcell_propose_of_acts s ρ1 ρ2 V hρ1 hρ2 hV
  refine (isSubgamePerfect_iff_noProfitableOneDeviation_of_isContinuousAtInfinity _ hc s).mpr ?_
  intro h hh a ha
  rcases threeForm_isNonterminal_cases hh with ⟨rs, rfl⟩ | ⟨rs, y, rfl⟩ | ⟨rs, y, rfl⟩
  · obtain ⟨y, rfl⟩ := threeForm_actionSet_rounds rs ha
    change pref ((threeForm X).player (trounds rs)) (tcell s (trounds rs) (trounds_mem rs))
      (tcell s (trounds rs ++ [Sum.inl y]) ha)
    rw [threeForm_player_rounds, hV, hc1]
    exact hP rs y
  · obtain ⟨b, rfl⟩ := threeForm_actionSet_propose rs y ha
    change pref ((threeForm X).player (trounds rs ++ [Sum.inl y]))
      (tcell s (trounds rs ++ [Sum.inl y]) (trounds_propose_mem rs y))
      (tcell s (trounds rs ++ [Sum.inl y] ++ [Sum.inr b]) ha)
    rw [threeForm_player_propose, hc1]
    cases b
    · rw [tcell_congr s (by simp) ha (trounds_reject1_mem rs y), tcell_reject1, hV]
      exact hR1 rs y
    · rw [tcell_congr s (by simp) ha (trounds_first_mem rs y), hc2]
      exact hA1 rs y
  · obtain ⟨b, rfl⟩ := threeForm_actionSet_first rs y ha
    change pref ((threeForm X).player (trounds rs ++ [Sum.inl y, Sum.inr true]))
      (tcell s (trounds rs ++ [Sum.inl y, Sum.inr true]) (trounds_first_mem rs y))
      (tcell s (trounds rs ++ [Sum.inl y, Sum.inr true] ++ [Sum.inr b]) ha)
    rw [threeForm_player_first, hc2]
    cases b
    · rw [tcell_congr s (by simp) ha (trounds_reject2_mem rs y), tcell_reject2, hV]
      exact hR2 rs y
    · rw [tcell_congr s (by simp) ha (trounds_agree_mem rs y), tcell_agree]
      exact hA2 rs y

/-- In a subgame perfect equilibrium the proposer cannot gain by proposing `y`. -/
theorem three_spe_propose {pref : Fin 3 → Option (X × ℕ) → Option (X × ℕ) → Prop}
    {hpref : ∀ i, IsPreference (pref i)} {s : Profile (threeForm X).Strategy}
    (hs : (threeGame pref hpref).IsSubgamePerfect s) (rs : List (X × Bool)) (y : X) :
    pref (per3 rs.length) (tcell s (trounds rs) (trounds_mem rs))
      (tcell s (trounds rs ++ [Sum.inl y]) (trounds_propose_mem rs y)) := by
  have h := hs.noProfitableOneDeviation (trounds rs) (isNonterminal_trounds rs y) (Sum.inl y)
    (trounds_propose_mem rs y)
  have hp : (threeGame pref hpref).form.player (trounds rs) = per3 rs.length :=
    threeForm_player_rounds rs
  rw [hp] at h
  exact h

/-- In a subgame perfect equilibrium the first responder cannot gain by accepting or rejecting
instead. -/
theorem three_spe_first {pref : Fin 3 → Option (X × ℕ) → Option (X × ℕ) → Prop}
    {hpref : ∀ i, IsPreference (pref i)} {s : Profile (threeForm X).Strategy}
    (hs : (threeGame pref hpref).IsSubgamePerfect s) (rs : List (X × Bool)) (y : X) :
    pref (per3 rs.length + 1) (tcell s (trounds rs ++ [Sum.inl y]) (trounds_propose_mem rs y))
        (tcell s (trounds rs ++ [Sum.inl y, Sum.inr true]) (trounds_first_mem rs y)) ∧
      pref (per3 rs.length + 1) (tcell s (trounds rs ++ [Sum.inl y]) (trounds_propose_mem rs y))
        (tcell s (trounds (rs ++ [(y, false)])) (trounds_mem _)) := by
  have hp : (threeGame pref hpref).form.player (trounds rs ++ [Sum.inl y]) =
      per3 rs.length + 1 := threeForm_player_propose rs y
  have one : ∀ (a : X ⊕ Bool) (ha : trounds rs ++ [Sum.inl y] ++ [a] ∈ (threeForm X).H),
      pref (per3 rs.length + 1) (tcell s (trounds rs ++ [Sum.inl y]) (trounds_propose_mem rs y))
        (tcell s (trounds rs ++ [Sum.inl y] ++ [a]) ha) := by
    intro a ha
    have h := hs.noProfitableOneDeviation (trounds rs ++ [Sum.inl y])
      (isNonterminal_tpropose rs y) a ha
    rw [hp] at h
    exact h
  have m1 : trounds rs ++ [Sum.inl y] ++ [Sum.inr true] ∈ (threeForm X).H := by
    simpa using trounds_first_mem rs y
  have m0 : trounds rs ++ [Sum.inl y] ++ [Sum.inr false] ∈ (threeForm X).H := by
    simpa using trounds_reject1_mem rs y
  refine ⟨?_, ?_⟩
  · have := one _ m1
    rwa [tcell_congr _ (by simp) m1 (trounds_first_mem rs y)] at this
  · have := one _ m0
    rwa [tcell_congr _ (by simp) m0 (trounds_reject1_mem rs y), tcell_reject1] at this

/-- In a subgame perfect equilibrium the second responder cannot gain by accepting or rejecting
instead. -/
theorem three_spe_second {pref : Fin 3 → Option (X × ℕ) → Option (X × ℕ) → Prop}
    {hpref : ∀ i, IsPreference (pref i)} {s : Profile (threeForm X).Strategy}
    (hs : (threeGame pref hpref).IsSubgamePerfect s) (rs : List (X × Bool)) (y : X) :
    pref (per3 rs.length + 2)
        (tcell s (trounds rs ++ [Sum.inl y, Sum.inr true]) (trounds_first_mem rs y))
        (some (y, rs.length)) ∧
      pref (per3 rs.length + 2)
        (tcell s (trounds rs ++ [Sum.inl y, Sum.inr true]) (trounds_first_mem rs y))
        (tcell s (trounds (rs ++ [(y, true)])) (trounds_mem _)) := by
  have hp : (threeGame pref hpref).form.player (trounds rs ++ [Sum.inl y, Sum.inr true]) =
      per3 rs.length + 2 := threeForm_player_first rs y
  have one : ∀ (a : X ⊕ Bool)
      (ha : trounds rs ++ [Sum.inl y, Sum.inr true] ++ [a] ∈ (threeForm X).H),
      pref (per3 rs.length + 2)
        (tcell s (trounds rs ++ [Sum.inl y, Sum.inr true]) (trounds_first_mem rs y))
        (tcell s (trounds rs ++ [Sum.inl y, Sum.inr true] ++ [a]) ha) := by
    intro a ha
    have h := hs.noProfitableOneDeviation (trounds rs ++ [Sum.inl y, Sum.inr true])
      (isNonterminal_tfirst rs y) a ha
    rw [hp] at h
    exact h
  have m1 : trounds rs ++ [Sum.inl y, Sum.inr true] ++ [Sum.inr true] ∈ (threeForm X).H := by
    simpa using trounds_agree_mem rs y
  have m0 : trounds rs ++ [Sum.inl y, Sum.inr true] ++ [Sum.inr false] ∈ (threeForm X).H := by
    simpa using trounds_reject2_mem rs y
  refine ⟨?_, ?_⟩
  · have := one _ m1
    rwa [tcell_congr _ (by simp) m1 (trounds_agree_mem rs y), tcell_agree] at this
  · have := one _ m0
    rwa [tcell_congr _ (by simp) m0 (trounds_reject2_mem rs y), tcell_reject2] at this

/-! ### Strategy profiles defined on the parsed history -/

/-- Parse a sequence of actions into its completed rejected rounds and the remainder. -/
def tdecode : List (X ⊕ Bool) → List (X × Bool) × List (X ⊕ Bool)
  | Sum.inl x :: Sum.inr false :: rest => ((x, false) :: (tdecode rest).1, (tdecode rest).2)
  | Sum.inl x :: Sum.inr true :: Sum.inr false :: rest =>
    ((x, true) :: (tdecode rest).1, (tdecode rest).2)
  | l => ([], l)

theorem tdecode_trounds_append (rs : List (X × Bool)) {tail : List (X ⊕ Bool)}
    (ht : tdecode tail = ([], tail)) : tdecode (trounds rs ++ tail) = (rs, tail) := by
  induction rs with
  | nil => simpa using ht
  | cons r rs ih =>
    obtain ⟨x, b⟩ := r
    cases b <;> simp [tdecode, ih]

theorem tdecode_trounds (rs : List (X × Bool)) : tdecode (trounds rs) = (rs, []) := by
  simpa using tdecode_trounds_append rs (tail := []) rfl

theorem tdecode_propose (rs : List (X × Bool)) (y : X) :
    tdecode (trounds rs ++ [Sum.inl y]) = (rs, [Sum.inl y]) :=
  tdecode_trounds_append rs rfl

theorem tdecode_first (rs : List (X × Bool)) (y : X) :
    tdecode (trounds rs ++ [Sum.inl y, Sum.inr true]) = (rs, [Sum.inl y, Sum.inr true]) :=
  tdecode_trounds_append rs rfl

/-- The action prescribed after a history by "propose `P rs` after the rejected rounds `rs`; as
first responder answer `ρ₁ rs y` to `y`; as second responder answer `ρ₂ rs y`". -/
def tChoice (P : List (X × Bool) → X) (ρ1 ρ2 : List (X × Bool) → X → Bool)
    (h : List (X ⊕ Bool)) : X ⊕ Bool :=
  match tdecode h with
  | (rs, [Sum.inl y]) => Sum.inr (ρ1 rs y)
  | (rs, [Sum.inl y, Sum.inr true]) => Sum.inr (ρ2 rs y)
  | (rs, _) => Sum.inl (P rs)

theorem tChoice_rounds (P : List (X × Bool) → X) (ρ1 ρ2 : List (X × Bool) → X → Bool)
    (rs : List (X × Bool)) : tChoice P ρ1 ρ2 (trounds rs) = Sum.inl (P rs) := by
  simp only [tChoice, tdecode_trounds]

theorem tChoice_propose (P : List (X × Bool) → X) (ρ1 ρ2 : List (X × Bool) → X → Bool)
    (rs : List (X × Bool)) (y : X) :
    tChoice P ρ1 ρ2 (trounds rs ++ [Sum.inl y]) = Sum.inr (ρ1 rs y) := by
  simp only [tChoice, tdecode_propose]

theorem tChoice_first (P : List (X × Bool) → X) (ρ1 ρ2 : List (X × Bool) → X → Bool)
    (rs : List (X × Bool)) (y : X) :
    tChoice P ρ1 ρ2 (trounds rs ++ [Sum.inl y, Sum.inr true]) = Sum.inr (ρ2 rs y) := by
  simp only [tChoice, tdecode_first]

theorem tChoice_mem (P : List (X × Bool) → X) (ρ1 ρ2 : List (X × Bool) → X → Bool)
    {h : List (X ⊕ Bool)} (hh : (threeForm X).IsNonterminal h) :
    h ++ [tChoice P ρ1 ρ2 h] ∈ (threeForm X).H := by
  rcases threeForm_isNonterminal_cases hh with ⟨rs, rfl⟩ | ⟨rs, y, rfl⟩ | ⟨rs, y, rfl⟩
  · rw [tChoice_rounds]
    exact trounds_propose_mem rs _
  · rw [tChoice_propose]
    cases ρ1 rs y
    · simpa using trounds_reject1_mem rs y
    · simpa using trounds_first_mem rs y
  · rw [tChoice_first]
    cases ρ2 rs y
    · simpa using trounds_reject2_mem rs y
    · simpa using trounds_agree_mem rs y

/-- The strategy profile in which, after the rejected rounds `rs`, the proposer proposes `P rs`,
and the first and second responders answer `ρ₁ rs y` and `ρ₂ rs y` to a proposal `y`. -/
def tProfile (P : List (X × Bool) → X) (ρ1 ρ2 : List (X × Bool) → X → Bool) :
    Profile (threeForm X).Strategy :=
  (threeForm X).ofChoiceProfile (tChoice P ρ1 ρ2) fun _ hh => tChoice_mem P ρ1 ρ2 hh

theorem tProfile_act_rounds (P : List (X × Bool) → X) (ρ1 ρ2 : List (X × Bool) → X → Bool)
    (rs : List (X × Bool)) (hn : (threeForm X).IsNonterminal (trounds rs)) :
    (threeForm X).act (tProfile P ρ1 ρ2) (trounds rs) hn = Sum.inl (P rs) :=
  tChoice_rounds P ρ1 ρ2 rs

theorem tProfile_act_propose (P : List (X × Bool) → X) (ρ1 ρ2 : List (X × Bool) → X → Bool)
    (rs : List (X × Bool)) (y : X) (hn : (threeForm X).IsNonterminal (trounds rs ++ [Sum.inl y])) :
    (threeForm X).act (tProfile P ρ1 ρ2) (trounds rs ++ [Sum.inl y]) hn = Sum.inr (ρ1 rs y) :=
  tChoice_propose P ρ1 ρ2 rs y

theorem tProfile_act_first (P : List (X × Bool) → X) (ρ1 ρ2 : List (X × Bool) → X → Bool)
    (rs : List (X × Bool)) (y : X)
    (hn : (threeForm X).IsNonterminal (trounds rs ++ [Sum.inl y, Sum.inr true])) :
    (threeForm X).act (tProfile P ρ1 ρ2) (trounds rs ++ [Sum.inl y, Sum.inr true]) hn =
      Sum.inr (ρ2 rs y) :=
  tChoice_first P ρ1 ρ2 rs y

/-- If both responders accept the proposal `P rs`, the profile reaches agreement on it in the
current period. -/
theorem tProfile_cell_of_accept (P : List (X × Bool) → X) (ρ1 ρ2 : List (X × Bool) → X → Bool)
    (rs : List (X × Bool)) (h1 : ρ1 rs (P rs) = true) (h2 : ρ2 rs (P rs) = true) :
    tcell (tProfile P ρ1 ρ2) (trounds rs) (trounds_mem rs) = some (P rs, rs.length) := by
  obtain ⟨x, hx, e⟩ := tcell_rounds_eq (tProfile P ρ1 ρ2) rs (P rs)
  rw [tProfile_act_rounds, Sum.inl.injEq] at hx
  subst hx
  rw [e]
  rcases tcell_propose_cases (tProfile P ρ1 ρ2) rs (P rs) with ⟨_, e1⟩ | ⟨ha, _⟩
  · rw [e1]
    rcases tcell_first_cases (tProfile P ρ1 ρ2) rs (P rs) with ⟨_, e2⟩ | ⟨ha, _⟩
    · exact e2
    · rw [tProfile_act_first, h2] at ha
      simp at ha
  · rw [tProfile_act_propose, h1] at ha
    simp at ha

/-! ### The three-player split-the-pie game (O&R p. 130) -/

/-- The three-player pie `X = {x ∈ ℝ³ : xᵢ ≥ 0, x₁ + x₂ + x₃ = 1}` (project 05's `pieDelta`). -/
abbrev Pie3 : Type := ↥pieDelta

theorem Pie3.nonneg (x : Pie3) (i : Fin 3) : 0 ≤ x.1 i := x.2.1 i

theorem Pie3.sum_eq (x : Pie3) : x.1 0 + x.1 1 + x.1 2 = 1 := by
  have := x.2.2
  simpa [Fin.sum_univ_three] using this

/-- The shares of the proposer `j` and of the two responders `j + 1`, `j + 2` add up to `1`. -/
theorem Pie3.rot_sum (x : Pie3) (j : Fin 3) : x.1 j + x.1 (j + 1) + x.1 (j + 2) = 1 := by
  have := x.sum_eq
  fin_cases j <;> simp <;> linarith

theorem Pie3.le_one (x : Pie3) (i : Fin 3) : x.1 i ≤ 1 := by
  have := x.sum_eq
  have h0 := x.nonneg 0
  have h1 := x.nonneg 1
  have h2 := x.nonneg 2
  fin_cases i <;> simp <;> linarith

/-- The payoff `δᵗ xᵢ` of agreement `(x, t)` and `0` of disagreement `D`. -/
def tVal (δ : ℝ) (i : Fin 3) : Option (Pie3 × ℕ) → ℝ
  | none => 0
  | some (x, t) => δ ^ t * x.1 i

@[simp] theorem tVal_none (δ : ℝ) (i : Fin 3) : tVal δ i none = 0 := rfl

@[simp] theorem tVal_some (δ : ℝ) (i : Fin 3) (x : Pie3) (t : ℕ) :
    tVal δ i (some (x, t)) = δ ^ t * x.1 i := rfl

theorem tVal_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (i : Fin 3) (c : Option (Pie3 × ℕ)) :
    0 ≤ tVal δ i c := by
  rcases c with _ | ⟨x, t⟩
  · exact le_rfl
  · exact mul_nonneg (pow_nonneg hδ t) (x.nonneg i)

/-- **Definition** (O&R, §7.4.5, p. 130). The three-player variant of split-the-pie: agreements
`X = Δ`, each player `i`'s preferences represented by `uᵢ(x, t) = δᵗ xᵢ`, and disagreement `D`
worth `0` (the book does not rank `D`; `0` is condition C1, p. 119). -/
def threePieGame (δ : ℝ) : ExtensiveGame (Fin 3) (Pie3 ⊕ Bool) :=
  threeGame (fun i => UtilityPref (tVal δ i))
    fun i => isPreference_of_represents (u := tVal δ i) fun _ _ => Iff.rfl

theorem threePieGame_pref (δ : ℝ) (i : Fin 3) (z w : (threeForm Pie3).Terminal) :
    (threePieGame δ).pref i z w ↔
      tVal δ i (threeOutcome w.1) ≤ tVal δ i (threeOutcome z.1) :=
  Iff.rfl

/-- In the three-player game every infinite history (outcome `D`, worth `0`) is weakly worst
for every player. -/
theorem threePieGame_infiniteHistoriesWorst {δ : ℝ} (hδ : 0 ≤ δ) :
    InfiniteHistoriesWorst (threePieGame δ) := by
  intro i z w x hx
  change tVal δ i (threeOutcome z.1) ≤ tVal δ i (threeOutcome w.1)
  rw [hx, threeOutcome_inr, tVal_none]
  exact tVal_nonneg hδ i _

/-- **The one deviation property for the three-player game** (O&R p. 130, by the argument of
Exercise 123.1): a strategy profile is a subgame perfect equilibrium iff no player can gain by
changing his action after a single history. -/
theorem threePieGame_oneDeviation {δ : ℝ} (hδ : 0 ≤ δ)
    (s : Profile (threePieGame δ).form.Strategy) :
    (threePieGame δ).IsSubgamePerfect s ↔ (threePieGame δ).NoProfitableOneDeviation s :=
  isSubgamePerfect_iff_noProfitableOneDeviation_of_infiniteHistoriesWorst _
    (threePieGame_infiniteHistoriesWorst hδ) s

/-- **Definition** (O&R, §7.4.5, p. 130): the procedure. The proposer of period `t` is player
`t mod 3`, his proposal is considered first by `t + 1 (mod 3)` and then by `t + 2 (mod 3)`, a
rejection by either starts period `t + 1`, and acceptance by both ends the game with `(x, t)`. -/
theorem def_7_4_n (rs : List (Pie3 × Bool)) (y : Pie3) :
    (threeForm Pie3).player (trounds rs) = per3 rs.length ∧
      (threeForm Pie3).player (trounds rs ++ [Sum.inl y]) = per3 rs.length + 1 ∧
      (threeForm Pie3).player (trounds rs ++ [Sum.inl y, Sum.inr true]) =
        per3 rs.length + 2 ∧
      trounds rs ++ [Sum.inl y, Sum.inr false] = trounds (rs ++ [(y, false)]) ∧
      trounds rs ++ [Sum.inl y, Sum.inr true, Sum.inr false] = trounds (rs ++ [(y, true)]) ∧
      threeOutcome (Sum.inl (trounds rs ++ [Sum.inl y, Sum.inr true, Sum.inr true])) =
        some (y, rs.length) :=
  ⟨threeForm_player_rounds rs, threeForm_player_propose rs y, threeForm_player_first rs y,
    (trounds_concat_false rs y).symm, (trounds_concat_true rs y).symm, threeOutcome_agree rs y⟩

/-! ### Profiles with threshold responses -/

/-- The unit vector `eʲ`: player `j` obtains the whole pie. -/
def unitPie (j : Fin 3) : Pie3 :=
  ⟨fun k => if k = j then 1 else 0, by
    refine ⟨fun k => ?_, ?_⟩
    · by_cases h : k = j <;> simp [h]
    · fin_cases j <;> simp⟩

theorem unitPie_self (j : Fin 3) : (unitPie j).1 j = 1 := by simp [unitPie]

theorem unitPie_ne {j k : Fin 3} (h : k ≠ j) : (unitPie j).1 k = 0 := by simp [unitPie, h]


theorem fin3_cases : ∀ d j : Fin 3, d ≠ j → d = j + 1 ∨ d = j + 2 := by decide

theorem fin3_ne : ∀ j : Fin 3, j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 2 ≠ j + 1 := by decide

theorem fin3_add : ∀ j : Fin 3, j + 1 + 1 = j + 2 ∧ j + 1 + 2 = j ∧ j + 2 + 2 = j + 1 := by
  decide

theorem fin3_cover : ∀ i j : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 2 := by decide

open Classical in
/-- The first responder's threshold rule: accept `y` iff his share is at least `δ` times his
share in `Q' rs y` (the agreement of the next period), or (only if `lax`) the second responder
is going to reject `y` anyway. -/
noncomputable def thrR1 (δ : ℝ) (Q' : List (Pie3 × Bool) → Pie3 → Pie3) (lax : Bool)
    (rs : List (Pie3 × Bool)) (y : Pie3) : Bool :=
  decide (δ * (Q' rs y).1 (per3 rs.length + 1) ≤ y.1 (per3 rs.length + 1) ∨
    (lax = true ∧ y.1 (per3 rs.length + 2) < δ * (Q' rs y).1 (per3 rs.length + 2)))

open Classical in
/-- The second responder's threshold rule: accept `y` iff his share is at least `δ` times his
share in `Q' rs y`. -/
noncomputable def thrR2 (δ : ℝ) (Q' : List (Pie3 × Bool) → Pie3 → Pie3)
    (rs : List (Pie3 × Bool)) (y : Pie3) : Bool :=
  decide (δ * (Q' rs y).1 (per3 rs.length + 2) ≤ y.1 (per3 rs.length + 2))

/-- The profile in which, after the rejected rounds `rs`, the proposer proposes `Q rs`, a
rejection of `y` leads to the agreement `Q' rs y` in the next period, and the responders use
the threshold rules `thrR1`, `thrR2`. -/
noncomputable def thrProfile (δ : ℝ) (Q : List (Pie3 × Bool) → Pie3)
    (Q' : List (Pie3 × Bool) → Pie3 → Pie3) (lax : Bool) : Profile (threeForm Pie3).Strategy :=
  tProfile Q (thrR1 δ Q' lax) (thrR2 δ Q')

theorem thrR1_eq_true {δ : ℝ} {Q' : List (Pie3 × Bool) → Pie3 → Pie3} {lax : Bool}
    {rs : List (Pie3 × Bool)} {y : Pie3}
    (h2 : δ * (Q' rs y).1 (per3 rs.length + 2) ≤ y.1 (per3 rs.length + 2)) :
    thrR1 δ Q' lax rs y = true ↔
      δ * (Q' rs y).1 (per3 rs.length + 1) ≤ y.1 (per3 rs.length + 1) := by
  simp only [thrR1, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact h
    · exact absurd h2 (not_le.mpr h)
  · exact Or.inl

/-- The threshold profile reaches agreement on `Q rs` immediately after `rs` if both responders'
thresholds are met by `Q rs`. -/
theorem thrProfile_cell {δ : ℝ} {Q : List (Pie3 × Bool) → Pie3}
    {Q' : List (Pie3 × Bool) → Pie3 → Pie3} (lax : Bool)
    (hacc1 : ∀ rs, δ * (Q' rs (Q rs)).1 (per3 rs.length + 1) ≤ (Q rs).1 (per3 rs.length + 1))
    (hacc2 : ∀ rs, δ * (Q' rs (Q rs)).1 (per3 rs.length + 2) ≤ (Q rs).1 (per3 rs.length + 2))
    (rs : List (Pie3 × Bool)) :
    tcell (thrProfile δ Q Q' lax) (trounds rs) (trounds_mem rs) = some (Q rs, rs.length) :=
  tProfile_cell_of_accept Q _ _ rs ((thrR1_eq_true (hacc2 rs)).mpr (hacc1 rs))
    (by simp only [thrR2, decide_eq_true_eq]; exact hacc2 rs)

/-- **Subgame perfection of threshold profiles** in the three-player game: if rejecting any
proposal `y` after `rs` leads to agreement on `Q' rs y` in the next period (`Q (rs ++ [(y, b)]) =
Q' rs y`), the proposal `Q rs` meets both thresholds, a proposal meeting both thresholds gives
the proposer at most `Q rs`, and the next-period agreement `Q' rs y` discounted by `δ` gives him
at most `Q rs`, then the threshold profile is a subgame perfect equilibrium. -/
theorem thrProfile_isSubgamePerfect {δ : ℝ} (hδ0 : 0 ≤ δ)
    {Q : List (Pie3 × Bool) → Pie3} {Q' : List (Pie3 × Bool) → Pie3 → Pie3} (lax : Bool)
    (hQ : ∀ rs y b, Q (rs ++ [(y, b)]) = Q' rs y)
    (hacc1 : ∀ rs, δ * (Q' rs (Q rs)).1 (per3 rs.length + 1) ≤ (Q rs).1 (per3 rs.length + 1))
    (hacc2 : ∀ rs, δ * (Q' rs (Q rs)).1 (per3 rs.length + 2) ≤ (Q rs).1 (per3 rs.length + 2))
    (hP1 : ∀ rs y, δ * (Q' rs y).1 (per3 rs.length + 1) ≤ y.1 (per3 rs.length + 1) →
      δ * (Q' rs y).1 (per3 rs.length + 2) ≤ y.1 (per3 rs.length + 2) →
      y.1 (per3 rs.length) ≤ (Q rs).1 (per3 rs.length))
    (hP2 : ∀ rs y, δ * (Q' rs y).1 (per3 rs.length) ≤ (Q rs).1 (per3 rs.length)) :
    (threePieGame δ).IsSubgamePerfect (thrProfile δ Q Q' lax) := by
  set V : List (Pie3 × Bool) → Option (Pie3 × ℕ) := fun rs => some (Q rs, rs.length) with hVdef
  have hVc : ∀ rs y b, V (rs ++ [(y, b)]) = some (Q' rs y, rs.length + 1) := by
    intro rs y b
    simp [hVdef, hQ]
  have hpow : ∀ (n : ℕ) (a b : ℝ), a ≤ δ * b → δ ^ n * a ≤ δ ^ (n + 1) * b := by
    intro n a b h
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (pow_nonneg hδ0 n)
  have hpow2 : ∀ (n : ℕ) (a b : ℝ), δ * b ≤ a → δ ^ (n + 1) * b ≤ δ ^ n * a := by
    intro n a b h
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (pow_nonneg hδ0 n)
  have : Nonempty Pie3 := ⟨unitPie 0⟩
  refine three_isSubgamePerfect_of_cells
    (threePieGame_infiniteHistoriesWorst hδ0).isContinuousAtInfinity
    (thrProfile δ Q Q' lax) (thrR1 δ Q' lax) (thrR2 δ Q') V
    (fun rs y => tProfile_act_propose _ _ _ rs y _)
    (fun rs y => tProfile_act_first _ _ _ rs y _) (thrProfile_cell lax hacc1 hacc2) ?_ ?_ ?_ ?_ ?_
  · -- the proposer
    intro rs y
    change tVal δ _ (tAfter1 V _ _ rs y) ≤ tVal δ _ (V rs)
    have hnext : tVal δ (per3 rs.length) (some (Q' rs y, rs.length + 1)) ≤
        tVal δ (per3 rs.length) (V rs) := by
      simp only [hVdef, tVal_some]
      exact hpow2 _ _ _ (hP2 rs y)
    cases h2 : thrR2 δ Q' rs y
    · cases thrR1 δ Q' lax rs y <;>
        simpa [tAfter1, tAfter2, hVc] using hnext
    · have h2' : δ * (Q' rs y).1 (per3 rs.length + 2) ≤ y.1 (per3 rs.length + 2) := by
        simpa [thrR2] using h2
      cases h1 : thrR1 δ Q' lax rs y
      · simpa [tAfter1, hVc] using hnext
      · have h1' := (thrR1_eq_true h2').mp h1
        simp only [tAfter1, tAfter2, ↓reduceIte, hVdef, tVal_some]
        exact mul_le_mul_of_nonneg_left (hP1 rs y h1' h2') (pow_nonneg hδ0 _)
  · -- the first responder accepting instead
    intro rs y
    change tVal δ _ (tAfter2 V _ rs y) ≤ tVal δ _ (tAfter1 V _ _ rs y)
    cases h2 : thrR2 δ Q' rs y
    · cases thrR1 δ Q' lax rs y <;> simp [tAfter1, tAfter2, hVc]
    · have h2' : δ * (Q' rs y).1 (per3 rs.length + 2) ≤ y.1 (per3 rs.length + 2) := by
        simpa [thrR2] using h2
      cases h1 : thrR1 δ Q' lax rs y
      · have h1' : ¬δ * (Q' rs y).1 (per3 rs.length + 1) ≤ y.1 (per3 rs.length + 1) :=
          fun h => by rw [(thrR1_eq_true h2').mpr h] at h1; exact absurd h1 (by simp)
        simp only [tAfter1, tAfter2, ↓reduceIte, hVc, tVal_some, Bool.false_eq_true]
        exact hpow _ _ _ (not_le.mp h1').le
      · simp [tAfter1]
  · -- the first responder rejecting instead
    intro rs y
    change tVal δ _ (V (rs ++ [(y, false)])) ≤ tVal δ _ (tAfter1 V _ _ rs y)
    cases h1 : thrR1 δ Q' lax rs y
    · simp [tAfter1]
    · cases h2 : thrR2 δ Q' rs y
      · simp [tAfter1, tAfter2, hVc]
      · have h2' : δ * (Q' rs y).1 (per3 rs.length + 2) ≤ y.1 (per3 rs.length + 2) := by
          simpa [thrR2] using h2
        have h1' := (thrR1_eq_true h2').mp h1
        simp only [tAfter1, tAfter2, ↓reduceIte, hVc, tVal_some]
        exact hpow2 _ _ _ h1'
  · -- the second responder accepting instead
    intro rs y
    change tVal δ _ (some (y, rs.length)) ≤ tVal δ _ (tAfter2 V _ rs y)
    cases h2 : thrR2 δ Q' rs y
    · have h2' : ¬δ * (Q' rs y).1 (per3 rs.length + 2) ≤ y.1 (per3 rs.length + 2) := by
        simpa [thrR2] using h2
      simp only [tAfter2, hVc, tVal_some, Bool.false_eq_true, ↓reduceIte]
      exact hpow _ _ _ (not_le.mp h2').le
    · simp [tAfter2]
  · -- the second responder rejecting instead
    intro rs y
    change tVal δ _ (V (rs ++ [(y, true)])) ≤ tVal δ _ (tAfter2 V _ rs y)
    cases h2 : thrR2 δ Q' rs y
    · simp [tAfter2]
    · have h2' : δ * (Q' rs y).1 (per3 rs.length + 2) ≤ y.1 (per3 rs.length + 2) := by
        simpa [thrR2] using h2
      simp only [tAfter2, hVc, tVal_some, ↓reduceIte]
      exact hpow2 _ _ _ h2'

/-! ### The four-state equilibria (O&R p. 130) -/

/-- The lower-indexed of the two players other than `i`. -/
def devLo (i : Fin 3) : Fin 3 := if i = 0 then 1 else 0

/-- The higher-indexed of the two players other than `i`. -/
def devHi (i : Fin 3) : Fin 3 := if i = 2 then 1 else 2

theorem devLo_devHi : ∀ i : Fin 3, devLo i ≠ i ∧ devHi i ≠ i ∧ devLo i < devHi i ∧
    ∀ j, j ≠ i → j = devLo i ∨ j = devHi i := by
  decide

theorem devLo_add_devHi (z : Pie3) (i : Fin 3) :
    z.1 (devLo i) + z.1 (devHi i) + z.1 i = 1 := by
  have := z.sum_eq
  fin_cases i <;> simp [devLo, devHi] <;> linarith

/-- The player punished after a deviant proposal `z` by player `i`: the player `j ≠ i` with the
lowest index for whom `zⱼ < 1/2` (O&R p. 130). -/
noncomputable def devTarget (i : Fin 3) (z : Pie3) : Fin 3 :=
  if z.1 (devLo i) < 1 / 2 then devLo i else devHi i

/-- **Claim** (O&R, §7.4.5, p. 130): "Such a player `j` exists". If player `i` proposes `z` with
`zᵢ > 0` (in particular `zᵢ > yᵢ ≥ 0`), then `devTarget i z` is a player `j ≠ i` with
`zⱼ < 1/2`, and it is the one with the lowest index. -/
theorem claim_7_4_p_exists (i : Fin 3) (z : Pie3) (hz : 0 < z.1 i) :
    devTarget i z ≠ i ∧ z.1 (devTarget i z) < 1 / 2 ∧
      ∀ j, j ≠ i → z.1 j < 1 / 2 → devTarget i z ≤ j := by
  obtain ⟨hlo, hhi, hlt, hcov⟩ := devLo_devHi i
  have hs := devLo_add_devHi z i
  unfold devTarget
  by_cases h : z.1 (devLo i) < 1 / 2
  · simp only [h, ↓reduceIte, true_and]
    refine ⟨hlo, fun j hj _ => ?_⟩
    rcases hcov j hj with rfl | rfl
    · exact le_rfl
    · exact hlt.le
  · simp only [h, ↓reduceIte]
    refine ⟨hhi, by linarith, fun j hj hj2 => ?_⟩
    rcases hcov j hj with rfl | rfl
    · exact absurd hj2 h
    · exact le_rfl

/-- The state transition of the four-state profile: if, in state `y`, player `i` proposes `z`
with `zᵢ > yᵢ`, the state becomes `eʲ` with `j = devTarget i z`; otherwise it stays `y`. -/
noncomputable def fsTrans (y : Pie3) (i : Fin 3) (z : Pie3) : Pie3 :=
  if y.1 i < z.1 i then unitPie (devTarget i z) else y

/-- The state and period after the rejected rounds `rs`, starting from state `x`. -/
noncomputable def fsFold (x : Pie3) (rs : List (Pie3 × Bool)) : Pie3 × ℕ :=
  rs.foldl (fun st r => (fsTrans st.1 (per3 st.2) r.1, st.2 + 1)) (x, 0)

/-- The commonly held state after the rejected rounds `rs` (initial state `x`). -/
noncomputable def fsState (x : Pie3) (rs : List (Pie3 × Bool)) : Pie3 := (fsFold x rs).1

/-- The state after the proposal `y` following the rejected rounds `rs`. -/
noncomputable def fsPost (x : Pie3) (rs : List (Pie3 × Bool)) (y : Pie3) : Pie3 :=
  fsTrans (fsState x rs) (per3 rs.length) y

theorem fsFold_concat (x : Pie3) (rs : List (Pie3 × Bool)) (r : Pie3 × Bool) :
    fsFold x (rs ++ [r]) =
      (fsTrans (fsFold x rs).1 (per3 (fsFold x rs).2) r.1, (fsFold x rs).2 + 1) := by
  simp only [fsFold, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem fsFold_snd (x : Pie3) (rs : List (Pie3 × Bool)) : (fsFold x rs).2 = rs.length := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs r ih => rw [fsFold_concat, ih, List.length_append, List.length_singleton]

theorem fsState_concat (x : Pie3) (rs : List (Pie3 × Bool)) (y : Pie3) (b : Bool) :
    fsState x (rs ++ [(y, b)]) = fsPost x rs y := by
  rw [fsState, fsFold_concat, fsFold_snd]
  rfl

theorem fsTrans_self (y : Pie3) (i : Fin 3) : fsTrans y i y = y := by simp [fsTrans]

theorem fsState_nil (x : Pie3) : fsState x [] = x := rfl

/-- **The four-state profile** (O&R, §7.4.5, p. 130): states `x, e¹, e², e³`; in state `y` each
player `i` proposes `y` and accepts `z` iff `zᵢ ≥ δyᵢ`; the initial state is `x`; the state
changes after a proposal, before the responses. -/
noncomputable def fsProfile (δ : ℝ) (x : Pie3) : Profile (threeForm Pie3).Strategy :=
  thrProfile δ (fsState x) (fsPost x) false

/-- Along the four-state profile, after the rejected rounds `rs` the state is proposed and
accepted at once. -/
theorem fsProfile_cell {δ : ℝ} (hδ1 : δ ≤ 1) (x : Pie3) (rs : List (Pie3 × Bool)) :
    tcell (fsProfile δ x) (trounds rs) (trounds_mem rs) = some (fsState x rs, rs.length) := by
  refine thrProfile_cell false (fun rs => ?_) (fun rs => ?_) rs <;>
    · rw [fsPost, fsTrans_self]
      exact mul_le_of_le_one_left ((fsState x rs).nonneg _) hδ1

/-- **Claim** (O&R, §7.4.5, p. 130). For `1/2 ≤ δ < 1` (the threshold of the construction) the
four-state profile is a subgame perfect equilibrium, and its outcome is `(x, 0)`. -/
theorem claim_7_4_p {δ : ℝ} (hδ : 1 / 2 ≤ δ) (hδ1 : δ < 1) (x : Pie3) :
    (threePieGame δ).IsSubgamePerfect (fsProfile δ x) ∧
      threeOutcome ((threeForm Pie3).outcome (fsProfile δ x)).1 = some (x, 0) := by
  have hδ0 : 0 ≤ δ := by linarith
  refine ⟨thrProfile_isSubgamePerfect hδ0 false (fun rs y b => fsState_concat x rs y b)
    (fun rs => ?_) (fun rs => ?_) (fun rs y h1 h2 => ?_) (fun rs y => ?_), ?_⟩
  · rw [fsPost, fsTrans_self]
    exact mul_le_of_le_one_left ((fsState x rs).nonneg _) hδ1.le
  · rw [fsPost, fsTrans_self]
    exact mul_le_of_le_one_left ((fsState x rs).nonneg _) hδ1.le
  · -- a proposal meeting both thresholds is not a deviation
    by_contra hlt
    have hlt' : (fsState x rs).1 (per3 rs.length) < y.1 (per3 rs.length) := not_le.mp hlt
    obtain ⟨hne, hhalf, -⟩ := claim_7_4_p_exists (per3 rs.length) y
      (lt_of_le_of_lt ((fsState x rs).nonneg _) hlt')
    have hpost : fsPost x rs y = unitPie (devTarget (per3 rs.length) y) := by
      simp [fsPost, fsTrans, hlt']
    rw [hpost] at h1 h2
    rcases fin3_cases _ _ hne with hd | hd
    · rw [← hd, unitPie_self] at h1
      linarith
    · rw [← hd, unitPie_self] at h2
      linarith
  · -- the punishment state gives the deviant nothing
    unfold fsPost fsTrans
    split_ifs with hlt
    · obtain ⟨hne, -, -⟩ := claim_7_4_p_exists (per3 rs.length) y
        (lt_of_le_of_lt ((fsState x rs).nonneg _) hlt)
      rw [unitPie_ne (Ne.symm hne), mul_zero]
      exact (fsState x rs).nonneg _
    · exact mul_le_of_le_one_left ((fsState x rs).nonneg _) hδ1.le
  · exact fsProfile_cell hδ1.le x []

/-- **Claim** (O&R, §7.4.5, p. 130): Proposition 122.1 does not extend to three players. For
`1/2 ≤ δ < 1` every agreement `x` is the outcome `(x, 0)` of a subgame perfect equilibrium. -/
theorem claim_7_4_o {δ : ℝ} (hδ : 1 / 2 ≤ δ) (hδ1 : δ < 1) (x : Pie3) :
    ∃ s, (threePieGame δ).IsSubgamePerfect s ∧
      threeOutcome ((threeForm Pie3).outcome s).1 = some (x, 0) :=
  ⟨fsProfile δ x, claim_7_4_p hδ hδ1 x⟩

/-- **Claim** (O&R, §7.4.5, p. 130), the failure of uniqueness explicitly: for `1/2 ≤ δ < 1`
there are subgame perfect equilibria with different outcomes. -/
theorem claim_7_4_o_not_unique {δ : ℝ} (hδ : 1 / 2 ≤ δ) (hδ1 : δ < 1) :
    ∃ s t, (threePieGame δ).IsSubgamePerfect s ∧ (threePieGame δ).IsSubgamePerfect t ∧
      threeOutcome ((threeForm Pie3).outcome s).1 ≠
        threeOutcome ((threeForm Pie3).outcome t).1 := by
  refine ⟨fsProfile δ (unitPie 0), fsProfile δ (unitPie 1), (claim_7_4_p hδ hδ1 _).1,
    (claim_7_4_p hδ hδ1 _).1, ?_⟩
  rw [(claim_7_4_p hδ hδ1 _).2, (claim_7_4_p hδ hδ1 _).2]
  intro h
  have := congrArg (fun c => (Option.map Prod.fst c).map (fun z : Pie3 => z.1 0)) h
  simp [unitPie] at this

/-- **Claim** (O&R, §7.4.5, pp. 130-131): "the requirement that `δ ≥ 1/2` guarantees that it is
optimal for him to reject", and "a player is rewarded for rejecting a deviant offer: after his
rejection, he obtains all of the pie". If, in state `y`, the proposer `i` proposes `z` with
`zᵢ > yᵢ`, the punished player `j = devTarget i z` rejects (as first or as second responder),
and after his rejection the outcome is `(eʲ, t + 1)`. -/
theorem claim_7_4_q {δ : ℝ} (hδ : 1 / 2 ≤ δ) (hδ1 : δ < 1) (x : Pie3)
    (rs : List (Pie3 × Bool)) (z : Pie3)
    (hz : (fsState x rs).1 (per3 rs.length) < z.1 (per3 rs.length)) :
    (devTarget (per3 rs.length) z = per3 rs.length + 1 →
      thrR1 δ (fsPost x) false rs z = false) ∧
    (devTarget (per3 rs.length) z = per3 rs.length + 2 → thrR2 δ (fsPost x) rs z = false) ∧
    ∀ b, tcell (fsProfile δ x) (trounds (rs ++ [(z, b)])) (trounds_mem _) =
      some (unitPie (devTarget (per3 rs.length) z), rs.length + 1) := by
  have hδ0 : 0 ≤ δ := by linarith
  obtain ⟨-, hhalf, -⟩ := claim_7_4_p_exists (per3 rs.length) z
    (lt_of_le_of_lt ((fsState x rs).nonneg _) hz)
  have hpost : fsPost x rs z = unitPie (devTarget (per3 rs.length) z) := by
    simp [fsPost, fsTrans, hz]
  refine ⟨fun hd => ?_, fun hd => ?_, fun b => ?_⟩
  · simp only [thrR1, hpost, hd, unitPie_self, mul_one, Bool.false_eq_true, false_and, or_false,
      decide_eq_false_iff_not, not_le]
    rw [hd] at hhalf
    linarith
  · simp only [thrR2, hpost, hd, unitPie_self, mul_one, decide_eq_false_iff_not, not_le]
    rw [hd] at hhalf
    linarith
  · rw [fsProfile_cell hδ1.le, fsState_concat, hpost, List.length_append,
      List.length_singleton]

/-- The threshold `δ ≥ 1/2` of the construction is sharp: for `0 < δ < 1/2` the four-state
profile with initial state `e²` (player 2 gets the whole pie) is not a subgame perfect
equilibrium (player 1 gains by proposing `(1/2 − δ, 1/2, δ)`, which both responders accept). -/
theorem fsProfile_not_isSubgamePerfect {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    ¬(threePieGame δ).IsSubgamePerfect (fsProfile δ (unitPie 1)) := by
  intro hs
  let z : Pie3 := ⟨![1 / 2 - δ, 1 / 2, δ], by
    refine ⟨fun k => ?_, ?_⟩
    · fin_cases k <;> simp <;> linarith
    · simp [Fin.sum_univ_three]
      ring⟩
  have h := three_spe_propose hs [] z
  have hV := fsProfile_cell (δ := δ) (by linarith) (unitPie 1)
  have hcell := tcell_propose_of_acts (fsProfile δ (unitPie 1)) _ _ _
    (fun rs y => tProfile_act_propose _ _ _ rs y _) (fun rs y => tProfile_act_first _ _ _ rs y _)
    hV [] z
  have hp0 : per3 ([] : List (Pie3 × Bool)).length = 0 := rfl
  have hz0 : z.1 0 = 1 / 2 - δ := rfl
  have hz1 : z.1 1 = 1 / 2 := rfl
  have hz2 : z.1 2 = δ := rfl
  have hpost : fsPost (unitPie 1) [] z = unitPie 2 := by
    have hlt : (unitPie 1).1 0 < z.1 0 := by
      rw [unitPie_ne (by decide), hz0]
      linarith
    have ht : devTarget 0 z = 2 := by
      simp [devTarget, devLo, devHi, hz1]
    simp only [fsPost, fsState_nil, hp0, fsTrans, hlt, ↓reduceIte, ht]
  have h1 : thrR1 δ (fsPost (unitPie 1)) false [] z = true := by
    simp only [thrR1, hpost, hp0, decide_eq_true_eq]
    left
    rw [unitPie_ne (by decide), mul_zero]
    exact z.nonneg _
  have h2 : thrR2 δ (fsPost (unitPie 1)) [] z = true := by
    simp only [thrR2, hpost, hp0, decide_eq_true_eq]
    rw [show (0 : Fin 3) + 2 = 2 from rfl, unitPie_self, mul_one, hz2]
  change tVal δ _ (tcell _ (trounds [] ++ [Sum.inl z]) _) ≤
    tVal δ _ (tcell _ (trounds []) _) at h
  rw [hcell, hV, h1, h2] at h
  simp only [tAfter1, tAfter2, ↓reduceIte, tVal_some, List.length_nil, pow_zero, one_mul,
    fsState_nil] at h
  rw [show per3 0 = 0 from rfl, hz0, unitPie_ne (by decide)] at h
  linarith

/-! ### Exercise 131.1: stationary strategies (O&R p. 131) -/

/-- **Stationary strategies** (O&R, Exercise 131.1, p. 131), with their data: player `i` makes
the same proposal `p i` whenever he is the proposer, accepts `y` as first responder iff
`A1 i y`, and as second responder iff `A2 i y`. -/
def IsStatData (s : Profile (threeForm X).Strategy) (p : Fin 3 → X) (A1 A2 : Fin 3 → X → Bool) :
    Prop :=
  (∀ rs hn, (threeForm X).act s (trounds rs) hn = Sum.inl (p (per3 rs.length))) ∧
    (∀ rs y hn, (threeForm X).act s (trounds rs ++ [Sum.inl y]) hn =
      Sum.inr (A1 (per3 rs.length + 1) y)) ∧
    ∀ rs y hn, (threeForm X).act s (trounds rs ++ [Sum.inl y, Sum.inr true]) hn =
      Sum.inr (A2 (per3 rs.length + 2) y)

/-- **Definition** (O&R, Exercise 131.1, p. 131). A profile of *stationary strategies*: each
player makes the same proposal whenever he is the proposer, uses the same rule to accept
proposals whenever he is the first responder, and the same rule whenever he is the second
responder. -/
def IsStationary3 (s : Profile (threeForm X).Strategy) : Prop :=
  ∃ (p : Fin 3 → X) (A1 A2 : Fin 3 → X → Bool), IsStatData s p A1 A2

/-- Whether player `i`'s stationary proposal is accepted by both responders. -/
def statAcc (p : Fin 3 → X) (A1 A2 : Fin 3 → X → Bool) (i : Fin 3) : Bool :=
  A1 (i + 1) (p i) && A2 (i + 2) (p i)

/-- The outcome of a stationary profile from the start of period `n`: the first accepted
stationary proposal among those of periods `n`, `n + 1`, `n + 2`, or `D`. -/
def statCell (p : Fin 3 → X) (A1 A2 : Fin 3 → X → Bool) (n : ℕ) : Option (X × ℕ) :=
  if statAcc p A1 A2 (per3 n) then some (p (per3 n), n)
  else if statAcc p A1 A2 (per3 (n + 1)) then some (p (per3 (n + 1)), n + 1)
  else if statAcc p A1 A2 (per3 (n + 2)) then some (p (per3 (n + 2)), n + 2)
  else none

theorem stat_step {s : Profile (threeForm X).Strategy} {p : Fin 3 → X}
    {A1 A2 : Fin 3 → X → Bool} (hd : IsStatData s p A1 A2) (rs : List (X × Bool)) :
    (statAcc p A1 A2 (per3 rs.length) = true →
      tcell s (trounds rs) (trounds_mem rs) = some (p (per3 rs.length), rs.length)) ∧
    (statAcc p A1 A2 (per3 rs.length) = false → ∃ rs' : List (X × Bool),
      rs'.length = rs.length + 1 ∧
        tcell s (trounds rs) (trounds_mem rs) = tcell s (trounds rs') (trounds_mem rs')) := by
  obtain ⟨x, hx, e⟩ := tcell_rounds_eq s rs (p (per3 rs.length))
  rw [hd.1, Sum.inl.injEq] at hx
  subst hx
  rcases tcell_propose_cases s rs (p (per3 rs.length)) with ⟨ha, e1⟩ | ⟨ha, e1⟩ <;>
    rw [hd.2.1, Sum.inr.injEq] at ha
  · rcases tcell_first_cases s rs (p (per3 rs.length)) with ⟨hb, e2⟩ | ⟨hb, e2⟩ <;>
      rw [hd.2.2, Sum.inr.injEq] at hb
    · refine ⟨fun _ => by rw [e, e1, e2], fun hf => ?_⟩
      simp [statAcc, ha, hb] at hf
    · refine ⟨fun ht => ?_, fun _ => ⟨rs ++ [(p (per3 rs.length), true)], by simp,
        by rw [e, e1, e2]⟩⟩
      simp [statAcc, hb] at ht
  · refine ⟨fun ht => ?_, fun _ => ⟨rs ++ [(p (per3 rs.length), false)], by simp,
      by rw [e, e1]⟩⟩
    simp [statAcc, ha] at ht

/-- If no stationary proposal is ever accepted, the outcome is disagreement. -/
theorem stat_none [Nonempty X] {s : Profile (threeForm X).Strategy} {p : Fin 3 → X}
    {A1 A2 : Fin 3 → X → Bool} (hd : IsStatData s p A1 A2)
    (hall : ∀ i, statAcc p A1 A2 i = false) (rs : List (X × Bool)) :
    tcell s (trounds rs) (trounds_mem rs) = none := by
  by_contra h
  obtain ⟨⟨z, k⟩, hzk⟩ := Option.ne_none_iff_exists'.mp h
  have key : ∀ (d : ℕ) (qs : List (X × Bool)),
      tcell s (trounds qs) (trounds_mem qs) = some (z, k) →
        ∃ qs' : List (X × Bool), qs'.length = qs.length + d ∧
          tcell s (trounds qs') (trounds_mem qs') = some (z, k) := by
    intro d
    induction d with
    | zero => exact fun qs hq => ⟨qs, rfl, hq⟩
    | succ d ih =>
      intro qs hq
      obtain ⟨qs', hl, hq'⟩ := ih qs hq
      obtain ⟨qs'', hl', e⟩ := (stat_step hd qs').2 (hall _)
      exact ⟨qs'', by omega, e ▸ hq'⟩
  obtain ⟨qs, hl, hq⟩ := key (k + 1) rs hzk
  have := le_of_tcell_rounds s qs hq
  omega

/-- **The outcome of a stationary profile** from the start of any period `n` is `statCell`. -/
theorem stat_cell [Nonempty X] {s : Profile (threeForm X).Strategy} {p : Fin 3 → X}
    {A1 A2 : Fin 3 → X → Bool} (hd : IsStatData s p A1 A2) (rs : List (X × Bool)) :
    tcell s (trounds rs) (trounds_mem rs) = statCell p A1 A2 rs.length := by
  unfold statCell
  cases h0 : statAcc p A1 A2 (per3 rs.length)
  · obtain ⟨rs1, hl1, e1⟩ := (stat_step hd rs).2 h0
    rw [e1]
    cases h1 : statAcc p A1 A2 (per3 (rs.length + 1))
    · obtain ⟨rs2, hl2, e2⟩ := (stat_step hd rs1).2 (by rw [hl1]; exact h1)
      rw [e2]
      cases h2 : statAcc p A1 A2 (per3 (rs.length + 2))
      · refine stat_none hd (fun i => ?_) rs2
        rcases fin3_cover i (per3 rs.length) with rfl | rfl | rfl
        · exact h0
        · rw [← per3_succ]; exact h1
        · rw [← per3_add_two]; exact h2
      · have := (stat_step hd rs2).1 (by rw [hl2, hl1]; exact h2)
        rw [this, hl2, hl1]
        simp
    · have := (stat_step hd rs1).1 (by rw [hl1]; exact h1)
      rw [this, hl1]
      simp
  · simpa using (stat_step hd rs).1 h0

theorem statCell_period {p : Fin 3 → X} {A1 A2 : Fin 3 → X → Bool} {n : ℕ} {z : X} {t : ℕ}
    (h : statCell p A1 A2 n = some (z, t)) : n ≤ t := by
  unfold statCell at h
  split_ifs at h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;> omega

theorem statCell_succ_of_false {p : Fin 3 → X} {A1 A2 : Fin 3 → X → Bool} {n : ℕ}
    (h : statAcc p A1 A2 (per3 n) = false) : statCell p A1 A2 n = statCell p A1 A2 (n + 1) := by
  unfold statCell
  rw [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega, per3_add_three, h]
  simp

/-! #### The value calculus for the split-the-pie preferences -/

/-- The sum of the players' payoffs from an outcome in period `N` or later is at most `δᴺ`. -/
theorem tVal_sum_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (c : Option (Pie3 × ℕ)) (j : Fin 3)
    (N : ℕ) (hc : ∀ z t, c = some (z, t) → N ≤ t) :
    tVal δ j c + tVal δ (j + 1) c + tVal δ (j + 2) c ≤ δ ^ N := by
  rcases c with _ | ⟨z, t⟩
  · simp only [tVal_none, add_zero]
    exact pow_nonneg hδ0 N
  · have ht := hc z t rfl
    simp only [tVal_some]
    rw [← mul_add, ← mul_add, z.rot_sum j, mul_one]
    exact pow_le_pow_of_le_one hδ0 hδ1 ht

/-- The rotated vector giving `a` to player `j`, `b` to `j + 1` and `c` to `j + 2`. -/
def rotVec (j : Fin 3) (a b c : ℝ) : Fin 3 → ℝ :=
  fun i => if i = j then a else if i = j + 1 then b else c

theorem rotVec_self (j : Fin 3) (a b c : ℝ) : rotVec j a b c j = a := by simp [rotVec]

theorem rotVec_succ (j : Fin 3) (a b c : ℝ) : rotVec j a b c (j + 1) = b := by
  simp [rotVec, (fin3_ne j).1]

theorem rotVec_succ_succ (j : Fin 3) (a b c : ℝ) : rotVec j a b c (j + 2) = c := by
  simp [rotVec, (fin3_ne j).2.1, (fin3_ne j).2.2]

theorem sum_fin3_rot (f : Fin 3 → ℝ) (j : Fin 3) : ∑ i, f i = f j + f (j + 1) + f (j + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases j <;> simp <;> ring

theorem rotVec_mem {j : Fin 3} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) : rotVec j a b c ∈ pieDelta := by
  refine ⟨fun i => ?_, ?_⟩
  · rcases fin3_cover i j with rfl | rfl | rfl
    · rwa [rotVec_self]
    · rwa [rotVec_succ]
    · rwa [rotVec_succ_succ]
  · rw [sum_fin3_rot _ j, rotVec_self, rotVec_succ, rotVec_succ_succ, hs]

open Classical in
/-- The member of `Δ` given by a vector `v` (the default `e¹` if `v ∉ Δ`). -/
noncomputable def pie3Of (v : Fin 3 → ℝ) : Pie3 :=
  if h : v ∈ pieDelta then ⟨v, h⟩ else unitPie 0

theorem pie3Of_val {v : Fin 3 → ℝ} (h : v ∈ pieDelta) : (pie3Of v).1 = v := by
  simp [pie3Of, h]

/-- The stationary proposal of player `j` (O&R Exercise 131.1): `1/(1 + δ + δ²)` to himself,
`δ/(1 + δ + δ²)` to the first responder `j + 1`, `δ²/(1 + δ + δ²)` to the second responder. -/
noncomputable def statProp (δ : ℝ) (j : Fin 3) : Pie3 :=
  pie3Of (rotVec j (1 / (1 + δ + δ ^ 2)) (δ / (1 + δ + δ ^ 2)) (δ ^ 2 / (1 + δ + δ ^ 2)))

theorem statProp_val {δ : ℝ} (hδ : 0 ≤ δ) (j : Fin 3) :
    (statProp δ j).1 = rotVec j (1 / (1 + δ + δ ^ 2)) (δ / (1 + δ + δ ^ 2))
      (δ ^ 2 / (1 + δ + δ ^ 2)) := by
  have hS : 0 < 1 + δ + δ ^ 2 := by positivity
  refine pie3Of_val (rotVec_mem (by positivity) (by positivity) (by positivity) ?_)
  field_simp

theorem statProp_self {δ : ℝ} (hδ : 0 ≤ δ) (j : Fin 3) :
    (statProp δ j).1 j = 1 / (1 + δ + δ ^ 2) := by
  rw [statProp_val hδ, rotVec_self]

theorem statProp_succ {δ : ℝ} (hδ : 0 ≤ δ) (j : Fin 3) :
    (statProp δ j).1 (j + 1) = δ / (1 + δ + δ ^ 2) := by
  rw [statProp_val hδ, rotVec_succ]

theorem statProp_succ_succ {δ : ℝ} (hδ : 0 ≤ δ) (j : Fin 3) :
    (statProp δ j).1 (j + 2) = δ ^ 2 / (1 + δ + δ ^ 2) := by
  rw [statProp_val hδ, rotVec_succ_succ]

/-- The agreement of Exercise 131.1: player `k` (`k = 1, 2, 3`, here `0, 1, 2`) receives
`δᵏ⁻¹/(1 + δ + δ²)`. -/
theorem statProp_zero {δ : ℝ} (hδ : 0 ≤ δ) (k : Fin 3) :
    (statProp δ 0).1 k = δ ^ (k : ℕ) / (1 + δ + δ ^ 2) := by
  fin_cases k
  · simpa using statProp_self hδ 0
  · simpa using statProp_succ hδ 0
  · simpa using statProp_succ_succ hδ 0

/-- The next proposer's proposal gives the current second responder `δ/(1 + δ + δ²)`. -/
theorem statProp_next_succ {δ : ℝ} (hδ : 0 ≤ δ) (j : Fin 3) :
    (statProp δ (j + 1)).1 (j + 2) = δ / (1 + δ + δ ^ 2) := by
  have := statProp_succ hδ (j + 1)
  rwa [(fin3_add j).1] at this

/-- The next proposer's proposal gives the current proposer `δ²/(1 + δ + δ²)`. -/
theorem statProp_next_prev {δ : ℝ} (hδ : 0 ≤ δ) (j : Fin 3) :
    (statProp δ (j + 1)).1 j = δ ^ 2 / (1 + δ + δ ^ 2) := by
  have := statProp_succ_succ hδ (j + 1)
  rwa [(fin3_add j).2.1] at this

/-! #### Every stationary subgame perfect equilibrium -/

/-- (★) In a stationary subgame perfect equilibrium, the proposer `j` of period `n` can secure
everything the two responders do not obtain by rejecting:
`uⱼ(Cₙ) + u_{j+1}(Cₙ₊₁) + u_{j+2}(Cₙ₊₁) ≥ δⁿ`. -/
theorem stat_star {δ : ℝ} (hδ0 : 0 < δ) {s : Profile (threeForm Pie3).Strategy}
    (hs : (threePieGame δ).IsSubgamePerfect s) {p : Fin 3 → Pie3} {A1 A2 : Fin 3 → Pie3 → Bool}
    (hd : IsStatData s p A1 A2) (rs : List (Pie3 × Bool)) :
    δ ^ rs.length ≤ tVal δ (per3 rs.length) (statCell p A1 A2 rs.length) +
      tVal δ (per3 rs.length + 1) (statCell p A1 A2 (rs.length + 1)) +
      tVal δ (per3 rs.length + 2) (statCell p A1 A2 (rs.length + 1)) := by
  have : Nonempty Pie3 := ⟨unitPie 0⟩
  set n := rs.length with hn
  set j := per3 n with hj
  set U := tVal δ j (statCell p A1 A2 n) with hU
  set a := tVal δ (j + 1) (statCell p A1 A2 (n + 1)) with ha
  set b := tVal δ (j + 2) (statCell p A1 A2 (n + 1)) with hb
  by_contra hlt
  have hlt' : U + a + b < δ ^ n := not_le.mp hlt
  have hD : 0 < δ ^ n := pow_pos hδ0 n
  have hU0 : 0 ≤ U := tVal_nonneg hδ0.le _ _
  have ha0 : 0 ≤ a := tVal_nonneg hδ0.le _ _
  have hb0 : 0 ≤ b := tVal_nonneg hδ0.le _ _
  set ε := (δ ^ n - U - a - b) / 3 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hnext : ∀ (y : Pie3) (c : Bool), tcell s (trounds (rs ++ [(y, c)])) (trounds_mem _) =
      statCell p A1 A2 (n + 1) := by
    intro y c
    rw [stat_cell hd, List.length_append, List.length_singleton]
  have hmem : rotVec j ((U + ε) / δ ^ n) ((a + ε) / δ ^ n) ((b + ε) / δ ^ n) ∈ pieDelta := by
    refine rotVec_mem (by positivity) (by positivity) (by positivity) ?_
    field_simp
    rw [hε]
    ring
  set y := pie3Of (rotVec j ((U + ε) / δ ^ n) ((a + ε) / δ ^ n) ((b + ε) / δ ^ n)) with hy
  have hyv := pie3Of_val hmem
  have hyj : δ ^ n * y.1 j = U + ε := by
    rw [hyv, rotVec_self]
    field_simp
  have hyk : δ ^ n * y.1 (j + 1) = a + ε := by
    rw [hyv, rotVec_succ]
    field_simp
  have hym : δ ^ n * y.1 (j + 2) = b + ε := by
    rw [hyv, rotVec_succ_succ]
    field_simp
  have hIII : tcell s (trounds rs ++ [Sum.inl y, Sum.inr true]) (trounds_first_mem rs y) =
      some (y, n) := by
    rcases tcell_first_cases s rs y with ⟨-, e⟩ | ⟨-, e⟩
    · exact e
    · exfalso
      have h2 : tVal δ (j + 2) (some (y, n)) ≤ tVal δ (j + 2)
          (tcell s (trounds rs ++ [Sum.inl y, Sum.inr true]) (trounds_first_mem rs y)) :=
        (three_spe_second hs rs y).1
      rw [e, hnext, tVal_some, hym] at h2
      linarith
  have hII : tcell s (trounds rs ++ [Sum.inl y]) (trounds_propose_mem rs y) = some (y, n) := by
    rcases tcell_propose_cases s rs y with ⟨-, e⟩ | ⟨-, e⟩
    · rw [e, hIII]
    · exfalso
      have h1 : tVal δ (j + 1)
          (tcell s (trounds rs ++ [Sum.inl y, Sum.inr true]) (trounds_first_mem rs y)) ≤
          tVal δ (j + 1) (tcell s (trounds rs ++ [Sum.inl y]) (trounds_propose_mem rs y)) :=
        (three_spe_first hs rs y).1
      rw [hIII, e, hnext, tVal_some, hyk] at h1
      linarith
  have h0 : tVal δ j (tcell s (trounds rs ++ [Sum.inl y]) (trounds_propose_mem rs y)) ≤
      tVal δ j (tcell s (trounds rs) (trounds_mem rs)) := three_spe_propose hs rs y
  rw [hII, stat_cell hd, tVal_some, hyj] at h0
  linarith

/-- In a stationary subgame perfect equilibrium every stationary proposal is accepted. -/
theorem stat_all_acc {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {s : Profile (threeForm Pie3).Strategy}
    (hs : (threePieGame δ).IsSubgamePerfect s) {p : Fin 3 → Pie3} {A1 A2 : Fin 3 → Pie3 → Bool}
    (hd : IsStatData s p A1 A2) (i : Fin 3) : statAcc p A1 A2 i = true := by
  have : Nonempty Pie3 := ⟨unitPie 0⟩
  by_contra hf
  have hf' : statAcc p A1 A2 (per3 i.val) = false := by
    rw [per3_val]
    simpa using hf
  set rs := List.replicate i.val (unitPie 0, false) with hrs
  have hl : rs.length = i.val := List.length_replicate
  have h := stat_star hδ0 hs hd rs
  rw [hl, statCell_succ_of_false hf'] at h
  have hle := tVal_sum_le hδ0.le hδ1.le (statCell p A1 A2 (i.val + 1)) (per3 i.val) (i.val + 1)
    fun z t ht => statCell_period ht
  have hlt : δ ^ (i.val + 1) < δ ^ i.val := pow_lt_pow_right_of_lt_one₀ hδ0 hδ1 (Nat.lt_succ_self _)
  linarith

/-- In a stationary subgame perfect equilibrium each responder of player `j`'s proposal gets
exactly `δ` times what he gets from player `j + 1`'s proposal. -/
theorem stat_eqs {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {s : Profile (threeForm Pie3).Strategy}
    (hs : (threePieGame δ).IsSubgamePerfect s) {p : Fin 3 → Pie3} {A1 A2 : Fin 3 → Pie3 → Bool}
    (hd : IsStatData s p A1 A2) (j : Fin 3) :
    (p j).1 (j + 1) = δ * (p (j + 1)).1 (j + 1) ∧ (p j).1 (j + 2) = δ * (p (j + 1)).1 (j + 2) := by
  have : Nonempty Pie3 := ⟨unitPie 0⟩
  have hall := stat_all_acc hδ0 hδ1 hs hd
  have hC : ∀ n, statCell p A1 A2 n = some (p (per3 n), n) := fun n => by
    simp [statCell, hall]
  set rs := List.replicate j.val (unitPie 0, false) with hrs
  have hl : rs.length = j.val := List.length_replicate
  have hj : per3 rs.length = j := by rw [hl, per3_val]
  set D := δ ^ rs.length with hDdef
  have hD : 0 < D := pow_pos hδ0 _
  have hnext : ∀ (y : Pie3) (c : Bool), tcell s (trounds (rs ++ [(y, c)])) (trounds_mem _) =
      some (p (j + 1), rs.length + 1) := by
    intro y c
    rw [stat_cell hd, List.length_append, List.length_singleton, hC, per3_succ, hj]
  have hacc : A1 (j + 1) (p j) = true ∧ A2 (j + 2) (p j) = true := by
    have := hall j
    simpa [statAcc] using this
  have hIII : tcell s (trounds rs ++ [Sum.inl (p j), Sum.inr true]) (trounds_first_mem rs _) =
      some (p j, rs.length) := by
    rcases tcell_first_cases s rs (p j) with ⟨-, e⟩ | ⟨ha, -⟩
    · exact e
    · rw [hd.2.2, hj, hacc.2] at ha
      simp at ha
  have hII : tcell s (trounds rs ++ [Sum.inl (p j)]) (trounds_propose_mem rs _) =
      some (p j, rs.length) := by
    rcases tcell_propose_cases s rs (p j) with ⟨-, e⟩ | ⟨ha, -⟩
    · rw [e, hIII]
    · rw [hd.2.1, hj, hacc.1] at ha
      simp at ha
  have hstar := stat_star hδ0 hs hd rs
  rw [hC, hC, per3_succ, hj] at hstar
  simp only [tVal_some, pow_succ] at hstar
  have h2 : tVal δ (j + 2) (tcell s (trounds (rs ++ [(p j, true)])) (trounds_mem _)) ≤
      tVal δ (j + 2) (tcell s (trounds rs ++ [Sum.inl (p j), Sum.inr true])
        (trounds_first_mem rs _)) := by
    have := (three_spe_second hs rs (p j)).2
    rw [hj] at this
    exact this
  have h1 : tVal δ (j + 1) (tcell s (trounds (rs ++ [(p j, false)])) (trounds_mem _)) ≤
      tVal δ (j + 1) (tcell s (trounds rs ++ [Sum.inl (p j)]) (trounds_propose_mem rs _)) := by
    have := (three_spe_first hs rs (p j)).2
    rw [hj] at this
    exact this
  rw [hnext, hIII, tVal_some, tVal_some, pow_succ] at h2
  rw [hnext, hII, tVal_some, tVal_some, pow_succ] at h1
  have hsum := (p j).rot_sum j
  set A := (p j).1 j
  set B' := (p j).1 (j + 1)
  set C' := (p j).1 (j + 2)
  set B := (p (j + 1)).1 (j + 1)
  set C := (p (j + 1)).1 (j + 2)
  have i1 : δ * B ≤ B' := by
    refine le_of_mul_le_mul_left ?_ hD
    calc D * (δ * B) = D * δ * B := by ring
      _ ≤ D * B' := h1
  have i2 : δ * C ≤ C' := by
    refine le_of_mul_le_mul_left ?_ hD
    calc D * (δ * C) = D * δ * C := by ring
      _ ≤ D * C' := h2
  have i3 : 1 ≤ A + δ * B + δ * C := by
    refine le_of_mul_le_mul_left ?_ hD
    calc D * 1 = D := mul_one D
      _ ≤ D * A + D * δ * B + D * δ * C := hstar
      _ = D * (A + δ * B + δ * C) := by ring
  constructor <;> linarith

/-- In a stationary subgame perfect equilibrium every player `j` proposes `statProp δ j`. -/
theorem stat_proposals {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {s : Profile (threeForm Pie3).Strategy} (hs : (threePieGame δ).IsSubgamePerfect s)
    {p : Fin 3 → Pie3} {A1 A2 : Fin 3 → Pie3 → Bool} (hd : IsStatData s p A1 A2) (j : Fin 3) :
    p j = statProp δ j := by
  have he := stat_eqs hδ0 hδ1 hs hd
  have hS : 0 < 1 + δ + δ ^ 2 := by positivity
  -- the proposers' shares `P j` solve `P j + δ P (j + 1) + δ² P (j + 2) = 1`
  have hR : ∀ k : Fin 3, (p k).1 k + δ * (p (k + 1)).1 (k + 1) +
      δ ^ 2 * (p (k + 2)).1 (k + 2) = 1 := by
    intro k
    have hs1 := (p k).rot_sum k
    have e1 := (he k).1
    have e2 := (he k).2
    have e3 := (he (k + 1)).1
    rw [(fin3_add k).1] at e3
    rw [e2, e3, e1] at hs1
    linarith
  have hP : ∀ k : Fin 3, (p k).1 k = 1 / (1 + δ + δ ^ 2) := by
    intro k
    have r0 := hR k
    have r1 := hR (k + 1)
    rw [(fin3_add k).1, (fin3_add k).2.1] at r1
    have key : (1 - δ) * ((p k).1 k * (1 + δ + δ ^ 2) - 1) = 0 := by
      linear_combination r0 - δ * r1
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h (by linarith)
    · field_simp
      linarith
  apply Subtype.ext
  rw [statProp_val hδ0.le]
  funext i
  rcases fin3_cover i j with rfl | rfl | rfl
  · rw [rotVec_self, hP]
  · rw [rotVec_succ, (he j).1, hP]
    ring
  · rw [rotVec_succ_succ, (he j).2]
    have e3 := (he (j + 1)).1
    rw [(fin3_add j).1] at e3
    rw [e3, hP]
    ring

/-- **Exercise 131.1** (O&R, p. 131), the proposals and the immediate agreement: in every
stationary subgame perfect equilibrium of the three-player game (`0 < δ < 1`), the proposer `j`
of any period proposes `statProp δ j` (`1/(1 + δ + δ²)` for himself, `δ/(1 + δ + δ²)` and
`δ²/(1 + δ + δ²)` for the first and second responder), and it is accepted at once. -/
theorem exercise_131_1_proposals {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {s : Profile (threeForm Pie3).Strategy} (hst : IsStationary3 s)
    (hs : (threePieGame δ).IsSubgamePerfect s) (rs : List (Pie3 × Bool))
    (hn : (threeForm Pie3).IsNonterminal (trounds rs)) :
    (threeForm Pie3).act s (trounds rs) hn = Sum.inl (statProp δ (per3 rs.length)) ∧
      tcell s (trounds rs) (trounds_mem rs) = some (statProp δ (per3 rs.length), rs.length) := by
  have : Nonempty Pie3 := ⟨unitPie 0⟩
  obtain ⟨p, A1, A2, hd⟩ := hst
  refine ⟨by rw [hd.1, stat_proposals hδ0 hδ1 hs hd], ?_⟩
  rw [stat_cell hd]
  simp [statCell, stat_all_acc hδ0 hδ1 hs hd, stat_proposals hδ0 hδ1 hs hd]

/-- **Exercise 131.1** (O&R, p. 131). If each player is restricted to stationary strategies,
every subgame perfect equilibrium of the three-player game (`0 < δ < 1`) assigns the fraction
`δᵏ⁻¹/(1 + δ + δ²)` of the pie to player `k` (`k = 1, 2, 3`; here `0, 1, 2`), agreement being
immediate. -/
theorem exercise_131_1 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {s : Profile (threeForm Pie3).Strategy} (hst : IsStationary3 s)
    (hs : (threePieGame δ).IsSubgamePerfect s) :
    ∃ x : Pie3, threeOutcome ((threeForm Pie3).outcome s).1 = some (x, 0) ∧
      ∀ k : Fin 3, x.1 k = δ ^ (k : ℕ) / (1 + δ + δ ^ 2) := by
  refine ⟨statProp δ 0, ?_, statProp_zero hδ0.le⟩
  have h := (exercise_131_1_proposals hδ0 hδ1 hst hs [] (isNonterminal_trounds [] (unitPie 0))).2
  exact h

open Classical in
/-- The first responder's stationary rule of the stationary equilibria (accept iff the share is
at least `δ/(1 + δ + δ²)`, or, if `lax`, the second responder is going to reject). -/
noncomputable def statA1 (δ : ℝ) (lax : Bool) (i : Fin 3) (y : Pie3) : Bool :=
  decide (δ * (statProp δ i).1 i ≤ y.1 i ∨
    (lax = true ∧ y.1 (i + 1) < δ * (statProp δ i).1 (i + 1)))

open Classical in
/-- The second responder's stationary rule (accept iff the share is at least
`δ²/(1 + δ + δ²)`). -/
noncomputable def statA2 (δ : ℝ) (i : Fin 3) (y : Pie3) : Bool :=
  decide (δ * (statProp δ (i + 2)).1 i ≤ y.1 i)

/-- The stationary equilibria (`lax = false`: the first responder accepts iff his share is at
least `δ/(1 + δ + δ²)`; `lax = true`: he also accepts whatever the second responder rejects). -/
noncomputable def statProfile (δ : ℝ) (lax : Bool) : Profile (threeForm Pie3).Strategy :=
  thrProfile δ (fun rs => statProp δ (per3 rs.length)) (fun rs _ => statProp δ (per3 rs.length + 1))
    lax

theorem statProfile_isStationary (δ : ℝ) (lax : Bool) : IsStationary3 (statProfile δ lax) := by
  refine ⟨fun i => statProp δ i, statA1 δ lax, statA2 δ,
    fun rs hn => tProfile_act_rounds _ _ _ rs hn, fun rs y hn => ?_, fun rs y hn => ?_⟩
  · rw [statProfile, thrProfile, tProfile_act_propose, statA1]
    congr 1
    simp only [thrR1, (fin3_add (per3 rs.length)).1]
  · rw [statProfile, thrProfile, tProfile_act_first, statA2]
    congr 1
    simp only [thrR2, (fin3_add (per3 rs.length)).2.2]

theorem statProfile_cell {δ : ℝ} (hδ0 : 0 ≤ δ) (lax : Bool) (rs : List (Pie3 × Bool)) :
    tcell (statProfile δ lax) (trounds rs) (trounds_mem rs) =
      some (statProp δ (per3 rs.length), rs.length) := by
  have hS : 0 < 1 + δ + δ ^ 2 := by positivity
  refine thrProfile_cell lax (fun qs => ?_) (fun qs => ?_) rs
  · rw [statProp_self hδ0, statProp_succ hδ0]
    exact le_of_eq (by ring)
  · rw [statProp_next_succ hδ0, statProp_succ_succ hδ0]
    exact le_of_eq (by ring)

theorem statProfile_isSubgamePerfect {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (lax : Bool) :
    (threePieGame δ).IsSubgamePerfect (statProfile δ lax) := by
  have hS : 0 < 1 + δ + δ ^ 2 := by positivity
  refine thrProfile_isSubgamePerfect hδ0 lax (fun rs y b => ?_) (fun qs => ?_) (fun qs => ?_)
    (fun qs y h1 h2 => ?_) (fun qs y => ?_)
  · simp only [List.length_append, List.length_singleton, per3_succ]
  · rw [statProp_self hδ0, statProp_succ hδ0]
    exact le_of_eq (by ring)
  · rw [statProp_next_succ hδ0, statProp_succ_succ hδ0]
    exact le_of_eq (by ring)
  · rw [statProp_self hδ0] at h1
    rw [statProp_next_succ hδ0] at h2
    rw [statProp_self hδ0]
    have hy := y.rot_sum (per3 qs.length)
    have hsum : 1 / (1 + δ + δ ^ 2) + δ / (1 + δ + δ ^ 2) + δ ^ 2 / (1 + δ + δ ^ 2) = 1 := by
      field_simp
    have e1 : δ * (1 / (1 + δ + δ ^ 2)) = δ / (1 + δ + δ ^ 2) := by ring
    have e2 : δ * (δ / (1 + δ + δ ^ 2)) = δ ^ 2 / (1 + δ + δ ^ 2) := by ring
    linarith
  · rw [statProp_next_prev hδ0, statProp_self hδ0]
    rw [show δ * (δ ^ 2 / (1 + δ + δ ^ 2)) = δ ^ 3 / (1 + δ + δ ^ 2) by ring]
    exact div_le_div_of_nonneg_right (pow_le_one₀ hδ0 hδ1) hS.le

/-- **Exercise 131.1** (O&R, p. 131), existence: for `0 < δ < 1` there is a stationary subgame
perfect equilibrium; its outcome is `(x*, 0)` with `x*ₖ = δᵏ⁻¹/(1 + δ + δ²)`. -/
theorem exercise_131_1_exists {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ s, IsStationary3 s ∧ (threePieGame δ).IsSubgamePerfect s ∧
      threeOutcome ((threeForm Pie3).outcome s).1 = some (statProp δ 0, 0) :=
  ⟨statProfile δ false, statProfile_isStationary δ false,
    statProfile_isSubgamePerfect hδ0.le hδ1.le false, statProfile_cell hδ0.le false []⟩

/-- **Exercise 131.1** (O&R, p. 131) as printed speaks of "the unique subgame perfect
equilibrium" in stationary strategies. The outcome and the proposals are unique
(`exercise_131_1`, `exercise_131_1_proposals`), but the strategies are not: the first responder
may also accept every proposal that the second responder rejects. -/
theorem exercise_131_1_printed_false {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ s t, IsStationary3 s ∧ IsStationary3 t ∧ (threePieGame δ).IsSubgamePerfect s ∧
      (threePieGame δ).IsSubgamePerfect t ∧ s ≠ t := by
  refine ⟨statProfile δ false, statProfile δ true, statProfile_isStationary δ false,
    statProfile_isStationary δ true, statProfile_isSubgamePerfect hδ0.le hδ1.le false,
    statProfile_isSubgamePerfect hδ0.le hδ1.le true, fun h => ?_⟩
  have hS : 0 < 1 + δ + δ ^ 2 := by positivity
  have hn := isNonterminal_tpropose [] (unitPie 0)
  have e := congrArg (fun t => (threeForm Pie3).act t _ hn) h
  simp only [statProfile, thrProfile, tProfile_act_propose, Sum.inr.injEq] at e
  have hp0 : per3 ([] : List (Pie3 × Bool)).length = 0 := rfl
  have hf : thrR1 δ (fun rs _ => statProp δ (per3 rs.length + 1)) false [] (unitPie 0) = false := by
    simp only [thrR1, hp0, decide_eq_false_iff_not, not_or, not_le, Bool.false_eq_true,
      false_and, not_false_eq_true, and_true]
    rw [statProp_self hδ0.le, unitPie_ne (by decide)]
    positivity
  have ht : thrR1 δ (fun rs _ => statProp δ (per3 rs.length + 1)) true [] (unitPie 0) = true := by
    simp only [thrR1, hp0, decide_eq_true_eq, true_and]
    right
    rw [statProp_next_succ hδ0.le, unitPie_ne (by decide)]
    positivity
  rw [hf, ht] at e
  exact absurd e (by decide)

end OR.BargainingGames
