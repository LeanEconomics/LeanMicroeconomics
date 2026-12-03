/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORBargainingGames.Procedures

/-!
# Opting out (O&R §7.4.3, pp. 128-129)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 7, §7.4.3 "Opting Out".

* **The game** (p. 128): `optForm X S` (actions `X ⊕ Option Bool`; the responder of period `t`
  may opt out iff `t ∈ S`; the book's game, player 2 only and only when responding, is
  `S = evenPeriods`), outcomes `optOutcome` in `(X × T) ∪ {D} ∪ ({Out} × T)`, `optOutGame`;
  the outcome calculus `ocell`, the one deviation property (`optPayGame_isContinuousAtInfinity`)
  and the sufficient condition `opt_isSubgamePerfect_of_cells`.
* **Exercise 129.1** (`ooGame δ b`: `uᵢ(x, t) = δᵗ xᵢ`, `uᵢ(D) = 0`, `u₁(Out, t) = 0`,
  `u₂(Out, t) = δᵗ b`, `b < 1`): with `a = max(δ/(1 + δ), b)`, `x̂ = (1 − a, a)`,
  `ŷ = (δ(1 − a), 1 − δ(1 − a))`, `ooProfile_isSubgamePerfect` (existence) and
  `exercise_129_1_unique` (every SPE: 1 always proposes `x̂`, 2 always proposes `ŷ`, each
  accepted; Shaked-Sutton bounds with the outside option as a floor), `exercise_129_1`.
* **The two cases of the text**: `claim_7_4_g` (`(Out, 0) ≼₂ (y*, 1)`: the outcome is that of the
  game without the outside option) and `claim_7_4_h` (`(Out, 0) ≻₂ (y*, 1)`: `x̂ = (1 − b, b)`
  with `(x̂, 0) ∼₂ (Out, 0)`, `(ŷ, 0) ∼₁ (x̂, 1)`, outcome equivalent for 2 to opting out), and
  the boundary case `(Out, 0) ∼₂ (y*, 1)`, not covered by the book, `claim_7_4_g_boundary`.

* **The claims in general** (A1-A4, the standing hypotheses `RubinsteinHyp` of Proposition 122.1
  with the unique pair `(x*, y*)`; `(Out, t) ∼₁ D`, `(Out, t)` worth `δᵗ c₂` to player 2): the
  Shaked-Sutton argument with the outside option as a floor (`shakedSutton_floor`, the unique
  root `floor_root` of `φ(a) = max(c₂, δ φ(δ a))`, the bounds `optg_lower`, `optg_floor`,
  `optg_facts`), every SPE (`optg_cells`), existence (`optgProfile_isSubgamePerfect`), both cases
  at once (`optg_spe`), `claim_7_4_g_general` and `claim_7_4_h_general` (instances:
  `claim_7_4_gh_general_instance`); `optOutGame_eq_optPayGame` covers any preferences
  represented by `oVal`.

Departures: player 2's preferences over `{Out} × T` are taken to be represented by `δᵗ c₂`
(the book specifies only `(Out, t) ∼₁ D`); claim 7.4.h needs `(b², 0) ≻₂ (Out, 0)` (for `x̂` to
exist), and claim 7.4.g is proved with the weak `(Out, 0) ≾₂ (y*, 1)`.
-/

namespace OR.BargainingGames

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation

variable {X : Type*}

/-! ### Histories of the game with an outside option -/

/-- The rounds `(x⁰, R, …, xᵗ, R)` of rejected proposals in the game with an outside option:
actions `X ⊕ Option Bool`, a proposal is `Sum.inl x`, "accept" is `Sum.inr (some true)`,
"reject" is `Sum.inr (some false)` and "opt out" is `Sum.inr none`. -/
def orounds : List X → List (X ⊕ Option Bool)
  | [] => []
  | x :: xs => Sum.inl x :: Sum.inr (some false) :: orounds xs

@[simp] theorem orounds_nil : orounds ([] : List X) = [] := rfl

@[simp] theorem orounds_cons (x : X) (xs : List X) :
    orounds (x :: xs) = Sum.inl x :: Sum.inr (some false) :: orounds xs := rfl

@[simp] theorem length_orounds (xs : List X) : (orounds xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [orounds_cons, List.length_cons, ih]; ring

theorem orounds_concat (xs : List X) (x : X) :
    orounds (xs ++ [x]) = orounds xs ++ [Sum.inl x, Sum.inr (some false)] := by
  induction xs with
  | nil => rfl
  | cons y xs ih => simp [ih]

/-- The periods shifted by `n`: `t ∈ shiftPeriods S n` iff `t + n ∈ S`. -/
def shiftPeriods (S : Set ℕ) (n : ℕ) : Set ℕ := {t | t + n ∈ S}

/-- The histories of the game in which the responder of period `t` may opt out iff `t ∈ S`
(O&R, §7.4.3, p. 128; the book's case, player 2 only, is `S` = the even periods): entries in
even positions are proposals, entries in odd positions are responses, an acceptance or an
opting out can only be the last entry, and opting out in position `k` requires the period
`k / 2` to be in `S`. -/
def IsOptHist (S : Set ℕ) (h : List (X ⊕ Option Bool)) : Prop :=
  ∀ k (hk : k < h.length), (Even k ↔ h[k].isLeft = true) ∧
    (h[k] = Sum.inr (some true) → k + 1 = h.length) ∧
    (h[k] = Sum.inr none → k + 1 = h.length ∧ k / 2 ∈ S)

theorem isOptHist_nil (S : Set ℕ) : IsOptHist S ([] : List (X ⊕ Option Bool)) :=
  fun _ hk => absurd hk (by simp)

theorem isOptHist_single (S : Set ℕ) (x : X) : IsOptHist S [(Sum.inl x : X ⊕ Option Bool)] := by
  intro k hk
  simp only [List.length_singleton, Nat.lt_one_iff] at hk
  subst hk
  simp

theorem isOptHist_pair (S : Set ℕ) (x : X) (b : Option Bool) (hb : b = none → 0 ∈ S) :
    IsOptHist S [Sum.inl x, Sum.inr b] := by
  intro k hk
  simp only [List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ => simp
  | 1, _ =>
    refine ⟨by simp, fun _ => rfl, fun e => ⟨rfl, ?_⟩⟩
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Sum.inr.injEq] at e
    exact hb e

theorem isOptHist_cons_cons (S : Set ℕ) (x : X) (h : List (X ⊕ Option Bool)) :
    IsOptHist S (Sum.inl x :: Sum.inr (some false) :: h) ↔ IsOptHist (shiftPeriods S 1) h := by
  constructor
  · intro H k hk
    obtain ⟨h1, h2, h3⟩ := H (k + 2) (by simp; omega)
    simp only [List.getElem_cons_succ, List.length_cons] at h1 h2 h3
    refine ⟨by rw [← h1]; simp [Nat.even_add], fun e => by have := h2 e; omega, fun e => ?_⟩
    obtain ⟨e1, e2⟩ := h3 e
    refine ⟨by omega, ?_⟩
    change k / 2 + 1 ∈ S
    rwa [show k / 2 + 1 = (k + 2) / 2 by omega]
  · intro H k hk
    match k, hk with
    | 0, _ => simp
    | 1, _ => simp
    | k + 2, hk =>
      simp only [List.length_cons] at hk
      obtain ⟨h1, h2, h3⟩ := H k (by omega)
      simp only [List.getElem_cons_succ, List.length_cons]
      refine ⟨by rw [← h1]; simp [Nat.even_add], fun e => by have := h2 e; omega,
        fun e => ?_⟩
      obtain ⟨e1, e2⟩ := h3 e
      refine ⟨by omega, ?_⟩
      have : k / 2 + 1 ∈ S := e2
      rwa [show k / 2 + 1 = (k + 2) / 2 by omega] at this

theorem not_isOptHist_inr (S : Set ℕ) (b : Option Bool) (h : List (X ⊕ Option Bool)) :
    ¬IsOptHist S (Sum.inr b :: h) := by
  intro H
  have := (H 0 (by simp)).1
  simp at this

theorem not_isOptHist_inl_inl (S : Set ℕ) (x y : X) (h : List (X ⊕ Option Bool)) :
    ¬IsOptHist S (Sum.inl x :: Sum.inl y :: h) := by
  intro H
  have := (H 1 (by simp)).1
  simp at this

/-- Every history is of type I, II, III (an acceptance) or an opting out. -/
theorem isOptHist_cases : ∀ (S : Set ℕ) (h : List (X ⊕ Option Bool)), IsOptHist S h →
    (∃ xs, h = orounds xs) ∨ (∃ xs x, h = orounds xs ++ [Sum.inl x]) ∨
      (∃ xs x, h = orounds xs ++ [Sum.inl x, Sum.inr (some true)]) ∨
      ∃ xs x, xs.length ∈ S ∧ h = orounds xs ++ [Sum.inl x, Sum.inr none]
  | _, [], _ => Or.inl ⟨[], rfl⟩
  | _, [Sum.inl x], _ => Or.inr (Or.inl ⟨[], x, rfl⟩)
  | S, Sum.inr b :: h, H => absurd H (not_isOptHist_inr S b h)
  | S, Sum.inl x :: Sum.inl y :: h, H => absurd H (not_isOptHist_inl_inl S x y h)
  | _, Sum.inl x :: Sum.inr (some true) :: h, H => by
    have := (H 1 (by simp)).2.1 rfl
    simp only [List.length_cons] at this
    obtain rfl : h = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact Or.inr (Or.inr (Or.inl ⟨[], x, rfl⟩))
  | _, Sum.inl x :: Sum.inr none :: h, H => by
    obtain ⟨e1, e2⟩ := (H 1 (by simp)).2.2 rfl
    simp only [List.length_cons] at e1
    obtain rfl : h = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact Or.inr (Or.inr (Or.inr ⟨[], x, e2, rfl⟩))
  | S, Sum.inl x :: Sum.inr (some false) :: h, H => by
    rcases isOptHist_cases (shiftPeriods S 1) h ((isOptHist_cons_cons S x h).mp H) with
      ⟨xs, rfl⟩ | ⟨xs, y, rfl⟩ | ⟨xs, y, rfl⟩ | ⟨xs, y, hS, rfl⟩
    · exact Or.inl ⟨x :: xs, rfl⟩
    · exact Or.inr (Or.inl ⟨x :: xs, y, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x :: xs, y, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨x :: xs, y, hS, rfl⟩))

theorem isOptHist_orounds_append (S : Set ℕ) (xs : List X) {h : List (X ⊕ Option Bool)}
    (H : IsOptHist (shiftPeriods S xs.length) h) : IsOptHist S (orounds xs ++ h) := by
  induction xs generalizing S with
  | nil => simpa [shiftPeriods] using H
  | cons x xs ih =>
    rw [orounds_cons, List.cons_append, List.cons_append, isOptHist_cons_cons]
    refine ih _ ?_
    have e : shiftPeriods (shiftPeriods S 1) xs.length = shiftPeriods S (x :: xs).length := by
      ext t
      change t + xs.length + 1 ∈ S ↔ t + (xs.length + 1) ∈ S
      rw [Nat.add_assoc]
    rw [e]
    exact H

/-! ### The game form (O&R §7.4.3, p. 128) -/

/-- **Definition** (O&R, §7.4.3, p. 128). The game form of the bargaining game of alternating
offers in which the responder of period `t` may also opt out (`Sum.inr none`) iff `t ∈ S`; the
book's game, in which only player 2 may opt out and only when responding to an offer, has
`S = {t | Even t}`. The player function is that of `altOffersForm`. -/
def optForm (X : Type*) (S : Set ℕ) : ExtensiveGameForm (Fin 2) (X ⊕ Option Bool) where
  H := {h | IsOptHist S h}
  nil_mem := isOptHist_nil S
  mem_of_append_mem h h' hm k hk := by
    have hk' : k < (h ++ h').length := by simp only [List.length_append]; omega
    obtain ⟨h1, h2, h3⟩ := hm k hk'
    rw [List.getElem_append_left hk] at h1 h2 h3
    refine ⟨h1, fun e => ?_, fun e => ?_⟩
    · have := h2 e
      simp only [List.length_append] at this
      omega
    · obtain ⟨e1, e2⟩ := h3 e
      simp only [List.length_append] at e1
      exact ⟨by omega, e2⟩
  player h := if Even h.length then proposerAt (h.length / 2) else responderAt (h.length / 2)

theorem orounds_mem (S : Set ℕ) (xs : List X) : orounds xs ∈ (optForm X S).H := by
  have := isOptHist_orounds_append S xs (isOptHist_nil (shiftPeriods S xs.length))
  rw [List.append_nil] at this
  exact this

theorem orounds_propose_mem (S : Set ℕ) (xs : List X) (x : X) :
    orounds xs ++ [Sum.inl x] ∈ (optForm X S).H :=
  isOptHist_orounds_append S xs (isOptHist_single _ x)

theorem orounds_respond_mem (S : Set ℕ) (xs : List X) (x : X) (b : Bool) :
    orounds xs ++ [Sum.inl x, Sum.inr (some b)] ∈ (optForm X S).H :=
  isOptHist_orounds_append S xs (isOptHist_pair _ x _ fun e => by simp at e)

theorem orounds_out_mem {S : Set ℕ} {xs : List X} (hS : xs.length ∈ S) (x : X) :
    orounds xs ++ [Sum.inl x, Sum.inr none] ∈ (optForm X S).H :=
  isOptHist_orounds_append S xs (isOptHist_pair _ x _ fun _ => by simpa [shiftPeriods] using hS)

theorem optForm_player_rounds (S : Set ℕ) (xs : List X) :
    (optForm X S).player (orounds xs) = proposerAt xs.length := by
  simp [optForm]

theorem optForm_player_propose (S : Set ℕ) (xs : List X) (x : X) :
    (optForm X S).player (orounds xs ++ [Sum.inl x]) = responderAt xs.length := by
  have h2 : (2 * xs.length + 1) / 2 = xs.length := by omega
  simp [optForm, h2]

theorem isNonterminal_orounds (S : Set ℕ) (xs : List X) (y : X) :
    (optForm X S).IsNonterminal (orounds xs) :=
  ⟨orounds_mem S xs, Sum.inl y, orounds_propose_mem S xs y⟩

theorem isNonterminal_orounds_propose (S : Set ℕ) (xs : List X) (x : X) :
    (optForm X S).IsNonterminal (orounds xs ++ [Sum.inl x]) :=
  ⟨orounds_propose_mem S xs x, Sum.inr (some true), by
    simpa using orounds_respond_mem S xs x true⟩

/-- After a history of type I the mover proposes. -/
theorem optForm_actionSet_rounds (S : Set ℕ) (xs : List X) {a : X ⊕ Option Bool}
    (ha : orounds xs ++ [a] ∈ (optForm X S).H) : ∃ y, a = Sum.inl y := by
  rcases a with y | b
  · exact ⟨y, rfl⟩
  · have := (ha (orounds xs).length (by simp)).1
    simp at this

/-- After a history of type II the mover accepts, rejects, or (only if allowed) opts out. -/
theorem optForm_actionSet_propose (S : Set ℕ) (xs : List X) (x : X) {a : X ⊕ Option Bool}
    (ha : orounds xs ++ [Sum.inl x] ++ [a] ∈ (optForm X S).H) :
    (∃ b : Bool, a = Sum.inr (some b)) ∨ (a = Sum.inr none ∧ xs.length ∈ S) := by
  rcases a with y | (_ | b)
  · have := (ha ((orounds xs).length + 1) (by simp)).1
    simp [List.getElem_append_right] at this
  · right
    refine ⟨rfl, ?_⟩
    have := ((ha ((orounds xs).length + 1) (by simp)).2.2 (by
      simp [List.getElem_append_right])).2
    simpa [show (2 * xs.length + 1) / 2 = xs.length by omega] using this
  · exact Or.inl ⟨b, rfl⟩

theorem isFiniteTerminal_oaccept (S : Set ℕ) (xs : List X) (x : X) :
    (optForm X S).IsFiniteTerminal (orounds xs ++ [Sum.inl x, Sum.inr (some true)]) := by
  refine ⟨orounds_respond_mem S xs x true, fun a H => ?_⟩
  have := (H ((orounds xs).length + 1) (by simp)).2.1 (by simp [List.getElem_append_right])
  simp at this

theorem isFiniteTerminal_oout {S : Set ℕ} {xs : List X} (hS : xs.length ∈ S) (x : X) :
    (optForm X S).IsFiniteTerminal (orounds xs ++ [Sum.inl x, Sum.inr none]) := by
  refine ⟨orounds_out_mem hS x, fun a H => ?_⟩
  have := ((H ((orounds xs).length + 1) (by simp)).2.2 (by
    simp [List.getElem_append_right])).1
  simp at this

/-- The nonterminal histories are those of types I and II (with at least one agreement). -/
theorem optForm_isNonterminal_cases [Nonempty X] (S : Set ℕ) {h : List (X ⊕ Option Bool)}
    (hh : (optForm X S).IsNonterminal h) :
    (∃ xs, h = orounds xs) ∨ ∃ xs x, h = orounds xs ++ [Sum.inl x] := by
  rcases isOptHist_cases S h hh.1 with hI | hII | ⟨xs, x, rfl⟩ | ⟨xs, x, hS, rfl⟩
  · exact Or.inl hI
  · exact Or.inr hII
  · obtain ⟨a, ha⟩ := hh.2
    exact absurd ha ((isFiniteTerminal_oaccept S xs x).2 a)
  · obtain ⟨a, ha⟩ := hh.2
    exact absurd ha ((isFiniteTerminal_oout hS x).2 a)

/-- The finite terminal histories are acceptances and opting outs. -/
theorem optForm_isFiniteTerminal_cases [Nonempty X] (S : Set ℕ) {h : List (X ⊕ Option Bool)}
    (ht : (optForm X S).IsFiniteTerminal h) :
    (∃ xs x, h = orounds xs ++ [Sum.inl x, Sum.inr (some true)]) ∨
      ∃ xs x, xs.length ∈ S ∧ h = orounds xs ++ [Sum.inl x, Sum.inr none] := by
  rcases isOptHist_cases S h ht.1 with ⟨xs, rfl⟩ | ⟨xs, x, rfl⟩ | hIII | hO
  · exact absurd (isNonterminal_orounds S xs (Classical.arbitrary X)).2.choose_spec
      (ht.2 _)
  · exact absurd (isNonterminal_orounds_propose S xs x).2.choose_spec (ht.2 _)
  · exact Or.inl hIII
  · exact Or.inr hO

/-! ### Outcomes: agreement, opting out, disagreement -/

/-- The outcome of a terminal history: `some (some x, t)` for agreement on `x` in period `t`,
`some (none, t)` for `(Out, t)` (opting out in period `t`), `none` for `D`. -/
def optOutcome : ActionSeq (X ⊕ Option Bool) → Option (Option X × ℕ)
  | Sum.inl h =>
    match h.reverse with
    | Sum.inr (some true) :: Sum.inl x :: _ => some (some x, h.length / 2 - 1)
    | Sum.inr none :: Sum.inl _ :: _ => some (none, h.length / 2 - 1)
    | _ => none
  | Sum.inr _ => none

theorem optOutcome_accept (xs : List X) (x : X) :
    optOutcome (Sum.inl (orounds xs ++ [Sum.inl x, Sum.inr (some true)])) =
      some (some x, xs.length) := by
  simp [optOutcome]

theorem optOutcome_out (xs : List X) (x : X) :
    optOutcome (Sum.inl (orounds xs ++ [Sum.inl x, Sum.inr none])) = some (none, xs.length) := by
  simp [optOutcome]

@[simp] theorem optOutcome_inr (z : ℕ → X ⊕ Option Bool) : optOutcome (Sum.inr z) = none := rfl

/-- **Definition** (O&R, §7.4.3, p. 128). The bargaining game of alternating offers with an
outside option: preferences `≿ᵢ` over `(X × T) ∪ {D} ∪ ({Out} × T)` (encoded as
`Option (Option X × ℕ)`), induced on terminal histories by `optOutcome`. -/
def optOutGame (S : Set ℕ) (pref : Fin 2 → Option (Option X × ℕ) → Option (Option X × ℕ) → Prop)
    (hpref : ∀ i, IsPreference (pref i)) : ExtensiveGame (Fin 2) (X ⊕ Option Bool) where
  form := optForm X S
  pref i := consequencePref (fun z : (optForm X S).Terminal => optOutcome z.1) (pref i)
  isPreference i := (claim_2_1_b _ (hpref i)).1

/-! ### Outcome calculus -/

/-- The member of `(X × T) ∪ {D} ∪ ({Out} × T)` reached by `s` from the history `h`. -/
noncomputable def ocell {S : Set ℕ} (s : Profile (optForm X S).Strategy)
    (h : List (X ⊕ Option Bool)) (hh : h ∈ (optForm X S).H) : Option (Option X × ℕ) :=
  optOutcome ((optForm X S).outcomeFrom s h hh).1

theorem ocell_congr {S : Set ℕ} (s : Profile (optForm X S).Strategy)
    {h h' : List (X ⊕ Option Bool)} (e : h = h') (hh : h ∈ (optForm X S).H)
    (hh' : h' ∈ (optForm X S).H) : ocell s h hh = ocell s h' hh' := by
  subst e
  rfl

theorem ocell_accept {S : Set ℕ} (s : Profile (optForm X S).Strategy) (xs : List X) (y : X) :
    ocell s (orounds xs ++ [Sum.inl y, Sum.inr (some true)]) (orounds_respond_mem S xs y true) =
      some (some y, xs.length) := by
  unfold ocell
  rw [(optForm X S).outcomeFrom_of_isFiniteTerminal s (isFiniteTerminal_oaccept S xs y)]
  exact optOutcome_accept xs y

theorem ocell_out {S : Set ℕ} (s : Profile (optForm X S).Strategy) {xs : List X}
    (hS : xs.length ∈ S) (y : X) :
    ocell s (orounds xs ++ [Sum.inl y, Sum.inr none]) (orounds_out_mem hS y) =
      some (none, xs.length) := by
  unfold ocell
  rw [(optForm X S).outcomeFrom_of_isFiniteTerminal s (isFiniteTerminal_oout hS y)]
  exact optOutcome_out xs y

theorem ocell_reject {S : Set ℕ} (s : Profile (optForm X S).Strategy) (xs : List X) (y : X) :
    ocell s (orounds xs ++ [Sum.inl y, Sum.inr (some false)]) (orounds_respond_mem S xs y false) =
      ocell s (orounds (xs ++ [y])) (orounds_mem S _) :=
  ocell_congr s (orounds_concat xs y).symm _ _

/-- At a history of type I the proposer proposes some `x`. -/
theorem ocell_rounds_eq {S : Set ℕ} (s : Profile (optForm X S).Strategy) (xs : List X) (y : X) :
    ∃ x, (optForm X S).act s (orounds xs) (isNonterminal_orounds S xs y) = Sum.inl x ∧
      ocell s (orounds xs) (orounds_mem S xs) =
        ocell s (orounds xs ++ [Sum.inl x]) (orounds_propose_mem S xs x) := by
  have hn := isNonterminal_orounds S xs y
  obtain ⟨x, hx⟩ := optForm_actionSet_rounds S xs ((optForm X S).act_mem s _ hn)
  refine ⟨x, hx, ?_⟩
  have e := (optForm X S).outcomeFrom_eq_append_act s hn
  have e2 : orounds xs ++ [(optForm X S).act s (orounds xs) hn] = orounds xs ++ [Sum.inl x] := by
    rw [hx]
  change optOutcome _ = optOutcome _
  rw [e]
  exact ocell_congr s e2 _ _

/-- At a history of type II the responder accepts, rejects, or opts out (only if allowed). -/
theorem ocell_propose_cases {S : Set ℕ} (s : Profile (optForm X S).Strategy) (xs : List X)
    (y : X) :
    ((optForm X S).act s (orounds xs ++ [Sum.inl y]) (isNonterminal_orounds_propose S xs y) =
        Sum.inr (some true) ∧
      ocell s (orounds xs ++ [Sum.inl y]) (orounds_propose_mem S xs y) =
        some (some y, xs.length)) ∨
    ((optForm X S).act s (orounds xs ++ [Sum.inl y]) (isNonterminal_orounds_propose S xs y) =
        Sum.inr (some false) ∧
      ocell s (orounds xs ++ [Sum.inl y]) (orounds_propose_mem S xs y) =
        ocell s (orounds (xs ++ [y])) (orounds_mem S _)) ∨
    ((optForm X S).act s (orounds xs ++ [Sum.inl y]) (isNonterminal_orounds_propose S xs y) =
        Sum.inr none ∧ xs.length ∈ S ∧
      ocell s (orounds xs ++ [Sum.inl y]) (orounds_propose_mem S xs y) =
        some (none, xs.length)) := by
  have hn := isNonterminal_orounds_propose S xs y
  have hm := (optForm X S).act_mem s _ hn
  have e := (optForm X S).outcomeFrom_eq_append_act s hn
  rcases optForm_actionSet_propose S xs y hm with ⟨b, hb⟩ | ⟨hb, hS⟩
  · have key : ocell s (orounds xs ++ [Sum.inl y]) (orounds_propose_mem S xs y) =
        ocell s (orounds xs ++ [Sum.inl y, Sum.inr (some b)]) (orounds_respond_mem S xs y b) := by
      have e2 : orounds xs ++ [Sum.inl y] ++ [(optForm X S).act s _ hn] =
          orounds xs ++ [Sum.inl y, Sum.inr (some b)] := by
        rw [hb]
        simp
      change optOutcome _ = optOutcome _
      rw [e]
      exact ocell_congr s e2 _ _
    cases b
    · exact Or.inr (Or.inl ⟨hb, key.trans (ocell_reject s xs y)⟩)
    · exact Or.inl ⟨hb, key.trans (ocell_accept s xs y)⟩
  · refine Or.inr (Or.inr ⟨hb, hS, ?_⟩)
    have e2 : orounds xs ++ [Sum.inl y] ++ [(optForm X S).act s _ hn] =
        orounds xs ++ [Sum.inl y, Sum.inr none] := by
      rw [hb]
      simp
    have key : ocell s (orounds xs ++ [Sum.inl y]) (orounds_propose_mem S xs y) =
        ocell s (orounds xs ++ [Sum.inl y, Sum.inr none]) (orounds_out_mem hS y) := by
      change optOutcome _ = optOutcome _
      rw [e]
      exact ocell_congr s e2 _ _
    exact key.trans (ocell_out s hS y)

/-- A terminal history `(x⁰, R, …, xᵏ⁻¹, R, y, A)` or `(…, y, Out)` that extends `orounds xs`
ends in a period `k ≥ |xs|`. -/
theorem le_of_orounds_prefix (xs ys : List X) (y : X) (b : Option Bool) (hb : b ≠ some false)
    (hp : orounds xs <+: orounds ys ++ [Sum.inl y, Sum.inr b]) : xs.length ≤ ys.length := by
  have hl := hp.length_le
  simp only [List.length_append, length_orounds, List.length_cons, List.length_nil] at hl
  by_contra hlt
  have he : xs.length = ys.length + 1 := by omega
  have heq : orounds xs = orounds ys ++ [Sum.inl y, Sum.inr b] :=
    hp.eq_of_length (by simp [he]; ring)
  obtain ⟨zs, w, rfl⟩ : ∃ zs w, xs = zs ++ [w] := by
    rcases List.eq_nil_or_concat xs with h0 | ⟨zs, w, h1⟩
    · simp [h0] at he
    · exact ⟨zs, w, by rw [h1, List.concat_eq_append]⟩
  rw [orounds_concat] at heq
  have hlast := congrArg List.getLast? heq
  simp only [List.getLast?_append, List.getLast?_cons_cons, List.getLast?_singleton,
    Option.some_or, Option.some.injEq, Sum.inr.injEq] at hlast
  exact hb hlast.symm

/-- An outcome reached from a history of type I in period `t` lies in period `t` or later. -/
theorem le_of_ocell_rounds [Nonempty X] {S : Set ℕ} (s : Profile (optForm X S).Strategy)
    (xs : List X) {o : Option X} {k : ℕ}
    (hc : ocell s (orounds xs) (orounds_mem S xs) = some (o, k)) : xs.length ≤ k := by
  have hp := (optForm X S).isSeqPrefix_outcomeFrom s (orounds_mem S xs)
  unfold ocell at hc
  generalize (optForm X S).outcomeFrom s (orounds xs) (orounds_mem S xs) = z at hc hp
  obtain ⟨z | z, hz⟩ := z
  · rcases optForm_isFiniteTerminal_cases S hz with ⟨ys, y, rfl⟩ | ⟨ys, y, -, rfl⟩
    · rw [optOutcome_accept] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      rw [← hc.2]
      exact le_of_orounds_prefix xs ys y _ (by simp) hp
    · rw [optOutcome_out] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      rw [← hc.2]
      exact le_of_orounds_prefix xs ys y _ (by simp) hp
  · simp at hc

/-! ### Payoffs -/

/-- The payoff `δᵗ v(x)` of agreement `(x, t)`, `δᵗ c` of opting out `(Out, t)`, and `0` of `D`
(O&R Exercise 129.1, p. 129: `uᵢ(x, t) = δᵗ xᵢ`, `uᵢ(D) = 0`, `u₁(Out, t) = 0`,
`u₂(Out, t) = δᵗ b`). -/
def oVal (δ : ℝ) (v : X → ℝ) (c : ℝ) : Option (Option X × ℕ) → ℝ
  | none => 0
  | some (some x, t) => δ ^ t * v x
  | some (none, t) => δ ^ t * c

@[simp] theorem oVal_none (δ : ℝ) (v : X → ℝ) (c : ℝ) : oVal δ v c none = 0 := rfl

@[simp] theorem oVal_agree (δ : ℝ) (v : X → ℝ) (c : ℝ) (x : X) (t : ℕ) :
    oVal δ v c (some (some x, t)) = δ ^ t * v x := rfl

@[simp] theorem oVal_out (δ : ℝ) (v : X → ℝ) (c : ℝ) (t : ℕ) :
    oVal δ v c (some (none, t)) = δ ^ t * c := rfl

/-- The game with an outside option whose preferences are represented by `oVal δ (v i) (c i)`:
agreement `(x, t)` worth `δᵗ vᵢ(x)`, `(Out, t)` worth `δᵗ cᵢ`, `D` worth `0`. -/
def optPayGame (S : Set ℕ) (δ : ℝ) (v : Fin 2 → X → ℝ) (c : Fin 2 → ℝ) :
    ExtensiveGame (Fin 2) (X ⊕ Option Bool) :=
  optOutGame S (fun i => UtilityPref (oVal δ (v i) (c i)))
    fun i => isPreference_of_represents (u := oVal δ (v i) (c i)) fun _ _ => Iff.rfl

theorem optPayGame_pref (S : Set ℕ) (δ : ℝ) (v : Fin 2 → X → ℝ) (c : Fin 2 → ℝ) (i : Fin 2)
    (z w : (optForm X S).Terminal) :
    (optPayGame S δ v c).pref i z w ↔
      oVal δ (v i) (c i) (optOutcome w.1) ≤ oVal δ (v i) (c i) (optOutcome z.1) :=
  Iff.rfl

/-- The preferences of `optPayGame` are continuous at infinity when `0 < δ < 1` and agreements
are worth at least `D` (`vᵢ ≥ 0`); an outside option worth less than `D` is allowed. Hence the
one deviation property holds. -/
theorem optPayGame_isContinuousAtInfinity [Nonempty X] (S : Set ℕ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {v : Fin 2 → X → ℝ} (hv : ∀ i x, 0 ≤ v i x) (c : Fin 2 → ℝ) :
    IsContinuousAtInfinity (optPayGame S δ v c) := by
  intro i z w x hx hst
  have hU : oVal δ (v i) (c i) (optOutcome w.1) < 0 := by
    have h2 : ¬oVal δ (v i) (c i) (optOutcome z.1) ≤ oVal δ (v i) (c i) (optOutcome w.1) :=
      hst.2
    rw [hx, optOutcome_inr, oVal_none] at h2
    exact lt_of_not_ge h2
  set Uw := oVal δ (v i) (c i) (optOutcome w.1)
  -- every terminal history ending late enough is better than `w`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k, N ≤ k → Uw < δ ^ k * c i := by
    rcases le_or_gt 0 (c i) with hc | hc
    · exact ⟨0, fun k _ => lt_of_lt_of_le hU (mul_nonneg (pow_nonneg hδ0.le k) hc)⟩
    · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos_of_neg_of_neg hU hc) hδ1
      refine ⟨N, fun k hk => ?_⟩
      have hk' : δ ^ k ≤ δ ^ N := pow_le_pow_of_le_one hδ0.le hδ1.le hk
      have := (lt_div_iff_of_neg hc).mp (lt_of_le_of_lt hk' hN)
      linarith
  refine ⟨2 * N + 2, fun z' hz' => ?_⟩
  have key : Uw < oVal δ (v i) (c i) (optOutcome z'.1) := by
    obtain ⟨z' | z', ht⟩ := z'
    · rcases optForm_isFiniteTerminal_cases S ht with ⟨ys, y, rfl⟩ | ⟨ys, y, -, rfl⟩
      · rw [optOutcome_accept, oVal_agree]
        exact lt_of_lt_of_le hU (mul_nonneg (pow_nonneg hδ0.le _) (hv i y))
      · rw [optOutcome_out, oVal_out]
        refine hN _ ?_
        have := (hz' : seqPrefix x (2 * N + 2) <+: _).length_le
        simp only [length_seqPrefix, List.length_append, length_orounds, List.length_cons,
          List.length_nil] at this
        omega
    · rw [optOutcome_inr, oVal_none]
      exact hU
  exact ⟨key.le, fun h => absurd h (not_le.mpr key)⟩

/-! ### One-shot optimality and a sufficient condition for subgame perfection -/

/-- The member of `(X × T) ∪ {D} ∪ ({Out} × T)` reached after the proposal `y` following the
rejected proposals `xs` when the responder answers `r` (`some true` accept, `some false` reject,
`none` opt out), the cell from the next period being `V (xs ++ [y])`. -/
def optAfter (V : List X → Option (Option X × ℕ)) (r : Option Bool) (xs : List X) (y : X) :
    Option (Option X × ℕ) :=
  match r with
  | some true => some (some y, xs.length)
  | some false => V (xs ++ [y])
  | none => some (none, xs.length)

/-- A sufficient condition for subgame perfection in the game with an outside option (whose
preferences are continuous at infinity): the responder's answer to `y` after `xs` is `ρ xs y`,
the cell from every history of type I is `V`, and no one-shot deviation pays. -/
theorem opt_isSubgamePerfect_of_cells [Nonempty X] {S : Set ℕ}
    {pref : Fin 2 → Option (Option X × ℕ) → Option (Option X × ℕ) → Prop}
    {hpref : ∀ i, IsPreference (pref i)}
    (hc : IsContinuousAtInfinity (optOutGame S pref hpref)) (s : Profile (optForm X S).Strategy)
    (ρ : List X → X → Option Bool) (V : List X → Option (Option X × ℕ))
    (hρ : ∀ xs y, (optForm X S).act s (orounds xs ++ [Sum.inl y])
      (isNonterminal_orounds_propose S xs y) = Sum.inr (ρ xs y))
    (hV : ∀ xs, ocell s (orounds xs) (orounds_mem S xs) = V xs)
    (hP : ∀ xs y, pref (proposerAt xs.length) (V xs) (optAfter V (ρ xs y) xs y))
    (hA : ∀ xs y, pref (responderAt xs.length) (optAfter V (ρ xs y) xs y)
      (some (some y, xs.length)))
    (hR : ∀ xs y, pref (responderAt xs.length) (optAfter V (ρ xs y) xs y) (V (xs ++ [y])))
    (hO : ∀ xs y, xs.length ∈ S → pref (responderAt xs.length) (optAfter V (ρ xs y) xs y)
      (some (none, xs.length))) :
    (optOutGame S pref hpref).IsSubgamePerfect s := by
  have hcell : ∀ xs y, ocell s (orounds xs ++ [Sum.inl y]) (orounds_propose_mem S xs y) =
      optAfter V (ρ xs y) xs y := by
    intro xs y
    rcases ocell_propose_cases s xs y with ⟨ha, h⟩ | ⟨ha, h⟩ | ⟨ha, -, h⟩ <;>
      rw [hρ, Sum.inr.injEq] at ha <;> rw [h, ha]
    · rfl
    · exact hV _
    · rfl
  refine (isSubgamePerfect_iff_noProfitableOneDeviation_of_isContinuousAtInfinity _ hc s).mpr ?_
  intro h hh a ha
  rcases optForm_isNonterminal_cases S hh with ⟨xs, rfl⟩ | ⟨xs, y, rfl⟩
  · obtain ⟨y, rfl⟩ := optForm_actionSet_rounds S xs ha
    change pref ((optForm X S).player (orounds xs)) (ocell s (orounds xs) (orounds_mem S xs))
      (ocell s (orounds xs ++ [Sum.inl y]) ha)
    rw [optForm_player_rounds, hV, hcell]
    exact hP xs y
  · change pref ((optForm X S).player (orounds xs ++ [Sum.inl y]))
      (ocell s (orounds xs ++ [Sum.inl y]) (orounds_propose_mem S xs y))
      (ocell s (orounds xs ++ [Sum.inl y] ++ [a]) ha)
    rw [optForm_player_propose, hcell]
    rcases optForm_actionSet_propose S xs y ha with ⟨b, rfl⟩ | ⟨rfl, hS⟩
    · rw [ocell_congr _ (by simp) ha (orounds_respond_mem S xs y b)]
      cases b
      · rw [ocell_reject, hV]
        exact hR xs y
      · rw [ocell_accept]
        exact hA xs y
    · rw [ocell_congr _ (by simp) ha (orounds_out_mem hS y), ocell_out s hS y]
      exact hO xs y hS

/-- In a subgame perfect equilibrium the proposer cannot gain by proposing `y`. -/
theorem opt_spe_propose {S : Set ℕ}
    {pref : Fin 2 → Option (Option X × ℕ) → Option (Option X × ℕ) → Prop}
    {hpref : ∀ i, IsPreference (pref i)} {s : Profile (optForm X S).Strategy}
    (hs : (optOutGame S pref hpref).IsSubgamePerfect s) (xs : List X) (y : X) :
    pref (proposerAt xs.length) (ocell s (orounds xs) (orounds_mem S xs))
      (ocell s (orounds xs ++ [Sum.inl y]) (orounds_propose_mem S xs y)) := by
  have h := hs.noProfitableOneDeviation (orounds xs) (isNonterminal_orounds S xs y) (Sum.inl y)
    (orounds_propose_mem S xs y)
  have hp : (optOutGame S pref hpref).form.player (orounds xs) = proposerAt xs.length :=
    optForm_player_rounds S xs
  rw [hp] at h
  exact h

/-- In a subgame perfect equilibrium the responder cannot gain by accepting, rejecting, or (if
allowed) opting out instead. -/
theorem opt_spe_respond {S : Set ℕ}
    {pref : Fin 2 → Option (Option X × ℕ) → Option (Option X × ℕ) → Prop}
    {hpref : ∀ i, IsPreference (pref i)} {s : Profile (optForm X S).Strategy}
    (hs : (optOutGame S pref hpref).IsSubgamePerfect s) (xs : List X) (y : X) :
    pref (responderAt xs.length) (ocell s (orounds xs ++ [Sum.inl y])
        (orounds_propose_mem S xs y)) (some (some y, xs.length)) ∧
      pref (responderAt xs.length) (ocell s (orounds xs ++ [Sum.inl y])
        (orounds_propose_mem S xs y)) (ocell s (orounds (xs ++ [y])) (orounds_mem S _)) ∧
      (xs.length ∈ S → pref (responderAt xs.length) (ocell s (orounds xs ++ [Sum.inl y])
        (orounds_propose_mem S xs y)) (some (none, xs.length))) := by
  have hp : (optOutGame S pref hpref).form.player (orounds xs ++ [Sum.inl y]) =
      responderAt xs.length := optForm_player_propose S xs y
  have one : ∀ (a : X ⊕ Option Bool) (ha : orounds xs ++ [Sum.inl y] ++ [a] ∈ (optForm X S).H),
      pref (responderAt xs.length) (ocell s (orounds xs ++ [Sum.inl y])
        (orounds_propose_mem S xs y)) (ocell s (orounds xs ++ [Sum.inl y] ++ [a]) ha) := by
    intro a ha
    have h := hs.noProfitableOneDeviation (orounds xs ++ [Sum.inl y])
      (isNonterminal_orounds_propose S xs y) a ha
    rw [hp] at h
    exact h
  have mem : ∀ b : Bool, orounds xs ++ [Sum.inl y] ++ [Sum.inr (some b)] ∈ (optForm X S).H :=
    fun b => by simpa using orounds_respond_mem S xs y b
  refine ⟨?_, ?_, fun hS => ?_⟩
  · have := one _ (mem true)
    rwa [ocell_congr _ (by simp) (mem true) (orounds_respond_mem S xs y true), ocell_accept] at this
  · have := one _ (mem false)
    rwa [ocell_congr _ (by simp) (mem false) (orounds_respond_mem S xs y false),
      ocell_reject] at this
  · have hm : orounds xs ++ [Sum.inl y] ++ [Sum.inr none] ∈ (optForm X S).H := by
      simpa using orounds_out_mem hS y
    have := one _ hm
    rwa [ocell_congr _ (by simp) hm (orounds_out_mem hS y), ocell_out s hS y] at this

/-! ### Exercise 129.1: split-the-pie with an outside option for player 2 -/

/-- The periods in which player 2 responds (player 1 proposes): the even ones. -/
def evenPeriods : Set ℕ := {t | Even t}

/-- The outside option values of Exercise 129.1: `u₁(Out, t) = 0`, `u₂(Out, t) = δᵗ b`. -/
def ooOut (b : ℝ) (i : Fin 2) : ℝ := if i = 0 then 0 else b

/-- **Exercise 129.1** (O&R, p. 129): the split-the-pie game in which player 2 may opt out when
responding to an offer, each player `i`'s preferences over `(X × T) ∪ {D} ∪ ({Out} × T)` being
represented by `uᵢ(x, t) = δᵗ xᵢ`, `uᵢ(D) = 0`, `u₁(Out, t) = 0`, `u₂(Out, t) = δᵗ b`. -/
def ooGame (δ b : ℝ) : ExtensiveGame (Fin 2) (Pie ⊕ Option Bool) :=
  optPayGame evenPeriods δ (fun i (x : Pie) => x.1 i) (ooOut b)

/-- Player 2's share in player 1's equilibrium proposal: `a = max(δ/(1 + δ), b)`. -/
noncomputable def ooA (δ b : ℝ) : ℝ := max (δ / (1 + δ)) b

/-- Player 1's equilibrium proposal `x̂ = (1 − a, a)`: `x* = (1/(1 + δ), δ/(1 + δ))` if
`b ≤ δ/(1 + δ)`, and `(1 − b, b)` if `b ≥ δ/(1 + δ)`. -/
noncomputable def ooXhat (δ b : ℝ) : Pie := pieOf 0 (1 - ooA δ b)

/-- Player 2's equilibrium proposal `ŷ = (δ(1 − a), 1 − δ(1 − a))`. -/
noncomputable def ooYhat (δ b : ℝ) : Pie := pieOf 0 (δ * (1 - ooA δ b))

theorem ooA_facts {δ b : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hb : b < 1) :
    0 < ooA δ b ∧ ooA δ b < 1 ∧ b ≤ ooA δ b ∧ δ / (1 + δ) ≤ ooA δ b ∧
      δ * (1 - δ * (1 - ooA δ b)) ≤ ooA δ b ∧
      (b ≤ δ * (1 - δ * (1 - ooA δ b)) → δ * (1 - δ * (1 - ooA δ b)) = ooA δ b) ∧
      (δ * (1 - δ * (1 - ooA δ b)) < b → ooA δ b = b) := by
  have h1d : (0 : ℝ) < 1 + δ := by linarith
  have hq : δ / (1 + δ) < 1 := by rw [div_lt_one h1d]; linarith
  have hq0 : 0 < δ / (1 + δ) := div_pos hδ0 h1d
  have hfix : δ * (1 - δ * (1 - δ / (1 + δ))) = δ / (1 + δ) := by
    field_simp
    ring
  unfold ooA
  rcases le_total b (δ / (1 + δ)) with hbq | hbq
  · rw [max_eq_left hbq, hfix]
    exact ⟨hq0, hq, hbq, le_rfl, le_rfl, fun _ => rfl, fun h => absurd hbq (not_le.mpr h)⟩
  · rw [max_eq_right hbq]
    have hlt : δ * (1 - δ * (1 - b)) ≤ b := by
      have : δ ≤ b * (1 + δ) := by rwa [div_le_iff₀ h1d] at hbq
      nlinarith
    exact ⟨lt_of_lt_of_le hq0 hbq, hb, le_rfl, hbq, hlt, fun h => le_antisymm hlt h,
      fun _ => rfl⟩

@[simp] theorem ooOut_zero (b : ℝ) : ooOut b 0 = 0 := rfl

@[simp] theorem ooOut_one (b : ℝ) : ooOut b 1 = b := rfl

theorem ooXhat_apply {δ b : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hb : b < 1) :
    (ooXhat δ b).1 0 = 1 - ooA δ b ∧ (ooXhat δ b).1 1 = ooA δ b := by
  obtain ⟨ha0, ha1, -⟩ := ooA_facts hδ0 hδ1 hb
  obtain ⟨e0, e1⟩ := pieOf_zero_apply (a := 1 - ooA δ b) (by linarith) (by linarith)
  unfold ooXhat
  exact ⟨e0, by rw [e1]; ring⟩

theorem ooYhat_apply {δ b : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hb : b < 1) :
    (ooYhat δ b).1 0 = δ * (1 - ooA δ b) ∧ (ooYhat δ b).1 1 = 1 - δ * (1 - ooA δ b) := by
  obtain ⟨ha0, ha1, -⟩ := ooA_facts hδ0 hδ1 hb
  exact pieOf_zero_apply (by nlinarith) (by nlinarith)

/-- The equilibrium proposal of period `n`. -/
noncomputable def ooProp (δ b : ℝ) (n : ℕ) : Pie := if Even n then ooXhat δ b else ooYhat δ b

/-- The equilibrium response after the rejected proposals `xs` to the proposal `y`: in even
periods player 2 accepts iff `y₂ ≥ a`, and otherwise opts out iff `b` exceeds the value
`δ(1 − δ(1 − a))` of rejecting; in odd periods player 1 accepts iff `y₁ ≥ δ(1 − a)`. -/
noncomputable def ooResp (δ b : ℝ) (xs : List Pie) (y : Pie) : Option Bool :=
  if Even xs.length then
    (if ooA δ b ≤ y.1 1 then some true
      else if δ * (1 - δ * (1 - ooA δ b)) < b then none else some false)
  else (if δ * (1 - ooA δ b) ≤ y.1 0 then some true else some false)

/-- The proposals in a history of the game with an outside option. -/
def oproposals (h : List (X ⊕ Option Bool)) : List X := h.filterMap Sum.getLeft?

theorem oproposals_rounds (xs : List X) : oproposals (orounds xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold oproposals at ih ⊢
    simp only [orounds_cons, List.filterMap_cons, Sum.getLeft?_inl, Sum.getLeft?_inr, ih]

theorem oproposals_rounds_propose (xs : List X) (y : X) :
    oproposals (orounds xs ++ [Sum.inl y]) = xs ++ [y] := by
  rw [oproposals, List.filterMap_append, ← oproposals, oproposals_rounds]
  rfl

/-- The equilibrium choice after a history. -/
noncomputable def ooChoice (δ b : ℝ) (h : List (Pie ⊕ Option Bool)) : Pie ⊕ Option Bool :=
  if Even h.length then Sum.inl (ooProp δ b (h.length / 2))
  else Sum.inr (ooResp δ b (oproposals h).dropLast ((oproposals h).getLastD (pieOf 0 0)))

theorem ooChoice_rounds (δ b : ℝ) (xs : List Pie) :
    ooChoice δ b (orounds xs) = Sum.inl (ooProp δ b xs.length) := by
  simp [ooChoice]

theorem ooChoice_propose (δ b : ℝ) (xs : List Pie) (y : Pie) :
    ooChoice δ b (orounds xs ++ [Sum.inl y]) = Sum.inr (ooResp δ b xs y) := by
  have h2 : (2 * xs.length + 1) / 2 = xs.length := by omega
  simp [ooChoice, oproposals_rounds_propose]

theorem ooChoice_mem (δ b : ℝ) {h : List (Pie ⊕ Option Bool)}
    (hh : (optForm Pie evenPeriods).IsNonterminal h) :
    h ++ [ooChoice δ b h] ∈ (optForm Pie evenPeriods).H := by
  have : Nonempty Pie := ⟨pieOf 0 0⟩
  rcases optForm_isNonterminal_cases evenPeriods hh with ⟨xs, rfl⟩ | ⟨xs, y, rfl⟩
  · rw [ooChoice_rounds]
    exact orounds_propose_mem _ xs _
  · rw [ooChoice_propose, List.append_assoc]
    unfold ooResp
    split_ifs with he h1 h2 h3
    · exact orounds_respond_mem _ xs y true
    · exact orounds_out_mem he y
    · exact orounds_respond_mem _ xs y false
    · exact orounds_respond_mem _ xs y true
    · exact orounds_respond_mem _ xs y false

/-- The stationary profile of Exercise 129.1. -/
noncomputable def ooProfile (δ b : ℝ) : Profile (optForm Pie evenPeriods).Strategy :=
  (optForm Pie evenPeriods).ofChoiceProfile (ooChoice δ b) fun _ hh => ooChoice_mem δ b hh

theorem ooProfile_act_rounds (δ b : ℝ) (xs : List Pie) (hn) :
    (optForm Pie evenPeriods).act (ooProfile δ b) (orounds xs) hn =
      Sum.inl (ooProp δ b xs.length) :=
  ooChoice_rounds δ b xs

theorem ooProfile_act_propose (δ b : ℝ) (xs : List Pie) (y : Pie) (hn) :
    (optForm Pie evenPeriods).act (ooProfile δ b) (orounds xs ++ [Sum.inl y]) hn =
      Sum.inr (ooResp δ b xs y) :=
  ooChoice_propose δ b xs y

theorem ooProfile_cell {δ b : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hb : b < 1) (xs : List Pie) :
    ocell (ooProfile δ b) (orounds xs) (orounds_mem _ xs) =
      some (some (ooProp δ b xs.length), xs.length) := by
  obtain ⟨x, hx, hc⟩ := ocell_rounds_eq (ooProfile δ b) xs (pieOf 0 0)
  rw [ooProfile_act_rounds, Sum.inl.injEq] at hx
  subst hx
  rw [hc]
  have hacc : ooResp δ b xs (ooProp δ b xs.length) = some true := by
    unfold ooResp ooProp
    by_cases he : Even xs.length
    · simp [he, (ooXhat_apply hδ0 hδ1 hb).2]
    · simp [he, (ooYhat_apply hδ0 hδ1 hb).1]
  rcases ocell_propose_cases (ooProfile δ b) xs (ooProp δ b xs.length) with
    ⟨-, h⟩ | ⟨ha, -⟩ | ⟨ha, -⟩
  · exact h
  · rw [ooProfile_act_propose, hacc] at ha
    simp at ha
  · rw [ooProfile_act_propose, hacc] at ha
    simp at ha

/-- **Exercise 129.1** (O&R, p. 129), existence: the stationary profile in which player 1 always
proposes `x̂ = (1 − a, a)` and player 2 always proposes `ŷ = (δ(1 − a), 1 − δ(1 − a))`,
`a = max(δ/(1 + δ), b)`, each accepting exactly the proposals at least as good as the other's
equilibrium proposal (player 2 opting out of worse ones iff `b > δ(1 − δ(1 − a))`), is a
subgame perfect equilibrium; its outcome is `(x̂, 0)`. -/
theorem ooProfile_isSubgamePerfect {δ b : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hb : b < 1) :
    (ooGame δ b).IsSubgamePerfect (ooProfile δ b) ∧
      optOutcome ((optForm Pie evenPeriods).outcome (ooProfile δ b)).1 =
        some (some (ooXhat δ b), 0) := by
  have : Nonempty Pie := ⟨pieOf 0 0⟩
  obtain ⟨ha0, ha1, hba, hqa, hr2, hr2b, hout⟩ := ooA_facts hδ0 hδ1 hb
  obtain ⟨hx0, hx1⟩ := ooXhat_apply hδ0 hδ1 hb
  obtain ⟨hy0, hy1⟩ := ooYhat_apply hδ0 hδ1 hb
  refine ⟨?_, by
    have := ooProfile_cell hδ0 hδ1 hb []
    rw [show ooProp δ b ([] : List Pie).length = ooXhat δ b by simp [ooProp]] at this
    exact this⟩
  refine opt_isSubgamePerfect_of_cells
    (optPayGame_isContinuousAtInfinity evenPeriods hδ0 hδ1 (fun i x => x.nonneg i) _)
    (ooProfile δ b) (ooResp δ b) (fun xs => some (some (ooProp δ b xs.length), xs.length))
    (fun xs y => ooProfile_act_propose δ b xs y _) (ooProfile_cell hδ0 hδ1 hb)
    (fun xs y => ?_) (fun xs y => ?_) (fun xs y => ?_) (fun xs y hS => ?_)
  all_goals
    have P := pow_pos hδ0 xs.length
    have hy := y.add_eq_one
    have hyn0 := y.nonneg 0
    have hyn1 := y.nonneg 1
    have k1 : δ * (δ * (1 - ooA δ b)) ≤ 1 - ooA δ b := by
      have := mul_le_mul_of_nonneg_right (show δ * δ ≤ 1 by nlinarith)
        (show 0 ≤ 1 - ooA δ b by linarith)
      nlinarith
    have k2 : δ * ooA δ b ≤ 1 - δ * (1 - ooA δ b) := by nlinarith
  · -- the proposer
    by_cases he : Even xs.length
    · obtain ⟨hp, -, -, -⟩ := even_facts y y he
      have he1 : ¬Even (xs.length + 1) := by simpa [Nat.even_add_one] using he
      rw [hp]
      change oVal _ _ _ _ ≤ oVal _ _ _ _
      unfold ooResp
      simp only [he, ↓reduceIte, ooProp, oVal_agree]
      split_ifs with h1 h2
      · simp only [optAfter, oVal_agree, hx0]
        nlinarith
      · simp only [optAfter, oVal_out, hx0, ooOut_zero]
        nlinarith
      · simp only [optAfter, List.length_append, List.length_singleton, he1, ↓reduceIte,
          oVal_agree, hx0, hy0, pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left k1 P.le]
    · obtain ⟨hp, -, -, -⟩ := odd_facts y y he
      have he1 : Even (xs.length + 1) := by simpa [Nat.even_add_one] using he
      rw [hp]
      change oVal _ _ _ _ ≤ oVal _ _ _ _
      unfold ooResp
      simp only [he, ↓reduceIte, ooProp, oVal_agree]
      split_ifs with h1
      · simp only [optAfter, oVal_agree, hy1]
        nlinarith
      · simp only [optAfter, List.length_append, List.length_singleton, he1, ↓reduceIte,
          oVal_agree, hx1, hy1, pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left k2 P.le]
  · -- the responder versus accepting
    by_cases he : Even xs.length
    · obtain ⟨-, hr, -, -⟩ := even_facts y y he
      have he1 : ¬Even (xs.length + 1) := by simpa [Nat.even_add_one] using he
      rw [hr]
      change oVal _ _ _ _ ≤ oVal _ _ _ _
      unfold ooResp
      simp only [he, ↓reduceIte, oVal_agree]
      split_ifs with h1 h2
      · simp only [optAfter, oVal_agree]
        exact le_rfl
      · simp only [optAfter, oVal_out, ooOut_one]
        have hab := hout h2
        nlinarith
      · simp only [optAfter, List.length_append, List.length_singleton, oVal_agree, pow_succ,
          ooProp, he1, ↓reduceIte, hy1]
        have := hr2b (not_lt.mp h2)
        nlinarith
    · obtain ⟨-, hr, -, -⟩ := odd_facts y y he
      have he1 : Even (xs.length + 1) := by simpa [Nat.even_add_one] using he
      rw [hr]
      change oVal _ _ _ _ ≤ oVal _ _ _ _
      unfold ooResp
      simp only [he, ↓reduceIte, oVal_agree]
      split_ifs with h1
      · simp only [optAfter, oVal_agree]
        exact le_rfl
      · simp only [optAfter, List.length_append, List.length_singleton, oVal_agree, pow_succ,
          ooProp, he1, ↓reduceIte, hx0]
        nlinarith
  · -- the responder versus rejecting
    by_cases he : Even xs.length
    · obtain ⟨-, hr, -, -⟩ := even_facts y y he
      have he1 : ¬Even (xs.length + 1) := by simpa [Nat.even_add_one] using he
      rw [hr]
      change oVal _ _ _ _ ≤ oVal _ _ _ _
      unfold ooResp
      simp only [he, ↓reduceIte, oVal_agree, List.length_append, List.length_singleton,
        ooProp, he1, hy1, pow_succ]
      split_ifs with h1 h2
      · simp only [optAfter, oVal_agree]
        nlinarith
      · simp only [optAfter, oVal_out, ooOut_one]
        nlinarith
      · simp only [optAfter, List.length_append, List.length_singleton, oVal_agree, he1,
          ↓reduceIte, hy1, pow_succ]
        exact le_rfl
    · obtain ⟨-, hr, -, -⟩ := odd_facts y y he
      have he1 : Even (xs.length + 1) := by simpa [Nat.even_add_one] using he
      rw [hr]
      change oVal _ _ _ _ ≤ oVal _ _ _ _
      unfold ooResp
      simp only [he, ↓reduceIte, oVal_agree, List.length_append, List.length_singleton,
        ooProp, he1, hx0, pow_succ]
      split_ifs with h1
      · simp only [optAfter, oVal_agree]
        nlinarith
      · simp only [optAfter, List.length_append, List.length_singleton, oVal_agree, he1,
          ↓reduceIte, hx0, pow_succ]
        exact le_rfl
  · -- the responder versus opting out (even periods only)
    have he : Even xs.length := hS
    have he1 : ¬Even (xs.length + 1) := by simpa [Nat.even_add_one] using he
    obtain ⟨-, hr, -, -⟩ := even_facts y y he
    rw [hr]
    change oVal _ _ _ _ ≤ oVal _ _ _ _
    unfold ooResp
    simp only [he, ↓reduceIte, oVal_out, ooOut_one]
    split_ifs with h1 h2
    · simp only [optAfter, oVal_agree]
      nlinarith
    · simp only [optAfter, oVal_out]
      exact le_rfl
    · simp only [optAfter, List.length_append, List.length_singleton, oVal_agree, ooProp, he1,
        ↓reduceIte, hy1, pow_succ]
      have := hr2b (not_lt.mp h2)
      nlinarith


/-! ### Exercise 129.1: every subgame perfect equilibrium (a Shaked-Sutton argument) -/

/-- At a history of type I in which the proposal `z` is made and accepted at once, the proposer
proposes `z` and the responder accepts it. -/
theorem act_of_ocell_eq [Nonempty X] {S : Set ℕ} {s : Profile (optForm X S).Strategy}
    {xs : List X} {z : X} (h : ocell s (orounds xs) (orounds_mem S xs) = some (some z, xs.length)) :
    (optForm X S).act s (orounds xs) (isNonterminal_orounds S xs z) = Sum.inl z ∧
      (optForm X S).act s (orounds xs ++ [Sum.inl z]) (isNonterminal_orounds_propose S xs z) =
        Sum.inr (some true) := by
  obtain ⟨x, hx, hc⟩ := ocell_rounds_eq s xs z
  rw [hc] at h
  rcases ocell_propose_cases s xs x with ⟨ha, h'⟩ | ⟨-, h'⟩ | ⟨-, -, h'⟩
  · rw [h'] at h
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at h
    subst h
    exact ⟨hx, ha⟩
  · rw [h'] at h
    have := le_of_ocell_rounds s (xs ++ [x]) h
    simp at this
  · rw [h'] at h
    simp at h

/-- Player `i`'s payoff in Exercise 129.1 from the history `orounds xs` under `s`, discounted
to the period `|xs|` of that history. -/
noncomputable def ooNorm (δ b : ℝ) (s : Profile (optForm Pie evenPeriods).Strategy) (i : Fin 2)
    (xs : List Pie) : ℝ :=
  oVal δ (fun x : Pie => x.1 i) (ooOut b i) (ocell s (orounds xs) (orounds_mem _ xs)) /
    δ ^ xs.length

theorem ooNorm_mul {δ : ℝ} (hδ0 : 0 < δ) (b : ℝ) (s : Profile (optForm Pie evenPeriods).Strategy)
    (i : Fin 2) (xs : List Pie) :
    oVal δ (fun x : Pie => x.1 i) (ooOut b i) (ocell s (orounds xs) (orounds_mem _ xs)) =
      δ ^ xs.length * ooNorm δ b s i xs := by
  have := (pow_pos hδ0 xs.length).ne'
  unfold ooNorm
  field_simp

/-- The discounted payoffs of Exercise 129.1 from any history of type I: player 1's lies in
`[0, 1]`, player 2's is at most `1`, they sum to at most `1`, and they sum to `1` only if the
outcome is an immediate agreement. -/
theorem ooNorm_facts {δ b : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hb : b < 1)
    (s : Profile (optForm Pie evenPeriods).Strategy) (xs : List Pie) :
    0 ≤ ooNorm δ b s 0 xs ∧ ooNorm δ b s 0 xs ≤ 1 ∧ ooNorm δ b s 1 xs ≤ 1 ∧
      ooNorm δ b s 0 xs + ooNorm δ b s 1 xs ≤ 1 ∧
      (1 ≤ ooNorm δ b s 0 xs + ooNorm δ b s 1 xs →
        ∃ x : Pie, ocell s (orounds xs) (orounds_mem _ xs) = some (some x, xs.length) ∧
          x.1 0 = ooNorm δ b s 0 xs) := by
  have : Nonempty Pie := ⟨pieOf 0 0⟩
  have hP := (pow_pos hδ0 xs.length).ne'
  have hle : ∀ o k, ocell s (orounds xs) (orounds_mem _ xs) = some (o, k) → xs.length ≤ k :=
    fun _ _ h => le_of_ocell_rounds s xs h
  unfold ooNorm
  generalize ocell s (orounds xs) (orounds_mem _ xs) = c at hle ⊢
  rcases c with _ | ⟨_ | x, k⟩
  · simp
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (hle _ _ rfl)
    have hj : δ ^ j ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
    have hj0 : 0 < δ ^ j := pow_pos hδ0 j
    have e : δ ^ (xs.length + j) * b / δ ^ xs.length = δ ^ j * b := by
      rw [pow_add]
      field_simp
    have hlt : δ ^ j * b < 1 := by
      rcases le_total 0 b with h0 | h0
      · nlinarith [mul_le_mul_of_nonneg_right hj h0]
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hj0.le h0]
    simp only [oVal_out, ooOut_zero, ooOut_one, mul_zero, zero_div, e, zero_add]
    exact ⟨le_rfl, zero_le_one, hlt.le, hlt.le, fun h => absurd h (not_le.mpr hlt)⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (hle _ _ rfl)
    have hj : δ ^ j ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
    have hj0 : 0 < δ ^ j := pow_pos hδ0 j
    have e : ∀ v : ℝ, δ ^ (xs.length + j) * v / δ ^ xs.length = δ ^ j * v := by
      intro v
      rw [pow_add]
      field_simp
    simp only [oVal_agree, e]
    have h0 := x.nonneg 0
    have h1 := x.nonneg 1
    have hs := x.add_eq_one
    have hx0 := x.le_one 0
    have hx1 := x.le_one 1
    refine ⟨mul_nonneg hj0.le h0, by nlinarith, by nlinarith, by nlinarith, fun h => ?_⟩
    have hj1 : j = 0 := by
      by_contra hj1
      have := pow_lt_one₀ hδ0.le hδ1 hj1
      nlinarith
    subst hj1
    exact ⟨x, by simp, by simp⟩

/-- In a subgame perfect equilibrium of Exercise 129.1 the proposer `i` cannot gain by
proposing `y`. -/
theorem oo_spe_propose {δ b : ℝ} {s : Profile (optForm Pie evenPeriods).Strategy}
    (hs : (ooGame δ b).IsSubgamePerfect s) (xs : List Pie) (y : Pie) {i : Fin 2}
    (hi : proposerAt xs.length = i) :
    oVal δ (fun x : Pie => x.1 i) (ooOut b i)
        (ocell s (orounds xs ++ [Sum.inl y]) (orounds_propose_mem _ xs y)) ≤
      oVal δ (fun x : Pie => x.1 i) (ooOut b i) (ocell s (orounds xs) (orounds_mem _ xs)) := by
  subst hi
  unfold ooGame optPayGame at hs
  exact opt_spe_propose hs xs y

/-- In a subgame perfect equilibrium of Exercise 129.1 the responder `i` cannot gain by
accepting, rejecting, or (in even periods) opting out instead. -/
theorem oo_spe_respond {δ b : ℝ} {s : Profile (optForm Pie evenPeriods).Strategy}
    (hs : (ooGame δ b).IsSubgamePerfect s) (xs : List Pie) (y : Pie) {i : Fin 2}
    (hi : responderAt xs.length = i) :
    oVal δ (fun x : Pie => x.1 i) (ooOut b i) (some (some y, xs.length)) ≤
        oVal δ (fun x : Pie => x.1 i) (ooOut b i)
          (ocell s (orounds xs ++ [Sum.inl y]) (orounds_propose_mem _ xs y)) ∧
      oVal δ (fun x : Pie => x.1 i) (ooOut b i)
          (ocell s (orounds (xs ++ [y])) (orounds_mem _ _)) ≤
        oVal δ (fun x : Pie => x.1 i) (ooOut b i)
          (ocell s (orounds xs ++ [Sum.inl y]) (orounds_propose_mem _ xs y)) ∧
      (Even xs.length → oVal δ (fun x : Pie => x.1 i) (ooOut b i) (some (none, xs.length)) ≤
        oVal δ (fun x : Pie => x.1 i) (ooOut b i)
          (ocell s (orounds xs ++ [Sum.inl y]) (orounds_propose_mem _ xs y))) := by
  subst hi
  unfold ooGame optPayGame at hs
  have h := opt_spe_respond hs xs y
  exact ⟨h.1, h.2.1, fun he => h.2.2 he⟩

/-- The step behind (123.2) when player 2 proposes: if player 1's discounted payoff from every
history in which he proposes is at most `M`, player 2 can offer him `c > δ M`, which he must
accept, so player 2 gets at least `1 − c`. -/
theorem oo_odd_lower {δ b : ℝ} (hδ0 : 0 < δ) {s : Profile (optForm Pie evenPeriods).Strategy}
    (hs : (ooGame δ b).IsSubgamePerfect s) {M : ℝ}
    (hM : ∀ ys : List Pie, Even ys.length → ooNorm δ b s 0 ys ≤ M) (xs : List Pie)
    (hxs : ¬Even xs.length) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hcM : δ * M < c) :
    1 - c ≤ ooNorm δ b s 1 xs := by
  obtain ⟨hp, hr, -, -⟩ := odd_facts (pieOf 0 0) (pieOf 0 0) hxs
  obtain ⟨hy0, hy1⟩ := pieOf_zero_apply hc0 hc1
  have hP := pow_pos hδ0 xs.length
  have hprop := oo_spe_propose hs xs (pieOf 0 c) hp
  have hresp := (oo_spe_respond hs xs (pieOf 0 c) hr).1
  rw [ooNorm_mul hδ0 b s 1 xs] at hprop
  rcases ocell_propose_cases s xs (pieOf 0 c) with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, hS, -⟩
  · rw [h] at hprop
    simp only [oVal_agree, hy1] at hprop
    exact le_of_mul_le_mul_left hprop hP
  · rw [h, ooNorm_mul hδ0 b s 0 (xs ++ [pieOf 0 c])] at hresp
    have hb := hM (xs ++ [pieOf 0 c]) (by simpa [Nat.even_add_one] using hxs)
    simp only [oVal_agree, hy0, List.length_append, List.length_singleton, pow_succ] at hresp
    nlinarith [mul_le_mul_of_nonneg_left hb (mul_pos hP hδ0).le]
  · exact absurd hS hxs

/-- The step behind (123.2) when player 1 proposes: if player 2's discounted payoff from every
history in which he proposes is at most `M`, player 1 can offer him `c > max(b, δ M)`, which he
must accept, so player 1 gets at least `1 − c`. -/
theorem oo_even_lower {δ b : ℝ} (hδ0 : 0 < δ) {s : Profile (optForm Pie evenPeriods).Strategy}
    (hs : (ooGame δ b).IsSubgamePerfect s) {M : ℝ}
    (hM : ∀ ys : List Pie, ¬Even ys.length → ooNorm δ b s 1 ys ≤ M) (xs : List Pie)
    (hxs : Even xs.length) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hcM : δ * M < c) (hcb : b < c) :
    1 - c ≤ ooNorm δ b s 0 xs := by
  obtain ⟨hp, hr, -, -⟩ := even_facts (pieOf 0 0) (pieOf 0 0) hxs
  obtain ⟨hy0, hy1⟩ := pieOf_zero_apply (a := 1 - c) (by linarith) (by linarith)
  have hP := pow_pos hδ0 xs.length
  have hprop := oo_spe_propose hs xs (pieOf 0 (1 - c)) hp
  have hresp := (oo_spe_respond hs xs (pieOf 0 (1 - c)) hr).1
  rw [ooNorm_mul hδ0 b s 0 xs] at hprop
  rcases ocell_propose_cases s xs (pieOf 0 (1 - c)) with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
  · rw [h] at hprop
    simp only [oVal_agree, hy0] at hprop
    exact le_of_mul_le_mul_left hprop hP
  · rw [h, ooNorm_mul hδ0 b s 1 (xs ++ [pieOf 0 (1 - c)])] at hresp
    have hb := hM (xs ++ [pieOf 0 (1 - c)]) (by simpa [Nat.even_add_one] using hxs)
    simp only [oVal_agree, hy1, List.length_append, List.length_singleton, pow_succ,
      sub_sub_cancel] at hresp
    nlinarith [mul_le_mul_of_nonneg_left hb (mul_pos hP hδ0).le]
  · rw [h] at hresp
    simp only [oVal_agree, oVal_out, ooOut_one, hy1, sub_sub_cancel] at hresp
    nlinarith

/-- The step behind (124.1) when player 1 proposes: player 2 can opt out or reject, so his
discounted payoff is at least `b` and at least `δ m`, `m` a lower bound for his discounted payoff
when he proposes. -/
theorem oo_even_floor {δ b : ℝ} (hδ0 : 0 < δ) {s : Profile (optForm Pie evenPeriods).Strategy}
    (hs : (ooGame δ b).IsSubgamePerfect s) {m : ℝ}
    (hm : ∀ ys : List Pie, ¬Even ys.length → m ≤ ooNorm δ b s 1 ys) (xs : List Pie)
    (hxs : Even xs.length) : b ≤ ooNorm δ b s 1 xs ∧ δ * m ≤ ooNorm δ b s 1 xs := by
  have : Nonempty Pie := ⟨pieOf 0 0⟩
  obtain ⟨-, hr, -, -⟩ := even_facts (pieOf 0 0) (pieOf 0 0) hxs
  obtain ⟨x, -, hc⟩ := ocell_rounds_eq s xs (pieOf 0 0)
  have hP := pow_pos hδ0 xs.length
  obtain ⟨-, hR, hO⟩ := oo_spe_respond hs xs x hr
  have key := ooNorm_mul hδ0 b s 1 xs
  rw [hc] at key
  rw [key, ooNorm_mul hδ0 b s 1 (xs ++ [x])] at hR
  have hO' := hO hxs
  rw [key] at hO'
  simp only [oVal_out, ooOut_one, List.length_append, List.length_singleton, pow_succ] at hO' hR
  have hb := hm (xs ++ [x]) (by simpa [Nat.even_add_one] using hxs)
  refine ⟨le_of_mul_le_mul_left hO' hP, ?_⟩
  have := mul_le_mul_of_nonneg_left hb (mul_pos hP hδ0).le
  exact le_of_mul_le_mul_left (by nlinarith) hP

/-- The step behind (124.1) when player 2 proposes: player 1 can reject, so his discounted
payoff is at least `δ m`, `m` a lower bound for his discounted payoff when he proposes. -/
theorem oo_odd_floor {δ b : ℝ} (hδ0 : 0 < δ) {s : Profile (optForm Pie evenPeriods).Strategy}
    (hs : (ooGame δ b).IsSubgamePerfect s) {m : ℝ}
    (hm : ∀ ys : List Pie, Even ys.length → m ≤ ooNorm δ b s 0 ys) (xs : List Pie)
    (hxs : ¬Even xs.length) : δ * m ≤ ooNorm δ b s 0 xs := by
  have : Nonempty Pie := ⟨pieOf 0 0⟩
  obtain ⟨-, hr, -, -⟩ := odd_facts (pieOf 0 0) (pieOf 0 0) hxs
  obtain ⟨x, -, hc⟩ := ocell_rounds_eq s xs (pieOf 0 0)
  have hP := pow_pos hδ0 xs.length
  obtain ⟨-, hR, -⟩ := oo_spe_respond hs xs x hr
  have key := ooNorm_mul hδ0 b s 0 xs
  rw [hc] at key
  rw [key, ooNorm_mul hδ0 b s 0 (xs ++ [x])] at hR
  simp only [List.length_append, List.length_singleton, pow_succ] at hR
  have hb := hm (xs ++ [x]) (by simpa [Nat.even_add_one] using hxs)
  have := mul_le_mul_of_nonneg_left hb (mul_pos hP hδ0).le
  exact le_of_mul_le_mul_left (by nlinarith) hP

/-- **Exercise 129.1** (O&R, p. 129), the cells of every subgame perfect equilibrium: from every
history of type I in an even period (player 1 proposes) the outcome is the immediate agreement
`x̂`, and from every one in an odd period (player 2 proposes) the immediate agreement `ŷ`. The
proof is the Shaked-Sutton argument with the outside option as a floor for player 2's payoff
when he responds: with `Mᵢ`, `mᵢ` the supremum and infimum of `i`'s discounted payoffs as
proposer, `M₁ ≤ 1 − max(b, δ m₂)`, `m₂ ≥ 1 − δ M₁`, `M₂ ≤ 1 − δ m₁`, `m₁ ≥ 1 − max(b, δ M₂)`,
whence `M₁ = m₁ = 1 − a`. -/
theorem exercise_129_1_cells {δ b : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hb : b < 1)
    {s : Profile (optForm Pie evenPeriods).Strategy} (hs : (ooGame δ b).IsSubgamePerfect s)
    (xs : List Pie) :
    (Even xs.length →
      ocell s (orounds xs) (orounds_mem _ xs) = some (some (ooXhat δ b), xs.length)) ∧
    (¬Even xs.length →
      ocell s (orounds xs) (orounds_mem _ xs) = some (some (ooYhat δ b), xs.length)) := by
  obtain ⟨ha0, ha1, hba, hqa, -, hr2b, hout⟩ := ooA_facts hδ0 hδ1 hb
  obtain ⟨hx0, -⟩ := ooXhat_apply hδ0 hδ1 hb
  obtain ⟨hy0, -⟩ := ooYhat_apply hδ0 hδ1 hb
  have F := fun ys => ooNorm_facts hδ0 hδ1 hb s ys
  -- player 1's discounted payoffs as proposer
  set E1 : Set ℝ := (fun ys => ooNorm δ b s 0 ys) '' {ys | Even ys.length} with hE1
  have hE1ne : E1.Nonempty := ⟨_, [], by simp, rfl⟩
  have hE1a : BddAbove E1 := ⟨1, by rintro _ ⟨ys, -, rfl⟩; exact (F ys).2.1⟩
  have hE1b : BddBelow E1 := ⟨0, by rintro _ ⟨ys, -, rfl⟩; exact (F ys).1⟩
  set M1 := sSup E1 with hM1def
  set m1 := sInf E1 with hm1def
  have hM1 : ∀ ys : List Pie, Even ys.length → ooNorm δ b s 0 ys ≤ M1 :=
    fun ys h => le_csSup hE1a ⟨ys, h, rfl⟩
  have hm1 : ∀ ys : List Pie, Even ys.length → m1 ≤ ooNorm δ b s 0 ys :=
    fun ys h => csInf_le hE1b ⟨ys, h, rfl⟩
  have hM1le : M1 ≤ 1 := csSup_le hE1ne (by rintro _ ⟨ys, -, rfl⟩; exact (F ys).2.1)
  have hM1nn : 0 ≤ M1 := le_trans (F []).1 (hM1 [] (by simp))
  -- player 2's lower bound as proposer: `1 − δ M₁`
  have hc : ∀ ys : List Pie, ¬Even ys.length → 1 - δ * M1 ≤ ooNorm δ b s 1 ys := by
    intro ys hys
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hδM : δ * M1 < 1 := by nlinarith [mul_le_mul_of_nonneg_left hM1le hδ0.le]
    have h := oo_odd_lower hδ0 hs hM1 ys hys (c := min 1 (δ * M1 + ε))
      (le_min zero_le_one (add_nonneg (mul_nonneg hδ0.le hM1nn) hε.le)) (min_le_left _ _)
      (lt_min hδM (by linarith))
    have := min_le_right 1 (δ * M1 + ε)
    linarith
  -- player 2's discounted payoffs as proposer
  set O2 : Set ℝ := (fun ys => ooNorm δ b s 1 ys) '' {ys | ¬Even ys.length} with hO2
  have hO2ne : O2.Nonempty := ⟨_, [pieOf 0 0], by simp, rfl⟩
  have hO2a : BddAbove O2 := ⟨1, by rintro _ ⟨ys, -, rfl⟩; exact (F ys).2.2.1⟩
  have hO2b : BddBelow O2 := ⟨1 - δ * M1, by rintro _ ⟨ys, h, rfl⟩; exact hc ys h⟩
  set M2 := sSup O2 with hM2def
  set m2 := sInf O2 with hm2def
  have hM2 : ∀ ys : List Pie, ¬Even ys.length → ooNorm δ b s 1 ys ≤ M2 :=
    fun ys h => le_csSup hO2a ⟨ys, h, rfl⟩
  have hm2 : ∀ ys : List Pie, ¬Even ys.length → m2 ≤ ooNorm δ b s 1 ys :=
    fun ys h => csInf_le hO2b ⟨ys, h, rfl⟩
  have hM2le : M2 ≤ 1 := csSup_le hO2ne (by rintro _ ⟨ys, -, rfl⟩; exact (F ys).2.2.1)
  have hm2lb : 1 - δ * M1 ≤ m2 := le_csInf hO2ne (by rintro _ ⟨ys, h, rfl⟩; exact hc ys h)
  -- (124.1) for player 1 as proposer: `M₁ ≤ 1 − max(b, δ m₂)`
  have hfl := fun ys (h : Even (List.length ys)) => oo_even_floor hδ0 hs hm2 ys h
  have hM1b : M1 ≤ 1 - b := csSup_le hE1ne (by
    rintro _ ⟨ys, h, rfl⟩
    have := (F ys).2.2.2.1
    have := (hfl ys h).1
    simp only
    linarith)
  have hM1d : M1 ≤ 1 - δ * m2 := csSup_le hE1ne (by
    rintro _ ⟨ys, h, rfl⟩
    have := (F ys).2.2.2.1
    have := (hfl ys h).2
    simp only
    linarith)
  -- (124.1) for player 2 as proposer: `M₂ ≤ 1 − δ m₁`
  have hM2d : M2 ≤ 1 - δ * m1 := csSup_le hO2ne (by
    rintro _ ⟨ys, h, rfl⟩
    have := (F ys).2.2.2.1
    have := oo_odd_floor hδ0 hs hm1 ys h
    simp only
    linarith)
  -- (123.2) for player 1 as proposer: `m₁ ≥ 1 − max(b, δ M₂)`
  have hmM2 : m2 ≤ M2 := (hm2 [pieOf 0 0] (by simp)).trans (hM2 [pieOf 0 0] (by simp))
  have hM2pos : 0 < δ * M2 := mul_pos hδ0 (by nlinarith [mul_le_mul_of_nonneg_left hM1le hδ0.le])
  have hm1lb : 1 - max b (δ * M2) ≤ m1 := le_csInf hE1ne (by
    rintro _ ⟨ys, h, rfl⟩
    simp only
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hδM : δ * M2 < 1 := by nlinarith [mul_le_mul_of_nonneg_left hM2le hδ0.le]
    have hmx := le_max_right b (δ * M2)
    have hmb := le_max_left b (δ * M2)
    have h' := oo_even_lower hδ0 hs hM2 ys h (c := min 1 (max b (δ * M2) + ε))
      (le_min zero_le_one (by linarith)) (min_le_left _ _) (lt_min hδM (by linarith))
      (lt_min hb (by linarith))
    have := min_le_right 1 (max b (δ * M2) + ε)
    linarith)
  -- the fixed point
  have h1d : (0 : ℝ) < 1 + δ := by linarith
  have hq : δ / (1 + δ) * (1 + δ) = δ := div_mul_cancel₀ δ h1d.ne'
  have hMa : M1 ≤ 1 - ooA δ b := by
    have hM1' : M1 * (1 + δ) ≤ 1 := by
      have h2 : (1 - δ) * (M1 * (1 + δ)) ≤ (1 - δ) * 1 := by nlinarith
      exact le_of_mul_le_mul_left h2 (by linarith)
    have : M1 ≤ 1 - δ / (1 + δ) := by nlinarith
    unfold ooA
    have := max_le_iff.mpr (⟨by linarith, by linarith⟩ : δ / (1 + δ) ≤ 1 - M1 ∧ b ≤ 1 - M1)
    linarith
  have hma : 1 - ooA δ b ≤ m1 := by
    rcases le_total b (δ * M2) with h | h
    · rw [max_eq_right h] at hm1lb
      have hm1' : 1 ≤ m1 * (1 + δ) := by
        have h2 : (1 - δ) * 1 ≤ (1 - δ) * (m1 * (1 + δ)) := by nlinarith
        exact le_of_mul_le_mul_left h2 (by linarith)
      have : 1 - δ / (1 + δ) ≤ m1 := by nlinarith
      linarith
    · rw [max_eq_left h] at hm1lb
      linarith
  have hv0 : ∀ ys : List Pie, Even ys.length → ooNorm δ b s 0 ys = 1 - ooA δ b :=
    fun ys h => le_antisymm ((hM1 ys h).trans hMa) (hma.trans (hm1 ys h))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · -- player 1 proposes: player 2 gets at least `a`
    have hv1 : ooA δ b ≤ ooNorm δ b s 1 xs := by
      rcases le_or_gt b (δ * (1 - δ * (1 - ooA δ b))) with h' | h'
      · rw [← hr2b h']
        have := (hfl xs h).2
        nlinarith [mul_le_mul_of_nonneg_left hMa hδ0.le]
      · rw [hout h']
        exact (hfl xs h).1
    obtain ⟨x, hcx, hx⟩ := (F xs).2.2.2.2 (by linarith [hv0 xs h])
    rw [hcx, pie_ext (hx.trans ((hv0 xs h).trans hx0.symm))]
  · -- player 2 proposes: player 1 gets at least `δ(1 − a)`
    have hw0 := oo_odd_floor hδ0 hs hm1 xs h
    have hw1 := hc xs h
    have k1 := mul_le_mul_of_nonneg_left hma hδ0.le
    have k2 := mul_le_mul_of_nonneg_left hMa hδ0.le
    obtain ⟨x, hcx, hx⟩ := (F xs).2.2.2.2 (by linarith)
    have hsum := (F xs).2.2.2.1
    rw [hcx, pie_ext (show x.1 0 = (ooYhat δ b).1 0 by rw [hx, hy0]; linarith)]

/-- **Exercise 129.1** (O&R, p. 129), uniqueness: in every subgame perfect equilibrium player 1
always proposes `x̂ = (1 − a, a)`, which player 2 accepts, and player 2 always proposes
`ŷ = (δ(1 − a), 1 − δ(1 − a))`, which player 1 accepts (`a = max(δ/(1 + δ), b)`); the outcome
is `(x̂, 0)`. -/
theorem exercise_129_1_unique {δ b : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hb : b < 1)
    {s : Profile (optForm Pie evenPeriods).Strategy} (hs : (ooGame δ b).IsSubgamePerfect s) :
    optOutcome ((optForm Pie evenPeriods).outcome s).1 = some (some (ooXhat δ b), 0) ∧
      ∀ xs : List Pie,
        (Even xs.length →
          (optForm Pie evenPeriods).act s (orounds xs) (isNonterminal_orounds _ xs (ooXhat δ b)) =
            Sum.inl (ooXhat δ b) ∧
          (optForm Pie evenPeriods).act s (orounds xs ++ [Sum.inl (ooXhat δ b)])
            (isNonterminal_orounds_propose _ xs (ooXhat δ b)) = Sum.inr (some true)) ∧
        (¬Even xs.length →
          (optForm Pie evenPeriods).act s (orounds xs) (isNonterminal_orounds _ xs (ooYhat δ b)) =
            Sum.inl (ooYhat δ b) ∧
          (optForm Pie evenPeriods).act s (orounds xs ++ [Sum.inl (ooYhat δ b)])
            (isNonterminal_orounds_propose _ xs (ooYhat δ b)) = Sum.inr (some true)) := by
  have : Nonempty Pie := ⟨pieOf 0 0⟩
  refine ⟨(exercise_129_1_cells hδ0 hδ1 hb hs []).1 (by simp), fun xs => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact act_of_ocell_eq ((exercise_129_1_cells hδ0 hδ1 hb hs xs).1 h)
  · exact act_of_ocell_eq ((exercise_129_1_cells hδ0 hδ1 hb hs xs).2 h)

/-- **Exercise 129.1** (O&R, p. 129). In the split-the-pie game in which player 2 may opt out
when responding (`uᵢ(x, t) = δᵗ xᵢ`, `uᵢ(D) = 0`, `u₁(Out, t) = 0`, `u₂(Out, t) = δᵗ b`,
`b < 1`, `0 < δ < 1`), with `a = max(δ/(1 + δ), b)`, `x̂ = (1 − a, a)` and
`ŷ = (δ(1 − a), 1 − δ(1 − a))`: a subgame perfect equilibrium exists, and in every one player 1
always proposes `x̂`, accepted, player 2 always proposes `ŷ`, accepted, and the outcome is
`(x̂, 0)`. The two cases of the text are `exercise_129_1_low` and `exercise_129_1_high`. -/
theorem exercise_129_1 {δ b : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hb : b < 1) :
    (ooGame δ b).IsSubgamePerfect (ooProfile δ b) ∧
      ∀ s, (ooGame δ b).IsSubgamePerfect s →
        optOutcome ((optForm Pie evenPeriods).outcome s).1 = some (some (ooXhat δ b), 0) ∧
          ∀ xs : List Pie,
            (Even xs.length →
              (optForm Pie evenPeriods).act s (orounds xs)
                (isNonterminal_orounds _ xs (ooXhat δ b)) = Sum.inl (ooXhat δ b) ∧
              (optForm Pie evenPeriods).act s (orounds xs ++ [Sum.inl (ooXhat δ b)])
                (isNonterminal_orounds_propose _ xs (ooXhat δ b)) = Sum.inr (some true)) ∧
            (¬Even xs.length →
              (optForm Pie evenPeriods).act s (orounds xs)
                (isNonterminal_orounds _ xs (ooYhat δ b)) = Sum.inl (ooYhat δ b) ∧
              (optForm Pie evenPeriods).act s (orounds xs ++ [Sum.inl (ooYhat δ b)])
                (isNonterminal_orounds_propose _ xs (ooYhat δ b)) = Sum.inr (some true)) :=
  ⟨(ooProfile_isSubgamePerfect hδ0 hδ1 hb).1, fun _ hs => exercise_129_1_unique hδ0 hδ1 hb hs⟩


/-! ### The two cases of §7.4.3 in Exercise 129.1 -/

/-- In Example 125.1 with `δ₁ = δ₂ = δ`: `x* = (1/(1 + δ), δ/(1 + δ))` and
`y* = (δ/(1 + δ), 1/(1 + δ))`. -/
theorem ex125_common {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (ex125x fun _ => δ).1 0 = 1 / (1 + δ) ∧ (ex125y fun _ => δ).1 0 = δ / (1 + δ) ∧
      (ex125y fun _ => δ).1 1 = 1 / (1 + δ) := by
  have h1d : (0 : ℝ) < 1 + δ := by linarith
  have hb : ex125b (fun _ => δ) = 1 / (1 + δ) := by
    unfold ex125b
    rw [div_eq_div_iff (by nlinarith) h1d.ne']
    ring
  have ha := (claim_7_3_w hδ0 hδ1).1
  have hq : 0 ≤ 1 / (1 + δ) := by positivity
  have hq1 : 1 / (1 + δ) ≤ 1 := by rw [div_le_one h1d]; linarith
  obtain ⟨e0, -⟩ := pieOf_zero_apply hq hq1
  obtain ⟨f0, f1⟩ := pieOf_zero_apply (a := 1 - 1 / (1 + δ)) (by linarith) (by linarith)
  have e : 1 - 1 / (1 + δ) = δ / (1 + δ) := by field_simp; ring
  refine ⟨by unfold ex125x; rw [ha, e0], ?_, ?_⟩
  · unfold ex125y
    rw [hb, f0, e]
  · unfold ex125y
    rw [hb, f1]
    ring

/-- The condition of §7.4.3 in Exercise 129.1: `(Out, 0) ≺₂ (y*, 1)` iff `b < δ/(1 + δ)`, with
`y*` player 2's proposal in the game without the outside option (Example 125.1). -/
theorem exercise_129_1_threshold {δ b : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (oVal δ (fun x : Pie => x.1 1) (ooOut b 1) (some (none, 0)) <
        oVal δ (fun x : Pie => x.1 1) (ooOut b 1) (some (some (ex125y fun _ => δ), 1)) ↔
      b < δ / (1 + δ)) ∧
    (oVal δ (fun x : Pie => x.1 1) (ooOut b 1) (some (some (ex125y fun _ => δ), 1)) <
        oVal δ (fun x : Pie => x.1 1) (ooOut b 1) (some (none, 0)) ↔
      δ / (1 + δ) < b) := by
  have e : δ * (1 / (1 + δ)) = δ / (1 + δ) := by ring
  simp only [oVal_out, oVal_agree, ooOut_one, pow_zero, pow_one, one_mul,
    (ex125_common hδ0 hδ1).2.2, e]
  exact ⟨trivial, trivial⟩

/-- Exercise 129.1 when `b ≤ δ/(1 + δ)`: `a = δ/(1 + δ)`, so `x̂ = x*` and `ŷ = y*` are the
proposals of the game without the outside option (Example 125.1 with `δ₁ = δ₂ = δ`). -/
theorem exercise_129_1_low {δ b : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hbq : b ≤ δ / (1 + δ)) :
    ooXhat δ b = ex125x (fun _ => δ) ∧ ooYhat δ b = ex125y (fun _ => δ) := by
  have hb : b < 1 := by
    have : δ / (1 + δ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have ha : ooA δ b = δ / (1 + δ) := max_eq_left hbq
  obtain ⟨hx0, -⟩ := ooXhat_apply hδ0 hδ1 hb
  obtain ⟨hy0, -⟩ := ooYhat_apply hδ0 hδ1 hb
  obtain ⟨c0, c1, -⟩ := ex125_common hδ0 hδ1
  have h1d : (1 : ℝ) + δ ≠ 0 := by linarith
  refine ⟨pie_ext ?_, pie_ext ?_⟩
  · rw [hx0, c0, ha]
    field_simp
    ring
  · rw [hy0, c1, ha]
    field_simp
    ring

/-- Exercise 129.1 when `b ≥ δ/(1 + δ)`: `a = b`, so `x̂ = (1 − b, b)` and
`ŷ = (δ(1 − b), 1 − δ(1 − b))`; `(x̂, 0) ∼₂ (Out, 0)` and `(ŷ, 0) ∼₁ (x̂, 1)`. -/
theorem exercise_129_1_high {δ b : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hbq : δ / (1 + δ) ≤ b)
    (hb : b < 1) :
    (ooXhat δ b).1 0 = 1 - b ∧ (ooXhat δ b).1 1 = b ∧ (ooYhat δ b).1 0 = δ * (1 - b) ∧
      (ooYhat δ b).1 1 = 1 - δ * (1 - b) ∧
      oVal δ (fun x : Pie => x.1 1) (ooOut b 1) (some (some (ooXhat δ b), 0)) =
        oVal δ (fun x : Pie => x.1 1) (ooOut b 1) (some (none, 0)) ∧
      oVal δ (fun x : Pie => x.1 0) (ooOut b 0) (some (some (ooYhat δ b), 0)) =
        oVal δ (fun x : Pie => x.1 0) (ooOut b 0) (some (some (ooXhat δ b), 1)) := by
  have ha : ooA δ b = b := max_eq_right hbq
  obtain ⟨hx0, hx1⟩ := ooXhat_apply hδ0 hδ1 hb
  obtain ⟨hy0, hy1⟩ := ooYhat_apply hδ0 hδ1 hb
  rw [ha] at hx0 hx1 hy0 hy1
  refine ⟨hx0, hx1, hy0, hy1, ?_, ?_⟩
  · simp only [oVal_agree, oVal_out, ooOut_one, hx1]
  · simp only [oVal_agree, hx0, hy0, pow_zero, pow_one, one_mul]

/-- **Claim** (O&R, §7.4.3, p. 128), in the setting of Exercise 129.1: if `(Out, 0) ≺₂ (y*, 1)`
(`b < δ/(1 + δ)`), the ability of player 2 to opt out has no effect on the outcome. Every
subgame perfect equilibrium has player 1 always proposing `x*`, accepted, and player 2 always
proposing `y*`, accepted (`exercise_129_1` with `exercise_129_1_low`), and its outcome `(x*, 0)` is
the outcome of every subgame perfect equilibrium of the game without the outside option. The
boundary case `b = δ/(1 + δ)`, not covered by the book, has the same conclusion. -/
theorem claim_7_4_g {δ b : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hout : oVal δ (fun x : Pie => x.1 1) (ooOut b 1) (some (none, 0)) ≤
      oVal δ (fun x : Pie => x.1 1) (ooOut b 1) (some (some (ex125y fun _ => δ), 1))) :
    ooXhat δ b = ex125x (fun _ => δ) ∧ ooYhat δ b = ex125y (fun _ => δ) ∧
      (∀ s, (ooGame δ b).IsSubgamePerfect s →
        optOutcome ((optForm Pie evenPeriods).outcome s).1 =
          some (some (ex125x fun _ => δ), 0)) ∧
      ∀ s0, (linPieGame (fun _ => δ) (fun _ => hδ0) (fun _ => hδ1)).toExtensiveGame.IsSubgamePerfect
          s0 → agreementOf ((altOffersForm Pie).outcome s0).1 = some (ex125x (fun _ => δ), 0) := by
  have e : δ * (1 / (1 + δ)) = δ / (1 + δ) := by ring
  have hbq : b ≤ δ / (1 + δ) := by
    simp only [oVal_out, oVal_agree, ooOut_one, pow_zero, pow_one, one_mul,
      (ex125_common hδ0 hδ1).2.2, e] at hout
    exact hout
  have hb : b < 1 := by
    have : δ / (1 + δ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  obtain ⟨hx, hy⟩ := exercise_129_1_low hδ0 hδ1 hbq
  refine ⟨hx, hy, fun s hs => ?_, fun s0 hs0 => (claim_7_3_w_outcome _ _ hs0).1⟩
  rw [← hx]
  exact (exercise_129_1_unique hδ0 hδ1 hb hs).1

/-- **Claim** (O&R, §7.4.3, pp. 128-129), in the setting of Exercise 129.1: if
`(Out, 0) ≻₂ (y*, 1)` (`δ/(1 + δ) < b < 1`), in every subgame perfect equilibrium player 1
always proposes `x̂ = (1 − b, b)`, with `(x̂, 0) ∼₂ (Out, 0)`, which player 2 accepts, and player 2
always proposes `ŷ = (δ(1 − b), 1 − δ(1 − b))`, with `(ŷ, 0) ∼₁ (x̂, 1)`, which player 1 accepts
(`exercise_129_1`); the outcome is equivalent for player 2 to opting out. -/
theorem claim_7_4_h {δ b : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hb : b < 1)
    (hout : oVal δ (fun x : Pie => x.1 1) (ooOut b 1) (some (some (ex125y fun _ => δ), 1)) <
      oVal δ (fun x : Pie => x.1 1) (ooOut b 1) (some (none, 0))) :
    (ooXhat δ b).1 0 = 1 - b ∧ (ooXhat δ b).1 1 = b ∧ (ooYhat δ b).1 0 = δ * (1 - b) ∧
      oVal δ (fun x : Pie => x.1 1) (ooOut b 1) (some (some (ooXhat δ b), 0)) =
        oVal δ (fun x : Pie => x.1 1) (ooOut b 1) (some (none, 0)) ∧
      oVal δ (fun x : Pie => x.1 0) (ooOut b 0) (some (some (ooYhat δ b), 0)) =
        oVal δ (fun x : Pie => x.1 0) (ooOut b 0) (some (some (ooXhat δ b), 1)) ∧
      ∀ s, (ooGame δ b).IsSubgamePerfect s →
        optOutcome ((optForm Pie evenPeriods).outcome s).1 = some (some (ooXhat δ b), 0) ∧
          oVal δ (fun x : Pie => x.1 1) (ooOut b 1)
              (optOutcome ((optForm Pie evenPeriods).outcome s).1) =
            oVal δ (fun x : Pie => x.1 1) (ooOut b 1) (some (none, 0)) := by
  have hbq := ((exercise_129_1_threshold (b := b) hδ0 hδ1).2.mp hout).le
  obtain ⟨h0, h1, h2, -, h4, h5⟩ := exercise_129_1_high hδ0 hδ1 hbq hb
  refine ⟨h0, h1, h2, h4, h5, fun s hs => ?_⟩
  have ho := (exercise_129_1_unique hδ0 hδ1 hb hs).1
  exact ⟨ho, by rw [ho, h4]⟩

/-- The boundary case `(Out, 0) ∼₂ (y*, 1)` (`b = δ/(1 + δ)`), which the book does not cover:
both descriptions apply and agree, `x̂ = x* = (1 − b, b)` and `ŷ = y*`, so the unique subgame
perfect equilibrium outcome `(x*, 0)` is both the outcome without the outside option and
equivalent for player 2 to opting out. -/
theorem claim_7_4_g_boundary {δ b : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hbq : b = δ / (1 + δ)) :
    ooXhat δ b = ex125x (fun _ => δ) ∧ ooYhat δ b = ex125y (fun _ => δ) ∧
      (ex125x fun _ => δ).1 1 = b ∧
      ∀ s, (ooGame δ b).IsSubgamePerfect s →
        optOutcome ((optForm Pie evenPeriods).outcome s).1 =
          some (some (ex125x fun _ => δ), 0) := by
  have hb : b < 1 := by
    have : δ / (1 + δ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  obtain ⟨hx, hy⟩ := exercise_129_1_low hδ0 hδ1 hbq.le
  have h1 := (exercise_129_1_high hδ0 hδ1 hbq.ge hb).2.1
  refine ⟨hx, hy, by rw [← hx]; exact h1, fun s hs => ?_⟩
  rw [← hx]
  exact (exercise_129_1_unique hδ0 hδ1 hb hs).1


/-! ### Claims 7.4.g and 7.4.h under A1-A4: the Shaked-Sutton argument with a floor -/

/-- **The core of the Shaked-Sutton argument with an outside option** (O&R, §7.4.3, pp. 128-129),
abstractly: `φ` strictly decreasing and continuous on `[0, B]` with `φ(B) = 0`, `w ≤ φ(0)` the
responder's outside option, and `â` the only `a ∈ [0, B]` with `φ(a) = max(w, δ φ(δ a))`. If
`0 ≤ m₁ ≤ M₁ ≤ B`, `m₂ ≤ M₂` satisfy `φ(δ M₁) ≤ m₂`, `max(w, δ m₂) ≤ φ(M₁)` (the responder can
reject or opt out), `φ(m₁) ≤ max(w, δ M₂)` and `M₂ ≤ φ(δ m₁)`, then `M₁ = m₁ = â` and
`M₂ = m₂ = φ(δ â)`. With `w` very low this is `shakedSutton_core`. -/
theorem shakedSutton_floor {φ : ℝ → ℝ} {B δ w ahat M1 m1 M2 m2 : ℝ} (hB : 0 < B) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hanti : StrictAntiOn φ (Set.Icc 0 B)) (hcont : ContinuousOn φ (Set.Icc 0 B))
    (hφB : φ B = 0) (hw : w ≤ φ 0)
    (huniq : ∀ a ∈ Set.Icc 0 B, φ a = max w (δ * φ (δ * a)) → a = ahat)
    (hm1 : 0 ≤ m1) (hmM1 : m1 ≤ M1) (hM1 : M1 ≤ B) (hmM2 : m2 ≤ M2)
    (h1 : φ (δ * M1) ≤ m2) (h2 : max w (δ * m2) ≤ φ M1) (h3 : φ m1 ≤ max w (δ * M2))
    (h4 : M2 ≤ φ (δ * m1)) :
    M1 = ahat ∧ m1 = ahat ∧ M2 = φ (δ * ahat) ∧ m2 = φ (δ * ahat) := by
  have hδmem : ∀ a ∈ Set.Icc 0 B, δ * a ∈ Set.Icc 0 B := fun a ha =>
    ⟨mul_nonneg hδ0.le ha.1, by nlinarith [ha.1, ha.2]⟩
  have hFc : ContinuousOn (fun a => φ a - max w (δ * φ (δ * a))) (Set.Icc 0 B) :=
    hcont.sub (ContinuousOn.sup continuousOn_const (continuousOn_const.mul (hcont.comp
      (continuousOn_const.mul continuousOn_id) fun a ha => hδmem a ha)))
  have hM1mem : M1 ∈ Set.Icc 0 B := ⟨hm1.trans hmM1, hM1⟩
  have hm1mem : m1 ∈ Set.Icc 0 B := ⟨hm1, hmM1.trans hM1⟩
  have hBmem : B ∈ Set.Icc 0 B := ⟨hB.le, le_rfl⟩
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 B := ⟨le_rfl, hB.le⟩
  have hφ0 : 0 < φ 0 := by
    have := hanti h0mem hBmem hB
    rwa [hφB] at this
  -- the upper bound `M₁ ≤ â`
  have hFM1 : 0 ≤ φ M1 - max w (δ * φ (δ * M1)) := by
    have : max w (δ * φ (δ * M1)) ≤ max w (δ * m2) :=
      max_le_max le_rfl (mul_le_mul_of_nonneg_left h1 hδ0.le)
    linarith
  have hφδB : φ B < φ (δ * B) := hanti (hδmem B hBmem) hBmem (by nlinarith)
  have hFB : φ B - max w (δ * φ (δ * B)) ≤ 0 := by
    have := le_max_right w (δ * φ (δ * B))
    rw [hφB] at hφδB ⊢
    nlinarith
  obtain ⟨c, hc, hFc0⟩ := intermediate_value_Icc' hM1
    (hFc.mono (Set.Icc_subset_Icc hM1mem.1 le_rfl)) ⟨hFB, hFM1⟩
  have hcA : c = ahat :=
    huniq c ⟨hM1mem.1.trans hc.1, hc.2⟩ (by simp only at hFc0; linarith)
  -- the lower bound `â ≤ m₁`
  have hFm1 : φ m1 - max w (δ * φ (δ * m1)) ≤ 0 := by
    have : max w (δ * M2) ≤ max w (δ * φ (δ * m1)) :=
      max_le_max le_rfl (mul_le_mul_of_nonneg_left h4 hδ0.le)
    linarith
  have hF0 : 0 ≤ φ 0 - max w (δ * φ (δ * 0)) := by
    rw [mul_zero]
    have : max w (δ * φ 0) ≤ φ 0 := max_le hw (by nlinarith)
    linarith
  obtain ⟨c', hc', hFc'0⟩ := intermediate_value_Icc' hm1
    (hFc.mono (Set.Icc_subset_Icc le_rfl hm1mem.2)) ⟨hFm1, hF0⟩
  have hcA' : c' = ahat :=
    huniq c' ⟨hc'.1, hc'.2.trans hm1mem.2⟩ (by simp only at hFc'0; linarith)
  have hM : M1 = ahat := le_antisymm (hcA ▸ hc.1) (hcA' ▸ hc'.2 |>.trans hmM1)
  have hm : m1 = ahat := le_antisymm (hmM1.trans hM.le) (hcA' ▸ hc'.2)
  refine ⟨hM, hm, ?_, ?_⟩
  · rw [hm] at h4
    rw [hM] at h1
    linarith
  · rw [hm] at h4
    rw [hM] at h1
    linarith

/-- The roots of the equation with a floor (O&R, §7.4.3, p. 128), abstractly. Let `φ` be strictly
decreasing and continuous on `[0, B]` with `φ(B) = 0`, `a*` the only `a ∈ [0, B]` with
`φ(a) = δ φ(δ a)` (A4), and `w ≤ φ(0)`. Then `φ(a) = max(w, δ φ(δ a))` has exactly one root `â`
in `[0, B]`: `â = a*` if `w ≤ φ(a*)` (the outside option is worthless), and `φ(â) = w`,
`δ φ(δ â) < w` if `w > φ(a*)` (it binds). -/
theorem floor_root {φ : ℝ → ℝ} {B δ w astar : ℝ} (hB : 0 < B) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hanti : StrictAntiOn φ (Set.Icc 0 B)) (hcont : ContinuousOn φ (Set.Icc 0 B))
    (hφB : φ B = 0) (hw : w ≤ φ 0) (hamem : astar ∈ Set.Icc 0 B)
    (hroot : φ astar = δ * φ (δ * astar))
    (huniq : ∀ a ∈ Set.Icc 0 B, φ a = δ * φ (δ * a) → a = astar) :
    ∃ ahat ∈ Set.Icc 0 B, φ ahat = max w (δ * φ (δ * ahat)) ∧
      (∀ a ∈ Set.Icc 0 B, φ a = max w (δ * φ (δ * a)) → a = ahat) ∧
      (w ≤ φ astar → ahat = astar) ∧
      (φ astar < w → φ ahat = w ∧ δ * φ (δ * ahat) < w) := by
  have hδmem : ∀ a ∈ Set.Icc 0 B, δ * a ∈ Set.Icc 0 B := fun a ha =>
    ⟨mul_nonneg hδ0.le ha.1, by nlinarith [ha.1, ha.2]⟩
  have hFc : ContinuousOn (fun a => φ a - δ * φ (δ * a)) (Set.Icc 0 B) :=
    hcont.sub (continuousOn_const.mul (hcont.comp (continuousOn_const.mul continuousOn_id)
      fun a ha => hδmem a ha))
  have hBmem : B ∈ Set.Icc 0 B := ⟨hB.le, le_rfl⟩
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 B := ⟨le_rfl, hB.le⟩
  have hφ0 : 0 < φ 0 := by
    have := hanti h0mem hBmem hB
    rwa [hφB] at this
  have hφδB : φ B < φ (δ * B) := hanti (hδmem B hBmem) hBmem (by nlinarith)
  -- `φ(a) − δ φ(δ a) > 0` exactly to the left of `a*`
  have hpos : ∀ a ∈ Set.Icc 0 B, 0 < φ a - δ * φ (δ * a) → a < astar := by
    intro a ha hFa
    by_contra hle
    rw [not_lt] at hle
    rcases hle.lt_or_eq with hlt | heq
    · obtain ⟨c, hc, hFc0⟩ := intermediate_value_Icc' ha.2
        (hFc.mono (Set.Icc_subset_Icc ha.1 le_rfl))
        (⟨by rw [hφB] at hφδB ⊢; nlinarith, hFa.le⟩ :
          (0 : ℝ) ∈ Set.Icc (φ B - δ * φ (δ * B)) (φ a - δ * φ (δ * a)))
      have := huniq c ⟨ha.1.trans hc.1, hc.2⟩ (by simp only at hFc0; linarith)
      linarith [hc.1]
    · rw [← heq] at hFa
      linarith
  have hneg : ∀ a ∈ Set.Icc 0 B, a < astar → 0 < φ a - δ * φ (δ * a) := by
    intro a ha hlt
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨c, hc, hFc0⟩ := intermediate_value_Icc' ha.1
      (hFc.mono (Set.Icc_subset_Icc le_rfl ha.2))
      (⟨hle, by rw [mul_zero]; nlinarith⟩ :
        (0 : ℝ) ∈ Set.Icc (φ a - δ * φ (δ * a)) (φ 0 - δ * φ (δ * 0)))
    have := huniq c ⟨hc.1, hc.2.trans ha.2⟩ (by simp only at hFc0; linarith)
    linarith [hc.2]
  -- any root of the floor equation
  have hcases : ∀ a ∈ Set.Icc 0 B, φ a = max w (δ * φ (δ * a)) →
      (a = astar ∧ w ≤ φ astar) ∨ (φ a = w ∧ δ * φ (δ * a) < w ∧ φ astar < w) := by
    intro a ha hfa
    rcases le_or_gt w (δ * φ (δ * a)) with h | h
    · rw [max_eq_right h] at hfa
      have hA := huniq a ha hfa
      subst hA
      exact Or.inl ⟨rfl, by rw [hroot]; exact h⟩
    · rw [max_eq_left h.le] at hfa
      have hlt := hpos a ha (by linarith)
      have := hanti ha hamem hlt
      exact Or.inr ⟨hfa, h, by linarith⟩
  rcases le_or_gt w (φ astar) with hwa | hwa
  · refine ⟨astar, hamem, ?_, fun a ha hfa => ?_, fun _ => rfl, fun h => absurd hwa (not_le.mpr h)⟩
    · rw [max_eq_right (by rw [← hroot]; exact hwa)]
      exact hroot
    · rcases hcases a ha hfa with ⟨h, -⟩ | ⟨-, -, h⟩
      · exact h
      · exact absurd hwa (not_le.mpr h)
  · -- the root `â` with `φ(â) = w`
    obtain ⟨ahat, hah, hφa⟩ := intermediate_value_Icc' hB.le (hcont.mono le_rfl)
      (⟨(hanti.antitoneOn hamem hBmem hamem.2).trans hwa.le, hw⟩ :
        w ∈ Set.Icc (φ B) (φ 0))
    have hlt : ahat < astar := by
      by_contra hle
      rw [not_lt] at hle
      have := hanti.antitoneOn hamem hah hle
      linarith
    have hFa := hneg ahat hah hlt
    have hδ : δ * φ (δ * ahat) < w := by linarith
    refine ⟨ahat, hah, by rw [max_eq_left hδ.le, hφa], fun a ha hfa => ?_,
      fun h => absurd h (not_le.mpr hwa), fun _ => ⟨hφa, hδ⟩⟩
    rcases hcases a ha hfa with ⟨-, h⟩ | ⟨h, -, -⟩
    · exact absurd h (not_le.mpr hwa)
    · exact hanti.injOn ha hah (h.trans hφa.symm)

/-- Player `i`'s payoff under `s` from the history `orounds xs` of type I, discounted to the
period `|xs|` of that history (`vᵢ`, `cᵢ` the values of agreements and of opting out). -/
noncomputable def oNorm {S : Set ℕ} (δ : ℝ) (v : X → ℝ) (c : ℝ)
    (s : Profile (optForm X S).Strategy) (xs : List X) : ℝ :=
  oVal δ v c (ocell s (orounds xs) (orounds_mem S xs)) / δ ^ xs.length

theorem oNorm_mul {S : Set ℕ} {δ : ℝ} (hδ0 : 0 < δ) (v : X → ℝ) (c : ℝ)
    (s : Profile (optForm X S).Strategy) (xs : List X) :
    oVal δ v c (ocell s (orounds xs) (orounds_mem S xs)) = δ ^ xs.length * oNorm δ v c s xs := by
  have := (pow_pos hδ0 xs.length).ne'
  unfold oNorm
  field_simp

/-- The outcome reached from a history of type I in period `n`: `D`, opting out in a period
`n + j`, or agreement in a period `n + j`. -/
theorem ocell_rounds_cases [Nonempty X] {S : Set ℕ} (s : Profile (optForm X S).Strategy)
    (xs : List X) :
    ocell s (orounds xs) (orounds_mem S xs) = none ∨
      (∃ j, ocell s (orounds xs) (orounds_mem S xs) = some (none, xs.length + j)) ∨
      ∃ x j, ocell s (orounds xs) (orounds_mem S xs) = some (some x, xs.length + j) := by
  rcases h : ocell s (orounds xs) (orounds_mem S xs) with _ | ⟨_ | x, k⟩
  · exact Or.inl rfl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_ocell_rounds s xs h)
    exact Or.inr (Or.inl ⟨j, rfl⟩)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_ocell_rounds s xs h)
    exact Or.inr (Or.inr ⟨x, j, rfl⟩)

theorem oNorm_of_none {S : Set ℕ} {δ : ℝ} (v : X → ℝ) (c : ℝ)
    {s : Profile (optForm X S).Strategy} {xs : List X}
    (h : ocell s (orounds xs) (orounds_mem S xs) = none) : oNorm δ v c s xs = 0 := by
  unfold oNorm
  rw [h, oVal_none, zero_div]

theorem oNorm_of_out {S : Set ℕ} {δ : ℝ} (hδ0 : 0 < δ) (v : X → ℝ) (c : ℝ)
    {s : Profile (optForm X S).Strategy} {xs : List X} {j : ℕ}
    (h : ocell s (orounds xs) (orounds_mem S xs) = some (none, xs.length + j)) :
    oNorm δ v c s xs = δ ^ j * c := by
  have := (pow_pos hδ0 xs.length).ne'
  unfold oNorm
  rw [h, oVal_out, pow_add]
  field_simp

theorem oNorm_of_agree {S : Set ℕ} {δ : ℝ} (hδ0 : 0 < δ) (v : X → ℝ) (c : ℝ)
    {s : Profile (optForm X S).Strategy} {xs : List X} {x : X} {j : ℕ}
    (h : ocell s (orounds xs) (orounds_mem S xs) = some (some x, xs.length + j)) :
    oNorm δ v c s xs = δ ^ j * v x := by
  have := (pow_pos hδ0 xs.length).ne'
  unfold oNorm
  rw [h, oVal_agree, pow_add]
  field_simp

/-- In a subgame perfect equilibrium of `optPayGame` the proposer cannot gain by proposing `y`. -/
theorem optg_propose {S : Set ℕ} {δ : ℝ} {v : Fin 2 → X → ℝ} {c : Fin 2 → ℝ}
    {s : Profile (optForm X S).Strategy} (hs : (optPayGame S δ v c).IsSubgamePerfect s)
    (xs : List X) (y : X) :
    oVal δ (v (proposerAt xs.length)) (c (proposerAt xs.length))
        (ocell s (orounds xs ++ [Sum.inl y]) (orounds_propose_mem S xs y)) ≤
      oVal δ (v (proposerAt xs.length)) (c (proposerAt xs.length))
        (ocell s (orounds xs) (orounds_mem S xs)) :=
  opt_spe_propose hs xs y

/-- In a subgame perfect equilibrium of `optPayGame` the responder cannot gain by accepting,
rejecting or (if allowed) opting out instead. -/
theorem optg_respond {S : Set ℕ} {δ : ℝ} {v : Fin 2 → X → ℝ} {c : Fin 2 → ℝ}
    {s : Profile (optForm X S).Strategy} (hs : (optPayGame S δ v c).IsSubgamePerfect s)
    (xs : List X) (y : X) :
    oVal δ (v (responderAt xs.length)) (c (responderAt xs.length)) (some (some y, xs.length)) ≤
        oVal δ (v (responderAt xs.length)) (c (responderAt xs.length))
          (ocell s (orounds xs ++ [Sum.inl y]) (orounds_propose_mem S xs y)) ∧
      oVal δ (v (responderAt xs.length)) (c (responderAt xs.length))
          (ocell s (orounds (xs ++ [y])) (orounds_mem S _)) ≤
        oVal δ (v (responderAt xs.length)) (c (responderAt xs.length))
          (ocell s (orounds xs ++ [Sum.inl y]) (orounds_propose_mem S xs y)) ∧
      (xs.length ∈ S →
        oVal δ (v (responderAt xs.length)) (c (responderAt xs.length))
            (some (none, xs.length)) ≤
          oVal δ (v (responderAt xs.length)) (c (responderAt xs.length))
            (ocell s (orounds xs ++ [Sum.inl y]) (orounds_propose_mem S xs y))) :=
  opt_spe_respond hs xs y

/-- The step behind (123.2) with an outside option: if the responder `r` gets more from
accepting `y` than from rejecting it (`δ` times his payoff from the next period) and, when he may
opt out, more than from opting out, then he accepts `y`, so the proposer `p` gets at least
`v_p(y)`. -/
theorem optg_lower {S : Set ℕ} {δ : ℝ} (hδ0 : 0 < δ) {v : Fin 2 → X → ℝ} {c : Fin 2 → ℝ}
    {s : Profile (optForm X S).Strategy} (hs : (optPayGame S δ v c).IsSubgamePerfect s)
    (xs : List X) (y : X) {p r : Fin 2} (hp : proposerAt xs.length = p)
    (hr : responderAt xs.length = r) (hrej : δ * oNorm δ (v r) (c r) s (xs ++ [y]) < v r y)
    (hout : xs.length ∈ S → c r < v r y) : v p y ≤ oNorm δ (v p) (c p) s xs := by
  subst hp hr
  have hP := pow_pos hδ0 xs.length
  have hprop := optg_propose hs xs y
  have hresp := (optg_respond hs xs y).1
  rw [oNorm_mul hδ0 _ _ s xs] at hprop
  rcases ocell_propose_cases s xs y with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, hS, h⟩
  · rw [h, oVal_agree] at hprop
    exact le_of_mul_le_mul_left hprop hP
  · exfalso
    rw [h, oNorm_mul hδ0 _ _ s (xs ++ [y])] at hresp
    simp only [oVal_agree, List.length_append, List.length_singleton, pow_succ] at hresp
    nlinarith [mul_lt_mul_of_pos_left hrej hP]
  · exfalso
    rw [h] at hresp
    simp only [oVal_agree, oVal_out] at hresp
    nlinarith [mul_lt_mul_of_pos_left (hout hS) hP]

/-- The step behind (124.1) with an outside option: the responder `r` can reject the proposal
made after `xs`, and opt out when allowed, so his payoff from `xs` is at least `δ` times his
payoff from the next period, and at least his outside option. -/
theorem optg_floor {S : Set ℕ} {δ : ℝ} (hδ0 : 0 < δ) {v : Fin 2 → X → ℝ} {c : Fin 2 → ℝ}
    {s : Profile (optForm X S).Strategy} (hs : (optPayGame S δ v c).IsSubgamePerfect s)
    (xs : List X) (x0 : X) {r : Fin 2} (hr : responderAt xs.length = r) :
    ∃ x, δ * oNorm δ (v r) (c r) s (xs ++ [x]) ≤ oNorm δ (v r) (c r) s xs ∧
      (xs.length ∈ S → c r ≤ oNorm δ (v r) (c r) s xs) := by
  subst hr
  obtain ⟨x, -, hc⟩ := ocell_rounds_eq s xs x0
  have hP := pow_pos hδ0 xs.length
  obtain ⟨-, hR, hO⟩ := optg_respond hs xs x
  have key := oNorm_mul hδ0 (v (responderAt xs.length)) (c (responderAt xs.length)) s xs
  rw [hc] at key
  rw [key, oNorm_mul hδ0 _ _ s (xs ++ [x])] at hR
  simp only [List.length_append, List.length_singleton, pow_succ] at hR
  refine ⟨x, le_of_mul_le_mul_left (by nlinarith) hP, fun hS => ?_⟩
  have hO' := hO hS
  rw [key, oVal_out] at hO'
  exact le_of_mul_le_mul_left hO' hP

variable [TopologicalSpace X] {G : AlternatingOffersGame X} {δ : ℝ} {u : Fin 2 → X → ℝ}
  {b : Fin 2 → X}

/-- The payoffs in the game with an outside option for player 2 (`c₁ = 0`: `(Out, t) ∼₁ D`;
`(Out, 0)` worth `c₂ ≤ φ(0) = u₂(b²)` to player 2) under the standing hypotheses of Proposition
122.1, from any history of type I: player 1's lies in `[0, u₁(b¹)]`, player 2's is at most
`φ` of player 1's (feasibility) and at least `min(0, c₂)`; and if `c₂ < φ(0)` and player 2's
payoff is at least `φ` of player 1's, the outcome is an immediate efficient agreement. -/
theorem optg_facts [Nontrivial X] (H : RubinsteinHyp G δ u b) {c : Fin 2 → ℝ} (hc0 : c 0 = 0)
    (hw : c 1 ≤ frontierFn G u 0) {S : Set ℕ} (s : Profile (optForm X S).Strategy)
    (xs : List X) :
    0 ≤ oNorm δ (u 0) (c 0) s xs ∧ oNorm δ (u 0) (c 0) s xs ≤ u 0 (b 0) ∧
      oNorm δ (u 1) (c 1) s xs ≤ frontierFn G u (oNorm δ (u 0) (c 0) s xs) ∧
      min 0 (c 1) ≤ oNorm δ (u 1) (c 1) s xs ∧
      (c 1 < frontierFn G u 0 →
        frontierFn G u (oNorm δ (u 0) (c 0) s xs) ≤ oNorm δ (u 1) (c 1) s xs →
        ∃ x, IsEfficient G x ∧
          ocell s (orounds xs) (orounds_mem S xs) = some (some x, xs.length) ∧
          u 0 x = oNorm δ (u 0) (c 0) s xs) := by
  obtain ⟨-, P2, -, -, -, -, hφ0, P6⟩ := H.frontier_props
  have hδ0 := H.delta_pos
  have hδ1 := H.delta_lt_one
  have hB1 := H.best_pos 1
  have hB0 := H.best_pos 0
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 (u 0 (b 0)) := ⟨le_rfl, hB0.le⟩
  rcases ocell_rounds_cases s xs with h | ⟨j, h⟩ | ⟨x, j, h⟩
  · rw [oNorm_of_none _ _ h, oNorm_of_none _ _ h, hφ0]
    refine ⟨le_rfl, hB0.le, hB1.le, min_le_left _ _, fun _ hle => ?_⟩
    exact absurd hle (not_le.mpr hB1)
  · rw [oNorm_of_out hδ0 _ _ h, oNorm_of_out hδ0 _ _ h, hc0, mul_zero, hφ0]
    rw [hφ0] at hw
    have hj : δ ^ j ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
    have hj0 : 0 < δ ^ j := pow_pos hδ0 j
    have hup : δ ^ j * c 1 ≤ max 0 (c 1) := by
      rcases le_total 0 (c 1) with h1 | h1
      · exact (mul_le_of_le_one_left h1 hj).trans (le_max_right _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos hj0.le h1).trans (le_max_left _ _)
    refine ⟨le_rfl, hB0.le, hup.trans (max_le hB1.le hw), ?_, fun hlt hle => ?_⟩
    · rcases le_total 0 (c 1) with h1 | h1
      · exact (min_le_left _ _).trans (mul_nonneg hj0.le h1)
      · exact (min_le_right _ _).trans (by nlinarith)
    · exact absurd (hle.trans hup) (not_le.mpr (max_lt hB1 (hφ0 ▸ hlt)))
  · rw [oNorm_of_agree hδ0 _ _ h, oNorm_of_agree hδ0 _ _ h]
    have hj : δ ^ j ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
    have hj0 : 0 ≤ δ ^ j := pow_nonneg hδ0.le j
    have hx0 := u_nonneg hδ1 H.rep 0 x
    have hx1 := u_nonneg hδ1 H.rep 1 x
    have hmem : u 0 x ∈ Set.Icc 0 (u 0 (b 0)) := ⟨hx0, (H.best 0).le H.rep x⟩
    have hmem' : δ ^ j * u 0 x ∈ Set.Icc 0 (u 0 (b 0)) :=
      ⟨mul_nonneg hj0 hx0, (mul_le_of_le_one_left hx0 hj).trans hmem.2⟩
    have hle1 : δ ^ j * u 1 x ≤ u 1 x := mul_le_of_le_one_left hx1 hj
    have hle2 : frontierFn G u (u 0 x) ≤ frontierFn G u (δ ^ j * u 0 x) :=
      P2.antitoneOn hmem' hmem (mul_le_of_le_one_left hx0 hj)
    have hfx := P6 x
    refine ⟨hmem'.1, hmem'.2, hle1.trans (hfx.trans hle2),
      (min_le_left _ _).trans (mul_nonneg hj0 hx1), fun _ hge => ?_⟩
    have e1 : frontierFn G u (u 0 x) = frontierFn G u (δ ^ j * u 0 x) := by linarith
    have e2 : u 0 x = δ ^ j * u 0 x := P2.injOn hmem hmem' e1
    have hj1 : j = 0 := by
      by_contra hj1
      have hlt := pow_lt_one₀ hδ0.le hδ1 hj1
      have hu0 : u 0 x = 0 := by nlinarith
      have hu1 : u 1 x = 0 := by nlinarith
      have : frontierFn G u (u 0 x) = 0 := by linarith
      rw [hu0, hφ0] at this
      linarith
    subst hj1
    simp only [pow_zero, one_mul, add_zero] at h hge ⊢
    refine ⟨x, ?_, h, rfl⟩
    rw [isEfficient_iff H.rep]
    rintro ⟨y, hy⟩
    have hymem : u 0 y ∈ Set.Icc 0 (u 0 (b 0)) :=
      ⟨u_nonneg hδ1 H.rep 0 y, (H.best 0).le H.rep y⟩
    have := P2.antitoneOn hmem hymem (hy 0).le
    have := P6 y
    have := hy 1
    linarith

/-- **Claims 7.4.g, 7.4.h** (O&R, §7.4.3, pp. 128-129), the cells of every subgame perfect
equilibrium under the standing hypotheses of Proposition 122.1, player 2 being able to opt out
when responding (in even periods), `(Out, t) ∼₁ D`, `(Out, t)` worth `δᵗ c₂` to player 2 with
`c₂ < u₂(b²)`, and `â` the only `a ∈ [0, u₁(b¹)]` with `φ(a) = max(c₂, δ φ(δ a))`: from every
history of type I in an even period the outcome is an immediate efficient agreement `x` with
`u₁(x) = â`, and in an odd period one `y` with `u₁(y) = δ â`. The proof is the Shaked-Sutton
argument with player 2's outside option as a floor (`shakedSutton_floor`): with `Mᵢ`, `mᵢ` the
supremum and infimum of `i`'s payoffs as proposer, `φ(δ M₁) ≤ m₂`, `max(c₂, δ m₂) ≤ φ(M₁)`,
`φ(m₁) ≤ max(c₂, δ M₂)`, `M₂ ≤ φ(δ m₁)`. -/
theorem optg_cells [Nontrivial X] (H : RubinsteinHyp G δ u b) {c : Fin 2 → ℝ} (hc0 : c 0 = 0)
    (hw : c 1 < frontierFn G u 0) {ahat : ℝ}
    (huniq : ∀ a ∈ Set.Icc 0 (u 0 (b 0)),
      frontierFn G u a = max (c 1) (δ * frontierFn G u (δ * a)) → a = ahat)
    {s : Profile (optForm X evenPeriods).Strategy}
    (hs : (optPayGame evenPeriods δ u c).IsSubgamePerfect s) (xs : List X) :
    (Even xs.length → ∃ x, IsEfficient G x ∧ u 0 x = ahat ∧
      ocell s (orounds xs) (orounds_mem _ xs) = some (some x, xs.length)) ∧
    (¬Even xs.length → ∃ y, IsEfficient G y ∧ u 0 y = δ * ahat ∧
      ocell s (orounds xs) (orounds_mem _ xs) = some (some y, xs.length)) := by
  obtain ⟨P1, P2, -, -, Pc, hφB, hφ0, -⟩ := H.frontier_props
  have hδ0 := H.delta_pos
  have hδ1 := H.delta_lt_one
  have hB := H.best_pos 0
  have hBmem : u 0 (b 0) ∈ Set.Icc 0 (u 0 (b 0)) := ⟨hB.le, le_rfl⟩
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 (u 0 (b 0)) := ⟨le_rfl, hB.le⟩
  have F := fun ys => optg_facts H hc0 hw.le s ys
  have Fm : ∀ ys, oNorm δ (u 0) (c 0) s ys ∈ Set.Icc 0 (u 0 (b 0)) :=
    fun ys => ⟨(F ys).1, (F ys).2.1⟩
  have Fφ : ∀ ys, oNorm δ (u 1) (c 1) s ys ≤ frontierFn G u 0 :=
    fun ys => (F ys).2.2.1.trans (P2.antitoneOn h0mem (Fm ys) (Fm ys).1)
  have hodd : ∀ ys : List X, Even ys.length → ∀ y : X, ¬Even (ys ++ [y]).length :=
    fun ys h y => by simpa [Nat.even_add_one] using h
  have hevn : ∀ ys : List X, ¬Even ys.length → ∀ y : X, Even (ys ++ [y]).length :=
    fun ys h y => by simpa [Nat.even_add_one] using h
  -- player 1's discounted payoffs as proposer
  set E1 : Set ℝ := (fun ys => oNorm δ (u 0) (c 0) s ys) '' {ys | Even ys.length} with hE1
  have hE1ne : E1.Nonempty := ⟨_, [], by simp, rfl⟩
  have hE1a : BddAbove E1 := ⟨u 0 (b 0), by rintro _ ⟨ys, -, rfl⟩; exact (F ys).2.1⟩
  have hE1b : BddBelow E1 := ⟨0, by rintro _ ⟨ys, -, rfl⟩; exact (F ys).1⟩
  set M1 := sSup E1 with hM1def
  set m1 := sInf E1 with hm1def
  have hM1 : ∀ ys : List X, Even ys.length → oNorm δ (u 0) (c 0) s ys ≤ M1 :=
    fun ys h => le_csSup hE1a ⟨ys, h, rfl⟩
  have hm1 : ∀ ys : List X, Even ys.length → m1 ≤ oNorm δ (u 0) (c 0) s ys :=
    fun ys h => csInf_le hE1b ⟨ys, h, rfl⟩
  have hM1le : M1 ≤ u 0 (b 0) := csSup_le hE1ne (by rintro _ ⟨ys, -, rfl⟩; exact (F ys).2.1)
  have hm1nn : 0 ≤ m1 := le_csInf hE1ne (by rintro _ ⟨ys, -, rfl⟩; exact (F ys).1)
  have hmM1 : m1 ≤ M1 := (hm1 [] (by simp)).trans (hM1 [] (by simp))
  -- player 2's discounted payoffs as proposer
  set O2 : Set ℝ := (fun ys => oNorm δ (u 1) (c 1) s ys) '' {ys | ¬Even ys.length} with hO2
  have hO2ne : O2.Nonempty := ⟨_, [b 0], by simp, rfl⟩
  have hO2a : BddAbove O2 := ⟨frontierFn G u 0, by rintro _ ⟨ys, -, rfl⟩; exact Fφ ys⟩
  have hO2b : BddBelow O2 := ⟨min 0 (c 1), by rintro _ ⟨ys, -, rfl⟩; exact (F ys).2.2.2.1⟩
  set M2 := sSup O2 with hM2def
  set m2 := sInf O2 with hm2def
  have hM2 : ∀ ys : List X, ¬Even ys.length → oNorm δ (u 1) (c 1) s ys ≤ M2 :=
    fun ys h => le_csSup hO2a ⟨ys, h, rfl⟩
  have hm2 : ∀ ys : List X, ¬Even ys.length → m2 ≤ oNorm δ (u 1) (c 1) s ys :=
    fun ys h => csInf_le hO2b ⟨ys, h, rfl⟩
  have hmM2 : m2 ≤ M2 := (hm2 [b 0] (by simp)).trans (hM2 [b 0] (by simp))
  -- (123.2): `φ(δ M₁) ≤ m₂`
  have hδM1 : δ * M1 ∈ Set.Icc 0 (u 0 (b 0)) :=
    ⟨mul_nonneg hδ0.le (hm1nn.trans hmM1),
      (mul_le_of_le_one_left (hm1nn.trans hmM1) hδ1.le).trans hM1le⟩
  have hδM1lt : δ * M1 < u 0 (b 0) := by nlinarith
  have hφδM1 : 0 < frontierFn G u (δ * M1) := by
    have := P2 hδM1 hBmem hδM1lt
    rwa [hφB] at this
  have h1 : ∀ ys : List X, ¬Even ys.length →
      frontierFn G u (δ * M1) ≤ oNorm δ (u 1) (c 1) s ys := by
    intro ys hys
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨hp, hr, -, -⟩ := odd_facts (b 0) (b 0) hys
    have hmx : max (oNorm δ (u 1) (c 1) s ys) 0 < frontierFn G u (δ * M1) := max_lt hlt hφδM1
    have hmx1 := le_max_left (oNorm δ (u 1) (c 1) s ys) 0
    have hmx2 := le_max_right (oNorm δ (u 1) (c 1) s ys) 0
    obtain ⟨a, ha, hφa⟩ := intermediate_value_Icc' hδM1lt.le
      (Pc.mono (Set.Icc_subset_Icc hδM1.1 le_rfl))
      (⟨by rw [hφB]; linarith, by linarith⟩ :
        (max (oNorm δ (u 1) (c 1) s ys) 0 + frontierFn G u (δ * M1)) / 2 ∈
          Set.Icc (frontierFn G u (u 0 (b 0))) (frontierFn G u (δ * M1)))
    have hane : δ * M1 < a := by
      rcases ha.1.lt_or_eq with h | h
      · exact h
      · rw [← h] at hφa
        linarith
    obtain ⟨y, -, hya, hφy⟩ := P1 a ⟨hδM1.1.trans ha.1, ha.2⟩
    have hrej : δ * oNorm δ (u 0) (c 0) s (ys ++ [y]) < u 0 y := by
      have := hM1 (ys ++ [y]) (hevn ys hys y)
      rw [hya]
      nlinarith
    have hlow := optg_lower hδ0 hs ys y hp hr hrej (fun hS => absurd hS hys)
    rw [← hφy, hφa] at hlow
    linarith
  have hm2lb : frontierFn G u (δ * M1) ≤ m2 :=
    le_csInf hO2ne (by rintro _ ⟨ys, h, rfl⟩; exact h1 ys h)
  -- (124.1) with the floor: `max(c₂, δ m₂) ≤ φ(M₁)`
  have hfl : ∀ ys : List X, Even ys.length →
      c 1 ≤ oNorm δ (u 1) (c 1) s ys ∧ δ * m2 ≤ oNorm δ (u 1) (c 1) s ys := by
    intro ys h
    obtain ⟨-, hr, -, -⟩ := even_facts (b 0) (b 0) h
    obtain ⟨x, hx1, hx2⟩ := optg_floor hδ0 hs ys (b 0) hr
    exact ⟨hx2 h, (mul_le_mul_of_nonneg_left (hm2 _ (hodd ys h x)) hδ0.le).trans hx1⟩
  have h2 : max (c 1) (δ * m2) ≤ frontierFn G u M1 := by
    by_contra hlt
    rw [not_le] at hlt
    have hL : ∀ ys, Even ys.length →
        max (c 1) (δ * m2) ≤ frontierFn G u (oNorm δ (u 0) (c 0) s ys) := fun ys h =>
      (max_le (hfl ys h).1 (hfl ys h).2).trans (F ys).2.2.1
    have hL0 : max (c 1) (δ * m2) ≤ frontierFn G u 0 :=
      (hL [] (by simp)).trans (P2.antitoneOn h0mem (Fm []) (Fm []).1)
    obtain ⟨e, he, hφe⟩ := intermediate_value_Icc' (hm1nn.trans hmM1)
      (Pc.mono (Set.Icc_subset_Icc le_rfl hM1le))
      (⟨by linarith, by linarith⟩ :
        (frontierFn G u M1 + max (c 1) (δ * m2)) / 2 ∈
          Set.Icc (frontierFn G u M1) (frontierFn G u 0))
    have heM : e < M1 := by
      rcases he.2.lt_or_eq with h | h
      · exact h
      · rw [h] at hφe
        linarith
    obtain ⟨v, ⟨ys, hys, rfl⟩, hev⟩ := exists_lt_of_lt_csSup hE1ne heM
    have := P2 ⟨he.1, he.2.trans hM1le⟩ (Fm ys) hev
    have := hL ys hys
    linarith
  -- the mirror image of (123.2) with the floor: `φ(m₁) ≤ max(c₂, δ M₂)`
  have hM2nn : 0 ≤ M2 := (hφδM1.le.trans hm2lb).trans hmM2
  have h3 : frontierFn G u m1 ≤ max (c 1) (δ * M2) := by
    by_contra hlt
    rw [not_le] at hlt
    have hL0 : 0 ≤ max (c 1) (δ * M2) := (mul_nonneg hδ0.le hM2nn).trans (le_max_right _ _)
    obtain ⟨e, he, hφe⟩ := intermediate_value_Icc' (hmM1.trans hM1le)
      (Pc.mono (Set.Icc_subset_Icc hm1nn le_rfl))
      (⟨by rw [hφB]; linarith, by linarith⟩ :
        (max (c 1) (δ * M2) + frontierFn G u m1) / 2 ∈
          Set.Icc (frontierFn G u (u 0 (b 0))) (frontierFn G u m1))
    have hme : m1 < e := by
      rcases he.1.lt_or_eq with h | h
      · exact h
      · rw [← h] at hφe
        linarith
    obtain ⟨v, ⟨ys, hys, rfl⟩, hve⟩ := exists_lt_of_csInf_lt hE1ne hme
    obtain ⟨hp, hr, -, -⟩ := even_facts (b 0) (b 0) hys
    obtain ⟨x, -, hxe, hφx⟩ := P1 e ⟨hm1nn.trans he.1, he.2⟩
    have hk1 := le_max_left (c 1) (δ * M2)
    have hk2 := le_max_right (c 1) (δ * M2)
    have hrej : δ * oNorm δ (u 1) (c 1) s (ys ++ [x]) < u 1 x := by
      have := hM2 (ys ++ [x]) (hodd ys hys x)
      rw [← hφx, hφe]
      nlinarith
    have hout : ys.length ∈ evenPeriods → c 1 < u 1 x := fun _ => by
      rw [← hφx, hφe]
      linarith
    have hlow := optg_lower hδ0 hs ys x hp hr hrej hout
    rw [hxe] at hlow
    simp only at hve
    linarith
  -- the mirror image of (124.1): `M₂ ≤ φ(δ m₁)`
  have hδm1 : δ * m1 ∈ Set.Icc 0 (u 0 (b 0)) :=
    ⟨mul_nonneg hδ0.le hm1nn, (mul_le_of_le_one_left hm1nn hδ1.le).trans (hmM1.trans hM1le)⟩
  have hofl : ∀ ys : List X, ¬Even ys.length → δ * m1 ≤ oNorm δ (u 0) (c 0) s ys := by
    intro ys h
    obtain ⟨-, hr, -, -⟩ := odd_facts (b 0) (b 0) h
    obtain ⟨x, hx1, -⟩ := optg_floor hδ0 hs ys (b 0) hr
    exact (mul_le_mul_of_nonneg_left (hm1 _ (hevn ys h x)) hδ0.le).trans hx1
  have h4 : M2 ≤ frontierFn G u (δ * m1) := csSup_le hO2ne (by
    rintro _ ⟨ys, hys, rfl⟩
    exact (F ys).2.2.1.trans (P2.antitoneOn hδm1 (Fm ys) (hofl ys hys)))
  -- the fixed point
  obtain ⟨eM1, em1, eM2, em2⟩ := shakedSutton_floor hB hδ0 hδ1 P2 Pc hφB hw.le huniq hm1nn
    hmM1 hM1le hmM2 hm2lb h2 h3 h4
  have hamem : ahat ∈ Set.Icc 0 (u 0 (b 0)) := ⟨em1 ▸ hm1nn, eM1 ▸ hM1le⟩
  have hδa : δ * ahat ∈ Set.Icc 0 (u 0 (b 0)) := em1 ▸ hδm1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hv0 : oNorm δ (u 0) (c 0) s xs = ahat :=
      le_antisymm (eM1 ▸ hM1 xs h) (em1 ▸ hm1 xs h)
    have hv1 : frontierFn G u (oNorm δ (u 0) (c 0) s xs) ≤ oNorm δ (u 1) (c 1) s xs := by
      rw [hv0, ← em1]
      calc frontierFn G u m1 ≤ max (c 1) (δ * M2) := h3
        _ = max (c 1) (δ * m2) := by rw [eM2, em2]
        _ ≤ oNorm δ (u 1) (c 1) s xs := max_le (hfl xs h).1 (hfl xs h).2
    obtain ⟨x, hx, hcx, hux⟩ := (F xs).2.2.2.2 hw hv1
    exact ⟨x, hx, hux.trans hv0, hcx⟩
  · have hge : δ * ahat ≤ oNorm δ (u 0) (c 0) s xs := em1 ▸ hofl xs h
    have hp1 : oNorm δ (u 1) (c 1) s xs = frontierFn G u (δ * ahat) :=
      le_antisymm (eM2 ▸ hM2 xs h) (em2 ▸ hm2 xs h)
    have hv1 : frontierFn G u (oNorm δ (u 0) (c 0) s xs) ≤ oNorm δ (u 1) (c 1) s xs := by
      rw [hp1]
      exact P2.antitoneOn hδa (Fm xs) hge
    have hfe := (F xs).2.2.1
    rw [hp1] at hfe
    have heq : oNorm δ (u 0) (c 0) s xs = δ * ahat :=
      P2.injOn (Fm xs) hδa (le_antisymm (hv1.trans_eq hp1) hfe)
    obtain ⟨y, hy, hcy, huy⟩ := (F xs).2.2.2.2 hw hv1
    exact ⟨y, hy, huy.trans heq, hcy⟩

open Classical in
/-- The equilibrium response of the general game with an outside option for player 2 (O&R,
§7.4.3, p. 128): in even periods player 2 accepts `y` iff `u₂(y) ≥ u₂(x̂)`, and otherwise opts
out iff his outside option `c₂` exceeds the value `δ u₂(ŷ)` of rejecting; in odd periods player 1
accepts `y` iff `u₁(y) ≥ u₁(ŷ)`. -/
noncomputable def optgResp (δ : ℝ) (u : Fin 2 → X → ℝ) (c : Fin 2 → ℝ) (xhat yhat : X)
    (xs : List X) (y : X) : Option Bool :=
  if Even xs.length then
    (if u 1 xhat ≤ u 1 y then some true else if δ * u 1 yhat < c 1 then none else some false)
  else (if u 0 yhat ≤ u 0 y then some true else some false)

/-- The equilibrium choice after a history: the proposal `x̂` (even periods) or `ŷ` (odd), and
the response `optgResp`. -/
noncomputable def optgChoice (δ : ℝ) (u : Fin 2 → X → ℝ) (c : Fin 2 → ℝ) (xhat yhat : X)
    (h : List (X ⊕ Option Bool)) : X ⊕ Option Bool :=
  if Even h.length then Sum.inl (eqProposal xhat yhat (h.length / 2))
  else Sum.inr (optgResp δ u c xhat yhat (oproposals h).dropLast ((oproposals h).getLastD xhat))

omit [TopologicalSpace X] in
theorem optgChoice_rounds (δ : ℝ) (u : Fin 2 → X → ℝ) (c : Fin 2 → ℝ) (xhat yhat : X)
    (xs : List X) :
    optgChoice δ u c xhat yhat (orounds xs) = Sum.inl (eqProposal xhat yhat xs.length) := by
  simp [optgChoice]

omit [TopologicalSpace X] in
theorem optgChoice_propose (δ : ℝ) (u : Fin 2 → X → ℝ) (c : Fin 2 → ℝ) (xhat yhat : X)
    (xs : List X) (y : X) :
    optgChoice δ u c xhat yhat (orounds xs ++ [Sum.inl y]) =
      Sum.inr (optgResp δ u c xhat yhat xs y) := by
  have h2 : (2 * xs.length + 1) / 2 = xs.length := by omega
  simp [optgChoice, oproposals_rounds_propose]

omit [TopologicalSpace X] in
theorem optgChoice_mem (δ : ℝ) (u : Fin 2 → X → ℝ) (c : Fin 2 → ℝ) (xhat yhat : X)
    {h : List (X ⊕ Option Bool)} (hh : (optForm X evenPeriods).IsNonterminal h) :
    h ++ [optgChoice δ u c xhat yhat h] ∈ (optForm X evenPeriods).H := by
  have : Nonempty X := ⟨xhat⟩
  rcases optForm_isNonterminal_cases evenPeriods hh with ⟨xs, rfl⟩ | ⟨xs, y, rfl⟩
  · rw [optgChoice_rounds]
    exact orounds_propose_mem _ xs _
  · rw [optgChoice_propose, List.append_assoc]
    unfold optgResp
    split_ifs with he h1 h2 h3
    · exact orounds_respond_mem _ xs y true
    · exact orounds_out_mem he y
    · exact orounds_respond_mem _ xs y false
    · exact orounds_respond_mem _ xs y true
    · exact orounds_respond_mem _ xs y false

/-- The stationary profile of the general game with an outside option for player 2: player 1
always proposes `x̂`, player 2 always proposes `ŷ`, responses `optgResp`. -/
noncomputable def optgProfile (δ : ℝ) (u : Fin 2 → X → ℝ) (c : Fin 2 → ℝ) (xhat yhat : X) :
    Profile (optForm X evenPeriods).Strategy :=
  (optForm X evenPeriods).ofChoiceProfile (optgChoice δ u c xhat yhat)
    fun _ hh => optgChoice_mem δ u c xhat yhat hh

omit [TopologicalSpace X] in
theorem optgProfile_act_rounds (δ : ℝ) (u : Fin 2 → X → ℝ) (c : Fin 2 → ℝ) (xhat yhat : X)
    (xs : List X) (hn) :
    (optForm X evenPeriods).act (optgProfile δ u c xhat yhat) (orounds xs) hn =
      Sum.inl (eqProposal xhat yhat xs.length) :=
  optgChoice_rounds δ u c xhat yhat xs

omit [TopologicalSpace X] in
theorem optgProfile_act_propose (δ : ℝ) (u : Fin 2 → X → ℝ) (c : Fin 2 → ℝ) (xhat yhat : X)
    (xs : List X) (y : X) (hn) :
    (optForm X evenPeriods).act (optgProfile δ u c xhat yhat) (orounds xs ++ [Sum.inl y]) hn =
      Sum.inr (optgResp δ u c xhat yhat xs y) :=
  optgChoice_propose δ u c xhat yhat xs y

omit [TopologicalSpace X] in
/-- Under `optgProfile` every history of type I leads to the immediate acceptance of the
current equilibrium proposal. -/
theorem optgProfile_cell (δ : ℝ) (u : Fin 2 → X → ℝ) (c : Fin 2 → ℝ) (xhat yhat : X)
    (xs : List X) :
    ocell (optgProfile δ u c xhat yhat) (orounds xs) (orounds_mem _ xs) =
      some (some (eqProposal xhat yhat xs.length), xs.length) := by
  obtain ⟨x, hx, hc⟩ := ocell_rounds_eq (optgProfile δ u c xhat yhat) xs xhat
  rw [optgProfile_act_rounds, Sum.inl.injEq] at hx
  subst hx
  rw [hc]
  have hacc : optgResp δ u c xhat yhat xs (eqProposal xhat yhat xs.length) = some true := by
    unfold optgResp eqProposal
    by_cases he : Even xs.length <;> simp [he]
  rcases ocell_propose_cases (optgProfile δ u c xhat yhat) xs (eqProposal xhat yhat xs.length)
    with ⟨-, h⟩ | ⟨ha, -⟩ | ⟨ha, -⟩
  · exact h
  · rw [optgProfile_act_propose, hacc] at ha
    simp at ha
  · rw [optgProfile_act_propose, hacc] at ha
    simp at ha

/-- **Claims 7.4.g, 7.4.h** (O&R, §7.4.3, p. 128), existence: under the standing hypotheses of
Proposition 122.1 (A3 and the representation `δᵗ uᵢ` suffice here), with `(Out, t) ∼₁ D` and
`(Out, t)` worth `δᵗ c₂` to player 2, if `x̂`, `ŷ` are efficient with `u₁(ŷ) = δ u₁(x̂)`
(`(ŷ, 0) ∼₁ (x̂, 1)`) and `u₂(x̂) = max(c₂, δ u₂(ŷ))`, the stationary profile `optgProfile` is a
subgame perfect equilibrium; its outcome is `(x̂, 0)`. -/
theorem optgProfile_isSubgamePerfect (H : RubinsteinHyp G δ u b) {c : Fin 2 → ℝ}
    (hc0 : c 0 = 0) {xhat yhat : X} (hx : IsEfficient G xhat) (hy : IsEfficient G yhat)
    (hyx : u 0 yhat = δ * u 0 xhat) (hxy : u 1 xhat = max (c 1) (δ * u 1 yhat)) :
    (optPayGame evenPeriods δ u c).IsSubgamePerfect (optgProfile δ u c xhat yhat) ∧
      optOutcome ((optForm X evenPeriods).outcome (optgProfile δ u c xhat yhat)).1 =
        some (some xhat, 0) := by
  have : Nonempty X := ⟨xhat⟩
  have hδ0 := H.delta_pos
  have hδ1 := H.delta_lt_one
  have nn : ∀ i z, 0 ≤ u i z := fun i z => u_nonneg hδ1 H.rep i z
  have a0 := nn 0 xhat
  have a1 := nn 1 yhat
  have kmax1 := le_max_left (c 1) (δ * u 1 yhat)
  have kmax2 := le_max_right (c 1) (δ * u 1 yhat)
  rw [← hxy] at kmax1 kmax2
  have kx : δ * u 0 yhat ≤ u 0 xhat := by
    rw [hyx]
    nlinarith [mul_le_mul_of_nonneg_right (show δ * δ ≤ 1 by nlinarith) a0]
  have hyv : u 1 xhat ≤ u 1 yhat := by
    by_contra hlt
    rw [not_le] at hlt
    have hne : xhat ≠ yhat := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
    exact H.a3.false_of_le H.rep hy hne (by rw [hyx]; nlinarith) hlt.le
  have ky : δ * u 1 xhat ≤ u 1 yhat := by nlinarith [nn 1 xhat]
  have eff1 : ∀ z, u 1 xhat ≤ u 1 z → u 0 z ≤ u 0 xhat := by
    intro z h1
    by_contra hlt
    rw [not_le] at hlt
    have hne : z ≠ xhat := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
    exact H.a3.false_of_le H.rep hx hne hlt.le h1
  have eff2 : ∀ z, u 0 yhat ≤ u 0 z → u 1 z ≤ u 1 yhat := by
    intro z h0
    by_contra hlt
    rw [not_le] at hlt
    have hne : z ≠ yhat := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
    exact H.a3.false_of_le H.rep hy hne h0 hlt.le
  refine ⟨?_, by
    have := optgProfile_cell δ u c xhat yhat []
    rw [show eqProposal xhat yhat ([] : List X).length = xhat by simp [eqProposal]] at this
    exact this⟩
  refine opt_isSubgamePerfect_of_cells
    (optPayGame_isContinuousAtInfinity evenPeriods hδ0 hδ1 nn _)
    (optgProfile δ u c xhat yhat) (optgResp δ u c xhat yhat)
    (fun xs => some (some (eqProposal xhat yhat xs.length), xs.length))
    (fun xs y => optgProfile_act_propose δ u c xhat yhat xs y _)
    (optgProfile_cell δ u c xhat yhat)
    (fun xs y => ?_) (fun xs y => ?_) (fun xs y => ?_) (fun xs y hS => ?_)
  all_goals
    have P := pow_pos hδ0 xs.length
  · -- the proposer
    by_cases he : Even xs.length
    · obtain ⟨hp, -, -, -⟩ := even_facts y y he
      have he1 : ¬Even (xs.length + 1) := by simpa [Nat.even_add_one] using he
      rw [hp]
      change oVal _ _ _ _ ≤ oVal _ _ _ _
      unfold optgResp
      simp only [he, ↓reduceIte, eqProposal, oVal_agree]
      split_ifs with h1 h2
      · simp only [optAfter, oVal_agree]
        exact mul_le_mul_of_nonneg_left (eff1 y h1) P.le
      · simp only [optAfter, oVal_out, hc0, mul_zero]
        exact mul_nonneg P.le a0
      · simp only [optAfter, List.length_append, List.length_singleton, he1, ↓reduceIte,
          oVal_agree, pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left kx P.le]
    · obtain ⟨hp, -, -, -⟩ := odd_facts y y he
      have he1 : Even (xs.length + 1) := by simpa [Nat.even_add_one] using he
      rw [hp]
      change oVal _ _ _ _ ≤ oVal _ _ _ _
      unfold optgResp
      simp only [he, ↓reduceIte, eqProposal, oVal_agree]
      split_ifs with h1
      · simp only [optAfter, oVal_agree]
        exact mul_le_mul_of_nonneg_left (eff2 y h1) P.le
      · simp only [optAfter, List.length_append, List.length_singleton, he1, ↓reduceIte,
          oVal_agree, pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left ky P.le]
  · -- the responder versus accepting
    by_cases he : Even xs.length
    · obtain ⟨-, hr, -, -⟩ := even_facts y y he
      have he1 : ¬Even (xs.length + 1) := by simpa [Nat.even_add_one] using he
      rw [hr]
      change oVal _ _ _ _ ≤ oVal _ _ _ _
      unfold optgResp
      simp only [he, ↓reduceIte, oVal_agree]
      split_ifs with h1 h2
      · simp only [optAfter, oVal_agree]
        exact le_rfl
      · simp only [optAfter, oVal_out]
        have hc1 : u 1 xhat = c 1 := hxy.trans (max_eq_left h2.le)
        nlinarith
      · simp only [optAfter, List.length_append, List.length_singleton, oVal_agree, pow_succ,
          eqProposal, he1, ↓reduceIte]
        have hc1 : u 1 xhat = δ * u 1 yhat := hxy.trans (max_eq_right (not_lt.mp h2))
        nlinarith
    · obtain ⟨-, hr, -, -⟩ := odd_facts y y he
      have he1 : Even (xs.length + 1) := by simpa [Nat.even_add_one] using he
      rw [hr]
      change oVal _ _ _ _ ≤ oVal _ _ _ _
      unfold optgResp
      simp only [he, ↓reduceIte, oVal_agree]
      split_ifs with h1
      · simp only [optAfter, oVal_agree]
        exact le_rfl
      · simp only [optAfter, List.length_append, List.length_singleton, oVal_agree, pow_succ,
          eqProposal, he1, ↓reduceIte]
        nlinarith
  · -- the responder versus rejecting
    by_cases he : Even xs.length
    · obtain ⟨-, hr, -, -⟩ := even_facts y y he
      have he1 : ¬Even (xs.length + 1) := by simpa [Nat.even_add_one] using he
      rw [hr]
      change oVal _ _ _ _ ≤ oVal _ _ _ _
      unfold optgResp
      simp only [he, ↓reduceIte, oVal_agree, List.length_append, List.length_singleton,
        eqProposal, he1, pow_succ]
      split_ifs with h1 h2
      · simp only [optAfter, oVal_agree]
        nlinarith
      · simp only [optAfter, oVal_out]
        nlinarith
      · simp only [optAfter, List.length_append, List.length_singleton, oVal_agree, he1,
          ↓reduceIte, pow_succ]
        exact le_rfl
    · obtain ⟨-, hr, -, -⟩ := odd_facts y y he
      have he1 : Even (xs.length + 1) := by simpa [Nat.even_add_one] using he
      rw [hr]
      change oVal _ _ _ _ ≤ oVal _ _ _ _
      unfold optgResp
      simp only [he, ↓reduceIte, oVal_agree, List.length_append, List.length_singleton,
        eqProposal, he1, pow_succ]
      split_ifs with h1
      · simp only [optAfter, oVal_agree]
        nlinarith
      · simp only [optAfter, List.length_append, List.length_singleton, oVal_agree, he1,
          ↓reduceIte, pow_succ]
        exact le_rfl
  · -- the responder versus opting out (even periods only)
    have he : Even xs.length := hS
    have he1 : ¬Even (xs.length + 1) := by simpa [Nat.even_add_one] using he
    obtain ⟨-, hr, -, -⟩ := even_facts y y he
    rw [hr]
    change oVal _ _ _ _ ≤ oVal _ _ _ _
    unfold optgResp
    simp only [he, ↓reduceIte, oVal_out]
    split_ifs with h1 h2
    · simp only [optAfter, oVal_agree]
      nlinarith
    · simp only [optAfter, oVal_out]
      exact le_rfl
    · simp only [optAfter, List.length_append, List.length_singleton, oVal_agree, eqProposal,
        he1, ↓reduceIte, pow_succ]
      nlinarith [not_lt.mp h2]

omit [TopologicalSpace X] in
/-- Preferences over `(X × T) ∪ {D} ∪ ({Out} × T)` represented by `oVal δ vᵢ cᵢ` (agreement
`(x, t)` worth `δᵗ vᵢ(x)`, `(Out, t)` worth `δᵗ cᵢ`, `D` worth `0`) give exactly the game
`optPayGame`, so every result for `optPayGame` holds for them. -/
theorem optOutGame_eq_optPayGame (S : Set ℕ)
    {pref : Fin 2 → Option (Option X × ℕ) → Option (Option X × ℕ) → Prop}
    {hpref : ∀ i, IsPreference (pref i)} {v : Fin 2 → X → ℝ} {c : Fin 2 → ℝ}
    (h : ∀ i, Represents (oVal δ (v i) (c i)) (pref i)) :
    optOutGame S pref hpref = optPayGame S δ v c := by
  have e : pref = fun i => UtilityPref (oVal δ (v i) (c i)) :=
    funext fun i => funext fun x => funext fun y => propext (h i x y)
  subst e
  rfl

/-- The equilibrium agreements from a root `â` of `φ(a) = max(c₂, δ φ(δ a))`: efficient `x̂`, `ŷ`
with `u₁(x̂) = â`, `u₁(ŷ) = δ â` and `u₂(x̂) = max(c₂, δ u₂(ŷ))`. -/
theorem optg_pair (H : RubinsteinHyp G δ u b) {c : Fin 2 → ℝ} {ahat : ℝ}
    (hamem : ahat ∈ Set.Icc 0 (u 0 (b 0)))
    (hroot : frontierFn G u ahat = max (c 1) (δ * frontierFn G u (δ * ahat))) :
    ∃ xhat yhat, IsEfficient G xhat ∧ IsEfficient G yhat ∧ u 0 xhat = ahat ∧
      u 0 yhat = δ * ahat ∧ u 1 xhat = max (c 1) (δ * u 1 yhat) := by
  obtain ⟨P1, -⟩ := H.frontier_props
  have hδa : δ * ahat ∈ Set.Icc 0 (u 0 (b 0)) :=
    ⟨mul_nonneg H.delta_pos.le hamem.1,
      (mul_le_of_le_one_left hamem.1 H.delta_lt_one.le).trans hamem.2⟩
  obtain ⟨x, hx, hxa, hφx⟩ := P1 ahat hamem
  obtain ⟨y, hy, hya, hφy⟩ := P1 _ hδa
  exact ⟨x, y, hx, hy, hxa, hya, by rw [← hφx, ← hφy]; exact hroot⟩

/-- **Claims 7.4.g, 7.4.h** (O&R, §7.4.3, pp. 128-129), both cases at once, under the standing
hypotheses of Proposition 122.1 with A4 (the unique solution `(x*, y*)` of (122.2)), player 2
able to opt out when responding, `(Out, t) ∼₁ D` (`c₁ = 0`), `(Out, t)` worth `δᵗ c₂` to
player 2 with `(b², 0) ≻₂ (Out, 0)` (`c₂ < u₂(b²)`). There are efficient `x̂`, `ŷ` with
`(ŷ, 0) ∼₁ (x̂, 1)` and `u₂(x̂) = max(c₂, δ u₂(ŷ))`; they are `(x*, y*)` if
`(Out, 0) ≾₂ (y*, 1)`, and satisfy `(x̂, 0) ∼₂ (Out, 0)` if `(Out, 0) ≻₂ (y*, 1)`; a subgame
perfect equilibrium exists (`optgProfile`); and in every one player 1 always proposes `x̂`,
which player 2 accepts, player 2 always proposes `ŷ`, which player 1 accepts, and the outcome
is `(x̂, 0)`. -/
theorem optg_spe [Nontrivial X] (H : RubinsteinHyp G δ u b) {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar)
    (huniq : ∀ x y, IsRubinsteinPair G x y → x = xstar ∧ y = ystar) {c : Fin 2 → ℝ}
    (hc0 : c 0 = 0) (hw : c 1 < u 1 (b 1)) :
    ∃ xhat yhat : X, IsEfficient G xhat ∧ IsEfficient G yhat ∧ u 0 yhat = δ * u 0 xhat ∧
      u 1 xhat = max (c 1) (δ * u 1 yhat) ∧
      (c 1 ≤ δ * u 1 ystar → xhat = xstar ∧ yhat = ystar) ∧
      (δ * u 1 ystar < c 1 → u 1 xhat = c 1 ∧ δ * u 1 yhat < c 1) ∧
      (optPayGame evenPeriods δ u c).IsSubgamePerfect (optgProfile δ u c xhat yhat) ∧
      ∀ s, (optPayGame evenPeriods δ u c).IsSubgamePerfect s →
        optOutcome ((optForm X evenPeriods).outcome s).1 = some (some xhat, 0) ∧
        ∀ xs : List X,
          (Even xs.length →
            (optForm X evenPeriods).act s (orounds xs) (isNonterminal_orounds _ xs xhat) =
              Sum.inl xhat ∧
            (optForm X evenPeriods).act s (orounds xs ++ [Sum.inl xhat])
              (isNonterminal_orounds_propose _ xs xhat) = Sum.inr (some true)) ∧
          (¬Even xs.length →
            (optForm X evenPeriods).act s (orounds xs) (isNonterminal_orounds _ xs yhat) =
              Sum.inl yhat ∧
            (optForm X evenPeriods).act s (orounds xs ++ [Sum.inl yhat])
              (isNonterminal_orounds_propose _ xs yhat) = Sum.inr (some true)) := by
  obtain ⟨-, P2, -, -, Pc, hφB, hφ0, -⟩ := H.frontier_props
  have hδ0 := H.delta_pos
  have hδ1 := H.delta_lt_one
  have hB := H.best_pos 0
  have hamem : u 0 xstar ∈ Set.Icc 0 (u 0 (b 0)) :=
    ⟨u_nonneg hδ1 H.rep 0 xstar, (H.best 0).le H.rep xstar⟩
  have e0 : δ * u 0 xstar = u 0 ystar := indiff_one_zero H.rep hp.1
  have e1 : δ * u 1 ystar = u 1 xstar := indiff_one_zero H.rep hp.2.1
  have fx : frontierFn G u (u 0 xstar) = u 1 xstar := frontierFn_eq H.a3 H.rep hp.2.2.1
  have fy : frontierFn G u (u 0 ystar) = u 1 ystar := frontierFn_eq H.a3 H.rep hp.2.2.2
  have hroot : frontierFn G u (u 0 xstar) = δ * frontierFn G u (δ * u 0 xstar) := by
    rw [e0, fx, fy, e1]
  have hw' : c 1 < frontierFn G u 0 := by rw [hφ0]; exact hw
  obtain ⟨ahat, hah, hroot', huniq', hcase1, hcase2⟩ := floor_root hB hδ0 hδ1 P2 Pc hφB hw'.le
    hamem hroot (frontierFn_fixed_unique H huniq)
  obtain ⟨xhat, yhat, hx, hy, hxa, hya, hxy⟩ := optg_pair H hah hroot'
  have hyx : u 0 yhat = δ * u 0 xhat := by rw [hya, hxa]
  refine ⟨xhat, yhat, hx, hy, hyx, hxy, fun hg => ?_, fun hh => ?_,
    (optgProfile_isSubgamePerfect H hc0 hx hy hyx hxy).1, fun s hs => ?_⟩
  · have ha : ahat = u 0 xstar := hcase1 (by rw [fx, ← e1]; exact hg)
    exact ⟨eq_of_isEfficient_of_eq H.a3 H.rep hx hp.2.2.1 0 (by rw [hxa, ha]),
      eq_of_isEfficient_of_eq H.a3 H.rep hy hp.2.2.2 0 (by rw [hya, ha, e0])⟩
  · obtain ⟨h1, h2⟩ := hcase2 (by rw [fx, ← e1]; exact hh)
    have hfx : frontierFn G u (u 0 xhat) = u 1 xhat := frontierFn_eq H.a3 H.rep hx
    have hfy : frontierFn G u (u 0 yhat) = u 1 yhat := frontierFn_eq H.a3 H.rep hy
    rw [hxa] at hfx
    rw [hya] at hfy
    exact ⟨hfx.symm.trans h1, by rw [← hfy]; exact h2⟩
  · have hE : ∀ xs : List X, Even xs.length →
        ocell s (orounds xs) (orounds_mem _ xs) = some (some xhat, xs.length) := by
      intro xs h
      obtain ⟨x, hx', hxu, hc⟩ := (optg_cells H hc0 hw' huniq' hs xs).1 h
      rwa [eq_of_isEfficient_of_eq H.a3 H.rep hx' hx 0 (hxu.trans hxa.symm)] at hc
    have hO : ∀ xs : List X, ¬Even xs.length →
        ocell s (orounds xs) (orounds_mem _ xs) = some (some yhat, xs.length) := by
      intro xs h
      obtain ⟨y, hy', hyu, hc⟩ := (optg_cells H hc0 hw' huniq' hs xs).2 h
      rwa [eq_of_isEfficient_of_eq H.a3 H.rep hy' hy 0 (hyu.trans hya.symm)] at hc
    exact ⟨hE [] (by simp), fun xs =>
      ⟨fun h => act_of_ocell_eq (hE xs h), fun h => act_of_ocell_eq (hO xs h)⟩⟩

/-- **Claim** (O&R, §7.4.3, p. 128), in general (A1-A4, the standing hypotheses of Proposition
122.1): if `(Out, 0) ≾₂ (y*, 1)` (the book's strict `≺₂` and the boundary case `∼₂`), the
ability of player 2 to opt out has no effect on the outcome. The game in which player 2 may opt
out when responding (`(Out, t) ∼₁ D`; `(Out, t)` worth `δᵗ c₂` to player 2, preferences
represented by `oVal`, see `optOutGame_eq_optPayGame`) has a subgame perfect equilibrium, and in
every one player 1 always proposes `x*`, accepted, and player 2 always proposes `y*`, accepted
(the equilibrium strategies' proposals of Proposition 122.1), so the outcome is `(x*, 0)`. -/
theorem claim_7_4_g_general [Nontrivial X] (H : RubinsteinHyp G δ u b) {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar)
    (huniq : ∀ x y, IsRubinsteinPair G x y → x = xstar ∧ y = ystar) {c : Fin 2 → ℝ}
    (hc0 : c 0 = 0)
    (hg : UtilityPref (oVal δ (u 1) (c 1)) (some (some ystar, 1)) (some (none, 0))) :
    (optPayGame evenPeriods δ u c).IsSubgamePerfect (optgProfile δ u c xstar ystar) ∧
      ∀ s, (optPayGame evenPeriods δ u c).IsSubgamePerfect s →
        optOutcome ((optForm X evenPeriods).outcome s).1 = some (some xstar, 0) ∧
        ∀ xs : List X,
          (Even xs.length →
            (optForm X evenPeriods).act s (orounds xs) (isNonterminal_orounds _ xs xstar) =
              Sum.inl xstar ∧
            (optForm X evenPeriods).act s (orounds xs ++ [Sum.inl xstar])
              (isNonterminal_orounds_propose _ xs xstar) = Sum.inr (some true)) ∧
          (¬Even xs.length →
            (optForm X evenPeriods).act s (orounds xs) (isNonterminal_orounds _ xs ystar) =
              Sum.inl ystar ∧
            (optForm X evenPeriods).act s (orounds xs ++ [Sum.inl ystar])
              (isNonterminal_orounds_propose _ xs ystar) = Sum.inr (some true)) := by
  have hg' : c 1 ≤ δ * u 1 ystar := by simpa [UtilityPref] using hg
  have hb1 := H.best_pos 1
  have hyb := (H.best 1).le H.rep ystar
  have hw : c 1 < u 1 (b 1) := by nlinarith [H.delta_lt_one, H.delta_pos]
  obtain ⟨xh, yh, -, -, -, -, hgx, -, hspe, huni⟩ := optg_spe H hp huniq hc0 hw
  obtain ⟨rfl, rfl⟩ := hgx hg'
  exact ⟨hspe, huni⟩

/-- **Claim** (O&R, §7.4.3, pp. 128-129), in general (A1-A4, the standing hypotheses of
Proposition 122.1): if `(Out, 0) ≻₂ (y*, 1)`, player 2's threat is not worthless. There are
efficient agreements `x̂` with `(x̂, 0) ∼₂ (Out, 0)` and `ŷ` with `(ŷ, 0) ∼₁ (x̂, 1)`; a subgame
perfect equilibrium exists; and in every one player 1 always proposes `x̂`, which player 2
accepts, and player 2 always proposes `ŷ`, which player 1 accepts: the outcome `(x̂, 0)` is
equivalent for player 2 to opting out. Needs, beyond the text, that player 2 strictly prefers
his best agreement `b²` to opting out (`(b², 0) ≻₂ (Out, 0)`): otherwise no `x̂` with
`(x̂, 0) ∼₂ (Out, 0)` need exist. -/
theorem claim_7_4_h_general [Nontrivial X] (H : RubinsteinHyp G δ u b) {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar)
    (huniq : ∀ x y, IsRubinsteinPair G x y → x = xstar ∧ y = ystar) {c : Fin 2 → ℝ}
    (hc0 : c 0 = 0)
    (hh : Strict (UtilityPref (oVal δ (u 1) (c 1))) (some (none, 0)) (some (some ystar, 1)))
    (hb : Strict (UtilityPref (oVal δ (u 1) (c 1))) (some (some (b 1), 0)) (some (none, 0))) :
    ∃ xhat yhat : X, IsEfficient G xhat ∧ IsEfficient G yhat ∧
      Indifferent (UtilityPref (oVal δ (u 1) (c 1))) (some (some xhat, 0)) (some (none, 0)) ∧
      Indifferent (G.pref 0) (some (yhat, 0)) (some (xhat, 1)) ∧
      (optPayGame evenPeriods δ u c).IsSubgamePerfect (optgProfile δ u c xhat yhat) ∧
      ∀ s, (optPayGame evenPeriods δ u c).IsSubgamePerfect s →
        optOutcome ((optForm X evenPeriods).outcome s).1 = some (some xhat, 0) ∧
        ∀ xs : List X,
          (Even xs.length →
            (optForm X evenPeriods).act s (orounds xs) (isNonterminal_orounds _ xs xhat) =
              Sum.inl xhat ∧
            (optForm X evenPeriods).act s (orounds xs ++ [Sum.inl xhat])
              (isNonterminal_orounds_propose _ xs xhat) = Sum.inr (some true)) ∧
          (¬Even xs.length →
            (optForm X evenPeriods).act s (orounds xs) (isNonterminal_orounds _ xs yhat) =
              Sum.inl yhat ∧
            (optForm X evenPeriods).act s (orounds xs ++ [Sum.inl yhat])
              (isNonterminal_orounds_propose _ xs yhat) = Sum.inr (some true)) := by
  have hh' : δ * u 1 ystar < c 1 := by simpa [UtilityPref] using hh.2
  have hw : c 1 < u 1 (b 1) := by simpa [UtilityPref] using hb.2
  obtain ⟨xh, yh, hx, hy, hyx, -, -, hhx, hspe, huni⟩ := optg_spe H hp huniq hc0 hw
  obtain ⟨hc1, -⟩ := hhx hh'
  refine ⟨xh, yh, hx, hy, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hspe, huni⟩
  · simp [UtilityPref, hc1]
  · simp [UtilityPref, hc1]
  · rw [H.rep 0]
    simp [hyx]
  · rw [H.rep 0]
    simp [hyx]

/-- Instances of the hypotheses of `claim_7_4_g_general` and `claim_7_4_h_general`: split-the-pie
with `δ = 1/2` and `uᵢ(x) = xᵢ` (`splitThePieHalf_rubinsteinHyp`, `x* = (2/3, 1/3)`,
`y* = (1/3, 2/3)`, unique by `splitThePieHalf_pair_unique`), so `(y*, 1)` is worth `1/3` to
player 2. With the outside option `c₂ = 1/2`, `(Out, 0) ≻₂ (y*, 1)` and `(b², 0) ≻₂ (Out, 0)`
(claim 7.4.h); with `c₂ = 0`, `(Out, 0) ≾₂ (y*, 1)` (claim 7.4.g). -/
theorem claim_7_4_gh_general_instance :
    Strict (UtilityPref (oVal (1 / 2) (pieShare 1) (ooOut (1 / 2) 1))) (some (none, 0))
        (some (some halfYstar, 1)) ∧
      Strict (UtilityPref (oVal (1 / 2) (pieShare 1) (ooOut (1 / 2) 1)))
        (some (some (pieOf 1 1), 0)) (some (none, 0)) ∧
      UtilityPref (oVal (1 / 2) (pieShare 1) (ooOut 0 1)) (some (some halfYstar, 1))
        (some (none, 0)) := by
  obtain ⟨-, hy1⟩ := pieOf_zero_apply (a := 1 / 3) (by norm_num) (by norm_num)
  have hb : (pieOf 1 1).1 1 = 1 := pieOf_apply_self 1 zero_le_one le_rfl
  simp only [Strict, UtilityPref, oVal_out, oVal_agree, ooOut_one, pieShare, halfYstar, hy1, hb]
  norm_num

end OR.BargainingGames
