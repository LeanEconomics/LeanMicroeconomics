import ORPerfectInformation.ExtensiveGame
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.PathConnected
import ORPerfectInformation.SubgamePerfect
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.IntermediateValue
import MWGWelfareBargaining.RubinsteinGame
import ORPerfectInformation.Extensions
import Mathlib.Topology.Sequences
import PreferenceProperties.GeneralContinuousRepresentation
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The bargaining game of alternating offers (O&R §7.1-7.2, pp. 117-120)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 7, opener and §7.1 "Bargaining and
Game Theory" (p. 117) and §7.2 "A Bargaining Game of Alternating Offers" (pp. 118-120, up to
Example 120.1). This module is the base of the chapter: the game is an infinite-horizon extensive
game with perfect information in project 05's framework (`ExtensiveGameForm`, `ExtensiveGame`,
`Strategy`, `outcome`, `IsSubgamePerfect` are reused by the later modules, not redefined).

## Contents

* **Actions and histories** (p. 118). Players `Fin 2` (`0` is the book's player 1, `1` is
  player 2); actions `X ⊕ Bool`: a proposal is `Sum.inl x`, "accept" `A` is `Sum.inr true`,
  "reject" `R` is `Sum.inr false`. `rounds [x⁰, …, xᵗ]` is `(x⁰, R, …, xᵗ, R)`. The finite
  histories are `IsAltHist` (proposals in even positions, responses in odd ones, `A` only last);
  `isAltHist_iff`/`claim_7_2_b` prove they are exactly the book's types I, II, III, and
  `isInfiniteHistory_altOffersForm` that the infinite histories are exactly type IV.
* **The game form** `altOffersForm X` with the player function `altPlayer` (period
  `t = length / 2`; `proposerAt t`, `responderAt t`); `claim_7_2_a` (the procedure),
  `claim_7_2_c` (action sets, terminal histories), `claim_7_2_d` (the player function as
  printed), `claim_7_2_i` (Figure 120.1).
* **Outcomes** (p. 119). `agreementOf : ActionSeq (X ⊕ Bool) → Option (X × ℕ)` maps a terminal
  history to its cell `(x, t)` (`some (x, t)`) or `D` (`none`); `claim_7_2_e` proves the
  partition. `altOffersExtGame pref hpref` is the `ExtensiveGame` whose preferences over
  terminal histories are induced (OR1 `consequencePref`) by relations over `Option (X × ℕ)`;
  `claim_7_2_e_indifferent`.
* **Conditions on preferences** (p. 119). `IsBargainingPref r` bundles the preference-relation
  property and the four conditions C1 (no agreement worse than `D`), C2 (time is valuable),
  C3 (stationarity), C4 (continuity) as explicit fields.
* **Representations** (p. 119). `discVal δ u` (`δᵗ u(x)`, `D ↦ 0`); `IsDiscountedRep` (the
  book's representation on `X × T`) and `IsDiscountedRepD` (extended to `D` with value `0`).
  `claim_7_2_f` proves that a continuous nonnegative `u` with `0 < δ < 1` gives C1-C4;
  `nonneg_of_isDiscountedRep` (C2 forces `u ≥ 0`), `isDiscountedRepD_of_isDiscountedRep`
  (extension to `D` when `D ∼ᵢ (x₀, 0)`), `claim_7_2_g`, `claim_7_2_g_disagreement` (rescaling
  `εᵗ uᵢ^{ln ε / ln δ}`), `claim_7_2_h` (every discount factor occurs).
* **The game `⟨X, (≿ᵢ)⟩`** (p. 120): `AlternatingOffersGame X` (preferences satisfying C1-C4)
  and `AlternatingOffersGame.toExtensiveGame`; `claim_7_2_j`.
* **Example 120.1** (split-the-pie): `pieSet`, `Pie` (compact and connected:
  `isCompact_pieSet`, `isConnected_pieSet`), `pieOf i a` (share `a` to `i`),
  `IsSplitThePiePref`, `splitPiePref δ w i` (`δᵗ w(xᵢ)`), `example_120_1` (C1-C4 and the
  split-the-pie properties), `example_120_1_rep` (every `δᵗ u` representation has the form
  `w(xᵢ)` with `w` increasing, continuous, `w(0) = 0`), `splitThePieGame`, and the instances
  `splitPiePref_half_id`, `splitThePieHalf`.

## Departures

* The book takes `X` to be a compact connected subset of a Euclidean space. Here `X` is any
  topological space (needed only for C4); compactness and connectedness are hypotheses of the
  results that use them, and `Nonempty X` (part of connectedness) is assumed where a type I
  history must be nonterminal.
* Fishburn and Rubinstein's representation theorem (C1-C4 imply a representation `δᵗ uᵢ(x)` for
  every `δ ∈ (0, 1)`) is false as printed; the counterexample and the corrected theorems are in
  `FishburnRubinstein*`. Here it is used as a hypothesis (`IsDiscountedRep`/`IsDiscountedRepD`),
  and its converse is `claim_7_2_f`.
* The rescaling claim needs `uᵢ ≥ 0` (for real powers); it follows from C2
  (`nonneg_of_isDiscountedRep`).
* In Example 120.1 "increasing" is read on `[0, 1]` (`StrictMonoOn`), and continuity likewise.
-/

namespace OR.BargainingGames

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation Filter Topology

variable {X : Type*}

/-! ### §7.2: histories (p. 118) -/

/-- The rounds `(x⁰, R, x¹, R, …, xᵗ, R)` of rejected proposals `[x⁰, …, xᵗ]` (O&R, §7.2,
p. 118): a proposal is `Sum.inl x`, "accept" `A` is `Sum.inr true` and "reject" `R` is
`Sum.inr false`. `rounds []` is the initial history `∅`. -/
def rounds : List X → List (X ⊕ Bool)
  | [] => []
  | x :: xs => Sum.inl x :: Sum.inr false :: rounds xs

@[simp] theorem rounds_nil : rounds ([] : List X) = [] := rfl

@[simp] theorem rounds_cons (x : X) (xs : List X) :
    rounds (x :: xs) = Sum.inl x :: Sum.inr false :: rounds xs := rfl

@[simp] theorem length_rounds (xs : List X) : (rounds xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [rounds_cons, List.length_cons, ih]; ring

theorem rounds_append (xs ys : List X) : rounds (xs ++ ys) = rounds xs ++ rounds ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem rounds_concat (xs : List X) (x : X) :
    rounds (xs ++ [x]) = rounds xs ++ [Sum.inl x, Sum.inr false] := by
  simp [rounds_append]

/-- The histories of the bargaining game of alternating offers (O&R, §7.2, p. 118), described
position by position: the entries in even positions are proposals, those in odd positions are
responses, and an acceptance `A` can only be the last entry. `isAltHist_iff` proves that these
are exactly the book's histories of types I, II and III. -/
def IsAltHist (h : List (X ⊕ Bool)) : Prop :=
  ∀ k (hk : k < h.length), (Even k ↔ h[k].isLeft = true) ∧
    (h[k] = Sum.inr true → k + 1 = h.length)

theorem isAltHist_nil : IsAltHist ([] : List (X ⊕ Bool)) := fun _ hk => absurd hk (by simp)

theorem isAltHist_single (x : X) : IsAltHist [(Sum.inl x : X ⊕ Bool)] := by
  intro k hk
  simp only [List.length_singleton, Nat.lt_one_iff] at hk
  subst hk
  simp

theorem isAltHist_pair (x : X) (b : Bool) : IsAltHist [Sum.inl x, Sum.inr b] := by
  intro k hk
  simp only [List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ => simp
  | 1, _ => simp

/-- Prepending a rejected proposal: `(x, R, h)` is a history iff `h` is one. -/
theorem isAltHist_cons_cons (x : X) (h : List (X ⊕ Bool)) :
    IsAltHist (Sum.inl x :: Sum.inr false :: h) ↔ IsAltHist h := by
  constructor
  · intro H k hk
    obtain ⟨h1, h2⟩ := H (k + 2) (by simp; omega)
    simp only [List.getElem_cons_succ] at h1 h2
    refine ⟨by rw [← h1]; simp [Nat.even_add], fun e => ?_⟩
    have := h2 e
    simp only [List.length_cons] at this
    omega
  · intro H k hk
    match k, hk with
    | 0, _ => simp
    | 1, _ => simp
    | k + 2, hk =>
      simp only [List.length_cons] at hk
      obtain ⟨h1, h2⟩ := H k (by omega)
      simp only [List.getElem_cons_succ, List.length_cons]
      refine ⟨by rw [← h1]; simp [Nat.even_add], fun e => ?_⟩
      have := h2 e
      omega

theorem not_isAltHist_inr (b : Bool) (h : List (X ⊕ Bool)) : ¬IsAltHist (Sum.inr b :: h) := by
  intro H
  have := (H 0 (by simp)).1
  simp at this

theorem not_isAltHist_inl_inl (x y : X) (h : List (X ⊕ Bool)) :
    ¬IsAltHist (Sum.inl x :: Sum.inl y :: h) := by
  intro H
  have := (H 1 (by simp)).1
  simp at this

theorem eq_nil_of_isAltHist_accept (x : X) (h : List (X ⊕ Bool))
    (H : IsAltHist (Sum.inl x :: Sum.inr true :: h)) : h = [] := by
  have := (H 1 (by simp)).2 rfl
  simp only [List.length_cons] at this
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- Every history is of type I, II or III (O&R, §7.2, p. 118). -/
theorem isAltHist_cases : ∀ h : List (X ⊕ Bool), IsAltHist h →
    (∃ xs, h = rounds xs) ∨ (∃ xs x, h = rounds xs ++ [Sum.inl x]) ∨
      ∃ xs x, h = rounds xs ++ [Sum.inl x, Sum.inr true]
  | [], _ => Or.inl ⟨[], rfl⟩
  | [Sum.inl x], _ => Or.inr (Or.inl ⟨[], x, rfl⟩)
  | Sum.inr b :: h, H => absurd H (not_isAltHist_inr b h)
  | Sum.inl x :: Sum.inl y :: h, H => absurd H (not_isAltHist_inl_inl x y h)
  | Sum.inl x :: Sum.inr true :: h, H => by
    rw [eq_nil_of_isAltHist_accept x h H]
    exact Or.inr (Or.inr ⟨[], x, rfl⟩)
  | Sum.inl x :: Sum.inr false :: h, H => by
    rcases isAltHist_cases h ((isAltHist_cons_cons x h).mp H) with
      ⟨xs, rfl⟩ | ⟨xs, y, rfl⟩ | ⟨xs, y, rfl⟩
    · exact Or.inl ⟨x :: xs, rfl⟩
    · exact Or.inr (Or.inl ⟨x :: xs, y, rfl⟩)
    · exact Or.inr (Or.inr ⟨x :: xs, y, rfl⟩)

theorem isAltHist_rounds_append (xs : List X) {h : List (X ⊕ Bool)} (H : IsAltHist h) :
    IsAltHist (rounds xs ++ h) := by
  induction xs with
  | nil => simpa using H
  | cons x xs ih => simpa [isAltHist_cons_cons] using ih

/-- **Claim** (O&R, §7.2, p. 118), the histories: the finite histories are exactly the
sequences of type I (`∅` or `(x⁰, R, …, xᵗ, R)`), type II (`(x⁰, R, …, xᵗ)`) and type III
(`(x⁰, R, …, xᵗ, A)`). -/
theorem isAltHist_iff (h : List (X ⊕ Bool)) :
    IsAltHist h ↔ (∃ xs, h = rounds xs) ∨ (∃ xs x, h = rounds xs ++ [Sum.inl x]) ∨
      ∃ xs x, h = rounds xs ++ [Sum.inl x, Sum.inr true] := by
  refine ⟨isAltHist_cases h, ?_⟩
  rintro (⟨xs, rfl⟩ | ⟨xs, x, rfl⟩ | ⟨xs, x, rfl⟩)
  · simpa using isAltHist_rounds_append xs isAltHist_nil
  · exact isAltHist_rounds_append xs (isAltHist_single x)
  · exact isAltHist_rounds_append xs (isAltHist_pair x true)

/-! ### §7.2: the game form (pp. 118-119) -/

/-- The proposer in period `t`: player 1 (`0`) in even periods, player 2 (`1`) in odd periods
(O&R, §7.2, p. 118). -/
def proposerAt (t : ℕ) : Fin 2 := if Even t then 0 else 1

/-- The responder in period `t`: player 2 (`1`) in even periods, player 1 (`0`) in odd ones. -/
def responderAt (t : ℕ) : Fin 2 := if Even t then 1 else 0

/-- The player function (O&R, §7.2, p. 119): after a history of even length `2t` (type I, the
start of period `t`) the proposer of period `t` moves; after a history of odd length `2t + 1`
(type II, a proposal in period `t`) the responder of period `t` moves. -/
def altPlayer (h : List (X ⊕ Bool)) : Fin 2 :=
  if Even h.length then proposerAt (h.length / 2) else responderAt (h.length / 2)

/-- **Claim** (O&R, §7.2, p. 118). The extensive game form `⟨N, H, P⟩` of a bargaining game of
alternating offers with agreements `X`: players `Fin 2` (`0` is the book's player 1, `1` is
player 2), actions `X ⊕ Bool` (proposals `Sum.inl x`, `A = Sum.inr true`,
`R = Sum.inr false`), histories `IsAltHist`, player function `altPlayer`. The infinite
histories (type IV) are project 05's `IsInfiniteHistory` (`isInfiniteHistory_altOffersForm`). -/
def altOffersForm (X : Type*) : ExtensiveGameForm (Fin 2) (X ⊕ Bool) where
  H := {h | IsAltHist h}
  nil_mem := isAltHist_nil
  mem_of_append_mem h h' hm k hk := by
    have hk' : k < (h ++ h').length := by simp only [List.length_append]; omega
    obtain ⟨h1, h2⟩ := hm k hk'
    rw [List.getElem_append_left hk] at h1 h2
    refine ⟨h1, fun e => ?_⟩
    have := h2 e
    simp only [List.length_append] at this
    omega
  player := altPlayer

theorem mem_altOffersForm_H {h : List (X ⊕ Bool)} : h ∈ (altOffersForm X).H ↔ IsAltHist h :=
  Iff.rfl

@[simp] theorem altOffersForm_player (h : List (X ⊕ Bool)) :
    (altOffersForm X).player h = altPlayer h := rfl

/-- **Claim** (O&R, §7.2, p. 118), the histories of type I, II, III: `isAltHist_iff` for the
game form. -/
theorem claim_7_2_b (h : List (X ⊕ Bool)) :
    h ∈ (altOffersForm X).H ↔ (∃ xs, h = rounds xs) ∨ (∃ xs x, h = rounds xs ++ [Sum.inl x]) ∨
      ∃ xs x, h = rounds xs ++ [Sum.inl x, Sum.inr true] :=
  isAltHist_iff h

theorem rounds_mem (xs : List X) : rounds xs ∈ (altOffersForm X).H :=
  mem_altOffersForm_H.mpr (by simpa using isAltHist_rounds_append xs isAltHist_nil)

theorem rounds_propose_mem (xs : List X) (x : X) :
    rounds xs ++ [Sum.inl x] ∈ (altOffersForm X).H :=
  isAltHist_rounds_append xs (isAltHist_single x)

theorem rounds_respond_mem (xs : List X) (x : X) (b : Bool) :
    rounds xs ++ [Sum.inl x, Sum.inr b] ∈ (altOffersForm X).H :=
  isAltHist_rounds_append xs (isAltHist_pair x b)

/-- After a history of type I the mover chooses a member of `X` (O&R, §7.2, p. 119). -/
theorem actionSet_rounds (xs : List X) :
    (altOffersForm X).actionSet (rounds xs) = Set.range Sum.inl := by
  ext a
  rw [ExtensiveGameForm.mem_actionSet]
  rcases a with y | b
  · simpa using rounds_propose_mem xs y
  · simp only [Set.mem_range, reduceCtorEq, exists_false, iff_false]
    intro H
    have := (H (rounds xs).length (by simp)).1
    simp at this

/-- After a history of type II the mover chooses a member of `{A, R}` (O&R, §7.2, p. 119). -/
theorem actionSet_rounds_propose (xs : List X) (x : X) :
    (altOffersForm X).actionSet (rounds xs ++ [Sum.inl x]) = Set.range Sum.inr := by
  ext a
  rw [ExtensiveGameForm.mem_actionSet]
  rcases a with y | b
  · simp only [Set.mem_range, reduceCtorEq, exists_false, iff_false]
    intro H
    have := (H ((rounds xs).length + 1) (by simp)).1
    simp [List.getElem_append_right] at this
  · simpa using rounds_respond_mem xs x b

/-- Histories of type III are terminal (O&R, §7.2, p. 119). -/
theorem isFiniteTerminal_accept (xs : List X) (x : X) :
    (altOffersForm X).IsFiniteTerminal (rounds xs ++ [Sum.inl x, Sum.inr true]) := by
  refine ⟨rounds_respond_mem xs x true, fun a H => ?_⟩
  have := (H ((rounds xs).length + 1) (by simp)).2 (by simp [List.getElem_append_right])
  simp at this

/-- Histories of types I and II are nonterminal (when there is at least one agreement). -/
theorem isNonterminal_rounds [Nonempty X] (xs : List X) :
    (altOffersForm X).IsNonterminal (rounds xs) :=
  ⟨rounds_mem xs, Sum.inl (Classical.arbitrary X), rounds_propose_mem xs _⟩

theorem isNonterminal_rounds_propose (xs : List X) (x : X) :
    (altOffersForm X).IsNonterminal (rounds xs ++ [Sum.inl x]) :=
  ⟨rounds_propose_mem xs x, Sum.inr true, by simpa using rounds_respond_mem xs x true⟩

/-- The terminal finite histories are exactly those of type III (O&R, §7.2, p. 119). The
hypothesis `Nonempty X` is part of the book's assumption that `X` is connected. -/
theorem isFiniteTerminal_iff [Nonempty X] (h : List (X ⊕ Bool)) :
    (altOffersForm X).IsFiniteTerminal h ↔ ∃ xs x, h = rounds xs ++ [Sum.inl x, Sum.inr true] := by
  constructor
  · intro ht
    rcases isAltHist_cases h ht.1 with ⟨xs, rfl⟩ | ⟨xs, x, rfl⟩ | hIII
    · obtain ⟨a, ha⟩ := (isNonterminal_rounds xs).2
      exact absurd ha (ht.2 a)
    · obtain ⟨a, ha⟩ := (isNonterminal_rounds_propose xs x).2
      exact absurd ha (ht.2 a)
    · exact hIII
  · rintro ⟨xs, x, rfl⟩
    exact isFiniteTerminal_accept xs x

/-- The nonterminal histories are exactly those of types I and II (O&R, §7.2, p. 119). -/
theorem isNonterminal_iff [Nonempty X] (h : List (X ⊕ Bool)) :
    (altOffersForm X).IsNonterminal h ↔
      (∃ xs, h = rounds xs) ∨ ∃ xs x, h = rounds xs ++ [Sum.inl x] := by
  constructor
  · intro hn
    rcases isAltHist_cases h hn.1 with hI | hII | ⟨xs, x, rfl⟩
    · exact Or.inl hI
    · exact Or.inr hII
    · obtain ⟨a, ha⟩ := hn.2
      exact absurd ha ((isFiniteTerminal_accept xs x).2 a)
  · rintro (⟨xs, rfl⟩ | ⟨xs, x, rfl⟩)
    · exact isNonterminal_rounds xs
    · exact isNonterminal_rounds_propose xs x

theorem getElem_seqPrefix' (z : ℕ → X ⊕ Bool) {n k : ℕ} (hk : k < (seqPrefix z n).length) :
    (seqPrefix z n)[k] = z k := by
  simp [seqPrefix]

/-- The infinite histories are exactly the sequences of type IV, `(x⁰, R, x¹, R, …)`
(O&R, §7.2, p. 118): proposals in the even positions and rejections in the odd ones. -/
theorem isInfiniteHistory_altOffersForm (z : ℕ → X ⊕ Bool) :
    (altOffersForm X).IsInfiniteHistory z ↔
      ∀ n, (z (2 * n)).isLeft = true ∧ z (2 * n + 1) = Sum.inr false := by
  constructor
  · intro H n
    have hm := H (2 * n + 3)
    have h0 := (hm (2 * n) (by simp only [length_seqPrefix]; omega)).1
    have h1 := hm (2 * n + 1) (by simp only [length_seqPrefix]; omega)
    simp only [getElem_seqPrefix', length_seqPrefix] at h0 h1
    refine ⟨h0.mp (by simp), ?_⟩
    have hodd : (z (2 * n + 1)).isLeft = false := by
      have := h1.1
      simp only [Nat.even_add_one, even_two_mul, not_true_eq_false, false_iff] at this
      simpa using this
    rcases hz : z (2 * n + 1) with y | b
    · simp [hz] at hodd
    · cases b
      · rfl
      · have := h1.2 hz
        omega
  · intro H m k hk
    simp only [getElem_seqPrefix', length_seqPrefix] at hk ⊢
    rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
    · obtain ⟨h0, -⟩ := H n
      refine ⟨by simp [h0], fun e => ?_⟩
      simp [e] at h0
    · obtain ⟨-, h1⟩ := H n
      rw [h1]
      simp

/-- **Claim** (O&R, §7.2, p. 119). After a history of type I the mover chooses a member of `X`,
after a history of type II a member of `{A, R}`; histories of type III and IV are terminal,
those of type III finite and those of type IV infinite. -/
theorem claim_7_2_c [Nonempty X] :
    (∀ xs : List X, (altOffersForm X).actionSet (rounds xs) = Set.range Sum.inl) ∧
    (∀ (xs : List X) (x : X),
      (altOffersForm X).actionSet (rounds xs ++ [Sum.inl x]) = Set.range Sum.inr) ∧
    (∀ h, (altOffersForm X).IsFiniteTerminal h ↔
      ∃ xs x, h = rounds xs ++ [Sum.inl x, Sum.inr true]) ∧
    (∀ z, (altOffersForm X).IsInfiniteHistory z →
      (altOffersForm X).IsTerminal (Sum.inr z)) :=
  ⟨actionSet_rounds, actionSet_rounds_propose, isFiniteTerminal_iff, fun _ hz => hz⟩

/-! ### The player function (p. 119) -/

theorem altPlayer_rounds (xs : List X) : altPlayer (rounds xs) = proposerAt xs.length := by
  simp [altPlayer]

theorem altPlayer_rounds_propose (xs : List X) (x : X) :
    altPlayer (rounds xs ++ [Sum.inl x]) = responderAt xs.length := by
  have h2 : (2 * xs.length + 1) / 2 = xs.length := by omega
  simp [altPlayer, h2]

/-- **Claim** (O&R, §7.2, p. 119), the player function: `P(h) = 1` if `h` is empty or of type I
or II with `t` odd, and `P(h) = 2` if `h` is of type I or II with `t` even. Here the book's
player 1 is `0` and player 2 is `1`; the type I history `(x⁰, R, …, xᵗ, R)` is
`rounds (xs ++ [x])` and the type II history `(x⁰, R, …, xᵗ)` is `rounds xs ++ [Sum.inl x]`,
both with `t = xs.length`. -/
theorem claim_7_2_d :
    (altOffersForm X).player [] = 0 ∧
    (∀ (xs : List X) (x : X),
      (altOffersForm X).player (rounds (xs ++ [x])) = if Odd xs.length then 0 else 1) ∧
    ∀ (xs : List X) (x : X),
      (altOffersForm X).player (rounds xs ++ [Sum.inl x]) = if Odd xs.length then 0 else 1 := by
  refine ⟨by simp [altPlayer, proposerAt], fun xs x => ?_, fun xs x => ?_⟩
  · rw [altOffersForm_player, altPlayer_rounds, proposerAt]
    simp [Nat.even_add_one]
  · rw [altOffersForm_player, altPlayer_rounds_propose, responderAt]
    rcases Nat.even_or_odd xs.length with h | h
    · simp [h, Nat.not_odd_iff_even.mpr h]
    · simp [h, Nat.not_even_iff_odd.mpr h]

/-- **Claim** (O&R, §7.2, p. 118), the procedure: in period `t` (after `t` rejected proposals)
the proposer of period `t` (player 1 in even periods, player 2 in odd ones) proposes any member
of `X` (a rejection places no restriction on later offers), the other player accepts or
rejects, acceptance ends the game, and there is no bound on the number of rounds (every
sequence of rejected proposals is a history). -/
theorem claim_7_2_a [Nonempty X] :
    (∀ xs : List X, (altOffersForm X).player (rounds xs) = proposerAt xs.length) ∧
    (∀ (xs : List X) (x : X),
      (altOffersForm X).player (rounds xs ++ [Sum.inl x]) = responderAt xs.length) ∧
    (∀ t, proposerAt t = 0 ↔ Even t) ∧ (∀ t, responderAt t ≠ proposerAt t) ∧
    (∀ xs : List X, (altOffersForm X).actionSet (rounds xs) = Set.range Sum.inl) ∧
    (∀ (xs : List X) (x : X),
      (altOffersForm X).IsFiniteTerminal (rounds xs ++ [Sum.inl x, Sum.inr true])) ∧
    ∀ xs : List X, (altOffersForm X).IsNonterminal (rounds xs) := by
  refine ⟨altPlayer_rounds, altPlayer_rounds_propose, fun t => ?_, fun t => ?_,
    actionSet_rounds, isFiniteTerminal_accept, isNonterminal_rounds⟩
  · by_cases h : Even t <;> simp [proposerAt, h]
  · by_cases h : Even t <;> simp [proposerAt, responderAt, h]

/-! ### Outcomes: the partition of the terminal histories (p. 119) -/

/-- The member of the partition `(X × T) ∪ {D}` containing a terminal history (O&R, §7.2,
p. 119): `some (x, t)` for the type III history `(x⁰, R, …, xᵗ, A)` with `xᵗ = x`, and `none`
(the disagreement event `D`) for the infinite histories. Off the terminal histories the value
is irrelevant. -/
def agreementOf : ActionSeq (X ⊕ Bool) → Option (X × ℕ)
  | Sum.inl h =>
    match h.reverse with
    | Sum.inr true :: Sum.inl x :: _ => some (x, h.length / 2 - 1)
    | _ => none
  | Sum.inr _ => none

theorem agreementOf_accept (xs : List X) (x : X) :
    agreementOf (Sum.inl (rounds xs ++ [Sum.inl x, Sum.inr true])) = some (x, xs.length) := by
  simp [agreementOf]

@[simp] theorem agreementOf_inr (z : ℕ → X ⊕ Bool) : agreementOf (Sum.inr z) = none := rfl

/-- **Claim** (O&R, §7.2, p. 119), the partition of the terminal histories: a terminal history
lies in the cell `(x, t)` iff it is a type III history `(x⁰, R, …, xᵗ, A)` with `xᵗ = x`, and in
the cell `D` iff it is infinite (type IV). -/
theorem claim_7_2_e [Nonempty X] (z : (altOffersForm X).Terminal) :
    (∀ x t, agreementOf z.1 = some (x, t) ↔
      ∃ xs : List X, xs.length = t ∧ z.1 = Sum.inl (rounds xs ++ [Sum.inl x, Sum.inr true])) ∧
    (agreementOf z.1 = none ↔ ∃ y, z.1 = Sum.inr y) := by
  obtain ⟨z, hz⟩ := z
  rcases z with h | y
  · obtain ⟨xs, x, rfl⟩ := (isFiniteTerminal_iff h).mp hz
    refine ⟨fun x' t => ?_, ?_⟩
    · rw [agreementOf_accept]
      constructor
      · intro e
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨xs, rfl, rfl⟩
      · rintro ⟨xs', rfl, e⟩
        simp only [Sum.inl.injEq] at e
        have hl := congrArg List.length e
        simp only [List.length_append, length_rounds, List.length_cons, List.length_nil] at hl
        have hxs : rounds xs = rounds xs' := List.append_inj_left e (by simp; omega)
        have hx := List.append_inj_right e (by simp; omega)
        simp only [List.cons.injEq, Sum.inl.injEq, and_true] at hx
        subst hx
        have : xs.length = xs'.length := by omega
        rw [this]
    · simp [agreementOf_accept]
  · simp

/-! ### The extensive game (p. 119) -/

/-- The extensive game with perfect information `⟨N, H, P, (≿ᵢ)⟩` of §7.2 (O&R, p. 119): the
form `altOffersForm X`, and preferences over terminal histories induced (O&R1's
`consequencePref`) from preference relations `pref i` over `(X × T) ∪ {D}`, encoded as
`Option (X × ℕ)` with `none = D`. No condition beyond being a preference relation is imposed
here, so later variants can reuse it. -/
def altOffersExtGame (pref : Fin 2 → Option (X × ℕ) → Option (X × ℕ) → Prop)
    (hpref : ∀ i, IsPreference (pref i)) : ExtensiveGame (Fin 2) (X ⊕ Bool) where
  form := altOffersForm X
  pref i := consequencePref (fun z : (altOffersForm X).Terminal => agreementOf z.1) (pref i)
  isPreference i := (claim_2_1_b _ (hpref i)).1

theorem altOffersExtGame_pref (pref : Fin 2 → Option (X × ℕ) → Option (X × ℕ) → Prop)
    (hpref : ∀ i, IsPreference (pref i)) (i : Fin 2) (z z' : (altOffersForm X).Terminal) :
    (altOffersExtGame pref hpref).pref i z z' ↔ pref i (agreementOf z.1) (agreementOf z'.1) :=
  Iff.rfl

/-- **Claim** (O&R, §7.2, p. 119): each player is indifferent between any two terminal
histories in the same member of the partition. -/
theorem claim_7_2_e_indifferent (pref : Fin 2 → Option (X × ℕ) → Option (X × ℕ) → Prop)
    (hpref : ∀ i, IsPreference (pref i)) (i : Fin 2) {z z' : (altOffersForm X).Terminal}
    (h : agreementOf z.1 = agreementOf z'.1) :
    Indifferent ((altOffersExtGame pref hpref).pref i) z z' := by
  change Indifferent (fun a b => pref i (agreementOf a.1) (agreementOf b.1)) z z'
  exact ⟨by simp only [h]; exact (hpref i).refl _, by simp only [h]; exact (hpref i).refl _⟩

/-- **Claim** (O&R, Figure 120.1, p. 120). The first two periods: at the start player 1 may
propose any `x⁰ ∈ X`; after `x⁰` player 2 accepts (outcome `(x⁰, 0)`) or rejects; after
`(x⁰, R)` player 2 may propose any `x¹ ∈ X`, and after `x¹` player 1 accepts (outcome
`(x¹, 1)`) or rejects. -/
theorem claim_7_2_i (x₀ x₁ : X) :
    (altOffersForm X).actionSet [] = Set.range Sum.inl ∧ (altOffersForm X).player [] = 0 ∧
    (altOffersForm X).actionSet [Sum.inl x₀] = Set.range Sum.inr ∧
    (altOffersForm X).player [Sum.inl x₀] = 1 ∧
    agreementOf (Sum.inl [Sum.inl x₀, Sum.inr true]) = some (x₀, 0) ∧
    (altOffersForm X).actionSet [Sum.inl x₀, Sum.inr false] = Set.range Sum.inl ∧
    (altOffersForm X).player [Sum.inl x₀, Sum.inr false] = 1 ∧
    (altOffersForm X).actionSet [Sum.inl x₀, Sum.inr false, Sum.inl x₁] = Set.range Sum.inr ∧
    (altOffersForm X).player [Sum.inl x₀, Sum.inr false, Sum.inl x₁] = 0 ∧
    agreementOf (Sum.inl [Sum.inl x₀, Sum.inr false, Sum.inl x₁, Sum.inr true]) =
      some (x₁, 1) := by
  refine ⟨actionSet_rounds [], ?_, actionSet_rounds_propose [] x₀, ?_,
    agreementOf_accept [] x₀, actionSet_rounds [x₀], ?_,
    actionSet_rounds_propose [x₀] x₁, ?_, agreementOf_accept [x₀] x₁⟩ <;>
  simp [altPlayer, proposerAt, responderAt, Nat.even_add_one]

/-! ### The conditions on preferences (p. 119) -/

variable [TopologicalSpace X] (r : Option (X × ℕ) → Option (X × ℕ) → Prop) in
/-- **Claim** (O&R, §7.2, p. 119). The four conditions imposed on each player's preference
relation `≿ᵢ` over `(X × T) ∪ {D}` (encoded as `Option (X × ℕ)`, `none = D`; the inventory
labels them C1-C4):
* (C1) *no agreement is worse than disagreement*: `(x, t) ≿ᵢ D`;
* (C2) *time is valuable*: `(x, t) ≿ᵢ (x, t + 1)`, strictly if `(x, 0) ≻ᵢ D`;
* (C3) *stationarity*: `(x, t) ≿ᵢ (y, t + 1)` iff `(x, 0) ≿ᵢ (y, 1)`, and `(x, t) ≿ᵢ (y, t)` iff
  `(x, 0) ≿ᵢ (y, 0)`;
* (C4) *continuity*: if `xₙ → x`, `yₙ → y` and `(xₙ, t) ≿ᵢ (yₙ, s)` for all `n`, then
  `(x, t) ≿ᵢ (y, s)`.
The relation is also a preference relation (complete and transitive). -/
structure IsBargainingPref : Prop where
  /-- `≿ᵢ` is a preference relation. -/
  isPreference : IsPreference r
  /-- (C1) No agreement is worse than disagreement. -/
  agree_pref_disagree : ∀ x t, r (some (x, t)) none
  /-- (C2) Time is valuable. -/
  time_valuable : ∀ x t, r (some (x, t)) (some (x, t + 1))
  /-- (C2) Time is valuable, strictly for agreements better than disagreement. -/
  time_valuable_strict : ∀ x t, Strict r (some (x, 0)) none →
    Strict r (some (x, t)) (some (x, t + 1))
  /-- (C3) Stationarity, one period apart. -/
  stationary_succ : ∀ x y t, r (some (x, t)) (some (y, t + 1)) ↔ r (some (x, 0)) (some (y, 1))
  /-- (C3) Stationarity, same period. -/
  stationary_same : ∀ x y t, r (some (x, t)) (some (y, t)) ↔ r (some (x, 0)) (some (y, 0))
  /-- (C4) Continuity. -/
  continuous : ∀ (xn yn : ℕ → X) (x y : X) (t s : ℕ), Tendsto xn atTop (𝓝 x) →
    Tendsto yn atTop (𝓝 y) → (∀ n, r (some (xn n, t)) (some (yn n, s))) →
      r (some (x, t)) (some (y, s))

/-! ### Representation by `δᵗ uᵢ(x)` (p. 119) -/

/-- The discounted value `δᵗ u(x)` of the agreement `(x, t)`, with the value `0` for the
disagreement event `D`. -/
def discVal (δ : ℝ) (u : X → ℝ) : Option (X × ℕ) → ℝ
  | none => 0
  | some (x, t) => δ ^ t * u x

@[simp] theorem discVal_none (δ : ℝ) (u : X → ℝ) : discVal δ u none = 0 := rfl

@[simp] theorem discVal_some (δ : ℝ) (u : X → ℝ) (x : X) (t : ℕ) :
    discVal δ u (some (x, t)) = δ ^ t * u x := rfl

/-- The book's representation (O&R, §7.2, p. 119): `≿ᵢ` is represented on `X × T` by
`δᵗ u(x)`, i.e. `(x, t) ≿ᵢ (y, s)` iff `δᵗ u(x) ≥ δˢ u(y)`. Disagreement is not ranked. -/
def IsDiscountedRep (δ : ℝ) (u : X → ℝ) (r : Option (X × ℕ) → Option (X × ℕ) → Prop) : Prop :=
  ∀ x t y s, r (some (x, t)) (some (y, s)) ↔ δ ^ s * u y ≤ δ ^ t * u x

/-- The representation extended to `D` with the value `0`: `discVal δ u` represents `≿ᵢ` on all
of `(X × T) ∪ {D}`. This is the form later sections use. -/
def IsDiscountedRepD (δ : ℝ) (u : X → ℝ) (r : Option (X × ℕ) → Option (X × ℕ) → Prop) : Prop :=
  Represents (discVal δ u) r

theorem IsDiscountedRepD.isDiscountedRep {δ : ℝ} {u : X → ℝ}
    {r : Option (X × ℕ) → Option (X × ℕ) → Prop} (h : IsDiscountedRepD δ u r) :
    IsDiscountedRep δ u r :=
  fun x t y s => h (some (x, t)) (some (y, s))

/-- A representation `δᵗ u(x)` of a relation in which time is valuable (C2) has `u ≥ 0`. -/
theorem nonneg_of_isDiscountedRep {δ : ℝ} (hδ1 : δ < 1) {u : X → ℝ}
    {r : Option (X × ℕ) → Option (X × ℕ) → Prop} (hr : IsDiscountedRep δ u r)
    (htime : ∀ x, r (some (x, 0)) (some (x, 1))) (x : X) : 0 ≤ u x := by
  have := (hr x 0 x 1).mp (htime x)
  simp only [pow_one, pow_zero, one_mul] at this
  nlinarith

/-- A representation on `X × T` of a relation satisfying C1-C3 extends to `D` with the value
`0` as soon as `D ∼ᵢ (x₀, 0)` for some agreement `x₀` (as under assumption A2, p. 122). -/
theorem isDiscountedRepD_of_isDiscountedRep [TopologicalSpace X] {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {u : X → ℝ} {r : Option (X × ℕ) → Option (X × ℕ) → Prop}
    (hb : IsBargainingPref r) (hr : IsDiscountedRep δ u r) {x₀ : X}
    (hx₀ : Indifferent r none (some (x₀, 0))) : IsDiscountedRepD δ u r := by
  have hu := nonneg_of_isDiscountedRep hδ1 hr (fun x => hb.time_valuable x 0)
  have h0 : u x₀ = 0 := by
    have h1 : r (some (x₀, 1)) (some (x₀, 0)) :=
      hb.isPreference.trans _ _ _ (hb.agree_pref_disagree x₀ 1) hx₀.1
    have := (hr x₀ 1 x₀ 0).mp h1
    simp only [pow_one, pow_zero, one_mul] at this
    nlinarith [hu x₀]
  have hpos : ∀ t : ℕ, 0 ≤ δ ^ t * u x₀ := fun t => by rw [h0, mul_zero]
  rintro (_ | ⟨x, t⟩) (_ | ⟨y, s⟩)
  · simp only [discVal_none, le_refl, iff_true]
    exact hb.isPreference.refl _
  · simp only [discVal_none, discVal_some]
    constructor
    · intro h
      have := (hr x₀ 0 y s).mp (hb.isPreference.trans _ _ _ hx₀.2 h)
      simpa [h0] using this
    · intro h
      refine hb.isPreference.trans _ _ _ hx₀.1 ((hr x₀ 0 y s).mpr ?_)
      simpa [h0] using h
  · simp only [discVal_none, discVal_some]
    exact iff_of_true (hb.agree_pref_disagree x t) (mul_nonneg (pow_nonneg hδ0.le t) (hu x))
  · exact hr x t y s

/-- **Claim** (O&R, §7.2, p. 119), converse direction of the representation: if `0 < δ < 1`
and `u : X → ℝ` is continuous and nonnegative, the relation represented by `δᵗ u(x)` on
`X × T` with `D` valued `0` satisfies the four conditions C1-C4. (The direct direction, that
C1-C4 imply such a representation for every `δ ∈ (0, 1)`, is false as printed and is proved
with an extra condition in `FishburnRubinsteinCorollaries`, `claim_7_2_f_corrected`.) -/
theorem claim_7_2_f [TopologicalSpace X] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {u : X → ℝ}
    (hu : Continuous u) (hu0 : ∀ x, 0 ≤ u x) {r : Option (X × ℕ) → Option (X × ℕ) → Prop}
    (hr : IsDiscountedRepD δ u r) : IsBargainingPref r := by
  have hp : ∀ t : ℕ, 0 < δ ^ t := fun t => pow_pos hδ0 t
  refine ⟨isPreference_of_represents hr, fun x t => ?_, fun x t => ?_, fun x t hs => ?_,
    fun x y t => ?_, fun x y t => ?_, fun xn yn x y t s hx hy h => ?_⟩
  · rw [hr]
    exact mul_nonneg (hp t).le (hu0 x)
  · rw [hr, discVal_some, discVal_some, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [hu0 x]) (hp t).le
  · have hx : 0 < u x := by
      have := hs.2
      rw [hr] at this
      simp only [discVal_none, discVal_some, pow_zero, one_mul, not_le] at this
      exact this
    refine ⟨?_, ?_⟩
    · rw [hr, discVal_some, discVal_some, pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (hp t).le
    · rw [hr, discVal_some, discVal_some, pow_succ, mul_assoc, not_le]
      exact mul_lt_mul_of_pos_left (by nlinarith) (hp t)
  · rw [hr, hr, discVal_some, discVal_some, discVal_some, discVal_some, pow_succ, mul_assoc,
      mul_le_mul_iff_right₀ (hp t)]
    simp
  · rw [hr, hr, discVal_some, discVal_some, discVal_some, discVal_some,
      mul_le_mul_iff_right₀ (hp t)]
    simp
  · rw [hr]
    have h' : ∀ n, δ ^ s * u (yn n) ≤ δ ^ t * u (xn n) := fun n => (hr _ _).mp (h n)
    exact le_of_tendsto_of_tendsto' (((hu.tendsto y).comp hy).const_mul _)
      (((hu.tendsto x).comp hx).const_mul _) h'

/-- The exponent `ln ε / ln δ` of the rescaling of §7.2 is positive for `δ, ε ∈ (0, 1)`. -/
theorem rescale_exponent_pos {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε)
    (hε1 : ε < 1) : 0 < Real.log ε / Real.log δ :=
  div_pos_of_neg_of_neg (Real.log_neg hε0 hε1) (Real.log_neg hδ0 hδ1)

/-- The key identity of the rescaling: `εᵗ a^k = (δᵗ a)^k` for `a ≥ 0` and `k = ln ε / ln δ`. -/
theorem rescale_identity {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (t : ℕ) {a : ℝ}
    (ha : 0 ≤ a) :
    ε ^ t * a ^ (Real.log ε / Real.log δ) = (δ ^ t * a) ^ (Real.log ε / Real.log δ) := by
  have hl : Real.log δ ≠ 0 := (Real.log_neg hδ0 hδ1).ne
  have hk : δ ^ (Real.log ε / Real.log δ) = ε := by
    rw [Real.rpow_def_of_pos hδ0, mul_div_cancel₀ _ hl, Real.exp_log hε0]
  have hp : ε ^ t = (δ ^ t) ^ (Real.log ε / Real.log δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast δ t, ← Real.rpow_mul hδ0.le, mul_comm,
      Real.rpow_mul hδ0.le, hk]
  rw [Real.mul_rpow (pow_nonneg hδ0.le t) ha, hp]

/-- **Claim** (O&R, §7.2, p. 119). If `δᵗ uᵢ(x)` represents `≿ᵢ` (with `0 < δ < 1`, `uᵢ ≥ 0`;
`uᵢ ≥ 0` follows from C2, `nonneg_of_isDiscountedRep`), then for every `ε ∈ (0, 1)` so does
`εᵗ vᵢ(x)` with `vᵢ = uᵢ^{ln ε / ln δ}`. -/
theorem claim_7_2_g {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    {u : X → ℝ} (hu0 : ∀ x, 0 ≤ u x) {r : Option (X × ℕ) → Option (X × ℕ) → Prop}
    (hr : IsDiscountedRep δ u r) :
    IsDiscountedRep ε (fun x => u x ^ (Real.log ε / Real.log δ)) r := by
  intro x t y s
  rw [hr, rescale_identity hδ0 hδ1 hε0 s (hu0 y), rescale_identity hδ0 hδ1 hε0 t (hu0 x),
    Real.rpow_le_rpow_iff (mul_nonneg (pow_nonneg hδ0.le s) (hu0 y))
      (mul_nonneg (pow_nonneg hδ0.le t) (hu0 x)) (rescale_exponent_pos hδ0 hδ1 hε0 hε1)]

/-- **Claim** (O&R, §7.2, p. 119), with `D` valued `0`: the rescaled `εᵗ vᵢ(x)` also represents
`≿ᵢ` on all of `(X × T) ∪ {D}`, and `vᵢ` is continuous when `uᵢ` is. -/
theorem claim_7_2_g_disagreement [TopologicalSpace X] {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) {u : X → ℝ} (hu0 : ∀ x, 0 ≤ u x)
    {r : Option (X × ℕ) → Option (X × ℕ) → Prop} (hr : IsDiscountedRepD δ u r) :
    IsDiscountedRepD ε (fun x => u x ^ (Real.log ε / Real.log δ)) r ∧
      (Continuous u → Continuous (fun x => u x ^ (Real.log ε / Real.log δ))) := by
  have hk := rescale_exponent_pos hδ0 hδ1 hε0 hε1
  have hval : ∀ a, discVal ε (fun x => u x ^ (Real.log ε / Real.log δ)) a =
      discVal δ u a ^ (Real.log ε / Real.log δ) := by
    rintro (_ | ⟨x, t⟩)
    · simp [Real.zero_rpow hk.ne']
    · exact rescale_identity hδ0 hδ1 hε0 t (hu0 x)
  have hnn : ∀ a, 0 ≤ discVal δ u a := by
    rintro (_ | ⟨x, t⟩)
    · exact le_refl _
    · exact mul_nonneg (pow_nonneg hδ0.le t) (hu0 x)
  refine ⟨fun a b => ?_, fun hu => hu.rpow_const (fun _ => Or.inr hk.le)⟩
  rw [hr, hval, hval, Real.rpow_le_rpow_iff (hnn b) (hnn a) hk]

/-- **Claim** (O&R, §7.2, p. 119): the discount factor of a representation carries no
information about patience — a relation represented by `δᵗ uᵢ(x)` is represented by
`εᵗ vᵢ(x)` for EVERY `ε ∈ (0, 1)`, so a smaller discount factor in one representation does not
make a relation less patient (comparing `δ > ε` is meaningful only when `vᵢ = uᵢ`). -/
theorem claim_7_2_h {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {u : X → ℝ} (hu0 : ∀ x, 0 ≤ u x)
    {r : Option (X × ℕ) → Option (X × ℕ) → Prop} (hr : IsDiscountedRep δ u r) :
    ∀ ε, 0 < ε → ε < 1 → ∃ v : X → ℝ, (∀ x, 0 ≤ v x) ∧ IsDiscountedRep ε v r :=
  fun ε hε0 hε1 => ⟨fun x => u x ^ (Real.log ε / Real.log δ),
    fun x => Real.rpow_nonneg (hu0 x) _, claim_7_2_g hδ0 hδ1 hε0 hε1 hu0 hr⟩

/-! ### The bargaining game of alternating offers `⟨X, (≿ᵢ)⟩` (p. 120) -/

/-- **Definition** (O&R, §7.2, p. 120). A *bargaining game of alternating offers* `⟨X, (≿ᵢ)⟩`:
a set `X` of agreements (a topological space; the book takes a compact connected subset of a
Euclidean space, which is imposed where a proof needs it) and for each player a preference
relation over `(X × T) ∪ {D}` satisfying C1-C4. -/
structure AlternatingOffersGame (X : Type*) [TopologicalSpace X] where
  /-- Player `i`'s preference `≿ᵢ` over `Option (X × ℕ)` (`none` is `D`). -/
  pref : Fin 2 → Option (X × ℕ) → Option (X × ℕ) → Prop
  /-- Each `≿ᵢ` satisfies C1-C4. -/
  isBargainingPref : ∀ i, IsBargainingPref (pref i)

/-- The extensive game with perfect information `⟨N, H, P, (≿ᵢ)⟩` of a bargaining game of
alternating offers (O&R, §7.2, p. 120). -/
def AlternatingOffersGame.toExtensiveGame [TopologicalSpace X] (G : AlternatingOffersGame X) :
    ExtensiveGame (Fin 2) (X ⊕ Bool) :=
  altOffersExtGame G.pref (fun i => (G.isBargainingPref i).isPreference)

/-- **Claim** (O&R, §7.2, p. 120): the bargaining game of alternating offers `⟨X, (≿ᵢ)⟩` is the
extensive game with perfect information `⟨N, H, P, (≿ᵢ)⟩` defined above — its form is
`altOffersForm X` and each player compares terminal histories through their outcomes. -/
theorem claim_7_2_j [TopologicalSpace X] (G : AlternatingOffersGame X) :
    G.toExtensiveGame.form = altOffersForm X ∧
      ∀ i (z z' : (altOffersForm X).Terminal),
        G.toExtensiveGame.pref i z z' ↔ G.pref i (agreementOf z.1) (agreementOf z'.1) :=
  ⟨rfl, fun _ _ _ => Iff.rfl⟩

/-! ### Example 120.1: split-the-pie (p. 120) -/

/-- The divisions of the pie (O&R, Example 120.1, p. 120):
`X = {(x₁, x₂) : xᵢ ≥ 0 for i = 1, 2 and x₁ + x₂ = 1}` (coordinates `0` and `1`). -/
def pieSet : Set (Fin 2 → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ x 0 + x 1 = 1}

/-- The set of agreements of split-the-pie, with the subspace topology of `ℝ²`. -/
abbrev Pie : Type := ↥pieSet

theorem Pie.nonneg (x : Pie) (i : Fin 2) : 0 ≤ x.1 i := x.2.1 i

theorem Pie.add_eq_one (x : Pie) : x.1 0 + x.1 1 = 1 := x.2.2

theorem Pie.le_one (x : Pie) (i : Fin 2) : x.1 i ≤ 1 := by
  have h0 := x.nonneg 0
  have h1 := x.nonneg 1
  have hs := x.add_eq_one
  fin_cases i <;> simp <;> linarith

/-- Split-the-pie satisfies the book's standing assumption on `X`: compact. -/
theorem isCompact_pieSet : IsCompact pieSet := by
  have hc : IsClosed pieSet := by
    have : pieSet = (⋂ i, {x : Fin 2 → ℝ | 0 ≤ x i}) ∩ {x | x 0 + x 1 = 1} := by
      ext x
      simp [pieSet]
    rw [this]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  refine (isCompact_Icc (a := (0 : Fin 2 → ℝ)) (b := 1)).of_isClosed_subset hc ?_
  intro x hx
  exact ⟨fun i => Pie.nonneg ⟨x, hx⟩ i, fun i => Pie.le_one ⟨x, hx⟩ i⟩

/-- Split-the-pie satisfies the book's standing assumption on `X`: connected (it is convex and
nonempty). -/
theorem isConnected_pieSet : IsConnected pieSet := by
  refine Convex.isConnected ?_ ⟨![1, 0], fun i => by fin_cases i <;> simp, by simp⟩
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination a * hx.2 + b * hy.2 + hab

/-- The truncation of `a` to `[0, 1]`. -/
def clamp01 (a : ℝ) : ℝ := max 0 (min a 1)

theorem clamp01_nonneg (a : ℝ) : 0 ≤ clamp01 a := le_max_left _ _

theorem clamp01_le_one (a : ℝ) : clamp01 a ≤ 1 := max_le zero_le_one (min_le_right _ _)

theorem clamp01_of_mem {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : clamp01 a = a := by
  simp [clamp01, h0, h1]

/-- The division giving player `i` the share `a` (truncated to `[0, 1]`) and the other player
the rest. `pieOf i 0` gives the whole pie to the other player: `pieOf 0 0 = (0, 1)` and
`pieOf 1 0 = (1, 0)`. -/
def pieOf (i : Fin 2) (a : ℝ) : Pie :=
  ⟨fun k => if k = i then clamp01 a else 1 - clamp01 a,
    fun k => by
      by_cases hk : k = i
      · simp [hk, clamp01_nonneg]
      · simp [hk, clamp01_le_one],
    by fin_cases i <;> simp⟩

theorem pieOf_apply_self (i : Fin 2) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    (pieOf i a).1 i = a := by
  simp [pieOf, clamp01_of_mem h0 h1]

theorem pieOf_self (x : Pie) (i : Fin 2) : pieOf i (x.1 i) = x := by
  apply Subtype.ext
  funext k
  have hc := clamp01_of_mem (x.nonneg i) (x.le_one i)
  have hs := x.add_eq_one
  by_cases hk : k = i
  · subst hk
    simp [pieOf, hc]
  · simp only [pieOf, hk, ↓reduceIte, hc]
    fin_cases i <;> fin_cases k <;> simp at hk ⊢ <;> linarith

theorem continuous_pieOf (i : Fin 2) : Continuous (pieOf i) := by
  have hcl : Continuous clamp01 := by unfold clamp01; fun_prop
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  by_cases hk : k = i
  · simpa [hk] using hcl
  · simp only [hk, ↓reduceIte]
    exact continuous_const.sub hcl

variable (i : Fin 2) (r : Option (Pie × ℕ) → Option (Pie × ℕ) → Prop) in
/-- The split-the-pie properties of a preference relation of player `i` (O&R, Example 120.1,
p. 120): `(x, t) ≿ᵢ (y, t)` iff `xᵢ ≥ yᵢ` (pie is desirable), and `D ∼ᵢ (z, 0)` where `z` gives
the whole pie to the other player (`D ∼₁ ((0, 1), 0)`, `D ∼₂ ((1, 0), 0)`). -/
structure IsSplitThePiePref : Prop where
  /-- Pie is desirable: `(x, t) ≿ᵢ (y, t)` iff `xᵢ ≥ yᵢ`. -/
  pie_desirable : ∀ (x y : Pie) (t : ℕ), r (some (x, t)) (some (y, t)) ↔ y.1 i ≤ x.1 i
  /-- Disagreement is as good as receiving nothing now. -/
  disagreement : Indifferent r none (some (pieOf i 0, 0))

/-- The split-the-pie preference of player `i` with discount factor `δ` and utility `w` of the
own share: represented by `δᵗ w(xᵢ)`, with `D` valued `0`. -/
def splitPiePref (δ : ℝ) (w : ℝ → ℝ) (i : Fin 2) :
    Option (Pie × ℕ) → Option (Pie × ℕ) → Prop :=
  UtilityPref (discVal δ fun x : Pie => w (x.1 i))

theorem splitPiePref_isDiscountedRepD (δ : ℝ) (w : ℝ → ℝ) (i : Fin 2) :
    IsDiscountedRepD δ (fun x : Pie => w (x.1 i)) (splitPiePref δ w i) :=
  fun _ _ => Iff.rfl

/-- **Example 120.1** (O&R, p. 120). For `0 < δ < 1` and `w` increasing and continuous on
`[0, 1]` with `w(0) = 0`, the relation represented by `δᵗ w(xᵢ)` (with `D` valued `0`)
satisfies C1-C4 and the split-the-pie properties. -/
theorem example_120_1 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {w : ℝ → ℝ}
    (hw : StrictMonoOn w (Set.Icc 0 1)) (hwc : ContinuousOn w (Set.Icc 0 1)) (hw0 : w 0 = 0)
    (i : Fin 2) :
    IsBargainingPref (splitPiePref δ w i) ∧ IsSplitThePiePref i (splitPiePref δ w i) := by
  have hmem : ∀ x : Pie, x.1 i ∈ Set.Icc (0 : ℝ) 1 := fun x => ⟨x.nonneg i, x.le_one i⟩
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
  have hu0 : ∀ x : Pie, 0 ≤ w (x.1 i) := fun x => by
    rw [← hw0]
    exact hw.monotoneOn h0mem (hmem x) (x.nonneg i)
  have hcont : Continuous fun x : Pie => w (x.1 i) :=
    hwc.comp_continuous ((continuous_apply i).comp continuous_subtype_val) hmem
  refine ⟨claim_7_2_f hδ0 hδ1 hcont hu0 (splitPiePref_isDiscountedRepD δ w i), ?_, ?_⟩
  · intro x y t
    change δ ^ t * w (y.1 i) ≤ δ ^ t * w (x.1 i) ↔ _
    rw [mul_le_mul_iff_right₀ (pow_pos hδ0 t)]
    exact hw.le_iff_le (hmem y) (hmem x)
  · have : w ((pieOf i 0).1 i) = 0 := by
      rw [pieOf_apply_self i (le_refl 0) zero_le_one, hw0]
    constructor <;> simp [splitPiePref, UtilityPref, this]

/-- **Example 120.1** (O&R, p. 120), "thus `≿ᵢ` can be represented by `δᵢᵗ wᵢ(xᵢ)`": every
representation `δᵗ u(x)` (with `D` valued `0`, `u` continuous) of a split-the-pie preference of
player `i` has this form, `u(x) = w(xᵢ)` with `w` increasing and continuous and `w(0) = 0`.
The existence of a representation is `example_120_1_exists` (FishburnRubinsteinCorollaries). -/
theorem example_120_1_rep {δ : ℝ} {i : Fin 2} {u : Pie → ℝ} (hu : Continuous u)
    {r : Option (Pie × ℕ) → Option (Pie × ℕ) → Prop} (hs : IsSplitThePiePref i r)
    (hr : IsDiscountedRepD δ u r) :
    ∃ w : ℝ → ℝ, StrictMonoOn w (Set.Icc 0 1) ∧ Continuous w ∧ w 0 = 0 ∧
      ∀ x, u x = w (x.1 i) := by
  refine ⟨fun a => u (pieOf i a), fun a ha b hb hab => ?_, hu.comp (continuous_pieOf i), ?_,
    fun x => by simp only [pieOf_self]⟩
  · have h := (hs.pie_desirable (pieOf i a) (pieOf i b) 0).not
    rw [pieOf_apply_self i ha.1 ha.2, pieOf_apply_self i hb.1 hb.2, not_le, hr] at h
    simpa using h.mpr hab
  · have h1 := (hr _ _).mp hs.disagreement.1
    have h2 := (hr _ _).mp hs.disagreement.2
    simp only [discVal_none, discVal_some, pow_zero, one_mul] at h1 h2
    exact le_antisymm h1 h2

/-- The split-the-pie bargaining game of alternating offers with discount factors `δᵢ` and
utilities `wᵢ` of the own share (O&R, Example 120.1, p. 120). -/
def splitThePieGame (δ : Fin 2 → ℝ) (w : Fin 2 → ℝ → ℝ) (hδ0 : ∀ i, 0 < δ i)
    (hδ1 : ∀ i, δ i < 1) (hw : ∀ i, StrictMonoOn (w i) (Set.Icc 0 1))
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) (hw0 : ∀ i, w i 0 = 0) :
    AlternatingOffersGame Pie where
  pref i := splitPiePref (δ i) (w i) i
  isBargainingPref i := (example_120_1 (hδ0 i) (hδ1 i) (hw i) (hwc i) (hw0 i) i).1

/-- A concrete instance of the hypothesis bundles `IsBargainingPref` and `IsSplitThePiePref`:
the linear split-the-pie preferences `(1/2)ᵗ xᵢ`. -/
theorem splitPiePref_half_id (i : Fin 2) :
    IsBargainingPref (splitPiePref (1 / 2) id i) ∧
      IsSplitThePiePref i (splitPiePref (1 / 2) id i) :=
  example_120_1 (by norm_num) (by norm_num) (strictMono_id.strictMonoOn _)
    continuous_id.continuousOn rfl i

/-- The linear split-the-pie game with discount factors `1/2` (an `AlternatingOffersGame`). -/
noncomputable def splitThePieHalf : AlternatingOffersGame Pie :=
  splitThePieGame (fun _ => 1 / 2) (fun _ => id) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => strictMono_id.strictMonoOn _) (fun _ => continuous_id.continuousOn) (fun _ => rfl)

end OR.BargainingGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The one deviation property and Nash equilibria of the bargaining game (O&R pp. 121, 123)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 7, §7.2 (p. 121, the Nash equilibria
of a bargaining game of alternating offers and their incredible threats) and §7.3.1 (p. 123,
Exercise 123.1: the one deviation property).

## Contents

* **The one deviation property for infinite games** (general). Project 05's one deviation
  theorem (`isSubgamePerfect_iff_oneDeviation`) assumes that there is no infinite history. Here
  the book's argument is redone by truncating deviations: `pref_outcomeFrom_of_agree_beyond`
  (a profile with no profitable one-shot deviation is not beaten by a deviation that agrees
  with it at every history longer than some bound), `IsContinuousAtInfinity` (if an infinite
  terminal history is strictly better than `w` for `i`, so is every terminal history that
  shares a long enough initial segment with it), and
  `isSubgamePerfect_iff_noProfitableOneDeviation_of_isContinuousAtInfinity`. The special case
  used in Chapter 7 is `InfiniteHistoriesWorst` (every infinite history is weakly worst for
  every player): `isSubgamePerfect_iff_noProfitableOneDeviation_of_infiniteHistoriesWorst`.
* **Exercise 123.1.** `altOffersExtGame_infiniteHistoriesWorst` (C1 alone makes every infinite
  history weakly worst, so the result applies to every variant built on `altOffersExtGame`),
  `altOffersExtGame_oneDeviation`, and `exercise_123_1` for `AlternatingOffersGame`.
* **Strategies and outcomes of the bargaining game.** `altProfile p r` (propose `p h` after a
  history of type I, respond `r h` after one of type II); `exists_of_agreementOf_outcome` (an
  agreement `(y, k)` is reached only if `y` is proposed and accepted after some history of `k`
  rejected proposals); `agreementOf_outcomeFrom_accept`, `outcomeFrom_rounds_reject`.
* **Nash equilibria (p. 121).** `claim_7_2_k` (always propose `x*`, accept only `x*`),
  `claim_7_2_l` (accept `x` in period `t` iff `(x, t) ≿ᵢ (x*, t)`; needs a condition on `x*`,
  true in split-the-pie: `claim_7_2_l_splitThePie`), `claim_7_2_l_printed_false` (in
  `player1ShareGame`, where both players care only about player 1's share),
  `claim_7_2_m` (delayed agreement in split-the-pie), `claim_7_2_n` (the incredible threat: the
  equilibrium of `claim_7_2_l` is not subgame perfect), `claim_7_2_o` (subgame perfection rules
  out profitable one-shot deviations), with instances on `splitThePieHalf`.

## Departures

* Exercise 123.1 is proved for every preference profile satisfying C1 (no condition beyond C1
  is used), and in general for every game that is continuous at infinity.
* The alternative equilibrium of `claim_7_2_l` (accept `x` in period `t` iff
  `(x, t) ≿ᵢ (x*, t)`) is a Nash equilibrium only if no agreement that the responder weakly
  prefers to `x*` is strictly better than `x*` for the proposer; this holds in split-the-pie
  (the case used in the book's next paragraph) but fails for an inefficient `x*`
  (`claim_7_2_l_printed_false`).
-/

namespace OR.BargainingGames

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation Filter Topology

/-! ### The one deviation property for games with infinite histories -/

variable {N A : Type*}

/-- Under a profile `t` that differs from `s` at most in the strategy of `i`, the action at a
history of any other player is the one prescribed by `s`. -/
theorem act_eq_of_others_eq {F : ExtensiveGameForm N A} {s t : Profile F.Strategy} {i : N}
    (ht : others t i = others s i) {q : List A} (hq : F.IsNonterminal q) (hp : F.player q ≠ i) :
    F.act t q hq = F.act s q hq := by
  have hts : t (F.player q) = s (F.player q) := congrFun ht ⟨_, hp⟩
  simp only [ExtensiveGameForm.act, hts]

/-- **Truncated deviations** (the step of O&R's one deviation argument, Lemma 98.2 and
Exercise 123.1). If `s` has no profitable one-shot deviation and `t` differs from `s` at most in
the strategy of `i` and only at histories shorter than `L`, then `i` weakly prefers the terminal
history reached by `s` from any history `h` to the one reached by `t`. -/
theorem pref_outcomeFrom_of_agree_beyond (G : ExtensiveGame N A) {s t : Profile G.form.Strategy}
    (hd : G.NoProfitableOneDeviation s) {i : N} (ht : others t i = others s i) {L : ℕ}
    (hL : ∀ (q : List A) (hq : G.form.IsNonterminal q), L ≤ q.length →
      G.form.act t q hq = G.form.act s q hq) (h : List A) (hh : h ∈ G.form.H) :
    G.pref i (G.form.outcomeFrom s h hh) (G.form.outcomeFrom t h hh) := by
  suffices key : ∀ k (h : List A) (hh : h ∈ G.form.H), L ≤ h.length + k →
      G.pref i (G.form.outcomeFrom s h hh) (G.form.outcomeFrom t h hh) from
    key (L - h.length) h hh (by omega)
  intro k
  induction k with
  | zero =>
    intro h hh hk
    have hst : ∀ n, G.form.playFrom s h n = G.form.playFrom t h n :=
      G.form.playFrom_eq_of_act_eq fun q hq hpre =>
        (hL q hq (le_trans (by omega) hpre.length_le)).symm
    rw [G.form.outcomeFrom_eq_of_playFrom_eq hh hst]
    exact (G.isPreference i).refl _
  | succ k ih =>
    intro h hh hk
    by_cases hnt : G.form.IsNonterminal h
    · set b := G.form.act t h hnt with hb
      have hb' : h ++ [b] ∈ G.form.H := G.form.act_mem t h hnt
      have hrec := ih (h ++ [b]) hb'
        (by simp only [List.length_append, List.length_singleton]; omega)
      rw [G.form.outcomeFrom_eq_append_act t hnt]
      refine (G.isPreference i).trans _ _ _ ?_ hrec
      by_cases hpi : G.form.player h = i
      · subst hpi
        exact hd h hnt b hb'
      · have hab : G.form.act s h hnt = b := (act_eq_of_others_eq ht hnt hpi).symm
        rw [G.form.outcomeFrom_eq_append_act s hnt]
        have e : G.form.outcomeFrom s (h ++ [G.form.act s h hnt]) (G.form.act_mem s h hnt) =
            G.form.outcomeFrom s (h ++ [b]) hb' :=
          G.form.outcomeFrom_congr s (by rw [hab]) _ _
        rw [e]
        exact (G.isPreference _).refl _
    · rw [G.form.outcomeFrom_of_not_isNonterminal s hh hnt,
        G.form.outcomeFrom_of_not_isNonterminal t hh hnt]
      exact (G.isPreference i).refl _

/-- *Continuity at infinity* of the preferences of an extensive game: if an infinite terminal
history `z = (a¹, a², …)` is strictly better than `w` for player `i`, then so is every terminal
history that begins with `(a¹, …, aⁿ)`, for some `n`. This is the condition under which the
book's truncation argument for the one deviation property (Exercise 123.1, p. 123) works. -/
def IsContinuousAtInfinity (G : ExtensiveGame N A) : Prop :=
  ∀ (i : N) (z w : G.form.Terminal) (x : ℕ → A), z.1 = Sum.inr x → Strict (G.pref i) z w →
    ∃ n, ∀ z' : G.form.Terminal, IsSeqPrefix (seqPrefix x n) z'.1 → Strict (G.pref i) z' w

/-- Every infinite history is weakly worst for every player (in the bargaining game of
alternating offers this is condition C1, p. 119: no agreement is worse than disagreement). -/
def InfiniteHistoriesWorst (G : ExtensiveGame N A) : Prop :=
  ∀ (i : N) (z w : G.form.Terminal) (x : ℕ → A), z.1 = Sum.inr x → G.pref i w z

/-- If every infinite history is weakly worst, the preferences are continuous at infinity (no
infinite history is strictly better than anything). -/
theorem InfiniteHistoriesWorst.isContinuousAtInfinity {G : ExtensiveGame N A}
    (hG : InfiniteHistoriesWorst G) : IsContinuousAtInfinity G :=
  fun i z w x hx hs => absurd (hG i z w x hx) hs.2

/-- In a game that is continuous at infinity, a profile with no profitable one-shot deviation
is not beaten by any unilateral deviation, from any history (the truncation argument: a
profitable deviation with an infinite play remains profitable when it is cut off late enough,
and a deviation at finitely many histories is unprofitable by `pref_outcomeFrom_of_agree_beyond`;
a deviation whose play stops is handled by project 05's
`pref_outcomeFrom_of_noProfitableOneDeviation`). -/
theorem pref_outcomeFrom_of_isContinuousAtInfinity (G : ExtensiveGame N A)
    (hc : IsContinuousAtInfinity G) {s : Profile G.form.Strategy}
    (hd : G.NoProfitableOneDeviation s) {i : N} {t : Profile G.form.Strategy}
    (ht : others t i = others s i) (h : List A) (hh : h ∈ G.form.H) :
    G.pref i (G.form.outcomeFrom s h hh) (G.form.outcomeFrom t h hh) := by
  classical
  by_cases hstop : ∃ n, ¬G.form.IsNonterminal (G.form.playFrom t h n)
  · obtain ⟨n, hn⟩ := hstop
    exact G.pref_outcomeFrom_of_noProfitableOneDeviation hd ht n h hh hn
  have hall : ∀ n, G.form.IsNonterminal (G.form.playFrom t h n) :=
    fun n => not_not.mp fun hn => hstop ⟨n, hn⟩
  obtain ⟨x, hx, hpre⟩ :=
    G.form.exists_eq_inr_of_reaches t (G.form.reaches_outcomeFrom t h hh) hall
  rcases (G.isPreference i).complete (G.form.outcomeFrom s h hh) (G.form.outcomeFrom t h hh)
    with hle | hge
  · exact hle
  by_contra hnot
  obtain ⟨n0, hn0⟩ := hc i _ _ x hx ⟨hge, hnot⟩
  -- the truncated deviation: follow `t` at histories shorter than `L`, `s` afterwards
  set L := h.length + n0 with hLdef
  let t' : Profile G.form.Strategy := fun j q => if q.1.length < L then t j q else s j q
  have ht' : others t' i = others s i := by
    funext j
    funext q
    have htj : t j.1 = s j.1 := congrFun ht j
    simp only [others_apply, t', htj, ite_self]
  have hact_lt : ∀ (q : List A) (hq : G.form.IsNonterminal q), q.length < L →
      G.form.act t' q hq = G.form.act t q hq := by
    intro q hq hl
    simp only [ExtensiveGameForm.act, t', hl, ↓reduceIte]
  have hact_ge : ∀ (q : List A) (hq : G.form.IsNonterminal q), L ≤ q.length →
      G.form.act t' q hq = G.form.act s q hq := by
    intro q hq hl
    simp only [ExtensiveGameForm.act, t', not_lt.mpr hl, ↓reduceIte]
  have hle := pref_outcomeFrom_of_agree_beyond G hd ht' hact_ge h hh
  have hlen : ∀ k, (G.form.playFrom t h k).length = h.length + k :=
    fun k => G.form.length_playFrom t h fun m _ => hall m
  have hplay : ∀ k, k ≤ n0 → G.form.playFrom t' h k = G.form.playFrom t h k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [G.form.playFrom_succ, G.form.playFrom_succ, ih (by omega),
        G.form.step_of_isNonterminal t' (hall k), G.form.step_of_isNonterminal t (hall k),
        hact_lt _ (hall k) (by rw [hlen]; omega)]
  set g := G.form.playFrom t h n0 with hg
  have hgH : g ∈ G.form.H := G.form.playFrom_mem t hh n0
  have e1 : G.form.outcomeFrom t' h hh = G.form.outcomeFrom t' g hgH := by
    rw [← G.form.outcomeFrom_playFrom t' hh n0]
    exact G.form.outcomeFrom_congr t' (hplay n0 le_rfl) _ _
  have e2 : G.form.outcomeFrom t' g hgH = G.form.outcomeFrom s g hgH := by
    refine G.form.outcomeFrom_eq_of_playFrom_eq hgH (G.form.playFrom_eq_of_act_eq ?_)
    intro q hq hpre
    refine hact_ge q hq ?_
    have := hpre.length_le
    rw [hg, hlen] at this
    omega
  have hgx : g = seqPrefix x L := by rw [hg, ← hpre n0]
  have hz : IsSeqPrefix (seqPrefix x n0) (G.form.outcomeFrom s g hgH).1 := by
    have hpg : seqPrefix x n0 <+: g := by
      rw [hgx]
      exact seqPrefix_prefix x (by omega)
    exact (G.form.isSeqPrefix_outcomeFrom s hgH).of_prefix hpg
  have hstrict := hn0 _ hz
  rw [← e2, ← e1] at hstrict
  exact hstrict.2 hle

/-- **The one deviation property for games that are continuous at infinity** (the general
form of O&R Exercise 123.1, p. 123, by the truncation argument). A strategy profile is a
subgame perfect equilibrium iff at every nonterminal history the mover cannot gain by changing
only his action there. -/
theorem isSubgamePerfect_iff_noProfitableOneDeviation_of_isContinuousAtInfinity
    (G : ExtensiveGame N A) (hc : IsContinuousAtInfinity G) (s : Profile G.form.Strategy) :
    G.IsSubgamePerfect s ↔ G.NoProfitableOneDeviation s := by
  refine ⟨ExtensiveGame.IsSubgamePerfect.noProfitableOneDeviation, fun hd => ?_⟩
  rw [ExtensiveGame.isSubgamePerfect_iff_outcomeFrom]
  intro h hh t ht
  exact pref_outcomeFrom_of_isContinuousAtInfinity G hc hd ht h hh.1

/-- **The one deviation property when every infinite history is weakly worst** (O&R,
Exercise 123.1, p. 123, in the form used for the bargaining game and its variants). -/
theorem isSubgamePerfect_iff_noProfitableOneDeviation_of_infiniteHistoriesWorst
    (G : ExtensiveGame N A) (hG : InfiniteHistoriesWorst G) (s : Profile G.form.Strategy) :
    G.IsSubgamePerfect s ↔ G.NoProfitableOneDeviation s :=
  isSubgamePerfect_iff_noProfitableOneDeviation_of_isContinuousAtInfinity G
    hG.isContinuousAtInfinity s

/-! ### Exercise 123.1: the bargaining game of alternating offers (p. 123) -/

variable {X : Type*}

/-- In the extensive game `altOffersExtGame` of §7.2, condition C1 (`(x, t) ≿ᵢ D`, p. 119) alone
makes every infinite history (type IV, outcome `D`) weakly worst for every player. Every
variant of the game built on `altOffersExtGame` with C1 is therefore covered. -/
theorem altOffersExtGame_infiniteHistoriesWorst
    (pref : Fin 2 → Option (X × ℕ) → Option (X × ℕ) → Prop) (hpref : ∀ i, IsPreference (pref i))
    (hC1 : ∀ i x t, pref i (some (x, t)) none) :
    InfiniteHistoriesWorst (altOffersExtGame pref hpref) := by
  intro i z w x hx
  change pref i (agreementOf w.1) (agreementOf z.1)
  rw [hx, agreementOf_inr]
  rcases agreementOf w.1 with _ | ⟨y, k⟩
  · exact (hpref i).refl _
  · exact hC1 i y k

/-- **Exercise 123.1** (O&R, p. 123), for every preference profile over `(X × T) ∪ {D}`
satisfying C1: a strategy profile of the game of alternating offers is a subgame perfect
equilibrium iff no player can gain by changing his action after a single history. -/
theorem altOffersExtGame_oneDeviation
    (pref : Fin 2 → Option (X × ℕ) → Option (X × ℕ) → Prop) (hpref : ∀ i, IsPreference (pref i))
    (hC1 : ∀ i x t, pref i (some (x, t)) none)
    (s : Profile (altOffersExtGame pref hpref).form.Strategy) :
    (altOffersExtGame pref hpref).IsSubgamePerfect s ↔
      (altOffersExtGame pref hpref).NoProfitableOneDeviation s :=
  isSubgamePerfect_iff_noProfitableOneDeviation_of_infiniteHistoriesWorst _
    (altOffersExtGame_infiniteHistoriesWorst pref hpref hC1) s

/-- **Exercise 123.1** (O&R, p. 123). Every bargaining game of alternating offers satisfies the
one deviation property: a strategy profile is a subgame perfect equilibrium iff at every
nonterminal history the player whose turn it is cannot deviate profitably by changing his
action after that history alone. -/
theorem exercise_123_1 [TopologicalSpace X] (G : AlternatingOffersGame X)
    (s : Profile G.toExtensiveGame.form.Strategy) :
    G.toExtensiveGame.IsSubgamePerfect s ↔ G.toExtensiveGame.NoProfitableOneDeviation s :=
  altOffersExtGame_oneDeviation G.pref _ (fun i => (G.isBargainingPref i).agree_pref_disagree) s

/-- The preferences of a bargaining game of alternating offers are continuous at infinity (the
hypothesis of the general truncation theorem). -/
theorem AlternatingOffersGame.isContinuousAtInfinity [TopologicalSpace X]
    (G : AlternatingOffersGame X) : IsContinuousAtInfinity G.toExtensiveGame :=
  (altOffersExtGame_infiniteHistoriesWorst G.pref _
    fun i => (G.isBargainingPref i).agree_pref_disagree).isContinuousAtInfinity

/-- A concrete instance of `InfiniteHistoriesWorst`: the split-the-pie game `splitThePieHalf`. -/
theorem splitThePieHalf_infiniteHistoriesWorst :
    InfiniteHistoriesWorst splitThePieHalf.toExtensiveGame :=
  altOffersExtGame_infiniteHistoriesWorst _ _
    fun i => (splitThePieHalf.isBargainingPref i).agree_pref_disagree

/-! ### Strategy profiles of the bargaining game -/

/-- The action prescribed after the history `h` by "propose `p h` after a history of type I,
respond `r h` after a history of type II" (`true` is `A`, `false` is `R`). -/
def altChoice (p : List (X ⊕ Bool) → X) (r : List (X ⊕ Bool) → Bool) (h : List (X ⊕ Bool)) :
    X ⊕ Bool :=
  if Even h.length then Sum.inl (p h) else Sum.inr (r h)

theorem altChoice_rounds (p : List (X ⊕ Bool) → X) (r : List (X ⊕ Bool) → Bool) (xs : List X) :
    altChoice p r (rounds xs) = Sum.inl (p (rounds xs)) := by
  simp [altChoice]

theorem altChoice_propose (p : List (X ⊕ Bool) → X) (r : List (X ⊕ Bool) → Bool) (xs : List X)
    (x : X) :
    altChoice p r (rounds xs ++ [Sum.inl x]) = Sum.inr (r (rounds xs ++ [Sum.inl x])) := by
  simp [altChoice]

theorem altChoice_mem (p : List (X ⊕ Bool) → X) (r : List (X ⊕ Bool) → Bool)
    {h : List (X ⊕ Bool)} (hh : (altOffersForm X).IsNonterminal h) :
    h ++ [altChoice p r h] ∈ (altOffersForm X).H := by
  rcases isAltHist_cases h (mem_altOffersForm_H.mp hh.1) with ⟨xs, rfl⟩ | ⟨xs, x, rfl⟩ |
    ⟨xs, x, rfl⟩
  · rw [altChoice_rounds]
    exact rounds_propose_mem xs _
  · rw [altChoice_propose, List.append_assoc]
    exact rounds_respond_mem xs x _
  · obtain ⟨a, ha⟩ := hh.2
    exact absurd ha ((isFiniteTerminal_accept xs x).2 a)

/-- The strategy profile in which, after a history `h` of type I, the proposer proposes `p h`,
and after a history `h` of type II the responder accepts iff `r h = true`. -/
def altProfile (p : List (X ⊕ Bool) → X) (r : List (X ⊕ Bool) → Bool) :
    Profile (altOffersForm X).Strategy :=
  (altOffersForm X).ofChoiceProfile (altChoice p r) fun _ hh => altChoice_mem p r hh

theorem act_altProfile (p : List (X ⊕ Bool) → X) (r : List (X ⊕ Bool) → Bool)
    {h : List (X ⊕ Bool)} (hh : (altOffersForm X).IsNonterminal h) :
    (altOffersForm X).act (altProfile p r) h hh = altChoice p r h := rfl

/-- A history of type I is nonterminal (a proposal `y` can follow it). -/
theorem isNonterminal_rounds_of (xs : List X) (y : X) :
    (altOffersForm X).IsNonterminal (rounds xs) :=
  ⟨rounds_mem xs, Sum.inl y, rounds_propose_mem xs y⟩

theorem responderAt_ne_proposerAt (t : ℕ) : responderAt t ≠ proposerAt t := by
  by_cases h : Even t <;> simp [proposerAt, responderAt, h]

/-- After a history of type I at which `y` is proposed, the play continues from the proposal. -/
theorem outcomeFrom_rounds_propose (s : Profile (altOffersForm X).Strategy) (xs : List X)
    (hn : (altOffersForm X).IsNonterminal (rounds xs)) {y : X}
    (hy : (altOffersForm X).act s (rounds xs) hn = Sum.inl y) :
    (altOffersForm X).outcomeFrom s (rounds xs) (rounds_mem xs) =
      (altOffersForm X).outcomeFrom s (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y) := by
  rw [(altOffersForm X).outcomeFrom_eq_append_act s hn]
  exact (altOffersForm X).outcomeFrom_congr s (by rw [hy]) _ _

/-- After a proposal `y` that is rejected, play continues in the next period. -/
theorem outcomeFrom_propose_reject (s : Profile (altOffersForm X).Strategy) (xs : List X) (y : X)
    (hr : (altOffersForm X).act s (rounds xs ++ [Sum.inl y]) (isNonterminal_rounds_propose xs y) =
      Sum.inr false) :
    (altOffersForm X).outcomeFrom s (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y) =
      (altOffersForm X).outcomeFrom s (rounds (xs ++ [y])) (rounds_mem _) := by
  rw [(altOffersForm X).outcomeFrom_eq_append_act s (isNonterminal_rounds_propose xs y)]
  exact (altOffersForm X).outcomeFrom_congr s (by rw [hr, rounds_concat]; simp) _ _

/-- A proposal `y` after `k` rejected proposals that is accepted gives the outcome `(y, k)`. -/
theorem agreementOf_outcomeFrom_accept (s : Profile (altOffersForm X).Strategy) (xs : List X)
    (y : X)
    (ha : (altOffersForm X).act s (rounds xs ++ [Sum.inl y]) (isNonterminal_rounds_propose xs y) =
      Sum.inr true) :
    agreementOf ((altOffersForm X).outcomeFrom s (rounds xs ++ [Sum.inl y])
      (rounds_propose_mem xs y)).1 = some (y, xs.length) := by
  rw [(altOffersForm X).outcomeFrom_eq_append_act s (isNonterminal_rounds_propose xs y)]
  have e : rounds xs ++ [Sum.inl y] ++ [(altOffersForm X).act s (rounds xs ++ [Sum.inl y])
      (isNonterminal_rounds_propose xs y)] = rounds xs ++ [Sum.inl y, Sum.inr true] := by
    rw [ha]
    simp
  rw [(altOffersForm X).outcomeFrom_congr s e _ (rounds_respond_mem xs y true),
    (altOffersForm X).outcomeFrom_of_isFiniteTerminal s (isFiniteTerminal_accept xs y)]
  exact agreementOf_accept xs y

/-- An agreement `(y, k)` is the outcome of a profile only if, after some history of `k`
rejected proposals, `y` is proposed and then accepted. -/
theorem exists_of_agreementOf_outcome (s : Profile (altOffersForm X).Strategy) {y : X} {k : ℕ}
    (hs : agreementOf ((altOffersForm X).outcome s).1 = some (y, k)) :
    ∃ xs : List X, xs.length = k ∧
      (altOffersForm X).act s (rounds xs) (isNonterminal_rounds_of xs y) = Sum.inl y ∧
      (altOffersForm X).act s (rounds xs ++ [Sum.inl y]) (isNonterminal_rounds_propose xs y) =
        Sum.inr true := by
  have : Nonempty X := ⟨y⟩
  have ho := ((altOffersForm X).definition_93_1_outcome s ((altOffersForm X).outcome s)).mpr rfl
  generalize (altOffersForm X).outcome s = z at hs ho
  obtain ⟨z | z, hz⟩ := z
  · obtain ⟨xs, x, rfl⟩ := (isFiniteTerminal_iff z).mp hz
    rw [agreementOf_accept] at hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    simp only [ExtensiveGameForm.IsOutcome, Sum.elim_inl] at ho
    have key : ∀ (q : List (X ⊕ Bool)) (a : X ⊕ Bool), ∀ hq : q = rounds xs,
        ∀ hn : (altOffersForm X).IsNonterminal q, (altOffersForm X).act s q hn = a →
          (altOffersForm X).act s (rounds xs) (isNonterminal_rounds_of xs x) = a := by
      rintro _ a rfl hn e
      exact e
    have key2 : ∀ (q : List (X ⊕ Bool)) (a : X ⊕ Bool), ∀ hq : q = rounds xs ++ [Sum.inl x],
        ∀ hn : (altOffersForm X).IsNonterminal q, (altOffersForm X).act s q hn = a →
          (altOffersForm X).act s (rounds xs ++ [Sum.inl x])
            (isNonterminal_rounds_propose xs x) = a := by
      rintro _ a rfl hn e
      exact e
    obtain ⟨hn1, e1⟩ := ho (rounds xs).length (by simp)
    obtain ⟨hn2, e2⟩ := ho ((rounds xs).length + 1) (by simp)
    refine ⟨xs, rfl, ?_, ?_⟩
    · have := key _ _ (by simp) hn1 e1
      simpa using this
    · have := key2 _ _ (by simp [List.take_append]) hn2 e2
      simpa [List.getElem_append_right] using this
  · simp at hs

/-- (C2, iterated) Agreement on `x` earlier is at least as good as agreement on `x` later. -/
theorem IsBargainingPref.pref_of_le_period [TopologicalSpace X]
    {r : Option (X × ℕ) → Option (X × ℕ) → Prop} (hr : IsBargainingPref r) (x : X) {t t' : ℕ}
    (h : t ≤ t') : r (some (x, t)) (some (x, t')) := by
  induction t', h using Nat.le_induction with
  | base => exact hr.isPreference.refl _
  | succ n _ ih => exact hr.isPreference.trans _ _ _ ih (hr.time_valuable x n)

/-! ### Nash equilibria with immediate agreement (p. 121) -/

open Classical in
/-- The profile of O&R p. 121 in which both players always propose `x*` and accept a proposal
iff it is `x*`. -/
noncomputable def acceptOnlyProfile (xstar : X) : Profile (altOffersForm X).Strategy :=
  altProfile (fun _ => xstar) fun h => decide (h.getLast? = some (Sum.inl xstar))

/-- **Claim** (O&R, §7.2, p. 121). For every `x* ∈ X` there is a Nash equilibrium in which the
players immediately agree on `x*`: the profile in which both players always propose `x*` and
accept a proposal `x` iff `x = x*` has the outcome `(x*, 0)` and is a Nash equilibrium (any
agreement reached after a unilateral deviation is on `x*`, possibly later, by C1 and C2). -/
theorem claim_7_2_k [TopologicalSpace X] (G : AlternatingOffersGame X) (xstar : X) :
    agreementOf ((altOffersForm X).outcome (acceptOnlyProfile xstar)).1 = some (xstar, 0) ∧
      G.toExtensiveGame.IsNashEquilibrium (acceptOnlyProfile xstar) := by
  have hout : agreementOf ((altOffersForm X).outcome (acceptOnlyProfile xstar)).1 =
      some (xstar, 0) := by
    change agreementOf ((altOffersForm X).outcomeFrom _ (rounds []) (rounds_mem [])).1 = _
    rw [outcomeFrom_rounds_propose _ [] (isNonterminal_rounds_of [] xstar) (y := xstar)
      (by rw [acceptOnlyProfile, act_altProfile, altChoice_rounds])]
    refine agreementOf_outcomeFrom_accept _ [] xstar ?_
    rw [acceptOnlyProfile, act_altProfile, altChoice_propose]
    simp
  refine ⟨hout, fun i t ht => ?_⟩
  change G.pref i (agreementOf ((altOffersForm X).outcome (acceptOnlyProfile xstar)).1)
    (agreementOf ((altOffersForm X).outcome t).1)
  rw [hout]
  rcases hto : agreementOf ((altOffersForm X).outcome t).1 with _ | ⟨y, k⟩
  · exact (G.isBargainingPref i).agree_pref_disagree xstar 0
  obtain ⟨xs, rfl, e1, e2⟩ := exists_of_agreementOf_outcome t hto
  have hy : y = xstar := by
    by_cases hp : proposerAt xs.length = i
    · have hne : (altOffersForm X).player (rounds xs ++ [Sum.inl y]) ≠ i := by
        rw [altOffersForm_player, altPlayer_rounds_propose, ← hp]
        exact responderAt_ne_proposerAt _
      rw [act_eq_of_others_eq (F := altOffersForm X) ht _ hne, acceptOnlyProfile,
        act_altProfile, altChoice_propose] at e2
      simpa using e2
    · have hne : (altOffersForm X).player (rounds xs) ≠ i := by
        rw [altOffersForm_player, altPlayer_rounds]
        exact hp
      rw [act_eq_of_others_eq (F := altOffersForm X) ht _ hne, acceptOnlyProfile,
        act_altProfile, altChoice_rounds] at e1
      simpa using e1.symm
  subst hy
  exact (G.isBargainingPref i).pref_of_le_period y (Nat.zero_le _)

open Classical in
/-- The response rule of O&R p. 121 (the alternative equilibrium): after the proposal `x` in
period `t` the responder `i` accepts iff `(x, t) ≿ᵢ (x*, t)`. -/
noncomputable def acceptIfResp [TopologicalSpace X] (G : AlternatingOffersGame X) (xstar : X)
    (h : List (X ⊕ Bool)) : Bool :=
  decide (∃ y, h.getLast? = some (Sum.inl y) ∧
    G.pref (responderAt (h.length / 2)) (some (y, h.length / 2)) (some (xstar, h.length / 2)))

/-- The alternative Nash equilibrium of O&R p. 121: both players always propose `x*`, and each
player `i` accepts a proposal `x` in period `t` iff `(x, t) ≿ᵢ (x*, t)`. -/
noncomputable def acceptIfProfile [TopologicalSpace X] (G : AlternatingOffersGame X)
    (xstar : X) : Profile (altOffersForm X).Strategy :=
  altProfile (fun _ => xstar) (acceptIfResp G xstar)

theorem acceptIfResp_propose_iff [TopologicalSpace X] (G : AlternatingOffersGame X)
    (xstar : X) (xs : List X) (y : X) :
    acceptIfResp G xstar (rounds xs ++ [Sum.inl y]) = true ↔
      G.pref (responderAt xs.length) (some (y, xs.length)) (some (xstar, xs.length)) := by
  have h2 : (2 * xs.length + 1) / 2 = xs.length := by omega
  simp [acceptIfResp, h2]

/-- The outcome of the alternative profile is the immediate agreement on `x*`. -/
theorem acceptIfProfile_outcome [TopologicalSpace X] (G : AlternatingOffersGame X) (xstar : X) :
    agreementOf ((altOffersForm X).outcome (acceptIfProfile G xstar)).1 = some (xstar, 0) := by
  change agreementOf ((altOffersForm X).outcomeFrom _ (rounds []) (rounds_mem [])).1 = _
  rw [outcomeFrom_rounds_propose _ [] (isNonterminal_rounds_of [] xstar) (y := xstar)
    (by rw [acceptIfProfile, act_altProfile, altChoice_rounds])]
  refine agreementOf_outcomeFrom_accept _ [] xstar ?_
  rw [acceptIfProfile, act_altProfile, altChoice_propose]
  exact congrArg Sum.inr
    ((acceptIfResp_propose_iff G xstar [] xstar).mpr ((G.isBargainingPref _).isPreference.refl _))

/-- **Claim** (O&R, §7.2, p. 121), the alternative equilibrium, corrected: the profile in which
both players always propose `x*` and each player `i` accepts a proposal `x` in period `t` iff
`(x, t) ≿ᵢ (x*, t)` has outcome `(x*, 0)`, and it is a Nash equilibrium provided that no
agreement that one player weakly prefers to `x*` is strictly better than `x*` for the other
(`hx`; this holds in split-the-pie, `splitThePie_pref_of_pref_other`, but not for an
inefficient `x*`, `claim_7_2_l_printed_false`). -/
theorem claim_7_2_l [TopologicalSpace X] (G : AlternatingOffersGame X) (xstar : X)
    (hx : ∀ i j : Fin 2, i ≠ j → ∀ x : X,
      G.pref j (some (x, 0)) (some (xstar, 0)) → G.pref i (some (xstar, 0)) (some (x, 0))) :
    agreementOf ((altOffersForm X).outcome (acceptIfProfile G xstar)).1 = some (xstar, 0) ∧
      G.toExtensiveGame.IsNashEquilibrium (acceptIfProfile G xstar) := by
  have hout := acceptIfProfile_outcome G xstar
  refine ⟨hout, fun i t ht => ?_⟩
  change G.pref i (agreementOf ((altOffersForm X).outcome (acceptIfProfile G xstar)).1)
    (agreementOf ((altOffersForm X).outcome t).1)
  rw [hout]
  have hb := G.isBargainingPref i
  rcases hto : agreementOf ((altOffersForm X).outcome t).1 with _ | ⟨y, k⟩
  · exact hb.agree_pref_disagree xstar 0
  obtain ⟨xs, rfl, e1, e2⟩ := exists_of_agreementOf_outcome t hto
  by_cases hp : proposerAt xs.length = i
  · have hne : (altOffersForm X).player (rounds xs ++ [Sum.inl y]) ≠ i := by
      rw [altOffersForm_player, altPlayer_rounds_propose, ← hp]
      exact responderAt_ne_proposerAt _
    rw [act_eq_of_others_eq (F := altOffersForm X) ht _ hne, acceptIfProfile,
      act_altProfile, altChoice_propose] at e2
    have hj : G.pref (responderAt xs.length) (some (y, xs.length)) (some (xstar, xs.length)) :=
      (acceptIfResp_propose_iff G xstar xs y).mp (Sum.inr.inj e2)
    have hj0 := ((G.isBargainingPref _).stationary_same y xstar xs.length).mp hj
    have hij : i ≠ responderAt xs.length := by
      rw [← hp]
      exact (responderAt_ne_proposerAt _).symm
    have hi0 := hx i _ hij y hj0
    exact hb.isPreference.trans _ _ _ (hb.pref_of_le_period xstar (Nat.zero_le xs.length))
      ((hb.stationary_same xstar y xs.length).mpr hi0)
  · have hne : (altOffersForm X).player (rounds xs) ≠ i := by
      rw [altOffersForm_player, altPlayer_rounds]
      exact hp
    rw [act_eq_of_others_eq (F := altOffersForm X) ht _ hne, acceptIfProfile,
      act_altProfile, altChoice_rounds] at e1
    have hy : y = xstar := by simpa using e1.symm
    subst hy
    exact hb.pref_of_le_period y (Nat.zero_le _)

/-- In split-the-pie the condition of `claim_7_2_l` holds for every `x*`: if `j` weakly
prefers `x` to `x*` (`xⱼ ≥ x*ⱼ`) then `xᵢ ≤ x*ᵢ`. -/
theorem splitThePie_pref_of_pref_other {r : Fin 2 → Option (Pie × ℕ) → Option (Pie × ℕ) → Prop}
    (hs : ∀ i, IsSplitThePiePref i (r i)) (xstar : Pie) :
    ∀ i j : Fin 2, i ≠ j → ∀ x : Pie,
      r j (some (x, 0)) (some (xstar, 0)) → r i (some (xstar, 0)) (some (x, 0)) := by
  intro i j hij x hj
  rw [(hs j).pie_desirable] at hj
  rw [(hs i).pie_desirable]
  have h1 := x.add_eq_one
  have h2 := xstar.add_eq_one
  fin_cases i <;> fin_cases j <;> simp at hij hj ⊢ <;> linarith

/-- **Claim** (O&R, §7.2, p. 121), the alternative equilibrium in split-the-pie (the case used
for the incredible threat): for every `x*` the profile of `claim_7_2_l` is a Nash equilibrium
with outcome `(x*, 0)`. -/
theorem claim_7_2_l_splitThePie (G : AlternatingOffersGame Pie)
    (hs : ∀ i, IsSplitThePiePref i (G.pref i)) (xstar : Pie) :
    agreementOf ((altOffersForm Pie).outcome (acceptIfProfile G xstar)).1 = some (xstar, 0) ∧
      G.toExtensiveGame.IsNashEquilibrium (acceptIfProfile G xstar) :=
  claim_7_2_l G xstar (splitThePie_pref_of_pref_other hs xstar)

/-- The hypothesis bundle `IsSplitThePiePref` holds for the concrete game `splitThePieHalf`. -/
theorem splitThePieHalf_isSplitThePiePref (i : Fin 2) :
    IsSplitThePiePref i (splitThePieHalf.pref i) :=
  (splitPiePref_half_id i).2

/-- **Claim** (O&R, §7.2, p. 121), instance: in `splitThePieHalf` the alternative profile with
`x* = (1/2, 1/2)` is a Nash equilibrium. -/
theorem claim_7_2_l_instance :
    splitThePieHalf.toExtensiveGame.IsNashEquilibrium (acceptIfProfile splitThePieHalf
      (pieOf 0 (1 / 2))) :=
  (claim_7_2_l_splitThePie splitThePieHalf splitThePieHalf_isSplitThePiePref _).2

/-- A split-the-pie set of agreements on which both players care only about player 1's share
(`δᵗ x₁`, `D` valued `0`): it satisfies C1-C4, and `(0, 1)` is an inefficient agreement. -/
noncomputable def player1ShareGame : AlternatingOffersGame Pie where
  pref _ := UtilityPref (discVal (1 / 2) fun x : Pie => x.1 0)
  isBargainingPref _ := claim_7_2_f (by norm_num) (by norm_num)
    ((continuous_apply 0).comp continuous_subtype_val) (fun x => x.nonneg 0) fun _ _ => Iff.rfl

/-- **Claim** (O&R, §7.2, p. 121), the alternative equilibrium as printed ("for any `x* ∈ X`
... each player `i` could accept a proposal `x` in period `t` iff `(x, t) ≿ᵢ (x*, t)`") is
false: in `player1ShareGame` with `x* = (0, 1)`, player 2 accepts every proposal, so player 1
gains by proposing `(1, 0)`. -/
theorem claim_7_2_l_printed_false :
    ∃ (G : AlternatingOffersGame Pie) (xstar : Pie),
      ¬G.toExtensiveGame.IsNashEquilibrium (acceptIfProfile G xstar) := by
  classical
  refine ⟨player1ShareGame, pieOf 0 0, fun hne => ?_⟩
  set r := acceptIfResp player1ShareGame (pieOf 0 0) with hr
  let p' : List (Pie ⊕ Bool) → Pie := fun h =>
    if proposerAt (h.length / 2) = 0 then pieOf 0 1 else pieOf 0 0
  let t : Profile (altOffersForm Pie).Strategy := altProfile p' r
  have ht : others t 0 = others (acceptIfProfile player1ShareGame (pieOf 0 0)) 0 := by
    funext j g
    apply Subtype.ext
    change altChoice p' r g.1 = altChoice (fun _ => pieOf 0 0) r g.1
    have hp : altPlayer g.1 ≠ 0 := by
      have := g.2.2
      simp only [altOffersForm_player] at this
      rw [this]
      exact j.2
    unfold altChoice
    split_ifs with he
    · have : proposerAt (g.1.length / 2) ≠ 0 := by
        simpa [altPlayer, he] using hp
      simp [p', this]
    · rfl
  have h0 : (0 : ℝ) ≤ 1 := zero_le_one
  have hout : agreementOf ((altOffersForm Pie).outcome t).1 = some (pieOf 0 1, 0) := by
    change agreementOf ((altOffersForm Pie).outcomeFrom _ (rounds []) (rounds_mem [])).1 = _
    rw [outcomeFrom_rounds_propose _ [] (isNonterminal_rounds_of [] (pieOf 0 1))
      (y := pieOf 0 1) (by rw [act_altProfile, altChoice_rounds]; simp [p', proposerAt])]
    refine agreementOf_outcomeFrom_accept _ [] (pieOf 0 1) ?_
    rw [act_altProfile, altChoice_propose]
    refine congrArg Sum.inr ((acceptIfResp_propose_iff _ _ [] _).mpr ?_)
    change (1 / 2 : ℝ) ^ 0 * (pieOf 0 0).1 0 ≤ (1 / 2 : ℝ) ^ 0 * (pieOf 0 1).1 0
    rw [pieOf_apply_self 0 le_rfl h0, pieOf_apply_self 0 h0 le_rfl]
    norm_num
  have := hne 0 t ht
  change UtilityPref _ (agreementOf ((altOffersForm Pie).outcome
    (acceptIfProfile player1ShareGame (pieOf 0 0))).1)
    (agreementOf ((altOffersForm Pie).outcome t).1) at this
  rw [acceptIfProfile_outcome, hout] at this
  change (1 / 2 : ℝ) ^ 0 * (pieOf 0 1).1 0 ≤ (1 / 2 : ℝ) ^ 0 * (pieOf 0 0).1 0 at this
  rw [pieOf_apply_self 0 le_rfl h0, pieOf_apply_self 0 h0 le_rfl] at this
  norm_num at this

/-! ### Nash equilibria with delayed agreement (p. 121) -/

theorem pieOf_apply_other {i j : Fin 2} (hij : i ≠ j) (a : ℝ) :
    (pieOf j a).1 i = 1 - clamp01 a := by
  simp [pieOf, hij]

open Classical in
/-- The delay profile of O&R p. 121 (split-the-pie): through period `T − 1` each player demands
the whole pie and rejects every proposal; from period `T` on each player proposes `x` and
accepts only `x`. -/
noncomputable def delayProfile (x : Pie) (T : ℕ) : Profile (altOffersForm Pie).Strategy :=
  altProfile (fun h => if h.length / 2 < T then pieOf (proposerAt (h.length / 2)) 1 else x)
    fun h => if h.length / 2 < T then false else decide (h.getLast? = some (Sum.inl x))

theorem delayProfile_act_rounds (x : Pie) (T : ℕ) (xs : List Pie)
    (hn : (altOffersForm Pie).IsNonterminal (rounds xs)) :
    (altOffersForm Pie).act (delayProfile x T) (rounds xs) hn =
      Sum.inl (if xs.length < T then pieOf (proposerAt xs.length) 1 else x) := by
  rw [delayProfile, act_altProfile, altChoice_rounds]
  simp

theorem delayProfile_act_propose_iff (x : Pie) (T : ℕ) (xs : List Pie) (y : Pie) :
    (altOffersForm Pie).act (delayProfile x T) (rounds xs ++ [Sum.inl y])
      (isNonterminal_rounds_propose xs y) = Sum.inr true ↔ T ≤ xs.length ∧ y = x := by
  have h2 : (2 * xs.length + 1) / 2 = xs.length := by omega
  rw [delayProfile, act_altProfile, altChoice_propose]
  by_cases hlt : xs.length < T
  · simp [h2, hlt]
  · simp [h2, hlt, not_lt.mp hlt]

theorem delayProfile_act_propose_of_lt (x : Pie) {T : ℕ} {xs : List Pie} (y : Pie)
    (hlt : xs.length < T) :
    (altOffersForm Pie).act (delayProfile x T) (rounds xs ++ [Sum.inl y])
      (isNonterminal_rounds_propose xs y) = Sum.inr false := by
  have h2 : (2 * xs.length + 1) / 2 = xs.length := by omega
  rw [delayProfile, act_altProfile, altChoice_propose]
  simp [h2, hlt]

/-- The outcome of the delay profile is the agreement on `x` in period `T`. -/
theorem delayProfile_outcome (x : Pie) (T : ℕ) :
    agreementOf ((altOffersForm Pie).outcome (delayProfile x T)).1 = some (x, T) := by
  suffices key : ∀ n (xs : List Pie), xs.length + n = T →
      agreementOf ((altOffersForm Pie).outcomeFrom (delayProfile x T) (rounds xs)
        (rounds_mem xs)).1 = some (x, T) from key T [] (by simp)
  intro n
  induction n with
  | zero =>
    intro xs hxs
    rw [outcomeFrom_rounds_propose _ xs (isNonterminal_rounds_of xs x) (y := x)
      (by rw [delayProfile_act_rounds]; simp [← hxs]),
      agreementOf_outcomeFrom_accept _ xs x
        ((delayProfile_act_propose_iff x T xs x).mpr ⟨by omega, rfl⟩), ← hxs]
    rfl
  | succ n ih =>
    intro xs hxs
    have hlt : xs.length < T := by omega
    rw [outcomeFrom_rounds_propose _ xs (isNonterminal_rounds_of xs x)
      (y := pieOf (proposerAt xs.length) 1) (by rw [delayProfile_act_rounds]; simp [hlt]),
      outcomeFrom_propose_reject _ xs _ (delayProfile_act_propose_of_lt x _ hlt)]
    exact ih _ (by simp only [List.length_append, List.length_singleton]; omega)

/-- **Claim** (O&R, §7.2, p. 121). In a split-the-pie game, for every agreement `x` and period
`T` there is a Nash equilibrium whose outcome is the acceptance of `x` in period `T`: through
period `T − 1` each player demands the whole pie and rejects all proposals, and from period
`T` on proposes `x` and accepts only `x` (`delayProfile`). A deviator obtains either nothing
before `T` (worth no more than `D`), or `x` no earlier than `T`, or `D`. -/
theorem claim_7_2_m (G : AlternatingOffersGame Pie) (hs : ∀ i, IsSplitThePiePref i (G.pref i))
    (x : Pie) (T : ℕ) :
    agreementOf ((altOffersForm Pie).outcome (delayProfile x T)).1 = some (x, T) ∧
      G.toExtensiveGame.IsNashEquilibrium (delayProfile x T) := by
  refine ⟨delayProfile_outcome x T, fun i t ht => ?_⟩
  change G.pref i (agreementOf ((altOffersForm Pie).outcome (delayProfile x T)).1)
    (agreementOf ((altOffersForm Pie).outcome t).1)
  rw [delayProfile_outcome]
  have hb := G.isBargainingPref i
  rcases hto : agreementOf ((altOffersForm Pie).outcome t).1 with _ | ⟨y, k⟩
  · exact hb.agree_pref_disagree x T
  obtain ⟨xs, rfl, e1, e2⟩ := exists_of_agreementOf_outcome t hto
  by_cases hp : proposerAt xs.length = i
  · have hne : (altOffersForm Pie).player (rounds xs ++ [Sum.inl y]) ≠ i := by
      rw [altOffersForm_player, altPlayer_rounds_propose, ← hp]
      exact responderAt_ne_proposerAt _
    rw [act_eq_of_others_eq (F := altOffersForm Pie) ht _ hne] at e2
    obtain ⟨hT, rfl⟩ := (delayProfile_act_propose_iff _ T xs y).mp e2
    exact hb.pref_of_le_period _ hT
  · have hne : (altOffersForm Pie).player (rounds xs) ≠ i := by
      rw [altOffersForm_player, altPlayer_rounds]
      exact hp
    rw [act_eq_of_others_eq (F := altOffersForm Pie) ht _ hne, delayProfile_act_rounds] at e1
    by_cases hlt : xs.length < T
    · simp only [hlt, ↓reduceIte, Sum.inl.injEq] at e1
      have hyi : y.1 i = 0 := by
        rw [← e1, pieOf_apply_other (Ne.symm hp), clamp01_of_mem zero_le_one le_rfl]
        ring
      have h0 : (0 : ℝ) ≤ 1 := zero_le_one
      have h3 : G.pref i (some (pieOf i 0, 0)) (some (y, 0)) :=
        ((hs i).pie_desirable _ _ 0).mpr (by rw [hyi, pieOf_apply_self i le_rfl h0])
      exact hb.isPreference.trans _ _ _ (hb.agree_pref_disagree x T)
        (hb.isPreference.trans _ _ _ (hs i).disagreement.1
          (hb.isPreference.trans _ _ _ h3 (hb.pref_of_le_period y (Nat.zero_le _))))
    · simp only [hlt, ↓reduceIte, Sum.inl.injEq] at e1
      subst e1
      exact hb.pref_of_le_period x (not_lt.mp hlt)

/-- **Claim** (O&R, §7.2, p. 121), instance: in `splitThePieHalf` the delay profile with
`x = (1/2, 1/2)` and `T = 3` is a Nash equilibrium with outcome `((1/2, 1/2), 3)`. -/
theorem claim_7_2_m_instance :
    agreementOf ((altOffersForm Pie).outcome (delayProfile (pieOf 0 (1 / 2)) 3)).1 =
        some (pieOf 0 (1 / 2), 3) ∧
      splitThePieHalf.toExtensiveGame.IsNashEquilibrium (delayProfile (pieOf 0 (1 / 2)) 3) :=
  claim_7_2_m splitThePieHalf splitThePieHalf_isSplitThePiePref _ _

/-! ### Incredible threats (p. 121) -/

/-- **Claim** (O&R, §7.2, p. 121), incredible threats. In a split-the-pie game, let
`(x*, 0) ≻₂ (x*, 1)`. Then (by the continuity of the preferences) for every `ε > 0` there is an
agreement `x` with `x*₂ − ε < x₂ < x*₂`, `(x, 0) ≻₁ (x*, 0)` and `(x, 0) ≻₂ (x*, 1)`. The
profile in which both players always propose `x*` and player `i` accepts `x` in period `t` iff
`(x, t) ≿ᵢ (x*, t)` is a Nash equilibrium (`claim_7_2_l_splitThePie`), but player 2's threat to
reject such an `x` is incredible: rejecting leads to `(x*, 1)`, worse for him than accepting,
so the profile is not a subgame perfect equilibrium. (`x*₂ > 0` follows from the hypothesis by
C1 and the split-the-pie properties.) -/
theorem claim_7_2_n (G : AlternatingOffersGame Pie) (hs : ∀ i, IsSplitThePiePref i (G.pref i))
    (xstar : Pie) (h2 : Strict (G.pref 1) (some (xstar, 0)) (some (xstar, 1))) :
    (∀ ε > 0, ∃ x : Pie, xstar.1 1 - ε < x.1 1 ∧ x.1 1 < xstar.1 1 ∧
      Strict (G.pref 0) (some (x, 0)) (some (xstar, 0)) ∧
      Strict (G.pref 1) (some (x, 0)) (some (xstar, 1))) ∧
    G.toExtensiveGame.IsNashEquilibrium (acceptIfProfile G xstar) ∧
    ¬G.toExtensiveGame.IsSubgamePerfect (acceptIfProfile G xstar) := by
  have hb1 := G.isBargainingPref 1
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hpos : 0 < xstar.1 1 := by
    by_contra hc
    have h0 : xstar.1 1 = 0 := le_antisymm (not_lt.mp hc) (xstar.nonneg 1)
    apply h2.2
    have e3 : G.pref 1 (some (pieOf 1 0, 0)) (some (xstar, 0)) :=
      ((hs 1).pie_desirable _ _ 0).mpr (by rw [h0, pieOf_apply_self 1 le_rfl h01])
    exact hb1.isPreference.trans _ _ _ (hb1.agree_pref_disagree xstar 1)
      (hb1.isPreference.trans _ _ _ (hs 1).disagreement.1 e3)
  have hexists : ∀ ε > 0, ∃ x : Pie, xstar.1 1 - ε < x.1 1 ∧ x.1 1 < xstar.1 1 ∧
      Strict (G.pref 0) (some (x, 0)) (some (xstar, 0)) ∧
      Strict (G.pref 1) (some (x, 0)) (some (xstar, 1)) := by
    intro ε hε
    set e := min ε (xstar.1 1) / 2 with he
    have he0 : 0 < e := by positivity
    have heε : e < ε := by
      have := min_le_left ε (xstar.1 1)
      linarith
    have hec : e < xstar.1 1 := by
      have := min_le_right ε (xstar.1 1)
      linarith
    have hle1 := xstar.le_one 1
    let a : ℕ → ℝ := fun n => xstar.1 1 - e * (1 / ((n : ℝ) + 1))
    have hfrac : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
        have := Nat.cast_nonneg (α := ℝ) n
        linarith
      exact ⟨by positivity, (div_le_one (by linarith)).mpr hn⟩
    have ha_lt : ∀ n, a n < xstar.1 1 := fun n => by
      have := mul_pos he0 (hfrac n).1
      simp only [a]
      linarith
    have ha_ge : ∀ n, xstar.1 1 - e ≤ a n := fun n => by
      have := mul_le_of_le_one_right he0.le (hfrac n).2
      simp only [a]
      linarith
    let xn : ℕ → Pie := fun n => pieOf 1 (a n)
    have hshare : ∀ n, (xn n).1 1 = a n := fun n =>
      pieOf_apply_self 1 (by linarith [ha_ge n]) (by linarith [ha_lt n])
    have hstrict0 : ∀ n, Strict (G.pref 0) (some (xn n, 0)) (some (xstar, 0)) := by
      intro n
      have hsum := (xn n).add_eq_one
      have hsum' := xstar.add_eq_one
      have hlt := ha_lt n
      rw [← hshare n] at hlt
      refine ⟨((hs 0).pie_desirable _ _ 0).mpr (by linarith), fun h => ?_⟩
      have := ((hs 0).pie_desirable _ _ 0).mp h
      linarith
    have hconv : Tendsto xn atTop (𝓝 xstar) := by
      have ha : Tendsto a atTop (𝓝 (xstar.1 1)) := by
        have := tendsto_const_nhds (x := xstar.1 1) |>.sub
          (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul e)
        simpa [a, one_div] using this
      have := ((continuous_pieOf 1).tendsto (xstar.1 1)).comp ha
      rwa [pieOf_self] at this
    obtain ⟨n, hn⟩ : ∃ n, Strict (G.pref 1) (some (xn n, 0)) (some (xstar, 1)) := by
      by_contra hno
      have hall : ∀ n, G.pref 1 (some (xstar, 1)) (some (xn n, 0)) := fun n => by
        rcases hb1.isPreference.complete (some (xstar, 1)) (some (xn n, 0)) with h | h
        · exact h
        · by_contra hc
          exact hno ⟨n, h, hc⟩
      exact h2.2 (hb1.continuous (fun _ => xstar) xn xstar xstar 1 0 tendsto_const_nhds hconv
        hall)
    refine ⟨xn n, ?_, ?_, hstrict0 n, hn⟩
    · rw [hshare n]
      linarith [ha_ge n]
    · rw [hshare n]
      exact ha_lt n
  refine ⟨hexists, (claim_7_2_l_splitThePie G hs xstar).2, fun hspe => ?_⟩
  obtain ⟨x, -, hxlt, -, hx1⟩ := hexists 1 one_pos
  have hd := ExtensiveGame.IsSubgamePerfect.noProfitableOneDeviation hspe
  have hmem : rounds [] ++ [Sum.inl x] ++ [Sum.inr true] ∈ (altOffersForm Pie).H := by
    simpa using rounds_respond_mem [] x true
  have hdev := hd (rounds [] ++ [Sum.inl x]) (isNonterminal_rounds_propose [] x) (Sum.inr true)
    hmem
  change G.pref (altPlayer (rounds [] ++ [Sum.inl x]))
    (agreementOf ((altOffersForm Pie).outcomeFrom (acceptIfProfile G xstar)
      (rounds [] ++ [Sum.inl x]) (rounds_propose_mem [] x)).1)
    (agreementOf ((altOffersForm Pie).outcomeFrom (acceptIfProfile G xstar)
      (rounds [] ++ [Sum.inl x] ++ [Sum.inr true]) hmem).1) at hdev
  have hresp : responderAt (List.length ([] : List Pie)) = 1 := by simp [responderAt]
  rw [altPlayer_rounds_propose, hresp] at hdev
  -- player 2 rejects `x`: the outcome is `(x*, 1)`
  have hrej : (altOffersForm Pie).act (acceptIfProfile G xstar) (rounds [] ++ [Sum.inl x])
      (isNonterminal_rounds_propose [] x) = Sum.inr false := by
    rw [acceptIfProfile, act_altProfile, altChoice_propose]
    cases hacc : acceptIfResp G xstar (rounds [] ++ [Sum.inl x])
    · rfl
    · exfalso
      have h := (acceptIfResp_propose_iff G xstar [] x).mp hacc
      rw [hresp] at h
      have := ((hs 1).pie_desirable _ _ 0).mp h
      linarith
  have hacc : (altOffersForm Pie).act (acceptIfProfile G xstar) (rounds [x] ++ [Sum.inl xstar])
      (isNonterminal_rounds_propose [x] xstar) = Sum.inr true := by
    rw [acceptIfProfile, act_altProfile, altChoice_propose]
    exact congrArg Sum.inr ((acceptIfResp_propose_iff G xstar [x] xstar).mpr
      ((G.isBargainingPref _).isPreference.refl _))
  have hrej' : ([] : List Pie) ++ [x] = [x] := rfl
  rw [outcomeFrom_propose_reject _ [] x hrej] at hdev
  rw [(altOffersForm Pie).outcomeFrom_congr _ (congrArg rounds hrej') _ (rounds_mem [x]),
    outcomeFrom_rounds_propose _ [x] (isNonterminal_rounds_of [x] xstar) (y := xstar)
      (by rw [acceptIfProfile, act_altProfile, altChoice_rounds]),
    agreementOf_outcomeFrom_accept _ [x] xstar hacc] at hdev
  -- accepting `x` gives `(x, 0)`
  have e : agreementOf ((altOffersForm Pie).outcomeFrom (acceptIfProfile G xstar)
      (rounds [] ++ [Sum.inl x] ++ [Sum.inr true]) hmem).1 = some (x, 0) := by
    rw [(altOffersForm Pie).outcomeFrom_congr _
        (show rounds [] ++ [Sum.inl x] ++ [Sum.inr true] = rounds [] ++ [Sum.inl x, Sum.inr true]
          by simp) _ (rounds_respond_mem [] x true),
      (altOffersForm Pie).outcomeFrom_of_isFiniteTerminal _ (isFiniteTerminal_accept [] x)]
    exact agreementOf_accept [] x
  rw [e] at hdev
  exact hx1.2 hdev

/-- **Claim** (O&R, §7.2, p. 121), instance: in `splitThePieHalf` with `x* = (1/2, 1/2)` the
hypothesis `(x*, 0) ≻₂ (x*, 1)` holds, so the alternative Nash equilibrium is not subgame
perfect. -/
theorem claim_7_2_n_instance :
    splitThePieHalf.toExtensiveGame.IsNashEquilibrium
        (acceptIfProfile splitThePieHalf (pieOf 0 (1 / 2))) ∧
      ¬splitThePieHalf.toExtensiveGame.IsSubgamePerfect
        (acceptIfProfile splitThePieHalf (pieOf 0 (1 / 2))) := by
  have hx : (pieOf 0 (1 / 2 : ℝ)).1 1 = 1 / 2 := by
    rw [pieOf_apply_other (by decide), clamp01_of_mem (by norm_num) (by norm_num)]
    norm_num
  have h2 : Strict (splitThePieHalf.pref 1) (some (pieOf 0 (1 / 2), 0))
      (some (pieOf 0 (1 / 2), 1)) := by
    change (1 / 2 : ℝ) ^ 1 * (pieOf 0 (1 / 2 : ℝ)).1 1 ≤ (1 / 2 : ℝ) ^ 0 * (pieOf 0 (1 / 2)).1 1 ∧
      ¬(1 / 2 : ℝ) ^ 0 * (pieOf 0 (1 / 2 : ℝ)).1 1 ≤ (1 / 2 : ℝ) ^ 1 * (pieOf 0 (1 / 2)).1 1
    rw [hx]
    norm_num
  have := claim_7_2_n splitThePieHalf splitThePieHalf_isSplitThePiePref _ h2
  exact ⟨this.2.1, this.2.2⟩

/-- **Claim** (O&R, §7.2, p. 121), the precise content of "the notion of subgame perfect
equilibrium is designed to isolate equilibria in which no player's strategy has this
unattractive property": in a subgame perfect equilibrium no player can gain by changing his
action after any single history, in particular no responder rejects a proposal that he prefers
to the outcome that follows the rejection (project 05's
`ExtensiveGame.IsSubgamePerfect.noProfitableOneDeviation`; the converse is `exercise_123_1`). -/
theorem claim_7_2_o [TopologicalSpace X] (G : AlternatingOffersGame X)
    {s : Profile G.toExtensiveGame.form.Strategy} (hs : G.toExtensiveGame.IsSubgamePerfect s) :
    G.toExtensiveGame.NoProfitableOneDeviation s :=
  ExtensiveGame.IsSubgamePerfect.noProfitableOneDeviation hs

end OR.BargainingGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Rubinstein's theorem (O&R §7.3.1, pp. 121-125)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 7, §7.3.1 "Characterization"
(pp. 121-125): assumptions A1-A4, the Pareto frontier, Proposition 122.1 (existence and
essential uniqueness of the subgame perfect equilibrium of a bargaining game of alternating
offers) and its proof (Steps 1-3).

## Contents

* **Outcome calculus** for histories of types I and II (`cellFrom`, `cellFrom_accept`,
  `cellFrom_reject`, `cellFrom_rounds_eq`, `cellFrom_propose_cases`, `le_of_cellFrom_rounds`) and
  one-shot optimality in an SPE (`spe_propose_pref`, `spe_respond_pref`).
* **Assumptions** (p. 122): `AssumptionA1`-`AssumptionA4`, `IsBestAgreement`, `IsEfficient`,
  `paretoFrontier` (the definition of the Pareto frontier), `IsRubinsteinPair` (the solutions of
  (122.2)).
* **Existence** (pp. 122-123): `rubinsteinProfile` (the stationary profile), its outcomes
  (`rubinsteinProfile_cell_rounds`, `rubinsteinProfile_cell_propose`), `claim_7_3_e` (the one
  deviation property, alias of Exercise 123.1), `claim_7_3_f` (the responder's optimality, as
  in the book), `claim_7_3_f2` (the proposer's optimality, omitted by the book),
  `rubinsteinProfile_isSubgamePerfect`, `proposition_122_1_existence`.
* **Utilities and the frontier function** (p. 123): `pref_zero_iff`, `u_nonneg`,
  `AssumptionA3.false_of_le`, `eq_of_isEfficient_of_eq`, `claim_7_3_l` (`uⱼ(bⁱ) = 0`),
  `frontierFn` (`φ`), `FrontierAttains` (the corrected frontier hypothesis),
  `exists_isEfficient_eq`, `continuousOn_Icc_of_strictAntiOn`, `claim_7_3_j`, and
  `claim_7_3_j_printed_false` (a compact connected polyline satisfying A1-A3 whose frontier
  has a gap).
* **The Shaked-Sutton core** (p. 124): `shakedSutton_core`, an abstract statement about a
  strictly decreasing continuous `φ` and four numbers satisfying (123.2), (124.1) and their
  mirror images, reusable for the variants of §7.4.
* **SPE payoffs** (p. 123): `contPay`, `propPay` (payoffs measured from a history),
  `contPay_cases`, `propPay_cases`, `spe_propPay_le`, `spe_le_propPay`, `spe_accept_of_lt`,
  `spe_reject_of_lt`; the standing hypotheses `RubinsteinHyp` (`rubinsteinHyp_of_assumptions`);
  the definition `speValues`, `speSup` (`Mᵢ(Gᵢ)`), `speInf` (`mᵢ(Gᵢ)`); `claim_7_3_h` (all
  subgames beginning with a proposal of `i` are identical).
* **Step 1**: `eq_123_2`, `eq_124_1`, `eq_124_mirror_1`, `eq_124_mirror_2`,
  `frontierFn_fixed_unique`, `step_1`, `step_1_value`, `claim_7_3_k`-`claim_7_3_q`.
  **Steps 2 and 3**: `step_2`, `step_3`.
* **Proposition 122.1**: `proposition_122_1` (alias `rubinstein_theorem`),
  `proposition_122_1_player1`, `claim_7_3_r` (player 2's proposals in `G₂`), `claim_7_3_g`
  (essential uniqueness), `claim_7_3_s` (uniqueness when every agreement is efficient),
  `proposition_122_1_printed_false` (the one-agreement game), and the instance
  `proposition_122_1_splitThePieHalf` (split-the-pie, `δ = 1/2`, linear utilities).

## Departures

* The proof of the characterisation uses the book's representation `δᵗ uᵢ(x)` (common `δ`, `D`
  valued `0`) as a hypothesis (Fishburn and Rubinstein's theorem is not proved, see
  `AlternatingOffers`), with `uᵢ` continuous.
* The book's "by the connectedness of `X` and the continuity of the preference relations the
  domain of `φ` is an interval" is false (`claim_7_3_j_printed_false`); it is replaced by the
  explicit hypothesis `FrontierAttains` (every preference level of each player is attained by
  an efficient agreement), with `X` connected; `φ`'s continuity is then proved
  (`claim_7_3_j`).
* `Mᵢ(Gᵢ)`, `mᵢ(Gᵢ)` include equilibria ending in disagreement (payoff `0`); Step 1 shows there
  are none. They range over the SPE continuation payoffs at every history at which `i`
  proposes, which by `claim_7_3_h` are the SPE payoffs of `Gᵢ`.
* Step 2 needs A3 (the book cites A1) and the positivity `u₁(x*) > 0`, `u₂(y*) > 0`, which
  requires two distinct agreements: with a single agreement the characterisation fails
  (`proposition_122_1_printed_false`); A1 is never used.
* The existence check is done for both the responder and the proposer.
-/

namespace OR.BargainingGames

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation Filter Topology

variable {X : Type*}

/-! ### Outcome calculus for histories of types I and II -/

/-- The member of `(X × T) ∪ {D}` (`some (x, t)` or `none`) reached by the profile `s` from the
history `h`. -/
noncomputable def cellFrom (s : Profile (altOffersForm X).Strategy) (h : List (X ⊕ Bool))
    (hh : h ∈ (altOffersForm X).H) : Option (X × ℕ) :=
  agreementOf ((altOffersForm X).outcomeFrom s h hh).1

theorem cellFrom_congr (s : Profile (altOffersForm X).Strategy) {h h' : List (X ⊕ Bool)}
    (e : h = h') (hh : h ∈ (altOffersForm X).H) (hh' : h' ∈ (altOffersForm X).H) :
    cellFrom s h hh = cellFrom s h' hh' := by
  subst e
  rfl

/-- After an accepted proposal `y` in period `t = xs.length` the cell is `(y, t)`. -/
theorem cellFrom_accept (s : Profile (altOffersForm X).Strategy) (xs : List X) (y : X) :
    cellFrom s (rounds xs ++ [Sum.inl y, Sum.inr true]) (rounds_respond_mem xs y true) =
      some (y, xs.length) := by
  unfold cellFrom
  rw [(altOffersForm X).outcomeFrom_of_isFiniteTerminal s (isFiniteTerminal_accept xs y)]
  exact agreementOf_accept xs y

/-- After a rejected proposal `y` play continues with the next period. -/
theorem cellFrom_reject (s : Profile (altOffersForm X).Strategy) (xs : List X) (y : X) :
    cellFrom s (rounds xs ++ [Sum.inl y, Sum.inr false]) (rounds_respond_mem xs y false) =
      cellFrom s (rounds (xs ++ [y])) (rounds_mem _) :=
  cellFrom_congr s (rounds_concat xs y).symm _ _

/-- At a history of type I the proposer proposes some `x`, and the cell reached is the one
reached after that proposal. -/
theorem cellFrom_rounds_eq (s : Profile (altOffersForm X).Strategy) (xs : List X)
    (hn : (altOffersForm X).IsNonterminal (rounds xs)) :
    ∃ x, (altOffersForm X).act s (rounds xs) hn = Sum.inl x ∧
      cellFrom s (rounds xs) (rounds_mem xs) =
        cellFrom s (rounds xs ++ [Sum.inl x]) (rounds_propose_mem xs x) := by
  have hm := (altOffersForm X).act_mem s (rounds xs) hn
  have ha : (altOffersForm X).act s (rounds xs) hn ∈ Set.range Sum.inl := by
    rw [← actionSet_rounds xs]
    exact hm
  obtain ⟨x, hx⟩ := ha
  refine ⟨x, hx.symm, ?_⟩
  have e := (altOffersForm X).outcomeFrom_eq_append_act s hn
  have e2 : rounds xs ++ [(altOffersForm X).act s (rounds xs) hn] = rounds xs ++ [Sum.inl x] := by
    rw [← hx]
  change agreementOf _ = agreementOf _
  rw [e]
  exact cellFrom_congr s e2 _ _

/-- At a history of type II the responder accepts (the cell is `(y, t)`) or rejects (the cell is
the one reached from the next period). -/
theorem cellFrom_propose_cases (s : Profile (altOffersForm X).Strategy) (xs : List X) (y : X) :
    ((altOffersForm X).act s (rounds xs ++ [Sum.inl y]) (isNonterminal_rounds_propose xs y) =
        Sum.inr true ∧
      cellFrom s (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y) = some (y, xs.length)) ∨
    ((altOffersForm X).act s (rounds xs ++ [Sum.inl y]) (isNonterminal_rounds_propose xs y) =
        Sum.inr false ∧
      cellFrom s (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y) =
        cellFrom s (rounds (xs ++ [y])) (rounds_mem _)) := by
  have hn := isNonterminal_rounds_propose xs y
  have hm := (altOffersForm X).act_mem s _ hn
  have ha : (altOffersForm X).act s _ hn ∈ Set.range Sum.inr := by
    rw [← actionSet_rounds_propose xs y]
    exact hm
  obtain ⟨b, hb⟩ := ha
  have key : cellFrom s (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y) =
      cellFrom s (rounds xs ++ [Sum.inl y, Sum.inr b]) (rounds_respond_mem xs y b) := by
    have e := (altOffersForm X).outcomeFrom_eq_append_act s hn
    have e2 : rounds xs ++ [Sum.inl y] ++ [(altOffersForm X).act s _ hn] =
        rounds xs ++ [Sum.inl y, Sum.inr b] := by
      rw [← hb]
      simp
    change agreementOf _ = agreementOf _
    rw [e]
    exact cellFrom_congr s e2 _ _
  cases b
  · exact Or.inr ⟨hb.symm, key.trans (cellFrom_reject s xs y)⟩
  · exact Or.inl ⟨hb.symm, key.trans (cellFrom_accept s xs y)⟩

/-- An agreement reached from a history of type I in period `t` is reached in period `t` or
later. -/
theorem le_of_cellFrom_rounds (s : Profile (altOffersForm X).Strategy) (xs : List X) {x : X}
    {k : ℕ} (hc : cellFrom s (rounds xs) (rounds_mem xs) = some (x, k)) : xs.length ≤ k := by
  have : Nonempty X := ⟨x⟩
  have hp := (altOffersForm X).isSeqPrefix_outcomeFrom s (rounds_mem xs)
  unfold cellFrom at hc
  generalize (altOffersForm X).outcomeFrom s (rounds xs) (rounds_mem xs) = z at hc hp
  obtain ⟨z | z, hz⟩ := z
  · obtain ⟨ys, y, rfl⟩ := (isFiniteTerminal_iff z).mp hz
    rw [agreementOf_accept] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    have hpre : rounds xs <+: rounds ys ++ [Sum.inl y, Sum.inr true] := hp
    have hl := hpre.length_le
    simp only [List.length_append, length_rounds, List.length_cons, List.length_nil] at hl
    by_contra hlt
    have he : xs.length = ys.length + 1 := by omega
    have heq : rounds xs = rounds ys ++ [Sum.inl y, Sum.inr true] :=
      hpre.eq_of_length (by simp [he]; ring)
    obtain ⟨zs, w, rfl⟩ : ∃ zs w, xs = zs ++ [w] := by
      rcases List.eq_nil_or_concat xs with h0 | ⟨zs, w, h1⟩
      · simp [h0] at he
      · exact ⟨zs, w, by rw [h1, List.concat_eq_append]⟩
    rw [rounds_concat] at heq
    have hlast := congrArg List.getLast? heq
    simp at hlast
  · simp [agreementOf] at hc

/-- An agreement reached from a history of type II in period `t` is reached in period `t` or
later. -/
theorem le_of_cellFrom_propose (s : Profile (altOffersForm X).Strategy) (xs : List X) (y : X)
    {x : X} {k : ℕ}
    (hc : cellFrom s (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y) = some (x, k)) :
    xs.length ≤ k := by
  rcases cellFrom_propose_cases s xs y with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    omega
  · rw [h] at hc
    have := le_of_cellFrom_rounds s _ hc
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega

/-! ### One-shot optimality in a subgame perfect equilibrium -/

variable [TopologicalSpace X]

/-- In a subgame perfect equilibrium the proposer cannot gain by proposing another agreement
`y` after a history of type I (one deviation, O&R p. 123). -/
theorem spe_propose_pref {G : AlternatingOffersGame X} {s : Profile (altOffersForm X).Strategy}
    (hs : G.toExtensiveGame.IsSubgamePerfect s) (xs : List X) (y : X) :
    G.pref (proposerAt xs.length) (cellFrom s (rounds xs) (rounds_mem xs))
      (cellFrom s (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y)) := by
  have h := hs.noProfitableOneDeviation (rounds xs) (isNonterminal_rounds_of xs y) (Sum.inl y)
    (rounds_propose_mem xs y)
  have hp : G.toExtensiveGame.form.player (rounds xs) = proposerAt xs.length :=
    altPlayer_rounds xs
  rw [hp] at h
  exact h

/-- In a subgame perfect equilibrium the responder cannot gain by changing his response
(`b = true` accept, `b = false` reject) after a history of type II. -/
theorem spe_respond_pref {G : AlternatingOffersGame X} {s : Profile (altOffersForm X).Strategy}
    (hs : G.toExtensiveGame.IsSubgamePerfect s) (xs : List X) (y : X) (b : Bool) :
    G.pref (responderAt xs.length) (cellFrom s (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y))
      (cellFrom s (rounds xs ++ [Sum.inl y, Sum.inr b]) (rounds_respond_mem xs y b)) := by
  have hm : rounds xs ++ [Sum.inl y] ++ [Sum.inr b] ∈ (altOffersForm X).H := by
    simpa using rounds_respond_mem xs y b
  have h := hs.noProfitableOneDeviation (rounds xs ++ [Sum.inl y])
    (isNonterminal_rounds_propose xs y) (Sum.inr b) hm
  have hp : G.toExtensiveGame.form.player (rounds xs ++ [Sum.inl y]) = responderAt xs.length :=
    altPlayer_rounds_propose xs y
  rw [hp] at h
  have e : cellFrom s (rounds xs ++ [Sum.inl y] ++ [Sum.inr b]) hm =
      cellFrom s (rounds xs ++ [Sum.inl y, Sum.inr b]) (rounds_respond_mem xs y b) :=
    cellFrom_congr s (by simp) _ _
  rw [← e]
  exact h

/-! ### Assumptions A1-A4 and the Pareto frontier (p. 122) -/

/-- `b` is a best agreement for player `i`: `(b, 0) ≿ᵢ (x, 0)` for every agreement `x`. -/
def IsBestAgreement (G : AlternatingOffersGame X) (i : Fin 2) (b : X) : Prop :=
  ∀ x, G.pref i (some (b, 0)) (some (x, 0))

/-- **Assumption A1** (O&R, §7.3.1, p. 122). For no two (distinct) agreements `x` and `y` is it
the case that `(x, 0) ∼ᵢ (y, 0)` for both players. -/
def AssumptionA1 (G : AlternatingOffersGame X) : Prop :=
  ∀ x y : X, x ≠ y → ¬∀ i, Indifferent (G.pref i) (some (x, 0)) (some (y, 0))

/-- **Assumption A2** (O&R, §7.3.1, p. 122). `(bⁱ, 1) ∼ⱼ (bⁱ, 0) ∼ⱼ D` for `j ≠ i`, where `bⁱ`
is the best agreement for player `i` (its existence, presupposed by the book, is part of the
assumption). -/
def AssumptionA2 (G : AlternatingOffersGame X) : Prop :=
  ∀ i, ∃ b, IsBestAgreement G i b ∧ ∀ j, j ≠ i →
    Indifferent (G.pref j) (some (b, 1)) (some (b, 0)) ∧ Indifferent (G.pref j) (some (b, 0)) none

/-- **Definition** (O&R, §7.3.1, p. 122). An agreement `x` is *efficient* (a member of the
*Pareto frontier*) if there is no agreement `y` with `(y, 0) ≻ᵢ (x, 0)` for both players. -/
def IsEfficient (G : AlternatingOffersGame X) (x : X) : Prop :=
  ¬∃ y, ∀ i, Strict (G.pref i) (some (y, 0)) (some (x, 0))

/-- **Definition** (O&R, §7.3.1, p. 122). The Pareto frontier of `X`. -/
def paretoFrontier (G : AlternatingOffersGame X) : Set X := {x | IsEfficient G x}

/-- **Assumption A3** (O&R, §7.3.1, p. 122). The Pareto frontier is strictly monotone: if `x` is
efficient there is no other agreement `y` with `(y, 0) ≿ᵢ (x, 0)` for both players. -/
def AssumptionA3 (G : AlternatingOffersGame X) : Prop :=
  ∀ x, IsEfficient G x → ∀ y, y ≠ x → ¬∀ i, G.pref i (some (y, 0)) (some (x, 0))

/-- The pair of efficient agreements `(x*, y*)` solves (122.2) (O&R, p. 122):
`(x*, 1) ∼₁ (y*, 0)` and `(y*, 1) ∼₂ (x*, 0)`. -/
def IsRubinsteinPair (G : AlternatingOffersGame X) (xstar ystar : X) : Prop :=
  Indifferent (G.pref 0) (some (xstar, 1)) (some (ystar, 0)) ∧
    Indifferent (G.pref 1) (some (ystar, 1)) (some (xstar, 0)) ∧
      IsEfficient G xstar ∧ IsEfficient G ystar

/-- **Assumption A4** (O&R, §7.3.1, p. 122). There is a unique pair `(x*, y*)` of agreements with
`(x*, 1) ∼₁ (y*, 0)`, `(y*, 1) ∼₂ (x*, 0)`, both efficient. -/
def AssumptionA4 (G : AlternatingOffersGame X) : Prop :=
  ∃! p : X × X, IsRubinsteinPair G p.1 p.2

/-! ### The stationary profile of Proposition 122.1 -/

/-- The equilibrium proposal of period `t`: `x*` in even periods (player 1 proposes), `y*` in odd
periods (player 2 proposes). -/
def eqProposal (xstar ystar : X) (t : ℕ) : X := if Even t then xstar else ystar

omit [TopologicalSpace X] in
theorem eqProposal_add_two (xstar ystar : X) (t : ℕ) :
    eqProposal xstar ystar (t + 2) = eqProposal xstar ystar t := by
  simp [eqProposal, Nat.even_add]

theorem proposerAt_succ (t : ℕ) : proposerAt (t + 1) = responderAt t := by
  by_cases h : Even t <;> simp [proposerAt, responderAt, Nat.even_add_one, h]

theorem responderAt_succ (t : ℕ) : responderAt (t + 1) = proposerAt t := by
  by_cases h : Even t <;> simp [proposerAt, responderAt, Nat.even_add_one, h]

open Classical in
/-- The response rule of Proposition 122.1: after the proposal `y` in period `t` the responder
accepts iff `(y, 0)` is at least as good for him as `(z, 0)`, `z` the equilibrium proposal of
period `t` (player 2 compares with `x*`, player 1 with `y*`). -/
noncomputable def rubinsteinResp (G : AlternatingOffersGame X) (xstar ystar : X)
    (h : List (X ⊕ Bool)) : Bool :=
  decide (∃ y, h.getLast? = some (Sum.inl y) ∧
    G.pref (responderAt (h.length / 2)) (some (y, 0))
      (some (eqProposal xstar ystar (h.length / 2), 0)))

/-- The strategy profile of Proposition 122.1 (O&R, p. 122): player 1 always proposes `x*` and
accepts `y` iff `(y, 0) ≿₁ (y*, 0)`; player 2 always proposes `y*` and accepts `x` iff
`(x, 0) ≿₂ (x*, 0)`. -/
noncomputable def rubinsteinProfile (G : AlternatingOffersGame X) (xstar ystar : X) :
    Profile (altOffersForm X).Strategy :=
  altProfile (fun h => eqProposal xstar ystar (h.length / 2)) (rubinsteinResp G xstar ystar)

theorem rubinsteinProfile_act_rounds (G : AlternatingOffersGame X) (xstar ystar : X)
    (xs : List X) (hn : (altOffersForm X).IsNonterminal (rounds xs)) :
    (altOffersForm X).act (rubinsteinProfile G xstar ystar) (rounds xs) hn =
      Sum.inl (eqProposal xstar ystar xs.length) := by
  rw [rubinsteinProfile, act_altProfile, altChoice_rounds]
  simp

open Classical in
theorem rubinsteinProfile_act_propose (G : AlternatingOffersGame X) (xstar ystar : X)
    (xs : List X) (y : X) (hn : (altOffersForm X).IsNonterminal (rounds xs ++ [Sum.inl y])) :
    (altOffersForm X).act (rubinsteinProfile G xstar ystar) (rounds xs ++ [Sum.inl y]) hn =
      Sum.inr (decide (G.pref (responderAt xs.length) (some (y, 0))
        (some (eqProposal xstar ystar xs.length, 0)))) := by
  rw [rubinsteinProfile, act_altProfile, altChoice_propose]
  have h2 : (2 * xs.length + 1) / 2 = xs.length := by omega
  simp [rubinsteinResp, h2]

/-- The stationary profile reaches agreement on the equilibrium proposal immediately from every
history of type I. -/
theorem rubinsteinProfile_cell_rounds (G : AlternatingOffersGame X) (xstar ystar : X)
    (xs : List X) :
    cellFrom (rubinsteinProfile G xstar ystar) (rounds xs) (rounds_mem xs) =
      some (eqProposal xstar ystar xs.length, xs.length) := by
  obtain ⟨x, hx, hc⟩ := cellFrom_rounds_eq (rubinsteinProfile G xstar ystar) xs
    (isNonterminal_rounds_of xs xstar)
  rw [rubinsteinProfile_act_rounds, Sum.inl.injEq] at hx
  subst hx
  rw [hc]
  rcases cellFrom_propose_cases (rubinsteinProfile G xstar ystar) xs
    (eqProposal xstar ystar xs.length) with ⟨_, h⟩ | ⟨hrej, _⟩
  · exact h
  · rw [rubinsteinProfile_act_propose, Sum.inr.injEq, decide_eq_false_iff_not] at hrej
    exact absurd ((G.isBargainingPref _).isPreference.refl _) hrej

open Classical in
/-- The cell reached by the stationary profile after the proposal `y` in period `t`: `(y, t)` if
the responder accepts, otherwise `(z, t + 1)` with `z` the next equilibrium proposal. -/
theorem rubinsteinProfile_cell_propose (G : AlternatingOffersGame X) (xstar ystar : X)
    (xs : List X) (y : X) :
    cellFrom (rubinsteinProfile G xstar ystar) (rounds xs ++ [Sum.inl y])
        (rounds_propose_mem xs y) =
      if G.pref (responderAt xs.length) (some (y, 0))
          (some (eqProposal xstar ystar xs.length, 0)) then some (y, xs.length)
      else some (eqProposal xstar ystar (xs.length + 1), xs.length + 1) := by
  rcases cellFrom_propose_cases (rubinsteinProfile G xstar ystar) xs y with
    ⟨hacc, h⟩ | ⟨hrej, h⟩
  · rw [rubinsteinProfile_act_propose, Sum.inr.injEq, decide_eq_true_iff] at hacc
    rw [h]
    simp only [hacc, ↓reduceIte]
  · rw [rubinsteinProfile_act_propose, Sum.inr.injEq, decide_eq_false_iff_not] at hrej
    rw [h, rubinsteinProfile_cell_rounds]
    simp [hrej]

/-- Every player is the proposer or the responder of period `t`. -/
theorem eq_proposerAt_or_responderAt (i : Fin 2) (t : ℕ) :
    i = proposerAt t ∨ i = responderAt t := by
  by_cases h : Even t <;> fin_cases i <;> simp [proposerAt, responderAt, h]

/-- The pair conditions (122.2), period by period: the proposer `p` of period `t` is indifferent
between `(zₜ, 1)` and `(zₜ₊₁, 0)`, where `zₜ` is the equilibrium proposal of period `t`; and
`zₜ` is efficient. -/
theorem IsRubinsteinPair.period {G : AlternatingOffersGame X} {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar) (t : ℕ) :
    Indifferent (G.pref (proposerAt t)) (some (eqProposal xstar ystar t, 1))
      (some (eqProposal xstar ystar (t + 1), 0)) ∧ IsEfficient G (eqProposal xstar ystar t) := by
  by_cases h : Even t
  · have h1 : ¬Even (t + 1) := by simpa [Nat.even_add_one] using h
    simp only [proposerAt, eqProposal, h, h1, ↓reduceIte]
    exact ⟨hp.1, hp.2.2.1⟩
  · have h1 : Even (t + 1) := by simpa [Nat.even_add_one] using h
    simp only [proposerAt, eqProposal, h, h1, ↓reduceIte]
    exact ⟨hp.2.1, hp.2.2.2⟩

/-- The pair conditions (122.2) for the responder `r` of period `t`: `(zₜ₊₁, 1) ∼ᵣ (zₜ, 0)`. -/
theorem IsRubinsteinPair.responder {G : AlternatingOffersGame X} {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar) (t : ℕ) :
    Indifferent (G.pref (responderAt t)) (some (eqProposal xstar ystar (t + 1), 1))
      (some (eqProposal xstar ystar t, 0)) := by
  have := (hp.period (t + 1)).1
  rwa [proposerAt_succ, eqProposal_add_two] at this

/-- **Claim** (O&R, §7.3.1, p. 123), the responder's optimality at a history of type II: if he
rejects the proposal `y` of period `t` the outcome is `(zₜ₊₁, t + 1)`; by stationarity and
(122.2), `(y, t) ≿ᵣ (zₜ₊₁, t + 1)` iff `(y, 0) ≿ᵣ (zₜ, 0)` (`zₜ` is `x*` for player 2 and `y*`
for player 1), so the acceptance rule of the stationary profile is optimal. -/
theorem claim_7_3_f {G : AlternatingOffersGame X} {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar) (t : ℕ) (y : X) :
    G.pref (responderAt t) (some (y, t)) (some (eqProposal xstar ystar (t + 1), t + 1)) ↔
      G.pref (responderAt t) (some (y, 0)) (some (eqProposal xstar ystar t, 0)) := by
  have hb := G.isBargainingPref (responderAt t)
  have hR := hp.responder t
  rw [hb.stationary_succ]
  constructor
  · exact fun h => hb.isPreference.trans _ _ _ h hR.1
  · exact fun h => hb.isPreference.trans _ _ _ h hR.2

/-- **Claim** (O&R, §7.3.1, p. 123, left implicit by the book), the proposer's optimality at a
history of type I: in period `t` the proposer `p` weakly prefers the agreement `(zₜ, t)` on his
equilibrium proposal to agreement on any `y` the responder accepts (by A3, as `zₜ` is efficient)
and to the outcome `(zₜ₊₁, t + 1)` of a rejected proposal (by C2 and (122.2)). -/
theorem claim_7_3_f2 {G : AlternatingOffersGame X} (hA3 : AssumptionA3 G) {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar) (t : ℕ) :
    (∀ y, G.pref (responderAt t) (some (y, 0)) (some (eqProposal xstar ystar t, 0)) →
      G.pref (proposerAt t) (some (eqProposal xstar ystar t, t)) (some (y, t))) ∧
    G.pref (proposerAt t) (some (eqProposal xstar ystar t, t))
      (some (eqProposal xstar ystar (t + 1), t + 1)) := by
  have hb := G.isBargainingPref (proposerAt t)
  obtain ⟨hQ, hE⟩ := hp.period t
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [hb.stationary_same]
    rcases hb.isPreference.complete (some (eqProposal xstar ystar t, 0)) (some (y, 0)) with
      h | h
    · exact h
    · by_contra hn
      refine hA3 _ hE y (fun e => ?_) (fun i => ?_)
      · subst e
        exact hn h
      · rcases eq_proposerAt_or_responderAt i t with rfl | rfl
        · exact h
        · exact hy
  · rw [hb.stationary_succ]
    exact hb.isPreference.trans _ _ _ (hb.time_valuable _ 0)
      (hb.isPreference.trans _ _ _ hQ.1 (hb.time_valuable _ 0))

/-- **Proposition 122.1** (O&R, p. 122), existence part: if `(x*, y*)` is a pair of efficient
agreements solving (122.2) and A3 holds, the stationary profile (player 1 always proposes `x*`
and accepts `y` iff `(y, 0) ≿₁ (y*, 0)`; player 2 always proposes `y*` and accepts `x` iff
`(x, 0) ≿₂ (x*, 0)`) is a subgame perfect equilibrium. The proof checks the one deviation
property (Exercise 123.1) for both the responder (`claim_7_3_f`) and the proposer
(`claim_7_3_f2`); the book writes out only the responder's case. -/
theorem rubinsteinProfile_isSubgamePerfect {G : AlternatingOffersGame X} (hA3 : AssumptionA3 G)
    {xstar ystar : X} (hp : IsRubinsteinPair G xstar ystar) :
    G.toExtensiveGame.IsSubgamePerfect (rubinsteinProfile G xstar ystar) := by
  classical
  have : Nonempty X := ⟨xstar⟩
  refine (exercise_123_1 G _).mpr ?_
  intro h hh a ha
  rcases (isNonterminal_iff h).mp hh with ⟨xs, rfl⟩ | ⟨xs, y, rfl⟩
  · obtain ⟨y, rfl⟩ : ∃ y, a = Sum.inl y := by
      have : a ∈ (altOffersForm X).actionSet (rounds xs) := ha
      rw [actionSet_rounds] at this
      obtain ⟨y, hy⟩ := this
      exact ⟨y, hy.symm⟩
    change G.pref (altPlayer (rounds xs))
      (cellFrom (rubinsteinProfile G xstar ystar) (rounds xs) (rounds_mem xs))
      (cellFrom (rubinsteinProfile G xstar ystar) (rounds xs ++ [Sum.inl y]) ha)
    rw [altPlayer_rounds, rubinsteinProfile_cell_rounds, rubinsteinProfile_cell_propose]
    obtain ⟨h1, h2⟩ := claim_7_3_f2 hA3 hp xs.length
    split_ifs with hy
    · exact h1 y hy
    · exact h2
  · obtain ⟨b, rfl⟩ : ∃ b, a = Sum.inr b := by
      have : a ∈ (altOffersForm X).actionSet (rounds xs ++ [Sum.inl y]) := ha
      rw [actionSet_rounds_propose] at this
      obtain ⟨b, hb⟩ := this
      exact ⟨b, hb.symm⟩
    change G.pref (altPlayer (rounds xs ++ [Sum.inl y]))
      (cellFrom (rubinsteinProfile G xstar ystar) (rounds xs ++ [Sum.inl y])
        (rounds_propose_mem xs y))
      (cellFrom (rubinsteinProfile G xstar ystar) (rounds xs ++ [Sum.inl y] ++ [Sum.inr b]) ha)
    rw [altPlayer_rounds_propose, rubinsteinProfile_cell_propose,
      cellFrom_congr _ (by simp) ha (rounds_respond_mem xs y b)]
    have hr := (G.isBargainingPref (responderAt xs.length)).isPreference
    have hf := claim_7_3_f hp xs.length y
    cases b
    · rw [cellFrom_reject, rubinsteinProfile_cell_rounds]
      simp only [List.length_append, List.length_cons, List.length_nil]
      split_ifs with hy
      · exact hf.mpr hy
      · exact hr.refl _
    · rw [cellFrom_accept]
      split_ifs with hy
      · exact hr.refl _
      · rcases hr.complete (some (eqProposal xstar ystar (xs.length + 1), xs.length + 1))
          (some (y, xs.length)) with h | h
        · exact h
        · exact absurd (hf.mp h) hy

/-- **Proposition 122.1** (O&R, p. 122), existence: a bargaining game of alternating offers
satisfying A3 and A4 has a subgame perfect equilibrium (A1 and A2 are not needed). -/
theorem proposition_122_1_existence {G : AlternatingOffersGame X} (hA3 : AssumptionA3 G)
    (hA4 : AssumptionA4 G) : ∃ s, G.toExtensiveGame.IsSubgamePerfect s := by
  obtain ⟨⟨xstar, ystar⟩, hp, _⟩ := hA4
  exact ⟨rubinsteinProfile G xstar ystar, rubinsteinProfile_isSubgamePerfect hA3 hp⟩

/-- **Claim** (O&R, §7.3.1, pp. 122-123): the game has the one deviation property (an alias of
Exercise 123.1, `exercise_123_1`). -/
theorem claim_7_3_e (G : AlternatingOffersGame X) (s : Profile G.toExtensiveGame.form.Strategy) :
    G.toExtensiveGame.IsSubgamePerfect s ↔ G.toExtensiveGame.NoProfitableOneDeviation s :=
  exercise_123_1 G s

/-! ### The representation `δᵗ uᵢ(x)` and assumptions A2-A3 in terms of utilities -/

variable {G : AlternatingOffersGame X} {δ : ℝ} {u : Fin 2 → X → ℝ}

theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- At period `0` the representation compares utilities. -/
theorem pref_zero_iff (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)) (i : Fin 2) (x y : X) :
    G.pref i (some (x, 0)) (some (y, 0)) ↔ u i y ≤ u i x := by
  rw [hrep i]
  simp

theorem strict_zero_iff (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)) (i : Fin 2) (x y : X) :
    Strict (G.pref i) (some (x, 0)) (some (y, 0)) ↔ u i y < u i x := by
  unfold Strict
  rw [pref_zero_iff hrep, pref_zero_iff hrep]
  exact ⟨fun h => not_le.mp h.2, fun h => ⟨h.le, not_le.mpr h⟩⟩

theorem u_nonneg (hδ1 : δ < 1) (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)) (i : Fin 2)
    (x : X) : 0 ≤ u i x :=
  nonneg_of_isDiscountedRep hδ1 (hrep i).isDiscountedRep
    (fun x => (G.isBargainingPref i).time_valuable x 0) x

theorem isEfficient_iff (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)) (x : X) :
    IsEfficient G x ↔ ¬∃ y, ∀ i, u i x < u i y := by
  simp only [IsEfficient, strict_zero_iff hrep]

/-- A3 in terms of utilities: no other agreement is weakly better for both players than an
efficient one. -/
theorem AssumptionA3.false_of_le (hA3 : AssumptionA3 G)
    (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)) {x y : X} (hx : IsEfficient G x)
    (hxy : y ≠ x) (h0 : u 0 x ≤ u 0 y) (h1 : u 1 x ≤ u 1 y) : False :=
  hA3 x hx y hxy (Fin.forall_fin_two.mpr
    ⟨(pref_zero_iff hrep 0 y x).mpr h0, (pref_zero_iff hrep 1 y x).mpr h1⟩)

/-- Under A3, two efficient agreements with the same utility for one player coincide. -/
theorem eq_of_isEfficient_of_eq (hA3 : AssumptionA3 G)
    (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)) {x y : X} (hx : IsEfficient G x)
    (hy : IsEfficient G y) (i : Fin 2) (h : u i x = u i y) : x = y := by
  by_contra hne
  have hne' : y ≠ x := Ne.symm hne
  rcases fin_two_cases i with rfl | rfl
  · rcases le_total (u 1 x) (u 1 y) with h1 | h1
    · exact hA3.false_of_le hrep hx hne' h.le h1
    · exact hA3.false_of_le hrep hy hne h.ge h1
  · rcases le_total (u 0 x) (u 0 y) with h0 | h0
    · exact hA3.false_of_le hrep hx hne' h0 h.le
    · exact hA3.false_of_le hrep hy hne h0 h.ge

/-- A best agreement for `i` maximises `uᵢ`. -/
theorem IsBestAgreement.le (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)) {i : Fin 2} {b : X}
    (hb : IsBestAgreement G i b) (x : X) : u i x ≤ u i b :=
  (pref_zero_iff hrep i b x).mp (hb x)

/-- A best agreement for some player is efficient. -/
theorem IsBestAgreement.isEfficient (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i))
    {i : Fin 2} {b : X} (hb : IsBestAgreement G i b) : IsEfficient G b := by
  rw [isEfficient_iff hrep]
  rintro ⟨y, hy⟩
  exact absurd (hb.le hrep y) (not_le.mpr (hy i))

/-- **Claim** (O&R, §7.3.1, p. 124): by A2, `δ u₂(b¹) = u₂(b¹)`, so `u₂(b¹) = 0` (for both
players: `uⱼ(bⁱ) = 0`, `j ≠ i`). -/
theorem claim_7_3_l (hδ1 : δ < 1) (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i))
    {j : Fin 2} {b : X} (h : Indifferent (G.pref j) (some (b, 1)) (some (b, 0))) :
    δ * u j b = u j b ∧ u j b = 0 := by
  have h1 := (hrep j _ _).mp h.1
  have h2 := (hrep j _ _).mp h.2
  simp only [discVal_some, pow_one, pow_zero, one_mul] at h1 h2
  have he : δ * u j b = u j b := le_antisymm h2 h1
  refine ⟨he, ?_⟩
  have : (1 - δ) * u j b = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · linarith
  · exact h0

/-! ### The frontier function `φ` (p. 123) -/

open Classical in
/-- The function `φ` of O&R p. 123 describing the Pareto frontier in utilities: for an efficient
`x`, `u₂(x) = φ(u₁(x))` (`frontierFn_eq`; well defined by A3). Off the frontier's `u₁`-values
it is `0`. -/
noncomputable def frontierFn (G : AlternatingOffersGame X) (u : Fin 2 → X → ℝ) (a : ℝ) : ℝ :=
  if h : ∃ x, IsEfficient G x ∧ u 0 x = a then u 1 h.choose else 0

theorem frontierFn_eq (hA3 : AssumptionA3 G) (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i))
    {x : X} (hx : IsEfficient G x) : frontierFn G u (u 0 x) = u 1 x := by
  unfold frontierFn
  split_ifs with h
  · rw [eq_of_isEfficient_of_eq hA3 hrep h.choose_spec.1 hx 0 h.choose_spec.2]
  · exact absurd ⟨x, hx, rfl⟩ h

/-- The corrected hypothesis replacing the book's "by the connectedness of X and the continuity
of the preference relations the domain of `φ` is an interval" (p. 123): every preference level
`(z, 0)` of each player is attained by an efficient agreement. With `X` connected and the
utilities continuous this makes the `u₁`-values of the frontier an interval
(`exists_isEfficient_eq`). -/
def FrontierAttains (G : AlternatingOffersGame X) : Prop :=
  ∀ i (z : X), ∃ x, IsEfficient G x ∧ Indifferent (G.pref i) (some (x, 0)) (some (z, 0))

/-- Every utility level between two attained levels is attained on the Pareto frontier. -/
theorem exists_isEfficient_eq [PreconnectedSpace X]
    (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)) (hcont : ∀ i, Continuous (u i))
    (hFA : FrontierAttains G) (i : Fin 2) {a : ℝ} {z₀ z₁ : X} (h0 : u i z₀ ≤ a)
    (h1 : a ≤ u i z₁) : ∃ x, IsEfficient G x ∧ u i x = a := by
  have hc : IsPreconnected (Set.range (u i)) := isPreconnected_range (hcont i)
  obtain ⟨z, hz⟩ := hc.Icc_subset ⟨z₀, rfl⟩ ⟨z₁, rfl⟩ ⟨h0, h1⟩
  obtain ⟨x, hx, hxz⟩ := hFA i z
  refine ⟨x, hx, ?_⟩
  rw [← hz]
  exact le_antisymm ((pref_zero_iff hrep i z x).mp hxz.2) ((pref_zero_iff hrep i x z).mp hxz.1)

/-- A strictly decreasing function from `[0, B]` onto `[0, C]` is continuous on `[0, B]`. -/
theorem continuousOn_Icc_of_strictAntiOn {φ : ℝ → ℝ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hanti : StrictAntiOn φ (Set.Icc 0 B)) (hmaps : Set.MapsTo φ (Set.Icc 0 B) (Set.Icc 0 C))
    (hsurj : Set.SurjOn φ (Set.Icc 0 B) (Set.Icc 0 C)) : ContinuousOn φ (Set.Icc 0 B) := by
  classical
  let g : ℝ → ℝ := fun a => if a < 0 then a - C else if a ≤ B then -φ a else a - B
  have hφr : ∀ x, 0 ≤ x → x ≤ B → 0 ≤ φ x ∧ φ x ≤ C := fun x h0 h1 => hmaps ⟨h0, h1⟩
  have hφa : ∀ x y, 0 ≤ x → y ≤ B → x ≤ y → φ y ≤ φ x := fun x y h0 h1 hxy =>
    hanti.antitoneOn ⟨h0, hxy.trans h1⟩ ⟨h0.trans hxy, h1⟩ hxy
  have hmono : Monotone g := by
    intro a a' haa'
    simp only [g]
    by_cases h1 : a < 0 <;> by_cases h2 : a ≤ B <;> by_cases h3 : a' < 0 <;>
      by_cases h4 : a' ≤ B <;> simp only [h1, h2, h3, h4, ↓reduceIte] <;>
      first
        | linarith
        | (have := hφr a' (by linarith) (by linarith); linarith)
        | (have := hφr a (by linarith) (by linarith); linarith)
        | (have := hφa a a' (by linarith) (by linarith) haa'; linarith)
  have hsurjg : Function.Surjective g := by
    intro c
    by_cases hc1 : c < -C
    · refine ⟨c + C, ?_⟩
      simp only [g, show c + C < 0 by linarith, ↓reduceIte]
      ring
    by_cases hc2 : 0 < c
    · refine ⟨c + B, ?_⟩
      simp only [g, show ¬(c + B < 0) by linarith, show ¬(c + B ≤ B) by linarith, ↓reduceIte]
      ring
    obtain ⟨a, ha, hac⟩ := hsurj (⟨by linarith, by linarith⟩ : -c ∈ Set.Icc 0 C)
    refine ⟨a, ?_⟩
    simp only [g, show ¬(a < 0) by linarith [ha.1], ha.2, ↓reduceIte, hac, neg_neg]
  have hg := hmono.continuous_of_surjective hsurjg
  refine (continuous_neg.comp hg).continuousOn.congr fun a ha => ?_
  simp only [Function.comp_apply, g, show ¬(a < 0) by linarith [ha.1], ha.2, ↓reduceIte, neg_neg]

/-- **Claim** (O&R, §7.3.1, p. 123), the function `φ`, under A2 (best agreements `bⁱ`), A3, the
representation `δᵗ uᵢ`, continuity of the `uᵢ`, `X` connected and the corrected frontier
hypothesis `FrontierAttains`: on `[0, u₁(b¹)]` every value is `u₁(x)` for an efficient `x` with
`φ(u₁(x)) = u₂(x)`; `φ` is strictly decreasing, maps `[0, u₁(b¹)]` onto `[0, u₂(b²)]` and is
continuous there; `φ(u₁(b¹)) = 0`, `φ(0) = u₂(b²)`; and every agreement lies weakly below the
frontier, `u₂(x) ≤ φ(u₁(x))`. -/
theorem claim_7_3_j [PreconnectedSpace X] (hA3 : AssumptionA3 G)
    (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)) (hcont : ∀ i, Continuous (u i))
    (hFA : FrontierAttains G) (hδ1 : δ < 1) {b : Fin 2 → X} (hb : ∀ i, IsBestAgreement G i (b i))
    (hb0 : u 1 (b 0) = 0) (hb1 : u 0 (b 1) = 0) :
    (∀ a ∈ Set.Icc 0 (u 0 (b 0)), ∃ x, IsEfficient G x ∧ u 0 x = a ∧ frontierFn G u a = u 1 x) ∧
    StrictAntiOn (frontierFn G u) (Set.Icc 0 (u 0 (b 0))) ∧
    Set.MapsTo (frontierFn G u) (Set.Icc 0 (u 0 (b 0))) (Set.Icc 0 (u 1 (b 1))) ∧
    Set.SurjOn (frontierFn G u) (Set.Icc 0 (u 0 (b 0))) (Set.Icc 0 (u 1 (b 1))) ∧
    ContinuousOn (frontierFn G u) (Set.Icc 0 (u 0 (b 0))) ∧
    frontierFn G u (u 0 (b 0)) = 0 ∧ frontierFn G u 0 = u 1 (b 1) ∧
    ∀ x, u 1 x ≤ frontierFn G u (u 0 x) := by
  have P1 : ∀ a ∈ Set.Icc 0 (u 0 (b 0)),
      ∃ x, IsEfficient G x ∧ u 0 x = a ∧ frontierFn G u a = u 1 x := by
    intro a ha
    obtain ⟨x, hx, hxa⟩ := exists_isEfficient_eq hrep hcont hFA 0 (hb1 ▸ ha.1) ha.2
    exact ⟨x, hx, hxa, by rw [← hxa]; exact frontierFn_eq hA3 hrep hx⟩
  have P2 : StrictAntiOn (frontierFn G u) (Set.Icc 0 (u 0 (b 0))) := by
    intro a ha a' ha' haa'
    obtain ⟨x, hx, hxa, hφx⟩ := P1 a ha
    obtain ⟨x', -, hxa', hφx'⟩ := P1 a' ha'
    rw [hφx, hφx']
    by_contra hle
    refine hA3.false_of_le hrep hx (fun e => ?_) (by rw [hxa, hxa']; exact haa'.le)
      (not_lt.mp hle)
    rw [← e, hxa'] at hxa
    exact absurd hxa haa'.ne'
  have P3 : Set.MapsTo (frontierFn G u) (Set.Icc 0 (u 0 (b 0))) (Set.Icc 0 (u 1 (b 1))) := by
    intro a ha
    obtain ⟨x, -, -, hφx⟩ := P1 a ha
    rw [hφx]
    exact ⟨u_nonneg hδ1 hrep 1 x, (hb 1).le hrep x⟩
  have P4 : Set.SurjOn (frontierFn G u) (Set.Icc 0 (u 0 (b 0))) (Set.Icc 0 (u 1 (b 1))) := by
    intro c hc
    obtain ⟨x, hx, hxc⟩ := exists_isEfficient_eq hrep hcont hFA 1 (hb0 ▸ hc.1) hc.2
    exact ⟨u 0 x, ⟨u_nonneg hδ1 hrep 0 x, (hb 0).le hrep x⟩,
      by rw [frontierFn_eq hA3 hrep hx, hxc]⟩
  have hB0 : 0 ≤ u 0 (b 0) := u_nonneg hδ1 hrep 0 _
  have hB1 : 0 ≤ u 1 (b 1) := u_nonneg hδ1 hrep 1 _
  refine ⟨P1, P2, P3, P4, continuousOn_Icc_of_strictAntiOn hB0 hB1 P2 P3 P4, ?_, ?_, ?_⟩
  · rw [frontierFn_eq hA3 hrep ((hb 0).isEfficient hrep), hb0]
  · rw [← hb1, frontierFn_eq hA3 hrep ((hb 1).isEfficient hrep)]
  · intro x
    obtain ⟨y, hy, hya, hφy⟩ := P1 (u 0 x) ⟨u_nonneg hδ1 hrep 0 x, (hb 0).le hrep x⟩
    rw [hφy]
    by_contra hlt
    refine hA3.false_of_le hrep hy (fun e => ?_) hya.le (not_le.mp hlt).le
    rw [e] at hlt
    exact lt_irrefl _ (not_le.mp hlt)

/-! ### The Shaked-Sutton argument on numbers (Step 1, p. 124) -/

/-- **The core of Step 1** (O&R, p. 124), abstractly: `φ` strictly decreasing and continuous on
`[0, B]` with `φ(B) = 0 < φ(0)`, and `a*` the only `a ∈ [0, B]` with `φ(a) = δ φ(δ a)` (the
utility form of A4). If `0 ≤ m₁ ≤ M₁ ≤ B`, `m₂ ≤ M₂` satisfy the four Shaked-Sutton inequalities
`φ(δ M₁) ≤ m₂` (123.2), `δ m₂ ≤ φ(M₁)` (124.1, i.e. `M₁ ≤ φ⁻¹(δ m₂)`), and their mirror images
`φ(m₁) ≤ δ M₂`, `M₂ ≤ φ(δ m₁)`, then `M₁ = m₁ = a*` and `M₂ = m₂ = φ(δ a*)`. Stated for an
abstract proposer/responder pair so that variants (breakdown with `δ = 1 - α`, outside options)
can reuse it. -/
theorem shakedSutton_core {φ : ℝ → ℝ} {B δ astar M1 m1 M2 m2 : ℝ} (hB : 0 < B) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hanti : StrictAntiOn φ (Set.Icc 0 B)) (hcont : ContinuousOn φ (Set.Icc 0 B))
    (hφB : φ B = 0) (hφ0 : 0 < φ 0)
    (huniq : ∀ a ∈ Set.Icc 0 B, φ a = δ * φ (δ * a) → a = astar)
    (hm1 : 0 ≤ m1) (hmM1 : m1 ≤ M1) (hM1 : M1 ≤ B) (hmM2 : m2 ≤ M2)
    (h1 : φ (δ * M1) ≤ m2) (h2 : δ * m2 ≤ φ M1) (h3 : φ m1 ≤ δ * M2) (h4 : M2 ≤ φ (δ * m1)) :
    M1 = astar ∧ m1 = astar ∧ M2 = φ (δ * astar) ∧ m2 = φ (δ * astar) := by
  have hδmem : ∀ a ∈ Set.Icc 0 B, δ * a ∈ Set.Icc 0 B := fun a ha =>
    ⟨mul_nonneg hδ0.le ha.1, by nlinarith [ha.1, ha.2]⟩
  have hFc : ContinuousOn (fun a => φ a - δ * φ (δ * a)) (Set.Icc 0 B) :=
    hcont.sub (continuousOn_const.mul (hcont.comp (continuousOn_const.mul continuousOn_id)
      fun a ha => hδmem a ha))
  have hM1mem : M1 ∈ Set.Icc 0 B := ⟨hm1.trans hmM1, hM1⟩
  have hm1mem : m1 ∈ Set.Icc 0 B := ⟨hm1, hmM1.trans hM1⟩
  have hBmem : B ∈ Set.Icc 0 B := ⟨hB.le, le_rfl⟩
  -- the upper bound `M₁ ≤ a*`
  have hFM1 : 0 ≤ φ M1 - δ * φ (δ * M1) := by nlinarith [mul_le_mul_of_nonneg_left h1 hδ0.le]
  have hφδB : φ B < φ (δ * B) := hanti (hδmem B hBmem) hBmem (by nlinarith)
  have hFB : φ B - δ * φ (δ * B) ≤ 0 := by rw [hφB] at hφδB ⊢; nlinarith
  obtain ⟨c, hc, hFc0⟩ := intermediate_value_Icc' hM1
    (hFc.mono (Set.Icc_subset_Icc hM1mem.1 le_rfl)) ⟨hFB, hFM1⟩
  have hcA : c = astar :=
    huniq c ⟨hM1mem.1.trans hc.1, hc.2⟩ (by simp only at hFc0; linarith)
  -- the lower bound `a* ≤ m₁`
  have hFm1 : φ m1 - δ * φ (δ * m1) ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left h4 hδ0.le]
  have hF0 : 0 ≤ φ 0 - δ * φ (δ * 0) := by rw [mul_zero]; nlinarith
  obtain ⟨c', hc', hFc'0⟩ := intermediate_value_Icc' hm1
    (hFc.mono (Set.Icc_subset_Icc le_rfl hm1mem.2)) ⟨hFm1, hF0⟩
  have hcA' : c' = astar :=
    huniq c' ⟨hc'.1, hc'.2.trans hm1mem.2⟩ (by simp only at hFc'0; linarith)
  have hM : M1 = astar := le_antisymm (hcA ▸ hc.1) (hcA' ▸ hc'.2 |>.trans hmM1)
  have hm : m1 = astar := le_antisymm (hmM1.trans hM.le) (hcA' ▸ hc'.2)
  refine ⟨hM, hm, ?_, ?_⟩
  · rw [hm] at h4
    rw [hM] at h1
    linarith
  · rw [hm] at h4
    rw [hM] at h1
    linarith

/-! ### Continuation payoffs in subgame perfect equilibria -/

/-- The payoff `δᵗ⁻ⁿ v(x)` (or `0` for `D`) obtained under `s` from the history `rounds xs` of
type I in period `n = xs.length`, measured in period-`n` units. -/
noncomputable def contPay (δ : ℝ) (v : X → ℝ) (s : Profile (altOffersForm X).Strategy)
    (xs : List X) : ℝ :=
  discVal δ v (cellFrom s (rounds xs) (rounds_mem xs)) / δ ^ xs.length

/-- The payoff in period-`n` units obtained under `s` after the proposal `y` in period
`n = xs.length`. -/
noncomputable def propPay (δ : ℝ) (v : X → ℝ) (s : Profile (altOffersForm X).Strategy)
    (xs : List X) (y : X) : ℝ :=
  discVal δ v (cellFrom s (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y)) / δ ^ xs.length

omit [TopologicalSpace X] in
theorem cellFrom_rounds_cases (s : Profile (altOffersForm X).Strategy) (xs : List X) :
    cellFrom s (rounds xs) (rounds_mem xs) = none ∨
      ∃ x j, cellFrom s (rounds xs) (rounds_mem xs) = some (x, xs.length + j) := by
  rcases hc : cellFrom s (rounds xs) (rounds_mem xs) with _ | ⟨x, k⟩
  · exact Or.inl rfl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_cellFrom_rounds s xs hc)
    exact Or.inr ⟨x, j, rfl⟩

omit [TopologicalSpace X] in
theorem contPay_of_none (v : X → ℝ) {s : Profile (altOffersForm X).Strategy} {xs : List X}
    (hc : cellFrom s (rounds xs) (rounds_mem xs) = none) : contPay δ v s xs = 0 := by
  simp [contPay, hc]

omit [TopologicalSpace X] in
theorem contPay_of_some (hδ0 : 0 < δ) (v : X → ℝ) {s : Profile (altOffersForm X).Strategy}
    {xs : List X} {x : X} {j : ℕ}
    (hc : cellFrom s (rounds xs) (rounds_mem xs) = some (x, xs.length + j)) :
    contPay δ v s xs = δ ^ j * v x := by
  have : δ ^ xs.length ≠ 0 := (pow_pos hδ0 _).ne'
  simp only [contPay, hc, discVal_some, pow_add]
  field_simp

omit [TopologicalSpace X] in
/-- The continuation payoffs of the two players from a history of type I are those of a single
outcome: `(0, 0)` for `D`, `(δʲ v(x))` for the agreement `x` `j` periods later. -/
theorem contPay_cases (hδ0 : 0 < δ) (s : Profile (altOffersForm X).Strategy) (xs : List X) :
    (∀ v : X → ℝ, contPay δ v s xs = 0) ∨ ∃ x j, ∀ v : X → ℝ, contPay δ v s xs = δ ^ j * v x := by
  rcases cellFrom_rounds_cases s xs with hc | ⟨x, j, hc⟩
  · exact Or.inl fun v => contPay_of_none v hc
  · exact Or.inr ⟨x, j, fun v => contPay_of_some hδ0 v hc⟩

omit [TopologicalSpace X] in
/-- After the proposal `y`: accepted (payoff `v(y)`) or rejected (payoff `δ` times the
continuation payoff of the next period). -/
theorem propPay_cases (hδ0 : 0 < δ) (s : Profile (altOffersForm X).Strategy) (xs : List X)
    (y : X) :
    ((altOffersForm X).act s (rounds xs ++ [Sum.inl y]) (isNonterminal_rounds_propose xs y) =
        Sum.inr true ∧ ∀ v : X → ℝ, propPay δ v s xs y = v y) ∨
    ((altOffersForm X).act s (rounds xs ++ [Sum.inl y]) (isNonterminal_rounds_propose xs y) =
        Sum.inr false ∧ ∀ v : X → ℝ, propPay δ v s xs y = δ * contPay δ v s (xs ++ [y])) := by
  have hn : δ ^ xs.length ≠ 0 := (pow_pos hδ0 _).ne'
  rcases cellFrom_propose_cases s xs y with ⟨ha, hc⟩ | ⟨hr, hc⟩
  · refine Or.inl ⟨ha, fun v => ?_⟩
    simp only [propPay, hc, discVal_some]
    field_simp
  · refine Or.inr ⟨hr, fun v => ?_⟩
    simp only [propPay, contPay, hc, List.length_append, List.length_cons, List.length_nil,
      zero_add, pow_succ]
    field_simp

omit [TopologicalSpace X] in
/-- From a history of type I the play continues with the proposal prescribed there. -/
theorem contPay_eq_propPay (s : Profile (altOffersForm X).Strategy) (xs : List X)
    (hn : (altOffersForm X).IsNonterminal (rounds xs)) :
    ∃ x, (altOffersForm X).act s (rounds xs) hn = Sum.inl x ∧
      ∀ v : X → ℝ, contPay δ v s xs = propPay δ v s xs x := by
  obtain ⟨x, hx, hc⟩ := cellFrom_rounds_eq s xs hn
  exact ⟨x, hx, fun v => by simp only [contPay, propPay, hc]⟩

/-- In a subgame perfect equilibrium the proposer's payoff is at least what he gets by
proposing `y` (one deviation at a history of type I). -/
theorem spe_propPay_le (hδ0 : 0 < δ) (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i))
    {s : Profile (altOffersForm X).Strategy} (hs : G.toExtensiveGame.IsSubgamePerfect s)
    (xs : List X) (y : X) :
    propPay δ (u (proposerAt xs.length)) s xs y ≤ contPay δ (u (proposerAt xs.length)) s xs := by
  have h := (hrep _ _ _).mp (spe_propose_pref hs xs y)
  exact div_le_div_of_nonneg_right h (pow_pos hδ0 _).le

/-- In a subgame perfect equilibrium the responder's payoff after a proposal `y` is at least
`v(y)` (he may accept) and at least `δ` times his continuation payoff (he may reject). -/
theorem spe_le_propPay (hδ0 : 0 < δ) (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i))
    {s : Profile (altOffersForm X).Strategy} (hs : G.toExtensiveGame.IsSubgamePerfect s)
    (xs : List X) (y : X) :
    u (responderAt xs.length) y ≤ propPay δ (u (responderAt xs.length)) s xs y ∧
      δ * contPay δ (u (responderAt xs.length)) s (xs ++ [y]) ≤
        propPay δ (u (responderAt xs.length)) s xs y := by
  have hpos := pow_pos hδ0 xs.length
  have ha := (hrep _ _ _).mp (spe_respond_pref hs xs y true)
  have hr := (hrep _ _ _).mp (spe_respond_pref hs xs y false)
  rw [cellFrom_accept, discVal_some] at ha
  rw [cellFrom_reject] at hr
  refine ⟨?_, ?_⟩
  · rw [propPay, le_div_iff₀ hpos]
    linarith
  · have e : δ * contPay δ (u (responderAt xs.length)) s (xs ++ [y]) =
        discVal δ (u (responderAt xs.length)) (cellFrom s (rounds (xs ++ [y])) (rounds_mem _)) /
          δ ^ xs.length := by
      simp only [contPay, List.length_append, List.length_cons, List.length_nil, zero_add,
        pow_succ]
      field_simp
    rw [e, propPay]
    exact div_le_div_of_nonneg_right hr hpos.le

/-- The responder accepts a proposal he strictly prefers to his continuation payoff. -/
theorem spe_accept_of_lt (hδ0 : 0 < δ) (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i))
    {s : Profile (altOffersForm X).Strategy} (hs : G.toExtensiveGame.IsSubgamePerfect s)
    (xs : List X) (y : X)
    (h : δ * contPay δ (u (responderAt xs.length)) s (xs ++ [y]) < u (responderAt xs.length) y) :
    (altOffersForm X).act s (rounds xs ++ [Sum.inl y]) (isNonterminal_rounds_propose xs y) =
        Sum.inr true ∧ ∀ v : X → ℝ, propPay δ v s xs y = v y := by
  rcases propPay_cases hδ0 s xs y with hacc | ⟨_, hrej⟩
  · exact hacc
  · have := (spe_le_propPay hδ0 hrep hs xs y).1
    rw [hrej] at this
    exact absurd this (not_le.mpr h)

/-- The responder rejects a proposal worse for him than his continuation payoff. -/
theorem spe_reject_of_lt (hδ0 : 0 < δ) (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i))
    {s : Profile (altOffersForm X).Strategy} (hs : G.toExtensiveGame.IsSubgamePerfect s)
    (xs : List X) (y : X)
    (h : u (responderAt xs.length) y < δ * contPay δ (u (responderAt xs.length)) s (xs ++ [y])) :
    (altOffersForm X).act s (rounds xs ++ [Sum.inl y]) (isNonterminal_rounds_propose xs y) =
        Sum.inr false ∧ ∀ v : X → ℝ, propPay δ v s xs y = δ * contPay δ v s (xs ++ [y]) := by
  rcases propPay_cases hδ0 s xs y with ⟨_, hacc⟩ | hrej
  · have := (spe_le_propPay hδ0 hrep hs xs y).2
    rw [hacc] at this
    exact absurd this (not_le.mpr h)
  · exact hrej

/-! ### Standing hypotheses of the characterisation -/

variable (G δ u) (b : Fin 2 → X) in
/-- The standing hypotheses under which Step 1 of the proof of Proposition 122.1 is carried out:
`0 < δ < 1` and utilities `uᵢ` with `δᵗ uᵢ(x)` representing `≿ᵢ` (the book's choice on p. 123,
available by Fishburn and Rubinstein's theorem, used as a hypothesis), continuous; best
agreements `bⁱ` with `uⱼ(bⁱ) = 0` (A2, `claim_7_3_l`); A3; `X` connected; and the corrected
frontier hypothesis `FrontierAttains` (see `claim_7_3_j`). `rubinsteinHyp_of_assumptions`
derives it from the book's assumptions; `splitThePieHalf_rubinsteinHyp` is an instance. -/
structure RubinsteinHyp : Prop where
  /-- `0 < δ`. -/
  delta_pos : 0 < δ
  /-- `δ < 1`. -/
  delta_lt_one : δ < 1
  /-- `δᵗ uᵢ(x)` (with `D` valued `0`) represents `≿ᵢ`. -/
  rep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)
  /-- The utilities are continuous. -/
  cont : ∀ i, Continuous (u i)
  /-- `bⁱ` is a best agreement for `i`. -/
  best : ∀ i, IsBestAgreement G i (b i)
  /-- `u₂(b¹) = 0`. -/
  best0 : u 1 (b 0) = 0
  /-- `u₁(b²) = 0`. -/
  best1 : u 0 (b 1) = 0
  /-- Assumption A3. -/
  a3 : AssumptionA3 G
  /-- `X` is connected. -/
  connected : PreconnectedSpace X
  /-- Every preference level is attained on the Pareto frontier. -/
  frontier : FrontierAttains G

/-- The book's assumptions give the standing hypotheses: A2, A3, a continuous representation
`δᵗ uᵢ` with `D` valued `0`, `X` connected, and the frontier hypothesis. -/
theorem rubinsteinHyp_of_assumptions [PreconnectedSpace X] (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)) (hcont : ∀ i, Continuous (u i))
    (hA2 : AssumptionA2 G) (hA3 : AssumptionA3 G) (hFA : FrontierAttains G) :
    ∃ b, RubinsteinHyp G δ u b := by
  choose b hb hbj using hA2
  refine ⟨b, hδ0, hδ1, hrep, hcont, hb, ?_, ?_, hA3, inferInstance, hFA⟩
  · exact (claim_7_3_l hδ1 hrep (hbj 0 1 (by decide)).1).2
  · exact (claim_7_3_l hδ1 hrep (hbj 1 0 (by decide)).1).2

variable {b : Fin 2 → X}

/-- The properties of `φ` (`claim_7_3_j`) under the standing hypotheses. -/
theorem RubinsteinHyp.frontier_props (H : RubinsteinHyp G δ u b) :
    (∀ a ∈ Set.Icc 0 (u 0 (b 0)), ∃ x, IsEfficient G x ∧ u 0 x = a ∧ frontierFn G u a = u 1 x) ∧
    StrictAntiOn (frontierFn G u) (Set.Icc 0 (u 0 (b 0))) ∧
    Set.MapsTo (frontierFn G u) (Set.Icc 0 (u 0 (b 0))) (Set.Icc 0 (u 1 (b 1))) ∧
    Set.SurjOn (frontierFn G u) (Set.Icc 0 (u 0 (b 0))) (Set.Icc 0 (u 1 (b 1))) ∧
    ContinuousOn (frontierFn G u) (Set.Icc 0 (u 0 (b 0))) ∧
    frontierFn G u (u 0 (b 0)) = 0 ∧ frontierFn G u 0 = u 1 (b 1) ∧
    ∀ x, u 1 x ≤ frontierFn G u (u 0 x) :=
  have : PreconnectedSpace X := H.connected
  claim_7_3_j H.a3 H.rep H.cont H.frontier H.delta_lt_one H.best H.best0 H.best1

/-- The utilities of a pair solving (122.2): `δ u₁(x*) = u₁(y*)` and `δ u₂(y*) = u₂(x*)`. -/
theorem indiff_one_zero (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)) {i : Fin 2} {x y : X}
    (h : Indifferent (G.pref i) (some (x, 1)) (some (y, 0))) : δ * u i x = u i y := by
  have h1 := (hrep i _ _).mp h.1
  have h2 := (hrep i _ _).mp h.2
  simp only [discVal_some, pow_one, pow_zero, one_mul] at h1 h2
  exact le_antisymm h2 h1

/-- With two distinct agreements, each player's best agreement has positive utility. -/
theorem RubinsteinHyp.best_pos [Nontrivial X] (H : RubinsteinHyp G δ u b) (i : Fin 2) :
    0 < u i (b i) := by
  by_contra hle
  have hz : ∀ x, u i x = 0 := fun x =>
    le_antisymm (((H.best i).le H.rep x).trans (not_lt.mp hle)) (u_nonneg H.delta_lt_one H.rep i x)
  have heff : ∀ x, IsEfficient G x := fun x => by
    rw [isEfficient_iff H.rep]
    rintro ⟨y, hy⟩
    have := hy i
    rw [hz, hz] at this
    exact lt_irrefl _ this
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact hxy (eq_of_isEfficient_of_eq H.a3 H.rep (heff x) (heff y) i (by rw [hz, hz]))

/-- The equilibrium agreements give each proposer a positive utility. -/
theorem RubinsteinHyp.pair_pos [Nontrivial X] (H : RubinsteinHyp G δ u b) {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar) : 0 < u 0 xstar ∧ 0 < u 1 ystar := by
  have e0 := indiff_one_zero H.rep hp.1
  have e1 := indiff_one_zero H.rep hp.2.1
  have hδ := H.delta_lt_one
  have hb0e := (H.best 0).isEfficient H.rep
  have hb1e := (H.best 1).isEfficient H.rep
  have n0 := u_nonneg hδ H.rep 0 xstar
  have n1 := u_nonneg hδ H.rep 1 ystar
  constructor
  · by_contra hle
    have hx0 : u 0 xstar = 0 := le_antisymm (not_lt.mp hle) n0
    have hy0 : u 0 ystar = 0 := by rw [← e0, hx0, mul_zero]
    have hxy := eq_of_isEfficient_of_eq H.a3 H.rep hp.2.2.1 hp.2.2.2 0 (by rw [hx0, hy0])
    subst hxy
    have hy1 : u 1 xstar = 0 := by
      have : (1 - δ) * u 1 xstar = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    have hb := eq_of_isEfficient_of_eq H.a3 H.rep hb1e hp.2.2.1 0 (by rw [H.best1, hx0])
    have := H.best_pos 1
    rw [hb, hy1] at this
    exact lt_irrefl _ this
  · by_contra hle
    have hy1 : u 1 ystar = 0 := le_antisymm (not_lt.mp hle) n1
    have hx1 : u 1 xstar = 0 := by rw [← e1, hy1, mul_zero]
    have hxy := eq_of_isEfficient_of_eq H.a3 H.rep hp.2.2.1 hp.2.2.2 1 (by rw [hx1, hy1])
    subst hxy
    have hx0 : u 0 xstar = 0 := by
      have : (1 - δ) * u 0 xstar = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    have hb := eq_of_isEfficient_of_eq H.a3 H.rep hb0e hp.2.2.1 1 (by rw [H.best0, hx1])
    have := H.best_pos 0
    rw [hb, hx0] at this
    exact lt_irrefl _ this

/-! ### Definition (p. 123): the suprema and infima of SPE payoffs -/

/-- The SPE payoffs of player `i` in `Gᵢ` (O&R, §7.3.1, p. 123): the payoffs `δᵗ⁻ⁿ uᵢ(x)` (with
`0` for disagreement, which the book's definition omits) obtained in some subgame perfect
equilibrium from some history of type I at which `i` proposes, measured from that history. By
stationarity every such subgame is `Gᵢ` (`claim_7_3_h`), so these are the SPE payoffs of `Gᵢ`. -/
def speValues (G : AlternatingOffersGame X) (δ : ℝ) (u : Fin 2 → X → ℝ) (i : Fin 2) : Set ℝ :=
  {v | ∃ s : Profile (altOffersForm X).Strategy, G.toExtensiveGame.IsSubgamePerfect s ∧
    ∃ xs : List X, proposerAt xs.length = i ∧ v = contPay δ (u i) s xs}

/-- **Definition** (O&R, §7.3.1, p. 123). `Mᵢ(Gᵢ)`, the supremum of the SPE payoffs of `i` in
`Gᵢ`. -/
noncomputable def speSup (G : AlternatingOffersGame X) (δ : ℝ) (u : Fin 2 → X → ℝ) (i : Fin 2) :
    ℝ :=
  sSup (speValues G δ u i)

/-- **Definition** (O&R, §7.3.1, p. 123). `mᵢ(Gᵢ)`, the infimum of the SPE payoffs of `i` in
`Gᵢ`. -/
noncomputable def speInf (G : AlternatingOffersGame X) (δ : ℝ) (u : Fin 2 → X → ℝ) (i : Fin 2) :
    ℝ :=
  sInf (speValues G δ u i)

theorem contPay_mem_speValues {s : Profile (altOffersForm X).Strategy}
    (hs : G.toExtensiveGame.IsSubgamePerfect s) (xs : List X) :
    contPay δ (u (proposerAt xs.length)) s xs ∈ speValues G δ u (proposerAt xs.length) :=
  ⟨s, hs, xs, rfl, rfl⟩

theorem contPay_mem_Icc (H : RubinsteinHyp G δ u b) (i : Fin 2)
    (s : Profile (altOffersForm X).Strategy) (xs : List X) :
    contPay δ (u i) s xs ∈ Set.Icc 0 (u i (b i)) := by
  rcases contPay_cases H.delta_pos s xs with h | ⟨x, j, h⟩
  · rw [h]
    exact ⟨le_rfl, u_nonneg H.delta_lt_one H.rep i _⟩
  · rw [h]
    have hj : δ ^ j ≤ 1 := pow_le_one₀ H.delta_pos.le H.delta_lt_one.le
    have hx := u_nonneg H.delta_lt_one H.rep i x
    exact ⟨mul_nonneg (pow_nonneg H.delta_pos.le j) hx,
      (mul_le_of_le_one_left hx hj).trans ((H.best i).le H.rep x)⟩

theorem speValues_subset (H : RubinsteinHyp G δ u b) (i : Fin 2) :
    speValues G δ u i ⊆ Set.Icc 0 (u i (b i)) := by
  rintro v ⟨s, -, xs, -, rfl⟩
  exact contPay_mem_Icc H i s xs

theorem speValues_bddAbove (H : RubinsteinHyp G δ u b) (i : Fin 2) :
    BddAbove (speValues G δ u i) :=
  ⟨u i (b i), fun _ hv => (speValues_subset H i hv).2⟩

theorem speValues_bddBelow (H : RubinsteinHyp G δ u b) (i : Fin 2) :
    BddBelow (speValues G δ u i) :=
  ⟨0, fun _ hv => (speValues_subset H i hv).1⟩

omit [TopologicalSpace X] in
theorem exists_proposerAt (i : Fin 2) (x : X) : ∃ xs : List X, proposerAt xs.length = i := by
  rcases fin_two_cases i with rfl | rfl
  · exact ⟨[], by simp [proposerAt]⟩
  · exact ⟨[x], by simp [proposerAt]⟩

theorem speValues_nonempty (H : RubinsteinHyp G δ u b) {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar) (i : Fin 2) : (speValues G δ u i).Nonempty := by
  obtain ⟨xs, hxs⟩ := exists_proposerAt i xstar
  exact ⟨_, rubinsteinProfile G xstar ystar, rubinsteinProfile_isSubgamePerfect H.a3 hp, xs, hxs,
    rfl⟩

theorem speInf_le_speSup (H : RubinsteinHyp G δ u b) {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar) (i : Fin 2) : speInf G δ u i ≤ speSup G δ u i := by
  obtain ⟨v, hv⟩ := speValues_nonempty H hp i
  exact (csInf_le (speValues_bddBelow H i) hv).trans (le_csSup (speValues_bddAbove H i) hv)

theorem speSup_mem_Icc (H : RubinsteinHyp G δ u b) {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar) (i : Fin 2) :
    speSup G δ u i ∈ Set.Icc 0 (u i (b i)) := by
  obtain ⟨v, hv⟩ := speValues_nonempty H hp i
  exact ⟨(speValues_subset H i hv).1.trans (le_csSup (speValues_bddAbove H i) hv),
    csSup_le ⟨v, hv⟩ fun w hw => (speValues_subset H i hw).2⟩

theorem speInf_mem_Icc (H : RubinsteinHyp G δ u b) {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar) (i : Fin 2) :
    speInf G δ u i ∈ Set.Icc 0 (u i (b i)) := by
  obtain ⟨v, hv⟩ := speValues_nonempty H hp i
  exact ⟨le_csInf ⟨v, hv⟩ fun w hw => (speValues_subset H i hw).1,
    (csInf_le (speValues_bddBelow H i) hv).trans (speValues_subset H i hv).2⟩

/-- In a subgame perfect equilibrium, if the responder `r` gets more from accepting `y` than
`δ Mᵣ(Gᵣ)`, the proposer `p`'s payoff is at least `u_p(y)` (he can propose `y`, which `r` must
accept). The step behind (123.2). -/
theorem spe_accept_bound (H : RubinsteinHyp G δ u b) {s : Profile (altOffersForm X).Strategy}
    (hs : G.toExtensiveGame.IsSubgamePerfect s) {xs : List X} {p r : Fin 2}
    (hpp : proposerAt xs.length = p) (hrr : responderAt xs.length = r) {y : X}
    (hy : δ * speSup G δ u r < u r y) : u p y ≤ contPay δ (u p) s xs := by
  subst hpp hrr
  have hmem : contPay δ (u (responderAt xs.length)) s (xs ++ [y]) ∈
      speValues G δ u (responderAt xs.length) := by
    have := contPay_mem_speValues (δ := δ) (u := u) hs (xs ++ [y])
    simpa [proposerAt_succ] using this
  have hle := le_csSup (speValues_bddAbove H _) hmem
  have hlt : δ * contPay δ (u (responderAt xs.length)) s (xs ++ [y]) <
      u (responderAt xs.length) y :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle H.delta_pos.le) hy
  obtain ⟨-, hacc⟩ := spe_accept_of_lt H.delta_pos H.rep hs xs y hlt
  rw [← hacc (u (proposerAt xs.length))]
  exact spe_propPay_le H.delta_pos H.rep hs xs y

/-- In a subgame perfect equilibrium the responder `r`'s payoff is at least `δ mᵣ(Gᵣ)`: he can
reject the proposal. The step behind (124.1). -/
theorem spe_reject_bound (H : RubinsteinHyp G δ u b) {s : Profile (altOffersForm X).Strategy}
    (hs : G.toExtensiveGame.IsSubgamePerfect s) {xs : List X} {r : Fin 2}
    (hrr : responderAt xs.length = r) : δ * speInf G δ u r ≤ contPay δ (u r) s xs := by
  subst hrr
  have : Nonempty X := ⟨b 0⟩
  obtain ⟨x, -, hpay⟩ := contPay_eq_propPay (δ := δ) s xs (isNonterminal_rounds xs)
  have hmem : contPay δ (u (responderAt xs.length)) s (xs ++ [x]) ∈
      speValues G δ u (responderAt xs.length) := by
    have := contPay_mem_speValues (δ := δ) (u := u) hs (xs ++ [x])
    simpa [proposerAt_succ] using this
  have hle := csInf_le (speValues_bddBelow H _) hmem
  rw [hpay]
  exact (mul_le_mul_of_nonneg_left hle H.delta_pos.le).trans
    (spe_le_propPay H.delta_pos H.rep hs xs x).2

theorem proposerAt_eq_one_iff (t : ℕ) : proposerAt t = 1 ↔ responderAt t = 0 := by
  by_cases h : Even t <;> simp [proposerAt, responderAt, h]

theorem proposerAt_eq_zero_iff (t : ℕ) : proposerAt t = 0 ↔ responderAt t = 1 := by
  by_cases h : Even t <;> simp [proposerAt, responderAt, h]

/-- Feasibility: the pair of continuation payoffs lies weakly below the frontier. -/
theorem contPay_le_frontierFn (H : RubinsteinHyp G δ u b) (s : Profile (altOffersForm X).Strategy)
    (xs : List X) : contPay δ (u 1) s xs ≤ frontierFn G u (contPay δ (u 0) s xs) := by
  obtain ⟨-, P2, -, -, -, -, hφ0, P6⟩ := H.frontier_props
  rcases contPay_cases H.delta_pos s xs with h | ⟨x, j, h⟩
  · rw [h, h, hφ0]
    exact u_nonneg H.delta_lt_one H.rep 1 _
  · rw [h, h]
    have hj : δ ^ j ≤ 1 := pow_le_one₀ H.delta_pos.le H.delta_lt_one.le
    have hj0 : 0 ≤ δ ^ j := pow_nonneg H.delta_pos.le j
    have hx0 := u_nonneg H.delta_lt_one H.rep 0 x
    have hx1 := u_nonneg H.delta_lt_one H.rep 1 x
    have hmem : u 0 x ∈ Set.Icc 0 (u 0 (b 0)) := ⟨hx0, (H.best 0).le H.rep x⟩
    have hmem' : δ ^ j * u 0 x ∈ Set.Icc 0 (u 0 (b 0)) :=
      ⟨mul_nonneg hj0 hx0, (mul_le_of_le_one_left hx0 hj).trans hmem.2⟩
    calc δ ^ j * u 1 x ≤ u 1 x := mul_le_of_le_one_left hx1 hj
      _ ≤ frontierFn G u (u 0 x) := P6 x
      _ ≤ frontierFn G u (δ ^ j * u 0 x) :=
        P2.antitoneOn hmem' hmem (mul_le_of_le_one_left hx0 hj)

/-! ### Claim (p. 123): all subgames beginning with a proposal of player `i` are identical -/

omit [TopologicalSpace X] in
theorem isAltHist_rounds_append_iff (xs : List X) (k : List (X ⊕ Bool)) :
    IsAltHist (rounds xs ++ k) ↔ IsAltHist k := by
  refine ⟨fun H m hm => ?_, isAltHist_rounds_append xs⟩
  have hm' : (rounds xs).length + m < (rounds xs ++ k).length := by
    simp only [List.length_append]
    omega
  obtain ⟨h1, h2⟩ := H _ hm'
  rw [List.getElem_append_right (by omega)] at h1 h2
  simp only [Nat.add_sub_cancel_left] at h1 h2
  refine ⟨?_, fun he => ?_⟩
  · rw [← h1, length_rounds, Nat.even_add]
    simp
  · have := h2 he
    simp only [List.length_append] at this
    omega

omit [TopologicalSpace X] in
theorem altPlayer_rounds_append (xs : List X) (k : List (X ⊕ Bool)) :
    altPlayer (rounds xs ++ k) =
      if Even xs.length then altPlayer k else if altPlayer k = 0 then 1 else 0 := by
  have hl : (rounds xs ++ k).length = 2 * xs.length + k.length := by simp
  have hd : (2 * xs.length + k.length) / 2 = xs.length + k.length / 2 := by omega
  simp only [altPlayer, hl, hd, proposerAt, responderAt]
  by_cases h1 : Even xs.length <;> by_cases h2 : Even k.length <;>
    by_cases h3 : Even (k.length / 2) <;> simp [Nat.even_add, h1, h2, h3]

omit [TopologicalSpace X] in
theorem agreementOf_rounds (xs : List X) : agreementOf (Sum.inl (rounds xs)) = none := by
  rcases List.eq_nil_or_concat xs with h | ⟨zs, w, h⟩
  · simp [h, agreementOf]
  · rw [h, List.concat_eq_append, rounds_concat]
    simp [agreementOf]

omit [TopologicalSpace X] in
/-- The outcome of a terminal history `(h, z)` of the game, `h` of type I in period `n`, is the
outcome of `z` in the subgame `Γ(h)` shifted by `n` periods. -/
theorem agreementOf_embedSeq (xs : List X) (z : ActionSeq (X ⊕ Bool))
    (hz : (altOffersForm X).IsTerminal (embedSeq (rounds xs) z)) :
    agreementOf (embedSeq (rounds xs) z) =
      (agreementOf z).map fun p => (p.1, xs.length + p.2) := by
  rcases z with k | z
  · have hz' : (altOffersForm X).IsFiniteTerminal (rounds xs ++ k) := hz
    have hk : IsAltHist k := (isAltHist_rounds_append_iff xs k).mp hz'.1
    rcases isAltHist_cases k hk with ⟨ws, rfl⟩ | ⟨ws, x, rfl⟩ | ⟨ws, x, rfl⟩
    · change agreementOf (Sum.inl (rounds xs ++ rounds ws)) = _
      rw [← rounds_append, agreementOf_rounds, agreementOf_rounds]
      rfl
    · exfalso
      refine hz'.2 (Sum.inr true) ?_
      rw [← List.append_assoc, ← rounds_append]
      simpa using rounds_respond_mem (xs ++ ws) x true
    · change agreementOf (Sum.inl (rounds xs ++ (rounds ws ++ [Sum.inl x, Sum.inr true]))) = _
      rw [← List.append_assoc, ← rounds_append, agreementOf_accept, agreementOf_accept]
      simp
  · rfl

/-- **Claim** (O&R, §7.3.1, p. 123): "given the stationarity of the players' preferences, all
subgames that begin with a proposal of player `i` are identical". The subgame `Γ(h)` after a
history `h` of type I in period `n` has the same histories as the game, the same player function
when `n` is even and the one with the players' roles exchanged when `n` is odd, and (under a
representation `δᵗ uᵢ`) the same preferences over the outcomes of its terminal histories,
measured from its start. So `Γ(h)` is `G₁` (the game) when player 1 proposes after `h`, and
`G₂` when player 2 does. -/
theorem claim_7_3_h (hδ0 : 0 < δ) (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i))
    (xs : List X) :
    (∀ k, k ∈ ((altOffersForm X).subform (rounds xs) (rounds_mem xs)).H ↔
        k ∈ (altOffersForm X).H) ∧
      (∀ k, ((altOffersForm X).subform (rounds xs) (rounds_mem xs)).player k =
        if Even xs.length then altPlayer k else if altPlayer k = 0 then 1 else 0) ∧
      ∀ i (z z' : ((altOffersForm X).subform (rounds xs) (rounds_mem xs)).Terminal),
        (G.toExtensiveGame.subgame (rounds xs) (rounds_mem xs)).pref i z z' ↔
          G.pref i (agreementOf z.1) (agreementOf z'.1) := by
  refine ⟨fun k => isAltHist_rounds_append_iff xs k, fun k => altPlayer_rounds_append xs k,
    fun i z z' => ?_⟩
  have hshift : ∀ c : Option (X × ℕ), discVal δ (u i) (c.map fun p => (p.1, xs.length + p.2)) =
      δ ^ xs.length * discVal δ (u i) c := by
    rintro (_ | ⟨x, t⟩)
    · simp
    · simp [pow_add, mul_assoc]
  change G.pref i (agreementOf (embedSeq (rounds xs) z.1))
    (agreementOf (embedSeq (rounds xs) z'.1)) ↔ _
  rw [agreementOf_embedSeq xs z.1 ((altOffersForm X).isTerminal_subform.mp z.2),
    agreementOf_embedSeq xs z'.1 ((altOffersForm X).isTerminal_subform.mp z'.2), hrep i, hrep i,
    hshift, hshift]
  exact mul_le_mul_iff_right₀ (pow_pos hδ0 _)

/-! ### Step 1 (pp. 123-124): the inequalities (123.2), (124.1) and their mirror images -/

/-- **(123.2)** (O&R, p. 124): `m₂(G₂) ≥ φ(δ M₁(G₁))`. If player 1 rejects a proposal of
player 2 she gets at most `δ M₁(G₁)`, so she accepts anything giving her more; hence player 2
gets at least `φ(a)` for every `a > δ M₁(G₁)`, and by continuity at least `φ(δ M₁(G₁))`. -/
theorem eq_123_2 (H : RubinsteinHyp G δ u b) {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar) :
    frontierFn G u (δ * speSup G δ u 0) ≤ speInf G δ u 1 := by
  obtain ⟨P1, -, -, -, Pc, hφB, -, -⟩ := H.frontier_props
  obtain ⟨hM0, hM0B⟩ := speSup_mem_Icc H hp 0
  have hδ0 := H.delta_pos
  have hδM : δ * speSup G δ u 0 ≤ u 0 (b 0) :=
    (mul_le_of_le_one_left hM0 H.delta_lt_one.le).trans hM0B
  refine le_csInf (speValues_nonempty H hp 1) ?_
  rintro v ⟨s, hs, xs, hxs, rfl⟩
  by_contra hlt
  rw [not_le] at hlt
  have hv0 := (contPay_mem_Icc H 1 s xs).1
  obtain ⟨a, ha, hφa⟩ := intermediate_value_Icc' hδM
    (Pc.mono (Set.Icc_subset_Icc (mul_nonneg hδ0.le hM0) le_rfl))
    (⟨by rw [hφB]; linarith, by linarith⟩ :
      (contPay δ (u 1) s xs + frontierFn G u (δ * speSup G δ u 0)) / 2 ∈
        Set.Icc (frontierFn G u (u 0 (b 0))) (frontierFn G u (δ * speSup G δ u 0)))
  have hane : δ * speSup G δ u 0 < a := by
    rcases ha.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hφa
      linarith
  obtain ⟨y, -, hya, hφy⟩ := P1 a ⟨(mul_nonneg hδ0.le hM0).trans ha.1, ha.2⟩
  have := spe_accept_bound H hs hxs ((proposerAt_eq_one_iff _).mp hxs)
    (y := y) (by rw [hya]; exact hane)
  rw [← hφy, hφa] at this
  linarith

/-- **(124.1)** (O&R, p. 124): `M₁(G₁) ≤ φ⁻¹(δ m₂(G₂))`, stated as `δ m₂(G₂) ≤ φ(M₁(G₁))`
(equivalent, `φ` being strictly decreasing). Player 2 can reject player 1's opening proposal, so
his SPE payoff in `G₁` is at least `δ m₂(G₂)`; by feasibility player 1's payoff `v` satisfies
`φ(v) ≥ δ m₂(G₂)`, and by continuity so does `M₁(G₁)`. -/
theorem eq_124_1 (H : RubinsteinHyp G δ u b) {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar) :
    δ * speInf G δ u 1 ≤ frontierFn G u (speSup G δ u 0) := by
  obtain ⟨-, P2, -, -, Pc, -, hφ0, -⟩ := H.frontier_props
  obtain ⟨hM0, hM0B⟩ := speSup_mem_Icc H hp 0
  obtain ⟨hm1, hm1B⟩ := speInf_mem_Icc H hp 1
  have hδ0 := H.delta_pos
  have hδ1 := H.delta_lt_one
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c, hc, hφc⟩ := intermediate_value_Icc' hM0 (Pc.mono (Set.Icc_subset_Icc le_rfl hM0B))
    (⟨by linarith, by rw [hφ0]; nlinarith⟩ :
      (frontierFn G u (speSup G δ u 0) + δ * speInf G δ u 1) / 2 ∈
        Set.Icc (frontierFn G u (speSup G δ u 0)) (frontierFn G u 0))
  have hcM : c < speSup G δ u 0 := by
    rcases hc.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hφc
      linarith
  obtain ⟨v, ⟨s, hs, xs, hxs, rfl⟩, hcv⟩ := exists_lt_of_lt_csSup (speValues_nonempty H hp 0) hcM
  have hvmem := contPay_mem_Icc H 0 s xs
  have hlt2 := P2 ⟨hc.1, hc.2.trans hM0B⟩ hvmem hcv
  have hr := spe_reject_bound H hs ((proposerAt_eq_zero_iff _).mp hxs)
  have hf := contPay_le_frontierFn H s xs
  linarith

/-- The mirror image of (123.2) (O&R, p. 124, "similarly"): `φ(m₁(G₁)) ≤ δ M₂(G₂)`, i.e.
`m₁(G₁) ≥ φ⁻¹(δ M₂(G₂))`: player 2 accepts anything giving him more than `δ M₂(G₂)`. -/
theorem eq_124_mirror_1 (H : RubinsteinHyp G δ u b) {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar) :
    frontierFn G u (speInf G δ u 0) ≤ δ * speSup G δ u 1 := by
  obtain ⟨P1, -, -, -, Pc, hφB, -, -⟩ := H.frontier_props
  obtain ⟨hm0, hm0B⟩ := speInf_mem_Icc H hp 0
  obtain ⟨hM1, -⟩ := speSup_mem_Icc H hp 1
  have hδ0 := H.delta_pos
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c, hc, hφc⟩ := intermediate_value_Icc' hm0B
    (Pc.mono (Set.Icc_subset_Icc hm0 le_rfl))
    (⟨by rw [hφB]; nlinarith, by linarith⟩ :
      (δ * speSup G δ u 1 + frontierFn G u (speInf G δ u 0)) / 2 ∈
        Set.Icc (frontierFn G u (u 0 (b 0))) (frontierFn G u (speInf G δ u 0)))
  have hmc : speInf G δ u 0 < c := by
    rcases hc.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hφc
      linarith
  obtain ⟨v, ⟨s, hs, xs, hxs, rfl⟩, hvc⟩ := exists_lt_of_csInf_lt (speValues_nonempty H hp 0) hmc
  obtain ⟨x, -, hxc, hφx⟩ := P1 c ⟨hm0.trans hc.1, hc.2⟩
  have := spe_accept_bound H hs hxs ((proposerAt_eq_zero_iff _).mp hxs)
    (y := x) (by rw [← hφx, hφc]; linarith)
  rw [hxc] at this
  linarith

/-- The mirror image of (124.1) (O&R, p. 124, "similarly"): `M₂(G₂) ≤ φ(δ m₁(G₁))`: player 1
can reject player 2's opening proposal in `G₂`. -/
theorem eq_124_mirror_2 (H : RubinsteinHyp G δ u b) {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar) :
    speSup G δ u 1 ≤ frontierFn G u (δ * speInf G δ u 0) := by
  obtain ⟨-, P2, -, -, -, -, -, -⟩ := H.frontier_props
  obtain ⟨hm0, hm0B⟩ := speInf_mem_Icc H hp 0
  have hδ0 := H.delta_pos
  refine csSup_le (speValues_nonempty H hp 1) ?_
  rintro v ⟨s, hs, xs, hxs, rfl⟩
  have hr := spe_reject_bound H hs ((proposerAt_eq_one_iff _).mp hxs)
  have hf := contPay_le_frontierFn H s xs
  have hmem := contPay_mem_Icc H 0 s xs
  have hδm : δ * speInf G δ u 0 ∈ Set.Icc 0 (u 0 (b 0)) :=
    ⟨mul_nonneg hδ0.le hm0, (mul_le_of_le_one_left hm0 H.delta_lt_one.le).trans hm0B⟩
  exact hf.trans (P2.antitoneOn hδm hmem hr)

/-- A4 in utilities: the only `a ∈ [0, u₁(b¹)]` with `φ(a) = δ φ(δ a)` is `u₁(x*)` (an `a` with
this property gives the solution `(a*, b*)` of (122.2) with `u₁(a*) = a`, `u₁(b*) = δ a`). -/
theorem frontierFn_fixed_unique (H : RubinsteinHyp G δ u b) {xstar ystar : X}
    (huniq : ∀ x y, IsRubinsteinPair G x y → x = xstar ∧ y = ystar) (a : ℝ)
    (ha : a ∈ Set.Icc 0 (u 0 (b 0))) (hfix : frontierFn G u a = δ * frontierFn G u (δ * a)) :
    a = u 0 xstar := by
  obtain ⟨P1, -, -, -, -, -, -, -⟩ := H.frontier_props
  have hδa : δ * a ∈ Set.Icc 0 (u 0 (b 0)) :=
    ⟨mul_nonneg H.delta_pos.le ha.1, (mul_le_of_le_one_left ha.1 H.delta_lt_one.le).trans ha.2⟩
  obtain ⟨x, hx, hxa, hφx⟩ := P1 a ha
  obtain ⟨y, hy, hya, hφy⟩ := P1 (δ * a) hδa
  have hpair : IsRubinsteinPair G x y := by
    refine ⟨?_, ?_, hx, hy⟩
    · constructor <;> rw [H.rep 0] <;> simp [hxa, hya]
    · constructor <;> rw [H.rep 1] <;> simp [← hφx, ← hφy, hfix]
  rw [← hxa, (huniq x y hpair).1]

/-- **Step 1** (O&R, p. 123): `M₁(G₁) = m₁(G₁) = u₁(x*)` and `M₂(G₂) = m₂(G₂) = u₂(y*)`. The
proof combines (123.2), (124.1) and their mirror images with A4 through the intermediate value
theorem (`shakedSutton_core`). Needs two distinct agreements (`Nontrivial X`). -/
theorem step_1 [Nontrivial X] (H : RubinsteinHyp G δ u b) {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar)
    (huniq : ∀ x y, IsRubinsteinPair G x y → x = xstar ∧ y = ystar) :
    speSup G δ u 0 = u 0 xstar ∧ speInf G δ u 0 = u 0 xstar ∧
      speSup G δ u 1 = u 1 ystar ∧ speInf G δ u 1 = u 1 ystar := by
  obtain ⟨-, P2, -, -, Pc, hφB, hφ0, -⟩ := H.frontier_props
  have hB := H.best_pos 0
  have hφ0' : 0 < frontierFn G u 0 := by rw [hφ0]; exact H.best_pos 1
  have core := shakedSutton_core hB H.delta_pos H.delta_lt_one P2 Pc hφB hφ0'
    (frontierFn_fixed_unique H huniq) (speInf_mem_Icc H hp 0).1 (speInf_le_speSup H hp 0)
    (speSup_mem_Icc H hp 0).2 (speInf_le_speSup H hp 1) (eq_123_2 H hp) (eq_124_1 H hp)
    (eq_124_mirror_1 H hp) (eq_124_mirror_2 H hp)
  have hy : frontierFn G u (δ * u 0 xstar) = u 1 ystar := by
    rw [indiff_one_zero H.rep hp.1]
    exact frontierFn_eq H.a3 H.rep hp.2.2.2
  rw [hy] at core
  exact core

/-- **Step 1** (O&R, p. 123), as the book's parenthesis puts it: in every SPE, from every
history of type I the proposer's payoff is his utility of his equilibrium proposal (`u₁(x*)` for
player 1, `u₂(y*)` for player 2). -/
theorem step_1_value [Nontrivial X] (H : RubinsteinHyp G δ u b) {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar)
    (huniq : ∀ x y, IsRubinsteinPair G x y → x = xstar ∧ y = ystar)
    {s : Profile (altOffersForm X).Strategy} (hs : G.toExtensiveGame.IsSubgamePerfect s)
    (xs : List X) :
    contPay δ (u (proposerAt xs.length)) s xs =
      u (proposerAt xs.length) (eqProposal xstar ystar xs.length) := by
  obtain ⟨e1, e2, e3, e4⟩ := step_1 H hp huniq
  have hmem := contPay_mem_speValues (δ := δ) (u := u) hs xs
  have hle : contPay δ (u (proposerAt xs.length)) s xs ≤ speSup G δ u (proposerAt xs.length) :=
    le_csSup (speValues_bddAbove H _) hmem
  have hge : speInf G δ u (proposerAt xs.length) ≤ contPay δ (u (proposerAt xs.length)) s xs :=
    csInf_le (speValues_bddBelow H _) hmem
  by_cases h : Even xs.length
  · have hp0 : proposerAt xs.length = 0 := by simp [proposerAt, h]
    rw [hp0] at hle hge ⊢
    simp only [eqProposal, h, ↓reduceIte]
    rw [e1] at hle
    rw [e2] at hge
    exact le_antisymm hle hge
  · have hp1 : proposerAt xs.length = 1 := by simp [proposerAt, h]
    rw [hp1] at hle hge ⊢
    simp only [eqProposal, h, ↓reduceIte]
    rw [e3] at hle
    rw [e4] at hge
    exact le_antisymm hle hge

/-! ### The intermediate claims of Step 1 (p. 124) -/

/-- **Claim** (O&R, §7.3.1, p. 124): `M₁(G₁) ≥ u₁(x*)`, since the stationary SPE reaches
immediate agreement on `x*`. -/
theorem claim_7_3_k (H : RubinsteinHyp G δ u b) {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar) : u 0 xstar ≤ speSup G δ u 0 := by
  have hc := rubinsteinProfile_cell_rounds G xstar ystar []
  have hc' : cellFrom (rubinsteinProfile G xstar ystar) (rounds []) (rounds_mem [])
      = some (xstar, ([] : List X).length + 0) := by
    rw [hc]
    simp [eqProposal]
  have hv := contPay_of_some H.delta_pos (u 0) hc'
  rw [pow_zero, one_mul] at hv
  rw [← hv]
  exact le_csSup (speValues_bddAbove H 0)
    ⟨_, rubinsteinProfile_isSubgamePerfect H.a3 hp, [], by simp [proposerAt], rfl⟩

/-- **Claim** (O&R, §7.3.1, p. 124): `δ φ(δ u₁(b¹)) > 0 = u₂(b¹) = φ(u₁(b¹))`, hence (`φ`
decreasing) `u₁(b¹) > φ⁻¹(δ φ(δ u₁(b¹)))`, stated as `φ(u₁(b¹)) < δ φ(δ u₁(b¹))`. -/
theorem claim_7_3_m [Nontrivial X] (H : RubinsteinHyp G δ u b) :
    frontierFn G u (u 0 (b 0)) = 0 ∧ 0 < δ * frontierFn G u (δ * u 0 (b 0)) ∧
      frontierFn G u (u 0 (b 0)) < δ * frontierFn G u (δ * u 0 (b 0)) := by
  obtain ⟨-, P2, -, -, -, hφB, -, -⟩ := H.frontier_props
  have hB := H.best_pos 0
  have hδ0 := H.delta_pos
  have hlt := P2 ⟨mul_nonneg hδ0.le hB.le, (mul_le_of_le_one_left hB.le H.delta_lt_one.le)⟩
    ⟨hB.le, le_rfl⟩ (mul_lt_of_lt_one_left hB H.delta_lt_one)
  rw [hφB] at hlt ⊢
  exact ⟨rfl, mul_pos hδ0 hlt, mul_pos hδ0 hlt⟩

/-- **Claim** (O&R, §7.3.1, p. 124): from (123.2) and (124.1),
`M₁(G₁) ≤ φ⁻¹(δ φ(δ M₁(G₁)))`, stated as `δ φ(δ M₁(G₁)) ≤ φ(M₁(G₁))`. -/
theorem claim_7_3_n (H : RubinsteinHyp G δ u b) {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar) :
    δ * frontierFn G u (δ * speSup G δ u 0) ≤ frontierFn G u (speSup G δ u 0) :=
  (mul_le_mul_of_nonneg_left (eq_123_2 H hp) H.delta_pos.le).trans (eq_124_1 H hp)

/-- **Claim** (O&R, §7.3.1, p. 124): by continuity there is `U₁ ∈ [M₁(G₁), u₁(b¹))` with
`φ(U₁) = δ φ(δ U₁)`. -/
theorem claim_7_3_o [Nontrivial X] (H : RubinsteinHyp G δ u b) {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar) :
    ∃ U ∈ Set.Ico (speSup G δ u 0) (u 0 (b 0)),
      frontierFn G u U = δ * frontierFn G u (δ * U) := by
  obtain ⟨-, -, -, -, Pc, -, -, -⟩ := H.frontier_props
  obtain ⟨hM0, hM0B⟩ := speSup_mem_Icc H hp 0
  have hδ0 := H.delta_pos
  have hδmem : ∀ a ∈ Set.Icc 0 (u 0 (b 0)), δ * a ∈ Set.Icc 0 (u 0 (b 0)) := fun a ha =>
    ⟨mul_nonneg hδ0.le ha.1, (mul_le_of_le_one_left ha.1 H.delta_lt_one.le).trans ha.2⟩
  have hFc : ContinuousOn (fun a => frontierFn G u a - δ * frontierFn G u (δ * a))
      (Set.Icc (speSup G δ u 0) (u 0 (b 0))) :=
    (Pc.sub (continuousOn_const.mul (Pc.comp (continuousOn_const.mul continuousOn_id)
      fun a ha => hδmem a ha))).mono (Set.Icc_subset_Icc hM0 le_rfl)
  have hn := claim_7_3_n H hp
  obtain ⟨-, -, hm⟩ := claim_7_3_m H
  obtain ⟨U, hU, hFU⟩ := intermediate_value_Icc' hM0B hFc
    (⟨by linarith, by linarith⟩ :
      (0 : ℝ) ∈ Set.Icc (frontierFn G u (u 0 (b 0)) - δ * frontierFn G u (δ * u 0 (b 0)))
        (frontierFn G u (speSup G δ u 0) - δ * frontierFn G u (δ * speSup G δ u 0)))
  refine ⟨U, ⟨hU.1, lt_of_le_of_ne hU.2 fun e => ?_⟩, by simp only at hFU; linarith⟩
  rw [e] at hFU
  simp only at hFU
  linarith

/-- **Claim** (O&R, §7.3.1, p. 124): `M₁(G₁) ≤ u₁(x*)`: the `U₁` of `claim_7_3_o` gives a
solution of (122.2), which by A4 is `(x*, y*)`, so `U₁ = u₁(x*)`. -/
theorem claim_7_3_p [Nontrivial X] (H : RubinsteinHyp G δ u b) {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar)
    (huniq : ∀ x y, IsRubinsteinPair G x y → x = xstar ∧ y = ystar) :
    speSup G δ u 0 ≤ u 0 xstar := by
  obtain ⟨U, hU, hfix⟩ := claim_7_3_o H hp
  have hM0 := (speSup_mem_Icc H hp 0).1
  rw [← frontierFn_fixed_unique H huniq U ⟨hM0.trans hU.1, hU.2.le⟩ hfix]
  exact hU.1

/-- **Claim** (O&R, §7.3.1, p. 124), "similarly": `m₁(G₁) = u₁(x*)`, `M₂(G₂) = u₂(y*)` and
`m₂(G₂) = u₂(y*)` (with `M₁(G₁) = u₁(x*)` this is Step 1). -/
theorem claim_7_3_q [Nontrivial X] (H : RubinsteinHyp G δ u b) {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar)
    (huniq : ∀ x y, IsRubinsteinPair G x y → x = xstar ∧ y = ystar) :
    speInf G δ u 0 = u 0 xstar ∧ speSup G δ u 1 = u 1 ystar ∧ speInf G δ u 1 = u 1 ystar :=
  (step_1 H hp huniq).2

/-! ### Steps 2 and 3 (pp. 124-125) -/

/-- **Step 2** (O&R, p. 124), for every history of type I (so for `G₁` and, by `claim_7_3_r`,
`G₂`): in every SPE the proposer proposes his equilibrium proposal (`x*` for player 1, `y*` for
player 2), which is accepted at once. The responder's payoff is at least `δ` times his `Gᵣ`
payoff, i.e. at least his utility of the proposal, and the proposer's payoff is his utility of
it (Step 1); by A3 (not A1, as printed) and the efficiency of the proposal, the outcome is
immediate agreement on it. -/
theorem step_2 [Nontrivial X] (H : RubinsteinHyp G δ u b) {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar)
    (huniq : ∀ x y, IsRubinsteinPair G x y → x = xstar ∧ y = ystar)
    {s : Profile (altOffersForm X).Strategy} (hs : G.toExtensiveGame.IsSubgamePerfect s)
    (xs : List X) :
    (altOffersForm X).act s (rounds xs) (isNonterminal_rounds_of xs xstar) =
        Sum.inl (eqProposal xstar ystar xs.length) ∧
      (altOffersForm X).act s (rounds xs ++ [Sum.inl (eqProposal xstar ystar xs.length)])
        (isNonterminal_rounds_propose _ _) = Sum.inr true ∧
      cellFrom s (rounds xs) (rounds_mem xs) =
        some (eqProposal xstar ystar xs.length, xs.length) := by
  have hδ0 := H.delta_pos
  have hval := step_1_value H hp huniq hs xs
  obtain ⟨x, -, hpay⟩ := contPay_eq_propPay (δ := δ) s xs (isNonterminal_rounds_of xs xstar)
  have hnext := step_1_value H hp huniq hs (xs ++ [x])
  simp only [List.length_append, List.length_singleton, proposerAt_succ] at hnext
  have hR := indiff_one_zero H.rep (hp.responder xs.length)
  have hrge : u (responderAt xs.length) (eqProposal xstar ystar xs.length) ≤
      contPay δ (u (responderAt xs.length)) s xs := by
    rw [hpay, ← hR, ← hnext]
    exact (spe_le_propPay hδ0 H.rep hs xs x).2
  have hpos : 0 < u (proposerAt xs.length) (eqProposal xstar ystar xs.length) := by
    obtain ⟨h0, h1⟩ := H.pair_pos hp
    by_cases h : Even xs.length
    · simpa [proposerAt, eqProposal, h] using h0
    · simpa [proposerAt, eqProposal, h] using h1
  have hcell : cellFrom s (rounds xs) (rounds_mem xs) =
      some (eqProposal xstar ystar xs.length, xs.length) := by
    rcases cellFrom_rounds_cases s xs with hc | ⟨x', j, hc⟩
    · rw [contPay_of_none _ hc] at hval
      linarith
    · rw [contPay_of_some hδ0 _ hc] at hval hrge
      have hj : δ ^ j ≤ 1 := pow_le_one₀ hδ0.le H.delta_lt_one.le
      have hle : ∀ i, u i (eqProposal xstar ystar xs.length) ≤ u i x' := by
        intro i
        have hx' := u_nonneg H.delta_lt_one H.rep i x'
        have := mul_le_of_le_one_left hx' hj
        rcases eq_proposerAt_or_responderAt i xs.length with rfl | rfl
        · linarith
        · linarith
      have hxz : x' = eqProposal xstar ystar xs.length := by
        by_contra hne
        exact H.a3.false_of_le H.rep (hp.period xs.length).2 hne (hle 0) (hle 1)
      rw [hxz] at hval
      have hj0 : j = 0 := by
        by_contra hj0
        have := pow_lt_one₀ hδ0.le H.delta_lt_one hj0
        nlinarith
      rw [hc, hxz, hj0, add_zero]
  obtain ⟨x₁, hx₁, hc₁⟩ := cellFrom_rounds_eq s xs (isNonterminal_rounds_of xs xstar)
  rw [hc₁] at hcell
  rcases cellFrom_propose_cases s xs x₁ with ⟨ha, h⟩ | ⟨_, h⟩
  · rw [h] at hcell
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at hcell
    subst hcell
    exact ⟨hx₁, ha, by rw [hc₁, h]⟩
  · rw [h] at hcell
    have := le_of_cellFrom_rounds s _ hcell
    simp at this

/-- **Step 3** (O&R, pp. 124-125), for every history of type I: in every SPE the responder
accepts every proposal `y` he likes strictly more than the equilibrium proposal `z` of the
period, and rejects every `y` he likes strictly less (rejecting leads to his `Gᵣ` payoff, worth
`δ uᵣ(zₜ₊₁) = uᵣ(z)` now). -/
theorem step_3 [Nontrivial X] (H : RubinsteinHyp G δ u b) {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar)
    (huniq : ∀ x y, IsRubinsteinPair G x y → x = xstar ∧ y = ystar)
    {s : Profile (altOffersForm X).Strategy} (hs : G.toExtensiveGame.IsSubgamePerfect s)
    (xs : List X) (y : X) :
    (u (responderAt xs.length) (eqProposal xstar ystar xs.length) <
        u (responderAt xs.length) y →
      (altOffersForm X).act s (rounds xs ++ [Sum.inl y]) (isNonterminal_rounds_propose xs y) =
        Sum.inr true) ∧
    (u (responderAt xs.length) y <
        u (responderAt xs.length) (eqProposal xstar ystar xs.length) →
      (altOffersForm X).act s (rounds xs ++ [Sum.inl y]) (isNonterminal_rounds_propose xs y) =
        Sum.inr false) := by
  have hnext := step_1_value H hp huniq hs (xs ++ [y])
  simp only [List.length_append, List.length_singleton, proposerAt_succ] at hnext
  have hR := indiff_one_zero H.rep (hp.responder xs.length)
  have key : δ * contPay δ (u (responderAt xs.length)) s (xs ++ [y]) =
      u (responderAt xs.length) (eqProposal xstar ystar xs.length) := by
    rw [hnext, hR]
  refine ⟨fun h => (spe_accept_of_lt H.delta_pos H.rep hs xs y (by rw [key]; exact h)).1,
    fun h => (spe_reject_of_lt H.delta_pos H.rep hs xs y (by rw [key]; exact h)).1⟩

/-! ### Proposition 122.1 -/

/-- **Proposition 122.1** (O&R, p. 122). Let `⟨X, (≿ᵢ)⟩` satisfy A2-A4, with `X` connected and
containing two distinct agreements, `≿ᵢ` represented by `δᵗ uᵢ(x)` (`D` valued `0`) with `uᵢ`
continuous, and every preference level attained on the Pareto frontier (`FrontierAttains`, the
corrected form of the book's claim that the frontier is an interval); let `(x*, y*)` be the
unique pair of efficient agreements solving (122.2). Then the stationary profile is a subgame
perfect equilibrium, and in every SPE, after every history of type I in period `t` (so
`zₜ = x*` when player 1 proposes, `zₜ = y*` when player 2 proposes): the proposer proposes
`zₜ`; the responder accepts `zₜ`, accepts every `y` with `(y, 0) ≻ (zₜ, 0)` and rejects every
`y` with `(y, 0) ≺ (zₜ, 0)` (for him). A1 is not needed. -/
theorem proposition_122_1 [Nontrivial X] [PreconnectedSpace X] (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)) (hcont : ∀ i, Continuous (u i))
    (hA2 : AssumptionA2 G) (hA3 : AssumptionA3 G) (hA4 : AssumptionA4 G)
    (hFA : FrontierAttains G) {xstar ystar : X} (hp : IsRubinsteinPair G xstar ystar) :
    G.toExtensiveGame.IsSubgamePerfect (rubinsteinProfile G xstar ystar) ∧
    ∀ s : Profile (altOffersForm X).Strategy, G.toExtensiveGame.IsSubgamePerfect s →
      ∀ xs : List X,
        (altOffersForm X).act s (rounds xs) (isNonterminal_rounds_of xs xstar) =
          Sum.inl (eqProposal xstar ystar xs.length) ∧
        (altOffersForm X).act s (rounds xs ++ [Sum.inl (eqProposal xstar ystar xs.length)])
          (isNonterminal_rounds_propose _ _) = Sum.inr true ∧
        (∀ y, Strict (G.pref (responderAt xs.length)) (some (y, 0))
            (some (eqProposal xstar ystar xs.length, 0)) →
          (altOffersForm X).act s (rounds xs ++ [Sum.inl y])
            (isNonterminal_rounds_propose xs y) = Sum.inr true) ∧
        (∀ y, Strict (G.pref (responderAt xs.length))
            (some (eqProposal xstar ystar xs.length, 0)) (some (y, 0)) →
          (altOffersForm X).act s (rounds xs ++ [Sum.inl y])
            (isNonterminal_rounds_propose xs y) = Sum.inr false) := by
  obtain ⟨b, H⟩ := rubinsteinHyp_of_assumptions hδ0 hδ1 hrep hcont hA2 hA3 hFA
  have huniq : ∀ x y, IsRubinsteinPair G x y → x = xstar ∧ y = ystar := fun x y hq => by
    have e : (x, y) = (xstar, ystar) := hA4.unique (y₁ := (x, y)) hq hp
    simp only [Prod.mk.injEq] at e
    exact e
  refine ⟨rubinsteinProfile_isSubgamePerfect hA3 hp, fun s hs xs => ?_⟩
  obtain ⟨h1, h2, -⟩ := step_2 H hp huniq hs xs
  exact ⟨h1, h2, fun y hy => (step_3 H hp huniq hs xs y).1 ((strict_zero_iff hrep _ _ _).mp hy),
    fun y hy => (step_3 H hp huniq hs xs y).2 ((strict_zero_iff hrep _ _ _).mp hy)⟩

/-- **Rubinstein's theorem** (O&R, Proposition 122.1): an alias of `proposition_122_1`. -/
theorem rubinstein_theorem [Nontrivial X] [PreconnectedSpace X] (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)) (hcont : ∀ i, Continuous (u i))
    (hA2 : AssumptionA2 G) (hA3 : AssumptionA3 G) (hA4 : AssumptionA4 G)
    (hFA : FrontierAttains G) {xstar ystar : X} (hp : IsRubinsteinPair G xstar ystar) :
    G.toExtensiveGame.IsSubgamePerfect (rubinsteinProfile G xstar ystar) ∧
    ∀ s : Profile (altOffersForm X).Strategy, G.toExtensiveGame.IsSubgamePerfect s →
      ∀ xs : List X,
        (altOffersForm X).act s (rounds xs) (isNonterminal_rounds_of xs xstar) =
          Sum.inl (eqProposal xstar ystar xs.length) ∧
        (altOffersForm X).act s (rounds xs ++ [Sum.inl (eqProposal xstar ystar xs.length)])
          (isNonterminal_rounds_propose _ _) = Sum.inr true ∧
        (∀ y, Strict (G.pref (responderAt xs.length)) (some (y, 0))
            (some (eqProposal xstar ystar xs.length, 0)) →
          (altOffersForm X).act s (rounds xs ++ [Sum.inl y])
            (isNonterminal_rounds_propose xs y) = Sum.inr true) ∧
        (∀ y, Strict (G.pref (responderAt xs.length))
            (some (eqProposal xstar ystar xs.length, 0)) (some (y, 0)) →
          (altOffersForm X).act s (rounds xs ++ [Sum.inl y])
            (isNonterminal_rounds_propose xs y) = Sum.inr false) :=
  proposition_122_1 hδ0 hδ1 hrep hcont hA2 hA3 hA4 hFA hp

/-- Proposition 122.1 in `G₁`: in every SPE, after every history of type I in an even period,
player 1 proposes `x*`, which player 2 accepts; player 2 accepts every `x` with
`(x, 0) ≻₂ (x*, 0)` and rejects every `x` with `(x, 0) ≺₂ (x*, 0)`. -/
theorem proposition_122_1_player1 [Nontrivial X] [PreconnectedSpace X] (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i))
    (hcont : ∀ i, Continuous (u i)) (hA2 : AssumptionA2 G) (hA3 : AssumptionA3 G)
    (hA4 : AssumptionA4 G) (hFA : FrontierAttains G) {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar) {s : Profile (altOffersForm X).Strategy}
    (hs : G.toExtensiveGame.IsSubgamePerfect s) (xs : List X) (heven : Even xs.length) :
    (altOffersForm X).act s (rounds xs) (isNonterminal_rounds_of xs xstar) = Sum.inl xstar ∧
      (altOffersForm X).act s (rounds xs ++ [Sum.inl xstar]) (isNonterminal_rounds_propose _ _) =
        Sum.inr true ∧
      (∀ x, Strict (G.pref 1) (some (x, 0)) (some (xstar, 0)) →
        (altOffersForm X).act s (rounds xs ++ [Sum.inl x])
          (isNonterminal_rounds_propose xs x) = Sum.inr true) ∧
      (∀ x, Strict (G.pref 1) (some (xstar, 0)) (some (x, 0)) →
        (altOffersForm X).act s (rounds xs ++ [Sum.inl x])
          (isNonterminal_rounds_propose xs x) = Sum.inr false) := by
  have h := (proposition_122_1 hδ0 hδ1 hrep hcont hA2 hA3 hA4 hFA hp).2 s hs xs
  have he : eqProposal xstar ystar xs.length = xstar := by simp [eqProposal, heven]
  have hr : responderAt xs.length = 1 := by simp [responderAt, heven]
  rw [he, hr] at h
  exact h

/-- **Claim** (O&R, §7.3.1, p. 125): "arguments analogous to those in Steps 3 and 4 apply to
player 2's proposals and player 1's acceptance rule in every SPE of `G₂`" (the book has no
Step 4: Steps 2 and 3 are meant). In every SPE, after every history of type I in an odd period,
player 2 proposes `y*`, which player 1 accepts; player 1 accepts every `y` with
`(y, 0) ≻₁ (y*, 0)` and rejects every `y` with `(y, 0) ≺₁ (y*, 0)`. -/
theorem claim_7_3_r [Nontrivial X] [PreconnectedSpace X] (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)) (hcont : ∀ i, Continuous (u i))
    (hA2 : AssumptionA2 G) (hA3 : AssumptionA3 G) (hA4 : AssumptionA4 G)
    (hFA : FrontierAttains G) {xstar ystar : X} (hp : IsRubinsteinPair G xstar ystar)
    {s : Profile (altOffersForm X).Strategy} (hs : G.toExtensiveGame.IsSubgamePerfect s)
    (xs : List X) (hodd : ¬Even xs.length) :
    (altOffersForm X).act s (rounds xs) (isNonterminal_rounds_of xs xstar) = Sum.inl ystar ∧
      (altOffersForm X).act s (rounds xs ++ [Sum.inl ystar]) (isNonterminal_rounds_propose _ _) =
        Sum.inr true ∧
      (∀ y, Strict (G.pref 0) (some (y, 0)) (some (ystar, 0)) →
        (altOffersForm X).act s (rounds xs ++ [Sum.inl y])
          (isNonterminal_rounds_propose xs y) = Sum.inr true) ∧
      (∀ y, Strict (G.pref 0) (some (ystar, 0)) (some (y, 0)) →
        (altOffersForm X).act s (rounds xs ++ [Sum.inl y])
          (isNonterminal_rounds_propose xs y) = Sum.inr false) := by
  have h := (proposition_122_1 hδ0 hδ1 hrep hcont hA2 hA3 hA4 hFA hp).2 s hs xs
  have he : eqProposal xstar ystar xs.length = ystar := by simp [eqProposal, hodd]
  have hr : responderAt xs.length = 0 := by simp [responderAt, hodd]
  rw [he, hr] at h
  exact h

/-- **Claim** (O&R, §7.3.1, p. 123), essential uniqueness: any two SPE prescribe the same
proposals, and they can differ only in the response to a proposal `y` that the responder finds
indifferent to the equilibrium proposal `z` of the period and the proposer finds worse than
`z`; no such proposal is efficient. -/
theorem claim_7_3_g [Nontrivial X] [PreconnectedSpace X] (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)) (hcont : ∀ i, Continuous (u i))
    (hA2 : AssumptionA2 G) (hA3 : AssumptionA3 G) (hA4 : AssumptionA4 G)
    (hFA : FrontierAttains G) {xstar ystar : X} (hp : IsRubinsteinPair G xstar ystar)
    {s s' : Profile (altOffersForm X).Strategy} (hs : G.toExtensiveGame.IsSubgamePerfect s)
    (hs' : G.toExtensiveGame.IsSubgamePerfect s') (xs : List X) :
    (altOffersForm X).act s (rounds xs) (isNonterminal_rounds_of xs xstar) =
        (altOffersForm X).act s' (rounds xs) (isNonterminal_rounds_of xs xstar) ∧
      ∀ y, (altOffersForm X).act s (rounds xs ++ [Sum.inl y]) (isNonterminal_rounds_propose xs y)
          ≠ (altOffersForm X).act s' (rounds xs ++ [Sum.inl y])
            (isNonterminal_rounds_propose xs y) →
        Indifferent (G.pref (responderAt xs.length)) (some (y, 0))
            (some (eqProposal xstar ystar xs.length, 0)) ∧
          Strict (G.pref (proposerAt xs.length)) (some (eqProposal xstar ystar xs.length, 0))
            (some (y, 0)) ∧ ¬IsEfficient G y := by
  have h := (proposition_122_1 hδ0 hδ1 hrep hcont hA2 hA3 hA4 hFA hp).2 s hs xs
  have h' := (proposition_122_1 hδ0 hδ1 hrep hcont hA2 hA3 hA4 hFA hp).2 s' hs' xs
  refine ⟨h.1.trans h'.1.symm, fun y hne => ?_⟩
  have hr := (G.isBargainingPref (responderAt xs.length)).isPreference
  have hind : Indifferent (G.pref (responderAt xs.length)) (some (y, 0))
      (some (eqProposal xstar ystar xs.length, 0)) := by
    by_contra hni
    rcases hr.complete (some (y, 0)) (some (eqProposal xstar ystar xs.length, 0)) with h1 | h1
    · have hs1 : Strict (G.pref (responderAt xs.length)) (some (y, 0))
          (some (eqProposal xstar ystar xs.length, 0)) := ⟨h1, fun h2 => hni ⟨h1, h2⟩⟩
      exact hne ((h.2.2.1 y hs1).trans (h'.2.2.1 y hs1).symm)
    · have hs1 : Strict (G.pref (responderAt xs.length))
          (some (eqProposal xstar ystar xs.length, 0)) (some (y, 0)) :=
        ⟨h1, fun h2 => hni ⟨h2, h1⟩⟩
      exact hne ((h.2.2.2 y hs1).trans (h'.2.2.2 y hs1).symm)
  have hyz : y ≠ eqProposal xstar ystar xs.length := by
    rintro rfl
    exact hne (h.2.1.trans h'.2.1.symm)
  have hz := (hp.period xs.length).2
  have hstrict : Strict (G.pref (proposerAt xs.length))
      (some (eqProposal xstar ystar xs.length, 0)) (some (y, 0)) := by
    rcases (G.isBargainingPref (proposerAt xs.length)).isPreference.complete
      (some (eqProposal xstar ystar xs.length, 0)) (some (y, 0)) with h1 | h1
    · refine ⟨h1, fun h2 => hA3 _ hz y hyz fun i => ?_⟩
      rcases eq_proposerAt_or_responderAt i xs.length with rfl | rfl
      · exact h2
      · exact hind.1
    · exact absurd (fun i => by
        rcases eq_proposerAt_or_responderAt i xs.length with rfl | rfl
        · exact h1
        · exact hind.1) (hA3 _ hz y hyz)
  refine ⟨hind, hstrict, fun hy => hA3 y hy _ hyz.symm fun i => ?_⟩
  rcases eq_proposerAt_or_responderAt i xs.length with rfl | rfl
  · exact hstrict.1
  · exact hind.2

/-- **Claim** (O&R, §7.3.1, p. 125): if every agreement is efficient (as in split-the-pie) the
subgame perfect equilibrium is unique, not just essentially unique. -/
theorem claim_7_3_s [Nontrivial X] [PreconnectedSpace X] (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)) (hcont : ∀ i, Continuous (u i))
    (hA2 : AssumptionA2 G) (hA3 : AssumptionA3 G) (hA4 : AssumptionA4 G)
    (hFA : FrontierAttains G) (hall : ∀ x, IsEfficient G x) :
    ∃! s : Profile (altOffersForm X).Strategy, G.toExtensiveGame.IsSubgamePerfect s := by
  have hA4' := hA4
  obtain ⟨⟨xstar, ystar⟩, hp, -⟩ := hA4
  refine ⟨rubinsteinProfile G xstar ystar, rubinsteinProfile_isSubgamePerfect hA3 hp,
    fun s hs => ?_⟩
  have : Nonempty X := ⟨xstar⟩
  have hs' := rubinsteinProfile_isSubgamePerfect hA3 hp
  have hact : ∀ (h : List (X ⊕ Bool)) (hh : (altOffersForm X).IsNonterminal h),
      (altOffersForm X).act s h hh =
        (altOffersForm X).act (rubinsteinProfile G xstar ystar) h hh := by
    intro h hh
    rcases (isNonterminal_iff h).mp hh with ⟨xs, rfl⟩ | ⟨xs, y, rfl⟩
    · exact (claim_7_3_g hδ0 hδ1 hrep hcont hA2 hA3 hA4' hFA hp hs hs' xs).1
    · by_contra hne
      exact ((claim_7_3_g hδ0 hδ1 hrep hcont hA2 hA3 hA4' hFA hp hs hs' xs).2 y hne).2.2
        (hall y)
  funext i
  refine (altOffersForm X).strategy_ext fun k hk hpk => ?_
  subst hpk
  exact hact k hk

/-! ### The one-agreement game: Proposition 122.1 as printed fails -/

/-- Total indifference over `(X × T) ∪ {D}` for the one-agreement game. -/
def unitPref : Option (Unit × ℕ) → Option (Unit × ℕ) → Prop := fun _ _ => True

theorem isBargainingPref_unitPref : IsBargainingPref unitPref where
  isPreference := ⟨fun _ _ => Or.inl trivial, fun _ => trivial, fun _ _ _ _ _ => trivial⟩
  agree_pref_disagree _ _ := trivial
  time_valuable _ _ := trivial
  time_valuable_strict _ _ h := absurd trivial h.2
  stationary_succ _ _ _ := Iff.rfl
  stationary_same _ _ _ := Iff.rfl
  continuous _ _ _ _ _ _ _ _ _ := trivial

/-- The bargaining game with a single agreement, to which both players are indifferent at all
times (and to disagreement). `X = {()}` is compact and connected. -/
def unitGame : AlternatingOffersGame Unit where
  pref _ := unitPref
  isBargainingPref _ := isBargainingPref_unitPref

theorem unitGame_isEfficient : IsEfficient unitGame () := fun ⟨_, hy⟩ => (hy 0).2 trivial

/-- **Proposition 122.1** (O&R, p. 122) as printed is false when `X` has a single agreement:
the one-agreement game `unitGame` satisfies C1-C4, A1-A4, the representation `δᵗ · 0` (any
`δ`) and the frontier hypothesis, with `(x*, y*) = ((), ())`, but the profile in which every
proposal is rejected is a subgame perfect equilibrium (all outcomes are indifferent), so player
2 does not accept `x*` in every SPE. The corrected statement assumes two distinct agreements
(`Nontrivial X`). -/
theorem proposition_122_1_printed_false :
    (∀ i, IsDiscountedRepD (1 / 2) (fun _ : Unit => (0 : ℝ)) (unitGame.pref i)) ∧
      AssumptionA1 unitGame ∧ AssumptionA2 unitGame ∧ AssumptionA3 unitGame ∧
      AssumptionA4 unitGame ∧ FrontierAttains unitGame ∧ IsRubinsteinPair unitGame () () ∧
      ¬∀ s : Profile (altOffersForm Unit).Strategy, unitGame.toExtensiveGame.IsSubgamePerfect s →
        (altOffersForm Unit).act s (rounds [] ++ [Sum.inl ()]) (isNonterminal_rounds_propose [] ())
          = Sum.inr true := by
  have hpair : IsRubinsteinPair unitGame () () :=
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, unitGame_isEfficient, unitGame_isEfficient⟩
  refine ⟨fun i a c => ?_, fun x y hxy => absurd (Subsingleton.elim x y) hxy,
    fun i => ⟨(), fun _ => trivial, fun _ _ => ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩,
    fun x _ y hyx => absurd (Subsingleton.elim y x) hyx,
    ⟨((), ()), hpair, fun _ _ => Subsingleton.elim _ _⟩,
    fun _ _ => ⟨(), unitGame_isEfficient, ⟨trivial, trivial⟩⟩, hpair, fun hall => ?_⟩
  · rcases a with _ | ⟨_, _⟩ <;> rcases c with _ | ⟨_, _⟩ <;>
      simp [unitGame, unitPref, discVal]
  · have hs : unitGame.toExtensiveGame.IsSubgamePerfect
        (altProfile (fun _ => ()) fun _ => false) := fun _ _ _ _ _ _ => trivial
    have := hall _ hs
    rw [act_altProfile, altChoice_propose] at this
    simp at this

/-! ### An instance: split-the-pie with `δ = 1/2` and linear utilities -/

/-- `x* = (2/3, 1/3)` for split-the-pie with `δ = 1/2` and `uᵢ(x) = xᵢ`. -/
noncomputable def halfXstar : Pie := pieOf 0 (2 / 3)

/-- `y* = (1/3, 2/3)` for split-the-pie with `δ = 1/2` and `uᵢ(x) = xᵢ`. -/
noncomputable def halfYstar : Pie := pieOf 0 (1 / 3)

/-- The linear utilities `uᵢ(x) = xᵢ` of split-the-pie. -/
def pieShare (i : Fin 2) (x : Pie) : ℝ := x.1 i

theorem splitThePieHalf_rep (i : Fin 2) :
    IsDiscountedRepD (1 / 2) (pieShare i) (splitThePieHalf.pref i) :=
  splitPiePref_isDiscountedRepD (1 / 2) id i

theorem pieOf_zero_apply {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    (pieOf 0 a).1 0 = a ∧ (pieOf 0 a).1 1 = 1 - a := by
  refine ⟨pieOf_apply_self 0 h0 h1, ?_⟩
  rw [pieOf_apply_other (by decide : (1 : Fin 2) ≠ 0), clamp01_of_mem h0 h1]

theorem pie_ext {x y : Pie} (h : x.1 0 = y.1 0) : x = y := by
  apply Subtype.ext
  funext i
  have hx := x.add_eq_one
  have hy := y.add_eq_one
  rcases fin_two_cases i with rfl | rfl
  · exact h
  · linarith

theorem splitThePieHalf_isEfficient (x : Pie) : IsEfficient splitThePieHalf x := by
  rw [isEfficient_iff splitThePieHalf_rep]
  rintro ⟨y, hy⟩
  have h0 : x.1 0 < y.1 0 := hy 0
  have h1 : x.1 1 < y.1 1 := hy 1
  linarith [x.add_eq_one, y.add_eq_one]

theorem splitThePieHalf_assumptionA3 : AssumptionA3 splitThePieHalf := by
  intro x _ y hyx h
  have h0 : x.1 0 ≤ y.1 0 := (pref_zero_iff splitThePieHalf_rep 0 y x).mp (h 0)
  have h1 : x.1 1 ≤ y.1 1 := (pref_zero_iff splitThePieHalf_rep 1 y x).mp (h 1)
  exact hyx (pie_ext (by linarith [x.add_eq_one, y.add_eq_one]))

theorem splitThePieHalf_isRubinsteinPair :
    IsRubinsteinPair splitThePieHalf halfXstar halfYstar := by
  obtain ⟨hx0, hx1⟩ := pieOf_zero_apply (a := 2 / 3) (by norm_num) (by norm_num)
  obtain ⟨hy0, hy1⟩ := pieOf_zero_apply (a := 1 / 3) (by norm_num) (by norm_num)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, splitThePieHalf_isEfficient _, splitThePieHalf_isEfficient _⟩ <;>
    rw [splitThePieHalf_rep] <;>
    simp only [discVal_some, pow_one, pow_zero, one_mul, pieShare, halfXstar, halfYstar, hx0,
      hx1, hy0, hy1] <;> norm_num

theorem splitThePieHalf_pair_unique (x y : Pie) (h : IsRubinsteinPair splitThePieHalf x y) :
    x = halfXstar ∧ y = halfYstar := by
  have e0 := indiff_one_zero splitThePieHalf_rep h.1
  have e1 := indiff_one_zero splitThePieHalf_rep h.2.1
  simp only [pieShare] at e0 e1
  have hx := x.add_eq_one
  have hy := y.add_eq_one
  obtain ⟨hx0, -⟩ := pieOf_zero_apply (a := 2 / 3) (by norm_num) (by norm_num)
  obtain ⟨hy0, -⟩ := pieOf_zero_apply (a := 1 / 3) (by norm_num) (by norm_num)
  refine ⟨pie_ext ?_, pie_ext ?_⟩
  · rw [halfXstar, hx0]
    linarith
  · rw [halfYstar, hy0]
    linarith

/-- A concrete instance of the standing hypotheses `RubinsteinHyp` (and of the hypotheses of
Proposition 122.1): split-the-pie with `δ = 1/2` and `uᵢ(x) = xᵢ`. -/
theorem splitThePieHalf_rubinsteinHyp :
    RubinsteinHyp splitThePieHalf (1 / 2) pieShare (fun i => pieOf i 1) := by
  have hb : ∀ i : Fin 2, (pieOf i 1).1 i = 1 := fun i => pieOf_apply_self i zero_le_one le_rfl
  refine ⟨by norm_num, by norm_num, splitThePieHalf_rep,
    fun i => (continuous_apply i).comp continuous_subtype_val, fun i x => ?_, ?_, ?_,
    splitThePieHalf_assumptionA3,
    isPreconnected_iff_preconnectedSpace.mp isConnected_pieSet.isPreconnected,
    fun i z => ⟨z, splitThePieHalf_isEfficient z,
      ⟨(splitThePieHalf.isBargainingPref i).isPreference.refl _,
        (splitThePieHalf.isBargainingPref i).isPreference.refl _⟩⟩⟩
  · rw [pref_zero_iff splitThePieHalf_rep]
    simp only [pieShare, hb]
    exact x.le_one i
  · simp only [pieShare]
    rw [pieOf_apply_other (by decide : (1 : Fin 2) ≠ 0), clamp01_of_mem zero_le_one le_rfl]
    norm_num
  · simp only [pieShare]
    rw [pieOf_apply_other (by decide : (0 : Fin 2) ≠ 1), clamp01_of_mem zero_le_one le_rfl]
    norm_num

/-- **Proposition 122.1** for split-the-pie with `δ = 1/2` and `uᵢ(x) = xᵢ`: all hypotheses
hold, with `x* = (2/3, 1/3)` and `y* = (1/3, 2/3)`, and the subgame perfect equilibrium is
unique (`claim_7_3_s`). -/
theorem proposition_122_1_splitThePieHalf :
    AssumptionA1 splitThePieHalf ∧ AssumptionA2 splitThePieHalf ∧
      AssumptionA3 splitThePieHalf ∧ AssumptionA4 splitThePieHalf ∧
      FrontierAttains splitThePieHalf ∧
      IsRubinsteinPair splitThePieHalf halfXstar halfYstar ∧
      ∃! s : Profile (altOffersForm Pie).Strategy,
        splitThePieHalf.toExtensiveGame.IsSubgamePerfect s := by
  have H := splitThePieHalf_rubinsteinHyp
  have : PreconnectedSpace Pie := H.connected
  have : Nontrivial Pie := ⟨⟨pieOf 0 0, pieOf 0 1, fun e => by
    have := congrArg (fun x : Pie => x.1 0) e
    simp only [pieOf_apply_self 0 le_rfl zero_le_one,
      pieOf_apply_self 0 zero_le_one le_rfl] at this
    norm_num at this⟩⟩
  have hA1 : AssumptionA1 splitThePieHalf := fun x y hxy h =>
    hxy (pie_ext (le_antisymm ((pref_zero_iff splitThePieHalf_rep 0 y x).mp (h 0).2)
      ((pref_zero_iff splitThePieHalf_rep 0 x y).mp (h 0).1)))
  have hA2 : AssumptionA2 splitThePieHalf := by
    intro i
    refine ⟨pieOf i 1, H.best i, fun j hji => ?_⟩
    have hz : pieShare j (pieOf i 1) = 0 := by
      rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
      · exact absurd rfl hji
      · exact H.best0
      · exact H.best1
      · exact absurd rfl hji
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rw [splitThePieHalf_rep j] <;> simp [hz]
  have hA4 : AssumptionA4 splitThePieHalf :=
    ⟨(halfXstar, halfYstar), splitThePieHalf_isRubinsteinPair, fun p hp => by
      obtain ⟨h1, h2⟩ := splitThePieHalf_pair_unique p.1 p.2 hp
      rw [← h1, ← h2]⟩
  exact ⟨hA1, hA2, H.a3, hA4, H.frontier, splitThePieHalf_isRubinsteinPair,
    claim_7_3_s H.delta_pos H.delta_lt_one H.rep H.cont hA2 H.a3 hA4 H.frontier
      splitThePieHalf_isEfficient⟩

/-! ### Claim 7.3.j as printed: the frontier need not be an interval -/

/-- The polyline through `(0, 1)`, `(2/5, 3/5)`, `(3/10, 1/2)`, `(9/20, 1/5)`, `(1/2, 11/20)`,
`(1, 0)` in `ℝ²`: a compact connected set of agreements whose Pareto frontier (for
`uᵢ(x) = xᵢ`) is the union of the first and the last segment. -/
def polySet : Set (ℝ × ℝ) :=
  (fun t : ℝ => (2 / 5 * t, 1 - 2 / 5 * t)) '' Set.Icc 0 1 ∪
    (fun t : ℝ => (2 / 5 - 1 / 10 * t, 3 / 5 - 1 / 10 * t)) '' Set.Icc 0 1 ∪
    (fun t : ℝ => (3 / 10 + 3 / 20 * t, 1 / 2 - 3 / 10 * t)) '' Set.Icc 0 1 ∪
    (fun t : ℝ => (9 / 20 + 1 / 20 * t, 1 / 5 + 7 / 20 * t)) '' Set.Icc 0 1 ∪
    (fun t : ℝ => (1 / 2 + 1 / 2 * t, 11 / 20 - 11 / 20 * t)) '' Set.Icc 0 1

/-- The agreements of the counterexample: the points of `polySet`. -/
abbrev PolyX : Type := ↥polySet

theorem isConnected_polySet : IsConnected polySet := by
  have hc : ∀ f : ℝ → ℝ × ℝ, Continuous f → IsConnected (f '' Set.Icc 0 1) := fun f hf =>
    (isConnected_Icc zero_le_one).image f hf.continuousOn
  refine IsConnected.union ⟨(1 / 2, 11 / 20), Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num⟩,
      ⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩⟩ ?_ (hc _ (by fun_prop))
  refine IsConnected.union ⟨(9 / 20, 1 / 5), Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num⟩,
      ⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩⟩ ?_ (hc _ (by fun_prop))
  refine IsConnected.union ⟨(3 / 10, 1 / 2), Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num⟩,
      ⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩⟩ ?_ (hc _ (by fun_prop))
  exact IsConnected.union ⟨(2 / 5, 3 / 5), ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num⟩,
      ⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩⟩ (hc _ (by fun_prop)) (hc _ (by fun_prop))

theorem isCompact_polySet : IsCompact polySet := by
  have hc : ∀ f : ℝ → ℝ × ℝ, Continuous f → IsCompact (f '' Set.Icc 0 1) := fun f hf =>
    isCompact_Icc.image hf
  exact ((((hc _ (by fun_prop)).union (hc _ (by fun_prop))).union (hc _ (by fun_prop))).union
    (hc _ (by fun_prop))).union (hc _ (by fun_prop))

/-- Every point of the polyline lies in `[0, 1]²`, and is on the first segment, on the last
segment, or strictly below-left of `(2/5, 3/5)` or of `(1/2, 11/20)`. -/
theorem polySet_cases (p : ℝ × ℝ) (hp : p ∈ polySet) :
    (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ 1 ∧ p.2 ≤ 1) ∧
      ((∃ s, 0 ≤ s ∧ s ≤ 1 ∧ p = (2 / 5 * s, 1 - 2 / 5 * s)) ∨
        (∃ t, 0 ≤ t ∧ t ≤ 1 ∧ p = (1 / 2 + 1 / 2 * t, 11 / 20 - 11 / 20 * t)) ∨
        (p.1 < 2 / 5 ∧ p.2 < 3 / 5) ∨ (p.1 < 1 / 2 ∧ p.2 < 11 / 20)) := by
  rcases hp with (((⟨t, ⟨h0, h1⟩, rfl⟩ | ⟨t, ⟨h0, h1⟩, rfl⟩) | ⟨t, ⟨h0, h1⟩, rfl⟩) |
    ⟨t, ⟨h0, h1⟩, rfl⟩) | ⟨t, ⟨h0, h1⟩, rfl⟩
  · exact ⟨⟨by dsimp only; linarith, by dsimp only; linarith, by dsimp only; linarith,
      by dsimp only; linarith⟩, Or.inl ⟨t, h0, h1, rfl⟩⟩
  · refine ⟨⟨by dsimp only; linarith, by dsimp only; linarith, by dsimp only; linarith,
      by dsimp only; linarith⟩, ?_⟩
    rcases h0.eq_or_lt with h | h
    · subst h
      exact Or.inl ⟨1, zero_le_one, le_rfl, by norm_num⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by dsimp only; linarith, by dsimp only; linarith⟩))
  · exact ⟨⟨by dsimp only; linarith, by dsimp only; linarith, by dsimp only; linarith,
      by dsimp only; linarith⟩,
      Or.inr (Or.inr (Or.inr ⟨by dsimp only; linarith, by dsimp only; linarith⟩))⟩
  · refine ⟨⟨by dsimp only; linarith, by dsimp only; linarith, by dsimp only; linarith,
      by dsimp only; linarith⟩, ?_⟩
    rcases h1.eq_or_lt with h | h
    · subst h
      exact Or.inr (Or.inl ⟨0, le_rfl, zero_le_one, by norm_num⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨by dsimp only; linarith, by dsimp only; linarith⟩))
  · exact ⟨⟨by dsimp only; linarith, by dsimp only; linarith, by dsimp only; linarith,
      by dsimp only; linarith⟩, Or.inr (Or.inl ⟨t, h0, h1, rfl⟩)⟩

/-- The utilities `uᵢ(x) = xᵢ` on the polyline. -/
def polyU (i : Fin 2) (x : PolyX) : ℝ := if i = 0 then x.1.1 else x.1.2

theorem polyU_zero (x : PolyX) : polyU 0 x = x.1.1 := by simp [polyU]

theorem polyU_one (x : PolyX) : polyU 1 x = x.1.2 := by simp [polyU]

theorem continuous_polyU (i : Fin 2) : Continuous (polyU i) := by
  rcases fin_two_cases i with rfl | rfl
  · rw [show polyU 0 = fun x : PolyX => x.1.1 from funext polyU_zero]
    fun_prop
  · rw [show polyU 1 = fun x : PolyX => x.1.2 from funext polyU_one]
    fun_prop

theorem polyU_nonneg (i : Fin 2) (x : PolyX) : 0 ≤ polyU i x := by
  have h := (polySet_cases x.1 x.2).1
  rcases fin_two_cases i with rfl | rfl
  · rw [polyU_zero]
    exact h.1
  · rw [polyU_one]
    exact h.2.1

/-- The bargaining game on the polyline with `δ = 1/2` and `uᵢ(x) = xᵢ`. -/
noncomputable def polyGame : AlternatingOffersGame PolyX where
  pref i := UtilityPref (discVal (1 / 2) (polyU i))
  isBargainingPref i := claim_7_2_f (by norm_num) (by norm_num) (continuous_polyU i)
    (polyU_nonneg i) fun _ _ => Iff.rfl

theorem polyGame_rep (i : Fin 2) : IsDiscountedRepD (1 / 2) (polyU i) (polyGame.pref i) :=
  fun _ _ => Iff.rfl

/-- `(2/5, 3/5)`. -/
noncomputable def polyP : PolyX :=
  ⟨(2 / 5, 3 / 5), Or.inl (Or.inl (Or.inl (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num⟩)))⟩

/-- `(1/2, 11/20)`. -/
noncomputable def polyS : PolyX :=
  ⟨(1 / 2, 11 / 20), Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩⟩

/-- `(1, 0)`, the best agreement for player 1. -/
noncomputable def polyD : PolyX := ⟨(1, 0), Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num⟩⟩

/-- `(0, 1)`, the best agreement for player 2. -/
noncomputable def polyA : PolyX :=
  ⟨(0, 1), Or.inl (Or.inl (Or.inl (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩)))⟩

theorem polyGame_not_isEfficient {x p : PolyX} (h0 : x.1.1 < p.1.1) (h1 : x.1.2 < p.1.2) :
    ¬IsEfficient polyGame x := by
  rw [isEfficient_iff polyGame_rep]
  refine fun h => h ⟨p, fun i => ?_⟩
  rcases fin_two_cases i with rfl | rfl
  · rw [polyU_zero, polyU_zero]
    exact h0
  · rw [polyU_one, polyU_one]
    exact h1

theorem polyGame_isEfficient_P : IsEfficient polyGame polyP := by
  rw [isEfficient_iff polyGame_rep]
  rintro ⟨y, hy⟩
  have h0 := hy 0
  have h1 := hy 1
  rw [polyU_zero, polyU_zero] at h0
  rw [polyU_one, polyU_one] at h1
  simp only [polyP] at h0 h1
  rcases (polySet_cases y.1 y.2).2 with ⟨s, -, hs1, he⟩ | ⟨t, ht0, -, he⟩ | ⟨a, -⟩ | ⟨-, b⟩
  · rw [he] at h0
    dsimp only at h0
    linarith
  · rw [he] at h1
    dsimp only at h1
    linarith
  · linarith
  · linarith

theorem polyGame_isEfficient_S : IsEfficient polyGame polyS := by
  rw [isEfficient_iff polyGame_rep]
  rintro ⟨y, hy⟩
  have h0 := hy 0
  have h1 := hy 1
  rw [polyU_zero, polyU_zero] at h0
  rw [polyU_one, polyU_one] at h1
  simp only [polyS] at h0 h1
  rcases (polySet_cases y.1 y.2).2 with ⟨s, -, hs1, he⟩ | ⟨t, -, -, he⟩ | ⟨a, -⟩ | ⟨a, -⟩
  · rw [he] at h0
    dsimp only at h0
    linarith
  · rw [he] at h0 h1
    dsimp only at h0 h1
    linarith
  · linarith
  · linarith

theorem polyGame_assumptionA1 : AssumptionA1 polyGame := by
  intro x y hxy h
  refine hxy (Subtype.ext (Prod.ext ?_ ?_))
  · have h1 := (pref_zero_iff polyGame_rep 0 x y).mp (h 0).1
    have h2 := (pref_zero_iff polyGame_rep 0 y x).mp (h 0).2
    rw [polyU_zero, polyU_zero] at h1 h2
    exact le_antisymm h2 h1
  · have h1 := (pref_zero_iff polyGame_rep 1 x y).mp (h 1).1
    have h2 := (pref_zero_iff polyGame_rep 1 y x).mp (h 1).2
    rw [polyU_one, polyU_one] at h1 h2
    exact le_antisymm h2 h1

theorem polyGame_assumptionA2 : AssumptionA2 polyGame := by
  intro i
  rcases fin_two_cases i with rfl | rfl
  · refine ⟨polyD, fun x => ?_, fun j hj => ?_⟩
    · rw [pref_zero_iff polyGame_rep, polyU_zero, polyU_zero]
      exact (polySet_cases x.1 x.2).1.2.2.1
    · rcases fin_two_cases j with rfl | rfl
      · exact absurd rfl hj
      · have hz : polyU 1 polyD = 0 := by simp [polyU, polyD]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rw [polyGame_rep] <;> simp [hz]
  · refine ⟨polyA, fun x => ?_, fun j hj => ?_⟩
    · rw [pref_zero_iff polyGame_rep, polyU_one, polyU_one]
      exact (polySet_cases x.1 x.2).1.2.2.2
    · rcases fin_two_cases j with rfl | rfl
      · have hz : polyU 0 polyA = 0 := by simp [polyU, polyA]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rw [polyGame_rep] <;> simp [hz]
      · exact absurd rfl hj

theorem polyGame_assumptionA3 : AssumptionA3 polyGame := by
  intro x hx y hyx h
  have h0 := (pref_zero_iff polyGame_rep 0 y x).mp (h 0)
  have h1 := (pref_zero_iff polyGame_rep 1 y x).mp (h 1)
  rw [polyU_zero, polyU_zero] at h0
  rw [polyU_one, polyU_one] at h1
  apply hyx
  rcases (polySet_cases x.1 x.2).2 with ⟨s, hs0, hs1, hxe⟩ | ⟨t, ht0, ht1, hxe⟩ | ⟨a, b⟩ |
    ⟨a, b⟩
  · rw [hxe] at h0 h1
    dsimp only at h0 h1
    rcases (polySet_cases y.1 y.2).2 with ⟨s', -, -, hye⟩ | ⟨t', ht', -, hye⟩ | ⟨-, b'⟩ | ⟨-, b'⟩
    · rw [hye] at h0 h1
      dsimp only at h0 h1
      have hss : s' = s := by linarith
      apply Subtype.ext
      rw [hxe, hye, hss]
    · rw [hye] at h1
      dsimp only at h1
      linarith
    · linarith
    · linarith
  · rw [hxe] at h0 h1
    dsimp only at h0 h1
    rcases (polySet_cases y.1 y.2).2 with ⟨s', -, hs', hye⟩ | ⟨t', -, -, hye⟩ | ⟨a', -⟩ | ⟨a', -⟩
    · rw [hye] at h0
      dsimp only at h0
      linarith
    · rw [hye] at h0 h1
      dsimp only at h0 h1
      have htt : t' = t := by linarith
      apply Subtype.ext
      rw [hxe, hye, htt]
    · linarith
    · linarith
  · exact absurd hx (polyGame_not_isEfficient (p := polyP) a b)
  · exact absurd hx (polyGame_not_isEfficient (p := polyS) a b)

/-- **Claim 7.3.j as printed is false** (O&R, p. 123): "by the connectedness of `X` and the
continuity of the preference relations the domain of `φ` is an interval". On the compact
connected polyline `polySet` with `uᵢ(x) = xᵢ` and `δ = 1/2` (so C1-C4 hold), A1-A3 hold, but
the `u₁`-values of the efficient agreements contain `2/5` and `1/2` and not `9/20`: the domain
of `φ` is not an interval. -/
theorem claim_7_3_j_printed_false :
    IsCompact polySet ∧ IsConnected polySet ∧ (∀ i, Continuous (polyU i)) ∧
      (∀ i, IsDiscountedRepD (1 / 2) (polyU i) (polyGame.pref i)) ∧
      AssumptionA1 polyGame ∧ AssumptionA2 polyGame ∧ AssumptionA3 polyGame ∧
      (2 / 5 : ℝ) ∈ polyU 0 '' {x | IsEfficient polyGame x} ∧
      (1 / 2 : ℝ) ∈ polyU 0 '' {x | IsEfficient polyGame x} ∧
      (9 / 20 : ℝ) ∉ polyU 0 '' {x | IsEfficient polyGame x} ∧
      ¬(polyU 0 '' {x | IsEfficient polyGame x}).OrdConnected := by
  have hP : (2 / 5 : ℝ) ∈ polyU 0 '' {x | IsEfficient polyGame x} :=
    ⟨polyP, polyGame_isEfficient_P, by simp [polyU, polyP]⟩
  have hS : (1 / 2 : ℝ) ∈ polyU 0 '' {x | IsEfficient polyGame x} :=
    ⟨polyS, polyGame_isEfficient_S, by simp [polyU, polyS]⟩
  have hgap : (9 / 20 : ℝ) ∉ polyU 0 '' {x | IsEfficient polyGame x} := by
    rintro ⟨x, hx, hx0⟩
    rw [polyU_zero] at hx0
    rcases (polySet_cases x.1 x.2).2 with ⟨s, -, hs1, hxe⟩ | ⟨t, ht0, -, hxe⟩ | ⟨a, -⟩ | ⟨a, b⟩
    · rw [hxe] at hx0
      dsimp only at hx0
      linarith
    · rw [hxe] at hx0
      dsimp only at hx0
      linarith
    · linarith
    · exact polyGame_not_isEfficient (p := polyS) a b hx
  refine ⟨isCompact_polySet, isConnected_polySet, continuous_polyU, polyGame_rep,
    polyGame_assumptionA1, polyGame_assumptionA2, polyGame_assumptionA3, hP, hS, hgap,
    fun hoc => hgap (hoc.out hP hS ⟨by norm_num, by norm_num⟩)⟩

end OR.BargainingGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Split-the-pie: sufficient conditions for A4, Example 125.1, delay costs (O&R pp. 122, 125)

O&R Chapter 7, §7.3.1 (pp. 122, 125): split-the-pie instances of Proposition 122.1 and the
bridges to MWG.

* Split-the-pie games (`PieDesirable`) satisfy A1, A3 and the frontier hypothesis; with
  `IsSplitThePiePref` also A2 and the standing hypotheses of `proposition_122_1`
  (`splitThePie_rubinsteinHyp`, `splitThePie_spe_iff`). Different `δᵢ` are reduced to a common
  discount factor (`splitThePieGame_commonRep`).
* **Example 125.1** (`example_125_1`): the pair `(x*, y*)`, its formulas, A1-A4 and the unique
  SPE; `a*`, `b*` are MWG's `xstar` (`example_125_1_xstar`).
* **Bridge to MWG Chapter 9**: strategies are translated both ways (`toMWG`, `toOR`,
  `toOR_toMWG`) and O&R subgame perfection is MWG's `IsSPNE`
  (`isSubgamePerfect_iff_isSPNE_toMWG`, via `rubinstein_isSPNE` and `exercise_9_B_12`).
* **Bridge to MWG Chapter 22**: a common `δ` and concave utilities `wᵢ` (`concPieGame`): (122.2)
  is MWG's `IsStationary`, A4 follows from `exercise_22_E_11a`, and O&R subgame perfection is
  `UIsSPNE` (`isSubgamePerfect_iff_uIsSPNE_toMWG`, via `uSPNE_unique`).
* **Claims 7.3.c, 7.3.d** (p. 122), sufficient conditions for A4: increasing loss to delay
  (`claim_7_3_c`); a concave frontier with preferences `δᵢᵗxᵢ` (`claim_7_3_d`, corrected:
  the printed condition omits that the frontier reaches the axis, `claim_7_3_d_printed_false`).
* **Claim 7.3.t** (p. 125), per-period costs `xᵢ − cᵢt` (`D` ranked worst, our choice): A2 and A4
  fail (`claim_7_3_t`); "many pairs if `c₁ = c₂`" needs `c < 1` (`claim_7_3_t_printed_false`).
* **Exercise 125.2(a)** (`exercise_125_2_a`): for `c₁ < c₂` and `c₁ ≤ 1` the SPE is unique
  and is the stationary profile with `x* = (1, 0)`, `y* = (1 − c₁, c₁)`.
* **Exercise 125.2(b)** (`exercise_125_2_b`): for `c₁ = c₂ = c < 1` infinitely many SPE outcomes,
  and for `c ≤ 1/3` an SPE with agreement delayed to period 1 (`costDelay_isSubgamePerfect`).
-/

namespace OR.BargainingGames

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation Filter Topology

/-! ### Split-the-pie games satisfy A1, A2, A3 and the frontier hypothesis -/

/-- Period-0 desirability of the pie: at period `0` each player ranks agreements by her own
share (the property of split-the-pie preferences used for A1, A3 and efficiency; it also holds
for the delay-cost preferences of Exercise 125.2). -/
def PieDesirable (G : AlternatingOffersGame Pie) : Prop :=
  ∀ i (x y : Pie), G.pref i (some (x, 0)) (some (y, 0)) ↔ y.1 i ≤ x.1 i

theorem pieDesirable_of_isSplitThePiePref {G : AlternatingOffersGame Pie}
    (hs : ∀ i, IsSplitThePiePref i (G.pref i)) : PieDesirable G :=
  fun i x y => (hs i).pie_desirable x y 0

theorem pie_other_share (x : Pie) : x.1 1 = 1 - x.1 0 := by linarith [x.add_eq_one]

/-- Under period-0 desirability every division of the pie is efficient. -/
theorem PieDesirable.isEfficient {G : AlternatingOffersGame Pie} (hd : PieDesirable G)
    (x : Pie) : IsEfficient G x := by
  rintro ⟨y, hy⟩
  have h0 : x.1 0 < y.1 0 := not_le.mp fun h => (hy 0).2 ((hd 0 x y).mpr h)
  have h1 : x.1 1 < y.1 1 := not_le.mp fun h => (hy 1).2 ((hd 1 x y).mpr h)
  linarith [x.add_eq_one, y.add_eq_one]

/-- Under period-0 desirability A1 holds. -/
theorem PieDesirable.assumptionA1 {G : AlternatingOffersGame Pie} (hd : PieDesirable G) :
    AssumptionA1 G := fun x y hxy h =>
  hxy (pie_ext (le_antisymm ((hd 0 y x).mp (h 0).2) ((hd 0 x y).mp (h 0).1)))

/-- Under period-0 desirability A3 holds. -/
theorem PieDesirable.assumptionA3 {G : AlternatingOffersGame Pie} (hd : PieDesirable G) :
    AssumptionA3 G := by
  intro x _ y hyx h
  have h0 : x.1 0 ≤ y.1 0 := (hd 0 y x).mp (h 0)
  have h1 : x.1 1 ≤ y.1 1 := (hd 1 y x).mp (h 1)
  exact hyx (pie_ext (by linarith [x.add_eq_one, y.add_eq_one]))

/-- Under period-0 desirability every preference level is attained on the (whole) frontier. -/
theorem PieDesirable.frontierAttains {G : AlternatingOffersGame Pie} (hd : PieDesirable G) :
    FrontierAttains G := fun i z =>
  ⟨z, hd.isEfficient z, (G.isBargainingPref i).isPreference.refl _,
    (G.isBargainingPref i).isPreference.refl _⟩

/-- Giving the whole pie to `i` is giving nothing to the other player. -/
theorem pieOf_one_eq_pieOf_zero {i j : Fin 2} (hij : i ≠ j) : pieOf i 1 = pieOf j 0 := by
  apply pie_ext
  rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
  · exact absurd rfl hij
  · rw [pieOf_apply_self 0 zero_le_one le_rfl, pieOf_apply_other (by decide : (0 : Fin 2) ≠ 1),
      clamp01_of_mem le_rfl zero_le_one]
    norm_num
  · rw [pieOf_apply_self 0 le_rfl zero_le_one, pieOf_apply_other (by decide : (0 : Fin 2) ≠ 1),
      clamp01_of_mem zero_le_one le_rfl]
    norm_num
  · exact absurd rfl hij

/-- Split-the-pie satisfies A2 (O&R, p. 122): `bⁱ` gives the whole pie to `i`, and the other
player is indifferent between `(bⁱ, 1)`, `(bⁱ, 0)` and `D`. -/
theorem splitThePie_assumptionA2 {G : AlternatingOffersGame Pie}
    (hs : ∀ i, IsSplitThePiePref i (G.pref i)) : AssumptionA2 G := by
  intro i
  refine ⟨pieOf i 1, fun x => ?_, fun j hji => ?_⟩
  · rw [(hs i).pie_desirable, pieOf_apply_self i zero_le_one le_rfl]
    exact x.le_one i
  · have hb := G.isBargainingPref j
    have hD : Indifferent (G.pref j) (some (pieOf i 1, 0)) none := by
      rw [pieOf_one_eq_pieOf_zero (Ne.symm hji)]
      exact ⟨(hs j).disagreement.2, (hs j).disagreement.1⟩
    refine ⟨⟨hb.isPreference.trans _ _ _ (hb.agree_pref_disagree _ 1) hD.2,
      hb.time_valuable _ 0⟩, hD⟩

/-- The set of divisions of the pie has two distinct members. -/
theorem nontrivial_pie : Nontrivial Pie :=
  ⟨⟨pieOf 0 0, pieOf 0 1, fun e => by
    have := congrArg (fun x : Pie => x.1 0) e
    simp only [pieOf_apply_self 0 le_rfl zero_le_one,
      pieOf_apply_self 0 zero_le_one le_rfl] at this
    norm_num at this⟩⟩

/-- The set of divisions of the pie is connected. -/
theorem preconnectedSpace_pie : PreconnectedSpace Pie :=
  isPreconnected_iff_preconnectedSpace.mp isConnected_pieSet.isPreconnected

/-- The standing hypotheses `RubinsteinHyp` of the proof of Proposition 122.1 hold for every
split-the-pie game with a continuous representation `δᵗ uᵢ(x)` (common `δ`, `D` valued `0`),
with best agreements `bⁱ = pieOf i 1`. -/
theorem splitThePie_rubinsteinHyp {G : AlternatingOffersGame Pie}
    (hs : ∀ i, IsSplitThePiePref i (G.pref i)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {u : Fin 2 → Pie → ℝ} (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i))
    (hcont : ∀ i, Continuous (u i)) : RubinsteinHyp G δ u (fun i => pieOf i 1) := by
  have hd := pieDesirable_of_isSplitThePiePref hs
  have hz : ∀ i j : Fin 2, i ≠ j → u j (pieOf i 1) = 0 := fun i j hij => by
    rw [pieOf_one_eq_pieOf_zero hij]
    have h1 := (hrep j _ _).mp (hs j).disagreement.1
    have h2 := (hrep j _ _).mp (hs j).disagreement.2
    simp only [discVal_none, discVal_some, pow_zero, one_mul] at h1 h2
    exact le_antisymm h1 h2
  refine ⟨hδ0, hδ1, hrep, hcont, fun i x => ?_, hz 0 1 (by decide), hz 1 0 (by decide),
    hd.assumptionA3, preconnectedSpace_pie, hd.frontierAttains⟩
  rw [hd i, pieOf_apply_self i zero_le_one le_rfl]
  exact x.le_one i

/-- Proposition 122.1 for split-the-pie: given a continuous representation `δᵗ uᵢ(x)` with a
common `δ` (Fishburn and Rubinstein's theorem, a hypothesis) and A4 with the pair `(x*, y*)`,
the stationary profile is the unique subgame perfect equilibrium (`claim_7_3_s`). -/
theorem splitThePie_spe_iff {G : AlternatingOffersGame Pie}
    (hs : ∀ i, IsSplitThePiePref i (G.pref i)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {u : Fin 2 → Pie → ℝ} (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i))
    (hcont : ∀ i, Continuous (u i)) (hA4 : AssumptionA4 G) {xstar ystar : Pie}
    (hp : IsRubinsteinPair G xstar ystar) (s : Profile (altOffersForm Pie).Strategy) :
    G.toExtensiveGame.IsSubgamePerfect s ↔ s = rubinsteinProfile G xstar ystar := by
  have hd := pieDesirable_of_isSplitThePiePref hs
  have : Nontrivial Pie := nontrivial_pie
  have : PreconnectedSpace Pie := preconnectedSpace_pie
  have hu := claim_7_3_s hδ0 hδ1 hrep hcont (splitThePie_assumptionA2 hs) hd.assumptionA3 hA4
    hd.frontierAttains hd.isEfficient
  have hR := rubinsteinProfile_isSubgamePerfect hd.assumptionA3 hp
  refine ⟨fun h => hu.unique h hR, fun h => h ▸ hR⟩

/-! ### A common discount factor for split-the-pie with different `δᵢ` -/

/-- The utility `wᵢ(xᵢ)` of player `i`'s own share is continuous on the pie. -/
theorem continuous_share_util {w : ℝ → ℝ} (hwc : ContinuousOn w (Set.Icc 0 1)) (i : Fin 2) :
    Continuous fun x : Pie => w (x.1 i) :=
  hwc.comp_continuous ((continuous_apply i).comp continuous_subtype_val)
    fun x => ⟨x.nonneg i, x.le_one i⟩

/-- The split-the-pie game `δᵢᵗ wᵢ(xᵢ)` (Example 120.1) with possibly different discount factors
has a continuous representation with the COMMON discount factor `δ₁` (O&R's rescaling, p. 119,
`claim_7_2_g_disagreement`): player 2's utility becomes `w₂(x₂)^{ln δ₁ / ln δ₂}`. -/
theorem splitThePieGame_commonRep (δ : Fin 2 → ℝ) (w : Fin 2 → ℝ → ℝ) (hδ0 : ∀ i, 0 < δ i)
    (hδ1 : ∀ i, δ i < 1) (hw : ∀ i, StrictMonoOn (w i) (Set.Icc 0 1))
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) (hw0 : ∀ i, w i 0 = 0) :
    ∃ u : Fin 2 → Pie → ℝ,
      (∀ i, IsDiscountedRepD (δ 0) (u i) ((splitThePieGame δ w hδ0 hδ1 hw hwc hw0).pref i)) ∧
      ∀ i, Continuous (u i) := by
  have hu0 : ∀ x : Pie, 0 ≤ w 1 (x.1 1) := fun x => by
    rw [← hw0 1]
    exact (hw 1).monotoneOn ⟨le_rfl, zero_le_one⟩ ⟨x.nonneg 1, x.le_one 1⟩ (x.nonneg 1)
  obtain ⟨h1, h1c⟩ := claim_7_2_g_disagreement (hδ0 1) (hδ1 1) (hδ0 0) (hδ1 0) hu0
    (splitPiePref_isDiscountedRepD (δ 1) (w 1) 1)
  refine ⟨fun i => if i = 0 then fun x => w 0 (x.1 0)
    else fun x => w 1 (x.1 1) ^ (Real.log (δ 0) / Real.log (δ 1)), fun i => ?_, fun i => ?_⟩
  · rcases fin_two_cases i with rfl | rfl
    · exact splitPiePref_isDiscountedRepD (δ 0) (w 0) 0
    · exact h1
  · rcases fin_two_cases i with rfl | rfl
    · exact continuous_share_util (hwc 0) 0
    · exact h1c (continuous_share_util (hwc 1) 1)

/-- The split-the-pie game `δᵢᵗ wᵢ(xᵢ)` has the split-the-pie properties of Example 120.1. -/
theorem splitThePieGame_isSplitThePiePref (δ : Fin 2 → ℝ) (w : Fin 2 → ℝ → ℝ)
    (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1) (hw : ∀ i, StrictMonoOn (w i) (Set.Icc 0 1))
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) (hw0 : ∀ i, w i 0 = 0) (i : Fin 2) :
    IsSplitThePiePref i ((splitThePieGame δ w hδ0 hδ1 hw hwc hw0).pref i) :=
  (example_120_1 (hδ0 i) (hδ1 i) (hw i) (hwc i) (hw0 i) i).2

/-- Proposition 122.1 for every split-the-pie game `δᵢᵗ wᵢ(xᵢ)` satisfying A4: the stationary
profile of the pair `(x*, y*)` is the unique subgame perfect equilibrium. No representation
hypothesis is needed (it is constructed by rescaling, `splitThePieGame_commonRep`). -/
theorem splitThePieGame_spe_iff (δ : Fin 2 → ℝ) (w : Fin 2 → ℝ → ℝ) (hδ0 : ∀ i, 0 < δ i)
    (hδ1 : ∀ i, δ i < 1) (hw : ∀ i, StrictMonoOn (w i) (Set.Icc 0 1))
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) (hw0 : ∀ i, w i 0 = 0)
    (hA4 : AssumptionA4 (splitThePieGame δ w hδ0 hδ1 hw hwc hw0)) {xstar ystar : Pie}
    (hp : IsRubinsteinPair (splitThePieGame δ w hδ0 hδ1 hw hwc hw0) xstar ystar)
    (s : Profile (altOffersForm Pie).Strategy) :
    (splitThePieGame δ w hδ0 hδ1 hw hwc hw0).toExtensiveGame.IsSubgamePerfect s ↔
      s = rubinsteinProfile (splitThePieGame δ w hδ0 hδ1 hw hwc hw0) xstar ystar := by
  obtain ⟨u, hrep, hcont⟩ := splitThePieGame_commonRep δ w hδ0 hδ1 hw hwc hw0
  exact splitThePie_spe_iff (splitThePieGame_isSplitThePiePref δ w hδ0 hδ1 hw hwc hw0)
    (hδ0 0) (hδ1 0) hrep hcont hA4 hp s

/-! ### Example 125.1: linear split-the-pie with discount factors `δᵢ` -/

/-- The linear split-the-pie game of Example 125.1 (O&R, p. 125): `≿ᵢ` represented by
`δᵢᵗ xᵢ`. -/
noncomputable def linPieGame (δ : Fin 2 → ℝ) (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1) :
    AlternatingOffersGame Pie :=
  splitThePieGame δ (fun _ => id) hδ0 hδ1 (fun _ => strictMono_id.strictMonoOn _)
    (fun _ => continuous_id.continuousOn) (fun _ => rfl)

/-- `a* = (1 − δ₂)/(1 − δ₁δ₂)`, player 1's share in her own proposal (Example 125.1). -/
noncomputable def ex125a (δ : Fin 2 → ℝ) : ℝ := (1 - δ 1) / (1 - δ 0 * δ 1)

/-- `b* = (1 − δ₁)/(1 − δ₁δ₂)`, player 2's share in his own proposal (Example 125.1). -/
noncomputable def ex125b (δ : Fin 2 → ℝ) : ℝ := (1 - δ 0) / (1 - δ 0 * δ 1)

/-- `x* = (a*, 1 − a*)`. -/
noncomputable def ex125x (δ : Fin 2 → ℝ) : Pie := pieOf 0 (ex125a δ)

/-- `y* = (1 − b*, b*)`. -/
noncomputable def ex125y (δ : Fin 2 → ℝ) : Pie := pieOf 0 (1 - ex125b δ)

theorem one_sub_mul_pos' {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1) :
    0 < 1 - δ 0 * δ 1 := by
  nlinarith [hδ0 0, hδ0 1, hδ1 0, hδ1 1]

/-- The equations of Example 125.1: `1 − b* = δ₁a*`, `1 − a* = δ₂b*`, and `a*, b* ∈ (0, 1)`. -/
theorem ex125_eqs {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1) :
    1 - ex125b δ = δ 0 * ex125a δ ∧ 1 - ex125a δ = δ 1 * ex125b δ ∧
      0 < ex125a δ ∧ ex125a δ < 1 ∧ 0 < ex125b δ ∧ ex125b δ < 1 := by
  have hD := one_sub_mul_pos' hδ0 hδ1
  have a0 := hδ0 0
  have a1 := hδ0 1
  have b0 := hδ1 0
  have b1 := hδ1 1
  unfold ex125a ex125b
  refine ⟨?_, ?_, div_pos (by linarith) hD, (div_lt_one hD).mpr (by nlinarith),
    div_pos (by linarith) hD, (div_lt_one hD).mpr (by nlinarith)⟩
  · have hD2 : 1 - δ 1 * δ 0 ≠ 0 := by rw [mul_comm]; exact hD.ne'
    have hD1 : 1 - δ 0 * δ 1 ≠ 0 := hD.ne'
    field_simp
    ring
  · have hD2 : 1 - δ 1 * δ 0 ≠ 0 := by rw [mul_comm]; exact hD.ne'
    have hD1 : 1 - δ 0 * δ 1 ≠ 0 := hD.ne'
    field_simp
    ring

theorem linPieGame_rep {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1) (i : Fin 2) :
    IsDiscountedRepD (δ i) (pieShare i) ((linPieGame δ hδ0 hδ1).pref i) :=
  splitPiePref_isDiscountedRepD (δ i) id i

theorem linPieGame_isSplitThePiePref {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i)
    (hδ1 : ∀ i, δ i < 1) (i : Fin 2) : IsSplitThePiePref i ((linPieGame δ hδ0 hδ1).pref i) :=
  splitThePieGame_isSplitThePiePref _ _ _ _ _ _ _ i

/-- Indifference under a representation is equality of the representing values. -/
theorem indifferent_iff_of_represents {α : Type*} {f : α → ℝ} {r : α → α → Prop}
    (hf : Represents f r) (a b : α) : Indifferent r a b ↔ f a = f b := by
  unfold Indifferent
  rw [hf, hf]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- In the linear game, `(x, 1) ∼ᵢ (y, 0)` iff `δᵢ xᵢ = yᵢ`. -/
theorem linPieGame_indiff {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1) (i : Fin 2)
    (x y : Pie) : Indifferent ((linPieGame δ hδ0 hδ1).pref i) (some (x, 1)) (some (y, 0)) ↔
      δ i * x.1 i = y.1 i := by
  rw [indifferent_iff_of_represents (linPieGame_rep hδ0 hδ1 i)]
  simp [pieShare]

/-- **Example 125.1** (O&R, p. 125). In the split-the-pie game in which player `i`'s preferences
are represented by `δᵢᵗ xᵢ` (`δᵢ ∈ (0, 1)`), `x* = (a*, 1 − a*)` and `y* = (1 − b*, b*)` with
`1 − b* = δ₁a*`, `1 − a* = δ₂b*`, so `a* = (1 − δ₂)/(1 − δ₁δ₂)` and `b* = (1 − δ₁)/(1 − δ₁δ₂)`:
`(x*, y*)` is the unique pair of (efficient) agreements solving (122.2), A1-A4 hold, and the
stationary profile of Proposition 122.1 is the unique subgame perfect equilibrium. -/
theorem example_125_1 {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1) :
    1 - ex125b δ = δ 0 * ex125a δ ∧ 1 - ex125a δ = δ 1 * ex125b δ ∧
    IsRubinsteinPair (linPieGame δ hδ0 hδ1) (ex125x δ) (ex125y δ) ∧
    (∀ x y, IsRubinsteinPair (linPieGame δ hδ0 hδ1) x y → x = ex125x δ ∧ y = ex125y δ) ∧
    AssumptionA1 (linPieGame δ hδ0 hδ1) ∧ AssumptionA2 (linPieGame δ hδ0 hδ1) ∧
    AssumptionA3 (linPieGame δ hδ0 hδ1) ∧ AssumptionA4 (linPieGame δ hδ0 hδ1) ∧
    ∀ s : Profile (altOffersForm Pie).Strategy,
      (linPieGame δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect s ↔
        s = rubinsteinProfile (linPieGame δ hδ0 hδ1) (ex125x δ) (ex125y δ) := by
  obtain ⟨e1, e2, ha0, ha1, hb0, hb1⟩ := ex125_eqs hδ0 hδ1
  have hs := linPieGame_isSplitThePiePref hδ0 hδ1
  have hd := pieDesirable_of_isSplitThePiePref hs
  obtain ⟨hx0, hx1⟩ := pieOf_zero_apply (a := ex125a δ) ha0.le ha1.le
  obtain ⟨hy0, hy1⟩ := pieOf_zero_apply (a := 1 - ex125b δ) (by linarith) (by linarith)
  have hp : IsRubinsteinPair (linPieGame δ hδ0 hδ1) (ex125x δ) (ex125y δ) := by
    refine ⟨(linPieGame_indiff hδ0 hδ1 0 _ _).mpr ?_, (linPieGame_indiff hδ0 hδ1 1 _ _).mpr ?_,
      hd.isEfficient _, hd.isEfficient _⟩
    · simp only [ex125x, ex125y, hx0, hy0]
      linarith
    · simp only [ex125x, ex125y, hx1, hy1]
      linarith
  have huniq : ∀ x y, IsRubinsteinPair (linPieGame δ hδ0 hδ1) x y →
      x = ex125x δ ∧ y = ex125y δ := by
    intro x y h
    have q0 := (linPieGame_indiff hδ0 hδ1 0 _ _).mp h.1
    have q1 := (linPieGame_indiff hδ0 hδ1 1 _ _).mp h.2.1
    rw [pie_other_share x, pie_other_share y] at q1
    have hD := one_sub_mul_pos' hδ0 hδ1
    have hxa : x.1 0 = ex125a δ := by
      unfold ex125a
      rw [eq_div_iff hD.ne']
      nlinarith
    refine ⟨pie_ext ?_, pie_ext ?_⟩
    · simp only [ex125x, hx0, hxa]
    · simp only [ex125y, hy0]
      rw [← q0, hxa]
      linarith
  have hA4 : AssumptionA4 (linPieGame δ hδ0 hδ1) :=
    ⟨(ex125x δ, ex125y δ), hp, fun q hq => by
      obtain ⟨h1, h2⟩ := huniq q.1 q.2 hq
      rw [← h1, ← h2]⟩
  exact ⟨e1, e2, hp, huniq, hd.assumptionA1, splitThePie_assumptionA2 hs, hd.assumptionA3, hA4,
    splitThePieGame_spe_iff δ _ hδ0 hδ1 _ _ _ hA4 hp⟩

/-! ### Bridge to MWG Chapter 9 (`MWG.DynamicGames.BargainingGame`) -/

/-- The O&R proposals of an MWG bargaining history (the list of rejected offers to the
responder, most recent first): the offer `y` in period `t` is the division giving the responder
of period `t` the share `y` (truncated to `[0, 1]`). Histories in book order. -/
noncomputable def mwgPies : List ℝ → List Pie
  | [] => []
  | y :: h => mwgPies h ++ [pieOf (responderAt h.length) y]

@[simp] theorem length_mwgPies (h : List ℝ) : (mwgPies h).length = h.length := by
  induction h with
  | nil => rfl
  | cons y h ih => simp [mwgPies, ih]

/-- The proposal of an action (`Sum.inl x ↦ x`; responses are mapped to a default). -/
def proposalOf : Pie ⊕ Bool → Pie
  | Sum.inl x => x
  | Sum.inr _ => pieOf 0 0

/-- The response of an action (`Sum.inr b ↦ b`; proposals are mapped to `false`). -/
def responseOf : Pie ⊕ Bool → Bool
  | Sum.inl _ => false
  | Sum.inr b => b

/-- The MWG profile of an O&R split-the-pie profile: at the MWG history `h` the offer is the
responder's share in the O&R proposal after `mwgPies h`, and the response to the offer `y` is
the O&R response to the division giving the responder `y`. -/
noncomputable def toMWG (s : Profile (altOffersForm Pie).Strategy) :
    MWG.DynamicGames.BargainingProfile where
  prop h := (proposalOf ((altOffersForm Pie).act s (rounds (mwgPies h))
    (isNonterminal_rounds_of _ (pieOf 0 0)))).1 (responderAt h.length)
  resp h y := responseOf ((altOffersForm Pie).act s
    (rounds (mwgPies h) ++ [Sum.inl (pieOf (responderAt h.length) y)])
    (isNonterminal_rounds_propose _ _))

open MWG.DynamicGames.BargainingGame in
theorem proposerAt_eq_proposer (t : ℕ) : proposerAt t = proposer t := by
  by_cases h : Even t
  · simp [proposerAt, proposer, h, Nat.even_iff.mp h]
  · simp [proposerAt, proposer, h, Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h)]

open MWG.DynamicGames.BargainingGame in
theorem responderAt_eq_other (t : ℕ) : responderAt t = other (proposer t) := by
  by_cases h : Even t
  · simp [responderAt, proposer, other, h, Nat.even_iff.mp h]
  · simp [responderAt, proposer, other, h, Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h)]

/-- The responder's share determines the division. -/
theorem pieOf_share (x : Pie) (i : Fin 2) : pieOf i (x.1 i) = x := pieOf_self x i

/-- The responder's share of a truncated offer. -/
theorem pieOf_apply_clamp (i : Fin 2) (a : ℝ) : (pieOf i a).1 i = clamp01 a := by
  simp [pieOf]

/-- Extensionality for MWG bargaining profiles. -/
theorem bargainingProfile_ext {σ τ : MWG.DynamicGames.BargainingProfile}
    (hp : ∀ h, σ.prop h = τ.prop h) (hr : ∀ h y, σ.resp h y = τ.resp h y) : σ = τ := by
  cases σ
  cases τ
  congr 1
  · exact funext hp
  · exact funext fun h => funext (hr h)

open Classical in
/-- `toMWG` of the stationary profile of Proposition 122.1 in a game whose period-0 preferences
compare own shares is MWG's threshold profile with the equilibrium offers `c t` (the
responder's share in the period-`t` equilibrium proposal), provided these are positive. -/
theorem toMWG_rubinsteinProfile {G : AlternatingOffersGame Pie} (hd : PieDesirable G)
    (xstar ystar : Pie) {c : ℕ → ℝ}
    (hc : ∀ t, (eqProposal xstar ystar t).1 (responderAt t) = c t) (hc0 : ∀ t, 0 < c t) :
    toMWG (rubinsteinProfile G xstar ystar) = MWG.DynamicGames.BargainingGame.threshold c := by
  have hp : ∀ h : List ℝ, (toMWG (rubinsteinProfile G xstar ystar)).prop h = c h.length := by
    intro h
    simp only [toMWG]
    rw [rubinsteinProfile_act_rounds, length_mwgPies]
    exact hc h.length
  have hr : ∀ (h : List ℝ) (y : ℝ), (toMWG (rubinsteinProfile G xstar ystar)).resp h y =
      decide (c h.length ≤ y) := by
    intro h y
    simp only [toMWG]
    rw [rubinsteinProfile_act_propose, length_mwgPies]
    simp only [responseOf]
    rw [hd, pieOf_apply_clamp, hc]
    have h1 : c h.length ≤ 1 := by
      rw [← hc]
      exact Pie.le_one _ _
    by_cases hy0 : y < 0
    · have : clamp01 y = 0 := by simp [clamp01, hy0.le, min_eq_left (hy0.le.trans zero_le_one)]
      rw [this]
      have := hc0 h.length
      simp only [decide_eq_decide]
      constructor <;> intro <;> linarith
    by_cases hy1 : 1 < y
    · have : clamp01 y = 1 := by simp [clamp01, hy1.le]
      rw [this]
      simp only [decide_eq_decide]
      constructor <;> intro <;> linarith
    · rw [clamp01_of_mem (not_lt.mp hy0) (not_lt.mp hy1)]
  exact bargainingProfile_ext (fun h => hp h) (fun h y => hr h y)

/-- A profile of the bargaining game is determined by its actions at the histories of types I
and II. -/
theorem profile_ext_rounds {X : Type*} [Nonempty X] {s t : Profile (altOffersForm X).Strategy}
    (h1 : ∀ xs hn, (altOffersForm X).act s (rounds xs) hn = (altOffersForm X).act t (rounds xs) hn)
    (h2 : ∀ xs y hn, (altOffersForm X).act s (rounds xs ++ [Sum.inl y]) hn =
      (altOffersForm X).act t (rounds xs ++ [Sum.inl y]) hn) : s = t := by
  have hact : ∀ (h : List (X ⊕ Bool)) (hh : (altOffersForm X).IsNonterminal h),
      (altOffersForm X).act s h hh = (altOffersForm X).act t h hh := by
    intro h hh
    rcases (isNonterminal_iff h).mp hh with ⟨xs, rfl⟩ | ⟨xs, y, rfl⟩
    · exact h1 xs hh
    · exact h2 xs y hh
  funext i
  refine (altOffersForm X).strategy_ext fun k hk hpk => ?_
  subst hpk
  exact hact k hk

/-- At a history of type I the action is a proposal. -/
theorem exists_act_rounds {X : Type*} (s : Profile (altOffersForm X).Strategy) (xs : List X)
    (hn : (altOffersForm X).IsNonterminal (rounds xs)) :
    ∃ z, (altOffersForm X).act s (rounds xs) hn = Sum.inl z := by
  have hm := (altOffersForm X).act_mem s _ hn
  have ha : (altOffersForm X).act s (rounds xs) hn ∈ Set.range Sum.inl := by
    rw [← actionSet_rounds xs]
    exact hm
  obtain ⟨z, hz⟩ := ha
  exact ⟨z, hz.symm⟩

/-- At a history of type II the action is a response. -/
theorem exists_act_propose {X : Type*} (s : Profile (altOffersForm X).Strategy) (xs : List X)
    (y : X) (hn : (altOffersForm X).IsNonterminal (rounds xs ++ [Sum.inl y])) :
    ∃ b, (altOffersForm X).act s (rounds xs ++ [Sum.inl y]) hn = Sum.inr b := by
  have hm := (altOffersForm X).act_mem s _ hn
  have ha : (altOffersForm X).act s _ hn ∈ Set.range Sum.inr := by
    rw [← actionSet_rounds_propose xs y]
    exact hm
  obtain ⟨b, hb⟩ := ha
  exact ⟨b, hb.symm⟩

/-- Every sequence of proposals is `mwgPies h` for a history `h` of feasible offers. -/
theorem exists_mwgPies (xs : List Pie) :
    ∃ h : List ℝ, (∀ y ∈ h, y ∈ Set.Icc (0 : ℝ) 1) ∧ mwgPies h = xs := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨[], fun _ hy => absurd hy List.not_mem_nil, rfl⟩
  | append_singleton xs x ih =>
    obtain ⟨h, hv, he⟩ := ih
    refine ⟨x.1 (responderAt xs.length) :: h, fun y hy => ?_, ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨x.nonneg _, x.le_one _⟩
      · exact hv y hy
    · have hl : h.length = xs.length := by rw [← he, length_mwgPies]
      simp only [mwgPies, he, hl, pieOf_share]

open Classical in
/-- A profile whose MWG translation makes the threshold offers `c t` (the responder's share in
the equilibrium proposal) and uses the threshold responses at every feasible history and
feasible offer is the stationary profile of Proposition 122.1. -/
theorem eq_rubinsteinProfile_of_toMWG {G : AlternatingOffersGame Pie} (hd : PieDesirable G)
    (xstar ystar : Pie) {c : ℕ → ℝ}
    (hc : ∀ t, (eqProposal xstar ystar t).1 (responderAt t) = c t)
    (s : Profile (altOffersForm Pie).Strategy)
    (hprop : ∀ h : List ℝ, (∀ y ∈ h, y ∈ Set.Icc (0 : ℝ) 1) → (toMWG s).prop h = c h.length)
    (hresp : ∀ h : List ℝ, (∀ y ∈ h, y ∈ Set.Icc (0 : ℝ) 1) → ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (toMWG s).resp h y = decide (c h.length ≤ y)) :
    s = rubinsteinProfile G xstar ystar := by
  have : Nonempty Pie := ⟨xstar⟩
  refine profile_ext_rounds (fun xs hn => ?_) (fun xs y hn => ?_)
  · obtain ⟨h, hv, rfl⟩ := exists_mwgPies xs
    rw [rubinsteinProfile_act_rounds]
    obtain ⟨z, hz⟩ := exists_act_rounds s _ hn
    have hp := hprop h hv
    simp only [toMWG] at hp
    rw [hz] at hp
    simp only [proposalOf] at hp
    rw [hz, length_mwgPies, ← pieOf_share z (responderAt h.length), hp, ← hc,
      pieOf_share]
  · obtain ⟨h, hv, rfl⟩ := exists_mwgPies xs
    rw [rubinsteinProfile_act_propose]
    obtain ⟨b, hb⟩ := exists_act_propose s _ _ hn
    have hr := hresp h hv (y.1 (responderAt h.length)) ⟨y.nonneg _, y.le_one _⟩
    simp only [toMWG, pieOf_share] at hr
    rw [hb] at hr
    simp only [responseOf] at hr
    rw [hb, hr, hd, length_mwgPies, hc]

/-- The MWG bargaining game corresponding to Example 125.1: `v = 1`, discount factors `δᵢ`,
infinite horizon. -/
noncomputable def linBargaining (δ : Fin 2 → ℝ) (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1) :
    MWG.DynamicGames.BargainingGame where
  v := 1
  δ := δ
  T := ⊤
  v_pos := one_pos
  δ_pos := hδ0
  δ_lt_one := hδ1

/-- **Example 125.1** and MWG's `xstar`: player 1's proposer share `a*` and player 2's proposer
share `b*` are MWG's `x₁ = v(1 − δ₂)/(1 − δ₁δ₂)`, `x₂ = v(1 − δ₁)/(1 − δ₂δ₁)` with `v = 1`. -/
theorem example_125_1_xstar {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1) :
    (linBargaining δ hδ0 hδ1).xstar 0 = ex125a δ ∧
      (linBargaining δ hδ0 hδ1).xstar 1 = ex125b δ := by
  refine ⟨?_, ?_⟩
  · simp [MWG.DynamicGames.BargainingGame.xstar, linBargaining, ex125a,
      MWG.DynamicGames.BargainingGame.other]
  · simp [MWG.DynamicGames.BargainingGame.xstar, linBargaining, ex125b,
      MWG.DynamicGames.BargainingGame.other, mul_comm]

/-- The equilibrium offers of Example 125.1 are MWG's `rubOffer t = δⱼ xⱼ` (`j` the responder):
the responder's share in the period-`t` equilibrium proposal. -/
theorem example_125_1_rubOffer {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
    (t : ℕ) : (eqProposal (ex125x δ) (ex125y δ) t).1 (responderAt t) =
      (linBargaining δ hδ0 hδ1).rubOffer t := by
  obtain ⟨e1, e2, ha0, ha1, hb0, hb1⟩ := ex125_eqs hδ0 hδ1
  obtain ⟨hx0, hx1⟩ := pieOf_zero_apply (a := ex125a δ) ha0.le ha1.le
  obtain ⟨hy0, hy1⟩ := pieOf_zero_apply (a := 1 - ex125b δ) (by linarith) (by linarith)
  obtain ⟨xa, xb⟩ := example_125_1_xstar hδ0 hδ1
  unfold MWG.DynamicGames.BargainingGame.rubOffer
  rw [← responderAt_eq_other]
  by_cases h : Even t
  · simp only [eqProposal, responderAt, h, ↓reduceIte, ex125x, hx1, xb]
    exact e2
  · simp only [eqProposal, responderAt, h, ↓reduceIte, ex125y, hy0, xa]
    exact e1

/-- The equilibrium offers of Example 125.1 are positive. -/
theorem example_125_1_rubOffer_pos {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
    (t : ℕ) : 0 < (linBargaining δ hδ0 hδ1).rubOffer t :=
  mul_pos ((linBargaining δ hδ0 hδ1).δ_pos _) ((linBargaining δ hδ0 hδ1).xstar_mem _).2

/-- **Bridge** (O&R Example 125.1 ↔ MWG Exercise 9.B.12): the MWG translation of the unique
subgame perfect equilibrium of the O&R game `δᵢᵗ xᵢ` is MWG's Rubinstein profile
`threshold rubOffer`. -/
theorem toMWG_example_125_1 {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1) :
    toMWG (rubinsteinProfile (linPieGame δ hδ0 hδ1) (ex125x δ) (ex125y δ)) =
      MWG.DynamicGames.BargainingGame.threshold (linBargaining δ hδ0 hδ1).rubOffer :=
  toMWG_rubinsteinProfile (pieDesirable_of_isSplitThePiePref
    (linPieGame_isSplitThePiePref hδ0 hδ1)) _ _ (example_125_1_rubOffer hδ0 hδ1)
    (example_125_1_rubOffer_pos hδ0 hδ1)

/-- **Bridge: O&R SPE ⇔ MWG SPNE** (O&R §7.3, Example 125.1; MWG Definition 9.B.2 and
Exercise 9.B.12) for the linear split-the-pie game with discount factors `δᵢ`: an O&R strategy
profile is a subgame perfect equilibrium iff its MWG translation is a subgame perfect Nash
equilibrium of MWG's alternating-offer game (`v = 1`, `T = ∞`). Both sides have a unique
equilibrium (Example 125.1, Exercise 9.B.12), which correspond (`toMWG_example_125_1`); the
translation is injective (`toOR_toMWG`). -/
theorem isSubgamePerfect_iff_isSPNE_toMWG {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i)
    (hδ1 : ∀ i, δ i < 1) (s : Profile (altOffersForm Pie).Strategy) :
    (linPieGame δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect s ↔
      (linBargaining δ hδ0 hδ1).IsSPNE (toMWG s) := by
  have hE := (example_125_1 hδ0 hδ1).2.2.2.2.2.2.2.2 s
  have hT : (linBargaining δ hδ0 hδ1).T = ⊤ := rfl
  constructor
  · intro hs
    rw [hE.mp hs, toMWG_example_125_1]
    exact (linBargaining δ hδ0 hδ1).rubinstein_isSPNE hT
  · intro hσ
    have hU := ((linBargaining δ hδ0 hδ1).exercise_9_B_12 hT).2 _ hσ
    refine hE.mpr (eq_rubinsteinProfile_of_toMWG (pieDesirable_of_isSplitThePiePref
      (linPieGame_isSplitThePiePref hδ0 hδ1)) _ _ (example_125_1_rubOffer hδ0 hδ1) s
      (fun h hv => (hU h hv).1) (fun h hv y hy => (hU h hv).2.1 y hy))

/-! ### From MWG profiles to O&R profiles -/

/-- The MWG history (offers to the responder, most recent first) of a sequence of O&R
proposals: each proposal is recorded as the share of the responder of its period. -/
def offersOf (xs : List Pie) : List ℝ :=
  xs.foldl (fun acc x => x.1 (responderAt acc.length) :: acc) []

theorem offersOf_concat (xs : List Pie) (x : Pie) :
    offersOf (xs ++ [x]) = x.1 (responderAt (offersOf xs).length) :: offersOf xs := by
  simp [offersOf, List.foldl_append]

@[simp] theorem length_offersOf (xs : List Pie) : (offersOf xs).length = xs.length := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih => simp [offersOf_concat, ih]

theorem mwgPies_offersOf (xs : List Pie) : mwgPies (offersOf xs) = xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    simp only [offersOf_concat, mwgPies, ih, length_offersOf, pieOf_share]

/-- The offers recorded from O&R proposals are feasible (in `[0, 1]`). -/
theorem offersOf_mem (xs : List Pie) : ∀ y ∈ offersOf xs, y ∈ Set.Icc (0 : ℝ) 1 := by
  induction xs using List.reverseRecOn with
  | nil => exact fun _ hy => absurd hy List.not_mem_nil
  | append_singleton xs x ih =>
    intro y hy
    rw [offersOf_concat] at hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x.nonneg _, x.le_one _⟩
    · exact ih y hy

/-- On feasible histories `offersOf` inverts `mwgPies`. -/
theorem offersOf_mwgPies (h : List ℝ) (hv : ∀ y ∈ h, y ∈ Set.Icc (0 : ℝ) 1) :
    offersOf (mwgPies h) = h := by
  induction h with
  | nil => rfl
  | cons y h ih =>
    have hy := hv y (List.mem_cons_self ..)
    simp only [mwgPies, offersOf_concat, ih fun z hz => hv z (List.mem_cons_of_mem _ hz),
      pieOf_apply_self _ hy.1 hy.2]

/-- The proposals in an O&R history, in order. -/
def proposalsOf (h : List (Pie ⊕ Bool)) : List Pie := h.filterMap Sum.getLeft?

theorem proposalsOf_rounds (xs : List Pie) : proposalsOf (rounds xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold proposalsOf at ih ⊢
    simp only [rounds_cons, List.filterMap_cons, Sum.getLeft?_inl, Sum.getLeft?_inr, ih]

theorem proposalsOf_rounds_propose (xs : List Pie) (y : Pie) :
    proposalsOf (rounds xs ++ [Sum.inl y]) = xs ++ [y] := by
  rw [proposalsOf, List.filterMap_append, ← proposalsOf, proposalsOf_rounds]
  rfl

/-- The O&R profile of an MWG profile `σ`: after the proposals `xs` (period `t = |xs|`) the
proposer proposes the division giving the responder `σ`'s offer (truncated to `[0, 1]`) at the
MWG history of `xs`; after a further proposal `y` the responder responds as `σ` does to the offer
of his share `yⱼ`. -/
noncomputable def toOR (σ : MWG.DynamicGames.BargainingProfile) :
    Profile (altOffersForm Pie).Strategy :=
  altProfile (fun h => pieOf (responderAt (h.length / 2)) (σ.prop (offersOf (proposalsOf h))))
    (fun h => σ.resp (offersOf (proposalsOf h).dropLast)
      (((proposalsOf h).getLast?).elim 0 fun y => y.1 (responderAt (h.length / 2))))

theorem toOR_act_rounds (σ : MWG.DynamicGames.BargainingProfile) (xs : List Pie) (hn) :
    (altOffersForm Pie).act (toOR σ) (rounds xs) hn =
      Sum.inl (pieOf (responderAt xs.length) (σ.prop (offersOf xs))) := by
  rw [toOR, act_altProfile, altChoice_rounds, proposalsOf_rounds, length_rounds]
  congr 3
  omega

theorem toOR_act_propose (σ : MWG.DynamicGames.BargainingProfile) (xs : List Pie) (y : Pie)
    (hn) : (altOffersForm Pie).act (toOR σ) (rounds xs ++ [Sum.inl y]) hn =
      Sum.inr (σ.resp (offersOf xs) (y.1 (responderAt xs.length))) := by
  rw [toOR, act_altProfile, altChoice_propose, proposalsOf_rounds_propose]
  have h2 : (rounds xs ++ [(Sum.inl y : Pie ⊕ Bool)]).length / 2 = xs.length := by
    simp only [List.length_append, length_rounds, List.length_cons, List.length_nil]
    omega
  have h3 : (2 * xs.length + 1) / 2 = xs.length := by omega
  simp [h3]

/-- **Bridge**: translating an O&R profile to MWG and back recovers it (`toMWG` is injective). -/
theorem toOR_toMWG (s : Profile (altOffersForm Pie).Strategy) : toOR (toMWG s) = s := by
  have : Nonempty Pie := ⟨pieOf 0 0⟩
  refine profile_ext_rounds (fun xs hn => ?_) (fun xs y hn => ?_)
  · rw [toOR_act_rounds]
    obtain ⟨z, hz⟩ := exists_act_rounds s _ hn
    rw [hz]
    simp only [toMWG, mwgPies_offersOf, length_offersOf]
    rw [hz]
    simp only [pieOf_share]
    rfl
  · rw [toOR_act_propose]
    obtain ⟨b, hb⟩ := exists_act_propose s _ _ hn
    rw [hb]
    simp only [toMWG, mwgPies_offersOf, length_offersOf, pieOf_share]
    rw [hb]
    rfl

/-- **Bridge** (O&R Example 125.1 ↔ MWG Exercise 9.B.12): the O&R translation of every MWG
subgame perfect Nash equilibrium of the game `v = 1`, `δᵢ`, `T = ∞` is the unique subgame
perfect equilibrium of the O&R game `δᵢᵗ xᵢ`; in particular `toOR` of MWG's Rubinstein profile
is O&R's stationary profile. -/
theorem toOR_of_isSPNE {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
    {σ : MWG.DynamicGames.BargainingProfile} (hσ : (linBargaining δ hδ0 hδ1).IsSPNE σ) :
    toOR σ = rubinsteinProfile (linPieGame δ hδ0 hδ1) (ex125x δ) (ex125y δ) ∧
      (linPieGame δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect (toOR σ) := by
  have hU := ((linBargaining δ hδ0 hδ1).exercise_9_B_12 rfl).2 _ hσ
  have hd := pieDesirable_of_isSplitThePiePref (linPieGame_isSplitThePiePref hδ0 hδ1)
  have : Nonempty Pie := ⟨pieOf 0 0⟩
  have he : toOR σ = rubinsteinProfile (linPieGame δ hδ0 hδ1) (ex125x δ) (ex125y δ) := by
    refine profile_ext_rounds (fun xs hn => ?_) (fun xs y hn => ?_)
    · rw [toOR_act_rounds, rubinsteinProfile_act_rounds]
      have := (hU (offersOf xs) (offersOf_mem xs)).1
      rw [this]
      change Sum.inl (pieOf _ ((linBargaining δ hδ0 hδ1).rubOffer (offersOf xs).length)) = _
      rw [length_offersOf, ← example_125_1_rubOffer hδ0 hδ1, pieOf_share]
    · rw [toOR_act_propose, rubinsteinProfile_act_propose]
      have := (hU (offersOf xs) (offersOf_mem xs)).2.1 (y.1 (responderAt xs.length))
        ⟨y.nonneg _, y.le_one _⟩
      rw [this]
      change Sum.inr (decide ((linBargaining δ hδ0 hδ1).rubOffer (offersOf xs).length ≤ _)) = _
      rw [length_offersOf, hd, ← example_125_1_rubOffer hδ0 hδ1]
  exact ⟨he, he ▸ ((example_125_1 hδ0 hδ1).2.2.2.2.2.2.2.2 _).mpr rfl⟩

/-! ### Existence of a pair solving (122.2) -/

/-- Under the standing hypotheses of Proposition 122.1 (with two distinct agreements) a pair of
efficient agreements solving (122.2) exists: the utility `a = u₁(x*)` solves
`φ(a) = δ φ(δ a)` by the intermediate value theorem (the existence half of A4). -/
theorem exists_isRubinsteinPair {X : Type*} [TopologicalSpace X] [Nontrivial X]
    {G : AlternatingOffersGame X} {δ : ℝ} {u : Fin 2 → X → ℝ} {b : Fin 2 → X}
    (H : RubinsteinHyp G δ u b) : ∃ x y, IsRubinsteinPair G x y := by
  obtain ⟨P1, -, P3, -, P5, P6, P7, -⟩ := H.frontier_props
  have hB := H.best_pos 0
  have hC := H.best_pos 1
  have hδ0 := H.delta_pos
  have hδ1 := H.delta_lt_one
  have hδmem : ∀ a ∈ Set.Icc 0 (u 0 (b 0)), δ * a ∈ Set.Icc 0 (u 0 (b 0)) := fun a ha =>
    ⟨mul_nonneg hδ0.le ha.1, by nlinarith [ha.1, ha.2]⟩
  have hFc : ContinuousOn (fun a => frontierFn G u a - δ * frontierFn G u (δ * a))
      (Set.Icc 0 (u 0 (b 0))) :=
    P5.sub (continuousOn_const.mul (P5.comp (continuousOn_const.mul continuousOn_id)
      fun a ha => hδmem a ha))
  have hF0 : 0 ≤ frontierFn G u 0 - δ * frontierFn G u (δ * 0) := by
    rw [mul_zero, P7]
    nlinarith
  have hFB : frontierFn G u (u 0 (b 0)) - δ * frontierFn G u (δ * u 0 (b 0)) ≤ 0 := by
    rw [P6]
    have := (P3 (hδmem _ ⟨hB.le, le_rfl⟩)).1
    nlinarith
  obtain ⟨a, ha, hFa⟩ := intermediate_value_Icc' hB.le hFc ⟨hFB, hF0⟩
  simp only at hFa
  obtain ⟨x, hx, hxa, hφx⟩ := P1 a ha
  obtain ⟨y, hy, hya, hφy⟩ := P1 (δ * a) (hδmem a ha)
  refine ⟨x, y, ?_, ?_, hx, hy⟩
  · rw [indifferent_iff_of_represents (H.rep 0)]
    simp only [discVal_some, pow_one, pow_zero, one_mul]
    rw [hxa, hya]
  · rw [indifferent_iff_of_represents (H.rep 1)]
    simp only [discVal_some, pow_one, pow_zero, one_mul]
    rw [← hφx, ← hφy]
    linarith

/-! ### Claim 7.3.c: increasing loss to delay implies A4 -/

/-- "Increasing loss to delay" (O&R, §7.3.1, p. 122) for player `i` of a split-the-pie game:
`xᵢ − fᵢ(x)ᵢ` is (strictly) increasing in `xᵢ`, where `fᵢ(x)` is the agreement with
`(fᵢ(x), 0) ∼ᵢ (x, 1)`. Stated without assuming `fᵢ(x)` exists: for any `z`, `z'` with
`(z, 0) ∼ᵢ (x, 1)` and `(z', 0) ∼ᵢ (y, 1)`, `xᵢ < yᵢ` implies `xᵢ − zᵢ < yᵢ − z'ᵢ`. -/
def IncreasingLossToDelay (G : AlternatingOffersGame Pie) (i : Fin 2) : Prop :=
  ∀ x y z z' : Pie, Indifferent (G.pref i) (some (z, 0)) (some (x, 1)) →
    Indifferent (G.pref i) (some (z', 0)) (some (y, 1)) → x.1 i < y.1 i →
      x.1 i - z.1 i < y.1 i - z'.1 i

/-- Increasing loss to delay makes the pair solving (122.2) unique (the uniqueness half of A4).
Only period-0 desirability, stationarity (C3) and transitivity are used. -/
theorem isRubinsteinPair_unique_of_increasingLoss {G : AlternatingOffersGame Pie}
    (hd : PieDesirable G) (hL : ∀ i, IncreasingLossToDelay G i) {x y x' y' : Pie}
    (h : IsRubinsteinPair G x y) (h' : IsRubinsteinPair G x' y') : x = x' ∧ y = y' := by
  have hb := G.isBargainingPref 0
  have key : ∀ {x y x' y' : Pie}, IsRubinsteinPair G x y → IsRubinsteinPair G x' y' →
      ¬x.1 0 < x'.1 0 := by
    intro x y x' y' h h' hlt
    have hx1 : ¬G.pref 0 (some (x, 1)) (some (x', 1)) := by
      rw [hb.stationary_same, hd 0]
      exact not_le.mpr hlt
    have hy : y.1 0 < y'.1 0 := by
      by_contra hle
      exact hx1 (hb.isPreference.trans _ _ _ h.1.1 (hb.isPreference.trans _ _ _
        ((hd 0 y y').mpr (not_lt.mp hle)) h'.1.2))
    have L0 := hL 0 x x' y y' ⟨h.1.2, h.1.1⟩ ⟨h'.1.2, h'.1.1⟩ hlt
    have hy1 : y'.1 1 < y.1 1 := by
      rw [pie_other_share y', pie_other_share y]
      linarith
    have L1 := hL 1 y' y x' x ⟨h'.2.1.2, h'.2.1.1⟩ ⟨h.2.1.2, h.2.1.1⟩ hy1
    rw [pie_other_share y', pie_other_share y, pie_other_share x', pie_other_share x] at L1
    linarith
  have he : x.1 0 = x'.1 0 :=
    le_antisymm (not_lt.mp (key h' h)) (not_lt.mp (key h h'))
  have hxx : x = x' := pie_ext he
  subst hxx
  refine ⟨rfl, pie_ext (le_antisymm ?_ ?_)⟩
  · exact (hd 0 y' y).mp (hb.isPreference.trans _ _ _ h'.1.2 h.1.1)
  · exact (hd 0 y y').mp (hb.isPreference.trans _ _ _ h.1.2 h'.1.1)

/-- **Claim** (O&R, §7.3.1, p. 122): in a split-the-pie game in which each player's preference
exhibits increasing loss to delay, A4 holds. The existence of the pair uses a continuous
representation `δᵗ uᵢ(x)` with a common `δ` (Fishburn and Rubinstein's theorem, a hypothesis
as in `RubinsteinHyp`) and the intermediate value theorem (`exists_isRubinsteinPair`); the
uniqueness uses only the preferences (`isRubinsteinPair_unique_of_increasingLoss`). -/
theorem claim_7_3_c {G : AlternatingOffersGame Pie} (hs : ∀ i, IsSplitThePiePref i (G.pref i))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {u : Fin 2 → Pie → ℝ}
    (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)) (hcont : ∀ i, Continuous (u i))
    (hL : ∀ i, IncreasingLossToDelay G i) : AssumptionA4 G := by
  have : Nontrivial Pie := nontrivial_pie
  have hd := pieDesirable_of_isSplitThePiePref hs
  obtain ⟨x, y, hp⟩ := exists_isRubinsteinPair (splitThePie_rubinsteinHyp hs hδ0 hδ1 hrep hcont)
  refine ⟨(x, y), hp, fun q hq => ?_⟩
  obtain ⟨h1, h2⟩ := isRubinsteinPair_unique_of_increasingLoss hd hL hq hp
  exact Prod.ext h1 h2

/-- The linear preferences `δᵢᵗ xᵢ` exhibit increasing loss to delay: `fᵢ(x)ᵢ = δᵢxᵢ`, so the loss
`(1 − δᵢ)xᵢ` is increasing. -/
theorem linPieGame_increasingLoss {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
    (i : Fin 2) : IncreasingLossToDelay (linPieGame δ hδ0 hδ1) i := by
  intro x y z z' hz hz' hxy
  have e := (linPieGame_indiff hδ0 hδ1 i x z).mp ⟨hz.2, hz.1⟩
  have e' := (linPieGame_indiff hδ0 hδ1 i y z').mp ⟨hz'.2, hz'.1⟩
  rw [← e, ← e']
  nlinarith [hδ1 i]

/-- A concrete instance of the hypotheses of `claim_7_3_c`: the linear split-the-pie game of
Example 125.1 (with the rescaled common-`δ` representation). -/
theorem claim_7_3_c_instance {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1) :
    (∀ i, IsSplitThePiePref i ((linPieGame δ hδ0 hδ1).pref i)) ∧
    (∃ u : Fin 2 → Pie → ℝ, (∀ i, IsDiscountedRepD (δ 0) (u i) ((linPieGame δ hδ0 hδ1).pref i)) ∧
      ∀ i, Continuous (u i)) ∧
    (∀ i, IncreasingLossToDelay (linPieGame δ hδ0 hδ1) i) ∧
      AssumptionA4 (linPieGame δ hδ0 hδ1) := by
  obtain ⟨u, hrep, hcont⟩ := splitThePieGame_commonRep δ (fun _ => id) hδ0 hδ1
    (fun _ => strictMono_id.strictMonoOn _) (fun _ => continuous_id.continuousOn) (fun _ => rfl)
  exact ⟨linPieGame_isSplitThePiePref hδ0 hδ1, ⟨u, hrep, hcont⟩,
    linPieGame_increasingLoss hδ0 hδ1, claim_7_3_c (linPieGame_isSplitThePiePref hδ0 hδ1)
      (hδ0 0) (hδ1 0) hrep hcont (linPieGame_increasingLoss hδ0 hδ1)⟩

/-! ### Bridge to MWG Chapter 22: a common `δ` and concave utilities -/

theorem rubinsteinData_mono {w : Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 δ) (i : Fin 2) :
    StrictMonoOn (w i) (Set.Icc 0 1) := by
  rcases fin_two_cases i with rfl | rfl
  · exact hD.mono₁
  · exact hD.mono₂

theorem rubinsteinData_zero {w : Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 δ) (i : Fin 2) : w i 0 = 0 := by
  rcases fin_two_cases i with rfl | rfl
  · exact hD.zero₁
  · exact hD.zero₂

/-- Split-the-pie with a common discount factor `δ` and utilities `wᵢ` of the own share that
satisfy MWG's standing assumptions of Exercise 22.E.11 (`RubinsteinData`: strictly increasing,
concave, `wᵢ(0) = 0`) and are continuous: Example 120.1 with common `δ` and concave `wᵢ`. -/
noncomputable def concPieGame (w : Fin 2 → ℝ → ℝ) {δ : ℝ}
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 δ)
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) : AlternatingOffersGame Pie :=
  splitThePieGame (fun _ => δ) w (fun _ => hD.δ_pos) (fun _ => hD.δ_lt_one)
    (rubinsteinData_mono hD) hwc (rubinsteinData_zero hD)

theorem concPieGame_rep {w : Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 δ)
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) (i : Fin 2) :
    IsDiscountedRepD δ (fun x : Pie => w i (x.1 i)) ((concPieGame w hD hwc).pref i) :=
  splitPiePref_isDiscountedRepD δ (w i) i

/-- **Bridge** (O&R (122.2) ↔ MWG Exercise 22.E.11(a)): with `x* = (x, 1 − x)` and
`y* = (z, 1 − z)`, `(x*, y*)` solves (122.2) iff `(x, z)` is MWG's stationary configuration
(`u₂(1 − x) = δ u₂(1 − z)`, `u₁(z) = δ u₁(x)`). -/
theorem isRubinsteinPair_iff_isStationary {w : Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 δ)
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) {x z : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    IsRubinsteinPair (concPieGame w hD hwc) (pieOf 0 x) (pieOf 0 z) ↔
      MWG.WelfareBargaining.IsStationary (w 0) (w 1) 1 δ x z := by
  have hd := pieDesirable_of_isSplitThePiePref
    (splitThePieGame_isSplitThePiePref _ _ _ _ _ _ _ : ∀ i,
      IsSplitThePiePref i ((concPieGame w hD hwc).pref i))
  obtain ⟨hx0, hx1⟩ := pieOf_zero_apply hx.1 hx.2
  obtain ⟨hz0, hz1⟩ := pieOf_zero_apply hz.1 hz.2
  unfold IsRubinsteinPair MWG.WelfareBargaining.IsStationary
  rw [indifferent_iff_of_represents (concPieGame_rep hD hwc 0),
    indifferent_iff_of_represents (concPieGame_rep hD hwc 1)]
  simp only [discVal_some, pow_one, pow_zero, one_mul, hx0, hx1, hz0, hz1]
  constructor
  · rintro ⟨e0, e1, -, -⟩
    exact ⟨hz.1, hz.2, hx.1, hx.2, e1.symm, e0.symm⟩
  · rintro ⟨-, -, -, -, e1, e0⟩
    exact ⟨e0.symm, e1.symm, hd.isEfficient _, hd.isEfficient _⟩

/-- **Bridge** (O&R A4 ↔ MWG Exercise 22.E.11(a)): split-the-pie with a common `δ` and
continuous, strictly increasing, concave `wᵢ` with `wᵢ(0) = 0` satisfies A4: the pair exists
(`exercise_22_E_11a_exists`) and is unique (`exercise_22_E_11a`). This is the case of
Example 120.1 in which A4 follows from MWG's Chapter 22. -/
theorem concPieGame_assumptionA4 {w : Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 δ)
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) :
    AssumptionA4 (concPieGame w hD hwc) := by
  obtain ⟨x, z, hst⟩ := MWG.WelfareBargaining.exercise_22_E_11a_exists hD (hwc 0) (hwc 1)
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hst.2.2.1, hst.2.2.2.1⟩
  have hz : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hst.1, hst.2.1⟩
  refine ⟨(pieOf 0 x, pieOf 0 z), (isRubinsteinPair_iff_isStationary hD hwc hx hz).mpr hst,
    fun q hq => ?_⟩
  obtain ⟨p, r⟩ := q
  have hp : p = pieOf 0 (p.1 0) := (pieOf_share p 0).symm
  have hr : r = pieOf 0 (r.1 0) := (pieOf_share r 0).symm
  have hpm : p.1 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨p.nonneg 0, p.le_one 0⟩
  have hrm : r.1 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨r.nonneg 0, r.le_one 0⟩
  change IsRubinsteinPair _ p r at hq
  rw [hp, hr] at hq
  obtain ⟨e1, e2⟩ := MWG.WelfareBargaining.exercise_22_E_11a hD
    ((isRubinsteinPair_iff_isStationary hD hwc hpm hrm).mp hq) hst
  rw [hp, hr, e1, e2]

/-- The MWG bargaining game with `v = 1`, common discount factor `δ`, infinite horizon. -/
noncomputable def concBargaining {w : Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 δ) :
    MWG.DynamicGames.BargainingGame where
  v := 1
  δ := fun _ => δ
  T := ⊤
  v_pos := one_pos
  δ_pos := fun _ => hD.δ_pos
  δ_lt_one := fun _ => hD.δ_lt_one

/-- The equilibrium offers of the concave game are MWG's stationary offers `1 − s_p` (`s` the
proposer shares `stShares`). -/
theorem concPieGame_offer {w : Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 δ) {x z : ℝ}
    (hst : MWG.WelfareBargaining.IsStationary (w 0) (w 1) 1 δ x z) (t : ℕ) :
    (eqProposal (pieOf 0 x) (pieOf 0 z) t).1 (responderAt t) =
      (concBargaining hD).v - MWG.WelfareBargaining.stShares (concBargaining hD) x z
        (MWG.DynamicGames.BargainingGame.proposer t) := by
  obtain ⟨hx0, hx1⟩ := pieOf_zero_apply (a := x) hst.2.2.1 hst.2.2.2.1
  obtain ⟨hz0, hz1⟩ := pieOf_zero_apply (a := z) hst.1 hst.2.1
  rw [← proposerAt_eq_proposer]
  by_cases h : Even t
  · simp only [eqProposal, responderAt, proposerAt, h, ↓reduceIte, hx1,
      MWG.WelfareBargaining.stShares]
    rfl
  · have e : (concBargaining hD).v = 1 := rfl
    simp [eqProposal, responderAt, proposerAt, h, hz0, MWG.WelfareBargaining.stShares, e]

/-- **Bridge** (O&R Proposition 122.1 ↔ MWG Exercise 22.E.11(c)): the MWG translation of the
stationary profile of the concave game is MWG's stationary profile `statProfile`. -/
theorem toMWG_concPieGame {w : Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 δ)
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) {x z : ℝ}
    (hst : MWG.WelfareBargaining.IsStationary (w 0) (w 1) 1 δ x z) :
    toMWG (rubinsteinProfile (concPieGame w hD hwc) (pieOf 0 x) (pieOf 0 z)) =
      MWG.WelfareBargaining.statProfile (concBargaining hD)
        (MWG.WelfareBargaining.stShares (concBargaining hD) x z) := by
  have hd := pieDesirable_of_isSplitThePiePref
    (splitThePieGame_isSplitThePiePref _ _ _ _ _ _ _ : ∀ i,
      IsSplitThePiePref i ((concPieGame w hD hwc).pref i))
  obtain ⟨hz, hzx, hx⟩ := MWG.WelfareBargaining.stationary_interior hD hst
  refine toMWG_rubinsteinProfile hd _ _ (concPieGame_offer hD hst) fun t => ?_
  rw [← concPieGame_offer hD hst]
  obtain ⟨hx0, hx1⟩ := pieOf_zero_apply (a := x) hst.2.2.1 hst.2.2.2.1
  obtain ⟨hz0, hz1⟩ := pieOf_zero_apply (a := z) hst.1 hst.2.1
  by_cases h : Even t
  · simp only [eqProposal, responderAt, h, ↓reduceIte, hx1]
    linarith
  · simp only [eqProposal, responderAt, h, ↓reduceIte, hz0]
    exact hz

/-- A profile whose MWG translation's offers and responses at feasible histories are the
threshold ones has the threshold `toOR` image: `toOR σ` is the stationary profile. -/
theorem toOR_eq_rubinsteinProfile {G : AlternatingOffersGame Pie} (hd : PieDesirable G)
    (xstar ystar : Pie) {c : ℕ → ℝ}
    (hc : ∀ t, (eqProposal xstar ystar t).1 (responderAt t) = c t)
    {σ : MWG.DynamicGames.BargainingProfile}
    (hprop : ∀ h : List ℝ, (∀ y ∈ h, y ∈ Set.Icc (0 : ℝ) 1) → σ.prop h = c h.length)
    (hresp : ∀ h : List ℝ, (∀ y ∈ h, y ∈ Set.Icc (0 : ℝ) 1) → ∀ y ∈ Set.Icc (0 : ℝ) 1,
      σ.resp h y = decide (c h.length ≤ y)) :
    toOR σ = rubinsteinProfile G xstar ystar := by
  have : Nonempty Pie := ⟨xstar⟩
  refine profile_ext_rounds (fun xs hn => ?_) (fun xs y hn => ?_)
  · rw [toOR_act_rounds, rubinsteinProfile_act_rounds, hprop _ (offersOf_mem xs),
      length_offersOf, ← hc, pieOf_share]
  · rw [toOR_act_propose, rubinsteinProfile_act_propose,
      hresp _ (offersOf_mem xs) _ ⟨y.nonneg _, y.le_one _⟩, length_offersOf, hd, hc]

/-- In every MWG subgame perfect equilibrium of the concave game (utility payoffs, Exercise
22.E.11(c)), at every feasible history the offers and responses are the threshold ones: the
proposer offers `1 − s_p` and the responder accepts exactly the offers `y ≥ 1 − s_p`. MWG's
`uSPNE_unique` gives the offers and the acceptance of the equilibrium offer; the responses to
other offers follow from the one-shot conditions `u_accept_of_gt`, `u_reject_of_lt`. -/
theorem uIsSPNE_threshold {w : Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 δ)
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) {x z : ℝ}
    (hst : MWG.WelfareBargaining.IsStationary (w 0) (w 1) 1 δ x z)
    {σ : MWG.DynamicGames.BargainingProfile}
    (hσ : MWG.WelfareBargaining.UIsSPNE (concBargaining hD) w σ) (h : List ℝ)
    (hv : ∀ y ∈ h, y ∈ Set.Icc (0 : ℝ) 1) :
    σ.prop h = 1 - MWG.WelfareBargaining.stShares (concBargaining hD) x z
        (MWG.DynamicGames.BargainingGame.proposer h.length) ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, σ.resp h y = decide (1 - MWG.WelfareBargaining.stShares
        (concBargaining hD) x z (MWG.DynamicGames.BargainingGame.proposer h.length) ≤ y) := by
  set B := concBargaining hD
  have hT : B.T = ⊤ := rfl
  have hδ : B.δ 0 = B.δ 1 := rfl
  have hU := MWG.WelfareBargaining.uSPNE_unique w hT hδ hD hwc hst
  have hS := MWG.WelfareBargaining.stShares_spec w hδ hD hst
  obtain ⟨hprop, hacc, -, -⟩ := hU σ hσ h hv
  set p := MWG.DynamicGames.BargainingGame.proposer h.length
  set r := MWG.DynamicGames.BargainingGame.other p
  set c := B.v - MWG.WelfareBargaining.stShares B x z p
  have hl := B.live_of_top hT h.length
  have hv1 : B.v = 1 := rfl
  have hcm : c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [((hS.1 p).1).2], by linarith [((hS.1 p).1).1]⟩
  -- the responder's discounted continuation is `u_r(c)`
  have hcont : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      B.δ r * MWG.WelfareBargaining.uValue B w σ (y :: h) r = w r c := by
    intro y hy
    have hv' := B.validHist_cons hv hy
    obtain ⟨-, -, hval, -⟩ := hU σ hσ (y :: h) hv'
    have hpr : MWG.DynamicGames.BargainingGame.proposer (y :: h).length = r := by
      simp only [List.length_cons, MWG.DynamicGames.BargainingGame.proposer_succ]
      rfl
    rw [hpr] at hval
    rw [hval, ← hS.2 r, MWG.DynamicGames.BargainingGame.other_other]
  refine ⟨hprop, fun y hy => ?_⟩
  change σ.resp h y = decide (c ≤ y)
  have hmono := rubinsteinData_mono hD r
  rcases lt_trichotomy y c with hlt | heq | hgt
  · rw [MWG.WelfareBargaining.u_reject_of_lt w hσ hv hl hy (by
      rw [hcont y hy]; exact hmono hy hcm hlt)]
    exact (decide_eq_false (not_le.mpr hlt)).symm
  · subst heq
    rw [← hprop, hacc]
    exact (decide_eq_true le_rfl).symm
  · rw [MWG.WelfareBargaining.u_accept_of_gt w hσ hv hl hy (by
      rw [hcont y hy]; exact hmono hcm hy hgt)]
    exact (decide_eq_true hgt.le).symm

/-- **Bridge: O&R SPE ⇔ MWG SPNE with utility payoffs** (O&R Proposition 122.1 for split-the-pie
with common `δ` and concave `wᵢ`; MWG Exercise 22.E.11(c)): an O&R profile is a subgame perfect
equilibrium iff its MWG translation is a subgame perfect Nash equilibrium of MWG's game with
utility payoffs `δᵗ wᵢ(share)`; every MWG equilibrium translates back (`toOR`) to the unique O&R
equilibrium, the stationary profile of the stationary configuration `(x, z)`. -/
theorem isSubgamePerfect_iff_uIsSPNE_toMWG {w : Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 δ)
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) {x z : ℝ}
    (hst : MWG.WelfareBargaining.IsStationary (w 0) (w 1) 1 δ x z)
    (s : Profile (altOffersForm Pie).Strategy) :
    ((concPieGame w hD hwc).toExtensiveGame.IsSubgamePerfect s ↔
      MWG.WelfareBargaining.UIsSPNE (concBargaining hD) w (toMWG s)) ∧
    ∀ σ, MWG.WelfareBargaining.UIsSPNE (concBargaining hD) w σ →
      toOR σ = rubinsteinProfile (concPieGame w hD hwc) (pieOf 0 x) (pieOf 0 z) := by
  have hs : ∀ i, IsSplitThePiePref i ((concPieGame w hD hwc).pref i) :=
    splitThePieGame_isSplitThePiePref _ _ _ _ _ _ _
  have hd := pieDesirable_of_isSplitThePiePref hs
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hst.2.2.1, hst.2.2.2.1⟩
  have hz : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hst.1, hst.2.1⟩
  have hp := (isRubinsteinPair_iff_isStationary hD hwc hx hz).mpr hst
  have hE := splitThePie_spe_iff hs hD.δ_pos hD.δ_lt_one (concPieGame_rep hD hwc)
    (fun i => continuous_share_util (hwc i) i) (concPieGame_assumptionA4 hD hwc) hp
  have hT : (concBargaining hD).T = ⊤ := rfl
  have hback : ∀ σ, MWG.WelfareBargaining.UIsSPNE (concBargaining hD) w σ →
      toOR σ = rubinsteinProfile (concPieGame w hD hwc) (pieOf 0 x) (pieOf 0 z) :=
    fun σ hσ => toOR_eq_rubinsteinProfile hd _ _ (concPieGame_offer hD hst)
      (fun h hv => (uIsSPNE_threshold hD hwc hst hσ h hv).1)
      (fun h hv => (uIsSPNE_threshold hD hwc hst hσ h hv).2)
  refine ⟨⟨fun hs' => ?_, fun hσ => ?_⟩, hback⟩
  · rw [(hE s).mp hs', toMWG_concPieGame hD hwc hst]
    exact ((MWG.WelfareBargaining.exercise_22_E_11c w hT rfl hD hwc).2 x z hst).1
  · have := hback _ hσ
    rw [toOR_toMWG] at this
    exact (hE s).mpr this

/-- A concrete instance of the concave-utility hypotheses: linear utilities `wᵢ = id` with
`δ = 1/2` satisfy MWG's `RubinsteinData` and continuity, with stationary configuration
`(2/3, 1/3)`. -/
theorem concPieGame_instance :
    MWG.WelfareBargaining.RubinsteinData id id 1 (1 / 2) ∧
      (∀ _ : Fin 2, ContinuousOn (id : ℝ → ℝ) (Set.Icc 0 1)) ∧
      MWG.WelfareBargaining.IsStationary id id 1 (1 / 2) (2 / 3) (1 / 3) := by
  obtain ⟨hD, hst⟩ := MWG.WelfareBargaining.stationary_linear (m := 1) (δ := 1 / 2) one_pos
    (by norm_num) (by norm_num)
  refine ⟨hD, fun _ => continuousOn_id, ?_⟩
  convert hst using 1 <;> norm_num

/-! ### Claim 7.3.d: a concave Pareto frontier and linear preferences give A4 -/

/-- Player `i`'s coordinate `xᵢ` of an agreement `x ∈ S ⊆ ℝ²`. -/
def coordU (S : Set (ℝ × ℝ)) (i : Fin 2) (p : S) : ℝ := if i = 0 then p.1.1 else p.1.2

theorem coordU_zero (S : Set (ℝ × ℝ)) (p : S) : coordU S 0 p = p.1.1 := by simp [coordU]

theorem coordU_one (S : Set (ℝ × ℝ)) (p : S) : coordU S 1 p = p.1.2 := by simp [coordU]

theorem continuous_coordU (S : Set (ℝ × ℝ)) (i : Fin 2) : Continuous (coordU S i) := by
  rcases fin_two_cases i with rfl | rfl
  · rw [show coordU S 0 = fun p => p.1.1 from funext (coordU_zero S)]
    exact continuous_fst.comp continuous_subtype_val
  · rw [show coordU S 1 = fun p => p.1.2 from funext (coordU_one S)]
    exact continuous_snd.comp continuous_subtype_val

/-- The bargaining game on `S ⊆ ℝ²` in which player `i`'s preference is represented by
`δᵢᵗ xᵢ` (with `D` valued `0`); the coordinates must be nonnegative on `S` (C2). -/
noncomputable def coordGame (S : Set (ℝ × ℝ)) (δ : Fin 2 → ℝ) (hδ0 : ∀ i, 0 < δ i)
    (hδ1 : ∀ i, δ i < 1) (hnn : ∀ i (p : S), 0 ≤ coordU S i p) : AlternatingOffersGame S where
  pref i := UtilityPref (discVal (δ i) (coordU S i))
  isBargainingPref i := claim_7_2_f (hδ0 i) (hδ1 i) (continuous_coordU S i) (hnn i)
    (fun _ _ => Iff.rfl)

theorem coordGame_rep (S : Set (ℝ × ℝ)) (δ : Fin 2 → ℝ) (hδ0 : ∀ i, 0 < δ i)
    (hδ1 : ∀ i, δ i < 1) (hnn : ∀ i (p : S), 0 ≤ coordU S i p) (i : Fin 2) :
    IsDiscountedRepD (δ i) (coordU S i) ((coordGame S δ hδ0 hδ1 hnn).pref i) :=
  fun _ _ => Iff.rfl

/-- Slopes do not depend on the order of the two points. -/
theorem slope_symm (u v x y : ℝ) : (u - v) / (x - y) = (v - u) / (y - x) := by
  rw [← neg_sub v u, ← neg_sub y x, neg_div_neg_eq]

/-- For `g` strictly decreasing and concave on `[0, c]` with `g(c) = 0` and `δ₁, δ₂ ∈ (0, 1)`,
the equation `g(a) = δ₂ g(δ₁ a)` has at most one solution in `[0, c]`. (Chord slopes of a
concave function decrease: the slope over `[δ₁a, a]`, `(δ₂ − 1) g(δ₁a)/((1 − δ₁)a)`, is
decreasing in `a` only if `g(δ₁a)/a` is increasing, which `g` decreasing forbids.) -/
theorem concave_root_unique {g : ℝ → ℝ} {c d0 d1 : ℝ} (hc : 0 < c) (hd0 : 0 < d0)
    (hd0' : d0 < 1) (hd1' : d1 < 1) (hanti : StrictAntiOn g (Set.Icc 0 c))
    (hconc : ConcaveOn ℝ (Set.Icc 0 c) g) (hgc : g c = 0) {a a' : ℝ} (ha : a ∈ Set.Icc 0 c)
    (ha' : a' ∈ Set.Icc 0 c) (hr : g a = d1 * g (d0 * a)) (hr' : g a' = d1 * g (d0 * a')) :
    a = a' := by
  have hcm : c ∈ Set.Icc 0 c := ⟨hc.le, le_rfl⟩
  have hpos : ∀ b ∈ Set.Icc 0 c, b < c → 0 < g b := fun b hb hbc => by
    have := hanti hb hcm hbc
    rwa [hgc] at this
  have hmem : ∀ b ∈ Set.Icc 0 c, d0 * b ∈ Set.Icc 0 c := fun b hb =>
    ⟨mul_nonneg hd0.le hb.1, by nlinarith [hb.1, hb.2]⟩
  have key : ∀ {a a' : ℝ}, a ∈ Set.Icc 0 c → a' ∈ Set.Icc 0 c → g a = d1 * g (d0 * a) →
      g a' = d1 * g (d0 * a') → ¬a < a' := by
    intro a a' ha ha' hr hr' hlt
    have ha0 : 0 < a := by
      rcases ha.1.lt_or_eq with h | h
      · exact h
      · subst h
        have := hpos 0 ⟨le_rfl, hc.le⟩ hc
        rw [mul_zero] at hr
        nlinarith
    obtain ⟨p, hpd⟩ : ∃ p, p = d0 * a := ⟨_, rfl⟩
    obtain ⟨p', hpd'⟩ : ∃ p', p' = d0 * a' := ⟨_, rfl⟩
    rw [← hpd] at hr
    rw [← hpd'] at hr'
    have hp : p ∈ Set.Icc 0 c := hpd ▸ hmem a ha
    have hp' : p' ∈ Set.Icc 0 c := hpd' ▸ hmem a' ha'
    have hpa : p < a := by nlinarith
    have hpa' : p' < a' := by nlinarith
    have hpp : p < p' := by nlinarith
    have hgp' : 0 < g p' := hpos p' hp' (by linarith [ha'.2])
    have hgpp : g p' < g p := hanti hp hp' hpp
    have hf := hconc.neg
    have s1 := hf.secant_mono hp ha ha' hpa.ne' (by linarith) hlt.le
    have s2 := hf.secant_mono ha' hp hp' (by linarith) hpa'.ne hpp.le
    simp only [Pi.neg_apply] at s1 s2
    rw [slope_symm (-g p) (-g a') p a', slope_symm (-g p') (-g a') p' a'] at s2
    have s := s1.trans s2
    rw [div_le_div_iff₀ (by linarith) (by linarith), hr, hr'] at s
    have e1 : a' - p' = (1 - d0) * a' := by rw [hpd']; ring
    have e2 : a - p = (1 - d0) * a := by rw [hpd]; ring
    rw [e1, e2] at s
    have s' : ((1 - d1) * (1 - d0)) * (g p * a') ≤ ((1 - d1) * (1 - d0)) * (g p' * a) := by
      linarith
    have K := le_of_mul_le_mul_left s' (mul_pos (sub_pos.2 hd1') (sub_pos.2 hd0'))
    linarith [mul_lt_mul_of_pos_right hgpp (ha0.trans hlt), mul_lt_mul_of_pos_left hlt hgp']
  rcases lt_trichotomy a a' with h | h | h
  · exact absurd h (key ha ha' hr hr')
  · exact h
  · exact absurd h (key ha' ha hr' hr)

/-- **Claim** (O&R, §7.3.1, p. 122): if the Pareto frontier of `X ⊆ ℝ²` is the graph
`{x : x₂ = g(x₁)}` of a decreasing concave function and player `i`'s preference is represented
by `δᵢᵗ xᵢ`, then A4 holds. Hypotheses made precise: the frontier is the graph of `g` over
`[0, c]`, `g` strictly decreasing, concave and continuous there, with `g(c) = 0` (the graph
reaches the axis; without this A4 can fail, `claim_7_3_d_printed_false`). The pair is
`x* = (a, g(a))`, `y* = (δ₁a, g(δ₁a))` with `a` the unique root of `g(a) = δ₂ g(δ₁a)`. -/
theorem claim_7_3_d {S : Set (ℝ × ℝ)} {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i)
    (hδ1 : ∀ i, δ i < 1) (hnn : ∀ i (p : S), 0 ≤ coordU S i p) {g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hanti : StrictAntiOn g (Set.Icc 0 c)) (hconc : ConcaveOn ℝ (Set.Icc 0 c) g)
    (hgc : ContinuousOn g (Set.Icc 0 c)) (hgz : g c = 0)
    (hfront : ∀ x : S, IsEfficient (coordGame S δ hδ0 hδ1 hnn) x ↔
      x.1.1 ∈ Set.Icc 0 c ∧ x.1.2 = g x.1.1)
    (hgraph : ∀ a ∈ Set.Icc 0 c, (a, g a) ∈ S) : AssumptionA4 (coordGame S δ hδ0 hδ1 hnn) := by
  set G := coordGame S δ hδ0 hδ1 hnn
  have hrep : ∀ i, IsDiscountedRepD (δ i) (coordU S i) (G.pref i) := coordGame_rep S δ hδ0 hδ1 hnn
  have hind : ∀ i (x y : S), Indifferent (G.pref i) (some (x, 1)) (some (y, 0)) ↔
      δ i * coordU S i x = coordU S i y := fun i x y => by
    rw [indifferent_iff_of_represents (hrep i)]
    simp
  have hcm : c ∈ Set.Icc 0 c := ⟨hc.le, le_rfl⟩
  have hmem : ∀ b ∈ Set.Icc 0 c, δ 0 * b ∈ Set.Icc 0 c := fun b hb =>
    ⟨mul_nonneg (hδ0 0).le hb.1, by nlinarith [hb.1, hb.2, hδ1 0]⟩
  -- the pair conditions in coordinates
  have hpair : ∀ x y : S, IsRubinsteinPair G x y ↔
      (x.1.1 ∈ Set.Icc 0 c ∧ x.1.2 = g x.1.1) ∧ (y.1.1 ∈ Set.Icc 0 c ∧ y.1.2 = g y.1.1) ∧
        δ 0 * x.1.1 = y.1.1 ∧ δ 1 * y.1.2 = x.1.2 := by
    intro x y
    unfold IsRubinsteinPair
    rw [hind 0, hind 1, hfront, hfront, coordU_zero, coordU_zero, coordU_one, coordU_one]
    tauto
  -- existence by the intermediate value theorem
  have hF : ContinuousOn (fun a => g a - δ 1 * g (δ 0 * a)) (Set.Icc 0 c) :=
    hgc.sub (continuousOn_const.mul (hgc.comp (continuousOn_const.mul continuousOn_id)
      fun a ha => hmem a ha))
  have hg0 : 0 < g 0 := by
    have := hanti ⟨le_rfl, hc.le⟩ hcm hc
    rwa [hgz] at this
  have hgδ : 0 < g (δ 0 * c) := by
    have := hanti (hmem c hcm) hcm (by nlinarith [hδ1 0])
    rwa [hgz] at this
  have hFc0 : g c - δ 1 * g (δ 0 * c) ≤ 0 := by rw [hgz]; nlinarith [hδ0 1]
  have hF00 : 0 ≤ g 0 - δ 1 * g (δ 0 * 0) := by rw [mul_zero]; nlinarith [hδ1 1]
  obtain ⟨a, ha, hFa⟩ := intermediate_value_Icc' hc.le hF ⟨hFc0, hF00⟩
  simp only at hFa
  have hp : IsRubinsteinPair G ⟨(a, g a), hgraph a ha⟩
      ⟨(δ 0 * a, g (δ 0 * a)), hgraph _ (hmem a ha)⟩ :=
    (hpair _ _).mpr ⟨⟨ha, rfl⟩, ⟨hmem a ha, rfl⟩, rfl,
      show δ 1 * g (δ 0 * a) = g a by linarith⟩
  refine ⟨(_, _), hp, fun q hq => ?_⟩
  obtain ⟨⟨hq1, hq1g⟩, ⟨-, hq2g⟩, e0, e1⟩ := (hpair q.1 q.2).mp hq
  have hroot : g q.1.1.1 = δ 1 * g (δ 0 * q.1.1.1) := by
    rw [← hq1g, ← e1, hq2g, ← e0]
  have hqa : q.1.1.1 = a := concave_root_unique hc (hδ0 0) (hδ1 0) (hδ1 1) hanti hconc hgz
    hq1 ha hroot (by linarith)
  refine Prod.ext (Subtype.ext (Prod.ext hqa ?_)) (Subtype.ext (Prod.ext ?_ ?_))
  · rw [hq1g, hqa]
  · rw [← e0, hqa]
  · rw [hq2g, ← e0, hqa]

/-- The graph of `g(a) = 1 − a²` over `[0, 1]`. -/
def parabolaSet : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 = 1 - p.1 ^ 2}

theorem parabolaSet_nonneg (i : Fin 2) (p : parabolaSet) : 0 ≤ coordU parabolaSet i p := by
  obtain ⟨⟨a, b⟩, ⟨ha0, ha1⟩, hb⟩ := p
  rcases fin_two_cases i with rfl | rfl
  · simpa [coordU] using ha0
  · simp only [coordU, one_ne_zero, ↓reduceIte] at hb ⊢
    rw [hb]
    nlinarith

/-- The game on the parabola with `δ₁ = 1/2`, `δ₂ = 1/3`. -/
noncomputable def parabolaGame : AlternatingOffersGame parabolaSet :=
  coordGame parabolaSet ![1 / 2, 1 / 3] (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) parabolaSet_nonneg

/-- A concrete instance of the hypotheses of `claim_7_3_d`: the frontier `x₂ = 1 − x₁²` (strictly
decreasing and strictly concave on `[0, 1]`, reaching `0` at `1`) with `δ₁ = 1/2`, `δ₂ = 1/3`. -/
theorem claim_7_3_d_instance :
    StrictAntiOn (fun a : ℝ => 1 - a ^ 2) (Set.Icc 0 1) ∧
    ConcaveOn ℝ (Set.Icc 0 1) (fun a : ℝ => 1 - a ^ 2) ∧
    ContinuousOn (fun a : ℝ => 1 - a ^ 2) (Set.Icc 0 1) ∧
    (∀ x : parabolaSet, IsEfficient parabolaGame x ↔
      x.1.1 ∈ Set.Icc 0 1 ∧ x.1.2 = 1 - x.1.1 ^ 2) ∧
    (∀ a ∈ Set.Icc (0 : ℝ) 1, (a, 1 - a ^ 2) ∈ parabolaSet) ∧
    AssumptionA4 parabolaGame := by
  have hanti : StrictAntiOn (fun a : ℝ => 1 - a ^ 2) (Set.Icc 0 1) := fun a ha b _ hab => by
    simp only
    nlinarith [ha.1]
  have hconc : ConcaveOn ℝ (Set.Icc 0 1) (fun a : ℝ => 1 - a ^ 2) := by
    refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg ha hb, sq_nonneg (x - y)]
  have hcont : ContinuousOn (fun a : ℝ => 1 - a ^ 2) (Set.Icc 0 1) := by fun_prop
  have hrep : ∀ i, IsDiscountedRepD (![1 / 2, 1 / 3] i) (coordU parabolaSet i)
      (parabolaGame.pref i) := coordGame_rep _ _ _ _ _
  have hfront : ∀ x : parabolaSet, IsEfficient parabolaGame x ↔
      x.1.1 ∈ Set.Icc 0 1 ∧ x.1.2 = 1 - x.1.1 ^ 2 := by
    intro x
    refine ⟨fun _ => x.2, fun _ => ?_⟩
    rintro ⟨y, hy⟩
    have h0 := hy 0
    have h1 := hy 1
    unfold Strict at h0 h1
    rw [hrep, hrep] at h0 h1
    simp only [discVal_some, pow_zero, one_mul, coordU_zero, coordU_one, not_le] at h0 h1
    have hx : x.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧ x.1.2 = 1 - x.1.1 ^ 2 := x.2
    have hy' : y.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧ y.1.2 = 1 - y.1.1 ^ 2 := y.2
    rw [hx.2, hy'.2] at h1
    nlinarith [hx.1.1, h0.2]
  exact ⟨hanti, hconc, hcont, hfront, fun a ha => ⟨ha, rfl⟩,
    claim_7_3_d _ _ _ one_pos hanti hconc hcont (by norm_num) hfront fun a ha => ⟨ha, rfl⟩⟩

/-- The graph of `g(a) = 2 − a` over `[0, 1]`. -/
def lineSet : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 = 2 - p.1}

theorem lineSet_nonneg (i : Fin 2) (p : lineSet) : 0 ≤ coordU lineSet i p := by
  obtain ⟨⟨a, b⟩, ⟨ha0, ha1⟩, hb⟩ := p
  rcases fin_two_cases i with rfl | rfl
  · simpa [coordU] using ha0
  · simp only [coordU, one_ne_zero, ↓reduceIte] at hb ⊢
    rw [hb]
    linarith

/-- The game on the line `x₂ = 2 − x₁` with `δ₁ = δ₂ = 1/2`. -/
noncomputable def lineGame : AlternatingOffersGame lineSet :=
  coordGame lineSet (fun _ => 1 / 2) (fun _ => by norm_num) (fun _ => by norm_num) lineSet_nonneg

/-- **Claim 7.3.d as printed is false** (O&R, p. 122): a Pareto frontier that is the graph of a
decreasing concave function and preferences `δᵢᵗ xᵢ` do not by themselves give A4. For `X` the
graph of `g(a) = 2 − a` over `[0, 1]` (every agreement efficient) and `δ₁ = δ₂ = 1/2` no pair of
agreements solves (122.2): it would need `2 − a = (1/2)(2 − a/2)`, i.e. `a = 4/3 ∉ [0, 1]`. The
missing condition is that the frontier reaches the axis (`g(c) = 0`, as A2 requires). -/
theorem claim_7_3_d_printed_false :
    StrictAntiOn (fun a : ℝ => 2 - a) (Set.Icc 0 1) ∧
    ConcaveOn ℝ (Set.Icc 0 1) (fun a : ℝ => 2 - a) ∧
    (∀ x : lineSet, IsEfficient lineGame x ↔ x.1.1 ∈ Set.Icc 0 1 ∧ x.1.2 = 2 - x.1.1) ∧
    ¬AssumptionA4 lineGame := by
  have hrep : ∀ i, IsDiscountedRepD (1 / 2) (coordU lineSet i) (lineGame.pref i) :=
    coordGame_rep _ _ _ _ _
  refine ⟨fun a _ b _ hab => by simp only; linarith,
    ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => by simp only [smul_eq_mul]; nlinarith⟩,
    fun x => ⟨fun _ => x.2, fun _ => ?_⟩, ?_⟩
  · rintro ⟨y, hy⟩
    have h0 := (hy 0)
    have h1 := (hy 1)
    unfold Strict at h0 h1
    rw [hrep, hrep] at h0 h1
    simp only [discVal_some, pow_zero, one_mul, coordU_zero, coordU_one, not_le] at h0 h1
    have hx : x.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧ x.1.2 = 2 - x.1.1 := x.2
    have hy' : y.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧ y.1.2 = 2 - y.1.1 := y.2
    rw [hx.2, hy'.2] at h1
    linarith [h0.2, h1.2]
  · rintro ⟨⟨x, y⟩, hp, -⟩
    have e0 := indiff_one_zero hrep hp.1
    have e1 := indiff_one_zero hrep hp.2.1
    rw [coordU_zero, coordU_zero] at e0
    rw [coordU_one, coordU_one] at e1
    have hx : x.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧ x.1.2 = 2 - x.1.1 := x.2
    have hy : y.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧ y.1.2 = 2 - y.1.1 := y.2
    rw [hx.2, hy.2] at e1
    linarith [hx.1.2]

/-! ### One-step cell lemmas for arbitrary profiles -/

/-- If at a history of type I the proposer proposes `z` and `z` is accepted, the cell is
`(z, t)`. -/
theorem cell_rounds_of_acts {X : Type*} (s : Profile (altOffersForm X).Strategy) (xs : List X)
    (z : X) (hprop : (altOffersForm X).act s (rounds xs) (isNonterminal_rounds_of xs z) =
      Sum.inl z)
    (hacc : (altOffersForm X).act s (rounds xs ++ [Sum.inl z])
      (isNonterminal_rounds_propose xs z) = Sum.inr true) :
    cellFrom s (rounds xs) (rounds_mem xs) = some (z, xs.length) := by
  obtain ⟨x, hx, hc⟩ := cellFrom_rounds_eq s xs (isNonterminal_rounds_of xs z)
  rw [hprop, Sum.inl.injEq] at hx
  subst hx
  rw [hc]
  rcases cellFrom_propose_cases s xs z with ⟨_, h⟩ | ⟨hrej, _⟩
  · exact h
  · rw [hacc] at hrej
    exact absurd hrej (by simp)

/-- If after the proposal `y` the responder accepts iff `P`, and rejection leads to agreement on
`z'` in the next period, the cell after `y` is `(y, t)` or `(z', t + 1)` accordingly. -/
theorem cell_propose_of_acts {X : Type*} (s : Profile (altOffersForm X).Strategy) (xs : List X)
    (y : X) (P : Prop) [Decidable P] (z' : X)
    (hresp : (altOffersForm X).act s (rounds xs ++ [Sum.inl y])
      (isNonterminal_rounds_propose xs y) = Sum.inr (decide P))
    (hnext : cellFrom s (rounds (xs ++ [y])) (rounds_mem _) = some (z', xs.length + 1)) :
    cellFrom s (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y) =
      if P then some (y, xs.length) else some (z', xs.length + 1) := by
  rcases cellFrom_propose_cases s xs y with ⟨hacc, h⟩ | ⟨hrej, h⟩
  · rw [hresp, Sum.inr.injEq, decide_eq_true_iff] at hacc
    rw [h]
    simp only [hacc, ↓reduceIte]
  · rw [hresp, Sum.inr.injEq, decide_eq_false_iff_not] at hrej
    rw [h, hnext]
    simp only [hrej, ↓reduceIte]

/-! ### Linear delay costs (p. 125): the preferences -/

/-- The preference of player `i` with the per-period delay cost `c` (O&R, p. 125): agreement
`(x, t)` is valued `xᵢ − c t`. The book does not rank the disagreement event `D`; reading: since
"there is no upper bound on the total of these costs", `D` is worse than every agreement. -/
def costPref (c : ℝ) (i : Fin 2) : Option (Pie × ℕ) → Option (Pie × ℕ) → Prop
  | _, none => True
  | none, some _ => False
  | some (x, t), some (y, s) => y.1 i - c * s ≤ x.1 i - c * t

theorem costPref_none_right (c : ℝ) (i : Fin 2) (a : Option (Pie × ℕ)) :
    costPref c i a none := by
  cases a <;> simp [costPref]

theorem costPref_none_some (c : ℝ) (i : Fin 2) (q : Pie × ℕ) : ¬costPref c i none (some q) := by
  simp [costPref]

theorem costPref_some (c : ℝ) (i : Fin 2) (x y : Pie) (t s : ℕ) :
    costPref c i (some (x, t)) (some (y, s)) ↔ y.1 i - c * s ≤ x.1 i - c * t := Iff.rfl

/-- The delay-cost preferences satisfy C1-C4 (with `D` worst), so the delay-cost game is a
bargaining game of alternating offers. -/
theorem isBargainingPref_costPref {c : ℝ} (hc : 0 < c) (i : Fin 2) :
    IsBargainingPref (costPref c i) where
  isPreference := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (_ | ⟨x, t⟩) (_ | ⟨y, s⟩) <;> simp only [costPref, true_or, or_true]
      exact le_total _ _
    · rintro (_ | ⟨x, t⟩) <;> simp [costPref]
    · intro a b d h1 h2
      rcases a with _ | ⟨x, t⟩ <;> rcases b with _ | ⟨y, s⟩ <;> rcases d with _ | ⟨z, r⟩ <;>
        simp only [costPref] at h1 h2 ⊢
      linarith
  agree_pref_disagree _ _ := costPref_none_right c i _
  time_valuable x t := by
    rw [costPref_some]
    push_cast
    linarith
  time_valuable_strict x t _ := by
    refine ⟨?_, ?_⟩ <;> rw [costPref_some] <;> push_cast <;> linarith
  stationary_succ x y t := by
    rw [costPref_some, costPref_some]
    push_cast
    constructor <;> intro <;> linarith
  stationary_same x y t := by
    rw [costPref_some, costPref_some]
    push_cast
    constructor <;> intro <;> linarith
  continuous xn yn x y t s hx hy h := by
    rw [costPref_some]
    have hcont : Continuous fun p : Pie => p.1 i := (continuous_apply i).comp continuous_subtype_val
    exact le_of_tendsto_of_tendsto' (((hcont.tendsto y).comp hy).sub_const _)
      (((hcont.tendsto x).comp hx).sub_const _) fun n => (costPref_some c i _ _ _ _).mp (h n)

/-- The split-the-pie game with per-period delay costs `cᵢ > 0` (O&R, p. 125). -/
def costGame (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) : AlternatingOffersGame Pie where
  pref i := costPref (c i) i
  isBargainingPref i := isBargainingPref_costPref (hc i) i

theorem costGame_pref (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) (i : Fin 2) (x y : Pie) (t s : ℕ) :
    (costGame c hc).pref i (some (x, t)) (some (y, s)) ↔ y.1 i - c i * s ≤ x.1 i - c i * t :=
  Iff.rfl

theorem costGame_pieDesirable (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) :
    PieDesirable (costGame c hc) := fun i x y => by
  rw [costGame_pref]
  push_cast
  constructor <;> intro <;> linarith

theorem costGame_indiff (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) (i : Fin 2) (x y : Pie) :
    Indifferent ((costGame c hc).pref i) (some (x, 1)) (some (y, 0)) ↔
      y.1 i = x.1 i - c i := by
  unfold Indifferent
  rw [costGame_pref, costGame_pref]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    linarith
  · intro h
    constructor <;> linarith

/-- The pairs solving (122.2) in the delay-cost game: `y*₁ = x*₁ − c₁` and `x*₂ = y*₂ − c₂`. -/
theorem costGame_isRubinsteinPair_iff (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) (x y : Pie) :
    IsRubinsteinPair (costGame c hc) x y ↔ y.1 0 = x.1 0 - c 0 ∧ x.1 1 = y.1 1 - c 1 := by
  unfold IsRubinsteinPair
  rw [costGame_indiff, costGame_indiff]
  have he := (costGame_pieDesirable c hc).isEfficient
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, he x, he y⟩⟩

/-- **Claim** (O&R, §7.3.1, p. 125): split-the-pie with per-period costs `cᵢ > 0` (payoff
`xᵢ − cᵢt`, `D` worst) is not covered by Proposition 122.1: `(x, 0) ≻ᵢ (x, 1)` for every
agreement, so A2 fails; if `c₁ ≠ c₂` no pair of agreements satisfies the two conditions of A4;
if `c₁ = c₂ = c` the pairs are exactly `y*₁ = x*₁ − c` with `x*₁ ≥ c`, so for `c < 1` there are
many (and A4 fails). -/
theorem claim_7_3_t (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) :
    (∀ i x, Strict ((costGame c hc).pref i) (some (x, 0)) (some (x, 1))) ∧
    ¬AssumptionA2 (costGame c hc) ∧
    (c 0 ≠ c 1 → ∀ x y, ¬IsRubinsteinPair (costGame c hc) x y) ∧
    (c 0 = c 1 → ∀ x y, IsRubinsteinPair (costGame c hc) x y ↔
      c 0 ≤ x.1 0 ∧ y.1 0 = x.1 0 - c 0) ∧
    (c 0 = c 1 → c 0 < 1 → ¬AssumptionA4 (costGame c hc)) := by
  have hrp := costGame_isRubinsteinPair_iff c hc
  have hiff : c 0 = c 1 → ∀ x y, IsRubinsteinPair (costGame c hc) x y ↔
      c 0 ≤ x.1 0 ∧ y.1 0 = x.1 0 - c 0 := fun he x y => by
    rw [hrp, pie_other_share x, pie_other_share y]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith [y.nonneg 0], h1⟩
    · rintro ⟨-, h2⟩
      exact ⟨h2, by rw [← he]; linarith⟩
  refine ⟨fun i x => ⟨?_, ?_⟩, ?_, fun hne x y h => ?_, hiff, fun he h1 hA4 => ?_⟩
  · rw [costGame_pref]; push_cast; linarith [hc i]
  · rw [costGame_pref]; push_cast; linarith [hc i]
  · intro hA2
    obtain ⟨b, -, hb⟩ := hA2 0
    have := ((hb 1 (by decide)).1).1
    rw [costGame_pref] at this
    push_cast at this
    linarith [hc 1]
  · obtain ⟨h1, h2⟩ := (hrp x y).mp h
    rw [pie_other_share x, pie_other_share y] at h2
    exact hne (by linarith)
  · have hA : IsRubinsteinPair (costGame c hc) (pieOf 0 1) (pieOf 0 (1 - c 0)) := by
      rw [hiff he, (pieOf_zero_apply zero_le_one le_rfl).1,
        (pieOf_zero_apply (by linarith) (by linarith [hc 0])).1]
      exact ⟨h1.le, rfl⟩
    have hB : IsRubinsteinPair (costGame c hc) (pieOf 0 (c 0)) (pieOf 0 0) := by
      rw [hiff he, (pieOf_zero_apply (hc 0).le h1.le).1, (pieOf_zero_apply le_rfl zero_le_one).1]
      exact ⟨le_rfl, by ring⟩
    have e := hA4.unique (y₁ := (pieOf 0 1, pieOf 0 (1 - c 0))) (y₂ := (pieOf 0 (c 0), pieOf 0 0))
      hA hB
    simp only [Prod.mk.injEq] at e
    have := congrArg (fun x : Pie => x.1 0) e.1
    simp only [(pieOf_zero_apply zero_le_one le_rfl).1,
      (pieOf_zero_apply (hc 0).le h1.le).1] at this
    linarith

/-- **Claim 7.3.t as printed is false** (O&R, p. 125, "if `c₁ = c₂` then there are many such
pairs of agreements"): with `c₁ = c₂ = 2` there is no pair at all (a pair needs `x*₁ ≥ c`). -/
theorem claim_7_3_t_printed_false :
    ∀ x y, ¬IsRubinsteinPair (costGame (fun _ => 2) fun _ => two_pos) x y := by
  intro x y h
  have := ((claim_7_3_t _ fun _ => two_pos).2.2.2.1 rfl x y).mp h
  linarith [x.le_one 0, this.1]

/-! ### Exercise 125.2(a): `c₁ < c₂` -/

theorem even_facts {X : Type*} (x y : X) {n : ℕ} (h : Even n) :
    proposerAt n = 0 ∧ responderAt n = 1 ∧ eqProposal x y n = x ∧ eqProposal x y (n + 1) = y := by
  have h1 : ¬Even (n + 1) := by simpa [Nat.even_add_one] using h
  simp [proposerAt, responderAt, eqProposal, h, h1]

theorem odd_facts {X : Type*} (x y : X) {n : ℕ} (h : ¬Even n) :
    proposerAt n = 1 ∧ responderAt n = 0 ∧ eqProposal x y n = y ∧ eqProposal x y (n + 1) = x := by
  have h1 : Even (n + 1) := by simpa [Nat.even_add_one] using h
  simp [proposerAt, responderAt, eqProposal, h, h1]

theorem pieOf_zero_one : (pieOf 0 1).1 0 = 1 ∧ (pieOf 0 1).1 1 = 0 := by
  obtain ⟨h0, h1⟩ := pieOf_zero_apply (a := 1) zero_le_one le_rfl
  exact ⟨h0, by rw [h1]; ring⟩

/-- Player 2's equilibrium proposal in Exercise 125.2(a) is `pieOf 0 (1 − c₁)`, the division
giving player 1 the truncated share `max(0, 1 − c₁)`: `(1 − c₁, c₁)` if `c₁ ≤ 1`, and `(0, 1)`
if `c₁ > 1` (when `(1 − c₁, c₁)` is not a division of the pie). -/
theorem costYstar_apply {c0 : ℝ} (hc0 : 0 < c0) :
    (pieOf 0 (1 - c0)).1 0 = max 0 (1 - c0) ∧ (pieOf 0 (1 - c0)).1 1 = 1 - max 0 (1 - c0) := by
  have e : clamp01 (1 - c0) = max 0 (1 - c0) := by
    unfold clamp01
    rw [min_eq_left (by linarith)]
  exact ⟨(pieOf_apply_clamp 0 _).trans e, by rw [pie_other_share, (pieOf_apply_clamp 0 _).trans e]⟩

/-- Exercise 125.2(a), existence: for `c₁ < c₂` the stationary profile with `x* = (1, 0)` and
`y* = pieOf 0 (1 − c₁)` (`= (1 − c₁, c₁)` if `c₁ ≤ 1`, `(0, 1)` if `c₁ > 1`; player 1 always
proposes `(1, 0)` and accepts `y` iff `y₁ ≥ y*₁`; player 2 always proposes `y*` and accepts
every proposal) is a subgame perfect equilibrium. -/
theorem costA_isSubgamePerfect (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) (h01 : c 0 < c 1) :
    (costGame c hc).toExtensiveGame.IsSubgamePerfect
      (rubinsteinProfile (costGame c hc) (pieOf 0 1) (pieOf 0 (1 - c 0))) := by
  classical
  have hc0 := hc 0
  have hc1 := hc 1
  obtain ⟨hx0, hx1⟩ := pieOf_zero_one
  obtain ⟨hy0, hy1⟩ := costYstar_apply hc0
  have hm0 := le_max_left 0 (1 - c 0)
  have hm1 := le_max_right 0 (1 - c 0)
  have hm2 : max 0 (1 - c 0) ≤ 1 := max_le zero_le_one (by linarith)
  have hm3 : max 0 (1 - c 0) = 0 ∨ max 0 (1 - c 0) = 1 - c 0 := max_choice _ _
  have : Nonempty Pie := ⟨pieOf 0 1⟩
  refine (exercise_123_1 (costGame c hc) _).mpr ?_
  intro h hh a ha
  rcases (isNonterminal_iff h).mp hh with ⟨xs, rfl⟩ | ⟨xs, y, rfl⟩
  · obtain ⟨y, rfl⟩ : ∃ y, a = Sum.inl y := by
      have : a ∈ (altOffersForm Pie).actionSet (rounds xs) := ha
      rw [actionSet_rounds] at this
      obtain ⟨y, hy⟩ := this
      exact ⟨y, hy.symm⟩
    change (costGame c hc).pref (altPlayer (rounds xs))
      (cellFrom (rubinsteinProfile (costGame c hc) _ _) (rounds xs) (rounds_mem xs))
      (cellFrom (rubinsteinProfile (costGame c hc) _ _) (rounds xs ++ [Sum.inl y]) ha)
    rw [altPlayer_rounds, rubinsteinProfile_cell_rounds, rubinsteinProfile_cell_propose]
    by_cases he : Even xs.length
    · obtain ⟨hp, hr, e0, e1⟩ := even_facts (pieOf 0 1) (pieOf 0 (1 - c 0)) he
      rw [hp, hr, e0, e1]
      split_ifs
      · rw [costGame_pref]
        linarith [y.le_one 0]
      · rw [costGame_pref]
        push_cast
        linarith
    · obtain ⟨hp, hr, e0, e1⟩ := odd_facts (pieOf 0 1) (pieOf 0 (1 - c 0)) he
      rw [hp, hr, e0, e1]
      split_ifs with hacc
      · rw [costGame_pref] at hacc ⊢
        simp only [Nat.cast_zero, mul_zero, sub_zero] at hacc
        linarith [pie_other_share y]
      · rw [costGame_pref]
        push_cast
        linarith
  · obtain ⟨b, rfl⟩ : ∃ b, a = Sum.inr b := by
      have : a ∈ (altOffersForm Pie).actionSet (rounds xs ++ [Sum.inl y]) := ha
      rw [actionSet_rounds_propose] at this
      obtain ⟨b, hb⟩ := this
      exact ⟨b, hb.symm⟩
    change (costGame c hc).pref (altPlayer (rounds xs ++ [Sum.inl y]))
      (cellFrom (rubinsteinProfile (costGame c hc) _ _) (rounds xs ++ [Sum.inl y])
        (rounds_propose_mem xs y))
      (cellFrom (rubinsteinProfile (costGame c hc) _ _) (rounds xs ++ [Sum.inl y] ++ [Sum.inr b])
        ha)
    rw [altPlayer_rounds_propose, rubinsteinProfile_cell_propose,
      cellFrom_congr _ (by simp) ha (rounds_respond_mem xs y b)]
    have hr := ((costGame c hc).isBargainingPref (responderAt xs.length)).isPreference
    by_cases he : Even xs.length
    · obtain ⟨-, hrr, e0, e1⟩ := even_facts (pieOf 0 1) (pieOf 0 (1 - c 0)) he
      rw [hrr, e0]
      rw [hrr] at hr
      cases b
      · rw [cellFrom_reject, rubinsteinProfile_cell_rounds]
        simp only [List.length_append, List.length_cons, List.length_nil]
        rw [e1]
        split_ifs
        · rw [costGame_pref]
          push_cast
          linarith [y.nonneg 1]
        · exact hr.refl _
      · rw [cellFrom_accept]
        split_ifs with hacc
        · exact hr.refl _
        · exfalso
          refine hacc ?_
          rw [costGame_pref, hx1]
          simp only [Nat.cast_zero, mul_zero, sub_zero]
          exact y.nonneg 1
    · obtain ⟨-, hrr, e0, e1⟩ := odd_facts (pieOf 0 1) (pieOf 0 (1 - c 0)) he
      rw [hrr, e0]
      rw [hrr] at hr
      cases b
      · rw [cellFrom_reject, rubinsteinProfile_cell_rounds]
        simp only [List.length_append, List.length_cons, List.length_nil]
        rw [e1]
        split_ifs with hacc
        · rw [costGame_pref] at hacc ⊢
          simp only [Nat.cast_zero, mul_zero, sub_zero] at hacc
          push_cast
          linarith
        · exact hr.refl _
      · rw [cellFrom_accept]
        split_ifs with hacc
        · exact hr.refl _
        · rw [costGame_pref] at hacc ⊢
          simp only [Nat.cast_zero, mul_zero, sub_zero, not_le] at hacc
          rw [hy0] at hacc
          rw [e1, hx0]
          push_cast
          rcases hm3 with h | h
          · rw [h] at hacc
            linarith [y.nonneg 0]
          · rw [h] at hacc
            linarith

/-- In every SPE of the delay-cost game every history of type I leads to an agreement (`D` is
worst: the proposer can always offer the responder the whole pie, which he must accept). -/
theorem costSpe_some {c : Fin 2 → ℝ} {hc : ∀ i, 0 < c i}
    {s : Profile (altOffersForm Pie).Strategy}
    (hs : (costGame c hc).toExtensiveGame.IsSubgamePerfect s) (xs : List Pie) :
    ∃ x t, cellFrom s (rounds xs) (rounds_mem xs) = some (x, t) := by
  have hp := spe_propose_pref hs xs (pieOf (responderAt xs.length) 1)
  have hr := spe_respond_pref hs xs (pieOf (responderAt xs.length) 1) true
  rw [cellFrom_accept] at hr
  cases hcell : cellFrom s (rounds xs) (rounds_mem xs) with
  | some q => exact ⟨q.1, q.2, rfl⟩
  | none =>
    exfalso
    rw [hcell] at hp
    cases hw : cellFrom s (rounds xs ++ [Sum.inl (pieOf (responderAt xs.length) 1)])
        (rounds_propose_mem xs _) with
    | none =>
      rw [hw] at hr
      exact costPref_none_some (c (responderAt xs.length)) (responderAt xs.length)
        (pieOf (responderAt xs.length) 1, xs.length) hr
    | some q =>
      rw [hw] at hp
      exact costPref_none_some (c (proposerAt xs.length)) (proposerAt xs.length) q hp

/-- Exercise 125.2(a), lower bound: if player 2's payoff as proposer is at most `K` in every
subgame, then player 1's payoff as proposer is at least `1 − q` for every `q ∈ [0, 1]` with
`q > K − c₂` (she can offer player 2 the share `q`, which he must accept). -/
theorem costSpe_lower {c : Fin 2 → ℝ} {hc : ∀ i, 0 < c i}
    {s : Profile (altOffersForm Pie).Strategy}
    (hs : (costGame c hc).toExtensiveGame.IsSubgamePerfect s) {K : ℝ}
    (hK : ∀ ys : List Pie, ¬Even ys.length → ∀ x t,
      cellFrom s (rounds ys) (rounds_mem ys) = some (x, t) →
        x.1 1 - c 1 * ((t : ℝ) - ys.length) ≤ K)
    (xs : List Pie) (he : Even xs.length) (x : Pie) (t : ℕ)
    (hx : cellFrom s (rounds xs) (rounds_mem xs) = some (x, t)) (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hqK : K - c 1 < q) : 1 - q ≤ x.1 0 - c 0 * ((t : ℝ) - xs.length) := by
  obtain ⟨hp0, hr1, -, -⟩ := even_facts (pieOf 0 0) (pieOf 0 0) he
  have hw1 : (pieOf 1 q).1 1 = q := pieOf_apply_self 1 hq0 hq1
  have hw0 : (pieOf 1 q).1 0 = 1 - q := by linarith [pie_other_share (pieOf 1 q)]
  have hprop := spe_propose_pref hs xs (pieOf 1 q)
  rw [hp0, hx] at hprop
  rcases cellFrom_propose_cases s xs (pieOf 1 q) with ⟨-, hacc⟩ | ⟨-, hrej⟩
  · rw [hacc, costGame_pref] at hprop
    linarith
  · exfalso
    obtain ⟨x', t', hx'⟩ := costSpe_some hs (xs ++ [pieOf 1 q])
    have hodd : ¬Even (xs ++ [pieOf 1 q]).length := by simp [Nat.even_add_one, he]
    have hb := hK _ hodd x' t' hx'
    have hresp := spe_respond_pref hs xs (pieOf 1 q) true
    rw [hr1, cellFrom_accept, hrej, hx', costGame_pref] at hresp
    simp only [List.length_append, List.length_cons, List.length_nil] at hb
    push_cast at hb
    linarith

/-- Exercise 125.2(a), upper bound: if player 1's payoff as proposer is at least `m` in every
subgame, player 2's payoff as proposer is at most `1 − m + c₁`. -/
theorem costSpe_upper {c : Fin 2 → ℝ} {hc : ∀ i, 0 < c i}
    {s : Profile (altOffersForm Pie).Strategy}
    (hs : (costGame c hc).toExtensiveGame.IsSubgamePerfect s) {m : ℝ}
    (hm : ∀ xs : List Pie, Even xs.length → ∀ x t,
      cellFrom s (rounds xs) (rounds_mem xs) = some (x, t) →
        m ≤ x.1 0 - c 0 * ((t : ℝ) - xs.length))
    (ys : List Pie) (ho : ¬Even ys.length) (x : Pie) (t : ℕ)
    (hx : cellFrom s (rounds ys) (rounds_mem ys) = some (x, t)) :
    x.1 1 - c 1 * ((t : ℝ) - ys.length) ≤ 1 - m + c 0 := by
  obtain ⟨-, hr0, -, -⟩ := odd_facts (pieOf 0 0) (pieOf 0 0) ho
  have hc0 := hc 0
  have hc1 := hc 1
  obtain ⟨y, -, hcy⟩ := cellFrom_rounds_eq s ys (isNonterminal_rounds_of ys x)
  have hev : Even (ys ++ [y]).length := by simp [Nat.even_add_one, ho]
  rcases cellFrom_propose_cases s ys y with ⟨-, hacc⟩ | ⟨-, hrej⟩
  · rw [hcy, hacc] at hx
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨x', t', hx'⟩ := costSpe_some hs (ys ++ [y])
    have hb := hm _ hev x' t' hx'
    have hresp := spe_respond_pref hs ys y false
    rw [hr0, hacc, cellFrom_reject, hx', costGame_pref] at hresp
    simp only [List.length_append, List.length_cons, List.length_nil] at hb
    push_cast at hb
    rw [pie_other_share, sub_self, mul_zero, sub_zero]
    linarith
  · rw [hcy, hrej] at hx
    have hb := hm _ hev x t hx
    have hle := le_of_cellFrom_rounds s _ hx
    simp only [List.length_append, List.length_cons, List.length_nil] at hb hle
    have hle' : (ys.length : ℝ) + 1 ≤ t := by exact_mod_cast hle
    push_cast at hb
    rw [pie_other_share]
    nlinarith [mul_nonneg hc1.le (by linarith : (0 : ℝ) ≤ t - ys.length),
      mul_nonneg hc0.le (by linarith : (0 : ℝ) ≤ t - (ys.length + 1))]

/-- Exercise 125.2(a), the key step: in every SPE, at every history at which player 1 proposes,
the outcome is immediate agreement on `(1, 0)`. Proof: `m`, the infimum of player 1's proposer
payoffs, satisfies `m ≥ min(1, m + (c₂ − c₁)/2)` (`costSpe_upper`, `costSpe_lower`), so `m ≥ 1`. -/
theorem costSpe_even {c : Fin 2 → ℝ} {hc : ∀ i, 0 < c i} (h01 : c 0 < c 1)
    {s : Profile (altOffersForm Pie).Strategy}
    (hs : (costGame c hc).toExtensiveGame.IsSubgamePerfect s) (xs : List Pie)
    (he : Even xs.length) :
    cellFrom s (rounds xs) (rounds_mem xs) = some (pieOf 0 1, xs.length) := by
  have hc0 := hc 0
  have hc1 := hc 1
  set S : Set ℝ := {v | ∃ xs : List Pie, Even xs.length ∧ ∃ x t,
    cellFrom s (rounds xs) (rounds_mem xs) = some (x, t) ∧
      v = x.1 0 - c 0 * ((t : ℝ) - xs.length)}
  have hK1 : ∀ ys : List Pie, ¬Even ys.length → ∀ x t,
      cellFrom s (rounds ys) (rounds_mem ys) = some (x, t) →
        x.1 1 - c 1 * ((t : ℝ) - ys.length) ≤ 1 := by
    intro ys _ x t hx
    have hle : (ys.length : ℝ) ≤ t := by exact_mod_cast le_of_cellFrom_rounds s ys hx
    nlinarith [x.le_one 1, mul_nonneg hc1.le (sub_nonneg.2 hle)]
  have hlow0 : ∀ v ∈ S, 0 ≤ v := by
    rintro v ⟨xs, he, x, t, hx, rfl⟩
    have := costSpe_lower hs hK1 xs he x t hx 1 zero_le_one le_rfl (by linarith)
    linarith
  have hne : S.Nonempty := by
    obtain ⟨x, t, hx⟩ := costSpe_some hs []
    exact ⟨_, [], by simp, x, t, hx, rfl⟩
  have hbdd : BddBelow S := ⟨0, fun v hv => hlow0 v hv⟩
  have hm : ∀ xs : List Pie, Even xs.length → ∀ x t,
      cellFrom s (rounds xs) (rounds_mem xs) = some (x, t) →
        sInf S ≤ x.1 0 - c 0 * ((t : ℝ) - xs.length) :=
    fun xs he x t hx => csInf_le hbdd ⟨xs, he, x, t, hx, rfl⟩
  have hm0 : 0 ≤ sInf S := le_csInf hne hlow0
  have hK := costSpe_upper hs hm
  have hm1 : 1 ≤ sInf S := by
    by_contra hlt
    have hlt' := not_le.mp hlt
    have hd : 0 < c 1 - c 0 := by linarith
    have hq0 : 0 ≤ max 0 (1 - sInf S - (c 1 - c 0) / 2) := le_max_left _ _
    have hq1 : max 0 (1 - sInf S - (c 1 - c 0) / 2) ≤ 1 := max_le zero_le_one (by linarith)
    have hqK : 1 - sInf S + c 0 - c 1 < max 0 (1 - sInf S - (c 1 - c 0) / 2) :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hlow : ∀ v ∈ S, 1 - max 0 (1 - sInf S - (c 1 - c 0) / 2) ≤ v := by
      rintro v ⟨xs, he, x, t, hx, rfl⟩
      exact costSpe_lower hs hK xs he x t hx _ hq0 hq1 hqK
    have := le_csInf hne hlow
    rcases le_total 0 (1 - sInf S - (c 1 - c 0) / 2) with h | h
    · rw [max_eq_right h] at this
      linarith
    · rw [max_eq_left h] at this
      linarith
  obtain ⟨x, t, hx⟩ := costSpe_some hs xs
  have h1 := le_trans hm1 (hm xs he x t hx)
  have hle : (xs.length : ℝ) ≤ t := by exact_mod_cast le_of_cellFrom_rounds s xs hx
  have hx1 := x.le_one 0
  have hprod : c 0 * ((t : ℝ) - xs.length) ≤ 0 := by linarith
  have ht : (t : ℝ) ≤ xs.length := by nlinarith
  have hx0 : x.1 0 = 1 := by nlinarith [mul_nonneg hc0.le (sub_nonneg.2 hle)]
  have ht' : t = xs.length := le_antisymm (by exact_mod_cast ht) (by exact_mod_cast hle)
  rw [hx, ht', pie_ext (hx0.trans pieOf_zero_one.1.symm)]

/-- Exercise 125.2(a): in every SPE, at every history at which player 1 proposes, she proposes
`(1, 0)` and player 2 accepts it. -/
theorem costSpe_act_even {c : Fin 2 → ℝ} {hc : ∀ i, 0 < c i} (h01 : c 0 < c 1)
    {s : Profile (altOffersForm Pie).Strategy}
    (hs : (costGame c hc).toExtensiveGame.IsSubgamePerfect s) (xs : List Pie)
    (he : Even xs.length) (hn : (altOffersForm Pie).IsNonterminal (rounds xs)) :
    (altOffersForm Pie).act s (rounds xs) hn = Sum.inl (pieOf 0 1) ∧
      (altOffersForm Pie).act s (rounds xs ++ [Sum.inl (pieOf 0 1)])
        (isNonterminal_rounds_propose _ _) = Sum.inr true := by
  obtain ⟨y, hy, hcy⟩ := cellFrom_rounds_eq s xs hn
  have hE := costSpe_even h01 hs xs he
  rcases cellFrom_propose_cases s xs y with ⟨hacc, hcell⟩ | ⟨-, hrej⟩
  · rw [hcy, hcell] at hE
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at hE
    subst hE
    exact ⟨hy, hacc⟩
  · rw [hcy, hrej] at hE
    have := le_of_cellFrom_rounds s _ hE
    simp at this

/-- Exercise 125.2(a): at a history at which player 2 proposes, player 1 accepts every `y` with
`y₁ > 1 − c₁` and rejects every `y` with `y₁ < 1 − c₁` (rejecting leads to `(1, 0)` next
period). -/
theorem costSpe_resp_odd {c : Fin 2 → ℝ} {hc : ∀ i, 0 < c i} (h01 : c 0 < c 1)
    {s : Profile (altOffersForm Pie).Strategy}
    (hs : (costGame c hc).toExtensiveGame.IsSubgamePerfect s) (xs : List Pie)
    (ho : ¬Even xs.length) (y : Pie) :
    (1 - c 0 < y.1 0 → (altOffersForm Pie).act s (rounds xs ++ [Sum.inl y])
      (isNonterminal_rounds_propose _ _) = Sum.inr true) ∧
    (y.1 0 < 1 - c 0 → (altOffersForm Pie).act s (rounds xs ++ [Sum.inl y])
      (isNonterminal_rounds_propose _ _) = Sum.inr false) := by
  obtain ⟨-, hr0, -, -⟩ := odd_facts (pieOf 0 0) (pieOf 0 0) ho
  have hev : Even (xs ++ [y]).length := by simp [Nat.even_add_one, ho]
  have hnext := costSpe_even h01 hs (xs ++ [y]) hev
  obtain ⟨hx0, -⟩ := pieOf_zero_one
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · rcases cellFrom_propose_cases s xs y with ⟨hacc, -⟩ | ⟨-, hrej⟩
    · exact hacc
    · exfalso
      have hresp := spe_respond_pref hs xs y true
      rw [hr0, cellFrom_accept, hrej, hnext, costGame_pref] at hresp
      simp only [List.length_append, List.length_cons, List.length_nil] at hresp
      push_cast at hresp
      linarith
  · rcases cellFrom_propose_cases s xs y with ⟨-, hacc⟩ | ⟨hrej, -⟩
    · exfalso
      have hresp := spe_respond_pref hs xs y false
      rw [hr0, hacc, cellFrom_reject, hnext, costGame_pref] at hresp
      simp only [List.length_append, List.length_cons, List.length_nil] at hresp
      push_cast at hresp
      linarith
    · exact hrej

/-- Exercise 125.2(a): at every history at which player 2 proposes, he proposes
`y* = pieOf 0 (1 − c₁)` (`(1 − c₁, c₁)` if `c₁ ≤ 1`, `(0, 1)` if `c₁ > 1`), which player 1
accepts. -/
theorem costSpe_act_odd {c : Fin 2 → ℝ} {hc : ∀ i, 0 < c i} (h01 : c 0 < c 1)
    {s : Profile (altOffersForm Pie).Strategy}
    (hs : (costGame c hc).toExtensiveGame.IsSubgamePerfect s) (xs : List Pie)
    (ho : ¬Even xs.length) (hn : (altOffersForm Pie).IsNonterminal (rounds xs)) :
    (altOffersForm Pie).act s (rounds xs) hn = Sum.inl (pieOf 0 (1 - c 0)) ∧
      (altOffersForm Pie).act s (rounds xs ++ [Sum.inl (pieOf 0 (1 - c 0))])
        (isNonterminal_rounds_propose _ _) = Sum.inr true := by
  obtain ⟨hp1, -, -, -⟩ := odd_facts (pieOf 0 0) (pieOf 0 0) ho
  have hc0 := hc 0
  have hc1 := hc 1
  obtain ⟨hx0, hx1⟩ := pieOf_zero_one
  obtain ⟨hy0, -⟩ := costYstar_apply hc0
  have hm0 := le_max_left 0 (1 - c 0)
  have hm1 := le_max_right 0 (1 - c 0)
  have hm2 : max 0 (1 - c 0) < 1 := max_lt zero_lt_one (by linarith)
  have hresp := costSpe_resp_odd h01 hs xs ho
  -- every `q ∈ (max(0, 1 − c₁), 1]` offered to player 1 is accepted
  have hlow : ∀ q, max 0 (1 - c 0) < q → q ≤ 1 →
      (costGame c hc).pref 1 (cellFrom s (rounds xs) (rounds_mem xs))
        (some (pieOf 0 q, xs.length)) := by
    intro q hq hq1
    have hq0 : 0 ≤ q := by linarith
    have hp := spe_propose_pref hs xs (pieOf 0 q)
    rw [hp1] at hp
    have hacc := (hresp (pieOf 0 q)).1 (by rw [(pieOf_zero_apply hq0 hq1).1]; linarith)
    rcases cellFrom_propose_cases s xs (pieOf 0 q) with ⟨-, hcell⟩ | ⟨hrej, -⟩
    · rwa [hcell] at hp
    · rw [hacc] at hrej
      exact absurd hrej (by simp)
  obtain ⟨y, hy, hcy⟩ := cellFrom_rounds_eq s xs hn
  rcases cellFrom_propose_cases s xs y with ⟨hacc, hcell⟩ | ⟨-, hrej⟩
  · have hy0' : y.1 0 ≤ max 0 (1 - c 0) := by
      by_contra h
      have h' := not_le.mp h
      have hb := hlow ((y.1 0 + max 0 (1 - c 0)) / 2) (by linarith) (by linarith [y.le_one 0])
      rw [hcy, hcell, costGame_pref,
        (pieOf_zero_apply (by linarith) (by linarith [y.le_one 0])).2, pie_other_share y] at hb
      linarith
    have hyv : 1 - c 0 ≤ y.1 0 := by
      by_contra h
      rw [(hresp y).2 (not_le.mp h)] at hacc
      exact absurd hacc (by simp)
    have hyA : y = pieOf 0 (1 - c 0) := by
      refine pie_ext (le_antisymm (hy0'.trans_eq hy0.symm) ?_)
      rw [hy0]
      exact max_le (y.nonneg 0) hyv
    subst hyA
    exact ⟨hy, hacc⟩
  · exfalso
    have hev : Even (xs ++ [y]).length := by simp [Nat.even_add_one, ho]
    have hb := hlow 1 hm2 le_rfl
    rw [hcy, hrej, costSpe_even h01 hs (xs ++ [y]) hev, costGame_pref, hx1] at hb
    simp only [List.length_append, List.length_cons, List.length_nil] at hb
    push_cast at hb
    linarith

open Classical in
/-- **Exercise 125.2(a)** (O&R, p. 125). In split-the-pie with per-period costs `c₁ < c₂`
(payoff `xᵢ − cᵢt`, `D` worst), the subgame perfect equilibrium is unique, and it has the
structure of Proposition 122.1 with `x* = (1, 0)` and `y* = pieOf 0 (1 − c₁)`: it is the
stationary profile `rubinsteinProfile` of this pair (which solves the first equation of (122.2),
`(x*, 1) ∼₁ (y*, 0)`, but not the second). If `c₁ ≤ 1`, `y* = (1 − c₁, c₁)` as printed
(`exercise_125_2_a_le_one`); if `c₁ > 1` the printed `(1 − c₁, c₁)` is not a division of the
pie and `y* = (0, 1)` (`exercise_125_2_a_gt_one`, `exercise_125_2_a_printed_false`).
Explicitly, player 1 always proposes `(1, 0)` and accepts `y` iff `y₁ ≥ y*₁`; player 2 always
proposes `y*` and accepts every proposal (`exercise_125_2_a_structure`). -/
theorem exercise_125_2_a (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) (h01 : c 0 < c 1)
    (s : Profile (altOffersForm Pie).Strategy) :
    (costGame c hc).toExtensiveGame.IsSubgamePerfect s ↔
      s = rubinsteinProfile (costGame c hc) (pieOf 0 1) (pieOf 0 (1 - c 0)) := by
  refine ⟨fun hs => ?_, fun h => h ▸ costA_isSubgamePerfect c hc h01⟩
  have : Nonempty Pie := ⟨pieOf 0 1⟩
  have hc0 := hc 0
  obtain ⟨hy0, hy1⟩ := costYstar_apply hc0
  have hm0 := le_max_left 0 (1 - c 0)
  have hm1 := le_max_right 0 (1 - c 0)
  have hm2 : max 0 (1 - c 0) ≤ 1 := max_le zero_le_one (by linarith)
  have hm3 : max 0 (1 - c 0) = 0 ∨ max 0 (1 - c 0) = 1 - c 0 := max_choice _ _
  obtain ⟨hx0, hx1⟩ := pieOf_zero_one
  refine profile_ext_rounds (fun xs hn => ?_) (fun xs y hn => ?_)
  · rw [rubinsteinProfile_act_rounds]
    by_cases he : Even xs.length
    · rw [(costSpe_act_even h01 hs xs he hn).1, (even_facts _ _ he).2.2.1]
    · rw [(costSpe_act_odd h01 hs xs he hn).1, (odd_facts _ _ he).2.2.1]
  · rw [rubinsteinProfile_act_propose]
    by_cases he : Even xs.length
    · obtain ⟨-, hr, e0, -⟩ := even_facts (pieOf 0 1) (pieOf 0 (1 - c 0)) he
      have hd : decide ((costGame c hc).pref (responderAt xs.length) (some (y, 0))
          (some (eqProposal (pieOf 0 1) (pieOf 0 (1 - c 0)) xs.length, 0))) = true := by
        rw [decide_eq_true_iff, hr, e0, costGame_pref, hx1]
        simp only [Nat.cast_zero, mul_zero, sub_zero]
        exact y.nonneg 1
      rw [hd]
      -- player 2 accepts every proposal
      have hev' : ¬Even (xs ++ [y]).length := by simp [Nat.even_add_one, he]
      rcases cellFrom_propose_cases s xs y with ⟨hacc, -⟩ | ⟨-, hrej⟩
      · exact hacc
      · exfalso
        have hnext := cell_rounds_of_acts s (xs ++ [y]) (pieOf 0 (1 - c 0))
          (costSpe_act_odd h01 hs _ hev' _).1 (costSpe_act_odd h01 hs _ hev'
            (isNonterminal_rounds_of _ (pieOf 0 0))).2
        have hresp := spe_respond_pref hs xs y true
        rw [hr, cellFrom_accept, hrej, hnext, costGame_pref, hy1] at hresp
        simp only [List.length_append, List.length_cons, List.length_nil] at hresp
        push_cast at hresp
        linarith [y.nonneg 1, hc 1]
    · obtain ⟨-, hr, e0, -⟩ := odd_facts (pieOf 0 1) (pieOf 0 (1 - c 0)) he
      have hresp := costSpe_resp_odd h01 hs xs he y
      rcases lt_trichotomy (y.1 0) (max 0 (1 - c 0)) with hlt | heq | hgt
      · have hlt' : y.1 0 < 1 - c 0 := by
          rcases hm3 with h | h
          · rw [h] at hlt
            exact absurd (y.nonneg 0) (not_le.mpr hlt)
          · rwa [h] at hlt
        have hd : decide ((costGame c hc).pref (responderAt xs.length) (some (y, 0))
            (some (eqProposal (pieOf 0 1) (pieOf 0 (1 - c 0)) xs.length, 0))) = false := by
          rw [decide_eq_false_iff_not, hr, e0, costGame_pref, hy0]
          simp only [Nat.cast_zero, mul_zero, sub_zero, not_le]
          exact hlt
        rw [hd, hresp.2 hlt']
      · have hyA : y = pieOf 0 (1 - c 0) := pie_ext (heq.trans hy0.symm)
        subst hyA
        have hd : decide ((costGame c hc).pref (responderAt xs.length)
            (some (pieOf 0 (1 - c 0), 0))
            (some (eqProposal (pieOf 0 1) (pieOf 0 (1 - c 0)) xs.length, 0))) = true := by
          rw [decide_eq_true_iff, e0]
          exact ((costGame c hc).isBargainingPref _).isPreference.refl _
        rw [hd, (costSpe_act_odd h01 hs xs he (isNonterminal_rounds_of _ (pieOf 0 0))).2]
      · have hd : decide ((costGame c hc).pref (responderAt xs.length) (some (y, 0))
            (some (eqProposal (pieOf 0 1) (pieOf 0 (1 - c 0)) xs.length, 0))) = true := by
          rw [decide_eq_true_iff, hr, e0, costGame_pref, hy0]
          simp only [Nat.cast_zero, mul_zero, sub_zero]
          exact hgt.le
        rw [hd, hresp.1 (lt_of_le_of_lt hm1 hgt)]

/-- **Exercise 125.2(a)** (O&R, p. 125), the printed case `c₁ ≤ 1`: the unique SPE is
`rubinsteinProfile` of `x* = (1, 0)` and `y* = (1 − c₁, c₁)`. -/
theorem exercise_125_2_a_le_one (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) (h01 : c 0 < c 1)
    (h0 : c 0 ≤ 1) (s : Profile (altOffersForm Pie).Strategy) :
    ((pieOf 0 (1 - c 0)).1 0 = 1 - c 0 ∧ (pieOf 0 (1 - c 0)).1 1 = c 0) ∧
    ((costGame c hc).toExtensiveGame.IsSubgamePerfect s ↔
      s = rubinsteinProfile (costGame c hc) (pieOf 0 1) (pieOf 0 (1 - c 0))) := by
  have hc0 := hc 0
  refine ⟨?_, exercise_125_2_a c hc h01 s⟩
  obtain ⟨hy0, hy1⟩ := pieOf_zero_apply (a := 1 - c 0) (by linarith) (by linarith)
  exact ⟨hy0, by rw [hy1]; ring⟩

/-- **Exercise 125.2(a)** (O&R, p. 125), the case `c₁ > 1` (corrected): the unique SPE is
`rubinsteinProfile` of `x* = (1, 0)` and `y* = (0, 1)`: player 1 always proposes `(1, 0)`,
player 2 always proposes `(0, 1)`, and every proposal is accepted (rejecting costs player 1 more
than the whole pie is worth to her, `c₁ > 1`). -/
theorem exercise_125_2_a_gt_one (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) (h01 : c 0 < c 1)
    (h1 : 1 < c 0) (s : Profile (altOffersForm Pie).Strategy) :
    (costGame c hc).toExtensiveGame.IsSubgamePerfect s ↔
      s = rubinsteinProfile (costGame c hc) (pieOf 0 1) (pieOf 0 0) := by
  have e : pieOf 0 (1 - c 0) = pieOf 0 0 := by
    refine pie_ext ?_
    rw [(costYstar_apply (hc 0)).1, (pieOf_zero_apply le_rfl zero_le_one).1]
    exact max_eq_left (by linarith)
  rw [← e]
  exact exercise_125_2_a c hc h01 s

/-- **Exercise 125.2(a)** (O&R, p. 125), the printed statement fails for `c₁ > 1`: the printed
`y* = (1 − c₁, c₁)` is not a division of the pie (no agreement gives player 1 the share
`1 − c₁ < 0`), and in the unique subgame perfect equilibrium player 2 proposes `(0, 1)` instead
(`exercise_125_2_a_gt_one`). -/
theorem exercise_125_2_a_printed_false (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) (h01 : c 0 < c 1)
    (h1 : 1 < c 0) :
    (∀ y : Pie, y.1 0 ≠ 1 - c 0) ∧
      (costGame c hc).toExtensiveGame.IsSubgamePerfect
        (rubinsteinProfile (costGame c hc) (pieOf 0 1) (pieOf 0 0)) ∧
      (pieOf 0 0).1 0 = 0 ∧ (pieOf 0 0).1 1 = 1 := by
  obtain ⟨e0, e1⟩ := pieOf_zero_apply (a := 0) le_rfl zero_le_one
  refine ⟨fun y hy => ?_, (exercise_125_2_a_gt_one c hc h01 h1 _).mpr rfl, e0, by
    rw [e1]; ring⟩
  linarith [y.nonneg 0]

open Classical in
/-- **Exercise 125.2(a)**, the structure of the equilibrium (O&R, p. 125): in the stationary
profile, after every history at which player 1 proposes she proposes `(1, 0)` and player 2
accepts every proposal; after every history at which player 2 proposes he proposes
`(1 − c₁, c₁)` and player 1 accepts `y` iff `y₁ ≥ 1 − c₁`. -/
theorem exercise_125_2_a_structure (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) (xs : List Pie)
    (hn : (altOffersForm Pie).IsNonterminal (rounds xs)) :
    (Even xs.length →
      (altOffersForm Pie).act (rubinsteinProfile (costGame c hc) (pieOf 0 1)
        (pieOf 0 (1 - c 0))) (rounds xs) hn = Sum.inl (pieOf 0 1) ∧
      ∀ y, (altOffersForm Pie).act (rubinsteinProfile (costGame c hc) (pieOf 0 1)
        (pieOf 0 (1 - c 0))) (rounds xs ++ [Sum.inl y]) (isNonterminal_rounds_propose _ _) =
          Sum.inr true) ∧
    (¬Even xs.length →
      (altOffersForm Pie).act (rubinsteinProfile (costGame c hc) (pieOf 0 1)
        (pieOf 0 (1 - c 0))) (rounds xs) hn = Sum.inl (pieOf 0 (1 - c 0)) ∧
      ∀ y, (altOffersForm Pie).act (rubinsteinProfile (costGame c hc) (pieOf 0 1)
        (pieOf 0 (1 - c 0))) (rounds xs ++ [Sum.inl y]) (isNonterminal_rounds_propose _ _) =
          Sum.inr (decide ((pieOf 0 (1 - c 0)).1 0 ≤ y.1 0))) := by
  obtain ⟨hx0, hx1⟩ := pieOf_zero_one
  refine ⟨fun he => ⟨?_, fun y => ?_⟩, fun ho => ⟨?_, fun y => ?_⟩⟩
  · rw [rubinsteinProfile_act_rounds, (even_facts _ _ he).2.2.1]
  · rw [rubinsteinProfile_act_propose, (even_facts (pieOf 0 1) (pieOf 0 1) he).2.1,
      (even_facts (pieOf 0 1) (pieOf 0 (1 - c 0)) he).2.2.1]
    congr 1
    rw [decide_eq_true_iff, costGame_pref, hx1]
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    exact y.nonneg 1
  · rw [rubinsteinProfile_act_rounds, (odd_facts _ _ ho).2.2.1]
  · rw [rubinsteinProfile_act_propose, (odd_facts (pieOf 0 1) (pieOf 0 1) ho).2.1,
      (odd_facts (pieOf 0 1) (pieOf 0 (1 - c 0)) ho).2.2.1]
    congr 1
    rw [decide_eq_decide, costGame_pref]
    simp only [Nat.cast_zero, mul_zero, sub_zero]


/-! ### Exercise 125.2(b): `c₁ = c₂ = c` -/

open Classical in
/-- A sufficient condition for subgame perfection in a bargaining game of alternating offers:
the responder's rule is `R`, the cell after every history of type I is `V`, and no one-shot
deviation pays in terms of `V` (by the one deviation property, Exercise 123.1). -/
theorem isSubgamePerfect_of_cells {X : Type*} [TopologicalSpace X] [Nonempty X]
    (G : AlternatingOffersGame X) (s : Profile (altOffersForm X).Strategy)
    (R : List X → X → Prop) (V : List X → X × ℕ)
    (hR : ∀ xs y, (altOffersForm X).act s (rounds xs ++ [Sum.inl y])
      (isNonterminal_rounds_propose xs y) = Sum.inr (decide (R xs y)))
    (hV : ∀ xs, cellFrom s (rounds xs) (rounds_mem xs) = some (V xs))
    (hP : ∀ xs y, G.pref (proposerAt xs.length) (some (V xs))
      (if R xs y then some (y, xs.length) else some (V (xs ++ [y]))))
    (hA : ∀ xs y, R xs y →
      G.pref (responderAt xs.length) (some (y, xs.length)) (some (V (xs ++ [y]))))
    (hB : ∀ xs y, ¬R xs y →
      G.pref (responderAt xs.length) (some (V (xs ++ [y]))) (some (y, xs.length))) :
    G.toExtensiveGame.IsSubgamePerfect s := by
  have hcell : ∀ xs y, cellFrom s (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y) =
      if R xs y then some (y, xs.length) else some (V (xs ++ [y])) := by
    intro xs y
    rcases cellFrom_propose_cases s xs y with ⟨hacc, h⟩ | ⟨hrej, h⟩
    · rw [hR, Sum.inr.injEq, decide_eq_true_iff] at hacc
      rw [h]
      simp only [hacc, ↓reduceIte]
    · rw [hR, Sum.inr.injEq, decide_eq_false_iff_not] at hrej
      rw [h, hV]
      simp only [hrej, ↓reduceIte]
  refine (exercise_123_1 G s).mpr ?_
  intro h hh a ha
  rcases (isNonterminal_iff h).mp hh with ⟨xs, rfl⟩ | ⟨xs, y, rfl⟩
  · obtain ⟨y, rfl⟩ : ∃ y, a = Sum.inl y := by
      have : a ∈ (altOffersForm X).actionSet (rounds xs) := ha
      rw [actionSet_rounds] at this
      obtain ⟨y, hy⟩ := this
      exact ⟨y, hy.symm⟩
    change G.pref (altPlayer (rounds xs)) (cellFrom s (rounds xs) (rounds_mem xs))
      (cellFrom s (rounds xs ++ [Sum.inl y]) ha)
    rw [altPlayer_rounds, hV, hcell]
    exact hP xs y
  · obtain ⟨b, rfl⟩ : ∃ b, a = Sum.inr b := by
      have : a ∈ (altOffersForm X).actionSet (rounds xs ++ [Sum.inl y]) := ha
      rw [actionSet_rounds_propose] at this
      obtain ⟨b, hb⟩ := this
      exact ⟨b, hb.symm⟩
    change G.pref (altPlayer (rounds xs ++ [Sum.inl y]))
      (cellFrom s (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y))
      (cellFrom s (rounds xs ++ [Sum.inl y] ++ [Sum.inr b]) ha)
    rw [altPlayer_rounds_propose, hcell,
      cellFrom_congr _ (by simp) ha (rounds_respond_mem xs y b)]
    have hr := (G.isBargainingPref (responderAt xs.length)).isPreference
    by_cases hRxy : R xs y
    · simp only [hRxy, ↓reduceIte]
      cases b
      · rw [cellFrom_reject, hV]
        exact hA xs y hRxy
      · rw [cellFrom_accept]
        exact hr.refl _
    · simp only [hRxy, ↓reduceIte]
      cases b
      · rw [cellFrom_reject, hV]
        exact hr.refl _
      · rw [cellFrom_accept]
        exact hB xs y hRxy

theorem costGame_const_pref (c : ℝ) (hc : 0 < c) (i : Fin 2) (x y : Pie) (t s : ℕ) :
    (costGame (fun _ => c) fun _ => hc).pref i (some (x, t)) (some (y, s)) ↔
      y.1 i - c * s ≤ x.1 i - c * t :=
  Iff.rfl

theorem pie_share_proposer (y : Pie) (n : ℕ) : y.1 (proposerAt n) = 1 - y.1 (responderAt n) := by
  have := y.add_eq_one
  by_cases he : Even n
  · obtain ⟨hp, hr, -, -⟩ := even_facts y y he
    rw [hp, hr]
    linarith
  · obtain ⟨hp, hr, -, -⟩ := odd_facts y y he
    rw [hp, hr]
    linarith

/-- The equilibrium proposal in period `n` of the stationary profile with `x* = (a, 1 − a)` and
`y* = (a − c, 1 − a + c)` (Exercise 125.2(b)). -/
noncomputable def costDelayZ (c a : ℝ) (n : ℕ) : Pie :=
  eqProposal (pieOf 0 a) (pieOf 0 (a - c)) n

/-- In that stationary profile the responder's share of the next equilibrium proposal exceeds
his share of the current one by exactly `c`. -/
theorem costDelayZ_next (c a : ℝ) (hc : 0 ≤ c) (hca : c ≤ a) (ha : a ≤ 1) (n : ℕ) :
    (costDelayZ c a (n + 1)).1 (responderAt n) = (costDelayZ c a n).1 (responderAt n) + c := by
  obtain ⟨hx0, hx1⟩ := pieOf_zero_apply (a := a) (by linarith) ha
  obtain ⟨hy0, hy1⟩ := pieOf_zero_apply (a := a - c) (by linarith) (by linarith)
  unfold costDelayZ
  by_cases he : Even n
  · obtain ⟨-, hr, e0, e1⟩ := even_facts (pieOf 0 a) (pieOf 0 (a - c)) he
    rw [hr, e0, e1, hx1, hy1]
    ring
  · obtain ⟨-, hr, e0, e1⟩ := odd_facts (pieOf 0 a) (pieOf 0 (a - c)) he
    rw [hr, e0, e1, hx0, hy0]
    ring

/-- The one-shot checks for the stationary profile with `x* = (a, 1 − a)`,
`y* = (a − c, 1 − a + c)` (`c ≤ a ≤ 1`) in the game with common cost `c`. -/
theorem costDelayZ_checks (c a : ℝ) (hc : 0 < c) (hca : c ≤ a) (ha : a ≤ 1) (n : ℕ) (y : Pie) :
    (costGame (fun _ => c) fun _ => hc).pref (proposerAt n) (some (costDelayZ c a n, n))
      (if (costDelayZ c a n).1 (responderAt n) ≤ y.1 (responderAt n) then some (y, n)
        else some (costDelayZ c a (n + 1), n + 1)) ∧
    ((costDelayZ c a n).1 (responderAt n) ≤ y.1 (responderAt n) →
      (costGame (fun _ => c) fun _ => hc).pref (responderAt n) (some (y, n))
        (some (costDelayZ c a (n + 1), n + 1))) ∧
    (¬(costDelayZ c a n).1 (responderAt n) ≤ y.1 (responderAt n) →
      (costGame (fun _ => c) fun _ => hc).pref (responderAt n)
        (some (costDelayZ c a (n + 1), n + 1)) (some (y, n))) := by
  have hnext := costDelayZ_next c a hc.le hca ha n
  have hpz := pie_share_proposer (costDelayZ c a n) n
  have hpz' := pie_share_proposer (costDelayZ c a (n + 1)) n
  have hpy := pie_share_proposer y n
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · split_ifs with h
    · rw [costGame_const_pref]
      linarith
    · rw [costGame_const_pref]
      push_cast
      linarith
  · rw [costGame_const_pref]
    push_cast
    linarith
  · rw [costGame_const_pref]
    push_cast
    linarith [not_le.mp h]

/-- **Exercise 125.2(b)**, many equilibrium outcomes (O&R, p. 125): with common cost
`c₁ = c₂ = c` (`D` worst), for every `a ∈ [c, 1]` the stationary profile with
`x* = (a, 1 − a)` and `y* = (a − c, 1 − a + c)` is a subgame perfect equilibrium, with outcome
immediate agreement on `x*`. -/
theorem exercise_125_2_b_stationary (c : ℝ) (hc : 0 < c) (a : ℝ) (hca : c ≤ a) (ha : a ≤ 1) :
    (costGame (fun _ => c) fun _ => hc).toExtensiveGame.IsSubgamePerfect
      (rubinsteinProfile (costGame (fun _ => c) fun _ => hc) (pieOf 0 a) (pieOf 0 (a - c))) ∧
    cellFrom (rubinsteinProfile (costGame (fun _ => c) fun _ => hc) (pieOf 0 a)
      (pieOf 0 (a - c))) (rounds []) (rounds_mem []) = some (pieOf 0 a, 0) := by
  obtain ⟨hx0, -⟩ := pieOf_zero_apply (a := a) (by linarith) ha
  obtain ⟨hy0, -⟩ := pieOf_zero_apply (a := a - c) (by linarith) (by linarith)
  have hp : IsRubinsteinPair (costGame (fun _ => c) fun _ => hc) (pieOf 0 a) (pieOf 0 (a - c)) :=
    ((claim_7_3_t _ fun _ => hc).2.2.2.1 rfl _ _).mpr ⟨by rw [hx0]; exact hca, by rw [hx0, hy0]⟩
  refine ⟨rubinsteinProfile_isSubgamePerfect (costGame_pieDesirable _ _).assumptionA3 hp, ?_⟩
  rw [rubinsteinProfile_cell_rounds]
  simp [eqProposal]

/-- The anchor of the stationary continuation in the delay equilibrium of Exercise 125.2(b):
`1` (player 2 is punished) once player 1's on-path proposal `(1, 0)` has been rejected, `c`
(player 1 is punished) after any other first proposal. -/
noncomputable def costDelayAnchor (c : ℝ) (x : Pie) : ℝ :=
  open Classical in if x = pieOf 0 1 then 1 else c

theorem costDelayAnchor_mem (c : ℝ) (hc1 : c ≤ 1) (x : Pie) :
    c ≤ costDelayAnchor c x ∧ costDelayAnchor c x ≤ 1 := by
  unfold costDelayAnchor
  split_ifs <;> constructor <;> linarith

/-- Proposals in the delay equilibrium: player 1 opens with `(1, 0)`; after the first rejected
proposal `x` play follows the stationary profile anchored at `costDelayAnchor c x`. -/
noncomputable def costDelayProp (c : ℝ) : List Pie → Pie
  | [] => pieOf 0 1
  | x :: xs => costDelayZ c (costDelayAnchor c x) (xs.length + 1)

/-- Responses in the delay equilibrium: in period 0 player 2 rejects `(1, 0)` and accepts any
other `x` iff `x₂ ≥ 1 − c`; later the responder accepts iff he gets at least his share of the
current equilibrium proposal. -/
def costDelayR (c : ℝ) : List Pie → Pie → Prop
  | [], y => y ≠ pieOf 0 1 ∧ 1 - c ≤ y.1 1
  | x :: xs, y => (costDelayZ c (costDelayAnchor c x) (xs.length + 1)).1
      (responderAt (xs.length + 1)) ≤ y.1 (responderAt (xs.length + 1))

/-- The agreement reached from each history of type I in the delay equilibrium. -/
noncomputable def costDelayV (c : ℝ) : List Pie → Pie × ℕ
  | [] => (pieOf 0 (1 - c), 1)
  | x :: xs => (costDelayZ c (costDelayAnchor c x) (xs.length + 1), xs.length + 1)

open Classical in
/-- The delay equilibrium of Exercise 125.2(b) as a strategy profile. -/
noncomputable def costDelayProfile (c : ℝ) : Profile (altOffersForm Pie).Strategy :=
  altProfile (fun h => costDelayProp c (proposalsOf h))
    (fun h => decide (costDelayR c (proposalsOf h).dropLast
      ((proposalsOf h).getLastD (pieOf 0 1))))

theorem costDelayProfile_act_rounds (c : ℝ) (xs : List Pie)
    (hn : (altOffersForm Pie).IsNonterminal (rounds xs)) :
    (altOffersForm Pie).act (costDelayProfile c) (rounds xs) hn =
      Sum.inl (costDelayProp c xs) := by
  rw [costDelayProfile, act_altProfile, altChoice_rounds, proposalsOf_rounds]

open Classical in
theorem costDelayProfile_act_propose (c : ℝ) (xs : List Pie) (y : Pie)
    (hn : (altOffersForm Pie).IsNonterminal (rounds xs ++ [Sum.inl y])) :
    (altOffersForm Pie).act (costDelayProfile c) (rounds xs ++ [Sum.inl y]) hn =
      Sum.inr (decide (costDelayR c xs y)) := by
  rw [costDelayProfile, act_altProfile, altChoice_propose, proposalsOf_rounds_propose]
  simp

open Classical in
theorem costDelay_cell_cons (c : ℝ) (x : Pie) (xs : List Pie) :
    cellFrom (costDelayProfile c) (rounds (x :: xs)) (rounds_mem _) =
      some (costDelayV c (x :: xs)) := by
  have h := cell_rounds_of_acts (costDelayProfile c) (x :: xs) (costDelayProp c (x :: xs))
    (costDelayProfile_act_rounds c _ _) (by
      rw [costDelayProfile_act_propose, Sum.inr.injEq, decide_eq_true_iff]
      exact le_refl _)
  rw [h]
  rfl

open Classical in
theorem costDelay_cell_nil (c : ℝ) :
    cellFrom (costDelayProfile c) (rounds []) (rounds_mem _) = some (costDelayV c []) := by
  obtain ⟨x, hx, hcx⟩ := cellFrom_rounds_eq (costDelayProfile c) []
    (isNonterminal_rounds_of [] (pieOf 0 1))
  rw [costDelayProfile_act_rounds, Sum.inl.injEq] at hx
  subst hx
  rw [hcx]
  rcases cellFrom_propose_cases (costDelayProfile c) [] (costDelayProp c []) with
    ⟨hacc, -⟩ | ⟨-, h⟩
  · rw [costDelayProfile_act_propose, Sum.inr.injEq, decide_eq_true_iff] at hacc
    exact absurd rfl hacc.1
  · rw [h, cellFrom_congr _ (by simp) _ (rounds_mem [costDelayProp c []]), costDelay_cell_cons]
    simp [costDelayV, costDelayZ, costDelayAnchor, costDelayProp, eqProposal]

/-- **Exercise 125.2(b)**, delayed agreement (O&R, p. 125): with common cost `c ≤ 1/3` the
following profile is a subgame perfect equilibrium in which agreement is delayed to period 1.
Player 1 opens with `(1, 0)`, which player 2 rejects; then play follows the stationary
equilibrium with `x* = (1, 0)`, `y* = (1 − c, c)`, so agreement on `(1 − c, c)` is reached in
period 1. If instead player 1 opens with any other `x`, player 2 accepts iff `x₂ ≥ 1 − c` and
play then follows the stationary equilibrium with `x* = (c, 1 − c)`, `y* = (0, 1)`. Player 1's
deviation gets her at most `c ≤ 1 − 2c`, her equilibrium payoff. -/
theorem costDelay_isSubgamePerfect (c : ℝ) (hc : 0 < c) (hc3 : c ≤ 1 / 3) :
    (costGame (fun _ => c) fun _ => hc).toExtensiveGame.IsSubgamePerfect
      (costDelayProfile c) := by
  have hc1 : c ≤ 1 := by linarith
  have : Nonempty Pie := ⟨pieOf 0 1⟩
  obtain ⟨hp0, hr0, -, -⟩ := even_facts (pieOf 0 1) (pieOf 0 1) (⟨0, rfl⟩ : Even 0)
  obtain ⟨hx0, hx1⟩ := pieOf_zero_one
  obtain ⟨hy0, hy1⟩ := pieOf_zero_apply (a := 1 - c) (by linarith) (by linarith)
  obtain ⟨hz0, hz1⟩ := pieOf_zero_apply (a := 0) le_rfl zero_le_one
  have hV0 : costDelayV c [pieOf 0 1] = (pieOf 0 (1 - c), 1) := by
    simp [costDelayV, costDelayZ, costDelayAnchor, eqProposal]
  have hV1 : ∀ y, y ≠ pieOf 0 1 → costDelayV c [y] = (pieOf 0 0, 1) := by
    intro y hy
    simp [costDelayV, costDelayZ, costDelayAnchor, eqProposal, hy]
  have hnil : costDelayV c [] = (pieOf 0 (1 - c), 1) := rfl
  have hcons : ∀ x xs y, costDelayV c ((x :: xs) ++ [y]) =
      (costDelayZ c (costDelayAnchor c x) (xs.length + 1 + 1), xs.length + 1 + 1) := by
    intro x xs y
    simp [costDelayV]
  refine isSubgamePerfect_of_cells _ _ (costDelayR c) (costDelayV c)
    (fun xs y => costDelayProfile_act_propose c xs y _) (fun xs => ?_) (fun xs y => ?_)
    (fun xs y hR => ?_) (fun xs y hR => ?_)
  · cases xs with
    | nil => exact costDelay_cell_nil c
    | cons x xs => exact costDelay_cell_cons c x xs
  · cases xs with
    | nil =>
      simp only [List.length_nil, hp0, List.nil_append, hnil]
      by_cases hy : y = pieOf 0 1
      · subst hy
        have hR : ¬costDelayR c [] (pieOf 0 1) := fun h => h.1 rfl
        simp only [hR, ↓reduceIte, hV0]
        exact ((costGame (fun _ => c) fun _ => hc).isBargainingPref 0).isPreference.refl _
      · rw [hV1 y hy]
        split_ifs with hR
        · rw [costGame_const_pref, hy0]
          have := hR.2
          push_cast
          linarith [pie_other_share y]
        · rw [costGame_const_pref, hy0, hz0]
          push_cast
          linarith
    | cons x xs =>
      obtain ⟨ha1, ha2⟩ := costDelayAnchor_mem c hc1 x
      rw [hcons]
      exact (costDelayZ_checks c _ hc ha1 ha2 (xs.length + 1) y).1
  · cases xs with
    | nil =>
      simp only [List.length_nil, hr0, List.nil_append]
      rw [hV1 y hR.1, costGame_const_pref, hz1]
      have := hR.2
      push_cast
      linarith
    | cons x xs =>
      obtain ⟨ha1, ha2⟩ := costDelayAnchor_mem c hc1 x
      rw [hcons]
      exact (costDelayZ_checks c _ hc ha1 ha2 (xs.length + 1) y).2.1 hR
  · cases xs with
    | nil =>
      simp only [List.length_nil, hr0, List.nil_append]
      by_cases hy : y = pieOf 0 1
      · subst hy
        rw [hV0, costGame_const_pref, hx1, hy1]
        push_cast
        linarith
      · rw [hV1 y hy, costGame_const_pref, hz1]
        have : y.1 1 < 1 - c := by
          by_contra hle
          exact hR ⟨hy, not_lt.mp hle⟩
        push_cast
        linarith
    | cons x xs =>
      obtain ⟨ha1, ha2⟩ := costDelayAnchor_mem c hc1 x
      rw [hcons]
      exact (costDelayZ_checks c _ hc ha1 ha2 (xs.length + 1) y).2.2 hR

/-- **Exercise 125.2(b)** (O&R, p. 125). If `c₁ = c₂ = c < 1` (payoff `xᵢ − ct`, `D` worst) the
game has infinitely many subgame perfect equilibrium outcomes (immediate agreement on
`(a, 1 − a)` for every `a ∈ [c, 1]`, `exercise_125_2_b_stationary`), and, if `c ≤ 1/3` (the book
says `c < 1/3`), a subgame perfect equilibrium in which agreement is delayed
(`costDelay_isSubgamePerfect`). -/
theorem exercise_125_2_b (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    {o | ∃ s, (costGame (fun _ => c) fun _ => hc).toExtensiveGame.IsSubgamePerfect s ∧
      cellFrom s (rounds []) (rounds_mem []) = o}.Infinite ∧
    (c ≤ 1 / 3 → ∃ s, (costGame (fun _ => c) fun _ => hc).toExtensiveGame.IsSubgamePerfect s ∧
      ∃ x t, 0 < t ∧ cellFrom s (rounds []) (rounds_mem []) = some (x, t)) := by
  refine ⟨?_, fun hc3 => ⟨_, costDelay_isSubgamePerfect c hc hc3, _, 1, one_pos,
    (costDelay_cell_nil c).trans rfl⟩⟩
  have hinj : Set.InjOn (fun a => (some (pieOf 0 a, 0) : Option (Pie × ℕ))) (Set.Icc c 1) := by
    intro a ha b hb e
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at e
    have := congrArg (fun x : Pie => x.1 0) e
    simp only [(pieOf_zero_apply (by linarith [ha.1]) ha.2).1,
      (pieOf_zero_apply (by linarith [hb.1]) hb.2).1] at this
    exact this
  refine Set.Infinite.mono ?_ ((Set.infinite_image_iff hinj).mpr (Set.Icc_infinite hc1))
  rintro o ⟨a, ha, rfl⟩
  exact ⟨_, (exercise_125_2_b_stationary c hc a ha.1 ha.2).1,
    (exercise_125_2_b_stationary c hc a ha.1 ha.2).2⟩

end OR.BargainingGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Properties of equilibrium (O&R §7.3.2, pp. 125-127)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 7, §7.3.2 "Properties of
Equilibrium" (pp. 125-127): efficiency, stationarity, the first mover advantage, and the
comparative statics of impatience (Proposition 126.1).

## Contents

* **Efficiency** (`claim_7_3_u`): in every SPE agreement is reached immediately, on the
  efficient agreement `x*` (and from every history of type I on the period's equilibrium
  proposal). As printed (A1-A4 only) it fails for the one-agreement game
  (`claim_7_3_u_printed_false`).
* **Stationarity** (`claim_7_3_v`): `IsStationaryProfile`; the profile of Proposition 122.1 is
  stationary (`rubinsteinProfile_isStationary`); in every SPE the proposals are stationary and
  so are the responses to every proposal the responder does not find indifferent to the
  equilibrium proposal; if every agreement is efficient every SPE is stationary
  (`claim_7_3_v_unique`). "The SPE strategies are stationary" for every SPE is false
  (`claim_7_3_v_printed_false`: split-the-pie with free disposal, `triGame`, and the SPE
  `tieProfile` that breaks one tie differently at the start).
* **First mover advantage** (`claim_7_3_w`, `claim_7_3_w_outcome`, `claim_7_3_w2`,
  `claim_7_3_w2_printed_false`).
* **Comparative statics** in Example 125.1 (`claim_7_3_x`); the definition "at least as
  impatient" (`IsAtLeastAsImpatient`, with the Example 125.1 instance
  `isAtLeastAsImpatient_linPieGame`).
* **Proposition 126.1** (`proposition_126_1`, `proposition_126_1_spe`) with the steps of its
  proof: `claim_7_3_z1` (the set `S` is a graph), `claim_7_3_z2` (from `(x', 1) ∼'₁ (y', 0)` to
  `(x', 1) ≿₁ (y', 0)`, via an intermediate agreement the book omits), `claim_7_3_z2_strict`,
  `claim_7_3_z3` (the intermediate value step along the frontier); instance
  `proposition_126_1_example_125_1`.

## Departures

* As for Proposition 122.1 (module `Rubinstein`), the game `G` of Proposition 126.1 is assumed to
  satisfy the standing hypotheses `RubinsteinHyp` (a continuous representation `δᵗ uᵢ`, A2, A3,
  connected `X`, `FrontierAttains`) and A4. The more impatient game `G'` needs no assumption
  beyond having a pair solving (122.2); `proposition_126_1_spe` restates the result with "the
  agreement reached in every SPE", for which both games need the hypotheses of 122.1.
* The proof of Proposition 126.1 is direct: the intermediate value theorem applied to
  `φ(a) − δ φ(δ a)` on `[u₁(x'), u₁(b¹)]` gives a solution of (122.2) at least as good for player
  1 as `x'`, which by A4 is `x*`. The book's "path on the Pareto frontier" is replaced by the
  frontier function `φ`.
-/

namespace OR.BargainingGames

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation

variable {X : Type*}

/-! ### Efficiency -/

/-- The agreement reached by `s` (from the initial history) is the cell at `rounds []`. -/
theorem agreementOf_outcome_eq_cellFrom (s : Profile (altOffersForm X).Strategy) :
    agreementOf ((altOffersForm X).outcome s).1 = cellFrom s (rounds []) (rounds_mem []) :=
  rfl

/-- **Claim** (O&R, §7.3.2, pp. 125-126), efficiency: under the hypotheses of Proposition
122.1, in every subgame perfect equilibrium agreement is reached immediately, on the efficient
agreement `x*`; more generally, from every history of type I in period `t` agreement is reached
at once on the efficient equilibrium proposal `zₜ`. -/
theorem claim_7_3_u [TopologicalSpace X] [Nontrivial X] [PreconnectedSpace X]
    {G : AlternatingOffersGame X} {δ : ℝ} {u : Fin 2 → X → ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)) (hcont : ∀ i, Continuous (u i))
    (hA2 : AssumptionA2 G) (hA3 : AssumptionA3 G) (hA4 : AssumptionA4 G)
    (hFA : FrontierAttains G) {xstar ystar : X} (hp : IsRubinsteinPair G xstar ystar)
    {s : Profile (altOffersForm X).Strategy} (hs : G.toExtensiveGame.IsSubgamePerfect s) :
    agreementOf ((altOffersForm X).outcome s).1 = some (xstar, 0) ∧ IsEfficient G xstar ∧
      ∀ xs : List X, cellFrom s (rounds xs) (rounds_mem xs) =
          some (eqProposal xstar ystar xs.length, xs.length) ∧
        IsEfficient G (eqProposal xstar ystar xs.length) := by
  have hall : ∀ xs : List X, cellFrom s (rounds xs) (rounds_mem xs) =
      some (eqProposal xstar ystar xs.length, xs.length) := fun xs => by
    obtain ⟨h1, h2, -⟩ := (proposition_122_1 hδ0 hδ1 hrep hcont hA2 hA3 hA4 hFA hp).2 s hs xs
    exact cell_rounds_of_acts s xs _ h1 h2
  refine ⟨?_, hp.2.2.1, fun xs => ⟨hall xs, (hp.period xs.length).2⟩⟩
  rw [agreementOf_outcome_eq_cellFrom, hall []]
  simp [eqProposal]

/-- **Claim 7.3.u as printed is false** (O&R, p. 125): A1-A4 alone do not give immediate
agreement. The one-agreement game `unitGame` satisfies A1-A4, but the profile in which every
proposal is rejected is a subgame perfect equilibrium whose outcome is disagreement. The
corrected `claim_7_3_u` assumes two distinct agreements. -/
theorem claim_7_3_u_printed_false :
    AssumptionA1 unitGame ∧ AssumptionA2 unitGame ∧ AssumptionA3 unitGame ∧
      AssumptionA4 unitGame ∧
      ∃ s : Profile (altOffersForm Unit).Strategy, unitGame.toExtensiveGame.IsSubgamePerfect s ∧
        agreementOf ((altOffersForm Unit).outcome s).1 = none := by
  obtain ⟨-, h1, h2, h3, h4, -⟩ := proposition_122_1_printed_false
  refine ⟨h1, h2, h3, h4, altProfile (fun _ => ()) fun _ => false,
    fun _ _ _ _ _ _ => trivial, ?_⟩
  rcases h : agreementOf ((altOffersForm Unit).outcome
    (altProfile (fun _ => ()) fun _ => false)).1 with _ | ⟨y, k⟩
  · rfl
  · obtain ⟨xs, -, -, hacc⟩ := exists_of_agreementOf_outcome _ h
    rw [act_altProfile, altChoice_propose] at hacc
    simp at hacc

/-! ### Stationarity -/

/-- **Definition** (O&R, §7.3.2, p. 126). A profile of the bargaining game is *stationary* if
after every history after which it is player `i`'s turn to propose he proposes the same
agreement, and after every history after which it is his turn to respond to a proposal he uses
the same criterion: the actions after histories of type I of the same parity (the same
proposer) coincide, and so do the responses to each proposal `y`. -/
def IsStationaryProfile (s : Profile (altOffersForm X).Strategy) : Prop :=
  ∀ xs xs' : List X, (Even xs.length ↔ Even xs'.length) →
    (∀ (hn : (altOffersForm X).IsNonterminal (rounds xs))
      (hn' : (altOffersForm X).IsNonterminal (rounds xs')),
      (altOffersForm X).act s (rounds xs) hn = (altOffersForm X).act s (rounds xs') hn') ∧
    ∀ y, (altOffersForm X).act s (rounds xs ++ [Sum.inl y]) (isNonterminal_rounds_propose xs y) =
      (altOffersForm X).act s (rounds xs' ++ [Sum.inl y]) (isNonterminal_rounds_propose xs' y)

/-- Periods of the same parity have the same proposer, responder and equilibrium proposal. -/
theorem parity_congr {n n' : ℕ} (h : Even n ↔ Even n') (x y : X) :
    eqProposal x y n = eqProposal x y n' ∧ responderAt n = responderAt n' ∧
      proposerAt n = proposerAt n' := by
  by_cases hn : Even n
  · have hn' := h.mp hn
    simp [eqProposal, responderAt, proposerAt, hn, hn']
  · have hn' : ¬Even n' := fun h' => hn (h.mpr h')
    simp [eqProposal, responderAt, proposerAt, hn, hn']

/-- The profile of Proposition 122.1 is stationary (O&R, §7.3.2, p. 126). -/
theorem rubinsteinProfile_isStationary [TopologicalSpace X] (G : AlternatingOffersGame X)
    (xstar ystar : X) : IsStationaryProfile (rubinsteinProfile G xstar ystar) := by
  intro xs xs' hpar
  obtain ⟨he, hr, -⟩ := parity_congr hpar xstar ystar
  refine ⟨fun hn hn' => ?_, fun y => ?_⟩
  · rw [rubinsteinProfile_act_rounds, rubinsteinProfile_act_rounds, he]
  · rw [rubinsteinProfile_act_propose, rubinsteinProfile_act_propose, he, hr]

/-- **Claim** (O&R, §7.3.2, p. 126), stationarity, corrected: under the hypotheses of
Proposition 122.1, in every subgame perfect equilibrium the proposals are stationary (after
every history of type I of the same parity the same agreement is proposed), and so are the
responses to every proposal `y` that the responder does not find indifferent to the period's
equilibrium proposal `zₜ` (and to `zₜ` itself). Responses to the remaining, inefficient,
proposals may depend on the history (`claim_7_3_v_printed_false`). -/
theorem claim_7_3_v [TopologicalSpace X] [Nontrivial X] [PreconnectedSpace X]
    {G : AlternatingOffersGame X} {δ : ℝ} {u : Fin 2 → X → ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)) (hcont : ∀ i, Continuous (u i))
    (hA2 : AssumptionA2 G) (hA3 : AssumptionA3 G) (hA4 : AssumptionA4 G)
    (hFA : FrontierAttains G) {xstar ystar : X} (hp : IsRubinsteinPair G xstar ystar)
    {s : Profile (altOffersForm X).Strategy} (hs : G.toExtensiveGame.IsSubgamePerfect s)
    (xs xs' : List X) (hpar : Even xs.length ↔ Even xs'.length) :
    (altOffersForm X).act s (rounds xs) (isNonterminal_rounds_of xs xstar) =
        (altOffersForm X).act s (rounds xs') (isNonterminal_rounds_of xs' xstar) ∧
      ∀ y, (¬Indifferent (G.pref (responderAt xs.length)) (some (y, 0))
          (some (eqProposal xstar ystar xs.length, 0)) ∨ y = eqProposal xstar ystar xs.length) →
        (altOffersForm X).act s (rounds xs ++ [Sum.inl y]) (isNonterminal_rounds_propose xs y) =
          (altOffersForm X).act s (rounds xs' ++ [Sum.inl y])
            (isNonterminal_rounds_propose xs' y) := by
  obtain ⟨he, hr, -⟩ := parity_congr hpar xstar ystar
  have h := (proposition_122_1 hδ0 hδ1 hrep hcont hA2 hA3 hA4 hFA hp).2 s hs xs
  have h' := (proposition_122_1 hδ0 hδ1 hrep hcont hA2 hA3 hA4 hFA hp).2 s hs xs'
  rw [← he, ← hr] at h'
  refine ⟨h.1.trans h'.1.symm, fun y hy => ?_⟩
  rcases hy with hy | rfl
  · have hpr := (G.isBargainingPref (responderAt xs.length)).isPreference
    rcases hpr.complete (some (y, 0)) (some (eqProposal xstar ystar xs.length, 0)) with h1 | h1
    · have hst : Strict (G.pref (responderAt xs.length)) (some (y, 0))
          (some (eqProposal xstar ystar xs.length, 0)) := ⟨h1, fun h2 => hy ⟨h1, h2⟩⟩
      exact (h.2.2.1 y hst).trans (h'.2.2.1 y hst).symm
    · have hst : Strict (G.pref (responderAt xs.length))
          (some (eqProposal xstar ystar xs.length, 0)) (some (y, 0)) :=
        ⟨h1, fun h2 => hy ⟨h2, h1⟩⟩
      exact (h.2.2.2 y hst).trans (h'.2.2.2 y hst).symm
  · exact h.2.1.trans h'.2.1.symm

/-- **Claim** (O&R, §7.3.2, p. 126), stationarity when every agreement is efficient (as in
split-the-pie): then every subgame perfect equilibrium is stationary. -/
theorem claim_7_3_v_unique [TopologicalSpace X] [Nontrivial X] [PreconnectedSpace X]
    {G : AlternatingOffersGame X} {δ : ℝ} {u : Fin 2 → X → ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)) (hcont : ∀ i, Continuous (u i))
    (hA2 : AssumptionA2 G) (hA3 : AssumptionA3 G) (hA4 : AssumptionA4 G)
    (hFA : FrontierAttains G) (hall : ∀ x, IsEfficient G x)
    {s : Profile (altOffersForm X).Strategy} (hs : G.toExtensiveGame.IsSubgamePerfect s) :
    IsStationaryProfile s := by
  have hA4' := hA4
  obtain ⟨⟨xstar, ystar⟩, hp, -⟩ := hA4'
  have hu := claim_7_3_s hδ0 hδ1 hrep hcont hA2 hA3 hA4 hFA hall
  rw [hu.unique hs (rubinsteinProfile_isSubgamePerfect hA3 hp)]
  exact rubinsteinProfile_isStationary G xstar ystar

/-! ### First mover advantage -/

/-- **Claim** (O&R, §7.3.2, p. 126), in Example 125.1 every subgame perfect equilibrium
reaches agreement on `x*` at once, so player 1 gets `a*` of the pie. -/
theorem claim_7_3_w_outcome {δ : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
    {s : Profile (altOffersForm Pie).Strategy}
    (hs : (linPieGame δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect s) :
    agreementOf ((altOffersForm Pie).outcome s).1 = some (ex125x δ, 0) ∧
      (ex125x δ).1 0 = ex125a δ := by
  obtain ⟨-, -, ha0, ha1, -⟩ := ex125_eqs hδ0 hδ1
  have he := ((example_125_1 hδ0 hδ1).2.2.2.2.2.2.2.2 s).mp hs
  refine ⟨?_, (pieOf_zero_apply ha0.le ha1.le).1⟩
  rw [agreementOf_outcome_eq_cellFrom, he, rubinsteinProfile_cell_rounds]
  simp [eqProposal]

/-- **Claim** (O&R, §7.3.2, p. 126), first mover advantage in Example 125.1: if
`δ₁ = δ₂ = δ` then player 1's share is `a* = 1/(1 + δ) > 1/2`. -/
theorem claim_7_3_w {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    ex125a (fun _ => d) = 1 / (1 + d) ∧ 1 / 2 < ex125a (fun _ => d) := by
  have he : ex125a (fun _ => d) = 1 / (1 + d) := by
    unfold ex125a
    rw [div_eq_div_iff (by nlinarith) (by linarith)]
    ring
  refine ⟨he, ?_⟩
  rw [he, div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

/-- **Claim** (O&R, §7.3.2, p. 126), first mover advantage in general: under the hypotheses of
Proposition 122.1 (A4 is not needed), `(x*, 0) ≻₁ (y*, 0)`. The proof uses `u₁(y*) = δ u₁(x*)`
and `u₁(x*) > 0`, which needs two distinct agreements. -/
theorem claim_7_3_w2 [TopologicalSpace X] [Nontrivial X] [PreconnectedSpace X]
    {G : AlternatingOffersGame X} {δ : ℝ} {u : Fin 2 → X → ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)) (hcont : ∀ i, Continuous (u i))
    (hA2 : AssumptionA2 G) (hA3 : AssumptionA3 G) (hFA : FrontierAttains G) {xstar ystar : X}
    (hp : IsRubinsteinPair G xstar ystar) :
    Strict (G.pref 0) (some (xstar, 0)) (some (ystar, 0)) := by
  obtain ⟨b, H⟩ := rubinsteinHyp_of_assumptions hδ0 hδ1 hrep hcont hA2 hA3 hFA
  rw [strict_zero_iff hrep]
  have e0 := indiff_one_zero hrep hp.1
  have hpos := (H.pair_pos hp).1
  rw [← e0]
  nlinarith

/-- **Claim 7.3.w2 as printed is false** (O&R, p. 126): in the one-agreement game `unitGame`,
which satisfies A1-A4, `x* = y*` and `(x*, 0) ≻₁ (y*, 0)` fails. -/
theorem claim_7_3_w2_printed_false :
    AssumptionA1 unitGame ∧ AssumptionA2 unitGame ∧ AssumptionA3 unitGame ∧
      AssumptionA4 unitGame ∧ IsRubinsteinPair unitGame () () ∧
      ¬Strict (unitGame.pref 0) (some ((), 0)) (some ((), 0)) := by
  obtain ⟨-, h1, h2, h3, h4, -, hp, -⟩ := proposition_122_1_printed_false
  exact ⟨h1, h2, h3, h4, hp, fun h => h.2 trivial⟩

/-! ### Comparative statics of impatience -/

/-- **Claim** (O&R, §7.3.2, p. 126), comparative statics in Example 125.1: `a*` is (strictly)
increasing in `δ₁` and `b*` is (strictly) increasing in `δ₂`. -/
theorem claim_7_3_x {δ δ' : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
    (hδ0' : ∀ i, 0 < δ' i) (hδ1' : ∀ i, δ' i < 1) :
    (δ 1 = δ' 1 → δ 0 < δ' 0 → ex125a δ < ex125a δ') ∧
      (δ 0 = δ' 0 → δ 1 < δ' 1 → ex125b δ < ex125b δ') := by
  have hc := one_sub_mul_pos' hδ0' hδ1'
  refine ⟨fun h1 h0 => ?_, fun h0 h1 => ?_⟩
  · unfold ex125a
    rw [← h1] at hc ⊢
    exact div_lt_div_of_pos_left (by linarith [hδ1 1]) hc (by nlinarith [hδ0 1])
  · unfold ex125b
    rw [← h0] at hc ⊢
    exact div_lt_div_of_pos_left (by linarith [hδ1 0]) hc (by nlinarith [hδ0 0])

/-- **Definition** (O&R, §7.3.2, p. 126). `≿'ᵢ` is *at least as impatient as* `≿ᵢ` if both
induce the same ordering on `X × {0}` and `(x, 1) ≾'ᵢ (y, 0)` whenever `(x, 1) ∼ᵢ (y, 0)`. -/
def IsAtLeastAsImpatient (r' r : Option (X × ℕ) → Option (X × ℕ) → Prop) : Prop :=
  (∀ x y : X, r' (some (x, 0)) (some (y, 0)) ↔ r (some (x, 0)) (some (y, 0))) ∧
    ∀ x y : X, Indifferent r (some (x, 1)) (some (y, 0)) → r' (some (y, 0)) (some (x, 1))

/-- An instance of `IsAtLeastAsImpatient`: in Example 125.1, player 1 with discount factor
`δ'₁ ≤ δ₁` is at least as impatient as with `δ₁`. -/
theorem isAtLeastAsImpatient_linPieGame {δ δ' : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i)
    (hδ1 : ∀ i, δ i < 1) (hδ0' : ∀ i, 0 < δ' i) (hδ1' : ∀ i, δ' i < 1) (h0 : δ' 0 ≤ δ 0) :
    IsAtLeastAsImpatient ((linPieGame δ' hδ0' hδ1').pref 0) ((linPieGame δ hδ0 hδ1).pref 0) := by
  refine ⟨fun x y => ?_, fun x y h => ?_⟩
  · rw [linPieGame_rep hδ0' hδ1' 0, linPieGame_rep hδ0 hδ1 0]
    simp
  · rw [linPieGame_indiff hδ0 hδ1 0] at h
    rw [linPieGame_rep hδ0' hδ1' 0]
    simp only [discVal_some, pow_one, pow_zero, one_mul, pieShare]
    nlinarith [x.nonneg 0]

/-! ### Proposition 126.1 -/

/-- Efficiency depends only on the period-`0` orderings. -/
theorem isEfficient_iff_of_agree [TopologicalSpace X] {G G' : AlternatingOffersGame X}
    (h : ∀ i (x y : X), G'.pref i (some (x, 0)) (some (y, 0)) ↔
      G.pref i (some (x, 0)) (some (y, 0))) (x : X) :
    IsEfficient G' x ↔ IsEfficient G x := by
  unfold IsEfficient Strict
  simp only [h]

/-- **Claim** (O&R, §7.3.2, p. 126, proof of Proposition 126.1): the set `S` of pairs `(x, y)`
of efficient agreements with `(y, 1) ∼₂ (x, 0)` is the graph of a function: for each `x` there
is at most one such `y` (by A3). -/
theorem claim_7_3_z1 [TopologicalSpace X] {G : AlternatingOffersGame X} {δ : ℝ}
    {u : Fin 2 → X → ℝ} (hδ0 : 0 < δ) (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i))
    (hA3 : AssumptionA3 G) {x y y' : X} (hy : IsEfficient G y) (hy' : IsEfficient G y')
    (h : Indifferent (G.pref 1) (some (y, 1)) (some (x, 0)))
    (h' : Indifferent (G.pref 1) (some (y', 1)) (some (x, 0))) : y = y' := by
  have e := indiff_one_zero hrep h
  have e' := indiff_one_zero hrep h'
  exact eq_of_isEfficient_of_eq hA3 hrep hy hy' 1 (mul_left_cancel₀ hδ0.ne' (e.trans e'.symm))

/-- **Claim** (O&R, §7.3.2, p. 126, proof of Proposition 126.1): if `≿'₁` is at least as
impatient as `≿₁` and `(x, 1) ∼'₁ (y, 0)` then `(x, 1) ≿₁ (y, 0)`. The book says this
"follows"; the definition only speaks of pairs indifferent for `≿₁`, so the proof goes through
an agreement `z` with `(x, 1) ∼₁ (z, 0)` (it exists by continuity, connectedness and A2):
`(z, 0) ≿'₁ (x, 1) ∼'₁ (y, 0)`, hence `(z, 0) ≿₁ (y, 0)` (same ordering on `X × {0}`). -/
theorem claim_7_3_z2 [TopologicalSpace X] {G G' : AlternatingOffersGame X} {δ : ℝ}
    {u : Fin 2 → X → ℝ} {b : Fin 2 → X} (H : RubinsteinHyp G δ u b)
    (himp : IsAtLeastAsImpatient (G'.pref 0) (G.pref 0)) {x y : X}
    (h : Indifferent (G'.pref 0) (some (x, 1)) (some (y, 0))) :
    G.pref 0 (some (x, 1)) (some (y, 0)) := by
  have : PreconnectedSpace X := H.connected
  have hδ1 := H.delta_lt_one
  have hnn := u_nonneg hδ1 H.rep 0 x
  obtain ⟨z, hz⟩ : ∃ z, u 0 z = δ * u 0 x := by
    have hc : IsPreconnected (Set.range (u 0)) := isPreconnected_range (H.cont 0)
    have hmem : δ * u 0 x ∈ Set.Icc (u 0 (b 1)) (u 0 x) :=
      ⟨by rw [H.best1]; exact mul_nonneg H.delta_pos.le hnn, by nlinarith⟩
    obtain ⟨z, hz⟩ := hc.Icc_subset ⟨b 1, rfl⟩ ⟨x, rfl⟩ hmem
    exact ⟨z, hz⟩
  have hzx : Indifferent (G.pref 0) (some (x, 1)) (some (z, 0)) := by
    rw [indifferent_iff_of_represents (H.rep 0)]
    simp only [discVal_some, pow_one, pow_zero, one_mul, hz]
  have h1 : G'.pref 0 (some (z, 0)) (some (y, 0)) :=
    (G'.isBargainingPref 0).isPreference.trans _ _ _ (himp.2 x z hzx) h.1
  have h2 := (pref_zero_iff H.rep 0 z y).mp ((himp.1 z y).mp h1)
  rw [H.rep 0]
  simp only [discVal_some, pow_one, pow_zero, one_mul]
  linarith

/-- **Claim** (O&R, §7.3.2, p. 126, proof of Proposition 126.1), the strict form: if moreover
`x`, `y` are efficient, `(y, 1) ∼₂ (x, 0)` and `x ≠ x*`, then `(x, 1) ≻₁ (y, 0)` by A4
(indifference would make `(x, y)` a second solution of (122.2)). -/
theorem claim_7_3_z2_strict [TopologicalSpace X] {G G' : AlternatingOffersGame X} {δ : ℝ}
    {u : Fin 2 → X → ℝ} {b : Fin 2 → X} (H : RubinsteinHyp G δ u b) (hA4 : AssumptionA4 G)
    (himp : IsAtLeastAsImpatient (G'.pref 0) (G.pref 0)) {xstar ystar x y : X}
    (hp : IsRubinsteinPair G xstar ystar) (hx : IsEfficient G x) (hy : IsEfficient G y)
    (h2 : Indifferent (G.pref 1) (some (y, 1)) (some (x, 0)))
    (h : Indifferent (G'.pref 0) (some (x, 1)) (some (y, 0))) (hne : x ≠ xstar) :
    Strict (G.pref 0) (some (x, 1)) (some (y, 0)) := by
  refine ⟨claim_7_3_z2 H himp h, fun hyx => hne ?_⟩
  have hq : IsRubinsteinPair G x y := ⟨⟨claim_7_3_z2 H himp h, hyx⟩, h2, hx, hy⟩
  have e : (x, y) = (xstar, ystar) := hA4.unique (y₁ := (x, y)) hq hp
  exact congrArg Prod.fst e

/-- **Claim** (O&R, pp. 126-127, proof of Proposition 126.1), the intermediate value step: if
`x`, `y` are efficient with `(y, 1) ∼₂ (x, 0)` (so `(x, y) ∈ S`) and `(x, 1) ≿₁ (y, 0)`, then
there is a pair `(x̂, ŷ)` of efficient agreements solving (122.2) with `(x̂, 0) ≿₁ (x, 0)` (the
book's `x̂` on the frontier between `x` and `b¹`). Proof: `F(a) = φ(a) − δ φ(δ a)` is
continuous on `[u₁(x), u₁(b¹)]`, `F(u₁(x)) ≥ 0` and `F(u₁(b¹)) ≤ 0`. -/
theorem claim_7_3_z3 [TopologicalSpace X] {G : AlternatingOffersGame X} {δ : ℝ}
    {u : Fin 2 → X → ℝ} {b : Fin 2 → X} (H : RubinsteinHyp G δ u b) {x y : X}
    (hx : IsEfficient G x) (hy : IsEfficient G y)
    (h2 : Indifferent (G.pref 1) (some (y, 1)) (some (x, 0)))
    (h1 : G.pref 0 (some (x, 1)) (some (y, 0))) :
    ∃ xh yh, IsRubinsteinPair G xh yh ∧ G.pref 0 (some (xh, 0)) (some (x, 0)) := by
  obtain ⟨P1, P2, P3, -, P5, P6, -, -⟩ := H.frontier_props
  have hδ0 := H.delta_pos
  have hδ1 := H.delta_lt_one
  have hmemI : ∀ z, u 0 z ∈ Set.Icc 0 (u 0 (b 0)) := fun z =>
    ⟨u_nonneg hδ1 H.rep 0 z, (H.best 0).le H.rep z⟩
  have hδmem : ∀ a ∈ Set.Icc 0 (u 0 (b 0)), δ * a ∈ Set.Icc 0 (u 0 (b 0)) := fun a ha =>
    ⟨mul_nonneg hδ0.le ha.1, by nlinarith [ha.1, ha.2]⟩
  have e2 := indiff_one_zero H.rep h2
  have e1 : u 0 y ≤ δ * u 0 x := by
    have := (H.rep 0 _ _).mp h1
    simpa only [discVal_some, pow_one, pow_zero, one_mul] using this
  have hφx := frontierFn_eq H.a3 H.rep hx
  have hφy := frontierFn_eq H.a3 H.rep hy
  have hle : frontierFn G u (δ * u 0 x) ≤ frontierFn G u (u 0 y) :=
    P2.antitoneOn (hmemI y) (hδmem _ (hmemI x)) e1
  have hFc : ContinuousOn (fun a => frontierFn G u a - δ * frontierFn G u (δ * a))
      (Set.Icc 0 (u 0 (b 0))) :=
    P5.sub (continuousOn_const.mul (P5.comp (continuousOn_const.mul continuousOn_id)
      fun a ha => hδmem a ha))
  have hFx : 0 ≤ frontierFn G u (u 0 x) - δ * frontierFn G u (δ * u 0 x) := by
    rw [hφx, ← e2, ← hφy]
    nlinarith
  have hFB : frontierFn G u (u 0 (b 0)) - δ * frontierFn G u (δ * u 0 (b 0)) ≤ 0 := by
    rw [P6]
    have := (P3 (hδmem _ ⟨(hmemI x).1.trans (hmemI x).2, le_rfl⟩)).1
    nlinarith
  obtain ⟨a, ha, hFa⟩ := intermediate_value_Icc' (hmemI x).2
    (hFc.mono (Set.Icc_subset_Icc (hmemI x).1 le_rfl)) ⟨hFB, hFx⟩
  simp only at hFa
  have ha' : a ∈ Set.Icc 0 (u 0 (b 0)) := ⟨(hmemI x).1.trans ha.1, ha.2⟩
  obtain ⟨xh, hxh, hxa, hφxh⟩ := P1 a ha'
  obtain ⟨yh, hyh, hya, hφyh⟩ := P1 (δ * a) (hδmem a ha')
  refine ⟨xh, yh, ⟨?_, ?_, hxh, hyh⟩, ?_⟩
  · rw [indifferent_iff_of_represents (H.rep 0)]
    simp only [discVal_some, pow_one, pow_zero, one_mul]
    rw [hxa, hya]
  · rw [indifferent_iff_of_represents (H.rep 1)]
    simp only [discVal_some, pow_one, pow_zero, one_mul]
    rw [← hφxh, ← hφyh]
    linarith
  · rw [pref_zero_iff H.rep, hxa]
    exact ha.1

/-- **Proposition 126.1** (O&R, p. 126). Let `⟨X, (≿ᵢ)⟩` and `⟨X, (≿'ᵢ)⟩` be bargaining games of
alternating offers, `≿'₁` at least as impatient as `≿₁` and `≿'₂ = ≿₂`; let `⟨X, (≿ᵢ)⟩` satisfy
the hypotheses of Proposition 122.1 (`RubinsteinHyp` and A4) with `(x*, y*)` the solution of
(122.2), and let `(x', y')` be a pair of efficient agreements solving (122.2) for `⟨X, (≿'ᵢ)⟩`.
Then `(x*, 0) ≿₁ (x', 0)`: the more impatient player 1 is (weakly) worse off. -/
theorem proposition_126_1 [TopologicalSpace X] {G G' : AlternatingOffersGame X} {δ : ℝ}
    {u : Fin 2 → X → ℝ} {b : Fin 2 → X} (H : RubinsteinHyp G δ u b) (hA4 : AssumptionA4 G)
    (himp : IsAtLeastAsImpatient (G'.pref 0) (G.pref 0))
    (h2 : ∀ a c, G'.pref 1 a c ↔ G.pref 1 a c) {xstar ystar x' y' : X}
    (hp : IsRubinsteinPair G xstar ystar) (hp' : IsRubinsteinPair G' x' y') :
    G.pref 0 (some (xstar, 0)) (some (x', 0)) := by
  have hag : ∀ i (x y : X), G'.pref i (some (x, 0)) (some (y, 0)) ↔
      G.pref i (some (x, 0)) (some (y, 0)) := fun i x y => by
    rcases fin_two_cases i with rfl | rfl
    · exact himp.1 x y
    · exact h2 _ _
  have hx' := (isEfficient_iff_of_agree hag x').mp hp'.2.2.1
  have hy' := (isEfficient_iff_of_agree hag y').mp hp'.2.2.2
  have hS : Indifferent (G.pref 1) (some (y', 1)) (some (x', 0)) :=
    ⟨(h2 _ _).mp hp'.2.1.1, (h2 _ _).mp hp'.2.1.2⟩
  obtain ⟨xh, yh, hph, hle⟩ := claim_7_3_z3 H hx' hy' hS (claim_7_3_z2 H himp hp'.1)
  have e : (xh, yh) = (xstar, ystar) := hA4.unique (y₁ := (xh, yh)) hph hp
  have ex : xh = xstar := congrArg Prod.fst e
  rw [← ex]
  exact hle

/-- **Proposition 126.1** (O&R, p. 126), in terms of equilibrium outcomes: if both games
satisfy the hypotheses of Proposition 122.1, `≿'₁` is at least as impatient as `≿₁` and
`≿'₂ = ≿₂`, then with `x*` the agreement reached in every SPE of `⟨X, (≿ᵢ)⟩` and `x'` the
agreement reached in every SPE of `⟨X, (≿'ᵢ)⟩`, `(x*, 0) ≿₁ (x', 0)`. -/
theorem proposition_126_1_spe [TopologicalSpace X] [Nontrivial X] [PreconnectedSpace X]
    {G G' : AlternatingOffersGame X} {δ δ' : ℝ} {u u' : Fin 2 → X → ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i))
    (hcont : ∀ i, Continuous (u i)) (hA2 : AssumptionA2 G) (hA3 : AssumptionA3 G)
    (hA4 : AssumptionA4 G) (hFA : FrontierAttains G)
    (hδ0' : 0 < δ') (hδ1' : δ' < 1) (hrep' : ∀ i, IsDiscountedRepD δ' (u' i) (G'.pref i))
    (hcont' : ∀ i, Continuous (u' i)) (hA2' : AssumptionA2 G') (hA3' : AssumptionA3 G')
    (hA4' : AssumptionA4 G') (hFA' : FrontierAttains G')
    (himp : IsAtLeastAsImpatient (G'.pref 0) (G.pref 0))
    (h2 : ∀ a c, G'.pref 1 a c ↔ G.pref 1 a c) :
    ∃ xstar x' : X,
      (∀ s, G.toExtensiveGame.IsSubgamePerfect s →
        agreementOf ((altOffersForm X).outcome s).1 = some (xstar, 0)) ∧
      (∀ s, G'.toExtensiveGame.IsSubgamePerfect s →
        agreementOf ((altOffersForm X).outcome s).1 = some (x', 0)) ∧
      G.pref 0 (some (xstar, 0)) (some (x', 0)) := by
  have hA4c := hA4
  have hA4c' := hA4'
  obtain ⟨⟨xstar, ystar⟩, hp, -⟩ := hA4c
  obtain ⟨⟨x', y'⟩, hp', -⟩ := hA4c'
  obtain ⟨b, H⟩ := rubinsteinHyp_of_assumptions hδ0 hδ1 hrep hcont hA2 hA3 hFA
  exact ⟨xstar, x',
    fun s hs => (claim_7_3_u hδ0 hδ1 hrep hcont hA2 hA3 hA4 hFA hp hs).1,
    fun s hs => (claim_7_3_u hδ0' hδ1' hrep' hcont' hA2' hA3' hA4' hFA' hp' hs).1,
    proposition_126_1 H hA4 himp h2 hp hp'⟩

/-- A concrete instance of the hypotheses of Proposition 126.1 (Example 125.1): the linear
split-the-pie games with discount factors `δ` and `δ'`, `δ'₁ ≤ δ₁`, `δ'₂ = δ₂`. The conclusion
is `a*(δ') ≤ a*(δ)`, in line with `claim_7_3_x`. -/
theorem proposition_126_1_example_125_1 {δ δ' : Fin 2 → ℝ} (hδ0 : ∀ i, 0 < δ i)
    (hδ1 : ∀ i, δ i < 1) (hδ0' : ∀ i, 0 < δ' i) (hδ1' : ∀ i, δ' i < 1) (h0 : δ' 0 ≤ δ 0)
    (h1 : δ' 1 = δ 1) :
    (∃ u b, RubinsteinHyp (linPieGame δ hδ0 hδ1) (δ 0) u b) ∧
      AssumptionA4 (linPieGame δ hδ0 hδ1) ∧
      IsAtLeastAsImpatient ((linPieGame δ' hδ0' hδ1').pref 0)
        ((linPieGame δ hδ0 hδ1).pref 0) ∧
      (∀ a c, (linPieGame δ' hδ0' hδ1').pref 1 a c ↔ (linPieGame δ hδ0 hδ1).pref 1 a c) ∧
      IsRubinsteinPair (linPieGame δ hδ0 hδ1) (ex125x δ) (ex125y δ) ∧
      IsRubinsteinPair (linPieGame δ' hδ0' hδ1') (ex125x δ') (ex125y δ') ∧
      (linPieGame δ hδ0 hδ1).pref 0 (some (ex125x δ, 0)) (some (ex125x δ', 0)) ∧
      ex125a δ' ≤ ex125a δ := by
  obtain ⟨u, hrep, hcont⟩ := splitThePieGame_commonRep δ (fun _ => id) hδ0 hδ1
    (fun _ => strictMono_id.strictMonoOn _) (fun _ => continuous_id.continuousOn) (fun _ => rfl)
  have H : RubinsteinHyp (linPieGame δ hδ0 hδ1) (δ 0) u (fun i => pieOf i 1) :=
    splitThePie_rubinsteinHyp (linPieGame_isSplitThePiePref hδ0 hδ1) (hδ0 0) (hδ1 0) hrep hcont
  have E := example_125_1 hδ0 hδ1
  have E' := example_125_1 hδ0' hδ1'
  have himp := isAtLeastAsImpatient_linPieGame hδ0 hδ1 hδ0' hδ1' h0
  have h2 : ∀ a c, (linPieGame δ' hδ0' hδ1').pref 1 a c ↔ (linPieGame δ hδ0 hδ1).pref 1 a c :=
    fun a c => by rw [linPieGame_rep hδ0' hδ1' 1, linPieGame_rep hδ0 hδ1 1, h1]
  have hP := proposition_126_1 H E.2.2.2.2.2.2.2.1 himp h2 E.2.2.1 E'.2.2.1
  refine ⟨⟨u, _, H⟩, E.2.2.2.2.2.2.2.1, himp, h2, E.2.2.1, E'.2.2.1, hP, ?_⟩
  obtain ⟨-, -, ha0, ha1, -⟩ := ex125_eqs hδ0 hδ1
  obtain ⟨-, -, ha0', ha1', -⟩ := ex125_eqs hδ0' hδ1'
  have := (linPieGame_rep hδ0 hδ1 0 _ _).mp hP
  simp only [discVal_some, pow_zero, one_mul, pieShare, ex125x, (pieOf_zero_apply ha0.le ha1.le).1,
    (pieOf_zero_apply ha0'.le ha1'.le).1] at this
  exact this

/-! ### A non-stationary subgame perfect equilibrium -/

open Classical in
/-- The profile of Proposition 122.1 modified at a single history: at the start player 2
rejects the proposal `yb` (all other responses and all proposals as in `rubinsteinProfile`). -/
noncomputable def tieProfile [TopologicalSpace X] (G : AlternatingOffersGame X)
    (xstar ystar yb : X) : Profile (altOffersForm X).Strategy :=
  altProfile (fun h => eqProposal xstar ystar (h.length / 2))
    (fun h => if h = [Sum.inl yb] then false else rubinsteinResp G xstar ystar h)

theorem tieProfile_act_rounds [TopologicalSpace X] (G : AlternatingOffersGame X)
    (xstar ystar yb : X) (xs : List X) (hn : (altOffersForm X).IsNonterminal (rounds xs)) :
    (altOffersForm X).act (tieProfile G xstar ystar yb) (rounds xs) hn =
      Sum.inl (eqProposal xstar ystar xs.length) := by
  rw [tieProfile, act_altProfile, altChoice_rounds]
  simp

open Classical in
theorem tieProfile_act_propose [TopologicalSpace X] (G : AlternatingOffersGame X)
    (xstar ystar yb : X) (xs : List X) (y : X)
    (hn : (altOffersForm X).IsNonterminal (rounds xs ++ [Sum.inl y])) :
    (altOffersForm X).act (tieProfile G xstar ystar yb) (rounds xs ++ [Sum.inl y]) hn =
      Sum.inr (decide (¬(xs = [] ∧ y = yb) ∧ G.pref (responderAt xs.length) (some (y, 0))
        (some (eqProposal xstar ystar xs.length, 0)))) := by
  have key : rubinsteinResp G xstar ystar (rounds xs ++ [Sum.inl y]) =
      decide (G.pref (responderAt xs.length) (some (y, 0))
        (some (eqProposal xstar ystar xs.length, 0))) := by
    have := rubinsteinProfile_act_propose G xstar ystar xs y hn
    rw [rubinsteinProfile, act_altProfile, altChoice_propose] at this
    exact Sum.inr.inj this
  have hh : rounds xs ++ [Sum.inl y] = [Sum.inl yb] ↔ xs = [] ∧ y = yb := by
    constructor
    · intro e
      have hl := congrArg List.length e
      simp only [List.length_append, length_rounds, List.length_cons, List.length_nil] at hl
      have hxs : xs = [] := List.length_eq_zero_iff.mp (by omega)
      subst hxs
      simp only [rounds_nil, List.nil_append, List.cons.injEq, Sum.inl.injEq, and_true] at e
      exact ⟨rfl, e⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  rw [tieProfile, act_altProfile, altChoice_propose]
  congr 1
  split_ifs with he
  · have hc := hh.mp he
    simp [hc]
  · rw [key, decide_eq_decide]
    exact ⟨fun h => ⟨fun c => he (hh.mpr c), h⟩, fun h => h.2⟩

/-- Breaking the responder's tie between `yb` and `x*` differently at the start keeps subgame
perfection: if `(yb, 0) ∼₂ (x*, 0)` and `yb ≠ x*`, `tieProfile` is a subgame perfect
equilibrium (A3 and a pair solving (122.2) suffice, as for `rubinsteinProfile`). -/
theorem tieProfile_isSubgamePerfect [TopologicalSpace X] {G : AlternatingOffersGame X}
    (hA3 : AssumptionA3 G) {xstar ystar yb : X} (hp : IsRubinsteinPair G xstar ystar)
    (hyb : yb ≠ xstar) (hind : Indifferent (G.pref 1) (some (yb, 0)) (some (xstar, 0))) :
    G.toExtensiveGame.IsSubgamePerfect (tieProfile G xstar ystar yb) := by
  classical
  have : Nonempty X := ⟨xstar⟩
  have e0 : eqProposal xstar ystar 0 = xstar := by simp [eqProposal]
  have r0 : responderAt 0 = 1 := by simp [responderAt]
  refine isSubgamePerfect_of_cells G _
    (fun xs y => ¬(xs = [] ∧ y = yb) ∧ G.pref (responderAt xs.length) (some (y, 0))
      (some (eqProposal xstar ystar xs.length, 0)))
    (fun xs => (eqProposal xstar ystar xs.length, xs.length)) (fun xs y => ?_) (fun xs => ?_)
    (fun xs y => ?_) (fun xs y hR => ?_) (fun xs y hR => ?_)
  · rw [tieProfile_act_propose, Sum.inr.injEq, decide_eq_decide]
  · refine cell_rounds_of_acts _ xs _ (tieProfile_act_rounds G xstar ystar yb xs _) ?_
    rw [tieProfile_act_propose, Sum.inr.injEq, decide_eq_true_eq]
    refine ⟨fun c => ?_, (G.isBargainingPref _).isPreference.refl _⟩
    obtain ⟨rfl, hc⟩ := c
    rw [List.length_nil, e0] at hc
    exact hyb hc.symm
  · obtain ⟨h1, h2⟩ := claim_7_3_f2 hA3 hp xs.length
    simp only [List.length_append, List.length_singleton]
    split_ifs with hR
    · exact h1 y hR.2
    · exact h2
  · simp only [List.length_append, List.length_singleton]
    exact (claim_7_3_f hp xs.length y).mpr hR.2
  · simp only [List.length_append, List.length_singleton]
    have hr := (G.isBargainingPref (responderAt xs.length)).isPreference
    by_cases hc : xs = [] ∧ y = yb
    · obtain ⟨rfl, rfl⟩ := hc
      have hR1 := (hp.responder 0).1
      simp only [List.length_nil, zero_add] at hR1 ⊢
      rw [e0, r0] at hR1
      rw [r0]
      exact (G.isBargainingPref 1).isPreference.trans _ _ _ hR1 hind.2
    · have hnp : ¬G.pref (responderAt xs.length) (some (y, 0))
          (some (eqProposal xstar ystar xs.length, 0)) := fun h => hR ⟨hc, h⟩
      rcases hr.complete (some (eqProposal xstar ystar (xs.length + 1), xs.length + 1))
        (some (y, xs.length)) with h | h
      · exact h
      · exact absurd ((claim_7_3_f hp xs.length y).mp h) hnp

/-- `tieProfile` is not stationary: player 2 rejects `yb` at the start but accepts it after two
rejected proposals. -/
theorem tieProfile_not_isStationary [TopologicalSpace X] {G : AlternatingOffersGame X}
    {xstar ystar yb : X} (hind : Indifferent (G.pref 1) (some (yb, 0)) (some (xstar, 0))) :
    ¬IsStationaryProfile (tieProfile G xstar ystar yb) := by
  intro hst
  have h := (hst [] [yb, yb] (by simp)).2 yb
  rw [tieProfile_act_propose, tieProfile_act_propose, Sum.inr.injEq] at h
  have e2 : eqProposal xstar ystar [yb, yb].length = xstar := by simp [eqProposal]
  have r2 : responderAt [yb, yb].length = 1 := by simp [responderAt]
  rw [e2, r2] at h
  simp only [List.length_nil, and_true, not_true_eq_false, false_and, decide_false,
    List.cons_ne_nil, false_and, not_false_eq_true, true_and] at h
  exact absurd hind.1 (by simpa using h.symm)

/-- Split-the-pie with free disposal: the triangle `{(a, c) : a, c ≥ 0, a + c ≤ 1}`. -/
def triSet : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

theorem triSet_nonneg (i : Fin 2) (p : triSet) : 0 ≤ coordU triSet i p := by
  obtain ⟨h0, h1, -⟩ := p.2
  rcases fin_two_cases i with rfl | rfl
  · rw [coordU_zero]
    exact h0
  · rw [coordU_one]
    exact h1

/-- The game on the triangle with `δ₁ = δ₂ = 1/2` and preferences `(1/2)ᵗ xᵢ`. -/
noncomputable def triGame : AlternatingOffersGame triSet :=
  coordGame triSet (fun _ => 1 / 2) (fun _ => by norm_num) (fun _ => by norm_num) triSet_nonneg

theorem triGame_rep (i : Fin 2) :
    IsDiscountedRepD (1 / 2) (coordU triSet i) (triGame.pref i) :=
  coordGame_rep _ _ _ _ _ i

theorem triGame_isEfficient_iff (x : triSet) : IsEfficient triGame x ↔ x.1.1 + x.1.2 = 1 := by
  obtain ⟨h0, h1, h2⟩ := x.2
  rw [isEfficient_iff triGame_rep]
  constructor
  · intro h
    by_contra hne
    have hlt : x.1.1 + x.1.2 < 1 := lt_of_le_of_ne h2 hne
    refine h ⟨⟨(x.1.1 + (1 - x.1.1 - x.1.2) / 2, x.1.2 + (1 - x.1.1 - x.1.2) / 2),
      by linarith, by linarith, by linarith⟩, fun i => ?_⟩
    rcases fin_two_cases i with rfl | rfl
    · rw [coordU_zero, coordU_zero]
      simp only
      linarith
    · rw [coordU_one, coordU_one]
      simp only
      linarith
  · rintro hx ⟨y, hy⟩
    have hy0 := hy 0
    have hy1 := hy 1
    rw [coordU_zero, coordU_zero] at hy0
    rw [coordU_one, coordU_one] at hy1
    obtain ⟨-, -, hy2⟩ := y.2
    linarith

theorem triGame_assumptionA1 : AssumptionA1 triGame := by
  intro x y hxy h
  have h0 := (indifferent_iff_of_represents (triGame_rep 0) _ _).mp (h 0)
  have h1 := (indifferent_iff_of_represents (triGame_rep 1) _ _).mp (h 1)
  simp only [discVal_some, pow_zero, one_mul, coordU_zero, coordU_one] at h0 h1
  exact hxy (Subtype.ext (Prod.ext h0 h1))

theorem triGame_assumptionA2 : AssumptionA2 triGame := by
  intro i
  rcases fin_two_cases i with rfl | rfl
  · refine ⟨⟨(1, 0), by norm_num [triSet]⟩, fun x => ?_, fun j hj => ?_⟩
    · obtain ⟨-, h1, h2⟩ := x.2
      rw [pref_zero_iff triGame_rep, coordU_zero, coordU_zero]
      simp only
      linarith
    · rcases fin_two_cases j with rfl | rfl
      · exact absurd rfl hj
      · rw [indifferent_iff_of_represents (triGame_rep 1),
          indifferent_iff_of_represents (triGame_rep 1)]
        simp [coordU_one]
  · refine ⟨⟨(0, 1), by norm_num [triSet]⟩, fun x => ?_, fun j hj => ?_⟩
    · obtain ⟨h0, -, h2⟩ := x.2
      rw [pref_zero_iff triGame_rep, coordU_one, coordU_one]
      simp only
      linarith
    · rcases fin_two_cases j with rfl | rfl
      · rw [indifferent_iff_of_represents (triGame_rep 0),
          indifferent_iff_of_represents (triGame_rep 0)]
        simp [coordU_zero]
      · exact absurd rfl hj

theorem triGame_assumptionA3 : AssumptionA3 triGame := by
  intro x hx y hyx h
  rw [triGame_isEfficient_iff] at hx
  have h0 := (pref_zero_iff triGame_rep 0 y x).mp (h 0)
  have h1 := (pref_zero_iff triGame_rep 1 y x).mp (h 1)
  rw [coordU_zero, coordU_zero] at h0
  rw [coordU_one, coordU_one] at h1
  obtain ⟨-, -, hy⟩ := y.2
  exact hyx (Subtype.ext (Prod.ext (by linarith) (by linarith)))

theorem triGame_assumptionA4 : AssumptionA4 triGame := by
  have hfront : ∀ x : triSet, IsEfficient triGame x ↔
      x.1.1 ∈ Set.Icc 0 1 ∧ x.1.2 = 1 - x.1.1 := fun x => by
    rw [triGame_isEfficient_iff]
    obtain ⟨h0, h1, -⟩ := x.2
    constructor
    · intro h
      exact ⟨⟨h0, by linarith⟩, by linarith⟩
    · rintro ⟨-, h⟩
      linarith
  exact claim_7_3_d (S := triSet) (δ := fun _ => 1 / 2) (fun _ => by norm_num)
    (fun _ => by norm_num) triSet_nonneg (g := fun a => 1 - a) (c := 1) one_pos
    (fun a _ b _ hab => by simp only; linarith)
    ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => by simp only [smul_eq_mul]; nlinarith⟩
    (by fun_prop) (by norm_num) hfront (fun a ha => ⟨ha.1, by linarith [ha.2], by linarith⟩)

theorem triGame_frontierAttains : FrontierAttains triGame := by
  intro i z
  obtain ⟨h0, h1, h2⟩ := z.2
  rcases fin_two_cases i with rfl | rfl
  · refine ⟨⟨(z.1.1, 1 - z.1.1), h0, by linarith, by linarith⟩,
      (triGame_isEfficient_iff _).mpr (by simp), ?_⟩
    rw [indifferent_iff_of_represents (triGame_rep 0)]
    simp [coordU_zero]
  · refine ⟨⟨(1 - z.1.2, z.1.2), by linarith, h1, by linarith⟩,
      (triGame_isEfficient_iff _).mpr (by simp), ?_⟩
    rw [indifferent_iff_of_represents (triGame_rep 1)]
    simp [coordU_one]

theorem convex_triSet : Convex ℝ triSet := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0, hx1, hx2⟩ := hx
  obtain ⟨hy0, hy1, hy2⟩ := hy
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  · nlinarith [mul_nonneg ha hx0, mul_nonneg hb hy0]
  · nlinarith [mul_nonneg ha hx1, mul_nonneg hb hy1]
  · nlinarith [mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb]

/-- `x* = (2/3, 1/3)` in the triangle game. -/
noncomputable def triX : triSet := ⟨(2 / 3, 1 / 3), by norm_num [triSet]⟩

/-- `y* = (1/3, 2/3)` in the triangle game. -/
noncomputable def triY : triSet := ⟨(1 / 3, 2 / 3), by norm_num [triSet]⟩

/-- The inefficient agreement `(0, 1/3)`, which player 2 finds as good as `x*`. -/
noncomputable def triB : triSet := ⟨(0, 1 / 3), by norm_num [triSet]⟩

theorem triGame_isRubinsteinPair : IsRubinsteinPair triGame triX triY := by
  refine ⟨?_, ?_, (triGame_isEfficient_iff _).mpr ?_, (triGame_isEfficient_iff _).mpr ?_⟩
  · rw [indifferent_iff_of_represents (triGame_rep 0)]
    simp only [discVal_some, coordU_zero, triX, triY]
    norm_num
  · rw [indifferent_iff_of_represents (triGame_rep 1)]
    simp only [discVal_some, coordU_one, triX, triY]
    norm_num
  · simp only [triX]
    norm_num
  · simp only [triY]
    norm_num

/-- **Claim 7.3.v as printed is false** (O&R, §7.3.2, p. 126): "the subgame perfect equilibrium
strategies are stationary" fails for some SPE, even under all hypotheses of Proposition 122.1.
In split-the-pie with free disposal (`triGame`: the triangle `a, c ≥ 0`, `a + c ≤ 1`, preferences
`(1/2)ᵗ xᵢ`), which satisfies the representation, continuity, A1-A4, the frontier hypothesis
and has two distinct agreements, `tieProfile` is a non-stationary SPE: player 2 rejects the
inefficient `(0, 1/3)`, which he finds as good as `x* = (2/3, 1/3)`, at the start, and accepts it
later. Stationarity holds only essentially (`claim_7_3_v`), or when every agreement is efficient
(`claim_7_3_v_unique`). -/
theorem claim_7_3_v_printed_false :
    (∀ i, IsDiscountedRepD (1 / 2) (coordU triSet i) (triGame.pref i)) ∧
      (∀ i, Continuous (coordU triSet i)) ∧ AssumptionA1 triGame ∧ AssumptionA2 triGame ∧
      AssumptionA3 triGame ∧ AssumptionA4 triGame ∧ FrontierAttains triGame ∧
      Nontrivial triSet ∧ PreconnectedSpace triSet ∧
      IsRubinsteinPair triGame triX triY ∧ ¬IsEfficient triGame triB ∧
      ∃ s : Profile (altOffersForm triSet).Strategy,
        triGame.toExtensiveGame.IsSubgamePerfect s ∧ ¬IsStationaryProfile s := by
  have hind : Indifferent (triGame.pref 1) (some (triB, 0)) (some (triX, 0)) := by
    rw [indifferent_iff_of_represents (triGame_rep 1)]
    simp only [discVal_some, coordU_one, triX, triB]
  have hne : triB ≠ triX := fun e => by
    have := congrArg (fun p : triSet => p.1.1) e
    simp only [triB, triX] at this
    norm_num at this
  refine ⟨triGame_rep, continuous_coordU triSet, triGame_assumptionA1, triGame_assumptionA2,
    triGame_assumptionA3, triGame_assumptionA4, triGame_frontierAttains, ⟨⟨triB, triX, hne⟩⟩,
    isPreconnected_iff_preconnectedSpace.mp convex_triSet.isPreconnected,
    triGame_isRubinsteinPair, ?_, tieProfile triGame triX triY triB,
    tieProfile_isSubgamePerfect triGame_assumptionA3 triGame_isRubinsteinPair hne hind,
    tieProfile_not_isStationary hind⟩
  rw [triGame_isEfficient_iff]
  simp only [triB]
  norm_num

end OR.BargainingGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The importance of the procedure (O&R §7.4.1-7.4.2, pp. 127-128)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 7, §7.4.1 "The Importance of the
Procedure" and §7.4.2 "Variants that Eliminate a Key Feature of the Model".

* **Exercise 127.1** (one proposer): `oneProposerForm`, `oneProposerGame` (player 1 makes every
  offer); `exercise_127_1_exists` (player 1 proposing `b¹`, player 2 accepting everything, is an
  SPE), `exercise_127_1_unique`, `exercise_127_1` (every SPE: immediate agreement on `b¹`;
  unique up to player 2's responses to proposals he finds indifferent to `D`). Proved under the
  standing hypotheses `RubinsteinHyp` of Proposition 122.1 (a continuous `δᵗ uᵢ` representation).
* **Simultaneous proposals** (claim, p. 127): `simProposalForm`, `simProposalGame` in project 05's
  `SimultaneousGameForm`, "compatible" read as "equal" (the book does not define it);
  `claim_7_4_d` (every agreement, in particular every efficient one, is an SPE outcome),
  `claim_7_4_d_efficient`.
* **Exercise 128.1** (pie divisible in units `ε = 1/m`, `Γ(ε)` = `gridGame`):
  `exercise_128_1_a` and `exercise_128_1_b` with the explicit threshold `δ ≥ 1 − ε` (every
  `(x, 0)`, resp. every outcome in `(X × T) ∪ {D}`, is an SPE outcome; [b] via first-deviator
  punishments `gridDevProfile`); `exercise_128_1_c_bounds` (if `ε < (1 − δ)²` every SPE agrees at
  once, each share within `ε/(1 − δ²)` of `Γ(0)`'s) and `exercise_128_1_c` (the `ε̄`-`η` form,
  `Γ(0)` = `linPieGame`, Example 125.1).

The verbal claims of §7.4.1-7.4.2 (the procedure matters; almost symmetric treatment; the key
feature; the dependence on the richness of `X`) are listed in the source map.
-/

namespace OR.BargainingGames

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation

variable {X : Type*}

/-! ### §7.4.1: only player 1 makes offers (Exercise 127.1) -/

/-- The game form of the variant of O&R Exercise 127.1 (p. 127) in which player 1 makes all the
offers: the histories are those of the bargaining game of alternating offers (types I-IV,
`altOffersForm`), but player 1 (`0`) moves after every history of type I and player 2 (`1`)
after every history of type II. -/
def oneProposerForm (X : Type*) : ExtensiveGameForm (Fin 2) (X ⊕ Bool) where
  H := (altOffersForm X).H
  nil_mem := (altOffersForm X).nil_mem
  mem_of_append_mem := (altOffersForm X).mem_of_append_mem
  player h := if Even h.length then 0 else 1

theorem oneProposerForm_player_rounds (xs : List X) :
    (oneProposerForm X).player (rounds xs) = 0 := by
  simp [oneProposerForm]

theorem oneProposerForm_player_propose (xs : List X) (y : X) :
    (oneProposerForm X).player (rounds xs ++ [Sum.inl y]) = 1 := by
  simp [oneProposerForm]

/-- The extensive game of Exercise 127.1: the preferences `≿ᵢ` over `(X × T) ∪ {D}` of a
bargaining game of alternating offers `G`, with player 1 making every proposal. -/
def oneProposerGame [TopologicalSpace X] (G : AlternatingOffersGame X) :
    ExtensiveGame (Fin 2) (X ⊕ Bool) where
  form := oneProposerForm X
  pref i := consequencePref (fun z : (oneProposerForm X).Terminal => agreementOf z.1) (G.pref i)
  isPreference i := (claim_2_1_b _ (G.isBargainingPref i).isPreference).1

/-- A profile of the one-proposer game read as a profile of the game form of alternating offers
with the same actions after every history (the two forms have the same histories). Every
outcome computation for `altOffersForm` applies to it (`outcomeFrom_toAltProfile`). -/
def toAltProfile (s : Profile (oneProposerForm X).Strategy) :
    Profile (altOffersForm X).Strategy :=
  fun _ g => ⟨(oneProposerForm X).act s g.1 g.2.1, (oneProposerForm X).act_mem s g.1 g.2.1⟩

theorem act_toAltProfile (s : Profile (oneProposerForm X).Strategy) (h : List (X ⊕ Bool))
    (hh : (altOffersForm X).IsNonterminal h) :
    (altOffersForm X).act (toAltProfile s) h hh = (oneProposerForm X).act s h hh :=
  rfl

/-- The two forms have the same histories, so a profile reaches the same terminal history from
every history in both. -/
theorem outcomeFrom_toAltProfile (s : Profile (oneProposerForm X).Strategy) (h : List (X ⊕ Bool))
    (hh : h ∈ (oneProposerForm X).H) :
    ((oneProposerForm X).outcomeFrom s h hh).1 =
      ((altOffersForm X).outcomeFrom (toAltProfile s) h hh).1 :=
  rfl

/-- Condition C1 makes every infinite history weakly worst in the one-proposer game, so the one
deviation property holds (as in Exercise 123.1). -/
theorem oneProposerGame_infiniteHistoriesWorst [TopologicalSpace X]
    (G : AlternatingOffersGame X) : InfiniteHistoriesWorst (oneProposerGame G) := by
  intro i z w x hx
  change G.pref i (agreementOf w.1) (agreementOf z.1)
  rw [hx, agreementOf_inr]
  rcases agreementOf w.1 with _ | ⟨y, k⟩
  · exact (G.isBargainingPref i).isPreference.refl _
  · exact (G.isBargainingPref i).agree_pref_disagree y k

/-- In a subgame perfect equilibrium of the one-proposer game, player 1 cannot gain by proposing
`y` after a history of type I. -/
theorem oneProposer_spe_propose_pref [TopologicalSpace X] {G : AlternatingOffersGame X}
    {s : Profile (oneProposerForm X).Strategy} (hs : (oneProposerGame G).IsSubgamePerfect s)
    (xs : List X) (y : X) :
    G.pref 0 (cellFrom (toAltProfile s) (rounds xs) (rounds_mem xs))
      (cellFrom (toAltProfile s) (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y)) := by
  have h := hs.noProfitableOneDeviation (rounds xs) (isNonterminal_rounds_of xs y) (Sum.inl y)
    (rounds_propose_mem xs y)
  have hp : (oneProposerGame G).form.player (rounds xs) = 0 := oneProposerForm_player_rounds xs
  rw [hp] at h
  exact h

/-- In a subgame perfect equilibrium of the one-proposer game, player 2 cannot gain by changing
his response to a proposal. -/
theorem oneProposer_spe_respond_pref [TopologicalSpace X] {G : AlternatingOffersGame X}
    {s : Profile (oneProposerForm X).Strategy} (hs : (oneProposerGame G).IsSubgamePerfect s)
    (xs : List X) (y : X) (b : Bool) :
    G.pref 1 (cellFrom (toAltProfile s) (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y))
      (cellFrom (toAltProfile s) (rounds xs ++ [Sum.inl y, Sum.inr b])
        (rounds_respond_mem xs y b)) := by
  have hm : rounds xs ++ [Sum.inl y] ++ [Sum.inr b] ∈ (altOffersForm X).H := by
    simpa using rounds_respond_mem xs y b
  have h := hs.noProfitableOneDeviation (rounds xs ++ [Sum.inl y])
    (isNonterminal_rounds_propose xs y) (Sum.inr b) hm
  have hp : (oneProposerGame G).form.player (rounds xs ++ [Sum.inl y]) = 1 :=
    oneProposerForm_player_propose xs y
  rw [hp] at h
  have e : cellFrom (toAltProfile s) (rounds xs ++ [Sum.inl y] ++ [Sum.inr b]) hm =
      cellFrom (toAltProfile s) (rounds xs ++ [Sum.inl y, Sum.inr b])
        (rounds_respond_mem xs y b) :=
    cellFrom_congr _ (by simp) _ _
  rw [← e]
  exact h

open Classical in
/-- A sufficient condition for subgame perfection in the one-proposer game: player 2's rule is
`R`, the member of `(X × T) ∪ {D}` reached from every history of type I is `V`, and no one-shot
deviation pays in terms of `V` (by the one deviation property). -/
theorem oneProposer_isSubgamePerfect_of_cells [TopologicalSpace X] [Nonempty X]
    (G : AlternatingOffersGame X) (s : Profile (oneProposerForm X).Strategy)
    (R : List X → X → Prop) (V : List X → Option (X × ℕ))
    (hR : ∀ xs y, (oneProposerForm X).act s (rounds xs ++ [Sum.inl y])
      (isNonterminal_rounds_propose xs y) = Sum.inr (decide (R xs y)))
    (hV : ∀ xs, cellFrom (toAltProfile s) (rounds xs) (rounds_mem xs) = V xs)
    (hP : ∀ xs y, G.pref 0 (V xs) (if R xs y then some (y, xs.length) else V (xs ++ [y])))
    (hA : ∀ xs y, R xs y → G.pref 1 (some (y, xs.length)) (V (xs ++ [y])))
    (hB : ∀ xs y, ¬R xs y → G.pref 1 (V (xs ++ [y])) (some (y, xs.length))) :
    (oneProposerGame G).IsSubgamePerfect s := by
  have hcell : ∀ xs y, cellFrom (toAltProfile s) (rounds xs ++ [Sum.inl y])
      (rounds_propose_mem xs y) = if R xs y then some (y, xs.length) else V (xs ++ [y]) := by
    intro xs y
    rcases cellFrom_propose_cases (toAltProfile s) xs y with ⟨hacc, h⟩ | ⟨hrej, h⟩
    · rw [act_toAltProfile, hR, Sum.inr.injEq, decide_eq_true_iff] at hacc
      rw [h]
      simp only [hacc, ↓reduceIte]
    · rw [act_toAltProfile, hR, Sum.inr.injEq, decide_eq_false_iff_not] at hrej
      rw [h, hV]
      simp only [hrej, ↓reduceIte]
  refine (isSubgamePerfect_iff_noProfitableOneDeviation_of_infiniteHistoriesWorst _
    (oneProposerGame_infiniteHistoriesWorst G) s).mpr ?_
  intro h hh a ha
  rcases (isNonterminal_iff h).mp hh with ⟨xs, rfl⟩ | ⟨xs, y, rfl⟩
  · obtain ⟨y, rfl⟩ : ∃ y, a = Sum.inl y := by
      have : a ∈ (altOffersForm X).actionSet (rounds xs) := ha
      rw [actionSet_rounds] at this
      obtain ⟨y, hy⟩ := this
      exact ⟨y, hy.symm⟩
    change G.pref ((oneProposerForm X).player (rounds xs))
      (cellFrom (toAltProfile s) (rounds xs) (rounds_mem xs))
      (cellFrom (toAltProfile s) (rounds xs ++ [Sum.inl y]) ha)
    rw [oneProposerForm_player_rounds, hV, hcell]
    exact hP xs y
  · obtain ⟨b, rfl⟩ : ∃ b, a = Sum.inr b := by
      have : a ∈ (altOffersForm X).actionSet (rounds xs ++ [Sum.inl y]) := ha
      rw [actionSet_rounds_propose] at this
      obtain ⟨b, hb⟩ := this
      exact ⟨b, hb.symm⟩
    change G.pref ((oneProposerForm X).player (rounds xs ++ [Sum.inl y]))
      (cellFrom (toAltProfile s) (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y))
      (cellFrom (toAltProfile s) (rounds xs ++ [Sum.inl y] ++ [Sum.inr b]) ha)
    rw [oneProposerForm_player_propose, hcell,
      cellFrom_congr _ (by simp) ha (rounds_respond_mem xs y b)]
    have hr := (G.isBargainingPref 1).isPreference
    by_cases hRxy : R xs y
    · simp only [hRxy, ↓reduceIte]
      cases b
      · rw [cellFrom_reject, hV]
        exact hA xs y hRxy
      · rw [cellFrom_accept]
        exact hr.refl _
    · simp only [hRxy, ↓reduceIte]
      cases b
      · rw [cellFrom_reject, hV]
        exact hr.refl _
      · rw [cellFrom_accept]
        exact hB xs y hRxy

/-- The profile of the one-proposer game given by "propose `p h` after a history `h` of type I,
respond `r h` after a history `h` of type II". -/
def oneProposerProfile (p : List (X ⊕ Bool) → X) (r : List (X ⊕ Bool) → Bool) :
    Profile (oneProposerForm X).Strategy :=
  (oneProposerForm X).ofChoiceProfile (altChoice p r) fun _ hh => altChoice_mem p r hh

theorem act_oneProposerProfile (p : List (X ⊕ Bool) → X) (r : List (X ⊕ Bool) → Bool)
    {h : List (X ⊕ Bool)} (hh : (oneProposerForm X).IsNonterminal h) :
    (oneProposerForm X).act (oneProposerProfile p r) h hh = altChoice p r h := rfl

/-! ### §7.4.2: simultaneous proposals (p. 127) -/

/-- The histories of the game with simultaneous proposals (O&R, §7.4.2, p. 127): sequences of
pairs `(x¹, x²)` of proposals (player 1's first), every pair but possibly the last incompatible.
"Compatible" is not defined in the book; here two proposals are compatible iff they are equal
(see `simAgreement`). -/
def simH (X : Type*) : Set (List (X × X)) :=
  {h | ∀ k (hk : k + 1 < h.length), h[k].1 ≠ h[k].2}

theorem mem_simH_append {h : List (X × X)} {a : X × X} :
    h ++ [a] ∈ simH X ↔ ∀ k (hk : k < h.length), h[k].1 ≠ h[k].2 := by
  constructor
  · intro H k hk
    have := H k (by simp; omega)
    rwa [List.getElem_append_left hk] at this
  · intro H k hk
    simp only [List.length_append, List.length_singleton] at hk
    rw [List.getElem_append_left (by omega)]
    exact H k (by omega)

/-- The game form with simultaneous proposals (O&R, §7.4.2, p. 127), as a project 05 extensive
game form with simultaneous moves: after every nonterminal history both players move; player
`i`'s component of the vector `(x¹, x²)` is his proposal. -/
def simProposalForm (X : Type*) : SimultaneousGameForm (Fin 2) (X × X) (fun _ => X) where
  form :=
    { H := simH X
      nil_mem := fun k hk => absurd hk (by simp)
      mem_of_append_mem := fun h h' hm k hk => by
        have hk' : k < h.length := by omega
        have := hm k (by simp only [List.length_append]; omega)
        rwa [List.getElem_append_left hk'] at this
      player := fun _ => () }
  players _ := Set.univ
  comp i a := if i = 0 then a.1 else a.2
  comp_inj h a b _ _ hc := Prod.ext (by simpa using hc 0 trivial) (by simpa using hc 1 trivial)
  comp_prod h hh x _ := by
    obtain ⟨a, ha⟩ := hh.2
    refine ⟨(x 0 trivial, x 1 trivial), mem_simH_append.mpr (mem_simH_append.mp ha), ?_⟩
    intro i hi
    fin_cases i <;> rfl

theorem simProposalForm_comp (i : Fin 2) (a : X × X) :
    (simProposalForm X).comp i a = if i = 0 then a.1 else a.2 := rfl

open Classical in
/-- The outcome of a terminal history of the game with simultaneous proposals: agreement
`(x, t)` if the proposals of period `t` (the last pair) are both `x`, and `D` otherwise
(including every infinite history). -/
noncomputable def simAgreement : ActionSeq (X × X) → Option (X × ℕ)
  | Sum.inl l =>
    match l.getLast? with
    | some a => if a.1 = a.2 then some (a.1, l.length - 1) else none
    | none => none
  | Sum.inr _ => none

open Classical in
theorem simAgreement_append (l : List (X × X)) (a : X × X) :
    simAgreement (Sum.inl (l ++ [a])) = if a.1 = a.2 then some (a.1, l.length) else none := by
  simp [simAgreement]

/-- The game with simultaneous proposals (O&R, §7.4.2, p. 127): the preferences `≿ᵢ` over
`(X × T) ∪ {D}` of a bargaining game of alternating offers, induced on terminal histories by
`simAgreement`. -/
def simProposalGame [TopologicalSpace X] (G : AlternatingOffersGame X) :
    SimultaneousGame (Fin 2) (X × X) (fun _ => X) where
  form := simProposalForm X
  pref i := consequencePref (fun z : (simProposalForm X).form.Terminal => simAgreement z.1)
    (G.pref i)
  isPreference i := (claim_2_1_b _ (G.isBargainingPref i).isPreference).1

/-- The stationary profile in which both players always propose `x`. -/
def simConstProfile (x : X) : Profile (simProposalForm X).Strategy :=
  fun i g => ⟨x, (x, x), by
    obtain ⟨a, ha⟩ := g.2.1.2
    exact mem_simH_append.mpr (mem_simH_append.mp ha), by
    simp [simProposalForm_comp]⟩

theorem jointAct_simConstProfile (x : X) {h : List (X × X)}
    (hh : (simProposalForm X).form.IsNonterminal h) :
    (simProposalForm X).jointAct (simConstProfile x) h hh = (x, x) := by
  obtain ⟨a, ha⟩ := hh.2
  refine ((simProposalForm X).eq_jointAct _ hh (mem_simH_append.mpr (mem_simH_append.mp ha))
    fun i _ => ?_).symm
  simp [simProposalForm_comp, simConstProfile]

theorem simConstProfile_outcomeFrom (x : X) {h : List (X × X)}
    (hh : (simProposalForm X).form.IsNonterminal h) :
    simAgreement ((simProposalForm X).outcomeFrom (simConstProfile x) h hh.1).1 =
      some (x, h.length) := by
  obtain ⟨a, ha⟩ := hh.2
  have hm : h ++ [(x, x)] ∈ (simProposalForm X).form.H :=
    mem_simH_append.mpr (mem_simH_append.mp ha)
  have ht : (simProposalForm X).form.IsFiniteTerminal (h ++ [(x, x)]) := by
    refine ⟨hm, fun b hb => ?_⟩
    have := mem_simH_append.mp hb h.length (by simp)
    simp at this
  rw [(simProposalForm X).outcomeFrom_eq_append' _ hh hm (jointAct_simConstProfile x hh),
    (simProposalForm X).outcomeFrom_of_isFiniteTerminal _ ht, simAgreement_append]
  simp

/-- **Claim** (O&R, §7.4.2, p. 127). In the game in which the players make proposals
simultaneously in each period, agreement being reached only if the proposals are compatible
(read: equal), neither player can force the other to choose between an agreement now and a
better one later: for every agreement `x` (in particular every efficient one) the profile in
which both players always propose `x` is a subgame perfect equilibrium with outcome `(x, 0)`.
Only C1 and C2 are used: a unilateral deviation leads at best to agreement on `x` later. -/
theorem claim_7_4_d [TopologicalSpace X] (G : AlternatingOffersGame X) (x : X) :
    (simProposalGame G).IsSubgamePerfect (simConstProfile x) ∧
      simAgreement ((simProposalForm X).outcome (simConstProfile x)).1 = some (x, 0) := by
  have hnil : (simProposalForm X).form.IsNonterminal [] :=
    ⟨fun k hk => absurd hk (by simp), (x, x), fun k hk => absurd hk (by simp)⟩
  refine ⟨fun h hh i _ t ht => ?_, simConstProfile_outcomeFrom x hnil⟩
  let F := (simProposalForm X).form
  let tj := (simProposalForm X).jointProfile t
  change G.pref i (simAgreement ((simProposalForm X).outcomeFrom (simConstProfile x) h hh.1).1)
    (simAgreement ((simProposalForm X).outcomeFrom t h hh.1).1)
  rw [simConstProfile_outcomeFrom x hh]
  have hr := (G.isBargainingPref i).isPreference
  -- the opponent's proposals along the play of `t` are all `x`
  obtain ⟨j, hji, hj⟩ : ∃ j : Fin 2, j ≠ i ∧ ∀ a : X × X,
      (simProposalForm X).comp j a = x → a.1 = a.2 → a.1 = x := by
    refine ⟨if i = 0 then 1 else 0, ?_, fun a ha he => ?_⟩
    · split_ifs with h0
      · simp [h0]
      · exact fun e => h0 e.symm
    rw [simProposalForm_comp] at ha
    split_ifs at ha <;> simp_all
  have hinv : ∀ n, F.playFrom tj h n = h ∨ ∃ q a, F.playFrom tj h n = q ++ [a] ∧
      (simProposalForm X).comp j a = x ∧ h.length ≤ q.length := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [F.playFrom_succ]
      by_cases hn : F.IsNonterminal (F.playFrom tj h n)
      · rw [F.step_of_isNonterminal tj hn]
        refine Or.inr ⟨_, _, rfl, ?_, (F.playFrom_prefix tj h (Nat.zero_le n)).length_le⟩
        change (simProposalForm X).comp j ((simProposalForm X).jointAct t _ hn) = x
        rw [(simProposalForm X).comp_jointAct t hn trivial]
        have := congrFun ht ⟨j, hji⟩
        simp only [others_apply] at this
        rw [this]
        rfl
      · rw [F.step_of_not_isNonterminal tj hn]
        exact ih
  have hreach := F.reaches_outcomeFrom tj h hh.1
  change G.pref i (some (x, h.length)) (simAgreement (F.outcomeFrom tj h hh.1).1)
  generalize F.outcomeFrom tj h hh.1 = z at hreach ⊢
  obtain ⟨z | z, hz⟩ := z
  · obtain ⟨n, hn⟩ : ∃ n, ¬F.IsNonterminal (F.playFrom tj h n) := by
      by_contra hall
      push Not at hall
      have hlen := F.length_playFrom tj h (n := z.length + 1) fun k _ => hall k
      have hpre : F.playFrom tj h (z.length + 1) <+: z := hreach (z.length + 1)
      have := hpre.length_le
      omega
    have hze := F.eq_inl_of_reaches tj hz hreach hn
    simp only [Sum.inl.injEq] at hze
    change G.pref i (some (x, h.length)) (simAgreement (Sum.inl z))
    rcases hinv n with he | ⟨q, a, he2, hja, hq⟩
    · rw [he] at hze
      subst hze
      exact absurd hh.2 (by
        rintro ⟨a, ha⟩
        exact hz.2 a ha)
    · rw [hze, he2, simAgreement_append]
      split_ifs with hae
      · rw [hj a hja hae]
        exact (G.isBargainingPref i).pref_of_le_period x hq
      · exact (G.isBargainingPref i).agree_pref_disagree x h.length
  · exact (G.isBargainingPref i).agree_pref_disagree x h.length

/-- **Claim** (O&R, §7.4.2, p. 127), as printed: with simultaneous proposals every efficient
agreement is a subgame perfect equilibrium outcome. -/
theorem claim_7_4_d_efficient [TopologicalSpace X] (G : AlternatingOffersGame X) (x : X)
    (_hx : IsEfficient G x) :
    ∃ s : Profile (simProposalForm X).Strategy, (simProposalGame G).IsSubgamePerfect s ∧
      simAgreement ((simProposalForm X).outcome s).1 = some (x, 0) :=
  ⟨simConstProfile x, claim_7_4_d G x⟩

/-! ### Exercise 127.1: the equilibrium -/

variable [TopologicalSpace X] {G : AlternatingOffersGame X} {δ : ℝ} {u : Fin 2 → X → ℝ}
  {b : Fin 2 → X}

/-- In a subgame perfect equilibrium of the one-proposer game, player 1's payoff from a history
of type I is at least what she gets by proposing `y`. -/
theorem oneProposer_spe_propPay_le (hδ0 : 0 < δ) (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i))
    {s : Profile (oneProposerForm X).Strategy} (hs : (oneProposerGame G).IsSubgamePerfect s)
    (xs : List X) (y : X) :
    propPay δ (u 0) (toAltProfile s) xs y ≤ contPay δ (u 0) (toAltProfile s) xs := by
  have h := (hrep _ _ _).mp (oneProposer_spe_propose_pref hs xs y)
  exact div_le_div_of_nonneg_right h (pow_pos hδ0 _).le

/-- In a subgame perfect equilibrium of the one-proposer game, player 2 accepts every proposal
that he strictly prefers to his continuation payoff. -/
theorem oneProposer_spe_accept_of_lt (hδ0 : 0 < δ)
    (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)) {s : Profile (oneProposerForm X).Strategy}
    (hs : (oneProposerGame G).IsSubgamePerfect s) (xs : List X) (y : X)
    (h : δ * contPay δ (u 1) (toAltProfile s) (xs ++ [y]) < u 1 y) :
    (oneProposerForm X).act s (rounds xs ++ [Sum.inl y]) (isNonterminal_rounds_propose xs y) =
        Sum.inr true ∧ ∀ v : X → ℝ, propPay δ v (toAltProfile s) xs y = v y := by
  rcases propPay_cases hδ0 (toAltProfile s) xs y with hacc | ⟨_, hrej⟩
  · exact hacc
  · exfalso
    have hpos := pow_pos hδ0 xs.length
    have hr := (hrep _ _ _).mp (oneProposer_spe_respond_pref hs xs y true)
    rw [cellFrom_accept, discVal_some] at hr
    have e1 : propPay δ (u 1) (toAltProfile s) xs y * δ ^ xs.length =
        discVal δ (u 1) (cellFrom (toAltProfile s) (rounds xs ++ [Sum.inl y])
          (rounds_propose_mem xs y)) := by
      rw [propPay]
      field_simp
    rw [hrej] at e1
    have : δ * contPay δ (u 1) (toAltProfile s) (xs ++ [y]) * δ ^ xs.length ≥
        δ ^ xs.length * u 1 y := by
      rw [e1]
      exact hr
    nlinarith

/-- The profile of Exercise 127.1: player 1 always proposes `x` and player 2 accepts every
proposal. -/
def oneProposerAcceptAll (x : X) : Profile (oneProposerForm X).Strategy :=
  oneProposerProfile (fun _ => x) fun _ => true

omit [TopologicalSpace X] in
theorem oneProposerAcceptAll_cell (x : X) (xs : List X) :
    cellFrom (toAltProfile (oneProposerAcceptAll x)) (rounds xs) (rounds_mem xs) =
      some (x, xs.length) :=
  cell_rounds_of_acts _ xs x (by
    change altChoice (fun _ => x) (fun _ => true) (rounds xs) = _
    rw [altChoice_rounds]) (by
    change altChoice (fun _ => x) (fun _ => true) (rounds xs ++ [Sum.inl x]) = _
    rw [altChoice_propose])

/-- **Exercise 127.1** (O&R, p. 127), existence: if player 1 makes all the offers, the profile in
which she always proposes her best agreement `b¹` and player 2 accepts every proposal is a
subgame perfect equilibrium, with outcome `(b¹, 0)`. -/
theorem exercise_127_1_exists (H : RubinsteinHyp G δ u b) :
    (oneProposerGame G).IsSubgamePerfect (oneProposerAcceptAll (b 0)) ∧
      agreementOf ((oneProposerForm X).outcome (oneProposerAcceptAll (b 0))).1 =
        some (b 0, 0) := by
  have : Nonempty X := ⟨b 0⟩
  refine ⟨oneProposer_isSubgamePerfect_of_cells G _ (fun _ _ => True)
    (fun xs => some (b 0, xs.length)) (fun xs y => ?_) (oneProposerAcceptAll_cell (b 0))
    (fun xs y => ?_) (fun xs y _ => ?_) (fun _ _ h => absurd trivial h),
    oneProposerAcceptAll_cell (b 0) []⟩
  · change altChoice (fun _ => b 0) (fun _ => true) (rounds xs ++ [Sum.inl y]) = _
    rw [altChoice_propose]
    simp
  · simp only [↓reduceIte]
    rw [H.rep 0, discVal_some, discVal_some]
    exact mul_le_mul_of_nonneg_left ((H.best 0).le H.rep y) (pow_nonneg H.delta_pos.le _)
  · rw [H.rep 1, discVal_some, discVal_some, H.best0, mul_zero]
    exact mul_nonneg (pow_nonneg H.delta_pos.le _) (u_nonneg H.delta_lt_one H.rep 1 y)

/-- **Exercise 127.1** (O&R, p. 127), uniqueness: in every subgame perfect equilibrium of the
one-proposer game, player 2's payoff from every history of type I is `0`; from every history of
type I agreement is reached at once on `b¹` (player 1 proposes `b¹` and player 2 accepts it);
and player 2 accepts every proposal `y` with `u₂(y) > 0`. The equilibrium is thus unique up to
player 2's responses to proposals `y` with `(y, 0) ∼₂ D`, to which he is indifferent. -/
theorem exercise_127_1_unique [Nontrivial X] (H : RubinsteinHyp G δ u b)
    {s : Profile (oneProposerForm X).Strategy} (hs : (oneProposerGame G).IsSubgamePerfect s) :
    (∀ xs : List X, contPay δ (u 1) (toAltProfile s) xs = 0) ∧
    (∀ xs : List X, cellFrom (toAltProfile s) (rounds xs) (rounds_mem xs) =
      some (b 0, xs.length)) ∧
    (∀ xs : List X, (oneProposerForm X).act s (rounds xs) (isNonterminal_rounds_of xs (b 0)) =
        Sum.inl (b 0) ∧
      (oneProposerForm X).act s (rounds xs ++ [Sum.inl (b 0)])
        (isNonterminal_rounds_propose xs (b 0)) = Sum.inr true) ∧
    ∀ (xs : List X) (y : X), 0 < u 1 y →
      (oneProposerForm X).act s (rounds xs ++ [Sum.inl y]) (isNonterminal_rounds_propose xs y) =
        Sum.inr true := by
  have hδ0 := H.delta_pos
  have hδ1 := H.delta_lt_one
  obtain ⟨hex, hanti, -, -, hcontφ, hφB, -, hle⟩ := H.frontier_props
  have hB0 := H.best_pos 0
  set s' := toAltProfile s with hs'
  have hcI : ∀ xs, contPay δ (u 1) s' xs ∈ Set.Icc 0 (u 1 (b 1)) :=
    fun xs => contPay_mem_Icc H 1 s' xs
  have hbdd : BddAbove (Set.range fun xs => contPay δ (u 1) s' xs) :=
    ⟨u 1 (b 1), by rintro _ ⟨xs, rfl⟩; exact (hcI xs).2⟩
  set V := sSup (Set.range fun xs => contPay δ (u 1) s' xs) with hVdef
  have hcV : ∀ xs, contPay δ (u 1) s' xs ≤ V := fun xs => le_csSup hbdd ⟨xs, rfl⟩
  have hV0 : 0 ≤ V := (hcI []).1.trans (hcV [])
  have hacc : ∀ xs y, δ * V < u 1 y → ∀ v, propPay δ v s' xs y = v y := fun xs y h =>
    (oneProposer_spe_accept_of_lt hδ0 H.rep hs xs y
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hcV _) hδ0.le) h)).2
  -- Step A: player 2's continuation payoff is at most `δ V` everywhere.
  have hA : ∀ xs, contPay δ (u 1) s' xs ≤ δ * V := by
    intro xs
    obtain ⟨x, -, hx⟩ := contPay_eq_propPay (δ := δ) s' xs (isNonterminal_rounds_of xs (b 0))
    rcases propPay_cases hδ0 s' xs x with ⟨-, hacc'⟩ | ⟨-, hrej⟩
    · rw [hx, hacc']
      by_contra hlt
      rw [not_le] at hlt
      have hp0 : contPay δ (u 0) s' xs = u 0 x := by rw [hx, hacc']
      have hx0 : 0 ≤ u 0 x := u_nonneg hδ1 H.rep 0 x
      have hxb : u 0 x ≤ u 0 (b 0) := (H.best 0).le H.rep x
      have hδV : 0 ≤ δ * V := mul_nonneg hδ0.le hV0
      have hφx : u 1 x ≤ frontierFn G u (u 0 x) := hle x
      have hxlt : u 0 x < u 0 (b 0) := by
        rcases hxb.lt_or_eq with h | h
        · exact h
        · exfalso
          rw [h, hφB] at hφx
          linarith
      have hcont' : ContinuousOn (frontierFn G u) (Set.Icc (u 0 x) (u 0 (b 0))) :=
        hcontφ.mono (Set.Icc_subset_Icc hx0 le_rfl)
      have hmem : (frontierFn G u (u 0 x) + δ * V) / 2 ∈
          Set.Icc (frontierFn G u (u 0 (b 0))) (frontierFn G u (u 0 x)) := by
        rw [hφB]
        constructor <;> linarith
      obtain ⟨a, ha, hφa⟩ := intermediate_value_Icc' hxb hcont' hmem
      have hagt : u 0 x < a := by
        rcases ha.1.lt_or_eq with h | h
        · exact h
        · rw [← h] at hφa
          linarith
      obtain ⟨y, -, hy0, hy1⟩ := hex a ⟨hx0.trans ha.1, ha.2⟩
      have hy : δ * V < u 1 y := by
        rw [← hy1, hφa]
        linarith
      have := oneProposer_spe_propPay_le hδ0 H.rep hs xs y
      rw [hacc xs y hy, hp0, hy0] at this
      linarith
    · rw [hx, hrej]
      exact mul_le_mul_of_nonneg_left (hcV _) hδ0.le
  have hVle : V ≤ δ * V := csSup_le ⟨_, [], rfl⟩ (by rintro _ ⟨xs, rfl⟩; exact hA xs)
  have hV : V = 0 := by nlinarith
  have hc0 : ∀ xs, contPay δ (u 1) s' xs = 0 := fun xs =>
    le_antisymm (by have := hA xs; rw [hV, mul_zero] at this; exact this) (hcI xs).1
  have hpos : ∀ xs y, 0 < u 1 y →
      (oneProposerForm X).act s (rounds xs ++ [Sum.inl y]) (isNonterminal_rounds_propose xs y) =
        Sum.inr true ∧ ∀ v : X → ℝ, propPay δ v s' xs y = v y := fun xs y hy =>
    oneProposer_spe_accept_of_lt hδ0 H.rep hs xs y (by rw [hc0, mul_zero]; exact hy)
  -- Step B: player 1's continuation payoff is `u₁(b¹)` everywhere.
  have hp : ∀ xs, contPay δ (u 0) s' xs = u 0 (b 0) := by
    intro xs
    have hI := contPay_mem_Icc H 0 s' xs
    refine le_antisymm hI.2 ?_
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨y, -, hy0, hy1⟩ := hex ((contPay δ (u 0) s' xs + u 0 (b 0)) / 2)
      ⟨by linarith [hI.1], by linarith⟩
    have hφpos : 0 < frontierFn G u ((contPay δ (u 0) s' xs + u 0 (b 0)) / 2) := by
      rw [← hφB]
      exact hanti ⟨by linarith [hI.1], by linarith⟩ ⟨hB0.le, le_rfl⟩ (by linarith)
    have := oneProposer_spe_propPay_le hδ0 H.rep hs xs y
    rw [(hpos xs y (by rw [← hy1]; exact hφpos)).2, hy0] at this
    linarith
  have hcell : ∀ xs, cellFrom s' (rounds xs) (rounds_mem xs) = some (b 0, xs.length) := by
    intro xs
    rcases cellFrom_rounds_cases s' xs with hn | ⟨x, j, hxj⟩
    · have := hp xs
      rw [contPay_of_none _ hn] at this
      linarith
    · have hpx := hp xs
      rw [contPay_of_some hδ0 _ hxj] at hpx
      have hcx := hc0 xs
      rw [contPay_of_some hδ0 _ hxj] at hcx
      have hx0 := u_nonneg hδ1 H.rep 0 x
      have hxb := (H.best 0).le H.rep x
      have hj : j = 0 := by
        by_contra hj
        have h1 : δ ^ j < 1 := pow_lt_one₀ hδ0.le hδ1 hj
        have h2 : δ ^ j * u 0 x ≤ δ ^ j * u 0 (b 0) :=
          mul_le_mul_of_nonneg_left hxb (pow_nonneg hδ0.le j)
        nlinarith
      subst hj
      simp only [pow_zero, one_mul] at hpx hcx
      have hxe : IsEfficient G x := by
        rw [isEfficient_iff H.rep]
        rintro ⟨y, hy⟩
        have := hy 0
        linarith [(H.best 0).le H.rep y]
      have := eq_of_isEfficient_of_eq H.a3 H.rep hxe ((H.best 0).isEfficient H.rep) 0 hpx
      rw [hxj, this, add_zero]
  refine ⟨hc0, hcell, fun xs => ?_, fun xs y hy => (hpos xs y hy).1⟩
  obtain ⟨x, hx, hc⟩ := cellFrom_rounds_eq s' xs (isNonterminal_rounds_of xs (b 0))
  rcases cellFrom_propose_cases s' xs x with ⟨ha, h⟩ | ⟨-, h⟩
  · rw [hcell xs, h] at hc
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at hc
    subst hc
    exact ⟨hx, ha⟩
  · rw [hcell xs, h, hcell (xs ++ [x])] at hc
    simp at hc

/-- **Exercise 127.1** (O&R, p. 127). If player 1 makes all the offers then, under the
standing hypotheses of Proposition 122.1 (which follow from A2, A3 and a continuous
representation, `rubinsteinHyp_of_assumptions`; A1 is not needed), the game has an essentially
unique subgame perfect equilibrium, in which the agreement reached is `b¹`, the best agreement
for player 1, regardless of the players' preferences: a subgame perfect equilibrium exists
(`exercise_127_1_exists`), and in every subgame perfect equilibrium the outcome is `(b¹, 0)`,
player 1 proposes `b¹` after every history of type I, player 2 accepts it, and he accepts every
proposal he strictly prefers to `D`. -/
theorem exercise_127_1 [Nontrivial X] (H : RubinsteinHyp G δ u b) :
    (oneProposerGame G).IsSubgamePerfect (oneProposerAcceptAll (b 0)) ∧
    ∀ s : Profile (oneProposerForm X).Strategy, (oneProposerGame G).IsSubgamePerfect s →
      agreementOf ((oneProposerForm X).outcome s).1 = some (b 0, 0) ∧
      (∀ xs : List X, (oneProposerForm X).act s (rounds xs) (isNonterminal_rounds_of xs (b 0)) =
          Sum.inl (b 0) ∧
        (oneProposerForm X).act s (rounds xs ++ [Sum.inl (b 0)])
          (isNonterminal_rounds_propose xs (b 0)) = Sum.inr true) ∧
      ∀ (xs : List X) (y : X), Strict (G.pref 1) (some (y, 0)) none →
        (oneProposerForm X).act s (rounds xs ++ [Sum.inl y])
          (isNonterminal_rounds_propose xs y) = Sum.inr true := by
  refine ⟨(exercise_127_1_exists H).1, fun s hs => ?_⟩
  obtain ⟨-, hcell, hacts, hpos⟩ := exercise_127_1_unique H hs
  refine ⟨hcell [], hacts, fun xs y hy => hpos xs y ?_⟩
  have h := hy.2
  rw [H.rep 1, discVal_none, discVal_some, pow_zero, one_mul] at h
  exact lt_of_not_ge h


end OR.BargainingGames

namespace OR.BargainingGames

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation

variable {X : Type*}

/-! ### §7.4.2: a pie divisible only in units `ε` (Exercise 128.1) -/

/-- Player `i`'s share of the agreement `k` of the game `Γ(ε)`, `ε = 1/m` (O&R Exercise 128.1,
p. 128): the agreements are the divisions `(k/m, 1 − k/m)`, `k = 0, …, m`. -/
noncomputable def gridShare (m : ℕ) (i : Fin 2) (k : Fin (m + 1)) : ℝ :=
  if i = 0 then ((k : ℕ) : ℝ) / m else 1 - ((k : ℕ) : ℝ) / m

theorem gridShare_zero (m : ℕ) (k : Fin (m + 1)) : gridShare m 0 k = ((k : ℕ) : ℝ) / m := rfl

theorem gridShare_one (m : ℕ) (k : Fin (m + 1)) : gridShare m 1 k = 1 - ((k : ℕ) : ℝ) / m := rfl

theorem gridFrac_mem (m : ℕ) (k : Fin (m + 1)) :
    0 ≤ ((k : ℕ) : ℝ) / m ∧ ((k : ℕ) : ℝ) / m ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · exact div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.mp k.2) (by positivity)

theorem gridShare_nonneg (m : ℕ) (i : Fin 2) (k : Fin (m + 1)) : 0 ≤ gridShare m i k := by
  have := gridFrac_mem m k
  rcases fin_two_cases i with rfl | rfl
  · rw [gridShare_zero]; exact this.1
  · rw [gridShare_one]; linarith [this.2]

theorem gridShare_le_one (m : ℕ) (i : Fin 2) (k : Fin (m + 1)) : gridShare m i k ≤ 1 := by
  have := gridFrac_mem m k
  rcases fin_two_cases i with rfl | rfl
  · rw [gridShare_zero]; exact this.2
  · rw [gridShare_one]; linarith [this.1]

/-- The proposer's and the responder's shares add up to the whole pie. -/
theorem gridShare_add (m : ℕ) (n : ℕ) (k : Fin (m + 1)) :
    gridShare m (proposerAt n) k + gridShare m (responderAt n) k = 1 := by
  by_cases he : Even n
  · obtain ⟨hp, hr, -, -⟩ := even_facts k k he
    rw [hp, hr, gridShare_zero, gridShare_one]
    ring
  · obtain ⟨hp, hr, -, -⟩ := odd_facts k k he
    rw [hp, hr, gridShare_zero, gridShare_one]
    ring

/-- Shares are multiples of `1/m`: a smaller share is smaller by at least `1/m`. -/
theorem gridShare_gap {m : ℕ} (hm : 0 < m) (i : Fin 2) {x y : Fin (m + 1)}
    (h : gridShare m i y < gridShare m i x) : gridShare m i y ≤ gridShare m i x - 1 / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rcases fin_two_cases i with rfl | rfl
  · rw [gridShare_zero, gridShare_zero] at h ⊢
    have hlt : (y : ℕ) < (x : ℕ) := by
      have := (div_lt_div_iff_of_pos_right hm').mp h
      exact_mod_cast this
    have hle : ((y : ℕ) : ℝ) + 1 ≤ (x : ℕ) := by exact_mod_cast hlt
    rw [div_sub_div_same, div_le_div_iff_of_pos_right hm']
    linarith
  · rw [gridShare_one, gridShare_one] at h ⊢
    have hlt : (x : ℕ) < (y : ℕ) := by
      have : ((x : ℕ) : ℝ) / m < ((y : ℕ) : ℝ) / m := by linarith
      have := (div_lt_div_iff_of_pos_right hm').mp this
      exact_mod_cast this
    have hle : ((x : ℕ) : ℝ) + 1 ≤ (y : ℕ) := by exact_mod_cast hlt
    have : ((x : ℕ) : ℝ) / m + 1 / m ≤ ((y : ℕ) : ℝ) / m := by
      rw [← add_div, div_le_div_iff_of_pos_right hm']
      exact hle
    linarith

/-- Player `i`'s best agreement in `Γ(1/m)`: the whole pie to `i`. -/
def gridB (m : ℕ) (i : Fin 2) : Fin (m + 1) := if i = 0 then Fin.last m else 0

theorem gridShare_gridB_self {m : ℕ} (hm : 0 < m) (i : Fin 2) : gridShare m i (gridB m i) = 1 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rcases fin_two_cases i with rfl | rfl
  · simp [gridShare, gridB, hm']
  · simp [gridShare, gridB]

theorem gridShare_gridB_other {m : ℕ} (hm : 0 < m) {i j : Fin 2} (h : j ≠ i) :
    gridShare m j (gridB m i) = 0 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
  · exact absurd rfl h
  · simp [gridShare, gridB, hm']
  · simp [gridShare, gridB]
  · exact absurd rfl h

/-- The agreement `k` of `Γ(1/m)` as a division of the pie of Example 120.1: `Γ(ε)` is the
split-the-pie game restricted to the divisions into multiples of `ε`. -/
noncomputable def gridPie (m : ℕ) (k : Fin (m + 1)) : Pie := pieOf 0 (((k : ℕ) : ℝ) / m)

theorem gridPie_apply (m : ℕ) (i : Fin 2) (k : Fin (m + 1)) :
    (gridPie m k).1 i = gridShare m i k := by
  obtain ⟨h0, h1⟩ := gridFrac_mem m k
  obtain ⟨e0, e1⟩ := pieOf_zero_apply h0 h1
  rcases fin_two_cases i with rfl | rfl
  · exact e0
  · exact e1

/-- **Exercise 128.1** (O&R, p. 128): the game `Γ(ε)` with `ε = 1/m`. A split-the-pie game in
which the pie can be divided only into integral multiples of `ε` (agreements `Fin (m + 1)`,
`k` giving player 1 the share `k/m`, `gridPie`), each player `i`'s preferences represented by
`δᵗ xᵢ` (and `D` valued `0`). C1-C4 hold by `claim_7_2_f` (the topology is discrete). -/
noncomputable def gridGame (m : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    AlternatingOffersGame (Fin (m + 1)) where
  pref i := UtilityPref (discVal δ (gridShare m i))
  isBargainingPref i := claim_7_2_f hδ0 hδ1 continuous_of_discreteTopology
    (gridShare_nonneg m i) fun _ _ => Iff.rfl

theorem gridGame_rep (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : Fin 2) :
    IsDiscountedRepD δ (gridShare m i) ((gridGame m δ hδ0 hδ1).pref i) :=
  fun _ _ => Iff.rfl

open Classical in
/-- A sufficient condition for subgame perfection in a bargaining game of alternating offers
(the version of `isSubgamePerfect_of_cells` allowing disagreement): the responder's rule is
`R`, the member of `(X × T) ∪ {D}` reached from every history of type I is `V`, and no one-shot
deviation pays in terms of `V` (by the one deviation property, Exercise 123.1). -/
theorem isSubgamePerfect_of_cellsD {Y : Type*} [TopologicalSpace Y] [Nonempty Y]
    (G : AlternatingOffersGame Y) (s : Profile (altOffersForm Y).Strategy)
    (R : List Y → Y → Prop) (V : List Y → Option (Y × ℕ))
    (hR : ∀ xs y, (altOffersForm Y).act s (rounds xs ++ [Sum.inl y])
      (isNonterminal_rounds_propose xs y) = Sum.inr (decide (R xs y)))
    (hV : ∀ xs, cellFrom s (rounds xs) (rounds_mem xs) = V xs)
    (hP : ∀ xs y, G.pref (proposerAt xs.length) (V xs)
      (if R xs y then some (y, xs.length) else V (xs ++ [y])))
    (hA : ∀ xs y, R xs y → G.pref (responderAt xs.length) (some (y, xs.length)) (V (xs ++ [y])))
    (hB : ∀ xs y, ¬R xs y →
      G.pref (responderAt xs.length) (V (xs ++ [y])) (some (y, xs.length))) :
    G.toExtensiveGame.IsSubgamePerfect s := by
  have hcell : ∀ xs y, cellFrom s (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y) =
      if R xs y then some (y, xs.length) else V (xs ++ [y]) := by
    intro xs y
    rcases cellFrom_propose_cases s xs y with ⟨hacc, h⟩ | ⟨hrej, h⟩
    · rw [hR, Sum.inr.injEq, decide_eq_true_iff] at hacc
      rw [h]
      simp only [hacc, ↓reduceIte]
    · rw [hR, Sum.inr.injEq, decide_eq_false_iff_not] at hrej
      rw [h, hV]
      simp only [hrej, ↓reduceIte]
  refine (exercise_123_1 G s).mpr ?_
  intro h hh a ha
  rcases (isNonterminal_iff h).mp hh with ⟨xs, rfl⟩ | ⟨xs, y, rfl⟩
  · obtain ⟨y, rfl⟩ : ∃ y, a = Sum.inl y := by
      have : a ∈ (altOffersForm Y).actionSet (rounds xs) := ha
      rw [actionSet_rounds] at this
      obtain ⟨y, hy⟩ := this
      exact ⟨y, hy.symm⟩
    change G.pref (altPlayer (rounds xs)) (cellFrom s (rounds xs) (rounds_mem xs))
      (cellFrom s (rounds xs ++ [Sum.inl y]) ha)
    rw [altPlayer_rounds, hV, hcell]
    exact hP xs y
  · obtain ⟨b, rfl⟩ : ∃ b, a = Sum.inr b := by
      have : a ∈ (altOffersForm Y).actionSet (rounds xs ++ [Sum.inl y]) := ha
      rw [actionSet_rounds_propose] at this
      obtain ⟨b, hb⟩ := this
      exact ⟨b, hb.symm⟩
    change G.pref (altPlayer (rounds xs ++ [Sum.inl y]))
      (cellFrom s (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y))
      (cellFrom s (rounds xs ++ [Sum.inl y] ++ [Sum.inr b]) ha)
    rw [altPlayer_rounds_propose, hcell,
      cellFrom_congr _ (by simp) ha (rounds_respond_mem xs y b)]
    have hr := (G.isBargainingPref (responderAt xs.length)).isPreference
    by_cases hRxy : R xs y
    · simp only [hRxy, ↓reduceIte]
      cases b
      · rw [cellFrom_reject, hV]
        exact hA xs y hRxy
      · rw [cellFrom_accept]
        exact hr.refl _
    · simp only [hRxy, ↓reduceIte]
      cases b
      · rw [cellFrom_reject, hV]
        exact hr.refl _
      · rw [cellFrom_accept]
        exact hB xs y hRxy

/-! #### One-shot checks for stationary profiles of `Γ(ε)` -/

theorem grid_P_acc (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {x y : Fin (m + 1)} {n : ℕ}
    (hR : gridShare m (responderAt n) x ≤ gridShare m (responderAt n) y) :
    (gridGame m δ hδ0 hδ1).pref (proposerAt n) (some (x, n)) (some (y, n)) := by
  rw [gridGame_rep, discVal_some, discVal_some]
  have hx := gridShare_add m n x
  have hy := gridShare_add m n y
  exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hδ0.le n)

theorem grid_A (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {x y : Fin (m + 1)} {n : ℕ}
    (hR : gridShare m (responderAt n) x ≤ gridShare m (responderAt n) y) :
    (gridGame m δ hδ0 hδ1).pref (responderAt n) (some (y, n)) (some (x, n + 1)) := by
  rw [gridGame_rep, discVal_some, discVal_some, pow_succ]
  have hx := gridShare_nonneg m (responderAt n) x
  have hp := pow_nonneg hδ0.le n
  have : δ * gridShare m (responderAt n) x ≤ gridShare m (responderAt n) y := by nlinarith
  nlinarith

theorem grid_B {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδ : 1 - 1 / m ≤ δ)
    {x y : Fin (m + 1)} {n : ℕ}
    (hR : ¬gridShare m (responderAt n) x ≤ gridShare m (responderAt n) y) :
    (gridGame m δ hδ0 hδ1).pref (responderAt n) (some (x, n + 1)) (some (y, n)) := by
  rw [gridGame_rep, discVal_some, discVal_some, pow_succ]
  have hgap := gridShare_gap hm (responderAt n) (not_le.mp hR)
  have hx1 := gridShare_le_one m (responderAt n) x
  have hp := pow_nonneg hδ0.le n
  have : gridShare m (responderAt n) y ≤ δ * gridShare m (responderAt n) x := by nlinarith
  nlinarith

/-- Any outcome is at least as good for `j` as an agreement on `i`'s best agreement, `j ≠ i`. -/
theorem grid_zero {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {i j : Fin 2}
    (h : j ≠ i) (a : Option (Fin (m + 1) × ℕ)) (k : ℕ) :
    (gridGame m δ hδ0 hδ1).pref j a (some (gridB m i, k)) := by
  rw [gridGame_rep, discVal_some, gridShare_gridB_other hm h, mul_zero]
  rcases a with _ | ⟨x, t⟩
  · simp
  · exact mul_nonneg (pow_nonneg hδ0.le t) (gridShare_nonneg m j x)

/-- Any outcome is at least as good for `j` as an agreement giving him nothing. -/
theorem grid_zero' (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {j : Fin 2} {y : Fin (m + 1)}
    (hy : gridShare m j y = 0) (a : Option (Fin (m + 1) × ℕ)) (k : ℕ) :
    (gridGame m δ hδ0 hδ1).pref j a (some (y, k)) := by
  rw [gridGame_rep, discVal_some, hy, mul_zero]
  rcases a with _ | ⟨x, t⟩
  · simp
  · exact mul_nonneg (pow_nonneg hδ0.le t) (gridShare_nonneg m j x)

/-! #### Exercise 128.1 [a] -/

/-- **Exercise 128.1 [a]** (O&R, p. 128), with the explicit threshold `δ ≥ 1 − ε`: for every
agreement `x` of `Γ(ε)` the stationary profile in which both players always propose `x` and the
responder accepts `y` iff his share of `y` is at least his share of `x` is a subgame perfect
equilibrium with outcome `(x, 0)`. (A responder offered less than his share of `x` loses at
least `ε`, more than the cost `(1 − δ) xᵢ ≤ ε` of waiting one period.) -/
theorem exercise_128_1_a_profile {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδ : 1 - 1 / m ≤ δ) (x : Fin (m + 1)) :
    (gridGame m δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect
        (rubinsteinProfile (gridGame m δ hδ0 hδ1) x x) ∧
      agreementOf ((altOffersForm (Fin (m + 1))).outcome
        (rubinsteinProfile (gridGame m δ hδ0 hδ1) x x)).1 = some (x, 0) := by
  have heq : ∀ n, eqProposal x x n = x := fun n => by simp [eqProposal]
  refine ⟨?_, by rw [agreementOf_outcome_eq_cellFrom, rubinsteinProfile_cell_rounds, heq]; rfl⟩
  refine isSubgamePerfect_of_cells _ _
    (fun xs y => gridShare m (responderAt xs.length) x ≤ gridShare m (responderAt xs.length) y)
    (fun xs => (x, xs.length)) (fun xs y => ?_) (fun xs => ?_) (fun xs y => ?_)
    (fun xs y hR => ?_) (fun xs y hR => ?_)
  · rw [rubinsteinProfile_act_propose, heq, gridGame_rep]
    simp
  · rw [rubinsteinProfile_cell_rounds, heq]
  · simp only [List.length_append, List.length_singleton]
    split_ifs with hR
    · exact grid_P_acc m hδ0 hδ1 hR
    · exact ((gridGame m δ hδ0 hδ1).isBargainingPref _).time_valuable x xs.length
  · simp only [List.length_append, List.length_singleton]
    exact grid_A m hδ0 hδ1 hR
  · simp only [List.length_append, List.length_singleton]
    exact grid_B hm hδ0 hδ1 hδ hR

/-- **Exercise 128.1 [a]** (O&R, p. 128). If `δ` is close enough to `1` (here: `δ ≥ 1 − ε`),
then for every agreement `x` of `Γ(ε)` there is a subgame perfect equilibrium with outcome
`(x, 0)`. -/
theorem exercise_128_1_a {m : ℕ} (hm : 0 < m) :
    ∃ δbar < 1, ∀ (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1), δbar ≤ δ → ∀ x : Fin (m + 1),
      ∃ s : Profile (altOffersForm (Fin (m + 1))).Strategy,
        (gridGame m δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect s ∧
          agreementOf ((altOffersForm (Fin (m + 1))).outcome s).1 = some (x, 0) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨1 - 1 / m, by linarith [one_div_pos.mpr hm'], fun δ hδ0 hδ1 hδ x => ?_⟩
  exact ⟨_, exercise_128_1_a_profile hm hδ0 hδ1 hδ x⟩

/-! #### Exercise 128.1 [b]: every outcome, with punishments -/

/-- The proposals in a history (in order). -/
def proposalsIn (h : List (X ⊕ Bool)) : List X := h.filterMap Sum.getLeft?

theorem proposalsIn_rounds (xs : List X) : proposalsIn (rounds xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold proposalsIn at ih ⊢
    simp only [rounds_cons, List.filterMap_cons, Sum.getLeft?_inl, Sum.getLeft?_inr, ih]

theorem proposalsIn_rounds_propose (xs : List X) (y : X) :
    proposalsIn (rounds xs ++ [Sum.inl y]) = xs ++ [y] := by
  rw [proposalsIn, List.filterMap_append, ← proposalsIn, proposalsIn_rounds]
  rfl

/-- If the proposer proposes `z` after `rounds xs` and `z` is rejected, the play continues in the
next period. -/
theorem cell_rounds_of_reject (s : Profile (altOffersForm X).Strategy) (xs : List X) (z : X)
    (hprop : (altOffersForm X).act s (rounds xs) (isNonterminal_rounds_of xs z) = Sum.inl z)
    (hrej : (altOffersForm X).act s (rounds xs ++ [Sum.inl z])
      (isNonterminal_rounds_propose xs z) = Sum.inr false) :
    cellFrom s (rounds xs) (rounds_mem xs) = cellFrom s (rounds (xs ++ [z])) (rounds_mem _) := by
  obtain ⟨x, hx, hc⟩ := cellFrom_rounds_eq s xs (isNonterminal_rounds_of xs z)
  rw [hprop, Sum.inl.injEq] at hx
  subst hx
  rw [hc]
  rcases cellFrom_propose_cases s xs z with ⟨hacc, _⟩ | ⟨_, h⟩
  · rw [hrej] at hacc
    exact absurd hacc (by simp)
  · exact h

/-- The other player. -/
def otherPlayer (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

theorem otherPlayer_ne (i : Fin 2) : otherPlayer i ≠ i := by
  rcases fin_two_cases i with rfl | rfl <;> decide

theorem otherPlayer_proposerAt (n : ℕ) : otherPlayer (proposerAt n) = responderAt n := by
  by_cases h : Even n <;> simp [otherPlayer, proposerAt, responderAt, h]

theorem otherPlayer_responderAt (n : ℕ) : otherPlayer (responderAt n) = proposerAt n := by
  by_cases h : Even n <;> simp [otherPlayer, proposerAt, responderAt, h]

/-- The first deviation from a path of play: along the path the proposal of period `t` is
`path t`, and it is accepted iff `agree t`. Scanning the rejected proposals `ys` from period `t`
on, the first proposal off the path makes its proposer the deviator, and the rejection of a
proposal that should have been accepted makes the responder the deviator. -/
def firstDevFrom [DecidableEq X] (path : ℕ → X) (agree : ℕ → Bool) : ℕ → List X → Option (Fin 2)
  | _, [] => none
  | t, y :: ys => if y ≠ path t then some (proposerAt t) else if agree t then some (responderAt t)
      else firstDevFrom path agree (t + 1) ys

variable [DecidableEq X]

theorem firstDevFrom_append_of_some (path : ℕ → X) (agree : ℕ → Bool) {i : Fin 2} :
    ∀ (t : ℕ) (xs ys : List X), firstDevFrom path agree t xs = some i →
      firstDevFrom path agree t (xs ++ ys) = some i
  | _, [], _, h => by simp [firstDevFrom] at h
  | t, x :: xs, ys, h => by
    simp only [firstDevFrom, List.cons_append] at h ⊢
    split_ifs at h ⊢ with h1 h2
    · exact h
    · exact h
    · exact firstDevFrom_append_of_some path agree (t + 1) xs ys h

theorem firstDevFrom_append_of_none (path : ℕ → X) (agree : ℕ → Bool) :
    ∀ (t : ℕ) (xs ys : List X), firstDevFrom path agree t xs = none →
      firstDevFrom path agree t (xs ++ ys) = firstDevFrom path agree (t + xs.length) ys
  | _, [], _, _ => by simp
  | t, x :: xs, ys, h => by
    simp only [firstDevFrom, List.cons_append] at h ⊢
    split_ifs at h ⊢ with h1 h2
    rw [firstDevFrom_append_of_none path agree (t + 1) xs ys h, List.length_cons]
    congr 1
    ring

theorem firstDevFrom_singleton (path : ℕ → X) (agree : ℕ → Bool) (t : ℕ) (y : X) :
    firstDevFrom path agree t [y] = if y ≠ path t then some (proposerAt t)
      else if agree t then some (responderAt t) else none := by
  simp only [firstDevFrom]

theorem firstDevFrom_none_agree (path : ℕ → X) (agree : ℕ → Bool) :
    ∀ (t : ℕ) (xs : List X), firstDevFrom path agree t xs = none →
      ∀ k < xs.length, agree (t + k) = false
  | _, [], _, k, hk => absurd hk (by simp)
  | t, x :: xs, h, k, hk => by
    simp only [firstDevFrom] at h
    split_ifs at h with h1 h2
    rcases k with _ | k
    · simpa using h2
    · have := firstDevFrom_none_agree path agree (t + 1) xs h k (by simpa using hk)
      rwa [show t + 1 + k = t + (k + 1) by ring] at this

/-- The path of play leading to the outcome `z` in Exercise 128.1 [b]: before the period of
agreement each proposer demands the whole pie (and is rejected); in the period of agreement the
agreement is proposed (and accepted). For `z = D` the whole-pie demands go on forever. -/
def gridPath (m : ℕ) (z : Option (Fin (m + 1) × ℕ)) (t : ℕ) : Fin (m + 1) :=
  match z with
  | some (x, T) => if t = T then x else gridB m (proposerAt t)
  | none => gridB m (proposerAt t)

/-- Whether the path of play to `z` reaches agreement in period `t`. -/
def gridAgree (m : ℕ) (z : Option (Fin (m + 1) × ℕ)) (t : ℕ) : Bool :=
  match z with
  | some (_, T) => decide (t = T)
  | none => false

/-- The first deviation from the path to `z` in the rejected proposals `xs`. -/
def gridDev (m : ℕ) (z : Option (Fin (m + 1) × ℕ)) (xs : List (Fin (m + 1))) : Option (Fin 2) :=
  firstDevFrom (gridPath m z) (gridAgree m z) 0 xs

/-- The proposal after the rejected proposals `xs`: on the path, the path's proposal; after a
deviation by `i`, the whole pie to the other player (the stationary equilibrium of [a] for
`x = bʲ`, `j ≠ i`, which gives the deviator nothing). -/
def gridProp (m : ℕ) (z : Option (Fin (m + 1) × ℕ)) (xs : List (Fin (m + 1))) : Fin (m + 1) :=
  match gridDev m z xs with
  | some i => gridB m (otherPlayer i)
  | none => gridPath m z xs.length

/-- The acceptance rule after the rejected proposals `xs` and the proposal `y`: after a deviation
by `i`, accept iff the share is at least that of `bʲ`, `j ≠ i`; on the path, accept the path's
proposal iff the path agrees now, and answer any other proposal (a deviation of the proposer) as
in the equilibrium punishing the proposer (accept only the whole pie). -/
def gridAccept (m : ℕ) (z : Option (Fin (m + 1) × ℕ)) (xs : List (Fin (m + 1)))
    (y : Fin (m + 1)) : Prop :=
  match gridDev m z xs with
  | some i => gridShare m (responderAt xs.length) (gridB m (otherPlayer i)) ≤
      gridShare m (responderAt xs.length) y
  | none => if y = gridPath m z xs.length then gridAgree m z xs.length = true
      else gridShare m (responderAt xs.length) (gridB m (responderAt xs.length)) ≤
        gridShare m (responderAt xs.length) y

/-- The member of `(X × T) ∪ {D}` reached from `rounds xs`: after a deviation by `i`, `(bʲ, t)`;
on the path, `z`. -/
def gridV (m : ℕ) (z : Option (Fin (m + 1) × ℕ)) (xs : List (Fin (m + 1))) :
    Option (Fin (m + 1) × ℕ) :=
  match gridDev m z xs with
  | some i => some (gridB m (otherPlayer i), xs.length)
  | none => z

open Classical in
/-- The profile of Exercise 128.1 [b] supporting the outcome `z`. -/
noncomputable def gridDevProfile (m : ℕ) (z : Option (Fin (m + 1) × ℕ)) :
    Profile (altOffersForm (Fin (m + 1))).Strategy :=
  altProfile (fun h => gridProp m z (proposalsIn h))
    (fun h => decide (gridAccept m z (proposalsIn h).dropLast ((proposalsIn h).getLastD 0)))

theorem gridDevProfile_act_rounds (m : ℕ) (z : Option (Fin (m + 1) × ℕ))
    (xs : List (Fin (m + 1))) (hn : (altOffersForm (Fin (m + 1))).IsNonterminal (rounds xs)) :
    (altOffersForm (Fin (m + 1))).act (gridDevProfile m z) (rounds xs) hn =
      Sum.inl (gridProp m z xs) := by
  rw [gridDevProfile, act_altProfile, altChoice_rounds, proposalsIn_rounds]

open Classical in
theorem gridDevProfile_act_propose (m : ℕ) (z : Option (Fin (m + 1) × ℕ))
    (xs : List (Fin (m + 1))) (y : Fin (m + 1))
    (hn : (altOffersForm (Fin (m + 1))).IsNonterminal (rounds xs ++ [Sum.inl y])) :
    (altOffersForm (Fin (m + 1))).act (gridDevProfile m z) (rounds xs ++ [Sum.inl y]) hn =
      Sum.inr (decide (gridAccept m z xs y)) := by
  rw [gridDevProfile, act_altProfile, altChoice_propose, proposalsIn_rounds_propose,
    List.dropLast_concat, List.getLastD_concat]

theorem gridDev_append (m : ℕ) (z : Option (Fin (m + 1) × ℕ)) (xs : List (Fin (m + 1)))
    (y : Fin (m + 1)) :
    gridDev m z (xs ++ [y]) = match gridDev m z xs with
      | some i => some i
      | none => if y ≠ gridPath m z xs.length then some (proposerAt xs.length)
          else if gridAgree m z xs.length then some (responderAt xs.length) else none := by
  unfold gridDev
  rcases h : firstDevFrom (gridPath m z) (gridAgree m z) 0 xs with _ | i
  · rw [firstDevFrom_append_of_none _ _ 0 xs [y] h, zero_add, firstDevFrom_singleton]
  · rw [firstDevFrom_append_of_some _ _ 0 xs [y] h]

/-- On the path to `z = (x, T)` the period is at most `T`. -/
theorem gridDev_none_le (m : ℕ) {x : Fin (m + 1)} {T : ℕ} {xs : List (Fin (m + 1))}
    (h : gridDev m (some (x, T)) xs = none) : xs.length ≤ T := by
  by_contra hlt
  have := firstDevFrom_none_agree _ _ 0 xs h T (by omega)
  simp [gridAgree] at this

theorem gridV_of_some {m : ℕ} {z : Option (Fin (m + 1) × ℕ)} {xs : List (Fin (m + 1))}
    {i : Fin 2} (h : gridDev m z xs = some i) :
    gridV m z xs = some (gridB m (otherPlayer i), xs.length) := by
  simp [gridV, h]

theorem gridV_of_none {m : ℕ} {z : Option (Fin (m + 1) × ℕ)} {xs : List (Fin (m + 1))}
    (h : gridDev m z xs = none) : gridV m z xs = z := by
  simp [gridV, h]

theorem gridProp_of_some {m : ℕ} {z : Option (Fin (m + 1) × ℕ)} {xs : List (Fin (m + 1))}
    {i : Fin 2} (h : gridDev m z xs = some i) : gridProp m z xs = gridB m (otherPlayer i) := by
  simp [gridProp, h]

theorem gridProp_of_none {m : ℕ} {z : Option (Fin (m + 1) × ℕ)} {xs : List (Fin (m + 1))}
    (h : gridDev m z xs = none) : gridProp m z xs = gridPath m z xs.length := by
  simp [gridProp, h]

theorem gridAccept_of_some {m : ℕ} {z : Option (Fin (m + 1) × ℕ)} {xs : List (Fin (m + 1))}
    {i : Fin 2} (h : gridDev m z xs = some i) (y : Fin (m + 1)) :
    gridAccept m z xs y ↔ gridShare m (responderAt xs.length) (gridB m (otherPlayer i)) ≤
      gridShare m (responderAt xs.length) y := by
  simp [gridAccept, h]

theorem gridAccept_of_none {m : ℕ} {z : Option (Fin (m + 1) × ℕ)} {xs : List (Fin (m + 1))}
    (h : gridDev m z xs = none) (y : Fin (m + 1)) :
    gridAccept m z xs y ↔ if y = gridPath m z xs.length then gridAgree m z xs.length = true
      else gridShare m (responderAt xs.length) (gridB m (responderAt xs.length)) ≤
        gridShare m (responderAt xs.length) y := by
  simp only [gridAccept, h]

theorem gridDev_append_of_some {m : ℕ} {z : Option (Fin (m + 1) × ℕ)} {xs : List (Fin (m + 1))}
    {i : Fin 2} (h : gridDev m z xs = some i) (y : Fin (m + 1)) :
    gridDev m z (xs ++ [y]) = some i := by
  rw [gridDev_append, h]

theorem gridDev_append_of_none {m : ℕ} {z : Option (Fin (m + 1) × ℕ)} {xs : List (Fin (m + 1))}
    (h : gridDev m z xs = none) (y : Fin (m + 1)) :
    gridDev m z (xs ++ [y]) = if y ≠ gridPath m z xs.length then some (proposerAt xs.length)
      else if gridAgree m z xs.length then some (responderAt xs.length) else none := by
  rw [gridDev_append, h]

theorem gridPath_of_not_agree {m : ℕ} {z : Option (Fin (m + 1) × ℕ)} {n : ℕ}
    (h : gridAgree m z n = false) : gridPath m z n = gridB m (proposerAt n) := by
  rcases z with _ | ⟨x, T⟩
  · rfl
  · simp only [gridAgree, decide_eq_false_iff_not] at h
    simp [gridPath, h]

theorem eq_of_gridAgree {m : ℕ} {z : Option (Fin (m + 1) × ℕ)} {n : ℕ}
    (h : gridAgree m z n = true) : z = some (gridPath m z n, n) := by
  rcases z with _ | ⟨x, T⟩
  · simp [gridAgree] at h
  · simp only [gridAgree, decide_eq_true_eq] at h
    subst h
    simp [gridPath]

/-- One period along the path without agreement: the path's proposal is made and rejected, and
the play is still on the path. -/
theorem gridDevProfile_step {m : ℕ} {z : Option (Fin (m + 1) × ℕ)} {xs : List (Fin (m + 1))}
    (h : gridDev m z xs = none) (ha : gridAgree m z xs.length = false) :
    cellFrom (gridDevProfile m z) (rounds xs) (rounds_mem xs) =
        cellFrom (gridDevProfile m z) (rounds (xs ++ [gridPath m z xs.length])) (rounds_mem _) ∧
      gridDev m z (xs ++ [gridPath m z xs.length]) = none := by
  refine ⟨cell_rounds_of_reject _ xs _ ?_ ?_, ?_⟩
  · rw [gridDevProfile_act_rounds, gridProp_of_none h]
  · rw [gridDevProfile_act_propose]
    simp [gridAccept_of_none h, ha]
  · rw [gridDev_append_of_none h]
    simp [ha]

/-- The member of `(X × T) ∪ {D}` reached from every history of type I is `gridV`. -/
theorem gridDevProfile_cell {m : ℕ} (z : Option (Fin (m + 1) × ℕ)) (xs : List (Fin (m + 1))) :
    cellFrom (gridDevProfile m z) (rounds xs) (rounds_mem xs) = gridV m z xs := by
  rcases hd : gridDev m z xs with _ | i
  · rw [gridV_of_none hd]
    rcases z with _ | ⟨x, T⟩
    · -- perpetual disagreement
      have key : ∀ (d : ℕ) (ys : List (Fin (m + 1))) (w : Fin (m + 1)),
          gridDev m none ys = none →
          cellFrom (gridDevProfile m none) (rounds ys) (rounds_mem ys) =
            some (w, ys.length + d) → False := by
        intro d
        induction d with
        | zero =>
          intro ys w h hc
          obtain ⟨e, -⟩ := gridDevProfile_step h rfl
          rw [e] at hc
          have := le_of_cellFrom_rounds _ _ hc
          simp at this
        | succ d ih =>
          intro ys w h hc
          obtain ⟨e, h'⟩ := gridDevProfile_step h rfl
          rw [e] at hc
          exact ih _ w h' (by rw [hc]; simp; ring)
      rcases cellFrom_rounds_cases (gridDevProfile m none) xs with hn | ⟨w, j, hw⟩
      · exact hn
      · exact (key j xs w hd hw).elim
    · have hle := gridDev_none_le m hd
      have key : ∀ (d : ℕ) (ys : List (Fin (m + 1))), gridDev m (some (x, T)) ys = none →
          ys.length + d = T →
          cellFrom (gridDevProfile m (some (x, T))) (rounds ys) (rounds_mem ys) =
            some (x, T) := by
        intro d
        induction d with
        | zero =>
          intro ys h hl
          simp only [add_zero] at hl
          have hpath : gridPath m (some (x, T)) ys.length = x := by simp [gridPath, hl]
          have hc : cellFrom (gridDevProfile m (some (x, T))) (rounds ys) (rounds_mem ys) =
              some (x, ys.length) := cell_rounds_of_acts _ ys x
            (by rw [gridDevProfile_act_rounds, gridProp_of_none h, hpath])
            (by
              rw [gridDevProfile_act_propose]
              simp [gridAccept_of_none h, gridPath, gridAgree, hl])
          rw [hc, hl]
        | succ d ih =>
          intro ys h hl
          have ha : gridAgree m (some (x, T)) ys.length = false := by
            simp [gridAgree]
            omega
          obtain ⟨e, h'⟩ := gridDevProfile_step h ha
          rw [e]
          exact ih _ h' (by simp; omega)
      obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le hle
      exact key d xs hd hd'.symm
  · rw [gridV_of_some hd]
    refine cell_rounds_of_acts _ xs _ ?_ ?_
    · rw [gridDevProfile_act_rounds, gridProp_of_some hd]
    · rw [gridDevProfile_act_propose]
      simp [gridAccept_of_some hd]

/-- The profile supporting `z` is a subgame perfect equilibrium of `Γ(ε)` when `δ ≥ 1 − ε`. -/
theorem gridDevProfile_isSubgamePerfect {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hδ : 1 - 1 / m ≤ δ) (z : Option (Fin (m + 1) × ℕ)) :
    (gridGame m δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect (gridDevProfile m z) := by
  have hrefl := fun i => ((gridGame m δ hδ0 hδ1).isBargainingPref i).isPreference.refl
  have hpr : ∀ n : ℕ, proposerAt n ≠ responderAt n := fun n => (responderAt_ne_proposerAt n).symm
  refine isSubgamePerfect_of_cellsD _ _ (gridAccept m z) (gridV m z)
    (fun xs y => gridDevProfile_act_propose m z xs y _) (gridDevProfile_cell z)
    (fun xs y => ?_) (fun xs y hR => ?_) (fun xs y hR => ?_)
  · rcases hd : gridDev m z xs with _ | i
    · rw [gridV_of_none hd]
      by_cases hy : y = gridPath m z xs.length
      · cases ha : gridAgree m z xs.length
        · have hR : ¬gridAccept m z xs y := by simp [gridAccept_of_none hd, hy, ha]
          have hV' : gridV m z (xs ++ [y]) = z :=
            gridV_of_none (by rw [gridDev_append_of_none hd]; simp [hy, ha])
          simp only [hR, ↓reduceIte, hV']
          exact hrefl _ _
        · have hR : gridAccept m z xs y := by simp [gridAccept_of_none hd, hy, ha]
          simp only [hR, ↓reduceIte]
          rw [eq_of_gridAgree ha, ← hy]
          exact hrefl _ _
      · have hV' : gridV m z (xs ++ [y]) =
            some (gridB m (responderAt xs.length), xs.length + 1) := by
          rw [gridV_of_some (i := proposerAt xs.length)
            (by rw [gridDev_append_of_none hd]; simp [hy]), otherPlayer_proposerAt]
          simp
        split_ifs with hR
        · rw [gridAccept_of_none hd] at hR
          simp only [hy, ↓reduceIte] at hR
          rw [gridShare_gridB_self hm] at hR
          refine grid_zero' m hδ0 hδ1 ?_ z xs.length
          have h1 := gridShare_add m xs.length y
          have h2 := gridShare_le_one m (responderAt xs.length) y
          have h3 := gridShare_nonneg m (proposerAt xs.length) y
          linarith
        · rw [hV']
          exact grid_zero hm hδ0 hδ1 (hpr _) z _
    · rw [gridV_of_some hd, gridV_of_some (gridDev_append_of_some hd y)]
      simp only [List.length_append, List.length_singleton]
      split_ifs with hR
      · exact grid_P_acc m hδ0 hδ1 ((gridAccept_of_some hd y).mp hR)
      · exact ((gridGame m δ hδ0 hδ1).isBargainingPref _).time_valuable _ _
  · rcases hd : gridDev m z xs with _ | i
    · by_cases hy : y = gridPath m z xs.length
      · have ha : gridAgree m z xs.length = true := by
          have := (gridAccept_of_none hd y).mp hR
          simpa [hy] using this
        rw [gridV_of_some (i := responderAt xs.length)
          (by rw [gridDev_append_of_none hd]; simp [hy, ha]), otherPlayer_responderAt]
        exact grid_zero hm hδ0 hδ1 (hpr _).symm _ _
      · have hR' := (gridAccept_of_none hd y).mp hR
        simp only [hy, ↓reduceIte] at hR'
        rw [gridV_of_some (i := proposerAt xs.length)
          (by rw [gridDev_append_of_none hd]; simp [hy]), otherPlayer_proposerAt]
        simp only [List.length_append, List.length_singleton]
        exact grid_A m hδ0 hδ1 hR'
    · rw [gridV_of_some (gridDev_append_of_some hd y)]
      simp only [List.length_append, List.length_singleton]
      exact grid_A m hδ0 hδ1 ((gridAccept_of_some hd y).mp hR)
  · rcases hd : gridDev m z xs with _ | i
    · by_cases hy : y = gridPath m z xs.length
      · have ha : gridAgree m z xs.length = false := by
          by_contra ha
          simp only [Bool.not_eq_false] at ha
          exact hR ((gridAccept_of_none hd y).mpr (by simp [hy, ha]))
        rw [gridV_of_none (by rw [gridDev_append_of_none hd]; simp [hy, ha]), hy,
          gridPath_of_not_agree ha]
        exact grid_zero hm hδ0 hδ1 (hpr _).symm _ _
      · have hR' : ¬gridShare m (responderAt xs.length) (gridB m (responderAt xs.length)) ≤
            gridShare m (responderAt xs.length) y := fun h =>
          hR ((gridAccept_of_none hd y).mpr (by simp only [hy, ↓reduceIte]; exact h))
        rw [gridV_of_some (i := proposerAt xs.length)
          (by rw [gridDev_append_of_none hd]; simp [hy]), otherPlayer_proposerAt]
        simp only [List.length_append, List.length_singleton]
        exact grid_B hm hδ0 hδ1 hδ hR'
    · rw [gridV_of_some (gridDev_append_of_some hd y)]
      simp only [List.length_append, List.length_singleton]
      exact grid_B hm hδ0 hδ1 hδ fun h => hR ((gridAccept_of_some hd y).mpr h)

theorem gridDevProfile_outcome (m : ℕ) (z : Option (Fin (m + 1) × ℕ)) :
    agreementOf ((altOffersForm (Fin (m + 1))).outcome (gridDevProfile m z)).1 = z := by
  rw [agreementOf_outcome_eq_cellFrom, gridDevProfile_cell, gridV_of_none rfl]

/-- **Exercise 128.1 [b]** (O&R, p. 128). If `δ` is close enough to `1` (here: `δ ≥ 1 − ε`),
then for every outcome `z ∈ (X × T) ∪ {D}` there is a subgame perfect equilibrium of `Γ(ε)` with
outcome `z`. Along the path each proposer demands the whole pie (and is rejected) until the
period of agreement, in which the agreement is proposed and accepted (for `z = D` forever); the
first deviator `i` is punished by the equilibrium of [a] for `x = bʲ`, `j ≠ i`, which gives him
nothing. -/
theorem exercise_128_1_b {m : ℕ} (hm : 0 < m) :
    ∃ δbar < 1, ∀ (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1), δbar ≤ δ →
      ∀ z : Option (Fin (m + 1) × ℕ), ∃ s : Profile (altOffersForm (Fin (m + 1))).Strategy,
        (gridGame m δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect s ∧
          agreementOf ((altOffersForm (Fin (m + 1))).outcome s).1 = z := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨1 - 1 / m, by linarith [one_div_pos.mpr hm'], fun δ hδ0 hδ1 hδ z => ?_⟩
  exact ⟨_, gridDevProfile_isSubgamePerfect hm hδ0 hδ1 hδ z, gridDevProfile_outcome m z⟩

/-! #### Exercise 128.1 [c]: as `ε → 0` the SPE payoffs converge to those of `Γ(0)` -/

/-- For every level `c ∈ [0, 1)` there is an agreement giving player `i` a share in
`(c, c + ε]`. -/
theorem grid_exists_share {m : ℕ} (hm : 0 < m) (i : Fin 2) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∃ y : Fin (m + 1), c < gridShare m i y ∧ gridShare m i y ≤ c + 1 / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hcm : 0 ≤ c * m := mul_nonneg hc0 hm'.le
  have hfl := Nat.floor_le hcm
  have hlt := Nat.lt_floor_add_one (c * m)
  have hkm : ⌊c * m⌋₊ < m := (Nat.floor_lt hcm).mpr (by nlinarith)
  set k := ⌊c * m⌋₊ + 1 with hk
  have hkle : k ≤ m := by omega
  have hkR : ((k : ℕ) : ℝ) = (⌊c * m⌋₊ : ℝ) + 1 := by rw [hk]; push_cast; ring
  have key : c < (k : ℝ) / m ∧ (k : ℝ) / m ≤ c + 1 / m := by
    rw [lt_div_iff₀ hm', div_le_iff₀ hm', add_mul, one_div_mul_cancel hm'.ne', hkR]
    constructor <;> linarith
  rcases fin_two_cases i with rfl | rfl
  · exact ⟨⟨k, by omega⟩, by rw [gridShare_zero]; exact key.1, by rw [gridShare_zero]; exact key.2⟩
  · have e : gridShare m 1 ⟨m - k, by omega⟩ = (k : ℝ) / m := by
      rw [gridShare_one]
      simp only
      rw [Nat.cast_sub hkle]
      field_simp
      ring
    exact ⟨⟨m - k, by omega⟩, by rw [e]; exact key.1, by rw [e]; exact key.2⟩

theorem grid_contPay_mem (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (s : Profile (altOffersForm (Fin (m + 1))).Strategy) (xs : List (Fin (m + 1))) (i : Fin 2) :
    contPay δ (gridShare m i) s xs ∈ Set.Icc 0 1 := by
  rcases contPay_cases hδ0 s xs with h | ⟨x, j, h⟩
  · rw [h]
    exact ⟨le_rfl, zero_le_one⟩
  · rw [h]
    have hj : δ ^ j ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
    have h0 := gridShare_nonneg m i x
    have h1 := gridShare_le_one m i x
    exact ⟨mul_nonneg (pow_nonneg hδ0.le j) h0, by nlinarith [pow_nonneg hδ0.le j]⟩

/-- The two players' continuation payoffs share at most one pie. -/
theorem grid_contPay_add (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (s : Profile (altOffersForm (Fin (m + 1))).Strategy) (xs : List (Fin (m + 1))) (n : ℕ) :
    contPay δ (gridShare m (proposerAt n)) s xs + contPay δ (gridShare m (responderAt n)) s xs ≤
      1 := by
  rcases contPay_cases hδ0 s xs with h | ⟨x, j, h⟩
  · rw [h, h]
    norm_num
  · rw [h, h, ← mul_add, gridShare_add]
    simpa using pow_le_one₀ (n := j) hδ0.le hδ1.le

theorem grid_contPay_mem_speValues {m : ℕ} {δ : ℝ} {hδ0 : 0 < δ} {hδ1 : δ < 1}
    {s : Profile (altOffersForm (Fin (m + 1))).Strategy}
    (hs : (gridGame m δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect s) (xs : List (Fin (m + 1)))
    (y : Fin (m + 1)) :
    contPay δ (gridShare m (responderAt xs.length)) s (xs ++ [y]) ∈
      speValues (gridGame m δ hδ0 hδ1) δ (gridShare m) (responderAt xs.length) := by
  have := contPay_mem_speValues (δ := δ) (u := gridShare m) hs (xs ++ [y])
  simpa [proposerAt_succ] using this

theorem grid_speValues_subset (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : Fin 2) :
    speValues (gridGame m δ hδ0 hδ1) δ (gridShare m) i ⊆ Set.Icc 0 1 := by
  rintro v ⟨s, -, xs, -, rfl⟩
  exact grid_contPay_mem m hδ0 hδ1 s xs i

/-- The step behind (123.2) in `Γ(ε)`: the proposer can offer the responder `r` a share in
`(δ Mᵣ, δ Mᵣ + ε]`, which `r` must accept, so the proposer gets at least `1 − δ Mᵣ − ε`. -/
theorem grid_lower {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {s : Profile (altOffersForm (Fin (m + 1))).Strategy}
    (hs : (gridGame m δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect s) (xs : List (Fin (m + 1))) :
    1 - δ * speSup (gridGame m δ hδ0 hδ1) δ (gridShare m) (responderAt xs.length) - 1 / m ≤
      contPay δ (gridShare m (proposerAt xs.length)) s xs := by
  set r := responderAt xs.length with hr
  have hsub := grid_speValues_subset m hδ0 hδ1 r
  have hbdd : BddAbove (speValues (gridGame m δ hδ0 hδ1) δ (gridShare m) r) :=
    ⟨1, fun _ hv => (hsub hv).2⟩
  have hmem := grid_contPay_mem_speValues hs xs
  have hS0 : 0 ≤ speSup (gridGame m δ hδ0 hδ1) δ (gridShare m) r :=
    (hsub (hmem 0)).1.trans (le_csSup hbdd (hmem 0))
  have hS1 : speSup (gridGame m δ hδ0 hδ1) δ (gridShare m) r ≤ 1 :=
    csSup_le ⟨_, hmem 0⟩ fun _ hv => (hsub hv).2
  obtain ⟨y, hy1, hy2⟩ := grid_exists_share hm r (mul_nonneg hδ0.le hS0)
    (by nlinarith)
  have hlt : δ * contPay δ (gridShare m r) s (xs ++ [y]) < gridShare m r y :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_csSup hbdd (hmem y)) hδ0.le) hy1
  obtain ⟨-, hacc⟩ := spe_accept_of_lt hδ0 (gridGame_rep m hδ0 hδ1) hs xs y hlt
  have := spe_propPay_le hδ0 (gridGame_rep m hδ0 hδ1) hs xs y
  rw [hacc] at this
  have hsum := gridShare_add m xs.length y
  linarith

/-- The step behind (124.1) in `Γ(ε)`: the responder `r` can reject, which gives him at least
`δ mᵣ`, so the proposer gets at most `1 − δ mᵣ`. -/
theorem grid_upper (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {s : Profile (altOffersForm (Fin (m + 1))).Strategy}
    (hs : (gridGame m δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect s) (xs : List (Fin (m + 1))) :
    contPay δ (gridShare m (proposerAt xs.length)) s xs ≤
      1 - δ * speInf (gridGame m δ hδ0 hδ1) δ (gridShare m) (responderAt xs.length) := by
  have hsub := grid_speValues_subset m hδ0 hδ1 (responderAt xs.length)
  have hbdd : BddBelow (speValues (gridGame m δ hδ0 hδ1) δ (gridShare m)
      (responderAt xs.length)) := ⟨0, fun _ hv => (hsub hv).1⟩
  obtain ⟨x, -, hx⟩ := contPay_eq_propPay (δ := δ) s xs (isNonterminal_rounds_of xs 0)
  have h1 := (spe_le_propPay hδ0 (gridGame_rep m hδ0 hδ1) hs xs x).2
  rw [← hx] at h1
  have hinf : speInf (gridGame m δ hδ0 hδ1) δ (gridShare m) (responderAt xs.length) ≤
      contPay δ (gridShare m (responderAt xs.length)) s (xs ++ [x]) :=
    csInf_le hbdd (grid_contPay_mem_speValues hs xs x)
  have hsum := grid_contPay_add m hδ0 hδ1 s xs xs.length
  have := mul_le_mul_of_nonneg_left hinf hδ0.le
  linarith

/-- The bounds of the Shaked-Sutton argument in `Γ(ε)`: with `Mᵢ`, `mᵢ` the supremum and
infimum of `i`'s SPE payoffs as proposer, `(1 − δ²) mᵢ ≥ 1 − δ − ε` and
`(1 − δ²) Mᵢ ≤ 1 − δ + δ ε` (the bounds of `Γ(0)`, `mᵢ = Mᵢ = 1/(1 + δ)`, up to `ε/(1 − δ²)`). -/
theorem grid_spe_bounds {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {s : Profile (altOffersForm (Fin (m + 1))).Strategy}
    (hs : (gridGame m δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect s) (i : Fin 2) :
    1 - δ - 1 / m ≤ (1 - δ ^ 2) * speInf (gridGame m δ hδ0 hδ1) δ (gridShare m) i ∧
      (1 - δ ^ 2) * speSup (gridGame m δ hδ0 hδ1) δ (gridShare m) i ≤ 1 - δ + δ * (1 / m) := by
  set G := gridGame m δ hδ0 hδ1
  have hne : ∀ j : Fin 2, (speValues G δ (gridShare m) j).Nonempty := by
    intro j
    obtain ⟨xs, hxs⟩ := exists_proposerAt j (0 : Fin (m + 1))
    exact ⟨_, s, hs, xs, hxs, rfl⟩
  have hbA : ∀ j, BddAbove (speValues G δ (gridShare m) j) := fun j =>
    ⟨1, fun _ hv => (grid_speValues_subset m hδ0 hδ1 j hv).2⟩
  have hbB : ∀ j, BddBelow (speValues G δ (gridShare m) j) := fun j =>
    ⟨0, fun _ hv => (grid_speValues_subset m hδ0 hδ1 j hv).1⟩
  -- the four inequalities
  have hL : ∀ j k : Fin 2, (∀ n, proposerAt n = j → responderAt n = k) →
      1 - δ * speSup G δ (gridShare m) k - 1 / m ≤ speInf G δ (gridShare m) j := by
    intro j k hjk
    refine le_csInf (hne j) ?_
    rintro v ⟨s', hs', xs, hp, rfl⟩
    have := grid_lower hm hδ0 hδ1 hs' xs
    rwa [hp, hjk _ hp] at this
  have hU : ∀ j k : Fin 2, (∀ n, proposerAt n = j → responderAt n = k) →
      speSup G δ (gridShare m) j ≤ 1 - δ * speInf G δ (gridShare m) k := by
    intro j k hjk
    refine csSup_le (hne j) ?_
    rintro v ⟨s', hs', xs, hp, rfl⟩
    have := grid_upper m hδ0 hδ1 hs' xs
    rwa [hp, hjk _ hp] at this
  have h01 : ∀ n, proposerAt n = 0 → responderAt n = 1 := fun n h =>
    (proposerAt_eq_zero_iff n).mp h
  have h10 : ∀ n, proposerAt n = 1 → responderAt n = 0 := fun n h =>
    (proposerAt_eq_one_iff n).mp h
  have L0 := hL 0 1 h01
  have L1 := hL 1 0 h10
  have U0 := hU 0 1 h01
  have U1 := hU 1 0 h10
  have hδ := hδ0.le
  rcases fin_two_cases i with rfl | rfl
  · constructor
    · nlinarith [mul_le_mul_of_nonneg_left U1 hδ]
    · nlinarith [mul_le_mul_of_nonneg_left L1 hδ]
  · constructor
    · nlinarith [mul_le_mul_of_nonneg_left U0 hδ]
    · nlinarith [mul_le_mul_of_nonneg_left L0 hδ]

/-- **Exercise 128.1 [c]** (O&R, p. 128), with explicit bounds: if `ε = 1/m < (1 − δ)²` then in
every subgame perfect equilibrium of `Γ(ε)` agreement is reached immediately, on an agreement `x`
whose shares are within `ε/(1 − δ²)` of `1/(1 + δ)` and `δ/(1 + δ)`. -/
theorem exercise_128_1_c_bounds {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε : 1 / (m : ℝ) < (1 - δ) ^ 2) {s : Profile (altOffersForm (Fin (m + 1))).Strategy}
    (hs : (gridGame m δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect s) :
    ∃ x : Fin (m + 1), agreementOf ((altOffersForm (Fin (m + 1))).outcome s).1 = some (x, 0) ∧
      |gridShare m 0 x - 1 / (1 + δ)| ≤ (1 / m) / (1 - δ ^ 2) ∧
      |gridShare m 1 x - δ / (1 + δ)| ≤ (1 / m) / (1 - δ ^ 2) := by
  set G := gridGame m δ hδ0 hδ1
  have hd2 : 0 < 1 - δ ^ 2 := by nlinarith
  obtain ⟨hl0, hu0⟩ := grid_spe_bounds hm hδ0 hδ1 hs 0
  obtain ⟨hl1, -⟩ := grid_spe_bounds hm hδ0 hδ1 hs 1
  have hbB : ∀ j, BddBelow (speValues G δ (gridShare m) j) := fun j =>
    ⟨0, fun _ hv => (grid_speValues_subset m hδ0 hδ1 j hv).1⟩
  have hbA : ∀ j, BddAbove (speValues G δ (gridShare m) j) := fun j =>
    ⟨1, fun _ hv => (grid_speValues_subset m hδ0 hδ1 j hv).2⟩
  have hmem0 : contPay δ (gridShare m 0) s [] ∈ speValues G δ (gridShare m) 0 :=
    contPay_mem_speValues (δ := δ) (u := gridShare m) hs []
  have hv0l : speInf G δ (gridShare m) 0 ≤ contPay δ (gridShare m 0) s [] :=
    csInf_le (hbB 0) hmem0
  have hv0u : contPay δ (gridShare m 0) s [] ≤ speSup G δ (gridShare m) 0 :=
    le_csSup (hbA 0) hmem0
  obtain ⟨x, hx, hc⟩ := cellFrom_rounds_eq s [] (isNonterminal_rounds_of [] (0 : Fin (m + 1)))
  rcases cellFrom_propose_cases s [] x with ⟨-, h⟩ | ⟨-, h⟩
  · rw [h] at hc
    have hv : contPay δ (gridShare m 0) s [] = gridShare m 0 x := by
      rw [contPay_of_some hδ0 _ (j := 0) (by rw [hc]; rfl)]
      simp
    rw [hv] at hv0l hv0u
    have hsum := gridShare_add m 0 x
    simp only [proposerAt, responderAt, Even.zero, ↓reduceIte] at hsum
    have e1 : 1 / (1 + δ) = (1 - δ) / (1 - δ ^ 2) := by
      field_simp
      ring
    have e2 : δ / (1 + δ) = 1 - (1 - δ) / (1 - δ ^ 2) := by
      field_simp
      ring
    have hlo : (1 - δ - 1 / m) / (1 - δ ^ 2) ≤ gridShare m 0 x := by
      rw [div_le_iff₀ hd2]
      nlinarith
    have hhi : gridShare m 0 x ≤ (1 - δ + δ * (1 / m)) / (1 - δ ^ 2) := by
      rw [le_div_iff₀ hd2]
      nlinarith
    have hm1 : (0 : ℝ) ≤ 1 / m := by positivity
    have hδm : δ * (1 / m) ≤ 1 / m := by nlinarith
    refine ⟨x, by rw [agreementOf_outcome_eq_cellFrom, hc]; rfl, ?_, ?_⟩
    · rw [e1, abs_le]
      constructor
      · rw [sub_div] at hlo
        linarith
      · have : (1 - δ + δ * (1 / m)) / (1 - δ ^ 2) ≤
            (1 - δ) / (1 - δ ^ 2) + 1 / m / (1 - δ ^ 2) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hd2.le
        linarith
    · rw [e2, abs_le]
      constructor
      · have : (1 - δ + δ * (1 / m)) / (1 - δ ^ 2) ≤
            (1 - δ) / (1 - δ ^ 2) + 1 / m / (1 - δ ^ 2) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hd2.le
        linarith
      · rw [sub_div] at hlo
        linarith
  · exfalso
    rw [h] at hc
    -- player 1's payoff is at most `δ (1 − m₂)`
    have hpay : contPay δ (gridShare m 0) s [] = δ * contPay δ (gridShare m 0) s [x] := by
      simp only [contPay, hc, List.length_nil, pow_zero, div_one, List.nil_append,
        List.length_singleton, pow_one]
      rcases hcx : cellFrom s (rounds [x]) (rounds_mem _) with _ | ⟨y, k⟩
      · simp
      · simp only [discVal_some]
        field_simp
    have hmem1 : contPay δ (gridShare m 1) s [x] ∈ speValues G δ (gridShare m) 1 := by
      have := contPay_mem_speValues (δ := δ) (u := gridShare m) hs [x]
      simpa [proposerAt] using this
    have hm1 : speInf G δ (gridShare m) 1 ≤ contPay δ (gridShare m 1) s [x] :=
      csInf_le (hbB 1) hmem1
    have hsum := grid_contPay_add m hδ0 hδ1 s [x] 1
    simp only [proposerAt, responderAt, Nat.not_even_one, ↓reduceIte] at hsum
    rw [hpay] at hv0l
    have h3 : (1 - δ ^ 2) * contPay δ (gridShare m 0) s [x] ≤
        (1 - δ ^ 2) * (1 - speInf G δ (gridShare m) 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hd2.le
    nlinarith

/-- **Exercise 128.1 [c]** (O&R, p. 128). For every `δ ∈ (0, 1)` and `η > 0` there is `ε̄ > 0`
such that if `ε = 1/m < ε̄` then, for each player `i`, the difference between `i`'s payoff in
every subgame perfect equilibrium of `Γ(ε)` and his payoff in the unique subgame perfect
equilibrium of `Γ(0)` (the split-the-pie game `linPieGame` with `δ₁ = δ₂ = δ`, Example 125.1)
is less than `η`, and agreement is reached immediately. (`ε̄ = min ((1 − δ)², η (1 − δ²))`.) -/
theorem exercise_128_1_c {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ εbar > 0, ∀ m : ℕ, 0 < m → 1 / (m : ℝ) < εbar →
      ∀ s : Profile (altOffersForm (Fin (m + 1))).Strategy,
        (gridGame m δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect s →
        (∃ x, agreementOf ((altOffersForm (Fin (m + 1))).outcome s).1 = some (x, 0)) ∧
        ∀ s0 : Profile (altOffersForm Pie).Strategy,
          (linPieGame (fun _ => δ) (fun _ => hδ0) (fun _ => hδ1)).toExtensiveGame.IsSubgamePerfect
            s0 → ∀ i : Fin 2,
            |discVal δ (gridShare m i) (agreementOf ((altOffersForm (Fin (m + 1))).outcome s).1) -
              discVal δ (fun y : Pie => y.1 i) (agreementOf ((altOffersForm Pie).outcome s0).1)| <
              η := by
  have hd2 : 0 < 1 - δ ^ 2 := by nlinarith
  refine ⟨min ((1 - δ) ^ 2) (η * (1 - δ ^ 2)), lt_min (by nlinarith) (mul_pos hη hd2),
    fun m hm hε s hs => ?_⟩
  obtain ⟨x, hx, h0, h1⟩ := exercise_128_1_c_bounds hm hδ0 hδ1
    (lt_of_lt_of_le hε (min_le_left _ _)) hs
  have hεη : 1 / (m : ℝ) / (1 - δ ^ 2) < η := by
    rw [div_lt_iff₀ hd2]
    exact lt_of_lt_of_le hε (min_le_right _ _)
  refine ⟨⟨x, hx⟩, fun s0 hs0 i => ?_⟩
  obtain ⟨hout, ha⟩ := claim_7_3_w_outcome (fun _ => hδ0) (fun _ => hδ1) hs0
  have hw := (claim_7_3_w hδ0 hδ1).1
  rw [hx, hout, discVal_some, discVal_some, pow_zero, one_mul, one_mul]
  have hsum := (ex125x fun _ => δ).add_eq_one
  rcases fin_two_cases i with rfl | rfl
  · rw [ha, hw]
    exact lt_of_le_of_lt h0 hεη
  · have e : (ex125x fun _ => δ).1 1 = δ / (1 + δ) := by
      have h0' : (ex125x fun _ => δ).1 0 = 1 / (1 + δ) := by rw [ha, hw]
      have h1d : (1 : ℝ) + δ ≠ 0 := by linarith
      rw [show (ex125x fun _ => δ).1 1 = 1 - (ex125x fun _ => δ).1 0 by linarith, h0',
        eq_div_iff h1d, sub_mul, one_div_mul_cancel h1d]
      ring
    rw [e]
    exact lt_of_le_of_lt h1 hεη

end OR.BargainingGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A model in which there is a risk of breakdown (O&R §7.4.4, pp. 129-130)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 7, §7.4.4 "A Model in Which There Is
a Risk of Breakdown" (pp. 129-130).

* **The game** (pp. 129-130): actions `BkAct X` (the actions of the alternating offers game and
  chance's `C`, `B`), the histories of types I-III, V, VI (`IsBkHist`, `isBkHist_concat`) and IV
  (`bk_infinite_history`), the player function `bkPlayer` (`none` = chance), the game form with
  chance moves `bkForm X α` (project 05's `ChanceGameForm`; `α : BkProb = (0, 1)`).
* **The outcome lottery** (infinite horizon): project 05's `outcomeLottery` is defined through a
  finite horizon bound, so we construct the lottery over terminal histories reached from `g`
  directly: the number of continuations before the first breakdown is geometric (`bkGeom`), and
  given it the play is deterministic (`fillBk`); `bkLottery`. It agrees with project 05's step
  lotteries: `bkLottery_eq_bind_stepLottery`, `bkLottery_eq_bind_playLottery`. Infinite
  histories have probability `0` (`claim_7_4_k`), so `D` need not be ranked
  (`claim_7_4_k_rank`).
* **Preferences and SPE** (p. 130): von Neumann-Morgenstern utilities of the agreement reached,
  `uᵢ(B) = 0` (`bkPay`, `bkExpect`, `bkGame`, a project 05 `ChanceGame`); `BkIsSPE`.
* **The bridge** `bkIsSPE_iff`: `s` is an SPE iff `toAlt s` is an SPE of the bargaining game of
  alternating offers with preferences represented by `(1 − α)ᵗ uᵢ(x)` — the risk of breakdown
  is a common discount factor `δ = 1 − α`. Its proof computes expected payoffs from the outcome
  calculus `bkOutSpec_main` (`bkExpect_brounds`, `bkExpect_bpropose`).
* **Exercise 130.2**: `exercise_130_2` (via Proposition 122.1 through the bridge), instances
  `exercise_130_2_splitThePie`, `exercise_130_2_linear`.
* **The example** (p. 130): `claim_7_4_l` (split-the-pie with concave continuous `wᵢ`, via MWG
  Exercise 22.E.11(a) with `δ = 1 − α`), `claim_7_4_l_printed_false` (without continuity there
  may be no solution of (130.1)).
* **The limit `α → 0`** (forward reference to §15.4): `claim_7_4_m`, the solutions of (130.1)
  converge to the Nash bargaining solution (MWG Exercise 22.E.11(b) with `δ = 1 − α`).

## Departures

* `D` (type IV) is given utility `0`; this is irrelevant (`claim_7_4_k_rank`).
* Subgame perfection uses the infinite-horizon lottery `bkLottery` in place of project 05's
  finite-horizon `outcomeLottery` (otherwise it is project 05's `ChanceGame.IsSubgamePerfect`).
* Exercise 130.2 is proved under the analogs `BkHyp` of the corrected hypotheses of Proposition
  122.1 (`RubinsteinHyp`: continuity, `X` connected with two agreements, A2, A3 and the frontier
  hypothesis) together with the book's: `uᵢ ≥ 0`, `uᵢ(B) = 0` and a unique pair of efficient
  agreements satisfying (130.1).
* The example of p. 130 needs `wᵢ` continuous (`claim_7_4_l_printed_false`).
-/

namespace OR.BargainingGames

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation

variable {X : Type*}

/-! ### Histories of the game with a risk of breakdown -/

/-- The actions of the bargaining game with a risk of breakdown: `Sum.inl a` for an action `a`
of the bargaining game of alternating offers (a proposal `Sum.inl x`, `A = Sum.inr true`,
`R = Sum.inr false`), and chance's actions `C = Sum.inr false` (bargaining continues) and
`B = Sum.inr true` (breakdown). -/
abbrev BkAct (X : Type*) : Type _ := (X ⊕ Bool) ⊕ Bool

/-- The rounds `(x⁰, R, C, x¹, R, C, …, xᵗ, R, C)` of rejected proposals in the game with a
risk of breakdown (each `R` of `rounds` followed by chance's `C`). -/
def brounds : List X → List (BkAct X)
  | [] => []
  | x :: xs => Sum.inl (Sum.inl x) :: Sum.inl (Sum.inr false) :: Sum.inr false :: brounds xs

@[simp] theorem brounds_nil : brounds ([] : List X) = [] := rfl

@[simp] theorem brounds_cons (x : X) (xs : List X) :
    brounds (x :: xs) =
      Sum.inl (Sum.inl x) :: Sum.inl (Sum.inr false) :: Sum.inr false :: brounds xs := rfl

@[simp] theorem length_brounds (xs : List X) : (brounds xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [brounds_cons, List.length_cons, ih]; ring

theorem brounds_concat (xs : List X) (x : X) :
    brounds (xs ++ [x]) =
      brounds xs ++ [Sum.inl (Sum.inl x), Sum.inl (Sum.inr false), Sum.inr false] := by
  induction xs with
  | nil => rfl
  | cons y xs ih => simp [ih]

/-- **Definition** (O&R, §7.4.4, pp. 129-130), the finite histories: those of type I
`(x⁰, R, C, …, xᵗ⁻¹, R, C)`, type II `(…, xᵗ)`, type III `(…, xᵗ, A)`, type V `(…, xᵗ, R)`
(after which chance moves) and type VI `(…, xᵗ, R, B)` (breakdown). The infinite histories
(type IV) are project 05's `IsInfiniteHistory`. -/
def IsBkHist (g : List (BkAct X)) : Prop :=
  ∃ xs, g = brounds xs ∨ ∃ y, g = brounds xs ++ [Sum.inl (Sum.inl y)] ∨
    g = brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr true)] ∨
    g = brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false)] ∨
    g = brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false), Sum.inr true]

theorem isBkHist_cons3 (x : X) {g : List (BkAct X)} (hg : IsBkHist g) :
    IsBkHist (Sum.inl (Sum.inl x) :: Sum.inl (Sum.inr false) :: Sum.inr false :: g) := by
  obtain ⟨xs, rfl | ⟨y, rfl | rfl | rfl | rfl⟩⟩ := hg
  · exact ⟨x :: xs, Or.inl rfl⟩
  · exact ⟨x :: xs, Or.inr ⟨y, Or.inl rfl⟩⟩
  · exact ⟨x :: xs, Or.inr ⟨y, Or.inr (Or.inl rfl)⟩⟩
  · exact ⟨x :: xs, Or.inr ⟨y, Or.inr (Or.inr (Or.inl rfl))⟩⟩
  · exact ⟨x :: xs, Or.inr ⟨y, Or.inr (Or.inr (Or.inr rfl))⟩⟩

/-- The tails of the finite histories after `brounds xs`: prefixes of `(y, R, B)` or `(y, A)`. -/
def IsBkTail (t : List (BkAct X)) : Prop :=
  ∃ y, t <+: [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false), Sum.inr true] ∨
    t <+: [Sum.inl (Sum.inl y), Sum.inl (Sum.inr true)]

theorem isBkTail_prefix {p t : List (BkAct X)} (hp : p <+: t) (ht : IsBkTail t) :
    IsBkTail p := by
  obtain ⟨y, ht | ht⟩ := ht
  · exact ⟨y, Or.inl (hp.trans ht)⟩
  · exact ⟨y, Or.inr (hp.trans ht)⟩

/-- The tails are histories (with `xs = []`). -/
theorem isBkHist_of_isBkTail {t : List (BkAct X)} (ht : IsBkTail t) : IsBkHist t := by
  obtain ⟨y, ht | ht⟩ := ht
  · rcases List.prefix_cons_iff.mp ht with rfl | ⟨t₁, rfl, h₁⟩
    · exact ⟨[], Or.inl rfl⟩
    rcases List.prefix_cons_iff.mp h₁ with rfl | ⟨t₂, rfl, h₂⟩
    · exact ⟨[], Or.inr ⟨y, Or.inl rfl⟩⟩
    rcases List.prefix_cons_iff.mp h₂ with rfl | ⟨t₃, rfl, h₃⟩
    · exact ⟨[], Or.inr ⟨y, Or.inr (Or.inr (Or.inl rfl))⟩⟩
    rw [List.prefix_nil.mp h₃]
    exact ⟨[], Or.inr ⟨y, Or.inr (Or.inr (Or.inr rfl))⟩⟩
  · rcases List.prefix_cons_iff.mp ht with rfl | ⟨t₁, rfl, h₁⟩
    · exact ⟨[], Or.inl rfl⟩
    rcases List.prefix_cons_iff.mp h₁ with rfl | ⟨t₂, rfl, h₂⟩
    · exact ⟨[], Or.inr ⟨y, Or.inl rfl⟩⟩
    rw [List.prefix_nil.mp h₂]
    exact ⟨[], Or.inr ⟨y, Or.inr (Or.inl rfl)⟩⟩

theorem isBkHist_of_prefix_brounds {t : List (BkAct X)} (ht : IsBkTail t) :
    ∀ (xs : List X) {p : List (BkAct X)}, p <+: brounds xs ++ t → IsBkHist p
  | [], _, hp => isBkHist_of_isBkTail (isBkTail_prefix hp ht)
  | x :: xs, p, hp => by
    simp only [brounds_cons, List.cons_append] at hp
    rcases List.prefix_cons_iff.mp hp with rfl | ⟨p₁, rfl, hp₁⟩
    · exact ⟨[], Or.inl rfl⟩
    rcases List.prefix_cons_iff.mp hp₁ with rfl | ⟨p₂, rfl, hp₂⟩
    · exact ⟨[], Or.inr ⟨x, Or.inl rfl⟩⟩
    rcases List.prefix_cons_iff.mp hp₂ with rfl | ⟨p₃, rfl, hp₃⟩
    · exact ⟨[], Or.inr ⟨x, Or.inr (Or.inr (Or.inl rfl))⟩⟩
    exact isBkHist_cons3 x (isBkHist_of_prefix_brounds ht xs hp₃)

theorem isBkHist_of_prefix {p g : List (BkAct X)} (hp : p <+: g) (hg : IsBkHist g) :
    IsBkHist p := by
  obtain ⟨xs, rfl | ⟨y, rfl | rfl | rfl | rfl⟩⟩ := hg
  · rcases xs with _ | ⟨x, xs⟩
    · rw [brounds_nil, List.prefix_nil] at hp
      exact ⟨[], Or.inl hp⟩
    · exact isBkHist_of_prefix_brounds (t := []) ⟨x, Or.inl List.nil_prefix⟩ _
        (by rw [List.append_nil]; exact hp)
  · exact isBkHist_of_prefix_brounds ⟨y, Or.inl (by simp)⟩ xs hp
  · exact isBkHist_of_prefix_brounds ⟨y, Or.inr (List.prefix_refl _)⟩ xs hp
  · exact isBkHist_of_prefix_brounds ⟨y, Or.inl (by simp)⟩ xs hp
  · exact isBkHist_of_prefix_brounds ⟨y, Or.inl (List.prefix_refl _)⟩ xs hp

theorem brounds_injective : Function.Injective (brounds : List X → List (BkAct X)) := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    rcases ys with _ | ⟨y, ys⟩
    · rfl
    · simp at h
  | cons x xs ih =>
    rcases ys with _ | ⟨y, ys⟩
    · simp at h
    · simp only [brounds_cons, List.cons.injEq, Sum.inl.injEq] at h
      rw [h.1, ih h.2.2.2]

/-- Two histories `brounds xs ++ l` and `brounds ys ++ l'` with the same number of rounds agree
in their rounds and their tails. -/
theorem brounds_append_eq {xs ys : List X} {l l' : List (BkAct X)}
    (h : brounds xs ++ l = brounds ys ++ l') (hlen : xs.length = ys.length) :
    xs = ys ∧ l = l' := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [hlen])
  exact ⟨brounds_injective h1, h2⟩

/-- The same with short tails: the number of rounds is determined by the length. -/
theorem brounds_append_eq_short {xs ys : List X} {l l' : List (BkAct X)}
    (h : brounds xs ++ l = brounds ys ++ l') (hl : l.length < 3) (hl' : l'.length < 3) :
    xs = ys ∧ l = l' := by
  have e := congrArg List.length h
  simp only [List.length_append, length_brounds] at e
  exact brounds_append_eq h (by omega)

/-! ### The game form (O&R §7.4.4, pp. 129-130) -/

/-- Chance's action `C` (bargaining continues), as an indicator. -/
def isCont : BkAct X → Bool
  | Sum.inr false => true
  | _ => false

/-- The number of `C`s in a history: the number of the current period. -/
def cntC (g : List (BkAct X)) : ℕ := g.countP isCont

theorem cntC_append (g g' : List (BkAct X)) : cntC (g ++ g') = cntC g + cntC g' :=
  List.countP_append

@[simp] theorem cntC_inl (a : X ⊕ Bool) : cntC [(Sum.inl a : BkAct X)] = 0 := rfl

@[simp] theorem cntC_cont : cntC [(Sum.inr false : BkAct X)] = 1 := rfl

@[simp] theorem cntC_break : cntC [(Sum.inr true : BkAct X)] = 0 := rfl

@[simp] theorem cntC_round (a b : X ⊕ Bool) :
    cntC [(Sum.inl a : BkAct X), Sum.inl b, Sum.inr false] = 1 := rfl

@[simp] theorem cntC_pair (a b : X ⊕ Bool) : cntC [(Sum.inl a : BkAct X), Sum.inl b] = 0 :=
  rfl

@[simp] theorem cntC_brounds (xs : List X) : cntC (brounds xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [brounds_cons, show ∀ (a b c : BkAct X) (l : List (BkAct X)), a :: b :: c :: l =
      [a] ++ [b] ++ [c] ++ l from fun _ _ _ _ => rfl, cntC_append, cntC_append, cntC_append, ih]
    simp only [cntC_inl, cntC_cont, List.length_cons]
    omega

/-- The player function of the game with a risk of breakdown (O&R, §7.4.4, p. 129; `none` is
chance): after a history of type I in period `t` (`t` = the number of `C`s) the proposer of
period `t`, after a type II history the responder of period `t`, and after a type V history
(ending in `R`) chance. -/
def bkPlayer (g : List (BkAct X)) : Option (Fin 2) :=
  match g.getLast? with
  | some (Sum.inl (Sum.inr false)) => none
  | some (Sum.inl (Sum.inl _)) => some (responderAt (cntC g))
  | _ => some (proposerAt (cntC g))

theorem bkPlayer_brounds (xs : List X) : bkPlayer (brounds xs) = some (proposerAt xs.length) := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨ys, y, rfl⟩
  · rfl
  · simp [bkPlayer, List.concat_eq_append, brounds_concat, cntC_append]

theorem bkPlayer_propose (xs : List X) (y : X) :
    bkPlayer (brounds xs ++ [Sum.inl (Sum.inl y)]) = some (responderAt xs.length) := by
  simp [bkPlayer, cntC_append]

theorem bkPlayer_reject (xs : List X) (y : X) :
    bkPlayer (brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false)]) = none := by
  simp [bkPlayer]

/-- **Definition** (O&R, §7.4.4, pp. 129-130). The extensive game form (with perfect information
and chance moves) of the bargaining game of alternating offers in which, after each rejection,
chance ends the game (`B`) or lets bargaining continue (`C`): histories `IsBkHist`, player
function `bkPlayer` (`none` = chance). -/
def bkTree (X : Type*) : ExtensiveGameForm (Option (Fin 2)) (BkAct X) where
  H := {g | IsBkHist g}
  nil_mem := ⟨[], Or.inl rfl⟩
  mem_of_append_mem h h' hm := isBkHist_of_prefix (List.prefix_append h h') hm
  player := bkPlayer

@[simp] theorem bkTree_player (g : List (BkAct X)) : (bkTree X).player g = bkPlayer g := rfl

theorem mem_bkTree_H {g : List (BkAct X)} : g ∈ (bkTree X).H ↔ IsBkHist g := Iff.rfl

theorem brounds_mem (xs : List X) : brounds xs ∈ (bkTree X).H := ⟨xs, Or.inl rfl⟩

theorem bpropose_mem (xs : List X) (y : X) :
    brounds xs ++ [Sum.inl (Sum.inl y)] ∈ (bkTree X).H := ⟨xs, Or.inr ⟨y, Or.inl rfl⟩⟩

theorem baccept_mem (xs : List X) (y : X) :
    brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr true)] ∈ (bkTree X).H :=
  ⟨xs, Or.inr ⟨y, Or.inr (Or.inl rfl)⟩⟩

theorem breject_mem (xs : List X) (y : X) :
    brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false)] ∈ (bkTree X).H :=
  ⟨xs, Or.inr ⟨y, Or.inr (Or.inr (Or.inl rfl))⟩⟩

theorem bbreak_mem (xs : List X) (y : X) :
    brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false), Sum.inr true] ∈ (bkTree X).H :=
  ⟨xs, Or.inr ⟨y, Or.inr (Or.inr (Or.inr rfl))⟩⟩

theorem brespond_mem (xs : List X) (y : X) (b : Bool) :
    brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr b)] ∈ (bkTree X).H := by
  cases b
  · exact breject_mem xs y
  · exact baccept_mem xs y

theorem bcont_eq (xs : List X) (y : X) :
    brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false), Sum.inr false] =
      brounds (xs ++ [y]) :=
  (brounds_concat xs y).symm

/-- The one-step extensions of a history: after type V chance moves (`C` or `B`), after type I
a proposal, after type II a response. -/
theorem isBkHist_concat {g : List (BkAct X)} {a : BkAct X} (h : IsBkHist (g ++ [a])) :
    (∃ xs y, g = brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false)] ∧
        (a = Sum.inr false ∨ a = Sum.inr true)) ∨
      (∃ xs y, g = brounds xs ∧ a = Sum.inl (Sum.inl y)) ∨
      ∃ xs y b, g = brounds xs ++ [Sum.inl (Sum.inl y)] ∧ a = Sum.inl (Sum.inr b) := by
  obtain ⟨xs, e | ⟨y, e | e | e | e⟩⟩ := h
  · rcases List.eq_nil_or_concat xs with rfl | ⟨ys, y, rfl⟩
    · simp at e
    · rw [List.concat_eq_append, brounds_concat, show ∀ (l : List (BkAct X)) (p q r : BkAct X),
        l ++ [p, q, r] = (l ++ [p, q]) ++ [r] from fun _ _ _ _ => by simp] at e
      obtain ⟨rfl, ha⟩ := List.append_inj' e rfl
      exact Or.inl ⟨ys, y, rfl, Or.inl (List.singleton_inj.mp ha)⟩
  · obtain ⟨rfl, ha⟩ := List.append_inj' e rfl
    exact Or.inr (Or.inl ⟨xs, y, rfl, List.singleton_inj.mp ha⟩)
  · rw [show ∀ (l : List (BkAct X)) (p q : BkAct X), l ++ [p, q] = (l ++ [p]) ++ [q] from
      fun _ _ _ => by simp] at e
    obtain ⟨rfl, ha⟩ := List.append_inj' e rfl
    exact Or.inr (Or.inr ⟨xs, y, true, rfl, List.singleton_inj.mp ha⟩)
  · rw [show ∀ (l : List (BkAct X)) (p q : BkAct X), l ++ [p, q] = (l ++ [p]) ++ [q] from
      fun _ _ _ => by simp] at e
    obtain ⟨rfl, ha⟩ := List.append_inj' e rfl
    exact Or.inr (Or.inr ⟨xs, y, false, rfl, List.singleton_inj.mp ha⟩)
  · rw [show ∀ (l : List (BkAct X)) (p q r : BkAct X), l ++ [p, q, r] = (l ++ [p, q]) ++ [r]
      from fun _ _ _ _ => by simp] at e
    obtain ⟨rfl, ha⟩ := List.append_inj' e rfl
    exact Or.inl ⟨xs, y, rfl, Or.inr (List.singleton_inj.mp ha)⟩

/-- After a history of type I the mover proposes an agreement. -/
theorem brounds_ext {xs : List X} {a : BkAct X} (h : brounds xs ++ [a] ∈ (bkTree X).H) :
    ∃ y, a = Sum.inl (Sum.inl y) := by
  rcases isBkHist_concat h with ⟨ys, y, e, -⟩ | ⟨ys, y, -, rfl⟩ | ⟨ys, y, b, e, -⟩
  · have := (brounds_append_eq_short (l := []) (by simpa using e) (by simp) (by simp)).2
    simp at this
  · exact ⟨y, rfl⟩
  · have := (brounds_append_eq_short (l := []) (by simpa using e) (by simp) (by simp)).2
    simp at this

/-- After a history of type II the mover accepts or rejects. -/
theorem bpropose_ext {xs : List X} {y : X} {a : BkAct X}
    (h : brounds xs ++ [Sum.inl (Sum.inl y)] ++ [a] ∈ (bkTree X).H) :
    ∃ b, a = Sum.inl (Sum.inr b) := by
  rcases isBkHist_concat h with ⟨ys, y', e, -⟩ | ⟨ys, y', e, -⟩ | ⟨ys, y', b, -, rfl⟩
  · have := (brounds_append_eq_short e (by simp) (by simp)).2
    simp at this
  · have := (brounds_append_eq_short (l' := []) (by simpa using e) (by simp) (by simp)).2
    simp at this
  · exact ⟨b, rfl⟩

/-- A history of type III (an acceptance) is terminal. -/
theorem baccept_terminal (xs : List X) (y : X) :
    (bkTree X).IsFiniteTerminal (brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr true)]) := by
  refine ⟨baccept_mem xs y, fun a h => ?_⟩
  rcases isBkHist_concat h with ⟨ys, y', e, -⟩ | ⟨ys, y', e, -⟩ | ⟨ys, y', b, e, -⟩
  · have := (brounds_append_eq_short e (by simp) (by simp)).2
    simp at this
  · have := (brounds_append_eq_short (l' := []) (by simpa using e) (by simp) (by simp)).2
    simp at this
  · have := (brounds_append_eq_short e (by simp) (by simp)).2
    simp at this

/-- A history of type VI (a breakdown) is terminal. -/
theorem bbreak_terminal (xs : List X) (y : X) :
    (bkTree X).IsFiniteTerminal
      (brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false), Sum.inr true]) := by
  refine ⟨bbreak_mem xs y, fun a h => ?_⟩
  rcases isBkHist_concat h with ⟨ys, y', e, -⟩ | ⟨ys, y', e, -⟩ | ⟨ys, y', b, e, -⟩
  · have := congrArg List.length e
    simp only [List.length_append, length_brounds, List.length_cons, List.length_nil] at this
    omega
  · rcases List.eq_nil_or_concat ys with rfl | ⟨zs, z, rfl⟩
    · simp at e
    · rw [List.concat_eq_append, brounds_concat] at e
      have hl := congrArg List.length e
      simp only [List.length_append, length_brounds, List.length_cons, List.length_nil] at hl
      have := (brounds_append_eq e (by omega)).2
      simp at this
  · have := congrArg List.length e
    simp only [List.length_append, length_brounds, List.length_cons, List.length_nil] at this
    omega

/-- The nonterminal histories at which a player moves are those of types I and II. -/
theorem bk_player_cases {g : List (BkAct X)} (hn : (bkTree X).IsNonterminal g) {i : Fin 2}
    (hp : bkPlayer g = some i) :
    (∃ xs, g = brounds xs ∧ i = proposerAt xs.length) ∨
      ∃ xs y, g = brounds xs ++ [Sum.inl (Sum.inl y)] ∧ i = responderAt xs.length := by
  obtain ⟨a, ha⟩ := hn.2
  rcases isBkHist_concat ha with ⟨ys, y, rfl, -⟩ | ⟨ys, y, rfl, -⟩ | ⟨ys, y, b, rfl, -⟩
  · rw [bkPlayer_reject] at hp
    exact absurd hp (by simp)
  · rw [bkPlayer_brounds, Option.some.injEq] at hp
    exact Or.inl ⟨ys, rfl, hp.symm⟩
  · rw [bkPlayer_propose, Option.some.injEq] at hp
    exact Or.inr ⟨ys, y, rfl, hp.symm⟩

/-- The nonterminal histories at which chance moves are those of type V. -/
theorem bk_chance_cases {g : List (BkAct X)} (hn : (bkTree X).IsNonterminal g)
    (hp : bkPlayer g = none) :
    ∃ xs y, g = brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false)] := by
  obtain ⟨a, ha⟩ := hn.2
  rcases isBkHist_concat ha with ⟨ys, y, rfl, -⟩ | ⟨ys, y, rfl, -⟩ | ⟨ys, y, b, rfl, -⟩
  · exact ⟨ys, y, rfl⟩
  · rw [bkPlayer_brounds] at hp
    exact absurd hp (by simp)
  · rw [bkPlayer_propose] at hp
    exact absurd hp (by simp)

theorem isNonterminal_brounds (xs : List X) (y : X) : (bkTree X).IsNonterminal (brounds xs) :=
  ⟨brounds_mem xs, _, bpropose_mem xs y⟩

theorem isNonterminal_bpropose (xs : List X) (y : X) :
    (bkTree X).IsNonterminal (brounds xs ++ [Sum.inl (Sum.inl y)]) :=
  ⟨bpropose_mem xs y, _, by simpa using baccept_mem xs y⟩

theorem isNonterminal_breject (xs : List X) (y : X) :
    (bkTree X).IsNonterminal (brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false)]) :=
  ⟨breject_mem xs y, _, by simpa using bbreak_mem xs y⟩

/-- **Definition** (O&R, §7.4.4, p. 129), the histories of type IV: an infinite history is an
endless sequence of rejected proposals, each followed by chance's `C` (every initial segment of
length `3n` is `brounds ys` for some `n` proposals `ys`). -/
theorem bk_infinite_history (x : ℕ → BkAct X) (hx : (bkTree X).IsInfiniteHistory x) (n : ℕ) :
    ∃ ys : List X, ys.length = n ∧ seqPrefix x (3 * n) = brounds ys := by
  obtain ⟨ys, e | ⟨y, e | e | e | e⟩⟩ := hx (3 * n)
  all_goals have hl := congrArg List.length e
  all_goals simp only [length_seqPrefix, List.length_append, length_brounds, List.length_cons,
    List.length_nil] at hl
  · exact ⟨ys, by omega, e⟩
  · omega
  · omega
  · omega
  · have h1 := hx (3 * n + 1)
    rw [seqPrefix_succ, e] at h1
    exact absurd h1 ((bbreak_terminal ys y).2 _)

/-! ### Chance moves and strategy profiles -/

/-- The probability of breakdown, a number `α ∈ (0, 1)` (O&R, p. 129). -/
abbrev BkProb : Type := Set.Ioo (0 : ℝ) 1

theorem BkProb.pos (α : BkProb) : 0 < (α : ℝ) := α.2.1

theorem BkProb.lt_one (α : BkProb) : (α : ℝ) < 1 := α.2.2

/-- Chance's lottery after each rejection (O&R, p. 129): breakdown `B` with probability `α`,
continuation `C` with probability `1 − α`. -/
noncomputable def bkChance (X : Type*) (α : BkProb) : PMF (BkAct X) :=
  (PMF.ofFintype (fun b : Bool => if b then ENNReal.ofReal α else ENNReal.ofReal (1 - α))
    (by
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add α.pos.le (by linarith [α.lt_one]), add_sub_cancel,
        ENNReal.ofReal_one])).map Sum.inr

theorem bkChance_apply_break (α : BkProb) :
    bkChance X α (Sum.inr true) = ENNReal.ofReal α := by
  rw [bkChance, PMF.map_apply, tsum_eq_single true fun b hb => by simp [hb]]
  simp

theorem bkChance_apply_cont (α : BkProb) :
    bkChance X α (Sum.inr false) = ENNReal.ofReal (1 - α) := by
  rw [bkChance, PMF.map_apply, tsum_eq_single false fun b hb => by simp [hb]]
  simp

theorem bkChance_apply_inl (α : BkProb) (a : X ⊕ Bool) : bkChance X α (Sum.inl a) = 0 := by
  rw [bkChance, PMF.map_apply]
  simp

/-- **Definition** (O&R, §7.4.4, pp. 129-130). The bargaining game of alternating offers with a
risk of breakdown as an extensive game form with perfect information and chance moves (project
05's `ChanceGameForm`): the form `bkTree X`, and after each history of type V chance's lottery
`bkChance X α` over `{B, C}`. -/
noncomputable abbrev bkForm (X : Type*) (α : BkProb) : ChanceGameForm (Fin 2) (BkAct X) where
  form := bkTree X
  chance _ _ := bkChance X α
  chance_mem h hc a ha := by
    obtain ⟨xs, y, rfl⟩ := bk_chance_cases hc.1 hc.2
    rcases a with a | c
    · exact absurd (bkChance_apply_inl α a) ha
    · cases c
      · simpa [bcont_eq] using brounds_mem (xs ++ [y])
      · simpa using bbreak_mem xs y

/-- A strategy profile of the game with a risk of breakdown (one strategy per player; chance's
moves are not part of a profile). It is a profile of `bkForm X α` for every `α`. -/
abbrev BkProfile (X : Type*) : Type _ := Profile fun i : Fin 2 => (bkTree X).Strategy (some i)

open Classical in
/-- The profile of the underlying form in which the players follow `s` and chance plays `B` at
the history of type V of period `m` and `C` at every other one: following it from a history
`h` of period at most `m` is the play in which bargaining breaks down after the rejection in
period `m` (if it lasts that long). -/
noncomputable def fillBk (s : BkProfile X) (m : ℕ) : Profile (bkTree X).Strategy
  | none => fun g => ⟨if cntC g.1 = m then Sum.inr true else Sum.inr false, by
      obtain ⟨xs, y, e⟩ := bk_chance_cases g.2.1 g.2.2
      change g.1 ++ [_] ∈ (bkTree X).H
      rw [e]
      split_ifs
      · simpa using bbreak_mem xs y
      · simpa [bcont_eq] using brounds_mem (xs ++ [y])⟩
  | some i => s i

theorem act_fillBk_player (s : BkProfile X) (m : ℕ) {g : List (BkAct X)}
    (hn : (bkTree X).IsNonterminal g) {i : Fin 2} (hp : bkPlayer g = some i) :
    (bkTree X).act (fillBk s m) g hn = (s i ⟨g, hn, hp⟩).1 := by
  have key : ∀ (j : Option (Fin 2)) (hj : (bkTree X).player g = j), j = some i →
      (fillBk s m j ⟨g, hn, hj⟩).1 = (s i ⟨g, hn, hp⟩).1 := by
    rintro _ hj rfl
    rfl
  exact key _ rfl hp

open Classical in
theorem act_fillBk_chance (s : BkProfile X) (m : ℕ) (xs : List X) (y : X)
    (hn : (bkTree X).IsNonterminal
      (brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false)])) :
    (bkTree X).act (fillBk s m) _ hn =
      if xs.length = m then Sum.inr true else Sum.inr false := by
  have key : ∀ (j : Option (Fin 2))
      (hj : (bkTree X).player (brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false)]) = j),
      j = none → (fillBk s m j ⟨_, hn, hj⟩).1 =
        if xs.length = m then Sum.inr true else Sum.inr false := by
    rintro _ hj rfl
    simp [fillBk, cntC_append]
  exact key _ rfl (bkPlayer_reject xs y)

/-! ### The bridge to the bargaining game of alternating offers -/

/-- The history of the game with a risk of breakdown corresponding to a history of the bargaining
game of alternating offers: every `R` is followed by chance's `C`. -/
def bkEmbed (h : List (X ⊕ Bool)) : List (BkAct X) :=
  h.flatMap fun a => match a with
    | Sum.inr false => [Sum.inl (Sum.inr false), Sum.inr false]
    | a => [Sum.inl a]

theorem bkEmbed_append (h h' : List (X ⊕ Bool)) : bkEmbed (h ++ h') = bkEmbed h ++ bkEmbed h' :=
  List.flatMap_append

theorem bkEmbed_rounds (xs : List X) : bkEmbed (rounds xs) = brounds xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [rounds_cons, brounds_cons, ← ih]
    rfl

theorem bkEmbed_rounds_propose (xs : List X) (y : X) :
    bkEmbed (rounds xs ++ [Sum.inl y]) = brounds xs ++ [Sum.inl (Sum.inl y)] := by
  rw [bkEmbed_append, bkEmbed_rounds]
  rfl

/-- The history of the bargaining game of alternating offers underlying a history of the game
with a risk of breakdown: chance's moves deleted. -/
def bkStrip (g : List (BkAct X)) : List (X ⊕ Bool) := g.filterMap Sum.getLeft?

theorem bkStrip_bkEmbed (h : List (X ⊕ Bool)) : bkStrip (bkEmbed h) = h := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    rw [show a :: h = [a] ++ h from rfl, bkEmbed_append, bkStrip, List.filterMap_append,
      show List.filterMap Sum.getLeft? (bkEmbed h) = h from ih]
    rcases a with x | (_ | _) <;> rfl

theorem bkStrip_brounds (xs : List X) : bkStrip (brounds xs) = rounds xs := by
  rw [← bkEmbed_rounds, bkStrip_bkEmbed]

theorem bkStrip_bpropose (xs : List X) (y : X) :
    bkStrip (brounds xs ++ [Sum.inl (Sum.inl y)]) = rounds xs ++ [Sum.inl y] := by
  rw [← bkEmbed_rounds_propose, bkStrip_bkEmbed]

/-- The nonterminal histories of the bargaining game of alternating offers are of types I
and II. -/
theorem alt_nonterminal_cases {h : List (X ⊕ Bool)} (hn : (altOffersForm X).IsNonterminal h) :
    (∃ xs, h = rounds xs) ∨ ∃ xs y, h = rounds xs ++ [Sum.inl y] := by
  rcases isAltHist_cases h hn.1 with hI | hII | ⟨xs, x, rfl⟩
  · exact Or.inl hI
  · exact Or.inr hII
  · obtain ⟨a, ha⟩ := hn.2
    exact absurd ha ((isFiniteTerminal_accept xs x).2 a)

theorem nonempty_of_rounds {xs : List X} (hn : (altOffersForm X).IsNonterminal (rounds xs)) :
    Nonempty X := by
  obtain ⟨a, ha⟩ := hn.2
  have : a ∈ Set.range Sum.inl := by
    rw [← actionSet_rounds xs]
    exact ha
  obtain ⟨y, -⟩ := this
  exact ⟨y⟩

/-- A player's history of the alternating offers game gives a player's history of the game
with a risk of breakdown, with the same mover. -/
theorem bk_of_alt {h : List (X ⊕ Bool)} {i : Fin 2} (hn : (altOffersForm X).IsNonterminal h)
    (hp : altPlayer h = i) :
    (bkTree X).IsNonterminal (bkEmbed h) ∧ bkPlayer (bkEmbed h) = some i := by
  rcases alt_nonterminal_cases hn with ⟨xs, rfl⟩ | ⟨xs, y, rfl⟩
  · obtain ⟨y⟩ := nonempty_of_rounds hn
    rw [bkEmbed_rounds, bkPlayer_brounds, ← hp, altPlayer_rounds]
    exact ⟨isNonterminal_brounds xs y, rfl⟩
  · rw [bkEmbed_rounds_propose, bkPlayer_propose, ← hp, altPlayer_rounds_propose]
    exact ⟨isNonterminal_bpropose xs y, rfl⟩

/-- At a player's history of the game with a risk of breakdown every available action is an
action of the alternating offers game available at the underlying history. -/
theorem bk_act_of_alt {h : List (X ⊕ Bool)} (hn : (altOffersForm X).IsNonterminal h)
    {a : BkAct X} (ha : bkEmbed h ++ [a] ∈ (bkTree X).H) :
    ∃ a', a = Sum.inl a' ∧ h ++ [a'] ∈ (altOffersForm X).H := by
  rcases alt_nonterminal_cases hn with ⟨xs, rfl⟩ | ⟨xs, y, rfl⟩
  · rw [bkEmbed_rounds] at ha
    obtain ⟨y, rfl⟩ := brounds_ext ha
    exact ⟨Sum.inl y, rfl, rounds_propose_mem xs y⟩
  · rw [bkEmbed_rounds_propose] at ha
    obtain ⟨b, rfl⟩ := bpropose_ext ha
    exact ⟨Sum.inr b, rfl, by simpa using rounds_respond_mem xs y b⟩

/-- Conversely, a player's history of the game with a risk of breakdown gives a player's
history of the alternating offers game. -/
theorem alt_of_bk {g : List (BkAct X)} {i : Fin 2} (hn : (bkTree X).IsNonterminal g)
    (hp : bkPlayer g = some i) :
    (altOffersForm X).IsNonterminal (bkStrip g) ∧ altPlayer (bkStrip g) = i := by
  rcases bk_player_cases hn hp with ⟨xs, rfl, rfl⟩ | ⟨xs, y, rfl, rfl⟩
  · obtain ⟨a, ha⟩ := hn.2
    obtain ⟨y, -⟩ := brounds_ext ha
    rw [bkStrip_brounds, altPlayer_rounds]
    exact ⟨isNonterminal_rounds_of xs y, rfl⟩
  · rw [bkStrip_bpropose, altPlayer_rounds_propose]
    exact ⟨isNonterminal_rounds_propose xs y, rfl⟩

theorem bkEmbed_bkStrip {g : List (BkAct X)} {i : Fin 2} (hn : (bkTree X).IsNonterminal g)
    (hp : bkPlayer g = some i) : bkEmbed (bkStrip g) = g := by
  rcases bk_player_cases hn hp with ⟨xs, rfl, -⟩ | ⟨xs, y, rfl, -⟩
  · rw [bkStrip_brounds, bkEmbed_rounds]
  · rw [bkStrip_bpropose, bkEmbed_rounds_propose]

theorem bk_mem_of_alt {g : List (BkAct X)} {i : Fin 2} (hn : (bkTree X).IsNonterminal g)
    (hp : bkPlayer g = some i) {a : X ⊕ Bool} (ha : bkStrip g ++ [a] ∈ (altOffersForm X).H) :
    g ++ [Sum.inl a] ∈ (bkTree X).H := by
  rcases bk_player_cases hn hp with ⟨xs, rfl, -⟩ | ⟨xs, y, rfl, -⟩
  · rw [bkStrip_brounds] at ha
    have : a ∈ Set.range Sum.inl := by
      rw [← actionSet_rounds xs]
      exact ha
    obtain ⟨y, rfl⟩ := this
    exact bpropose_mem xs y
  · rw [bkStrip_bpropose] at ha
    have : a ∈ Set.range Sum.inr := by
      rw [← actionSet_rounds_propose xs y]
      exact ha
    obtain ⟨b, rfl⟩ := this
    simpa using brespond_mem xs y b

/-- The action of the alternating offers game encoded by an action of the game with a risk of
breakdown (chance's actions, never taken by a player, are sent to `R`). -/
def bkUnwrap : BkAct X → X ⊕ Bool := Sum.elim id fun _ => Sum.inr false

/-- A strategy of player `i` in the game with a risk of breakdown read as a strategy in the
bargaining game of alternating offers: at `h` it takes the action prescribed at the history
`bkEmbed h` (the same rejected proposals, each followed by `C`). -/
def toAltStrat {i : Fin 2} (σ : (bkTree X).Strategy (some i)) : (altOffersForm X).Strategy i :=
  fun g => ⟨bkUnwrap (σ ⟨bkEmbed g.1, bk_of_alt g.2.1 g.2.2⟩).1, by
    obtain ⟨a', ha, hm⟩ := bk_act_of_alt g.2.1 (σ ⟨bkEmbed g.1, bk_of_alt g.2.1 g.2.2⟩).2
    rw [ha]
    exact hm⟩

/-- A strategy of the bargaining game of alternating offers read as a strategy in the game with a
risk of breakdown (the inverse of `toAltStrat`, `toAltStrat_ofAltStrat`). -/
def ofAltStrat {i : Fin 2} (τ : (altOffersForm X).Strategy i) : (bkTree X).Strategy (some i) :=
  fun g => ⟨Sum.inl (τ ⟨bkStrip g.1, alt_of_bk g.2.1 g.2.2⟩).1,
    bk_mem_of_alt g.2.1 g.2.2 (τ ⟨bkStrip g.1, alt_of_bk g.2.1 g.2.2⟩).2⟩

/-- The profile of the bargaining game of alternating offers corresponding to `s`. -/
def toAlt (s : BkProfile X) : Profile (altOffersForm X).Strategy := fun i => toAltStrat (s i)

/-- The profile of the game with a risk of breakdown corresponding to `σ`. -/
def ofAlt (σ : Profile (altOffersForm X).Strategy) : BkProfile X := fun i => ofAltStrat (σ i)

theorem toAltStrat_ofAltStrat {i : Fin 2} (τ : (altOffersForm X).Strategy i) :
    toAltStrat (ofAltStrat τ) = τ := by
  refine (altOffersForm X).strategy_ext fun k hk hp => ?_
  change (τ ⟨bkStrip (bkEmbed k), alt_of_bk (bk_of_alt hk hp).1 (bk_of_alt hk hp).2⟩).1 =
    (τ ⟨k, hk, hp⟩).1
  exact (altOffersForm X).strategy_congr τ (bkStrip_bkEmbed k)

theorem toAlt_ofAlt (σ : Profile (altOffersForm X).Strategy) : toAlt (ofAlt σ) = σ :=
  funext fun i => toAltStrat_ofAltStrat (σ i)

theorem act_toAlt (s : BkProfile X) {h : List (X ⊕ Bool)} (hn : (altOffersForm X).IsNonterminal h) :
    (altOffersForm X).act (toAlt s) h hn =
      bkUnwrap (s (altPlayer h) ⟨bkEmbed h, bk_of_alt hn rfl⟩).1 := rfl

/-- At the history `bkEmbed h` the players move as in the alternating offers game at `h`. -/
theorem act_fillBk_embed (s : BkProfile X) (m : ℕ) {h : List (X ⊕ Bool)}
    (hn : (altOffersForm X).IsNonterminal h) :
    (bkTree X).act (fillBk s m) (bkEmbed h) (bk_of_alt hn rfl).1 =
      Sum.inl ((altOffersForm X).act (toAlt s) h hn) := by
  rw [act_fillBk_player s m _ (bk_of_alt hn rfl).2, act_toAlt]
  obtain ⟨a', ha, -⟩ := bk_act_of_alt hn (s (altPlayer h) ⟨bkEmbed h, bk_of_alt hn rfl⟩).2
  rw [ha]
  rfl

theorem bkAct_congr (t : Profile (bkTree X).Strategy) {g g' : List (BkAct X)} (e : g = g')
    (hg : (bkTree X).IsNonterminal g) (hg' : (bkTree X).IsNonterminal g') :
    (bkTree X).act t g hg = (bkTree X).act t g' hg' := by
  subst e
  rfl

theorem act_fillBk_brounds (s : BkProfile X) (m : ℕ) (xs : List X)
    (hn : (bkTree X).IsNonterminal (brounds xs))
    (hn' : (altOffersForm X).IsNonterminal (rounds xs)) :
    (bkTree X).act (fillBk s m) (brounds xs) hn =
      Sum.inl ((altOffersForm X).act (toAlt s) (rounds xs) hn') := by
  rw [bkAct_congr _ (bkEmbed_rounds xs).symm hn (bk_of_alt hn' rfl).1, act_fillBk_embed]

theorem act_fillBk_bpropose (s : BkProfile X) (m : ℕ) (xs : List X) (y : X)
    (hn : (bkTree X).IsNonterminal (brounds xs ++ [Sum.inl (Sum.inl y)])) :
    (bkTree X).act (fillBk s m) (brounds xs ++ [Sum.inl (Sum.inl y)]) hn =
      Sum.inl ((altOffersForm X).act (toAlt s) (rounds xs ++ [Sum.inl y])
        (isNonterminal_rounds_propose xs y)) := by
  rw [bkAct_congr _ (bkEmbed_rounds_propose xs y).symm hn
    (bk_of_alt (isNonterminal_rounds_propose xs y) rfl).1, act_fillBk_embed]

/-! ### The play when bargaining breaks down after the rejection of period `m` -/

/-- The agreement reached in a terminal history: `some x` for a history of type III ending in
the acceptance of `x`, and `none` for a breakdown (type VI) or an infinite history (type IV). -/
def bkAgr : ActionSeq (BkAct X) → Option X
  | Sum.inl g =>
    match g.reverse with
    | Sum.inl (Sum.inr true) :: Sum.inl (Sum.inl x) :: _ => some x
    | _ => none
  | Sum.inr _ => none

theorem bkAgr_accept (xs : List X) (y : X) :
    bkAgr (Sum.inl (brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr true)])) = some y := by
  simp [bkAgr]

theorem bkAgr_break (xs : List X) (y : X) :
    bkAgr (Sum.inl (brounds xs ++
      [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false), Sum.inr true])) = none := by
  simp [bkAgr]

/-- The terminal history reached from `g` when the players follow `s` and bargaining breaks
down after the rejection in period `m` (`fillBk s m`). -/
noncomputable def bkOut (s : BkProfile X) (m : ℕ) (g : List (BkAct X))
    (hg : g ∈ (bkTree X).H) : ActionSeq (BkAct X) :=
  ((bkTree X).outcomeFrom (fillBk s m) g hg).1

theorem bkOut_congr (s : BkProfile X) (m : ℕ) {g g' : List (BkAct X)} (e : g = g')
    (hg : g ∈ (bkTree X).H) (hg' : g' ∈ (bkTree X).H) : bkOut s m g hg = bkOut s m g' hg' := by
  subst e
  rfl

theorem bkOut_step (s : BkProfile X) (m : ℕ) {g : List (BkAct X)}
    (hn : (bkTree X).IsNonterminal g) {a : BkAct X} (ha : (bkTree X).act (fillBk s m) g hn = a)
    (hm : g ++ [a] ∈ (bkTree X).H) : bkOut s m g hn.1 = bkOut s m (g ++ [a]) hm := by
  unfold bkOut
  rw [(bkTree X).outcomeFrom_eq_append_act _ hn]
  subst ha
  rfl

theorem bkOut_terminal (s : BkProfile X) (m : ℕ) {g : List (BkAct X)}
    (ht : (bkTree X).IsFiniteTerminal g) : bkOut s m g ht.1 = Sum.inl g := by
  unfold bkOut
  rw [(bkTree X).outcomeFrom_of_isFiniteTerminal _ ht]

/-- At a history of type I the proposal is the one of `toAlt s`. -/
theorem bkOut_rounds (s : BkProfile X) (m : ℕ) (xs : List X) {y : X}
    (hn' : (altOffersForm X).IsNonterminal (rounds xs))
    (hy : (altOffersForm X).act (toAlt s) (rounds xs) hn' = Sum.inl y) :
    bkOut s m (brounds xs) (brounds_mem xs) =
      bkOut s m (brounds xs ++ [Sum.inl (Sum.inl y)]) (bpropose_mem xs y) :=
  bkOut_step s m (isNonterminal_brounds xs y)
    (by rw [act_fillBk_brounds s m xs _ hn', hy]) _

/-- At a history of type II the response is the one of `toAlt s`. -/
theorem bkOut_propose_cases (s : BkProfile X) (m : ℕ) (xs : List X) (y : X) :
    ((altOffersForm X).act (toAlt s) (rounds xs ++ [Sum.inl y])
        (isNonterminal_rounds_propose xs y) = Sum.inr true ∧
      bkOut s m _ (bpropose_mem xs y) =
        Sum.inl (brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr true)])) ∨
    ((altOffersForm X).act (toAlt s) (rounds xs ++ [Sum.inl y])
        (isNonterminal_rounds_propose xs y) = Sum.inr false ∧
      bkOut s m _ (bpropose_mem xs y) = bkOut s m _ (breject_mem xs y)) := by
  have hm := (altOffersForm X).act_mem (toAlt s) _ (isNonterminal_rounds_propose xs y)
  have ha : (altOffersForm X).act (toAlt s) _ (isNonterminal_rounds_propose xs y) ∈
      Set.range Sum.inr := by
    rw [← actionSet_rounds_propose xs y]
    exact hm
  obtain ⟨b, hb⟩ := ha
  have hstep := bkOut_step s m (isNonterminal_bpropose xs y) (a := Sum.inl (Sum.inr b))
    (by rw [act_fillBk_bpropose, ← hb]) (by simpa using brespond_mem xs y b)
  cases b
  · refine Or.inr ⟨hb.symm, hstep.trans (bkOut_congr s m (by simp) _ _)⟩
  · refine Or.inl ⟨hb.symm, hstep.trans ?_⟩
    rw [bkOut_congr s m (by simp) _ (baccept_terminal xs y).1,
      bkOut_terminal s m (baccept_terminal xs y)]

open Classical in
/-- At a history of type V of period `|xs|` chance plays `B` iff `|xs| = m`. -/
theorem bkOut_chance (s : BkProfile X) (m : ℕ) (xs : List X) (y : X) :
    bkOut s m _ (breject_mem xs y) = if xs.length = m then
      Sum.inl (brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false), Sum.inr true])
      else bkOut s m (brounds (xs ++ [y])) (brounds_mem _) := by
  have hn := isNonterminal_breject xs y
  split_ifs with h
  · rw [bkOut_step s m hn (a := Sum.inr true) (by rw [act_fillBk_chance]; simp [h])
      (by simpa using bbreak_mem xs y), bkOut_congr s m (by simp) _ (bbreak_terminal xs y).1,
      bkOut_terminal s m (bbreak_terminal xs y)]
  · rw [bkOut_step s m hn (a := Sum.inr false) (by rw [act_fillBk_chance]; simp [h])
      (by simpa [bcont_eq] using brounds_mem (xs ++ [y]))]
    exact bkOut_congr s m (by simp [bcont_eq]) _ _

/-- The agreement reached when bargaining breaks down after the rejection of period `m`, given
the cell `c` of the bargaining game of alternating offers: the agreement `x` if `c = (x, t)`
with `t ≤ m`, and none otherwise. -/
def bkCut (c : Option (X × ℕ)) (m : ℕ) : Option X :=
  match c with
  | some (x, t) => if t ≤ m then some x else none
  | none => none

/-- The play from `g` with breakdown after period `m` ends in a finite history `l` whose
agreement is `bkCut c m`; when `c = (x, t)` with `t ≤ m` the same `l` is reached for every
breakdown period `m' ≥ t`. -/
def BkOutSpec (s : BkProfile X) (m : ℕ) (g : List (BkAct X)) (hg : g ∈ (bkTree X).H)
    (c : Option (X × ℕ)) : Prop :=
  ∃ l, bkOut s m g hg = Sum.inl l ∧ bkAgr (Sum.inl l) = bkCut c m ∧
    ∀ x t, c = some (x, t) → t ≤ m → ∀ m', t ≤ m' → bkOut s m' g hg = Sum.inl l

theorem bkOutSpec_propose (s : BkProfile X) {m : ℕ} {xs : List X} (y : X) (hle : xs.length ≤ m)
    (hrec : xs.length < m → BkOutSpec s m (brounds (xs ++ [y])) (brounds_mem _)
      (cellFrom (toAlt s) (rounds (xs ++ [y])) (rounds_mem _))) :
    BkOutSpec s m _ (bpropose_mem xs y)
      (cellFrom (toAlt s) (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y)) := by
  have hcases := cellFrom_propose_cases (toAlt s) xs y
  rcases bkOut_propose_cases s m xs y with ⟨hA, hout⟩ | ⟨hR, hout⟩
  · have hc : cellFrom (toAlt s) (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y) =
        some (y, xs.length) := by
      rcases hcases with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · rw [hA] at h
        exact absurd h (by simp)
    refine ⟨_, hout, ?_, fun x t _ _ m' _ => ?_⟩
    · rw [hc, bkAgr_accept]
      simp [bkCut, hle]
    · rcases bkOut_propose_cases s m' xs y with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · rw [hA] at h
        exact absurd h (by simp)
  · have hc : cellFrom (toAlt s) (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y) =
        cellFrom (toAlt s) (rounds (xs ++ [y])) (rounds_mem _) := by
      rcases hcases with ⟨h, -⟩ | ⟨-, h⟩
      · rw [hR] at h
        exact absurd h (by simp)
      · exact h
    have hge : ∀ x t, cellFrom (toAlt s) (rounds (xs ++ [y])) (rounds_mem _) = some (x, t) →
        xs.length + 1 ≤ t := fun x t h => by
      have := le_of_cellFrom_rounds (toAlt s) (xs ++ [y]) h
      simpa using this
    have hout' : ∀ m', xs.length ≠ m' → bkOut s m' _ (bpropose_mem xs y) =
        bkOut s m' (brounds (xs ++ [y])) (brounds_mem _) := fun m' hm' => by
      rcases bkOut_propose_cases s m' xs y with ⟨h, -⟩ | ⟨-, h⟩
      · rw [hR] at h
        exact absurd h (by simp)
      · rw [h, bkOut_chance]
        simp only [hm', ↓reduceIte]
    rw [hc]
    rcases hle.lt_or_eq with hlt | heq
    · obtain ⟨l, hl, hagr, hsame⟩ := hrec hlt
      refine ⟨l, (hout' m hlt.ne).trans hl, hagr, fun x t hxt htm m' hm' => ?_⟩
      rw [hout' m' (by have := hge x t hxt; omega)]
      exact hsame x t hxt htm m' hm'
    · refine ⟨brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false), Sum.inr true],
        by rw [hout, bkOut_chance]; simp only [heq, ↓reduceIte], ?_, fun x t hxt htm => ?_⟩
      · rw [bkAgr_break]
        rcases hcx : cellFrom (toAlt s) (rounds (xs ++ [y])) (rounds_mem _) with _ | ⟨x, t⟩
        · rfl
        · have := hge x t hcx
          simp only [bkCut, show ¬t ≤ m by omega, ↓reduceIte]
      · have := hge x t hxt
        omega

theorem bkOutSpec_rounds [Nonempty X] (s : BkProfile X) {m : ℕ} {xs : List X}
    (h : ∀ y, BkOutSpec s m _ (bpropose_mem xs y)
      (cellFrom (toAlt s) (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y))) :
    BkOutSpec s m (brounds xs) (brounds_mem xs)
      (cellFrom (toAlt s) (rounds xs) (rounds_mem xs)) := by
  obtain ⟨y, hy, hc⟩ := cellFrom_rounds_eq (toAlt s) xs (isNonterminal_rounds xs)
  rw [hc]
  obtain ⟨l, hl, hagr, hsame⟩ := h y
  refine ⟨l, (bkOut_rounds s m xs _ hy).trans hl, hagr, fun x t hxt htm m' hm' => ?_⟩
  rw [bkOut_rounds s m' xs _ hy]
  exact hsame x t hxt htm m' hm'

/-- The play with breakdown after period `m`, from the histories of types I and II of periods at
most `m`, follows the play of `toAlt s` in the alternating offers game until agreement or
breakdown. -/
theorem bkOutSpec_main [Nonempty X] (s : BkProfile X) (m : ℕ) :
    ∀ d (xs : List X), xs.length + d = m →
      BkOutSpec s m (brounds xs) (brounds_mem xs)
          (cellFrom (toAlt s) (rounds xs) (rounds_mem xs)) ∧
        ∀ y, BkOutSpec s m _ (bpropose_mem xs y)
          (cellFrom (toAlt s) (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y)) := by
  intro d
  induction d with
  | zero =>
    intro xs hxs
    have hy : ∀ y, BkOutSpec s m _ (bpropose_mem xs y)
        (cellFrom (toAlt s) (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y)) :=
      fun y => bkOutSpec_propose s y (by omega) fun h => by omega
    exact ⟨bkOutSpec_rounds s hy, hy⟩
  | succ d ih =>
    intro xs hxs
    have hy : ∀ y, BkOutSpec s m _ (bpropose_mem xs y)
        (cellFrom (toAlt s) (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y)) :=
      fun y => bkOutSpec_propose s y (by omega) fun _ => (ih (xs ++ [y]) (by simp; omega)).1
    exact ⟨bkOutSpec_rounds s hy, hy⟩

/-! ### The outcome lottery and expected payoffs (infinite horizon) -/

theorem bkGeom_real_hasSum (α : BkProb) : HasSum (fun k : ℕ => (1 - (α : ℝ)) ^ k * α) 1 := by
  have h0 : 0 ≤ 1 - (α : ℝ) := by linarith [α.lt_one]
  have h1 : 1 - (α : ℝ) < 1 := by linarith [α.pos]
  have := (hasSum_geometric_of_lt_one h0 h1).mul_right (α : ℝ)
  rwa [sub_sub_cancel, inv_mul_cancel₀ α.pos.ne'] at this

theorem bkGeom_real_nonneg (α : BkProb) (k : ℕ) : 0 ≤ (1 - (α : ℝ)) ^ k * α :=
  mul_nonneg (pow_nonneg (by linarith [α.lt_one]) k) α.pos.le

/-- The number `k` of continuation draws `C` before the first breakdown `B`: the geometric
distribution `(1 − α)ᵏ α` on `ℕ` (chance's draws after successive rejections are independent). -/
noncomputable def bkGeom (α : BkProb) : PMF ℕ :=
  ⟨fun k => ENNReal.ofReal ((1 - (α : ℝ)) ^ k * α), (Summable.hasSum_iff ENNReal.summable).mpr (by
    rw [← ENNReal.ofReal_tsum_of_nonneg (bkGeom_real_nonneg α) (bkGeom_real_hasSum α).summable,
      (bkGeom_real_hasSum α).tsum_eq, ENNReal.ofReal_one])⟩

theorem bkGeom_apply (α : BkProb) (k : ℕ) :
    bkGeom α k = ENNReal.ofReal ((1 - (α : ℝ)) ^ k * α) := rfl

/-- The probability that the first `K` draws are all `C`: `(1 − α)ᴷ`. -/
theorem bkGeom_tail (α : BkProb) (K : ℕ) :
    (∑' k, if K ≤ k then bkGeom α k else 0).toReal = (1 - (α : ℝ)) ^ K := by
  set f : ℕ → ℝ := fun k => if K ≤ k then (1 - (α : ℝ)) ^ k * α else 0 with hf
  have hnn : ∀ k, 0 ≤ f k := fun k => by
    simp only [hf]
    split_ifs
    · exact bkGeom_real_nonneg α k
    · exact le_rfl
  have hsum : Summable f := (bkGeom_real_hasSum α).summable.of_nonneg_of_le hnn fun k => by
    simp only [hf]
    split_ifs
    · exact le_rfl
    · exact bkGeom_real_nonneg α k
  have e : ∀ k, (if K ≤ k then bkGeom α k else 0) = ENNReal.ofReal (f k) := fun k => by
    simp only [hf, bkGeom_apply]
    split_ifs <;> simp
  simp_rw [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, ENNReal.toReal_ofReal (tsum_nonneg hnn),
    ← hsum.sum_add_tsum_nat_add K]
  have h1 : ∑ i ∈ Finset.range K, f i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [hf, show ¬K ≤ i from by simp at hi; omega, ↓reduceIte]
  have h2 : ∀ i, f (i + K) = (1 - (α : ℝ)) ^ K * ((1 - (α : ℝ)) ^ i * α) := fun i => by
    simp only [hf, show K ≤ i + K by omega, ↓reduceIte]
    ring
  simp_rw [h1, h2, zero_add]
  rw [tsum_mul_left, (bkGeom_real_hasSum α).tsum_eq, mul_one]

/-- The expected value of `w` under the image of a lottery on `ℕ` by `f` when `f` is constant
(`= z₀`) from `K` on and `w ∘ f` vanishes before `K`. -/
theorem lotteryExpect_map_eventually {β : Type*} (p : PMF ℕ) (f : ℕ → β) (w : β → ℝ) (K : ℕ)
    (z₀ : β) (h1 : ∀ k, K ≤ k → f k = z₀) (h2 : ∀ k, k < K → w (f k) = 0 ∧ f k ≠ z₀) :
    lotteryExpect (p.map f) w = (∑' k, if K ≤ k then p k else 0).toReal * w z₀ := by
  unfold lotteryExpect
  rw [tsum_eq_single z₀]
  · congr 2
    rw [PMF.map_apply]
    refine tsum_congr fun k => ?_
    by_cases hk : K ≤ k
    · simp [hk, h1 k hk]
    · have := (h2 k (by omega)).2
      simp [hk, Ne.symm this]
  · intro z hz
    by_cases hs : z ∈ (p.map f).support
    · obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff f p z).mp hs
      by_cases hk : K ≤ k
      · exact absurd (h1 k hk) hz
      · rw [(h2 k (by omega)).1, mul_zero]
    · rw [(PMF.apply_eq_zero_iff _ z).mpr hs, ENNReal.toReal_zero, zero_mul]

/-- The expected value of `w` under the image of a lottery by `f` vanishes when `w ∘ f` does. -/
theorem lotteryExpect_map_zero {α β : Type*} (p : PMF α) (f : α → β) (w : β → ℝ)
    (h : ∀ k, w (f k) = 0) : lotteryExpect (p.map f) w = 0 := by
  unfold lotteryExpect
  refine (tsum_congr fun z => ?_).trans tsum_zero
  by_cases hs : z ∈ (p.map f).support
  · obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff f p z).mp hs
    rw [h k, mul_zero]
  · rw [(PMF.apply_eq_zero_iff _ z).mpr hs, ENNReal.toReal_zero, zero_mul]

/-- **Claim** (O&R, §7.4.4, p. 129), the outcome of a profile: the probability distribution over
terminal histories reached from the history `g`. Chance's draws are independent, so the number
`k` of continuations `C` before the first breakdown `B` (counted from `g`) is geometric
(`bkGeom`), and given `k` the play is that of `fillBk s (t + k)` (`t` the period of `g`): it
breaks down after the rejection of period `t + k` unless agreement comes first. Project 05's
`ChanceGameForm.outcomeLottery` is defined through a finite horizon bound; this is its
infinite-horizon counterpart for the present game (`bkLottery_eq_bind_stepLottery` shows that it
is consistent with project 05's one-step lottery `stepLottery`). -/
noncomputable def bkLottery (α : BkProb) (s : BkProfile X) (g : List (BkAct X))
    (hg : g ∈ (bkTree X).H) : PMF (bkTree X).Terminal :=
  (bkGeom α).map fun k => (bkTree X).outcomeFrom (fillBk s (cntC g + k)) g hg

/-- The von Neumann-Morgenstern utility of a terminal history (O&R, p. 130): `u(x)` for an
agreement `x`, and `u(B) = 0` for a breakdown (an infinite history, which has probability `0`,
`claim_7_4_k`, also gets `0`). -/
def bkPay (u : X → ℝ) (z : (bkTree X).Terminal) : ℝ :=
  match bkAgr z.1 with
  | some x => u x
  | none => 0

/-- The expected utility from `g` under `s`. -/
noncomputable def bkExpect (α : BkProb) (u : X → ℝ) (s : BkProfile X) (g : List (BkAct X))
    (hg : g ∈ (bkTree X).H) : ℝ :=
  lotteryExpect (bkLottery α s g hg) (bkPay u)

/-- The expected utility from a history of period `n` at which the play of the alternating
offers game reaches the cell `c`: `(1 − α)ⁿ E = (1 − α)ᵗ u(x)` if `c = (x, t)`, `0` if `c = D`. -/
theorem bkExpect_of_spec (α : BkProb) (u : X → ℝ) (s : BkProfile X) {g : List (BkAct X)}
    (hg : g ∈ (bkTree X).H) {c : Option (X × ℕ)} (hspec : ∀ m, cntC g ≤ m → BkOutSpec s m g hg c)
    (hge : ∀ x t, c = some (x, t) → cntC g ≤ t) :
    (1 - (α : ℝ)) ^ cntC g * bkExpect α u s g hg = discVal (1 - α) u c := by
  unfold bkExpect bkLottery
  have hpay : ∀ m (hm : cntC g ≤ m), bkPay u ((bkTree X).outcomeFrom (fillBk s m) g hg) =
      match bkCut c m with | some x => u x | none => 0 := fun m hm => by
    obtain ⟨l, hl, hagr, -⟩ := hspec m hm
    unfold bkPay
    change (match bkAgr (bkOut s m g hg) with | some x => u x | none => 0) = _
    rw [hl, hagr]
  rcases c with _ | ⟨x, t⟩
  · rw [lotteryExpect_map_zero _ _ _ fun k => by rw [hpay _ (by omega)]; rfl, mul_zero]
    rfl
  · have ht := hge x t rfl
    obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le ht
    obtain ⟨l, hl, hagr, hsame⟩ := hspec t ht
    rw [lotteryExpect_map_eventually _ _ _ K ((bkTree X).outcomeFrom (fillBk s t) g hg)
      (fun k hk => Subtype.ext ?_) (fun k hk => ⟨?_, fun e => ?_⟩), bkGeom_tail,
      hpay t ht]
    · simp only [bkCut, le_refl, ↓reduceIte, discVal_some]
      rw [hK, pow_add]
      ring
    · change bkOut s _ g hg = bkOut s t g hg
      rw [hsame x t rfl le_rfl _ (by omega), hl]
    · rw [hpay _ (by omega)]
      simp only [bkCut, show ¬t ≤ cntC g + k by omega, ↓reduceIte]
    · have h1 := hpay (cntC g + k) (by omega)
      have h2 := hpay t ht
      rw [e] at h1
      rw [h1] at h2
      simp only [bkCut, show ¬t ≤ cntC g + k by omega, le_refl, ↓reduceIte] at h2
      have hagr1 := (hspec (cntC g + k) (by omega))
      obtain ⟨l', hl', hagr', -⟩ := hagr1
      have : bkOut s (cntC g + k) g hg = bkOut s t g hg := congrArg Subtype.val e
      rw [hl', hl] at this
      cases this
      rw [hagr] at hagr'
      simp [bkCut, show ¬t ≤ cntC g + k by omega] at hagr'

theorem bkExpect_congr (α : BkProb) (u : X → ℝ) (s : BkProfile X) {g g' : List (BkAct X)}
    (e : g = g') (hg : g ∈ (bkTree X).H) (hg' : g' ∈ (bkTree X).H) :
    bkExpect α u s g hg = bkExpect α u s g' hg' := by
  subst e
  rfl

/-- The expected utility from a history of type I in period `n = |xs|`:
`(1 − α)ⁿ E = (1 − α)ᵗ u(x)` where `(x, t)` is the outcome of `toAlt s` from `rounds xs` in the
bargaining game of alternating offers (and `0` for disagreement). -/
theorem bkExpect_brounds [Nonempty X] (α : BkProb) (u : X → ℝ) (s : BkProfile X)
    (xs : List X) :
    (1 - (α : ℝ)) ^ xs.length * bkExpect α u s (brounds xs) (brounds_mem xs) =
      discVal (1 - α) u (cellFrom (toAlt s) (rounds xs) (rounds_mem xs)) := by
  have := bkExpect_of_spec α u s (brounds_mem xs)
    (c := cellFrom (toAlt s) (rounds xs) (rounds_mem xs))
    (fun m hm => (bkOutSpec_main s m (m - xs.length) xs (by simp at hm; omega)).1)
    (fun x t h => by simpa using le_of_cellFrom_rounds (toAlt s) xs h)
  rwa [cntC_brounds] at this

/-- The expected utility from a history of type II in period `n = |xs|`. -/
theorem bkExpect_bpropose [Nonempty X] (α : BkProb) (u : X → ℝ) (s : BkProfile X)
    (xs : List X) (y : X) :
    (1 - (α : ℝ)) ^ xs.length * bkExpect α u s _ (bpropose_mem xs y) =
      discVal (1 - α) u (cellFrom (toAlt s) (rounds xs ++ [Sum.inl y])
        (rounds_propose_mem xs y)) := by
  have hc : cntC (brounds xs ++ [(Sum.inl (Sum.inl y) : BkAct X)]) = xs.length := by
    rw [cntC_append, cntC_brounds, cntC_inl, add_zero]
  have := bkExpect_of_spec α u s (bpropose_mem xs y)
    (c := cellFrom (toAlt s) (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y))
    (fun m hm => (bkOutSpec_main s m (m - xs.length) xs (by omega)).2 y)
    (fun x t h => by
      rw [hc]
      rcases cellFrom_propose_cases (toAlt s) xs y with ⟨-, h'⟩ | ⟨-, h'⟩
      · rw [h'] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        omega
      · rw [h'] at h
        have := le_of_cellFrom_rounds (toAlt s) (xs ++ [y]) h
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega)
  rwa [hc] at this

/-- The expected utility from the history `bkEmbed h` corresponding to a nonterminal history `h`
of the alternating offers game: with `n` the period of `h`,
`(1 − α)ⁿ E = discVal (1 − α) u (cell of toAlt s from h)` for every profile `s`. -/
theorem bkExpect_embed [Nonempty X] (α : BkProb) (u : X → ℝ) {h : List (X ⊕ Bool)}
    (hn : (altOffersForm X).IsNonterminal h) : ∃ n : ℕ, ∀ s : BkProfile X,
      (1 - (α : ℝ)) ^ n * bkExpect α u s (bkEmbed h) (bk_of_alt hn rfl).1.1 =
        discVal (1 - α) u (cellFrom (toAlt s) h hn.1) := by
  rcases alt_nonterminal_cases hn with ⟨xs, rfl⟩ | ⟨xs, y, rfl⟩
  · refine ⟨xs.length, fun s => ?_⟩
    rw [bkExpect_congr α u s (bkEmbed_rounds xs) _ (brounds_mem xs), bkExpect_brounds]
  · refine ⟨xs.length, fun s => ?_⟩
    rw [bkExpect_congr α u s (bkEmbed_rounds_propose xs y) _ (bpropose_mem xs y),
      bkExpect_bpropose]

/-! ### Subgame perfect equilibrium of the game with a risk of breakdown -/

/-- **Definition** (O&R, §7.4.4, p. 130). The bargaining game with a risk of breakdown as a
project 05 `ChanceGame`: each player `i` compares lotteries over terminal histories by the
expected value of the von Neumann-Morgenstern utility `uᵢ` of the agreement reached
(`uᵢ(B) = 0`; preferences depend only on the agreement finally reached, not on time or on the
path of rejected proposals). -/
noncomputable def bkGame (X : Type*) (α : BkProb) (u : Fin 2 → X → ℝ) :
    ChanceGame (Fin 2) (BkAct X) :=
  ChanceGame.ofExpectedPayoff (bkForm X α) fun i => bkPay (u i)

/-- **Definition** (O&R, §7.4.4, p. 130; Definition 97.2 with chance moves, §6.3.1). A subgame
perfect equilibrium of the game with a risk of breakdown: at every history `g` at which a
player `i` moves, `i` prefers the outcome lottery from `g` under `s` to the one under any profile
that differs from `s` only in `i`'s strategy. This is project 05's
`ChanceGame.IsSubgamePerfect` with the infinite-horizon outcome lottery `bkLottery` in place of
the finite-horizon `outcomeLottery`. -/
def BkIsSPE (α : BkProb) (u : Fin 2 → X → ℝ) (s : BkProfile X) : Prop :=
  ∀ (g : List (BkAct X)) (hg : (bkTree X).IsNonterminal g) (i : Fin 2), bkPlayer g = some i →
    ∀ t : BkProfile X, others t i = others s i →
      (bkGame X α u).pref i (bkLottery α s g hg.1) (bkLottery α t g hg.1)

theorem bkIsSPE_iff_expect (α : BkProb) (u : Fin 2 → X → ℝ) (s : BkProfile X) :
    BkIsSPE α u s ↔ ∀ (g : List (BkAct X)) (hg : (bkTree X).IsNonterminal g) (i : Fin 2),
      bkPlayer g = some i → ∀ t : BkProfile X, others t i = others s i →
        bkExpect α (u i) t g hg.1 ≤ bkExpect α (u i) s g hg.1 :=
  Iff.rfl

/-- **The bridge**: a profile of the game with a risk of breakdown is a subgame perfect
equilibrium iff the corresponding profile `toAlt s` is a subgame perfect equilibrium of the
bargaining game of alternating offers whose preferences are represented by `(1 − α)ᵗ uᵢ(x)`
(`D` valued `0`): the risk of breakdown acts exactly as a common discount factor `δ = 1 − α`. -/
theorem bkIsSPE_iff [Nonempty X] [TopologicalSpace X] (α : BkProb) {u : Fin 2 → X → ℝ}
    {G : AlternatingOffersGame X} (hrep : ∀ i, IsDiscountedRepD (1 - α) (u i) (G.pref i))
    (s : BkProfile X) : BkIsSPE α u s ↔ G.toExtensiveGame.IsSubgamePerfect (toAlt s) := by
  have hpos : ∀ n : ℕ, 0 < (1 - (α : ℝ)) ^ n := fun n => pow_pos (by linarith [α.lt_one]) n
  refine (bkIsSPE_iff_expect α u s).trans (Iff.trans ?_
    (ExtensiveGame.isSubgamePerfect_iff_outcomeFrom (G := G.toExtensiveGame) (toAlt s)).symm)
  constructor
  · intro hs h hh t' ht'
    set i := altPlayer h with hi
    obtain ⟨n, hE⟩ := bkExpect_embed α (u i) hh
    classical
    let t : BkProfile X := Function.update s i (ofAltStrat (t' i))
    have htt : toAlt t = t' := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [toAlt, t, Function.update_self]
        exact toAltStrat_ofAltStrat (X := X) (t' _)
      · have := congrFun ht' ⟨j, hj⟩
        simp only [others_apply] at this
        simp only [toAlt, t, Function.update_of_ne hj]
        exact this.symm
    have hot : others t i = others s i := by
      funext ⟨j, hj⟩
      simp only [others_apply, t, Function.update_of_ne hj]
    have := hs (bkEmbed h) (bk_of_alt hh rfl).1 i (bk_of_alt hh rfl).2 t hot
    have h1 := hE t
    have h2 := hE s
    rw [htt] at h1
    change G.pref i (cellFrom (toAlt s) h hh.1) (cellFrom t' h hh.1)
    rw [hrep i, ← h1, ← h2]
    exact mul_le_mul_of_nonneg_left this (hpos n).le
  · intro hs g hg i hp t ht
    obtain ⟨hn, hpi⟩ := alt_of_bk hg hp
    have hge := bkEmbed_bkStrip hg hp
    have hot : others (toAlt t) (altPlayer (bkStrip g)) =
        others (toAlt s) (altPlayer (bkStrip g)) := by
      funext ⟨j, hj⟩
      have := congrFun ht ⟨j, by rw [← hpi]; exact hj⟩
      simp only [others_apply] at this ⊢
      simp only [toAlt, this]
    have := hs (bkStrip g) hn (toAlt t) hot
    change G.pref (altPlayer (bkStrip g)) (cellFrom (toAlt s) _ hn.1)
      (cellFrom (toAlt t) _ hn.1) at this
    rw [hpi, hrep i] at this
    obtain ⟨n, hE⟩ := bkExpect_embed α (u i) hn
    rw [← hE t, ← hE s] at this
    rw [bkExpect_congr α (u i) t hge.symm hg.1 (bk_of_alt hn rfl).1.1,
      bkExpect_congr α (u i) s hge.symm hg.1 (bk_of_alt hn rfl).1.1]
    exact le_of_mul_le_mul_left this (hpos n)

/-! ### Claim 7.4.k and the consistency of the outcome lottery -/

/-- Every play with breakdown after a period `m` at least the current one is finite. -/
theorem bkOut_finite (s : BkProfile X) {g : List (BkAct X)} (hg : g ∈ (bkTree X).H) {m : ℕ}
    (hm : cntC g ≤ m) : ∃ l, bkOut s m g hg = Sum.inl l := by
  by_cases hn : (bkTree X).IsNonterminal g
  · obtain ⟨a, ha⟩ := hn.2
    rcases isBkHist_concat ha with ⟨xs, y, rfl, -⟩ | ⟨xs, y, rfl, -⟩ | ⟨xs, y, b, rfl, -⟩
    · have : Nonempty X := ⟨y⟩
      have hc : cntC (brounds xs ++ [Sum.inl (Sum.inl y), (Sum.inl (Sum.inr false) : BkAct X)]) =
          xs.length := by rw [cntC_append, cntC_brounds, cntC_pair, add_zero]
      rw [hc] at hm
      rw [bkOut_chance]
      split_ifs with h
      · exact ⟨_, rfl⟩
      · obtain ⟨l, hl, -⟩ := (bkOutSpec_main s m (m - (xs.length + 1)) (xs ++ [y])
          (by simp; omega)).1
        exact ⟨l, hl⟩
    · have : Nonempty X := ⟨y⟩
      rw [cntC_brounds] at hm
      obtain ⟨l, hl, -⟩ := (bkOutSpec_main s m (m - xs.length) xs (by omega)).1
      exact ⟨l, hl⟩
    · have : Nonempty X := ⟨y⟩
      rw [cntC_append, cntC_brounds, cntC_inl, add_zero] at hm
      obtain ⟨l, hl, -⟩ := (bkOutSpec_main s m (m - xs.length) xs (by omega)).2 y
      exact ⟨l, hl⟩
  · exact ⟨g, bkOut_terminal s m ⟨hg, fun a ha => hn ⟨hg, a, ha⟩⟩⟩

/-- **Claim** (O&R, §7.4.4, p. 130): "histories of type IV do not occur with positive
probability, whatever strategies the players employ": under every profile, from every history,
every infinite history has probability `0`. -/
theorem claim_7_4_k (α : BkProb) (s : BkProfile X) {g : List (BkAct X)}
    (hg : g ∈ (bkTree X).H) (x : ℕ → BkAct X) (hx : (bkTree X).IsTerminal (Sum.inr x)) :
    bkLottery α s g hg ⟨Sum.inr x, hx⟩ = 0 := by
  rw [bkLottery, PMF.map_apply]
  refine ENNReal.tsum_eq_zero.mpr fun k => ?_
  obtain ⟨l, hl⟩ := bkOut_finite s hg (m := cntC g + k) (by omega)
  have : (⟨Sum.inr x, hx⟩ : (bkTree X).Terminal) ≠
      (bkTree X).outcomeFrom (fillBk s (cntC g + k)) g hg := fun e => by
    have := congrArg Subtype.val e
    change Sum.inr x = bkOut s _ g hg at this
    rw [hl] at this
    exact absurd this (by simp)
  simp [this]

/-- **Claim** (O&R, §7.4.4, p. 130): "the players' preference relations do not have to rank
`D`": expected payoffs do not depend on the values assigned to the infinite histories. -/
theorem claim_7_4_k_rank (α : BkProb) (s : BkProfile X) {g : List (BkAct X)}
    (hg : g ∈ (bkTree X).H) {w w' : (bkTree X).Terminal → ℝ}
    (hw : ∀ z : (bkTree X).Terminal, (∃ l, z.1 = Sum.inl l) → w z = w' z) :
    lotteryExpect (bkLottery α s g hg) w = lotteryExpect (bkLottery α s g hg) w' := by
  refine lotteryExpect_congr fun z hz => hw z ?_
  obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ z).mp hz
  exact bkOut_finite s hg (m := cntC g + k) (by omega)

open Classical in
/-- `bkLottery` on all lists (off the histories its value is irrelevant). -/
noncomputable def bkLotteryT (α : BkProb) (s : BkProfile X) (g : List (BkAct X)) :
    PMF (bkTree X).Terminal :=
  if hg : g ∈ (bkTree X).H then bkLottery α s g hg else bkLottery α s [] (bkTree X).nil_mem

theorem bkLotteryT_of_mem (α : BkProb) (s : BkProfile X) {g : List (BkAct X)}
    (hg : g ∈ (bkTree X).H) : bkLotteryT α s g = bkLottery α s g hg := by
  simp [bkLotteryT, hg]

/-- From a finite terminal history the outcome is that history for sure. -/
theorem bkLottery_terminal (α : BkProb) (s : BkProfile X) {g : List (BkAct X)}
    (ht : (bkTree X).IsFiniteTerminal g) : bkLottery α s g ht.1 = PMF.pure ⟨Sum.inl g, ht⟩ := by
  rw [bkLottery, ← PMF.map_const (bkGeom α)]
  congr 1
  funext k
  exact (bkTree X).outcomeFrom_of_isFiniteTerminal _ ht

/-- **Consistency of the outcome lottery** with project 05's chance moves: the outcome lottery
from `g` is obtained by first making one step of play under `s` (project 05's `stepLottery`:
chance draws `B` with probability `α` and `C` with probability `1 − α` after a rejection, the
players follow `s`) and then taking the outcome lottery from the history reached. -/
theorem bkLottery_eq_bind_stepLottery (α : BkProb) (s : BkProfile X) {g : List (BkAct X)}
    (hg : g ∈ (bkTree X).H) :
    bkLotteryT α s g = ((bkForm X α).stepLottery s g).bind (bkLotteryT α s) := by
  by_cases hn : (bkTree X).IsNonterminal g
  · rcases hp : bkPlayer g with _ | i
    · -- chance moves
      have hc : (bkForm X α).IsChanceHistory g := ⟨hn, hp⟩
      obtain ⟨xs, y, rfl⟩ := bk_chance_cases hn hp
      have hcnt : cntC (brounds xs ++ [Sum.inl (Sum.inl y), (Sum.inl (Sum.inr false) : BkAct X)])
          = xs.length := by rw [cntC_append, cntC_brounds, cntC_pair, add_zero]
      have hB := bbreak_terminal xs y
      have hBm : brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false)] ++
          [(Sum.inr true : BkAct X)] ∈ (bkTree X).H := by simpa using hB.1
      have hCm : brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false)] ++
          [(Sum.inr false : BkAct X)] ∈ (bkTree X).H := by
        simpa [bcont_eq] using brounds_mem (xs ++ [y])
      rw [(bkForm X α).stepLottery_of_chance s hc, PMF.bind_map]
      change bkLotteryT α s _ = (bkChance X α).bind _
      rw [bkChance, PMF.bind_map]
      ext z
      rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, PMF.ofFintype_apply,
        PMF.ofFintype_apply]
      simp only [↓reduceIte, Bool.false_eq_true, Function.comp_apply]
      rw [bkLotteryT_of_mem α s hg, bkLotteryT_of_mem α s hBm, bkLotteryT_of_mem α s hCm,
        bkLottery_terminal α s (g := _ ++ [Sum.inr true]) (by simpa using hB)]
      simp only [bkLottery, PMF.map_apply, hcnt]
      rw [tsum_eq_zero_add' ENNReal.summable]
      have e0 : (bkTree X).outcomeFrom (fillBk s (xs.length + 0)) _ hg =
          ⟨Sum.inl (brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false)] ++
            [Sum.inr true]), (bkTree X).isTerminal_inl.mpr (by simpa using hB)⟩ := by
        apply Subtype.ext
        change bkOut s _ _ hg = _
        rw [bkOut_chance]
        simp
      have e1 : ∀ b : ℕ, (bkTree X).outcomeFrom (fillBk s (xs.length + (b + 1))) _ hg =
          (bkTree X).outcomeFrom (fillBk s (cntC (brounds xs ++ [Sum.inl (Sum.inl y),
            Sum.inl (Sum.inr false)] ++ [(Sum.inr false : BkAct X)]) + b)) _ hCm := fun b => by
        apply Subtype.ext
        change bkOut s _ _ hg = bkOut s _ _ hCm
        rw [bkOut_chance, cntC_append, hcnt, cntC_cont]
        simp only [show ¬xs.length = xs.length + (b + 1) by omega, ↓reduceIte]
        rw [show xs.length + (b + 1) = xs.length + 1 + b by ring]
        exact bkOut_congr s _ (by simp [bcont_eq]) _ _
      have g0 : bkGeom α 0 = ENNReal.ofReal α := by simp [bkGeom_apply]
      have g1 : ∀ b, bkGeom α (b + 1) = ENNReal.ofReal (1 - α) * bkGeom α b := fun b => by
        rw [bkGeom_apply, bkGeom_apply, ← ENNReal.ofReal_mul (by linarith [α.lt_one])]
        congr 1
        ring
      rw [e0, g0, PMF.pure_apply, ← ENNReal.tsum_mul_left]
      congr 1
      · split_ifs <;> simp
      · refine tsum_congr fun b => ?_
        rw [e1 b, g1 b]
        split_ifs <;> simp
    · -- a player moves
      have hnc : ¬(bkForm X α).IsChanceHistory g := fun h => by
        have : bkPlayer g = none := h.2
        rw [hp] at this
        exact absurd this (by simp)
      rw [(bkForm X α).stepLottery_of_not_chance s hnc, PMF.pure_bind]
      change bkLotteryT α s g = bkLotteryT α s ((bkTree X).step ((bkForm X α).fillChance s) g)
      refine Eq.trans ?_ (congrArg (bkLotteryT α s)
        ((bkTree X).step_of_isNonterminal ((bkForm X α).fillChance s) hn)).symm
      have ha : (bkTree X).act ((bkForm X α).fillChance s) g hn = (s i ⟨g, hn, hp⟩).1 :=
        (bkForm X α).act_fillChance s hn hp
      have hm := (bkTree X).act_mem ((bkForm X α).fillChance s) g hn
      rw [bkLotteryT_of_mem α s hg, bkLotteryT_of_mem α s hm]
      have hinl : ∃ a', (bkTree X).act ((bkForm X α).fillChance s) g hn = Sum.inl a' := by
        rcases bk_player_cases hn hp with ⟨xs, rfl, -⟩ | ⟨xs, y, rfl, -⟩
        · obtain ⟨y, hy⟩ := brounds_ext hm
          exact ⟨_, hy⟩
        · obtain ⟨b, hb⟩ := bpropose_ext hm
          exact ⟨_, hb⟩
      obtain ⟨a', ha'⟩ := hinl
      have hc : cntC (g ++ [(bkTree X).act ((bkForm X α).fillChance s) g hn]) = cntC g := by
        rw [cntC_append, ha', cntC_inl, add_zero]
      unfold bkLottery
      congr 1
      funext k
      rw [(bkTree X).outcomeFrom_eq_append_act _ hn]
      have e : (bkTree X).act (fillBk s (cntC g + k)) g hn =
          (bkTree X).act ((bkForm X α).fillChance s) g hn := by
        rw [act_fillBk_player s _ hn hp, ha]
      rw [(bkTree X).outcomeFrom_congr _ (h' := g ++ [(bkTree X).act ((bkForm X α).fillChance s)
        g hn]) (by rw [e]) _ hm, hc]
  · rw [(bkForm X α).stepLottery_of_not_isNonterminal s hn, PMF.pure_bind]

/-- **Consistency of the outcome lottery**, `n` steps: for every `n`, the outcome lottery from `g`
is the lottery over the histories reached after `n` steps of play (project 05's `playLottery`,
with chance's independent draws) followed by the outcome lottery from there. -/
theorem bkLottery_eq_bind_playLottery (α : BkProb) (s : BkProfile X) (n : ℕ) :
    ∀ {g : List (BkAct X)}, g ∈ (bkTree X).H →
      bkLotteryT α s g = ((bkForm X α).playLottery s n g).bind (bkLotteryT α s) := by
  induction n with
  | zero =>
    intro g _
    rw [(bkForm X α).playLottery_zero, PMF.pure_bind]
  | succ n ih =>
    intro g hg
    rw [(bkForm X α).playLottery_succ, PMF.bind_bind, bkLottery_eq_bind_stepLottery α s hg]
    exact lottery_bind_congr _ fun g' hg' =>
      ih ((bkForm X α).mem_support_stepLottery s hg hg').1

/-! ### Exercise 130.2: the analog of Proposition 122.1 -/

/-- Equations (130.1) (O&R, p. 130): `u₁(y*) = (1 − α) u₁(x*)` and `u₂(x*) = (1 − α) u₂(y*)`. -/
def BkEq130 (α : BkProb) (u : Fin 2 → X → ℝ) (x y : X) : Prop :=
  u 0 y = (1 - α) * u 0 x ∧ u 1 x = (1 - α) * u 1 y

/-- An agreement is efficient (O&R, p. 130, as on p. 122 with the utilities `uᵢ` of the game
with a risk of breakdown): no agreement is better for both players. -/
def BkEfficient (u : Fin 2 → X → ℝ) (x : X) : Prop := ¬∃ y, ∀ i, u i x < u i y

variable [TopologicalSpace X] in
/-- The standing hypotheses of Exercise 130.2 besides (130.1), the analogs of those of
Proposition 122.1 (`RubinsteinHyp`) for utilities over agreements alone: `uᵢ ≥ 0` (O&R, p. 130)
and continuous; best agreements `bⁱ` with `uⱼ(bⁱ) = 0` for `j ≠ i` (A2); a strictly monotone
Pareto frontier (A3); and every utility level of each player attained on the Pareto frontier
(the corrected frontier hypothesis, see `claim_7_3_j`). -/
structure BkHyp (u : Fin 2 → X → ℝ) (b : Fin 2 → X) : Prop where
  /-- `uᵢ(x) ≥ 0`. -/
  nonneg : ∀ i x, 0 ≤ u i x
  /-- The utilities are continuous. -/
  cont : ∀ i, Continuous (u i)
  /-- `bⁱ` is a best agreement for `i`. -/
  best : ∀ i x, u i x ≤ u i (b i)
  /-- `u₂(b¹) = 0`. -/
  best0 : u 1 (b 0) = 0
  /-- `u₁(b²) = 0`. -/
  best1 : u 0 (b 1) = 0
  /-- The Pareto frontier is strictly monotone (A3). -/
  a3 : ∀ x, BkEfficient u x → ∀ y, y ≠ x → ¬∀ i, u i x ≤ u i y
  /-- Every utility level is attained on the Pareto frontier. -/
  frontier : ∀ i z, ∃ x, BkEfficient u x ∧ u i x = u i z

/-- The bargaining game of alternating offers with preferences represented by `(1 − α)ᵗ uᵢ(x)`
(`D` valued `0`): the game the risk of breakdown is equivalent to (`bkIsSPE_iff`). -/
noncomputable def bkAltGame [TopologicalSpace X] (α : BkProb) (u : Fin 2 → X → ℝ)
    (hu : ∀ i, Continuous (u i)) (hu0 : ∀ i x, 0 ≤ u i x) : AlternatingOffersGame X where
  pref i := UtilityPref (discVal (1 - α) (u i))
  isBargainingPref i := claim_7_2_f (by linarith [α.lt_one]) (by linarith [α.pos]) (hu i)
    (hu0 i) fun _ _ => Iff.rfl

theorem bkAltGame_rep [TopologicalSpace X] (α : BkProb) (u : Fin 2 → X → ℝ)
    (hu : ∀ i, Continuous (u i)) (hu0 : ∀ i x, 0 ≤ u i x) (i : Fin 2) :
    IsDiscountedRepD (1 - α) (u i) ((bkAltGame α u hu hu0).pref i) :=
  fun _ _ => Iff.rfl

variable [TopologicalSpace X] {α : BkProb} {u : Fin 2 → X → ℝ} {G : AlternatingOffersGame X}

theorem bk_isEfficient_iff (hrep : ∀ i, IsDiscountedRepD (1 - α) (u i) (G.pref i)) (x : X) :
    IsEfficient G x ↔ BkEfficient u x := by
  unfold IsEfficient BkEfficient
  simp only [strict_zero_iff hrep]

/-- The solutions of (122.2) for the equivalent game are the solutions of (130.1). -/
theorem bk_isRubinsteinPair_iff (hrep : ∀ i, IsDiscountedRepD (1 - α) (u i) (G.pref i))
    (x y : X) :
    IsRubinsteinPair G x y ↔ BkEq130 α u x y ∧ BkEfficient u x ∧ BkEfficient u y := by
  unfold IsRubinsteinPair BkEq130
  rw [indifferent_iff_of_represents (hrep 0), indifferent_iff_of_represents (hrep 1),
    bk_isEfficient_iff hrep, bk_isEfficient_iff hrep]
  simp only [discVal_some, pow_one, pow_zero, one_mul]
  constructor
  · rintro ⟨h0, h1, hx, hy⟩
    exact ⟨⟨h0.symm, h1.symm⟩, hx, hy⟩
  · rintro ⟨⟨h0, h1⟩, hx, hy⟩
    exact ⟨h0.symm, h1.symm, hx, hy⟩

omit [TopologicalSpace X] in
/-- (130.1) has at most one solution in a pair of efficient agreements iff A4 holds for the
equivalent game. -/
theorem bk_assumptionA4_iff [TopologicalSpace X] {G : AlternatingOffersGame X}
    (hrep : ∀ i, IsDiscountedRepD (1 - α) (u i) (G.pref i)) :
    AssumptionA4 G ↔ ∃! p : X × X, BkEq130 α u p.1 p.2 ∧ BkEfficient u p.1 ∧ BkEfficient u p.2 := by
  unfold AssumptionA4
  simp only [bk_isRubinsteinPair_iff hrep]

/-- The standing hypotheses `BkHyp` give A2, A3 and the frontier hypothesis for the equivalent
game. -/
theorem BkHyp.assumptions {b : Fin 2 → X} (H : BkHyp u b)
    (hrep : ∀ i, IsDiscountedRepD (1 - α) (u i) (G.pref i)) :
    AssumptionA2 G ∧ AssumptionA3 G ∧ FrontierAttains G := by
  refine ⟨fun i => ⟨b i, fun x => (pref_zero_iff hrep i _ _).mpr (H.best i x), fun j hji => ?_⟩,
    fun x hx y hyx h => H.a3 x ((bk_isEfficient_iff hrep x).mp hx) y hyx
      fun i => (pref_zero_iff hrep i _ _).mp (h i),
    fun i z => ?_⟩
  · have hz : u j (b i) = 0 := by
      rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
      · exact absurd rfl hji
      · exact H.best0
      · exact H.best1
      · exact absurd rfl hji
    rw [indifferent_iff_of_represents (hrep j), indifferent_iff_of_represents (hrep j)]
    simp [hz]
  · obtain ⟨x, hx, hxz⟩ := H.frontier i z
    refine ⟨x, (bk_isEfficient_iff hrep x).mpr hx, ?_⟩
    rw [indifferent_iff_of_represents (hrep i)]
    simp [hxz]

/-- Conversely the standing hypotheses of Proposition 122.1 for a game represented by
`(1 − α)ᵗ uᵢ(x)` give `BkHyp`. -/
theorem bkHyp_of_rubinsteinHyp {b : Fin 2 → X} (H : RubinsteinHyp G (1 - α) u b) :
    BkHyp u b where
  nonneg i x := u_nonneg H.delta_lt_one H.rep i x
  cont := H.cont
  best i x := (pref_zero_iff H.rep i _ _).mp (H.best i x)
  best0 := H.best0
  best1 := H.best1
  a3 x hx y hyx h := H.a3 x ((bk_isEfficient_iff H.rep x).mpr hx) y hyx
    fun i => (pref_zero_iff H.rep i _ _).mpr (h i)
  frontier i z := by
    obtain ⟨x, hx, hxz⟩ := H.frontier i z
    refine ⟨x, (bk_isEfficient_iff H.rep x).mp hx, ?_⟩
    rw [indifferent_iff_of_represents (H.rep i)] at hxz
    simpa using hxz

omit [TopologicalSpace X] in
/-- The move of a player at a history of type I is the move of `toAlt s`. -/
theorem bk_move_brounds (s : BkProfile X) (xs : List X)
    (hn : (bkTree X).IsNonterminal (brounds xs))
    (hn' : (altOffersForm X).IsNonterminal (rounds xs)) :
    (s (proposerAt xs.length) ⟨brounds xs, hn, bkPlayer_brounds xs⟩).1 =
      Sum.inl ((altOffersForm X).act (toAlt s) (rounds xs) hn') :=
  (act_fillBk_player s 0 hn (bkPlayer_brounds xs)).symm.trans (act_fillBk_brounds s 0 xs hn hn')

omit [TopologicalSpace X] in
/-- The move of a player at a history of type II is the move of `toAlt s`. -/
theorem bk_move_bpropose (s : BkProfile X) (xs : List X) (y : X) :
    (s (responderAt xs.length) ⟨brounds xs ++ [Sum.inl (Sum.inl y)], isNonterminal_bpropose xs y,
      bkPlayer_propose xs y⟩).1 =
      Sum.inl ((altOffersForm X).act (toAlt s) (rounds xs ++ [Sum.inl y])
        (isNonterminal_rounds_propose xs y)) :=
  (act_fillBk_player s 0 (isNonterminal_bpropose xs y) (bkPlayer_propose xs y)).symm.trans
    (act_fillBk_bpropose s 0 xs y _)

/-- The stationary profile of Exercise 130.2: player 1 always proposes `x*` and accepts `y` iff
`u₁(y) ≥ u₁(y*)`; player 2 always proposes `y*` and accepts `x` iff `u₂(x) ≥ u₂(x*)` (the
profile of Proposition 122.1 for the equivalent game, read in the game with a risk of
breakdown). -/
noncomputable def bkRubProfile (α : BkProb) (u : Fin 2 → X → ℝ) (hu : ∀ i, Continuous (u i))
    (hu0 : ∀ i x, 0 ≤ u i x) (xstar ystar : X) : BkProfile X :=
  ofAlt (rubinsteinProfile (bkAltGame α u hu hu0) xstar ystar)

/-- **Exercise 130.2** (O&R, p. 130), the analog of Proposition 122.1 for the bargaining game
with a risk of breakdown. Let `uᵢ ≥ 0` (with `uᵢ(B) = 0`) satisfy the analogs `BkHyp` of the
hypotheses of Proposition 122.1, `X` connected with two distinct agreements, and let `(x*, y*)` be
the unique pair of efficient agreements satisfying (130.1). Then the stationary profile
`bkRubProfile` is a subgame perfect equilibrium, and in every subgame perfect equilibrium, after
every history of type I of period `t` (with `zₜ = x*` when player 1 proposes, `zₜ = y*` when
player 2 proposes): the proposer proposes `zₜ`, and the responder accepts `zₜ`, accepts every `y`
with `u(y) > u(zₜ)` and rejects every `y` with `u(y) < u(zₜ)` (for him). -/
theorem exercise_130_2 [Nontrivial X] [PreconnectedSpace X] (α : BkProb) {b : Fin 2 → X}
    (H : BkHyp u b)
    (hA4 : ∃! p : X × X, BkEq130 α u p.1 p.2 ∧ BkEfficient u p.1 ∧ BkEfficient u p.2)
    {xstar ystar : X} (hp : BkEq130 α u xstar ystar ∧ BkEfficient u xstar ∧ BkEfficient u ystar) :
    BkIsSPE α u (bkRubProfile α u H.cont H.nonneg xstar ystar) ∧
    ∀ s : BkProfile X, BkIsSPE α u s → ∀ xs : List X,
      (s (proposerAt xs.length) ⟨brounds xs, isNonterminal_brounds xs xstar,
          bkPlayer_brounds xs⟩).1 = Sum.inl (Sum.inl (eqProposal xstar ystar xs.length)) ∧
      (s (responderAt xs.length) ⟨brounds xs ++ [Sum.inl (Sum.inl (eqProposal xstar ystar
          xs.length))], isNonterminal_bpropose xs _, bkPlayer_propose xs _⟩).1 =
        Sum.inl (Sum.inr true) ∧
      (∀ y, u (responderAt xs.length) (eqProposal xstar ystar xs.length) <
          u (responderAt xs.length) y →
        (s (responderAt xs.length) ⟨brounds xs ++ [Sum.inl (Sum.inl y)],
          isNonterminal_bpropose xs y, bkPlayer_propose xs y⟩).1 = Sum.inl (Sum.inr true)) ∧
      (∀ y, u (responderAt xs.length) y <
          u (responderAt xs.length) (eqProposal xstar ystar xs.length) →
        (s (responderAt xs.length) ⟨brounds xs ++ [Sum.inl (Sum.inl y)],
          isNonterminal_bpropose xs y, bkPlayer_propose xs y⟩).1 = Sum.inl (Sum.inr false)) := by
  have : Nonempty X := ⟨xstar⟩
  set G := bkAltGame α u H.cont H.nonneg
  have hrep := bkAltGame_rep α u H.cont H.nonneg
  obtain ⟨hA2, hA3, hFA⟩ := H.assumptions hrep
  have hA4' := (bk_assumptionA4_iff hrep).mpr hA4
  have hp' := (bk_isRubinsteinPair_iff hrep xstar ystar).mpr hp
  obtain ⟨hex, hall⟩ := proposition_122_1 (G := G) (by linarith [α.lt_one]) (by linarith [α.pos])
    hrep H.cont hA2 hA3 hA4' hFA hp'
  refine ⟨(bkIsSPE_iff α hrep _).mpr (by rw [bkRubProfile, toAlt_ofAlt]; exact hex),
    fun s hs xs => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hall (toAlt s) ((bkIsSPE_iff α hrep s).mp hs) xs
  refine ⟨by rw [bk_move_brounds s xs (isNonterminal_brounds xs xstar)
      (isNonterminal_rounds_of xs xstar), h1],
    by rw [bk_move_bpropose, h2], fun y hy => ?_, fun y hy => ?_⟩
  · rw [bk_move_bpropose, h3 y ((strict_zero_iff hrep _ _ _).mpr hy)]
  · rw [bk_move_bpropose, h4 y ((strict_zero_iff hrep _ _ _).mpr hy)]

/-! ### Split-the-pie with concave utilities (claim 7.4.l) and the Nash limit (claim 7.4.m) -/

/-- The utilities `uᵢ(x₁, x₂) = wᵢ(xᵢ)` of a split-the-pie game (O&R, p. 130). -/
def pieU (w : Fin 2 → ℝ → ℝ) (i : Fin 2) (x : Pie) : ℝ := w i (x.1 i)

theorem continuous_pieU {w : Fin 2 → ℝ → ℝ} (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1))
    (i : Fin 2) : Continuous (pieU w i) :=
  (hwc i).comp_continuous ((continuous_apply i).comp continuous_subtype_val)
    fun x => ⟨x.nonneg i, x.le_one i⟩

/-- **Claim** (O&R, §7.4.4, p. 130), corrected: if the players split a pie with
`uᵢ(x₁, x₂) = wᵢ(xᵢ)`, `wᵢ` increasing, concave and CONTINUOUS on `[0, 1]` with `wᵢ(0) = 0`, there
is a unique pair `(x*, y*)` of efficient agreements satisfying (130.1). This is MWG Exercise
22.E.11(a) (`exercise_22_E_11a`, `exercise_22_E_11a_exists`) with the common discount factor
`δ = 1 − α`. Continuity is needed: `claim_7_4_l_printed_false`. -/
theorem claim_7_4_l (α : BkProb) (w : Fin 2 → ℝ → ℝ)
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 (1 - α))
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) :
    ∃! p : Pie × Pie, BkEq130 α (pieU w) p.1 p.2 ∧ BkEfficient (pieU w) p.1 ∧
      BkEfficient (pieU w) p.2 :=
  (bk_assumptionA4_iff (u := pieU w) (G := concPieGame w hD hwc)
    (concPieGame_rep hD hwc)).mp (concPieGame_assumptionA4 hD hwc)

/-- The standing hypotheses `BkHyp` of Exercise 130.2 hold for split-the-pie with utilities
`wᵢ(xᵢ)` as in `claim_7_4_l` (best agreements `bⁱ = pieOf i 1`, the whole pie to `i`). -/
theorem splitThePie_bkHyp (α : BkProb) (w : Fin 2 → ℝ → ℝ)
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 (1 - α))
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) : BkHyp (pieU w) (fun i => pieOf i 1) :=
  bkHyp_of_rubinsteinHyp (G := concPieGame w hD hwc)
    (splitThePie_rubinsteinHyp (splitThePieGame_isSplitThePiePref _ _ _ _ _ _ _)
      (by linarith [α.lt_one]) (by linarith [α.pos]) (concPieGame_rep hD hwc)
      (continuous_pieU hwc))

/-- **Exercise 130.2** (O&R, p. 130) for split-the-pie with concave utilities: the hypotheses of
`exercise_130_2` hold (an instance of the hypothesis bundle), so its conclusion holds with the
unique solution of (130.1). -/
theorem exercise_130_2_splitThePie (α : BkProb) (w : Fin 2 → ℝ → ℝ)
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 (1 - α))
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) :
    ∃ xstar ystar : Pie, (BkEq130 α (pieU w) xstar ystar ∧ BkEfficient (pieU w) xstar ∧
      BkEfficient (pieU w) ystar) ∧
      BkIsSPE α (pieU w) (bkRubProfile α (pieU w) (splitThePie_bkHyp α w hD hwc).cont
        (splitThePie_bkHyp α w hD hwc).nonneg xstar ystar) ∧
      ∀ s : BkProfile Pie, BkIsSPE α (pieU w) s → ∀ xs : List Pie,
        (s (proposerAt xs.length) ⟨brounds xs, isNonterminal_brounds xs xstar,
          bkPlayer_brounds xs⟩).1 = Sum.inl (Sum.inl (eqProposal xstar ystar xs.length)) := by
  have := nontrivial_pie
  have := preconnectedSpace_pie
  obtain ⟨⟨xstar, ystar⟩, hp, -⟩ := claim_7_4_l α w hD hwc
  obtain ⟨h1, h2⟩ := exercise_130_2 α (splitThePie_bkHyp α w hD hwc) (claim_7_4_l α w hD hwc) hp
  exact ⟨xstar, ystar, hp, h1, fun s hs xs => (h2 s hs xs).1⟩

/-- The linear case `uᵢ(x) = xᵢ` (O&R, p. 130 with `wᵢ = id`): the unique solution of (130.1) is
`x* = (1/(2 − α), (1 − α)/(2 − α))`, `y* = ((1 − α)/(2 − α), 1/(2 − α))`, so in every subgame
perfect equilibrium player 1 obtains `1/(2 − α)` immediately (Example 125.1 with `δ = 1 − α`). -/
theorem exercise_130_2_linear (α : BkProb) :
    BkEq130 α (pieU fun _ => id) (pieOf 0 (1 / (2 - α))) (pieOf 0 ((1 - α) / (2 - α))) ∧
      BkEfficient (pieU fun _ => id) (pieOf 0 (1 / (2 - α))) ∧
      BkEfficient (pieU fun _ => id) (pieOf 0 ((1 - α) / (2 - α))) ∧
      ∀ x y : Pie, BkEq130 α (pieU fun _ => id) x y →
        x = pieOf 0 (1 / (2 - α)) ∧ y = pieOf 0 ((1 - α) / (2 - α)) := by
  have h0 := α.pos
  have h1 := α.lt_one
  have h2 : (0 : ℝ) < 2 - α := by linarith
  have ha0 : (0 : ℝ) ≤ 1 / (2 - α) := by positivity
  have ha1 : 1 / (2 - α) ≤ (1 : ℝ) := by rw [div_le_one h2]; linarith
  have hb0 : (0 : ℝ) ≤ (1 - α) / (2 - α) := div_nonneg (by linarith) h2.le
  have hb1 : (1 - α) / (2 - α) ≤ (1 : ℝ) := by rw [div_le_one h2]; linarith
  obtain ⟨ex0, ex1⟩ := pieOf_zero_apply ha0 ha1
  obtain ⟨ey0, ey1⟩ := pieOf_zero_apply hb0 hb1
  have heff : ∀ x : Pie, BkEfficient (pieU fun _ => id) x := fun x ⟨y, hy⟩ => by
    have := hy 0
    have := hy 1
    simp only [pieU, id] at *
    linarith [x.add_eq_one, y.add_eq_one]
  refine ⟨⟨?_, ?_⟩, heff _, heff _, fun x y ⟨e0, e1⟩ => ?_⟩
  · simp only [pieU, id, ex0, ey0]
    field_simp
  · simp only [pieU, id, ex1, ey1]
    field_simp
    ring
  · simp only [pieU, id] at e0 e1
    rw [pie_other_share x, pie_other_share y] at e1
    have hx : x.1 0 = 1 / (2 - α) := by
      field_simp
      nlinarith
    have hy : y.1 0 = (1 - α) / (2 - α) := by
      rw [e0, hx]
      field_simp
    exact ⟨by rw [← hx, pieOf_share], by rw [← hy, pieOf_share]⟩

/-- **Claim** (O&R, §7.4.4, p. 130), as printed, is false: an increasing concave `w` with
`w(0) = 0` need not give a solution of (130.1). With `w(0) = 0`, `w(t) = 1 + t` for `t > 0` (both
players) and `α = 3/4` there is no pair of agreements satisfying (130.1) at all: `w` jumps at `0`
(concave functions on `[0, 1]` may be discontinuous at the endpoints). -/
theorem claim_7_4_l_printed_false :
    ∃ (α : BkProb) (w : ℝ → ℝ), StrictMonoOn w (Set.Icc 0 1) ∧ ConcaveOn ℝ (Set.Icc 0 1) w ∧
      w 0 = 0 ∧ ¬∃ x y : Pie, BkEq130 α (pieU fun _ => w) x y := by
  classical
  let w : ℝ → ℝ := fun t => if t = 0 then 0 else 1 + t
  have hw0 : w 0 = 0 := by simp [w]
  have hwpos : ∀ t, 0 < t → w t = 1 + t := fun t ht => by simp [w, ht.ne']
  refine ⟨⟨3 / 4, by norm_num, by norm_num⟩, w, ?_, ⟨convex_Icc 0 1, ?_⟩, hw0, ?_⟩
  · intro a ha c hc hac
    rw [hwpos c (lt_of_le_of_lt ha.1 hac)]
    rcases ha.1.lt_or_eq with ha0 | ha0
    · rw [hwpos a ha0]
      linarith
    · rw [← ha0, hw0]
      linarith [hc.1]
  · intro a ha c hc p q hp hq hpq
    have hle : ∀ t, 0 ≤ t → w t ≤ 1 + t := fun t ht => by
      rcases ht.lt_or_eq with h | h
      · rw [hwpos t h]
      · rw [← h, hw0]
        norm_num
    simp only [smul_eq_mul]
    by_cases hz : p * a + q * c = 0
    · have hpa : p * a = 0 := by nlinarith [mul_nonneg hp ha.1, mul_nonneg hq hc.1]
      have hqc : q * c = 0 := by nlinarith [mul_nonneg hp ha.1, mul_nonneg hq hc.1]
      have t1 : p * w a = 0 := by
        rcases mul_eq_zero.mp hpa with h | h
        · rw [h, zero_mul]
        · rw [h, hw0, mul_zero]
      have t2 : q * w c = 0 := by
        rcases mul_eq_zero.mp hqc with h | h
        · rw [h, zero_mul]
        · rw [h, hw0, mul_zero]
      rw [t1, t2, hz, hw0, add_zero]
    · have hpos : 0 < p * a + q * c :=
        lt_of_le_of_ne (add_nonneg (mul_nonneg hp ha.1) (mul_nonneg hq hc.1)) (Ne.symm hz)
      rw [hwpos _ hpos]
      nlinarith [mul_le_mul_of_nonneg_left (hle a ha.1) hp,
        mul_le_mul_of_nonneg_left (hle c hc.1) hq]
  · rintro ⟨x, y, e0, e1⟩
    simp only [pieU] at e0 e1
    have hle : ∀ t, 0 ≤ t → w t ≤ 1 + t := fun t ht => by
      rcases ht.lt_or_eq with h | h
      · rw [hwpos t h]
      · rw [← h, hw0]
        norm_num
    change w (y.1 0) = (1 - 3 / 4) * w (x.1 0) at e0
    change w (x.1 1) = (1 - 3 / 4) * w (y.1 1) at e1
    by_cases hx0 : x.1 0 = 0
    · have hx1 : x.1 1 = 1 := by linarith [x.add_eq_one]
      rw [hx1, hwpos 1 one_pos] at e1
      have := hle _ (y.nonneg 1)
      linarith [y.le_one 1]
    · have hxp : 0 < x.1 0 := lt_of_le_of_ne (x.nonneg 0) (Ne.symm hx0)
      rw [hwpos _ hxp] at e0
      by_cases hy0 : y.1 0 = 0
      · rw [hy0, hw0] at e0
        linarith
      · rw [hwpos _ (lt_of_le_of_ne (y.nonneg 0) (Ne.symm hy0))] at e0
        linarith [y.nonneg 0, x.le_one 0]

/-- The solutions of (130.1) for split-the-pie are MWG's stationary configurations with
`δ = 1 − α` (`x*` gives player 1 the share `x`, `y*` the share `w`). -/
theorem bkEq130_isStationary {α : BkProb} {w : Fin 2 → ℝ → ℝ} {x y : Pie}
    (h : BkEq130 α (pieU w) x y) :
    MWG.WelfareBargaining.IsStationary (w 0) (w 1) 1 (1 - α) (x.1 0) (y.1 0) := by
  obtain ⟨e0, e1⟩ := h
  simp only [pieU] at e0 e1
  rw [pie_other_share x, pie_other_share y] at e1
  exact ⟨y.nonneg 0, y.le_one 0, x.nonneg 0, x.le_one 0, e1, e0⟩

/-- **Claim** (O&R, §7.4.4, p. 129; forward reference to §15.4): as the probability of breakdown
`α` tends to `0`, the agreements `x*`, `y*` of the subgame perfect equilibria of the
split-the-pie game with a risk of breakdown (the solutions of (130.1), `exercise_130_2`) converge
to the Nash bargaining solution: if `z` maximises the Nash product `w₁(z) w₂(1 − z)` on `[0, 1]`,
then for every `ε > 0` there is `α₀ > 0` such that for every `α < α₀` every solution `(x*, y*)`
of (130.1) gives player 1 shares within `ε` of `z`. This is MWG Exercise 22.E.11(b)
(`exercise_22_E_11b`) with `δ = 1 − α`, stated for reuse in O&R Chapter 15. -/
theorem claim_7_4_m (w : Fin 2 → ℝ → ℝ) (hmono : ∀ i, StrictMonoOn (w i) (Set.Icc 0 1))
    (hconc : ∀ i, ConcaveOn ℝ (Set.Icc 0 1) (w i)) (hw0 : ∀ i, w i 0 = 0)
    (hwc : ContinuousOn (w 0) (Set.Icc 0 1)) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hmax : ∀ y ∈ Set.Icc (0 : ℝ) 1, w 0 y * w 1 (1 - y) ≤ w 0 z * w 1 (1 - z)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : BkProb, (α : ℝ) < α₀ → ∀ x y : Pie, BkEq130 α (pieU w) x y →
      |x.1 0 - z| < ε ∧ |y.1 0 - z| < ε := by
  obtain ⟨δ₀, hδ₀, H⟩ := MWG.WelfareBargaining.exercise_22_E_11b one_pos (hmono 0) hwc hz hmax hε
  refine ⟨min 1 (1 - δ₀), lt_min one_pos (by linarith), fun α hα x y h => ?_⟩
  have hα1 : (α : ℝ) < 1 - δ₀ := lt_of_lt_of_le hα (min_le_right _ _)
  have hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 (1 - α) :=
    ⟨one_pos, by linarith [α.lt_one], by linarith [α.pos], hmono 0, hmono 1, hconc 0, hconc 1,
      hw0 0, hw0 1⟩
  exact H (1 - α) (by linarith) _ _ hD (bkEq130_isStationary h)

/-- A concrete instance of the hypotheses of `claim_7_4_m`: linear utilities `wᵢ = id`, whose
Nash bargaining solution is `z = 1/2`. -/
theorem claim_7_4_m_instance :
    (∀ i : Fin 2, StrictMonoOn ((fun _ => id : Fin 2 → ℝ → ℝ) i) (Set.Icc 0 1)) ∧
      (∀ i : Fin 2, ConcaveOn ℝ (Set.Icc 0 1) ((fun _ => id : Fin 2 → ℝ → ℝ) i)) ∧
      (∀ i : Fin 2, (fun _ => id : Fin 2 → ℝ → ℝ) i 0 = 0) ∧
      ContinuousOn (id : ℝ → ℝ) (Set.Icc 0 1) ∧ (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, id y * id (1 - y) ≤ id (1 / 2 : ℝ) * id (1 - 1 / 2 : ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := MWG.WelfareBargaining.exercise_22_E_11b_instance (m := 1) one_pos
  exact ⟨fun _ => h1, fun _ => concaveOn_id (convex_Icc 0 1), fun _ => rfl, h2, h3, h4⟩

end OR.BargainingGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Fishburn-Rubinstein representation (O&R §7.2, claim 7.2.f, p. 119)

Osborne and Rubinstein, *A Course in Game Theory*, §7.2 (p. 119), state that C1-C4 imply that
for every `δ ∈ (0, 1)` a player's preference `≿ᵢ` over `X × T` is represented by `δᵗ uᵢ(x)`
for a continuous `uᵢ` (Fishburn and Rubinstein, 1982). As printed this is false: the book's
stationarity C3 only makes the comparisons `(x, t) ≿ (y, t)` and `(x, t) ≿ (y, t + 1)` time
invariant, which does not make indifference and strict preference between agreements further
apart in time invariant when an agreement has no "delayed equivalent".

## Contents

* **Full stationarity** `IsFullyStationary r`: `(x, t) ≿ (y, s)` iff `(x, t + 1) ≿ (y, s + 1)`
  (Fishburn and Rubinstein's stationarity). `IsFullyStationary.shift`, and the two halves of C3
  (`IsFullyStationary.stationary_succ`, `IsFullyStationary.stationary_same`).
* **The printed claim is false** (`claim_7_2_f_printed_false`): on `X = [1, 2]` (compact and
  connected) the relation `frCexPref` (`D` strictly worst; agreements ranked by `10 + x` in
  period `0` and by `x - t` in period `t ≥ 1`) satisfies C1-C4, but no `δ ∈ (0, 1)` and no
  `u : X → ℝ` at all give a representation `δᵗ u(x)`, and it is not fully stationary.
* **A zero agreement gives full stationarity**
  (`isFullyStationary_of_indifferent_disagreement`): if `X` is preconnected and sequential and
  `D ∼ (x₀, 0)` for some `x₀`, C1-C4 imply full stationarity. The steps are exported:
  `IsBargainingPref.indifferent_disagreement_of_zero` (`D ∼ (x₀, t)`),
  `IsBargainingPref.exists_delayed_equiv_of_pref` (a delayed equivalent `(y', 0) ∼ (y, 1)` exists
  as soon as `(y, 1) ≿ (z, 0)` for some `z`), `IsBargainingPref.exists_delayed_equiv`,
  `IsBargainingPref.delayed_equiv_propagate` (`(y', t) ∼ (y, t + 1)` for all `t`),
  `IsBargainingPref.indifferent_iterate` (`(y, k) ∼ (eᵏ y, 0)`) and
  `IsBargainingPref.pref_iff_iterate`; helpers `IsBargainingPref.pref_congr`,
  `IsBargainingPref.pref_add`, `IsBargainingPref.isClosed_pref_left`/`_right`,
  `IsBargainingPref.exists_indifferent_of_between`, `IsBargainingPref.pref_delayed_equiv_iff`,
  `IsBargainingPref.pref_iterate_iff`.

## Departures

* C4 is the book's sequential continuity; turning its sequential closedness into closedness
  uses `[SequentialSpace X]` (every first-countable space, in particular every subset of a
  Euclidean space, is sequential). Connectedness is used as `[PreconnectedSpace X]`.
-/

namespace OR.BargainingGames

open Kreps.ChoicePreferenceUtility OR.StrategicGames Filter Topology

variable {X : Type*}

/-! ### Full stationarity -/

/-- Fishburn and Rubinstein's *stationarity* (the form the representation theorem needs,
stronger than the book's C3, O&R §7.2, p. 119): `(x, t) ≿ (y, s)` iff
`(x, t + 1) ≿ (y, s + 1)`, for all agreements and periods. -/
def IsFullyStationary (r : Option (X × ℕ) → Option (X × ℕ) → Prop) : Prop :=
  ∀ x y t s, r (some (x, t)) (some (y, s)) ↔ r (some (x, t + 1)) (some (y, s + 1))

/-- Full stationarity: comparisons are invariant under a delay of `k` periods. -/
theorem IsFullyStationary.shift {r : Option (X × ℕ) → Option (X × ℕ) → Prop}
    (h : IsFullyStationary r) (x y : X) (t s k : ℕ) :
    r (some (x, t)) (some (y, s)) ↔ r (some (x, t + k)) (some (y, s + k)) := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => exact ih.trans (h x y (t + k) (s + k))

/-- Full stationarity implies the first half of the book's C3 (O&R, §7.2, p. 119):
`(x, t) ≿ (y, t + 1)` iff `(x, 0) ≿ (y, 1)`. -/
theorem IsFullyStationary.stationary_succ {r : Option (X × ℕ) → Option (X × ℕ) → Prop}
    (h : IsFullyStationary r) (x y : X) (t : ℕ) :
    r (some (x, t)) (some (y, t + 1)) ↔ r (some (x, 0)) (some (y, 1)) := by
  rw [h.shift x y 0 1 t, zero_add, add_comm 1 t]

/-- Full stationarity implies the second half of the book's C3 (O&R, §7.2, p. 119):
`(x, t) ≿ (y, t)` iff `(x, 0) ≿ (y, 0)`. -/
theorem IsFullyStationary.stationary_same {r : Option (X × ℕ) → Option (X × ℕ) → Prop}
    (h : IsFullyStationary r) (x y : X) (t : ℕ) :
    r (some (x, t)) (some (y, t)) ↔ r (some (x, 0)) (some (y, 0)) := by
  rw [h.shift x y 0 0 t, zero_add]

/-! ### The printed claim is false (p. 119) -/

/-- The period term of the counterexample's value: `10` in period `0`, `-t` in period
`t ≥ 1`. -/
def frCexShift : ℕ → ℝ
  | 0 => 10
  | n + 1 => -((n : ℝ) + 1)

/-- The counterexample's value of the agreement `(x, t)` on `X = [1, 2]`: `10 + x` in period
`0` and `x - t` in period `t ≥ 1`. -/
def frCexVal (p : ↥(Set.Icc (1 : ℝ) 2) × ℕ) : ℝ := (p.1 : ℝ) + frCexShift p.2

/-- The counterexample to the printed claim 7.2.f (O&R, §7.2, p. 119): disagreement `D`
(`none`) is strictly worse than every agreement, and agreements are ranked by `frCexVal`. -/
def frCexPref :
    Option (↥(Set.Icc (1 : ℝ) 2) × ℕ) → Option (↥(Set.Icc (1 : ℝ) 2) × ℕ) → Prop
  | _, none => True
  | none, some _ => False
  | some p, some q => frCexVal q ≤ frCexVal p

/-- Every alternative of the counterexample is at least as good as `D`. -/
theorem frCexPref_none_right (a : Option (↥(Set.Icc (1 : ℝ) 2) × ℕ)) :
    frCexPref a none := by
  cases a <;> trivial

/-- The value `frCexVal (x, t)` is continuous in `x` for fixed `t`. -/
theorem frCexVal_continuous (t : ℕ) :
    Continuous fun x : ↥(Set.Icc (1 : ℝ) 2) => frCexVal (x, t) :=
  continuous_subtype_val.add (continuous_const (y := frCexShift t))

/-- The counterexample `frCexPref` satisfies C1-C4 (O&R, §7.2, p. 119). -/
theorem frCexPref_isBargainingPref : IsBargainingPref frCexPref := by
  have hx : ∀ x : ↥(Set.Icc (1 : ℝ) 2), 1 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2 := fun x => x.2
  have hstep : ∀ (x : ↥(Set.Icc (1 : ℝ) 2)) t, frCexVal (x, t + 1) < frCexVal (x, t) := by
    intro x t
    cases t with
    | zero => simp only [frCexVal, frCexShift]; push_cast; linarith [hx x]
    | succ n => simp only [frCexVal, frCexShift]; push_cast; linarith
  refine ⟨⟨?_, ?_, ?_⟩, fun x t => trivial, fun x t => (hstep x t).le,
    fun x t _ => ⟨(hstep x t).le, not_le.mpr (hstep x t)⟩, fun x y t => ?_, fun x y t => ?_,
    fun xn yn x y t s hxn hyn h => ?_⟩
  · rintro (_ | p) (_ | q)
    · exact Or.inl trivial
    · exact Or.inr trivial
    · exact Or.inl trivial
    · exact le_total (frCexVal p) (frCexVal q) |>.symm
  · rintro (_ | p)
    · trivial
    · exact le_refl (frCexVal p)
  · rintro a b (_ | w) hab hbc
    · exact frCexPref_none_right a
    · rcases a with _ | p
      · rcases b with _ | q
        · exact hbc
        · exact hab.elim
      · rcases b with _ | q
        · exact hbc.elim
        · exact le_trans (b := frCexVal q) hbc hab
  · change frCexVal (y, t + 1) ≤ frCexVal (x, t) ↔ frCexVal (y, 1) ≤ frCexVal (x, 0)
    cases t with
    | zero => exact Iff.rfl
    | succ n =>
      simp only [frCexVal, frCexShift]
      push_cast
      constructor <;> intro <;> linarith [hx x, hx y]
  · change frCexVal (y, t) ≤ frCexVal (x, t) ↔ frCexVal (y, 0) ≤ frCexVal (x, 0)
    cases t with
    | zero => exact Iff.rfl
    | succ n =>
      simp only [frCexVal, frCexShift]
      constructor <;> intro <;> linarith
  · change frCexVal (y, s) ≤ frCexVal (x, t)
    exact le_of_tendsto_of_tendsto' (((frCexVal_continuous s).tendsto y).comp hyn)
      (((frCexVal_continuous t).tendsto x).comp hxn) h

/-- The point `1` of the counterexample's `X = [1, 2]`. -/
def frCexOne : ↥(Set.Icc (1 : ℝ) 2) := ⟨1, by norm_num, by norm_num⟩

/-- The point `2` of the counterexample's `X = [1, 2]`. -/
def frCexTwo : ↥(Set.Icc (1 : ℝ) 2) := ⟨2, by norm_num, by norm_num⟩

/-- In the counterexample `(1, 1) ∼ (2, 2)` (both have value `0`). -/
theorem frCexPref_one_one_two_two :
    Indifferent frCexPref (some (frCexOne, 1)) (some (frCexTwo, 2)) := by
  refine ⟨?_, ?_⟩
  · change frCexVal (frCexTwo, 2) ≤ frCexVal (frCexOne, 1)
    simp only [frCexVal, frCexShift, frCexOne, frCexTwo]
    norm_num
  · change frCexVal (frCexOne, 1) ≤ frCexVal (frCexTwo, 2)
    simp only [frCexVal, frCexShift, frCexOne, frCexTwo]
    norm_num

/-- In the counterexample `(1, 0) ≻ (2, 1)` (values `11` and `1`). -/
theorem frCexPref_not_two_one_one_zero :
    ¬frCexPref (some (frCexTwo, 1)) (some (frCexOne, 0)) := by
  change ¬frCexVal (frCexOne, 0) ≤ frCexVal (frCexTwo, 1)
  simp only [frCexVal, frCexShift, frCexOne, frCexTwo]
  norm_num

/-- The counterexample `frCexPref` is not fully stationary: `(1, 0) ≻ (2, 1)` but
`(1, 1) ∼ (2, 2)`. -/
theorem frCexPref_not_isFullyStationary : ¬IsFullyStationary frCexPref := fun h =>
  frCexPref_not_two_one_one_zero ((h frCexTwo frCexOne 1 0).mpr frCexPref_one_one_two_two.2)

/-- No `δ ∈ (0, 1)` and no `u` (continuous or not) represent the counterexample by `δᵗ u(x)`:
`(1, 1) ∼ (2, 2)` forces `u 1 = δ u 2`, hence `(1, 0) ∼ (2, 1)`, but `(1, 0) ≻ (2, 1)`. -/
theorem frCexPref_not_isDiscountedRep : ¬∃ (δ : ℝ) (u : ↥(Set.Icc (1 : ℝ) 2) → ℝ),
    0 < δ ∧ δ < 1 ∧ IsDiscountedRep δ u frCexPref := by
  rintro ⟨δ, u, hδ0, -, hr⟩
  have h12 := (hr frCexOne 1 frCexTwo 2).mp frCexPref_one_one_two_two.1
  have h21 := (hr frCexTwo 2 frCexOne 1).mp frCexPref_one_one_two_two.2
  have heq : δ * u frCexOne = δ * (δ * u frCexTwo) := by
    rw [pow_one] at h12 h21
    nlinarith
  have hu := mul_left_cancel₀ hδ0.ne' heq
  refine frCexPref_not_two_one_one_zero ((hr frCexTwo 1 frCexOne 0).mpr ?_)
  rw [pow_zero, one_mul, pow_one, hu]

/-- **Claim** (O&R, §7.2, p. 119), as printed: "if `≿ᵢ` satisfies C1-C4 (and `X` is a compact
connected subset of a Euclidean space) then for every `δ ∈ (0, 1)` there is a continuous `uᵢ`
with `δᵗ uᵢ(x)` representing `≿ᵢ` on `X × T`". This is false: on `X = [1, 2]` (compact and
connected) the relation `frCexPref` satisfies C1-C4, but no `δ ∈ (0, 1)` and no `u : X → ℝ`
whatsoever give a representation; it is also not fully stationary (the hypothesis
Fishburn and Rubinstein actually use). -/
theorem claim_7_2_f_printed_false :
    IsCompact (Set.Icc (1 : ℝ) 2) ∧ IsConnected (Set.Icc (1 : ℝ) 2) ∧
      ∃ r : Option (↥(Set.Icc (1 : ℝ) 2) × ℕ) → Option (↥(Set.Icc (1 : ℝ) 2) × ℕ) → Prop,
        IsBargainingPref r ∧ (¬∃ (δ : ℝ) (u : ↥(Set.Icc (1 : ℝ) 2) → ℝ),
          0 < δ ∧ δ < 1 ∧ IsDiscountedRep δ u r) ∧ ¬IsFullyStationary r :=
  ⟨isCompact_Icc, isConnected_Icc (by norm_num), frCexPref, frCexPref_isBargainingPref,
    frCexPref_not_isDiscountedRep, frCexPref_not_isFullyStationary⟩

/-! ### A zero agreement gives full stationarity -/

variable [TopologicalSpace X] {r : Option (X × ℕ) → Option (X × ℕ) → Prop}

/-- Comparisons respect indifference on both sides: if `a ∼ a'` and `b ∼ b'` then `a ≿ b` iff
`a' ≿ b'`. -/
theorem IsBargainingPref.pref_congr (hb : IsBargainingPref r) {a a' b b' : Option (X × ℕ)}
    (ha : Indifferent r a a') (hb' : Indifferent r b b') : r a b ↔ r a' b' :=
  ⟨fun h => hb.isPreference.trans _ _ _ ha.2 (hb.isPreference.trans _ _ _ h hb'.1),
    fun h => hb.isPreference.trans _ _ _ ha.1 (hb.isPreference.trans _ _ _ h hb'.2)⟩

/-- Time is valuable over several periods: `(x, t) ≿ (x, t + k)` (C2 iterated). -/
theorem IsBargainingPref.pref_add (hb : IsBargainingPref r) (x : X) (t k : ℕ) :
    r (some (x, t)) (some (x, t + k)) := by
  induction k with
  | zero => exact hb.isPreference.refl _
  | succ k ih => exact hb.isPreference.trans _ _ _ ih (hb.time_valuable x (t + k))

/-- Step 1: if `D ∼ (x₀, 0)` then `D ∼ (x₀, t)` for every period `t` (C1 and C2). -/
theorem IsBargainingPref.indifferent_disagreement_of_zero (hb : IsBargainingPref r) {x₀ : X}
    (hx₀ : Indifferent r none (some (x₀, 0))) (t : ℕ) : Indifferent r none (some (x₀, t)) :=
  ⟨hb.isPreference.trans _ _ _ hx₀.1 (by simpa using hb.pref_add x₀ 0 t),
    hb.agree_pref_disagree x₀ t⟩

/-- C4 makes `{z | (z, t) ≿ (y, s)}` sequentially closed. -/
theorem IsBargainingPref.isSeqClosed_pref_left (hb : IsBargainingPref r) (y : X) (t s : ℕ) :
    IsSeqClosed {z | r (some (z, t)) (some (y, s))} := fun zn z hzn hz =>
  hb.continuous zn (fun _ => y) z y t s hz tendsto_const_nhds hzn

/-- C4 makes `{z | (y, s) ≿ (z, t)}` sequentially closed. -/
theorem IsBargainingPref.isSeqClosed_pref_right (hb : IsBargainingPref r) (y : X) (t s : ℕ) :
    IsSeqClosed {z | r (some (y, s)) (some (z, t))} := fun zn z hzn hz =>
  hb.continuous (fun _ => y) zn y z s t tendsto_const_nhds hz hzn

/-- In a sequential space C4 makes `{z | (z, t) ≿ (y, s)}` closed. -/
theorem IsBargainingPref.isClosed_pref_left [SequentialSpace X] (hb : IsBargainingPref r)
    (y : X) (t s : ℕ) : IsClosed {z | r (some (z, t)) (some (y, s))} :=
  (hb.isSeqClosed_pref_left y t s).isClosed

/-- In a sequential space C4 makes `{z | (y, s) ≿ (z, t)}` closed. -/
theorem IsBargainingPref.isClosed_pref_right [SequentialSpace X] (hb : IsBargainingPref r)
    (y : X) (t s : ℕ) : IsClosed {z | r (some (y, s)) (some (z, t))} :=
  (hb.isSeqClosed_pref_right y t s).isClosed

/-- Connectedness: if `(a, t) ≿ (y, s) ≿ (b, t)` then some `(z, t)` is indifferent to
`(y, s)` (`X` preconnected and sequential). -/
theorem IsBargainingPref.exists_indifferent_of_between [PreconnectedSpace X] [SequentialSpace X]
    (hb : IsBargainingPref r) {a b y : X} {t s : ℕ} (ha : r (some (a, t)) (some (y, s)))
    (hb2 : r (some (y, s)) (some (b, t))) : ∃ z, Indifferent r (some (z, t)) (some (y, s)) := by
  obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.mp isPreconnected_univ
    {z | r (some (z, t)) (some (y, s))} {z | r (some (y, s)) (some (z, t))}
    (hb.isClosed_pref_left y t s) (hb.isClosed_pref_right y t s)
    (fun z _ => hb.isPreference.complete _ _) ⟨a, trivial, ha⟩ ⟨b, trivial, hb2⟩
  exact ⟨z, hz1, hz2⟩

/-- A delayed equivalent exists as soon as `(y, 1) ≿ (z, 0)` for some `z`: then
`(y', 0) ∼ (y, 1)` for some `y'` (no zero agreement needed; connectedness argument). -/
theorem IsBargainingPref.exists_delayed_equiv_of_pref [PreconnectedSpace X] [SequentialSpace X]
    (hb : IsBargainingPref r) {y z : X} (hyz : r (some (y, 1)) (some (z, 0))) :
    ∃ y', Indifferent r (some (y', 0)) (some (y, 1)) :=
  hb.exists_indifferent_of_between (hb.time_valuable y 0) hyz

/-- Step 2: if `D ∼ (x₀, 0)`, every `(y, 1)` has a delayed equivalent `(y', 0) ∼ (y, 1)`. -/
theorem IsBargainingPref.exists_delayed_equiv [PreconnectedSpace X] [SequentialSpace X]
    (hb : IsBargainingPref r) {x₀ : X} (hx₀ : Indifferent r none (some (x₀, 0))) (y : X) :
    ∃ y', Indifferent r (some (y', 0)) (some (y, 1)) :=
  hb.exists_delayed_equiv_of_pref
    (hb.isPreference.trans _ _ _ (hb.agree_pref_disagree y 1) hx₀.1)

/-- Step 3 (propagation): if `D ∼ (x₀, 0)` and `(y', 0) ∼ (y, 1)` then `(y', t) ∼ (y, t + 1)`
for every period `t`. -/
theorem IsBargainingPref.delayed_equiv_propagate [PreconnectedSpace X] [SequentialSpace X]
    (hb : IsBargainingPref r) {x₀ : X} (hx₀ : Indifferent r none (some (x₀, 0))) {y y' : X}
    (h : Indifferent r (some (y', 0)) (some (y, 1))) (t : ℕ) :
    Indifferent r (some (y', t)) (some (y, t + 1)) := by
  have h1 : r (some (y', t)) (some (y, t + 1)) := (hb.stationary_succ y' y t).mpr h.1
  refine ⟨h1, ?_⟩
  have hlow : r (some (y, t + 1)) (some (x₀, t)) := hb.isPreference.trans _ _ _
    (hb.agree_pref_disagree y (t + 1)) (hb.indifferent_disagreement_of_zero hx₀ t).1
  obtain ⟨z, hz⟩ := hb.exists_indifferent_of_between h1 hlow
  have h2 : r (some (z, 0)) (some (y', 0)) :=
    hb.isPreference.trans _ _ _ ((hb.stationary_succ z y t).mp hz.1) h.2
  exact hb.isPreference.trans _ _ _ hz.2 ((hb.stationary_same z y' t).mpr h2)

/-- `e` maps preferences at time `0` both ways when `(e y, 0) ∼ (y, 1)` for every `y`:
`(e a, 0) ≿ (e b, 0)` iff `(a, 0) ≿ (b, 0)` (C3). -/
theorem IsBargainingPref.pref_delayed_equiv_iff (hb : IsBargainingPref r) {e : X → X}
    (he : ∀ y, Indifferent r (some (e y, 0)) (some (y, 1))) (a b : X) :
    r (some (e a, 0)) (some (e b, 0)) ↔ r (some (a, 0)) (some (b, 0)) :=
  (hb.pref_congr (he a) (he b)).trans (hb.stationary_same a b 1)

/-- Iterating `pref_delayed_equiv_iff`: `(eᵏ a, 0) ≿ (eᵏ b, 0)` iff `(a, 0) ≿ (b, 0)`. -/
theorem IsBargainingPref.pref_iterate_iff (hb : IsBargainingPref r) {e : X → X}
    (he : ∀ y, Indifferent r (some (e y, 0)) (some (y, 1))) (k : ℕ) (a b : X) :
    r (some (e^[k] a, 0)) (some (e^[k] b, 0)) ↔ r (some (a, 0)) (some (b, 0)) := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      hb.pref_delayed_equiv_iff he, ih]

/-- Step 4: if `D ∼ (x₀, 0)` and `(e y, 0) ∼ (y, 1)` for every `y`, then
`(y, k) ∼ (eᵏ y, 0)` for every `k` and `y`. -/
theorem IsBargainingPref.indifferent_iterate [PreconnectedSpace X] [SequentialSpace X]
    (hb : IsBargainingPref r) {x₀ : X} (hx₀ : Indifferent r none (some (x₀, 0)))
    {e : X → X} (he : ∀ y, Indifferent r (some (e y, 0)) (some (y, 1))) (k : ℕ) (y : X) :
    Indifferent r (some (y, k)) (some (e^[k] y, 0)) := by
  induction k generalizing y with
  | zero => exact hb.isPreference.indifferent_refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact hb.isPreference.indifferent_trans
      (IsPreference.indifferent_symm (hb.delayed_equiv_propagate hx₀ (he y) k)) (ih (e y))

/-- Step 5: if `D ∼ (x₀, 0)` and `(e y, 0) ∼ (y, 1)` for every `y`, then
`(x, t) ≿ (y, s)` iff `(eᵗ x, 0) ≿ (eˢ y, 0)`. -/
theorem IsBargainingPref.pref_iff_iterate [PreconnectedSpace X] [SequentialSpace X]
    (hb : IsBargainingPref r) {x₀ : X} (hx₀ : Indifferent r none (some (x₀, 0)))
    {e : X → X} (he : ∀ y, Indifferent r (some (e y, 0)) (some (y, 1))) (x y : X) (t s : ℕ) :
    r (some (x, t)) (some (y, s)) ↔ r (some (e^[t] x, 0)) (some (e^[s] y, 0)) :=
  hb.pref_congr (hb.indifferent_iterate hx₀ he t x) (hb.indifferent_iterate hx₀ he s y)

/-- Fishburn-Rubinstein's condition gives full stationarity (O&R, §7.2, p. 119): if `X` is
preconnected (and sequential, so that C4 gives closed sets), `≿` satisfies C1-C4 and
`D ∼ (x₀, 0)` for some agreement `x₀`, then `(x, t) ≿ (y, s)` iff `(x, t + 1) ≿ (y, s + 1)`. -/
theorem isFullyStationary_of_indifferent_disagreement [PreconnectedSpace X] [SequentialSpace X]
    (hb : IsBargainingPref r) {x₀ : X} (hx₀ : Indifferent r none (some (x₀, 0))) :
    IsFullyStationary r := by
  choose e he using hb.exists_delayed_equiv hx₀
  intro x y t s
  rw [hb.pref_iff_iterate hx₀ he x y t s, hb.pref_iff_iterate hx₀ he x y (t + 1) (s + 1),
    Function.iterate_succ_apply', Function.iterate_succ_apply', hb.pref_delayed_equiv_iff he]

end OR.BargainingGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Fishburn-Rubinstein representation theorem (O&R §7.2, claim 7.2.f, p. 119)

Osborne and Rubinstein, *A Course in Game Theory*, §7.2 (p. 119), cite Fishburn and Rubinstein
(1982): under C1-C4 (with full stationarity, see `IsFullyStationary` in
`ORBargainingGames.FishburnRubinstein`) for every `δ ∈ (0, 1)` there is a continuous `u ≥ 0`
such that `δᵗ u(x)` (with `D ↦ 0`) represents `≿` on `(X × T) ∪ {D}`.

## Main result

* `exists_isDiscountedRepD_of_isFullyStationary`: `X` compact, connected, separable and first
  countable, `≿` satisfying C1-C4 and full stationarity, `0 < δ < 1`: there is a continuous
  `u : X → ℝ`, `u ≥ 0`, with `IsDiscountedRepD δ u ≿`.

## Proof

* A continuous `w` represents the period-`0` preference (Debreu's theorem, Kreps
  `continuous_represents_of_continuous_connected`; `IsBargainingPref.exists_time_zero_utility`).
* *Fundamental domain* (`IsBargainingPref.exists_isDiscountedRepD_of_fundamental`): given `p`, `q`
  with `(q, 0) ∼ (p, 1)` and `(q, k) ≻ D` for all `k`, and such that every agreement `(y, 0) ≻ D`
  is indifferent, after delays, to some `(z, k)` with `w q ≤ w z ≤ w p`, the value
  `δᵏ ℓ(w z) / δʲ` (`ℓ = frLevel`, affine from `[w q, w p]` onto `[δ, 1]`) is well defined and
  represents `≿` (`IsBargainingPref.pref_iff_frLevel` on the fundamental domain).
* Continuity (`IsBargainingPref.continuous_of_isDiscountedRepD`): a representation whose
  values fill `(0, ∞)` up to powers of `δ` has an interval as image (by connectedness and C4), so
  its strict upper and lower sets are the open strict contour sets of the period-`0` preference.
* Two cases: `D ∼ (x_min, 0)` (`p` the best point, `q` its delayed equivalent; agreements are
  pushed back into the domain), and `D` strictly worst (`q` the worst point, `p` with
  `(p, 1) ∼ (q, 0)`; agreements are delayed into the domain; if no such `p` exists,
  `u = w + c`). Delays eventually push agreements below any agreement `≻ D`
  (`IsBargainingPref.not_strict_of_forall_pref`, sequential compactness and C4).

## Departures

* Topological hypotheses: `[CompactSpace X] [ConnectedSpace X] [SeparableSpace X]
  [FirstCountableTopology X]` (every compact connected subset of a Euclidean space qualifies);
  first countability turns C4 into closedness on `X` and `X × X`.
-/

namespace OR.BargainingGames

open Kreps.ChoicePreferenceUtility OR.StrategicGames Filter Topology

variable {X : Type*} {r : Option (X × ℕ) → Option (X × ℕ) → Prop}

/-- Full stationarity shifts indifference: `(x, t) ∼ (y, s)` gives `(x, t + k) ∼ (y, s + k)`. -/
theorem IsFullyStationary.indifferent_shift (h : IsFullyStationary r) {x y : X} {t s : ℕ}
    (hi : Indifferent r (some (x, t)) (some (y, s))) (k : ℕ) :
    Indifferent r (some (x, t + k)) (some (y, s + k)) :=
  ⟨(h.shift x y t s k).mp hi.1, (h.shift y x s t k).mp hi.2⟩

/-- The affine level map `ℓ(a) = δ + (1 - δ) (a - lo) / (hi - lo)`, sending `[lo, hi]` onto
`[δ, 1]` (the fundamental domain of the Fishburn-Rubinstein construction, O&R §7.2, p. 119). -/
noncomputable def frLevel (δ lo hi a : ℝ) : ℝ := δ + (1 - δ) * ((a - lo) / (hi - lo))

/-- `ℓ(lo) = δ`. -/
theorem frLevel_lo (δ lo hi : ℝ) : frLevel δ lo hi lo = δ := by
  simp [frLevel]

/-- `ℓ(hi) = 1`. -/
theorem frLevel_hi (δ : ℝ) {lo hi : ℝ} (h : lo < hi) : frLevel δ lo hi hi = 1 := by
  rw [frLevel, div_self (sub_pos.2 h).ne']
  ring

/-- `ℓ` is strictly increasing when `δ < 1` and `lo < hi`. -/
theorem frLevel_le_frLevel_iff {δ lo hi : ℝ} (hδ1 : δ < 1) (h : lo < hi) (a b : ℝ) :
    frLevel δ lo hi a ≤ frLevel δ lo hi b ↔ a ≤ b := by
  have hd : 0 < hi - lo := sub_pos.2 h
  have hc : 0 < (1 - δ) / (hi - lo) := div_pos (sub_pos.2 hδ1) hd
  have he : frLevel δ lo hi b - frLevel δ lo hi a = (1 - δ) / (hi - lo) * (b - a) := by
    unfold frLevel
    field_simp
    ring
  constructor
  · intro hab
    by_contra hne
    have : (1 - δ) / (hi - lo) * (b - a) < 0 := mul_neg_of_pos_of_neg hc (by linarith)
    linarith
  · intro hab
    have : 0 ≤ (1 - δ) / (hi - lo) * (b - a) := mul_nonneg hc.le (by linarith)
    linarith

/-- `ℓ` inverts the affine map `s ↦ lo + (s - δ) / (1 - δ) (hi - lo)`. -/
theorem frLevel_inv {δ lo hi : ℝ} (hδ1 : δ < 1) (h : lo < hi) (s : ℝ) :
    frLevel δ lo hi (lo + (s - δ) / (1 - δ) * (hi - lo)) = s := by
  have hd : hi - lo ≠ 0 := (sub_pos.2 h).ne'
  have h1 : 1 - δ ≠ 0 := (sub_pos.2 hδ1).ne'
  unfold frLevel
  field_simp
  ring

/-- Every `c > 0` is, up to powers of `δ ∈ (0, 1)`, a value in `[δ, 1]`:
`δʲ c = δᵏ s` with `δ ≤ s ≤ 1`. -/
theorem exists_pow_mul_eq_pow_mul {δ c : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hc : 0 < c) :
    ∃ (j k : ℕ) (s : ℝ), δ ≤ s ∧ s ≤ 1 ∧ δ ^ j * c = δ ^ k * s := by
  classical
  by_cases hc1 : c ≤ 1
  · have hex : ∃ n : ℕ, δ ^ n < c := exists_pow_lt_of_lt_one hc hδ1
    have hn : δ ^ Nat.find hex < c := Nat.find_spec hex
    have hn0 : Nat.find hex ≠ 0 := by
      intro h
      rw [h, pow_zero] at hn
      linarith
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hm' : c ≤ δ ^ m := not_lt.1 (Nat.find_min hex (by omega))
    rw [hm, pow_succ] at hn
    have hpm : 0 < δ ^ m := pow_pos hδ0 m
    refine ⟨0, m, c / δ ^ m, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hpm]
      linarith
    · rw [div_le_one hpm]
      exact hm'
    · field_simp
  · replace hc1 := not_le.1 hc1
    have hex : ∃ n : ℕ, δ ^ n * c ≤ 1 := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hc) hδ1
      have := mul_lt_mul_of_pos_right hn hc
      rw [inv_mul_cancel₀ hc.ne'] at this
      exact ⟨n, this.le⟩
    have hn : δ ^ Nat.find hex * c ≤ 1 := Nat.find_spec hex
    have hn0 : Nat.find hex ≠ 0 := by
      intro h
      rw [h, pow_zero, one_mul] at hn
      linarith
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hm' : 1 < δ ^ m * c := not_le.1 (Nat.find_min hex (by omega))
    rw [hm] at hn
    refine ⟨m + 1, 0, δ ^ (m + 1) * c, ?_, hn, by ring⟩
    rw [pow_succ]
    nlinarith

variable [TopologicalSpace X]

/-- Delays eventually push an agreement below any agreement `(p, 0) ≻ D`: if `(y, n) ≿ (p, 0)`
for every `n` (and the delays of `y` stay above some `(b, 0)`), then `(p, 0) ⊁ D`. Sequential
compactness and C4 (O&R §7.2, p. 119). -/
theorem IsBargainingPref.not_strict_of_forall_pref [CompactSpace X] [FirstCountableTopology X]
    [PreconnectedSpace X] (hb : IsBargainingPref r) (hfs : IsFullyStationary r) {y p b : X}
    (h : ∀ n, r (some (y, n)) (some (p, 0))) (hlow : ∀ n, r (some (y, n)) (some (b, 0))) :
    ¬Strict r (some (p, 0)) none := by
  intro hp
  have hex : ∀ n : ℕ, ∃ z, Indifferent r (some (z, 0)) (some (y, n)) := fun n =>
    hb.exists_indifferent_of_between (by simpa using hb.pref_add y 0 n) (hlow n)
  choose s hs using hex
  obtain ⟨x, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq s
  have hstep : ∀ n, r (some ((s ∘ φ) n, 1)) (some ((s ∘ φ) (n + 1), 0)) := by
    intro n
    have h1 := hfs.indifferent_shift (hs (φ n)) 1
    rw [zero_add] at h1
    have h2 : r (some (y, φ n + 1)) (some (y, φ (n + 1))) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hφ (Nat.lt_succ_self n))
      rw [hd]
      exact hb.pref_add y _ d
    exact hb.isPreference.trans _ _ _ h1.1 (hb.isPreference.trans _ _ _ h2 (hs (φ (n + 1))).2)
  have hx1 : r (some (x, 1)) (some (x, 0)) :=
    hb.continuous (s ∘ φ) (fun n => (s ∘ φ) (n + 1)) x x 1 0 hlim
      (hlim.comp (tendsto_add_atTop_nat 1)) hstep
  have hx0 : r (some (x, 0)) (some (p, 0)) :=
    hb.isSeqClosed_pref_left p 0 0
      (fun n => hb.isPreference.trans _ _ _ (hs (φ n)).1 (h (φ n))) hlim
  have hxD : Strict r (some (x, 0)) none := hb.isPreference.strict_of_pref_of_strict hx0 hp
  exact (hb.time_valuable_strict x 0 hxD).2 hx1

/-- The ends of a fundamental domain are strictly ranked: if `w` represents the period-`0`
preference, `(q, 0) ∼ (p, 1)` and `(q, 0) ≻ D`, then `w q < w p` (C2). -/
theorem IsBargainingPref.lt_of_fundamental (hb : IsBargainingPref r) {w : X → ℝ}
    (hw : ∀ x y, r (some (x, 0)) (some (y, 0)) ↔ w y ≤ w x) {p q : X}
    (hpq : Indifferent r (some (q, 0)) (some (p, 1))) (hq0 : Strict r (some (q, 0)) none) :
    w q < w p := by
  have hpD : Strict r (some (p, 0)) none := hb.isPreference.strict_of_pref_of_strict
    (hb.isPreference.trans _ _ _ (hb.time_valuable p 0) hpq.2) hq0
  have h1 : Strict r (some (p, 0)) (some (q, 0)) :=
    hb.isPreference.strict_of_strict_of_pref (hb.time_valuable_strict p 0 hpD) hpq.2
  exact not_le.1 (fun h => h1.2 ((hw _ _).2 h))

/-- On a fundamental domain `w q ≤ w z ≤ w p` (with `(q, 0) ∼ (p, 1)` and `(q, 0) ≻ D`), full
stationarity makes `δᵏ ℓ(w z)` represent the agreements: `(z, k) ≿ (z', k')` iff
`δᵏ' ℓ(w z') ≤ δᵏ ℓ(w z)` (`ℓ = frLevel`; O&R §7.2, p. 119). -/
theorem IsBargainingPref.pref_iff_frLevel (hb : IsBargainingPref r) (hfs : IsFullyStationary r)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {w : X → ℝ}
    (hw : ∀ x y, r (some (x, 0)) (some (y, 0)) ↔ w y ≤ w x) {p q : X}
    (hpq : Indifferent r (some (q, 0)) (some (p, 1))) (hq0 : Strict r (some (q, 0)) none)
    {z z' : X} (hz1 : w q ≤ w z) (hz2 : w z ≤ w p) (hz1' : w q ≤ w z') (hz2' : w z' ≤ w p)
    (k k' : ℕ) :
    r (some (z, k)) (some (z', k')) ↔
      δ ^ k' * frLevel δ (w q) (w p) (w z') ≤ δ ^ k * frLevel δ (w q) (w p) (w z) := by
  have tr := hb.isPreference.trans
  have hlt := hb.lt_of_fundamental hw hpq hq0
  have hLle := frLevel_le_frLevel_iff hδ1 hlt
  have hlo := frLevel_lo δ (w q) (w p)
  have hhi := frLevel_hi δ hlt
  have hLlo : ∀ {a : X}, w q ≤ w a → δ ≤ frLevel δ (w q) (w p) (w a) := fun ha =>
    hlo.symm.le.trans ((hLle _ _).2 ha)
  have hLhi : ∀ {a : X}, w a ≤ w p → frLevel δ (w q) (w p) (w a) ≤ 1 := fun ha =>
    ((hLle _ _).2 ha).trans hhi.le
  -- (b) `(a, 0) ≿ (b, d + 1)` on the domain
  have hB : ∀ {a b : X}, w q ≤ w a → w b ≤ w p → ∀ d : ℕ, r (some (a, 0)) (some (b, d + 1)) := by
    intro a b ha hb' d
    have h2 : r (some (p, 1)) (some (b, 1)) := (hb.stationary_same p b 1).2 ((hw _ _).2 hb')
    have h3 : r (some (b, 1)) (some (b, d + 1)) := by
      have := hb.pref_add b 1 d
      rwa [add_comm 1 d] at this
    exact tr _ _ _ ((hw _ _).2 ha) (tr _ _ _ hpq.1 (tr _ _ _ h2 h3))
  -- (c) `(a, e + 2) ≺ (b, 0)` on the domain
  have hC2 : ∀ {a b : X}, w a ≤ w p → w q ≤ w b → ∀ e : ℕ,
      ¬r (some (a, e + 1 + 1)) (some (b, 0)) := by
    intro a b ha hb' e h
    have h1 : r (some (p, e + 1 + 1)) (some (a, e + 1 + 1)) :=
      (hb.stationary_same p a _).2 ((hw _ _).2 ha)
    have h2 : r (some (q, e + 1)) (some (p, e + 1 + 1)) := by
      have := (hfs.indifferent_shift hpq (e + 1)).1
      rwa [zero_add, add_comm 1 (e + 1)] at this
    have h4 : Strict r (some (q, 0)) (some (q, e + 1)) := by
      have h0 := hb.time_valuable_strict q 0 hq0
      rw [zero_add] at h0
      have h5 := hb.pref_add q 1 e
      rw [add_comm 1 e] at h5
      exact hb.isPreference.strict_of_strict_of_pref h0 h5
    exact h4.2 (tr _ _ _ h2 (tr _ _ _ h1 (tr _ _ _ h ((hw _ _).2 hb'))))
  -- (c) `(a, 1) ≿ (b, 0)` iff `ℓ(w b) ≤ δ ℓ(w a)` on the domain
  have hC1 : ∀ {a b : X}, w q ≤ w a → w a ≤ w p → w q ≤ w b → w b ≤ w p →
      (r (some (a, 1)) (some (b, 0)) ↔
        frLevel δ (w q) (w p) (w b) ≤ δ * frLevel δ (w q) (w p) (w a)) := by
    intro a b ha1 ha2 hb1 hb2
    constructor
    · intro h
      have h1 : r (some (q, 0)) (some (b, 0)) :=
        tr _ _ _ hpq.1 (tr _ _ _ ((hb.stationary_same p a 1).2 ((hw _ _).2 ha2)) h)
      have h2 : r (some (a, 1)) (some (p, 1)) := tr _ _ _ h (tr _ _ _ ((hw _ _).2 hb1) hpq.1)
      have e1 : w b ≤ w q := (hw _ _).1 h1
      have e2 : w p ≤ w a := (hw _ _).1 ((hb.stationary_same a p 1).1 h2)
      rw [le_antisymm e1 hb1, le_antisymm ha2 e2, hlo, hhi, mul_one]
    · intro h
      have hLb := hLlo hb1
      have hLa := hLhi ha2
      have e1 : frLevel δ (w q) (w p) (w b) ≤ frLevel δ (w q) (w p) (w q) := by
        rw [hlo]
        nlinarith
      have e2 : frLevel δ (w q) (w p) (w p) ≤ frLevel δ (w q) (w p) (w a) := by
        rw [hhi]
        nlinarith
      rw [hLle] at e1 e2
      exact tr _ _ _ ((hb.stationary_same a p 1).2 ((hw _ _).2 e2)) (tr _ _ _ hpq.2 ((hw _ _).2 e1))
  have hLz := hLlo hz1
  have hLz' := hLlo hz1'
  have hLz2 := hLhi hz2
  have hLz2' := hLhi hz2'
  rcases le_total k k' with hkk | hkk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk
    have hs := hfs.shift z z' 0 d k
    rw [zero_add, add_comm d k] at hs
    rw [← hs, pow_add, mul_assoc, mul_le_mul_iff_right₀ (pow_pos hδ0 k)]
    cases d with
    | zero => rw [pow_zero, one_mul, hw, hLle]
    | succ d =>
      refine iff_of_true (hB hz1 hz2' d) ?_
      have hd : δ ^ (d + 1) ≤ δ := pow_le_of_le_one hδ0.le hδ1.le (Nat.succ_ne_zero d)
      have hd0 : 0 < δ ^ (d + 1) := pow_pos hδ0 _
      nlinarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk
    have hs := hfs.shift z z' d 0 k'
    rw [zero_add, add_comm d k'] at hs
    rw [← hs, pow_add, mul_assoc, mul_le_mul_iff_right₀ (pow_pos hδ0 k')]
    cases d with
    | zero => rw [pow_zero, one_mul, hw, hLle]
    | succ d =>
      cases d with
      | zero => rw [zero_add, pow_one]; exact hC1 hz1 hz2 hz1' hz2'
      | succ e =>
        refine iff_of_false (hC2 hz2 hz1' e) ?_
        have hd : δ ^ (e + 1 + 1) ≤ δ ^ 2 :=
          pow_le_pow_of_le_one hδ0.le hδ1.le (by omega)
        have hd0 : 0 < δ ^ (e + 1 + 1) := pow_pos hδ0 _
        have h2 : δ ^ 2 < δ := by nlinarith
        nlinarith

/-- A representation `δᵗ u(x)` (with `D ↦ 0`, `u ≥ 0`) whose values fill `(0, ∞)` up to powers
of `δ` (`δʲ c = δᵏ u z`) is continuous when `X` is preconnected and sequential: its image is an
interval (connectedness and C4), so `{u > c}` and `{u < c}` are open strict contour sets of the
period-`0` preference (O&R §7.2, p. 119). -/
theorem IsBargainingPref.continuous_of_isDiscountedRepD [PreconnectedSpace X]
    [SequentialSpace X] (hb : IsBargainingPref r) {δ : ℝ} (hδ0 : 0 < δ) {u : X → ℝ}
    (hu : IsDiscountedRepD δ u r) (hu0 : ∀ x, 0 ≤ u x)
    (hfill : ∀ c, 0 < c → ∃ (z : X) (j k : ℕ), δ ^ j * c = δ ^ k * u z) : Continuous u := by
  have hval : ∀ c a b, u a ≤ c → c ≤ u b → ∃ y, u y = c := by
    intro c a b hac hcb
    rcases ((hu0 a).trans hac).eq_or_lt with h0 | hpos
    · exact ⟨a, le_antisymm hac (h0 ▸ hu0 a)⟩
    · obtain ⟨z, j, k, hz⟩ := hfill c hpos
      have hpj : 0 < δ ^ j := pow_pos hδ0 j
      have h1 : r (some (b, j)) (some (z, k)) := by
        rw [hu, discVal_some, discVal_some, ← hz]
        exact mul_le_mul_of_nonneg_left hcb hpj.le
      have h2 : r (some (z, k)) (some (a, j)) := by
        rw [hu, discVal_some, discVal_some, ← hz]
        exact mul_le_mul_of_nonneg_left hac hpj.le
      obtain ⟨y, hy⟩ := hb.exists_indifferent_of_between h1 h2
      have e1 := (hu _ _).1 hy.1
      have e2 := (hu _ _).1 hy.2
      rw [discVal_some, discVal_some] at e1 e2
      exact ⟨y, mul_left_cancel₀ hpj.ne' (by linarith)⟩
  rw [OrderTopology.continuous_iff]
  intro c
  constructor
  · by_cases h1 : ∃ a, u a ≤ c
    · by_cases h2 : ∃ b, c ≤ u b
      · obtain ⟨a, ha⟩ := h1
        obtain ⟨b, hb'⟩ := h2
        obtain ⟨y, rfl⟩ := hval c a b ha hb'
        have he : u ⁻¹' Set.Ioi (u y) = {x | r (some (y, 0)) (some (x, 0))}ᶜ := by
          ext x
          change u y < u x ↔ ¬r (some (y, 0)) (some (x, 0))
          rw [hu, discVal_some, discVal_some, pow_zero, one_mul, one_mul, not_le]
        rw [he]
        exact (hb.isClosed_pref_right y 0 0).isOpen_compl
      · have he : u ⁻¹' Set.Ioi c = ∅ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_lt]
          exact le_of_not_ge (fun h => h2 ⟨x, h⟩)
        rw [he]
        exact isOpen_empty
    · have he : u ⁻¹' Set.Ioi c = Set.univ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
        exact lt_of_not_ge (fun h => h1 ⟨x, h⟩)
      rw [he]
      exact isOpen_univ
  · by_cases h1 : ∃ a, c ≤ u a
    · by_cases h2 : ∃ b, u b ≤ c
      · obtain ⟨a, ha⟩ := h1
        obtain ⟨b, hb'⟩ := h2
        obtain ⟨y, rfl⟩ := hval c b a hb' ha
        have he : u ⁻¹' Set.Iio (u y) = {x | r (some (x, 0)) (some (y, 0))}ᶜ := by
          ext x
          change u x < u y ↔ ¬r (some (x, 0)) (some (y, 0))
          rw [hu, discVal_some, discVal_some, pow_zero, one_mul, one_mul, not_le]
        rw [he]
        exact (hb.isClosed_pref_left y 0 0).isOpen_compl
      · have he : u ⁻¹' Set.Iio c = ∅ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
          exact le_of_not_ge (fun h => h2 ⟨x, h⟩)
        rw [he]
        exact isOpen_empty
    · have he : u ⁻¹' Set.Iio c = Set.univ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_univ, iff_true]
        exact lt_of_not_ge (fun h => h1 ⟨x, h⟩)
      rw [he]
      exact isOpen_univ


/-- **Fundamental-domain construction** (O&R §7.2, p. 119). Let `w` (continuous) represent the
period-`0` preference, `(q, 0) ∼ (p, 1)`, `(q, k) ≻ D` for all `k`, and suppose every agreement
`(y, 0) ≻ D` is indifferent, after delays, to an agreement `(z, k)` of the fundamental domain
`w q ≤ w z ≤ w p`: `(y, j) ∼ (z, k)`. Then `u(y) = δᵏ ℓ(w z) / δʲ` (`0` if `(y, 0) ∼ D`) is
continuous, nonnegative, and `δᵗ u(x)` (`D ↦ 0`) represents `≿`. -/
theorem IsBargainingPref.exists_isDiscountedRepD_of_fundamental [PreconnectedSpace X]
    [SequentialSpace X] (hb : IsBargainingPref r) (hfs : IsFullyStationary r) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {w : X → ℝ} (hwc : Continuous w)
    (hw : ∀ x y, r (some (x, 0)) (some (y, 0)) ↔ w y ≤ w x) {p q : X}
    (hpq : Indifferent r (some (q, 0)) (some (p, 1))) (hq : ∀ k, Strict r (some (q, k)) none)
    (hdec : ∀ y, Strict r (some (y, 0)) none → ∃ (z : X) (j k : ℕ), w q ≤ w z ∧ w z ≤ w p ∧
      Indifferent r (some (y, j)) (some (z, k))) :
    ∃ u : X → ℝ, Continuous u ∧ (∀ x, 0 ≤ u x) ∧ IsDiscountedRepD δ u r := by
  have tr := hb.isPreference.trans
  have hq0 := hq 0
  have hlt := hb.lt_of_fundamental hw hpq hq0
  have hkey := @IsBargainingPref.pref_iff_frLevel X r _ hb hfs δ hδ0 hδ1 w hw p q hpq hq0
  have hLlo : ∀ {a : X}, w q ≤ w a → δ ≤ frLevel δ (w q) (w p) (w a) := fun ha =>
    (frLevel_lo δ (w q) (w p)).symm.le.trans ((frLevel_le_frLevel_iff hδ1 hlt _ _).2 ha)
  -- decomposed agreements are strictly better than `D` at every date
  have hstrict : ∀ (y z : X) (j k : ℕ), w q ≤ w z → Indifferent r (some (y, j)) (some (z, k)) →
      ∀ t, Strict r (some (y, t)) none := by
    intro y z j k hz hi t
    have h1 : r (some (y, t)) (some (y, j + t)) := by
      have := hb.pref_add y t j
      rwa [add_comm t j] at this
    have h3 : r (some (z, k + t)) (some (q, k + t)) := (hb.stationary_same z q _).2 ((hw _ _).2 hz)
    exact hb.isPreference.strict_of_pref_of_strict
      (tr _ _ _ h1 (tr _ _ _ (hfs.indifferent_shift hi t).1 h3)) (hq (k + t))
  -- the construction
  have hex : ∀ y, ∃ c : ℝ, (∃ (z : X) (j k : ℕ), w q ≤ w z ∧ w z ≤ w p ∧
      Indifferent r (some (y, j)) (some (z, k)) ∧
        c * δ ^ j = δ ^ k * frLevel δ (w q) (w p) (w z)) ∨
      (¬Strict r (some (y, 0)) none ∧ c = 0) := by
    intro y
    by_cases hy : Strict r (some (y, 0)) none
    · obtain ⟨z, j, k, h1, h2, h3⟩ := hdec y hy
      exact ⟨δ ^ k * frLevel δ (w q) (w p) (w z) / δ ^ j,
        Or.inl ⟨z, j, k, h1, h2, h3, div_mul_cancel₀ _ (pow_ne_zero _ hδ0.ne')⟩⟩
    · exact ⟨0, Or.inr ⟨hy, rfl⟩⟩
  choose u hu using hex
  -- the value does not depend on the decomposition
  have hval : ∀ (y z : X) (j k : ℕ), w q ≤ w z → w z ≤ w p →
      Indifferent r (some (y, j)) (some (z, k)) →
        u y * δ ^ j = δ ^ k * frLevel δ (w q) (w p) (w z) := by
    intro y z j k hz1 hz2 hi
    rcases hu y with ⟨z', j', k', hz1', hz2', hi', he⟩ | ⟨hns, -⟩
    · have hA : Indifferent r (some (z, k + j')) (some (z', k' + j)) := by
        have a1 := hfs.indifferent_shift (IsPreference.indifferent_symm hi) j'
        have a2 := hfs.indifferent_shift hi' j
        rw [add_comm j' j] at a2
        exact hb.isPreference.indifferent_trans a1 a2
      have e1 := (hkey hz1 hz2 hz1' hz2' _ _).1 hA.1
      have e2 := (hkey hz1' hz2' hz1 hz2 _ _).1 hA.2
      have heq := le_antisymm e1 e2
      apply mul_right_cancel₀ (pow_ne_zero j' hδ0.ne')
      calc u y * δ ^ j * δ ^ j' = (u y * δ ^ j') * δ ^ j := by ring
        _ = δ ^ k' * frLevel δ (w q) (w p) (w z') * δ ^ j := by rw [he]
        _ = δ ^ (k' + j) * frLevel δ (w q) (w p) (w z') := by ring
        _ = δ ^ (k + j') * frLevel δ (w q) (w p) (w z) := heq
        _ = δ ^ k * frLevel δ (w q) (w p) (w z) * δ ^ j' := by ring
    · exact absurd (hstrict y z j k hz1 hi 0) hns
  have hpos : ∀ y, Strict r (some (y, 0)) none → 0 < u y := by
    intro y hy
    rcases hu y with ⟨z, j, k, hz1, -, -, he⟩ | ⟨hns, -⟩
    · have hL := hLlo hz1
      have hj := pow_pos hδ0 j
      have hk := pow_pos hδ0 k
      by_contra hn
      have : u y * δ ^ j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) hj.le
      nlinarith
    · exact absurd hy hns
  have hzero : ∀ y, ¬Strict r (some (y, 0)) none → u y = 0 := by
    intro y hy
    rcases hu y with ⟨z, j, k, hz1, -, hi, -⟩ | ⟨-, h0⟩
    · exact absurd (hstrict y z j k hz1 hi 0) hy
    · exact h0
  have hu0 : ∀ y, 0 ≤ u y := fun y => by
    by_cases hy : Strict r (some (y, 0)) none
    · exact (hpos y hy).le
    · exact (hzero y hy).ge
  have hsD : ∀ y t, Strict r (some (y, 0)) none → Strict r (some (y, t)) none := by
    intro y t hy
    rcases hu y with ⟨z, j, k, hz1, -, hi, -⟩ | ⟨hns, -⟩
    · exact hstrict y z j k hz1 hi t
    · exact absurd hy hns
  have hnsD : ∀ y t, ¬Strict r (some (y, 0)) none → r none (some (y, t)) := by
    intro y t hy
    have h0 : r none (some (y, 0)) := by
      by_contra hn
      exact hy ⟨hb.agree_pref_disagree y 0, hn⟩
    exact tr _ _ _ h0 (by simpa using hb.pref_add y 0 t)
  -- the representation
  have hrep : IsDiscountedRepD δ u r := by
    intro a b
    rcases a with _ | ⟨x, t⟩ <;> rcases b with _ | ⟨y, s⟩
    · exact iff_of_true (hb.isPreference.refl _) le_rfl
    · rw [discVal_none, discVal_some]
      by_cases hy : Strict r (some (y, 0)) none
      · exact iff_of_false (hsD y s hy).2 (not_le.2 (mul_pos (pow_pos hδ0 s) (hpos y hy)))
      · exact iff_of_true (hnsD y s hy) (by rw [hzero y hy, mul_zero])
    · rw [discVal_none, discVal_some]
      exact iff_of_true (hb.agree_pref_disagree x t)
        (mul_nonneg (pow_nonneg hδ0.le t) (hu0 x))
    · rw [discVal_some, discVal_some]
      by_cases hx : Strict r (some (x, 0)) none <;> by_cases hy : Strict r (some (y, 0)) none
      · rcases hu x with ⟨zx, jx, kx, hx1, hx2, hix, hex⟩ | ⟨hns, -⟩
        swap
        · exact absurd hx hns
        rcases hu y with ⟨zy, jy, ky, hy1, hy2, hiy, hey⟩ | ⟨hns, -⟩
        swap
        · exact absurd hy hns
        have ix := hfs.indifferent_shift hix (t + jy)
        have iy := hfs.indifferent_shift hiy (s + jx)
        rw [hfs.shift x y t s (jx + jy), show t + (jx + jy) = jx + (t + jy) by ring,
          show s + (jx + jy) = jy + (s + jx) by ring, hb.pref_congr ix iy,
          hkey hx1 hx2 hy1 hy2]
        have e1 : δ ^ (kx + (t + jy)) * frLevel δ (w q) (w p) (w zx) =
            δ ^ t * u x * (δ ^ jx * δ ^ jy) := by
          linear_combination (-(δ ^ t * δ ^ jy)) * hex
        have e2 : δ ^ (ky + (s + jx)) * frLevel δ (w q) (w p) (w zy) =
            δ ^ s * u y * (δ ^ jx * δ ^ jy) := by
          linear_combination (-(δ ^ s * δ ^ jx)) * hey
        rw [e1, e2, mul_le_mul_iff_left₀ (mul_pos (pow_pos hδ0 jx) (pow_pos hδ0 jy))]
      · exact iff_of_true (tr _ _ _ (hb.agree_pref_disagree x t) (hnsD y s hy))
          (by rw [hzero y hy, mul_zero]; exact mul_nonneg (pow_nonneg hδ0.le t) (hu0 x))
      · refine iff_of_false (fun h => (hsD y s hy).2 (tr _ _ _ (hnsD x t hx) h)) ?_
        rw [hzero x hx, mul_zero, not_le]
        exact mul_pos (pow_pos hδ0 s) (hpos y hy)
      · exact iff_of_true (tr _ _ _ (hb.agree_pref_disagree x t) (hnsD y s hy))
          (by rw [hzero y hy, mul_zero]; exact mul_nonneg (pow_nonneg hδ0.le t) (hu0 x))
  -- values fill `(0, ∞)` up to powers of `δ`
  have hfill : ∀ c, 0 < c → ∃ (z : X) (j k : ℕ), δ ^ j * c = δ ^ k * u z := by
    intro c hc
    obtain ⟨j, k, s, hs1, hs2, hjs⟩ := exists_pow_mul_eq_pow_mul hδ0 hδ1 hc
    have hd : 0 < w p - w q := sub_pos.2 hlt
    have h1d : 0 < 1 - δ := sub_pos.2 hδ1
    have hfr0 : 0 ≤ (s - δ) / (1 - δ) := div_nonneg (by linarith) h1d.le
    have hfr1 : (s - δ) / (1 - δ) ≤ 1 := by
      rw [div_le_one h1d]
      linarith
    obtain ⟨z, hz⟩ := intermediate_value_univ q p hwc
      (show w q + (s - δ) / (1 - δ) * (w p - w q) ∈ Set.Icc (w q) (w p) from
        ⟨by nlinarith, by nlinarith⟩)
    have hz1 : w q ≤ w z := by rw [hz]; nlinarith
    have hz2 : w z ≤ w p := by rw [hz]; nlinarith
    have huz := hval z z 0 0 hz1 hz2 (hb.isPreference.indifferent_refl _)
    rw [pow_zero, mul_one, one_mul, hz, frLevel_inv hδ1 hlt] at huz
    exact ⟨z, j, k, by rw [huz]; exact hjs⟩
  exact ⟨u, hb.continuous_of_isDiscountedRepD hδ0 hrep hu0 hfill, hu0, hrep⟩


/-- The period-`0` preference of a relation satisfying C1-C4 on a preconnected, separable and
first countable `X` has a continuous utility `w` (Debreu's theorem, Kreps
`continuous_represents_of_continuous_connected`; O&R §7.2, p. 119). -/
theorem IsBargainingPref.exists_time_zero_utility [PreconnectedSpace X]
    [TopologicalSpace.SeparableSpace X] [FirstCountableTopology X] (hb : IsBargainingPref r) :
    ∃ w : X → ℝ, Continuous w ∧ ∀ x y, r (some (x, 0)) (some (y, 0)) ↔ w y ≤ w x := by
  have hrat : Kreps.PreferenceProperties.Rational
      (fun x y : X => r (some (x, 0)) (some (y, 0))) :=
    ⟨fun _ _ => hb.isPreference.complete _ _, fun _ _ _ => hb.isPreference.trans _ _ _⟩
  have hcl : IsClosed {p : X × X | r (some (p.2, 0)) (some (p.1, 0))} := by
    refine IsSeqClosed.isClosed ?_
    intro pn p hpn hlim
    exact hb.continuous (fun n => (pn n).2) (fun n => (pn n).1) p.2 p.1 0 0
      ((continuous_snd.tendsto p).comp hlim) ((continuous_fst.tendsto p).comp hlim) hpn
  have hcont : Kreps.PreferenceProperties.ContinuousPreference
      (fun x y : X => r (some (x, 0)) (some (y, 0))) := by
    have he : {p : X × X | Kreps.PreferenceProperties.Strict
        (fun x y : X => r (some (x, 0)) (some (y, 0))) p.1 p.2} =
        {p : X × X | r (some (p.2, 0)) (some (p.1, 0))}ᶜ := by
      ext p
      change Kreps.PreferenceProperties.Strict (fun x y : X => r (some (x, 0)) (some (y, 0)))
        p.1 p.2 ↔ ¬r (some (p.2, 0)) (some (p.1, 0))
      exact ⟨fun h => h.2, fun h => ⟨(hb.isPreference.complete _ _).resolve_right h, h⟩⟩
    unfold Kreps.PreferenceProperties.ContinuousPreference
    rw [he]
    exact hcl.isOpen_compl
  obtain ⟨w, hw, hwc, -⟩ :=
    Kreps.PreferenceProperties.continuous_represents_of_continuous_connected hrat hcont
  exact ⟨w, hwc, hw⟩

/-- **Zero case** of the representation theorem (O&R §7.2, p. 119): if `D ∼ (x₀, 0)`, `w`
(continuous) represents the period-`0` preference and `x_M` maximises `w`, then a continuous
`u ≥ 0` with `IsDiscountedRepD δ u ≿` exists (`p = x_M`, `q` its delayed equivalent; agreements
are moved back into the fundamental domain). -/
theorem IsBargainingPref.exists_isDiscountedRepD_of_zero [CompactSpace X] [PreconnectedSpace X]
    [FirstCountableTopology X] (hb : IsBargainingPref r) (hfs : IsFullyStationary r) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {w : X → ℝ} (hwc : Continuous w)
    (hw : ∀ x y, r (some (x, 0)) (some (y, 0)) ↔ w y ≤ w x) {xM : X} (hxM : ∀ x, w x ≤ w xM)
    {x₀ : X} (hx₀ : Indifferent r none (some (x₀, 0))) :
    ∃ u : X → ℝ, Continuous u ∧ (∀ x, 0 ≤ u x) ∧ IsDiscountedRepD δ u r := by
  classical
  have tr := hb.isPreference.trans
  by_cases hM : Strict r (some (xM, 0)) none
  · obtain ⟨q, hq⟩ := hb.exists_delayed_equiv hx₀ xM
    have hMx : Strict r (some (xM, 0)) (some (x₀, 0)) :=
      hb.isPreference.strict_of_strict_of_pref hM hx₀.1
    have hqk : ∀ k, Strict r (some (q, k)) none := by
      intro k
      have h1 := hfs.indifferent_shift hq k
      rw [zero_add] at h1
      have h2 : Strict r (some (xM, 1 + k)) (some (x₀, 1 + k)) :=
        ⟨(hb.stationary_same _ _ _).2 hMx.1, fun h => hMx.2 ((hb.stationary_same _ _ _).1 h)⟩
      exact hb.isPreference.strict_of_pref_of_strict h1.1
        (hb.isPreference.strict_of_strict_of_pref h2
          (hb.indifferent_disagreement_of_zero hx₀ _).2)
    refine hb.exists_isDiscountedRepD_of_fundamental hfs hδ0 hδ1 hwc hw hq hqk ?_
    intro y hy
    have hex : ∃ n, Strict r (some (y, 0)) (some (xM, n)) := by
      by_contra hcon
      have h : ∀ n, r (some (xM, n)) (some (y, 0)) := fun n => by
        by_contra h'
        exact hcon ⟨n, (hb.isPreference.complete _ _).resolve_right h', h'⟩
      exact hb.not_strict_of_forall_pref hfs h
        (fun n => tr _ _ _ (hb.agree_pref_disagree xM n) hx₀.1) hy
    have hn := Nat.find_spec hex
    have hn0 : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0] at hn
      exact hn.2 ((hw _ _).2 (hxM y))
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    rw [hj] at hn
    have hjle : r (some (xM, j)) (some (y, 0)) := by
      by_contra h'
      exact Nat.find_min hex (by omega : j < Nat.find hex)
        ⟨(hb.isPreference.complete _ _).resolve_right h', h'⟩
    have hq' := hfs.indifferent_shift hq j
    rw [zero_add, add_comm 1 j] at hq'
    obtain ⟨z, hz⟩ := hb.exists_indifferent_of_between hjle (tr _ _ _ hn.1 hq'.2)
    refine ⟨z, 0, j, ?_, hxM z, IsPreference.indifferent_symm hz⟩
    exact (hw _ _).1 ((hb.stationary_same z q j).1 (tr _ _ _ hz.1 (tr _ _ _ hn.1 hq'.2)))
  · have hall : ∀ a, r none a := by
      intro a
      rcases a with _ | ⟨x, t⟩
      · exact hb.isPreference.refl _
      · have h0 : r none (some (xM, 0)) := by
          by_contra hn
          exact hM ⟨hb.agree_pref_disagree xM 0, hn⟩
        exact tr _ _ _ h0 (tr _ _ _ ((hw _ _).2 (hxM x)) (by simpa using hb.pref_add x 0 t))
    refine ⟨fun _ => 0, continuous_const, fun _ => le_rfl, ?_⟩
    intro a b
    refine iff_of_true (tr _ _ _ ?_ (hall b)) ?_
    · rcases a with _ | ⟨x, t⟩
      · exact hb.isPreference.refl _
      · exact hb.agree_pref_disagree x t
    · rcases a with _ | ⟨x, t⟩ <;> rcases b with _ | ⟨y, s⟩ <;> simp

/-- **Strict case** of the representation theorem (O&R §7.2, p. 119): if `(x_m, 0) ≻ D` for the
minimiser `x_m` of `w` (so `D` is strictly worst), a continuous `u ≥ 0` with
`IsDiscountedRepD δ u ≿` exists: with `q = x_m` and `(p, 1) ∼ (q, 0)` agreements are delayed
into the fundamental domain; if no agreement `(y, 1)` is as good as `(x_m, 0)`, `u = w + c` for a
large constant `c`. -/
theorem IsBargainingPref.exists_isDiscountedRepD_of_strict [CompactSpace X]
    [PreconnectedSpace X] [FirstCountableTopology X] (hb : IsBargainingPref r)
    (hfs : IsFullyStationary r) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {w : X → ℝ}
    (hwc : Continuous w) (hw : ∀ x y, r (some (x, 0)) (some (y, 0)) ↔ w y ≤ w x) {xm xM : X}
    (hxm : ∀ x, w xm ≤ w x) (hxM : ∀ x, w x ≤ w xM) (hNZ : Strict r (some (xm, 0)) none) :
    ∃ u : X → ℝ, Continuous u ∧ (∀ x, 0 ≤ u x) ∧ IsDiscountedRepD δ u r := by
  classical
  have tr := hb.isPreference.trans
  have hall : ∀ x t, Strict r (some (x, t)) none := by
    intro x t
    have hx0 : Strict r (some (x, 0)) none :=
      hb.isPreference.strict_of_pref_of_strict ((hw _ _).2 (hxm x)) hNZ
    exact hb.isPreference.strict_of_strict_of_pref (hb.time_valuable_strict x t hx0)
      (hb.agree_pref_disagree x (t + 1))
  by_cases hA : ∃ y, r (some (y, 1)) (some (xm, 0))
  · obtain ⟨y₁, hy₁⟩ := hA
    obtain ⟨p, hp⟩ := hb.exists_indifferent_of_between hy₁ (hb.time_valuable xm 0)
    refine hb.exists_isDiscountedRepD_of_fundamental hfs hδ0 hδ1 hwc hw
      (IsPreference.indifferent_symm hp) (hall xm) ?_
    intro y _
    by_cases hyp : w y ≤ w p
    · exact ⟨y, 0, 0, hxm y, hyp, hb.isPreference.indifferent_refl _⟩
    · have hyp' : r (some (y, 0)) (some (p, 0)) := (hw _ _).2 (not_le.1 hyp).le
      have hpx : r (some (p, 0)) (some (xm, 0)) := (hw _ _).2 (hxm p)
      have hex : ∃ n, Strict r (some (p, 0)) (some (y, n)) := by
        by_contra hcon
        have h : ∀ n, r (some (y, n)) (some (p, 0)) := fun n => by
          by_contra h'
          exact hcon ⟨n, (hb.isPreference.complete _ _).resolve_right h', h'⟩
        exact hb.not_strict_of_forall_pref hfs h (fun n => tr _ _ _ (h n) hpx) (hall p 0)
      have hn := Nat.find_spec hex
      have hn0 : Nat.find hex ≠ 0 := by
        intro h0
        rw [h0] at hn
        exact hn.2 hyp'
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      rw [hj] at hn
      have hjle : r (some (y, j)) (some (p, 0)) := by
        by_contra h'
        exact Nat.find_min hex (by omega : j < Nat.find hex)
          ⟨(hb.isPreference.complete _ _).resolve_right h', h'⟩
      have h1 : r (some (y, j + 1)) (some (xm, 0)) := by
        have := (hfs.shift y p j 0 1).1 hjle
        rw [zero_add] at this
        exact tr _ _ _ this hp.1
      obtain ⟨z, hz⟩ := hb.exists_indifferent_of_between hn.1 h1
      exact ⟨z, j + 1, 0, hxm z, (hw _ _).1 (tr _ _ _ hn.1 hz.2),
        IsPreference.indifferent_symm hz⟩
  · have hA' : ∀ x y, Strict r (some (x, 0)) (some (y, 1)) := by
      intro x y
      have h : ¬r (some (y, 1)) (some (xm, 0)) := fun h => hA ⟨y, h⟩
      exact hb.isPreference.strict_of_pref_of_strict ((hw _ _).2 (hxm x))
        ⟨(hb.isPreference.complete _ _).resolve_left h, h⟩
    obtain ⟨c, hc1, hc2⟩ : ∃ c : ℝ, 0 < w xm + c ∧ δ * (w xM + c) < w xm + c := by
      have h1d : 0 < 1 - δ := sub_pos.2 hδ1
      have hA0 : 0 < |w xM| + |w xm| + 1 := by positivity
      refine ⟨(|w xM| + |w xm| + 1) / (1 - δ), ?_⟩
      have hc := div_mul_cancel₀ (|w xM| + |w xm| + 1) h1d.ne'
      have hcpos : 0 < (|w xM| + |w xm| + 1) / (1 - δ) := div_pos hA0 h1d
      generalize (|w xM| + |w xm| + 1) / (1 - δ) = C at hc hcpos ⊢
      have e1 := mul_pos hcpos hδ0
      have e2 := mul_nonneg hδ0.le (sub_nonneg.2 (le_abs_self (w xM)))
      have e3 := mul_nonneg h1d.le (abs_nonneg (w xM))
      have e4 := neg_abs_le (w xm)
      constructor <;> nlinarith
    have hpos : ∀ x, 0 < w x + c := fun x => by linarith [hxm x]
    have hkey : ∀ a b, δ * (w a + c) < w b + c := fun a b => by
      have := mul_le_mul_of_nonneg_left (add_le_add_right (hxM a) c) hδ0.le
      linarith [hxm b]
    refine ⟨fun x => w x + c, hwc.add continuous_const, fun x => (hpos x).le, ?_⟩
    intro a b
    rcases a with _ | ⟨x, t⟩ <;> rcases b with _ | ⟨y, s⟩
    · exact iff_of_true (hb.isPreference.refl _) le_rfl
    · simp only [discVal_none, discVal_some]
      exact iff_of_false (hall y s).2 (not_le.2 (mul_pos (pow_pos hδ0 s) (hpos y)))
    · simp only [discVal_none, discVal_some]
      exact iff_of_true (hb.agree_pref_disagree x t) (mul_pos (pow_pos hδ0 t) (hpos x)).le
    · simp only [discVal_some]
      rcases le_total t s with hts | hts
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
        have hs := hfs.shift x y 0 d t
        rw [zero_add, add_comm d t] at hs
        rw [← hs, pow_add, mul_assoc, mul_le_mul_iff_right₀ (pow_pos hδ0 t)]
        cases d with
        | zero => rw [pow_zero, one_mul, hw, add_le_add_iff_right]
        | succ d =>
          have h1 : r (some (y, 1)) (some (y, d + 1)) := by
            have := hb.pref_add y 1 d
            rwa [add_comm 1 d] at this
          refine iff_of_true (tr _ _ _ (hA' x y).1 h1) ?_
          have hd : δ ^ (d + 1) ≤ δ := pow_le_of_le_one hδ0.le hδ1.le (Nat.succ_ne_zero d)
          have := mul_le_mul_of_nonneg_right hd (hpos y).le
          linarith [hkey y x]
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
        have hs := hfs.shift x y d 0 s
        rw [zero_add, add_comm d s] at hs
        rw [← hs, pow_add, mul_assoc, mul_le_mul_iff_right₀ (pow_pos hδ0 s)]
        cases d with
        | zero => rw [pow_zero, one_mul, hw, add_le_add_iff_right]
        | succ d =>
          have h1 : r (some (x, 1)) (some (x, d + 1)) := by
            have := hb.pref_add x 1 d
            rwa [add_comm 1 d] at this
          refine iff_of_false (fun h => (hA' y x).2 (tr _ _ _ h1 h)) ?_
          have hd : δ ^ (d + 1) ≤ δ := pow_le_of_le_one hδ0.le hδ1.le (Nat.succ_ne_zero d)
          have := mul_le_mul_of_nonneg_right hd (hpos x).le
          rw [not_le]
          linarith [hkey x y]

/-- **Fishburn-Rubinstein representation theorem** (O&R §7.2, claim 7.2.f, p. 119, with full
stationarity): if `X` is compact, connected, separable and first countable (e.g. a compact
connected subset of a Euclidean space) and `≿` satisfies C1-C4 and full stationarity, then for
every `δ ∈ (0, 1)` there is a continuous `u : X → ℝ`, `u ≥ 0`, such that `δᵗ u(x)` (with
`D ↦ 0`) represents `≿` on `(X × T) ∪ {D}`. -/
theorem exists_isDiscountedRepD_of_isFullyStationary [CompactSpace X] [ConnectedSpace X]
    [TopologicalSpace.SeparableSpace X] [FirstCountableTopology X] (hb : IsBargainingPref r)
    (hfs : IsFullyStationary r) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ u : X → ℝ, Continuous u ∧ (∀ x, 0 ≤ u x) ∧ IsDiscountedRepD δ u r := by
  obtain ⟨w, hwc, hw⟩ := hb.exists_time_zero_utility
  obtain ⟨xm, -, hxm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hwc.continuousOn
  obtain ⟨xM, -, hxM⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hwc.continuousOn
  have hxm' : ∀ x, w xm ≤ w x := fun x => isMinOn_iff.1 hxm x (Set.mem_univ x)
  have hxM' : ∀ x, w x ≤ w xM := fun x => isMaxOn_iff.1 hxM x (Set.mem_univ x)
  by_cases hNZ : Strict r (some (xm, 0)) none
  · exact hb.exists_isDiscountedRepD_of_strict hfs hδ0 hδ1 hwc hw hxm' hxM' hNZ
  · have h0 : r none (some (xm, 0)) := by
      by_contra hn
      exact hNZ ⟨hb.agree_pref_disagree xm 0, hn⟩
    exact hb.exists_isDiscountedRepD_of_zero hfs hδ0 hδ1 hwc hw hxM'
      ⟨h0, hb.agree_pref_disagree xm 0⟩

end OR.BargainingGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Corollaries of Fishburn and Rubinstein's representation theorem (O&R §7.2-7.3, pp. 119-125)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 7, §7.2 (claim 7.2.f, p. 119,
Example 120.1, p. 120) and §7.3.1 (pp. 122-125). The representation theorem itself (corrected:
under full stationarity, or when `D ∼ᵢ (x₀, 0)` for some agreement) is in
`ORBargainingGames.FishburnRubinstein` and `ORBargainingGames.FishburnRubinsteinRep`; this module
draws the consequences that earlier modules took as hypotheses.

* `claim_7_2_f_of_isFullyStationary` and `claim_7_2_f_corrected`: for every `δ ∈ (0, 1)` a
  continuous `u ≥ 0` with `δᵗ u(x)` (and `D ↦ 0`) representing `≿ᵢ`, on a compact connected
  separable first countable `X`; `claim_7_2_f_corrected_euclidean` for the book's `X`, a compact
  connected subset of a Euclidean space `ι → ℝ`.
* A common `δ` for both players (`exists_commonRep_of_indifferent_disagreement`,
  `exists_commonRep_of_assumptionA2`), the standing hypotheses of Proposition 122.1 without a
  representation hypothesis (`exists_rubinsteinHyp_of_assumptions`), and Proposition 122.1 and
  claim 7.3.s stated without it (`proposition_122_1_of_topology`, `claim_7_3_s_of_topology`).
* Example 120.1: every split-the-pie preference is `δᵗ w(xᵢ)` for every `δ ∈ (0, 1)`
  (`example_120_1_exists`, `example_120_1_eq`), and every split-the-pie game is a
  `splitThePieGame` for every pair of discount factors (`example_120_1_game`); split-the-pie
  results without a representation hypothesis (`splitThePie_exists_rubinsteinHyp`,
  `splitThePie_spe_iff_of_isSplitThePiePref`).
-/

namespace OR.BargainingGames

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation

variable {X : Type*} [TopologicalSpace X]

/-! ### Claim 7.2.f, corrected (p. 119) -/

/-- **Claim 7.2.f**, full-stationarity correction (O&R, §7.2, p. 119; the theorem of Fishburn
and Rubinstein). If `X` is compact, connected, separable and first countable and `≿ᵢ` satisfies
C1-C4 and Fishburn and Rubinstein's stationarity (`IsFullyStationary`), then for every `δ ∈ (0, 1)`
there is a continuous `u ≥ 0` with `δᵗ u(x)` representing `≿ᵢ` (with `D` valued `0`). -/
theorem claim_7_2_f_of_isFullyStationary [CompactSpace X] [ConnectedSpace X]
    [TopologicalSpace.SeparableSpace X] [FirstCountableTopology X]
    {r : Option (X × ℕ) → Option (X × ℕ) → Prop} (hb : IsBargainingPref r)
    (hfs : IsFullyStationary r) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ u : X → ℝ, Continuous u ∧ (∀ x, 0 ≤ u x) ∧
      IsDiscountedRepD δ u r ∧ IsDiscountedRep δ u r := by
  intro δ hδ0 hδ1
  obtain ⟨u, hu, hu0, hr⟩ := exists_isDiscountedRepD_of_isFullyStationary hb hfs hδ0 hδ1
  exact ⟨u, hu, hu0, hr, hr.isDiscountedRep⟩

/-- **Claim 7.2.f**, corrected (O&R, §7.2, p. 119; Fishburn and Rubinstein's theorem). If `X` is
compact, connected, separable and first countable, `≿ᵢ` satisfies C1-C4, and `D ∼ᵢ (x₀, 0)` for
some agreement `x₀` (Fishburn and Rubinstein's condition; it holds under A2 and in split-the-pie),
then for every `δ ∈ (0, 1)` there is a continuous `u ≥ 0` with `δᵗ u(x)` representing `≿ᵢ` (with
`D` valued `0`). Without such a condition the printed claim is false
(`claim_7_2_f_printed_false`). -/
theorem claim_7_2_f_corrected [CompactSpace X] [ConnectedSpace X]
    [TopologicalSpace.SeparableSpace X] [FirstCountableTopology X]
    {r : Option (X × ℕ) → Option (X × ℕ) → Prop} (hb : IsBargainingPref r) {x₀ : X}
    (hx₀ : Indifferent r none (some (x₀, 0))) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ u : X → ℝ, Continuous u ∧ (∀ x, 0 ≤ u x) ∧
      IsDiscountedRepD δ u r ∧ IsDiscountedRep δ u r :=
  claim_7_2_f_of_isFullyStationary hb (isFullyStationary_of_indifferent_disagreement hb hx₀)

/-- **Claim 7.2.f**, corrected, for the book's set of agreements (O&R, §7.2, p. 119): `X` a
compact connected subset of a Euclidean space `ι → ℝ` (`ι` finite), with the subspace topology,
and `D ∼ᵢ (x₀, 0)` for some agreement `x₀`. -/
theorem claim_7_2_f_corrected_euclidean {ι : Type*} [Finite ι] {S : Set (ι → ℝ)}
    (hS : IsCompact S) (hSc : IsConnected S) {r : Option (S × ℕ) → Option (S × ℕ) → Prop}
    (hb : IsBargainingPref r) {x₀ : S} (hx₀ : Indifferent r none (some (x₀, 0))) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ u : S → ℝ, Continuous u ∧ (∀ x, 0 ≤ u x) ∧
      IsDiscountedRepD δ u r ∧ IsDiscountedRep δ u r := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have : ConnectedSpace S := isConnected_iff_connectedSpace.mp hSc
  exact claim_7_2_f_corrected hb hx₀

/-- **Claim 7.2.f**, full-stationarity correction, for the book's set of agreements (O&R, §7.2,
p. 119): `X` a compact connected subset of a Euclidean space `ι → ℝ` (`ι` finite). -/
theorem claim_7_2_f_of_isFullyStationary_euclidean {ι : Type*} [Finite ι] {S : Set (ι → ℝ)}
    (hS : IsCompact S) (hSc : IsConnected S) {r : Option (S × ℕ) → Option (S × ℕ) → Prop}
    (hb : IsBargainingPref r) (hfs : IsFullyStationary r) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ u : S → ℝ, Continuous u ∧ (∀ x, 0 ≤ u x) ∧
      IsDiscountedRepD δ u r ∧ IsDiscountedRep δ u r := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have : ConnectedSpace S := isConnected_iff_connectedSpace.mp hSc
  exact claim_7_2_f_of_isFullyStationary hb hfs

/-! ### A common discount factor for both players (pp. 119, 122-123) -/

/-- A common discount factor (O&R, §7.2, p. 119, and the choice on p. 123): if each player has
an agreement `x₀ⁱ` with `D ∼ᵢ (x₀ⁱ, 0)`, then for every `δ ∈ (0, 1)` both preferences are
represented by `δᵗ uᵢ(x)` (with `D` valued `0`), `uᵢ` continuous and nonnegative. -/
theorem exists_commonRep_of_indifferent_disagreement [CompactSpace X] [ConnectedSpace X]
    [TopologicalSpace.SeparableSpace X] [FirstCountableTopology X] (G : AlternatingOffersGame X)
    (hz : ∀ i, ∃ x₀ : X, Indifferent (G.pref i) none (some (x₀, 0))) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ u : Fin 2 → X → ℝ, (∀ i, Continuous (u i)) ∧ (∀ i x, 0 ≤ u i x) ∧
      ∀ i, IsDiscountedRepD δ (u i) (G.pref i) := by
  choose x₀ hx₀ using hz
  choose u hu using fun i => claim_7_2_f_corrected (G.isBargainingPref i) (hx₀ i) δ hδ0 hδ1
  exact ⟨u, fun i => (hu i).1, fun i => (hu i).2.1, fun i => (hu i).2.2.1⟩

/-- Under assumption A2 (O&R, §7.3.1, p. 122) each player `j` has an agreement indifferent to
disagreement: `(bⁱ, 0) ∼ⱼ D` for `i ≠ j`. -/
theorem AssumptionA2.exists_indifferent_disagreement {G : AlternatingOffersGame X}
    (hA2 : AssumptionA2 G) (j : Fin 2) : ∃ x₀ : X, Indifferent (G.pref j) none (some (x₀, 0)) := by
  rcases fin_two_cases j with rfl | rfl
  · obtain ⟨b, -, hb⟩ := hA2 1
    exact ⟨b, (hb 0 (by decide)).2.2, (hb 0 (by decide)).2.1⟩
  · obtain ⟨b, -, hb⟩ := hA2 0
    exact ⟨b, (hb 1 (by decide)).2.2, (hb 1 (by decide)).2.1⟩

/-- A common discount factor under A2 (O&R, pp. 119, 122-123): for every `δ ∈ (0, 1)` both
players' preferences are represented by `δᵗ uᵢ(x)` (with `D` valued `0`), `uᵢ` continuous and
nonnegative, on a compact connected separable first countable `X`. -/
theorem exists_commonRep_of_assumptionA2 [CompactSpace X] [ConnectedSpace X]
    [TopologicalSpace.SeparableSpace X] [FirstCountableTopology X] {G : AlternatingOffersGame X}
    (hA2 : AssumptionA2 G) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ u : Fin 2 → X → ℝ, (∀ i, Continuous (u i)) ∧ (∀ i x, 0 ≤ u i x) ∧
      ∀ i, IsDiscountedRepD δ (u i) (G.pref i) :=
  exists_commonRep_of_indifferent_disagreement G hA2.exists_indifferent_disagreement hδ0 hδ1

/-- The standing hypotheses of the proof of Proposition 122.1 (O&R, pp. 122-123) follow from
A2, A3 and the frontier hypothesis alone on a compact connected separable first countable `X`:
the representation `δᵗ uᵢ` is supplied by Fishburn and Rubinstein's theorem, for every `δ`. -/
theorem exists_rubinsteinHyp_of_assumptions [CompactSpace X] [ConnectedSpace X]
    [TopologicalSpace.SeparableSpace X] [FirstCountableTopology X] {G : AlternatingOffersGame X}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA2 : AssumptionA2 G) (hA3 : AssumptionA3 G)
    (hFA : FrontierAttains G) : ∃ u b, RubinsteinHyp G δ u b := by
  obtain ⟨u, hc, -, hr⟩ := exists_commonRep_of_assumptionA2 hA2 hδ0 hδ1
  obtain ⟨b, H⟩ := rubinsteinHyp_of_assumptions hδ0 hδ1 hr hc hA2 hA3 hFA
  exact ⟨u, b, H⟩

/-- **Proposition 122.1** (O&R, p. 122) without a representation hypothesis: on a compact
connected separable first countable `X` with two distinct agreements, A2-A4 and the frontier
hypothesis give the conclusions of `proposition_122_1` (the representation `δᵗ uᵢ` the book's
proof uses is supplied by Fishburn and Rubinstein's theorem, `exists_commonRep_of_assumptionA2`). -/
theorem proposition_122_1_of_topology [Nontrivial X] [CompactSpace X] [ConnectedSpace X]
    [TopologicalSpace.SeparableSpace X] [FirstCountableTopology X] {G : AlternatingOffersGame X}
    (hA2 : AssumptionA2 G) (hA3 : AssumptionA3 G) (hA4 : AssumptionA4 G)
    (hFA : FrontierAttains G) {xstar ystar : X} (hp : IsRubinsteinPair G xstar ystar) :
    G.toExtensiveGame.IsSubgamePerfect (rubinsteinProfile G xstar ystar) ∧
    ∀ s : Profile (altOffersForm X).Strategy, G.toExtensiveGame.IsSubgamePerfect s →
      ∀ xs : List X,
        (altOffersForm X).act s (rounds xs) (isNonterminal_rounds_of xs xstar) =
          Sum.inl (eqProposal xstar ystar xs.length) ∧
        (altOffersForm X).act s (rounds xs ++ [Sum.inl (eqProposal xstar ystar xs.length)])
          (isNonterminal_rounds_propose _ _) = Sum.inr true ∧
        (∀ y, Strict (G.pref (responderAt xs.length)) (some (y, 0))
            (some (eqProposal xstar ystar xs.length, 0)) →
          (altOffersForm X).act s (rounds xs ++ [Sum.inl y])
            (isNonterminal_rounds_propose xs y) = Sum.inr true) ∧
        (∀ y, Strict (G.pref (responderAt xs.length))
            (some (eqProposal xstar ystar xs.length, 0)) (some (y, 0)) →
          (altOffersForm X).act s (rounds xs ++ [Sum.inl y])
            (isNonterminal_rounds_propose xs y) = Sum.inr false) := by
  obtain ⟨u, hc, -, hr⟩ := exists_commonRep_of_assumptionA2 hA2 (δ := 1 / 2) (by norm_num)
    (by norm_num)
  exact proposition_122_1 (by norm_num) (by norm_num) hr hc hA2 hA3 hA4 hFA hp

/-- **Claim 7.3.s** (O&R, p. 125) without a representation hypothesis: on a compact connected
separable first countable `X` with two distinct agreements, A2-A4, the frontier hypothesis and
every agreement efficient give a unique subgame perfect equilibrium (`claim_7_3_s`). -/
theorem claim_7_3_s_of_topology [Nontrivial X] [CompactSpace X] [ConnectedSpace X]
    [TopologicalSpace.SeparableSpace X] [FirstCountableTopology X] {G : AlternatingOffersGame X}
    (hA2 : AssumptionA2 G) (hA3 : AssumptionA3 G) (hA4 : AssumptionA4 G)
    (hFA : FrontierAttains G) (hall : ∀ x, IsEfficient G x) :
    ∃! s : Profile (altOffersForm X).Strategy, G.toExtensiveGame.IsSubgamePerfect s := by
  obtain ⟨u, hc, -, hr⟩ := exists_commonRep_of_assumptionA2 hA2 (δ := 1 / 2) (by norm_num)
    (by norm_num)
  exact claim_7_3_s (by norm_num) (by norm_num) hr hc hA2 hA3 hA4 hFA hall

/-! ### Example 120.1: split-the-pie (p. 120) -/

/-- The divisions of the pie form a compact space (O&R, Example 120.1, p. 120). -/
theorem compactSpace_pie : CompactSpace Pie := isCompact_iff_compactSpace.mp isCompact_pieSet

/-- The divisions of the pie form a connected space (O&R, Example 120.1, p. 120). -/
theorem connectedSpace_pie : ConnectedSpace Pie :=
  isConnected_iff_connectedSpace.mp isConnected_pieSet

/-- **Example 120.1** (O&R, p. 120), "thus `≿ᵢ` can be represented by `δᵢᵗ wᵢ(xᵢ)`": every
preference relation satisfying C1-C4 and the split-the-pie properties of player `i` is, for every
`δ ∈ (0, 1)`, represented by `δᵗ w(xᵢ)` (with `D` valued `0`) for some `w` increasing on
`[0, 1]`, continuous, with `w(0) = 0`. -/
theorem example_120_1_exists {i : Fin 2} {r : Option (Pie × ℕ) → Option (Pie × ℕ) → Prop}
    (hb : IsBargainingPref r) (hs : IsSplitThePiePref i r) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ w : ℝ → ℝ, StrictMonoOn w (Set.Icc 0 1) ∧ Continuous w ∧
      w 0 = 0 ∧ IsDiscountedRepD δ (fun x : Pie => w (x.1 i)) r := by
  intro δ hδ0 hδ1
  have := compactSpace_pie
  have := connectedSpace_pie
  obtain ⟨u, hu, -, hr, -⟩ := claim_7_2_f_corrected hb hs.disagreement δ hδ0 hδ1
  obtain ⟨w, hw, hwc, hw0, hux⟩ := example_120_1_rep hu hs hr
  have he : u = fun x : Pie => w (x.1 i) := funext hux
  exact ⟨w, hw, hwc, hw0, he ▸ hr⟩

/-- **Example 120.1** (O&R, p. 120): every preference relation satisfying C1-C4 and the
split-the-pie properties of player `i` IS, for every `δ ∈ (0, 1)`, the relation
`splitPiePref δ w i` of some `w` increasing on `[0, 1]`, continuous, with `w(0) = 0`. -/
theorem example_120_1_eq {i : Fin 2} {r : Option (Pie × ℕ) → Option (Pie × ℕ) → Prop}
    (hb : IsBargainingPref r) (hs : IsSplitThePiePref i r) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ w : ℝ → ℝ, StrictMonoOn w (Set.Icc 0 1) ∧ Continuous w ∧ w 0 = 0 ∧
      r = splitPiePref δ w i := by
  obtain ⟨w, hw, hwc, hw0, hr⟩ := example_120_1_exists hb hs δ hδ0 hδ1
  exact ⟨w, hw, hwc, hw0, funext fun a => funext fun b => propext (hr a b)⟩

/-- **Example 120.1** (O&R, p. 120), both players: every bargaining game of alternating offers
on the pie whose preferences have the split-the-pie properties is, for every pair of discount
factors `δ₁, δ₂ ∈ (0, 1)`, the game `splitThePieGame δ w` (`≿ᵢ` represented by `δᵢᵗ wᵢ(xᵢ)`) of
some `wᵢ` increasing and continuous on `[0, 1]` with `wᵢ(0) = 0`. -/
theorem example_120_1_game (G : AlternatingOffersGame Pie)
    (hs : ∀ i, IsSplitThePiePref i (G.pref i)) (δ : Fin 2 → ℝ) (hδ0 : ∀ i, 0 < δ i)
    (hδ1 : ∀ i, δ i < 1) :
    ∃ (w : Fin 2 → ℝ → ℝ) (hw : ∀ i, StrictMonoOn (w i) (Set.Icc 0 1))
      (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) (hw0 : ∀ i, w i 0 = 0),
      G = splitThePieGame δ w hδ0 hδ1 hw hwc hw0 := by
  rcases G with ⟨pref, hpref⟩
  choose w hw hwc hw0 heq using fun i => example_120_1_eq (hpref i) (hs i) (hδ0 i) (hδ1 i)
  refine ⟨w, hw, fun i => (hwc i).continuousOn, hw0, ?_⟩
  unfold splitThePieGame
  congr 1
  exact funext heq

/-- The standing hypotheses of Proposition 122.1 for every split-the-pie game (O&R, pp. 120,
122) and every common `δ ∈ (0, 1)`, with no representation hypothesis
(cf. `splitThePie_rubinsteinHyp`): the representation is supplied by the theorem of Fishburn
and Rubinstein. -/
theorem splitThePie_exists_rubinsteinHyp {G : AlternatingOffersGame Pie}
    (hs : ∀ i, IsSplitThePiePref i (G.pref i)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ u : Fin 2 → Pie → ℝ, RubinsteinHyp G δ u (fun i => pieOf i 1) := by
  have := compactSpace_pie
  have := connectedSpace_pie
  obtain ⟨u, hc, -, hr⟩ :=
    exists_commonRep_of_indifferent_disagreement G (fun i => ⟨_, (hs i).disagreement⟩) hδ0 hδ1
  exact ⟨u, splitThePie_rubinsteinHyp hs hδ0 hδ1 hr hc⟩

/-- Proposition 122.1 for split-the-pie (O&R, pp. 120, 122) with no representation hypothesis
(cf. `splitThePie_spe_iff`): for every split-the-pie game satisfying A4 with the pair
`(x*, y*)`, the stationary profile is the unique subgame perfect equilibrium. -/
theorem splitThePie_spe_iff_of_isSplitThePiePref {G : AlternatingOffersGame Pie}
    (hs : ∀ i, IsSplitThePiePref i (G.pref i)) (hA4 : AssumptionA4 G) {xstar ystar : Pie}
    (hp : IsRubinsteinPair G xstar ystar) (s : Profile (altOffersForm Pie).Strategy) :
    G.toExtensiveGame.IsSubgamePerfect s ↔ s = rubinsteinProfile G xstar ystar := by
  obtain ⟨u, H⟩ := splitThePie_exists_rubinsteinHyp hs (δ := 1 / 2) (by norm_num) (by norm_num)
  exact splitThePie_spe_iff hs H.delta_pos H.delta_lt_one H.rep H.cont hA4 hp s

end OR.BargainingGames

set_option linter.style.longLine false
#print axioms OR.BargainingGames.rounds
#print axioms OR.BargainingGames.rounds_nil
#print axioms OR.BargainingGames.rounds_cons
#print axioms OR.BargainingGames.length_rounds
#print axioms OR.BargainingGames.rounds_append
#print axioms OR.BargainingGames.rounds_concat
#print axioms OR.BargainingGames.IsAltHist
#print axioms OR.BargainingGames.isAltHist_nil
#print axioms OR.BargainingGames.isAltHist_single
#print axioms OR.BargainingGames.isAltHist_pair
#print axioms OR.BargainingGames.isAltHist_cons_cons
#print axioms OR.BargainingGames.not_isAltHist_inr
#print axioms OR.BargainingGames.not_isAltHist_inl_inl
#print axioms OR.BargainingGames.eq_nil_of_isAltHist_accept
#print axioms OR.BargainingGames.isAltHist_cases
#print axioms OR.BargainingGames.isAltHist_rounds_append
#print axioms OR.BargainingGames.isAltHist_iff
#print axioms OR.BargainingGames.proposerAt
#print axioms OR.BargainingGames.responderAt
#print axioms OR.BargainingGames.altPlayer
#print axioms OR.BargainingGames.altOffersForm
#print axioms OR.BargainingGames.mem_altOffersForm_H
#print axioms OR.BargainingGames.altOffersForm_player
#print axioms OR.BargainingGames.claim_7_2_b
#print axioms OR.BargainingGames.rounds_mem
#print axioms OR.BargainingGames.rounds_propose_mem
#print axioms OR.BargainingGames.rounds_respond_mem
#print axioms OR.BargainingGames.actionSet_rounds
#print axioms OR.BargainingGames.actionSet_rounds_propose
#print axioms OR.BargainingGames.isFiniteTerminal_accept
#print axioms OR.BargainingGames.isNonterminal_rounds
#print axioms OR.BargainingGames.isNonterminal_rounds_propose
#print axioms OR.BargainingGames.isFiniteTerminal_iff
#print axioms OR.BargainingGames.isNonterminal_iff
#print axioms OR.BargainingGames.getElem_seqPrefix'
#print axioms OR.BargainingGames.isInfiniteHistory_altOffersForm
#print axioms OR.BargainingGames.claim_7_2_c
#print axioms OR.BargainingGames.altPlayer_rounds
#print axioms OR.BargainingGames.altPlayer_rounds_propose
#print axioms OR.BargainingGames.claim_7_2_d
#print axioms OR.BargainingGames.claim_7_2_a
#print axioms OR.BargainingGames.agreementOf
#print axioms OR.BargainingGames.agreementOf_accept
#print axioms OR.BargainingGames.agreementOf_inr
#print axioms OR.BargainingGames.claim_7_2_e
#print axioms OR.BargainingGames.altOffersExtGame
#print axioms OR.BargainingGames.altOffersExtGame_pref
#print axioms OR.BargainingGames.claim_7_2_e_indifferent
#print axioms OR.BargainingGames.claim_7_2_i
#print axioms OR.BargainingGames.IsBargainingPref
#print axioms OR.BargainingGames.IsBargainingPref.mk
#print axioms OR.BargainingGames.IsBargainingPref.isPreference
#print axioms OR.BargainingGames.IsBargainingPref.agree_pref_disagree
#print axioms OR.BargainingGames.IsBargainingPref.time_valuable
#print axioms OR.BargainingGames.IsBargainingPref.time_valuable_strict
#print axioms OR.BargainingGames.IsBargainingPref.stationary_succ
#print axioms OR.BargainingGames.IsBargainingPref.stationary_same
#print axioms OR.BargainingGames.IsBargainingPref.continuous
#print axioms OR.BargainingGames.discVal
#print axioms OR.BargainingGames.discVal_none
#print axioms OR.BargainingGames.discVal_some
#print axioms OR.BargainingGames.IsDiscountedRep
#print axioms OR.BargainingGames.IsDiscountedRepD
#print axioms OR.BargainingGames.IsDiscountedRepD.isDiscountedRep
#print axioms OR.BargainingGames.nonneg_of_isDiscountedRep
#print axioms OR.BargainingGames.isDiscountedRepD_of_isDiscountedRep
#print axioms OR.BargainingGames.claim_7_2_f
#print axioms OR.BargainingGames.rescale_exponent_pos
#print axioms OR.BargainingGames.rescale_identity
#print axioms OR.BargainingGames.claim_7_2_g
#print axioms OR.BargainingGames.claim_7_2_g_disagreement
#print axioms OR.BargainingGames.claim_7_2_h
#print axioms OR.BargainingGames.AlternatingOffersGame
#print axioms OR.BargainingGames.AlternatingOffersGame.mk
#print axioms OR.BargainingGames.AlternatingOffersGame.pref
#print axioms OR.BargainingGames.AlternatingOffersGame.isBargainingPref
#print axioms OR.BargainingGames.AlternatingOffersGame.toExtensiveGame
#print axioms OR.BargainingGames.claim_7_2_j
#print axioms OR.BargainingGames.pieSet
#print axioms OR.BargainingGames.Pie
#print axioms OR.BargainingGames.Pie.nonneg
#print axioms OR.BargainingGames.Pie.add_eq_one
#print axioms OR.BargainingGames.Pie.le_one
#print axioms OR.BargainingGames.isCompact_pieSet
#print axioms OR.BargainingGames.isConnected_pieSet
#print axioms OR.BargainingGames.clamp01
#print axioms OR.BargainingGames.clamp01_nonneg
#print axioms OR.BargainingGames.clamp01_le_one
#print axioms OR.BargainingGames.clamp01_of_mem
#print axioms OR.BargainingGames.pieOf
#print axioms OR.BargainingGames.pieOf_apply_self
#print axioms OR.BargainingGames.pieOf_self
#print axioms OR.BargainingGames.continuous_pieOf
#print axioms OR.BargainingGames.IsSplitThePiePref
#print axioms OR.BargainingGames.IsSplitThePiePref.mk
#print axioms OR.BargainingGames.IsSplitThePiePref.pie_desirable
#print axioms OR.BargainingGames.IsSplitThePiePref.disagreement
#print axioms OR.BargainingGames.splitPiePref
#print axioms OR.BargainingGames.splitPiePref_isDiscountedRepD
#print axioms OR.BargainingGames.example_120_1
#print axioms OR.BargainingGames.example_120_1_rep
#print axioms OR.BargainingGames.splitThePieGame
#print axioms OR.BargainingGames.splitPiePref_half_id
#print axioms OR.BargainingGames.splitThePieHalf
#print axioms OR.BargainingGames.act_eq_of_others_eq
#print axioms OR.BargainingGames.pref_outcomeFrom_of_agree_beyond
#print axioms OR.BargainingGames.IsContinuousAtInfinity
#print axioms OR.BargainingGames.InfiniteHistoriesWorst
#print axioms OR.BargainingGames.InfiniteHistoriesWorst.isContinuousAtInfinity
#print axioms OR.BargainingGames.pref_outcomeFrom_of_isContinuousAtInfinity
#print axioms OR.BargainingGames.isSubgamePerfect_iff_noProfitableOneDeviation_of_isContinuousAtInfinity
#print axioms OR.BargainingGames.isSubgamePerfect_iff_noProfitableOneDeviation_of_infiniteHistoriesWorst
#print axioms OR.BargainingGames.altOffersExtGame_infiniteHistoriesWorst
#print axioms OR.BargainingGames.altOffersExtGame_oneDeviation
#print axioms OR.BargainingGames.exercise_123_1
#print axioms OR.BargainingGames.AlternatingOffersGame.isContinuousAtInfinity
#print axioms OR.BargainingGames.splitThePieHalf_infiniteHistoriesWorst
#print axioms OR.BargainingGames.altChoice
#print axioms OR.BargainingGames.altChoice_rounds
#print axioms OR.BargainingGames.altChoice_propose
#print axioms OR.BargainingGames.altChoice_mem
#print axioms OR.BargainingGames.altProfile
#print axioms OR.BargainingGames.act_altProfile
#print axioms OR.BargainingGames.isNonterminal_rounds_of
#print axioms OR.BargainingGames.responderAt_ne_proposerAt
#print axioms OR.BargainingGames.outcomeFrom_rounds_propose
#print axioms OR.BargainingGames.outcomeFrom_propose_reject
#print axioms OR.BargainingGames.agreementOf_outcomeFrom_accept
#print axioms OR.BargainingGames.exists_of_agreementOf_outcome
#print axioms OR.BargainingGames.IsBargainingPref.pref_of_le_period
#print axioms OR.BargainingGames.acceptOnlyProfile
#print axioms OR.BargainingGames.claim_7_2_k
#print axioms OR.BargainingGames.acceptIfResp
#print axioms OR.BargainingGames.acceptIfProfile
#print axioms OR.BargainingGames.acceptIfResp_propose_iff
#print axioms OR.BargainingGames.acceptIfProfile_outcome
#print axioms OR.BargainingGames.claim_7_2_l
#print axioms OR.BargainingGames.splitThePie_pref_of_pref_other
#print axioms OR.BargainingGames.claim_7_2_l_splitThePie
#print axioms OR.BargainingGames.splitThePieHalf_isSplitThePiePref
#print axioms OR.BargainingGames.claim_7_2_l_instance
#print axioms OR.BargainingGames.player1ShareGame
#print axioms OR.BargainingGames.claim_7_2_l_printed_false
#print axioms OR.BargainingGames.pieOf_apply_other
#print axioms OR.BargainingGames.delayProfile
#print axioms OR.BargainingGames.delayProfile_act_rounds
#print axioms OR.BargainingGames.delayProfile_act_propose_iff
#print axioms OR.BargainingGames.delayProfile_act_propose_of_lt
#print axioms OR.BargainingGames.delayProfile_outcome
#print axioms OR.BargainingGames.claim_7_2_m
#print axioms OR.BargainingGames.claim_7_2_m_instance
#print axioms OR.BargainingGames.claim_7_2_n
#print axioms OR.BargainingGames.claim_7_2_n_instance
#print axioms OR.BargainingGames.claim_7_2_o
#print axioms OR.BargainingGames.cellFrom
#print axioms OR.BargainingGames.cellFrom_congr
#print axioms OR.BargainingGames.cellFrom_accept
#print axioms OR.BargainingGames.cellFrom_reject
#print axioms OR.BargainingGames.cellFrom_rounds_eq
#print axioms OR.BargainingGames.cellFrom_propose_cases
#print axioms OR.BargainingGames.le_of_cellFrom_rounds
#print axioms OR.BargainingGames.le_of_cellFrom_propose
#print axioms OR.BargainingGames.spe_propose_pref
#print axioms OR.BargainingGames.spe_respond_pref
#print axioms OR.BargainingGames.IsBestAgreement
#print axioms OR.BargainingGames.AssumptionA1
#print axioms OR.BargainingGames.AssumptionA2
#print axioms OR.BargainingGames.IsEfficient
#print axioms OR.BargainingGames.paretoFrontier
#print axioms OR.BargainingGames.AssumptionA3
#print axioms OR.BargainingGames.IsRubinsteinPair
#print axioms OR.BargainingGames.AssumptionA4
#print axioms OR.BargainingGames.eqProposal
#print axioms OR.BargainingGames.eqProposal_add_two
#print axioms OR.BargainingGames.proposerAt_succ
#print axioms OR.BargainingGames.responderAt_succ
#print axioms OR.BargainingGames.rubinsteinResp
#print axioms OR.BargainingGames.rubinsteinProfile
#print axioms OR.BargainingGames.rubinsteinProfile_act_rounds
#print axioms OR.BargainingGames.rubinsteinProfile_act_propose
#print axioms OR.BargainingGames.rubinsteinProfile_cell_rounds
#print axioms OR.BargainingGames.rubinsteinProfile_cell_propose
#print axioms OR.BargainingGames.eq_proposerAt_or_responderAt
#print axioms OR.BargainingGames.IsRubinsteinPair.period
#print axioms OR.BargainingGames.IsRubinsteinPair.responder
#print axioms OR.BargainingGames.claim_7_3_f
#print axioms OR.BargainingGames.claim_7_3_f2
#print axioms OR.BargainingGames.rubinsteinProfile_isSubgamePerfect
#print axioms OR.BargainingGames.proposition_122_1_existence
#print axioms OR.BargainingGames.claim_7_3_e
#print axioms OR.BargainingGames.fin_two_cases
#print axioms OR.BargainingGames.pref_zero_iff
#print axioms OR.BargainingGames.strict_zero_iff
#print axioms OR.BargainingGames.u_nonneg
#print axioms OR.BargainingGames.isEfficient_iff
#print axioms OR.BargainingGames.AssumptionA3.false_of_le
#print axioms OR.BargainingGames.eq_of_isEfficient_of_eq
#print axioms OR.BargainingGames.IsBestAgreement.le
#print axioms OR.BargainingGames.IsBestAgreement.isEfficient
#print axioms OR.BargainingGames.claim_7_3_l
#print axioms OR.BargainingGames.frontierFn
#print axioms OR.BargainingGames.frontierFn_eq
#print axioms OR.BargainingGames.FrontierAttains
#print axioms OR.BargainingGames.exists_isEfficient_eq
#print axioms OR.BargainingGames.continuousOn_Icc_of_strictAntiOn
#print axioms OR.BargainingGames.claim_7_3_j
#print axioms OR.BargainingGames.shakedSutton_core
#print axioms OR.BargainingGames.contPay
#print axioms OR.BargainingGames.propPay
#print axioms OR.BargainingGames.cellFrom_rounds_cases
#print axioms OR.BargainingGames.contPay_of_none
#print axioms OR.BargainingGames.contPay_of_some
#print axioms OR.BargainingGames.contPay_cases
#print axioms OR.BargainingGames.propPay_cases
#print axioms OR.BargainingGames.contPay_eq_propPay
#print axioms OR.BargainingGames.spe_propPay_le
#print axioms OR.BargainingGames.spe_le_propPay
#print axioms OR.BargainingGames.spe_accept_of_lt
#print axioms OR.BargainingGames.spe_reject_of_lt
#print axioms OR.BargainingGames.RubinsteinHyp
#print axioms OR.BargainingGames.RubinsteinHyp.mk
#print axioms OR.BargainingGames.RubinsteinHyp.delta_pos
#print axioms OR.BargainingGames.RubinsteinHyp.delta_lt_one
#print axioms OR.BargainingGames.RubinsteinHyp.rep
#print axioms OR.BargainingGames.RubinsteinHyp.cont
#print axioms OR.BargainingGames.RubinsteinHyp.best
#print axioms OR.BargainingGames.RubinsteinHyp.best0
#print axioms OR.BargainingGames.RubinsteinHyp.best1
#print axioms OR.BargainingGames.RubinsteinHyp.a3
#print axioms OR.BargainingGames.RubinsteinHyp.connected
#print axioms OR.BargainingGames.RubinsteinHyp.frontier
#print axioms OR.BargainingGames.rubinsteinHyp_of_assumptions
#print axioms OR.BargainingGames.RubinsteinHyp.frontier_props
#print axioms OR.BargainingGames.indiff_one_zero
#print axioms OR.BargainingGames.RubinsteinHyp.best_pos
#print axioms OR.BargainingGames.RubinsteinHyp.pair_pos
#print axioms OR.BargainingGames.speValues
#print axioms OR.BargainingGames.speSup
#print axioms OR.BargainingGames.speInf
#print axioms OR.BargainingGames.contPay_mem_speValues
#print axioms OR.BargainingGames.contPay_mem_Icc
#print axioms OR.BargainingGames.speValues_subset
#print axioms OR.BargainingGames.speValues_bddAbove
#print axioms OR.BargainingGames.speValues_bddBelow
#print axioms OR.BargainingGames.exists_proposerAt
#print axioms OR.BargainingGames.speValues_nonempty
#print axioms OR.BargainingGames.speInf_le_speSup
#print axioms OR.BargainingGames.speSup_mem_Icc
#print axioms OR.BargainingGames.speInf_mem_Icc
#print axioms OR.BargainingGames.spe_accept_bound
#print axioms OR.BargainingGames.spe_reject_bound
#print axioms OR.BargainingGames.proposerAt_eq_one_iff
#print axioms OR.BargainingGames.proposerAt_eq_zero_iff
#print axioms OR.BargainingGames.contPay_le_frontierFn
#print axioms OR.BargainingGames.isAltHist_rounds_append_iff
#print axioms OR.BargainingGames.altPlayer_rounds_append
#print axioms OR.BargainingGames.agreementOf_rounds
#print axioms OR.BargainingGames.agreementOf_embedSeq
#print axioms OR.BargainingGames.claim_7_3_h
#print axioms OR.BargainingGames.eq_123_2
#print axioms OR.BargainingGames.eq_124_1
#print axioms OR.BargainingGames.eq_124_mirror_1
#print axioms OR.BargainingGames.eq_124_mirror_2
#print axioms OR.BargainingGames.frontierFn_fixed_unique
#print axioms OR.BargainingGames.step_1
#print axioms OR.BargainingGames.step_1_value
#print axioms OR.BargainingGames.claim_7_3_k
#print axioms OR.BargainingGames.claim_7_3_m
#print axioms OR.BargainingGames.claim_7_3_n
#print axioms OR.BargainingGames.claim_7_3_o
#print axioms OR.BargainingGames.claim_7_3_p
#print axioms OR.BargainingGames.claim_7_3_q
#print axioms OR.BargainingGames.step_2
#print axioms OR.BargainingGames.step_3
#print axioms OR.BargainingGames.proposition_122_1
#print axioms OR.BargainingGames.rubinstein_theorem
#print axioms OR.BargainingGames.proposition_122_1_player1
#print axioms OR.BargainingGames.claim_7_3_r
#print axioms OR.BargainingGames.claim_7_3_g
#print axioms OR.BargainingGames.claim_7_3_s
#print axioms OR.BargainingGames.unitPref
#print axioms OR.BargainingGames.isBargainingPref_unitPref
#print axioms OR.BargainingGames.unitGame
#print axioms OR.BargainingGames.unitGame_isEfficient
#print axioms OR.BargainingGames.proposition_122_1_printed_false
#print axioms OR.BargainingGames.halfXstar
#print axioms OR.BargainingGames.halfYstar
#print axioms OR.BargainingGames.pieShare
#print axioms OR.BargainingGames.splitThePieHalf_rep
#print axioms OR.BargainingGames.pieOf_zero_apply
#print axioms OR.BargainingGames.pie_ext
#print axioms OR.BargainingGames.splitThePieHalf_isEfficient
#print axioms OR.BargainingGames.splitThePieHalf_assumptionA3
#print axioms OR.BargainingGames.splitThePieHalf_isRubinsteinPair
#print axioms OR.BargainingGames.splitThePieHalf_pair_unique
#print axioms OR.BargainingGames.splitThePieHalf_rubinsteinHyp
#print axioms OR.BargainingGames.proposition_122_1_splitThePieHalf
#print axioms OR.BargainingGames.polySet
#print axioms OR.BargainingGames.PolyX
#print axioms OR.BargainingGames.isConnected_polySet
#print axioms OR.BargainingGames.isCompact_polySet
#print axioms OR.BargainingGames.polySet_cases
#print axioms OR.BargainingGames.polyU
#print axioms OR.BargainingGames.polyU_zero
#print axioms OR.BargainingGames.polyU_one
#print axioms OR.BargainingGames.continuous_polyU
#print axioms OR.BargainingGames.polyU_nonneg
#print axioms OR.BargainingGames.polyGame
#print axioms OR.BargainingGames.polyGame_rep
#print axioms OR.BargainingGames.polyP
#print axioms OR.BargainingGames.polyS
#print axioms OR.BargainingGames.polyD
#print axioms OR.BargainingGames.polyA
#print axioms OR.BargainingGames.polyGame_not_isEfficient
#print axioms OR.BargainingGames.polyGame_isEfficient_P
#print axioms OR.BargainingGames.polyGame_isEfficient_S
#print axioms OR.BargainingGames.polyGame_assumptionA1
#print axioms OR.BargainingGames.polyGame_assumptionA2
#print axioms OR.BargainingGames.polyGame_assumptionA3
#print axioms OR.BargainingGames.claim_7_3_j_printed_false
#print axioms OR.BargainingGames.PieDesirable
#print axioms OR.BargainingGames.pieDesirable_of_isSplitThePiePref
#print axioms OR.BargainingGames.pie_other_share
#print axioms OR.BargainingGames.PieDesirable.isEfficient
#print axioms OR.BargainingGames.PieDesirable.assumptionA1
#print axioms OR.BargainingGames.PieDesirable.assumptionA3
#print axioms OR.BargainingGames.PieDesirable.frontierAttains
#print axioms OR.BargainingGames.pieOf_one_eq_pieOf_zero
#print axioms OR.BargainingGames.splitThePie_assumptionA2
#print axioms OR.BargainingGames.nontrivial_pie
#print axioms OR.BargainingGames.preconnectedSpace_pie
#print axioms OR.BargainingGames.splitThePie_rubinsteinHyp
#print axioms OR.BargainingGames.splitThePie_spe_iff
#print axioms OR.BargainingGames.continuous_share_util
#print axioms OR.BargainingGames.splitThePieGame_commonRep
#print axioms OR.BargainingGames.splitThePieGame_isSplitThePiePref
#print axioms OR.BargainingGames.splitThePieGame_spe_iff
#print axioms OR.BargainingGames.linPieGame
#print axioms OR.BargainingGames.ex125a
#print axioms OR.BargainingGames.ex125b
#print axioms OR.BargainingGames.ex125x
#print axioms OR.BargainingGames.ex125y
#print axioms OR.BargainingGames.one_sub_mul_pos'
#print axioms OR.BargainingGames.ex125_eqs
#print axioms OR.BargainingGames.linPieGame_rep
#print axioms OR.BargainingGames.linPieGame_isSplitThePiePref
#print axioms OR.BargainingGames.indifferent_iff_of_represents
#print axioms OR.BargainingGames.linPieGame_indiff
#print axioms OR.BargainingGames.example_125_1
#print axioms OR.BargainingGames.mwgPies
#print axioms OR.BargainingGames.length_mwgPies
#print axioms OR.BargainingGames.proposalOf
#print axioms OR.BargainingGames.responseOf
#print axioms OR.BargainingGames.toMWG
#print axioms OR.BargainingGames.proposerAt_eq_proposer
#print axioms OR.BargainingGames.responderAt_eq_other
#print axioms OR.BargainingGames.pieOf_share
#print axioms OR.BargainingGames.pieOf_apply_clamp
#print axioms OR.BargainingGames.bargainingProfile_ext
#print axioms OR.BargainingGames.toMWG_rubinsteinProfile
#print axioms OR.BargainingGames.profile_ext_rounds
#print axioms OR.BargainingGames.exists_act_rounds
#print axioms OR.BargainingGames.exists_act_propose
#print axioms OR.BargainingGames.exists_mwgPies
#print axioms OR.BargainingGames.eq_rubinsteinProfile_of_toMWG
#print axioms OR.BargainingGames.linBargaining
#print axioms OR.BargainingGames.example_125_1_xstar
#print axioms OR.BargainingGames.example_125_1_rubOffer
#print axioms OR.BargainingGames.example_125_1_rubOffer_pos
#print axioms OR.BargainingGames.toMWG_example_125_1
#print axioms OR.BargainingGames.isSubgamePerfect_iff_isSPNE_toMWG
#print axioms OR.BargainingGames.offersOf
#print axioms OR.BargainingGames.offersOf_concat
#print axioms OR.BargainingGames.length_offersOf
#print axioms OR.BargainingGames.mwgPies_offersOf
#print axioms OR.BargainingGames.offersOf_mem
#print axioms OR.BargainingGames.offersOf_mwgPies
#print axioms OR.BargainingGames.proposalsOf
#print axioms OR.BargainingGames.proposalsOf_rounds
#print axioms OR.BargainingGames.proposalsOf_rounds_propose
#print axioms OR.BargainingGames.toOR
#print axioms OR.BargainingGames.toOR_act_rounds
#print axioms OR.BargainingGames.toOR_act_propose
#print axioms OR.BargainingGames.toOR_toMWG
#print axioms OR.BargainingGames.toOR_of_isSPNE
#print axioms OR.BargainingGames.exists_isRubinsteinPair
#print axioms OR.BargainingGames.IncreasingLossToDelay
#print axioms OR.BargainingGames.isRubinsteinPair_unique_of_increasingLoss
#print axioms OR.BargainingGames.claim_7_3_c
#print axioms OR.BargainingGames.linPieGame_increasingLoss
#print axioms OR.BargainingGames.claim_7_3_c_instance
#print axioms OR.BargainingGames.rubinsteinData_mono
#print axioms OR.BargainingGames.rubinsteinData_zero
#print axioms OR.BargainingGames.concPieGame
#print axioms OR.BargainingGames.concPieGame_rep
#print axioms OR.BargainingGames.isRubinsteinPair_iff_isStationary
#print axioms OR.BargainingGames.concPieGame_assumptionA4
#print axioms OR.BargainingGames.concBargaining
#print axioms OR.BargainingGames.concPieGame_offer
#print axioms OR.BargainingGames.toMWG_concPieGame
#print axioms OR.BargainingGames.toOR_eq_rubinsteinProfile
#print axioms OR.BargainingGames.uIsSPNE_threshold
#print axioms OR.BargainingGames.isSubgamePerfect_iff_uIsSPNE_toMWG
#print axioms OR.BargainingGames.concPieGame_instance
#print axioms OR.BargainingGames.coordU
#print axioms OR.BargainingGames.coordU_zero
#print axioms OR.BargainingGames.coordU_one
#print axioms OR.BargainingGames.continuous_coordU
#print axioms OR.BargainingGames.coordGame
#print axioms OR.BargainingGames.coordGame_rep
#print axioms OR.BargainingGames.slope_symm
#print axioms OR.BargainingGames.concave_root_unique
#print axioms OR.BargainingGames.claim_7_3_d
#print axioms OR.BargainingGames.parabolaSet
#print axioms OR.BargainingGames.parabolaSet_nonneg
#print axioms OR.BargainingGames.parabolaGame
#print axioms OR.BargainingGames.claim_7_3_d_instance
#print axioms OR.BargainingGames.lineSet
#print axioms OR.BargainingGames.lineSet_nonneg
#print axioms OR.BargainingGames.lineGame
#print axioms OR.BargainingGames.claim_7_3_d_printed_false
#print axioms OR.BargainingGames.cell_rounds_of_acts
#print axioms OR.BargainingGames.cell_propose_of_acts
#print axioms OR.BargainingGames.costPref
#print axioms OR.BargainingGames.costPref_none_right
#print axioms OR.BargainingGames.costPref_none_some
#print axioms OR.BargainingGames.costPref_some
#print axioms OR.BargainingGames.isBargainingPref_costPref
#print axioms OR.BargainingGames.costGame
#print axioms OR.BargainingGames.costGame_pref
#print axioms OR.BargainingGames.costGame_pieDesirable
#print axioms OR.BargainingGames.costGame_indiff
#print axioms OR.BargainingGames.costGame_isRubinsteinPair_iff
#print axioms OR.BargainingGames.claim_7_3_t
#print axioms OR.BargainingGames.claim_7_3_t_printed_false
#print axioms OR.BargainingGames.even_facts
#print axioms OR.BargainingGames.odd_facts
#print axioms OR.BargainingGames.pieOf_zero_one
#print axioms OR.BargainingGames.costYstar_apply
#print axioms OR.BargainingGames.costA_isSubgamePerfect
#print axioms OR.BargainingGames.costSpe_some
#print axioms OR.BargainingGames.costSpe_lower
#print axioms OR.BargainingGames.costSpe_upper
#print axioms OR.BargainingGames.costSpe_even
#print axioms OR.BargainingGames.costSpe_act_even
#print axioms OR.BargainingGames.costSpe_resp_odd
#print axioms OR.BargainingGames.costSpe_act_odd
#print axioms OR.BargainingGames.exercise_125_2_a
#print axioms OR.BargainingGames.exercise_125_2_a_le_one
#print axioms OR.BargainingGames.exercise_125_2_a_gt_one
#print axioms OR.BargainingGames.exercise_125_2_a_printed_false
#print axioms OR.BargainingGames.exercise_125_2_a_structure
#print axioms OR.BargainingGames.isSubgamePerfect_of_cells
#print axioms OR.BargainingGames.costGame_const_pref
#print axioms OR.BargainingGames.pie_share_proposer
#print axioms OR.BargainingGames.costDelayZ
#print axioms OR.BargainingGames.costDelayZ_next
#print axioms OR.BargainingGames.costDelayZ_checks
#print axioms OR.BargainingGames.exercise_125_2_b_stationary
#print axioms OR.BargainingGames.costDelayAnchor
#print axioms OR.BargainingGames.costDelayAnchor_mem
#print axioms OR.BargainingGames.costDelayProp
#print axioms OR.BargainingGames.costDelayR
#print axioms OR.BargainingGames.costDelayV
#print axioms OR.BargainingGames.costDelayProfile
#print axioms OR.BargainingGames.costDelayProfile_act_rounds
#print axioms OR.BargainingGames.costDelayProfile_act_propose
#print axioms OR.BargainingGames.costDelay_cell_cons
#print axioms OR.BargainingGames.costDelay_cell_nil
#print axioms OR.BargainingGames.costDelay_isSubgamePerfect
#print axioms OR.BargainingGames.exercise_125_2_b
#print axioms OR.BargainingGames.agreementOf_outcome_eq_cellFrom
#print axioms OR.BargainingGames.claim_7_3_u
#print axioms OR.BargainingGames.claim_7_3_u_printed_false
#print axioms OR.BargainingGames.IsStationaryProfile
#print axioms OR.BargainingGames.parity_congr
#print axioms OR.BargainingGames.rubinsteinProfile_isStationary
#print axioms OR.BargainingGames.claim_7_3_v
#print axioms OR.BargainingGames.claim_7_3_v_unique
#print axioms OR.BargainingGames.claim_7_3_w_outcome
#print axioms OR.BargainingGames.claim_7_3_w
#print axioms OR.BargainingGames.claim_7_3_w2
#print axioms OR.BargainingGames.claim_7_3_w2_printed_false
#print axioms OR.BargainingGames.claim_7_3_x
#print axioms OR.BargainingGames.IsAtLeastAsImpatient
#print axioms OR.BargainingGames.isAtLeastAsImpatient_linPieGame
#print axioms OR.BargainingGames.isEfficient_iff_of_agree
#print axioms OR.BargainingGames.claim_7_3_z1
#print axioms OR.BargainingGames.claim_7_3_z2
#print axioms OR.BargainingGames.claim_7_3_z2_strict
#print axioms OR.BargainingGames.claim_7_3_z3
#print axioms OR.BargainingGames.proposition_126_1
#print axioms OR.BargainingGames.proposition_126_1_spe
#print axioms OR.BargainingGames.proposition_126_1_example_125_1
#print axioms OR.BargainingGames.tieProfile
#print axioms OR.BargainingGames.tieProfile_act_rounds
#print axioms OR.BargainingGames.tieProfile_act_propose
#print axioms OR.BargainingGames.tieProfile_isSubgamePerfect
#print axioms OR.BargainingGames.tieProfile_not_isStationary
#print axioms OR.BargainingGames.triSet
#print axioms OR.BargainingGames.triSet_nonneg
#print axioms OR.BargainingGames.triGame
#print axioms OR.BargainingGames.triGame_rep
#print axioms OR.BargainingGames.triGame_isEfficient_iff
#print axioms OR.BargainingGames.triGame_assumptionA1
#print axioms OR.BargainingGames.triGame_assumptionA2
#print axioms OR.BargainingGames.triGame_assumptionA3
#print axioms OR.BargainingGames.triGame_assumptionA4
#print axioms OR.BargainingGames.triGame_frontierAttains
#print axioms OR.BargainingGames.convex_triSet
#print axioms OR.BargainingGames.triX
#print axioms OR.BargainingGames.triY
#print axioms OR.BargainingGames.triB
#print axioms OR.BargainingGames.triGame_isRubinsteinPair
#print axioms OR.BargainingGames.claim_7_3_v_printed_false
#print axioms OR.BargainingGames.oneProposerForm
#print axioms OR.BargainingGames.oneProposerForm_player_rounds
#print axioms OR.BargainingGames.oneProposerForm_player_propose
#print axioms OR.BargainingGames.oneProposerGame
#print axioms OR.BargainingGames.toAltProfile
#print axioms OR.BargainingGames.act_toAltProfile
#print axioms OR.BargainingGames.outcomeFrom_toAltProfile
#print axioms OR.BargainingGames.oneProposerGame_infiniteHistoriesWorst
#print axioms OR.BargainingGames.oneProposer_spe_propose_pref
#print axioms OR.BargainingGames.oneProposer_spe_respond_pref
#print axioms OR.BargainingGames.oneProposer_isSubgamePerfect_of_cells
#print axioms OR.BargainingGames.oneProposerProfile
#print axioms OR.BargainingGames.act_oneProposerProfile
#print axioms OR.BargainingGames.simH
#print axioms OR.BargainingGames.mem_simH_append
#print axioms OR.BargainingGames.simProposalForm
#print axioms OR.BargainingGames.simProposalForm_comp
#print axioms OR.BargainingGames.simAgreement
#print axioms OR.BargainingGames.simAgreement_append
#print axioms OR.BargainingGames.simProposalGame
#print axioms OR.BargainingGames.simConstProfile
#print axioms OR.BargainingGames.jointAct_simConstProfile
#print axioms OR.BargainingGames.simConstProfile_outcomeFrom
#print axioms OR.BargainingGames.claim_7_4_d
#print axioms OR.BargainingGames.claim_7_4_d_efficient
#print axioms OR.BargainingGames.oneProposer_spe_propPay_le
#print axioms OR.BargainingGames.oneProposer_spe_accept_of_lt
#print axioms OR.BargainingGames.oneProposerAcceptAll
#print axioms OR.BargainingGames.oneProposerAcceptAll_cell
#print axioms OR.BargainingGames.exercise_127_1_exists
#print axioms OR.BargainingGames.exercise_127_1_unique
#print axioms OR.BargainingGames.exercise_127_1
#print axioms OR.BargainingGames.gridShare
#print axioms OR.BargainingGames.gridShare_zero
#print axioms OR.BargainingGames.gridShare_one
#print axioms OR.BargainingGames.gridFrac_mem
#print axioms OR.BargainingGames.gridShare_nonneg
#print axioms OR.BargainingGames.gridShare_le_one
#print axioms OR.BargainingGames.gridShare_add
#print axioms OR.BargainingGames.gridShare_gap
#print axioms OR.BargainingGames.gridB
#print axioms OR.BargainingGames.gridShare_gridB_self
#print axioms OR.BargainingGames.gridShare_gridB_other
#print axioms OR.BargainingGames.gridPie
#print axioms OR.BargainingGames.gridPie_apply
#print axioms OR.BargainingGames.gridGame
#print axioms OR.BargainingGames.gridGame_rep
#print axioms OR.BargainingGames.isSubgamePerfect_of_cellsD
#print axioms OR.BargainingGames.grid_P_acc
#print axioms OR.BargainingGames.grid_A
#print axioms OR.BargainingGames.grid_B
#print axioms OR.BargainingGames.grid_zero
#print axioms OR.BargainingGames.grid_zero'
#print axioms OR.BargainingGames.exercise_128_1_a_profile
#print axioms OR.BargainingGames.exercise_128_1_a
#print axioms OR.BargainingGames.proposalsIn
#print axioms OR.BargainingGames.proposalsIn_rounds
#print axioms OR.BargainingGames.proposalsIn_rounds_propose
#print axioms OR.BargainingGames.cell_rounds_of_reject
#print axioms OR.BargainingGames.otherPlayer
#print axioms OR.BargainingGames.otherPlayer_ne
#print axioms OR.BargainingGames.otherPlayer_proposerAt
#print axioms OR.BargainingGames.otherPlayer_responderAt
#print axioms OR.BargainingGames.firstDevFrom
#print axioms OR.BargainingGames.firstDevFrom_append_of_some
#print axioms OR.BargainingGames.firstDevFrom_append_of_none
#print axioms OR.BargainingGames.firstDevFrom_singleton
#print axioms OR.BargainingGames.firstDevFrom_none_agree
#print axioms OR.BargainingGames.gridPath
#print axioms OR.BargainingGames.gridAgree
#print axioms OR.BargainingGames.gridDev
#print axioms OR.BargainingGames.gridProp
#print axioms OR.BargainingGames.gridAccept
#print axioms OR.BargainingGames.gridV
#print axioms OR.BargainingGames.gridDevProfile
#print axioms OR.BargainingGames.gridDevProfile_act_rounds
#print axioms OR.BargainingGames.gridDevProfile_act_propose
#print axioms OR.BargainingGames.gridDev_append
#print axioms OR.BargainingGames.gridDev_none_le
#print axioms OR.BargainingGames.gridV_of_some
#print axioms OR.BargainingGames.gridV_of_none
#print axioms OR.BargainingGames.gridProp_of_some
#print axioms OR.BargainingGames.gridProp_of_none
#print axioms OR.BargainingGames.gridAccept_of_some
#print axioms OR.BargainingGames.gridAccept_of_none
#print axioms OR.BargainingGames.gridDev_append_of_some
#print axioms OR.BargainingGames.gridDev_append_of_none
#print axioms OR.BargainingGames.gridPath_of_not_agree
#print axioms OR.BargainingGames.eq_of_gridAgree
#print axioms OR.BargainingGames.gridDevProfile_step
#print axioms OR.BargainingGames.gridDevProfile_cell
#print axioms OR.BargainingGames.gridDevProfile_isSubgamePerfect
#print axioms OR.BargainingGames.gridDevProfile_outcome
#print axioms OR.BargainingGames.exercise_128_1_b
#print axioms OR.BargainingGames.grid_exists_share
#print axioms OR.BargainingGames.grid_contPay_mem
#print axioms OR.BargainingGames.grid_contPay_add
#print axioms OR.BargainingGames.grid_contPay_mem_speValues
#print axioms OR.BargainingGames.grid_speValues_subset
#print axioms OR.BargainingGames.grid_lower
#print axioms OR.BargainingGames.grid_upper
#print axioms OR.BargainingGames.grid_spe_bounds
#print axioms OR.BargainingGames.exercise_128_1_c_bounds
#print axioms OR.BargainingGames.exercise_128_1_c
#print axioms OR.BargainingGames.orounds
#print axioms OR.BargainingGames.orounds_nil
#print axioms OR.BargainingGames.orounds_cons
#print axioms OR.BargainingGames.length_orounds
#print axioms OR.BargainingGames.orounds_concat
#print axioms OR.BargainingGames.shiftPeriods
#print axioms OR.BargainingGames.IsOptHist
#print axioms OR.BargainingGames.isOptHist_nil
#print axioms OR.BargainingGames.isOptHist_single
#print axioms OR.BargainingGames.isOptHist_pair
#print axioms OR.BargainingGames.isOptHist_cons_cons
#print axioms OR.BargainingGames.not_isOptHist_inr
#print axioms OR.BargainingGames.not_isOptHist_inl_inl
#print axioms OR.BargainingGames.isOptHist_cases
#print axioms OR.BargainingGames.isOptHist_orounds_append
#print axioms OR.BargainingGames.optForm
#print axioms OR.BargainingGames.orounds_mem
#print axioms OR.BargainingGames.orounds_propose_mem
#print axioms OR.BargainingGames.orounds_respond_mem
#print axioms OR.BargainingGames.orounds_out_mem
#print axioms OR.BargainingGames.optForm_player_rounds
#print axioms OR.BargainingGames.optForm_player_propose
#print axioms OR.BargainingGames.isNonterminal_orounds
#print axioms OR.BargainingGames.isNonterminal_orounds_propose
#print axioms OR.BargainingGames.optForm_actionSet_rounds
#print axioms OR.BargainingGames.optForm_actionSet_propose
#print axioms OR.BargainingGames.isFiniteTerminal_oaccept
#print axioms OR.BargainingGames.isFiniteTerminal_oout
#print axioms OR.BargainingGames.optForm_isNonterminal_cases
#print axioms OR.BargainingGames.optForm_isFiniteTerminal_cases
#print axioms OR.BargainingGames.optOutcome
#print axioms OR.BargainingGames.optOutcome_accept
#print axioms OR.BargainingGames.optOutcome_out
#print axioms OR.BargainingGames.optOutcome_inr
#print axioms OR.BargainingGames.optOutGame
#print axioms OR.BargainingGames.ocell
#print axioms OR.BargainingGames.ocell_congr
#print axioms OR.BargainingGames.ocell_accept
#print axioms OR.BargainingGames.ocell_out
#print axioms OR.BargainingGames.ocell_reject
#print axioms OR.BargainingGames.ocell_rounds_eq
#print axioms OR.BargainingGames.ocell_propose_cases
#print axioms OR.BargainingGames.le_of_orounds_prefix
#print axioms OR.BargainingGames.le_of_ocell_rounds
#print axioms OR.BargainingGames.oVal
#print axioms OR.BargainingGames.oVal_none
#print axioms OR.BargainingGames.oVal_agree
#print axioms OR.BargainingGames.oVal_out
#print axioms OR.BargainingGames.optPayGame
#print axioms OR.BargainingGames.optPayGame_pref
#print axioms OR.BargainingGames.optPayGame_isContinuousAtInfinity
#print axioms OR.BargainingGames.optAfter
#print axioms OR.BargainingGames.opt_isSubgamePerfect_of_cells
#print axioms OR.BargainingGames.opt_spe_propose
#print axioms OR.BargainingGames.opt_spe_respond
#print axioms OR.BargainingGames.evenPeriods
#print axioms OR.BargainingGames.ooOut
#print axioms OR.BargainingGames.ooGame
#print axioms OR.BargainingGames.ooA
#print axioms OR.BargainingGames.ooXhat
#print axioms OR.BargainingGames.ooYhat
#print axioms OR.BargainingGames.ooA_facts
#print axioms OR.BargainingGames.ooOut_zero
#print axioms OR.BargainingGames.ooOut_one
#print axioms OR.BargainingGames.ooXhat_apply
#print axioms OR.BargainingGames.ooYhat_apply
#print axioms OR.BargainingGames.ooProp
#print axioms OR.BargainingGames.ooResp
#print axioms OR.BargainingGames.oproposals
#print axioms OR.BargainingGames.oproposals_rounds
#print axioms OR.BargainingGames.oproposals_rounds_propose
#print axioms OR.BargainingGames.ooChoice
#print axioms OR.BargainingGames.ooChoice_rounds
#print axioms OR.BargainingGames.ooChoice_propose
#print axioms OR.BargainingGames.ooChoice_mem
#print axioms OR.BargainingGames.ooProfile
#print axioms OR.BargainingGames.ooProfile_act_rounds
#print axioms OR.BargainingGames.ooProfile_act_propose
#print axioms OR.BargainingGames.ooProfile_cell
#print axioms OR.BargainingGames.ooProfile_isSubgamePerfect
#print axioms OR.BargainingGames.act_of_ocell_eq
#print axioms OR.BargainingGames.ooNorm
#print axioms OR.BargainingGames.ooNorm_mul
#print axioms OR.BargainingGames.ooNorm_facts
#print axioms OR.BargainingGames.oo_spe_propose
#print axioms OR.BargainingGames.oo_spe_respond
#print axioms OR.BargainingGames.oo_odd_lower
#print axioms OR.BargainingGames.oo_even_lower
#print axioms OR.BargainingGames.oo_even_floor
#print axioms OR.BargainingGames.oo_odd_floor
#print axioms OR.BargainingGames.exercise_129_1_cells
#print axioms OR.BargainingGames.exercise_129_1_unique
#print axioms OR.BargainingGames.exercise_129_1
#print axioms OR.BargainingGames.ex125_common
#print axioms OR.BargainingGames.exercise_129_1_threshold
#print axioms OR.BargainingGames.exercise_129_1_low
#print axioms OR.BargainingGames.exercise_129_1_high
#print axioms OR.BargainingGames.claim_7_4_g
#print axioms OR.BargainingGames.claim_7_4_h
#print axioms OR.BargainingGames.claim_7_4_g_boundary
#print axioms OR.BargainingGames.shakedSutton_floor
#print axioms OR.BargainingGames.floor_root
#print axioms OR.BargainingGames.oNorm
#print axioms OR.BargainingGames.oNorm_mul
#print axioms OR.BargainingGames.ocell_rounds_cases
#print axioms OR.BargainingGames.oNorm_of_none
#print axioms OR.BargainingGames.oNorm_of_out
#print axioms OR.BargainingGames.oNorm_of_agree
#print axioms OR.BargainingGames.optg_propose
#print axioms OR.BargainingGames.optg_respond
#print axioms OR.BargainingGames.optg_lower
#print axioms OR.BargainingGames.optg_floor
#print axioms OR.BargainingGames.optg_facts
#print axioms OR.BargainingGames.optg_cells
#print axioms OR.BargainingGames.optgResp
#print axioms OR.BargainingGames.optgChoice
#print axioms OR.BargainingGames.optgChoice_rounds
#print axioms OR.BargainingGames.optgChoice_propose
#print axioms OR.BargainingGames.optgChoice_mem
#print axioms OR.BargainingGames.optgProfile
#print axioms OR.BargainingGames.optgProfile_act_rounds
#print axioms OR.BargainingGames.optgProfile_act_propose
#print axioms OR.BargainingGames.optgProfile_cell
#print axioms OR.BargainingGames.optgProfile_isSubgamePerfect
#print axioms OR.BargainingGames.optOutGame_eq_optPayGame
#print axioms OR.BargainingGames.optg_pair
#print axioms OR.BargainingGames.optg_spe
#print axioms OR.BargainingGames.claim_7_4_g_general
#print axioms OR.BargainingGames.claim_7_4_h_general
#print axioms OR.BargainingGames.claim_7_4_gh_general_instance
#print axioms OR.BargainingGames.BkAct
#print axioms OR.BargainingGames.brounds
#print axioms OR.BargainingGames.brounds_nil
#print axioms OR.BargainingGames.brounds_cons
#print axioms OR.BargainingGames.length_brounds
#print axioms OR.BargainingGames.brounds_concat
#print axioms OR.BargainingGames.IsBkHist
#print axioms OR.BargainingGames.isBkHist_cons3
#print axioms OR.BargainingGames.IsBkTail
#print axioms OR.BargainingGames.isBkTail_prefix
#print axioms OR.BargainingGames.isBkHist_of_isBkTail
#print axioms OR.BargainingGames.isBkHist_of_prefix_brounds
#print axioms OR.BargainingGames.isBkHist_of_prefix
#print axioms OR.BargainingGames.brounds_injective
#print axioms OR.BargainingGames.brounds_append_eq
#print axioms OR.BargainingGames.brounds_append_eq_short
#print axioms OR.BargainingGames.isCont
#print axioms OR.BargainingGames.cntC
#print axioms OR.BargainingGames.cntC_append
#print axioms OR.BargainingGames.cntC_inl
#print axioms OR.BargainingGames.cntC_cont
#print axioms OR.BargainingGames.cntC_break
#print axioms OR.BargainingGames.cntC_round
#print axioms OR.BargainingGames.cntC_pair
#print axioms OR.BargainingGames.cntC_brounds
#print axioms OR.BargainingGames.bkPlayer
#print axioms OR.BargainingGames.bkPlayer_brounds
#print axioms OR.BargainingGames.bkPlayer_propose
#print axioms OR.BargainingGames.bkPlayer_reject
#print axioms OR.BargainingGames.bkTree
#print axioms OR.BargainingGames.bkTree_player
#print axioms OR.BargainingGames.mem_bkTree_H
#print axioms OR.BargainingGames.brounds_mem
#print axioms OR.BargainingGames.bpropose_mem
#print axioms OR.BargainingGames.baccept_mem
#print axioms OR.BargainingGames.breject_mem
#print axioms OR.BargainingGames.bbreak_mem
#print axioms OR.BargainingGames.brespond_mem
#print axioms OR.BargainingGames.bcont_eq
#print axioms OR.BargainingGames.isBkHist_concat
#print axioms OR.BargainingGames.brounds_ext
#print axioms OR.BargainingGames.bpropose_ext
#print axioms OR.BargainingGames.baccept_terminal
#print axioms OR.BargainingGames.bbreak_terminal
#print axioms OR.BargainingGames.bk_player_cases
#print axioms OR.BargainingGames.bk_chance_cases
#print axioms OR.BargainingGames.isNonterminal_brounds
#print axioms OR.BargainingGames.isNonterminal_bpropose
#print axioms OR.BargainingGames.isNonterminal_breject
#print axioms OR.BargainingGames.bk_infinite_history
#print axioms OR.BargainingGames.BkProb
#print axioms OR.BargainingGames.BkProb.pos
#print axioms OR.BargainingGames.BkProb.lt_one
#print axioms OR.BargainingGames.bkChance
#print axioms OR.BargainingGames.bkChance_apply_break
#print axioms OR.BargainingGames.bkChance_apply_cont
#print axioms OR.BargainingGames.bkChance_apply_inl
#print axioms OR.BargainingGames.bkForm
#print axioms OR.BargainingGames.BkProfile
#print axioms OR.BargainingGames.fillBk
#print axioms OR.BargainingGames.act_fillBk_player
#print axioms OR.BargainingGames.act_fillBk_chance
#print axioms OR.BargainingGames.bkEmbed
#print axioms OR.BargainingGames.bkEmbed_append
#print axioms OR.BargainingGames.bkEmbed_rounds
#print axioms OR.BargainingGames.bkEmbed_rounds_propose
#print axioms OR.BargainingGames.bkStrip
#print axioms OR.BargainingGames.bkStrip_bkEmbed
#print axioms OR.BargainingGames.bkStrip_brounds
#print axioms OR.BargainingGames.bkStrip_bpropose
#print axioms OR.BargainingGames.alt_nonterminal_cases
#print axioms OR.BargainingGames.nonempty_of_rounds
#print axioms OR.BargainingGames.bk_of_alt
#print axioms OR.BargainingGames.bk_act_of_alt
#print axioms OR.BargainingGames.alt_of_bk
#print axioms OR.BargainingGames.bkEmbed_bkStrip
#print axioms OR.BargainingGames.bk_mem_of_alt
#print axioms OR.BargainingGames.bkUnwrap
#print axioms OR.BargainingGames.toAltStrat
#print axioms OR.BargainingGames.ofAltStrat
#print axioms OR.BargainingGames.toAlt
#print axioms OR.BargainingGames.ofAlt
#print axioms OR.BargainingGames.toAltStrat_ofAltStrat
#print axioms OR.BargainingGames.toAlt_ofAlt
#print axioms OR.BargainingGames.act_toAlt
#print axioms OR.BargainingGames.act_fillBk_embed
#print axioms OR.BargainingGames.bkAct_congr
#print axioms OR.BargainingGames.act_fillBk_brounds
#print axioms OR.BargainingGames.act_fillBk_bpropose
#print axioms OR.BargainingGames.bkAgr
#print axioms OR.BargainingGames.bkAgr_accept
#print axioms OR.BargainingGames.bkAgr_break
#print axioms OR.BargainingGames.bkOut
#print axioms OR.BargainingGames.bkOut_congr
#print axioms OR.BargainingGames.bkOut_step
#print axioms OR.BargainingGames.bkOut_terminal
#print axioms OR.BargainingGames.bkOut_rounds
#print axioms OR.BargainingGames.bkOut_propose_cases
#print axioms OR.BargainingGames.bkOut_chance
#print axioms OR.BargainingGames.bkCut
#print axioms OR.BargainingGames.BkOutSpec
#print axioms OR.BargainingGames.bkOutSpec_propose
#print axioms OR.BargainingGames.bkOutSpec_rounds
#print axioms OR.BargainingGames.bkOutSpec_main
#print axioms OR.BargainingGames.bkGeom_real_hasSum
#print axioms OR.BargainingGames.bkGeom_real_nonneg
#print axioms OR.BargainingGames.bkGeom
#print axioms OR.BargainingGames.bkGeom_apply
#print axioms OR.BargainingGames.bkGeom_tail
#print axioms OR.BargainingGames.lotteryExpect_map_eventually
#print axioms OR.BargainingGames.lotteryExpect_map_zero
#print axioms OR.BargainingGames.bkLottery
#print axioms OR.BargainingGames.bkPay
#print axioms OR.BargainingGames.bkExpect
#print axioms OR.BargainingGames.bkExpect_of_spec
#print axioms OR.BargainingGames.bkExpect_congr
#print axioms OR.BargainingGames.bkExpect_brounds
#print axioms OR.BargainingGames.bkExpect_bpropose
#print axioms OR.BargainingGames.bkExpect_embed
#print axioms OR.BargainingGames.bkGame
#print axioms OR.BargainingGames.BkIsSPE
#print axioms OR.BargainingGames.bkIsSPE_iff_expect
#print axioms OR.BargainingGames.bkIsSPE_iff
#print axioms OR.BargainingGames.bkOut_finite
#print axioms OR.BargainingGames.claim_7_4_k
#print axioms OR.BargainingGames.claim_7_4_k_rank
#print axioms OR.BargainingGames.bkLotteryT
#print axioms OR.BargainingGames.bkLotteryT_of_mem
#print axioms OR.BargainingGames.bkLottery_terminal
#print axioms OR.BargainingGames.bkLottery_eq_bind_stepLottery
#print axioms OR.BargainingGames.bkLottery_eq_bind_playLottery
#print axioms OR.BargainingGames.BkEq130
#print axioms OR.BargainingGames.BkEfficient
#print axioms OR.BargainingGames.BkHyp
#print axioms OR.BargainingGames.BkHyp.mk
#print axioms OR.BargainingGames.BkHyp.nonneg
#print axioms OR.BargainingGames.BkHyp.cont
#print axioms OR.BargainingGames.BkHyp.best
#print axioms OR.BargainingGames.BkHyp.best0
#print axioms OR.BargainingGames.BkHyp.best1
#print axioms OR.BargainingGames.BkHyp.a3
#print axioms OR.BargainingGames.BkHyp.frontier
#print axioms OR.BargainingGames.bkAltGame
#print axioms OR.BargainingGames.bkAltGame_rep
#print axioms OR.BargainingGames.bk_isEfficient_iff
#print axioms OR.BargainingGames.bk_isRubinsteinPair_iff
#print axioms OR.BargainingGames.bk_assumptionA4_iff
#print axioms OR.BargainingGames.BkHyp.assumptions
#print axioms OR.BargainingGames.bkHyp_of_rubinsteinHyp
#print axioms OR.BargainingGames.bk_move_brounds
#print axioms OR.BargainingGames.bk_move_bpropose
#print axioms OR.BargainingGames.bkRubProfile
#print axioms OR.BargainingGames.exercise_130_2
#print axioms OR.BargainingGames.pieU
#print axioms OR.BargainingGames.continuous_pieU
#print axioms OR.BargainingGames.claim_7_4_l
#print axioms OR.BargainingGames.splitThePie_bkHyp
#print axioms OR.BargainingGames.exercise_130_2_splitThePie
#print axioms OR.BargainingGames.exercise_130_2_linear
#print axioms OR.BargainingGames.claim_7_4_l_printed_false
#print axioms OR.BargainingGames.bkEq130_isStationary
#print axioms OR.BargainingGames.claim_7_4_m
#print axioms OR.BargainingGames.claim_7_4_m_instance
#print axioms OR.BargainingGames.trounds
#print axioms OR.BargainingGames.trounds_nil
#print axioms OR.BargainingGames.trounds_cons_false
#print axioms OR.BargainingGames.trounds_cons_true
#print axioms OR.BargainingGames.trounds_concat_false
#print axioms OR.BargainingGames.trounds_concat_true
#print axioms OR.BargainingGames.tstep
#print axioms OR.BargainingGames.tfold
#print axioms OR.BargainingGames.tstep_none
#print axioms OR.BargainingGames.foldl_tstep_none
#print axioms OR.BargainingGames.tfold_append
#print axioms OR.BargainingGames.foldl_tstep_trounds
#print axioms OR.BargainingGames.tfold_trounds
#print axioms OR.BargainingGames.tfold_propose
#print axioms OR.BargainingGames.tfold_first
#print axioms OR.BargainingGames.tfold_agree
#print axioms OR.BargainingGames.threeHist_cases
#print axioms OR.BargainingGames.per3
#print axioms OR.BargainingGames.per3_succ
#print axioms OR.BargainingGames.per3_add_two
#print axioms OR.BargainingGames.per3_add_three
#print axioms OR.BargainingGames.per3_val
#print axioms OR.BargainingGames.threeForm
#print axioms OR.BargainingGames.mem_threeForm_H
#print axioms OR.BargainingGames.trounds_mem
#print axioms OR.BargainingGames.trounds_propose_mem
#print axioms OR.BargainingGames.trounds_first_mem
#print axioms OR.BargainingGames.trounds_agree_mem
#print axioms OR.BargainingGames.trounds_reject1_mem
#print axioms OR.BargainingGames.trounds_reject2_mem
#print axioms OR.BargainingGames.threeForm_player_rounds
#print axioms OR.BargainingGames.threeForm_player_propose
#print axioms OR.BargainingGames.threeForm_player_first
#print axioms OR.BargainingGames.isNonterminal_trounds
#print axioms OR.BargainingGames.isNonterminal_tpropose
#print axioms OR.BargainingGames.isNonterminal_tfirst
#print axioms OR.BargainingGames.isFiniteTerminal_tagree
#print axioms OR.BargainingGames.threeForm_actionSet_rounds
#print axioms OR.BargainingGames.threeForm_actionSet_propose
#print axioms OR.BargainingGames.threeForm_actionSet_first
#print axioms OR.BargainingGames.threeForm_isNonterminal_cases
#print axioms OR.BargainingGames.threeForm_isFiniteTerminal_cases
#print axioms OR.BargainingGames.tperiod
#print axioms OR.BargainingGames.threeOutcome
#print axioms OR.BargainingGames.threeOutcome_agree
#print axioms OR.BargainingGames.threeOutcome_inr
#print axioms OR.BargainingGames.threeGame
#print axioms OR.BargainingGames.tcell
#print axioms OR.BargainingGames.tcell_congr
#print axioms OR.BargainingGames.tcell_agree
#print axioms OR.BargainingGames.tcell_reject1
#print axioms OR.BargainingGames.tcell_reject2
#print axioms OR.BargainingGames.tcell_rounds_eq
#print axioms OR.BargainingGames.tcell_propose_cases
#print axioms OR.BargainingGames.tcell_first_cases
#print axioms OR.BargainingGames.isRej
#print axioms OR.BargainingGames.countP_isRej_trounds
#print axioms OR.BargainingGames.le_of_tcell_rounds
#print axioms OR.BargainingGames.tAfter2
#print axioms OR.BargainingGames.tAfter1
#print axioms OR.BargainingGames.tcell_first_of_acts
#print axioms OR.BargainingGames.tcell_propose_of_acts
#print axioms OR.BargainingGames.three_isSubgamePerfect_of_cells
#print axioms OR.BargainingGames.three_spe_propose
#print axioms OR.BargainingGames.three_spe_first
#print axioms OR.BargainingGames.three_spe_second
#print axioms OR.BargainingGames.tdecode
#print axioms OR.BargainingGames.tdecode_trounds_append
#print axioms OR.BargainingGames.tdecode_trounds
#print axioms OR.BargainingGames.tdecode_propose
#print axioms OR.BargainingGames.tdecode_first
#print axioms OR.BargainingGames.tChoice
#print axioms OR.BargainingGames.tChoice_rounds
#print axioms OR.BargainingGames.tChoice_propose
#print axioms OR.BargainingGames.tChoice_first
#print axioms OR.BargainingGames.tChoice_mem
#print axioms OR.BargainingGames.tProfile
#print axioms OR.BargainingGames.tProfile_act_rounds
#print axioms OR.BargainingGames.tProfile_act_propose
#print axioms OR.BargainingGames.tProfile_act_first
#print axioms OR.BargainingGames.tProfile_cell_of_accept
#print axioms OR.BargainingGames.Pie3
#print axioms OR.BargainingGames.Pie3.nonneg
#print axioms OR.BargainingGames.Pie3.sum_eq
#print axioms OR.BargainingGames.Pie3.rot_sum
#print axioms OR.BargainingGames.Pie3.le_one
#print axioms OR.BargainingGames.tVal
#print axioms OR.BargainingGames.tVal_none
#print axioms OR.BargainingGames.tVal_some
#print axioms OR.BargainingGames.tVal_nonneg
#print axioms OR.BargainingGames.threePieGame
#print axioms OR.BargainingGames.threePieGame_pref
#print axioms OR.BargainingGames.threePieGame_infiniteHistoriesWorst
#print axioms OR.BargainingGames.threePieGame_oneDeviation
#print axioms OR.BargainingGames.def_7_4_n
#print axioms OR.BargainingGames.unitPie
#print axioms OR.BargainingGames.unitPie_self
#print axioms OR.BargainingGames.unitPie_ne
#print axioms OR.BargainingGames.fin3_cases
#print axioms OR.BargainingGames.fin3_ne
#print axioms OR.BargainingGames.fin3_add
#print axioms OR.BargainingGames.fin3_cover
#print axioms OR.BargainingGames.thrR1
#print axioms OR.BargainingGames.thrR2
#print axioms OR.BargainingGames.thrProfile
#print axioms OR.BargainingGames.thrR1_eq_true
#print axioms OR.BargainingGames.thrProfile_cell
#print axioms OR.BargainingGames.thrProfile_isSubgamePerfect
#print axioms OR.BargainingGames.devLo
#print axioms OR.BargainingGames.devHi
#print axioms OR.BargainingGames.devLo_devHi
#print axioms OR.BargainingGames.devLo_add_devHi
#print axioms OR.BargainingGames.devTarget
#print axioms OR.BargainingGames.claim_7_4_p_exists
#print axioms OR.BargainingGames.fsTrans
#print axioms OR.BargainingGames.fsFold
#print axioms OR.BargainingGames.fsState
#print axioms OR.BargainingGames.fsPost
#print axioms OR.BargainingGames.fsFold_concat
#print axioms OR.BargainingGames.fsFold_snd
#print axioms OR.BargainingGames.fsState_concat
#print axioms OR.BargainingGames.fsTrans_self
#print axioms OR.BargainingGames.fsState_nil
#print axioms OR.BargainingGames.fsProfile
#print axioms OR.BargainingGames.fsProfile_cell
#print axioms OR.BargainingGames.claim_7_4_p
#print axioms OR.BargainingGames.claim_7_4_o
#print axioms OR.BargainingGames.claim_7_4_o_not_unique
#print axioms OR.BargainingGames.claim_7_4_q
#print axioms OR.BargainingGames.fsProfile_not_isSubgamePerfect
#print axioms OR.BargainingGames.IsStatData
#print axioms OR.BargainingGames.IsStationary3
#print axioms OR.BargainingGames.statAcc
#print axioms OR.BargainingGames.statCell
#print axioms OR.BargainingGames.stat_step
#print axioms OR.BargainingGames.stat_none
#print axioms OR.BargainingGames.stat_cell
#print axioms OR.BargainingGames.statCell_period
#print axioms OR.BargainingGames.statCell_succ_of_false
#print axioms OR.BargainingGames.tVal_sum_le
#print axioms OR.BargainingGames.rotVec
#print axioms OR.BargainingGames.rotVec_self
#print axioms OR.BargainingGames.rotVec_succ
#print axioms OR.BargainingGames.rotVec_succ_succ
#print axioms OR.BargainingGames.sum_fin3_rot
#print axioms OR.BargainingGames.rotVec_mem
#print axioms OR.BargainingGames.pie3Of
#print axioms OR.BargainingGames.pie3Of_val
#print axioms OR.BargainingGames.statProp
#print axioms OR.BargainingGames.statProp_val
#print axioms OR.BargainingGames.statProp_self
#print axioms OR.BargainingGames.statProp_succ
#print axioms OR.BargainingGames.statProp_succ_succ
#print axioms OR.BargainingGames.statProp_zero
#print axioms OR.BargainingGames.statProp_next_succ
#print axioms OR.BargainingGames.statProp_next_prev
#print axioms OR.BargainingGames.stat_star
#print axioms OR.BargainingGames.stat_all_acc
#print axioms OR.BargainingGames.stat_eqs
#print axioms OR.BargainingGames.stat_proposals
#print axioms OR.BargainingGames.exercise_131_1_proposals
#print axioms OR.BargainingGames.exercise_131_1
#print axioms OR.BargainingGames.statA1
#print axioms OR.BargainingGames.statA2
#print axioms OR.BargainingGames.statProfile
#print axioms OR.BargainingGames.statProfile_isStationary
#print axioms OR.BargainingGames.statProfile_cell
#print axioms OR.BargainingGames.statProfile_isSubgamePerfect
#print axioms OR.BargainingGames.exercise_131_1_exists
#print axioms OR.BargainingGames.exercise_131_1_printed_false
#print axioms OR.BargainingGames.IsFullyStationary
#print axioms OR.BargainingGames.IsFullyStationary.shift
#print axioms OR.BargainingGames.IsFullyStationary.stationary_succ
#print axioms OR.BargainingGames.IsFullyStationary.stationary_same
#print axioms OR.BargainingGames.frCexShift
#print axioms OR.BargainingGames.frCexVal
#print axioms OR.BargainingGames.frCexPref
#print axioms OR.BargainingGames.frCexPref_none_right
#print axioms OR.BargainingGames.frCexVal_continuous
#print axioms OR.BargainingGames.frCexPref_isBargainingPref
#print axioms OR.BargainingGames.frCexOne
#print axioms OR.BargainingGames.frCexTwo
#print axioms OR.BargainingGames.frCexPref_one_one_two_two
#print axioms OR.BargainingGames.frCexPref_not_two_one_one_zero
#print axioms OR.BargainingGames.frCexPref_not_isFullyStationary
#print axioms OR.BargainingGames.frCexPref_not_isDiscountedRep
#print axioms OR.BargainingGames.claim_7_2_f_printed_false
#print axioms OR.BargainingGames.IsBargainingPref.pref_congr
#print axioms OR.BargainingGames.IsBargainingPref.pref_add
#print axioms OR.BargainingGames.IsBargainingPref.indifferent_disagreement_of_zero
#print axioms OR.BargainingGames.IsBargainingPref.isSeqClosed_pref_left
#print axioms OR.BargainingGames.IsBargainingPref.isSeqClosed_pref_right
#print axioms OR.BargainingGames.IsBargainingPref.isClosed_pref_left
#print axioms OR.BargainingGames.IsBargainingPref.isClosed_pref_right
#print axioms OR.BargainingGames.IsBargainingPref.exists_indifferent_of_between
#print axioms OR.BargainingGames.IsBargainingPref.exists_delayed_equiv_of_pref
#print axioms OR.BargainingGames.IsBargainingPref.exists_delayed_equiv
#print axioms OR.BargainingGames.IsBargainingPref.delayed_equiv_propagate
#print axioms OR.BargainingGames.IsBargainingPref.pref_delayed_equiv_iff
#print axioms OR.BargainingGames.IsBargainingPref.pref_iterate_iff
#print axioms OR.BargainingGames.IsBargainingPref.indifferent_iterate
#print axioms OR.BargainingGames.IsBargainingPref.pref_iff_iterate
#print axioms OR.BargainingGames.isFullyStationary_of_indifferent_disagreement
#print axioms OR.BargainingGames.IsFullyStationary.indifferent_shift
#print axioms OR.BargainingGames.frLevel
#print axioms OR.BargainingGames.frLevel_lo
#print axioms OR.BargainingGames.frLevel_hi
#print axioms OR.BargainingGames.frLevel_le_frLevel_iff
#print axioms OR.BargainingGames.frLevel_inv
#print axioms OR.BargainingGames.exists_pow_mul_eq_pow_mul
#print axioms OR.BargainingGames.IsBargainingPref.not_strict_of_forall_pref
#print axioms OR.BargainingGames.IsBargainingPref.lt_of_fundamental
#print axioms OR.BargainingGames.IsBargainingPref.pref_iff_frLevel
#print axioms OR.BargainingGames.IsBargainingPref.continuous_of_isDiscountedRepD
#print axioms OR.BargainingGames.IsBargainingPref.exists_isDiscountedRepD_of_fundamental
#print axioms OR.BargainingGames.IsBargainingPref.exists_time_zero_utility
#print axioms OR.BargainingGames.IsBargainingPref.exists_isDiscountedRepD_of_zero
#print axioms OR.BargainingGames.IsBargainingPref.exists_isDiscountedRepD_of_strict
#print axioms OR.BargainingGames.exists_isDiscountedRepD_of_isFullyStationary
#print axioms OR.BargainingGames.claim_7_2_f_of_isFullyStationary
#print axioms OR.BargainingGames.claim_7_2_f_corrected
#print axioms OR.BargainingGames.claim_7_2_f_corrected_euclidean
#print axioms OR.BargainingGames.claim_7_2_f_of_isFullyStationary_euclidean
#print axioms OR.BargainingGames.exists_commonRep_of_indifferent_disagreement
#print axioms OR.BargainingGames.AssumptionA2.exists_indifferent_disagreement
#print axioms OR.BargainingGames.exists_commonRep_of_assumptionA2
#print axioms OR.BargainingGames.exists_rubinsteinHyp_of_assumptions
#print axioms OR.BargainingGames.proposition_122_1_of_topology
#print axioms OR.BargainingGames.claim_7_3_s_of_topology
#print axioms OR.BargainingGames.compactSpace_pie
#print axioms OR.BargainingGames.connectedSpace_pie
#print axioms OR.BargainingGames.example_120_1_exists
#print axioms OR.BargainingGames.example_120_1_eq
#print axioms OR.BargainingGames.example_120_1_game
#print axioms OR.BargainingGames.splitThePie_exists_rubinsteinHyp
#print axioms OR.BargainingGames.splitThePie_spe_iff_of_isSplitThePiePref
