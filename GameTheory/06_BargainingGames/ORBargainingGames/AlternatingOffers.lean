/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectInformation.ExtensiveGame
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.PathConnected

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
