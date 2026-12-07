/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORBargainingGames.AlternatingOffers
import ORPerfectInformation.SubgamePerfect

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
