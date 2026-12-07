/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORBargainingGames.OneDeviation
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.IntermediateValue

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
