/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORBargainingGames.SplitThePie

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
