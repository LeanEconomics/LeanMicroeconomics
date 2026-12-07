/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORSequentialEquilibrium.Examples

/-!
# Example 223.1 and Example 225.2, Selten's horse (O&R §12.2, pp. 223-226)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.2.

* **Example 225.2** (Selten's horse, Figure 225.1, `horseForm`): `example_225_2` (the Nash
  equilibria are exactly the two types: `β₁(D) = 1`, `β₂(c) ≥ 1/3`, `β₃(L) = 1`; and
  `β₁(C) = 1`, `β₂(c) = 1`, `β₃(R) ≥ 3/4`), `example_225_2_type1` (no assessment with
  `β₂(c) ≥ 1/3`, `β₃(L) = 1` is sequentially rational: player 2's singleton information set),
  `example_225_2_type2` (every equilibrium of the second type with `μ(I)(D) = 1/3` is a
  sequential equilibrium; consistency through the corrected sequence `horseSeq`).
* **Example 223.1** (Figure 224.1, `fig224Form`, chance move `A`/`B`): `example_223_1` (with
  `β₁ = β₃ = Out` player 2's information set is unreached; Bayes beliefs giving positive
  probability to `(A, C)` and `(B, C)` need `β₁(C), β₃(C) > 0`; `O(β, μ | I)` uses `β₃` after
  `(A, C)`; the three information sets are unordered).

## Departures

* `example_225_2_printed_false`: the printed sequence `β₂ᵉ(C)(c) = 2ε/(1 - ε)` does not converge
  to a second-type equilibrium (`β₂(c) = 1`); the tremble belongs to `d`, as on p. 252
  (`horseSeq`, with `ε ≤ 1/4` so that `2ε/(1 - ε) < 1`).
* Figure 224.1 is a game form without payoffs: `example_223_1` holds for every payoff `u`.
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation Function Filter Topology

/-! ### Selten's horse (Figure 225.1)

Player 1 (`0`) chooses `C = 0` or `D = 1`; after `C` player 2 (`1`) chooses `c = 0` (ending
the game) or `d = 1`; player 3 (`2`), at the information set `{D, (C, d)}`, chooses `L = 0` or
`R = 1`. -/

/-- The histories of Selten's horse. -/
def horseHist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [0, 1, 0], [0, 1, 1]]

/-- Player 1 moves at the start, player 2 after `C`, player 3 after `D` and `(C, d)`. -/
def horsePlayer : List (Fin 2) → Fin 3
  | [0] => 1
  | [1] => 2
  | [0, 1] => 2
  | _ => 0

/-- The histories and player function of Selten's horse (no chance moves). -/
noncomputable abbrev horseBase : ChanceGameForm (Fin 3) (Fin 2) :=
  ofListNoChance horseHist (by decide) (by decide) horsePlayer

/-- The information sets: `{∅}`, `{C}` and `I = {D, (C, d)}`. -/
def horseInfo : List (Fin 2) → List (List (Fin 2))
  | [] => [[]]
  | [0] => [[0]]
  | [1] => [[1], [0, 1]]
  | [0, 1] => [[1], [0, 1]]
  | _ => []

/-- **Figure 225.1** (O&R, p. 225, = Figure 252.1): the game form of Selten's horse. -/
noncomputable abbrev horseForm : ImperfectGameForm (Fin 3) (Fin 2) :=
  ofLists horseBase horseHist (fun h => some (horsePlayer h)) (fun _ => Iff.rfl)
    (fun _ => rfl) horseInfo (by decide)

/-- The payoffs of Selten's horse: `(C, c)` `(1, 1, 1)`, `(D, L)` `(3, 3, 2)`, `(D, R)`
`(0, 0, 0)`, `(C, d, L)` `(4, 4, 0)`, `(C, d, R)` `(0, 0, 1)`. -/
def horseW : List (Fin 2) → Fin 3 → ℝ
  | [0, 0] => fun _ => 1
  | [1, 0] => fun i => if i = 2 then 2 else 3
  | [0, 1, 0] => fun i => if i = 2 then 0 else 4
  | [0, 1, 1] => fun i => if i = 2 then 1 else 0
  | _ => fun _ => 0

/-- The payoff functions of Selten's horse. -/
def horsePay : Fin 3 → horseForm.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => horseW l i) (fun _ => 0) z.1

theorem horse_mem_H {h : List (Fin 2)} : h ∈ horseForm.base.form.H ↔ h ∈ horseHist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem horse_finite : horseForm.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite horseHist (by decide) (by decide) _)

theorem horse_movesAt_iff {i : Fin 3} {h : List (Fin 2)} :
    MovesAt horseForm.base i h ↔
      (h = [] ∧ i = 0) ∨ (h = [0] ∧ i = 1) ∨ ((h = [1] ∨ h = [0, 1]) ∧ i = 2) := by
  rw [movesAt_iff_list (L := horseHist) (P := fun h => some (horsePlayer h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) <;> decide

theorem horse_hm0 : MovesAt horseForm.base 0 [] := horse_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem horse_hm1 : MovesAt horseForm.base 1 [0] :=
  horse_movesAt_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem horse_hmD : MovesAt horseForm.base 2 [1] :=
  horse_movesAt_iff.mpr (Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩))

theorem horse_hmCd : MovesAt horseForm.base 2 [0, 1] :=
  horse_movesAt_iff.mpr (Or.inr (Or.inr ⟨Or.inr rfl, rfl⟩))

theorem horse_h0 : horseForm.base.form.IsNonterminal [] := horse_hm0.1

/-- Player 1's information set `{∅}`. -/
noncomputable abbrev horseS0 : horseForm.InfoSet 0 := horseForm.infoOf horse_hm0

/-- Player 2's (singleton) information set `{C}`. -/
noncomputable abbrev horseS1 : horseForm.InfoSet 1 := horseForm.infoOf horse_hm1

/-- Player 3's information set `I = {D, (C, d)}`. -/
noncomputable abbrev horseS2 : horseForm.InfoSet 2 := horseForm.infoOf horse_hmD

theorem horse_infoOfCd : horseForm.infoOf horse_hmCd = horseS2 := Subtype.ext rfl

theorem horse_infoSet0 (S : horseForm.InfoSet 0) : S = horseS0 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases horse_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
  · rfl
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

theorem horse_infoSet1 (S : horseForm.InfoSet 1) : S = horseS1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases horse_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨rfl, -⟩ | ⟨-, h1⟩
  · exact absurd h1 (by decide)
  · rfl
  · exact absurd h1 (by decide)

theorem horse_infoSet2 (S : horseForm.InfoSet 2) : S = horseS2 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases horse_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨rfl | rfl, -⟩
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · rfl
  · exact Subtype.ext rfl

theorem horse_S0_eq : horseS0.1 = {[]} := by
  ext h
  change h ∈ horseInfo [] ↔ _
  simp [horseInfo]

theorem horse_S1_eq : horseS1.1 = {[0]} := by
  ext h
  change h ∈ horseInfo [0] ↔ _
  simp [horseInfo]

theorem horse_mem_S2 {h : List (Fin 2)} : h ∈ horseS2.1 ↔ h = [1] ∨ h = [0, 1] := by
  change h ∈ horseInfo [1] ↔ _
  simp [horseInfo]

theorem horse_infoFinset1 : infoFinset horseForm horse_finite horseS1.1 = {[0]} := by
  ext h
  rw [mem_infoFinset, horse_S1_eq]
  simp

theorem horse_infoFinset2 : infoFinset horseForm horse_finite horseS2.1 = {[1], [0, 1]} := by
  ext h
  rw [mem_infoFinset, horse_mem_S2]
  simp

theorem horse_terminal_iff {z : List (Fin 2)} :
    horseForm.base.form.IsFiniteTerminal z ↔
      z = [0, 0] ∨ z = [1, 0] ∨ z = [1, 1] ∨ z = [0, 1, 0] ∨ z = [0, 1, 1] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [horse_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ horseHist, (∀ a : Fin 2, z ++ [a] ∉ horseHist) →
        z = [0, 0] ∨ z = [1, 0] ∨ z = [1, 1] ∨ z = [0, 1, 0] ∨ z = [0, 1, 1] := by decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide

theorem horse_termSet : horseForm.termSet horse_finite =
    {[0, 0], [1, 0], [1, 1], [0, 1, 0], [0, 1, 1]} := by
  ext z
  rw [ImperfectGameForm.mem_termSet, horse_terminal_iff]
  simp

theorem horse_actionsAt {j : Fin 3} (S : horseForm.InfoSet j) (a : Fin 2) :
    a ∈ horseForm.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rw [horseForm.actionsAt_info hm, ExtensiveGameForm.mem_actionSet, horse_mem_H]
  rcases horse_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl | rfl, -⟩ <;>
    · revert a
      decide

theorem horse_liftPayoff (i : Fin 3) {z : List (Fin 2)}
    (hz : horseForm.base.form.IsFiniteTerminal z) :
    horseForm.base.liftPayoff (horsePay i) z = horseW z i := by
  simp only [ChanceGameForm.liftPayoff, hz, ↓reduceDIte, horsePay, Sum.elim_inl]

theorem horse_beh_sum {j : Fin 3} {β : horseForm.InfoSet j → Fin 2 → ℝ}
    (hβ : horseForm.IsBehavioral j β) (S : horseForm.InfoSet j) : β S 0 + β S 1 = 1 := by
  have h := (hβ S).2.2
  rwa [Fin.sum_univ_two] at h

/-- The outcome of a behavioral profile in Selten's horse. -/
theorem horse_bo (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ) :
    horseForm.behavOutcome horse_finite horse_h0 horsePay β [0] = β 0 horseS0 0 ∧
    horseForm.behavOutcome horse_finite horse_h0 horsePay β [1] = β 0 horseS0 1 ∧
    (∀ x, horseForm.behavOutcome horse_finite horse_h0 horsePay β [0, x] =
      β 0 horseS0 0 * β 1 horseS1 x) ∧
    (∀ x, horseForm.behavOutcome horse_finite horse_h0 horsePay β [1, x] =
      β 0 horseS0 1 * β 2 horseS2 x) ∧
    ∀ x, horseForm.behavOutcome horse_finite horse_h0 horsePay β [0, 1, x] =
      β 0 horseS0 0 * β 1 horseS1 1 * β 2 horseS2 x := by
  have e1 : ∀ a, horseForm.behavOutcome horse_finite horse_h0 horsePay β [a] =
      β 0 horseS0 a := fun a => by
    have e := horseForm.behavOutcome_append_movesAt horse_finite horse_h0 horsePay β horse_hm0 a
    simpa only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
      ImperfectGameForm.behavAt] using e
  have e2 : ∀ x, horseForm.behavOutcome horse_finite horse_h0 horsePay β [0, x] =
      β 0 horseS0 0 * β 1 horseS1 x := fun x => by
    have e := horseForm.behavOutcome_append_movesAt horse_finite horse_h0 horsePay β horse_hm1 x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, e1]
  refine ⟨e1 0, e1 1, e2, fun x => ?_, fun x => ?_⟩
  · have e := horseForm.behavOutcome_append_movesAt horse_finite horse_h0 horsePay β horse_hmD x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, e1]
  · have e := horseForm.behavOutcome_append_movesAt horse_finite horse_h0 horsePay β
      horse_hmCd x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
      horse_infoOfCd] at e
    rw [e, e2]

/-- Player `i`'s payoff after `(C, d)` (player 3's choice). -/
noncomputable def horseCd (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ) (i : Fin 3) : ℝ :=
  β 2 horseS2 0 * horseW [0, 1, 0] i + β 2 horseS2 1 * horseW [0, 1, 1] i

/-- Player `i`'s payoff after `D` (player 3's choice). -/
noncomputable def horseD (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ) (i : Fin 3) : ℝ :=
  β 2 horseS2 0 * horseW [1, 0] i + β 2 horseS2 1 * horseW [1, 1] i

/-- Player `i`'s payoff after `C`. -/
noncomputable def horseC (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ) (i : Fin 3) : ℝ :=
  β 1 horseS1 0 * horseW [0, 0] i + β 1 horseS1 1 * horseCd β i

theorem horse_behavPayoff (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ) (i : Fin 3) :
    horseForm.behavPayoff horse_finite horse_h0 horsePay β i =
      β 0 horseS0 0 * horseC β i + β 0 horseS0 1 * horseD β i := by
  obtain ⟨-, -, b2, b3, b4⟩ := horse_bo β
  unfold ImperfectGameForm.behavPayoff horseC horseCd horseD
  rw [horse_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [horse_liftPayoff i (horse_terminal_iff.mpr (Or.inl rfl)),
    horse_liftPayoff i (horse_terminal_iff.mpr (Or.inr (Or.inl rfl))),
    horse_liftPayoff i (horse_terminal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))),
    horse_liftPayoff i (horse_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    horse_liftPayoff i (horse_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
    b2, b3, b3, b4, b4]
  ring

/-- The expected payoff conditional on player 2's information set `{C}`. -/
theorem horse_cond1 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    (μ : (j : Fin 3) → horseForm.InfoSet j → List (Fin 2) → ℝ) (i : Fin 3) :
    condExpPayoff horseForm horse_finite horse_h0 horsePay β μ horseS1 i =
      μ 1 horseS1 [0] * horseC β i := by
  have p1 : ∀ x, pathProb horseForm horse_finite horse_h0 horsePay β [0] [0, x] =
      β 1 horseS1 x := fun x => by
    have e := pathProb_append_movesAt horseForm horse_finite horse_h0 horsePay β
      (List.prefix_refl [0]) horse_hm1 x
    simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt] using e
  have p2 : ∀ x, pathProb horseForm horse_finite horse_h0 horsePay β [0] [0, 1, x] =
      β 1 horseS1 1 * β 2 horseS2 x := fun x => by
    have e := pathProb_append_movesAt horseForm horse_finite horse_h0 horsePay β
      (h := [0]) (by decide) horse_hmCd x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
      horse_infoOfCd] at e
    rw [e, p1]
  have hc : ∀ z, condOutcome horseForm horse_finite horse_h0 horsePay β μ horseS1 z =
      if [0] <+: z then μ 1 horseS1 [0] *
        pathProb horseForm horse_finite horse_h0 horsePay β [0] z else 0 := by
    intro z
    unfold condOutcome
    rw [horse_infoFinset1, Finset.sum_singleton]
  unfold condExpPayoff horseC horseCd
  rw [horse_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [hc]
  have d1 : ([0] : List (Fin 2)) <+: [0, 0] := by decide
  have d2 : ¬ ([0] : List (Fin 2)) <+: [1, 0] := by decide
  have d3 : ¬ ([0] : List (Fin 2)) <+: [1, 1] := by decide
  have d4 : ([0] : List (Fin 2)) <+: [0, 1, 0] := by decide
  have d5 : ([0] : List (Fin 2)) <+: [0, 1, 1] := by decide
  simp only [d1, d2, d3, d4, d5, ↓reduceIte, p1, p2]
  rw [horse_liftPayoff i (horse_terminal_iff.mpr (Or.inl rfl)),
    horse_liftPayoff i (horse_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    horse_liftPayoff i (horse_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]
  ring

/-- The expected payoff conditional on player 3's information set `I = {D, (C, d)}`. -/
theorem horse_cond2 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    (μ : (j : Fin 3) → horseForm.InfoSet j → List (Fin 2) → ℝ) (i : Fin 3) :
    condExpPayoff horseForm horse_finite horse_h0 horsePay β μ horseS2 i =
      μ 2 horseS2 [1] * horseD β i + μ 2 horseS2 [0, 1] * horseCd β i := by
  have pD : ∀ x, pathProb horseForm horse_finite horse_h0 horsePay β [1] [1, x] =
      β 2 horseS2 x := fun x => by
    have e := pathProb_append_movesAt horseForm horse_finite horse_h0 horsePay β
      (List.prefix_refl [1]) horse_hmD x
    simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt] using e
  have pCd : ∀ x, pathProb horseForm horse_finite horse_h0 horsePay β [0, 1] [0, 1, x] =
      β 2 horseS2 x := fun x => by
    have e := pathProb_append_movesAt horseForm horse_finite horse_h0 horsePay β
      (List.prefix_refl [0, 1]) horse_hmCd x
    simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt, horse_infoOfCd] using e
  have hc : ∀ z, condOutcome horseForm horse_finite horse_h0 horsePay β μ horseS2 z =
      (if [1] <+: z then μ 2 horseS2 [1] *
          pathProb horseForm horse_finite horse_h0 horsePay β [1] z else 0) +
        (if [0, 1] <+: z then μ 2 horseS2 [0, 1] *
          pathProb horseForm horse_finite horse_h0 horsePay β [0, 1] z else 0) := by
    intro z
    unfold condOutcome
    rw [horse_infoFinset2, Finset.sum_pair (by decide)]
  unfold condExpPayoff horseD horseCd
  rw [horse_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [hc]
  have d1 : ¬ ([1] : List (Fin 2)) <+: [0, 0] := by decide
  have d2 : ¬ ([0, 1] : List (Fin 2)) <+: [0, 0] := by decide
  have d3 : ([1] : List (Fin 2)) <+: [1, 0] := by decide
  have d4 : ¬ ([0, 1] : List (Fin 2)) <+: [1, 0] := by decide
  have d5 : ([1] : List (Fin 2)) <+: [1, 1] := by decide
  have d6 : ¬ ([0, 1] : List (Fin 2)) <+: [1, 1] := by decide
  have d7 : ¬ ([1] : List (Fin 2)) <+: [0, 1, 0] := by decide
  have d8 : ([0, 1] : List (Fin 2)) <+: [0, 1, 0] := by decide
  have d9 : ¬ ([1] : List (Fin 2)) <+: [0, 1, 1] := by decide
  have d10 : ([0, 1] : List (Fin 2)) <+: [0, 1, 1] := by decide
  simp only [d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, ↓reduceIte, pD, pCd]
  rw [horse_liftPayoff i (horse_terminal_iff.mpr (Or.inr (Or.inl rfl))),
    horse_liftPayoff i (horse_terminal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))),
    horse_liftPayoff i (horse_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    horse_liftPayoff i (horse_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]
  ring

/-- Bayes' rule at `I`: `μ(D) = β₁(D) / (β₁(D) + β₁(C) β₂(d))`. -/
theorem horse_bayesD (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ) :
    bayesBeliefs horseForm horse_finite horse_h0 horsePay β 2 horseS2 [1] =
      β 0 horseS0 1 / (β 0 horseS0 1 + β 0 horseS0 0 * β 1 horseS1 1) := by
  obtain ⟨-, b1, b2, -, -⟩ := horse_bo β
  simp only [bayesBeliefs, horse_infoFinset2]
  rw [Finset.sum_pair (by decide), b1, b2]

/-- Bayes' rule at `I`: `μ(C, d) = β₁(C) β₂(d) / (β₁(D) + β₁(C) β₂(d))`. -/
theorem horse_bayesCd (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ) :
    bayesBeliefs horseForm horse_finite horse_h0 horsePay β 2 horseS2 [0, 1] =
      β 0 horseS0 0 * β 1 horseS1 1 / (β 0 horseS0 1 + β 0 horseS0 0 * β 1 horseS1 1) := by
  obtain ⟨-, b1, b2, -, -⟩ := horse_bo β
  simp only [bayesBeliefs, horse_infoFinset2]
  rw [Finset.sum_pair (by decide), b1, b2]

/-- Bayes' rule at `{C}`. -/
theorem horse_bayes1 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    (hC : β 0 horseS0 0 ≠ 0) :
    bayesBeliefs horseForm horse_finite horse_h0 horsePay β 1 horseS1 [0] = 1 := by
  obtain ⟨b0, -, -, -, -⟩ := horse_bo β
  simp only [bayesBeliefs, horse_infoFinset1, Finset.sum_singleton, b0]
  exact div_self hC

/-- The pure behavioral strategy taking the action `a`. -/
def horsePure {j : Fin 3} (a : Fin 2) : horseForm.InfoSet j → Fin 2 → ℝ :=
  fun _ b => if b = a then 1 else 0

theorem horsePure_isBehavioral {j : Fin 3} (a : Fin 2) :
    horseForm.IsBehavioral j (horsePure a) := by
  intro S
  refine ⟨fun b => ?_, fun b hb => absurd (horse_actionsAt S b) hb, ?_⟩
  · unfold horsePure
    split_ifs <;> norm_num
  · simp [horsePure]

/-! #### Deviations -/

theorem horse_two_le {x0 x1 a b P : ℝ} (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (hs : x0 + x1 = 1)
    (ha : a ≤ P) (hb : b ≤ P) : x0 * a + x1 * b ≤ P := by
  have e0 := mul_le_mul_of_nonneg_left ha h0
  have e1 := mul_le_mul_of_nonneg_left hb h1
  have e : P = (x0 + x1) * P := by rw [hs, one_mul]
  linarith

theorem horse_u01 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    (β' : horseForm.InfoSet 0 → Fin 2 → ℝ) : update β 0 β' 1 = β 1 :=
  update_of_ne (by decide) _ _

theorem horse_u02 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    (β' : horseForm.InfoSet 0 → Fin 2 → ℝ) : update β 0 β' 2 = β 2 :=
  update_of_ne (by decide) _ _

theorem horse_u10 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    (β' : horseForm.InfoSet 1 → Fin 2 → ℝ) : update β 1 β' 0 = β 0 :=
  update_of_ne (by decide) _ _

theorem horse_u12 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    (β' : horseForm.InfoSet 1 → Fin 2 → ℝ) : update β 1 β' 2 = β 2 :=
  update_of_ne (by decide) _ _

theorem horse_u20 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    (β' : horseForm.InfoSet 2 → Fin 2 → ℝ) : update β 2 β' 0 = β 0 :=
  update_of_ne (by decide) _ _

theorem horse_u21 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    (β' : horseForm.InfoSet 2 → Fin 2 → ℝ) : update β 2 β' 1 = β 1 :=
  update_of_ne (by decide) _ _

/-- A deviation of player 1. -/
theorem horse_upd0 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    (β' : horseForm.InfoSet 0 → Fin 2 → ℝ) (i : Fin 3) :
    horseForm.behavPayoff horse_finite horse_h0 horsePay (update β 0 β') i =
      β' horseS0 0 * horseC β i + β' horseS0 1 * horseD β i := by
  rw [horse_behavPayoff]
  simp only [horseC, horseCd, horseD, update_self, horse_u01, horse_u02]

/-- A deviation of player 2. -/
theorem horse_upd1 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    {β' : horseForm.InfoSet 1 → Fin 2 → ℝ} (hβ' : horseForm.IsBehavioral 1 β') (i : Fin 3) :
    horseForm.behavPayoff horse_finite horse_h0 horsePay (update β 1 β') i =
      β' horseS1 0 * (β 0 horseS0 0 * horseW [0, 0] i + β 0 horseS0 1 * horseD β i) +
        β' horseS1 1 * (β 0 horseS0 0 * horseCd β i + β 0 horseS0 1 * horseD β i) := by
  have hs := horse_beh_sum hβ' horseS1
  rw [horse_behavPayoff]
  simp only [horseC, horseCd, horseD, update_self, horse_u10, horse_u12]
  linear_combination (-(β 0 horseS0 1 * (β 2 horseS2 0 * horseW [1, 0] i +
    β 2 horseS2 1 * horseW [1, 1] i))) * hs

/-- A deviation of player 3. -/
theorem horse_upd2 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    {β' : horseForm.InfoSet 2 → Fin 2 → ℝ} (hβ' : horseForm.IsBehavioral 2 β') (i : Fin 3) :
    horseForm.behavPayoff horse_finite horse_h0 horsePay (update β 2 β') i =
      β' horseS2 0 * (β 0 horseS0 0 * (β 1 horseS1 0 * horseW [0, 0] i +
          β 1 horseS1 1 * horseW [0, 1, 0] i) + β 0 horseS0 1 * horseW [1, 0] i) +
        β' horseS2 1 * (β 0 horseS0 0 * (β 1 horseS1 0 * horseW [0, 0] i +
          β 1 horseS1 1 * horseW [0, 1, 1] i) + β 0 horseS0 1 * horseW [1, 1] i) := by
  have hs := horse_beh_sum hβ' horseS2
  rw [horse_behavPayoff]
  simp only [horseC, horseCd, horseD, update_self, horse_u20, horse_u21]
  linear_combination (-(β 0 horseS0 0 * β 1 horseS1 0 * horseW [0, 0] i)) * hs

/-- **Nash equilibria of Selten's horse by pure deviations.** -/
theorem horse_isBehavNE_iff {β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ}
    (hβ : ∀ j, horseForm.IsBehavioral j (β j)) :
    horseForm.IsBehavNE horse_finite horse_h0 horsePay β ↔
      (horseC β 0 ≤ horseForm.behavPayoff horse_finite horse_h0 horsePay β 0 ∧
        horseD β 0 ≤ horseForm.behavPayoff horse_finite horse_h0 horsePay β 0) ∧
      (β 0 horseS0 0 * horseW [0, 0] 1 + β 0 horseS0 1 * horseD β 1 ≤
          horseForm.behavPayoff horse_finite horse_h0 horsePay β 1 ∧
        β 0 horseS0 0 * horseCd β 1 + β 0 horseS0 1 * horseD β 1 ≤
          horseForm.behavPayoff horse_finite horse_h0 horsePay β 1) ∧
      (β 0 horseS0 0 * (β 1 horseS1 0 * horseW [0, 0] 2 +
          β 1 horseS1 1 * horseW [0, 1, 0] 2) + β 0 horseS0 1 * horseW [1, 0] 2 ≤
          horseForm.behavPayoff horse_finite horse_h0 horsePay β 2 ∧
        β 0 horseS0 0 * (β 1 horseS1 0 * horseW [0, 0] 2 +
          β 1 horseS1 1 * horseW [0, 1, 1] 2) + β 0 horseS0 1 * horseW [1, 1] 2 ≤
          horseForm.behavPayoff horse_finite horse_h0 horsePay β 2) := by
  constructor
  · rintro ⟨-, h⟩
    have a0 := h 0 _ (horsePure_isBehavioral (j := 0) 0)
    have a1 := h 0 _ (horsePure_isBehavioral (j := 0) 1)
    have b0 := h 1 _ (horsePure_isBehavioral (j := 1) 0)
    have b1 := h 1 _ (horsePure_isBehavioral (j := 1) 1)
    have c0 := h 2 _ (horsePure_isBehavioral (j := 2) 0)
    have c1 := h 2 _ (horsePure_isBehavioral (j := 2) 1)
    rw [horse_upd0] at a0 a1
    rw [horse_upd1 β (horsePure_isBehavioral 0)] at b0
    rw [horse_upd1 β (horsePure_isBehavioral 1)] at b1
    rw [horse_upd2 β (horsePure_isBehavioral 0)] at c0
    rw [horse_upd2 β (horsePure_isBehavioral 1)] at c1
    simp only [horsePure, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, one_mul, zero_mul,
      add_zero, zero_add] at a0 a1 b0 b1 c0 c1
    exact ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩
  · rintro ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩
    refine ⟨hβ, fun i β' hβ' => ?_⟩
    have hs : ∀ S, β' S 0 + β' S 1 = 1 := horse_beh_sum hβ'
    have hn := fun S => (hβ' S).1
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · rw [horse_upd0]
      exact horse_two_le (hn _ 0) (hn _ 1) (hs _) a0 a1
    · rw [horse_upd1 β hβ']
      exact horse_two_le (hn _ 0) (hn _ 1) (hs _) b0 b1
    · rw [horse_upd2 β hβ']
      exact horse_two_le (hn _ 0) (hn _ 1) (hs _) c0 c1

/-- **Example 225.2** (O&R, p. 225), Selten's horse: the Nash equilibria are exactly the
profiles of the first type (`β₁(∅)(D) = 1`, `1/3 ≤ β₂(C)(c) ≤ 1`, `β₃(I)(L) = 1`) and of the
second type (`β₁(∅)(C) = 1`, `β₂(C)(c) = 1`, `3/4 ≤ β₃(I)(R) ≤ 1`). -/
theorem example_225_2 {β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ}
    (hβ : ∀ j, horseForm.IsBehavioral j (β j)) :
    horseForm.IsBehavNE horse_finite horse_h0 horsePay β ↔
      (β 0 horseS0 1 = 1 ∧ 1 / 3 ≤ β 1 horseS1 0 ∧ β 2 horseS2 0 = 1) ∨
      (β 0 horseS0 0 = 1 ∧ β 1 horseS1 0 = 1 ∧ 3 / 4 ≤ β 2 horseS2 1) := by
  rw [horse_isBehavNE_iff hβ, horse_behavPayoff, horse_behavPayoff, horse_behavPayoff]
  have s0 := horse_beh_sum (hβ 0) horseS0
  have s1 := horse_beh_sum (hβ 1) horseS1
  have s2 := horse_beh_sum (hβ 2) horseS2
  have n0 := (hβ 0 horseS0).1
  have n1 := (hβ 1 horseS1).1
  have n2 := (hβ 2 horseS2).1
  have hp := n0 0
  have hp' := n0 1
  have hq := n1 0
  have hq' := n1 1
  have hr := n2 0
  have hr' := n2 1
  clear n0 n1 n2 hβ
  simp only [horseC, horseCd, horseD, horseW, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  norm_num
  generalize β 0 horseS0 0 = p at *
  generalize β 0 horseS0 1 = p' at *
  generalize β 1 horseS1 0 = q at *
  generalize β 1 horseS1 1 = q' at *
  generalize β 2 horseS2 0 = r at *
  generalize β 2 horseS2 1 = r' at *
  obtain rfl : p' = 1 - p := by linarith
  obtain rfl : q' = 1 - q := by linarith
  obtain rfl : r' = 1 - r := by linarith
  constructor
  · rintro ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩
    rcases eq_or_lt_of_le hp with hp0 | hp0
    · subst hp0
      left
      have hr1 : r = 1 := by linarith
      subst hr1
      refine ⟨by ring, by linarith, rfl⟩
    · right
      -- player 1 is indifferent: `C` is a best reply
      have P0 : 1 * q + 4 * r * (1 - q) =
          p * (q + 4 * r * (1 - q)) + (1 - p) * (3 * r) := by
        have t1 := mul_nonneg hp (show 0 ≤ p * (q + 4 * r * (1 - q)) + (1 - p) * (3 * r) -
          (q + 4 * r * (1 - q)) by linarith)
        have t2 := mul_nonneg hp' (show 0 ≤ p * (q + 4 * r * (1 - q)) + (1 - p) * (3 * r) -
          3 * r by linarith)
        have z : p * (p * (q + 4 * r * (1 - q)) + (1 - p) * (3 * r) - (q + 4 * r * (1 - q))) =
            0 := by linarith
        rcases mul_eq_zero.mp z with h | h
        · linarith
        · linarith
      rcases eq_or_lt_of_le (show q ≤ 1 by linarith) with hq1 | hq1
      · subst hq1
        have hr4 : r ≤ 1 / 4 := by nlinarith
        rcases eq_or_lt_of_le (show p ≤ 1 by linarith) with hp1 | hp1
        · subst hp1
          refine ⟨rfl, rfl, by linarith⟩
        · exfalso
          have t1 := mul_nonneg hp (show 0 ≤ p * 1 + (1 - p) * (3 * r) - 1 by linarith)
          have t2 := mul_nonneg hp' (show 0 ≤ p * 1 + (1 - p) * (3 * r) - 3 * r by linarith)
          have z : (1 - p) * (p * 1 + (1 - p) * (3 * r) - 3 * r) = 0 := by nlinarith
          rcases mul_eq_zero.mp z with h | h
          · linarith
          · nlinarith
      · exfalso
        -- player 2 is not sure to choose `c`: `d` is a best reply, so `r ≥ 1/4`
        have hd : 4 * r * p + 3 * r * (1 - p) ≥ p + 3 * r * (1 - p) := by
          have t1 := mul_nonneg hq (show 0 ≤ p * (q + 4 * r * (1 - q)) + (1 - p) * (3 * r) -
            (p + 3 * r * (1 - p)) by nlinarith)
          have t2 := mul_nonneg hq' (show 0 ≤ p * (q + 4 * r * (1 - q)) + (1 - p) * (3 * r) -
            (4 * r * p + 3 * r * (1 - p)) by nlinarith)
          have z : (1 - q) * (p * (q + 4 * r * (1 - q)) + (1 - p) * (3 * r) -
              (4 * r * p + 3 * r * (1 - p))) = 0 := by nlinarith
          rcases mul_eq_zero.mp z with h | h
          · linarith
          · nlinarith
        have hr4 : 1 / 4 ≤ r := by nlinarith
        -- player 3: `L` is a best reply
        have hL : 2 * (1 - p) ≥ p * (1 - q) := by
          have t1 := mul_nonneg hr (show 0 ≤ p * (q + (1 - q) * (1 - r)) + (1 - p) * (2 * r) -
            (p * q + 2 * (1 - p)) by nlinarith)
          have t2 := mul_nonneg hr' (show 0 ≤ p * (q + (1 - q) * (1 - r)) +
            (1 - p) * (2 * r) - (p * q + p * (1 - q)) by nlinarith)
          have z : r * (p * (q + (1 - q) * (1 - r)) + (1 - p) * (2 * r) -
              (p * q + 2 * (1 - p))) = 0 := by nlinarith
          rcases mul_eq_zero.mp z with h | h
          · linarith
          · nlinarith
        rcases eq_or_lt_of_le (show p ≤ 1 by linarith) with hp1 | hp1
        · subst hp1
          linarith
        · -- player 1 is indifferent between `C` and `D`
          have hCD : q + 4 * r * (1 - q) = 3 * r := by
            have z : (1 - p) * (p * (q + 4 * r * (1 - q)) + (1 - p) * (3 * r) - 3 * r) = 0 := by
              nlinarith
            rcases mul_eq_zero.mp z with h | h
            · linarith
            · linarith
          rcases eq_or_lt_of_le hq with hq0 | hq0
          · subst hq0
            linarith
          · have hc : p + 3 * r * (1 - p) = 4 * r * p + 3 * r * (1 - p) := by
              have z : q * (p * (q + 4 * r * (1 - q)) + (1 - p) * (3 * r) -
                  (p + 3 * r * (1 - p))) = 0 := by nlinarith
              rcases mul_eq_zero.mp z with h | h
              · linarith
              · nlinarith
            have hr' : r = 1 / 4 := by nlinarith
            subst hr'
            linarith
  · rintro (⟨hp1, hq3, rfl⟩ | ⟨rfl, rfl, hr4⟩)
    · have hp0 : p = 0 := by linarith
      subst hp0
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-- **Example 225.2** (O&R, pp. 225-226), first type. If `β₂(C)(c) ≥ 1/3` and `β₃(I)(L) = 1`
(in particular for every Nash equilibrium of the first type) no assessment `(β, μ)` is
sequentially rational: at player 2's singleton information set `{C}` the action `d` gives `4`,
while `β₂` gives `4 - 3 β₂(C)(c) ≤ 3`. So no Nash equilibrium of the first type is part of a
sequential equilibrium. -/
theorem example_225_2_type1 {β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ}
    {μ : (j : Fin 3) → horseForm.InfoSet j → List (Fin 2) → ℝ}
    (hA : IsAssessment horseForm horse_finite β μ) (hq : 1 / 3 ≤ β 1 horseS1 0)
    (hr : β 2 horseS2 0 = 1) :
    ¬ IsSeqRational horseForm horse_finite horse_h0 horsePay β μ := by
  intro hSR
  have hμ1 : μ 1 horseS1 [0] = 1 := by
    have := (hA.2 1 horseS1).2
    rwa [horse_infoFinset1, Finset.sum_singleton] at this
  have s1 := horse_beh_sum (hA.1 1) horseS1
  have s2 := horse_beh_sum (hA.1 2) horseS2
  have h := hSR 1 horseS1 _ (horsePure_isBehavioral (j := 1) 1)
  rw [horse_cond1, horse_cond1, hμ1] at h
  simp only [horseC, horseCd, update_self, horse_u12, horsePure, horseW, hr,
    show β 2 horseS2 1 = 0 by linarith] at h
  norm_num at h
  linarith

/-- The belief system of Example 225.2 with `μ(I)(D) = 1/3` (and `μ(I)(C, d) = 2/3`). -/
noncomputable def horseBel : (j : Fin 3) → horseForm.InfoSet j → List (Fin 2) → ℝ :=
  fun j _ h => if j = 2 then (if h = [1] then 1 / 3 else 2 / 3) else 1

/-- The trembles `δₙ = εₙ / 2 ≤ 1/4` of the consistency sequence of Example 225.2. -/
noncomputable def horseDelta (n : ℕ) : ℝ := seqEps n / 2

theorem horseDelta_pos (n : ℕ) : 0 < horseDelta n := by
  have := seqEps_pos n
  unfold horseDelta
  linarith

theorem horseDelta_le (n : ℕ) : horseDelta n ≤ 1 / 4 := by
  have := seqEps_le_half n
  unfold horseDelta
  linarith

theorem tendsto_horseDelta : Tendsto horseDelta atTop (𝓝 0) := by
  have := tendsto_seqEps.div_const 2
  rw [zero_div] at this
  exact this

/-- The corrected consistency sequence of Example 225.2 (p. 226): `β₁ⁿ(D) = δ`,
`β₂ⁿ(d) = 2δ / (1 - δ)` (the book prints `β₂ᵉ(C)(c) = 2ε/(1 - ε)`), `β₃ⁿ(R) = β₃(R) - δ`. -/
noncomputable def horseSeq (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ) (n : ℕ) :
    (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ :=
  fun j S a =>
    if j = 0 then (if a = 0 then 1 - horseDelta n else horseDelta n)
    else if j = 1 then
      (if a = 0 then 1 - 2 * horseDelta n / (1 - horseDelta n)
        else 2 * horseDelta n / (1 - horseDelta n))
    else (if a = 0 then β j S 0 + horseDelta n else β j S 1 - horseDelta n)

theorem horse_trem_lt (n : ℕ) : 2 * horseDelta n / (1 - horseDelta n) < 1 := by
  have h0 := horseDelta_pos n
  have h1 := horseDelta_le n
  rw [div_lt_one (by linarith)]
  linarith

theorem horse_trem_pos (n : ℕ) : 0 < 2 * horseDelta n / (1 - horseDelta n) := by
  have h0 := horseDelta_pos n
  have h1 := horseDelta_le n
  exact div_pos (by linarith) (by linarith)

/-- **Example 225.2** (O&R, p. 226), second type. For every Nash equilibrium `β` of the second
type (`β₁(C) = 1`, `β₂(c) = 1`, `β₃(R) ≥ 3/4`), `(β, μ)` with `μ(I)(D) = 1/3` is a sequential
equilibrium (player 3 is then indifferent: `2 · 1/3 = 1 · 2/3`). Consistency is verified by the
corrected sequence `horseSeq` (Bayes' rule gives exactly `μⁿ(I)(D) = δ / (δ + 2δ) = 1/3`). -/
theorem example_225_2_type2 {β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ}
    (hβ : ∀ j, horseForm.IsBehavioral j (β j)) (hp : β 0 horseS0 0 = 1)
    (hq : β 1 horseS1 0 = 1) (hr : 3 / 4 ≤ β 2 horseS2 1) :
    IsSeqEquilibrium horseForm horse_finite horse_h0 horsePay β horseBel := by
  have s0 := horse_beh_sum (hβ 0) horseS0
  have s1 := horse_beh_sum (hβ 1) horseS1
  have s2 := horse_beh_sum (hβ 2) horseS2
  have hp' : β 0 horseS0 1 = 0 := by linarith
  have hq' : β 1 horseS1 1 = 0 := by linarith
  have hr0 := (hβ 2 horseS2).1 0
  have hμ : IsBeliefs horseForm horse_finite horseBel := by
    intro j S
    refine ⟨fun h _ => by unfold horseBel; split_ifs <;> norm_num, ?_⟩
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · obtain rfl := horse_infoSet0 S
      have e : infoFinset horseForm horse_finite horseS0.1 = {[]} := by
        ext h
        rw [mem_infoFinset, horse_S0_eq]
        simp
      rw [e, Finset.sum_singleton]
      simp [horseBel]
    · obtain rfl := horse_infoSet1 S
      rw [horse_infoFinset1, Finset.sum_singleton]
      simp [horseBel]
    · obtain rfl := horse_infoSet2 S
      rw [horse_infoFinset2, Finset.sum_pair (by decide)]
      norm_num [horseBel]
  refine ⟨⟨hβ, hμ⟩, fun i S β' hβ' => ?_, horseSeq β, fun n => ?_, ?_, fun j S h hh => ?_⟩
  · -- sequential rationality
    have hs : ∀ S, β' S 0 + β' S 1 = 1 := horse_beh_sum hβ'
    have hn := fun S => (hβ' S).1
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · obtain rfl := horse_infoSet0 S
      rw [condExpPayoff_root horseForm horse_finite horse_h0 _ _ _ horseS0 horse_S0_eq,
        condExpPayoff_root horseForm horse_finite horse_h0 _ _ _ horseS0 horse_S0_eq,
        horse_upd0, horse_behavPayoff]
      simp only [horseBel, horseC, horseCd, horseD, horseW, hp, hp', hq, hq']
      norm_num
      have hr3 : β 2 horseS2 0 * 3 ≤ 1 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hr3 (hn horseS0 1), hs horseS0]
    · obtain rfl := horse_infoSet1 S
      rw [horse_cond1, horse_cond1]
      simp only [horseBel, horseC, horseCd, update_self, horse_u12, horseW, hq, hq']
      norm_num
      have hr4 : β 2 horseS2 0 * 4 ≤ 1 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hr4 (hn horseS1 1), hs horseS1]
    · obtain rfl := horse_infoSet2 S
      rw [horse_cond2, horse_cond2]
      simp only [horseBel, horseD, horseCd, update_self, horseW]
      norm_num
      linarith [hs horseS2]
  · -- the sequence is completely mixed
    have d0 := horseDelta_pos n
    have d1 := horseDelta_le n
    have t0 := horse_trem_pos n
    have t1 := horse_trem_lt n
    refine ⟨fun j S => ⟨fun a => ?_, fun a ha => absurd (horse_actionsAt S a) ha, ?_⟩,
      fun j S a _ => ?_⟩
    · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      · simp only [horseSeq, ↓reduceIte]
        split_ifs <;> linarith
      · simp only [horseSeq, Fin.isValue, one_ne_zero, ↓reduceIte]
        split_ifs <;> linarith
      · obtain rfl := horse_infoSet2 S
        simp only [horseSeq, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        split_ifs <;> linarith
    · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      · simp [horseSeq, Fin.sum_univ_two]
      · simp [horseSeq, Fin.sum_univ_two]
      · simp only [horseSeq, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.sum_univ_two]
        have := horse_beh_sum (hβ 2) S
        linarith
    · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      · simp only [horseSeq, ↓reduceIte]
        split_ifs <;> linarith
      · simp only [horseSeq, Fin.isValue, one_ne_zero, ↓reduceIte]
        split_ifs <;> linarith
      · obtain rfl := horse_infoSet2 S
        simp only [horseSeq, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        split_ifs <;> linarith
  · -- the sequence converges to `β`
    have ht : Tendsto (fun n => 2 * horseDelta n / (1 - horseDelta n)) atTop (𝓝 0) := by
      have := (tendsto_horseDelta.const_mul 2).div (tendsto_horseDelta.const_sub 1)
        (by norm_num : (1 : ℝ) - 0 ≠ 0)
      rw [mul_zero, zero_div] at this
      exact this
    refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun S => tendsto_pi_nhds.mpr
      fun a => ?_
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · obtain rfl := horse_infoSet0 S
      fin_cases a
      · simpa [horseSeq, hp] using tendsto_horseDelta.const_sub 1
      · simpa [horseSeq, hp'] using tendsto_horseDelta
    · obtain rfl := horse_infoSet1 S
      fin_cases a
      · simpa [horseSeq, hq] using ht.const_sub 1
      · simpa [horseSeq, hq'] using ht
    · fin_cases a
      · simpa [horseSeq] using tendsto_horseDelta.const_add (β 2 S 0)
      · simpa [horseSeq] using (tendsto_const_nhds (x := β 2 S 1)).sub tendsto_horseDelta
  · -- the Bayes beliefs converge to `μ`
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · obtain rfl := horse_infoSet0 S
      rw [horse_S0_eq, Set.mem_singleton_iff] at hh
      subst hh
      simp only [bayesBeliefs_root horseForm horse_finite horse_h0 _ _ horseS0 horse_S0_eq]
      simp [horseBel]
    · obtain rfl := horse_infoSet1 S
      rw [horse_S1_eq, Set.mem_singleton_iff] at hh
      subst hh
      have hC : ∀ n, horseSeq β n 0 horseS0 0 ≠ 0 := fun n => by
        have := horseDelta_le n
        simp only [horseSeq, ↓reduceIte]
        linarith
      simp only [horse_bayes1 _ (hC _)]
      simp [horseBel]
    · obtain rfl := horse_infoSet2 S
      have e : ∀ n, horseSeq β n 0 horseS0 0 * horseSeq β n 1 horseS1 1 =
          2 * horseDelta n := fun n => by
        have hne : 1 - horseDelta n ≠ 0 := by linarith [horseDelta_le n]
        simp only [horseSeq, Fin.isValue, ↓reduceIte, one_ne_zero]
        field_simp
      rcases horse_mem_S2.mp hh with rfl | rfl
      · have : ∀ n, bayesBeliefs horseForm horse_finite horse_h0 horsePay (horseSeq β n) 2 horseS2
            [1] = 1 / 3 := fun n => by
          have := horseDelta_pos n
          rw [horse_bayesD, e]
          simp only [horseSeq, Fin.isValue, ↓reduceIte, one_ne_zero]
          field_simp
          ring
        simp only [this]
        simp [horseBel]
      · have : ∀ n, bayesBeliefs horseForm horse_finite horse_h0 horsePay (horseSeq β n) 2 horseS2
            [0, 1] = 2 / 3 := fun n => by
          have := horseDelta_pos n
          rw [horse_bayesCd, e]
          simp only [horseSeq, Fin.isValue, ↓reduceIte, one_ne_zero]
          field_simp
          ring
        simp only [this]
        simp [horseBel]

/-- The book's sequence for Example 225.2 (p. 226): `β₁ᵉ(C) = 1 - ε`, `β₂ᵉ(C)(c) = 2ε/(1 - ε)`,
`β₃ᵉ(R) = β₃(R) - ε`. -/
noncomputable def horsePrinted (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ) (ε : ℝ) :
    (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ :=
  fun j S a =>
    if j = 0 then (if a = 0 then 1 - ε else ε)
    else if j = 1 then (if a = 0 then 2 * ε / (1 - ε) else 1 - 2 * ε / (1 - ε))
    else (if a = 0 then β j S 0 + ε else β j S 1 - ε)

/-- **Example 225.2** (O&R, p. 226), the printed sequence is wrong. For a Nash equilibrium of the
second type (`β₂(C)(c) = 1`), the book's sequence with `β₂ᵉ(C)(c) = 2ε/(1 - ε)` does not converge
to `β` along any `ε → 0` (its `c`-coordinate tends to `0`); the probability `2ε/(1 - ε)` belongs
to `d` (`example_225_2_type2`, as on p. 252). -/
theorem example_225_2_printed_false (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ)
    (hq : β 1 horseS1 0 = 1) {εs : ℕ → ℝ} (hε : Tendsto εs atTop (𝓝 0)) :
    ¬ Tendsto (fun n => horsePrinted β (εs n)) atTop (𝓝 β) := by
  intro h
  have h1 := tendsto_coord horseForm h 1 horseS1 0
  have h2 : Tendsto (fun n => horsePrinted β (εs n) 1 horseS1 0) atTop (𝓝 0) := by
    have := (hε.const_mul 2).div (hε.const_sub 1) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [mul_zero, zero_div] at this
    refine this.congr fun n => ?_
    simp [horsePrinted]
  have := tendsto_nhds_unique h1 h2
  rw [hq] at this
  norm_num at this

/-! ### Example 223.1 (Figure 224.1)

Chance chooses `A = 0` or `B = 1` with probability `1/2` each; after `A` players 1, 2, 3 (`0`,
`1`, `2`) move in this order, after `B` in the order 3, 2, 1, each choosing `Out = 0` (ending
the game) or `C = 1`. Player 1's information set is `{(A), (B, C, C)}`, player 2's
`I = {(A, C), (B, C)}`, player 3's `{(A, C, C), (B)}`. -/

/-- The histories of Figure 224.1. -/
def fig224Hist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [0, 1, 0], [0, 1, 1], [0, 1, 1, 0], [0, 1, 1, 1],
    [1, 0], [1, 1], [1, 1, 0], [1, 1, 1], [1, 1, 1, 0], [1, 1, 1, 1]]

/-- Chance moves at the start; then players 1, 2, 3 after `A` and 3, 2, 1 after `B`. -/
def fig224Player : List (Fin 2) → Option (Fin 3)
  | [] => none
  | [0] => some 0
  | [0, 1] => some 1
  | [0, 1, 1] => some 2
  | [1] => some 2
  | [1, 1] => some 1
  | _ => some 0

/-- The histories, player function and chance move (`A`, `B` equally likely) of
Figure 224.1. -/
noncomputable abbrev fig224Base : ChanceGameForm (Fin 3) (Fin 2) where
  form := ExtensiveGameForm.ofList fig224Hist (by decide) (by decide) fig224Player
  chance _ _ := PMF.uniformOfFintype (Fin 2)
  chance_mem h hc a ha := by
    clear ha
    obtain ⟨⟨⟨y, hy, rfl⟩, -⟩, hp⟩ := hc
    have key : ∀ a, ∀ h ∈ fig224Hist, fig224Player h = none → h ++ [a] ∈ fig224Hist := by
      decide
    exact ExtensiveGameForm.mem_ofList.mpr (key a h hy hp)

/-- The information sets of Figure 224.1. -/
def fig224Info : List (Fin 2) → List (List (Fin 2))
  | [0] => [[0], [1, 1, 1]]
  | [1, 1, 1] => [[0], [1, 1, 1]]
  | [0, 1] => [[0, 1], [1, 1]]
  | [1, 1] => [[0, 1], [1, 1]]
  | [0, 1, 1] => [[0, 1, 1], [1]]
  | [1] => [[0, 1, 1], [1]]
  | _ => []

/-- **Figure 224.1** (O&R, p. 224): the game form of Example 223.1 (Kreps and Ramey). -/
noncomputable abbrev fig224Form : ImperfectGameForm (Fin 3) (Fin 2) :=
  ofLists fig224Base fig224Hist fig224Player (fun _ => Iff.rfl) (fun _ => rfl) fig224Info
    (by decide)

theorem fig224_mem_H {h : List (Fin 2)} : h ∈ fig224Form.base.form.H ↔ h ∈ fig224Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem fig224_finite : fig224Form.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite fig224Hist (by decide) (by decide) _)

theorem fig224_chance : fig224Form.base.IsChanceHistory [] :=
  ⟨⟨fig224_mem_H.mpr (by decide), 0, fig224_mem_H.mpr (by decide)⟩, rfl⟩

theorem fig224_h0 : fig224Form.base.form.IsNonterminal [] := fig224_chance.1

theorem fig224_chance_half (a : Fin 2) :
    (fig224Form.base.chance [] fig224_chance a).toReal = 1 / 2 := by
  change (PMF.uniformOfFintype (Fin 2) a).toReal = 1 / 2
  simp [PMF.uniformOfFintype_apply]

theorem fig224_movesAt_of {i : Fin 3} {h : List (Fin 2)}
    (hh : (∃ y ∈ fig224Hist, h = y) ∧ (∃ a, ∃ y ∈ fig224Hist, h ++ [a] = y) ∧
      fig224Player h = some i) : MovesAt fig224Form.base i h :=
  (movesAt_iff_list (L := fig224Hist) (P := fig224Player) (fun _ => Iff.rfl)
    (fun _ => rfl)).mpr hh

theorem fig224_hm1A : MovesAt fig224Form.base 0 [0] := fig224_movesAt_of (by decide)

theorem fig224_hm2A : MovesAt fig224Form.base 1 [0, 1] := fig224_movesAt_of (by decide)

theorem fig224_hm3A : MovesAt fig224Form.base 2 [0, 1, 1] := fig224_movesAt_of (by decide)

theorem fig224_hm3B : MovesAt fig224Form.base 2 [1] := fig224_movesAt_of (by decide)

theorem fig224_hm2B : MovesAt fig224Form.base 1 [1, 1] := fig224_movesAt_of (by decide)

/-- Player 1's information set `{(A), (B, C, C)}`. -/
noncomputable abbrev fig224I1 : fig224Form.InfoSet 0 := fig224Form.infoOf fig224_hm1A

/-- Player 2's information set `I = {(A, C), (B, C)}`. -/
noncomputable abbrev fig224I2 : fig224Form.InfoSet 1 := fig224Form.infoOf fig224_hm2A

/-- Player 3's information set `{(A, C, C), (B)}`. -/
noncomputable abbrev fig224I3 : fig224Form.InfoSet 2 := fig224Form.infoOf fig224_hm3A

theorem fig224_mem_I1 {h : List (Fin 2)} : h ∈ fig224I1.1 ↔ h = [0] ∨ h = [1, 1, 1] := by
  change h ∈ fig224Info [0] ↔ _
  simp [fig224Info]

theorem fig224_mem_I2 {h : List (Fin 2)} : h ∈ fig224I2.1 ↔ h = [0, 1] ∨ h = [1, 1] := by
  change h ∈ fig224Info [0, 1] ↔ _
  simp [fig224Info]

theorem fig224_mem_I3 {h : List (Fin 2)} : h ∈ fig224I3.1 ↔ h = [0, 1, 1] ∨ h = [1] := by
  change h ∈ fig224Info [0, 1, 1] ↔ _
  simp [fig224Info]

theorem fig224_infoOf3B : fig224Form.infoOf fig224_hm3B = fig224I3 := Subtype.ext rfl

theorem fig224_infoOf2B : fig224Form.infoOf fig224_hm2B = fig224I2 := Subtype.ext rfl

theorem fig224_infoFinset2 :
    infoFinset fig224Form fig224_finite fig224I2.1 = {[0, 1], [1, 1]} := by
  ext h
  rw [mem_infoFinset, fig224_mem_I2]
  simp

variable (u : Fin 3 → fig224Form.base.form.Terminal → ℝ)

/-- In Figure 224.1, `O(β)(A, C) = β₁(C) / 2` and `O(β)(B, C) = β₃(C) / 2`. -/
theorem fig224_bo (β : (j : Fin 3) → fig224Form.InfoSet j → Fin 2 → ℝ) :
    fig224Form.behavOutcome fig224_finite fig224_h0 u β [0, 1] = 1 / 2 * β 0 fig224I1 1 ∧
    fig224Form.behavOutcome fig224_finite fig224_h0 u β [1, 1] = 1 / 2 * β 2 fig224I3 1 := by
  have c : ∀ a, fig224Form.behavOutcome fig224_finite fig224_h0 u β [a] = 1 / 2 := fun a => by
    have := fig224Form.behavOutcome_append_chance fig224_finite fig224_h0 u β fig224_chance a
    rw [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul, fig224_chance_half] at this
    exact this
  have e1 := fig224Form.behavOutcome_append_movesAt fig224_finite fig224_h0 u β fig224_hm1A 1
  have e3 := fig224Form.behavOutcome_append_movesAt fig224_finite fig224_h0 u β fig224_hm3B 1
  simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
    fig224_infoOf3B] at e1 e3
  rw [e1, e3, c, c]
  exact ⟨rfl, rfl⟩

/-- **Example 223.1** (O&R, pp. 223-224), Figure 224.1.
(1) If `β₁ = β₃ = Out` then player 2's information set `I` is not reached.
(2) Any profile of behavioral strategies whose Bayes belief at `I` gives positive probability to
both `(A, C)` and `(B, C)` has `β₁(C) > 0` and `β₃(C) > 0`, so it differs from such a `β`.
(3) Player 2's conditional outcome `O(β, μ | I)` still uses `β₃` after `(A, C)`:
`O(β, μ | I)(A, C, C, C) = μ(I)(A, C) · β₂(I)(C) · β₃(C)`, which is `0` when `β₃ = Out` (his
explanation of the past is inconsistent with his expectation of the future).
(4) The information sets are unordered: each of the three precedes another on one path and
follows it on the other (after `A` the order is 1, 2, 3, after `B` it is 3, 2, 1; claim 12.2.g's
situation). -/
theorem example_223_1 :
    (∀ β : (j : Fin 3) → fig224Form.InfoSet j → Fin 2 → ℝ, β 0 fig224I1 1 = 0 →
      β 2 fig224I3 1 = 0 →
        ∀ h ∈ fig224I2.1, fig224Form.behavOutcome fig224_finite fig224_h0 u β h = 0) ∧
    (∀ β : (j : Fin 3) → fig224Form.InfoSet j → Fin 2 → ℝ, 0 ≤ β 0 fig224I1 1 →
      0 ≤ β 2 fig224I3 1 →
      0 < bayesBeliefs fig224Form fig224_finite fig224_h0 u β 1 fig224I2 [0, 1] →
      0 < bayesBeliefs fig224Form fig224_finite fig224_h0 u β 1 fig224I2 [1, 1] →
        0 < β 0 fig224I1 1 ∧ 0 < β 2 fig224I3 1) ∧
    (∀ (β : (j : Fin 3) → fig224Form.InfoSet j → Fin 2 → ℝ)
      (μ : (j : Fin 3) → fig224Form.InfoSet j → List (Fin 2) → ℝ),
        condOutcome fig224Form fig224_finite fig224_h0 u β μ fig224I2 [0, 1, 1, 1] =
          μ 1 fig224I2 [0, 1] * β 1 fig224I2 1 * β 2 fig224I3 1) ∧
    ((∃ h ∈ fig224I1.1, ∃ h' ∈ fig224I2.1, h <+: h') ∧
      (∃ h ∈ fig224I2.1, ∃ h' ∈ fig224I1.1, h <+: h')) ∧
    ((∃ h ∈ fig224I2.1, ∃ h' ∈ fig224I3.1, h <+: h') ∧
      (∃ h ∈ fig224I3.1, ∃ h' ∈ fig224I2.1, h <+: h')) ∧
    ((∃ h ∈ fig224I1.1, ∃ h' ∈ fig224I3.1, h <+: h') ∧
      (∃ h ∈ fig224I3.1, ∃ h' ∈ fig224I1.1, h <+: h')) := by
  refine ⟨fun β h1 h3 h hh => ?_, fun β n1 n3 hA hB => ?_, fun β μ => ?_,
    ⟨⟨[0], fig224_mem_I1.mpr (Or.inl rfl), [0, 1], fig224_mem_I2.mpr (Or.inl rfl), by decide⟩,
      ⟨[1, 1], fig224_mem_I2.mpr (Or.inr rfl), [1, 1, 1], fig224_mem_I1.mpr (Or.inr rfl),
        by decide⟩⟩,
    ⟨⟨[0, 1], fig224_mem_I2.mpr (Or.inl rfl), [0, 1, 1], fig224_mem_I3.mpr (Or.inl rfl),
        by decide⟩,
      ⟨[1], fig224_mem_I3.mpr (Or.inr rfl), [1, 1], fig224_mem_I2.mpr (Or.inr rfl), by decide⟩⟩,
    ⟨⟨[0], fig224_mem_I1.mpr (Or.inl rfl), [0, 1, 1], fig224_mem_I3.mpr (Or.inl rfl),
        by decide⟩,
      ⟨[1], fig224_mem_I3.mpr (Or.inr rfl), [1, 1, 1], fig224_mem_I1.mpr (Or.inr rfl),
        by decide⟩⟩⟩
  · obtain ⟨e1, e2⟩ := fig224_bo u β
    rcases fig224_mem_I2.mp hh with rfl | rfl
    · rw [e1, h1, mul_zero]
    · rw [e2, h3, mul_zero]
  · obtain ⟨e1, e2⟩ := fig224_bo u β
    simp only [bayesBeliefs, fig224_infoFinset2] at hA hB
    rw [Finset.sum_pair (by decide), e1, e2] at hA hB
    refine ⟨lt_of_le_of_ne n1 fun h => ?_, lt_of_le_of_ne n3 fun h => ?_⟩
    · rw [← h] at hA
      simp at hA
    · rw [← h] at hB
      simp at hB
  · have p1 := pathProb_append_movesAt fig224Form fig224_finite fig224_h0 u β
      (List.prefix_refl [0, 1]) fig224_hm2A 1
    have p2 := pathProb_append_movesAt fig224Form fig224_finite fig224_h0 u β
      (h := [0, 1]) (by decide) fig224_hm3A 1
    simp only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt] at p1 p2
    unfold condOutcome
    rw [fig224_infoFinset2, Finset.sum_pair (by decide)]
    have d1 : ([0, 1] : List (Fin 2)) <+: [0, 1, 1, 1] := by decide
    have d2 : ¬ ([1, 1] : List (Fin 2)) <+: [0, 1, 1, 1] := by decide
    simp only [d1, d2, ↓reduceIte, add_zero, p2, p1]
    ring
end OR.SequentialEquilibrium
