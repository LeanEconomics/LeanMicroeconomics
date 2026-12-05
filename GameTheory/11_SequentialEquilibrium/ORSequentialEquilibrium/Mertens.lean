/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORSequentialEquilibrium.TremblingExtensive3
import ORImperfectInformation.EquivalenceExamples

/-!
# Exercises 252.2 and 253.1 (O&R, §12.5.2, pp. 252-253)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.5.2 (pp. 252-253).

* **Exercise 252.2**: the game `coal253Form` is obtained from Figure 253.1 by coalescing player
  1's moves (`coal253_isCoalescing`, project 10's `IsCoalescing`, §11.2); its only trembling hand
  perfect equilibrium is `(Rr, R)` (`coal253_eq_of_isTHPExt`), so the counterpart `(L, R)` of the
  trembling hand perfect equilibrium `((L, r), R)` of Figure 253.1 is not trembling hand perfect:
  `exercise_252_2`.
* **Exercise 253.1 (a)** (Mertens' game, `mertensForm`, with a chance move): in every trembling
  hand perfect equilibrium of the extensive game both choosers choose `Good`
  (`mertens_good_of_isTHPExt`) and at least one player names the other with probability one
  (`mertens_names_of_isTHPExt`); the strategic form `mertensSF` (checked against the game,
  `mertens_strategicForm`) has the unique trembling hand perfect equilibrium `((S, G), (S, G))`
  (`mertens_isTHPE_iff`); hence the two sets are disjoint (`exercise_253_1_a`). The profile in
  which player 1 names himself and player 2 names the other is trembling hand perfect
  (`mertens_SO_isTHPExt`).
* Exercise 253.1 (b) (interpretation) is verbal.

## Departures

* `agent_le_of_pos` is a local tool (a best-responding agent with positive weight on an action).
* "The behavioral strategy profiles associated with" `((S, G), (S, G))` name `Self` with
  probability one (and choose `Good`); `exercise_253_1_a` shows no trembling hand perfect
  equilibrium of the extensive game does.
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation MWG.NoncooperativeGames
  MWG.SimultaneousMoveGames OR.MixedCorrelatedEvolutionary Function Filter Topology

/-! ### Exercise 252.2: Figure 253.1 with player 1's moves coalesced

Coalescing player 1's moves `R` and then `ℓ` / `r` (O&R §11.2; `I = {∅}`, `a = R`): the new
actions are `Rℓ = Sum.inr 0` and `Rr = Sum.inr 1`, the old actions are `Sum.inl`. -/

/-- The histories of the coalesced game. -/
def coal253Hist : List (List (Fin 2 ⊕ Fin 2)) :=
  [[], [.inl 0], [.inr 0], [.inr 1], [.inl 0, .inl 0], [.inl 0, .inl 1]]

/-- Player 2 (`1`) moves after `L`, player 1 at the start. -/
def coal253Player : List (Fin 2 ⊕ Fin 2) → Fin 2
  | [.inl 0] => 1
  | _ => 0

/-- The histories and player function of the coalesced game (no chance moves). -/
noncomputable abbrev coal253Base : ChanceGameForm (Fin 2) (Fin 2 ⊕ Fin 2) :=
  ofListNoChance coal253Hist (by decide) (by decide) coal253Player

/-- **Exercise 252.2** (O&R, p. 252): the game of Figure 253.1 with the moves of player 1
coalesced (perfect information). -/
noncomputable abbrev coal253Form : ImperfectGameForm (Fin 2) (Fin 2 ⊕ Fin 2) := ofChance coal253Base

/-- The payoffs of the coalesced game (the same for both players). -/
def coal253W : List (Fin 2 ⊕ Fin 2) → Fin 2 → ℝ
  | [.inl 0, .inl 1] => fun _ => 1
  | [.inr 1] => fun _ => 1
  | _ => fun _ => 0

/-- The payoff functions of the coalesced game. -/
def coal253Pay : Fin 2 → coal253Form.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => coal253W l i) (fun _ => 0) z.1

/-- The outcomes (letters) of Figure 253.1: `(L, L)`, `(L, R)`, `(R, ℓ)`, `(R, r)`. -/
def fig253Lab : List (Fin 2) → Fin 4
  | [0, 1] => 1
  | [1, 0] => 2
  | [1, 1] => 3
  | _ => 0

/-- The outcomes (letters) of the coalesced game. -/
def coal253Lab : List (Fin 2 ⊕ Fin 2) → Fin 4
  | [.inl 0, .inl 1] => 1
  | [.inr 0] => 2
  | [.inr 1] => 3
  | _ => 0

theorem coal253_mem_H {h : List (Fin 2 ⊕ Fin 2)} :
    h ∈ coal253Form.base.form.H ↔ h ∈ coal253Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem coal253_finite : coal253Form.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite coal253Hist (by decide) (by decide) _)

theorem coal253_movesAt_iff {i : Fin 2} {h : List (Fin 2 ⊕ Fin 2)} :
    MovesAt coal253Form.base i h ↔ (h = [] ∧ i = 0) ∨ (h = [.inl 0] ∧ i = 1) := by
  rw [movesAt_iff_list (L := coal253Hist) (P := fun h => some (coal253Player h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

theorem coal253_hm0 : MovesAt coal253Form.base 0 [] := coal253_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem coal253_hm1 : MovesAt coal253Form.base 1 [.inl 0] :=
  coal253_movesAt_iff.mpr (Or.inr ⟨rfl, rfl⟩)

theorem coal253_h0 : coal253Form.base.form.IsNonterminal [] := coal253_hm0.1

/-- Player 1's information set `{∅}` in the coalesced game. -/
noncomputable abbrev coal253S0 : coal253Form.InfoSet 0 := coal253Form.infoOf coal253_hm0

/-- Player 2's information set `{L}` in the coalesced game. -/
noncomputable abbrev coal253S1 : coal253Form.InfoSet 1 := coal253Form.infoOf coal253_hm1

theorem coal253_infoSet0 (S : coal253Form.InfoSet 0) : S = coal253S0 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases coal253_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨-, h1⟩
  · rfl
  · exact absurd h1 (by decide)

theorem coal253_infoSet1 (S : coal253Form.InfoSet 1) : S = coal253S1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases coal253_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨rfl, -⟩
  · exact absurd h1 (by decide)
  · rfl

theorem coal253_actionsAt0 (a : Fin 2 ⊕ Fin 2) :
    a ∈ coal253Form.actionsAt coal253S0.1 ↔ a ≠ .inl 1 := by
  let _ : BEq (Fin 2 ⊕ Fin 2) := instBEqOfDecidableEq
  change a ∈ coal253Form.actionsAt (coal253Form.info []) ↔ _
  rw [coal253Form.actionsAt_info coal253_hm0, ExtensiveGameForm.mem_actionSet, coal253_mem_H]
  revert a
  decide

theorem coal253_actionsAt1 (a : Fin 2 ⊕ Fin 2) :
    a ∈ coal253Form.actionsAt coal253S1.1 ↔ a = .inl 0 ∨ a = .inl 1 := by
  let _ : BEq (Fin 2 ⊕ Fin 2) := instBEqOfDecidableEq
  change a ∈ coal253Form.actionsAt (coal253Form.info [.inl 0]) ↔ _
  rw [coal253Form.actionsAt_info coal253_hm1, ExtensiveGameForm.mem_actionSet, coal253_mem_H]
  revert a
  decide

theorem coal253_terminal_iff {z : List (Fin 2 ⊕ Fin 2)} :
    coal253Form.base.form.IsFiniteTerminal z ↔
      z = [.inl 0, .inl 0] ∨ z = [.inl 0, .inl 1] ∨ z = [.inr 0] ∨ z = [.inr 1] := by
  let _ : BEq (Fin 2 ⊕ Fin 2) := instBEqOfDecidableEq
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [coal253_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ coal253Hist, (∀ a : Fin 2 ⊕ Fin 2, z ++ [a] ∉ coal253Hist) →
        z = [.inl 0, .inl 0] ∨ z = [.inl 0, .inl 1] ∨ z = [.inr 0] ∨ z = [.inr 1] := by
      decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl | rfl) <;> decide

theorem coal253_termSet : coal253Form.termSet coal253_finite =
    {[.inl 0, .inl 0], [.inl 0, .inl 1], [.inr 0], [.inr 1]} := by
  ext z
  rw [ImperfectGameForm.mem_termSet, coal253_terminal_iff]
  simp

theorem coal253_liftPayoff (i : Fin 2) {z : List (Fin 2 ⊕ Fin 2)}
    (hz : coal253Form.base.form.IsFiniteTerminal z) :
    coal253Form.base.liftPayoff (coal253Pay i) z = coal253W z i := by
  simp only [ChanceGameForm.liftPayoff, hz, ↓reduceDIte, coal253Pay, Sum.elim_inl]

/-- The expected payoffs in the coalesced game: `L` gives `β₂(R)`, `Rℓ` gives `0`, `Rr` gives
`1` (to both players). -/
theorem coal253_behavPayoff (β : (j : Fin 2) → coal253Form.InfoSet j → (Fin 2 ⊕ Fin 2) → ℝ)
    (i : Fin 2) :
    coal253Form.behavPayoff coal253_finite coal253_h0 coal253Pay β i =
      β 0 coal253S0 (.inl 0) * β 1 coal253S1 (.inl 1) + β 0 coal253S0 (.inr 1) := by
  have e1 : ∀ x, coal253Form.behavOutcome coal253_finite coal253_h0 coal253Pay β [x] =
      β 0 coal253S0 x := fun x => by
    have e := coal253Form.behavOutcome_append_movesAt coal253_finite coal253_h0 coal253Pay β
      coal253_hm0 x
    simpa only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
      ImperfectGameForm.behavAt] using e
  have e2 : ∀ x, coal253Form.behavOutcome coal253_finite coal253_h0 coal253Pay β [.inl 0, x] =
      β 0 coal253S0 (.inl 0) * β 1 coal253S1 x := fun x => by
    have e := coal253Form.behavOutcome_append_movesAt coal253_finite coal253_h0 coal253Pay β
      coal253_hm1 x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, e1]
  unfold ImperfectGameForm.behavPayoff
  rw [coal253_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [coal253_liftPayoff i (coal253_terminal_iff.mpr (Or.inl rfl)),
    coal253_liftPayoff i (coal253_terminal_iff.mpr (Or.inr (Or.inl rfl))),
    coal253_liftPayoff i (coal253_terminal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))),
    coal253_liftPayoff i (coal253_terminal_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))),
    e2, e2, e1, e1]
  simp only [coal253W]
  ring

/-- Player 1's moves are worth `w₀`: `L ↦ q`, `Rr ↦ 1`, and `0` otherwise. -/
def coal253W0 (q : ℝ) : (Fin 2 ⊕ Fin 2) → ℝ
  | .inl 0 => q
  | .inr 1 => 1
  | _ => 0

/-- Player 2's moves are worth `w₁`: `R ↦ 1`, and `0` otherwise. -/
def coal253W1 : (Fin 2 ⊕ Fin 2) → ℝ
  | .inl 1 => 1
  | _ => 0

theorem coal253_upd0 (β : (j : Fin 2) → coal253Form.InfoSet j → (Fin 2 ⊕ Fin 2) → ℝ)
    (b : (Fin 2 ⊕ Fin 2) → ℝ) (i : Fin 2) :
    coal253Form.behavPayoff coal253_finite coal253_h0 coal253Pay
        (agentUpdate coal253Form β 0 coal253S0 b) i =
      0 + 1 * ∑ a, b a * coal253W0 (β 1 coal253S1 (.inl 1)) a := by
  rw [coal253_behavPayoff, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [agentUpdate_self, agentUpdate_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0), coal253W0]
  ring

theorem coal253_upd1 (β : (j : Fin 2) → coal253Form.InfoSet j → (Fin 2 ⊕ Fin 2) → ℝ)
    (b : (Fin 2 ⊕ Fin 2) → ℝ) (i : Fin 2) :
    coal253Form.behavPayoff coal253_finite coal253_h0 coal253Pay
        (agentUpdate coal253Form β 1 coal253S1 b) i =
      β 0 coal253S0 (.inr 1) + β 0 coal253S0 (.inl 0) * ∑ a, b a * coal253W1 a := by
  rw [coal253_behavPayoff, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [agentUpdate_self, agentUpdate_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1), coal253W1]
  ring

theorem coal253_noAbsentMindedness : coal253Form.NoAbsentMindedness :=
  ImperfectGameForm.HasPerfectRecall.noAbsentMindedness _ (ofChance_hasPerfectRecall _)

/-- The pure profile `(Rr, R)` of the coalesced game. -/
def coal253RrR : (j : Fin 2) → coal253Form.InfoSet j → (Fin 2 ⊕ Fin 2) → ℝ :=
  fun j _ a => if j = 0 then (if a = .inr 1 then 1 else 0) else (if a = .inl 1 then 1 else 0)

/-- The pure profile `(L, R)` of the coalesced game: the counterpart of `((L, r), R)`. -/
def coal253LR : (j : Fin 2) → coal253Form.InfoSet j → (Fin 2 ⊕ Fin 2) → ℝ :=
  fun j _ a => if j = 0 then (if a = .inl 0 then 1 else 0) else (if a = .inl 1 then 1 else 0)

/-- The coalesced game: every trembling hand perfect equilibrium is `(Rr, R)` (against
completely mixed trembles of player 2, `L` gives player 1 `σ₂(R) < 1` while `Rr` gives `1`). -/
theorem coal253_eq_of_isTHPExt {β : (j : Fin 2) → coal253Form.InfoSet j → (Fin 2 ⊕ Fin 2) → ℝ}
    (h : IsTHPExt coal253Form coal253_finite coal253_h0 coal253Pay β) : β = coal253RrR := by
  obtain ⟨hβ, βs, hcm, -, hbr⟩ :=
    (isTHPExt_iff_seq _ _ _ _ coal253_noAbsentMindedness β).1 h
  have p00 : 0 < βs 0 0 coal253S0 (.inl 0) :=
    (hcm 0).2 0 _ _ ((coal253_actionsAt0 _).2 (by decide))
  have p10 : 0 < βs 0 1 coal253S1 (.inl 0) :=
    (hcm 0).2 1 _ _ ((coal253_actionsAt1 _).2 (Or.inl rfl))
  have s1 : ∑ a, βs 0 1 coal253S1 a = 1 := ((hcm 0).1 1 coal253S1).2.2
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two] at s1
  have n1 := ((hcm 0).1 1 coal253S1).1
  have hq : βs 0 1 coal253S1 (.inl 1) < 1 := by
    linarith [n1 (.inr 0), n1 (.inr 1)]
  -- player 1
  have z0 : ∀ a, a ≠ .inr 1 → β 0 coal253S0 a = 0 := by
    intro a ha
    by_cases hav : a ∈ coal253Form.actionsAt coal253S0.1
    · refine agent_zero_of_lt coal253Form (hβ 0 coal253S0) (fun b => coal253_upd0 (βs 0) b 0)
        one_pos (c := .inr 1) (fun a => ?_)
        (hbr 0 0 coal253S0 _ (isActionDist_pure _ ((coal253_actionsAt0 _).2 (by decide)))) ?_
      · rcases a with a | a <;> fin_cases a <;> simp [coal253W0]
        linarith
      · rcases a with a | a <;> fin_cases a <;> simp [coal253W0] at ha ⊢
        linarith
    · exact (hβ 0 coal253S0).2.1 a hav
  -- player 2
  have z1 : ∀ a, a ≠ .inl 1 → β 1 coal253S1 a = 0 := by
    intro a ha
    by_cases hav : a ∈ coal253Form.actionsAt coal253S1.1
    · refine agent_zero_of_lt coal253Form (hβ 1 coal253S1) (fun b => coal253_upd1 (βs 0) b 1)
        p00 (c := .inl 1) (fun a => ?_)
        (hbr 0 1 coal253S1 _ (isActionDist_pure _ ((coal253_actionsAt1 _).2 (Or.inr rfl)))) ?_
      · rcases a with a | a <;> fin_cases a <;> simp [coal253W1]
      · rcases a with a | a <;> fin_cases a <;> simp [coal253W1] at ha ⊢
    · exact (hβ 1 coal253S1).2.1 a hav
  have t0 := (hβ 0 coal253S0).2.2
  have t1 := (hβ 1 coal253S1).2.2
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two] at t0 t1
  funext j S a
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · obtain rfl := coal253_infoSet0 S
    have := z0 (.inl 0) (by decide)
    have := z0 (.inl 1) (by decide)
    have := z0 (.inr 0) (by decide)
    rcases a with a | a <;> fin_cases a <;> simp [coal253RrR]
    all_goals linarith
  · obtain rfl := coal253_infoSet1 S
    have := z1 (.inl 0) (by decide)
    have := z1 (.inr 0) (by decide)
    have := z1 (.inr 1) (by decide)
    rcases a with a | a <;> fin_cases a <;> simp [coal253RrR]
    all_goals linarith

/-- **Exercise 252.2** (O&R, p. 252). The coalesced game is obtained from Figure 253.1 by
coalescing the moves of player 1 (project 10's principle of coalescing of moves, `IsCoalescing`,
§11.2): `I = {∅}`, `i = 1`, `a = R`, with `{R}` player 1's next information set. -/
theorem coal253_isCoalescing :
    IsCoalescing fig253Form coal253Form fig253Lab coal253Lab 0 {[]} 1 := by
  let _ : BEq (Fin 2 ⊕ Fin 2) := instBEqOfDecidableEq
  refine ⟨⟨[], fig253_hm0, rfl⟩, fun h hh => ?_, ?_, fun g => ?_, fun g hn => ?_,
    fun j g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
    fun g hg => ?_⟩
  · rw [Set.mem_singleton_iff.mp hh]
    exact fig253_mem_H.mpr (by decide)
  · rw [Set.image_singleton]
    exact ⟨[1], fig253_hm2, rfl⟩
  · change (∃ y ∈ coal253Hist, g = y) ↔ (∃ y ∈ fig253Hist, coalExp 1 g = y) ∧ _
    simp only [exists_eq_right']
    exact mem_iff_rootDec (by decide) (by decide) g
  · obtain ⟨⟨y, hy, e⟩, -⟩ := hn
    have key : ∀ y ∈ coal253Hist,
        some (coal253Player y) = some (fig253Player (coalExp 1 y)) := by
      decide
    rw [e]
    exact key y hy
  · constructor
    · intro hg'
      rw [Set.mem_singleton_iff.mp hg']
      exact ⟨hm, Set.mem_singleton _⟩
    · rintro ⟨hm', he⟩
      have he' := Set.mem_singleton_iff.mp he
      refine Set.mem_singleton_iff.mpr ?_
      rcases coal253_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases coal253_movesAt_iff.mp hm' with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rfl
      · exact absurd he' (by decide)
      · exact absurd he' (by decide)
      · rfl
  · obtain ⟨⟨y, hy, e⟩, hy'⟩ := hg
    have key : ∀ y ∈ coal253Hist, (∀ a, ¬ ∃ z ∈ coal253Hist, y ++ [a] = z) →
        coal253Lab y = fig253Lab (coalExp 1 y) := by
      decide
    rw [e] at hy' ⊢
    exact key y hy hy'

/-- **Exercise 252.2** (O&R, p. 252). Trembling hand perfection of extensive games is not
invariant to the coalescing of moves (Figure 253.1): `((L, r), R)` is a trembling hand perfect
equilibrium of Figure 253.1 (claim 12.5.r), but in the game obtained by coalescing player 1's
moves (`coal253_isCoalescing`) the corresponding profile `(L, R)` is not trembling hand perfect:
the only trembling hand perfect equilibrium there is `(Rr, R)`. -/
theorem exercise_252_2 :
    IsCoalescing fig253Form coal253Form fig253Lab coal253Lab 0 {[]} 1 ∧
    IsTHPExt fig253Form fig253_finite fig253_h0 fig253Pay fig253LrR ∧
    ¬IsTHPExt coal253Form coal253_finite coal253_h0 coal253Pay coal253LR ∧
    ∀ β, IsTHPExt coal253Form coal253_finite coal253_h0 coal253Pay β ↔ β = coal253RrR := by
  have hRr : IsTHPExt coal253Form coal253_finite coal253_h0 coal253Pay coal253RrR := by
    obtain ⟨β, hβ⟩ := corollary_253_2_thp coal253Form coal253_finite coal253_h0 coal253Pay
    rwa [coal253_eq_of_isTHPExt hβ] at hβ
  refine ⟨coal253_isCoalescing, claim_12_5_r, fun h => ?_, fun β =>
    ⟨coal253_eq_of_isTHPExt, fun h => h ▸ hRr⟩⟩
  have := congrFun (congrFun (congrFun (coal253_eq_of_isTHPExt h) 0) coal253S0) (.inl 0)
  simp [coal253LR, coal253RrR] at this

/-! ### Exercise 253.1: Mertens' game

Each player names `Self = 0` or `Other = 1` (player 1 (`0`) first, then player 2 (`1`), who is
not informed of player 1's naming); if both name player 1 (`(S, O)`) player 1 chooses, if both
name player 2 (`(O, S)`) player 2 chooses, if each names himself (`(S, S)`) chance selects the
chooser with probability `1/2` each, and if each names the other (`(O, O)`) the good outcome
results. The chooser chooses `Good = 0` (payoffs `(2, 2)`) or `Bad = 1` (`0` to the chooser and
`1` to the other). The chooser is not informed of how he was selected: player 1's choice set is
`{(S, O), (S, S, 1 chosen)}`, player 2's is `{(O, S), (S, S, 2 chosen)}`. -/

/-- The histories of Mertens' game. -/
def mertensHist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1],
    [1, 0, 0], [1, 0, 1], [0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, 0, 1, 1]]

/-- The player function of Mertens' game (chance after `(S, S)`). -/
def mertensPlayer : List (Fin 2) → Option (Fin 2)
  | [] => some 0
  | [_] => some 1
  | [0, 0] => none
  | [0, 1] => some 0
  | [1, 0] => some 1
  | [0, 0, 0] => some 0
  | [0, 0, 1] => some 1
  | _ => some 0

/-- The histories, player function and chance move (each player selected with probability
`1/2`) of Mertens' game. -/
noncomputable abbrev mertensBase : ChanceGameForm (Fin 2) (Fin 2) where
  form := ExtensiveGameForm.ofList mertensHist (by decide) (by decide) mertensPlayer
  chance _ _ := PMF.uniformOfFintype (Fin 2)
  chance_mem h hc a ha := by
    clear ha
    obtain ⟨⟨⟨y, hy, rfl⟩, -⟩, hp⟩ := hc
    have key : ∀ a, ∀ h ∈ mertensHist, mertensPlayer h = none → h ++ [a] ∈ mertensHist := by
      decide
    exact ExtensiveGameForm.mem_ofList.mpr (key a h hy hp)

/-- The information sets of Mertens' game. -/
def mertensInfo : List (Fin 2) → List (List (Fin 2))
  | [] => [[]]
  | [_] => [[0], [1]]
  | [0, 1] => [[0, 1], [0, 0, 0]]
  | [0, 0, 0] => [[0, 1], [0, 0, 0]]
  | [1, 0] => [[1, 0], [0, 0, 1]]
  | [0, 0, 1] => [[1, 0], [0, 0, 1]]
  | _ => []

/-- **Exercise 253.1** (O&R, p. 253): Mertens' game. -/
noncomputable abbrev mertensForm : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists mertensBase mertensHist mertensPlayer (fun _ => Iff.rfl) (fun _ => rfl) mertensInfo
    (by decide)

/-- The payoffs of Mertens' game. -/
def mertensW : List (Fin 2) → Fin 2 → ℝ
  | [0, 1, 1] => fun i => if i = 0 then 0 else 1
  | [0, 0, 0, 1] => fun i => if i = 0 then 0 else 1
  | [1, 0, 1] => fun i => if i = 0 then 1 else 0
  | [0, 0, 1, 1] => fun i => if i = 0 then 1 else 0
  | _ => fun _ => 2

/-- The payoff functions of Mertens' game. -/
def mertensPay : Fin 2 → mertensForm.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => mertensW l i) (fun _ => 0) z.1

theorem mertens_mem_H {h : List (Fin 2)} : h ∈ mertensForm.base.form.H ↔ h ∈ mertensHist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem mertens_finite : mertensForm.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite mertensHist (by decide) (by decide) _)

theorem mertens_chance : mertensForm.base.IsChanceHistory [0, 0] :=
  ⟨⟨mertens_mem_H.mpr (by decide), 0, mertens_mem_H.mpr (by decide)⟩, rfl⟩

theorem mertens_chance_half (a : Fin 2) :
    (mertensForm.base.chance [0, 0] mertens_chance a).toReal = 1 / 2 := by
  change (PMF.uniformOfFintype (Fin 2) a).toReal = 1 / 2
  simp [PMF.uniformOfFintype_apply]

theorem mertens_movesAt_iff {i : Fin 2} {h : List (Fin 2)} :
    MovesAt mertensForm.base i h ↔ (h = [] ∧ i = 0) ∨ ((h = [0] ∨ h = [1]) ∧ i = 1) ∨
      ((h = [0, 1] ∨ h = [0, 0, 0]) ∧ i = 0) ∨ ((h = [1, 0] ∨ h = [0, 0, 1]) ∧ i = 1) := by
  rw [movesAt_iff_list (L := mertensHist) (P := mertensPlayer) (fun _ => Iff.rfl)
    (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) <;> decide

theorem mertens_hmN1 : MovesAt mertensForm.base 0 [] := mertens_movesAt_iff.mpr (by simp)

theorem mertens_hmN2 (x : Fin 2) : MovesAt mertensForm.base 1 [x] :=
  mertens_movesAt_iff.mpr (by fin_cases x <;> simp)

theorem mertens_hmC1 : MovesAt mertensForm.base 0 [0, 1] := mertens_movesAt_iff.mpr (by simp)

theorem mertens_hmC1' : MovesAt mertensForm.base 0 [0, 0, 0] := mertens_movesAt_iff.mpr (by simp)

theorem mertens_hmC2 : MovesAt mertensForm.base 1 [1, 0] := mertens_movesAt_iff.mpr (by simp)

theorem mertens_hmC2' : MovesAt mertensForm.base 1 [0, 0, 1] := mertens_movesAt_iff.mpr (by simp)

theorem mertens_h0 : mertensForm.base.form.IsNonterminal [] := mertens_hmN1.1

/-- Player 1's naming information set `{∅}`. -/
noncomputable abbrev mN1 : mertensForm.InfoSet 0 := mertensForm.infoOf mertens_hmN1

/-- Player 2's naming information set `{S, O}`. -/
noncomputable abbrev mN2 : mertensForm.InfoSet 1 := mertensForm.infoOf (mertens_hmN2 0)

/-- Player 1's choice information set `{(S, O), (S, S, 1)}`. -/
noncomputable abbrev mC1 : mertensForm.InfoSet 0 := mertensForm.infoOf mertens_hmC1

/-- Player 2's choice information set `{(O, S), (S, S, 2)}`. -/
noncomputable abbrev mC2 : mertensForm.InfoSet 1 := mertensForm.infoOf mertens_hmC2

theorem mertens_infoOfN2 (x : Fin 2) : mertensForm.infoOf (mertens_hmN2 x) = mN2 := by
  fin_cases x <;> exact Subtype.ext rfl

theorem mertens_infoOfC1' : mertensForm.infoOf mertens_hmC1' = mC1 := Subtype.ext rfl

theorem mertens_infoOfC2' : mertensForm.infoOf mertens_hmC2' = mC2 := Subtype.ext rfl

theorem mertens_infoSet0 (S : mertensForm.InfoSet 0) : S = mN1 ∨ S = mC1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases mertens_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨-, h1⟩ | ⟨rfl | rfl, -⟩ | ⟨-, h1⟩
  · exact Or.inl rfl
  · exact absurd h1 (by decide)
  · exact Or.inr rfl
  · exact Or.inr mertens_infoOfC1'
  · exact absurd h1 (by decide)

theorem mertens_infoSet1 (S : mertensForm.InfoSet 1) : S = mN2 ∨ S = mC2 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases mertens_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨rfl | rfl, -⟩ | ⟨-, h1⟩ | ⟨rfl | rfl, -⟩
  · exact absurd h1 (by decide)
  · exact Or.inl rfl
  · exact Or.inl (mertens_infoOfN2 1)
  · exact absurd h1 (by decide)
  · exact Or.inr rfl
  · exact Or.inr mertens_infoOfC2'

theorem mertens_nil_mem_N1 : ([] : List (Fin 2)) ∈ mN1.1 := by
  change [] ∈ mertensInfo []
  decide

theorem mertens_nil_not_mem_C1 : ([] : List (Fin 2)) ∉ mC1.1 := by
  change [] ∉ mertensInfo [0, 1]
  decide

theorem mertens_zero_mem_N2 : ([0] : List (Fin 2)) ∈ mN2.1 := by
  change [0] ∈ mertensInfo [0]
  decide

theorem mertens_zero_not_mem_C2 : ([0] : List (Fin 2)) ∉ mC2.1 := by
  change [0] ∉ mertensInfo [1, 0]
  decide

theorem mertens_N1_ne_C1 : mN1 ≠ mC1 := fun h => mertens_nil_not_mem_C1 (h ▸ mertens_nil_mem_N1)

theorem mertens_N2_ne_C2 : mN2 ≠ mC2 := fun h =>
  mertens_zero_not_mem_C2 (h ▸ mertens_zero_mem_N2)

theorem mertens_actionsAt {j : Fin 2} (S : mertensForm.InfoSet j) (a : Fin 2) :
    a ∈ mertensForm.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rw [mertensForm.actionsAt_info hm, ExtensiveGameForm.mem_actionSet, mertens_mem_H]
  rcases mertens_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨rfl | rfl, -⟩ | ⟨rfl | rfl, -⟩ |
    ⟨rfl | rfl, -⟩ <;>
    · revert a
      decide

theorem mertens_terminal_iff {z : List (Fin 2)} :
    mertensForm.base.form.IsFiniteTerminal z ↔
      z = [1, 1] ∨ z = [0, 1, 0] ∨ z = [0, 1, 1] ∨ z = [1, 0, 0] ∨ z = [1, 0, 1] ∨
        z = [0, 0, 0, 0] ∨ z = [0, 0, 0, 1] ∨ z = [0, 0, 1, 0] ∨ z = [0, 0, 1, 1] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [mertens_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ mertensHist, (∀ a : Fin 2, z ++ [a] ∉ mertensHist) →
        z = [1, 1] ∨ z = [0, 1, 0] ∨ z = [0, 1, 1] ∨ z = [1, 0, 0] ∨ z = [1, 0, 1] ∨
          z = [0, 0, 0, 0] ∨ z = [0, 0, 0, 1] ∨ z = [0, 0, 1, 0] ∨ z = [0, 0, 1, 1] := by
      decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

theorem mertens_termSet : mertensForm.termSet mertens_finite =
    {[1, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [0, 0, 0, 0], [0, 0, 0, 1],
      [0, 0, 1, 0], [0, 0, 1, 1]} := by
  ext z
  rw [ImperfectGameForm.mem_termSet, mertens_terminal_iff]
  simp

theorem mertens_liftPayoff (i : Fin 2) {z : List (Fin 2)}
    (hz : mertensForm.base.form.IsFiniteTerminal z) :
    mertensForm.base.liftPayoff (mertensPay i) z = mertensW z i := by
  simp only [ChanceGameForm.liftPayoff, hz, ↓reduceDIte, mertensPay, Sum.elim_inl]

/-- Player `i`'s payoff when player 1 chooses. -/
noncomputable def mV1 (β : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  β 0 mC1 0 * mertensW [0, 1, 0] i + β 0 mC1 1 * mertensW [0, 1, 1] i

/-- Player `i`'s payoff when player 2 chooses. -/
noncomputable def mV2 (β : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  β 1 mC2 0 * mertensW [1, 0, 0] i + β 1 mC2 1 * mertensW [1, 0, 1] i

/-- The expected payoffs in Mertens' game. -/
theorem mertens_behavPayoff (β : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ) (i : Fin 2) :
    mertensForm.behavPayoff mertens_finite mertens_h0 mertensPay β i =
      β 0 mN1 1 * β 1 mN2 1 * 2 + β 0 mN1 0 * β 1 mN2 1 * mV1 β i +
        β 0 mN1 1 * β 1 mN2 0 * mV2 β i +
          β 0 mN1 0 * β 1 mN2 0 * (1 / 2 * mV1 β i + 1 / 2 * mV2 β i) := by
  have e1 : ∀ x, mertensForm.behavOutcome mertens_finite mertens_h0 mertensPay β [x] =
      β 0 mN1 x := fun x => by
    have e := mertensForm.behavOutcome_append_movesAt mertens_finite mertens_h0 mertensPay β
      mertens_hmN1 x
    simpa only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
      ImperfectGameForm.behavAt] using e
  have e2 : ∀ x y, mertensForm.behavOutcome mertens_finite mertens_h0 mertensPay β [x, y] =
      β 0 mN1 x * β 1 mN2 y := fun x y => by
    have e := mertensForm.behavOutcome_append_movesAt mertens_finite mertens_h0 mertensPay β
      (mertens_hmN2 x) y
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
      mertens_infoOfN2] at e
    rw [e, e1]
  have e3 : ∀ c, mertensForm.behavOutcome mertens_finite mertens_h0 mertensPay β [0, 0, c] =
      β 0 mN1 0 * β 1 mN2 0 * (1 / 2) := fun c => by
    have e := mertensForm.behavOutcome_append_chance mertens_finite mertens_h0 mertensPay β
      mertens_chance c
    simp only [List.cons_append, List.nil_append, mertens_chance_half] at e
    rw [e, e2]
  have e4 : ∀ a, mertensForm.behavOutcome mertens_finite mertens_h0 mertensPay β [0, 1, a] =
      β 0 mN1 0 * β 1 mN2 1 * β 0 mC1 a := fun a => by
    have e := mertensForm.behavOutcome_append_movesAt mertens_finite mertens_h0 mertensPay β
      mertens_hmC1 a
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, e2]
  have e5 : ∀ a, mertensForm.behavOutcome mertens_finite mertens_h0 mertensPay β [1, 0, a] =
      β 0 mN1 1 * β 1 mN2 0 * β 1 mC2 a := fun a => by
    have e := mertensForm.behavOutcome_append_movesAt mertens_finite mertens_h0 mertensPay β
      mertens_hmC2 a
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, e2]
  have e6 : ∀ a, mertensForm.behavOutcome mertens_finite mertens_h0 mertensPay β [0, 0, 0, a] =
      β 0 mN1 0 * β 1 mN2 0 * (1 / 2) * β 0 mC1 a := fun a => by
    have e := mertensForm.behavOutcome_append_movesAt mertens_finite mertens_h0 mertensPay β
      mertens_hmC1' a
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
      mertens_infoOfC1'] at e
    rw [e, e3]
  have e7 : ∀ a, mertensForm.behavOutcome mertens_finite mertens_h0 mertensPay β [0, 0, 1, a] =
      β 0 mN1 0 * β 1 mN2 0 * (1 / 2) * β 1 mC2 a := fun a => by
    have e := mertensForm.behavOutcome_append_movesAt mertens_finite mertens_h0 mertensPay β
      mertens_hmC2' a
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
      mertens_infoOfC2'] at e
    rw [e, e3]
  unfold ImperfectGameForm.behavPayoff mV1 mV2
  rw [mertens_termSet]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  rw [mertens_liftPayoff i (z := [1, 1]) (mertens_terminal_iff.mpr (by simp)),
    mertens_liftPayoff i (z := [0, 1, 0]) (mertens_terminal_iff.mpr (by simp)),
    mertens_liftPayoff i (z := [0, 1, 1]) (mertens_terminal_iff.mpr (by simp)),
    mertens_liftPayoff i (z := [1, 0, 0]) (mertens_terminal_iff.mpr (by simp)),
    mertens_liftPayoff i (z := [1, 0, 1]) (mertens_terminal_iff.mpr (by simp)),
    mertens_liftPayoff i (z := [0, 0, 0, 0]) (mertens_terminal_iff.mpr (by simp)),
    mertens_liftPayoff i (z := [0, 0, 0, 1]) (mertens_terminal_iff.mpr (by simp)),
    mertens_liftPayoff i (z := [0, 0, 1, 0]) (mertens_terminal_iff.mpr (by simp)),
    mertens_liftPayoff i (z := [0, 0, 1, 1]) (mertens_terminal_iff.mpr (by simp))]
  simp only [e2, e4, e5, e6, e7, mertensW]
  ring

theorem mertens_noAbsentMindedness : mertensForm.NoAbsentMindedness :=
  ofLists_noAbsentMindedness (by decide)

theorem mertens_hasPerfectRecall : mertensForm.HasPerfectRecall :=
  ofLists_hasPerfectRecall (by decide) (by decide)

/-- Player 1's naming agent switches to `b`. -/
theorem mertens_updN1 (β : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 2) :
    mertensForm.behavPayoff mertens_finite mertens_h0 mertensPay
        (agentUpdate mertensForm β 0 mN1 b) i =
      0 + 1 * ∑ a, b a * ![β 1 mN2 1 * mV1 β i + β 1 mN2 0 * (1 / 2 * mV1 β i + 1 / 2 * mV2 β i),
        β 1 mN2 1 * 2 + β 1 mN2 0 * mV2 β i] a := by
  rw [mertens_behavPayoff, Fin.sum_univ_two]
  simp only [mV1, mV2, agentUpdate_self, agentUpdate_of_ne_set _ _ mertens_N1_ne_C1.symm,
    agentUpdate_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Player 2's naming agent switches to `b`. -/
theorem mertens_updN2 (β : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 2) :
    mertensForm.behavPayoff mertens_finite mertens_h0 mertensPay
        (agentUpdate mertensForm β 1 mN2 b) i =
      0 + 1 * ∑ a, b a * ![β 0 mN1 1 * mV2 β i + β 0 mN1 0 * (1 / 2 * mV1 β i + 1 / 2 * mV2 β i),
        β 0 mN1 1 * 2 + β 0 mN1 0 * mV1 β i] a := by
  rw [mertens_behavPayoff, Fin.sum_univ_two]
  simp only [mV1, mV2, agentUpdate_self, agentUpdate_of_ne_set _ _ mertens_N2_ne_C2.symm,
    agentUpdate_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1), Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Player 1's choosing agent switches to `b`. -/
theorem mertens_updC1 (β : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 2) :
    mertensForm.behavPayoff mertens_finite mertens_h0 mertensPay
        (agentUpdate mertensForm β 0 mC1 b) i =
      (β 0 mN1 1 * β 1 mN2 1 * 2 + β 0 mN1 1 * β 1 mN2 0 * mV2 β i +
          β 0 mN1 0 * β 1 mN2 0 * (1 / 2 * mV2 β i)) +
        (β 0 mN1 0 * β 1 mN2 1 + β 0 mN1 0 * β 1 mN2 0 * (1 / 2)) *
          ∑ a, b a * mertensW [0, 1, a] i := by
  rw [mertens_behavPayoff, Fin.sum_univ_two]
  simp only [mV1, mV2, agentUpdate_self, agentUpdate_of_ne_set _ _ mertens_N1_ne_C1,
    agentUpdate_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]
  ring

/-- Player 2's choosing agent switches to `b`. -/
theorem mertens_updC2 (β : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 2) :
    mertensForm.behavPayoff mertens_finite mertens_h0 mertensPay
        (agentUpdate mertensForm β 1 mC2 b) i =
      (β 0 mN1 1 * β 1 mN2 1 * 2 + β 0 mN1 0 * β 1 mN2 1 * mV1 β i +
          β 0 mN1 0 * β 1 mN2 0 * (1 / 2 * mV1 β i)) +
        (β 0 mN1 1 * β 1 mN2 0 + β 0 mN1 0 * β 1 mN2 0 * (1 / 2)) *
          ∑ a, b a * mertensW [1, 0, a] i := by
  rw [mertens_behavPayoff, Fin.sum_univ_two]
  simp only [mV1, mV2, agentUpdate_self, agentUpdate_of_ne_set _ _ mertens_N2_ne_C2,
    agentUpdate_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1)]
  ring

/-- An agent whose payoff is `K + M ∑ₐ b(a) w(a)` with `M > 0`, whose strategy `x` puts positive
probability on `a` and is supported on `{a, c}`, and which best responds to the pure move `c`,
values `a` at least as much as `c`. -/
theorem agent_le_of_pos {N A : Type*} [DecidableEq A] [Fintype A] (F : ImperfectGameForm N A)
    {j : N} {S : F.InfoSet j} {x : A → ℝ} (hx : IsActionDist F S x) {P : (A → ℝ) → ℝ}
    {K M : ℝ} {w : A → ℝ} (hP : ∀ b, P b = K + M * ∑ a, b a * w a) (hM : 0 < M) {a c : A}
    (hac : a ≠ c) (hsupp : ∀ a', a' ≠ a → a' ≠ c → x a' = 0)
    (hbr : P (fun a' => if a' = c then 1 else 0) ≤ P x) (hxa : 0 < x a) : w c ≤ w a := by
  rw [hP, hP] at hbr
  have e : ∑ a', (if a' = c then (1 : ℝ) else 0) * w a' = w c := by simp
  rw [e] at hbr
  have h1 : w c ≤ ∑ a', x a' * w a' := le_of_mul_le_mul_left (by linarith) hM
  rw [Fintype.sum_eq_add a c hac fun a' h => by rw [hsupp a' h.1 h.2, zero_mul]] at h1
  have h2 : x a + x c = 1 := by
    rw [← hx.2.2, Fintype.sum_eq_add a c hac fun a' h => hsupp a' h.1 h.2]
  have h1' : w c ≤ x a * w a + (1 - x a) * w c := by
    rwa [show x c = 1 - x a by linarith] at h1
  have h3 : 0 ≤ x a * (w a - w c) := by linarith
  by_contra hlt
  push Not at hlt
  nlinarith [mul_pos hxa (sub_pos.2 hlt)]

/-- **Exercise 253.1** (O&R, p. 253), choices: in every trembling hand perfect equilibrium of
Mertens' game both choosers choose `Good` (when reached with positive probability, `Good`
gives the chooser `2` and `Bad` gives `0`). -/
theorem mertens_good_of_isTHPExt {β : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ}
    (h : IsTHPExt mertensForm mertens_finite mertens_h0 mertensPay β) :
    β 0 mC1 0 = 1 ∧ β 1 mC2 0 = 1 := by
  obtain ⟨hβ, βs, hcm, -, hbr⟩ :=
    (isTHPExt_iff_seq _ _ _ _ mertens_noAbsentMindedness β).1 h
  have pos : ∀ j (S : mertensForm.InfoSet j) a, 0 < βs 0 j S a := fun j S a =>
    (hcm 0).2 j S a (mertens_actionsAt S a)
  have p1 := pos 0 mN1
  have p2 := pos 1 mN2
  have e1 := agent_zero_of_lt mertensForm (hβ 0 mC1) (fun b => mertens_updC1 (βs 0) b 0)
    (by nlinarith [mul_pos (p1 0) (p2 1), mul_pos (p1 0) (p2 0)]) (c := 0)
    (fun a => by fin_cases a <;> norm_num [mertensW])
    (hbr 0 0 mC1 _ (isActionDist_pure _ (mertens_actionsAt _ 0))) (a := 1)
    (by norm_num [mertensW])
  have e2 := agent_zero_of_lt mertensForm (hβ 1 mC2) (fun b => mertens_updC2 (βs 0) b 1)
    (by nlinarith [mul_pos (p1 1) (p2 0), mul_pos (p1 0) (p2 0)]) (c := 0)
    (fun a => by fin_cases a <;> norm_num [mertensW])
    (hbr 0 1 mC2 _ (isActionDist_pure _ (mertens_actionsAt _ 0))) (a := 1)
    (by norm_num [mertensW])
  have s1 := (hβ 0 mC1).2.2
  have s2 := (hβ 1 mC2).2.2
  rw [Fin.sum_univ_two] at s1 s2
  constructor <;> linarith

/-- **Exercise 253.1** (O&R, p. 253), naming: in every trembling hand perfect equilibrium of
Mertens' game at least one player names the other person with probability one. If both named
themselves with positive probability, both naming agents would have to weakly prefer `Self`
against the trembles `βⁿ`; with `t = βⁿ₂(S)`, `s = βⁿ₁(S)` and `eᵢ` the trembles of the choosers to
`Bad` this needs `(2 - t) e₁ ≤ t e₂ / 2` and `(2 - s) e₂ ≤ s e₁ / 2`, so `e₂ > 2 e₁` and
`e₁ > 2 e₂`, impossible. -/
theorem mertens_names_of_isTHPExt {β : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ}
    (h : IsTHPExt mertensForm mertens_finite mertens_h0 mertensPay β) :
    β 0 mN1 0 = 0 ∨ β 1 mN2 0 = 0 := by
  obtain ⟨hβ, βs, hcm, -, hbr⟩ :=
    (isTHPExt_iff_seq _ _ _ _ mertens_noAbsentMindedness β).1 h
  by_contra hc
  push Not at hc
  have hp : 0 < β 0 mN1 0 := lt_of_le_of_ne ((hβ 0 mN1).1 0) hc.1.symm
  have hq : 0 < β 1 mN2 0 := lt_of_le_of_ne ((hβ 1 mN2).1 0) hc.2.symm
  have pos : ∀ j (S : mertensForm.InfoSet j) a, 0 < βs 0 j S a := fun j S a =>
    (hcm 0).2 j S a (mertens_actionsAt S a)
  have hsupp : ∀ a' : Fin 2, a' ≠ 0 → a' ≠ 1 → ∀ x : Fin 2 → ℝ, x a' = 0 := by
    intro a' h0 h1
    fin_cases a' <;> simp at h0 h1
  have hA := agent_le_of_pos mertensForm (hβ 0 mN1) (fun b => mertens_updN1 (βs 0) b 0) one_pos
    (a := 0) (c := 1) (by decide) (fun a' h0 h1 => hsupp a' h0 h1 _)
    (hbr 0 0 mN1 _ (isActionDist_pure _ (mertens_actionsAt _ 1))) hp
  have hB := agent_le_of_pos mertensForm (hβ 1 mN2) (fun b => mertens_updN2 (βs 0) b 1) one_pos
    (a := 0) (c := 1) (by decide) (fun a' h0 h1 => hsupp a' h0 h1 _)
    (hbr 0 1 mN2 _ (isActionDist_pure _ (mertens_actionsAt _ 1))) hq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mV1, mV2,
    mertensW] at hA hB
  norm_num at hA hB
  have sN1 := ((hcm 0).1 0 mN1).2.2
  have sN2 := ((hcm 0).1 1 mN2).2.2
  have sC1 := ((hcm 0).1 0 mC1).2.2
  have sC2 := ((hcm 0).1 1 mC2).2.2
  rw [Fin.sum_univ_two] at sN1 sN2 sC1 sC2
  have a1 := pos 0 mN1 1
  have a2 := pos 1 mN2 1
  have b1 := pos 0 mC1 1
  have b2 := pos 1 mC2 1
  have c1 := pos 0 mN1 0
  have c2 := pos 1 mN2 0
  -- `e₁ < e₂ / 2` and `e₂ < e₁ / 2`
  have k1 : βs 0 0 mC1 1 < βs 0 1 mC2 1 / 2 := by
    nlinarith [mul_pos a2 b1, mul_pos a2 b2, mul_pos c2 b2]
  have k2 : βs 0 1 mC2 1 < βs 0 0 mC1 1 / 2 := by
    nlinarith [mul_pos a1 b1, mul_pos a1 b2, mul_pos c1 b1]
  linarith

open Classical in
/-- The profile in which player 1 names `Self`, player 2 names `Other` and both choosers choose
`Good` (player 1 chooses, the good outcome results). -/
noncomputable def mertensSO : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ :=
  fun j S a => if j = 0 then (if a = 0 then 1 else 0) else
    (if ([0] : List (Fin 2)) ∈ S.1 then (if a = 1 then 1 else 0) else (if a = 0 then 1 else 0))

open Classical in
/-- Trembles towards `mertensSO`: player 2 names `Self` and chooses `Bad` with probability `ε`,
player 1 names `Other` with probability `ε` and chooses `Bad` with probability `ε³`. -/
noncomputable def mertensSOTrem (ε : ℝ) : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ :=
  fun j S => if j = 0 then
      (if ([] : List (Fin 2)) ∈ S.1 then ![1 - ε, ε] else ![1 - ε ^ 3, ε ^ 3])
    else (if ([0] : List (Fin 2)) ∈ S.1 then ![ε, 1 - ε] else ![1 - ε, ε])

/-- **Exercise 253.1** (O&R, p. 253): not every trembling hand perfect equilibrium of Mertens'
game has both players naming `Other`: the profile in which player 1 names `Self` (and then
chooses `Good`) while player 2 names `Other` is trembling hand perfect (player 1's chooser
trembles much less than player 2's). So the set of trembling hand perfect equilibria is larger
than `{both name Other}`; it is still disjoint from `((S, G), (S, G))` (`exercise_253_1_a`). -/
theorem mertens_SO_isTHPExt :
    IsTHPExt mertensForm mertens_finite mertens_h0 mertensPay mertensSO := by
  have vN1 : ∀ ε, mertensSOTrem ε 0 mN1 = ![1 - ε, ε] := fun ε => by
    simp [mertensSOTrem, mertens_nil_mem_N1]
  have vC1 : ∀ ε, mertensSOTrem ε 0 mC1 = ![1 - ε ^ 3, ε ^ 3] := fun ε => by
    simp [mertensSOTrem, mertens_nil_not_mem_C1]
  have vN2 : ∀ ε, mertensSOTrem ε 1 mN2 = ![ε, 1 - ε] := fun ε => by
    simp [mertensSOTrem, mertens_zero_mem_N2]
  have vC2 : ∀ ε, mertensSOTrem ε 1 mC2 = ![1 - ε, ε] := fun ε => by
    simp [mertensSOTrem, mertens_zero_not_mem_C2]
  have wN1 : mertensSO 0 mN1 = fun a => if a = 0 then 1 else 0 := by
    funext a
    simp [mertensSO]
  have wC1 : mertensSO 0 mC1 = fun a => if a = 0 then 1 else 0 := by
    funext a
    simp [mertensSO]
  have wN2 : mertensSO 1 mN2 = fun a => if a = 1 then 1 else 0 := by
    funext a
    simp [mertensSO, mertens_zero_mem_N2]
  have wC2 : mertensSO 1 mC2 = fun a => if a = 0 then 1 else 0 := by
    funext a
    simp [mertensSO, mertens_zero_not_mem_C2]
  have hβ : ∀ j, mertensForm.IsBehavioral j (mertensSO j) := by
    intro j S
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rcases mertens_infoSet0 S with rfl | rfl
      · rw [wN1]
        exact isActionDist_pure _ (mertens_actionsAt _ 0)
      · rw [wC1]
        exact isActionDist_pure _ (mertens_actionsAt _ 0)
    · rcases mertens_infoSet1 S with rfl | rfl
      · rw [wN2]
        exact isActionDist_pure _ (mertens_actionsAt _ 1)
      · rw [wC2]
        exact isActionDist_pure _ (mertens_actionsAt _ 0)
  refine (isTHPExt_iff_seq _ _ _ _ mertens_noAbsentMindedness _).2 ⟨hβ,
    fun n => mertensSOTrem (thpDTremble n), fun n => ?_, ?_, fun n j S b hb => ?_⟩
  · have h := thpDTremble_pos n
    have h' := thpDTremble_le n
    have h3 : thpDTremble n ^ 3 < 1 := by
      have : thpDTremble n ^ 3 ≤ thpDTremble n := by
        nlinarith [pow_pos h 2, pow_pos h 3]
      linarith
    have h3' := pow_pos h 3
    refine ⟨fun j S => ⟨fun a => ?_, fun a ha => absurd (mertens_actionsAt S a) ha, ?_⟩,
      fun j S a _ => ?_⟩
    · dsimp only
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · rcases mertens_infoSet0 S with rfl | rfl
        · rw [vN1]; fin_cases a <;> simp <;> linarith
        · rw [vC1]; fin_cases a <;> simp <;> linarith
      · rcases mertens_infoSet1 S with rfl | rfl
        · rw [vN2]; fin_cases a <;> simp <;> linarith
        · rw [vC2]; fin_cases a <;> simp <;> linarith
    · rw [Fin.sum_univ_two]
      dsimp only
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · rcases mertens_infoSet0 S with rfl | rfl
        · rw [vN1]; simp
        · rw [vC1]; simp
      · rcases mertens_infoSet1 S with rfl | rfl
        · rw [vN2]; simp
        · rw [vC2]; simp
    · dsimp only
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · rcases mertens_infoSet0 S with rfl | rfl
        · rw [vN1]; fin_cases a <;> simp <;> linarith
        · rw [vC1]; fin_cases a <;> simp <;> linarith
      · rcases mertens_infoSet1 S with rfl | rfl
        · rw [vN2]; fin_cases a <;> simp <;> linarith
        · rw [vC2]; fin_cases a <;> simp <;> linarith
  · have t := tendsto_thpDTremble
    have t1 : Tendsto (fun n => 1 - thpDTremble n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub t
    have t3 : Tendsto (fun n => thpDTremble n ^ 3) atTop (𝓝 0) := by
      simpa using t.pow 3
    have t3' : Tendsto (fun n => 1 - thpDTremble n ^ 3) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub t3
    refine tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun S => tendsto_pi_nhds.2 fun a => ?_
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rcases mertens_infoSet0 S with rfl | rfl
      · simp only [vN1, wN1]
        fin_cases a
        · simpa using t1
        · simpa using t
      · simp only [vC1, wC1]
        fin_cases a
        · simpa using t3'
        · simpa using t3
    · rcases mertens_infoSet1 S with rfl | rfl
      · simp only [vN2, wN2]
        fin_cases a
        · simpa using t
        · simpa using t1
      · simp only [vC2, wC2]
        fin_cases a
        · simpa using t1
        · simpa using t
  · have h := thpDTremble_pos n
    have h' := thpDTremble_le n
    set ε := thpDTremble n with hε
    have nn : ∀ j (S : mertensForm.InfoSet j) a, 0 ≤ mertensSOTrem ε j S a := by
      intro j S a
      have h3 : ε ^ 3 ≤ ε := by nlinarith [pow_pos h 2, pow_pos h 3]
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · rcases mertens_infoSet0 S with rfl | rfl
        · rw [vN1]; fin_cases a <;> simp <;> linarith
        · rw [vC1]; fin_cases a <;> simp <;> nlinarith [pow_pos h 3]
      · rcases mertens_infoSet1 S with rfl | rfl
        · rw [vN2]; fin_cases a <;> simp <;> linarith
        · rw [vC2]; fin_cases a <;> simp <;> linarith
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rcases mertens_infoSet0 S with rfl | rfl
      · refine agent_br_of_support mertensForm (hβ 0 mN1)
          (fun b => mertens_updN1 (mertensSOTrem ε) b 0) zero_le_one
          (m := ![mertensSOTrem ε 1 mN2 1 * mV1 (mertensSOTrem ε) 0 + mertensSOTrem ε 1 mN2 0 *
            (1 / 2 * mV1 (mertensSOTrem ε) 0 + 1 / 2 * mV2 (mertensSOTrem ε) 0),
            mertensSOTrem ε 1 mN2 1 * 2 + mertensSOTrem ε 1 mN2 0 * mV2 (mertensSOTrem ε) 0] 0)
          (fun a => ?_) (fun a ha => ?_) hb
        · fin_cases a
          · exact le_rfl
          · simp only [mV1, mV2, vN2, vC1, vC2, mertensW, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one]
            norm_num
            nlinarith [pow_pos h 2, pow_pos h 3, pow_pos h 4]
        · rw [wN1] at ha
          fin_cases a
          · rfl
          · simp at ha
      · refine agent_br_of_support mertensForm (hβ 0 mC1)
          (fun b => mertens_updC1 (mertensSOTrem ε) b 0)
          (by nlinarith [nn 0 mN1 0, nn 1 mN2 1, nn 1 mN2 0]) (m := 2)
          (fun a => ?_) (fun a ha => ?_) hb
        · fin_cases a <;> norm_num [mertensW]
        · rw [wC1] at ha
          fin_cases a
          · norm_num [mertensW]
          · simp at ha
    · rcases mertens_infoSet1 S with rfl | rfl
      · refine agent_br_of_support mertensForm (hβ 1 mN2)
          (fun b => mertens_updN2 (mertensSOTrem ε) b 1) zero_le_one
          (m := ![mertensSOTrem ε 0 mN1 1 * mV2 (mertensSOTrem ε) 1 + mertensSOTrem ε 0 mN1 0 *
            (1 / 2 * mV1 (mertensSOTrem ε) 1 + 1 / 2 * mV2 (mertensSOTrem ε) 1),
            mertensSOTrem ε 0 mN1 1 * 2 + mertensSOTrem ε 0 mN1 0 * mV1 (mertensSOTrem ε) 1] 1)
          (fun a => ?_) (fun a ha => ?_) hb
        · fin_cases a
          · simp only [mV1, mV2, vN1, vC1, vC2, mertensW, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one]
            norm_num
            nlinarith [pow_pos h 2, pow_pos h 3, pow_pos h 4]
          · exact le_rfl
        · rw [wN2] at ha
          fin_cases a
          · simp at ha
          · rfl
      · refine agent_br_of_support mertensForm (hβ 1 mC2)
          (fun b => mertens_updC2 (mertensSOTrem ε) b 1)
          (by nlinarith [nn 0 mN1 1, nn 0 mN1 0, nn 1 mN2 0]) (m := 2)
          (fun a => ?_) (fun a ha => ?_) hb
        · fin_cases a <;> norm_num [mertensW]
        · rw [wC2] at ha
          fin_cases a
          · norm_num [mertensW]
          · simp at ha

/-! #### The strategic form of Mertens' game

A strategy is a pair (naming, choice): rows and columns `(S, G), (S, B), (O, G), (O, B)` are
`0, 1, 2, 3`. -/

/-- The naming of each strategy. -/
def mName : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- The choice of each strategy. -/
def mChoice : Fin 4 → Fin 2 := ![0, 1, 0, 1]

/-- Player 1's payoffs in the strategic form of Mertens' game (player 2's are the transpose). -/
noncomputable def mertensU : Fin 4 → Fin 4 → ℝ :=
  ![![2, 3 / 2, 2, 2], ![1, 1 / 2, 0, 0], ![2, 1, 2, 2], ![2, 1, 2, 2]]

/-- The strategic form of Mertens' game. -/
noncomputable def mertensSF : NormalForm (Fin 2) (S2 4 4) :=
  bimatrix mertensU fun r c => mertensU c r

open Classical in
/-- The pure behavioral profile in which player 1 uses the strategy `r` and player 2 the
strategy `c` (naming at the naming set, choice at the choice set). -/
noncomputable def mertensPure (r c : Fin 4) : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ :=
  fun j S a => if j = 0 then
      (if ([] : List (Fin 2)) ∈ S.1 then (if a = mName r then 1 else 0) else
        (if a = mChoice r then 1 else 0))
    else (if ([0] : List (Fin 2)) ∈ S.1 then (if a = mName c then 1 else 0) else
        (if a = mChoice c then 1 else 0))

/-- **Exercise 253.1** (O&R, p. 253): `mertensSF` is the strategic form of Mertens' game: the
expected payoffs of each pair of pure strategies in the extensive game are the entries of the
table. -/
theorem mertens_strategicForm (r c : Fin 4) :
    mertensForm.behavPayoff mertens_finite mertens_h0 mertensPay (mertensPure r c) 0 =
        mertensU r c ∧
      mertensForm.behavPayoff mertens_finite mertens_h0 mertensPay (mertensPure r c) 1 =
        mertensU c r := by
  rw [mertens_behavPayoff, mertens_behavPayoff]
  simp only [mV1, mV2, mertensPure, mertens_nil_mem_N1, mertens_nil_not_mem_C1,
    mertens_zero_mem_N2, mertens_zero_not_mem_C2, ↓reduceIte, Fin.isValue,
    (by decide : (1 : Fin 2) ≠ 0)]
  fin_cases r <;> fin_cases c <;> norm_num [mName, mChoice, mertensU, mertensW]

/-- In the strategic form, `(S, G)` weakly dominates every other strategy of player 1. -/
theorem mertens_dom_zero (x : Fin 4) (hx : x ≠ 0) :
    OR.Rationalizability.IsWeaklyDominated mertensSF 0 x := by
  have hd : WeaklyDominates mertensSF 0 (0 : Fin 4) x := by
    refine (bimatrix_weaklyDominates_zero_iff _ _ _ _).2 ⟨fun b => ?_, 1, ?_⟩ <;>
      fin_cases x <;> first | exact absurd rfl hx | skip
    all_goals first | (fin_cases b <;> norm_num [mertensU]) | norm_num [mertensU]
  exact (OR.Rationalizability.isWeaklyDominated_iff_mixedWeaklyDominated _ _ _).2
    ⟨_, isMixedStrategy_pureMixed _, mixedWeaklyDominates_pureMixed hd⟩

/-- In the strategic form, `(S, G)` weakly dominates every other strategy of player 2. -/
theorem mertens_dom_one (x : Fin 4) (hx : x ≠ 0) :
    OR.Rationalizability.IsWeaklyDominated mertensSF 1 x := by
  have hd : WeaklyDominates mertensSF 1 (0 : Fin 4) x := by
    refine (bimatrix_weaklyDominates_one_iff _ _ _ _).2 ⟨fun a => ?_, 1, ?_⟩ <;>
      fin_cases x <;> first | exact absurd rfl hx | skip
    all_goals first | (fin_cases a <;> norm_num [mertensU]) | norm_num [mertensU]
  exact (OR.Rationalizability.isWeaklyDominated_iff_mixedWeaklyDominated _ _ _).2
    ⟨_, isMixedStrategy_pureMixed _, mixedWeaklyDominates_pureMixed hd⟩

/-- The pure profile `((S, G), (S, G))` of the strategic form. -/
def mertensSGSG : MixedProfile (S2 4 4) := fun i => degenerate (pp (0 : Fin 4) (0 : Fin 4) i)

/-- **Exercise 253.1** (O&R, p. 253), the strategic form: its only trembling hand perfect
equilibrium is `((S, G), (S, G))` (every other strategy is weakly dominated by `(S, G)`). -/
theorem mertens_isTHPE_iff (α : MixedProfile (S2 4 4)) : IsTHPE mertensSF α ↔ α = mertensSGSG := by
  have key : ∀ α, IsTHPE mertensSF α → α = mertensSGSG := by
    intro α h
    have z0 : ∀ x : Fin 4, x ≠ 0 → (α 0).1 x = 0 := fun x hx =>
      claim_12_5_g_action mertensSF h 0 x (mertens_dom_zero x hx)
    have z1 : ∀ x : Fin 4, x ≠ 0 → (α 1).1 x = 0 := fun x hx =>
      claim_12_5_g_action mertensSF h 1 x (mertens_dom_one x hx)
    have s0 : (α 0).1 (0 : Fin 4) + (α 0).1 (1 : Fin 4) + (α 0).1 (2 : Fin 4) +
        (α 0).1 (3 : Fin 4) = 1 :=
      (Fin.sum_univ_four (fun x : Fin 4 => (α 0).1 x)).symm.trans (α 0).2.2
    have s1 : (α 1).1 (0 : Fin 4) + (α 1).1 (1 : Fin 4) + (α 1).1 (2 : Fin 4) +
        (α 1).1 (3 : Fin 4) = 1 :=
      (Fin.sum_univ_four (fun x : Fin 4 => (α 1).1 x)).symm.trans (α 1).2.2
    have a1 := z0 1 (by decide)
    have a2 := z0 2 (by decide)
    have a3 := z0 3 (by decide)
    have b1 := z1 1 (by decide)
    have b2 := z1 2 (by decide)
    have b3 := z1 3 (by decide)
    have v0 : ∀ x : Fin 4, (α 0).1 x = if x = 0 then 1 else 0 := by
      intro x
      by_cases hx : x = 0
      · simp only [hx, ↓reduceIte]
        linarith
      · simp only [hx, ↓reduceIte]
        exact z0 x hx
    have v1 : ∀ x : Fin 4, (α 1).1 x = if x = 0 then 1 else 0 := by
      intro x
      by_cases hx : x = 0
      · simp only [hx, ↓reduceIte]
        linarith
      · simp only [hx, ↓reduceIte]
        exact z1 x hx
    funext i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · exact Subtype.ext (funext fun x => v0 x)
    · exact Subtype.ext (funext fun x => v1 x)
  have hne : ∀ i, Nonempty (S2 4 4 i) := fun i => by fin_cases i <;> exact ⟨(0 : Fin 4)⟩
  obtain ⟨α₀, h₀⟩ := proposition_249_1 mertensSF
  refine ⟨key α, ?_⟩
  rintro rfl
  rwa [key α₀ h₀] at h₀

/-- **Exercise 253.1 (a)** (O&R, p. 253). In Mertens' game:
(1) in every trembling hand perfect equilibrium of the extensive game both choosers choose
`Good` and at least one player names the other person with probability one, using the weakly
dominated strategy `(O, G)` of the strategic form;
(2) the extensive game has a trembling hand perfect equilibrium (Corollary 253.2);
(3) the only trembling hand perfect equilibrium of the strategic form is `((S, G), (S, G))`,
whose associated behavioral strategies name `Self` with probability one;
(4) hence the set of trembling hand perfect equilibria of the extensive game is disjoint from
the set of behavioral profiles associated with the trembling hand perfect equilibria of its
strategic form. -/
theorem exercise_253_1_a :
    (∀ β, IsTHPExt mertensForm mertens_finite mertens_h0 mertensPay β →
      β 0 mC1 0 = 1 ∧ β 1 mC2 0 = 1 ∧ (β 0 mN1 1 = 1 ∨ β 1 mN2 1 = 1)) ∧
    OR.Rationalizability.IsWeaklyDominated mertensSF 0 (2 : Fin 4) ∧
    OR.Rationalizability.IsWeaklyDominated mertensSF 1 (2 : Fin 4) ∧
    (∃ β, IsTHPExt mertensForm mertens_finite mertens_h0 mertensPay β) ∧
    (∀ α, IsTHPE mertensSF α ↔ α = mertensSGSG) ∧
    ∀ β, IsTHPExt mertensForm mertens_finite mertens_h0 mertensPay β →
      ¬(β 0 mN1 0 = 1 ∧ β 1 mN2 0 = 1) := by
  have hn : ∀ β : (j : Fin 2) → mertensForm.InfoSet j → Fin 2 → ℝ,
      IsTHPExt mertensForm mertens_finite mertens_h0 mertensPay β →
        β 0 mN1 1 = 1 ∨ β 1 mN2 1 = 1 := by
    intro β h
    obtain ⟨hβ, -⟩ := (isTHPExt_iff_seq _ _ _ _ mertens_noAbsentMindedness β).1 h
    have s1 := (hβ 0 mN1).2.2
    have s2 := (hβ 1 mN2).2.2
    rw [Fin.sum_univ_two] at s1 s2
    rcases mertens_names_of_isTHPExt h with h1 | h1
    · left
      linarith
    · right
      linarith
  refine ⟨fun β h => ⟨(mertens_good_of_isTHPExt h).1, (mertens_good_of_isTHPExt h).2, hn β h⟩,
    mertens_dom_zero 2 (by decide), mertens_dom_one 2 (by decide),
    corollary_253_2_thp _ _ _ _, mertens_isTHPE_iff, fun β h ⟨h1, h2⟩ => ?_⟩
  rcases mertens_names_of_isTHPExt h with h3 | h3
  · rw [h1] at h3
    exact one_ne_zero h3
  · rw [h2] at h3
    exact one_ne_zero h3

end OR.SequentialEquilibrium
