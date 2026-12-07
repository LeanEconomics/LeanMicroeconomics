/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORSequentialEquilibrium.TremblingExtensive

/-!
# Figure 250.1 (O&R, §12.5.2, pp. 250-251)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.5.2 (pp. 250-253): Figure
250.1, the simultaneous-move version of Figure 248.1, and the counterexamples to Corollary 253.2
and Proposition 251.2 without full support of chance.

* **Figure 250.1** (`fig250Form`, perfect information): `claim_12_5_j` (the unique subgame
  perfect equilibrium, MWG's `IsSPNE` on the tree, is `((B, b), R)`), `claim_12_5_n`
  (`((A, a), L)` is not a trembling hand perfect equilibrium of the extensive game: the second
  agent of player 1 best responds only with `b`; the unique one is `((B, b), R)`,
  `fig250_eq_of_isTHPExt`), `claim_12_5_k` (the strategic form `fig250SF`: `((A, a), L)` is
  trembling hand perfect, with the exact best response conditions).
* **Claims 12.5.o, 12.5.p** (p. 251): Figure 248.1 as a simultaneous-move extensive game
  (`fig248sForm`): `(A, A)` and `(C, C)` are profiles of sequential equilibria (`claim_12_5_o`)
  but not trembling hand perfect; `(B, B)` is the only trembling hand perfect equilibrium
  (`claim_12_5_p`).
* **Corollary 253.2 and Proposition 251.2 as printed** (`pfForm`: a chance move of probability
  `0` leads to an information set): `corollary_253_2_printed_false`,
  `proposition_251_2_printed_false`.

## Departures

* The strategic form of Figure 250.1 is the printed table (`fig250U₁`, `fig250U₂`).
* `claim_12_5_k`: the book's "the probability of `(A, a)` close to 1" is not needed for `L` to be
  a best response (`2 σ₁(B, a) ≥ σ₁(B, b)` suffices).
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation MWG.NoncooperativeGames
  MWG.SimultaneousMoveGames OR.MixedCorrelatedEvolutionary Function Filter Topology

/-! ### The game of Figure 250.1

Player 1 (`0`) chooses `A = 0` (ending the game with payoffs `(1, 1)`) or `B = 1`; then player 2
(`1`) chooses `L = 0` (payoffs `(0, 2)`) or `R = 1`; then player 1 chooses `a = 0` (payoffs
`(2, 0)`) or `b = 1` (payoffs `(3, 3)`). Perfect information (`ofChance`). -/

/-- The histories of Figure 250.1. -/
def fig250Hist : List (List (Fin 2)) := [[], [0], [1], [1, 0], [1, 1], [1, 1, 0], [1, 1, 1]]

/-- Player 2 moves after `B`, player 1 at the start and after `(B, R)`. -/
def fig250Player : List (Fin 2) → Fin 2
  | [1] => 1
  | _ => 0

/-- The histories and player function of Figure 250.1 (no chance moves). -/
noncomputable abbrev fig250Base : ChanceGameForm (Fin 2) (Fin 2) :=
  ofListNoChance fig250Hist (by decide) (by decide) fig250Player

/-- **Figure 250.1** (O&R, p. 250), a game with perfect information. -/
noncomputable abbrev fig250Form : ImperfectGameForm (Fin 2) (Fin 2) := ofChance fig250Base

/-- The payoffs of Figure 250.1. -/
def fig250W : List (Fin 2) → Fin 2 → ℝ
  | [0] => fun _ => 1
  | [1, 0] => fun i => if i = 0 then 0 else 2
  | [1, 1, 0] => fun i => if i = 0 then 2 else 0
  | [1, 1, 1] => fun _ => 3
  | _ => fun _ => 0

/-- The payoff functions of Figure 250.1. -/
def fig250Pay : Fin 2 → fig250Form.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => fig250W l i) (fun _ => 0) z.1

theorem fig250_mem_H {h : List (Fin 2)} : h ∈ fig250Form.base.form.H ↔ h ∈ fig250Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem fig250_finite : fig250Form.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite fig250Hist (by decide) (by decide) _)

theorem fig250_movesAt_iff {i : Fin 2} {h : List (Fin 2)} :
    MovesAt fig250Form.base i h ↔
      (h = [] ∧ i = 0) ∨ (h = [1] ∧ i = 1) ∨ (h = [1, 1] ∧ i = 0) := by
  rw [movesAt_iff_list (L := fig250Hist) (P := fun h => some (fig250Player h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

theorem fig250_hm0 : MovesAt fig250Form.base 0 [] := fig250_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem fig250_hm1 : MovesAt fig250Form.base 1 [1] :=
  fig250_movesAt_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem fig250_hm2 : MovesAt fig250Form.base 0 [1, 1] :=
  fig250_movesAt_iff.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))

theorem fig250_h0 : fig250Form.base.form.IsNonterminal [] := fig250_hm0.1

/-- Player 1's first information set `{∅}`. -/
noncomputable abbrev fig250S0 : fig250Form.InfoSet 0 := fig250Form.infoOf fig250_hm0

/-- Player 2's information set `{B}`. -/
noncomputable abbrev fig250S1 : fig250Form.InfoSet 1 := fig250Form.infoOf fig250_hm1

/-- Player 1's second information set `{(B, R)}`. -/
noncomputable abbrev fig250S2 : fig250Form.InfoSet 0 := fig250Form.infoOf fig250_hm2

theorem fig250_infoSet0 (S : fig250Form.InfoSet 0) : S = fig250S0 ∨ S = fig250S2 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases fig250_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨-, h1⟩ | ⟨rfl, -⟩
  · exact Or.inl rfl
  · exact absurd h1 (by decide)
  · exact Or.inr rfl

theorem fig250_infoSet1 (S : fig250Form.InfoSet 1) : S = fig250S1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases fig250_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨rfl, -⟩ | ⟨-, h1⟩
  · exact absurd h1 (by decide)
  · rfl
  · exact absurd h1 (by decide)

theorem fig250_S0_ne_S2 : fig250S0 ≠ fig250S2 := by
  intro h
  have e : ([] : List (Fin 2)) ∈ fig250S2.1 := by
    rw [← h]
    exact Set.mem_singleton _
  have e' : ([] : List (Fin 2)) = [1, 1] := Set.mem_singleton_iff.mp e
  exact absurd e' (by decide)

theorem fig250_actionsAt {j : Fin 2} (S : fig250Form.InfoSet j) (a : Fin 2) :
    a ∈ fig250Form.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rw [fig250Form.actionsAt_info hm, ExtensiveGameForm.mem_actionSet, fig250_mem_H]
  rcases fig250_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
    · revert a
      decide

theorem fig250_noChance (g : List (Fin 2)) : fig250Form.base.form.player g ≠ none := by
  change some (fig250Player g) ≠ none
  simp

theorem fig250_terminal_iff {z : List (Fin 2)} :
    fig250Form.base.form.IsFiniteTerminal z ↔
      z = [0] ∨ z = [1, 0] ∨ z = [1, 1, 0] ∨ z = [1, 1, 1] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [fig250_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ fig250Hist, (∀ a : Fin 2, z ++ [a] ∉ fig250Hist) →
        z = [0] ∨ z = [1, 0] ∨ z = [1, 1, 0] ∨ z = [1, 1, 1] := by decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl | rfl) <;> decide

theorem fig250_termSet :
    fig250Form.termSet fig250_finite = {[0], [1, 0], [1, 1, 0], [1, 1, 1]} := by
  ext z
  rw [ImperfectGameForm.mem_termSet, fig250_terminal_iff]
  simp

theorem fig250_liftPayoff (i : Fin 2) {z : List (Fin 2)}
    (hz : fig250Form.base.form.IsFiniteTerminal z) :
    fig250Form.base.liftPayoff (fig250Pay i) z = fig250W z i := by
  simp only [ChanceGameForm.liftPayoff, hz, ↓reduceDIte, fig250Pay, Sum.elim_inl]

theorem fig250_beh_sum {j : Fin 2} {β : fig250Form.InfoSet j → Fin 2 → ℝ}
    (hβ : fig250Form.IsBehavioral j β) (S : fig250Form.InfoSet j) : β S 0 + β S 1 = 1 := by
  have h := (hβ S).2.2
  rwa [Fin.sum_univ_two] at h

/-- The outcome of a behavioral profile in Figure 250.1. -/
theorem fig250_bo (β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ) :
    (∀ x, fig250Form.behavOutcome fig250_finite fig250_h0 fig250Pay β [x] = β 0 fig250S0 x) ∧
    (∀ x, fig250Form.behavOutcome fig250_finite fig250_h0 fig250Pay β [1, x] =
      β 0 fig250S0 1 * β 1 fig250S1 x) ∧
    ∀ x, fig250Form.behavOutcome fig250_finite fig250_h0 fig250Pay β [1, 1, x] =
      β 0 fig250S0 1 * β 1 fig250S1 1 * β 0 fig250S2 x := by
  have e1 : ∀ x, fig250Form.behavOutcome fig250_finite fig250_h0 fig250Pay β [x] =
      β 0 fig250S0 x := fun x => by
    have e := fig250Form.behavOutcome_append_movesAt fig250_finite fig250_h0 fig250Pay β
      fig250_hm0 x
    simpa only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
      ImperfectGameForm.behavAt] using e
  have e2 : ∀ x, fig250Form.behavOutcome fig250_finite fig250_h0 fig250Pay β [1, x] =
      β 0 fig250S0 1 * β 1 fig250S1 x := fun x => by
    have e := fig250Form.behavOutcome_append_movesAt fig250_finite fig250_h0 fig250Pay β
      fig250_hm1 x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, e1]
  refine ⟨e1, e2, fun x => ?_⟩
  have e := fig250Form.behavOutcome_append_movesAt fig250_finite fig250_h0 fig250Pay β
    fig250_hm2 x
  simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
  rw [e, e2]

/-- Player `i`'s payoff after `(B, R)`. -/
noncomputable def fig250BR (β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ) (i : Fin 2) :
    ℝ :=
  β 0 fig250S2 0 * fig250W [1, 1, 0] i + β 0 fig250S2 1 * fig250W [1, 1, 1] i

/-- Player `i`'s payoff after `B`. -/
noncomputable def fig250B (β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ) (i : Fin 2) :
    ℝ :=
  β 1 fig250S1 0 * fig250W [1, 0] i + β 1 fig250S1 1 * fig250BR β i

theorem fig250_behavPayoff (β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ) (i : Fin 2) :
    fig250Form.behavPayoff fig250_finite fig250_h0 fig250Pay β i =
      β 0 fig250S0 0 * fig250W [0] i + β 0 fig250S0 1 * fig250B β i := by
  obtain ⟨b1, b2, b3⟩ := fig250_bo β
  unfold ImperfectGameForm.behavPayoff fig250B fig250BR
  rw [fig250_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [fig250_liftPayoff i (fig250_terminal_iff.mpr (Or.inl rfl)),
    fig250_liftPayoff i (fig250_terminal_iff.mpr (Or.inr (Or.inl rfl))),
    fig250_liftPayoff i (fig250_terminal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))),
    fig250_liftPayoff i (fig250_terminal_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))),
    b1, b2, b3, b3]
  ring

/-! ### Trembling hand perfect equilibria of Figure 250.1 -/

theorem fig250_noAbsentMindedness : fig250Form.NoAbsentMindedness :=
  ImperfectGameForm.HasPerfectRecall.noAbsentMindedness _ (ofChance_hasPerfectRecall _)

/-- Player 1's second agent switches to `b`. -/
theorem fig250_upd2 (β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 2) :
    fig250Form.behavPayoff fig250_finite fig250_h0 fig250Pay (agentUpdate fig250Form β 0 fig250S2 b)
        i =
      (β 0 fig250S0 0 * fig250W [0] i + β 0 fig250S0 1 * β 1 fig250S1 0 * fig250W [1, 0] i) +
        β 0 fig250S0 1 * β 1 fig250S1 1 * ∑ a, b a * fig250W [1, 1, a] i := by
  rw [fig250_behavPayoff, Fin.sum_univ_two]
  simp only [fig250B, fig250BR, agentUpdate_self,
    agentUpdate_of_ne_set _ _ fig250_S0_ne_S2, agentUpdate_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]
  ring

/-- Player 2 switches to `b`. -/
theorem fig250_upd1 (β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 2) :
    fig250Form.behavPayoff fig250_finite fig250_h0 fig250Pay (agentUpdate fig250Form β 1 fig250S1 b)
        i =
      β 0 fig250S0 0 * fig250W [0] i +
        β 0 fig250S0 1 * ∑ a, b a * ![fig250W [1, 0] i, fig250BR β i] a := by
  rw [fig250_behavPayoff, Fin.sum_univ_two]
  simp only [fig250B, fig250BR, agentUpdate_self,
    agentUpdate_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1), Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Player 1's first agent switches to `b`. -/
theorem fig250_upd0 (β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 2) :
    fig250Form.behavPayoff fig250_finite fig250_h0 fig250Pay (agentUpdate fig250Form β 0 fig250S0 b)
        i = 0 + 1 * ∑ a, b a * ![fig250W [0] i, fig250B β i] a := by
  rw [fig250_behavPayoff, Fin.sum_univ_two]
  simp only [fig250B, fig250BR, agentUpdate_self,
    agentUpdate_of_ne_set _ _ fig250_S0_ne_S2.symm,
    agentUpdate_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- The pure profile in which every agent takes the action `a`: `a = 1` is `((B, b), R)`,
`a = 0` is `((A, a), L)`. -/
def fig250Pure (a : Fin 2) : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ :=
  fun _ _ b => if b = a then 1 else 0

theorem fig250Pure_isBehavioral (j : Fin 2) (a : Fin 2) :
    fig250Form.IsBehavioral j (fig250Pure a j) :=
  fun S => isActionDist_pure fig250Form (fig250_actionsAt S a)

/-- A behavioral profile with `β₁(∅)(B) = β₂(B)(R) = β₁(B, R)(b) = 1` is `((B, b), R)`. -/
theorem fig250_eq_pure_one {β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ}
    (hβ : ∀ j, fig250Form.IsBehavioral j (β j)) (h0 : β 0 fig250S0 0 = 0)
    (h1 : β 1 fig250S1 0 = 0) (h2 : β 0 fig250S2 0 = 0) : β = fig250Pure 1 := by
  have s0 := fig250_beh_sum (hβ 0) fig250S0
  have s1 := fig250_beh_sum (hβ 1) fig250S1
  have s2 := fig250_beh_sum (hβ 0) fig250S2
  funext j S a
  fin_cases j
  · rcases fig250_infoSet0 S with rfl | rfl <;> fin_cases a <;> simp [fig250Pure] <;> linarith
  · obtain rfl := fig250_infoSet1 S
    fin_cases a <;> simp [fig250Pure] <;> linarith

/-- Figure 250.1: every trembling hand perfect equilibrium of the extensive game is
`((B, b), R)`. -/
theorem fig250_eq_of_isTHPExt {β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ}
    (h : IsTHPExt fig250Form fig250_finite fig250_h0 fig250Pay β) : β = fig250Pure 1 := by
  obtain ⟨hβ, βs, hcm, hlim, hbr⟩ :=
    (isTHPExt_iff_seq _ _ _ _ fig250_noAbsentMindedness β).1 h
  have tl : ∀ j (S : fig250Form.InfoSet j) a, Tendsto (fun n => βs n j S a) atTop
      (𝓝 (β j S a)) := fun j S a =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim j) S) a
  have pos : ∀ n j (S : fig250Form.InfoSet j) a, 0 < βs n j S a := fun n j S a =>
    (hcm n).2 j S a (fig250_actionsAt S a)
  -- player 1's second agent: `b` is strictly better
  have e2 : β 0 fig250S2 0 = 0 :=
    agent_zero_of_lt fig250Form (hβ 0 fig250S2) (fun b => fig250_upd2 (βs 0) b 0)
      (mul_pos (pos 0 0 fig250S0 1) (pos 0 1 fig250S1 1)) (c := 1)
      (fun a => by fin_cases a <;> norm_num [fig250W])
      (hbr 0 0 fig250S2 _ (isActionDist_pure _ (fig250_actionsAt _ 1))) (by norm_num [fig250W])
  have e2' : β 0 fig250S2 1 = 1 := by linarith [fig250_beh_sum (hβ 0) fig250S2]
  -- player 2: `R` is eventually strictly better
  obtain ⟨n, hn⟩ := ((tl 0 fig250S2 1).eventually
    (lt_mem_nhds (show (2 / 3 : ℝ) < β 0 fig250S2 1 by rw [e2']; norm_num))).exists
  have hBR : fig250BR (βs n) 1 = 3 * βs n 0 fig250S2 1 := by
    simp only [fig250BR, fig250W]
    norm_num
    ring
  have e1 : β 1 fig250S1 0 = 0 :=
    agent_zero_of_lt fig250Form (hβ 1 fig250S1) (fun b => fig250_upd1 (βs n) b 1)
      (pos n 0 fig250S0 1) (c := 1)
      (fun a => by fin_cases a <;> simp [hBR, fig250W]; linarith)
      (hbr n 1 fig250S1 _ (isActionDist_pure _ (fig250_actionsAt _ 1)))
      (by simp [hBR, fig250W]; linarith)
  have e1' : β 1 fig250S1 1 = 1 := by linarith [fig250_beh_sum (hβ 1) fig250S1]
  -- player 1's first agent: `B` is eventually strictly better
  have hlimB : Tendsto (fun n => fig250B (βs n) 0) atTop (𝓝 (fig250B β 0)) := by
    unfold fig250B fig250BR
    exact ((tl 1 fig250S1 0).mul tendsto_const_nhds).add ((tl 1 fig250S1 1).mul
      (((tl 0 fig250S2 0).mul tendsto_const_nhds).add ((tl 0 fig250S2 1).mul
        tendsto_const_nhds)))
  have hB3 : fig250B β 0 = 3 := by
    simp only [fig250B, fig250BR, e1, e1', e2, e2', fig250W]
    norm_num
  obtain ⟨m, hm⟩ := (hlimB.eventually
    (lt_mem_nhds (show (1 : ℝ) < fig250B β 0 by rw [hB3]; norm_num))).exists
  have e0 : β 0 fig250S0 0 = 0 :=
    agent_zero_of_lt fig250Form (hβ 0 fig250S0) (fun b => fig250_upd0 (βs m) b 0)
      one_pos (c := 1)
      (fun a => by fin_cases a <;> simp [fig250W]; linarith)
      (hbr m 0 fig250S0 _ (isActionDist_pure _ (fig250_actionsAt _ 1)))
      (by simp [fig250W]; linarith)
  exact fig250_eq_pure_one hβ e0 e1 e2

/-- Figure 250.1: `((B, b), R)` is a trembling hand perfect equilibrium of the extensive game
(there is one, Corollary 253.2, and it is `((B, b), R)`). -/
theorem fig250_isTHPExt : IsTHPExt fig250Form fig250_finite fig250_h0 fig250Pay (fig250Pure 1) := by
  obtain ⟨β, hβ⟩ := corollary_253_2_thp fig250Form fig250_finite fig250_h0 fig250Pay
  rwa [fig250_eq_of_isTHPExt hβ] at hβ

/-- **Claim** (O&R, §12.5.2, p. 251). `((A, a), L)` is not a trembling hand perfect
equilibrium of the extensive game of Figure 250.1: against any completely mixed strategies of
player 1's first agent and of player 2, the unique best response of player 1's second agent is
the pure strategy `b`; and the unique trembling hand perfect equilibrium is `((B, b), R)`. -/
theorem claim_12_5_n :
    (∀ β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ, IsCompletelyMixed fig250Form β →
      ∀ x : Fin 2 → ℝ, IsActionDist fig250Form fig250S2 x →
        ((∀ b, IsActionDist fig250Form fig250S2 b →
          fig250Form.behavPayoff fig250_finite fig250_h0 fig250Pay
              (agentUpdate fig250Form β 0 fig250S2 b) 0 ≤
            fig250Form.behavPayoff fig250_finite fig250_h0 fig250Pay
              (agentUpdate fig250Form β 0 fig250S2 x) 0) ↔ x = fun a => if a = 1 then 1 else 0)) ∧
    ¬IsTHPExt fig250Form fig250_finite fig250_h0 fig250Pay (fig250Pure 0) ∧
    ∀ β, IsTHPExt fig250Form fig250_finite fig250_h0 fig250Pay β ↔ β = fig250Pure 1 := by
  refine ⟨fun β hcm x hx => ⟨fun hbr => ?_, ?_⟩, fun h => ?_, fun β => ⟨fig250_eq_of_isTHPExt,
    fun h => h ▸ fig250_isTHPExt⟩⟩
  · have pos : ∀ j (S : fig250Form.InfoSet j) a, 0 < β j S a := fun j S a =>
      hcm.2 j S a (fig250_actionsAt S a)
    have e := agent_zero_of_lt fig250Form hx (fun b => fig250_upd2 β b 0)
      (mul_pos (pos 0 fig250S0 1) (pos 1 fig250S1 1)) (c := 1)
      (fun a => by fin_cases a <;> norm_num [fig250W])
      (hbr _ (isActionDist_pure _ (fig250_actionsAt _ 1))) (a := 0) (by norm_num [fig250W])
    have hs : x 0 + x 1 = 1 := by have := hx.2.2; rwa [Fin.sum_univ_two] at this
    funext a
    fin_cases a <;> simp <;> linarith
  · rintro rfl b hb
    refine agent_br_of_support fig250Form (isActionDist_pure _ (fig250_actionsAt _ 1))
      (fun b => fig250_upd2 β b 0) (mul_nonneg ((hcm.1 0 fig250S0).1 1)
        ((hcm.1 1 fig250S1).1 1)) (m := 3)
      (fun a => by fin_cases a <;> norm_num [fig250W]) (fun a ha => ?_) hb
    fin_cases a
    · simp at ha
    · norm_num [fig250W]
  · have := congrFun (congrFun (congrFun (fig250_eq_of_isTHPExt h) 0) fig250S0) 0
    simp [fig250Pure] at this

/-! ### Claim 12.5.j: the unique subgame perfect equilibrium -/

theorem fig250_infoFinset1 : infoFinset fig250Form fig250_finite fig250S1.1 = {[1]} := by
  ext h
  rw [mem_infoFinset, Finset.mem_singleton]
  exact Set.mem_singleton_iff

theorem fig250_infoFinset2 : infoFinset fig250Form fig250_finite fig250S2.1 = {[1, 1]} := by
  ext h
  rw [mem_infoFinset, Finset.mem_singleton]
  exact Set.mem_singleton_iff

/-- The expected payoff conditional on player 1's second information set `{(B, R)}`. -/
theorem fig250_cond2 (β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ)
    (μ : (j : Fin 2) → fig250Form.InfoSet j → List (Fin 2) → ℝ) (i : Fin 2) :
    condExpPayoff fig250Form fig250_finite fig250_h0 fig250Pay β μ fig250S2 i =
      μ 0 fig250S2 [1, 1] * fig250BR β i := by
  have p2 : ∀ x, pathProb fig250Form fig250_finite fig250_h0 fig250Pay β [1, 1] [1, 1, x] =
      β 0 fig250S2 x := fun x => by
    have e := pathProb_append_movesAt fig250Form fig250_finite fig250_h0 fig250Pay β
      (List.prefix_refl [1, 1]) fig250_hm2 x
    simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt] using e
  have hc : ∀ z, condOutcome fig250Form fig250_finite fig250_h0 fig250Pay β μ fig250S2 z =
      if [1, 1] <+: z then μ 0 fig250S2 [1, 1] *
        pathProb fig250Form fig250_finite fig250_h0 fig250Pay β [1, 1] z else 0 := by
    intro z
    unfold condOutcome
    rw [fig250_infoFinset2, Finset.sum_singleton]
  unfold condExpPayoff fig250BR
  rw [fig250_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [hc]
  have d1 : ¬ ([1, 1] : List (Fin 2)) <+: [0] := by decide
  have d2 : ¬ ([1, 1] : List (Fin 2)) <+: [1, 0] := by decide
  have d3 : ([1, 1] : List (Fin 2)) <+: [1, 1, 0] := by decide
  have d4 : ([1, 1] : List (Fin 2)) <+: [1, 1, 1] := by decide
  simp only [d1, d2, d3, d4, ↓reduceIte, p2]
  rw [fig250_liftPayoff i (fig250_terminal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))),
    fig250_liftPayoff i (fig250_terminal_iff.mpr (Or.inr (Or.inr (Or.inr rfl))))]
  ring

/-- The expected payoff conditional on player 2's information set `{B}`. -/
theorem fig250_cond1 (β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ)
    (μ : (j : Fin 2) → fig250Form.InfoSet j → List (Fin 2) → ℝ) (i : Fin 2) :
    condExpPayoff fig250Form fig250_finite fig250_h0 fig250Pay β μ fig250S1 i =
      μ 1 fig250S1 [1] * fig250B β i := by
  have p1 : ∀ x, pathProb fig250Form fig250_finite fig250_h0 fig250Pay β [1] [1, x] =
      β 1 fig250S1 x := fun x => by
    have e := pathProb_append_movesAt fig250Form fig250_finite fig250_h0 fig250Pay β
      (List.prefix_refl [1]) fig250_hm1 x
    simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt] using e
  have p2 : ∀ x, pathProb fig250Form fig250_finite fig250_h0 fig250Pay β [1] [1, 1, x] =
      β 1 fig250S1 1 * β 0 fig250S2 x := fun x => by
    have e := pathProb_append_movesAt fig250Form fig250_finite fig250_h0 fig250Pay β
      (h := [1]) (by decide) fig250_hm2 x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, p1]
  have hc : ∀ z, condOutcome fig250Form fig250_finite fig250_h0 fig250Pay β μ fig250S1 z =
      if [1] <+: z then μ 1 fig250S1 [1] *
        pathProb fig250Form fig250_finite fig250_h0 fig250Pay β [1] z else 0 := by
    intro z
    unfold condOutcome
    rw [fig250_infoFinset1, Finset.sum_singleton]
  unfold condExpPayoff fig250B fig250BR
  rw [fig250_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [hc]
  have d1 : ¬ ([1] : List (Fin 2)) <+: [0] := by decide
  have d2 : ([1] : List (Fin 2)) <+: [1, 0] := by decide
  have d3 : ([1] : List (Fin 2)) <+: [1, 1, 0] := by decide
  have d4 : ([1] : List (Fin 2)) <+: [1, 1, 1] := by decide
  simp only [d1, d2, d3, d4, ↓reduceIte, p1, p2]
  rw [fig250_liftPayoff i (fig250_terminal_iff.mpr (Or.inr (Or.inl rfl))),
    fig250_liftPayoff i (fig250_terminal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))),
    fig250_liftPayoff i (fig250_terminal_iff.mpr (Or.inr (Or.inr (Or.inr rfl))))]
  ring

/-- The expected payoff conditional on player 1's first information set `{∅}` is the expected
payoff (claim 12.2.d). -/
theorem fig250_cond0 (β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ)
    {μ : (j : Fin 2) → fig250Form.InfoSet j → List (Fin 2) → ℝ}
    (hμ : IsBeliefs fig250Form fig250_finite μ) (i : Fin 2) :
    condExpPayoff fig250Form fig250_finite fig250_h0 fig250Pay β μ fig250S0 i =
      fig250Form.behavPayoff fig250_finite fig250_h0 fig250Pay β i := by
  unfold condExpPayoff ImperfectGameForm.behavPayoff
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [claim_12_2_d fig250Form fig250_finite fig250_h0 fig250Pay β μ hμ fig250S0 rfl z]

/-- **Claim** (O&R, §12.5.2, p. 250). The game of Figure 250.1 has a unique subgame perfect
equilibrium, `((B, b), R)`: a behavioral profile is a subgame perfect equilibrium (MWG's
`IsSPNE` on the tree of the game) iff it is `((B, b), R)`. (Via claim 12.2.m: a subgame perfect
equilibrium with the trivial beliefs is a sequential equilibrium, whose sequential rationality
forces `b`, then `R`, then `B`; conversely `((B, b), R)` is trembling hand perfect, so by
Proposition 251.2 it is the profile of a sequential equilibrium, hence subgame perfect.) -/
theorem claim_12_5_j {β : (j : Fin 2) → fig250Form.InfoSet j → Fin 2 → ℝ}
    (hβ : ∀ j, fig250Form.IsBehavioral j (β j)) :
    MWG.DynamicGames.IsSPNE (fig250Form.toMWG fig250_finite fig250_h0 fig250Pay)
        (fun j => fig250Form.toMWGBeh fig250_finite fig250_h0 fig250Pay (β j)) ↔
      β = fig250Pure 1 := by
  have hN : ChanceFullSupport fig250Form := chanceFullSupport_of_noChance _ fig250_noChance
  constructor
  · intro hS
    have hμ := ofChance_isBeliefs_one fig250Base fig250_finite
    have hSR := (claim_12_2_m_of_spne fig250Base fig250_finite fig250_h0 fig250Pay hN hμ hS).2.1
    have h2 := hSR 0 fig250S2 (fig250Pure 1 0) (fig250Pure_isBehavioral 0 1)
    rw [fig250_cond2, fig250_cond2] at h2
    simp only [fig250BR, update_self, fig250Pure, fig250W] at h2
    norm_num at h2
    have s2 := fig250_beh_sum (hβ 0) fig250S2
    have e2 : β 0 fig250S2 0 = 0 := by linarith [(hβ 0 fig250S2).1 0]
    have e2' : β 0 fig250S2 1 = 1 := by linarith
    have h1 := hSR 1 fig250S1 (fig250Pure 1 1) (fig250Pure_isBehavioral 1 1)
    rw [fig250_cond1, fig250_cond1] at h1
    simp only [fig250B, fig250BR, update_self, update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      fig250Pure, fig250W, e2, e2'] at h1
    norm_num at h1
    have s1 := fig250_beh_sum (hβ 1) fig250S1
    have e1 : β 1 fig250S1 0 = 0 := by linarith [(hβ 1 fig250S1).1 0]
    have e1' : β 1 fig250S1 1 = 1 := by linarith
    have h0 := hSR 0 fig250S0 (fig250Pure 1 0) (fig250Pure_isBehavioral 0 1)
    rw [fig250_cond0 _ hμ, fig250_cond0 _ hμ, fig250_behavPayoff, fig250_behavPayoff] at h0
    simp only [fig250B, fig250BR, update_self, update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      fig250Pure, fig250W, e1, e1', e2, e2'] at h0
    norm_num at h0
    have s0 := fig250_beh_sum (hβ 0) fig250S0
    have e0 : β 0 fig250S0 0 = 0 := by linarith [(hβ 0 fig250S0).1 0]
    exact fig250_eq_pure_one hβ e0 e1 e2
  · rintro rfl
    obtain ⟨μ, hμ⟩ := proposition_251_2 fig250Form fig250_finite fig250_h0 fig250Pay
      (ofChance_hasPerfectRecall _) hN fig250_isTHPExt
    exact claim_12_2_m_spne fig250Base fig250_finite fig250_h0 fig250Pay hμ

/-! ### Claim 12.5.k: the strategic form of Figure 250.1 -/

/-- Player 1's payoffs in the strategic form of Figure 250.1 (rows `(A, a), (A, b), (B, a),
(B, b)` are `0, 1, 2, 3`; columns `L, R` are `0, 1`). -/
def fig250U₁ : Fin 4 → Fin 2 → ℝ := ![![1, 1], ![1, 1], ![0, 2], ![0, 3]]

/-- Player 2's payoffs in the strategic form of Figure 250.1. -/
def fig250U₂ : Fin 4 → Fin 2 → ℝ := ![![1, 1], ![1, 1], ![2, 0], ![2, 3]]

/-- **Figure 250.1** (O&R, p. 250), right: the strategic form of the game. -/
def fig250SF : NormalForm (Fin 2) (S2 4 2) :=
  bimatrix fig250U₁ fig250U₂

/-- The profile `((A, a), L)` of the strategic form. -/
def fig250AaL : MixedProfile (S2 4 2) :=
  fun i => degenerate (pp (0 : Fin 4)
    (0 : Fin 2) i)

/-- The trembles of claim 12.5.k: `((1 - 3ε, ε, ε, ε), (1 - ε, ε))`. -/
noncomputable def fig250SFSeq (k : ℕ) : (i : Fin 2) → S2 4 2 i → ℝ :=
  mp ![1 - 3 * thpDTremble k, thpDTremble k, thpDTremble k,
    thpDTremble k] ![1 - thpDTremble k, thpDTremble k]

/-- **Claim** (O&R, §12.5.2, p. 250). `((A, a), L)` is a trembling hand perfect equilibrium of
the strategic form of Figure 250.1 (Definition 248.1). The exact best response conditions:
`(A, a)` is a best response to player 2's mixed strategy `y` iff `y(L) ≥ 2/3`, and `L` is a best
response to player 1's mixed strategy `x` iff `2 x(B, a) ≥ x(B, b)` (the book's additional "the
probability of `(A, a)` close to 1" is not needed). -/
theorem claim_12_5_k :
    IsTHPE fig250SF fig250AaL ∧
    (∀ y : Fin 2 → ℝ, IsMixedStrategy y →
      ((∀ a', ∑ b, y b * fig250U₁ a' b ≤ ∑ b, y b * fig250U₁ 0 b) ↔ 2 / 3 ≤ y 0)) ∧
    ∀ x : Fin 4 → ℝ,
      (∑ a, x a * fig250U₂ a 1 ≤ ∑ a, x a * fig250U₂ a 0 ↔ x 3 ≤ 2 * x 2) := by
  refine ⟨?_, fun y hy => ?_, fun x => ?_⟩
  · refine (isTHPE_iff_seq _ _).2 ⟨fig250SFSeq, fun k i => ?_, ?_, fun k i => ?_⟩
    · have h := thpDTremble_pos k
      have h' := thpDTremble_le k
      refine ⟨⟨fun a => ?_, ?_⟩, fun a => ?_⟩
      · fin_cases i <;> fin_cases a <;> simp [fig250SFSeq] <;> linarith
      · fin_cases i
        · change ∑ a : Fin 4, ![1 - 3 * thpDTremble k, thpDTremble k, thpDTremble k,
            thpDTremble k] a = 1
          simp [Fin.sum_univ_four]
          ring
        · change ∑ a : Fin 2, ![1 - thpDTremble k, thpDTremble k] a = 1
          simp [Fin.sum_univ_two]
      · fin_cases i <;> fin_cases a <;> simp [fig250SFSeq] <;> linarith
    · refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun a => ?_
      have t := tendsto_thpDTremble
      have t1 : Tendsto (fun k => 1 - thpDTremble k) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub t
      have t3 : Tendsto (fun k => 1 - 3 * thpDTremble k) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (t.const_mul 3)
      fin_cases i <;> fin_cases a <;> first | exact t3 | exact t | exact t1
    · have h := thpDTremble_pos k
      have h' := thpDTremble_le k
      fin_cases i
      · refine bimatrix_isBestResponse_row _ _ (fig250SFSeq k)
          (0 : Fin 4) fun a' => ?_
        fin_cases a' <;> simp [fig250SFSeq, fig250U₁, Fin.sum_univ_two] <;> nlinarith
      · refine bimatrix_isBestResponse_col _ _ (fig250SFSeq k)
          (0 : Fin 2) fun b' => ?_
        fin_cases b' <;> simp [fig250SFSeq, fig250U₂, Fin.sum_univ_four]
        nlinarith
  · have hs : y 0 + y 1 = 1 := by have := hy.2; rwa [Fin.sum_univ_two] at this
    simp only [Fin.sum_univ_two, fig250U₁]
    constructor
    · intro h
      have := h 3
      simp at this
      linarith
    · intro h a'
      fin_cases a' <;> simp <;> nlinarith [hy.1 0, hy.1 1]
  · simp only [Fin.sum_univ_four, fig250U₂, Fin.isValue, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, mul_one, Matrix.cons_val, mul_zero, add_zero]
    constructor <;> intro h <;> linarith

/-! ### Claims 12.5.o and 12.5.p: Figure 248.1 as a simultaneous-move extensive game

Player 1 (`0`) chooses `A, B, C` (`0, 1, 2`); player 2 (`1`), not informed of this choice
(information set `{A, B, C}`), chooses `A, B, C`; the payoffs are those of Figure 248.1. -/

/-- The histories of the simultaneous-move game of Figure 248.1. -/
def fig248sHist : List (List (Fin 3)) :=
  [[], [0], [1], [2], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [2, 0], [2, 1], [2, 2]]

/-- Player 1 moves at the start, player 2 after player 1's move. -/
def fig248sPlayer : List (Fin 3) → Fin 2
  | [] => 0
  | _ => 1

/-- The histories and player function (no chance moves). -/
noncomputable abbrev fig248sBase : ChanceGameForm (Fin 2) (Fin 3) :=
  ofListNoChance fig248sHist (by decide) (by decide) fig248sPlayer

/-- The information sets: `{∅}` and player 2's `{A, B, C}`. -/
def fig248sInfo : List (Fin 3) → List (List (Fin 3))
  | [] => [[]]
  | [_] => [[0], [1], [2]]
  | _ => []

/-- **Figure 248.1** (O&R, p. 248) as a simultaneous-move extensive game (O&R, p. 251). -/
noncomputable abbrev fig248sForm : ImperfectGameForm (Fin 2) (Fin 3) :=
  ofLists fig248sBase fig248sHist (fun h => some (fig248sPlayer h)) (fun _ => Iff.rfl)
    (fun _ => rfl) fig248sInfo (by decide)

/-- The payoffs: `(a, b)` gives `(u₁(a, b), u₂(a, b))` of Figure 248.1. -/
def fig248sW : List (Fin 3) → Fin 2 → ℝ
  | [a, b] => fun i => if i = 0 then fig248U₁ a b else fig248U₂ a b
  | _ => fun _ => 0

/-- The payoff functions. -/
def fig248sPay : Fin 2 → fig248sForm.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => fig248sW l i) (fun _ => 0) z.1

theorem fig248s_mem_H {h : List (Fin 3)} : h ∈ fig248sForm.base.form.H ↔ h ∈ fig248sHist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem fig248s_finite : fig248sForm.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite fig248sHist (by decide) (by decide) _)

theorem fig248s_movesAt_iff {i : Fin 2} {h : List (Fin 3)} :
    MovesAt fig248sForm.base i h ↔ (h = [] ∧ i = 0) ∨ ((∃ a, h = [a]) ∧ i = 1) := by
  rw [movesAt_iff_list (L := fig248sHist) (P := fun h => some (fig248sPlayer h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨⟨a, rfl⟩, rfl⟩)
    · decide
    · revert a
      decide

theorem fig248s_hm0 : MovesAt fig248sForm.base 0 [] := fig248s_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem fig248s_hm1 (a : Fin 3) : MovesAt fig248sForm.base 1 [a] :=
  fig248s_movesAt_iff.mpr (Or.inr ⟨⟨a, rfl⟩, rfl⟩)

theorem fig248s_h0 : fig248sForm.base.form.IsNonterminal [] := fig248s_hm0.1

/-- Player 1's information set `{∅}`. -/
noncomputable abbrev fig248sS0 : fig248sForm.InfoSet 0 := fig248sForm.infoOf fig248s_hm0

/-- Player 2's information set `{A, B, C}`. -/
noncomputable abbrev fig248sS1 : fig248sForm.InfoSet 1 := fig248sForm.infoOf (fig248s_hm1 0)

theorem fig248s_infoOf1 (a : Fin 3) : fig248sForm.infoOf (fig248s_hm1 a) = fig248sS1 :=
  Subtype.ext rfl

theorem fig248s_infoSet0 (S : fig248sForm.InfoSet 0) : S = fig248sS0 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases fig248s_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨-, h1⟩
  · rfl
  · exact absurd h1 (by decide)

theorem fig248s_infoSet1 (S : fig248sForm.InfoSet 1) : S = fig248sS1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases fig248s_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨⟨a, rfl⟩, -⟩
  · exact absurd h1 (by decide)
  · exact fig248s_infoOf1 a

theorem fig248s_actionsAt {j : Fin 2} (S : fig248sForm.InfoSet j) (a : Fin 3) :
    a ∈ fig248sForm.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rw [fig248sForm.actionsAt_info hm, ExtensiveGameForm.mem_actionSet, fig248s_mem_H]
  rcases fig248s_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨⟨b, rfl⟩, -⟩
  · revert a
    decide
  · clear hm
    revert a b
    decide

theorem fig248s_noChance (g : List (Fin 3)) : fig248sForm.base.form.player g ≠ none := by
  change some (fig248sPlayer g) ≠ none
  simp

theorem fig248s_terminal_iff {z : List (Fin 3)} :
    fig248sForm.base.form.IsFiniteTerminal z ↔ ∃ a b, z = [a, b] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [fig248s_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ fig248sHist, (∀ a : Fin 3, z ++ [a] ∉ fig248sHist) →
        ∃ a b, z = [a, b] := by decide
    exact key z hz ht
  · rintro ⟨a, b, rfl⟩
    revert a b
    decide

theorem fig248s_termSet : fig248sForm.termSet fig248s_finite =
    (Finset.univ : Finset (Fin 3 × Fin 3)).image fun p => [p.1, p.2] := by
  ext z
  rw [ImperfectGameForm.mem_termSet, fig248s_terminal_iff]
  simp [eq_comm]

theorem fig248s_liftPayoff (i : Fin 2) (a b : Fin 3) :
    fig248sForm.base.liftPayoff (fig248sPay i) [a, b] = fig248sW [a, b] i := by
  have hz : fig248sForm.base.form.IsFiniteTerminal [a, b] := fig248s_terminal_iff.mpr ⟨a, b, rfl⟩
  simp only [ChanceGameForm.liftPayoff, hz, ↓reduceDIte, fig248sPay, Sum.elim_inl]

theorem fig248s_bo (β : (j : Fin 2) → fig248sForm.InfoSet j → Fin 3 → ℝ) (a b : Fin 3) :
    fig248sForm.behavOutcome fig248s_finite fig248s_h0 fig248sPay β [a] = β 0 fig248sS0 a ∧
    fig248sForm.behavOutcome fig248s_finite fig248s_h0 fig248sPay β [a, b] =
      β 0 fig248sS0 a * β 1 fig248sS1 b := by
  have e1 : fig248sForm.behavOutcome fig248s_finite fig248s_h0 fig248sPay β [a] =
      β 0 fig248sS0 a := by
    have e := fig248sForm.behavOutcome_append_movesAt fig248s_finite fig248s_h0 fig248sPay β
      fig248s_hm0 a
    simpa only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
      ImperfectGameForm.behavAt] using e
  refine ⟨e1, ?_⟩
  have e := fig248sForm.behavOutcome_append_movesAt fig248s_finite fig248s_h0 fig248sPay β
    (fig248s_hm1 a) b
  simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
    fig248s_infoOf1] at e
  rw [e, e1]

/-- The expected payoffs: `∑_{a, b} β₁(a) β₂(b) uᵢ(a, b)`. -/
theorem fig248s_behavPayoff (β : (j : Fin 2) → fig248sForm.InfoSet j → Fin 3 → ℝ) (i : Fin 2) :
    fig248sForm.behavPayoff fig248s_finite fig248s_h0 fig248sPay β i =
      ∑ a, ∑ b, β 0 fig248sS0 a * β 1 fig248sS1 b * fig248sW [a, b] i := by
  unfold ImperfectGameForm.behavPayoff
  rw [fig248s_termSet, Finset.sum_image (fun p _ q _ h => by
    simp only [List.cons.injEq, and_true] at h
    exact Prod.ext h.1 h.2), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [(fig248s_bo β a b).2, fig248s_liftPayoff]

/-- Player 1's agent switches to `d`. -/
theorem fig248s_upd0 (β : (j : Fin 2) → fig248sForm.InfoSet j → Fin 3 → ℝ) (d : Fin 3 → ℝ) :
    fig248sForm.behavPayoff fig248s_finite fig248s_h0 fig248sPay
        (agentUpdate fig248sForm β 0 fig248sS0 d) 0 =
      0 + 1 * ∑ a, d a * ∑ b, β 1 fig248sS1 b * fig248U₁ a b := by
  rw [fig248s_behavPayoff]
  simp only [agentUpdate_self, agentUpdate_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0), fig248sW,
    ↓reduceIte, zero_add, one_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Player 2's agent switches to `d`. -/
theorem fig248s_upd1 (β : (j : Fin 2) → fig248sForm.InfoSet j → Fin 3 → ℝ) (d : Fin 3 → ℝ) :
    fig248sForm.behavPayoff fig248s_finite fig248s_h0 fig248sPay
        (agentUpdate fig248sForm β 1 fig248sS1 d) 1 =
      0 + 1 * ∑ b, d b * ∑ a, β 0 fig248sS0 a * fig248U₂ a b := by
  rw [fig248s_behavPayoff, Finset.sum_comm]
  simp only [agentUpdate_self, agentUpdate_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1), fig248sW,
    (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, zero_add, one_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- The pure profile in which both players choose `a`. -/
def fig248sPure (a : Fin 3) : (j : Fin 2) → fig248sForm.InfoSet j → Fin 3 → ℝ :=
  fun _ _ b => if b = a then 1 else 0

theorem fig248sPure_isBehavioral (j : Fin 2) (a : Fin 3) :
    fig248sForm.IsBehavioral j (fig248sPure a j) :=
  fun S => isActionDist_pure fig248sForm (fig248s_actionsAt S a)

theorem fig248s_noAbsentMindedness : fig248sForm.NoAbsentMindedness :=
  ofLists_noAbsentMindedness (by decide)

theorem fig248s_hasPerfectRecall : fig248sForm.HasPerfectRecall :=
  ofLists_hasPerfectRecall (by decide) (by decide)

/-- In the simultaneous-move version of Figure 248.1, every trembling hand perfect equilibrium
has both players choosing `B` (against completely mixed trembles `B` is strictly better than
`A` and than `C`). -/
theorem fig248s_eq_of_isTHPExt {β : (j : Fin 2) → fig248sForm.InfoSet j → Fin 3 → ℝ}
    (h : IsTHPExt fig248sForm fig248s_finite fig248s_h0 fig248sPay β) : β = fig248sPure 1 := by
  obtain ⟨hβ, βs, hcm, -, hbr⟩ :=
    (isTHPExt_iff_seq _ _ _ _ fig248s_noAbsentMindedness β).1 h
  have pos : ∀ j (S : fig248sForm.InfoSet j) a, 0 < βs 0 j S a := fun j S a =>
    (hcm 0).2 j S a (fig248s_actionsAt S a)
  have p0 := pos 0 fig248sS0
  have p1 := pos 1 fig248sS1
  have z0 : ∀ a, a ≠ 1 → β 0 fig248sS0 a = 0 := by
    intro a ha
    refine agent_zero_of_lt fig248sForm (hβ 0 fig248sS0) (fun d => fig248s_upd0 (βs 0) d)
      one_pos (c := 1) (fun a => ?_)
      (hbr 0 0 fig248sS0 _ (isActionDist_pure _ (fig248s_actionsAt _ 1))) ?_
    · fin_cases a <;> simp [Fin.sum_univ_three, fig248U₁] <;> linarith [p1 0, p1 1, p1 2]
    · fin_cases a
      · simp [Fin.sum_univ_three, fig248U₁]
        linarith [p1 0, p1 1, p1 2]
      · exact absurd rfl ha
      · simp [Fin.sum_univ_three, fig248U₁]
        linarith [p1 0, p1 1, p1 2]
  have z1 : ∀ b, b ≠ 1 → β 1 fig248sS1 b = 0 := by
    intro b hb
    refine agent_zero_of_lt fig248sForm (hβ 1 fig248sS1) (fun d => fig248s_upd1 (βs 0) d)
      one_pos (c := 1) (fun b => ?_)
      (hbr 0 1 fig248sS1 _ (isActionDist_pure _ (fig248s_actionsAt _ 1))) ?_
    · fin_cases b <;> simp [Fin.sum_univ_three, fig248U₂] <;> linarith [p0 0, p0 1, p0 2]
    · fin_cases b
      · simp [Fin.sum_univ_three, fig248U₂]
        linarith [p0 0, p0 1, p0 2]
      · exact absurd rfl hb
      · simp [Fin.sum_univ_three, fig248U₂]
        linarith [p0 0, p0 1, p0 2]
  have s0 := (hβ 0 fig248sS0).2.2
  have s1 := (hβ 1 fig248sS1).2.2
  rw [Fin.sum_univ_three] at s0 s1
  funext j S a
  fin_cases j
  · obtain rfl := fig248s_infoSet0 S
    have := z0 0 (by decide)
    have := z0 2 (by decide)
    fin_cases a <;> simp [fig248sPure] <;> linarith
  · obtain rfl := fig248s_infoSet1 S
    have := z1 0 (by decide)
    have := z1 2 (by decide)
    fin_cases a <;> simp [fig248sPure] <;> linarith

/-- In the simultaneous-move version of Figure 248.1 the pure profile `(a, a)` is a Nash
equilibrium for `a = A, C` (and `B`). -/
theorem fig248s_isBehavNE (a : Fin 3) (ha : a = 0 ∨ a = 2) :
    fig248sForm.IsBehavNE fig248s_finite fig248s_h0 fig248sPay (fig248sPure a) := by
  refine ⟨fun j => fig248sPure_isBehavioral j a, fun i β' hβ' => ?_⟩
  rw [fig248s_behavPayoff, fig248s_behavPayoff]
  fin_cases i
  · have hn := (hβ' fig248sS0).1
    have hs0 := (hβ' fig248sS0).2.2
    rw [Fin.sum_univ_three] at hs0
    rcases ha with rfl | rfl <;> simp [Fin.sum_univ_three, fig248sPure, fig248sW, fig248U₁]
    all_goals nlinarith [hn 0, hn 1, hn 2]
  · have hn := (hβ' fig248sS1).1
    have hs1 := (hβ' fig248sS1).2.2
    rw [Fin.sum_univ_three] at hs1
    rcases ha with rfl | rfl <;> simp [Fin.sum_univ_three, fig248sPure, fig248sW, fig248U₂]
    all_goals nlinarith [hn 0, hn 1, hn 2]

/-- **Claim** (O&R, §12.5.2, p. 251). In the simultaneous-move extensive game whose strategic
form is Figure 248.1, `(A, A)` and `(C, C)` are the strategy profiles of sequential equilibria
(every Nash equilibrium of a simultaneous-move game is, claim 12.5.o) but are not trembling hand
perfect equilibria; the only trembling hand perfect equilibrium is `(B, B)`. So the converse of
Proposition 251.2 fails. -/
theorem claim_12_5_p :
    (∃ μ, IsSeqEquilibrium fig248sForm fig248s_finite fig248s_h0 fig248sPay (fig248sPure 0) μ) ∧
    (∃ μ, IsSeqEquilibrium fig248sForm fig248s_finite fig248s_h0 fig248sPay (fig248sPure 2) μ) ∧
    ¬IsTHPExt fig248sForm fig248s_finite fig248s_h0 fig248sPay (fig248sPure 0) ∧
    ¬IsTHPExt fig248sForm fig248s_finite fig248s_h0 fig248sPay (fig248sPure 2) ∧
    ∀ β, IsTHPExt fig248sForm fig248s_finite fig248s_h0 fig248sPay β ↔ β = fig248sPure 1 := by
  have hN : ChanceFullSupport fig248sForm := chanceFullSupport_of_noChance _ fig248s_noChance
  have hreach : ∀ a : Fin 3, ∀ j (S : fig248sForm.InfoSet j),
      0 < ∑ h ∈ infoFinset fig248sForm fig248s_finite S.1,
        fig248sForm.behavOutcome fig248s_finite fig248s_h0 fig248sPay (fig248sPure a) h := by
    intro a j S
    fin_cases j
    · obtain rfl := fig248s_infoSet0 S
      have e : infoFinset fig248sForm fig248s_finite fig248sS0.1 = {[]} := by
        ext h
        rw [mem_infoFinset]
        change h ∈ fig248sInfo [] ↔ _
        simp [fig248sInfo]
      rw [e, Finset.sum_singleton, ImperfectGameForm.behavOutcome_nil]
      exact one_pos
    · obtain rfl := fig248s_infoSet1 S
      have e : infoFinset fig248sForm fig248s_finite fig248sS1.1 = {[0], [1], [2]} := by
        ext h
        rw [mem_infoFinset]
        change h ∈ fig248sInfo [0] ↔ _
        simp [fig248sInfo]
      rw [e, Finset.sum_insert (by decide), Finset.sum_pair (by decide), (fig248s_bo _ 0 0).1,
        (fig248s_bo _ 1 0).1, (fig248s_bo _ 2 0).1]
      fin_cases a <;> simp [fig248sPure]
  have hchance : ∀ a : Fin 3, ∀ g, fig248sForm.base.IsChanceHistory g →
      0 < fig248sForm.behavOutcome fig248s_finite fig248s_h0 fig248sPay (fig248sPure a) g :=
    fun _ g hc => absurd hc.2 (fig248s_noChance g)
  have hB : IsTHPExt fig248sForm fig248s_finite fig248s_h0 fig248sPay (fig248sPure 1) := by
    obtain ⟨β, hβ⟩ := corollary_253_2_thp fig248sForm fig248s_finite fig248s_h0 fig248sPay
    rwa [fig248s_eq_of_isTHPExt hβ] at hβ
  have hne : ∀ a : Fin 3, a ≠ 1 → fig248sPure a ≠ fig248sPure 1 := by
    intro a ha he
    have := congrFun (congrFun (congrFun he 0) fig248sS0) a
    simp [fig248sPure, ha] at this
  refine ⟨claim_12_5_o _ _ _ _ fig248s_hasPerfectRecall hN (fig248s_isBehavNE 0 (Or.inl rfl))
      (hreach 0) (hchance 0),
    claim_12_5_o _ _ _ _ fig248s_hasPerfectRecall hN (fig248s_isBehavNE 2 (Or.inr rfl))
      (hreach 2) (hchance 2),
    fun h => hne 0 (by decide) (fig248s_eq_of_isTHPExt h),
    fun h => hne 2 (by decide) (fig248s_eq_of_isTHPExt h),
    fun β => ⟨fig248s_eq_of_isTHPExt, fun h => h ▸ hB⟩⟩

/-! ### Corollary 253.2 and Proposition 251.2 without full support of chance

Chance chooses `0` with probability `1` (ending the game) and `1` with probability `0`; after
`1` the single player chooses `0` or `1`. The game is finite, has perfect information (hence
perfect recall), and has a trembling hand perfect equilibrium, but no sequential equilibrium:
the player's information set `{1}` has probability `0` under every profile, so the Bayes
beliefs there are `0` along every sequence and cannot converge to a probability measure. -/

/-- The histories of the counterexample. -/
def pfHist : List (List (Fin 2)) := [[], [0], [1], [1, 0], [1, 1]]

/-- Chance moves at the start, the player after chance's `1`. -/
def pfPlayer : List (Fin 2) → Option (Fin 1)
  | [] => none
  | _ => some 0

/-- The game form of the counterexample: chance's move `1` has probability `0`. -/
noncomputable abbrev pfBase : ChanceGameForm (Fin 1) (Fin 2) where
  form := ExtensiveGameForm.ofList pfHist (by decide) (by decide) pfPlayer
  chance _ _ := PMF.pure 0
  chance_mem h hc a ha := by
    clear ha
    obtain ⟨⟨⟨y, hy, rfl⟩, -⟩, hp⟩ := hc
    have key : ∀ a, ∀ h ∈ pfHist, pfPlayer h = none → h ++ [a] ∈ pfHist := by decide
    exact ExtensiveGameForm.mem_ofList.mpr (key a h hy hp)

/-- The counterexample as a game with perfect information. -/
noncomputable abbrev pfForm : ImperfectGameForm (Fin 1) (Fin 2) := ofChance pfBase

/-- Payoffs (immaterial): zero. -/
def pfPay : Fin 1 → pfForm.base.form.Terminal → ℝ := fun _ _ => 0

theorem pf_mem_H {h : List (Fin 2)} : h ∈ pfForm.base.form.H ↔ h ∈ pfHist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem pf_finite : pfForm.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite pfHist (by decide) (by decide) _)

theorem pf_chance : pfForm.base.IsChanceHistory [] :=
  ⟨⟨pf_mem_H.mpr (by decide), 0, pf_mem_H.mpr (by decide)⟩, rfl⟩

theorem pf_h0 : pfForm.base.form.IsNonterminal [] := pf_chance.1

theorem pf_hm : MovesAt pfForm.base 0 [1] :=
  (movesAt_iff_list (L := pfHist) (P := pfPlayer) (fun _ => Iff.rfl) (fun _ => rfl)).mpr
    (by decide)

/-- The player's information set `{1}`. -/
noncomputable abbrev pfS : pfForm.InfoSet 0 := pfForm.infoOf pf_hm

theorem pf_infoFinset : infoFinset pfForm pf_finite pfS.1 = {[1]} := by
  ext h
  rw [mem_infoFinset, Finset.mem_singleton]
  exact Set.mem_singleton_iff

/-- The information set `{1}` is reached with probability `0` under every profile. -/
theorem pf_behavOutcome (β : (j : Fin 1) → pfForm.InfoSet j → Fin 2 → ℝ) :
    pfForm.behavOutcome pf_finite pf_h0 pfPay β [1] = 0 := by
  have e := pfForm.behavOutcome_append_chance pf_finite pf_h0 pfPay β pf_chance 1
  rw [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul] at e
  rw [e]
  change (PMF.pure (0 : Fin 2) 1).toReal = 0
  simp [PMF.pure_apply]

theorem pf_not_chanceFullSupport : ¬ChanceFullSupport pfForm := by
  intro h
  apply h [] pf_chance 1 (pf_mem_H.mpr (by decide))
  change PMF.pure (0 : Fin 2) 1 = 0
  simp [PMF.pure_apply]

/-- The counterexample has no sequential equilibrium. -/
theorem pf_no_seqEquilibrium :
    ¬∃ β μ, IsSeqEquilibrium pfForm pf_finite pf_h0 pfPay β μ := by
  rintro ⟨β, μ, ⟨-, hμ⟩, -, βs, -, -, hbel⟩
  have hlim := hbel 0 pfS [1] (Set.mem_singleton _)
  have e : ∀ n, bayesBeliefs pfForm pf_finite pf_h0 pfPay (βs n) 0 pfS [1] = 0 := by
    intro n
    simp only [bayesBeliefs, pf_infoFinset, Finset.sum_singleton, pf_behavOutcome, div_zero]
  simp only [e] at hlim
  have h0 : μ 0 pfS [1] = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  have h1 := (hμ 0 pfS).2
  rw [pf_infoFinset, Finset.sum_singleton, h0] at h1
  exact zero_ne_one h1

/-- **Corollary 253.2** (O&R, p. 253) as printed is false: the counterexample is a finite
extensive game with perfect recall that has a trembling hand perfect equilibrium but no
sequential equilibrium (a chance move of probability `0` leads to an information set; the
correct statement assumes chance moves with full support, `corollary_253_2`). The same game
refutes claim 12.2.k as printed. -/
theorem corollary_253_2_printed_false :
    pfForm.HasPerfectRecall ∧ ¬ChanceFullSupport pfForm ∧
      (∃ β, IsTHPExt pfForm pf_finite pf_h0 pfPay β) ∧
      ¬∃ β μ, IsSeqEquilibrium pfForm pf_finite pf_h0 pfPay β μ :=
  ⟨ofChance_hasPerfectRecall _, pf_not_chanceFullSupport,
    corollary_253_2_thp pfForm pf_finite pf_h0 pfPay, pf_no_seqEquilibrium⟩

/-- **Proposition 251.2** (O&R, p. 251) as printed is false without full support of chance: in
the counterexample (finite, perfect recall) there is a trembling hand perfect equilibrium `β`
for which no belief system makes `(β, μ)` a sequential equilibrium. -/
theorem proposition_251_2_printed_false :
    pfForm.HasPerfectRecall ∧ ∃ β, IsTHPExt pfForm pf_finite pf_h0 pfPay β ∧
      ¬∃ μ, IsSeqEquilibrium pfForm pf_finite pf_h0 pfPay β μ := by
  obtain ⟨β, hβ⟩ := corollary_253_2_thp pfForm pf_finite pf_h0 pfPay
  exact ⟨ofChance_hasPerfectRecall _, β, hβ, fun ⟨μ, hμ⟩ => pf_no_seqEquilibrium ⟨β, μ, hμ⟩⟩

end OR.SequentialEquilibrium
