/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORImperfectInformation.NashSplit

/-!
# Exercises 217.1 and 217.3 (O&R, p. 217)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 11, end of §11.5.

* **Exercise 217.1** (Figure 217.1, `fig217Form`; actions `ℓ = 0`, `r = 1`): player 1 chooses,
  player 2 chooses without observing her, player 1 chooses again without remembering anything;
  she wins (`1, -1`) iff the three actions agree. A behavioral strategy of player 1 assures her
  winning probability `1/4` and no more (`exercise_217_1_a`: `min(pq, (1-p)(1-q)) ≤ 1/4`), while
  the mixed strategy `½ (ℓ, ℓ) + ½ (r, r)` assures her `1/2` (`exercise_217_1_b`).
* **Exercise 217.3** (the card game, `cardForm`): formulation as an extensive game with imperfect
  information (`exercise_217_3_a`: chance deals `H` or `L`, player 1 observes it, player 2 does
  not, perfect recall), and its Nash equilibria (`exercise_217_3_b`, `exercise_217_3_b_mixed`):
  the unique behavioral equilibrium has player 1 claim `H` with probability `1` holding `H` and
  `3/5` holding `L`, and player 2 insist with probability `2/5`; the unique mixed equilibrium is
  `3/5 (claim, claim) + 2/5 (claim, announce)` against `2/5 insist + 3/5 concede`; player 1's
  expected payoff is `3/5`.
-/

namespace OR.ImperfectInformation

open OR.StrategicGames OR.PerfectInformation Function

/-! ### Figure 217.1 -/

/-- The histories of Figure 217.1 (`ℓ = 0`, `r = 1`): three moves. -/
def fig217Hist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1],
    [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]

/-- Player 2 (`1`) moves after one move, player 1 (`0`) otherwise. -/
def fig217Player : List (Fin 2) → Fin 2
  | [_] => 1
  | _ => 0

/-- The histories and player function of Figure 217.1 (no chance moves). -/
noncomputable abbrev fig217Base : ChanceGameForm (Fin 2) (Fin 2) :=
  ofListNoChance fig217Hist (by decide) (by decide) fig217Player

/-- The information sets of Figure 217.1: `{∅}`, `{ℓ, r}` and the four histories of length two. -/
def fig217Info : List (Fin 2) → List (List (Fin 2))
  | [] => [[]]
  | [_] => [[0], [1]]
  | [_, _] => [[0, 0], [0, 1], [1, 0], [1, 1]]
  | _ => []

/-- **Figure 217.1** (O&R, p. 217): the game form of Exercise 217.1. -/
noncomputable abbrev fig217Form : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists fig217Base fig217Hist (fun h => some (fig217Player h)) (fun _ => Iff.rfl)
    (fun _ => rfl) fig217Info (by decide)

open Classical in
/-- The payoffs of Figure 217.1: `(1, -1)` after `(ℓ, ℓ, ℓ)` and `(r, r, r)`, `(0, 0)`
otherwise. -/
noncomputable def fig217Pay : Fin 2 → fig217Form.base.form.Terminal → ℝ :=
  fun i z => if z.1 = Sum.inl [0, 0, 0] ∨ z.1 = Sum.inl [1, 1, 1] then
    (if i = 0 then 1 else -1) else 0

theorem fig217_mem_H {h : List (Fin 2)} : h ∈ fig217Form.base.form.H ↔ h ∈ fig217Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem fig217_finite : fig217Form.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite fig217Hist (by decide) (by decide) _)

theorem fig217_movesAt_iff {i : Fin 2} {h : List (Fin 2)} :
    MovesAt fig217Form.base i h ↔ (h = [] ∧ i = 0) ∨ ((h = [0] ∨ h = [1]) ∧ i = 1) ∨
      ((h = [0, 0] ∨ h = [0, 1] ∨ h = [1, 0] ∨ h = [1, 1]) ∧ i = 0) := by
  rw [movesAt_iff_list (L := fig217Hist) (P := fun h => some (fig217Player h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl | rfl | rfl, rfl⟩) <;> decide

theorem fig217_hm0 : MovesAt fig217Form.base 0 [] := fig217_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem fig217_hmA (x : Fin 2) : MovesAt fig217Form.base 1 [x] := by
  refine fig217_movesAt_iff.mpr (Or.inr (Or.inl ⟨?_, rfl⟩))
  fin_cases x <;> simp

theorem fig217_hmB (x y : Fin 2) : MovesAt fig217Form.base 0 [x, y] := by
  refine fig217_movesAt_iff.mpr (Or.inr (Or.inr ⟨?_, rfl⟩))
  fin_cases x <;> fin_cases y <;> simp

theorem fig217_h0 : fig217Form.base.form.IsNonterminal [] := fig217_hm0.1

theorem fig217_infoOfA (x : Fin 2) : fig217Form.infoOf (fig217_hmA x) =
    fig217Form.infoOf (fig217_hmA 0) := by
  fin_cases x <;> exact Subtype.ext rfl

theorem fig217_infoOfB (x y : Fin 2) : fig217Form.infoOf (fig217_hmB x y) =
    fig217Form.infoOf (fig217_hmB 0 0) := by
  fin_cases x <;> fin_cases y <;> exact Subtype.ext rfl

theorem fig217_terminal_iff {z : List (Fin 2)} :
    fig217Form.base.form.IsFiniteTerminal z ↔ ∃ x y w : Fin 2, z = [x, y, w] := by
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ fig217Hist, (∀ a : Fin 2, z ++ [a] ∉ fig217Hist) →
        ∃ x y w : Fin 2, z = [x, y, w] := by decide
    exact key z (fig217_mem_H.mp hz) fun a h => ht a (fig217_mem_H.mpr h)
  · rintro ⟨x, y, w, rfl⟩
    refine ⟨fig217_mem_H.mpr ?_, fun a ha => ?_⟩
    · fin_cases x <;> fin_cases y <;> fin_cases w <;> decide
    · have h := fig217_mem_H.mp ha
      fin_cases x <;> fin_cases y <;> fin_cases w <;> fin_cases a <;> simp [fig217Hist] at h

theorem fig217_termSet : fig217Form.termSet fig217_finite =
    {[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]} := by
  ext z
  rw [fig217Form.mem_termSet, fig217_terminal_iff]
  constructor
  · rintro ⟨x, y, w, rfl⟩
    fin_cases x <;> fin_cases y <;> fin_cases w <;> simp
  · intro hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, rfl⟩

/-- Both actions are available at every information set of Figure 217.1. -/
theorem fig217_actionsAt {j : Fin 2} (S : fig217Form.InfoSet j) (a : Fin 2) :
    a ∈ fig217Form.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rw [fig217Form.actionsAt_info hm, ExtensiveGameForm.mem_actionSet, fig217_mem_H]
  rcases fig217_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨rfl | rfl, -⟩ |
      ⟨rfl | rfl | rfl | rfl, -⟩ <;>
    · revert a
      decide

/-- The payoffs of Figure 217.1 on the terminal histories. -/
theorem fig217_liftPayoff (x y w : Fin 2) :
    fig217Form.base.liftPayoff (fig217Pay 0) [x, y, w] =
      if [x, y, w] = [0, 0, 0] ∨ [x, y, w] = [1, 1, 1] then 1 else 0 := by
  have hz := fig217_terminal_iff.mpr ⟨x, y, w, rfl⟩
  simp only [ChanceGameForm.liftPayoff, hz, ↓reduceDIte, fig217Pay, Sum.inl.injEq, ↓reduceIte]

theorem fig217_n0 : ¬ MovesAt fig217Form.base 1 [] := fun h => by
  have := fig217_hm0.unique h
  exact absurd this (by decide)

theorem fig217_nA (x : Fin 2) : ¬ MovesAt fig217Form.base 0 [x] := fun h => by
  have := (fig217_hmA x).unique h
  exact absurd this (by decide)

theorem fig217_nB (x y : Fin 2) : ¬ MovesAt fig217Form.base 1 [x, y] := fun h => by
  have := (fig217_hmB x y).unique h
  exact absurd this (by decide)

/-- Player 1's factor of a behavioral strategy at `(x, y, w)` in Figure 217.1:
`β(∅)(x) · β(I)(w)` (`I` her second information set). -/
theorem fig217_weight0 (u : Fin 2 → fig217Form.base.form.Terminal → ℝ)
    (β : fig217Form.InfoSet 0 → Fin 2 → ℝ) (x y w : Fin 2) :
    fig217Form.behavWeight fig217_finite fig217_h0 u 0 β [x, y, w] =
      β (fig217Form.infoOf fig217_hm0) x * β (fig217Form.infoOf (fig217_hmB 0 0)) w := by
  have e1 := fig217Form.behavWeight_append_movesAt fig217_finite fig217_h0 u β fig217_hm0 x
  have e2 := fig217Form.behavWeight_append_of_not fig217_finite fig217_h0 u β
    (fig217_hmA x).1 (fig217_nA x) y
  have e3 := fig217Form.behavWeight_append_movesAt fig217_finite fig217_h0 u β
    (fig217_hmB x y) w
  simp only [List.nil_append, List.cons_append, ImperfectGameForm.behavWeight_nil, one_mul,
    ImperfectGameForm.behavAt, fig217_infoOfB] at e1 e2 e3
  rw [e3, e2, e1]

/-- Player 2's factor of a behavioral strategy at `(x, y, w)` in Figure 217.1: `β(J)(y)`. -/
theorem fig217_weight1 (u : Fin 2 → fig217Form.base.form.Terminal → ℝ)
    (β : fig217Form.InfoSet 1 → Fin 2 → ℝ) (x y w : Fin 2) :
    fig217Form.behavWeight fig217_finite fig217_h0 u 1 β [x, y, w] =
      β (fig217Form.infoOf (fig217_hmA 0)) y := by
  have e1 := fig217Form.behavWeight_append_of_not fig217_finite fig217_h0 u β fig217_h0
    fig217_n0 x
  have e2 := fig217Form.behavWeight_append_movesAt fig217_finite fig217_h0 u β
    (fig217_hmA x) y
  have e3 := fig217Form.behavWeight_append_of_not fig217_finite fig217_h0 u β
    (fig217_hmB x y).1 (fig217_nB x y) w
  simp only [List.nil_append, List.cons_append, ImperfectGameForm.behavWeight_nil,
    ImperfectGameForm.behavAt, fig217_infoOfA] at e1 e2 e3
  rw [e3, e2, e1, one_mul]

/-- There are no chance moves in Figure 217.1: chance's factor is `1`. -/
theorem fig217_chanceWeight (u : Fin 2 → fig217Form.base.form.Terminal → ℝ) (x y w : Fin 2) :
    fig217Form.chanceWeight fig217_finite fig217_h0 u [x, y, w] = 1 := by
  have e1 := (fig217Form.chanceWeight_append fig217_finite fig217_h0 u x).2 0 fig217_hm0
  have e2 := (fig217Form.chanceWeight_append fig217_finite fig217_h0 u y).2 1 (fig217_hmA x)
  have e3 := (fig217Form.chanceWeight_append fig217_finite fig217_h0 u w).2 0 (fig217_hmB x y)
  simp only [List.nil_append, List.cons_append] at e1 e2 e3
  rw [e3, e2, e1]
  rfl

/-- The behavioral outcome in Figure 217.1: `O(β)(x, y, w) = β₁(∅)(x) · β₂(J)(y) · β₁(I)(w)`. -/
theorem fig217_behavOutcome (β : (j : Fin 2) → fig217Form.InfoSet j → Fin 2 → ℝ)
    (x y w : Fin 2) :
    fig217Form.behavOutcome fig217_finite fig217_h0 fig217Pay β [x, y, w] =
      β 0 (fig217Form.infoOf fig217_hm0) x * β 1 (fig217Form.infoOf (fig217_hmA 0)) y *
        β 0 (fig217Form.infoOf (fig217_hmB 0 0)) w := by
  rw [fig217Form.behavOutcome_eq_prod, Fin.prod_univ_two, fig217_weight0, fig217_weight1,
    fig217_chanceWeight]
  ring

/-- Player 1's payoff from a behavioral profile is her probability of winning,
`O(β)(ℓ, ℓ, ℓ) + O(β)(r, r, r)`. -/
theorem fig217_behavPayoff (β : (j : Fin 2) → fig217Form.InfoSet j → Fin 2 → ℝ) :
    fig217Form.behavPayoff fig217_finite fig217_h0 fig217Pay β 0 =
      fig217Form.behavOutcome fig217_finite fig217_h0 fig217Pay β [0, 0, 0] +
        fig217Form.behavOutcome fig217_finite fig217_h0 fig217Pay β [1, 1, 1] := by
  unfold ImperfectGameForm.behavPayoff
  rw [fig217_termSet]
  simp only [Finset.mem_insert, Finset.mem_singleton, List.cons.injEq, and_true, Fin.isValue,
    zero_ne_one, one_ne_zero, and_false, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, fig217_liftPayoff, true_or, or_true, ↓reduceIte,
    mul_one, mul_zero, zero_add]

/-- A behavioral strategy of Figure 217.1 puts `1 - β(0)` on `r`. -/
theorem fig217_beh_one {j : Fin 2} {β : fig217Form.InfoSet j → Fin 2 → ℝ}
    (hβ : fig217Form.IsBehavioral j β) (S : fig217Form.InfoSet j) : β S 1 = 1 - β S 0 := by
  have := (hβ S).2.2
  rw [Fin.sum_univ_two] at this
  linarith

/-- The behavioral strategy choosing `ℓ` with probability `p` at every information set. -/
def fig217Beh {j : Fin 2} (p : ℝ) : fig217Form.InfoSet j → Fin 2 → ℝ :=
  fun _ a => if a = 0 then p else 1 - p

theorem fig217Beh_isBehavioral {j : Fin 2} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    fig217Form.IsBehavioral j (fig217Beh p) := by
  intro S
  refine ⟨fun a => ?_, fun a ha => absurd (fig217_actionsAt S a) ha, ?_⟩
  · unfold fig217Beh
    split_ifs <;> linarith
  · simp [fig217Beh, Fin.sum_univ_two]

/-- **Exercise 217.1** (O&R, p. 217), behavioral strategies. In the strictly competitive game of
Figure 217.1 player 1's payoff is her probability of winning (`O(β)(ℓℓℓ) + O(β)(rrr)`); her
best behavioral strategy assures her a payoff of `1` with probability `1/4`: some behavioral
strategy (`ℓ` with probability `1/2` at both information sets) wins with probability at least
`1/4` whatever player 2 does, and against every behavioral strategy of player 1 player 2 has a
behavioral (indeed pure) strategy holding her winning probability to at most `1/4`. -/
theorem exercise_217_1_a :
    (∀ β, fig217Form.behavPayoff fig217_finite fig217_h0 fig217Pay β 0 =
      fig217Form.behavOutcome fig217_finite fig217_h0 fig217Pay β [0, 0, 0] +
        fig217Form.behavOutcome fig217_finite fig217_h0 fig217Pay β [1, 1, 1]) ∧
    (∃ β₁, fig217Form.IsBehavioral 0 β₁ ∧ ∀ β, β 0 = β₁ → fig217Form.IsBehavioral 1 (β 1) →
      1 / 4 ≤ fig217Form.behavPayoff fig217_finite fig217_h0 fig217Pay β 0) ∧
    ∀ β, fig217Form.IsBehavioral 0 (β 0) → ∃ β₂, fig217Form.IsBehavioral 1 β₂ ∧
      fig217Form.behavPayoff fig217_finite fig217_h0 fig217Pay (update β 1 β₂) 0 ≤ 1 / 4 := by
  have hpay : ∀ β : (j : Fin 2) → fig217Form.InfoSet j → Fin 2 → ℝ,
      fig217Form.IsBehavioral 0 (β 0) → fig217Form.IsBehavioral 1 (β 1) →
      fig217Form.behavPayoff fig217_finite fig217_h0 fig217Pay β 0 =
        β 0 (fig217Form.infoOf fig217_hm0) 0 * β 1 (fig217Form.infoOf (fig217_hmA 0)) 0 *
            β 0 (fig217Form.infoOf (fig217_hmB 0 0)) 0 +
          (1 - β 0 (fig217Form.infoOf fig217_hm0) 0) *
            (1 - β 1 (fig217Form.infoOf (fig217_hmA 0)) 0) *
              (1 - β 0 (fig217Form.infoOf (fig217_hmB 0 0)) 0) := by
    intro β h0 h1
    rw [fig217_behavPayoff, fig217_behavOutcome, fig217_behavOutcome, fig217_beh_one h0,
      fig217_beh_one h1, fig217_beh_one h0]
  refine ⟨fig217_behavPayoff, ⟨fig217Beh (1 / 2), fig217Beh_isBehavioral (by norm_num)
    (by norm_num), fun β hβ0 hβ1 => ?_⟩, fun β hβ0 => ?_⟩
  · have h0 : fig217Form.IsBehavioral 0 (β 0) := by
      rw [hβ0]
      exact fig217Beh_isBehavioral (by norm_num) (by norm_num)
    rw [hpay β h0 hβ1, hβ0]
    simp only [fig217Beh, ↓reduceIte]
    nlinarith
  · set p := β 0 (fig217Form.infoOf fig217_hm0) 0
    set q := β 0 (fig217Form.infoOf (fig217_hmB 0 0)) 0
    have hp := ((hβ0 (fig217Form.infoOf fig217_hm0)).1 0)
    have hp1 := ((hβ0 (fig217Form.infoOf fig217_hm0)).1 1)
    have hq := ((hβ0 (fig217Form.infoOf (fig217_hmB 0 0))).1 0)
    have hq1 := ((hβ0 (fig217Form.infoOf (fig217_hmB 0 0))).1 1)
    rw [fig217_beh_one hβ0] at hp1 hq1
    have hupd0 : ∀ β₂ : fig217Form.InfoSet 1 → Fin 2 → ℝ, update β 1 β₂ 0 = β 0 :=
      fun β₂ => update_of_ne (by decide) _ _
    have key : ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
        fig217Form.behavPayoff fig217_finite fig217_h0 fig217Pay (update β 1 (fig217Beh c)) 0 =
          p * c * q + (1 - p) * (1 - c) * (1 - q) := by
      intro c hc0 hc1
      have b0 : fig217Form.IsBehavioral 0 (update β 1 (fig217Beh c) 0) := by
        rw [hupd0]
        exact hβ0
      have b1 : fig217Form.IsBehavioral 1 (update β 1 (fig217Beh c) 1) := by
        rw [update_self]
        exact fig217Beh_isBehavioral hc0 hc1
      rw [hpay _ b0 b1, hupd0, update_self]
      simp [fig217Beh, p, q]
    by_cases hpq : p * q ≤ 1 / 4
    · refine ⟨fig217Beh 1, fig217Beh_isBehavioral (by norm_num) le_rfl, ?_⟩
      rw [key 1 (by norm_num) le_rfl]
      nlinarith
    · refine ⟨fig217Beh 0, fig217Beh_isBehavioral le_rfl (by norm_num), ?_⟩
      rw [key 0 le_rfl (by norm_num)]
      push Not at hpq
      have a1 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
      have a2 : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
      have a3 : (p * (1 - p)) * (q * (1 - q)) ≤ 1 / 16 := by
        have := mul_le_mul a1 a2 (by nlinarith) (by norm_num)
        linarith
      by_contra hc
      push Not at hc
      have : 1 / 16 < (p * q) * ((1 - p) * (1 - q)) := by
        have := mul_lt_mul'' hpq (by linarith : 1 / 4 < 1 * (1 - p) * (1 - q)) (by norm_num)
          (by norm_num)
        linarith
      nlinarith

/-- Player 1's pure strategy taking the action `c` at both her information sets. -/
def fig217Pure (c : Fin 2) : fig217Form.PureStrategy 0 := fun S => ⟨c, fig217_actionsAt S c⟩

/-- The mixed strategy `½ (ℓ, ℓ) + ½ (r, r)` of player 1 in Figure 217.1. -/
noncomputable def fig217Mixed :
    (fig217Form.toMWG fig217_finite fig217_h0 fig217Pay).PureStrategy 0 → ℝ :=
  fun t => 1 / 2 * MWG.NoncooperativeGames.pureMixed
      (fig217Form.toMWGStrategy fig217_finite fig217_h0 fig217Pay 0 (fig217Pure 0)) t +
    1 / 2 * MWG.NoncooperativeGames.pureMixed
      (fig217Form.toMWGStrategy fig217_finite fig217_h0 fig217Pay 0 (fig217Pure 1)) t

theorem fig217Mixed_isMixed : MWG.NoncooperativeGames.IsMixedStrategy fig217Mixed := by
  have h0 := MWG.NoncooperativeGames.isMixedStrategy_pureMixed
    (fig217Form.toMWGStrategy fig217_finite fig217_h0 fig217Pay 0 (fig217Pure 0))
  have h1 := MWG.NoncooperativeGames.isMixedStrategy_pureMixed
    (fig217Form.toMWGStrategy fig217_finite fig217_h0 fig217Pay 0 (fig217Pure 1))
  refine ⟨fun t => ?_, ?_⟩
  · have := h0.1 t
    have := h1.1 t
    unfold fig217Mixed
    positivity
  · unfold fig217Mixed
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0.2, h1.2]
    norm_num

/-- **Exercise 217.1** (O&R, p. 217), mixed strategies. The mixed strategy `½ (ℓ, ℓ) + ½ (r, r)`
of player 1 assures her the payoff `1` with probability `1/2`: against every mixed strategy of
player 2 her expected payoff (her probability of winning) is `1/2`. -/
theorem exercise_217_1_b :
    MWG.NoncooperativeGames.IsMixedStrategy fig217Mixed ∧
    ∀ σ, σ 0 = fig217Mixed → MWG.NoncooperativeGames.IsMixedStrategy (σ 1) →
      fig217Form.mixedPayoff fig217_finite fig217_h0 fig217Pay σ 0 = 1 / 2 := by
  refine ⟨fig217Mixed_isMixed, fun σ hσ0 hσ1 => ?_⟩
  have w0 : ∀ x y w : Fin 2,
      fig217Form.mixedWeight fig217_finite fig217_h0 fig217Pay (σ 0) [x, y, w] =
        1 / 2 * ((if x = 0 then 1 else 0) * (if w = 0 then 1 else 0)) +
          1 / 2 * ((if x = 1 then 1 else 0) * (if w = 1 then 1 else 0)) := by
    intro x y w
    rw [hσ0, fig217Form.mixedWeight_eq_sum]
    unfold fig217Mixed MWG.NoncooperativeGames.pureMixed
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply,
      fig217_weight0]
    rcases (by fin_cases x <;> simp : x = 0 ∨ x = 1) with rfl | rfl <;>
      rcases (by fin_cases w <;> simp : w = 0 ∨ w = 1) with rfl | rfl <;>
      simp [ImperfectGameForm.pureBehav, fig217Pure]
  set R : Fin 2 → ℝ := fun y => ∑ t, σ 1 t * (if
    ((fig217Form.toMWGStrategy fig217_finite fig217_h0 fig217Pay 1).symm t
      (fig217Form.infoOf (fig217_hmA 0))).1 = y then 1 else 0) with hR
  have w1 : ∀ x y w : Fin 2,
      fig217Form.mixedWeight fig217_finite fig217_h0 fig217Pay (σ 1) [x, y, w] = R y := by
    intro x y w
    rw [fig217Form.mixedWeight_eq_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [fig217_weight1]
    rfl
  have hR1 : R 0 + R 1 = 1 := by
    have hc : ∀ c : Fin 2, ((if c = 0 then 1 else 0) + (if c = 1 then 1 else 0) : ℝ) = 1 := by
      intro c
      fin_cases c <;> simp
    rw [hR]
    simp only
    rw [← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) hσ1.2
    rw [← mul_add, hc, mul_one]
  have hO : ∀ x y w : Fin 2,
      fig217Form.mixedOutcome fig217_finite fig217_h0 fig217Pay σ [x, y, w] =
        fig217Form.mixedWeight fig217_finite fig217_h0 fig217Pay (σ 0) [x, y, w] * R y := by
    intro x y w
    rw [(fig217Form.claim_11_4_c fig217_finite fig217_h0 fig217Pay σ).2.1, Fin.prod_univ_two,
      fig217_chanceWeight, w1, one_mul]
  unfold ImperfectGameForm.mixedPayoff
  rw [fig217_termSet]
  simp only [Finset.mem_insert, Finset.mem_singleton, List.cons.injEq, and_true, Fin.isValue,
    zero_ne_one, one_ne_zero, and_false, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, fig217_liftPayoff, true_or, or_true, ↓reduceIte,
    mul_one, mul_zero, add_zero, zero_add, hO, w0]
  norm_num
  linarith

/-! ### Exercise 217.3: the card game -/

/-- The histories of the card game (`H = 0`, `L = 1` dealt by chance; player 1 announces `L`
(`2`) or claims `H` (`3`); after a claim player 2 concedes (`4`) or insists (`5`)). -/
def cardHist : List (List (Fin 6)) :=
  [[], [0], [1], [0, 2], [0, 3], [1, 2], [1, 3], [0, 3, 4], [0, 3, 5], [1, 3, 4], [1, 3, 5]]

/-- Chance deals the card, then player 1 (`0`) moves, then player 2 (`1`). -/
def cardPlayer : List (Fin 6) → Option (Fin 2)
  | [] => none
  | [_] => some 0
  | _ => some 1

/-- The deal: `H` and `L` with probability `1/2` each. -/
noncomputable def cardDeal : PMF (Fin 6) :=
  PMF.ofFintype (fun a => if a = 0 ∨ a = 1 then 2⁻¹ else 0) (by
    simp [Fin.sum_univ_succ, ENNReal.inv_two_add_inv_two])

theorem cardDeal_ne_zero {a : Fin 6} (ha : cardDeal a ≠ 0) : a = 0 ∨ a = 1 := by
  revert ha
  fin_cases a <;> simp [cardDeal]

/-- The histories, player function and chance move of the card game. -/
noncomputable abbrev cardBase : ChanceGameForm (Fin 2) (Fin 6) where
  form := ExtensiveGameForm.ofList cardHist (by decide) (by decide) cardPlayer
  chance _ _ := cardDeal
  chance_mem h hc a ha := by
    obtain ⟨⟨⟨y, hy, rfl⟩, -⟩, hp⟩ := hc
    have key : ∀ a : Fin 6, a = 0 ∨ a = 1 → ∀ h ∈ cardHist, cardPlayer h = none →
        h ++ [a] ∈ cardHist := by decide
    exact ExtensiveGameForm.mem_ofList.mpr (key a (cardDeal_ne_zero ha) h hy hp)

/-- The information sets of the card game: player 1 sees her card (`{H}`, `{L}`), player 2 does
not (`{(H, claim), (L, claim)}`). -/
def cardInfo : List (Fin 6) → List (List (Fin 6))
  | [0] => [[0]]
  | [1] => [[1]]
  | [0, 3] => [[0, 3], [1, 3]]
  | [1, 3] => [[0, 3], [1, 3]]
  | _ => []

/-- **Exercise 217.3** (O&R, p. 217): the card game as an extensive game form with imperfect
information. -/
noncomputable abbrev cardForm : ImperfectGameForm (Fin 2) (Fin 6) :=
  ofLists cardBase cardHist cardPlayer (fun _ => Iff.rfl) (fun _ => rfl) cardInfo (by decide)

open Classical in
/-- Player 1's payoff after a terminal history of the card game: `-1` after announcing `L`, `1`
if player 2 concedes, `4` or `-4` if he insists and the card is `H` or `L`. -/
noncomputable def cardValue (z : List (Fin 6)) : ℝ :=
  if z = [0, 2] ∨ z = [1, 2] then -1 else if z = [0, 3, 4] ∨ z = [1, 3, 4] then 1
    else if z = [0, 3, 5] then 4 else if z = [1, 3, 5] then -4 else 0

/-- The payoffs of the card game (zero-sum: player 2 gets `-cardValue`). -/
noncomputable def cardPay : Fin 2 → cardForm.base.form.Terminal → ℝ :=
  fun i z => (if i = 0 then 1 else -1) * Sum.elim cardValue (fun _ => 0) z.1

theorem card_mem_H {h : List (Fin 6)} : h ∈ cardForm.base.form.H ↔ h ∈ cardHist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem card_finite : cardForm.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite cardHist (by decide) (by decide) _)

theorem card_movesAt_iff {i : Fin 2} {h : List (Fin 6)} :
    MovesAt cardForm.base i h ↔ ((h = [0] ∨ h = [1]) ∧ i = 0) ∨
      ((h = [0, 3] ∨ h = [1, 3]) ∧ i = 1) := by
  rw [movesAt_iff_list (L := cardHist) (P := cardPlayer) (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) <;> decide

theorem card_chance : cardForm.base.IsChanceHistory [] :=
  ⟨⟨card_mem_H.mpr (by decide), 0, card_mem_H.mpr (by decide)⟩, rfl⟩

theorem card_h0 : cardForm.base.form.IsNonterminal [] := card_chance.1

theorem card_deal (c : Fin 6) (hc : c = 0 ∨ c = 1) :
    (cardForm.base.chance [] card_chance c).toReal = 1 / 2 := by
  rcases hc with rfl | rfl <;> change (cardDeal _).toReal = _ <;> simp [cardDeal]

theorem card_hmH : MovesAt cardForm.base 0 [0] := card_movesAt_iff.mpr (Or.inl ⟨Or.inl rfl, rfl⟩)

theorem card_hmL : MovesAt cardForm.base 0 [1] := card_movesAt_iff.mpr (Or.inl ⟨Or.inr rfl, rfl⟩)

theorem card_hmC0 : MovesAt cardForm.base 1 [0, 3] :=
  card_movesAt_iff.mpr (Or.inr ⟨Or.inl rfl, rfl⟩)

theorem card_hmC1 : MovesAt cardForm.base 1 [1, 3] :=
  card_movesAt_iff.mpr (Or.inr ⟨Or.inr rfl, rfl⟩)

/-- Player 1's information set `{H}`. -/
noncomputable abbrev cardIH : cardForm.InfoSet 0 := cardForm.infoOf card_hmH

/-- Player 1's information set `{L}`. -/
noncomputable abbrev cardIL : cardForm.InfoSet 0 := cardForm.infoOf card_hmL

/-- Player 2's information set `{(H, claim), (L, claim)}`. -/
noncomputable abbrev cardJ : cardForm.InfoSet 1 := cardForm.infoOf card_hmC0

theorem card_infoOfC1 : cardForm.infoOf card_hmC1 = cardJ := Subtype.ext rfl

theorem card_nil_mem_IH : [0] ∈ cardIH.1 := by
  change [0] ∈ cardInfo [0]
  decide

theorem card_nil_not_mem_IL : [0] ∉ cardIL.1 := fun h =>
  absurd (show [0] ∈ cardInfo [1] from h) (by decide)

/-- Player 1 has the two information sets `{H}` and `{L}`. -/
theorem card_infoSet0 (S : cardForm.InfoSet 0) : S = cardIH ∨ S = cardIL := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases card_movesAt_iff.mp hm with ⟨rfl | rfl, -⟩ | ⟨-, h1⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd h1 (by decide)

/-- Player 2 has the single information set `{(H, claim), (L, claim)}`. -/
theorem card_infoSet1 (S : cardForm.InfoSet 1) : S = cardJ := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases card_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨rfl | rfl, -⟩
  · exact absurd h1 (by decide)
  · rfl
  · exact card_infoOfC1

theorem card_actionsAt0 (S : cardForm.InfoSet 0) (a : Fin 6) :
    a ∈ cardForm.actionsAt S.1 ↔ a = 2 ∨ a = 3 := by
  rcases card_infoSet0 S with rfl | rfl
  · change a ∈ cardForm.actionsAt (cardForm.info [0]) ↔ _
    rw [cardForm.actionsAt_info card_hmH, ExtensiveGameForm.mem_actionSet, card_mem_H]
    revert a
    decide
  · change a ∈ cardForm.actionsAt (cardForm.info [1]) ↔ _
    rw [cardForm.actionsAt_info card_hmL, ExtensiveGameForm.mem_actionSet, card_mem_H]
    revert a
    decide

theorem card_actionsAt1 (S : cardForm.InfoSet 1) (a : Fin 6) :
    a ∈ cardForm.actionsAt S.1 ↔ a = 4 ∨ a = 5 := by
  rw [card_infoSet1 S]
  change a ∈ cardForm.actionsAt (cardForm.info [0, 3]) ↔ _
  rw [cardForm.actionsAt_info card_hmC0, ExtensiveGameForm.mem_actionSet, card_mem_H]
  revert a
  decide

theorem card_terminal_iff {z : List (Fin 6)} :
    cardForm.base.form.IsFiniteTerminal z ↔ z = [0, 2] ∨ z = [1, 2] ∨ z = [0, 3, 4] ∨
      z = [0, 3, 5] ∨ z = [1, 3, 4] ∨ z = [1, 3, 5] := by
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ cardHist, (∀ a : Fin 6, z ++ [a] ∉ cardHist) →
        z = [0, 2] ∨ z = [1, 2] ∨ z = [0, 3, 4] ∨ z = [0, 3, 5] ∨ z = [1, 3, 4] ∨
          z = [1, 3, 5] := by decide
    exact key z (card_mem_H.mp hz) fun a h => ht a (card_mem_H.mpr h)
  · intro hz
    refine ⟨card_mem_H.mpr ?_, fun a ha => ?_⟩
    · rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have h := card_mem_H.mp ha
      clear ha
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> revert h <;> revert a <;> decide

theorem card_termSet : cardForm.termSet card_finite =
    {[0, 2], [1, 2], [0, 3, 4], [0, 3, 5], [1, 3, 4], [1, 3, 5]} := by
  ext z
  rw [cardForm.mem_termSet, card_terminal_iff]
  simp

/-- The payoffs on the terminal histories: `vᵢ(z) = ± cardValue z`. -/
theorem card_liftPayoff (i : Fin 2) {z : List (Fin 6)}
    (hz : cardForm.base.form.IsFiniteTerminal z) :
    cardForm.base.liftPayoff (cardPay i) z = (if i = 0 then 1 else -1) * cardValue z := by
  simp only [ChanceGameForm.liftPayoff, hz, ↓reduceDIte, cardPay, Sum.elim_inl]

/-- The behavioral outcome of the card game: each card has probability `1/2`, then player 1's
and player 2's choices multiply. -/
theorem card_behavOutcome (β : (j : Fin 2) → cardForm.InfoSet j → Fin 6 → ℝ) :
    (∀ d, cardForm.behavOutcome card_finite card_h0 cardPay β [0, d] = 1 / 2 * β 0 cardIH d) ∧
    (∀ d, cardForm.behavOutcome card_finite card_h0 cardPay β [1, d] = 1 / 2 * β 0 cardIL d) ∧
    (∀ e, cardForm.behavOutcome card_finite card_h0 cardPay β [0, 3, e] =
      1 / 2 * β 0 cardIH 3 * β 1 cardJ e) ∧
    (∀ e, cardForm.behavOutcome card_finite card_h0 cardPay β [1, 3, e] =
      1 / 2 * β 0 cardIL 3 * β 1 cardJ e) := by
  have hc : ∀ c : Fin 6, c = 0 ∨ c = 1 →
      cardForm.behavOutcome card_finite card_h0 cardPay β [c] = 1 / 2 := by
    intro c hc
    have := cardForm.behavOutcome_append_chance card_finite card_h0 cardPay β card_chance c
    rw [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul, card_deal c hc] at this
    exact this
  have h1 : ∀ d, cardForm.behavOutcome card_finite card_h0 cardPay β [0, d] =
      1 / 2 * β 0 cardIH d := by
    intro d
    have := cardForm.behavOutcome_append_movesAt card_finite card_h0 cardPay β card_hmH d
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at this
    rw [this, hc 0 (Or.inl rfl)]
  have h2 : ∀ d, cardForm.behavOutcome card_finite card_h0 cardPay β [1, d] =
      1 / 2 * β 0 cardIL d := by
    intro d
    have := cardForm.behavOutcome_append_movesAt card_finite card_h0 cardPay β card_hmL d
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at this
    rw [this, hc 1 (Or.inr rfl)]
  refine ⟨h1, h2, fun e => ?_, fun e => ?_⟩
  · have := cardForm.behavOutcome_append_movesAt card_finite card_h0 cardPay β card_hmC0 e
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at this
    rw [this, h1]
  · have := cardForm.behavOutcome_append_movesAt card_finite card_h0 cardPay β card_hmC1 e
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
      card_infoOfC1] at this
    rw [this, h2]

/-- Player 1's expected payoff in the card game when she claims `H` with probability `a` holding
`H` and `b` holding `L` and player 2 insists with probability `c`. -/
noncomputable def cardF (a b c : ℝ) : ℝ :=
  1 / 2 * (a * (2 + 3 * c) - 1) + 1 / 2 * (b * (2 - 5 * c) - 1)

/-- A behavioral strategy of player 1 announces `L` with the remaining probability. -/
theorem card_beh0 {β : cardForm.InfoSet 0 → Fin 6 → ℝ} (hβ : cardForm.IsBehavioral 0 β)
    (S : cardForm.InfoSet 0) : β S 2 = 1 - β S 3 := by
  obtain ⟨-, hz, hs⟩ := hβ S
  have z : ∀ a : Fin 6, a ≠ 2 → a ≠ 3 → β S a = 0 := fun a h2 h3 =>
    hz a fun h => by rcases (card_actionsAt0 S a).mp h with h | h <;> contradiction
  rw [Fin.sum_univ_six, z 0 (by decide) (by decide), z 1 (by decide) (by decide),
    z 4 (by decide) (by decide), z 5 (by decide) (by decide)] at hs
  linarith

/-- A behavioral strategy of player 2 concedes with the remaining probability. -/
theorem card_beh1 {β : cardForm.InfoSet 1 → Fin 6 → ℝ} (hβ : cardForm.IsBehavioral 1 β)
    (S : cardForm.InfoSet 1) : β S 4 = 1 - β S 5 := by
  obtain ⟨-, hz, hs⟩ := hβ S
  have z : ∀ a : Fin 6, a ≠ 4 → a ≠ 5 → β S a = 0 := fun a h4 h5 =>
    hz a fun h => by rcases (card_actionsAt1 S a).mp h with h | h <;> contradiction
  rw [Fin.sum_univ_six, z 0 (by decide) (by decide), z 1 (by decide) (by decide),
    z 2 (by decide) (by decide), z 3 (by decide) (by decide)] at hs
  linarith

/-- The expected payoffs of a behavioral profile of the card game: `cardF a b c` to player 1 and
its negative to player 2. -/
theorem card_behavPayoff {β : (j : Fin 2) → cardForm.InfoSet j → Fin 6 → ℝ}
    (hβ0 : cardForm.IsBehavioral 0 (β 0)) (hβ1 : cardForm.IsBehavioral 1 (β 1)) :
    cardForm.behavPayoff card_finite card_h0 cardPay β 0 =
        cardF (β 0 cardIH 3) (β 0 cardIL 3) (β 1 cardJ 5) ∧
      cardForm.behavPayoff card_finite card_h0 cardPay β 1 =
        -cardF (β 0 cardIH 3) (β 0 cardIL 3) (β 1 cardJ 5) := by
  obtain ⟨h1, h2, h3, h4⟩ := card_behavOutcome β
  have key : ∀ i : Fin 2, cardForm.behavPayoff card_finite card_h0 cardPay β i =
      (if i = 0 then 1 else -1) * cardF (β 0 cardIH 3) (β 0 cardIL 3) (β 1 cardJ 5) := by
    intro i
    unfold ImperfectGameForm.behavPayoff
    rw [card_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have hl : ∀ z, cardForm.base.form.IsFiniteTerminal z →
        cardForm.base.liftPayoff (cardPay i) z = (if i = 0 then 1 else -1) * cardValue z :=
      fun z hz => card_liftPayoff i hz
    rw [hl [0, 2] (card_terminal_iff.mpr (by simp)), hl [1, 2] (card_terminal_iff.mpr (by simp)),
      hl [0, 3, 4] (card_terminal_iff.mpr (by simp)),
      hl [0, 3, 5] (card_terminal_iff.mpr (by simp)),
      hl [1, 3, 4] (card_terminal_iff.mpr (by simp)),
      hl [1, 3, 5] (card_terminal_iff.mpr (by simp))]
    rw [h1, h2, h3, h3, h4, h4, card_beh0 hβ0, card_beh0 hβ0, card_beh1 hβ1]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp only [cardValue, cardF] <;> norm_num <;> linarith
  exact ⟨by rw [key 0]; simp, by rw [key 1]; simp⟩

open Classical in
/-- Player 1's behavioral strategy claiming `H` with probability `a` holding `H` and `b`
holding `L`. -/
noncomputable def cardBeh0 (a b : ℝ) : cardForm.InfoSet 0 → Fin 6 → ℝ := fun S x =>
  if [0] ∈ S.1 then (if x = 3 then a else if x = 2 then 1 - a else 0)
  else (if x = 3 then b else if x = 2 then 1 - b else 0)

/-- Player 2's behavioral strategy insisting with probability `c`. -/
noncomputable def cardBeh1 (c : ℝ) : cardForm.InfoSet 1 → Fin 6 → ℝ := fun _ x =>
  if x = 5 then c else if x = 4 then 1 - c else 0

theorem cardBeh0_apply (a b : ℝ) : cardBeh0 a b cardIH 3 = a ∧ cardBeh0 a b cardIL 3 = b := by
  simp [cardBeh0, card_nil_mem_IH, card_nil_not_mem_IL]

theorem cardBeh0_isBehavioral {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    cardForm.IsBehavioral 0 (cardBeh0 a b) := by
  intro S
  refine ⟨fun x => ?_, fun x hx => ?_, ?_⟩
  · unfold cardBeh0
    split_ifs <;> linarith
  · have h2 : x ≠ 2 := fun h => hx ((card_actionsAt0 S x).mpr (Or.inl h))
    have h3 : x ≠ 3 := fun h => hx ((card_actionsAt0 S x).mpr (Or.inr h))
    simp [cardBeh0, h2, h3]
  · unfold cardBeh0
    split_ifs <;> simp [Fin.sum_univ_six]

theorem cardBeh1_isBehavioral {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    cardForm.IsBehavioral 1 (cardBeh1 c) := by
  intro S
  refine ⟨fun x => ?_, fun x hx => ?_, ?_⟩
  · unfold cardBeh1
    split_ifs <;> linarith
  · have h4 : x ≠ 4 := fun h => hx ((card_actionsAt1 S x).mpr (Or.inl h))
    have h5 : x ≠ 5 := fun h => hx ((card_actionsAt1 S x).mpr (Or.inr h))
    simp [cardBeh1, h4, h5]
  · simp [cardBeh1, Fin.sum_univ_six]

/-- The card game has perfect recall: player 1's information sets are singletons, and neither
player has moved before reaching any of his information sets. -/
theorem card_perfectRecall : cardForm.HasPerfectRecall := by
  refine cardForm.hasPerfectRecall_iff.mpr ⟨fun i h hm h' hh' hp => ?_,
    fun i h hm h' _ p a hpa hmp => ?_⟩
  · change h' ∈ cardInfo h at hh'
    rcases card_movesAt_iff.mp hm with ⟨rfl | rfl, -⟩ | ⟨rfl | rfl, -⟩
    · obtain rfl : h' = [0] := by simpa [cardInfo] using hh'
      rfl
    · obtain rfl : h' = [1] := by simpa [cardInfo] using hh'
      rfl
    · rcases (by simpa [cardInfo] using hh' : h' = [0, 3] ∨ h' = [1, 3]) with rfl | rfl
      · rfl
      · exact absurd hp (by decide)
    · rcases (by simpa [cardInfo] using hh' : h' = [0, 3] ∨ h' = [1, 3]) with rfl | rfl
      · exact absurd hp (by decide)
      · rfl
  · exfalso
    have hl := hpa.length_le
    rw [List.length_append, List.length_singleton] at hl
    rcases card_movesAt_iff.mp hm with ⟨hh, rfl⟩ | ⟨hh, rfl⟩ <;>
      rcases card_movesAt_iff.mp hmp with ⟨hq, hi⟩ | ⟨hq, hi⟩ <;>
      first
      | exact absurd hi (by decide)
      | (rcases hh with rfl | rfl <;> rcases hq with rfl | rfl <;> simp at hl)

/-- **Exercise 217.3 (a)** (O&R, p. 217). The parlor game as an extensive game with imperfect
information (`cardForm`, payoffs `cardPay`): chance deals `H` or `L` with probability `1/2`
each; player 1 sees her card (information sets `{H}` and `{L}`) and announces `L` or claims
`H`; after a claim player 2, who does not see the card (information set
`{(H, claim), (L, claim)}`), concedes or insists; player 1 receives `-1` after announcing `L`,
`1` if player 2 concedes, `4` if he insists and the card is `H`, `-4` if it is `L`, and player 2
the negative. The game has perfect recall. -/
theorem exercise_217_3_a :
    cardForm.base.IsChanceHistory [] ∧
    (∀ c, c = 0 ∨ c = 1 → (cardForm.base.chance [] card_chance c).toReal = 1 / 2) ∧
    (∀ i h, MovesAt cardForm.base i h ↔ ((h = [0] ∨ h = [1]) ∧ i = 0) ∨
      ((h = [0, 3] ∨ h = [1, 3]) ∧ i = 1)) ∧
    cardForm.info [0] = {[0]} ∧ cardForm.info [1] = {[1]} ∧
    cardForm.info [0, 3] = {[0, 3], [1, 3]} ∧ cardForm.info [1, 3] = {[0, 3], [1, 3]} ∧
    (∀ z, cardForm.base.form.IsFiniteTerminal z ↔ z = [0, 2] ∨ z = [1, 2] ∨ z = [0, 3, 4] ∨
      z = [0, 3, 5] ∨ z = [1, 3, 4] ∨ z = [1, 3, 5]) ∧
    (cardValue [0, 2] = -1 ∧ cardValue [1, 2] = -1 ∧ cardValue [0, 3, 4] = 1 ∧
      cardValue [1, 3, 4] = 1 ∧ cardValue [0, 3, 5] = 4 ∧ cardValue [1, 3, 5] = -4) ∧
    (∀ i z, cardForm.base.form.IsFiniteTerminal z →
      cardForm.base.liftPayoff (cardPay i) z = (if i = 0 then 1 else -1) * cardValue z) ∧
    cardForm.HasPerfectRecall := by
  refine ⟨card_chance, card_deal, fun _ _ => card_movesAt_iff, ?_, ?_, ?_, ?_,
    fun _ => card_terminal_iff, ?_, fun i _ hz => card_liftPayoff i hz, card_perfectRecall⟩
  · ext x
    change x ∈ cardInfo [0] ↔ _
    simp [cardInfo]
  · ext x
    change x ∈ cardInfo [1] ↔ _
    simp [cardInfo]
  · ext x
    change x ∈ cardInfo [0, 3] ↔ _
    simp [cardInfo]
  · ext x
    change x ∈ cardInfo [1, 3] ↔ _
    simp [cardInfo]
  · simp [cardValue]

/-- The behavioral equilibrium of the card game: player 1 claims `H` for sure holding `H` and with
probability `3/5` holding `L`; player 2 insists with probability `2/5`. -/
noncomputable def cardNE : (j : Fin 2) → cardForm.InfoSet j → Fin 6 → ℝ :=
  update (update (fun j => cardForm.pureBehav (cardForm.somePure j)) 0 (cardBeh0 1 (3 / 5))) 1
    (cardBeh1 (2 / 5))

theorem cardNE_zero : cardNE 0 = cardBeh0 1 (3 / 5) := by
  simp [cardNE]

theorem cardNE_one : cardNE 1 = cardBeh1 (2 / 5) := by
  simp [cardNE]

/-- **Exercise 217.3 (b)** (O&R, p. 217), behavioral strategies. The Nash equilibria in
behavioral strategies of the card game are exactly the profiles in which player 1 claims `H`
with probability `1` holding `H` and with probability `3/5` holding `L`, and player 2 insists
with probability `2/5` (`cardNE`); player 1's expected payoff in equilibrium is `3/5`. -/
theorem exercise_217_3_b :
    (∀ β, cardForm.IsBehavNE card_finite card_h0 cardPay β ↔
      (cardForm.IsBehavioral 0 (β 0) ∧ cardForm.IsBehavioral 1 (β 1)) ∧
        β 0 cardIH 3 = 1 ∧ β 0 cardIL 3 = 3 / 5 ∧ β 1 cardJ 5 = 2 / 5) ∧
    cardForm.IsBehavNE card_finite card_h0 cardPay cardNE ∧
    ∀ β, cardForm.IsBehavNE card_finite card_h0 cardPay β →
      cardForm.behavPayoff card_finite card_h0 cardPay β 0 = 3 / 5 := by
  have hu0 : ∀ (β : (j : Fin 2) → cardForm.InfoSet j → Fin 6 → ℝ) X, update β 0 X 1 = β 1 :=
    fun β X => update_of_ne (by decide) _ _
  have hu1 : ∀ (β : (j : Fin 2) → cardForm.InfoSet j → Fin 6 → ℝ) X, update β 1 X 0 = β 0 :=
    fun β X => update_of_ne (by decide) _ _
  -- payoffs after a deviation
  have pay0 : ∀ (β : (j : Fin 2) → cardForm.InfoSet j → Fin 6 → ℝ),
      cardForm.IsBehavioral 1 (β 1) → ∀ β', cardForm.IsBehavioral 0 β' →
      cardForm.behavPayoff card_finite card_h0 cardPay (update β 0 β') 0 =
        cardF (β' cardIH 3) (β' cardIL 3) (β 1 cardJ 5) := by
    intro β h1 β' h0
    have b0 : cardForm.IsBehavioral 0 (update β 0 β' 0) := by rw [update_self]; exact h0
    have b1 : cardForm.IsBehavioral 1 (update β 0 β' 1) := by rw [hu0]; exact h1
    rw [(card_behavPayoff b0 b1).1, update_self, hu0]
  have pay1 : ∀ (β : (j : Fin 2) → cardForm.InfoSet j → Fin 6 → ℝ),
      cardForm.IsBehavioral 0 (β 0) → ∀ β', cardForm.IsBehavioral 1 β' →
      cardForm.behavPayoff card_finite card_h0 cardPay (update β 1 β') 1 =
        -cardF (β 0 cardIH 3) (β 0 cardIL 3) (β' cardJ 5) := by
    intro β h0 β' h1
    have b0 : cardForm.IsBehavioral 0 (update β 1 β' 0) := by rw [hu1]; exact h0
    have b1 : cardForm.IsBehavioral 1 (update β 1 β' 1) := by rw [update_self]; exact h1
    rw [(card_behavPayoff b0 b1).2, update_self, hu1]
  -- the range of the probabilities
  have r0 : ∀ {β : cardForm.InfoSet 0 → Fin 6 → ℝ}, cardForm.IsBehavioral 0 β →
      ∀ S, 0 ≤ β S 3 ∧ β S 3 ≤ 1 := fun hβ S => by
    have h2 := (hβ S).1 2
    rw [card_beh0 hβ S] at h2
    exact ⟨(hβ S).1 3, by linarith⟩
  have r1 : ∀ {β : cardForm.InfoSet 1 → Fin 6 → ℝ}, cardForm.IsBehavioral 1 β →
      ∀ S, 0 ≤ β S 5 ∧ β S 5 ≤ 1 := fun hβ S => by
    have h4 := (hβ S).1 4
    rw [card_beh1 hβ S] at h4
    exact ⟨(hβ S).1 5, by linarith⟩
  have hchar : ∀ β, cardForm.IsBehavNE card_finite card_h0 cardPay β ↔
      (cardForm.IsBehavioral 0 (β 0) ∧ cardForm.IsBehavioral 1 (β 1)) ∧
        β 0 cardIH 3 = 1 ∧ β 0 cardIL 3 = 3 / 5 ∧ β 1 cardJ 5 = 2 / 5 := by
    intro β
    constructor
    · rintro ⟨hβ, hdev⟩
      obtain ⟨ha0, ha1⟩ := r0 (hβ 0) cardIH
      obtain ⟨hb0, hb1⟩ := r0 (hβ 0) cardIL
      obtain ⟨hc0, hc1⟩ := r1 (hβ 1) cardJ
      set a := β 0 cardIH 3
      set b := β 0 cardIL 3
      set c := β 1 cardJ 5
      have hF : cardForm.behavPayoff card_finite card_h0 cardPay β 0 = cardF a b c :=
        (card_behavPayoff (hβ 0) (hβ 1)).1
      have hF1 : cardForm.behavPayoff card_finite card_h0 cardPay β 1 = -cardF a b c :=
        (card_behavPayoff (hβ 0) (hβ 1)).2
      have dev0 : ∀ a' b', 0 ≤ a' → a' ≤ 1 → 0 ≤ b' → b' ≤ 1 → cardF a' b' c ≤ cardF a b c := by
        intro a' b' h1 h2 h3 h4
        have := hdev 0 _ (cardBeh0_isBehavioral h1 h2 h3 h4)
        rwa [pay0 β (hβ 1) _ (cardBeh0_isBehavioral h1 h2 h3 h4), (cardBeh0_apply a' b').1,
          (cardBeh0_apply a' b').2, hF] at this
      have dev1 : ∀ c', 0 ≤ c' → c' ≤ 1 → cardF a b c ≤ cardF a b c' := by
        intro c' h1 h2
        have := hdev 1 _ (cardBeh1_isBehavioral h1 h2)
        rw [pay1 β (hβ 0) _ (cardBeh1_isBehavioral h1 h2), hF1] at this
        simp only [cardBeh1, ↓reduceIte] at this
        linarith
      have ea : a = 1 := by
        have := dev0 1 b (by norm_num) le_rfl hb0 hb1
        unfold cardF at this
        nlinarith
      have eb : b = 3 / 5 := by
        rcases lt_trichotomy b (3 / 5) with hb | hb | hb
        · have h1 := dev1 0 le_rfl (by norm_num)
          unfold cardF at h1
          rw [ea] at h1
          have ec : c = 0 := by nlinarith
          have h2 := dev0 1 1 (by norm_num) le_rfl (by norm_num) le_rfl
          unfold cardF at h2
          rw [ea, ec] at h2
          nlinarith
        · exact hb
        · have h1 := dev1 1 (by norm_num) le_rfl
          unfold cardF at h1
          rw [ea] at h1
          have ec : c = 1 := by nlinarith
          have h2 := dev0 1 0 (by norm_num) le_rfl le_rfl (by norm_num)
          unfold cardF at h2
          rw [ea, ec] at h2
          nlinarith
      have ec : c = 2 / 5 := by
        have h1 := dev0 1 1 (by norm_num) le_rfl (by norm_num) le_rfl
        have h2 := dev0 1 0 (by norm_num) le_rfl le_rfl (by norm_num)
        unfold cardF at h1 h2
        rw [ea, eb] at h1 h2
        linarith
      exact ⟨⟨hβ 0, hβ 1⟩, ea, eb, ec⟩
    · rintro ⟨⟨h0, h1⟩, ea, eb, ec⟩
      refine ⟨fun j => ?_, fun i β' hβ' => ?_⟩
      · fin_cases j
        · exact h0
        · exact h1
      · have hF : cardForm.behavPayoff card_finite card_h0 cardPay β 0 =
            cardF 1 (3 / 5) (2 / 5) := by
          rw [(card_behavPayoff h0 h1).1, ea, eb, ec]
        have hF1 : cardForm.behavPayoff card_finite card_h0 cardPay β 1 =
            -cardF 1 (3 / 5) (2 / 5) := by
          rw [(card_behavPayoff h0 h1).2, ea, eb, ec]
        fin_cases i
        · simp only [Fin.zero_eta]
          rw [pay0 β h1 β' hβ', hF, ec]
          obtain ⟨-, ha1⟩ := r0 hβ' cardIH
          unfold cardF
          nlinarith
        · simp only [Fin.mk_one]
          rw [pay1 β h0 β' hβ', hF1, ea, eb]
          unfold cardF
          nlinarith
  refine ⟨hchar, (hchar cardNE).mpr ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, fun β hβ => ?_⟩
  · rw [cardNE_zero]
    exact cardBeh0_isBehavioral (by norm_num) le_rfl (by norm_num) (by norm_num)
  · rw [cardNE_one]
    exact cardBeh1_isBehavioral (by norm_num) (by norm_num)
  · rw [cardNE_zero]
    exact (cardBeh0_apply _ _).1
  · rw [cardNE_zero]
    exact (cardBeh0_apply _ _).2
  · rw [cardNE_one]
    simp [cardBeh1]
  · obtain ⟨⟨h0, h1⟩, ea, eb, ec⟩ := (hchar β).mp hβ
    rw [(card_behavPayoff h0 h1).1, ea, eb, ec]
    unfold cardF
    norm_num

/-! #### Mixed strategies in the card game -/

/-- Player 1's factor in the card game: `β(I_c)(d)` after `(c, d)`, `β(I_c)(claim)` after
`(c, claim, e)`. -/
theorem card_weight0 (β : cardForm.InfoSet 0 → Fin 6 → ℝ) :
    (∀ d, cardForm.behavWeight card_finite card_h0 cardPay 0 β [0, d] = β cardIH d) ∧
    (∀ d, cardForm.behavWeight card_finite card_h0 cardPay 0 β [1, d] = β cardIL d) ∧
    (∀ e, cardForm.behavWeight card_finite card_h0 cardPay 0 β [1, 3, e] = β cardIL 3) := by
  have n0 : ¬ MovesAt cardForm.base 0 [] := fun h => h.not_chance card_chance
  have w : ∀ c : Fin 6, cardForm.behavWeight card_finite card_h0 cardPay 0 β [c] = 1 := by
    intro c
    have := cardForm.behavWeight_append_of_not card_finite card_h0 cardPay β card_h0 n0 c
    rwa [List.nil_append, ImperfectGameForm.behavWeight_nil] at this
  have wH : ∀ d, cardForm.behavWeight card_finite card_h0 cardPay 0 β [0, d] = β cardIH d := by
    intro d
    have := cardForm.behavWeight_append_movesAt card_finite card_h0 cardPay β card_hmH d
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at this
    rw [this, w, one_mul]
  have wL : ∀ d, cardForm.behavWeight card_finite card_h0 cardPay 0 β [1, d] = β cardIL d := by
    intro d
    have := cardForm.behavWeight_append_movesAt card_finite card_h0 cardPay β card_hmL d
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at this
    rw [this, w, one_mul]
  refine ⟨wH, wL, fun e => ?_⟩
  have n1 : ¬ MovesAt cardForm.base 0 [1, 3] := fun h => by
    have := card_hmC1.unique h
    exact absurd this (by decide)
  have := cardForm.behavWeight_append_of_not card_finite card_h0 cardPay β card_hmC1.1 n1 e
  simp only [List.cons_append, List.nil_append] at this
  rw [this, wL]

/-- Player 2's factor in the card game: `β(J)(e)` after `(H, claim, e)`. -/
theorem card_weight1 (β : cardForm.InfoSet 1 → Fin 6 → ℝ) (e : Fin 6) :
    cardForm.behavWeight card_finite card_h0 cardPay 1 β [0, 3, e] = β cardJ e := by
  have n0 : ¬ MovesAt cardForm.base 1 [] := fun h => h.not_chance card_chance
  have nH : ¬ MovesAt cardForm.base 1 [0] := fun h => by
    have := card_hmH.unique h
    exact absurd this (by decide)
  have e1 := cardForm.behavWeight_append_of_not card_finite card_h0 cardPay β card_h0 n0 0
  have e2 := cardForm.behavWeight_append_of_not card_finite card_h0 cardPay β card_hmH.1 nH 3
  have e3 := cardForm.behavWeight_append_movesAt card_finite card_h0 cardPay β card_hmC0 e
  simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavWeight_nil,
    ImperfectGameForm.behavAt] at e1 e2 e3
  rw [e3, e2, e1, one_mul]

/-- A pure strategy of player 1 is determined by her actions at `{H}` and `{L}`. -/
theorem card_pure0_ext {s s' : cardForm.PureStrategy 0} (h1 : (s cardIH).1 = (s' cardIH).1)
    (h2 : (s cardIL).1 = (s' cardIL).1) : s = s' := by
  funext S
  rcases card_infoSet0 S with rfl | rfl
  · exact Subtype.ext h1
  · exact Subtype.ext h2

/-- A pure strategy of player 2 is determined by his action at his information set. -/
theorem card_pure1_ext {s s' : cardForm.PureStrategy 1} (h : (s cardJ).1 = (s' cardJ).1) :
    s = s' := by
  funext S
  rw [card_infoSet1 S]
  exact Subtype.ext h

/-- In every Nash equilibrium in mixed strategies of the card game, player 1 plays
`(claim, claim)` with probability `3/5` and `(claim, announce)` with probability `2/5`, player 2
insists with probability `2/5`, and player 1's payoff is `3/5`. -/
theorem card_mixedNE_values
    {σ : (j : Fin 2) → (cardForm.toMWG card_finite card_h0 cardPay).PureStrategy j → ℝ}
    (hne : cardForm.IsMixedNE card_finite card_h0 cardPay σ) :
    (∀ t : cardForm.PureStrategy 0,
      σ 0 (cardForm.toMWGStrategy card_finite card_h0 cardPay 0 t) =
        (if (t cardIH).1 = 3 then 1 else 0) * (if (t cardIL).1 = 3 then 3 / 5 else 2 / 5)) ∧
    (∀ t : cardForm.PureStrategy 1,
      σ 1 (cardForm.toMWGStrategy card_finite card_h0 cardPay 1 t) =
        if (t cardJ).1 = 5 then 2 / 5 else 3 / 5) ∧
    cardForm.mixedPayoff card_finite card_h0 cardPay σ 0 = 3 / 5 := by
  classical
  choose β hβ hw using fun j => cardForm.exists_behav_weight_eq card_finite card_h0 cardPay
    card_perfectRecall (hne.1 j)
  have hbne := (cardForm.isMixedNE_iff_isBehavNE_of_weight card_finite card_h0 cardPay
    card_perfectRecall hne.1 hβ hw).mp hne
  obtain ⟨-, ea, eb, ec⟩ := (exercise_217_3_b.1 β).mp hbne
  set e0 := cardForm.toMWGStrategy card_finite card_h0 cardPay 0
  set e1 := cardForm.toMWGStrategy card_finite card_h0 cardPay 1
  let : Fintype (cardForm.PureStrategy 0) := Fintype.ofEquiv _ e0.symm
  let : Fintype (cardForm.PureStrategy 1) := Fintype.ofEquiv _ e1.symm
  have nn0 : ∀ t, 0 ≤ σ 0 (e0 t) := fun t => (hne.1 0).1 _
  have nn1 : ∀ t, 0 ≤ σ 1 (e1 t) := fun t => (hne.1 1).1 _
  have sum0 : ∀ z, cardForm.mixedWeight card_finite card_h0 cardPay (σ 0) z =
      ∑ t, σ 0 (e0 t) * cardForm.behavWeight card_finite card_h0 cardPay 0
        (cardForm.pureBehav t) z := by
    intro z
    rw [cardForm.mixedWeight_eq_sum, ← Equiv.sum_comp e0]
    simp only [e0, Equiv.symm_apply_apply]
  have sum1 : ∀ z, cardForm.mixedWeight card_finite card_h0 cardPay (σ 1) z =
      ∑ t, σ 1 (e1 t) * cardForm.behavWeight card_finite card_h0 cardPay 1
        (cardForm.pureBehav t) z := by
    intro z
    rw [cardForm.mixedWeight_eq_sum, ← Equiv.sum_comp e1]
    simp only [e1, Equiv.symm_apply_apply]
  have term : ∀ z, z = [0, 2] ∨ z = [1, 2] ∨ z = [0, 3, 4] ∨ z = [0, 3, 5] ∨ z = [1, 3, 4] ∨
      z = [1, 3, 5] → cardForm.base.form.IsFiniteTerminal z := fun z hz => card_terminal_iff.mpr hz
  -- the three sums for player 1 and two for player 2
  have hH2 : ∑ t : cardForm.PureStrategy 0, σ 0 (e0 t) * (if (t cardIH).1 = 2 then 1 else 0) =
      0 := by
    have := hw 0 [0, 2] (term _ (by simp))
    rw [sum0, (card_weight0 _).1, card_beh0 (hβ 0), ea] at this
    simp only [(card_weight0 _).1, ImperfectGameForm.pureBehav] at this
    linarith
  have hL3 : ∑ t : cardForm.PureStrategy 0, σ 0 (e0 t) * (if (t cardIL).1 = 3 then 1 else 0) =
      3 / 5 := by
    have := hw 0 [1, 3, 4] (term _ (by simp))
    rw [sum0, (card_weight0 _).2.2, eb] at this
    simp only [(card_weight0 _).2.2, ImperfectGameForm.pureBehav] at this
    linarith
  have hL2 : ∑ t : cardForm.PureStrategy 0, σ 0 (e0 t) * (if (t cardIL).1 = 2 then 1 else 0) =
      2 / 5 := by
    have := hw 0 [1, 2] (term _ (by simp))
    rw [sum0, (card_weight0 _).2.1, card_beh0 (hβ 0), eb] at this
    simp only [(card_weight0 _).2.1, ImperfectGameForm.pureBehav] at this
    linarith
  have hJ5 : ∑ t : cardForm.PureStrategy 1, σ 1 (e1 t) * (if (t cardJ).1 = 5 then 1 else 0) =
      2 / 5 := by
    have := hw 1 [0, 3, 5] (term _ (by simp))
    rw [sum1, card_weight1, ec] at this
    simp only [card_weight1, ImperfectGameForm.pureBehav] at this
    linarith
  have hJ4 : ∑ t : cardForm.PureStrategy 1, σ 1 (e1 t) * (if (t cardJ).1 = 4 then 1 else 0) =
      3 / 5 := by
    have := hw 1 [0, 3, 4] (term _ (by simp))
    rw [sum1, card_weight1, card_beh1 (hβ 1), ec] at this
    simp only [card_weight1, ImperfectGameForm.pureBehav] at this
    linarith
  -- strategies announcing `L` holding `H` have probability zero
  have z2 : ∀ t : cardForm.PureStrategy 0, (t cardIH).1 = 2 → σ 0 (e0 t) = 0 := by
    intro t ht
    have := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => mul_nonneg (nn0 t)
      (by split_ifs <;> norm_num)).mp hH2 t (Finset.mem_univ t)
    simpa [ht] using this
  have act0 : ∀ (t : cardForm.PureStrategy 0) S, (t S).1 = 2 ∨ (t S).1 = 3 :=
    fun t S => (card_actionsAt0 S _).mp (t S).2
  have act1 : ∀ (t : cardForm.PureStrategy 1) S, (t S).1 = 4 ∨ (t S).1 = 5 :=
    fun t S => (card_actionsAt1 S _).mp (t S).2
  -- the sum over the strategies taking `x` at `{L}` reduces to the one claiming at `{H}`
  have single0 : ∀ (t : cardForm.PureStrategy 0) (x : Fin 6), (t cardIH).1 = 3 →
      (t cardIL).1 = x →
      ∑ t' : cardForm.PureStrategy 0, σ 0 (e0 t') * (if (t' cardIL).1 = x then 1 else 0) =
        σ 0 (e0 t) := by
    intro t x hH hL
    rw [Finset.sum_eq_single t (fun t' _ hne' => ?_) (fun h => absurd (Finset.mem_univ t) h)]
    · simp [hL]
    · by_cases hx : (t' cardIL).1 = x
      · rcases act0 t' cardIH with h2 | h3
        · rw [z2 t' h2, zero_mul]
        · exact absurd (card_pure0_ext (h3.trans hH.symm) (hx.trans hL.symm)) hne'
      · simp [hx]
  have single1 : ∀ (t : cardForm.PureStrategy 1) (x : Fin 6), (t cardJ).1 = x →
      ∑ t' : cardForm.PureStrategy 1, σ 1 (e1 t') * (if (t' cardJ).1 = x then 1 else 0) =
        σ 1 (e1 t) := by
    intro t x hx
    rw [Finset.sum_eq_single t (fun t' _ hne' => ?_) (fun h => absurd (Finset.mem_univ t) h)]
    · simp [hx]
    · by_cases hx' : (t' cardJ).1 = x
      · exact absurd (card_pure1_ext (hx'.trans hx.symm)) hne'
      · simp [hx']
  refine ⟨fun t => ?_, fun t => ?_, ?_⟩
  · rcases act0 t cardIH with h2 | h3
    · rw [z2 t h2, h2]
      norm_num
    · rcases act0 t cardIL with l2 | l3
      · rw [← single0 t 2 h3 l2, hL2, h3, l2]
        norm_num
      · rw [← single0 t 3 h3 l3, hL3, h3, l3]
        norm_num
  · rcases act1 t cardJ with j4 | j5
    · rw [← single1 t 4 j4, hJ4, j4]
      norm_num
    · rw [← single1 t 5 j5, hJ5, j5]
      norm_num
  · rw [cardForm.mixedPayoff_eq_behavPayoff card_finite card_h0 cardPay hw]
    exact exercise_217_3_b.2.2 β hbne

/-- **Exercise 217.3 (b)** (O&R, p. 217), mixed strategies. The card game has a unique Nash
equilibrium in mixed strategies: player 1 claims `H` whatever her card with probability `3/5`
and claims `H` holding `H` but announces `L` holding `L` with probability `2/5` (she never
announces `L` holding `H`); player 2 insists with probability `2/5`. Player 1's expected payoff
is `3/5`. (Its outcome is that of the behavioral equilibrium `cardNE`, by perfect recall.) -/
theorem exercise_217_3_b_mixed :
    (∀ σ, cardForm.IsMixedNE card_finite card_h0 cardPay σ ↔
      (∀ t : cardForm.PureStrategy 0,
        σ 0 (cardForm.toMWGStrategy card_finite card_h0 cardPay 0 t) =
          (if (t cardIH).1 = 3 then 1 else 0) * (if (t cardIL).1 = 3 then 3 / 5 else 2 / 5)) ∧
      (∀ t : cardForm.PureStrategy 1,
        σ 1 (cardForm.toMWGStrategy card_finite card_h0 cardPay 1 t) =
          if (t cardJ).1 = 5 then 2 / 5 else 3 / 5)) ∧
    (∃ σ, cardForm.IsMixedNE card_finite card_h0 cardPay σ) ∧
    ∀ σ, cardForm.IsMixedNE card_finite card_h0 cardPay σ →
      cardForm.mixedPayoff card_finite card_h0 cardPay σ 0 = 3 / 5 := by
  obtain ⟨σs, hσs⟩ := cardForm.exists_isMixedNE card_finite card_h0 cardPay
  refine ⟨fun σ => ⟨fun h => ⟨(card_mixedNE_values h).1, (card_mixedNE_values h).2.1⟩,
    fun ⟨h0, h1⟩ => ?_⟩, ⟨σs, hσs⟩, fun σ h => (card_mixedNE_values h).2.2⟩
  obtain ⟨s0, s1, -⟩ := card_mixedNE_values hσs
  have e : σ = σs := by
    funext j t
    fin_cases j
    · obtain ⟨t', rfl⟩ := (cardForm.toMWGStrategy card_finite card_h0 cardPay 0).surjective t
      exact (h0 t').trans (s0 t').symm
    · obtain ⟨t', rfl⟩ := (cardForm.toMWGStrategy card_finite card_h0 cardPay 1).surjective t
      exact (h1 t').trans (s1 t').symm
  rw [e]
  exact hσs

end OR.ImperfectInformation
