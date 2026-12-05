/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORSequentialEquilibrium.TremblingExtensive
import ORSequentialEquilibrium.Examples3

/-!
# Example 252.1 (Selten's horse) and Figure 253.1 (O&R, §12.5.2, pp. 252-253)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.5.2 (pp. 252-253).

* **Example 252.1** (Selten's horse, `horseForm` of `Examples3`): `example_252_1_type1` (no Nash
  equilibrium of the first type is trembling hand perfect), `example_252_1_trembles` (the book's
  trembles `horseTrem`: completely mixed, with best responses `C`, `c` and indifference of player
  3, for `0 < ε ≤ 1/4`), `example_252_1_type2` (every Nash equilibrium of the second type is
  trembling hand perfect), `example_252_1_range` (`2ε / (1 - ε) < 1` iff `ε < 1/3`).
* **Figure 253.1** (`fig253Form`, perfect information): `claim_12_5_r` (`((L, r), R)` is a
  trembling hand perfect equilibrium of the extensive game, `fig253Trem`: player 1's second agent
  trembles more than player 2), `claim_12_5_s` (it is not one of the strategic form `fig253SF`,
  since `(L, r)` is weakly dominated by `(R, r)`).

## Departures

* Example 252.1: the printed trembles are valid only for small `ε` (`ε < 1/3` for `σ₂(d) < 1`, and
  `ε ≤ 1/4` when `β₃(R) = 1`); we use `εₙ = 1/(4(n+1))` (docs/corrections.md).
* The strategic form of Figure 253.1 is the printed table (`fig253U`).
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation MWG.NoncooperativeGames
  MWG.SimultaneousMoveGames OR.MixedCorrelatedEvolutionary Function Filter Topology

/-! ### Example 252.1: Selten's horse -/

theorem horse_noAbsentMindedness : horseForm.NoAbsentMindedness :=
  ofLists_noAbsentMindedness (by decide)

/-- Player 1's agent switches to `b`. -/
theorem horse_aupd0 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 3) :
    horseForm.behavPayoff horse_finite horse_h0 horsePay (agentUpdate horseForm β 0 horseS0 b) i =
      0 + 1 * ∑ a, b a * ![horseC β i, horseD β i] a := by
  rw [horse_behavPayoff, Fin.sum_univ_two]
  simp only [horseC, horseCd, horseD, agentUpdate_self,
    agentUpdate_of_ne _ _ (by decide : (1 : Fin 3) ≠ 0),
    agentUpdate_of_ne _ _ (by decide : (2 : Fin 3) ≠ 0), Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Player 2's agent switches to `b`. -/
theorem horse_aupd1 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 3) :
    horseForm.behavPayoff horse_finite horse_h0 horsePay (agentUpdate horseForm β 1 horseS1 b) i =
      β 0 horseS0 1 * horseD β i +
        β 0 horseS0 0 * ∑ a, b a * ![horseW [0, 0] i, horseCd β i] a := by
  rw [horse_behavPayoff, Fin.sum_univ_two]
  simp only [horseC, horseCd, horseD, agentUpdate_self,
    agentUpdate_of_ne _ _ (by decide : (0 : Fin 3) ≠ 1),
    agentUpdate_of_ne _ _ (by decide : (2 : Fin 3) ≠ 1), Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Player 3's agent switches to `b`. -/
theorem horse_aupd2 (β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 3) :
    horseForm.behavPayoff horse_finite horse_h0 horsePay (agentUpdate horseForm β 2 horseS2 b) i =
      β 0 horseS0 0 * β 1 horseS1 0 * horseW [0, 0] i + 1 * ∑ a, b a *
        (β 0 horseS0 0 * β 1 horseS1 1 * horseW [0, 1, a] i + β 0 horseS0 1 * horseW [1, a] i) := by
  rw [horse_behavPayoff, Fin.sum_univ_two]
  simp only [horseC, horseCd, horseD, agentUpdate_self,
    agentUpdate_of_ne _ _ (by decide : (0 : Fin 3) ≠ 2),
    agentUpdate_of_ne _ _ (by decide : (1 : Fin 3) ≠ 2)]
  ring

/-- **Example 252.1** (O&R, p. 252), first type: no Nash equilibrium of the first type
(`β₁(D) = 1`, `β₂(c) ≥ 1/3`, `β₃(L) = 1`) is trembling hand perfect: if player 1 chooses `C`
with positive probability and player 3 chooses `L` with probability close to `1`, then `d` is
better than `c` for player 2. -/
theorem example_252_1_type1 {β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ}
    (hq : 1 / 3 ≤ β 1 horseS1 0) (hr : β 2 horseS2 0 = 1) :
    ¬IsTHPExt horseForm horse_finite horse_h0 horsePay β := by
  intro h
  obtain ⟨hβ, βs, hcm, hlim, hbr⟩ :=
    (isTHPExt_iff_seq _ _ _ _ horse_noAbsentMindedness β).1 h
  have tl : ∀ j (S : horseForm.InfoSet j) a, Tendsto (fun n => βs n j S a) atTop
      (𝓝 (β j S a)) := fun j S a =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim j) S) a
  obtain ⟨n, hn⟩ := ((tl 2 horseS2 0).eventually
    (lt_mem_nhds (show (1 / 4 : ℝ) < β 2 horseS2 0 by rw [hr]; norm_num))).exists
  have hCd : horseCd (βs n) 1 = 4 * βs n 2 horseS2 0 := by
    simp only [horseCd, horseW]
    norm_num
    ring
  have e := agent_zero_of_lt horseForm (hβ 1 horseS1) (fun b => horse_aupd1 (βs n) b 1)
    ((hcm n).2 0 horseS0 0 (horse_actionsAt _ 0)) (c := 1)
    (fun a => by fin_cases a <;> simp [hCd, horseW]; linarith)
    (hbr n 1 horseS1 _ (isActionDist_pure _ (horse_actionsAt _ 1))) (a := 0)
    (by simp [hCd, horseW]; linarith)
  linarith

/-- The trembles of Example 252.1: `σ₁(D) = ε`, `σ₂(d) = 2ε / (1 - ε)`, `σ₃(R) = β₃(R)` if
`β₃(R) < 1` and `1 - ε` if `β₃(R) = 1` (here `r = β₃(R)`). -/
noncomputable def horseTrem (r ε : ℝ) : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ :=
  fun j _ => ![![1 - ε, ε], ![1 - 2 * ε / (1 - ε), 2 * ε / (1 - ε)],
    ![1 - (if r < 1 then r else 1 - ε), if r < 1 then r else 1 - ε]] j

theorem horseTrem_d_bounds {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    0 < 2 * ε / (1 - ε) ∧ 2 * ε / (1 - ε) ≤ 2 / 3 := by
  have h1 : 0 < 1 - ε := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ h1]
  linarith

/-- **Example 252.1** (O&R, p. 252), the book's trembles: for `0 < ε ≤ 1/4` and
`3/4 ≤ r` the profile `horseTrem r ε` is completely mixed, and against it player 1's
agent best responds with `C`, player 2's agent with `c`, and player 3's agent with every
strategy (`μ(D) = 1/3` makes player 3 indifferent: `L` and `R` both give `2ε`). -/
theorem example_252_1_trembles {r ε : ℝ} (hr : 3 / 4 ≤ r) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4) :
    IsCompletelyMixed horseForm (horseTrem r ε) ∧
    horseCd (horseTrem r ε) 1 ≤ horseW [0, 0] 1 ∧
    horseD (horseTrem r ε) 0 ≤ horseC (horseTrem r ε) 0 ∧
    (horseTrem r ε) 0 horseS0 0 * (horseTrem r ε) 1 horseS1 1 * horseW [0, 1, 0] 2 +
        (horseTrem r ε) 0 horseS0 1 * horseW [1, 0] 2 =
      (horseTrem r ε) 0 horseS0 0 * (horseTrem r ε) 1 horseS1 1 * horseW [0, 1, 1] 2 +
        (horseTrem r ε) 0 horseS0 1 * horseW [1, 1] 2 := by
  obtain ⟨hd, hd'⟩ := horseTrem_d_bounds hε hε'
  set ρ : ℝ := if r < 1 then r else 1 - ε with hρ
  have hρ1 : 3 / 4 ≤ ρ ∧ ρ < 1 := by
    rw [hρ]
    split_ifs with h
    · exact ⟨hr, h⟩
    · exact ⟨by linarith, by linarith⟩
  have h1 : (0 : ℝ) < 1 - ε := by linarith
  have hT : ∀ j S, horseTrem r ε j S = ![![1 - ε, ε], ![1 - 2 * ε / (1 - ε), 2 * ε / (1 - ε)],
      ![1 - ρ, ρ]] j := fun _ _ => rfl
  refine ⟨⟨fun j S => ⟨fun a => ?_, fun a ha => absurd (horse_actionsAt S a) ha, ?_⟩,
    fun j S a _ => ?_⟩, ?_, ?_, ?_⟩
  · rw [hT]
    fin_cases j <;> fin_cases a <;> simp <;> linarith
  · rw [hT, Fin.sum_univ_two]
    fin_cases j <;> simp
  · rw [hT]
    fin_cases j <;> fin_cases a <;> simp <;> linarith
  · simp only [horseCd, hT, horseW]
    norm_num
    linarith
  · simp only [horseC, horseCd, horseD, hT, horseW]
    norm_num
    nlinarith
  · simp only [hT, horseW]
    norm_num
    field_simp

/-- **Example 252.1** (O&R, p. 252), second type: every Nash equilibrium of the second type
(`β₁(C) = 1`, `β₂(c) = 1`, `β₃(R) ≥ 3/4`) is trembling hand perfect, through the book's
trembles `horseTrem` with `ε = εₙ → 0` (`εₙ ≤ 1/4`, so that `2ε / (1 - ε) < 1`). -/
theorem example_252_1_type2 {β : (j : Fin 3) → horseForm.InfoSet j → Fin 2 → ℝ}
    (hβ : ∀ j, horseForm.IsBehavioral j (β j)) (hp : β 0 horseS0 0 = 1)
    (hq : β 1 horseS1 0 = 1) (hr : 3 / 4 ≤ β 2 horseS2 1) :
    IsTHPExt horseForm horse_finite horse_h0 horsePay β := by
  have s0 := horse_beh_sum (hβ 0) horseS0
  have s1 := horse_beh_sum (hβ 1) horseS1
  have s2 := horse_beh_sum (hβ 2) horseS2
  have hr1 : β 2 horseS2 1 ≤ 1 := by linarith [(hβ 2 horseS2).1 0]
  set r := β 2 horseS2 1 with hrdef
  refine (isTHPExt_iff_seq _ _ _ _ horse_noAbsentMindedness β).2 ⟨hβ,
    fun n => horseTrem r (thpDTremble n), fun n => (example_252_1_trembles hr
      (thpDTremble_pos n) (thpDTremble_le n)).1, ?_, fun n j S b hb => ?_⟩
  · have t := tendsto_thpDTremble
    have td : Tendsto (fun n => 2 * thpDTremble n / (1 - thpDTremble n)) atTop (𝓝 0) := by
      have := (t.const_mul 2).div (tendsto_const_nhds.sub t) (by norm_num : (1 : ℝ) - 0 ≠ 0)
      rw [mul_zero, zero_div] at this
      exact this
    have tρ : Tendsto (fun n => if r < 1 then r else 1 - thpDTremble n) atTop (𝓝 r) := by
      split_ifs with h
      · exact tendsto_const_nhds
      · have e : r = 1 := le_antisymm hr1 (not_lt.mp h)
        rw [e]
        simpa using tendsto_const_nhds.sub t
    refine tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun S => tendsto_pi_nhds.2 fun a => ?_
    fin_cases j
    · obtain rfl := horse_infoSet0 S
      fin_cases a
      · simpa [horseTrem, hp] using tendsto_const_nhds.sub t
      · simpa [horseTrem, show β 0 horseS0 1 = 0 by linarith] using t
    · obtain rfl := horse_infoSet1 S
      fin_cases a
      · simpa [horseTrem, hq] using tendsto_const_nhds.sub td
      · simpa [horseTrem, show β 1 horseS1 1 = 0 by linarith] using td
    · obtain rfl := horse_infoSet2 S
      fin_cases a
      · simpa [horseTrem, show β 2 horseS2 0 = 1 - r by linarith] using tendsto_const_nhds.sub tρ
      · simpa [horseTrem] using tρ
  · obtain ⟨-, hCd, hDC, h3⟩ := example_252_1_trembles hr (thpDTremble_pos n)
      (thpDTremble_le n)
    have hT : IsCompletelyMixed horseForm (horseTrem r (thpDTremble n)) :=
      (example_252_1_trembles hr (thpDTremble_pos n) (thpDTremble_le n)).1
    have nn : ∀ j (S : horseForm.InfoSet j) a, 0 ≤ horseTrem r (thpDTremble n) j S a :=
      fun j S a => (hT.1 j S).1 a
    fin_cases j
    · obtain rfl := horse_infoSet0 S
      refine agent_br_of_support horseForm (hβ 0 horseS0)
        (fun b => horse_aupd0 (horseTrem r (thpDTremble n)) b 0)
        zero_le_one (m := horseC (horseTrem r (thpDTremble n)) 0) (fun a => ?_)
        (fun a ha => ?_) hb
      · fin_cases a
        · exact le_rfl
        · exact hDC
      · fin_cases a
        · rfl
        · exact absurd (show β 0 horseS0 1 = 0 by linarith) ha
    · obtain rfl := horse_infoSet1 S
      refine agent_br_of_support horseForm (hβ 1 horseS1)
        (fun b => horse_aupd1 (horseTrem r (thpDTremble n)) b 1)
        (nn 0 horseS0 0) (m := horseW [0, 0] 1) (fun a => ?_) (fun a ha => ?_) hb
      · fin_cases a
        · exact le_rfl
        · exact hCd
      · fin_cases a
        · rfl
        · exact absurd (show β 1 horseS1 1 = 0 by linarith) ha
    · obtain rfl := horse_infoSet2 S
      refine agent_br_of_support horseForm (hβ 2 horseS2)
        (fun b => horse_aupd2 (horseTrem r (thpDTremble n)) b 2)
        zero_le_one (m := horseTrem r (thpDTremble n) 0 horseS0 0 *
          horseTrem r (thpDTremble n) 1 horseS1 1 * horseW [0, 1, 0] 2 +
            horseTrem r (thpDTremble n) 0 horseS0 1 * horseW [1, 0] 2) (fun a => ?_)
        (fun a _ => ?_) hb
      · fin_cases a
        · exact le_rfl
        · exact h3.symm.le
      · fin_cases a
        · rfl
        · exact h3.symm

/-- **Example 252.1** (O&R, p. 252), the range of the printed trembles: `σ₂(d) = 2ε / (1 - ε)`
is a probability below one only for `ε < 1/3`; at `ε = 1/3` it is `1` (so the sequence must
start below `1/3`; with `β₃(R) = 1` and `σ₃(R) = 1 - ε` player 2's best response `c` even
needs `ε ≤ 1/4`). -/
theorem example_252_1_range :
    (∀ ε : ℝ, 0 < ε → ε < 1 → (2 * ε / (1 - ε) < 1 ↔ ε < 1 / 3)) ∧
    2 * (1 / 3 : ℝ) / (1 - 1 / 3) = 1 := by
  refine ⟨fun ε hε hε1 => ?_, by norm_num⟩
  rw [div_lt_one (by linarith)]
  constructor <;> intro h <;> linarith

/-! ### Figure 253.1

Player 1 (`0`) chooses `L = 0` or `R = 1`; after `L` player 2 (`1`) chooses `L = 0` (payoffs
`(0, 0)`) or `R = 1` (payoffs `(1, 1)`); after `R` player 1 chooses `ℓ = 0` (payoffs `(0, 0)`)
or `r = 1` (payoffs `(1, 1)`). Perfect information (`ofChance`). -/

/-- The histories of Figure 253.1. -/
def fig253Hist : List (List (Fin 2)) := [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1]]

/-- Player 2 moves after `L`, player 1 at the start and after `R`. -/
def fig253Player : List (Fin 2) → Fin 2
  | [0] => 1
  | _ => 0

/-- The histories and player function of Figure 253.1 (no chance moves). -/
noncomputable abbrev fig253Base : ChanceGameForm (Fin 2) (Fin 2) :=
  ofListNoChance fig253Hist (by decide) (by decide) fig253Player

/-- **Figure 253.1** (O&R, p. 253), a game with perfect information. -/
noncomputable abbrev fig253Form : ImperfectGameForm (Fin 2) (Fin 2) := ofChance fig253Base

/-- The payoffs of Figure 253.1 (the same for both players). -/
def fig253W : List (Fin 2) → Fin 2 → ℝ
  | [0, 1] => fun _ => 1
  | [1, 1] => fun _ => 1
  | _ => fun _ => 0

/-- The payoff functions of Figure 253.1. -/
def fig253Pay : Fin 2 → fig253Form.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => fig253W l i) (fun _ => 0) z.1

theorem fig253_mem_H {h : List (Fin 2)} : h ∈ fig253Form.base.form.H ↔ h ∈ fig253Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem fig253_finite : fig253Form.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite fig253Hist (by decide) (by decide) _)

theorem fig253_movesAt_iff {i : Fin 2} {h : List (Fin 2)} :
    MovesAt fig253Form.base i h ↔
      (h = [] ∧ i = 0) ∨ (h = [0] ∧ i = 1) ∨ (h = [1] ∧ i = 0) := by
  rw [movesAt_iff_list (L := fig253Hist) (P := fun h => some (fig253Player h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

theorem fig253_hm0 : MovesAt fig253Form.base 0 [] := fig253_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem fig253_hm1 : MovesAt fig253Form.base 1 [0] :=
  fig253_movesAt_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem fig253_hm2 : MovesAt fig253Form.base 0 [1] :=
  fig253_movesAt_iff.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))

theorem fig253_h0 : fig253Form.base.form.IsNonterminal [] := fig253_hm0.1

/-- Player 1's first information set `{∅}`. -/
noncomputable abbrev fig253S0 : fig253Form.InfoSet 0 := fig253Form.infoOf fig253_hm0

/-- Player 2's information set `{L}`. -/
noncomputable abbrev fig253S1 : fig253Form.InfoSet 1 := fig253Form.infoOf fig253_hm1

/-- Player 1's second information set `{R}`. -/
noncomputable abbrev fig253S2 : fig253Form.InfoSet 0 := fig253Form.infoOf fig253_hm2

theorem fig253_infoSet0 (S : fig253Form.InfoSet 0) : S = fig253S0 ∨ S = fig253S2 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases fig253_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨-, h1⟩ | ⟨rfl, -⟩
  · exact Or.inl rfl
  · exact absurd h1 (by decide)
  · exact Or.inr rfl

theorem fig253_infoSet1 (S : fig253Form.InfoSet 1) : S = fig253S1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases fig253_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨rfl, -⟩ | ⟨-, h1⟩
  · exact absurd h1 (by decide)
  · rfl
  · exact absurd h1 (by decide)

theorem fig253_nil_mem_S0 : ([] : List (Fin 2)) ∈ fig253S0.1 := Set.mem_singleton _

theorem fig253_nil_not_mem_S1 : ([] : List (Fin 2)) ∉ fig253S1.1 := fun h =>
  absurd (Set.mem_singleton_iff.mp h) (by decide)

theorem fig253_nil_not_mem_S2 : ([] : List (Fin 2)) ∉ fig253S2.1 := fun h =>
  absurd (Set.mem_singleton_iff.mp h) (by decide)

theorem fig253_S0_ne_S2 : fig253S0 ≠ fig253S2 := fun h =>
  fig253_nil_not_mem_S2 (h ▸ fig253_nil_mem_S0)

theorem fig253_actionsAt {j : Fin 2} (S : fig253Form.InfoSet j) (a : Fin 2) :
    a ∈ fig253Form.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rw [fig253Form.actionsAt_info hm, ExtensiveGameForm.mem_actionSet, fig253_mem_H]
  rcases fig253_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
    · revert a
      decide

theorem fig253_terminal_iff {z : List (Fin 2)} :
    fig253Form.base.form.IsFiniteTerminal z ↔
      z = [0, 0] ∨ z = [0, 1] ∨ z = [1, 0] ∨ z = [1, 1] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [fig253_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ fig253Hist, (∀ a : Fin 2, z ++ [a] ∉ fig253Hist) →
        z = [0, 0] ∨ z = [0, 1] ∨ z = [1, 0] ∨ z = [1, 1] := by decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl | rfl) <;> decide

theorem fig253_termSet :
    fig253Form.termSet fig253_finite = {[0, 0], [0, 1], [1, 0], [1, 1]} := by
  ext z
  rw [ImperfectGameForm.mem_termSet, fig253_terminal_iff]
  simp

theorem fig253_liftPayoff (i : Fin 2) {z : List (Fin 2)}
    (hz : fig253Form.base.form.IsFiniteTerminal z) :
    fig253Form.base.liftPayoff (fig253Pay i) z = fig253W z i := by
  simp only [ChanceGameForm.liftPayoff, hz, ↓reduceDIte, fig253Pay, Sum.elim_inl]

/-- Player `i`'s payoff after `L` (player 2's choice). -/
noncomputable def fig253L (β : (j : Fin 2) → fig253Form.InfoSet j → Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  β 1 fig253S1 0 * fig253W [0, 0] i + β 1 fig253S1 1 * fig253W [0, 1] i

/-- Player `i`'s payoff after `R` (player 1's second choice). -/
noncomputable def fig253R (β : (j : Fin 2) → fig253Form.InfoSet j → Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  β 0 fig253S2 0 * fig253W [1, 0] i + β 0 fig253S2 1 * fig253W [1, 1] i

theorem fig253_behavPayoff (β : (j : Fin 2) → fig253Form.InfoSet j → Fin 2 → ℝ) (i : Fin 2) :
    fig253Form.behavPayoff fig253_finite fig253_h0 fig253Pay β i =
      β 0 fig253S0 0 * fig253L β i + β 0 fig253S0 1 * fig253R β i := by
  have e1 : ∀ x, fig253Form.behavOutcome fig253_finite fig253_h0 fig253Pay β [x] =
      β 0 fig253S0 x := fun x => by
    have e := fig253Form.behavOutcome_append_movesAt fig253_finite fig253_h0 fig253Pay β
      fig253_hm0 x
    simpa only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
      ImperfectGameForm.behavAt] using e
  have e2 : ∀ x, fig253Form.behavOutcome fig253_finite fig253_h0 fig253Pay β [0, x] =
      β 0 fig253S0 0 * β 1 fig253S1 x := fun x => by
    have e := fig253Form.behavOutcome_append_movesAt fig253_finite fig253_h0 fig253Pay β
      fig253_hm1 x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, e1]
  have e3 : ∀ x, fig253Form.behavOutcome fig253_finite fig253_h0 fig253Pay β [1, x] =
      β 0 fig253S0 1 * β 0 fig253S2 x := fun x => by
    have e := fig253Form.behavOutcome_append_movesAt fig253_finite fig253_h0 fig253Pay β
      fig253_hm2 x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, e1]
  unfold ImperfectGameForm.behavPayoff fig253L fig253R
  rw [fig253_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [fig253_liftPayoff i (fig253_terminal_iff.mpr (Or.inl rfl)),
    fig253_liftPayoff i (fig253_terminal_iff.mpr (Or.inr (Or.inl rfl))),
    fig253_liftPayoff i (fig253_terminal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))),
    fig253_liftPayoff i (fig253_terminal_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))),
    e2, e2, e3, e3]
  ring

theorem fig253_upd0 (β : (j : Fin 2) → fig253Form.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 2) :
    fig253Form.behavPayoff fig253_finite fig253_h0 fig253Pay
        (agentUpdate fig253Form β 0 fig253S0 b) i =
      0 + 1 * ∑ a, b a * ![fig253L β i, fig253R β i] a := by
  rw [fig253_behavPayoff, Fin.sum_univ_two]
  simp only [fig253L, fig253R, agentUpdate_self, agentUpdate_of_ne_set _ _ fig253_S0_ne_S2.symm,
    agentUpdate_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

theorem fig253_upd1 (β : (j : Fin 2) → fig253Form.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 2) :
    fig253Form.behavPayoff fig253_finite fig253_h0 fig253Pay
        (agentUpdate fig253Form β 1 fig253S1 b) i =
      β 0 fig253S0 1 * fig253R β i + β 0 fig253S0 0 * ∑ a, b a * fig253W [0, a] i := by
  rw [fig253_behavPayoff, Fin.sum_univ_two]
  simp only [fig253L, fig253R, agentUpdate_self,
    agentUpdate_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1)]
  ring

theorem fig253_upd2 (β : (j : Fin 2) → fig253Form.InfoSet j → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (i : Fin 2) :
    fig253Form.behavPayoff fig253_finite fig253_h0 fig253Pay
        (agentUpdate fig253Form β 0 fig253S2 b) i =
      β 0 fig253S0 0 * fig253L β i + β 0 fig253S0 1 * ∑ a, b a * fig253W [1, a] i := by
  rw [fig253_behavPayoff, Fin.sum_univ_two]
  simp only [fig253L, fig253R, agentUpdate_self, agentUpdate_of_ne_set _ _ fig253_S0_ne_S2,
    agentUpdate_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]

theorem fig253_noAbsentMindedness : fig253Form.NoAbsentMindedness :=
  ImperfectGameForm.HasPerfectRecall.noAbsentMindedness _ (ofChance_hasPerfectRecall _)

open Classical in
/-- The profile `((L, r), R)`: player 1's first agent `L`, her second agent `r`, player 2 `R`. -/
noncomputable def fig253LrR : (j : Fin 2) → fig253Form.InfoSet j → Fin 2 → ℝ :=
  fun _ S a => if ([] : List (Fin 2)) ∈ S.1 then (if a = 0 then 1 else 0) else
    (if a = 1 then 1 else 0)

open Classical in
/-- The trembles of claim 12.5.r: player 1's first agent plays `R` with probability `ε`, player
2 plays `L` with probability `ε`, and player 1's second agent, trembling more, plays `ℓ` with
probability `2ε`. -/
noncomputable def fig253Trem (ε : ℝ) : (j : Fin 2) → fig253Form.InfoSet j → Fin 2 → ℝ :=
  fun j S => if ([] : List (Fin 2)) ∈ S.1 then ![1 - ε, ε] else
    if j = 1 then ![ε, 1 - ε] else ![2 * ε, 1 - 2 * ε]

/-- **Claim** (O&R, §12.5.2, p. 252). `((L, r), R)` is a trembling hand perfect equilibrium of
the extensive game of Figure 253.1: take trembles in which player 1's second agent trembles more
than player 2 (`L` gives player 1's first agent `σ₂(R) = 1 - ε`, `R` gives `σ₁(R)(r) = 1 - 2ε`). -/
theorem claim_12_5_r : IsTHPExt fig253Form fig253_finite fig253_h0 fig253Pay fig253LrR := by
  have v0 : ∀ ε, fig253Trem ε 0 fig253S0 = ![1 - ε, ε] := fun ε => by
    simp [fig253Trem, fig253_nil_mem_S0]
  have v1 : ∀ ε, fig253Trem ε 1 fig253S1 = ![ε, 1 - ε] := fun ε => by
    simp [fig253Trem, fig253_nil_not_mem_S1]
  have v2 : ∀ ε, fig253Trem ε 0 fig253S2 = ![2 * ε, 1 - 2 * ε] := fun ε => by
    simp [fig253Trem, fig253_nil_not_mem_S2]
  have w0 : fig253LrR 0 fig253S0 = fun a => if a = 0 then 1 else 0 := by
    funext a
    simp [fig253LrR, fig253_nil_mem_S0]
  have w1 : fig253LrR 1 fig253S1 = fun a => if a = 1 then 1 else 0 := by
    funext a
    simp [fig253LrR, fig253_nil_not_mem_S1]
  have w2 : fig253LrR 0 fig253S2 = fun a => if a = 1 then 1 else 0 := by
    funext a
    simp [fig253LrR, fig253_nil_not_mem_S2]
  have hβ : ∀ j, fig253Form.IsBehavioral j (fig253LrR j) := by
    intro j S
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rcases fig253_infoSet0 S with rfl | rfl
      · rw [w0]
        exact isActionDist_pure _ (fig253_actionsAt _ 0)
      · rw [w2]
        exact isActionDist_pure _ (fig253_actionsAt _ 1)
    · obtain rfl := fig253_infoSet1 S
      rw [w1]
      exact isActionDist_pure _ (fig253_actionsAt _ 1)
  refine (isTHPExt_iff_seq _ _ _ _ fig253_noAbsentMindedness _).2 ⟨hβ,
    fun n => fig253Trem (thpDTremble n), fun n => ?_, ?_, fun n j S b hb => ?_⟩
  · have h := thpDTremble_pos n
    have h' := thpDTremble_le n
    refine ⟨fun j S => ⟨fun a => ?_, fun a ha => absurd (fig253_actionsAt S a) ha, ?_⟩,
      fun j S a _ => ?_⟩
    · rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> dsimp only
      · rcases fig253_infoSet0 S with rfl | rfl
        · rw [v0]; fin_cases a <;> simp <;> linarith
        · rw [v2]; fin_cases a <;> simp <;> linarith
      · obtain rfl := fig253_infoSet1 S
        rw [v1]; fin_cases a <;> simp <;> linarith
    · rw [Fin.sum_univ_two]
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> dsimp only
      · rcases fig253_infoSet0 S with rfl | rfl
        · rw [v0]; simp
        · rw [v2]; simp
      · obtain rfl := fig253_infoSet1 S
        rw [v1]; simp
    · rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> dsimp only
      · rcases fig253_infoSet0 S with rfl | rfl
        · rw [v0]; fin_cases a <;> simp <;> linarith
        · rw [v2]; fin_cases a <;> simp <;> linarith
      · obtain rfl := fig253_infoSet1 S
        rw [v1]; fin_cases a <;> simp <;> linarith
  · have t := tendsto_thpDTremble
    have t1 : Tendsto (fun n => 1 - thpDTremble n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub t
    have t2 : Tendsto (fun n => 2 * thpDTremble n) atTop (𝓝 0) := by
      simpa using t.const_mul 2
    have t3 : Tendsto (fun n => 1 - 2 * thpDTremble n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub t2
    refine tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun S => tendsto_pi_nhds.2 fun a => ?_
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rcases fig253_infoSet0 S with rfl | rfl
      · simp only [v0, w0]
        fin_cases a
        · simpa using t1
        · simpa using t
      · simp only [v2, w2]
        fin_cases a
        · simpa using t2
        · simpa using t3
    · obtain rfl := fig253_infoSet1 S
      simp only [v1, w1]
      fin_cases a
      · simpa using t
      · simpa using t1
  · have h := thpDTremble_pos n
    have h' := thpDTremble_le n
    have nn0 : 0 ≤ fig253Trem (thpDTremble n) 0 fig253S0 0 := by rw [v0]; simp; linarith
    have nn1 : 0 ≤ fig253Trem (thpDTremble n) 0 fig253S0 1 := by rw [v0]; simp; linarith
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> dsimp only
    · rcases fig253_infoSet0 S with rfl | rfl
      · refine agent_br_of_support fig253Form (hβ 0 fig253S0)
          (fun b => fig253_upd0 (fig253Trem (thpDTremble n)) b 0) zero_le_one
          (m := 1 - thpDTremble n) (fun a => ?_) (fun a ha => ?_) hb
        · fin_cases a
          · simp [fig253L, v1, fig253W]
          · simp [fig253R, v2, fig253W]
            linarith
        · rw [w0] at ha
          fin_cases a
          · simp [fig253L, v1, fig253W]
          · simp at ha
      · refine agent_br_of_support fig253Form (hβ 0 fig253S2)
          (fun b => fig253_upd2 (fig253Trem (thpDTremble n)) b 0) nn1 (m := 1)
          (fun a => ?_) (fun a ha => ?_) hb
        · fin_cases a <;> simp [fig253W]
        · rw [w2] at ha
          fin_cases a
          · simp at ha
          · simp [fig253W]
    · obtain rfl := fig253_infoSet1 S
      refine agent_br_of_support fig253Form (hβ 1 fig253S1)
        (fun b => fig253_upd1 (fig253Trem (thpDTremble n)) b 1) nn0 (m := 1)
        (fun a => ?_) (fun a ha => ?_) hb
      · fin_cases a <;> simp [fig253W]
      · rw [w1] at ha
        fin_cases a
        · simp at ha
        · simp [fig253W]

/-- Payoffs of the strategic form of Figure 253.1 (the same for both players; rows `(L, ℓ),
(L, r), (R, ℓ), (R, r)` are `0, 1, 2, 3`; columns `L, R` are `0, 1`). -/
def fig253U : Fin 4 → Fin 2 → ℝ := ![![0, 1], ![0, 1], ![0, 0], ![1, 1]]

/-- **Figure 253.1** (O&R, p. 253), right: the strategic form of the game. -/
def fig253SF : NormalForm (Fin 2) (S2 4 2) := bimatrix fig253U fig253U

/-- **Claim** (O&R, §12.5.2, p. 252). `((L, r), R)` is not a trembling hand perfect equilibrium
of the strategic form of Figure 253.1, since `(L, r)` is weakly dominated by `(R, r)` (claim
12.5.g). Together with claim 12.5.r: the set of trembling hand perfect equilibria of an extensive
game is not a subset of that of its strategic form, and in a trembling hand perfect equilibrium
of an extensive game a player may use a weakly dominated strategy. -/
theorem claim_12_5_s :
    OR.Rationalizability.IsWeaklyDominated fig253SF 0 (1 : Fin 4) ∧
      ¬IsTHPE fig253SF (fun i => degenerate (pp (1 : Fin 4) (1 : Fin 2) i)) := by
  have hd : WeaklyDominates fig253SF 0 (3 : Fin 4) (1 : Fin 4) :=
    (bimatrix_weaklyDominates_zero_iff _ _ _ _).2 ⟨fun b => by fin_cases b <;> norm_num [fig253U],
      0, by norm_num [fig253U]⟩
  have hw : OR.Rationalizability.IsWeaklyDominated fig253SF 0 (1 : Fin 4) :=
    (OR.Rationalizability.isWeaklyDominated_iff_mixedWeaklyDominated _ _ _).2
      ⟨_, isMixedStrategy_pureMixed _, mixedWeaklyDominates_pureMixed hd⟩
  refine ⟨hw, fun h => ?_⟩
  have h1 := claim_12_5_g_action fig253SF h 0 _ hw
  have h2 : (degenerate (pp (1 : Fin 4) (1 : Fin 2) 0)).1 (1 : Fin 4) = 1 := by
    rw [degenerate_val]
    unfold pureMixed
    split_ifs with h3
    · rfl
    · exact absurd rfl h3
  rw [h2] at h1
  exact one_ne_zero h1

end OR.SequentialEquilibrium
