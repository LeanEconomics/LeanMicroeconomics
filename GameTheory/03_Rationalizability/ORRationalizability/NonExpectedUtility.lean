/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORRationalizability.IteratedStrict

/-!
# Never-best responses and strict domination without von Neumann–Morgenstern preferences

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 4, §4.2.1 (p. 60). After the proof
of Lemma 60.1 the book remarks that the argument depends on the players' preferences over
lotteries satisfying the assumptions of von Neumann and Morgenstern, and that otherwise the
properties of being a never-best response and being strictly dominated are not equivalent in
general (claim 4.2 (f)). This module gives an explicit instance.

* The preference: player 1 values a lottery `L` over outcomes by its worst outcome,
  `min_{o ∈ supp L} v(o)` (`worstOutcomeValue`; extreme pessimism). It is a complete preorder
  on lotteries but has no expected-utility representation
  (`worstOutcomeValue_not_expectedUtility`).
* Both Definition 59.1 and Definition 59.2 compare lotteries over outcomes: a belief `μ` and an
  action `r` give the lottery `(r, c)` with `c ∼ μ` (`worstBeliefValue`), and a mixed strategy
  `α` against the column `c` gives the lottery `(r, c)` with `r ∼ α` (`worstMixedValue`). With
  the worst-outcome preference they become `IsWorstCaseNeverBestResponse` and
  `IsWorstCaseStrictlyDominated`.
* The game: player 1 chooses `T, M, C` (`0, 1, 2`), player 2 chooses `L, R` (`0, 1`), and
  player 1's payoffs are `T = (4, 0)`, `M = (2, 0)`, `C = (1, 1)` (`claim42fU₁`; player 2's
  payoffs play no role and are `0`). Under the worst-outcome preference `M` is a never-best
  response (against a belief putting positive probability on `R`, `C` is better; against `L`
  for sure, `T` is better), but no mixed strategy strictly dominates it (a mixed strategy that
  beats `M` at `L` in the worst case must be `T` for sure, which does not beat `M` at `R`):
  `claim_4_2_f`. With expected utility the two notions agree (Lemma 60.1) and indeed `M` is
  strictly dominated by `½T + ½C` (`claim_4_2_f_vNM`).
-/

namespace OR.Rationalizability

open OR.StrategicGames MWG.NoncooperativeGames

/-! ### The worst-outcome preference over lotteries -/

/-- **Claim** (O&R, §4.2.1, p. 60), a preference over lotteries that does not satisfy the
assumptions of von Neumann and Morgenstern: the lottery `L` on outcomes is valued by the payoff
`v` of its worst outcome, `inf_{o ∈ supp L} v(o)`. -/
noncomputable def worstOutcomeValue {O : Type*} (v : O → ℝ) (L : PMF O) : ℝ :=
  sInf (v '' L.support)

/-- With finitely many outcomes, the worst-outcome value is at most the payoff of every outcome
in the support. -/
theorem worstOutcomeValue_le {O : Type*} [Finite O] (v : O → ℝ) (L : PMF O) {o : O}
    (ho : o ∈ L.support) : worstOutcomeValue v L ≤ v o :=
  csInf_le (Set.toFinite _).bddBelow ⟨o, ho, rfl⟩

/-- A lower bound for the payoffs on the support is a lower bound for the worst-outcome
value. -/
theorem le_worstOutcomeValue {O : Type*} (v : O → ℝ) (L : PMF O) {t : ℝ}
    (h : ∀ o ∈ L.support, t ≤ v o) : t ≤ worstOutcomeValue v L :=
  le_csInf (L.support_nonempty.image v) (by rintro _ ⟨o, ho, rfl⟩; exact h o ho)

/-- The worst-outcome value of a degenerate lottery is the payoff of its outcome. -/
theorem worstOutcomeValue_pure {O : Type*} (v : O → ℝ) (o : O) :
    worstOutcomeValue v (PMF.pure o) = v o := by
  rw [worstOutcomeValue, PMF.support_pure, Set.image_singleton, csInf_singleton]

/-- The expected utility `∑ₒ L(o) w(o)` of a lottery on a finite set of outcomes. -/
noncomputable def lotteryExpectedUtility {O : Type*} [Fintype O] (w : O → ℝ) (L : PMF O) : ℝ :=
  ∑ o, (L o).toReal * w o

/-- The expected utility of a degenerate lottery is the utility of its outcome. -/
theorem lotteryExpectedUtility_pure {O : Type*} [Fintype O] (w : O → ℝ) (o : O) :
    lotteryExpectedUtility w (PMF.pure o) = w o := by
  classical
  rw [lotteryExpectedUtility, Finset.sum_eq_single o (fun b _ hb => by simp [PMF.pure_apply, hb])
    (fun h => absurd (Finset.mem_univ o) h)]
  simp

/-! ### The game of claim 4.2 (f) -/

/-- Player 1's payoffs in the game of claim 4.2 (f) (rows `T, M, C` = `0, 1, 2`; columns
`L, R` = `0, 1`): `T = (4, 0)`, `M = (2, 0)`, `C = (1, 1)`. -/
def claim42fU₁ : Fin 3 → Fin 2 → ℝ := ![![4, 0], ![2, 0], ![1, 1]]

/-- Player 2's payoffs in the game of claim 4.2 (f): constant `0` (they play no role). -/
def claim42fU₂ : Fin 3 → Fin 2 → ℝ := fun _ _ => 0

/-- The game of claim 4.2 (f), as a two-player table. -/
def claim42fGame : NormalForm (Fin 2) (MWG.SimultaneousMoveGames.S2 3 2) :=
  MWG.SimultaneousMoveGames.bimatrix claim42fU₁ claim42fU₂

/-- **Claim** (O&R, §4.2.1, p. 60): the worst-outcome value of the lottery over outcomes
induced by the action `r` of player 1 and the belief `μ` about player 2's action. -/
noncomputable def worstBeliefValue {m n : ℕ} (u₁ : Fin m → Fin n → ℝ) (μ : PMF (Fin n))
    (r : Fin m) : ℝ :=
  worstOutcomeValue (Function.uncurry u₁) (μ.map fun c => (r, c))

/-- **Claim** (O&R, §4.2.1, p. 60): the worst-outcome value of the lottery over outcomes
induced by the mixed strategy `α` of player 1 against player 2's action `c`. -/
noncomputable def worstMixedValue {m n : ℕ} (u₁ : Fin m → Fin n → ℝ) (α : PMF (Fin m))
    (c : Fin n) : ℝ :=
  worstOutcomeValue (Function.uncurry u₁) (α.map fun r => (r, c))

/-- **Definition 59.1** (O&R, p. 59) with the worst-outcome preference: player 1's action `r`
is a never-best response if for no belief `μ` is `r` at least as good as every action. -/
def IsWorstCaseNeverBestResponse {m n : ℕ} (u₁ : Fin m → Fin n → ℝ) (r : Fin m) : Prop :=
  ∀ μ : PMF (Fin n), ¬∀ r', worstBeliefValue u₁ μ r' ≤ worstBeliefValue u₁ μ r

/-- **Definition 59.2** (O&R, p. 59) with the worst-outcome preference: player 1's action `r`
is strictly dominated if some mixed strategy `α` gives, against every action `c` of player 2,
a lottery strictly preferred to the outcome `(r, c)`. -/
def IsWorstCaseStrictlyDominated {m n : ℕ} (u₁ : Fin m → Fin n → ℝ) (r : Fin m) : Prop :=
  ∃ α : PMF (Fin m), ∀ c,
    worstOutcomeValue (Function.uncurry u₁) (PMF.pure (r, c)) < worstMixedValue u₁ α c

/-- The worst-outcome value of a belief is at most the payoff against any action in its
support. -/
theorem worstBeliefValue_le {m n : ℕ} (u₁ : Fin m → Fin n → ℝ) (μ : PMF (Fin n)) (r : Fin m)
    {c : Fin n} (hc : c ∈ μ.support) : worstBeliefValue u₁ μ r ≤ u₁ r c :=
  worstOutcomeValue_le _ _ (o := (r, c)) (by rw [PMF.support_map]; exact ⟨c, hc, rfl⟩)

/-- A lower bound for the payoffs against the support of a belief bounds its worst-outcome
value. -/
theorem le_worstBeliefValue {m n : ℕ} (u₁ : Fin m → Fin n → ℝ) (μ : PMF (Fin n)) (r : Fin m)
    {t : ℝ} (h : ∀ c ∈ μ.support, t ≤ u₁ r c) : t ≤ worstBeliefValue u₁ μ r := by
  refine le_worstOutcomeValue _ _ fun o ho => ?_
  rw [PMF.support_map] at ho
  obtain ⟨c, hc, rfl⟩ := ho
  exact h c hc

/-- The worst-outcome value of a mixed strategy is at most the payoff of any action in its
support. -/
theorem worstMixedValue_le {m n : ℕ} (u₁ : Fin m → Fin n → ℝ) (α : PMF (Fin m)) (c : Fin n)
    {r : Fin m} (hr : r ∈ α.support) : worstMixedValue u₁ α c ≤ u₁ r c :=
  worstOutcomeValue_le _ _ (o := (r, c)) (by rw [PMF.support_map]; exact ⟨r, hr, rfl⟩)

/-- **Claim 4.2 (f)** (O&R, §4.2.1, p. 60). If preferences over lotteries do not satisfy the
assumptions of von Neumann and Morgenstern, being a never-best response and being strictly
dominated are not equivalent: in the game `claim42fU₁` (`T = (4, 0)`, `M = (2, 0)`,
`C = (1, 1)`), with player 1 valuing every lottery over outcomes by its worst outcome, `M` is a
never-best response but is not strictly dominated by any mixed strategy. -/
theorem claim_4_2_f :
    IsWorstCaseNeverBestResponse claim42fU₁ 1 ∧ ¬IsWorstCaseStrictlyDominated claim42fU₁ 1 := by
  constructor
  · intro μ hbr
    by_cases hR : (1 : Fin 2) ∈ μ.support
    · -- `C` guarantees `1`, while `M` can yield `0`
      have hM : worstBeliefValue claim42fU₁ μ 1 ≤ 0 :=
        (worstBeliefValue_le claim42fU₁ μ 1 hR).trans_eq (by norm_num [claim42fU₁])
      have hC := le_worstBeliefValue claim42fU₁ μ 2 (t := 1) fun c _ => by
        fin_cases c <;> norm_num [claim42fU₁]
      have := hbr 2
      linarith
    · -- the belief is `L` for sure: `T` yields `4`, `M` yields `2`
      have hL : ∀ c ∈ μ.support, c = 0 := by
        intro c hc
        fin_cases c
        · rfl
        · exact absurd hc hR
      obtain ⟨c₀, hc₀⟩ := μ.support_nonempty
      have h0 : (0 : Fin 2) ∈ μ.support := hL c₀ hc₀ ▸ hc₀
      have hM : worstBeliefValue claim42fU₁ μ 1 ≤ 2 :=
        (worstBeliefValue_le claim42fU₁ μ 1 h0).trans_eq (by norm_num [claim42fU₁])
      have hT := le_worstBeliefValue claim42fU₁ μ 0 (t := 4) fun c hc => by
        rw [hL c hc]
        norm_num [claim42fU₁]
      have := hbr 0
      linarith
  · rintro ⟨α, hα⟩
    simp only [worstOutcomeValue_pure, Function.uncurry_apply_pair] at hα
    -- beating `M` at `L` in the worst case forces every action in the support to be `T`
    have hT : ∀ r ∈ α.support, r = 0 := by
      intro r hr
      have h1 := hα 0
      have h2 := worstMixedValue_le claim42fU₁ α 0 hr
      fin_cases r
      · rfl
      · norm_num [claim42fU₁] at h1 h2
        linarith
      · norm_num [claim42fU₁] at h1 h2
        linarith
    obtain ⟨r₀, hr₀⟩ := α.support_nonempty
    have h0 : (0 : Fin 3) ∈ α.support := hT r₀ hr₀ ▸ hr₀
    -- but `T` does not beat `M` at `R`
    have h1 := hα 1
    have h2 := worstMixedValue_le claim42fU₁ α 1 h0
    norm_num [claim42fU₁] at h1 h2
    linarith

/-- The mixed strategy `½T + ½C` of player 1 in the game of claim 4.2 (f). -/
noncomputable def claim42fHalf : PMF (Fin 3) :=
  vecToPMF ![1 / 2, 0, 1 / 2] ⟨fun y => by fin_cases y <;> norm_num,
    by simp only [Fin.sum_univ_three]; norm_num⟩

/-- **Claim 4.2 (f)** (O&R, §4.2.1, p. 60), the contrast: with expected-utility (vNM)
preferences given by the same payoffs, `M` is strictly dominated (Definition 59.2) by
`½T + ½C`, which yields `(5/2, 1/2) > (2, 0)`; by Lemma 60.1 it is then also a never-best
response, so the two notions agree, as they must. -/
theorem claim_4_2_f_vNM : IsStrictlyDominated claim42fGame 0 (1 : Fin 3) := by
  refine (isStrictlyDominatedIn_univ _ _ _).mp ?_
  refine isStrictlyDominatedIn_bimatrix_zero _ _ _ _ claim42fHalf (fun _ _ => trivial)
    ![1 / 2, 0, 1 / 2] (vecToPMF_apply_toReal _ _) fun c _ => ?_
  simp only [Fin.sum_univ_three]
  fin_cases c <;> norm_num [claim42fU₁]

/-- **Claim 4.2 (f)** (O&R, §4.2.1, p. 60), the preference is not of vNM type: on the outcomes
of the game of claim 4.2 (f), no utility `w` on outcomes represents the worst-outcome
preference over lotteries by expected utility. (The degenerate lotteries force
`w(T, L) > w(C, L) > w(T, R)`; a lottery on `(T, L)` and `(T, R)` with enough weight on
`(T, L)` then has higher expected utility than `(C, L)` but a worse worst outcome.) -/
theorem worstOutcomeValue_not_expectedUtility :
    ¬∃ w : Fin 3 × Fin 2 → ℝ, ∀ L L' : PMF (Fin 3 × Fin 2),
      worstOutcomeValue (Function.uncurry claim42fU₁) L ≤
          worstOutcomeValue (Function.uncurry claim42fU₁) L' ↔
        lotteryExpectedUtility w L ≤ lotteryExpectedUtility w L' := by
  rintro ⟨w, hw⟩
  have hpure : ∀ o o' : Fin 3 × Fin 2, Function.uncurry claim42fU₁ o ≤
      Function.uncurry claim42fU₁ o' ↔ w o ≤ w o' := by
    intro o o'
    have := hw (PMF.pure o) (PMF.pure o')
    rwa [worstOutcomeValue_pure, worstOutcomeValue_pure, lotteryExpectedUtility_pure,
      lotteryExpectedUtility_pure] at this
  have hab : w (2, 0) < w (0, 0) := by
    by_contra h
    have := (hpure (0, 0) (2, 0)).mpr (not_lt.mp h)
    norm_num [claim42fU₁] at this
  have hbc : w (0, 1) < w (2, 0) := by
    by_contra h
    have := (hpure (2, 0) (0, 1)).mpr (not_lt.mp h)
    norm_num [claim42fU₁] at this
  set a := w (0, 0)
  set b := w (0, 1)
  set c := w (2, 0)
  -- the weight on `(T, L)`
  set p : ℝ := ((c - b) / (a - b) + 1) / 2 with hp
  have hab' : 0 < a - b := by linarith
  have hq : (c - b) / (a - b) < 1 := (div_lt_one hab').mpr (by linarith)
  have hq0 : 0 < (c - b) / (a - b) := div_pos (by linarith) hab'
  have hp1 : p < 1 := by rw [hp]; linarith
  have hp0 : 0 < p := by rw [hp]; linarith
  have hpc : c < p * a + (1 - p) * b := by
    have h1 : (c - b) / (a - b) * (a - b) = c - b := div_mul_cancel₀ _ hab'.ne'
    nlinarith
  let τ : Fin 3 × Fin 2 → ℝ := fun o => if o = (0, 0) then p else if o = (0, 1) then 1 - p else 0
  have hτ : IsMixedStrategy τ := by
    refine ⟨fun o => ?_, ?_⟩
    · simp only [τ]
      split_ifs <;> linarith
    · simp only [τ, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
      simp
  let L := vecToPMF τ hτ
  have hEU : lotteryExpectedUtility w L = p * a + (1 - p) * b := by
    simp only [lotteryExpectedUtility, L, vecToPMF_apply_toReal, τ, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fin.sum_univ_two]
    simp [a, b]
  have hsupp : ((0 : Fin 3), (1 : Fin 2)) ∈ L.support := by
    rw [PMF.mem_support_iff]
    intro h0
    have h1 := vecToPMF_apply_toReal τ hτ (0, 1)
    rw [h0] at h1
    simp only [τ] at h1
    norm_num at h1
    linarith
  have hworst := worstOutcomeValue_le (Function.uncurry claim42fU₁) L hsupp
  have hiff := hw (PMF.pure (2, 0)) L
  rw [worstOutcomeValue_pure, lotteryExpectedUtility_pure, hEU] at hiff
  have := hiff.mpr hpc.le
  norm_num [claim42fU₁] at this hworst
  linarith

end OR.Rationalizability
