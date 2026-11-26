/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIODynamicPriceCompetition.Supergame
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.CDF

/-!
# Secret price cuts (Tirole, §6.7.1, pp. 262-265; Exercises 6.8-6.9, p. 264; Answers p. 274)

**The model (pp. 262-263).** Two firms, perfect substitutes, unit cost `c`; each period demand
is absent with probability `α` and equal to `D(p)` with probability `1 − α`, i.i.d.; in the
high-demand state the stage game is MWG's Bertrand duopoly (`bertrandStage`, prices `p ≥ 0`,
`IsBertrandDemand`), with monopoly price `pᵐ` (`IsSaMonopolyPrice`) and `Πᵐ > 0`. Prices are not
observed; what is public is whether some firm made no profit (a firm that sells nothing cannot
tell low demand from a price cut). The strategies: a collusive phase at `pᵐ` until one firm
makes zero profit, then a punishment phase at `c` for exactly `T ∈ ℕ ∪ {∞}` periods (`ℕ∞`),
then back.

**Values as expected discounted sums.** The phase follows a Markov chain (`spChain`: phase `0`
collusive, phase `k ≥ 1` punishment with `k` periods left; `spChainInf` for `T = ∞`), and
`V⁺`, `V⁻` are the expected present discounted values `∑ δᵗ E[profit_t]` of that chain
(`spMarkovValue`, `spVplus`, `spVminus`, `spPriceVplus`, `spPriceVminus`), via the `t`-step
transition matrices. `sp_bellman` (Bellman equation for any finite Markov reward process) and
`sp_chain_values` give (6.10) `eq_6_10`, (6.11) `eq_6_11`; `eq_6_14` shows the pair solving
(6.10)-(6.11) is unique (closed forms (6.14) `eq_6_14_value`, (6.15) `eq_6_15`).

**Incentives.** `spCollusiveDev` is a firm's payoff from a one-shot deviation in the collusive
phase (its stage profit, then the next phase as triggered by the public zero-profit event),
`spPunishDev` in the punishment phase; `IsSpEquilibrium` = no profitable one-shot deviation in
either phase. `eq_6_12`: no profitable deviation iff (6.12); `eq_6_13`; `eq_6_16`;
`sp_equilibrium_iff`: equilibrium iff (6.16). `claim_6_7_a` (one-shot game: Bertrand),
`claim_6_7_b` (punishment phase), `footnote_6_45` (bang-bang), `claim_6_7_c` (+ strict),
`claim_6_7_d`, `claim_6_7_e` (+ `_none`, `_max`), `claim_6_7_f` (+ `_deterministic`),
`claim_6_7_g` (+ `_finite`, `_boundary`), footnote 46 (`footnote_6_46_values`,
`footnote_6_46_equilibrium_iff`, `footnote_6_46`, `footnote_6_46_optimal`), Exercise 6.8
(`exercise_6_8`, `_some`, `_exceed`, `_two_thirds`, `_T_one`, `_two_periods`, `_instance`).

**Quantity competition (Exercise 6.9).** `θ ∼ μ`, `F = cdf μ`, `Πⁱ(qᵢ, qⱼ) = E[(θP(qᵢ + qⱼ) −
c)qᵢ]` (`spQProfit`), `α(qᵢ, qⱼ) = F(p⁺/P(qᵢ + qⱼ))` (`spQWar`); the same phase chain with
rewards `Π(q⁺)`, `Π(q^c)`. `exercise_6_9_i`, `exercise_6_9_ii` (the constraint is the
first-order condition of the deviation problem), `exercise_6_9_iii_flat`,
`exercise_6_9_iii_temptation` (the ingredients of the hint). `footnote_6_47_instance` (MLRP),
`footnote_6_44_a` (one sealed-bid auction: price `c`), `exercise_6_9_iii_noiseless` (+ `_qm`,
`_instance`: without noise no trigger price sustains `q^m`). Footnote 44's descending clock
(`spClockPay`, `spClock`): `footnote_6_44_b` (exiting at cost weakly dominates, so the
refined outcome is `c`; unrefined, a Nash equilibrium at price `v` exists), `footnote_6_44_c`
(the rotation scheme `spRot` is a subgame-perfect equilibrium of the repeated clock auction at
price `v` for every `δ ∈ [0, 1)`).

Departures (docs/corrections.md): equilibrium is checked by one-shot deviations against the
public phase process (the one-shot deviation principle, §6.7.2.1, is used, not re-proved for
this game with imperfect monitoring); the finitely repeated game in `claim_6_7_a` is proved for
the one-shot game only; Exercise 6.8's "δ must exceed 2/3" holds for finite `T`
(`exercise_6_8_exceed`), while with `T = ∞` the Answer's `δ ≥ 2/3` is exact
(`exercise_6_8_some`, `exercise_6_8_two_thirds`); in Exercise 6.9 (ii) only the necessity of
the first-order condition is proved; (iii)'s "`q⁺ > q^m`" and "`q⁺ → q^m`" are settled in
`GreenPorterLimit` (both false in general; the noiseless limit model is discontinuous,
`exercise_6_9_iii_noiseless_qm`); footnote 44's
one-shot descending auction is competitive only under a weak-dominance refinement, and finitely
many auctions are not formalised.
-/

namespace TIO.DynamicPriceCompetition

open MWG.MarketPower MWG.DynamicGames Function Filter Topology

/-! ### Expected discounted values of a finite Markov chain -/

/-- The expected present discounted value `∑_{t ≥ 0} δᵗ E[r(s_t) | s_0 = j]` of the per-period
reward `r` along the Markov chain with transition matrix `P` started in state `j`: the law of
the state at date `t` is row `j` of `Pᵗ`, so `E[r(s_t) | s_0 = j] = (Pᵗ r)(j)`. -/
noncomputable def spMarkovValue {S : Type*} [Fintype S] [DecidableEq S] (P : Matrix S S ℝ)
    (r : S → ℝ) (δ : ℝ) (j : S) : ℝ :=
  ∑' t : ℕ, δ ^ t * Matrix.mulVec (P ^ t) r j

/-- A stochastic matrix does not increase the sum of absolute values: `|(P v)(j)| ≤ ∑ₖ |v k|`. -/
theorem sp_mulVec_abs_le {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (v : S → ℝ) (j : S) :
    |Matrix.mulVec P v j| ≤ ∑ k, |v k| := by
  simp only [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_of_nonneg (Matrix.nonneg_of_mem_rowStochastic hP)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Matrix.le_one_of_mem_rowStochastic hP)

/-- The discounted series defining `spMarkovValue` converges for `|δ| < 1`. -/
theorem sp_summable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (r : S → ℝ) {δ : ℝ} (hδ : |δ| < 1) (j : S) :
    Summable fun t : ℕ => δ ^ t * Matrix.mulVec (P ^ t) r j := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (abs_nonneg _) hδ).mul_left (∑ k, |r k|)) ?_
  intro t
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (sp_mulVec_abs_le (pow_mem hP t) r j)
    (pow_nonneg (abs_nonneg _) _)

/-- **The Bellman equation** of a Markov reward process: `V(j) = r(j) + δ ∑ₖ P(j,k) V(k)`. -/
theorem sp_bellman {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (r : S → ℝ) {δ : ℝ} (hδ : |δ| < 1) (j : S) :
    spMarkovValue P r δ j = r j + δ * ∑ k, P j k * spMarkovValue P r δ k := by
  unfold spMarkovValue
  rw [(sp_summable hP r hδ j).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, Matrix.one_mulVec]
  congr 1
  have h : ∀ t : ℕ, δ ^ (t + 1) * Matrix.mulVec (P ^ (t + 1)) r j =
      δ * ∑ k, P j k * (δ ^ t * Matrix.mulVec (P ^ t) r k) := by
    intro t
    rw [pow_succ' δ, pow_succ' P, ← Matrix.mulVec_mulVec]
    change δ * δ ^ t * (∑ k, P j k * Matrix.mulVec (P ^ t) r k) = _
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [h]
  rw [tsum_mul_left, Summable.tsum_finsetSum fun k _ =>
    (sp_summable hP r hδ k).mul_left (P j k)]
  simp_rw [tsum_mul_left]


/-! ### The phase process of the Green–Porter strategies (p. 263, footnote 46) -/

/-- The phase process of the collusive/punishment strategies, with a (possibly randomised)
punishment length. Phases are `Fin (N + 1)`: `0` is the collusive phase and `k ≥ 1` the
punishment phase with `k` periods left. From the collusive phase, high demand (probability
`1 − α`) keeps the game in the collusive phase; low demand (probability `α`) starts a
punishment of length `k` with probability `w k` (length `0`: back to the collusive phase at
once; footnote 46 randomises the length). A punishment phase counts down. -/
noncomputable def spChain (N : ℕ) (α : ℝ) (w : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun j k => if j = 0 then (if k = 0 then 1 - α else 0) + α * w k
    else if (k : ℕ) + 1 = j then 1 else 0

/-- The per-period expected reward: `a` in the collusive phase, `b` in a punishment phase. -/
def spReward {N : ℕ} (a b : ℝ) : Fin (N + 1) → ℝ := fun j => if j = 0 then a else b

/-- The phase process with an infinite punishment (`T = ∞`): phase `0` collusive, phase `1` the
absorbing punishment phase. -/
noncomputable def spChainInf (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 - α, α; 0, 1]

/-- The phase process is a Markov chain: its transition matrix is stochastic. -/
theorem spChain_mem {N : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {w : Fin (N + 1) → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) :
    spChain N α w ∈ Matrix.rowStochastic ℝ (Fin (N + 1)) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun j k => ?_, fun j => ?_⟩
  · have := mul_nonneg hα0 (hw0 k)
    unfold spChain
    split_ifs <;> linarith
  · unfold spChain
    split_ifs with hj
    · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.mul_sum, hw1]
      simp
    · have hj' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      rw [Finset.sum_eq_single (⟨(j : ℕ) - 1, by omega⟩ : Fin (N + 1))]
      · simp only [ite_eq_left_iff]
        omega
      · intro b _ hb
        have : (b : ℕ) + 1 ≠ j := fun h => hb (Fin.ext (by simp only; omega))
        simp [this]
      · simp

/-- The infinite-punishment phase process is a Markov chain. -/
theorem spChainInf_mem {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    spChainInf α ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun j k => ?_, fun j => ?_⟩
  · fin_cases j <;> fin_cases k <;> simp [spChainInf] <;> linarith
  · fin_cases j <;> simp [spChainInf, Fin.sum_univ_two]

/-- In a punishment phase with `k + 1` periods left the value is the punishment reward plus the
discounted value of the phase with `k` periods left. -/
theorem sp_chain_down {N : ℕ} {α δ a b : ℝ} {w : Fin (N + 1) → ℝ}
    (hP : spChain N α w ∈ Matrix.rowStochastic ℝ (Fin (N + 1))) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (k : ℕ) (hk : k + 1 ≤ N) :
    spMarkovValue (spChain N α w) (spReward a b) δ ⟨k + 1, by omega⟩ =
      b + δ * spMarkovValue (spChain N α w) (spReward a b) δ ⟨k, by omega⟩ := by
  rw [sp_bellman hP _ (abs_lt.2 ⟨by linarith, hδ1⟩)]
  have h0 : (⟨k + 1, by omega⟩ : Fin (N + 1)) ≠ 0 := fun h => by
    simpa using congrArg Fin.val h
  have hr : spReward (N := N) a b ⟨k + 1, by omega⟩ = b := by simp [spReward, h0]
  have hs : ∑ j, spChain N α w ⟨k + 1, by omega⟩ j *
      spMarkovValue (spChain N α w) (spReward a b) δ j =
      spMarkovValue (spChain N α w) (spReward a b) δ ⟨k, by omega⟩ := by
    rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin (N + 1))]
    · simp [spChain, h0]
    · intro j _ hj
      have : (j : ℕ) ≠ k := fun h => hj (Fin.ext (by simp only; omega))
      simp [spChain, h0, this]
    · simp
  rw [hr, hs]

/-- The value with `k` punishment periods left: `b(1 + δ + ⋯ + δ^{k−1}) + δ^k V(0)`. -/
theorem sp_chain_count {N : ℕ} {α δ a b : ℝ} {w : Fin (N + 1) → ℝ}
    (hP : spChain N α w ∈ Matrix.rowStochastic ℝ (Fin (N + 1))) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (k : ℕ) (hk : k ≤ N) :
    spMarkovValue (spChain N α w) (spReward a b) δ ⟨k, by omega⟩ =
      b * ∑ i ∈ Finset.range k, δ ^ i +
        δ ^ k * spMarkovValue (spChain N α w) (spReward a b) δ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hg : ∑ i ∈ Finset.range k, δ ^ (i + 1) = δ * ∑ i ∈ Finset.range k, δ ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => pow_succ' δ i
    rw [sp_chain_down hP hδ0 hδ1 k hk, ih (by omega), Finset.sum_range_succ', hg]
    ring

/-- The collusive-phase Bellman equation: `V(0) = a + δ((1 − α)V(0) + α ∑ₖ w_k V(k))`. -/
theorem sp_chain_zero {N : ℕ} {α δ a b : ℝ} {w : Fin (N + 1) → ℝ}
    (hP : spChain N α w ∈ Matrix.rowStochastic ℝ (Fin (N + 1))) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    spMarkovValue (spChain N α w) (spReward a b) δ 0 =
      a + δ * ((1 - α) * spMarkovValue (spChain N α w) (spReward a b) δ 0 +
        α * ∑ k, w k * spMarkovValue (spChain N α w) (spReward a b) δ k) := by
  conv_lhs => rw [sp_bellman hP _ (abs_lt.2 ⟨by linarith, hδ1⟩)]
  have hr : spReward (N := N) a b 0 = a := by simp [spReward]
  rw [hr]
  congr 2
  simp only [spChain, ↓reduceIte, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, mul_assoc, ← Finset.mul_sum]


/-- **The values of the phase process.** With `d = ∑ₖ w_k δᵏ` (the expected discount factor
of the punishment length), the value at the start of the punishment phase
`V⁻ = ∑ₖ w_k V(k)` and the collusive value `V⁺ = V(0)` satisfy `V⁻ = b(1 − d)/(1 − δ) + dV⁺`
and `V⁺ = a + δ((1 − α)V⁺ + αV⁻)`. -/
theorem sp_chain_values {N : ℕ} {α δ a b : ℝ} {w : Fin (N + 1) → ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∑ k, w k * spMarkovValue (spChain N α w) (spReward a b) δ k =
        b * (1 - ∑ k, w k * δ ^ (k : ℕ)) / (1 - δ) +
          (∑ k, w k * δ ^ (k : ℕ)) * spMarkovValue (spChain N α w) (spReward a b) δ 0 ∧
      spMarkovValue (spChain N α w) (spReward a b) δ 0 =
        a + δ * ((1 - α) * spMarkovValue (spChain N α w) (spReward a b) δ 0 +
          α * ∑ k, w k * spMarkovValue (spChain N α w) (spReward a b) δ k) := by
  have hP := spChain_mem hα0 hα1 hw0 hw1
  refine ⟨?_, sp_chain_zero hP hδ0 hδ1⟩
  set V0 := spMarkovValue (spChain N α w) (spReward a b) δ 0 with hV0
  have hd : (1 - δ) ≠ 0 := ne_of_gt (by linarith)
  have hk : ∀ k : Fin (N + 1), w k * spMarkovValue (spChain N α w) (spReward a b) δ k =
      b / (1 - δ) * w k - b / (1 - δ) * (w k * δ ^ (k : ℕ)) + w k * δ ^ (k : ℕ) * V0 := by
    intro k
    have := sp_chain_count (a := a) (b := b) hP hδ0 hδ1 k (by omega)
    rw [geom_sum_eq (by linarith : δ ≠ 1)] at this
    simp only [Fin.eta] at this
    rw [this]
    have hd' : δ - 1 ≠ 0 := ne_of_lt (by linarith)
    field_simp
    ring
  simp_rw [hk]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, hw1]
  field_simp

/-- `δ^T` for a punishment length `T ∈ ℕ ∪ {∞}` (`ℕ∞`), with `δ^∞ = 0` (the limit of `δ^T`
for `0 ≤ δ < 1`). -/
noncomputable def spPow (δ : ℝ) (T : ℕ∞) : ℝ :=
  ENat.recTopCoe (C := fun _ => ℝ) 0 (fun n => δ ^ n) T

@[simp] theorem spPow_top (δ : ℝ) : spPow δ ⊤ = 0 := rfl

@[simp] theorem spPow_natCast (δ : ℝ) (n : ℕ) : spPow δ n = δ ^ n := rfl

/-- `V⁺`: the expected present discounted value of a firm's profit at a date at which the game
is in the collusive phase, when the punishment lasts `T ∈ ℕ ∪ {∞}` periods and the per-period
expected profit is `a` in the collusive and `b` in the punishment phase. -/
noncomputable def spVplus (α δ a b : ℝ) (T : ℕ∞) : ℝ :=
  ENat.recTopCoe (C := fun _ => ℝ) (spMarkovValue (spChainInf α) (spReward a b) δ 0)
    (fun n => spMarkovValue (spChain n α (Pi.single (Fin.last n) 1)) (spReward a b) δ 0) T

/-- `V⁻`: the expected present discounted value at a date at which the punishment phase
starts (`T` periods of punishment left). -/
noncomputable def spVminus (α δ a b : ℝ) (T : ℕ∞) : ℝ :=
  ENat.recTopCoe (C := fun _ => ℝ) (spMarkovValue (spChainInf α) (spReward a b) δ 1)
    (fun n => spMarkovValue (spChain n α (Pi.single (Fin.last n) 1)) (spReward a b) δ
      (Fin.last n)) T

/-- **The value equations** for `T ∈ ℕ ∪ {∞}`: `V⁻ = b(1 − δ^T)/(1 − δ) + δ^T V⁺` and
`V⁺ = a + δ((1 − α)V⁺ + αV⁻)`. -/
theorem sp_values {α δ a b : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (T : ℕ∞) :
    spVminus α δ a b T = b * (1 - spPow δ T) / (1 - δ) + spPow δ T * spVplus α δ a b T ∧
      spVplus α δ a b T = a + δ * ((1 - α) * spVplus α δ a b T + α * spVminus α δ a b T) := by
  induction T using ENat.recTopCoe with
  | top =>
    have hP := spChainInf_mem hα0 hα1
    have hδ : |δ| < 1 := abs_lt.2 ⟨by linarith, hδ1⟩
    simp only [spVminus, spVplus, ENat.recTopCoe_top, spPow_top, sub_zero, mul_one, zero_mul,
      add_zero]
    have h1 := sp_bellman hP (spReward (N := 1) a b) hδ 1
    have h0 := sp_bellman hP (spReward (N := 1) a b) hδ 0
    set V := spMarkovValue (spChainInf α) (spReward (N := 1) a b) δ with hV
    simp only [Fin.sum_univ_two, spChainInf, spReward] at h1 h0
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', ↓reduceIte,
      one_ne_zero, zero_mul, one_mul, zero_add] at h1 h0
    have hd : (1 - δ) ≠ 0 := ne_of_gt (by linarith)
    refine ⟨?_, h0⟩
    field_simp
    linarith
  | coe n =>
    have hw0 : ∀ k, 0 ≤ (Pi.single (Fin.last n) (1 : ℝ) : Fin (n + 1) → ℝ) k := by
      intro k
      rw [Pi.single_apply]
      split_ifs <;> norm_num
    have hw1 : ∑ k, (Pi.single (Fin.last n) (1 : ℝ) : Fin (n + 1) → ℝ) k = 1 := by simp
    obtain ⟨h1, h2⟩ := sp_chain_values (a := a) (b := b) hα0 hα1 hw0 hw1 hδ0 hδ1
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Fin.val_last] at h1 h2
    simp only [spVminus, spVplus, ENat.recTopCoe_natCast, spPow_natCast]
    exact ⟨h1, h2⟩


theorem spPow_nonneg {δ : ℝ} (hδ0 : 0 ≤ δ) (T : ℕ∞) : 0 ≤ spPow δ T := by
  induction T using ENat.recTopCoe with
  | top => simp
  | coe n => simpa using pow_nonneg hδ0 n

theorem spPow_le_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (T : ℕ∞) : spPow δ T ≤ 1 := by
  induction T using ENat.recTopCoe with
  | top => simp
  | coe n => simpa using pow_le_one₀ hδ0 hδ1

/-- `δ^T` is nonincreasing in `T ∈ ℕ ∪ {∞}`. -/
theorem spPow_anti {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {T T' : ℕ∞} (h : T ≤ T') :
    spPow δ T' ≤ spPow δ T := by
  induction T' using ENat.recTopCoe with
  | top => simpa using spPow_nonneg hδ0 T
  | coe m =>
    induction T using ENat.recTopCoe with
    | top => simp at h
    | coe n =>
      simp only [spPow_natCast]
      exact pow_le_pow_of_le_one hδ0 hδ1 (by exact_mod_cast h)

/-- `δ^T` is strictly decreasing in `T ∈ ℕ ∪ {∞}` for `0 < δ < 1`. -/
theorem spPow_strictAnti {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {T T' : ℕ∞} (h : T < T') :
    spPow δ T' < spPow δ T := by
  induction T' using ENat.recTopCoe with
  | top =>
    induction T using ENat.recTopCoe with
    | top => simp at h
    | coe n => simpa using pow_pos hδ0 n
  | coe m =>
    induction T using ENat.recTopCoe with
    | top => simp at h
    | coe n =>
      simp only [spPow_natCast]
      exact pow_lt_pow_right_of_lt_one₀ hδ0 hδ1 (by exact_mod_cast h)

/-- The common denominator `1 − (1 − α)δ − αδ^{T+1}` of (6.14)-(6.15) (with `δ^{T+1}` written
`δ · δ^T`, so that `δ^{∞+1} = 0`). -/
noncomputable def spDen (α δ : ℝ) (T : ℕ∞) : ℝ := 1 - (1 - α) * δ - α * (δ * spPow δ T)

theorem spDen_pos {α δ : ℝ} (hα0 : 0 ≤ α) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (T : ℕ∞) : 0 < spDen α δ T := by
  unfold spDen
  have h1 := spPow_le_one hδ0 hδ1.le T
  have h2 : α * (δ * spPow δ T) ≤ α * δ :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hδ0 h1) hα0
  nlinarith

/-! ### §6.7.1.1 The price game: values (6.10)-(6.11), (6.14)-(6.15) (p. 263) -/

/-- `V⁺` of the price game (p. 263): in the collusive phase both firms charge `pᵐ`, each
earning `Πᵐ/2` with probability `1 − α` (high demand) and nothing otherwise, so the expected
per-period profit is `(1 − α)Πᵐ/2`; profits are zero in the punishment phase. Here `prof` is
the industry profit `Πᵐ` at the collusive price. -/
noncomputable def spPriceVplus (α δ prof : ℝ) (T : ℕ∞) : ℝ :=
  spVplus α δ ((1 - α) * (prof / 2)) 0 T

/-- `V⁻` of the price game: the value at the start of the punishment phase. -/
noncomputable def spPriceVminus (α δ prof : ℝ) (T : ℕ∞) : ℝ :=
  spVminus α δ ((1 - α) * (prof / 2)) 0 T

/-- **Equation (6.10)** (Tirole, §6.7.1.1, p. 263). The collusive value satisfies
`V⁺ = (1 − α)(Πᵐ/2 + δV⁺) + α(δV⁻)` (for every `T ∈ ℕ ∪ {∞}`; `0 ≤ α ≤ 1`, `0 ≤ δ < 1`). -/
theorem eq_6_10 {α δ : ℝ} (prof : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (T : ℕ∞) :
    spPriceVplus α δ prof T = (1 - α) * (prof / 2 + δ * spPriceVplus α δ prof T) +
      α * (δ * spPriceVminus α δ prof T) := by
  have := (sp_values (a := (1 - α) * (prof / 2)) (b := 0) hα0 hα1 hδ0 hδ1 T).2
  unfold spPriceVplus spPriceVminus
  linear_combination this

/-- **Equation (6.11)** (Tirole, §6.7.1.1, p. 263). `V⁻ = δ^T V⁺`: `T` periods of zero profit,
then the collusive phase (`δ^∞ = 0`: `V⁻ = 0` for `T = ∞`). -/
theorem eq_6_11 {α δ : ℝ} (prof : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (T : ℕ∞) : spPriceVminus α δ prof T = spPow δ T * spPriceVplus α δ prof T := by
  have := (sp_values (a := (1 - α) * (prof / 2)) (b := 0) hα0 hα1 hδ0 hδ1 T).1
  unfold spPriceVplus spPriceVminus
  rw [this]
  ring

/-- **Equation (6.14)** (Tirole, §6.7.1.1, p. 263). Any `(V⁺, V⁻)` solving (6.10)-(6.11) has
`V⁺ = ((1 − α)Πᵐ/2)/(1 − (1 − α)δ − αδ^{T+1})` and `V⁻ = δ^T V⁺`; in particular (6.10)-(6.11)
characterise the expected discounted values `spPriceVplus`, `spPriceVminus`. -/
theorem eq_6_14 {α δ : ℝ} (prof : ℝ) (hα0 : 0 ≤ α) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (T : ℕ∞) (Vp Vm : ℝ) :
    (Vp = (1 - α) * (prof / 2 + δ * Vp) + α * (δ * Vm) ∧ Vm = spPow δ T * Vp) ↔
      Vp = (1 - α) * (prof / 2) / spDen α δ T ∧ Vm = spPow δ T * Vp := by
  have hD := spDen_pos hα0 hδ0 hδ1 T
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [eq_div_iff hD.ne', spDen]
    rw [h2] at h1
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [h2]
    rw [eq_div_iff hD.ne', spDen] at h1
    linarith

/-- The closed form (6.14) for the Markov values. -/
theorem eq_6_14_value {α δ : ℝ} (prof : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (T : ℕ∞) :
    spPriceVplus α δ prof T = (1 - α) * (prof / 2) / spDen α δ T :=
  ((eq_6_14 prof hα0 hδ0 hδ1 T _ _).1
    ⟨eq_6_10 prof hα0 hα1 hδ0 hδ1 T, eq_6_11 prof hα0 hα1 hδ0 hδ1 T⟩).1

/-- **Equation (6.15)** (Tirole, §6.7.1.1, p. 263).
`V⁻ = ((1 − α)δ^T Πᵐ/2)/(1 − (1 − α)δ − αδ^{T+1})`. -/
theorem eq_6_15 {α δ : ℝ} (prof : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (T : ℕ∞) :
    spPriceVminus α δ prof T = (1 - α) * spPow δ T * (prof / 2) / spDen α δ T := by
  rw [eq_6_11 prof hα0 hα1 hδ0 hδ1 T, eq_6_14_value prof hα0 hα1 hδ0 hδ1 T]
  ring

/-- The incentive constraint (6.12) on a pair `(V⁺, V⁻)`:
`V⁺ ≥ (1 − α)(Πᵐ + δV⁻) + α(δV⁻)`. -/
def SpIC (α δ prof Vp Vm : ℝ) : Prop := (1 - α) * (prof + δ * Vm) + α * (δ * Vm) ≤ Vp

/-- **Equation (6.13)** (Tirole, §6.7.1.1, p. 263). Given (6.10) and `α < 1`, the incentive
constraint (6.12) is equivalent to `δ(V⁺ − V⁻) ≥ Πᵐ/2`. -/
theorem eq_6_13 {α δ prof Vp Vm : ℝ} (hα1 : α < 1)
    (h610 : Vp = (1 - α) * (prof / 2 + δ * Vp) + α * (δ * Vm)) :
    SpIC α δ prof Vp Vm ↔ prof / 2 ≤ δ * (Vp - Vm) := by
  unfold SpIC
  have h1 : 0 < 1 - α := by linarith
  constructor
  · intro h
    have : (1 - α) * (prof / 2) ≤ (1 - α) * (δ * (Vp - Vm)) := by nlinarith
    exact le_of_mul_le_mul_left this h1
  · intro h
    nlinarith

/-- (6.13) needs `α < 1`: for `α = 1` (never any demand) (6.10) gives `V⁺ = δV⁻`, (6.12) holds,
but `δ(V⁺ − V⁻) ≥ Πᵐ/2` fails for `Πᵐ > 0`, `V⁺ = V⁻ = 0`. -/
theorem eq_6_13_alpha_one : (0 : ℝ) = (1 - 1) * (1 / 2 + (1 / 2) * 0) + 1 * ((1 / 2) * 0) ∧
    SpIC 1 (1 / 2) 1 0 0 ∧ ¬ (1 : ℝ) / 2 ≤ 1 / 2 * (0 - 0) := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  unfold SpIC
  norm_num

/-- (6.16) for a general punishment discount `d ∈ [0, 1]` (`V⁻ = dV⁺`, e.g. `d = δ^T`, or the
expected `δ^T` of a randomised length, footnote 46): with
`V⁺ = ((1 − α)Πᵐ/2)/(1 − (1 − α)δ − αδd)`, (6.12) holds iff `1 ≤ 2(1 − α)δ + (2α − 1)δd`. -/
theorem sp_ic_iff_d {α δ prof d : ℝ} (hprof : 0 < prof) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hd1 : d ≤ 1) :
    SpIC α δ prof ((1 - α) * (prof / 2) / (1 - (1 - α) * δ - α * (δ * d)))
        (d * ((1 - α) * (prof / 2) / (1 - (1 - α) * δ - α * (δ * d)))) ↔
      1 ≤ 2 * (1 - α) * δ + (2 * α - 1) * (δ * d) := by
  have hD : 0 < 1 - (1 - α) * δ - α * (δ * d) := by
    have : α * (δ * d) ≤ α * δ :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hδ0 hd1) hα0
    nlinarith
  set D := 1 - (1 - α) * δ - α * (δ * d) with hDdef
  have h610 : (1 - α) * (prof / 2) / D = (1 - α) * (prof / 2 + δ * ((1 - α) * (prof / 2) / D)) +
      α * (δ * (d * ((1 - α) * (prof / 2) / D))) := by
    field_simp
    rw [hDdef]
    ring
  rw [eq_6_13 hα1 h610]
  have e : δ * ((1 - α) * (prof / 2) / D - d * ((1 - α) * (prof / 2) / D)) =
      prof / 2 * ((1 - α) * δ * (1 - d) / D) := by
    field_simp
  rw [e]
  have hp : 0 < prof / 2 := by linarith
  rw [le_mul_iff_one_le_right hp, one_le_div hD, hDdef]
  constructor <;> intro h <;> nlinarith

/-- **Equation (6.16)** (Tirole, §6.7.1.1, p. 263). For the values (6.14)-(6.15), with
`Πᵐ > 0`, `0 ≤ α < 1`, `0 ≤ δ < 1`, the incentive constraint (6.12) (equivalently (6.13)) holds
iff `1 ≤ 2(1 − α)δ + (2α − 1)δ^{T+1}`. -/
theorem eq_6_16 {α δ prof : ℝ} (hprof : 0 < prof) (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (T : ℕ∞) :
    SpIC α δ prof (spPriceVplus α δ prof T) (spPriceVminus α δ prof T) ↔
      1 ≤ 2 * (1 - α) * δ + (2 * α - 1) * (δ * spPow δ T) := by
  rw [eq_6_11 prof hα0 hα1.le hδ0 hδ1 T, eq_6_14_value prof hα0 hα1.le hδ0 hδ1 T, spDen]
  exact sp_ic_iff_d hprof hα0 hα1 hδ0 hδ1 (spPow_le_one hδ0 hδ1.le T)

/-! ### §6.7.1.1 The price game: strategies and incentives (pp. 262-263) -/

/-- **Claim** (Tirole, §6.7.1.1, p. 263). In the nonrepeated game both firms charge `c`: with
expected profits `(1 − α)Πⁱ(p₁, p₂)` (high demand with probability `1 − α < 1`, no demand
otherwise), the unique Nash equilibrium is the Bertrand outcome `p₁ = p₂ = c` (MWG's
`bertrandStage_nash_iff`; `c > 0`, `D(c) > 0`). -/
theorem claim_6_7_a {x : ℝ → ℝ} {pbar α : ℝ} (hx : IsBertrandDemand x pbar) (c : SgPrice)
    (hc : 0 < (c : ℝ)) (hxc : 0 < x c) (hα1 : α < 1) (q : Fin 2 → SgPrice) :
    IsStageNash (fun j p => (1 - α) * bertrandStage x c j p) q ↔ q = constPrice (Fin 2) c := by
  rw [← bertrandStage_nash_iff hx c hc hxc q]
  have h1 : 0 < 1 - α := by linarith
  exact forall_congr' fun j => forall_congr' fun a => mul_le_mul_iff_right₀ h1

/-- The rival of a firm undercutting the common price `p` sells nothing. -/
theorem sp_stage_rival (x : ℝ → ℝ) (c p a : SgPrice) {i j : Fin 2} (hij : j ≠ i)
    (h : (a : ℝ) < p) : bertrandStage x c j (update (constPrice (Fin 2) p) i a) = 0 := by
  unfold bertrandStage
  exact duopoly_profit_gt x c _ (j := j) (k := i)
    (by simpa [update_of_ne hij, constPrice] using h)

open Classical in
/-- The phase after a high-demand date of the collusive phase with prices `p`: the game stays
in the collusive phase (value `V⁺`) iff both firms make a positive profit; if one firm makes no
profit — publicly known (p. 262), even though prices are not observed — the punishment phase
starts (value `V⁻`). -/
noncomputable def spContinuation (x : ℝ → ℝ) (c : SgPrice) (Vp Vm : ℝ)
    (p : Fin 2 → SgPrice) : ℝ :=
  if ∀ j, 0 < bertrandStage x c j p then Vp else Vm

/-- Firm `i`'s expected payoff at a date of the collusive phase when it charges `a`, its rival
charges the collusive price `p`, and both follow the strategies from the next date on (a
one-shot deviation): with probability `1 − α` demand is high, firm `i` earns its Bertrand
profit and the next phase is determined by `spContinuation`; with probability `α` there is no
demand, nobody sells, and the punishment phase starts. -/
noncomputable def spCollusiveDev (x : ℝ → ℝ) (c p : SgPrice) (α δ Vp Vm : ℝ) (i : Fin 2)
    (a : SgPrice) : ℝ :=
  (1 - α) * (bertrandStage x c i (update (constPrice (Fin 2) p) i a) +
    δ * spContinuation x c Vp Vm (update (constPrice (Fin 2) p) i a)) + α * (δ * Vm)

/-- Firm `i`'s expected payoff at a date of the punishment phase when it charges `a` and its
rival charges `c`; the continuation value `W` does not depend on current prices (the
punishment lasts exactly `T` periods whatever happens). -/
noncomputable def spPunishDev (x : ℝ → ℝ) (c : SgPrice) (α δ W : ℝ) (i : Fin 2)
    (a : SgPrice) : ℝ :=
  (1 - α) * bertrandStage x c i (update (constPrice (Fin 2) c) i a) + δ * W

/-- No profitable one-shot deviation in either phase, given the continuation values `V⁺`, `V⁻`
(collusive price `p`). -/
def IsSpOneShot (x : ℝ → ℝ) (c p : SgPrice) (α δ Vp Vm : ℝ) : Prop :=
  (∀ i a, spCollusiveDev x c p α δ Vp Vm i a ≤ spCollusiveDev x c p α δ Vp Vm i p) ∧
    ∀ i a W, spPunishDev x c α δ W i a ≤ spPunishDev x c α δ W i c

/-- The collusive/punishment strategies with collusive price `p` and punishment length
`T ∈ ℕ ∪ {∞}` form an equilibrium (p. 263): no profitable one-shot deviation at the values
`V⁺ = spPriceVplus`, `V⁻ = spPriceVminus`. -/
def IsSpEquilibrium (x : ℝ → ℝ) (c p : SgPrice) (α δ : ℝ) (T : ℕ∞) : Prop :=
  IsSpOneShot x c p α δ (spPriceVplus α δ (saIndustryProfit x c p) T)
    (spPriceVminus α δ (saIndustryProfit x c p) T)

/-- **Claim** (Tirole, §6.7.1.1, p. 263). The strategies are always optimal in the punishment
phase: the rival charges `c` whatever happens, so a firm cannot improve on `c` (`α ≤ 1`). -/
theorem claim_6_7_b {x : ℝ → ℝ} {pbar α δ : ℝ} (hx : IsBertrandDemand x pbar) (c : SgPrice)
    (hα1 : α ≤ 1) (i : Fin 2) (a : SgPrice) (W : ℝ) :
    spPunishDev x c α δ W i a ≤ spPunishDev x c α δ W i c := by
  unfold spPunishDev
  rw [show update (constPrice (Fin 2) c) i c = constPrice (Fin 2) c from update_eq_self i _]
  have h := bertrandStage_nash (ι := Fin 2) hx c (by simp) i a
  have h1 : 0 ≤ 1 - α := by linarith
  have := mul_le_mul_of_nonneg_left h h1
  linarith

/-- Staying at the collusive price: the payoff is `(1 − α)(Π(p)/2 + δV⁺) + α(δV⁻)`. -/
theorem sp_dev_stay (x : ℝ → ℝ) (c p : SgPrice) (hp : 0 < saIndustryProfit x c p)
    (α δ Vp Vm : ℝ) (i : Fin 2) :
    spCollusiveDev x c p α δ Vp Vm i p =
      (1 - α) * (saIndustryProfit x c p / 2 + δ * Vp) + α * (δ * Vm) := by
  unfold spCollusiveDev spContinuation
  have hu : update (constPrice (Fin 2) p) i p = constPrice (Fin 2) p := update_eq_self i _
  have hs : ∀ j, bertrandStage x c j (constPrice (Fin 2) p) = saIndustryProfit x c p / 2 :=
    fun j => sg_stage_const x c p j
  have h2 : ∀ j : Fin 2, (0 : ℝ) < saIndustryProfit x c p / 2 := fun _ => by linarith
  simp only [hu, hs]
  split_ifs
  rfl

/-- Undercutting the collusive price to `a < p`: the payoff is `(1 − α)(Π(a) + δV⁻) + α(δV⁻)`
(the rival sells nothing, which triggers the punishment). -/
theorem sp_dev_under (x : ℝ → ℝ) (c p a : SgPrice) (h : (a : ℝ) < p) (α δ Vp Vm : ℝ)
    (i : Fin 2) :
    spCollusiveDev x c p α δ Vp Vm i a =
      (1 - α) * (saIndustryProfit x c a + δ * Vm) + α * (δ * Vm) := by
  unfold spCollusiveDev spContinuation
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by simp : 1 < Fintype.card (Fin 2)) i
  have hz := sp_stage_rival x c p a hj h
  have hn : ¬ ∀ k, 0 < bertrandStage x c k (update (constPrice (Fin 2) p) i a) :=
    fun hall => by have := hall j; linarith
  rw [sg_stage_undercut x c p a i h]
  simp [hn]

/-- Pricing above the collusive price: no sales, punishment. -/
theorem sp_dev_over (x : ℝ → ℝ) (c p a : SgPrice) (h : (p : ℝ) < a) (α δ Vp Vm : ℝ)
    (i : Fin 2) :
    spCollusiveDev x c p α δ Vp Vm i a = (1 - α) * (0 + δ * Vm) + α * (δ * Vm) := by
  unfold spCollusiveDev spContinuation
  have hz : bertrandStage x c i (update (constPrice (Fin 2) p) i a) = 0 :=
    (bertrandStage_update (x := x) (c := c) p a i (by simp)).2.1 h
  have hn : ¬ ∀ k, 0 < bertrandStage x c k (update (constPrice (Fin 2) p) i a) :=
    fun hall => by have := hall i; linarith
  rw [hz]
  simp [hn]

/-- A collusive price with positive industry profit exceeds `c ≥ 0`, so it is positive. -/
theorem sp_price_pos {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c p : SgPrice)
    (hp : 0 < saIndustryProfit x c p) : (c : ℝ) < p ∧ (0 : ℝ) < p := by
  unfold saIndustryProfit at hp
  have hxp := hx.nonneg p
  have : (c : ℝ) < p := by
    by_contra h
    have h' := not_lt.mp h
    nlinarith
  exact ⟨this, lt_of_le_of_lt c.2 this⟩

/-- Necessity of the incentive constraint: if no undercutting of the collusive price `p` is
profitable, then `(1 − α)(Π(p) + δV⁻) + α(δV⁻)` is at most the payoff of staying (the
deviation payoff tends to it as `a ↑ p`; `D` continuous). -/
theorem sp_ic_necessary {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c p : SgPrice)
    (hp : 0 < saIndustryProfit x c p) {α δ Vp Vm : ℝ} (i : Fin 2)
    (h : ∀ a, spCollusiveDev x c p α δ Vp Vm i a ≤ spCollusiveDev x c p α δ Vp Vm i p) :
    (1 - α) * (saIndustryProfit x c p + δ * Vm) + α * (δ * Vm) ≤
      spCollusiveDev x c p α δ Vp Vm i p := by
  obtain ⟨_, hp0⟩ := sp_price_pos hx c p hp
  have hg : Continuous fun a : ℝ => (1 - α) * (saIndustryProfit x c a + δ * Vm) + α * (δ * Vm) := by
    unfold saIndustryProfit
    have := hx.cont
    fun_prop
  have ht : Tendsto (fun a : ℝ => (1 - α) * (saIndustryProfit x c a + δ * Vm) + α * (δ * Vm))
      (𝓝[<] (p : ℝ)) (𝓝 ((1 - α) * (saIndustryProfit x c p + δ * Vm) + α * (δ * Vm))) :=
    (hg.tendsto (p : ℝ)).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hp0] with a ha
  have := h ⟨a, ha.1.le⟩
  rwa [sp_dev_under x c p ⟨a, ha.1.le⟩ ha.2] at this

/-- **Equation (6.12)** (Tirole, §6.7.1.1, p. 263). Given (6.10), no one-shot deviation from the
collusive phase at the monopoly price `pᵐ` (`Πᵐ > 0`) is profitable iff
`V⁺ ≥ (1 − α)(Πᵐ + δV⁻) + α(δV⁻)`: undercutting earns at most (and, as the undercut shrinks,
approaches) `Πᵐ` and triggers the punishment, pricing higher earns nothing and triggers it too;
with low demand nothing changes. -/
theorem eq_6_12 {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpm : IsSaMonopolyPrice x c pm) (hprofm : 0 < saIndustryProfit x c pm) {α δ Vp Vm : ℝ}
    (hα1 : α ≤ 1)
    (h610 : Vp = (1 - α) * (saIndustryProfit x c pm / 2 + δ * Vp) + α * (δ * Vm)) (i : Fin 2) :
    (∀ a, spCollusiveDev x c pm α δ Vp Vm i a ≤ spCollusiveDev x c pm α δ Vp Vm i pm) ↔
      SpIC α δ (saIndustryProfit x c pm) Vp Vm := by
  have hstay := sp_dev_stay x c pm hprofm α δ Vp Vm i
  rw [← h610] at hstay
  unfold SpIC
  constructor
  · intro h
    have := sp_ic_necessary hx c pm hprofm i h
    rwa [hstay] at this
  · intro h a
    rw [hstay]
    have h1 : 0 ≤ 1 - α := by linarith
    rcases lt_trichotomy (a : ℝ) pm with ha | ha | ha
    · rw [sp_dev_under x c pm a ha]
      have := mul_le_mul_of_nonneg_left (hpm a) h1
      nlinarith
    · have : a = pm := Subtype.ext ha
      rw [this, hstay]
    · rw [sp_dev_over x c pm a ha]
      have := mul_nonneg h1 hprofm.le
      nlinarith

/-- **Claim** (Tirole, §6.7.1.1, pp. 263-264). The collusive/punishment strategies at `pᵐ` with
punishment length `T ∈ ℕ ∪ {∞}` are an equilibrium iff (6.16)
`1 ≤ 2(1 − α)δ + (2α − 1)δ^{T+1}` (`Πᵐ > 0`, `0 ≤ α < 1`, `0 ≤ δ < 1`). -/
theorem sp_equilibrium_iff {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpm : IsSaMonopolyPrice x c pm) (hprofm : 0 < saIndustryProfit x c pm) {α δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (T : ℕ∞) :
    IsSpEquilibrium x c pm α δ T ↔ 1 ≤ 2 * (1 - α) * δ + (2 * α - 1) * (δ * spPow δ T) := by
  rw [← eq_6_16 hprofm hα0 hα1 hδ0 hδ1 T]
  have h610 := eq_6_10 (saIndustryProfit x c pm) hα0 hα1.le hδ0 hδ1 T
  constructor
  · intro h
    exact (eq_6_12 hx c pm hpm hprofm hα1.le h610 0).1 (h.1 0)
  · intro h
    exact ⟨fun i => (eq_6_12 hx c pm hpm hprofm hα1.le h610 i).2 h,
      fun i a W => claim_6_7_b hx c hα1.le i a W⟩


/-- **Footnote 45** (Tirole, p. 263). The "bang-bang" property: there is no reason to collude at
a price below `pᵐ`. If the strategies with some collusive price `p` (`Π(p) > 0`) and punishment
length `T` are an equilibrium, then so are those with `pᵐ` and the same `T` (the incentive
constraint (6.16) does not involve the collusive price), and they give a higher `V⁺`. -/
theorem footnote_6_45 {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c pm p : SgPrice)
    (hpm : IsSaMonopolyPrice x c pm) (hp : 0 < saIndustryProfit x c p) {α δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (T : ℕ∞)
    (h : IsSpEquilibrium x c p α δ T) :
    IsSpEquilibrium x c pm α δ T ∧
      spPriceVplus α δ (saIndustryProfit x c p) T ≤
        spPriceVplus α δ (saIndustryProfit x c pm) T := by
  have hpm' : 0 < saIndustryProfit x c pm := lt_of_lt_of_le hp (hpm p)
  have hnec := sp_ic_necessary hx c p hp 0 (h.1 0)
  rw [sp_dev_stay x c p hp, ← eq_6_10 _ hα0 hα1.le hδ0 hδ1 T] at hnec
  have h616 := (eq_6_16 hp hα0 hα1 hδ0 hδ1 T).1 hnec
  refine ⟨(sp_equilibrium_iff hx c pm hpm hpm' hα0 hα1 hδ0 hδ1 T).2 h616, ?_⟩
  rw [eq_6_14_value _ hα0 hα1.le hδ0 hδ1 T, eq_6_14_value _ hα0 hα1.le hδ0 hδ1 T]
  have hD := spDen_pos hα0 hδ0 hδ1 T
  have h1 : 0 ≤ 1 - α := by linarith
  gcongr
  exact hpm p

/-- The right-hand side `2(1 − α)δ + (2α − 1)δ^{T+1}` of (6.16), `T ∈ ℕ ∪ {∞}`. -/
noncomputable def spRHS (α δ : ℝ) (T : ℕ∞) : ℝ := 2 * (1 - α) * δ + (2 * α - 1) * (δ * spPow δ T)

/-- **Claim** (Tirole, §6.7.1.1, p. 264). `V⁺` (6.14) is a nonincreasing function of the
punishment length `T ∈ ℕ ∪ {∞}`: longer punishments reduce the expected profits. -/
theorem claim_6_7_c {α δ prof : ℝ} (hprof : 0 ≤ prof) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {T T' : ℕ∞} (h : T ≤ T') :
    spPriceVplus α δ prof T' ≤ spPriceVplus α δ prof T := by
  rw [eq_6_14_value _ hα0 hα1 hδ0 hδ1, eq_6_14_value _ hα0 hα1 hδ0 hδ1]
  have hD := spDen_pos hα0 hδ0 hδ1 T
  have hle : spDen α δ T ≤ spDen α δ T' := by
    unfold spDen
    have := mul_le_mul_of_nonneg_left (spPow_anti hδ0 hδ1.le h) (mul_nonneg hα0 hδ0)
    nlinarith
  have h1 : 0 ≤ 1 - α := by linarith
  exact div_le_div_of_nonneg_left (by positivity) hD hle

/-- **Claim** (Tirole, §6.7.1.1, p. 264), strict version: `V⁺` is strictly decreasing in `T`
when `0 < α < 1`, `0 < δ < 1` and `Πᵐ > 0`. -/
theorem claim_6_7_c_strict {α δ prof : ℝ} (hprof : 0 < prof) (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {T T' : ℕ∞} (h : T < T') :
    spPriceVplus α δ prof T' < spPriceVplus α δ prof T := by
  rw [eq_6_14_value _ hα0.le hα1.le hδ0.le hδ1, eq_6_14_value _ hα0.le hα1.le hδ0.le hδ1]
  have hD := spDen_pos hα0.le hδ0.le hδ1 T
  have hlt : spDen α δ T < spDen α δ T' := by
    unfold spDen
    have := mul_lt_mul_of_pos_left (spPow_strictAnti hδ0 hδ1 h) (mul_pos hα0 hδ0)
    nlinarith
  have h1 : 0 < 1 - α := by linarith
  exact div_lt_div_of_pos_left (by positivity) hD hlt

/-- **Claim** (Tirole, §6.7.1.1, p. 264). (6.16) is not satisfied for `T = 0`: its right-hand
side is then `δ < 1` (non-negligible punishments are required). -/
theorem claim_6_7_d (α : ℝ) {δ : ℝ} (hδ1 : δ < 1) : ¬ 1 ≤ spRHS α δ 0 := by
  have : spRHS α δ 0 = δ := by
    rw [show ((0 : ℕ∞)) = ((0 : ℕ) : ℕ∞) from rfl]
    unfold spRHS
    rw [spPow_natCast]
    ring
  rw [this]
  linarith

/-- **Claim** (Tirole, §6.7.1.1, p. 264). For `0 < δ < 1`, the right-hand side of (6.16)
increases (strictly) with `T ∈ ℕ` if and only if `α < 1/2`. -/
theorem claim_6_7_e {α δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    StrictMono (fun n : ℕ => spRHS α δ n) ↔ α < 1 / 2 := by
  have key : ∀ n : ℕ, spRHS α δ ((n + 1 : ℕ) : ℕ∞) - spRHS α δ (n : ℕ∞) =
      (1 - 2 * α) * (δ ^ (n + 1) * (1 - δ)) := by
    intro n
    unfold spRHS
    rw [spPow_natCast, spPow_natCast, pow_succ]
    ring
  have hpos : ∀ n : ℕ, 0 < δ ^ (n + 1) * (1 - δ) :=
    fun n => mul_pos (pow_pos hδ0 _) (by linarith)
  constructor
  · intro h
    by_contra hα
    have h01 : spRHS α δ ((0 : ℕ) : ℕ∞) < spRHS α δ ((0 + 1 : ℕ) : ℕ∞) := h (by norm_num)
    have k := key 0
    have : (1 - 2 * α) * (δ ^ (0 + 1) * (1 - δ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (hpos 0).le
    linarith
  · intro hα
    refine strictMono_nat_of_lt_succ fun n => ?_
    have := key n
    have := mul_pos (show (0 : ℝ) < 1 - 2 * α by linarith) (hpos n)
    simp only [Nat.cast_add, Nat.cast_one] at *
    linarith

/-- **Claim** (Tirole, §6.7.1.1, p. 264). If `α ≥ 1/2`, no `T ∈ ℕ ∪ {∞}` satisfies (6.16)
(`0 ≤ δ < 1`). -/
theorem claim_6_7_e_none {α δ : ℝ} (hα : 1 / 2 ≤ α) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (T : ℕ∞) :
    ¬ 1 ≤ spRHS α δ T := by
  unfold spRHS
  have h1 := spPow_le_one hδ0 hδ1.le T
  have : (2 * α - 1) * (δ * spPow δ T) ≤ (2 * α - 1) * δ :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hδ0 h1) (by linarith)
  nlinarith

/-- **Claim** (Tirole, §6.7.1.1, p. 264). If `α < 1/2`, the right-hand side of (6.16) is
maximal for `T = +∞` (strictly larger than at every finite `T`, `0 < δ`). -/
theorem claim_6_7_e_max {α δ : ℝ} (hα : α < 1 / 2) (hδ0 : 0 < δ) (T : ℕ∞) :
    spRHS α δ T ≤ spRHS α δ ⊤ ∧ (T ≠ ⊤ → spRHS α δ T < spRHS α δ ⊤) := by
  unfold spRHS
  rw [spPow_top]
  induction T using ENat.recTopCoe with
  | top => simp
  | coe n =>
    rw [spPow_natCast]
    have := mul_pos hδ0 (pow_pos hδ0 n)
    have : (2 * α - 1) * (δ * δ ^ n) < 0 := mul_neg_of_neg_of_pos (by linarith) this
    exact ⟨by linarith, fun _ => by linarith⟩

/-- **Claim** (Tirole, §6.7.1.1, p. 264). With maximal punishments (`T = +∞`), (6.16) holds iff
`(1 − α)δ ≥ 1/2`; so `(1 − α)δ ≥ 1/2` guarantees that the high price is sustainable, and is
also necessary for any `T` (by `claim_6_7_e_none`, `claim_6_7_e_max`). -/
theorem claim_6_7_f {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) (c pm : SgPrice)
    (hpm : IsSaMonopolyPrice x c pm) (hprofm : 0 < saIndustryProfit x c pm) {α δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsSpEquilibrium x c pm α δ ⊤ ↔ 1 / 2 ≤ (1 - α) * δ := by
  rw [sp_equilibrium_iff hx c pm hpm hprofm hα0 hα1 hδ0 hδ1, spPow_top]
  constructor <;> intro h <;> linarith

/-- **Claim** (Tirole, §6.7.1.1, p. 264). The condition `(1 − α)δ ≥ 1/2` generalises the
condition for deterministic demand, `α = 0`: `δ ≥ 1/2` (§6.3, `claim_6_3_c`). -/
theorem claim_6_7_f_deterministic {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar)
    (c pm : SgPrice) (hpm : IsSaMonopolyPrice x c pm) (hprofm : 0 < saIndustryProfit x c pm)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsSpEquilibrium x c pm 0 δ ⊤ ↔ 1 / 2 ≤ δ := by
  rw [claim_6_7_f hx c pm hpm hprofm le_rfl (by norm_num) hδ0 hδ1, sub_zero, one_mul]

/-- **Claim** (Tirole, §6.7.1.1, p. 264). The optimal punishment length: if some
`T ∈ ℕ ∪ {∞}` satisfies (6.16), the smallest such `T*` satisfies it and maximises `V⁺` over all
`T` satisfying (6.16) (`V⁺` is nonincreasing in `T`, `claim_6_7_c`). -/
theorem claim_6_7_g {α δ prof : ℝ} (hprof : 0 ≤ prof) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hex : ∃ T, 1 ≤ spRHS α δ T) :
    1 ≤ spRHS α δ (sInf {T | 1 ≤ spRHS α δ T}) ∧
      ∀ T, 1 ≤ spRHS α δ T → sInf {T | 1 ≤ spRHS α δ T} ≤ T ∧
        spPriceVplus α δ prof T ≤ spPriceVplus α δ prof (sInf {T | 1 ≤ spRHS α δ T}) := by
  refine ⟨csInf_mem hex, fun T hT => ⟨csInf_le' hT, ?_⟩⟩
  exact claim_6_7_c hprof hα0 hα1 hδ0 hδ1 (csInf_le' hT)

/-- **Claim** (Tirole, §6.7.1.1, p. 264): "a (finite) optimal length of punishment". If
`(1 − α)δ > 1/2`, some finite `T` satisfies (6.16), so the optimal `T*` is finite. -/
theorem claim_6_7_g_finite {α δ : ℝ} (hα0 : 0 ≤ α) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h : 1 / 2 < (1 - α) * δ) :
    ∃ n : ℕ, 1 ≤ spRHS α δ n ∧ sInf {T | 1 ≤ spRHS α δ T} ≤ n ∧
      sInf {T | 1 ≤ spRHS α δ T} ≠ ⊤ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 2 * (1 - α) * δ - 1 by linarith) hδ1
  have hn' : 1 ≤ spRHS α δ n := by
    unfold spRHS
    rw [spPow_natCast]
    have h1 : δ * δ ^ n ≤ δ ^ n := mul_le_of_le_one_left (pow_nonneg hδ0.le n) hδ1.le
    have h2 : 0 ≤ 2 * α * (δ * δ ^ n) := by positivity
    nlinarith
  have hle : sInf {T | 1 ≤ spRHS α δ T} ≤ n := csInf_le' hn'
  exact ⟨n, hn', hle, ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle⟩

/-- At the boundary `(1 − α)δ = 1/2`, only the infinite punishment satisfies (6.16): no finite
`T` does. -/
theorem claim_6_7_g_boundary {α δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h : (1 - α) * δ = 1 / 2) (n : ℕ) : ¬ 1 ≤ spRHS α δ n := by
  unfold spRHS
  rw [spPow_natCast]
  have hα : α < 1 / 2 := by nlinarith
  have := mul_pos hδ0 (pow_pos hδ0 n)
  have : (2 * α - 1) * (δ * δ ^ n) < 0 := mul_neg_of_neg_of_pos (by linarith) this
  nlinarith


/-! ### Footnote 46: randomised punishment lengths (p. 264) -/

/-- Footnote 46's randomising device: at the start of a punishment phase the length is `T`
with probability `1 − λ` and `T + 1` with probability `λ` (a public lottery). -/
noncomputable def spRandWeights (T : ℕ) (lam : ℝ) : Fin (T + 1 + 1) → ℝ :=
  (1 - lam) • Pi.single (Fin.castSucc (Fin.last T)) 1 + lam • Pi.single (Fin.last (T + 1)) 1

theorem sp_rand_weights_sum (T : ℕ) (lam : ℝ) (f : Fin (T + 1 + 1) → ℝ) :
    ∑ k, spRandWeights T lam k * f k =
      (1 - lam) * f (Fin.castSucc (Fin.last T)) + lam * f (Fin.last (T + 1)) := by
  simp only [spRandWeights, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    mul_ite, mul_one, mul_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- `V⁺` of the price game with the randomised punishment length. -/
noncomputable def spRandVplus (α δ prof : ℝ) (T : ℕ) (lam : ℝ) : ℝ :=
  spMarkovValue (spChain (T + 1) α (spRandWeights T lam)) (spReward ((1 - α) * (prof / 2)) 0)
    δ 0

/-- `V⁻` with the randomised punishment length: the expected value at the start of the
punishment phase, before the lottery. -/
noncomputable def spRandVminus (α δ prof : ℝ) (T : ℕ) (lam : ℝ) : ℝ :=
  ∑ k, spRandWeights T lam k *
    spMarkovValue (spChain (T + 1) α (spRandWeights T lam)) (spReward ((1 - α) * (prof / 2)) 0)
      δ k

/-- **Footnote 46** (Tirole, p. 264): the values with the randomised length. With
`d_λ = (1 − λ)δ^T + λδ^{T+1}`: `V⁻ = d_λV⁺`, (6.10) holds, and
`V⁺ = ((1 − α)Πᵐ/2)/(1 − (1 − α)δ − αδd_λ)`. -/
theorem footnote_6_46_values {α δ : ℝ} (prof : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (T : ℕ) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    spRandVminus α δ prof T lam =
        ((1 - lam) * δ ^ T + lam * δ ^ (T + 1)) * spRandVplus α δ prof T lam ∧
      spRandVplus α δ prof T lam = (1 - α) * (prof / 2 + δ * spRandVplus α δ prof T lam) +
        α * (δ * spRandVminus α δ prof T lam) ∧
      spRandVplus α δ prof T lam = (1 - α) * (prof / 2) /
        (1 - (1 - α) * δ - α * (δ * ((1 - lam) * δ ^ T + lam * δ ^ (T + 1)))) := by
  have hw0 : ∀ k, 0 ≤ spRandWeights T lam k := by
    intro k
    simp only [spRandWeights, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> nlinarith
  have hw1 : ∑ k, spRandWeights T lam k = 1 := by
    have := sp_rand_weights_sum T lam (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    ring
  obtain ⟨h1, h2⟩ := sp_chain_values (a := (1 - α) * (prof / 2)) (b := 0) hα0 hα1 hw0 hw1
    hδ0 hδ1
  rw [sp_rand_weights_sum T lam (fun k => δ ^ (k : ℕ))] at h1
  simp only [Fin.val_castSucc, Fin.val_last, zero_mul, zero_div, zero_add] at h1
  have e1 : spRandVminus α δ prof T lam =
      ((1 - lam) * δ ^ T + lam * δ ^ (T + 1)) * spRandVplus α δ prof T lam := h1
  have e2 : spRandVplus α δ prof T lam = (1 - α) * (prof / 2 + δ * spRandVplus α δ prof T lam) +
      α * (δ * spRandVminus α δ prof T lam) := by
    unfold spRandVplus spRandVminus
    linear_combination h2
  refine ⟨e1, e2, ?_⟩
  have hd1 : (1 - lam) * δ ^ T + lam * δ ^ (T + 1) ≤ 1 := by
    have a1 := pow_le_one₀ (n := T) hδ0 hδ1.le
    have a2 := pow_le_one₀ (n := T + 1) hδ0 hδ1.le
    nlinarith
  have hD : 0 < 1 - (1 - α) * δ - α * (δ * ((1 - lam) * δ ^ T + lam * δ ^ (T + 1))) := by
    have : α * (δ * ((1 - lam) * δ ^ T + lam * δ ^ (T + 1))) ≤ α * δ :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hδ0 hd1) hα0
    nlinarith
  rw [eq_div_iff hD.ne']
  rw [e1] at e2
  linarith

/-- The right-hand side of (6.16) under the randomised length is the mixture
`(1 − λ)·RHS(T) + λ·RHS(T + 1)`. -/
theorem sp_rand_rhs (α δ : ℝ) (T : ℕ) (lam : ℝ) :
    2 * (1 - α) * δ + (2 * α - 1) * (δ * ((1 - lam) * δ ^ T + lam * δ ^ (T + 1))) =
      (1 - lam) * spRHS α δ T + lam * spRHS α δ ((T + 1 : ℕ) : ℕ∞) := by
  unfold spRHS
  rw [spPow_natCast, spPow_natCast]
  ring

/-- **Footnote 46** (Tirole, p. 264): the randomised strategies at `pᵐ` are an equilibrium iff
the mixture `(1 − λ)RHS(T) + λRHS(T + 1)` of the right-hand sides of (6.16) is at least `1`. -/
theorem footnote_6_46_equilibrium_iff {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar)
    (c pm : SgPrice) (hpm : IsSaMonopolyPrice x c pm) (hprofm : 0 < saIndustryProfit x c pm)
    {α δ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (T : ℕ) {lam : ℝ}
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    IsSpOneShot x c pm α δ (spRandVplus α δ (saIndustryProfit x c pm) T lam)
        (spRandVminus α δ (saIndustryProfit x c pm) T lam) ↔
      1 ≤ (1 - lam) * spRHS α δ T + lam * spRHS α δ ((T + 1 : ℕ) : ℕ∞) := by
  obtain ⟨e1, e2, e3⟩ := footnote_6_46_values (saIndustryProfit x c pm) hα0 hα1.le hδ0 hδ1 T
    hl0 hl1
  have hd1 : (1 - lam) * δ ^ T + lam * δ ^ (T + 1) ≤ 1 := by
    have a1 := pow_le_one₀ (n := T) hδ0 hδ1.le
    have a2 := pow_le_one₀ (n := T + 1) hδ0 hδ1.le
    nlinarith
  have hic : SpIC α δ (saIndustryProfit x c pm) (spRandVplus α δ (saIndustryProfit x c pm) T lam)
      (spRandVminus α δ (saIndustryProfit x c pm) T lam) ↔
      1 ≤ (1 - lam) * spRHS α δ T + lam * spRHS α δ ((T + 1 : ℕ) : ℕ∞) := by
    rw [e1, e3, ← sp_rand_rhs]
    exact sp_ic_iff_d hprofm hα0 hα1 hδ0 hδ1 hd1
  rw [← hic]
  constructor
  · intro h
    exact (eq_6_12 hx c pm hpm hprofm hα1.le e2 0).1 (h.1 0)
  · intro h
    exact ⟨fun i => (eq_6_12 hx c pm hpm hprofm hα1.le e2 i).2 h,
      fun i a W => claim_6_7_b hx c hα1.le i a W⟩

/-- **Footnote 46** (Tirole, p. 264). If (6.16) fails at `T` but holds at `T + 1`, there is a
unique `λ* ∈ (0, 1]` at which the randomised constraint binds exactly; the randomised
constraint holds at `λ ∈ [0, 1]` iff `λ ≥ λ*`. -/
theorem footnote_6_46 {α δ : ℝ} {T : ℕ} (hT : ¬ 1 ≤ spRHS α δ T)
    (hT1 : 1 ≤ spRHS α δ ((T + 1 : ℕ) : ℕ∞)) :
    ∃ lam, 0 < lam ∧ lam ≤ 1 ∧
      (1 - lam) * spRHS α δ T + lam * spRHS α δ ((T + 1 : ℕ) : ℕ∞) = 1 ∧
      ∀ l, (1 ≤ (1 - l) * spRHS α δ T + l * spRHS α δ ((T + 1 : ℕ) : ℕ∞) ↔ lam ≤ l) := by
  set r0 := spRHS α δ T
  set r1 := spRHS α δ ((T + 1 : ℕ) : ℕ∞)
  have h0 : r0 < 1 := not_le.mp hT
  have hpos : 0 < r1 - r0 := by linarith
  refine ⟨(1 - r0) / (r1 - r0), div_pos (by linarith) hpos,
    (div_le_one hpos).2 (by linarith), ?_, fun l => ?_⟩
  · field_simp
    ring
  · have e : (1 - l) * r0 + l * r1 = r0 + l * (r1 - r0) := by ring
    rw [e, div_le_iff₀ hpos]
    constructor <;> intro h <;> linarith

/-- **Footnote 46** (Tirole, p. 264): randomising is better than rounding up. `V⁺` with the
randomised length is nonincreasing in `λ` and equals `V⁺` with length `T + 1` at `λ = 1`; so the
smallest `λ` satisfying the constraint (the binding `λ*` of `footnote_6_46`) maximises `V⁺` among
the randomised schemes and does at least as well as the integer `T + 1`. -/
theorem footnote_6_46_optimal {α δ : ℝ} (prof : ℝ) (hprof : 0 ≤ prof) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (T : ℕ) :
    (∀ l l', 0 ≤ l → l ≤ l' → l' ≤ 1 →
      spRandVplus α δ prof T l' ≤ spRandVplus α δ prof T l) ∧
      spRandVplus α δ prof T 1 = spPriceVplus α δ prof ((T + 1 : ℕ) : ℕ∞) := by
  have hnum : 0 ≤ (1 - α) * (prof / 2) := mul_nonneg (by linarith) (by linarith)
  refine ⟨fun l l' hl hll' hl' => ?_, ?_⟩
  · rw [(footnote_6_46_values prof hα0 hα1 hδ0 hδ1 T hl (hll'.trans hl')).2.2,
      (footnote_6_46_values prof hα0 hα1 hδ0 hδ1 T (hl.trans hll') hl').2.2]
    have hdl : (1 - l) * δ ^ T + l * δ ^ (T + 1) ≤ 1 := by
      have a1 := pow_le_one₀ (n := T) hδ0 hδ1.le
      have a2 := pow_le_one₀ (n := T + 1) hδ0 hδ1.le
      nlinarith
    have hD : 0 < 1 - (1 - α) * δ - α * (δ * ((1 - l) * δ ^ T + l * δ ^ (T + 1))) := by
      have : α * (δ * ((1 - l) * δ ^ T + l * δ ^ (T + 1))) ≤ α * δ :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hδ0 hdl) hα0
      nlinarith
    refine div_le_div_of_nonneg_left hnum hD ?_
    have hmono : (1 - l') * δ ^ T + l' * δ ^ (T + 1) ≤ (1 - l) * δ ^ T + l * δ ^ (T + 1) := by
      have : δ ^ (T + 1) ≤ δ ^ T := pow_le_pow_of_le_one hδ0 hδ1.le (by omega)
      nlinarith
    have := mul_le_mul_of_nonneg_left hmono (mul_nonneg hα0 hδ0)
    nlinarith
  · rw [(footnote_6_46_values prof hα0 hα1 hδ0 hδ1 T zero_le_one le_rfl).2.2,
      eq_6_14_value prof hα0 hα1 hδ0 hδ1, spDen, spPow_natCast]
    ring_nf


/-! ### Exercise 6.8 (p. 264; Answer p. 274) -/

/-- **Exercise 6.8** (Tirole, p. 264; Answer, p. 274). The rederivation of §6.7.1.1 is
`sp_equilibrium_iff` and `claim_6_7_g`: the optimal punishment length is the smallest `T`
satisfying (6.16). For `α = 1/4`, (6.16) reads `3δ − δ^{T+1} ≥ 2`. -/
theorem exercise_6_8 (δ : ℝ) (T : ℕ∞) : 1 ≤ spRHS (1 / 4) δ T ↔ 2 ≤ 3 * δ - δ * spPow δ T := by
  unfold spRHS
  constructor <;> intro h <;> linarith

/-- **Exercise 6.8** (Answer, p. 274): "δ ≥ 2/3 if this condition is to be satisfied for some
`T`": for `0 ≤ δ < 1`, some `T ∈ ℕ ∪ {∞}` satisfies (6.16) at `α = 1/4` iff `δ ≥ 2/3`. -/
theorem exercise_6_8_some {δ : ℝ} (hδ0 : 0 ≤ δ) :
    (∃ T : ℕ∞, 1 ≤ spRHS (1 / 4) δ T) ↔ 2 / 3 ≤ δ := by
  constructor
  · rintro ⟨T, hT⟩
    rw [exercise_6_8] at hT
    have := mul_nonneg hδ0 (spPow_nonneg hδ0 T)
    linarith
  · intro h
    refine ⟨⊤, ?_⟩
    rw [exercise_6_8, spPow_top]
    linarith

/-- **Exercise 6.8** (Tirole, p. 264): "δ must exceed 2/3". With a finite punishment length the
condition is strict: some `T ∈ ℕ` satisfies (6.16) at `α = 1/4` iff `δ > 2/3` (`0 ≤ δ < 1`). -/
theorem exercise_6_8_exceed {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (∃ n : ℕ, 1 ≤ spRHS (1 / 4) δ n) ↔ 2 / 3 < δ := by
  constructor
  · rintro ⟨n, hn⟩
    rw [exercise_6_8, spPow_natCast] at hn
    have h23 : 2 / 3 ≤ δ := by
      have := mul_nonneg hδ0 (pow_nonneg hδ0 n)
      linarith
    have := mul_pos (by linarith : (0 : ℝ) < δ) (pow_pos (by linarith : (0 : ℝ) < δ) n)
    linarith
  · intro h
    obtain ⟨n, hn, _⟩ := claim_6_7_g_finite (α := 1 / 4) (by norm_num) (by linarith) hδ1
      (by linarith)
    exact ⟨n, hn⟩

/-- **Exercise 6.8**: at `δ = 2/3` (and `α = 1/4`) only the infinite punishment works, so "δ
must exceed 2/3" holds exactly for finite punishments. -/
theorem exercise_6_8_two_thirds (n : ℕ) : ¬ 1 ≤ spRHS (1 / 4) (2 / 3) n :=
  claim_6_7_g_boundary (by norm_num) (by norm_num) (by norm_num) n

/-- **Exercise 6.8** (Answer, p. 274): "For `T = 1` it is not satisfied unless `δ = 1`":
for `δ ≤ 1`, `3δ − δ² ≥ 2` iff `δ = 1`. -/
theorem exercise_6_8_T_one {δ : ℝ} (hδ1 : δ ≤ 1) : 2 ≤ 3 * δ - δ * δ ^ 1 ↔ δ = 1 := by
  constructor
  · intro h
    nlinarith
  · rintro rfl
    norm_num

/-- **Exercise 6.8** (Tirole, p. 264): at least two periods of punishment are required: for
`0 ≤ δ < 1`, every `T ∈ ℕ ∪ {∞}` satisfying (6.16) at `α = 1/4` has `T ≥ 2` (`δ < 1`). -/
theorem exercise_6_8_two_periods {δ : ℝ} (hδ1 : δ < 1) {T : ℕ∞}
    (hT : 1 ≤ spRHS (1 / 4) δ T) : 2 ≤ T := by
  induction T using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    by_contra hn
    have hn2 : n < 2 := by exact_mod_cast not_le.mp hn
    interval_cases n
    · exact claim_6_7_d _ hδ1 hT
    · rw [exercise_6_8, spPow_natCast] at hT
      have := (exercise_6_8_T_one hδ1.le).1 hT
      linarith

/-- **Exercise 6.8**, an instance: for `α = 1/4`, `δ = 9/10` the optimal punishment length is
`T* = 3` (`3δ − δ⁴ ≈ 2.044 ≥ 2 > 3δ − δ³ ≈ 1.971`). -/
theorem exercise_6_8_instance : sInf {T : ℕ∞ | 1 ≤ spRHS (1 / 4) (9 / 10) T} = 3 := by
  have h3 : 1 ≤ spRHS (1 / 4) (9 / 10) ((3 : ℕ) : ℕ∞) := by
    rw [exercise_6_8, spPow_natCast]
    norm_num
  refine le_antisymm (csInf_le' h3) (le_csInf ⟨_, h3⟩ fun T hT => ?_)
  induction T using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    by_contra hn
    have hn3 : n < 3 := by exact_mod_cast not_le.mp hn
    have hT' : 1 ≤ spRHS (1 / 4) (9 / 10) ((n : ℕ) : ℕ∞) := hT
    rw [exercise_6_8, spPow_natCast] at hT'
    interval_cases n <;> norm_num at hT'


/-! ### §6.7.1.2 Quantity competition: Exercise 6.9 (pp. 264-265) -/

/-- Firm `i`'s expected per-period profit `Πⁱ(qᵢ, qⱼ) = E_θ[(θP(qᵢ + qⱼ) − c)qᵢ]` (p. 264) when
the market price is `θP(q₁ + q₂)` and `θ` has law `μ`. -/
noncomputable def spQProfit (μ : MeasureTheory.Measure ℝ) (P : ℝ → ℝ) (c qi qj : ℝ) : ℝ :=
  ∫ θ, (θ * P (qi + qj) - c) * qi ∂μ

/-- `Π(q) = E_θ[(θP(2q) − c)q]`, the expected per-period profit when both firms produce `q`. -/
noncomputable def spQSym (μ : MeasureTheory.Measure ℝ) (P : ℝ → ℝ) (c q : ℝ) : ℝ :=
  spQProfit μ P c q q

/-- The probability of a price war `α(qᵢ, qⱼ) = F(p⁺/P(qᵢ + qⱼ))`, `F` the c.d.f. of `θ`
(a war is triggered when the price `θP(qᵢ + qⱼ)` is at most the trigger price `p⁺`). -/
noncomputable def spQWar (μ : MeasureTheory.Measure ℝ) (P : ℝ → ℝ) (pplus qi qj : ℝ) : ℝ :=
  ProbabilityTheory.cdf μ (pplus / P (qi + qj))

/-- `q^c` is a symmetric Cournot output: `q^c` maximises `Πⁱ(qᵢ, q^c)`. -/
def IsSpCournot (μ : MeasureTheory.Measure ℝ) (P : ℝ → ℝ) (c qc : ℝ) : Prop :=
  ∀ q, spQProfit μ P c q qc ≤ spQProfit μ P c qc qc

/-- With an integrable shock, `Πⁱ(qᵢ, qⱼ) = (E[θ]P(qᵢ + qⱼ) − c)qᵢ`. -/
theorem spQProfit_eq (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ]
    (hθ : MeasureTheory.Integrable (fun θ : ℝ => θ) μ) (P : ℝ → ℝ) (c qi qj : ℝ) :
    spQProfit μ P c qi qj = ((∫ θ, θ ∂μ) * P (qi + qj) - c) * qi := by
  unfold spQProfit
  rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_sub (hθ.mul_const _)
    (MeasureTheory.integrable_const c), MeasureTheory.integral_mul_const,
    MeasureTheory.integral_const]
  simp

/-- In the punishment phase producing the Cournot output is optimal: the rival produces `q^c`
whatever happens and the continuation `W` does not depend on current outputs. -/
theorem sp_q_punish_optimal {μ : MeasureTheory.Measure ℝ} {P : ℝ → ℝ} {c qc : ℝ}
    (hqc : IsSpCournot μ P c qc) (δ W q : ℝ) :
    spQProfit μ P c q qc + δ * W ≤ spQProfit μ P c qc qc + δ * W := by
  have := hqc q
  linarith

/-- The closed form of `V⁺` for general rewards: `V⁺ = b/(1 − δ) + (a − b)/(1 − αδ^{T+1} −
(1 − α)δ)` (collusive reward `a`, punishment reward `b`). -/
theorem sp_vplus_closed {α δ a b : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (T : ℕ∞) :
    spVplus α δ a b T = b / (1 - δ) + (a - b) / (1 - α * (δ * spPow δ T) - (1 - α) * δ) ∧
      spVplus α δ a b T - spVminus α δ a b T =
        (a - b) / (1 - α * (δ * spPow δ T) - (1 - α) * δ) * (1 - spPow δ T) := by
  obtain ⟨h1, h2⟩ := sp_values (a := a) (b := b) hα0 hα1 hδ0 hδ1 T
  have hD := spDen_pos hα0 hδ0 hδ1 T
  unfold spDen at hD
  have hD' : 0 < 1 - α * (δ * spPow δ T) - (1 - α) * δ := by linarith
  have hd : (1 - δ) ≠ 0 := ne_of_gt (by linarith)
  set Vp := spVplus α δ a b T
  set Vm := spVminus α δ a b T
  set d := spPow δ T
  set D' := 1 - α * (δ * d) - (1 - α) * δ with hD'def
  set B := b / (1 - δ) with hBdef
  have hb : b = B * (1 - δ) := by rw [hBdef]; field_simp
  have hm : Vm = B * (1 - d) + d * Vp := by rw [h1, hBdef]; ring
  rw [hm] at h2
  have e : (Vp - B) * D' = a - b := by
    rw [hD'def]
    linear_combination h2 + hb
  have hVB : Vp - B = (a - b) / D' := by
    rw [← e, mul_div_assoc, div_self hD'.ne', mul_one]
  refine ⟨by linarith, ?_⟩
  rw [hm, show Vp - (B * (1 - d) + d * Vp) = (Vp - B) * (1 - d) by ring, hVB]

/-- **Exercise 6.9 (i)** (Tirole, p. 264). With collusive output `q⁺`, punishment by `T`
periods of Cournot output `q^c` (`T ∈ ℕ ∪ {∞}`), and `α⁺ = α(q⁺, q⁺)`,
`V⁺ = Π(q^c)/(1 − δ) + (Π(q⁺) − Π(q^c))/(1 − α⁺δ^{T+1} − (1 − α⁺)δ)`. -/
theorem exercise_6_9_i (μ : MeasureTheory.Measure ℝ) (P : ℝ → ℝ) (c pplus qplus qc : ℝ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (T : ℕ∞) :
    spVplus (spQWar μ P pplus qplus qplus) δ (spQSym μ P c qplus) (spQSym μ P c qc) T =
      spQSym μ P c qc / (1 - δ) + (spQSym μ P c qplus - spQSym μ P c qc) /
        (1 - spQWar μ P pplus qplus qplus * (δ * spPow δ T) -
          (1 - spQWar μ P pplus qplus qplus) * δ) :=
  (sp_vplus_closed (ProbabilityTheory.cdf_nonneg μ _) (ProbabilityTheory.cdf_le_one μ _) hδ0
    hδ1 T).1

/-- Firm `i`'s payoff from a one-shot deviation to output `qᵢ` in the collusive phase (rival at
`q⁺`): `Πⁱ(qᵢ, q⁺) + δ[(1 − α(qᵢ, q⁺))V⁺ + α(qᵢ, q⁺)V⁻]`. -/
noncomputable def spQDev (μ : MeasureTheory.Measure ℝ) (P : ℝ → ℝ) (c pplus qplus δ Vp Vm qi : ℝ) :
    ℝ :=
  spQProfit μ P c qi qplus +
    δ * ((1 - spQWar μ P pplus qi qplus) * Vp + spQWar μ P pplus qi qplus * Vm)

/-- **Exercise 6.9 (ii)** (Tirole, p. 264). The constraint of the program is the first-order
condition of the deviation problem. If `qᵢ ↦ Πⁱ(qᵢ, q⁺)` and `qᵢ ↦ α(qᵢ, q⁺)` have derivatives
`∂Πⁱ/∂qᵢ` and `∂α/∂qᵢ` at `q⁺`, then the deviation payoff has derivative
`∂Πⁱ/∂qᵢ − δ ∂α/∂qᵢ (V⁺ − V⁻)` there, with
`V⁺ − V⁻ = ((Π(q⁺) − Π(q^c))/(1 − α⁺δ^{T+1} − (1 − α⁺)δ))(1 − δ^T)`; it vanishes iff the printed
constraint holds; and if `q⁺` is a best (local) deviation — the strategies are an equilibrium —
the constraint holds. -/
theorem exercise_6_9_ii (μ : MeasureTheory.Measure ℝ) (P : ℝ → ℝ) (c pplus qplus qc : ℝ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (T : ℕ∞) {dProf dWar : ℝ}
    (hProf : HasDerivAt (fun q => spQProfit μ P c q qplus) dProf qplus)
    (hWar : HasDerivAt (fun q => spQWar μ P pplus q qplus) dWar qplus) :
    let aplus := spQWar μ P pplus qplus qplus
    let Vp := spVplus aplus δ (spQSym μ P c qplus) (spQSym μ P c qc) T
    let Vm := spVminus aplus δ (spQSym μ P c qplus) (spQSym μ P c qc) T
    let rhs := δ * dWar * ((spQSym μ P c qplus - spQSym μ P c qc) /
      (1 - aplus * (δ * spPow δ T) - (1 - aplus) * δ)) * (1 - spPow δ T)
    HasDerivAt (spQDev μ P c pplus qplus δ Vp Vm) (dProf - rhs) qplus ∧
      (dProf - rhs = 0 ↔ dProf = rhs) ∧
      (IsLocalMax (spQDev μ P c pplus qplus δ Vp Vm) qplus → dProf = rhs) := by
  intro aplus Vp Vm rhs
  have hdiff : Vp - Vm = (spQSym μ P c qplus - spQSym μ P c qc) /
      (1 - aplus * (δ * spPow δ T) - (1 - aplus) * δ) * (1 - spPow δ T) :=
    (sp_vplus_closed (ProbabilityTheory.cdf_nonneg μ _) (ProbabilityTheory.cdf_le_one μ _) hδ0
      hδ1 T).2
  have hr : rhs = δ * dWar * (Vp - Vm) := by
    rw [hdiff]
    simp only [rhs]
    ring
  have hd : HasDerivAt (spQDev μ P c pplus qplus δ Vp Vm) (dProf - rhs) qplus := by
    have h := hProf.add (((hWar.const_sub 1).mul_const Vp).add (hWar.mul_const Vm) |>.const_mul δ)
    rw [hr]
    convert h using 1
    · funext q
      simp only [spQDev, Pi.add_apply]
    · ring
  refine ⟨hd, sub_eq_zero, fun hmax => ?_⟩
  exact sub_eq_zero.1 (hmax.hasDerivAt_eq_zero hd)

/-- **Exercise 6.9 (iii)**, first-order ingredient (Tirole, p. 264, hint): at `q⁺ = q^m`,
increasing `q⁺` has no first-order effect on `V⁺` (for given `α⁺` and `T`): if `Π` has
derivative `0` at `q^m` (`q^m` maximises `Π`), so does
`q ↦ Π(q^c)/(1 − δ) + (Π(q) − Π(q^c))/(1 − α⁺δ^{T+1} − (1 − α⁺)δ)`. -/
theorem exercise_6_9_iii_flat {Pi : ℝ → ℝ} {qm b D : ℝ} (hPi : HasDerivAt Pi 0 qm) (δ : ℝ) :
    HasDerivAt (fun q => b / (1 - δ) + (Pi q - b) / D) 0 qm := by
  have := ((hPi.sub_const b).div_const D).const_add (b / (1 - δ))
  simpa using this

/-- **Exercise 6.9 (iii)**, the deviation incentive at `q^m` (Tirole, p. 264, hint): with
`Πⁱ(qᵢ, qⱼ) = (θ̄P(qᵢ + qⱼ) − c)qᵢ` (`θ̄ = E[θ]`), if `q^m` satisfies the first-order condition
of `max_q (θ̄P(2q) − c)q`, i.e. `θ̄(P(2q^m) + 2q^mP'(2q^m)) = c`, then
`∂Πⁱ/∂qᵢ(q^m, q^m) = −θ̄q^mP'(2q^m) > 0` when `θ̄ > 0`, `q^m > 0`, `P' < 0`: the temptation to
expand output at `q^m` is of first order, while its cost in `V⁺` is of second order
(`exercise_6_9_iii_flat`). -/
theorem exercise_6_9_iii_temptation {P : ℝ → ℝ} {θbar c qm dP : ℝ}
    (hP : HasDerivAt P dP (qm + qm)) (hfoc : θbar * (P (qm + qm) + 2 * qm * dP) = c)
    (hθ : 0 < θbar) (hqm : 0 < qm) (hdP : dP < 0) :
    HasDerivAt (fun q => (θbar * P (q + qm) - c) * q) (-(θbar * qm * dP)) qm ∧
      0 < -(θbar * qm * dP) := by
  refine ⟨?_, by nlinarith [mul_pos hθ hqm]⟩
  have h1 : HasDerivAt (fun q => P (q + qm)) dP qm := hP.comp_add_const qm qm
  have h2 := ((h1.const_mul θbar).sub_const c).mul (hasDerivAt_id qm)
  convert h2 using 1
  · rfl
  · change -(θbar * qm * dP) = θbar * dP * qm + (θbar * P (qm + qm) - c) * 1
    linear_combination -hfoc

/-- The c.d.f. of the point mass at `1` (no noise, `θ ≡ 1`). -/
theorem sp_cdf_dirac_one (x : ℝ) :
    ProbabilityTheory.cdf (MeasureTheory.Measure.dirac 1) x = if 1 ≤ x then 1 else 0 := by
  rw [ProbabilityTheory.cdf_eq_real]
  simp only [MeasureTheory.measureReal_def,
    MeasureTheory.Measure.dirac_apply' _ measurableSet_Iic, Set.indicator, Set.mem_Iic]
  split_ifs <;> simp

/-- **Exercise 6.9 (iii)**, the noiseless limit model (Tirole, p. 264): with no noise (`θ ≡ 1`,
`μ` the point mass at `1`) and the book's trigger rule (war iff the price is at most `p⁺`), NO
collusive output `q⁺` at which a firm's own marginal profit `∂Πⁱ/∂qᵢ(q⁺, q⁺)` is positive is
sustainable, whatever the trigger price `p⁺`, the discount factor and the continuation values:
a small expansion is either undetected (`p⁺ < P(2q⁺)`: no war after either output) or changes
nothing (`p⁺ ≥ P(2q⁺)`: war after both), and it raises the current profit. (`P` decreasing,
continuous and positive at `2q⁺`.) -/
theorem exercise_6_9_iii_noiseless {P : ℝ → ℝ} {c qplus pplus δ Vp Vm d : ℝ}
    (hP : Antitone P) (hPc : ContinuousAt P (qplus + qplus)) (hPpos : 0 < P (qplus + qplus))
    (hd : HasDerivAt (fun q => (P (q + qplus) - c) * q) d qplus) (hd0 : 0 < d) :
    ∃ q, qplus < q ∧ spQDev (MeasureTheory.Measure.dirac 1) P c pplus qplus δ Vp Vm qplus <
      spQDev (MeasureTheory.Measure.dirac 1) P c pplus qplus δ Vp Vm q := by
  have hprof : ∀ q, spQProfit (MeasureTheory.Measure.dirac 1) P c q qplus =
      (P (q + qplus) - c) * q := fun q => by
    simp [spQProfit, MeasureTheory.integral_dirac]
  have hs := hd.tendsto_slope_zero_right
  have e1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • ((fun q => (P (q + qplus) - c) * q) (qplus + t) -
      (fun q => (P (q + qplus) - c) * q) qplus) := hs.eventually (lt_mem_nhds hd0)
  have hPc' : Tendsto (fun t : ℝ => P (qplus + t + qplus)) (𝓝 0) (𝓝 (P (qplus + qplus))) := by
    have : Tendsto (fun t : ℝ => qplus + t + qplus) (𝓝 0) (𝓝 (qplus + qplus)) := by
      have hc : Continuous (fun t : ℝ => qplus + t + qplus) := by fun_prop
      simpa using hc.tendsto 0
    exact hPc.tendsto.comp this
  have e2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < P (qplus + t + qplus) ∧
      (pplus < P (qplus + qplus) → pplus < P (qplus + t + qplus)) := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have h1 := hPc'.eventually (lt_mem_nhds hPpos)
    by_cases hp : pplus < P (qplus + qplus)
    · filter_upwards [h1, hPc'.eventually (lt_mem_nhds hp)] with t ht1 ht2
      exact ⟨ht1, fun _ => ht2⟩
    · filter_upwards [h1] with t ht1
      exact ⟨ht1, fun h => absurd h hp⟩
  have e3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht1, ⟨ht2, ht3⟩, ht0⟩ := (e1.and (e2.and e3)).exists
  refine ⟨qplus + t, by linarith, ?_⟩
  have hgain : (P (qplus + qplus) - c) * qplus < (P (qplus + t + qplus) - c) * (qplus + t) := by
    simp only [smul_eq_mul] at ht1
    have := (mul_pos_iff_of_pos_left (inv_pos.2 ht0)).1 ht1
    linarith
  have hanti : P (qplus + t + qplus) ≤ P (qplus + qplus) := hP (by linarith)
  have hwar : spQWar (MeasureTheory.Measure.dirac 1) P pplus (qplus + t) qplus =
      spQWar (MeasureTheory.Measure.dirac 1) P pplus qplus qplus := by
    simp only [spQWar, sp_cdf_dirac_one]
    by_cases hp : pplus < P (qplus + qplus)
    · have hA : ¬ 1 ≤ pplus / P (qplus + t + qplus) := by
        rw [one_le_div ht2]; linarith [ht3 hp]
      have hB : ¬ 1 ≤ pplus / P (qplus + qplus) := by rw [one_le_div hPpos]; linarith
      simp only [hA, hB, ↓reduceIte]
    · have hA : 1 ≤ pplus / P (qplus + t + qplus) := by rw [one_le_div ht2]; linarith
      have hB : 1 ≤ pplus / P (qplus + qplus) := by rw [one_le_div hPpos]; linarith
      simp only [hA, hB, ↓reduceIte]
  simp only [spQDev, hprof, hwar]
  linarith

/-- **Exercise 6.9 (iii)**, "`q⁺ → q^m` as the noise vanishes" (Tirole, p. 264): the monopoly
output `q^m` (first-order condition `P(2q^m) + 2q^mP'(2q^m) = c`, `P' < 0`) is NOT sustainable
in the noiseless model by any trigger price (`exercise_6_9_iii_noiseless`,
`exercise_6_9_iii_temptation`): the limit `q⁺ → q^m` cannot be read as "`q⁺ = q^m` without
noise", and the noiseless model is a discontinuous limit of the noisy ones. -/
theorem exercise_6_9_iii_noiseless_qm {P : ℝ → ℝ} {c qm dP pplus δ Vp Vm : ℝ}
    (hP : Antitone P) (hPd : HasDerivAt P dP (qm + qm)) (hfoc : P (qm + qm) + 2 * qm * dP = c)
    (hqm : 0 < qm) (hdP : dP < 0) (hPpos : 0 < P (qm + qm)) :
    ∃ q, qm < q ∧ spQDev (MeasureTheory.Measure.dirac 1) P c pplus qm δ Vp Vm qm <
      spQDev (MeasureTheory.Measure.dirac 1) P c pplus qm δ Vp Vm q := by
  obtain ⟨hD, hpos⟩ := exercise_6_9_iii_temptation (c := c) hPd (by rw [one_mul]; exact hfoc)
    one_pos hqm hdP
  simp only [one_mul] at hD hpos
  exact exercise_6_9_iii_noiseless hP hPd.continuousAt hPpos hD hpos

/-- **Exercise 6.9 (iii)**, an instance of `exercise_6_9_iii_noiseless_qm`: `P(Q) = 1 − Q`,
`c = 0`, `q^m = 1/4`; without noise, every trigger price leaves a profitable expansion of the
monopoly output. -/
theorem exercise_6_9_iii_noiseless_instance (pplus δ Vp Vm : ℝ) :
    ∃ q, 1 / 4 < q ∧
      spQDev (MeasureTheory.Measure.dirac 1) (fun Q => 1 - Q) 0 pplus (1 / 4) δ Vp Vm (1 / 4) <
      spQDev (MeasureTheory.Measure.dirac 1) (fun Q => 1 - Q) 0 pplus (1 / 4) δ Vp Vm q := by
  have hd : HasDerivAt (fun Q : ℝ => 1 - Q) (-1) (1 / 4 + 1 / 4) := by
    simpa using (hasDerivAt_id (1 / 4 + 1 / 4 : ℝ)).const_sub 1
  exact exercise_6_9_iii_noiseless_qm (fun a b hab => by linarith) hd (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-! ### Footnote 47: the monotone likelihood ratio property (p. 265) -/

/-- **Footnote 47** (Tirole, p. 265): the conditional density `f(p | Q)` of the price given
aggregate output satisfies the monotone likelihood ratio property (MLRP) if
`∂/∂p ((∂f/∂Q)/f) < 0` (for all prices `p` and outputs `Q > 0`). -/
def IsSpMLRP (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ p Q, 0 < Q → deriv (fun p' => deriv (fun Q' => f p' Q') Q / f p' Q) p < 0

/-- An instance of MLRP: the exponential price density `f(p | Q) = Q e^{−Qp}` (a higher output
makes low prices more likely): `(∂f/∂Q)/f = 1/Q − p`, whose `p`-derivative is `−1 < 0`. -/
theorem footnote_6_47_instance : IsSpMLRP fun p Q => Q * Real.exp (-(Q * p)) := by
  intro p Q hQ
  have hfun : (fun p' => deriv (fun Q' => Q' * Real.exp (-(Q' * p'))) Q /
      (Q * Real.exp (-(Q * p')))) = fun p' => 1 / Q - p' := by
    funext p'
    have hd : HasDerivAt (fun Q' => Q' * Real.exp (-(Q' * p')))
        (1 * Real.exp (-(Q * p')) + Q * (Real.exp (-(Q * p')) * (-(1 * p')))) Q :=
      (hasDerivAt_id Q).mul (((hasDerivAt_id Q).mul_const p').neg.exp)
    rw [hd.deriv]
    have he := Real.exp_pos (-(Q * p'))
    field_simp
    ring
  rw [hfun]
  have : HasDerivAt (fun p' : ℝ => 1 / Q - p') (-1) p := by
    simpa using (hasDerivAt_id p).const_sub (1 / Q)
  rw [this.deriv]
  norm_num


/-! ### Footnote 44: a single sealed-bid auction (p. 262) -/

/-- Footnote 44's buyer: one unit is bought at any price `p ≤ v` (reservation value `v`). -/
noncomputable def spUnitDemand (v p : ℝ) : ℝ := if p ≤ v then 1 else 0

theorem spUnitDemand_nonneg (v p : ℝ) : 0 ≤ spUnitDemand v p := by
  unfold spUnitDemand
  split_ifs <;> norm_num

/-- Undercutting the rival at a price `a ≤ v` wins the auction at `a`. -/
theorem sp_unit_dev_lt (v c : ℝ) (q : Fin 2 → ℝ) {j k : Fin 2} (hk : k ≠ j) {a : ℝ}
    (ha : a < q k) (hav : a ≤ v) : bertrandProfit (spUnitDemand v) c (update q j a) j = a - c := by
  rw [duopoly_profit_lt _ c _ hk (by simpa [update_of_ne hk] using ha)]
  simp [spUnitDemand, hav]

/-- Quoting above the rival loses the auction. -/
theorem sp_unit_dev_gt (v c : ℝ) (q : Fin 2 → ℝ) {j k : Fin 2} (hk : k ≠ j) {a : ℝ}
    (ha : q k < a) : bertrandProfit (spUnitDemand v) c (update q j a) j = 0 :=
  duopoly_profit_gt _ c _ (j := j) (k := k) (by simpa [update_of_ne hk] using ha)

/-- **Footnote 44, first part** (Tirole, p. 262; Milgrom 1985), for the sealed-bid auction:
two firms with cost `c` quote prices simultaneously to a buyer with value `v > c`, who buys from
the lower quote (a tie is split). This is the Bertrand game with unit demand, and its unique
Nash equilibrium is `p₁ = p₂ = c`: the buyer pays the competitive price `c`. -/
theorem footnote_6_44_a {v c : ℝ} (hcv : c < v) (q : Fin 2 → ℝ) :
    IsStageNash (fun j p => bertrandProfit (spUnitDemand v) c p j) q ↔ q = fun _ => c := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hx1 : ∀ p, p ≤ v → spUnitDemand v p = 1 := fun p hp => by simp [spUnitDemand, hp]
  constructor
  · intro hN
    have hN0 : ∀ a, bertrandProfit (spUnitDemand v) c (update q 0 a) 0 ≤
        bertrandProfit (spUnitDemand v) c q 0 := fun a => hN 0 a
    have hN1 : ∀ a, bertrandProfit (spUnitDemand v) c (update q 1 a) 1 ≤
        bertrandProfit (spUnitDemand v) c q 1 := fun a => hN 1 a
    rcases lt_trichotomy (q 0) (q 1) with h | h | h
    · exfalso
      have hg1 : bertrandProfit (spUnitDemand v) c q 1 = 0 :=
        duopoly_profit_gt _ c q (j := 1) (k := 0) h
      have hg0 : bertrandProfit (spUnitDemand v) c q 0 = (q 0 - c) * spUnitDemand v (q 0) :=
        duopoly_profit_lt _ c q h10 h
      rcases lt_or_ge c (q 0) with hc | hc
      · have hm : c < min (q 0) v := lt_min hc hcv
        have := hN1 ((c + min (q 0) v) / 2)
        rw [sp_unit_dev_lt v c q h01 (by linarith [min_le_left (q 0) v])
          (by linarith [min_le_right (q 0) v]), hg1] at this
        linarith
      · rw [hx1 _ (by linarith), mul_one] at hg0
        rcases lt_or_eq_of_le hc with hc' | hc'
        · have := hN0 (q 1 + 1)
          rw [sp_unit_dev_gt v c q h10 (by linarith), hg0] at this
          linarith
        · have hm : c < min (q 1) v := lt_min (by linarith) hcv
          have := hN0 ((c + min (q 1) v) / 2)
          rw [sp_unit_dev_lt v c q h10 (by linarith [min_le_left (q 1) v])
            (by linarith [min_le_right (q 1) v]), hg0] at this
          linarith
    · have hg0 : bertrandProfit (spUnitDemand v) c q 0 =
          (q 0 - c) * spUnitDemand v (q 0) / 2 := duopoly_profit_eq _ c q h10 h
      have hq0 : q 0 = c := by
        rcases lt_trichotomy (q 0) c with hc | hc | hc
        · rw [hx1 _ (by linarith), mul_one] at hg0
          have := hN0 (q 1 + 1)
          rw [sp_unit_dev_gt v c q h10 (by linarith), hg0] at this
          linarith
        · exact hc
        · exfalso
          rcases le_or_gt (q 0) v with hv | hv
          · rw [hx1 _ hv, mul_one] at hg0
            have := hN0 (c + 3 * (q 0 - c) / 4)
            rw [sp_unit_dev_lt v c q h10 (by linarith) (by linarith), hg0] at this
            linarith
          · have hz : spUnitDemand v (q 0) = 0 := by simp [spUnitDemand, not_le.2 hv]
            rw [hz, mul_zero, zero_div] at hg0
            have := hN0 ((c + v) / 2)
            rw [sp_unit_dev_lt v c q h10 (by linarith) (by linarith), hg0] at this
            linarith
      funext k
      fin_cases k
      · exact hq0
      · simp only [Fin.mk_one]
        rw [← h, hq0]
    · exfalso
      have hg0 : bertrandProfit (spUnitDemand v) c q 0 = 0 :=
        duopoly_profit_gt _ c q (j := 0) (k := 1) h
      have hg1 : bertrandProfit (spUnitDemand v) c q 1 = (q 1 - c) * spUnitDemand v (q 1) :=
        duopoly_profit_lt _ c q h01 h
      rcases lt_or_ge c (q 1) with hc | hc
      · have hm : c < min (q 1) v := lt_min hc hcv
        have := hN0 ((c + min (q 1) v) / 2)
        rw [sp_unit_dev_lt v c q h10 (by linarith [min_le_left (q 1) v])
          (by linarith [min_le_right (q 1) v]), hg0] at this
        linarith
      · rw [hx1 _ (by linarith), mul_one] at hg1
        rcases lt_or_eq_of_le hc with hc' | hc'
        · have := hN1 (q 0 + 1)
          rw [sp_unit_dev_gt v c q h01 (by linarith), hg1] at this
          linarith
        · have hm : c < min (q 0) v := lt_min (by linarith) hcv
          have := hN1 ((c + min (q 0) v) / 2)
          rw [sp_unit_dev_lt v c q h01 (by linarith [min_le_left (q 0) v])
            (by linarith [min_le_right (q 0) v]), hg1] at this
          linarith
  · rintro rfl i a
    obtain ⟨k, hk⟩ := Fintype.exists_ne_of_one_lt_card (by simp : 1 < Fintype.card (Fin 2)) i
    have h0 : bertrandProfit (spUnitDemand v) c (fun _ => c) i = 0 := by
      simp [bertrandProfit]
    simp only [h0]
    rcases le_or_gt a c with ha | ha
    · exact bertrandProfit_le_zero (spUnitDemand_nonneg v) (by simpa using ha)
    · rw [sp_unit_dev_gt v c _ hk ha]

/-! ### Footnote 44: descending (open) auctions (p. 262) -/

/-- A seller's profit in an open descending (procurement) clock auction (Tirole, fn 44, p. 262;
Milgrom 1985): the price falls from the buyer's value; a seller with cost `c` who exits at
`own` while the rival exits at `riv` wins if it stays longer (`own < riv`) and is paid the
price `riv` at which the rival quits; a tie is split. -/
noncomputable def spClockPay (c own riv : ℝ) : ℝ :=
  if own < riv then riv - c else if own = riv then (own - c) / 2 else 0

/-- The descending clock as a stage game: exit prices in `[c, v]` (the clock starts at the
buyer's value `v`; no seller stays below its cost `c`). -/
noncomputable def spClock (c v : ℝ) (i : Fin 2) (e : Fin 2 → Set.Icc c v) : ℝ :=
  spClockPay c (e i) (e (1 - i))

theorem spClockPay_nonneg {c own riv : ℝ} (ho : c ≤ own) :
    0 ≤ spClockPay c own riv := by
  unfold spClockPay; split_ifs <;> linarith

theorem spClockPay_le {c own riv : ℝ} (hr : c ≤ riv) :
    spClockPay c own riv ≤ riv - c := by
  unfold spClockPay; split_ifs with h1 h2
  · exact le_rfl
  · rw [h2]; linarith
  · linarith

/-- Exiting at cost weakly dominates: `spClockPay c c riv = riv − c` is the most a seller can get
against a rival exit `riv ≥ c`. -/
theorem spClockPay_cost {c riv : ℝ} (hr : c ≤ riv) : spClockPay c c riv = riv - c := by
  unfold spClockPay; split_ifs with h1 h2
  · rfl
  · rw [h2]; ring
  · exact absurd (lt_of_le_of_ne hr (Ne.symm (fun h => h2 h.symm))) h1

/-- In `Fin 2`, the rival `1 − i` of `i` is not `i`. -/
theorem sp_fin2_sub (i : Fin 2) : (1 - i) ≠ i := by fin_cases i <;> decide

theorem spClock_update_self (c v : ℝ) (e : Fin 2 → Set.Icc c v) (i : Fin 2) (a : Set.Icc c v) :
    spClock c v i (update e i a) = spClockPay c a (e (1 - i)) := by
  simp [spClock, update_of_ne (sp_fin2_sub i)]

/-- **Footnote 44** (Tirole, p. 262; Milgrom 1985), a single descending auction. (i) Exiting at
cost weakly dominates every other exit price, strictly against some rival exit; so under the
refinement "no weakly dominated strategies" both sellers exit at `c` and the buyer pays the
competitive price `c` (as in the sealed-bid auction, `footnote_6_44_a`). (ii) Without the
refinement the claim fails: one seller quitting at once (`v`) and the other staying to its cost
is a Nash equilibrium at the monopoly price `v`. -/
theorem footnote_6_44_b {c v : ℝ} (hcv : c < v) :
    (∀ (i : Fin 2) (e : Fin 2 → Set.Icc c v) (a : Set.Icc c v),
      spClock c v i (update e i a) ≤ spClock c v i (update e i ⟨c, le_rfl, hcv.le⟩)) ∧
    (∀ (i : Fin 2) (a : Set.Icc c v), (a : ℝ) ≠ c → ∃ e : Fin 2 → Set.Icc c v,
      spClock c v i (update e i a) < spClock c v i (update e i ⟨c, le_rfl, hcv.le⟩)) ∧
    (∀ i, spClock c v i (fun _ => ⟨c, le_rfl, hcv.le⟩) = 0) ∧
    IsStageNash (spClock c v) ![⟨v, hcv.le, le_rfl⟩, ⟨c, le_rfl, hcv.le⟩] ∧
    spClock c v 1 ![⟨v, hcv.le, le_rfl⟩, ⟨c, le_rfl, hcv.le⟩] = v - c := by
  refine ⟨fun i e a => ?_, fun i a ha => ?_, fun i => ?_, ?_, ?_⟩
  · rw [spClock_update_self, spClock_update_self, spClockPay_cost (e (1 - i)).2.1]
    exact spClockPay_le (e (1 - i)).2.1
  · have hca : c < a := lt_of_le_of_ne a.2.1 (Ne.symm ha)
    refine ⟨fun _ => a, ?_⟩
    rw [spClock_update_self, spClock_update_self, spClockPay_cost a.2.1]
    simp only [spClockPay, lt_irrefl, ↓reduceIte]
    linarith
  · simp [spClock, spClockPay]
  · intro i
    revert i
    rw [Fin.forall_fin_two]
    refine ⟨fun a => ?_, fun a => ?_⟩
    · rw [spClock_update_self]
      have h1 : ((![⟨v, hcv.le, le_rfl⟩, ⟨c, le_rfl, hcv.le⟩] : Fin 2 → Set.Icc c v)
          (1 - 0) : ℝ) = c := rfl
      have h2 : ((![⟨v, hcv.le, le_rfl⟩, ⟨c, le_rfl, hcv.le⟩] : Fin 2 → Set.Icc c v)
          0 : ℝ) = v := rfl
      simp only [spClock, h1, h2]
      have := a.2.1
      unfold spClockPay; split_ifs <;> linarith
    · rw [spClock_update_self]
      have h1 : ((![⟨v, hcv.le, le_rfl⟩, ⟨c, le_rfl, hcv.le⟩] : Fin 2 → Set.Icc c v)
          (1 - 1) : ℝ) = v := rfl
      have h2 : ((![⟨v, hcv.le, le_rfl⟩, ⟨c, le_rfl, hcv.le⟩] : Fin 2 → Set.Icc c v)
          1 : ℝ) = c := rfl
      simp only [spClock, h1, h2]
      have := a.2.2
      unfold spClockPay; split_ifs <;> linarith
  · simp [spClock, spClockPay, hcv]

/-- The rotation scheme of footnote 44's repeated descending auction: in period `t` the seller
`t mod 2` is the designated winner and stays in the clock down to its cost (ready to match any
undercutting at once), the other quits at once at `v`. -/
noncomputable def spRot (c v : ℝ) (hcv : c ≤ v) (t : ℕ) : Fin 2 → Set.Icc c v := fun i =>
  if t % 2 = (i : ℕ) then ⟨c, le_rfl, hcv⟩ else ⟨v, hcv, le_rfl⟩

/-- **Footnote 44** (Tirole, p. 262; Milgrom 1985), the repeated descending auction: because a
deviation is observed at once and matched within the auction (the designated winner stays in
down to its cost), collusion at the monopoly price `v` is sustainable for EVERY discount factor
`δ ∈ [0, 1)`: the rotation scheme `spRot` (with reversion to both staying to cost after a
deviation) is a subgame-perfect equilibrium of the infinitely repeated clock auction (MWG's
`IsRepeatedSPNE`), and on its path the buyer pays `v` every period, the designated winner
earning `v − c`. (In contrast, the repeated sealed-bid auction is the repeated Bertrand game of
§6.3: collusion needs `δ` high enough, `claim_6_3_c`.) -/
theorem footnote_6_44_c {c v δ : ℝ} (hcv : c < v) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsRepeatedSPNE (spClock c v) δ
      (nashReversion (spRot c v hcv.le) (fun _ => ⟨c, le_rfl, hcv.le⟩)) ∧
    ∀ t (i : Fin 2), t % 2 = (i : ℕ) →
      spClock c v i (spRot c v hcv.le t) = v - c ∧
        spClock c v (1 - i) (spRot c v hcv.le t) = 0 := by
  have hb : ∀ i (x : Fin 2 → Set.Icc c v), |spClock c v i x| ≤ v - c := fun i x => by
    change |spClockPay c (x i) (x (1 - i))| ≤ v - c
    rw [abs_of_nonneg (spClockPay_nonneg (x i).2.1)]
    linarith [spClockPay_le (own := x i) (x (1 - i)).2.1, (x (1 - i)).2.2]
  have hn : ∀ i (x : Fin 2 → Set.Icc c v), 0 ≤ spClock c v i x := fun i x =>
    spClockPay_nonneg (x i).2.1
  have hrot : ∀ t (i : Fin 2), spClock c v i (spRot c v hcv.le t) =
      if t % 2 = (i : ℕ) then v - c else 0 := by
    intro t i
    have hm := Nat.mod_lt t (show 0 < 2 by norm_num)
    fin_cases i <;> rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with h | h <;>
      simp [spClock, spRot, spClockPay, h, hcv, not_lt.2 hcv.le, hcv.ne']
  have hstage : ∀ t, IsStageNash (spClock c v) (spRot c v hcv.le t) := by
    intro t i a
    rw [spClock_update_self, hrot]
    have hriv : ((spRot c v hcv.le t (1 - i)) : ℝ) = if t % 2 = (i : ℕ) then v else c := by
      have hm := Nat.mod_lt t (show 0 < 2 by norm_num)
      fin_cases i <;> rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with h | h <;> simp [spRot, h]
    rw [hriv]
    have ha1 := a.2.1
    have ha2 := a.2.2
    by_cases hti : t % 2 = (i : ℕ)
    · simp only [hti, ↓reduceIte]
      unfold spClockPay; split_ifs <;> linarith
    · simp only [hti, ↓reduceIte]
      unfold spClockPay; split_ifs <;> linarith
  have hqs : IsStageNash (spClock c v) (fun _ => ⟨c, le_rfl, hcv.le⟩) := by
    intro i a
    rw [spClock_update_self]
    simp only [spClock]
    have := a.2.1
    unfold spClockPay; split_ifs <;> linarith
  refine ⟨(nashReversion_spne_iff hδ0 hδ1 hb _ hqs).2 fun t i a _ => ?_, fun t i ht => ?_⟩
  · have h0 : spClock c v i (fun _ => ⟨c, le_rfl, hcv.le⟩) = 0 := by
      simp [spClock, spClockPay]
    rw [h0, zero_div, mul_zero, add_zero, pathValue_succ hδ0 hδ1 hb]
    have hpv : 0 ≤ pathValue (spClock c v) δ (spRot c v hcv.le) (t + 1) i :=
      tsum_nonneg fun n => mul_nonneg (pow_nonneg hδ0 n) (hn _ _)
    have := hstage t i a
    nlinarith
  · refine ⟨by rw [hrot]; simp [ht], ?_⟩
    rw [hrot]
    have hne : t % 2 ≠ ((1 - i : Fin 2) : ℕ) := by
      fin_cases i <;> simp_all
    simp [hne]

/-! ### Instances -/

/-- **Instance** of the price game with `D(p) = max{0, 10 − p}`, `c = 1`, `pᵐ = 11/2`
(`sg_instance`) and `α = 1/4`: for `δ = 9/10` the strategies with `T = 3` are an equilibrium and
those with `T = 2` are not; for `δ = 2/3` only `T = ∞` works. -/
theorem sp_instance :
    IsSpEquilibrium (bcLinDemand 10) cexC1 sgInstPm (1 / 4) (9 / 10) (3 : ℕ) ∧
      ¬ IsSpEquilibrium (bcLinDemand 10) cexC1 sgInstPm (1 / 4) (9 / 10) (2 : ℕ) ∧
      IsSpEquilibrium (bcLinDemand 10) cexC1 sgInstPm (1 / 4) (2 / 3) ⊤ ∧
      ∀ n : ℕ, ¬ IsSpEquilibrium (bcLinDemand 10) cexC1 sgInstPm (1 / 4) (2 / 3) n := by
  obtain ⟨hx, hpm, _, hval, _⟩ := sg_instance
  have hpm' : IsSaMonopolyPrice (bcLinDemand 10) (cexC1 : ℝ) (sgInstPm : ℝ) := hpm
  have hprof : 0 < saIndustryProfit (bcLinDemand 10) (cexC1 : ℝ) (sgInstPm : ℝ) := by
    change 0 < saIndustryProfit (bcLinDemand 10) 1 (11 / 2)
    rw [hval]
    norm_num
  have e := fun δ (h0 : (0 : ℝ) ≤ δ) (h1 : δ < 1) T =>
    sp_equilibrium_iff hx cexC1 sgInstPm hpm' hprof (α := 1 / 4) (δ := δ) (by norm_num)
      (by norm_num) h0 h1 T
  refine ⟨?_, ?_, ?_, fun n => ?_⟩
  · rw [e _ (by norm_num) (by norm_num), spPow_natCast]
    norm_num
  · rw [e _ (by norm_num) (by norm_num), spPow_natCast]
    norm_num
  · rw [e _ (by norm_num) (by norm_num), spPow_top]
    norm_num
  · rw [e _ (by norm_num) (by norm_num)]
    exact claim_6_7_g_boundary (by norm_num) (by norm_num) (by norm_num) n

/-- **Instance** of footnote 46: with the same data (`α = 1/4`, `δ = 9/10`), randomising the
punishment length between `2` and `3` with equal probabilities is an equilibrium, although the
integer length `2` is not (`sp_instance`). -/
theorem footnote_6_46_instance :
    IsSpOneShot (bcLinDemand 10) cexC1 sgInstPm (1 / 4) (9 / 10)
      (spRandVplus (1 / 4) (9 / 10) (saIndustryProfit (bcLinDemand 10) cexC1 sgInstPm) 2 (1 / 2))
      (spRandVminus (1 / 4) (9 / 10) (saIndustryProfit (bcLinDemand 10) cexC1 sgInstPm) 2
        (1 / 2)) := by
  obtain ⟨hx, hpm, _, hval, _⟩ := sg_instance
  have hprof : 0 < saIndustryProfit (bcLinDemand 10) (cexC1 : ℝ) (sgInstPm : ℝ) := by
    change 0 < saIndustryProfit (bcLinDemand 10) 1 (11 / 2)
    rw [hval]
    norm_num
  rw [footnote_6_46_equilibrium_iff hx cexC1 sgInstPm hpm hprof (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)]
  unfold spRHS
  rw [spPow_natCast, spPow_natCast]
  norm_num

/-- **Instance** of a symmetric Cournot output for Exercise 6.9: no noise (`θ = 1`),
`P(Q) = 1 − Q`, `c = 0`; then `q^c = 1/3`. -/
theorem sp_q_cournot_instance :
    IsSpCournot (MeasureTheory.Measure.dirac 1) (fun Q => 1 - Q) 0 (1 / 3) := by
  intro q
  unfold spQProfit
  rw [MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
  nlinarith [sq_nonneg (q - 1 / 3)]

end TIO.DynamicPriceCompetition
