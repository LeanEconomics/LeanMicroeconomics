/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGMarketPower.Bertrand
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# Price rigidities: the alternating-move price game (Tirole, §6.4, pp. 253-256; §6.7.2.1-2)

**The model (p. 254).** Two firms sell perfect substitutes and move alternately: firm 1 at
odd, firm 2 at even periods, and a price is locked in for two periods. Prices lie in a finite
set `S`; `prof k h` is a firm's per-period profit when it charges `p_k` and its rival `p_h`. A
Markov reaction function is a (possibly mixed) map from the rival's committed price to a
distribution over own prices (`IsAmReaction`, the `α_hk` of §6.7.2.2; pure ones via `amPure`).
Against the rival's reaction `ρ`, a firm's decision problem at its decision dates has state
`p_h`. A deviation is ANY behaviour strategy (`IsAmBehaviour`: a distribution over own prices
for every history of prices and every committed rival price). Its objective `∑_t δᵗΠⁱ` is
`amPayoff`, the limit of the payoffs over the first `n` two-period cycles (`amJ`), which
exists for `0 ≤ δ < 1` (`amJ_tendsto`). `IsAmBestReply`: no behaviour strategy does better from
any history. `IsAmMPE`: Markov perfect equilibrium (each reaction a best reply to the other).

**Results.** Value `amValue` and the Bellman equation (`am_bellman`, uniqueness
`am_value_eq_of_fixed`); the Bellman characterisation of §6.4 (`claim_6_4_a`); the
one-period-deviation criterion (`claim_6_7_h` = `claim_6_4_b`), with the book's two steps:
(a) finite sequences, by induction on their length (`amJ_le_of_super`), (b) infinite ones, via
`δ < 1` (`amPayoff_le_of_super`). The system (6.17) (`IsEq617`, `eq_6_17_value`), and
`claim_6_7_i`: `(R, R)` is a symmetric MPE iff `(V, W, α)` solves (6.17)
(`eq_6_17_printed_counterexample`: with the printed `∑_k α_hk ≥ 1` this fails).

**The kinked-demand-curve example (§6.4.1).** `D(p) = 1 − p`, `c = 0`, `p_h = h/6`; firm profit
is MWG's Bertrand duopoly profit (`kdProfit`, `kd_profit_36`), Table 6.1 (`table_6_1`,
`kdReaction`). Exercise 6.10: the valuations (`exercise_6_10_values`), `α` (uniqueness
`exercise_6_10_alpha_unique`, limit `4/7` and sign `exercise_6_10_alpha`), and the equilibrium
for every `δ ∈ [5/9, 1)` (`exercise_6_10`, hence `claim_6_4_c`); the focal-price check
`claim_6_4_d`; Remark 1's numbers (`remark_6_4_1`); Remark 2's Edgeworth cycle is an MPE for
every `δ ∈ [3/5, 1)` (`claim_6_4_e`).

Departures (docs/corrections.md): equilibrium is checked at a firm's decision dates against all
behaviour strategies; (6.17) uses `∑_k α_hk = 1`; "δ close to 1" is made explicit (`δ ≥ 5/9`,
`δ ≥ 3/5`); Answer 6.10's `W₂` denominator is `1 − δ`.
-/

namespace TIO.DynamicPriceCompetition

open MWG.MarketPower Filter Topology

variable {S : Type*} [Fintype S]

/-! ### The model -/

/-- A (possibly mixed) **Markov reaction function** (Tirole, §6.7.2.2, p. 266): `α h k ≥ 0` is
the probability that a firm reacts to the rival's committed price `p_h` by charging `p_k`, and
`∑_k α h k = 1`. -/
def IsAmReaction (α : S → S → ℝ) : Prop := ∀ h, (∀ k, 0 ≤ α h k) ∧ ∑ k, α h k = 1

/-- A history at one of a firm's decision dates: the list (latest first) of the earlier pairs
(rival's committed price, own price chosen in reaction). -/
abbrev AmHist (S : Type*) := List (S × S)

/-- A **behaviour strategy** of a firm: at each of its decision dates, given the whole history of
prices and the rival's currently committed price, a probability distribution over its price. This
is the class of all (history-dependent, mixed) strategies. -/
def IsAmBehaviour (σ : AmHist S → S → S → ℝ) : Prop :=
  ∀ hist h, (∀ k, 0 ≤ σ hist h k) ∧ ∑ k, σ hist h k = 1

/-- The Markov strategy `α` as a behaviour strategy (Tirole, p. 254): it ignores the history. -/
def amMarkov (α : S → S → ℝ) : AmHist S → S → S → ℝ := fun _ h k => α h k

/-- The expected profit over one decision cycle (two periods) of a firm that charges `p_k`
against the rival's committed `p_h`, when the rival then reacts by `ρ`: `Π(p_k, p_h) +
δ ∑_ℓ ρ_{kℓ} Π(p_k, p_ℓ)` (Tirole, p. 254: the price is locked in for two periods). -/
def amReward (prof : S → S → ℝ) (δ : ℝ) (ρ : S → S → ℝ) (h k : S) : ℝ :=
  prof k h + δ * ∑ ℓ, ρ k ℓ * prof k ℓ

/-- Expected discounted profit over the first `n` decision cycles (`2n` periods) of a firm
using the behaviour strategy `σ` from the history `hist`, the rival being committed to `p_h`
and reacting by `ρ`. The objective `∑_t δᵗ Πⁱ(p_it, p_jt)` (p. 254) is its limit. -/
def amJ (prof : S → S → ℝ) (δ : ℝ) (ρ : S → S → ℝ) (σ : AmHist S → S → S → ℝ) :
    ℕ → AmHist S → S → ℝ
  | 0, _, _ => 0
  | n + 1, hist, h => ∑ k, σ hist h k *
      (amReward prof δ ρ h k + δ ^ 2 * ∑ ℓ, ρ k ℓ * amJ prof δ ρ σ n ((h, k) :: hist) ℓ)

/-- **The objective** (Tirole, p. 254): the expected present discounted value `∑_t δᵗΠⁱ` of
the behaviour strategy `σ` against the rival's reaction `ρ`, from the history `hist` with the
rival committed to `p_h` (the limit of `amJ`; it exists, `amJ_tendsto`). -/
noncomputable def amPayoff (prof : S → S → ℝ) (δ : ℝ) (ρ : S → S → ℝ)
    (σ : AmHist S → S → S → ℝ) (hist : AmHist S) (h : S) : ℝ :=
  limUnder atTop fun n => amJ prof δ ρ σ n hist h

/-- `amJ` for a Markov strategy, without the history. -/
def amJM (prof : S → S → ℝ) (δ : ℝ) (ρ α : S → S → ℝ) : ℕ → S → ℝ
  | 0, _ => 0
  | n + 1, h => ∑ k, α h k * (amReward prof δ ρ h k + δ ^ 2 * ∑ ℓ, ρ k ℓ * amJM prof δ ρ α n ℓ)

/-- The value `V(p_h)` of the Markov strategy `α` against `ρ` (Tirole, pp. 254, 266). -/
noncomputable def amValue (prof : S → S → ℝ) (δ : ℝ) (ρ α : S → S → ℝ) (h : S) : ℝ :=
  amPayoff prof δ ρ (amMarkov α) [] h

/-- `α` is a **best reply** to the rival's Markov reaction `ρ`: from every history and every
committed rival price, no behaviour strategy (history-dependent, mixed) does better. -/
def IsAmBestReply (prof : S → S → ℝ) (δ : ℝ) (ρ α : S → S → ℝ) : Prop :=
  ∀ σ, IsAmBehaviour σ → ∀ hist h,
    amPayoff prof δ ρ σ hist h ≤ amPayoff prof δ ρ (amMarkov α) hist h

/-- **Markov perfect equilibrium** (Tirole, p. 254): a pair of Markov reaction functions, each a
best reply to the other at every decision date (firm `i`'s profit is `profᵢ (own) (rival)`). -/
def IsAmMPE (prof₁ prof₂ : S → S → ℝ) (δ : ℝ) (α₁ α₂ : S → S → ℝ) : Prop :=
  IsAmReaction α₁ ∧ IsAmReaction α₂ ∧ IsAmBestReply prof₁ δ α₂ α₁ ∧ IsAmBestReply prof₂ δ α₁ α₂

/-! ### Weighted averages -/

theorem am_wavg_abs_le {w f : S → ℝ} {c : ℝ} (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (hf : ∀ k, |f k| ≤ c) : |∑ k, w k * f k| ≤ c := by
  calc |∑ k, w k * f k| ≤ ∑ k, |w k * f k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, w k * c := Finset.sum_le_sum fun k _ => by
        rw [abs_mul, abs_of_nonneg (hw0 k)]; exact mul_le_mul_of_nonneg_left (hf k) (hw0 k)
    _ = c := by rw [← Finset.sum_mul, hw1, one_mul]

theorem am_wavg_le {w f g : S → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hfg : ∀ k, f k ≤ g k) :
    ∑ k, w k * f k ≤ ∑ k, w k * g k :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hfg k) (hw0 k)

theorem am_wavg_add_const {w f : S → ℝ} (hw1 : ∑ k, w k = 1) (c : ℝ) :
    ∑ k, w k * (f k + c) = ∑ k, w k * f k + c := by
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]

/-! ### Existence of the payoff -/

/-- A bound on the one-cycle rewards. -/
def amBound (prof : S → S → ℝ) (δ : ℝ) (ρ : S → S → ℝ) : ℝ :=
  ∑ h, ∑ k, |amReward prof δ ρ h k|

theorem amReward_abs_le (prof : S → S → ℝ) (δ : ℝ) (ρ : S → S → ℝ) (h k : S) :
    |amReward prof δ ρ h k| ≤ amBound prof δ ρ :=
  (Finset.single_le_sum (f := fun k => |amReward prof δ ρ h k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ k)).trans
    (Finset.single_le_sum (f := fun h => ∑ k, |amReward prof δ ρ h k|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ h))

theorem amJ_succ_sub {prof : S → S → ℝ} {δ : ℝ} {ρ : S → S → ℝ} {σ : AmHist S → S → S → ℝ}
    (hσ : IsAmBehaviour σ) (hρ : IsAmReaction ρ) (n : ℕ) :
    ∀ hist h, |amJ prof δ ρ σ (n + 1) hist h - amJ prof δ ρ σ n hist h|
      ≤ amBound prof δ ρ * (δ ^ 2) ^ n := by
  induction n with
  | zero =>
    intro hist h
    simp only [amJ, mul_zero, Finset.sum_const_zero, add_zero, sub_zero, pow_zero, mul_one]
    exact am_wavg_abs_le (hσ hist h).1 (hσ hist h).2 fun k => amReward_abs_le prof δ ρ h k
  | succ n ih =>
    intro hist h
    have e : amJ prof δ ρ σ (n + 1 + 1) hist h - amJ prof δ ρ σ (n + 1) hist h =
        ∑ k, σ hist h k * (δ ^ 2 * ∑ ℓ, ρ k ℓ * (amJ prof δ ρ σ (n + 1) ((h, k) :: hist) ℓ -
          amJ prof δ ρ σ n ((h, k) :: hist) ℓ)) := by
      simp only [amJ, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [mul_sub, Finset.sum_sub_distrib]; ring
    rw [e]
    refine am_wavg_abs_le (hσ hist h).1 (hσ hist h).2 fun k => ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg δ)]
    calc _ ≤ δ ^ 2 * (amBound prof δ ρ * (δ ^ 2) ^ n) := mul_le_mul_of_nonneg_left
          (am_wavg_abs_le (hρ k).1 (hρ k).2 fun ℓ => ih _ _) (sq_nonneg δ)
      _ = _ := by ring

/-- The finite-horizon payoffs converge, so the objective `∑ δᵗΠⁱ` is well defined for every
behaviour strategy when `0 ≤ δ < 1`. -/
theorem amJ_tendsto {prof : S → S → ℝ} {δ : ℝ} {ρ : S → S → ℝ} {σ : AmHist S → S → S → ℝ}
    (hσ : IsAmBehaviour σ) (hρ : IsAmReaction ρ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hist : AmHist S) (h : S) :
    Tendsto (fun n => amJ prof δ ρ σ n hist h) atTop (𝓝 (amPayoff prof δ ρ σ hist h)) := by
  have hr : δ ^ 2 < 1 := by nlinarith
  have hc : CauchySeq fun n => amJ prof δ ρ σ n hist h := by
    refine cauchySeq_of_le_geometric (δ ^ 2) (amBound prof δ ρ) hr fun n => ?_
    rw [Real.dist_eq, abs_sub_comm]; exact amJ_succ_sub hσ hρ n hist h
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  exact tendsto_nhds_limUnder ⟨a, ha⟩

theorem amMarkov_behaviour {α : S → S → ℝ} (hα : IsAmReaction α) :
    IsAmBehaviour (amMarkov α) := fun _ h => hα h

theorem amJ_markov (prof : S → S → ℝ) (δ : ℝ) (ρ α : S → S → ℝ) (n : ℕ) :
    ∀ hist h, amJ prof δ ρ (amMarkov α) n hist h = amJM prof δ ρ α n h := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih => intro hist h; simp only [amJ, amJM, amMarkov, ih]

theorem amPayoff_markov (prof : S → S → ℝ) (δ : ℝ) (ρ α : S → S → ℝ) (hist : AmHist S) (h : S) :
    amPayoff prof δ ρ (amMarkov α) hist h = amValue prof δ ρ α h := by
  simp only [amValue, amPayoff, amJ_markov]

theorem amJM_tendsto {prof : S → S → ℝ} {δ : ℝ} {ρ α : S → S → ℝ} (hα : IsAmReaction α)
    (hρ : IsAmReaction ρ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (h : S) :
    Tendsto (fun n => amJM prof δ ρ α n h) atTop (𝓝 (amValue prof δ ρ α h)) := by
  have := amJ_tendsto (prof := prof) (amMarkov_behaviour hα) hρ hδ0 hδ1 [] h
  have e := funext fun n => amJ_markov prof δ ρ α n [] h
  rw [e] at this
  exact this

/-! ### The Bellman equation -/

/-- **Bellman equation** for a Markov strategy (Tirole, p. 254): `V(p_h) = ∑_k α_hk [Π(p_k, p_h) +
δ∑_ℓ ρ_kℓ Π(p_k, p_ℓ) + δ² ∑_ℓ ρ_kℓ V(p_ℓ)]`. -/
theorem am_bellman {prof : S → S → ℝ} {δ : ℝ} {ρ α : S → S → ℝ} (hα : IsAmReaction α)
    (hρ : IsAmReaction ρ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (h : S) :
    amValue prof δ ρ α h = ∑ k, α h k *
      (amReward prof δ ρ h k + δ ^ 2 * ∑ ℓ, ρ k ℓ * amValue prof δ ρ α ℓ) := by
  have h1 := (amJM_tendsto (prof := prof) hα hρ hδ0 hδ1 h).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => amJM prof δ ρ α (n + 1) h) atTop (𝓝 (∑ k, α h k *
      (amReward prof δ ρ h k + δ ^ 2 * ∑ ℓ, ρ k ℓ * amValue prof δ ρ α ℓ))) := by
    simp only [amJM]
    exact tendsto_finsetSum _ fun k _ => (tendsto_const_nhds.add ((tendsto_finsetSum _
      fun ℓ _ => (amJM_tendsto hα hρ hδ0 hδ1 ℓ).const_mul _).const_mul _)).const_mul _
  exact tendsto_nhds_unique h1 h2

/-- A fixed point of the Bellman equation of `α` IS the value of `α` (uniqueness). -/
theorem am_value_eq_of_fixed {prof : S → S → ℝ} {δ : ℝ} {ρ α : S → S → ℝ} {V : S → ℝ}
    (hα : IsAmReaction α) (hρ : IsAmReaction ρ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hV : ∀ h, V h = ∑ k, α h k * (amReward prof δ ρ h k + δ ^ 2 * ∑ ℓ, ρ k ℓ * V ℓ)) (h : S) :
    amValue prof δ ρ α h = V h := by
  have hr : δ ^ 2 < 1 := by nlinarith
  have hb : ∀ n h, |amJM prof δ ρ α n h - V h| ≤ (∑ h, |V h|) * (δ ^ 2) ^ n := by
    intro n
    induction n with
    | zero =>
      intro h
      simp only [amJM, zero_sub, abs_neg, pow_zero, mul_one]
      exact Finset.single_le_sum (f := fun h => |V h|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ h)
    | succ n ih =>
      intro h
      have e : amJM prof δ ρ α (n + 1) h - V h = ∑ k, α h k *
          (δ ^ 2 * ∑ ℓ, ρ k ℓ * (amJM prof δ ρ α n ℓ - V ℓ)) := by
        rw [hV h]
        simp only [amJM, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [mul_sub, Finset.sum_sub_distrib]; ring
      rw [e]
      refine am_wavg_abs_le (hα h).1 (hα h).2 fun k => ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg δ)]
      calc _ ≤ δ ^ 2 * ((∑ h, |V h|) * (δ ^ 2) ^ n) := mul_le_mul_of_nonneg_left
            (am_wavg_abs_le (hρ k).1 (hρ k).2 fun ℓ => ih ℓ) (sq_nonneg δ)
        _ = _ := by ring
  have ht : Tendsto (fun n => amJM prof δ ρ α n h) atTop (𝓝 (V h)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg δ) hr).const_mul
        (∑ h, |V h|))
    rw [Real.dist_eq]; exact hb n h
  exact tendsto_nhds_unique (amJM_tendsto hα hρ hδ0 hδ1 h) ht

/-! ### The one-period-deviation criterion -/

/-- **Step (a) of §6.7.2.1** (finite sequences of deviations, by induction on their length): if
`U` has no profitable one-period deviation (`U` is a super-solution of the Bellman equation),
the first `n` cycles of any behaviour strategy earn at most `U(p_h) + δ²ⁿM`. -/
theorem amJ_le_of_super {prof : S → S → ℝ} {δ : ℝ} {ρ : S → S → ℝ}
    {σ : AmHist S → S → S → ℝ} {U : S → ℝ} {M : ℝ} (hσ : IsAmBehaviour σ) (hρ : IsAmReaction ρ)
    (hU : ∀ h k, amReward prof δ ρ h k + δ ^ 2 * ∑ ℓ, ρ k ℓ * U ℓ ≤ U h)
    (hM : ∀ h, -U h ≤ M) (n : ℕ) :
    ∀ hist h, amJ prof δ ρ σ n hist h ≤ U h + (δ ^ 2) ^ n * M := by
  induction n with
  | zero => intro hist h; simp only [amJ, pow_zero, one_mul]; linarith [hM h]
  | succ n ih =>
    intro hist h
    calc amJ prof δ ρ σ (n + 1) hist h
        ≤ ∑ k, σ hist h k * ((amReward prof δ ρ h k + δ ^ 2 * ∑ ℓ, ρ k ℓ * U ℓ) +
            (δ ^ 2) ^ (n + 1) * M) := by
          refine am_wavg_le (hσ hist h).1 fun k => ?_
          have := am_wavg_le (hρ k).1 fun ℓ => ih ((h, k) :: hist) ℓ
          rw [am_wavg_add_const (hρ k).2] at this
          have h2 := mul_le_mul_of_nonneg_left this (sq_nonneg δ)
          have e : (δ ^ 2) ^ (n + 1) * M = δ ^ 2 * ((δ ^ 2) ^ n * M) := by ring
          rw [e]
          linarith
      _ ≤ ∑ k, σ hist h k * (U h + (δ ^ 2) ^ (n + 1) * M) :=
          am_wavg_le (hσ hist h).1 fun k => by linarith [hU h k]
      _ = U h + (δ ^ 2) ^ (n + 1) * M := by
          rw [← Finset.sum_mul, (hσ hist h).2, one_mul]

/-- **Step (b) of §6.7.2.1** (infinite sequences of deviations, via `δ < 1`): a super-solution
`U` bounds the payoff of every behaviour strategy. -/
theorem amPayoff_le_of_super {prof : S → S → ℝ} {δ : ℝ} {ρ : S → S → ℝ}
    {σ : AmHist S → S → S → ℝ} {U : S → ℝ} (hσ : IsAmBehaviour σ) (hρ : IsAmReaction ρ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hU : ∀ h k, amReward prof δ ρ h k + δ ^ 2 * ∑ ℓ, ρ k ℓ * U ℓ ≤ U h) (hist : AmHist S)
    (h : S) : amPayoff prof δ ρ σ hist h ≤ U h := by
  have hr : δ ^ 2 < 1 := by nlinarith
  have hM : ∀ h, -U h ≤ ∑ h, |U h| := fun h => (neg_le_abs (U h)).trans
    (Finset.single_le_sum (f := fun h => |U h|) (fun _ _ => abs_nonneg _) (Finset.mem_univ h))
  have ht : Tendsto (fun n => U h + (δ ^ 2) ^ n * ∑ h, |U h|) atTop (𝓝 (U h)) := by
    simpa using tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg δ)
      hr).mul_const (∑ h, |U h|))
  exact le_of_tendsto_of_tendsto' (amJ_tendsto hσ hρ hδ0 hδ1 hist h) ht
    fun n => amJ_le_of_super hσ hρ hU hM n hist h

/-- The one-period deviation to `p_k` at the current date, conforming to `α` afterwards. -/
def amOneDev [DecidableEq S] (α : S → S → ℝ) (k : S) : AmHist S → S → S → ℝ :=
  fun hist h k' => if hist.isEmpty then (if k' = k then 1 else 0) else α h k'

omit [Fintype S] in
theorem amOneDev_behaviour [Fintype S] [DecidableEq S] {α : S → S → ℝ} (hα : IsAmReaction α)
    (k : S) : IsAmBehaviour (amOneDev α k) := by
  intro hist h
  cases hist with
  | nil => refine ⟨fun k' => ?_, ?_⟩ <;> simp [amOneDev]; split_ifs <;> norm_num
  | cons a t => simpa [amOneDev] using hα h

theorem amJ_oneDev_cons [DecidableEq S] (prof : S → S → ℝ) (δ : ℝ) (ρ α : S → S → ℝ) (k : S)
    (n : ℕ) : ∀ a hist h, amJ prof δ ρ (amOneDev α k) n (a :: hist) h = amJM prof δ ρ α n h := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih => intro a hist h; simp only [amJ, amJM, amOneDev, List.isEmpty_cons, ih]; rfl

/-- The payoff of the one-period deviation to `p_k`: `Π(p_k,p_h) + δ∑ρΠ + δ²∑_ℓ ρ_kℓ V(p_ℓ)`. -/
theorem amPayoff_oneDev [DecidableEq S] {prof : S → S → ℝ} {δ : ℝ} {ρ α : S → S → ℝ}
    (hα : IsAmReaction α) (hρ : IsAmReaction ρ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (h k : S) :
    amPayoff prof δ ρ (amOneDev α k) [] h =
      amReward prof δ ρ h k + δ ^ 2 * ∑ ℓ, ρ k ℓ * amValue prof δ ρ α ℓ := by
  have h1 := (amJ_tendsto (prof := prof) (amOneDev_behaviour hα k) hρ hδ0 hδ1 [] h).comp
    (tendsto_add_atTop_nat 1)
  have e : (fun n => amJ prof δ ρ (amOneDev α k) n [] h) ∘ (fun n => n + 1) =
      fun n => amReward prof δ ρ h k + δ ^ 2 * ∑ ℓ, ρ k ℓ * amJM prof δ ρ α n ℓ := by
    funext n
    simp [amJ, amOneDev, amJ_oneDev_cons]
  rw [e] at h1
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.add ((tendsto_finsetSum _
    fun ℓ _ => (amJM_tendsto hα hρ hδ0 hδ1 ℓ).const_mul _).const_mul _))

/-- **The one-period-deviation criterion** (Tirole, §6.7.2.1, p. 265): the Markov strategy `α`
is a best reply to `ρ` against ALL behaviour strategies (history-dependent, mixed, deviating at
any finite or infinite set of dates) iff no one-period deviation is profitable:
`Π(p_k,p_h) + δ∑_ℓρ_kℓΠ(p_k,p_ℓ) + δ²∑_ℓ ρ_kℓ V(p_ℓ) ≤ V(p_h)` for all `h, k`. Necessity is
`amPayoff_oneDev`; sufficiency is steps (a) `amJ_le_of_super` and (b) `amPayoff_le_of_super`. -/
theorem claim_6_7_h {prof : S → S → ℝ} {δ : ℝ} {ρ α : S → S → ℝ}
    (hα : IsAmReaction α) (hρ : IsAmReaction ρ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsAmBestReply prof δ ρ α ↔ ∀ h k,
      amReward prof δ ρ h k + δ ^ 2 * ∑ ℓ, ρ k ℓ * amValue prof δ ρ α ℓ ≤ amValue prof δ ρ α h := by
  classical
  constructor
  · intro hbr h k
    have := hbr _ (amOneDev_behaviour hα k) [] h
    rwa [amPayoff_oneDev hα hρ hδ0 hδ1, amPayoff_markov] at this
  · intro hU σ hσ hist h
    rw [amPayoff_markov]
    exact amPayoff_le_of_super hσ hρ hδ0 hδ1 hU hist h

/-- **The one-period-deviation criterion** as stated in §6.4 (Tirole, p. 254): necessary and
sufficient for equilibrium (the same statement as `claim_6_7_h`). -/
theorem claim_6_4_b {prof : S → S → ℝ} {δ : ℝ} {ρ α : S → S → ℝ}
    (hα : IsAmReaction α) (hρ : IsAmReaction ρ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsAmBestReply prof δ ρ α ↔ ∀ h k,
      amReward prof δ ρ h k + δ ^ 2 * ∑ ℓ, ρ k ℓ * amValue prof δ ρ α ℓ ≤ amValue prof δ ρ α h :=
  claim_6_7_h hα hρ hδ0 hδ1

/-! ### Scale invariance -/

theorem amJ_mul (prof : S → S → ℝ) (c δ : ℝ) (ρ : S → S → ℝ) (σ : AmHist S → S → S → ℝ)
    (n : ℕ) : ∀ hist h, amJ (fun k h => c * prof k h) δ ρ σ n hist h =
      c * amJ prof δ ρ σ n hist h := by
  induction n with
  | zero => intro _ _; simp [amJ]
  | succ n ih =>
    intro hist h
    simp only [amJ, amReward, ih]
    rw [Finset.mul_sum (s := Finset.univ) (a := c)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e1 : ∑ ℓ, ρ k ℓ * (c * prof k ℓ) = c * ∑ ℓ, ρ k ℓ * prof k ℓ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ ℓ, ρ k ℓ * (c * amJ prof δ ρ σ n ((h, k) :: hist) ℓ) =
        c * ∑ ℓ, ρ k ℓ * amJ prof δ ρ σ n ((h, k) :: hist) ℓ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e1, e2]; ring

theorem amPayoff_mul {prof : S → S → ℝ} {c δ : ℝ} {ρ : S → S → ℝ} {σ : AmHist S → S → S → ℝ}
    (hσ : IsAmBehaviour σ) (hρ : IsAmReaction ρ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hist : AmHist S)
    (h : S) : amPayoff (fun k h => c * prof k h) δ ρ σ hist h = c * amPayoff prof δ ρ σ hist h := by
  have h1 := amJ_tendsto (prof := fun k h => c * prof k h) hσ hρ hδ0 hδ1 hist h
  simp only [amJ_mul] at h1
  exact tendsto_nhds_unique h1 ((amJ_tendsto hσ hρ hδ0 hδ1 hist h).const_mul c)

/-- Multiplying all profits by `c > 0` (e.g. Tirole's "all profits multiplied by 36", p. 255)
does not change best replies. -/
theorem amBestReply_mul_iff {prof : S → S → ℝ} {c δ : ℝ} {ρ α : S → S → ℝ} (hc : 0 < c)
    (hα : IsAmReaction α) (hρ : IsAmReaction ρ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsAmBestReply (fun k h => c * prof k h) δ ρ α ↔ IsAmBestReply prof δ ρ α := by
  constructor
  · intro hb σ hσ hist h
    have := hb σ hσ hist h
    rwa [amPayoff_mul hσ hρ hδ0 hδ1, amPayoff_mul (amMarkov_behaviour hα) hρ hδ0 hδ1,
      mul_le_mul_iff_right₀ hc] at this
  · intro hb σ hσ hist h
    rw [amPayoff_mul hσ hρ hδ0 hδ1, amPayoff_mul (amMarkov_behaviour hα) hρ hδ0 hδ1]
    exact mul_le_mul_of_nonneg_left (hb σ hσ hist h) hc.le

/-! ### Pure reaction functions and the Bellman equation of §6.4 -/

/-- A pure Markov reaction function `R` as a degenerate distribution. -/
def amPure [DecidableEq S] (R : S → S) : S → S → ℝ := fun h k => if R h = k then 1 else 0

theorem amPure_reaction [DecidableEq S] (R : S → S) : IsAmReaction (amPure R) := by
  intro h; refine ⟨fun k => ?_, ?_⟩ <;> simp only [amPure]
  · split_ifs <;> norm_num
  · simp

theorem amPure_sum [DecidableEq S] (R : S → S) (h : S) (f : S → ℝ) :
    ∑ k, amPure R h k * f k = f (R h) := by
  simp [amPure]

/-- **Claim** (Tirole, §6.4, p. 254): in a Markov perfect equilibrium `(R₁, R₂)` in pure
strategies, firm 1's value `V¹(p₂)` of reacting to `p₂` is
`max_{p₁} [Π¹(p₁,p₂) + δΠ¹(p₁,R₂(p₁)) + δ²V¹(R₂(p₁))]`, where `V¹(R₂(p₁)) = Π¹(R₁(R₂(p₁)),R₂(p₁))
+ ⋯` is the value of following `R₁` from `R₂(p₁)` on, and `R₁(p₂)` attains the maximum for all
`p₂`. (The converse is `claim_6_4_b`.) -/
theorem claim_6_4_a [DecidableEq S] {prof₁ prof₂ : S → S → ℝ} {δ : ℝ} {R₁ R₂ : S → S}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (heq : IsAmMPE prof₁ prof₂ δ (amPure R₁) (amPure R₂)) (h : S) :
    IsGreatest (Set.range fun k => prof₁ k h + δ * prof₁ k (R₂ k) +
        δ ^ 2 * amValue prof₁ δ (amPure R₂) (amPure R₁) (R₂ k))
      (amValue prof₁ δ (amPure R₂) (amPure R₁) h) ∧
    amValue prof₁ δ (amPure R₂) (amPure R₁) h = prof₁ (R₁ h) h + δ * prof₁ (R₁ h) (R₂ (R₁ h)) +
        δ ^ 2 * amValue prof₁ δ (amPure R₂) (amPure R₁) (R₂ (R₁ h)) := by
  have hb := (claim_6_7_h (prof := prof₁) (amPure_reaction R₁) (amPure_reaction R₂) hδ0
    hδ1).1 heq.2.2.1
  have hv := am_bellman (prof := prof₁) (amPure_reaction R₁) (amPure_reaction R₂) hδ0 hδ1 h
  simp only [amPure_sum, amReward] at hb hv
  refine ⟨⟨⟨R₁ h, hv.symm⟩, ?_⟩, hv⟩
  rintro _ ⟨k, rfl⟩
  exact hb h k

/-! ### The dynamic programming equations (6.17) -/

/-- The value `W_k` of a firm committed to `p_k` whose rival is about to react (Tirole, p. 266):
`W_k = ∑_ℓ α_kℓ [Π(p_k, p_ℓ) + δ V_ℓ]`. -/
def amW (prof : S → S → ℝ) (δ : ℝ) (α : S → S → ℝ) (V : S → ℝ) (k : S) : ℝ :=
  ∑ ℓ, α k ℓ * (prof k ℓ + δ * V ℓ)

theorem amW_rel (prof : S → S → ℝ) (δ : ℝ) (α : S → S → ℝ) (V : S → ℝ) (h k : S) :
    prof k h + δ * amW prof δ α V k = amReward prof δ α h k + δ ^ 2 * ∑ ℓ, α k ℓ * V ℓ := by
  have e : amW prof δ α V k = ∑ ℓ, α k ℓ * prof k ℓ + δ * ∑ ℓ, α k ℓ * V ℓ := by
    simp only [amW, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun ℓ _ => by ring
  rw [e, amReward]; ring

/-- **The system (6.17)** (Tirole, p. 266), with `∑_k α_hk = 1` (the definition of `α`, p. 266;
the display prints `≥ 1`, see `eq_6_17_printed_counterexample`). -/
def IsEq617 (prof : S → S → ℝ) (δ : ℝ) (V W : S → ℝ) (α : S → S → ℝ) : Prop :=
  (∀ h, V h = ∑ k, α h k * (prof k h + δ * W k)) ∧
  (∀ k, W k = ∑ ℓ, α k ℓ * (prof k ℓ + δ * V ℓ)) ∧
  (∀ h k, (V h - prof k h - δ * W k) * α h k = 0) ∧
  (∀ h k, prof k h + δ * W k ≤ V h) ∧ (∀ h, ∑ k, α h k = 1) ∧ ∀ h k, 0 ≤ α h k

/-- The `V` of a solution of (6.17) is the value function of the Markov chain `α` and `W` is the
rival's value `amW` (Tirole, p. 266: "the first two equations simply use the definitions"). -/
theorem eq_6_17_value {prof : S → S → ℝ} {δ : ℝ} {V W : S → ℝ} {α : S → S → ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hs : IsEq617 prof δ V W α) :
    (∀ h, amValue prof δ α α h = V h) ∧ ∀ k, W k = amW prof δ α V k := by
  obtain ⟨h1, h2, -, -, h5, h6⟩ := hs
  have hα : IsAmReaction α := fun h => ⟨h6 h, h5 h⟩
  have hW : ∀ k, W k = amW prof δ α V k := h2
  refine ⟨fun h => am_value_eq_of_fixed hα hα hδ0 hδ1 (fun h => ?_) h, hW⟩
  rw [h1 h]
  exact Finset.sum_congr rfl fun k _ => by rw [hW k, amW_rel]

/-- In (6.17) the complementary-slackness condition follows from the others. -/
theorem isEq617_of {prof : S → S → ℝ} {δ : ℝ} {V W : S → ℝ} {α : S → S → ℝ}
    (h1 : ∀ h, V h = ∑ k, α h k * (prof k h + δ * W k))
    (h2 : ∀ k, W k = ∑ ℓ, α k ℓ * (prof k ℓ + δ * V ℓ))
    (h4 : ∀ h k, prof k h + δ * W k ≤ V h) (h5 : ∀ h, ∑ k, α h k = 1)
    (h6 : ∀ h k, 0 ≤ α h k) : IsEq617 prof δ V W α := by
  refine ⟨h1, h2, fun h k => ?_, h4, h5, h6⟩
  have hz : ∑ k, α h k * (V h - (prof k h + δ * W k)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h5 h, one_mul]
    rw [← h1 h, sub_self]
  have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    mul_nonneg (h6 h k) (sub_nonneg.2 (h4 h k))).1 hz k (Finset.mem_univ k)
  linarith

/-- **Claim** (Tirole, §6.7.2.2, pp. 265-266): `(R, R)` is a symmetric Markov perfect
equilibrium (against all behaviour-strategy deviations) iff `(V, W, α)` solves (6.17)
(`IsEq617`, with `∑_k α_hk = 1`). -/
theorem claim_6_7_i {prof : S → S → ℝ} {δ : ℝ} {α : S → S → ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsAmMPE prof prof δ α α ↔ ∃ V W, IsEq617 prof δ V W α := by
  constructor
  · rintro ⟨hα, -, hb, -⟩
    have hc := (claim_6_7_h hα hα hδ0 hδ1).1 hb
    set V := amValue prof δ α α
    have h4 : ∀ h k, prof k h + δ * amW prof δ α V k ≤ V h := fun h k => by
      rw [amW_rel]; exact hc h k
    have h1 : ∀ h, V h = ∑ k, α h k * (prof k h + δ * amW prof δ α V k) := fun h =>
      (am_bellman hα hα hδ0 hδ1 h).trans (Finset.sum_congr rfl fun k _ => by rw [amW_rel])
    refine ⟨V, amW prof δ α V, h1, fun _ => rfl, fun h k => ?_, h4, fun h => (hα h).2,
      fun h k => (hα h).1 k⟩
    have hz : ∑ k, α h k * (V h - (prof k h + δ * amW prof δ α V k)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hα h).2, one_mul]
      rw [← h1 h, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg ((hα h).1 k) (sub_nonneg.2 (h4 h k))).1 hz k (Finset.mem_univ k)
    linarith
  · rintro ⟨V, W, hs⟩
    obtain ⟨hv, hw⟩ := eq_6_17_value hδ0 hδ1 hs
    obtain ⟨-, -, -, h4, h5, h6⟩ := hs
    have hα : IsAmReaction α := fun h => ⟨h6 h, h5 h⟩
    refine ⟨hα, hα, (claim_6_7_h hα hα hδ0 hδ1).2 fun h k => ?_, ?_⟩
    · have e : ∀ ℓ, amValue prof δ α α ℓ = V ℓ := hv
      simp only [e]
      rw [← amW_rel, ← hw k]; exact h4 h k
    · have e : ∀ ℓ, amValue prof δ α α ℓ = V ℓ := hv
      refine (claim_6_7_h hα hα hδ0 hδ1).2 fun h k => ?_
      simp only [e]
      rw [← amW_rel, ← hw k]; exact h4 h k

/-- (6.17) as printed, with `∑_k α_hk ≥ 1` in place of `= 1`, does not characterise reaction
functions: with one price and zero profits, `V = W = 0` and `α = 2` solve the printed system,
but `α` is not a probability distribution. -/
theorem eq_6_17_printed_counterexample :
    let α : Unit → Unit → ℝ := fun _ _ => 2
    let V : Unit → ℝ := fun _ => 0
    (∀ h, V h = ∑ k, α h k * ((fun _ _ => (0 : ℝ)) k h + (1 / 2) * V k)) ∧
    (∀ h k, (V h - 0 - (1 / 2) * V k) * α h k = 0) ∧
    (∀ h k, (0 : ℝ) + (1 / 2) * V k ≤ V h) ∧ (∀ h, 1 ≤ ∑ k, α h k) ∧ (∀ h k, 0 ≤ α h k) ∧
    ¬ IsAmReaction α := by
  intro α V
  refine ⟨fun _ => by simp [α, V], fun _ _ => by simp [V], fun _ _ => by simp [V],
    fun _ => by simp [α], fun _ _ => by simp [α], fun h => ?_⟩
  have := (h ()).2
  simp [α] at this

/-! ### The kinked-demand-curve example (§6.4.1, Table 6.1) -/

/-- The price grid `p_h = h/6`, `h = 0, …, 6` (Tirole, p. 254). -/
noncomputable def kdPrice (h : Fin 7) : ℝ := ((h : ℕ) : ℝ) / 6

/-- Firm profit `Π(p_k, p_h)` with `D(p) = 1 − p`, `c = 0` and perfect substitutes: MWG's
Bertrand duopoly profit (`bertrandProfit`), demand split equally at equal prices. -/
noncomputable def kdProfit (k h : Fin 7) : ℝ :=
  bertrandProfit (fun p => 1 - p) 0 ![kdPrice k, kdPrice h] 0

/-- `36 Π(p_k, p_h)`: `k(6 − k)` if `k < h`, half of it if `k = h`, `0` if `k > h`. -/
noncomputable def kd36 (k h : Fin 7) : ℝ :=
  if k < h then ((k : ℕ) : ℝ) * (6 - ((k : ℕ) : ℝ))
  else if k = h then ((k : ℕ) : ℝ) * (6 - ((k : ℕ) : ℝ)) / 2 else 0

theorem kd_profit_36 (k h : Fin 7) : 36 * kdProfit k h = kd36 k h := by
  unfold kdProfit bertrandProfit
  rw [bertrandSales_duopoly]
  fin_cases k <;> fin_cases h <;> norm_num [kdPrice, kd36]

theorem kdProfit_eq : kdProfit = fun k h => (1 / 36) * kd36 k h := by
  funext k h; rw [← kd_profit_36]; ring

/-- **Table 6.1, right-hand column** (Tirole, p. 255): the industry profit `36Π(p_h) = h(6 − h)`
when the lowest price is `p_h` (`0, 5, 8, 9, 8, 5, 0` for `h = 0, …, 6`), equal to the sum of the
two firms' profits when both charge `p_h`; `p_0 = 0` is the competitive price and `p_3 = 1/2` the
monopoly price (`36Π(p_h) ≤ 36Π(p_3) = 9`). -/
theorem table_6_1 :
    (∀ h : Fin 7, 36 * (kdPrice h * (1 - kdPrice h)) = ((h : ℕ) : ℝ) * (6 - ((h : ℕ) : ℝ))) ∧
    (∀ h : Fin 7, 36 * (kdProfit h h + kdProfit h h) = 36 * (kdPrice h * (1 - kdPrice h))) ∧
    (fun h : Fin 7 => 36 * (kdPrice h * (1 - kdPrice h))) = ![0, 5, 8, 9, 8, 5, 0] ∧
    kdPrice 0 = 0 ∧ kdPrice 3 = 1 / 2 ∧
    ∀ h : Fin 7, kdPrice h * (1 - kdPrice h) ≤ kdPrice 3 * (1 - kdPrice 3) := by
  refine ⟨fun h => by simp only [kdPrice]; ring, fun h => ?_, ?_, by simp [kdPrice], ?_, ?_⟩
  · rw [mul_add, kd_profit_36]; fin_cases h <;> norm_num [kd36, kdPrice]
  · funext h; fin_cases h <;> norm_num [kdPrice]
  · norm_num [kdPrice]
  · intro h; fin_cases h <;> norm_num [kdPrice]

/-- **Table 6.1** (Tirole, p. 255): the symmetric reaction function `R(p₆) = R(p₅) = R(p₄) =
R(p₃) = R(p₀) = p₃`, `R(p₂) = p₁`, and `R(p₁) = p₃` with probability `a`, `p₁` with
probability `1 − a`. -/
def kdReaction (a : ℝ) : Fin 7 → Fin 7 → ℝ := fun h k =>
  if h = 1 then (if k = 3 then a else if k = 1 then 1 - a else 0)
  else if h = 2 then (if k = 1 then 1 else 0) else if k = 3 then 1 else 0

theorem kdReaction_reaction {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IsAmReaction (kdReaction a) := by
  intro h
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases h <;> fin_cases k <;> simp [kdReaction] <;> linarith
  · fin_cases h <;> simp [kdReaction, Fin.sum_univ_succ]

/-- `4.5/(1 − δ)` (×36): the value at the focal price. -/
noncomputable def kdA (δ : ℝ) : ℝ := 9 / 2 / (1 - δ)

/-- The probability `α = (4δ + 9δ² − 5)/(5δ + 9δ²)` of relenting at `p₁` (Answer 6.10, p. 274). -/
noncomputable def kdAlpha (δ : ℝ) : ℝ := (4 * δ + 9 * δ ^ 2 - 5) / (5 * δ + 9 * δ ^ 2)

/-- `W₁` of Answer 6.10 (p. 274). -/
noncomputable def kdW1 (δ : ℝ) : ℝ :=
  kdAlpha δ * (5 + δ * kdA δ) + (1 - kdAlpha δ) * (5 / 2 + δ ^ 2 * kdA δ)

/-- The valuations `V_h` (×36) of Answer 6.10 (p. 274), indexed `h = 0, …, 6`. -/
noncomputable def kdV (δ : ℝ) : Fin 7 → ℝ :=
  ![δ * kdA δ, δ * kdA δ, 5 + δ * kdW1 δ, kdA δ, 9 + δ * kdA δ, 9 + δ * kdA δ, 9 + δ * kdA δ]

/-- The valuations `W_k` (×36) of Answer 6.10 (p. 274), with `W₂ = δ²4.5/(1 − δ)`. -/
noncomputable def kdWv (δ : ℝ) : Fin 7 → ℝ :=
  ![δ * kdA δ, kdW1 δ, δ ^ 2 * kdA δ, kdA δ, δ * kdA δ, δ * kdA δ, δ * kdA δ]

theorem kdA_rel {δ : ℝ} (hδ1 : δ < 1) : kdA δ = 9 / 2 + δ * kdA δ := by
  unfold kdA; have : (1 - δ) ≠ 0 := by linarith
  field_simp; ring

theorem kdW1_rel {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : δ * kdW1 δ = δ * kdA δ - 5 / 2 := by
  unfold kdW1 kdAlpha kdA
  have h1 : (1 - δ) ≠ 0 := by linarith
  have h2 : (5 * δ + 9 * δ ^ 2) ≠ 0 := by positivity
  field_simp; ring

theorem kdAlpha_mem {δ : ℝ} (hδ : 5 / 9 ≤ δ) : 0 ≤ kdAlpha δ ∧ kdAlpha δ ≤ 1 := by
  unfold kdAlpha
  have h2 : 0 < 5 * δ + 9 * δ ^ 2 := by positivity
  constructor
  · apply div_nonneg _ h2.le; nlinarith
  · rw [div_le_one h2]; linarith

theorem kd_key {δ : ℝ} (hδ : 5 / 9 ≤ δ) (hδ1 : δ < 1) : 8 + δ ^ 3 * kdA δ < kdA δ := by
  have hA := kdA_rel hδ1
  have h1 : 0 < 1 - δ := by linarith
  have e : kdA δ - δ ^ 3 * kdA δ = 9 / 2 * (1 + δ + δ ^ 2) := by
    unfold kdA; field_simp; ring
  nlinarith

/-- The Table 6.1 strategies with `α = α(δ)` and the valuations of Answer 6.10 solve (6.17)
for every `δ ∈ [5/9, 1)` (profits ×36). -/
theorem kd_eq617 {δ : ℝ} (hδ : 5 / 9 ≤ δ) (hδ1 : δ < 1) :
    IsEq617 kd36 δ (kdV δ) (kdWv δ) (kdReaction (kdAlpha δ)) := by
  have hδ0 : 0 < δ := by linarith
  have hA := kdA_rel hδ1
  have hW := kdW1_rel hδ0 hδ1
  have hk := kd_key hδ hδ1
  have hApos : 0 < kdA δ := by unfold kdA; apply div_pos <;> linarith
  have hm1 : δ * kdA δ ≤ kdA δ := by nlinarith
  have hm2 : δ ^ 2 * kdA δ ≤ δ * kdA δ := by nlinarith
  have hm3 : δ ^ 3 * kdA δ ≤ δ ^ 2 * kdA δ := by nlinarith
  have hp3 : 0 ≤ δ ^ 3 * kdA δ := by positivity
  have hαW : kdAlpha δ * (δ * kdW1 δ) = kdAlpha δ * (δ * kdA δ - 5 / 2) := by rw [hW]
  obtain ⟨ha0, ha1⟩ := kdAlpha_mem hδ
  refine isEq617_of (fun h => ?_) (fun k => ?_) (fun h k => ?_) (fun h => ?_) (fun h k => ?_)
  · fin_cases h <;> simp [kdReaction, kd36, kdV, kdWv, Fin.sum_univ_succ] <;> linarith
  · fin_cases k <;> simp [kdReaction, kd36, kdV, kdWv, Fin.sum_univ_succ, kdW1] <;> linarith
  · fin_cases h <;> fin_cases k <;> norm_num [kdReaction, kd36, kdV, kdWv] <;> linarith
  · exact ((kdReaction_reaction ha0 ha1) h).2
  · exact ((kdReaction_reaction ha0 ha1) h).1 k

theorem kd_mpe36 {δ : ℝ} (hδ : 5 / 9 ≤ δ) (hδ1 : δ < 1) :
    IsAmMPE kd36 kd36 δ (kdReaction (kdAlpha δ)) (kdReaction (kdAlpha δ)) :=
  (claim_6_7_i (by linarith) hδ1).2 ⟨_, _, kd_eq617 hδ hδ1⟩

/-- **Exercise 6.10**, equilibrium (Tirole, pp. 266, 274) and **Claim** (§6.4.1, p. 254): for
every `δ ∈ [5/9, 1)` the Table 6.1 strategies with `α = (4δ + 9δ² − 5)/(5δ + 9δ²)` form a
symmetric Markov perfect equilibrium of the alternating-move game with `D(p) = 1 − p`, `c = 0`
(no profitable deviation to any behaviour strategy). -/
theorem exercise_6_10 {δ : ℝ} (hδ : 5 / 9 ≤ δ) (hδ1 : δ < 1) :
    IsAmMPE kdProfit kdProfit δ (kdReaction (kdAlpha δ)) (kdReaction (kdAlpha δ)) := by
  obtain ⟨h1, h2, h3, -⟩ := kd_mpe36 hδ hδ1
  have hδ0 : (0 : ℝ) ≤ δ := by linarith
  have hb := (amBestReply_mul_iff (prof := kd36) (c := 1 / 36) (by norm_num) h1 h2 hδ0 hδ1).2 h3
  rw [kdProfit_eq]
  exact ⟨h1, h2, hb, hb⟩

/-- **Claim** (Tirole, §6.4.1, p. 254): the Table 6.1 strategies form an equilibrium for any
discount factor sufficiently close to 1 (with `α` depending on `δ`); here `δ̄ = 5/9`. -/
theorem claim_6_4_c : ∃ δbar < 1, ∀ δ, δbar ≤ δ → δ < 1 → ∃ a, 0 ≤ a ∧ a ≤ 1 ∧
    IsAmMPE kdProfit kdProfit δ (kdReaction a) (kdReaction a) :=
  ⟨5 / 9, by norm_num, fun _ hδ hδ1 =>
    ⟨_, (kdAlpha_mem hδ).1, (kdAlpha_mem hδ).2, exercise_6_10 hδ hδ1⟩⟩

/-- **Exercise 6.10**, valuations (Answer, p. 274; ×36): the value functions of the Table 6.1
strategies are `V₆ = V₅ = V₄ = 9 + δ·4.5/(1 − δ) = 4.5(2 − δ)/(1 − δ)`, `V₃ = 4.5/(1 − δ) = W₃`,
`V₂ = 5 + δW₁`, `V₁ = V₀ = δ·4.5/(1 − δ) = W₆ = W₅ = W₄ = W₀`, `W₂ = δ²·4.5/(1 − δ)` and
`W₁ = α(5 + δ·4.5/(1 − δ)) + (1 − α)(2.5 + δ²·4.5/(1 − δ))`. -/
theorem exercise_6_10_values {δ : ℝ} (hδ : 5 / 9 ≤ δ) (hδ1 : δ < 1) :
    let R := kdReaction (kdAlpha δ)
    let V := amValue kd36 δ R R
    let W := amW kd36 δ R V
    (V 6 = V 5 ∧ V 5 = V 4 ∧ V 4 = 9 + δ * (9 / 2 / (1 - δ)) ∧
      9 + δ * (9 / 2 / (1 - δ)) = 9 / 2 * ((2 - δ) / (1 - δ))) ∧
    (V 3 = 9 / 2 / (1 - δ) ∧ W 3 = V 3) ∧ V 2 = 5 + δ * W 1 ∧
    (V 1 = V 0 ∧ V 0 = δ / (1 - δ) * (9 / 2) ∧ W 6 = V 0 ∧ W 5 = V 0 ∧ W 4 = V 0 ∧ W 0 = V 0) ∧
    W 2 = δ ^ 2 / (1 - δ) * (9 / 2) ∧
    W 1 = kdAlpha δ * (5 + δ / (1 - δ) * (9 / 2)) +
      (1 - kdAlpha δ) * (5 / 2 + δ ^ 2 / (1 - δ) * (9 / 2)) := by
  intro R V W
  have hs := kd_eq617 hδ hδ1
  obtain ⟨hv, hw⟩ := eq_6_17_value (by linarith) hδ1 hs
  have hV : V = kdV δ := funext hv
  have hW : W = kdWv δ := by
    funext k; rw [hs.2.1 k]; change amW kd36 δ R V k = _; rw [hV]; rfl
  have h1 : (1 - δ) ≠ 0 := by linarith
  have eV : ∀ h, V h = kdV δ h := fun h => by rw [hV]
  have eW : ∀ k, W k = kdWv δ k := fun k => by rw [hW]
  simp only [eV, eW]
  refine ⟨⟨rfl, rfl, rfl, by field_simp; ring⟩, ⟨rfl, rfl⟩, rfl,
    ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · change δ * kdA δ = _; unfold kdA; ring
  · change δ ^ 2 * kdA δ = _; unfold kdA; ring
  · change kdW1 δ = _; unfold kdW1 kdA; ring

/-- **Exercise 6.10**, the probability `α` (Answer, p. 274): `α` is pinned down by the
indifference of a firm at `p₁` between staying at `p₁` and relenting to the monopoly price
(`V₁ = 2.5 + δW₁ = δW₃`): if the Table 6.1 strategies with any `a ∈ (0, 1)` form a symmetric
Markov perfect equilibrium, then `a = (4δ + 9δ² − 5)/(5δ + 9δ²)`. -/
theorem exercise_6_10_alpha_unique {δ a : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (heq : IsAmMPE kd36 kd36 δ (kdReaction a) (kdReaction a)) :
    a = kdAlpha δ := by
  obtain ⟨V, W, h1, h2, h3, -, -, -⟩ := (claim_6_7_i hδ0.le hδ1).1 heq
  have s13 : (V 1 - kd36 3 1 - δ * W 3) * kdReaction a 1 3 = 0 := h3 1 3
  have s11 : (V 1 - kd36 1 1 - δ * W 1) * kdReaction a 1 1 = 0 := h3 1 1
  rw [show kdReaction a 1 3 = a by simp [kdReaction], show kd36 3 1 = 0 by norm_num [kd36]] at s13
  rw [show kdReaction a 1 1 = 1 - a by simp [kdReaction],
    show kd36 1 1 = 5 / 2 by norm_num [kd36]] at s11
  have s13' := (mul_eq_zero.1 s13).resolve_right ha0.ne'
  have s11' := (mul_eq_zero.1 s11).resolve_right (by linarith)
  have v3 := h1 3
  have w3 := h2 3
  have w1 := h2 1
  norm_num [kdReaction, kd36, Fin.sum_univ_succ] at v3 w3 w1
  have hX3 : W 3 = V 3 := by
    have : (1 + δ) * (V 3 - W 3) = 0 := by linear_combination v3 - w3
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have E3 : V 3 * (1 - δ) = 9 / 2 := by linear_combination v3 + δ * hX3
  have h5 : 0 < 5 * δ + 9 * δ ^ 2 := by positivity
  rw [kdAlpha, eq_div_iff h5.ne']
  have eV1 : V 1 = δ * V 3 := by linear_combination s13' + δ * hX3
  have E := s11'
  rw [w1, eV1] at E
  linear_combination (-2) * E + (2 * δ * (1 + δ) - 2 * a * δ ^ 2) * E3

/-- **Exercise 6.10**, `α` (Answer, p. 274): `α(δ) → 4/7` as `δ → 1`, and `α(δ) < 0` for
`0 < δ < 5/9` (so the Table 6.1 strategies need `δ ≥ 5/9`); the Answer's check that at `p₂`
undercutting to `p₁` (`5 + δW₁ = 2.5 + V₁`) beats relenting (`V₁`). -/
theorem exercise_6_10_alpha :
    Tendsto kdAlpha (𝓝 1) (𝓝 (4 / 7)) ∧ (∀ δ, 0 < δ → δ < 5 / 9 → kdAlpha δ < 0) ∧
    ∀ δ, 5 / 9 ≤ δ → δ < 1 →
      5 + δ * kdW1 δ = 5 / 2 + kdV δ 1 ∧ kdV δ 1 < 5 / 2 + kdV δ 1 := by
  refine ⟨?_, fun δ h0 h1 => ?_, fun δ hδ hδ1 => ⟨?_, by linarith⟩⟩
  · have hc : ContinuousAt kdAlpha 1 := by
      unfold kdAlpha
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have := hc.tendsto
    norm_num [kdAlpha] at this ⊢
    exact this
  · unfold kdAlpha
    apply div_neg_of_neg_of_pos _ (by positivity)
    nlinarith
  · simp only [kdV]
    have := kdW1_rel (by linarith) hδ1
    norm_num; linarith

/-- **Claim** (Tirole, §6.4.1, p. 255; ×36): at the focal price `V(p₃) = (1 + δ + δ² + ⋯)4.5 =
4.5/(1 − δ)`; undercutting to `p₂` (then conforming) yields `8 + δ·0 + δ²·0 + (δ³ + δ⁴ + ⋯)4.5`,
which is `< V(p₃)` for every `δ ∈ [5/9, 1)`: a gain of `8 − 4.5 = 3.5` today against a loss
of `4.5` in each of the following two periods. -/
theorem claim_6_4_d {δ : ℝ} (hδ : 5 / 9 ≤ δ) (hδ1 : δ < 1) :
    let R := kdReaction (kdAlpha δ)
    amValue kd36 δ R R 3 = ∑' t : ℕ, δ ^ t * (9 / 2) ∧
    ∑' t : ℕ, δ ^ t * (9 / 2) = 9 / 2 / (1 - δ) ∧
    amPayoff kd36 δ R (amOneDev R 2) [] 3 =
      8 + δ * 0 + δ ^ 2 * 0 + ∑' t : ℕ, δ ^ (t + 3) * (9 / 2) ∧
    8 + δ * 0 + δ ^ 2 * 0 + ∑' t : ℕ, δ ^ (t + 3) * (9 / 2) < amValue kd36 δ R R 3 ∧
    (8 : ℝ) - 9 / 2 = 7 / 2 := by
  intro R
  have hδ0 : 0 ≤ δ := by linarith
  have hs := kd_eq617 hδ hδ1
  obtain ⟨hv0, -⟩ := eq_6_17_value hδ0 hδ1 hs
  have hv : ∀ h, amValue kd36 δ R R h = kdV δ h := hv0
  have hg : ∑' t : ℕ, δ ^ t * (9 / 2) = 9 / 2 / (1 - δ) := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hδ0 hδ1]; ring
  have hg3 : ∑' t : ℕ, δ ^ (t + 3) * (9 / 2) = δ ^ 3 * kdA δ := by
    simp only [pow_add]
    rw [tsum_mul_right, tsum_mul_right, tsum_geometric_of_lt_one hδ0 hδ1, kdA]
    field_simp
  have hR : IsAmReaction R := kdReaction_reaction (kdAlpha_mem hδ).1 (kdAlpha_mem hδ).2
  have hd : amPayoff kd36 δ R (amOneDev R 2) [] 3 = 8 + δ ^ 3 * kdA δ := by
    rw [amPayoff_oneDev hR hR hδ0 hδ1]
    simp only [hv]
    simp [amReward, R, kdReaction, kd36, kdV, Fin.sum_univ_succ]
    ring
  have h3 : amValue kd36 δ R R 3 = kdA δ := by rw [hv]; rfl
  refine ⟨by rw [h3, hg]; rfl, hg, by rw [hd, hg3]; ring, ?_, by norm_num⟩
  rw [hg3, h3]; have := kd_key hδ hδ1; linarith

/-- **Remark 1** (Tirole, §6.4.1, p. 255): in the stationary state at `p₃` each firm needs
capacity `D(p₃)/2 = 1/4`, while demand at `p₁` is `D(p₁) = 5/6 > 1/4`, so with capacity `1/4`
a firm cannot serve the demand its price-war threat at `p₁` would attract. -/
theorem remark_6_4_1 :
    (1 - kdPrice 3) / 2 = 1 / 4 ∧ 1 - kdPrice 1 = 5 / 6 ∧ (1 : ℝ) / 4 < 5 / 6 := by
  norm_num [kdPrice]

/-! ### Remark 2: an Edgeworth-cycle equilibrium -/

/-- **Remark 2** (Tirole, p. 255): the symmetric strategies `R(p₆) = R(p₅) = p₄`, `R(p₄) = p₃`,
`R(p₃) = p₂`, `R(p₂) = p₁`, `R(p₁) = p₀`, and `R(p₀) = p₀` with probability `b`, `p₅` with
probability `1 − b`. -/
def ecReaction (b : ℝ) : Fin 7 → Fin 7 → ℝ := fun h k =>
  if h = 0 then (if k = 0 then b else if k = 5 then 1 - b else 0)
  else if k = (![0, 0, 1, 2, 3, 4, 4] : Fin 7 → Fin 7) h then 1 else 0

/-- `V(p₀) = V(p₁) = (9δ² + 5δ⁴)/(1 − δ⁶)` (×36) in the Edgeworth cycle. -/
noncomputable def ecX (δ : ℝ) : ℝ := (9 * δ ^ 2 + 5 * δ ^ 4) / (1 - δ ^ 6)

/-- The valuations `V_h` (×36) of the Edgeworth-cycle strategies. -/
noncomputable def ecV (δ : ℝ) : Fin 7 → ℝ :=
  ![ecX δ, ecX δ, 5 + δ ^ 2 * ecX δ, 8 + δ ^ 2 * ecX δ, 9 + 5 * δ ^ 2 + δ ^ 4 * ecX δ,
    8 + 8 * δ ^ 2 + δ ^ 4 * ecX δ, 8 + 8 * δ ^ 2 + δ ^ 4 * ecX δ]

/-- The probability `β` of staying at `p₀` (indifference between `p₀` and `p₅`). -/
noncomputable def ecBeta (δ : ℝ) : ℝ :=
  (3 * δ ^ 2 - 1) / (8 + 8 * δ ^ 2 + δ ^ 4 * ecX δ - ecX δ)

/-- `W₀` of the Edgeworth cycle. -/
noncomputable def ecW0 (δ : ℝ) : ℝ :=
  δ * (ecBeta δ * ecX δ + (1 - ecBeta δ) * (8 + 8 * δ ^ 2 + δ ^ 4 * ecX δ))

/-- The valuations `W_k` (×36) of the Edgeworth-cycle strategies. -/
noncomputable def ecWv (δ : ℝ) : Fin 7 → ℝ :=
  ![ecW0 δ, δ * ecX δ, δ * ecX δ, δ * (5 + δ ^ 2 * ecX δ), δ * (8 + δ ^ 2 * ecX δ),
    δ * (9 + 5 * δ ^ 2 + δ ^ 4 * ecX δ), δ * (9 + 5 * δ ^ 2 + δ ^ 4 * ecX δ)]

theorem ec_facts {δ : ℝ} (hδ : 3 / 5 ≤ δ) (hδ1 : δ < 1) :
    let x := ecX δ
    let b := ecBeta δ
    (0 < δ ∧ 9 / 25 ≤ δ ^ 2 ∧ δ ^ 2 < 1 ∧ δ ^ 4 ≤ δ ^ 2 ∧ 0 ≤ δ ^ 4) ∧
    (x = 9 * δ ^ 2 + 5 * δ ^ 4 + δ ^ 6 * x ∧ 0 ≤ x ∧ δ ^ 2 * x ≤ x ∧ δ ^ 4 * x ≤ δ ^ 2 * x ∧
      δ ^ 6 * x ≤ δ ^ 4 * x) ∧
    (5 / 2 ≤ x - δ ^ 2 * x ∧ x - δ ^ 2 * x ≤ 5 ∧ δ ^ 2 * (x - δ ^ 2 * x) ≤ δ ^ 2 * 5 ∧
      δ ^ 2 * (5 / 2) ≤ δ ^ 2 * (x - δ ^ 2 * x)) ∧
    (8 * δ ^ 2 ≤ x - δ ^ 4 * x ∧ 8 * δ ^ 2 ≤ 5 + δ ^ 2 * (x - δ ^ 2 * x) ∧
      x - δ ^ 4 * x ≤ 3 + 8 * δ ^ 2 ∧ 3 + 3 * δ ^ 2 ≤ 8 + 8 * δ ^ 2 + δ ^ 4 * x - x) ∧
    (0 ≤ b ∧ b ≤ 1 ∧ δ * ecW0 δ = x ∧ b * (δ * ecW0 δ) = b * x ∧
      b * x = b * (9 * δ ^ 2 + 5 * δ ^ 4 + δ ^ 6 * x) ∧
      ecW0 δ = δ * (b * x + (1 - b) * (8 + 8 * δ ^ 2 + δ ^ 4 * x))) := by
  intro x' b'
  have hδ0 : 0 < δ := by linarith
  have hd2 : 9 / 25 ≤ δ ^ 2 := by nlinarith
  have hd21 : δ ^ 2 < 1 := by nlinarith
  have hd4 : δ ^ 4 ≤ δ ^ 2 := by nlinarith
  have hd40 : 0 ≤ δ ^ 4 := by positivity
  have h6 : 0 < 1 - δ ^ 6 := by
    have : δ ^ 6 < 1 := pow_lt_one₀ hδ0.le hδ1 (by norm_num)
    linarith
  set x := ecX δ with hxdef
  have hxx : x' = x := rfl
  have hx : x = 9 * δ ^ 2 + 5 * δ ^ 4 + δ ^ 6 * x := by
    rw [hxdef, ecX]; field_simp; ring
  have hx0 : 0 ≤ x := by rw [hxdef, ecX]; positivity
  have hm1 : δ ^ 2 * x ≤ x := by nlinarith
  have hm2 : δ ^ 4 * x ≤ δ ^ 2 * x := by nlinarith
  have hm3 : δ ^ 6 * x ≤ δ ^ 4 * x := by nlinarith
  have hy : (x - δ ^ 2 * x) * (1 + δ ^ 2 + δ ^ 4) = 9 * δ ^ 2 + 5 * δ ^ 4 := by
    linear_combination hx
  have hy1 : 5 / 2 ≤ x - δ ^ 2 * x := by nlinarith
  have hy2 : x - δ ^ 2 * x ≤ 5 := by nlinarith
  have hy3 : δ ^ 2 * (x - δ ^ 2 * x) ≤ δ ^ 2 * 5 :=
    mul_le_mul_of_nonneg_left hy2 (by positivity)
  have hden : 3 + 3 * δ ^ 2 ≤ 8 + 8 * δ ^ 2 + δ ^ 4 * x - x := by nlinarith
  set b := ecBeta δ with hbdef
  have hbb : b' = b := rfl
  have hP : 0 < 1 + δ ^ 2 + δ ^ 4 := by positivity
  have hY : (x - δ ^ 4 * x) * (1 + δ ^ 2 + δ ^ 4) = (9 * δ ^ 2 + 5 * δ ^ 4) * (1 + δ ^ 2) := by
    linear_combination (1 + δ ^ 2) * hy
  have hq0 : 0 ≤ δ ^ 2 := by positivity
  have Fa : 8 * δ ^ 2 ≤ x - δ ^ 4 * x := by
    refine le_of_mul_le_mul_right ?_ hP
    rw [hY]
    nlinarith [mul_nonneg hq0 (show 0 ≤ 1 + 6 * δ ^ 2 - 3 * δ ^ 4 by nlinarith)]
  have Fb : 8 * δ ^ 2 ≤ 5 + δ ^ 2 * (x - δ ^ 2 * x) := by
    refine le_of_mul_le_mul_right ?_ hP
    have e : (5 + δ ^ 2 * (x - δ ^ 2 * x)) * (1 + δ ^ 2 + δ ^ 4) =
        5 * (1 + δ ^ 2 + δ ^ 4) + δ ^ 2 * (9 * δ ^ 2 + 5 * δ ^ 4) := by
      linear_combination δ ^ 2 * hy
    rw [e]
    nlinarith [mul_nonneg hq0 (show 0 ≤ 1 - δ ^ 2 by linarith), mul_nonneg hq0 hq0]
  have Fc : x - δ ^ 4 * x ≤ 3 + 8 * δ ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hP
    rw [hY]
    nlinarith [mul_nonneg (mul_nonneg hq0 hq0) hq0]
  have hne : 8 + 8 * δ ^ 2 + δ ^ 4 * x - x ≠ 0 := by linarith
  have hb : b * (8 + 8 * δ ^ 2 + δ ^ 4 * x - x) = 3 * δ ^ 2 - 1 := by
    rw [hbdef, ecBeta, ← hxdef]; exact div_mul_cancel₀ _ hne
  have hy4 : δ ^ 2 * (5 / 2) ≤ δ ^ 2 * (x - δ ^ 2 * x) :=
    mul_le_mul_of_nonneg_left hy1 (by positivity)
  have hb0 : 0 ≤ b := by
    rw [hbdef, ecBeta, ← hxdef]; apply div_nonneg <;> nlinarith
  have hb1 : b ≤ 1 := by
    rw [hbdef, ecBeta, ← hxdef, div_le_one (by linarith)]; linarith
  have hW0 : δ * ecW0 δ = x := by
    rw [ecW0, ← hbdef, ← hxdef]; linear_combination (-δ ^ 2) * hb - hx
  have hbW0 : b * (δ * ecW0 δ) = b * x := by rw [hW0]
  have hbx : b * x = b * (9 * δ ^ 2 + 5 * δ ^ 4 + δ ^ 6 * x) := by rw [← hx]
  have hW0d : ecW0 δ = δ * (b * x + (1 - b) * (8 + 8 * δ ^ 2 + δ ^ 4 * x)) := by
    rw [ecW0, ← hbdef, ← hxdef]
  rw [hxx, hbb]
  exact ⟨⟨hδ0, hd2, hd21, hd4, hd40⟩, ⟨hx, hx0, hm1, hm2, hm3⟩, ⟨hy1, hy2, hy3, hy4⟩,
    ⟨Fa, Fb, Fc, hden⟩, ⟨hb0, hb1, hW0, hbW0, hbx, hW0d⟩⟩

theorem ec_eq617 {δ : ℝ} (hδ : 3 / 5 ≤ δ) (hδ1 : δ < 1) :
    IsEq617 kd36 δ (ecV δ) (ecWv δ) (ecReaction (ecBeta δ)) ∧
      0 ≤ ecBeta δ ∧ ecBeta δ ≤ 1 := by
  obtain ⟨⟨hδ0, hd2, hd21, hd4, hd40⟩, ⟨hx, hx0, hm1, hm2, hm3⟩, ⟨hy1, hy2, hy3, hy4⟩,
    ⟨Fa, Fb, Fc, hden⟩, ⟨hb0, hb1, hW0, hbW0, hbx, hW0d⟩⟩ := ec_facts hδ hδ1
  refine ⟨isEq617_of (fun h => ?_) (fun k => ?_) (fun h k => ?_) (fun h => ?_) (fun h k => ?_),
    hb0, hb1⟩
  · fin_cases h <;> simp [ecReaction, kd36, ecV, ecWv, Fin.sum_univ_succ] <;> linarith
  · fin_cases k <;> simp [ecReaction, kd36, ecV, ecWv, Fin.sum_univ_succ]
    linarith
  · fin_cases h <;> fin_cases k <;> norm_num [ecReaction, kd36, ecV, ecWv] <;> linarith
  · fin_cases h <;> simp [ecReaction, Fin.sum_univ_succ]
  · fin_cases h <;> fin_cases k <;> simp [ecReaction] <;> linarith

/-- **Remark 2** (Tirole, §6.4.1, pp. 255-256): the Edgeworth-cycle strategies, with `β`
depending on `δ`, form a symmetric Markov perfect equilibrium for every `δ ∈ [3/5, 1)` (Tirole
states it for `δ` close to 1 without proof). -/
theorem claim_6_4_e {δ : ℝ} (hδ : 3 / 5 ≤ δ) (hδ1 : δ < 1) :
    0 ≤ ecBeta δ ∧ ecBeta δ ≤ 1 ∧
    IsAmMPE kdProfit kdProfit δ (ecReaction (ecBeta δ)) (ecReaction (ecBeta δ)) := by
  obtain ⟨hs, hb0, hb1⟩ := ec_eq617 hδ hδ1
  have hδ0 : (0 : ℝ) ≤ δ := by linarith
  obtain ⟨h1, h2, h3, -⟩ := (claim_6_7_i hδ0 hδ1).2 ⟨_, _, hs⟩
  have hb := (amBestReply_mul_iff (prof := kd36) (c := 1 / 36) (by norm_num) h1 h2 hδ0 hδ1).2 h3
  rw [kdProfit_eq]
  exact ⟨hb0, hb1, h1, h2, hb, hb⟩

end TIO.DynamicPriceCompetition
