/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOShortRunPriceCompetition.CapacityExample
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The Stackelberg–Spence–Dixit model

Tirole, §8.2 introduction, §8.2.1 and §8.2.2.1, pp. 314–320, with the Answers to Exercises 8.3
and 8.4, pp. 353–354.

* `IsStackelbergSPE`: subgame perfection in the leader–follower game (follower's strategy a
  global best response to every `K₁`, leader's `K₁` a global optimum against it), with the bridge
  `isStackelbergSPE_iff_isTwoStageSPE` to Ch 5's `IsTwoStageSPE`; capital levels `SDCap`
  (`K ≥ 0`); the reduced form `sdProfit Kᵢ Kⱼ = Kᵢ(1 − Kᵢ − Kⱼ)` (`sd_model_properties`).
* §8.2.1 without entry cost: `claim_8_2_a` (+`_unique`): `R₂(K₁) = (1 − K₁)/2`, unique perfect
  equilibrium `(1/2, 1/4)`, profits `1/8`, `1/16`; `claim_8_2_b`, `footnote_8_26`: the Nash
  equilibria of the simultaneous game; `figure_8_3`; `claim_8_2_c`: firm 1 is off its reaction
  curve ex post and loses by being flexible; `claim_8_2_d`: no deterrence without a fixed cost.
* §8.2.1 with entry cost `f`: `sdEntrant`, `sdKb f = 1 − 2√f`, the reaction curve `sdR2`
  (`claim_8_2_e`, `claim_8_2_f`, `figure_8_5`), the deterrence profit `2√f(1 − 2√f)`
  (`claim_8_2_g`), the exact threshold `sdThr = (3 − 2√2)/32 ≈ 0.00536` (`sd_key`,
  `claim_8_2_g_threshold`, `footnote_8_27`); existence and uniqueness of the subgame-perfect
  equilibria in the accommodated, deterred and blockaded regimes (`sd_spe_*`, `claim_8_2_g_spe`,
  `claim_8_2_h`), including the forced tie-break at `K₁ᵇ`; `footnote_8_22` (local but not
  global optimum, non-concavity), `footnote_8_23`.
* §8.2.2.1, Dixit (1980): costs (`claim_8_2_i`, `figure_8_6`), long- and short-run reactions with
  the exact kinked short-run best response `dxSR` (`claim_8_2_j`), no idle capacity
  (`footnote_8_24`), equilibrium beyond the Nash capacity (`claim_8_2_k`, `claim_8_2_k_gain`,
  `figure_8_7`), the reduced form (`claim_8_2_l`).
* Remark 2: the welfare triangle (`sd_deadweight`), `claim_8_2_n`, `claim_8_2_o`.
* Exercise 8.3 (`exercise_8_3_i` to `_iii`, integer plants) and Exercise 8.4 (`exercise_8_4_i`,
  built on Ch 5's capacity game by rescaling; `exercise_8_4_ii`, `_multiplicity`, `_full`).

Departures (see the corrections file): `K₁ = 1` gives firm 1 zero, not negative, profit; the
"`f` close to `1/16`" threshold is pinned to `f* = (3 − 2√2)/32` (footnote 27's `f ≥ 0.0054` is
sufficient, not necessary, and its "capacity `2√f`" is the price; the capacity is `1 − 2√f`);
the short-run reaction curve has a vertical segment at `K₁`; reaction functions are truncated
at `0`; Exercise 8.4's limited protection raises welfare only at the Cournot equilibrium of the
simultaneous game (at `f = 1/16` there is a second equilibrium with welfare `1/8`).
-/

namespace TIO.EntryAccommodationExit

/-! ## The two-stage leader–follower game -/

/-- Nonnegative capital levels, the strategy set of each firm (Tirole, §8.2.1, p. 315). -/
abbrev SDCap : Type := {x : ℝ // 0 ≤ x}

/-- The reduced-form profit `Πⁱ(Kᵢ, Kⱼ) = Kᵢ(1 − Kᵢ − Kⱼ)` (Tirole, §8.2.1, p. 315). -/
def sdProfit (Ki Kj : ℝ) : ℝ := Ki * (1 - Ki - Kj)

/-- A **subgame-perfect ("perfect") equilibrium of the Stackelberg game** (Tirole, §8.2.1,
p. 315): firm 1 chooses `k₁`, firm 2 observes it and chooses by the strategy `s₂`. Payoffs are
`P₁(K₁, K₂)` and `P₂(K₁, K₂)` (Tirole's `Π¹(K₁, K₂)`, `Π²(K₁, K₂)`). The profile is subgame
perfect iff `s₂(K₁)` is a best response of firm 2 to every `K₁` and `k₁` maximises
`P₁(K₁, s₂(K₁))` over all `K₁`. -/
def IsStackelbergSPE {A : Type*} (P₁ P₂ : A → A → ℝ) (k₁ : A) (s₂ : A → A) : Prop :=
  (∀ k k', P₂ k k' ≤ P₂ k (s₂ k)) ∧ ∀ k, P₁ k (s₂ k) ≤ P₁ k₁ (s₂ k₁)

/-- Bridge to Tirole's two-stage games (Ch 5, `IsTwoStageSPE`, p. 206): the Stackelberg game is
the two-stage game in which firm 1 alone moves in stage 1 and firm 2 alone in stage 2. -/
theorem isStackelbergSPE_iff_isTwoStageSPE {A : Type*} (P₁ P₂ : A → A → ℝ) (k₁ : A)
    (s₂ : A → A) :
    IsStackelbergSPE P₁ P₂ k₁ s₂ ↔
      ShortRunPriceCompetition.IsTwoStageSPE (X₁ := A) (X₂ := Unit) (A₁ := Unit) (A₂ := A)
        (fun h _ a => P₁ h.1 a) (fun h a _ => P₂ h.1 a) k₁ () (fun _ => ())
        (fun h => s₂ h.1) := by
  unfold IsStackelbergSPE ShortRunPriceCompetition.IsTwoStageSPE
    ShortRunPriceCompetition.IsNashPair
  constructor
  · rintro ⟨h2, h1⟩
    exact ⟨fun h => ⟨fun _ => le_rfl, fun b => h2 h.1 b⟩, fun y _ => h1 y,
      fun y t => h2 k₁ (t (k₁, y))⟩
  · rintro ⟨hN, h1, _⟩
    exact ⟨fun k k' => (hN (k, ())).2 k', fun k => h1 k (fun _ => ())⟩

/-- Firm 1's payoff `Π¹(K₁, K₂)` on capital levels. -/
def sdP₁ (k k' : SDCap) : ℝ := sdProfit k.1 k'.1

/-- A concave quadratic is at most its vertex value. -/
theorem sd_quad_le {A b : ℝ} (hb : 0 < b) (q : ℝ) : q * (A - b * q) ≤ A ^ 2 / (4 * b) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * b * q - A)]

/-- The vertex value of `q(A − bq)`. -/
theorem sd_quad_vertex {A b : ℝ} (hb : 0 < b) :
    A / (2 * b) * (A - b * (A / (2 * b))) = A ^ 2 / (4 * b) := by
  field_simp
  ring

/-- The maximiser of `q(A − bq)` over `q ≥ 0` is `max (A/(2b)) 0`. -/
theorem sd_quad_max {A b : ℝ} (hb : 0 < b) {q : ℝ} (hq : 0 ≤ q) :
    q * (A - b * q) ≤ max (A / (2 * b)) 0 * (A - b * max (A / (2 * b)) 0) := by
  rcases le_total 0 A with hA | hA
  · rw [max_eq_left (by positivity), sd_quad_vertex hb]
    exact sd_quad_le hb q
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hA (by positivity))]
    nlinarith [mul_nonneg hq hq]

/-- Uniqueness of the maximiser of `q(A − bq)` over `q ≥ 0`. -/
theorem sd_quad_max_unique {A b : ℝ} (hb : 0 < b) {q : ℝ} (hq : 0 ≤ q)
    (h : max (A / (2 * b)) 0 * (A - b * max (A / (2 * b)) 0) ≤ q * (A - b * q)) :
    q = max (A / (2 * b)) 0 := by
  rcases le_total 0 A with hA | hA
  · rw [max_eq_left (by positivity), sd_quad_vertex hb] at h
    rw [max_eq_left (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h
    have h0 : (2 * b * q - A) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    field_simp
    linarith
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hA (by positivity))] at h ⊢
    by_contra hne
    have hpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hne)
    nlinarith [mul_pos hpos hpos]

/-- Firm 2's net profit in the no-fixed-cost game is at most `(1 − K₁)²/4`. -/
theorem sd_follower_le (K₁ K₂ : ℝ) : K₂ * (1 - K₁ - K₂) ≤ (1 - K₁) ^ 2 / 4 := by
  nlinarith [sq_nonneg (2 * K₂ - (1 - K₁))]

/-! ## Entry cost: firm 2's profit, the deterring capital and the reaction curve -/

/-- Firm 2's profit with a fixed entry cost `f` (Tirole, §8.2.1, p. 316):
`Π²(K₁, K₂) = K₂(1 − K₁ − K₂) − f` if `K₂ > 0` and `0` if `K₂ = 0`. -/
noncomputable def sdEntrant (f K₁ K₂ : ℝ) : ℝ := if K₂ = 0 then 0 else K₂ * (1 - K₁ - K₂) - f

theorem sdEntrant_zero (f K₁ : ℝ) : sdEntrant f K₁ 0 = 0 := by simp [sdEntrant]

theorem sdEntrant_of_ne {f K₁ K₂ : ℝ} (h : K₂ ≠ 0) :
    sdEntrant f K₁ K₂ = K₂ * (1 - K₁ - K₂) - f := by simp [sdEntrant, h]

/-- Without an entry cost, firm 2's profit is `Π²(K₁, K₂) = K₂(1 − K₁ − K₂)`. -/
theorem sdEntrant_zero_cost (K₁ K₂ : ℝ) : sdEntrant 0 K₁ K₂ = sdProfit K₂ K₁ := by
  by_cases h : K₂ = 0
  · rw [h, sdEntrant_zero]; simp [sdProfit]
  · rw [sdEntrant_of_ne h, sdProfit]; ring

/-- Firm 2's payoff `Π²(K₁, K₂)` on capital levels, with entry cost `f`. -/
noncomputable def sdP₂ (f : ℝ) (k k' : SDCap) : ℝ := sdEntrant f k.1 k'.1

/-- The entry-deterring capital `K₁ᵇ = 1 − 2√f` (Tirole, §8.2.1, p. 317). -/
noncomputable def sdKb (f : ℝ) : ℝ := 1 - 2 * Real.sqrt f

theorem sdKb_le_one (f : ℝ) : sdKb f ≤ 1 := by
  unfold sdKb; linarith [Real.sqrt_nonneg f]

/-- Firm 2's reaction curve with entry cost `f` (Tirole, §8.2.1, p. 317, figure 8.5):
`(1 − K₁)/2` for `K₁ < K₁ᵇ`, `0` from `K₁ᵇ` on (at `K₁ᵇ` firm 2 is indifferent and stays out). -/
noncomputable def sdR2 (f K₁ : ℝ) : ℝ := if K₁ < sdKb f then (1 - K₁) / 2 else 0

theorem sdR2_of_lt {f K₁ : ℝ} (h : K₁ < sdKb f) : sdR2 f K₁ = (1 - K₁) / 2 := by
  simp [sdR2, h]

theorem sdR2_of_le {f K₁ : ℝ} (h : sdKb f ≤ K₁) : sdR2 f K₁ = 0 := by
  simp [sdR2, not_lt.2 h]

theorem sdR2_nonneg (f K₁ : ℝ) : 0 ≤ sdR2 f K₁ := by
  rcases lt_or_ge K₁ (sdKb f) with h | h
  · rw [sdR2_of_lt h]; linarith [sdKb_le_one f]
  · rw [sdR2_of_le h]

/-- Firm 2's strategy `K₁ ↦ R₂(K₁)` on capital levels. -/
noncomputable def sdFollower (f : ℝ) (k : SDCap) : SDCap := ⟨sdR2 f k.1, sdR2_nonneg f k.1⟩

/-- `R₂` is a global best response of firm 2 to every `K₁`. -/
theorem sd_entrant_br {f : ℝ} (hf : 0 ≤ f) (K₁ : ℝ) {K₂ : ℝ} (hK₂ : 0 ≤ K₂) :
    sdEntrant f K₁ K₂ ≤ sdEntrant f K₁ (sdR2 f K₁) := by
  have hs := Real.sqrt_nonneg f
  have hss := Real.mul_self_sqrt hf
  rcases lt_or_ge K₁ (sdKb f) with h | h
  · rw [sdR2_of_lt h]
    unfold sdKb at h
    have hpos : 0 < (1 - K₁) / 2 := by linarith
    rw [sdEntrant_of_ne hpos.ne']
    by_cases h0 : K₂ = 0
    · rw [h0, sdEntrant_zero]
      nlinarith [mul_self_le_mul_self hs (show Real.sqrt f ≤ (1 - K₁) / 2 by linarith)]
    · rw [sdEntrant_of_ne h0]
      nlinarith [sq_nonneg (2 * K₂ - (1 - K₁))]
  · rw [sdR2_of_le h, sdEntrant_zero]
    unfold sdKb at h
    by_cases h0 : K₂ = 0
    · rw [h0, sdEntrant_zero]
    · rw [sdEntrant_of_ne h0]
      nlinarith [mul_le_mul_of_nonneg_left (show 1 - K₁ ≤ 2 * Real.sqrt f by linarith) hK₂,
        sq_nonneg (K₂ - Real.sqrt f)]

/-- Below `K₁ᵇ`, entering at `(1 − K₁)/2` is firm 2's unique best response. -/
theorem sd_entrant_br_unique_lt {f K₁ K₂ : ℝ} (hf : 0 ≤ f) (h : K₁ < sdKb f)
    (hbr : sdEntrant f K₁ (sdR2 f K₁) ≤ sdEntrant f K₁ K₂) : K₂ = (1 - K₁) / 2 := by
  have hs := Real.sqrt_nonneg f
  have hss := Real.mul_self_sqrt hf
  rw [sdR2_of_lt h] at hbr
  unfold sdKb at h
  have hpos : 0 < (1 - K₁) / 2 := by linarith
  rw [sdEntrant_of_ne hpos.ne'] at hbr
  by_cases h0 : K₂ = 0
  · rw [h0, sdEntrant_zero] at hbr
    have h1 : Real.sqrt f < (1 - K₁) / 2 := by linarith
    nlinarith [mul_self_lt_mul_self hs h1]
  · rw [sdEntrant_of_ne h0] at hbr
    have h0' : (2 * K₂ - (1 - K₁)) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0'
    linarith

/-- Above `K₁ᵇ` (and `f > 0`), staying out is firm 2's unique best response. -/
theorem sd_entrant_br_unique_gt {f K₁ K₂ : ℝ} (hf : 0 < f) (h : sdKb f < K₁) (hK₂ : 0 ≤ K₂)
    (hbr : sdEntrant f K₁ 0 ≤ sdEntrant f K₁ K₂) : K₂ = 0 := by
  by_contra h0
  have hpos : 0 < K₂ := lt_of_le_of_ne hK₂ (Ne.symm h0)
  rw [sdEntrant_zero, sdEntrant_of_ne h0] at hbr
  have hss := Real.mul_self_sqrt hf.le
  unfold sdKb at h
  nlinarith [mul_lt_mul_of_pos_left (show 1 - K₁ < 2 * Real.sqrt f by linarith) hpos,
    sq_nonneg (K₂ - Real.sqrt f)]

/-- Firm 1's payoff along firm 2's reaction curve. -/
theorem sd_leader_value (f K : ℝ) :
    sdProfit K (sdR2 f K) = if K < sdKb f then K * (1 - K) / 2 else K * (1 - K) := by
  unfold sdR2 sdProfit
  split_ifs <;> ring

/-! ## The deterrence threshold -/

/-- The exact threshold `f* = (3 − 2√2)/32 ≈ 0.005362` above which deterrence beats
accommodation (Tirole, §8.2.1, p. 317 and footnote 27, p. 320). -/
noncomputable def sdThr : ℝ := (3 - 2 * Real.sqrt 2) / 32

theorem sd_sqrt_two_bounds : 1.41421 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41422 := by
  have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h2' := Real.sqrt_nonneg 2
  constructor <;> nlinarith

theorem sdThr_bounds : 0.00536 < sdThr ∧ sdThr < 0.00537 := by
  have := sd_sqrt_two_bounds
  unfold sdThr
  constructor <;> linarith [this.1, this.2]

theorem sdThr_pos : 0 < sdThr := by linarith [sdThr_bounds.1]

theorem sdThr_lt : sdThr < 1 / 16 := by linarith [sdThr_bounds.2]

/-- `f* = ((2 − √2)/8)²`. -/
theorem sdThr_eq_sq : sdThr = ((2 - Real.sqrt 2) / 8) ^ 2 := by
  have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  unfold sdThr
  linear_combination (-1 / 64 : ℝ) * h2

/-- The deterrence profit as a quadratic in `s = √f`:
`K₁ᵇ(1 − K₁ᵇ) − 1/8 = −4(s − (2 − √2)/8)(s − (2 + √2)/8)`. -/
theorem sd_deter_sub (f : ℝ) :
    sdKb f * (1 - sdKb f) - 1 / 8 =
      -4 * (Real.sqrt f - (2 - Real.sqrt 2) / 8) * (Real.sqrt f - (2 + Real.sqrt 2) / 8) := by
  have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  unfold sdKb
  linear_combination (-1 / 16 : ℝ) * h2

/-- For `0 ≤ f ≤ 1/16`, deterrence is strictly more profitable than accommodation iff
`f > f* = (3 − 2√2)/32`. -/
theorem sd_key {f : ℝ} (hf0 : 0 ≤ f) (hf : f ≤ 1 / 16) :
    1 / 8 < sdKb f * (1 - sdKb f) ↔ sdThr < f := by
  have hs := Real.sqrt_nonneg f
  have hss := Real.mul_self_sqrt hf0
  have h2 := sd_sqrt_two_bounds
  have hid := sd_deter_sub f
  have hthr := sdThr_eq_sq
  have hs4 : Real.sqrt f ≤ 1 / 4 := by nlinarith
  have hr0 : 0 ≤ (2 - Real.sqrt 2) / 8 := by linarith [h2.2]
  have hr2 : Real.sqrt f - (2 + Real.sqrt 2) / 8 < 0 := by linarith [h2.1]
  constructor
  · intro h
    have hp : 0 < Real.sqrt f - (2 - Real.sqrt 2) / 8 := by
      by_contra hn
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hn) hr2.le]
    rw [hthr]
    nlinarith [mul_self_lt_mul_self hr0 (show (2 - Real.sqrt 2) / 8 < Real.sqrt f by linarith)]
  · intro h
    have hp : (2 - Real.sqrt 2) / 8 < Real.sqrt f := by
      by_contra hn
      rw [hthr] at h
      nlinarith [mul_self_le_mul_self hs (not_lt.1 hn)]
    nlinarith [mul_neg_of_pos_of_neg (show 0 < Real.sqrt f - (2 - Real.sqrt 2) / 8 by linarith) hr2]

theorem sd_key_le {f : ℝ} (hf0 : 0 ≤ f) (hf : f ≤ 1 / 16) :
    sdKb f * (1 - sdKb f) ≤ 1 / 8 ↔ f ≤ sdThr := by
  rw [← not_lt, ← not_lt, sd_key hf0 hf]

/-- `K₁ᵇ ≥ 1/2` iff `f ≤ 1/16` (for `f ≥ 0`). -/
theorem sdKb_ge_half {f : ℝ} (hf0 : 0 ≤ f) : 1 / 2 ≤ sdKb f ↔ f ≤ 1 / 16 := by
  have hs := Real.sqrt_nonneg f
  have hss := Real.mul_self_sqrt hf0
  unfold sdKb
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem sdKb_gt_half {f : ℝ} (hf0 : 0 ≤ f) : 1 / 2 < sdKb f ↔ f < 1 / 16 := by
  have hs := Real.sqrt_nonneg f
  have hss := Real.mul_self_sqrt hf0
  unfold sdKb
  constructor
  · intro h; nlinarith
  · intro h; nlinarith


/-- `d(f) = K₁ᵇ(1 − K₁ᵇ) < 1/8` when `f < f*`. -/
theorem sd_deter_lt {f : ℝ} (hf0 : 0 ≤ f) (hf : f < sdThr) : sdKb f * (1 - sdKb f) < 1 / 8 := by
  have hs := Real.sqrt_nonneg f
  have hss := Real.mul_self_sqrt hf0
  have h2 := sd_sqrt_two_bounds
  have hid := sd_deter_sub f
  have hthr := sdThr_eq_sq
  have hr0 : 0 ≤ (2 - Real.sqrt 2) / 8 := by linarith [h2.2]
  have hp : Real.sqrt f < (2 - Real.sqrt 2) / 8 := by
    by_contra hn
    rw [hthr] at hf
    nlinarith [mul_self_le_mul_self hr0 (not_lt.1 hn)]
  nlinarith [mul_pos (show 0 < (2 - Real.sqrt 2) / 8 - Real.sqrt f by linarith)
    (show 0 < (2 + Real.sqrt 2) / 8 - Real.sqrt f by linarith)]

/-- `d(f) ≥ 1/8` when `f* ≤ f ≤ 1/16`. -/
theorem sd_deter_ge {f : ℝ} (hf16 : f ≤ 1 / 16) (hf : sdThr ≤ f) :
    1 / 8 ≤ sdKb f * (1 - sdKb f) := by
  have hf0 : 0 ≤ f := sdThr_pos.le.trans hf
  have hs := Real.sqrt_nonneg f
  have hss := Real.mul_self_sqrt hf0
  have h2 := sd_sqrt_two_bounds
  have hid := sd_deter_sub f
  have hthr := sdThr_eq_sq
  have hs4 : Real.sqrt f ≤ 1 / 4 := by nlinarith
  have hp : (2 - Real.sqrt 2) / 8 ≤ Real.sqrt f := by
    by_contra hn
    rw [hthr] at hf
    nlinarith [mul_self_lt_mul_self hs (not_le.1 hn)]
  nlinarith [mul_nonneg (show 0 ≤ Real.sqrt f - (2 - Real.sqrt 2) / 8 by linarith)
    (show 0 ≤ (2 + Real.sqrt 2) / 8 - Real.sqrt f by linarith [h2.1])]

/-! ## Subgame-perfect equilibria of the entry-cost game -/

theorem sd_profit_le_quarter {K s : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) : sdProfit K s ≤ 1 / 4 := by
  unfold sdProfit; nlinarith [sq_nonneg (K - 1 / 2), mul_nonneg hK hs]

/-- Firm 1's profit beyond `K ≥ K' ≥ 1/2` is decreasing: `K(1 − K) ≤ K'(1 − K')`. -/
theorem sd_mono_beyond {K K' : ℝ} (hK' : 1 / 2 ≤ K') (h : K' ≤ K) :
    K * (1 - K) ≤ K' * (1 - K') := by
  nlinarith [mul_nonneg (sub_nonneg.2 h) (show 0 ≤ K + K' - 1 by linarith)]

/-- Accommodation (`K₁ = 1/2`, `K₂ = R₂(K₁)`) is subgame perfect for `0 ≤ f ≤ f*`. -/
theorem sd_spe_accommodate {f : ℝ} (hf0 : 0 ≤ f) (hf : f ≤ sdThr) :
    IsStackelbergSPE sdP₁ (sdP₂ f) ⟨1 / 2, by norm_num⟩ (sdFollower f) := by
  have hf16 : f ≤ 1 / 16 := hf.trans sdThr_lt.le
  have hKb : 1 / 2 < sdKb f := (sdKb_gt_half hf0).2 (lt_of_le_of_lt hf sdThr_lt)
  have hd := (sd_key_le hf0 hf16).2 hf
  refine ⟨fun k k' => sd_entrant_br hf0 k.1 k'.2, fun k => ?_⟩
  change sdProfit k.1 (sdR2 f k.1) ≤ sdProfit (1 / 2) (sdR2 f (1 / 2))
  rw [sd_leader_value, sd_leader_value]
  simp only [hKb, ↓reduceIte]
  split_ifs with h
  · nlinarith [sq_nonneg (k.1 - 1 / 2)]
  · nlinarith [sd_mono_beyond hKb.le (not_lt.1 h)]

/-- Deterrence (`K₁ = K₁ᵇ`, firm 2 out) is subgame perfect for `f* ≤ f ≤ 1/16`. -/
theorem sd_spe_deter {f : ℝ} (hf : sdThr ≤ f) (hf16 : f ≤ 1 / 16) :
    IsStackelbergSPE sdP₁ (sdP₂ f)
      ⟨sdKb f, by linarith [(sdKb_ge_half (sdThr_pos.le.trans hf)).2 hf16]⟩ (sdFollower f) := by
  have hf0 : 0 ≤ f := sdThr_pos.le.trans hf
  have hKb : 1 / 2 ≤ sdKb f := (sdKb_ge_half hf0).2 hf16
  have hd := sd_deter_ge hf16 hf
  refine ⟨fun k k' => sd_entrant_br hf0 k.1 k'.2, fun k => ?_⟩
  change sdProfit k.1 (sdR2 f k.1) ≤ sdProfit (sdKb f) (sdR2 f (sdKb f))
  rw [sd_leader_value, sd_leader_value]
  simp only [lt_irrefl, ↓reduceIte]
  split_ifs with h
  · nlinarith [sq_nonneg (k.1 - 1 / 2)]
  · exact sd_mono_beyond hKb (not_lt.1 h)

/-- Blockade (`K₁ = 1/2`, firm 2 out) is subgame perfect for `f ≥ 1/16`. -/
theorem sd_spe_blockade {f : ℝ} (hf : 1 / 16 ≤ f) :
    IsStackelbergSPE sdP₁ (sdP₂ f) ⟨1 / 2, by norm_num⟩ (sdFollower f) := by
  have hf0 : 0 ≤ f := le_trans (by norm_num) hf
  have hKb : sdKb f ≤ 1 / 2 := by
    have hs := Real.sqrt_nonneg f
    have hss := Real.mul_self_sqrt hf0
    unfold sdKb
    nlinarith
  refine ⟨fun k k' => sd_entrant_br hf0 k.1 k'.2, fun k => ?_⟩
  change sdProfit k.1 (sdR2 f k.1) ≤ sdProfit (1 / 2) (sdR2 f (1 / 2))
  rw [sdR2_of_le hKb, show sdProfit (1 / 2) 0 = 1 / 4 by unfold sdProfit; norm_num]
  exact sd_profit_le_quarter k.2 (sdR2_nonneg f k.1)

/-- In any subgame-perfect equilibrium, firm 2 enters at `(1 − K₁)/2` below `K₁ᵇ`. -/
theorem sd_spe_follower_lt {f : ℝ} (hf0 : 0 ≤ f) {k₁ : SDCap} {s₂ : SDCap → SDCap}
    (h : IsStackelbergSPE sdP₁ (sdP₂ f) k₁ s₂) {k : SDCap} (hk : k.1 < sdKb f) :
    (s₂ k).1 = (1 - k.1) / 2 :=
  sd_entrant_br_unique_lt hf0 hk (h.1 k (sdFollower f k))

/-- In any subgame-perfect equilibrium (`f > 0`), firm 2 stays out above `K₁ᵇ`. -/
theorem sd_spe_follower_gt {f : ℝ} (hf : 0 < f) {k₁ : SDCap} {s₂ : SDCap → SDCap}
    (h : IsStackelbergSPE sdP₁ (sdP₂ f) k₁ s₂) {k : SDCap} (hk : sdKb f < k.1) :
    (s₂ k).1 = 0 :=
  sd_entrant_br_unique_gt hf hk (s₂ k).2 (h.1 k ⟨0, le_rfl⟩)

/-- Uniqueness of accommodation for `0 ≤ f < f*`: every subgame-perfect equilibrium has
`K₁ = 1/2` and `K₂ = 1/4`. -/
theorem sd_spe_accommodate_unique {f : ℝ} (hf0 : 0 ≤ f) (hf : f < sdThr) {k₁ : SDCap}
    {s₂ : SDCap → SDCap} (h : IsStackelbergSPE sdP₁ (sdP₂ f) k₁ s₂) :
    k₁.1 = 1 / 2 ∧ (s₂ k₁).1 = 1 / 4 := by
  have hKb : 1 / 2 < sdKb f := (sdKb_gt_half hf0).2 (hf.trans sdThr_lt)
  have hd := sd_deter_lt hf0 hf
  have hhalf := h.2 ⟨1 / 2, by norm_num⟩
  have hs12 := sd_spe_follower_lt hf0 h (k := ⟨1 / 2, by norm_num⟩) hKb
  change sdProfit (1 / 2) (s₂ ⟨1 / 2, _⟩).1 ≤ sdProfit k₁.1 (s₂ k₁).1 at hhalf
  rw [hs12] at hhalf
  unfold sdProfit at hhalf
  have hk0 := k₁.2
  have hsk0 := (s₂ k₁).2
  rcases lt_or_ge k₁.1 (sdKb f) with hk | hk
  · have hs := sd_spe_follower_lt hf0 h hk
    rw [hs] at hhalf
    have h0 : (k₁.1 - 1 / 2) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    refine ⟨by linarith, ?_⟩
    rw [hs]; linarith
  · exfalso
    nlinarith [sd_mono_beyond hKb.le hk, mul_nonneg hk0 hsk0]

/-- Uniqueness of deterrence for `f* < f ≤ 1/16`: every subgame-perfect equilibrium has
`K₁ = K₁ᵇ` and firm 2 out. In particular firm 2 must break its indifference at `K₁ᵇ` by staying
out: otherwise firm 1 has no optimal capital level. -/
theorem sd_spe_deter_unique {f : ℝ} (hf : sdThr < f) (hf16 : f ≤ 1 / 16) {k₁ : SDCap}
    {s₂ : SDCap → SDCap} (h : IsStackelbergSPE sdP₁ (sdP₂ f) k₁ s₂) :
    k₁.1 = sdKb f ∧ (s₂ k₁).1 = 0 := by
  have hf0 : 0 < f := sdThr_pos.trans hf
  have hKb : 1 / 2 ≤ sdKb f := (sdKb_ge_half hf0.le).2 hf16
  have hKb1 := sdKb_le_one f
  have hd := (sd_key hf0.le hf16).2 hf
  have hk0 := k₁.2
  have hsk0 := (s₂ k₁).2
  have hV : sdKb f * (1 - sdKb f) ≤ sdProfit k₁.1 (s₂ k₁).1 := by
    by_contra hlt
    rw [not_le] at hlt
    set g := sdKb f * (1 - sdKb f) - sdProfit k₁.1 (s₂ k₁).1 with hg
    have hgpos : 0 < g := by linarith
    set δ := min (g / 4) 1 with hδ
    have hδpos : 0 < δ := lt_min (by linarith) one_pos
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have hδg : δ ≤ g / 4 := min_le_left _ _
    have hK : (0 : ℝ) ≤ sdKb f + δ := by linarith
    have hsK := sd_spe_follower_gt hf0 h (k := ⟨sdKb f + δ, hK⟩) (by change _ < _ + _; linarith)
    have hle := h.2 ⟨sdKb f + δ, hK⟩
    change sdProfit (sdKb f + δ) (s₂ ⟨_, hK⟩).1 ≤ sdProfit k₁.1 (s₂ k₁).1 at hle
    rw [hsK] at hle
    unfold sdProfit at hle hg
    nlinarith [mul_le_mul_of_nonneg_left (show 2 * sdKb f - 1 + δ ≤ 2 by linarith) hδpos.le]
  rcases lt_trichotomy k₁.1 (sdKb f) with hk | hk | hk
  · exfalso
    have hs := sd_spe_follower_lt hf0.le h hk
    rw [hs] at hV
    unfold sdProfit at hV
    nlinarith [sq_nonneg (k₁.1 - 1 / 2)]
  · refine ⟨hk, ?_⟩
    rw [hk] at hV
    unfold sdProfit at hV
    have hKpos : 0 < sdKb f := by linarith
    nlinarith [mul_nonneg hKpos.le hsk0]
  · exfalso
    have hs := sd_spe_follower_gt hf0 h hk
    rw [hs] at hV
    unfold sdProfit at hV
    nlinarith [mul_pos (show 0 < k₁.1 - sdKb f by linarith)
      (show 0 < k₁.1 + sdKb f - 1 by linarith)]

/-- Uniqueness of blockade for `f > 1/16`: every subgame-perfect equilibrium has `K₁ = 1/2`
(the monopoly level) and firm 2 out. -/
theorem sd_spe_blockade_unique {f : ℝ} (hf : 1 / 16 < f) {k₁ : SDCap} {s₂ : SDCap → SDCap}
    (h : IsStackelbergSPE sdP₁ (sdP₂ f) k₁ s₂) : k₁.1 = 1 / 2 ∧ (s₂ k₁).1 = 0 := by
  have hf0 : 0 < f := lt_trans (by norm_num) hf
  have hKb : sdKb f < 1 / 2 := not_le.1 fun h' => (not_le.2 hf) ((sdKb_ge_half hf0.le).1 h')
  have hs12 := sd_spe_follower_gt hf0 h (k := ⟨1 / 2, by norm_num⟩) hKb
  have hhalf := h.2 ⟨1 / 2, by norm_num⟩
  change sdProfit (1 / 2) (s₂ ⟨1 / 2, _⟩).1 ≤ sdProfit k₁.1 (s₂ k₁).1 at hhalf
  rw [hs12] at hhalf
  unfold sdProfit at hhalf
  have hk0 := k₁.2
  have hsk0 := (s₂ k₁).2
  have h0 : (k₁.1 - 1 / 2) ^ 2 = 0 :=
    le_antisymm (by nlinarith [mul_nonneg hk0 hsk0]) (sq_nonneg _)
  have hk := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
  have hk' : k₁.1 = 1 / 2 := by linarith
  refine ⟨hk', ?_⟩
  rw [hk'] at hhalf
  linarith

/-! ## §8.2.1: the Stackelberg game without entry cost -/

theorem sdKb_zero : sdKb 0 = 1 := by simp [sdKb]

/-- Firm 2's payoff without an entry cost is the case `f = 0`. -/
theorem sdP₂_zero : (fun k k' : SDCap => sdProfit k'.1 k.1) = sdP₂ 0 := by
  funext k k'
  simp [sdP₂, sdEntrant_zero_cost]

/-- **Model** (Tirole, §8.2.1, p. 315). Each firm dislikes the other's capital,
`∂Πⁱ/∂Kⱼ = −Kᵢ < 0` for `Kᵢ > 0`, and its marginal profit `∂Πⁱ/∂Kᵢ = 1 − 2Kᵢ − Kⱼ`
decreases in `Kⱼ` (`∂²Πⁱ/∂Kᵢ∂Kⱼ = −1 < 0`): capital levels are strategic substitutes in the sense
of Ch 5 (`StrategicSubstitutes`). -/
theorem sd_model_properties (Ki Kj : ℝ) :
    HasDerivAt (fun x => sdProfit x Kj) (1 - 2 * Ki - Kj) Ki ∧
      HasDerivAt (fun y => sdProfit Ki y) (-Ki) Kj ∧
      HasDerivAt (fun y => 1 - 2 * Ki - y) (-1) Kj ∧
      ShortRunPriceCompetition.StrategicSubstitutes (fun _ _ => (-1 : ℝ)) := by
  refine ⟨?_, ?_, ?_, fun _ _ => by norm_num⟩
  · have := (hasDerivAt_id' Ki).mul (((hasDerivAt_const Ki (1 : ℝ)).sub
      (hasDerivAt_id' Ki)).sub_const Kj)
    convert this using 1
    · funext x; simp only [sdProfit, Pi.mul_apply, Pi.sub_apply]
    · simp only [Pi.sub_apply]; ring
  · have := ((hasDerivAt_const Kj (1 - Ki)).sub (hasDerivAt_id' Kj)).const_mul Ki
    unfold sdProfit
    convert this using 1; ring
  · have := (hasDerivAt_const Kj (1 - 2 * Ki)).sub (hasDerivAt_id' Kj)
    convert this using 1; ring

/-- **Claim** (Tirole, §8.2.1, p. 315). Firm 2's reaction function `R₂(K₁) = (1 − K₁)/2`
(for `0 ≤ K₁ ≤ 1`) is the unique maximiser of `K₂(1 − K₁ − K₂)` over `K₂ ≥ 0`; firm 1's
objective `K₁(1 − K₁ − (1 − K₁)/2)` is uniquely maximised at `K₁ = 1/2`; the perfect
equilibrium is `K₁ = 1/2`, `K₂ = 1/4`, with `Π¹ = 1/8`, `Π² = 1/16`. -/
theorem claim_8_2_a :
    (∀ K₁ : ℝ, K₁ ≤ 1 → ∀ K₂ : ℝ, 0 ≤ K₂ →
      K₂ * (1 - K₁ - K₂) ≤ (1 - K₁) / 2 * (1 - K₁ - (1 - K₁) / 2) ∧
      ((1 - K₁) / 2 * (1 - K₁ - (1 - K₁) / 2) ≤ K₂ * (1 - K₁ - K₂) → K₂ = (1 - K₁) / 2)) ∧
    (∀ K₁ : ℝ, K₁ * (1 - K₁ - (1 - K₁) / 2) ≤ 1 / 8 ∧
      (1 / 8 ≤ K₁ * (1 - K₁ - (1 - K₁) / 2) → K₁ = 1 / 2)) ∧
    IsStackelbergSPE sdP₁ (fun k k' : SDCap => sdProfit k'.1 k.1) ⟨1 / 2, by norm_num⟩
      (sdFollower 0) ∧
    (sdFollower 0 ⟨1 / 2, by norm_num⟩).1 = 1 / 4 ∧ sdProfit (1 / 2) (1 / 4) = 1 / 8 ∧
    sdProfit (1 / 4) (1 / 2) = 1 / 16 := by
  refine ⟨fun K₁ _ K₂ _ => ⟨by nlinarith [sq_nonneg (2 * K₂ - (1 - K₁))], fun h => ?_⟩,
    fun K₁ => ⟨by nlinarith [sq_nonneg (K₁ - 1 / 2)], fun h => ?_⟩, ?_, ?_, ?_, ?_⟩
  · have h0 : (2 * K₂ - (1 - K₁)) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    linarith
  · have h0 : (K₁ - 1 / 2) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    linarith
  · rw [sdP₂_zero]; exact sd_spe_accommodate le_rfl sdThr_pos.le
  · change sdR2 0 (1 / 2) = 1 / 4
    rw [sdR2_of_lt (by rw [sdKb_zero]; norm_num)]; norm_num
  · unfold sdProfit; norm_num
  · unfold sdProfit; norm_num

/-- **Claim** (Tirole, §8.2.1, p. 315), uniqueness: every subgame-perfect equilibrium of the
Stackelberg game has `K₁ = 1/2`, `K₂ = 1/4`. -/
theorem claim_8_2_a_unique {k₁ : SDCap} {s₂ : SDCap → SDCap}
    (h : IsStackelbergSPE sdP₁ (fun k k' : SDCap => sdProfit k'.1 k.1) k₁ s₂) :
    k₁.1 = 1 / 2 ∧ (s₂ k₁).1 = 1 / 4 := by
  rw [sdP₂_zero] at h
  exact sd_spe_accommodate_unique le_rfl sdThr_pos h

/-- **Footnote 26** (Tirole, p. 320). The simultaneous-move capital game with entry cost
`f ≥ 0`: the pure-strategy Nash equilibria are exactly `K₁ = K₂ = 1/3` (when `f ≤ 1/9`, the
entrant earning `1/9 − f`) and `K₁ = 1/2`, `K₂ = 0` (when `f ≥ 1/16`). In particular for
`f < 1/16` the Cournot outcome `(1/3, 1/3)` is the only one. -/
theorem footnote_8_26 {f : ℝ} (hf : 0 ≤ f) (k₁ k₂ : SDCap) :
    ShortRunPriceCompetition.IsNashPair sdP₁ (fun a b => sdP₂ f b a) k₁ k₂ ↔
      (k₁.1 = 1 / 3 ∧ k₂.1 = 1 / 3 ∧ f ≤ 1 / 9) ∨ (k₁.1 = 1 / 2 ∧ k₂.1 = 0 ∧ 1 / 16 ≤ f) := by
  obtain ⟨x, hx⟩ := k₁
  obtain ⟨y, hy⟩ := k₂
  simp only [ShortRunPriceCompetition.IsNashPair, sdP₁, sdP₂, sdProfit]
  constructor
  · rintro ⟨h1, h2⟩
    have hy0 := h2 ⟨0, le_rfl⟩
    simp only [sdEntrant_zero] at hy0
    by_cases hz : y = 0
    · subst hz
      have h12 := h1 ⟨1 / 2, by norm_num⟩
      simp only at h12
      have h0 : (x - 1 / 2) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      have hx2 : x = 1 / 2 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0; linarith
      subst hx2
      have h14 := h2 ⟨1 / 4, by norm_num⟩
      simp only at h14
      rw [sdEntrant_of_ne (by norm_num), sdEntrant_zero] at h14
      right; exact ⟨rfl, rfl, by linarith⟩
    · rw [sdEntrant_of_ne hz] at hy0
      have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hz)
      have hxy : 0 ≤ 1 - x - y := by
        by_contra hn
        nlinarith [mul_neg_of_pos_of_neg hypos (not_le.1 hn)]
      have h1' := h1 ⟨(1 - y) / 2, by linarith⟩
      simp only at h1'
      have h0 : (2 * x - (1 - y)) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      have hx' : x = (1 - y) / 2 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0; linarith
      have hpos : 0 < (1 - x) / 2 := by linarith
      have h2' := h2 ⟨(1 - x) / 2, hpos.le⟩
      simp only at h2'
      rw [sdEntrant_of_ne hpos.ne', sdEntrant_of_ne hz] at h2'
      have h0' : (2 * y - (1 - x)) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      have hy' : y = (1 - x) / 2 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0'; linarith
      have hx3 : x = 1 / 3 := by linarith
      have hy3 : y = 1 / 3 := by linarith
      subst hx3 hy3
      left; exact ⟨rfl, rfl, by linarith⟩
  · rintro (⟨rfl, rfl, hf9⟩ | ⟨rfl, rfl, hf16⟩)
    · refine ⟨fun ⟨b, hb⟩ => by simp only; nlinarith [sq_nonneg (b - 1 / 3)], fun ⟨b, hb⟩ => ?_⟩
      simp only
      rw [sdEntrant_of_ne (K₂ := (1 / 3 : ℝ)) (by norm_num)]
      by_cases hb0 : b = 0
      · rw [hb0, sdEntrant_zero]; linarith
      · rw [sdEntrant_of_ne hb0]; nlinarith [sq_nonneg (b - 1 / 3)]
    · refine ⟨fun ⟨b, hb⟩ => by simp only; nlinarith [sq_nonneg (b - 1 / 2)], fun ⟨b, hb⟩ => ?_⟩
      simp only
      rw [sdEntrant_zero]
      by_cases hb0 : b = 0
      · rw [hb0, sdEntrant_zero]
      · rw [sdEntrant_of_ne hb0]; nlinarith [sq_nonneg (b - 1 / 4)]

/-- **Claim** (Tirole, §8.2.1, p. 315). With simultaneous choices (no entry cost) the unique
Nash equilibrium is `K₁ = K₂ = 1/3`, with `Π¹ = Π² = 1/9`. The first mover gains:
`1/9 < 1/8`, and the follower loses: `1/16 < 1/9`. -/
theorem claim_8_2_b :
    (∀ k₁ k₂ : SDCap, ShortRunPriceCompetition.IsNashPair sdP₁ sdP₁ k₁ k₂ ↔
      k₁.1 = 1 / 3 ∧ k₂.1 = 1 / 3) ∧
    sdProfit (1 / 3) (1 / 3) = 1 / 9 ∧ (1 / 9 : ℝ) < 1 / 8 ∧ (1 / 16 : ℝ) < 1 / 9 := by
  refine ⟨fun k₁ k₂ => ?_, by unfold sdProfit; norm_num, by norm_num, by norm_num⟩
  have hP : (sdP₁ : SDCap → SDCap → ℝ) = fun a b => sdP₂ 0 b a := by
    funext a b; simp [sdP₁, sdP₂, sdEntrant_zero_cost]
  have hN := footnote_8_26 le_rfl k₁ k₂
  rw [← hP] at hN
  rw [hN]
  constructor
  · rintro (⟨h1, h2, _⟩ | ⟨_, _, h⟩)
    · exact ⟨h1, h2⟩
    · norm_num at h
  · rintro ⟨h1, h2⟩; exact Or.inl ⟨h1, h2, by norm_num⟩

/-- **Figure 8.3** (Tirole, p. 316). Firm 1's isoprofit curves are horizontal where they cross
`R₁` (`∂Π¹/∂K₁ = 0` on `K₁ = (1 − K₂)/2`), firm 2's vertical where they cross `R₂`; `N = (1/3,
1/3)` lies on both reaction curves; at `S = (1/2, 1/4)` firm 1's isoprofit curve, of slope
`−(∂Π¹/∂K₁)/(∂Π¹/∂K₂)`, is tangent to `R₂` (slope `−1/2`). -/
theorem figure_8_3 :
    (∀ K₂ : ℝ, 1 - 2 * ((1 - K₂) / 2) - K₂ = 0) ∧ (∀ K₁ : ℝ, 1 - 2 * ((1 - K₁) / 2) - K₁ = 0) ∧
    ((1 : ℝ) / 3 = (1 - 1 / 3) / 2) ∧
    (1 / 4 : ℝ) = (1 - 1 / 2) / 2 ∧
    -((1 - 2 * (1 / 2 : ℝ) - 1 / 4) / (-(1 / 2))) = -1 / 2 := by
  refine ⟨fun _ => by ring, fun _ => by ring, by norm_num, by norm_num, by norm_num⟩

/-- Firm 1's best response to `K₂`, unconstrained by commitment, is `R₁(K₂) = (1 − K₂)/2`. -/
theorem sd_firm1_br (K₂ K : ℝ) : sdProfit K K₂ ≤ sdProfit ((1 - K₂) / 2) K₂ := by
  unfold sdProfit; nlinarith [sq_nonneg (2 * K - (1 - K₂))]

/-- Firm 1's capital when it can reduce its initial capital `K̄` after observing `K₂`:
`min(K̄, max((1 − K₂)/2, 0))`. -/
noncomputable def sdFlex (Kbar K₂ : ℝ) : ℝ := min Kbar (max ((1 - K₂) / 2) 0)

/-- **Claim** (Tirole, §8.2.1, p. 316). Firm 1 is not on its reaction curve ex post:
its best response to `K₂ = 1/4` is uniquely `K₁ = 3/8 < 1/2`, which would earn `9/64 > 1/8`.
If firm 1 could reduce its capital after `K₂` (from `K̄ = 1/2`), it would choose
`min(K̄, R₁(K₂))` (its best response subject to `K₁ ≤ K̄`); anticipating this, firm 2's unique
best response is `K₂ = 1/2 > 1/4`, leaving firm 1 with `1/16 < 1/8`: firm 1 loses by being
flexible. -/
theorem claim_8_2_c :
    (∀ K : ℝ, sdProfit K (1 / 4) ≤ sdProfit (3 / 8) (1 / 4)) ∧
    (∀ K : ℝ, sdProfit (3 / 8) (1 / 4) ≤ sdProfit K (1 / 4) → K = 3 / 8) ∧
    (3 / 8 : ℝ) < 1 / 2 ∧ sdProfit (3 / 8) (1 / 4) = 9 / 64 ∧ sdProfit (1 / 2) (1 / 4) < 9 / 64 ∧
    (∀ Kbar K₂ K : ℝ, 0 ≤ Kbar → 0 ≤ K₂ → 0 ≤ K → K ≤ Kbar →
      sdProfit K K₂ ≤ sdProfit (sdFlex Kbar K₂) K₂) ∧
    (∀ K₂ : ℝ, 0 ≤ K₂ →
      sdProfit K₂ (sdFlex (1 / 2) K₂) ≤ sdProfit (1 / 2) (sdFlex (1 / 2) (1 / 2))) ∧
    (∀ K₂ : ℝ, 0 ≤ K₂ →
      sdProfit (1 / 2) (sdFlex (1 / 2) (1 / 2)) ≤ sdProfit K₂ (sdFlex (1 / 2) K₂) → K₂ = 1 / 2) ∧
    sdFlex (1 / 2) (1 / 2) = 1 / 4 ∧ sdProfit (1 / 4) (1 / 2) = 1 / 16 := by
  have hflex : ∀ K₂, 0 ≤ K₂ → sdFlex (1 / 2) K₂ = max ((1 - K₂) / 2) 0 := fun K₂ h =>
    min_eq_right (max_le (by linarith) (by norm_num))
  have hf12 : sdFlex (1 / 2) (1 / 2) = 1 / 4 := by
    rw [hflex _ (by norm_num), max_eq_left (by norm_num)]; norm_num
  refine ⟨fun K => ?_, fun K h => ?_, by norm_num, by unfold sdProfit; norm_num,
    by unfold sdProfit; norm_num, fun Kbar K₂ K hb h2 hK hKb => ?_, fun K₂ h2 => ?_,
    fun K₂ h2 h => ?_, hf12, by unfold sdProfit; norm_num⟩
  · unfold sdProfit; nlinarith [sq_nonneg (K - 3 / 8)]
  · unfold sdProfit at h
    have h0 : (K - 3 / 8) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    linarith
  · unfold sdFlex sdProfit
    rcases le_total ((1 - K₂) / 2) 0 with hm | hm
    · rw [max_eq_right hm, min_eq_right hb]; nlinarith
    · rw [max_eq_left hm]
      rcases le_total Kbar ((1 - K₂) / 2) with hk | hk
      · rw [min_eq_left hk]
        nlinarith [mul_nonneg (sub_nonneg.2 hKb) (show 0 ≤ 1 - K₂ - Kbar - K by linarith)]
      · rw [min_eq_right hk]; nlinarith [sq_nonneg (2 * K - (1 - K₂))]
  · rw [hf12, hflex K₂ h2]
    unfold sdProfit
    rcases le_total ((1 - K₂) / 2) 0 with hm | hm
    · rw [max_eq_right hm]; nlinarith
    · rw [max_eq_left hm]; nlinarith [sq_nonneg (K₂ - 1 / 2)]
  · rw [hf12, hflex K₂ h2] at h
    unfold sdProfit at h
    rcases le_total ((1 - K₂) / 2) 0 with hm | hm
    · rw [max_eq_right hm] at h; nlinarith
    · rw [max_eq_left hm] at h
      have h0 : (K₂ - 1 / 2) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
      linarith

/-- **Claim** (Tirole, §8.2.1, p. 316). Without an entry cost firm 1 cannot deter entry:
staying out (`K₂ = 0`) is a best response of firm 2 only if `K₁ ≥ 1`, and then firm 1 earns
`K₁(1 − K₁) ≤ 0` (zero at `K₁ = 1`, negative beyond). Whenever `K₁ < 1`, every small scale
`0 < K₂ < 1 − K₁` gives firm 2 a positive profit. -/
theorem claim_8_2_d :
    (∀ K₁ : ℝ, (∀ K₂ : ℝ, 0 ≤ K₂ → sdProfit K₂ K₁ ≤ sdProfit 0 K₁) ↔ 1 ≤ K₁) ∧
    (∀ K₁ : ℝ, 1 ≤ K₁ → sdProfit K₁ 0 ≤ 0) ∧ (∀ K₁ : ℝ, 1 < K₁ → sdProfit K₁ 0 < 0) ∧
    sdProfit 1 0 = 0 ∧ (∀ K₁ K₂ : ℝ, 0 < K₂ → K₂ < 1 - K₁ → 0 < sdProfit K₂ K₁) := by
  refine ⟨fun K₁ => ⟨fun h => ?_, fun h K₂ hK₂ => ?_⟩, fun K₁ h => ?_, fun K₁ h => ?_,
    by unfold sdProfit; norm_num, fun K₁ K₂ h1 h2 => ?_⟩
  · by_contra hn
    have := h ((1 - K₁) / 2) (by linarith [not_le.1 hn])
    unfold sdProfit at this
    nlinarith [not_le.1 hn]
  · unfold sdProfit; nlinarith
  · unfold sdProfit; nlinarith
  · unfold sdProfit; nlinarith
  · unfold sdProfit; nlinarith

/-- The printed claim that `K₁ ≥ 1` "would yield negative profits to firm 1" fails at `K₁ = 1`,
where firm 1 earns exactly zero. -/
theorem claim_8_2_d_printed : ¬ (∀ K₁ : ℝ, 1 ≤ K₁ → sdProfit K₁ 0 < 0) := fun h => by
  have := h 1 le_rfl
  unfold sdProfit at this
  norm_num at this

/-- **Model** (Tirole, §8.2.1, p. 316): with entry cost `0 ≤ f < 1/16`, if firm 1 chooses
`K₁ = 1/2` as before, firm 2 enters with `K₂ = 1/4` and earns `1/16 − f > 0`. -/
theorem sd_entry_at_half {f : ℝ} (hf0 : 0 ≤ f) (hf : f < 1 / 16) :
    sdR2 f (1 / 2) = 1 / 4 ∧ sdEntrant f (1 / 2) (1 / 4) = 1 / 16 - f ∧ 0 < 1 / 16 - f := by
  refine ⟨?_, ?_, by linarith⟩
  · rw [sdR2_of_lt ((sdKb_gt_half hf0).2 hf)]; norm_num
  · rw [sdEntrant_of_ne (by norm_num)]; norm_num

/-- **Claim** (Tirole, §8.2.1, p. 317). The deterring capital `K₁ᵇ = 1 − 2√f` is defined by
`max_{K₂} [K₂(1 − K₂ − K₁ᵇ) − f] = 0` (the maximum, attained at `K₂ = √f`, is zero); among
`K₁ ≤ 1` it is the only capital level with this property; and `K₁ᵇ > 1/2` iff `f < 1/16`. -/
theorem claim_8_2_e {f : ℝ} (hf0 : 0 ≤ f) :
    (∀ K₂ : ℝ, 0 ≤ K₂ → K₂ * (1 - K₂ - sdKb f) - f ≤ 0) ∧
    Real.sqrt f * (1 - Real.sqrt f - sdKb f) - f = 0 ∧
    (∀ K₁ : ℝ, K₁ ≤ 1 → (((∀ K₂ : ℝ, 0 ≤ K₂ → K₂ * (1 - K₂ - K₁) - f ≤ 0) ∧
      ∃ K₂ : ℝ, 0 ≤ K₂ ∧ K₂ * (1 - K₂ - K₁) - f = 0) ↔ K₁ = sdKb f)) ∧
    (1 / 2 < sdKb f ↔ f < 1 / 16) := by
  have hs := Real.sqrt_nonneg f
  have hss := Real.mul_self_sqrt hf0
  refine ⟨fun K₂ _ => ?_, ?_, fun K₁ hK₁ => ⟨fun ⟨h1, K₂, _, h2⟩ => ?_, fun h => ?_⟩,
    sdKb_gt_half hf0⟩
  · unfold sdKb; nlinarith [sq_nonneg (K₂ - Real.sqrt f)]
  · unfold sdKb; nlinarith
  · have h3 := h1 ((1 - K₁) / 2) (by linarith)
    have h4 : f = ((1 - K₁) / 2) ^ 2 := by nlinarith [sq_nonneg (2 * K₂ - (1 - K₁))]
    unfold sdKb
    rw [h4, Real.sqrt_sq (by linarith)]
    ring
  · subst h
    refine ⟨fun K₂ _ => ?_, Real.sqrt f, hs, ?_⟩
    · unfold sdKb; nlinarith [sq_nonneg (K₂ - Real.sqrt f)]
    · unfold sdKb; nlinarith

/-- **Claim** (Tirole, §8.2.1, p. 317). Firm 2's reaction curve with an entry cost `f > 0`:
`R₂(K₁) = (1 − K₁)/2` for `K₁ < K₁ᵇ` and `0` for `K₁ ≥ K₁ᵇ` is a best response to every `K₁`;
it is the unique one off `K₁ᵇ`; at `K₁ᵇ` firm 2 is indifferent between staying out and entering
with `√f` (Tirole's implicit tie-breaking: it stays out). -/
theorem claim_8_2_f {f : ℝ} (hf : 0 < f) :
    (∀ K₁ K₂ : ℝ, 0 ≤ K₂ → sdEntrant f K₁ K₂ ≤ sdEntrant f K₁ (sdR2 f K₁)) ∧
    (∀ K₁ K₂ : ℝ, K₁ < sdKb f →
      sdEntrant f K₁ (sdR2 f K₁) ≤ sdEntrant f K₁ K₂ → K₂ = (1 - K₁) / 2) ∧
    (∀ K₁ K₂ : ℝ, sdKb f < K₁ → 0 ≤ K₂ →
      sdEntrant f K₁ (sdR2 f K₁) ≤ sdEntrant f K₁ K₂ → K₂ = 0) ∧
    sdEntrant f (sdKb f) 0 = 0 ∧ sdEntrant f (sdKb f) (Real.sqrt f) = 0 ∧ 0 < Real.sqrt f := by
  have hss := Real.mul_self_sqrt hf.le
  have hsp := Real.sqrt_pos.2 hf
  refine ⟨fun K₁ K₂ h => sd_entrant_br hf.le K₁ h,
    fun K₁ K₂ h hbr => sd_entrant_br_unique_lt hf.le h hbr,
    fun K₁ K₂ h h2 hbr => sd_entrant_br_unique_gt hf h h2 (by rwa [sdR2_of_le h.le] at hbr),
    sdEntrant_zero _ _, ?_, hsp⟩
  rw [sdEntrant_of_ne hsp.ne']
  unfold sdKb; nlinarith

open Filter Topology in
/-- **Figure 8.5** (Tirole, p. 317). Firm 2's reaction curve coincides with that of figure 8.3
below `K₁ᵇ` and drops to the horizontal axis at `K₁ᵇ`: its left limit there is `√f > 0`, its
value `0`, so with `f > 0` it is discontinuous at `K₁ᵇ`. -/
theorem figure_8_5 {f : ℝ} (hf : 0 < f) :
    (∀ K₁, K₁ < sdKb f → sdR2 f K₁ = (1 - K₁) / 2) ∧
    Tendsto (sdR2 f) (𝓝[<] (sdKb f)) (𝓝 (Real.sqrt f)) ∧ sdR2 f (sdKb f) = 0 ∧
    ¬ ContinuousAt (sdR2 f) (sdKb f) := by
  have hT : Tendsto (sdR2 f) (𝓝[<] (sdKb f)) (𝓝 (Real.sqrt f)) := by
    have hc : Tendsto (fun K : ℝ => (1 - K) / 2) (𝓝[<] (sdKb f)) (𝓝 ((1 - sdKb f) / 2)) :=
      ((continuous_const.sub continuous_id).div_const 2).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hv : (1 - sdKb f) / 2 = Real.sqrt f := by unfold sdKb; ring
    rw [hv] at hc
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with K hK
    exact (sdR2_of_lt hK).symm
  have h0 : sdR2 f (sdKb f) = 0 := sdR2_of_le le_rfl
  refine ⟨fun K₁ h => sdR2_of_lt h, hT, h0, fun hc => ?_⟩
  have h2 : Tendsto (sdR2 f) (𝓝[<] (sdKb f)) (𝓝 (sdR2 f (sdKb f))) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique hT h2
  rw [h0] at this
  exact (Real.sqrt_pos.2 hf).ne' this

/-- **Claim** (Tirole, §8.2.1, p. 317). When entry is deterred firm 1 earns
`Π¹ = (1 − 2√f)[1 − (1 − 2√f)] = 2√f(1 − 2√f)`. For `0 ≤ f ≤ 1/16` this exceeds the
accommodation profit `1/8` iff `f > f* = (3 − 2√2)/32 ≈ 0.00536` (Tirole: "if `f` is close to
`1/16`"); at `f = 1/16` it is `1/4`. Accumulating beyond `K₁ᵇ ≥ 1/2` reduces profit. -/
theorem claim_8_2_g {f : ℝ} (hf0 : 0 ≤ f) (hf16 : f ≤ 1 / 16) :
    sdProfit (sdKb f) 0 = 2 * Real.sqrt f * (1 - 2 * Real.sqrt f) ∧
    (1 / 8 < sdProfit (sdKb f) 0 ↔ sdThr < f) ∧ sdProfit (sdKb (1 / 16)) 0 = 1 / 4 ∧
    ∀ K, sdKb f < K → sdProfit K 0 < sdProfit (sdKb f) 0 := by
  have hKb := (sdKb_ge_half hf0).2 hf16
  have h16 : sdKb (1 / 16) = 1 / 2 := by
    unfold sdKb
    rw [show (1 : ℝ) / 16 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨by unfold sdProfit sdKb; ring, ?_, by rw [h16]; unfold sdProfit; norm_num,
    fun K hK => ?_⟩
  · have := sd_key hf0 hf16
    unfold sdProfit; rw [← this]; constructor <;> intro h <;> linarith
  · unfold sdProfit
    nlinarith [mul_pos (show 0 < K - sdKb f by linarith) (show 0 < K + sdKb f - 1 by linarith)]

/-- **Claim** (Tirole, §8.2.1, p. 317), the equilibrium: for `f* < f ≤ 1/16` firm 1 deters entry
by choosing exactly `K₁ = K₁ᵇ`; this is the unique subgame-perfect outcome. -/
theorem claim_8_2_g_spe {f : ℝ} (hf : sdThr < f) (hf16 : f ≤ 1 / 16) :
    IsStackelbergSPE sdP₁ (sdP₂ f)
      ⟨sdKb f, by linarith [(sdKb_ge_half (sdThr_pos.le.trans hf.le)).2 hf16]⟩
      (sdFollower f) ∧
    ∀ (k₁ : SDCap) (s₂ : SDCap → SDCap), IsStackelbergSPE sdP₁ (sdP₂ f) k₁ s₂ →
      k₁.1 = sdKb f ∧ (s₂ k₁).1 = 0 :=
  ⟨sd_spe_deter hf.le hf16, fun _ _ h => sd_spe_deter_unique hf hf16 h⟩

/-- The exact threshold (Tirole, §8.2.1, p. 317, pinned down): at `f = f*` both accommodation
and deterrence are subgame perfect and firm 1 earns `1/8` in both. -/
theorem claim_8_2_g_threshold :
    IsStackelbergSPE sdP₁ (sdP₂ sdThr) ⟨1 / 2, by norm_num⟩ (sdFollower sdThr) ∧
    IsStackelbergSPE sdP₁ (sdP₂ sdThr)
      ⟨sdKb sdThr, by linarith [(sdKb_ge_half sdThr_pos.le).2 sdThr_lt.le]⟩
      (sdFollower sdThr) ∧
    sdProfit (sdKb sdThr) 0 = 1 / 8 := by
  refine ⟨sd_spe_accommodate sdThr_pos.le le_rfl, sd_spe_deter le_rfl sdThr_lt.le, ?_⟩
  unfold sdProfit
  have h1 := (sd_key_le sdThr_pos.le sdThr_lt.le).2 le_rfl
  have h2 := sd_deter_ge sdThr_lt.le le_rfl
  linarith

/-- **Claim** (Tirole, §8.2.1, p. 317), Bain's terminology, made precise. (Accommodated) for
`0 ≤ f < f*` every subgame-perfect equilibrium has `K₁ = 1/2` and entry `K₂ = 1/4 > 0`.
(Deterred) for `f* < f < 1/16` every equilibrium has `K₁ = K₁ᵇ > 1/2 = K₁ᵐ` and no entry, although
firm 2 would enter against the monopoly capital `1/2`. (Blockaded) for `f > 1/16` every
equilibrium has the monopoly capital `K₁ = K₁ᵐ = 1/2`, against which firm 2 stays out. Each
regime's equilibrium exists. -/
theorem claim_8_2_h :
    (∀ f : ℝ, 0 ≤ f → f < sdThr →
      IsStackelbergSPE sdP₁ (sdP₂ f) ⟨1 / 2, by norm_num⟩ (sdFollower f) ∧
      ∀ (k₁ : SDCap) (s₂ : SDCap → SDCap), IsStackelbergSPE sdP₁ (sdP₂ f) k₁ s₂ →
        k₁.1 = 1 / 2 ∧ (s₂ k₁).1 = 1 / 4) ∧
    (∀ f : ℝ, sdThr < f → f < 1 / 16 →
      1 / 2 < sdKb f ∧ sdR2 f (1 / 2) = 1 / 4 ∧
      ∀ (k₁ : SDCap) (s₂ : SDCap → SDCap), IsStackelbergSPE sdP₁ (sdP₂ f) k₁ s₂ →
        k₁.1 = sdKb f ∧ (s₂ k₁).1 = 0) ∧
    (∀ f : ℝ, 1 / 16 < f →
      IsStackelbergSPE sdP₁ (sdP₂ f) ⟨1 / 2, by norm_num⟩ (sdFollower f) ∧ sdR2 f (1 / 2) = 0 ∧
      ∀ (k₁ : SDCap) (s₂ : SDCap → SDCap), IsStackelbergSPE sdP₁ (sdP₂ f) k₁ s₂ →
        k₁.1 = 1 / 2 ∧ (s₂ k₁).1 = 0) := by
  refine ⟨fun f hf0 hf => ⟨sd_spe_accommodate hf0 hf.le,
      fun _ _ h => sd_spe_accommodate_unique hf0 hf h⟩,
    fun f hf hf16 => ⟨(sdKb_gt_half (sdThr_pos.le.trans hf.le)).2 hf16,
      (sd_entry_at_half (sdThr_pos.le.trans hf.le) hf16).1,
      fun _ _ h => sd_spe_deter_unique hf hf16.le h⟩,
    fun f hf => ⟨sd_spe_blockade hf.le, ?_, fun _ _ h => sd_spe_blockade_unique hf h⟩⟩
  have hf0 : 0 ≤ f := le_trans (by norm_num) hf.le
  exact sdR2_of_le (not_lt.1 fun h' => (not_lt.2 hf.le) ((sdKb_gt_half hf0).1 h'))

/-- **Footnote 22** (Tirole, p. 317). For `f* < f < 1/16`: along firm 2's reaction curve, firm 1's
objective `V(K₁) = Π¹(K₁, R₂(K₁))` has a zero derivative and a local maximum at `K₁ = 1/2`, yet
`K₁ = 1/2` is not a global maximum, and `V` is not concave on `K₁ ≥ 0` (because `R₂` is
discontinuous at `K₁ᵇ`). -/
theorem footnote_8_22 {f : ℝ} (hf : sdThr < f) (hf16 : f < 1 / 16) :
    HasDerivAt (fun K => sdProfit K (sdR2 f K)) 0 (1 / 2) ∧
    IsLocalMax (fun K => sdProfit K (sdR2 f K)) (1 / 2) ∧
    sdProfit (1 / 2) (sdR2 f (1 / 2)) < sdProfit (sdKb f) (sdR2 f (sdKb f)) ∧
    ¬ ConcaveOn ℝ (Set.Ici 0) (fun K => sdProfit K (sdR2 f K)) := by
  have hf0 : 0 ≤ f := sdThr_pos.le.trans hf.le
  have hKb : 1 / 2 < sdKb f := (sdKb_gt_half hf0).2 hf16
  have hd := (sd_key hf0 hf16.le).2 hf
  have hev : ∀ᶠ K in nhds (1 / 2 : ℝ), sdProfit K (sdR2 f K) = K * (1 - K) / 2 :=
    Filter.eventually_of_mem (Iio_mem_nhds hKb) fun K hK => by
      rw [sd_leader_value]; simp only [Set.mem_Iio.1 hK, ↓reduceIte]
  have hV : ∀ K, sdProfit K (sdR2 f K) = if K < sdKb f then K * (1 - K) / 2 else K * (1 - K) :=
    sd_leader_value f
  have hhalf : sdProfit (1 / 2) (sdR2 f (1 / 2)) = 1 / 8 := by
    rw [hV]; simp only [hKb, ↓reduceIte]; norm_num
  have hb : sdProfit (sdKb f) (sdR2 f (sdKb f)) = sdKb f * (1 - sdKb f) := by
    rw [hV]; simp only [lt_irrefl, ↓reduceIte]
  refine ⟨?_, ?_, by rw [hhalf, hb]; exact hd, fun hc => ?_⟩
  · have hg : HasDerivAt (fun K : ℝ => K * (1 - K) / 2) 0 (1 / 2) := by
      have := ((hasDerivAt_id' (1 / 2 : ℝ)).mul
        ((hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' (1 / 2 : ℝ)))).div_const 2
      convert this using 1; norm_num
    exact hg.congr_of_eventuallyEq hev
  · filter_upwards [hev] with K hK
    rw [hK, hhalf]; nlinarith [sq_nonneg (K - 1 / 2)]
  · have hm := hc.2 (show (1 / 2 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.2 (by norm_num))
      (show sdKb f ∈ Set.Ici 0 from Set.mem_Ici.2 (by linarith))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    simp only [smul_eq_mul] at hm
    rw [hhalf, hb, hV] at hm
    have hlt : 1 / 2 * (1 / 2) + 1 / 2 * sdKb f < sdKb f := by linarith
    simp only [hlt, ↓reduceIte] at hm
    nlinarith [sq_nonneg (1 / 2 * (1 / 2) + 1 / 2 * sdKb f - 1 / 2)]

/-- **Footnote 23** (Tirole, p. 317). With linear demand the accommodating leader's capital equals
the monopoly capital: in the reduced form `Π¹ = K₁(α − b(K₁ + K₂))` with follower reaction
`(α − bK₁)/(2b)`, both the monopoly objective `K(α − bK)` and the leader's objective
`K(α − bK − (α − bK)/2)` are maximised at `K = α/(2b)`. -/
theorem footnote_8_23 {α b : ℝ} (hb : 0 < b) :
    (∀ K, K * (α - b * K) ≤ α / (2 * b) * (α - b * (α / (2 * b)))) ∧
    ∀ K, K * (α - b * K - (α - b * K) / 2) ≤
      α / (2 * b) * (α - b * (α / (2 * b)) - (α - b * (α / (2 * b))) / 2) := by
  refine ⟨fun K => by rw [sd_quad_vertex hb]; exact sd_quad_le hb K, fun K => ?_⟩
  have h1 := sd_quad_le (A := α) hb K
  have h2 := sd_quad_vertex (A := α) hb
  nlinarith

/-! ## §8.2.2.1: Dixit's (1980) model -/

/-- Firm 1's second-period cost in Dixit's model (Tirole, §8.2.2.1, p. 318), its first-period
capacity `K₁` being sunk: `c` per unit of output plus `c₀` per unit of capacity added beyond
`K₁`, i.e. `c q₁ + c₀ max(q₁ − K₁, 0)`. -/
noncomputable def dxCost1 (c c₀ K₁ q₁ : ℝ) : ℝ := c * q₁ + c₀ * max (q₁ - K₁) 0

/-- Firm 1's second-period payoff with linear demand `p = a − b(q₁ + q₂)`. -/
noncomputable def dxPay1 (a b c c₀ K₁ q₁ q₂ : ℝ) : ℝ :=
  q₁ * (a - b * (q₁ + q₂)) - dxCost1 c c₀ K₁ q₁

/-- Firm 2's payoff: it installs `K₂ = q₂` at unit cost `c₀` and produces at `c`. -/
noncomputable def dxPay2 (a b c c₀ q₂ q₁ : ℝ) : ℝ := q₂ * (a - b * (q₁ + q₂)) - (c₀ + c) * q₂

/-- Firm 1's total profit, including the sunk first-period capacity cost `c₀K₁`. -/
noncomputable def dxTotal1 (a b c c₀ K₁ q₁ q₂ : ℝ) : ℝ := dxPay1 a b c c₀ K₁ q₁ q₂ - c₀ * K₁

/-- The long-run reaction function `Rᵢ(qⱼ) = (a − bqⱼ − c₀ − c)/2b` (Tirole, p. 318). -/
noncomputable def dxR (a b c c₀ qj : ℝ) : ℝ := (a - b * qj - c₀ - c) / (2 * b)

/-- The short-run reaction function `R̃₁(q₂) = (a − bq₂ − c)/2b` (Tirole, p. 318). -/
noncomputable def dxRsr (a b c qj : ℝ) : ℝ := (a - b * qj - c) / (2 * b)

/-- Firm 1's exact short-run best response given its capacity `K₁`: `R̃₁(q₂)` (truncated at `0`)
when this is at most `K₁`, `R₁(q₂)` when this is at least `K₁`, and `K₁` in between (the
vertical segment of the kinked curve in figure 8.7). -/
noncomputable def dxSR (a b c c₀ K₁ q₂ : ℝ) : ℝ :=
  if dxRsr a b c q₂ ≤ K₁ then max (dxRsr a b c q₂) 0
  else if K₁ ≤ dxR a b c c₀ q₂ then dxR a b c c₀ q₂ else K₁

/-- The second-period (output) equilibrium given `K₁`: a Nash equilibrium (Ch 5) in nonnegative
outputs of the game with payoffs `dxPay1`, `dxPay2`. -/
def IsDixitStage2Eqm (a b c c₀ K₁ : ℝ) (q₁ q₂ : SDCap) : Prop :=
  ShortRunPriceCompetition.IsNashPair (fun x y : SDCap => dxPay1 a b c c₀ K₁ x.1 y.1)
    (fun y x : SDCap => dxPay2 a b c c₀ y.1 x.1) q₁ q₂

theorem dx_pay1_eq (a b c c₀ K₁ q q₂ : ℝ) :
    dxPay1 a b c c₀ K₁ q q₂ = q * ((a - b * q₂ - c) - b * q) - c₀ * max (q - K₁) 0 := by
  unfold dxPay1 dxCost1; ring

/-- Below the kink: the optimum is `max (A/2b) 0` when `A ≤ 2bK`. -/
theorem dx_g_low {A b c₀ K q : ℝ} (hb : 0 < b) (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K) (h : A ≤ 2 * b * K)
    (hq : 0 ≤ q) :
    q * (A - b * q) - c₀ * max (q - K) 0 ≤
      max (A / (2 * b)) 0 * (A - b * max (A / (2 * b)) 0) -
        c₀ * max (max (A / (2 * b)) 0 - K) 0 := by
  have hm : max (A / (2 * b)) 0 ≤ K :=
    max_le ((div_le_iff₀ (by positivity)).2 (by linarith)) hK
  rw [max_eq_right (by linarith : max (A / (2 * b)) 0 - K ≤ 0)]
  have := sd_quad_max (A := A) hb hq
  nlinarith [mul_nonneg hc₀ (le_max_right (q - K) 0)]

/-- Beyond the kink: the optimum is `(A − c₀)/2b` when `2bK ≤ A − c₀`. -/
theorem dx_g_high {A b c₀ K q : ℝ} (hb : 0 < b) (hc₀ : 0 ≤ c₀) (h : 2 * b * K ≤ A - c₀) :
    q * (A - b * q) - c₀ * max (q - K) 0 ≤
      (A - c₀) / (2 * b) * (A - b * ((A - c₀) / (2 * b))) -
        c₀ * max ((A - c₀) / (2 * b) - K) 0 := by
  have hR : K ≤ (A - c₀) / (2 * b) := (le_div_iff₀ (by positivity)).2 (by linarith)
  rw [max_eq_left (by linarith : 0 ≤ (A - c₀) / (2 * b) - K)]
  have h1 := sd_quad_le (A := A - c₀) hb q
  have h2 := sd_quad_vertex (A := A - c₀) hb
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left (q - K) 0) hc₀]

/-- On the vertical segment: the optimum is `K` when `A − c₀ ≤ 2bK ≤ A`. -/
theorem dx_g_mid {A b c₀ K q : ℝ} (hb : 0 < b) (h1 : A - c₀ ≤ 2 * b * K)
    (h2 : 2 * b * K ≤ A) :
    q * (A - b * q) - c₀ * max (q - K) 0 ≤ K * (A - b * K) - c₀ * max (K - K) 0 := by
  rw [sub_self, max_self]
  rcases le_total q K with hq | hq
  · rw [max_eq_right (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 hq) (show 0 ≤ A - b * (K + q) by nlinarith)]
  · rw [max_eq_left (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 hq) (show 0 ≤ b * (K + q) - A + c₀ by nlinarith)]

/-- **Claim** (Tirole, §8.2.2.1, p. 318). Firm 2, facing marginal cost `c₀ + c` in the short and
long run, installs exactly its output (`K₂ = q₂` minimises `c₀K₂` subject to `K₂ ≥ q₂`); firm 1,
with sunk capacity `K₁`, minimises its second-period cost by expanding to `max(K₁, q₁)`, so that
its cost is `dxCost1` (marginal cost `c` up to `K₁`, `c₀ + c` beyond). -/
theorem claim_8_2_i {c c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    (∀ q₂ K₂ : ℝ, q₂ ≤ K₂ → c₀ * q₂ + c * q₂ ≤ c₀ * K₂ + c * q₂) ∧
    (∀ K₁ q₁ K : ℝ, K₁ ≤ K → q₁ ≤ K → dxCost1 c c₀ K₁ q₁ ≤ c₀ * (K - K₁) + c * q₁) ∧
    (∀ K₁ q₁ : ℝ, dxCost1 c c₀ K₁ q₁ = c₀ * (max K₁ q₁ - K₁) + c * q₁) := by
  refine ⟨fun q₂ K₂ h => by nlinarith [mul_le_mul_of_nonneg_left h hc₀],
    fun K₁ q₁ K h1 h2 => ?_, fun K₁ q₁ => ?_⟩
  · unfold dxCost1
    nlinarith [mul_le_mul_of_nonneg_left
      (max_le (by linarith : q₁ - K₁ ≤ K - K₁) (by linarith : (0 : ℝ) ≤ K - K₁)) hc₀]
  · unfold dxCost1
    rcases le_total K₁ q₁ with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- **Figure 8.6** (Tirole, p. 318). Firm 1's short-run marginal cost is `c` below `K₁` and
`c₀ + c` above. -/
theorem figure_8_6 (c c₀ K₁ : ℝ) :
    (∀ q, q < K₁ → HasDerivAt (dxCost1 c c₀ K₁) c q) ∧
    (∀ q, K₁ < q → HasDerivAt (dxCost1 c c₀ K₁) (c₀ + c) q) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · have h : HasDerivAt (fun x : ℝ => c * x) c q := by
      simpa using (hasDerivAt_id' q).const_mul c
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hq] with x hx
    unfold dxCost1
    rw [max_eq_right (by linarith [Set.mem_Iio.1 hx])]; ring
  · have h : HasDerivAt (fun x : ℝ => c * x + c₀ * (x - K₁)) (c₀ + c) q := by
      have := ((hasDerivAt_id' q).const_mul c).add (((hasDerivAt_id' q).sub_const K₁).const_mul c₀)
      convert this using 1; ring
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hq] with x hx
    unfold dxCost1
    rw [max_eq_left (by linarith [Set.mem_Ioi.1 hx])]

/-- **Claim** (Tirole, §8.2.2.1, p. 318). (i) With simultaneous choices firm `i` maximises
`qᵢ(a − b(qᵢ + qⱼ) − c₀ − c)`; the maximiser is `Rᵢ(qⱼ) = (a − bqⱼ − c₀ − c)/2b` over all
real `qᵢ`, and `max(Rᵢ(qⱼ), 0)` over `qᵢ ≥ 0`; this is also firm 2's reaction in Dixit's game.
(ii) Firm 1's short-run best response given `K₁` is `dxSR`: it equals `R̃₁(q₂)` when
`0 ≤ R̃₁(q₂) ≤ K₁`, `R₁(q₂)` when `R₁(q₂) ≥ K₁`, and `K₁` when `R₁(q₂) < K₁ < R̃₁(q₂)`; and
`R̃₁ > R₁` when `c₀ > 0`. -/
theorem claim_8_2_j {a b c c₀ : ℝ} (hb : 0 < b) (hc₀ : 0 ≤ c₀) :
    (∀ qi qj : ℝ, qi * (a - b * (qi + qj) - c₀ - c) ≤
      dxR a b c c₀ qj * (a - b * (dxR a b c c₀ qj + qj) - c₀ - c)) ∧
    (∀ qi qj : ℝ, 0 ≤ qi → qi * (a - b * (qi + qj) - c₀ - c) ≤
      max (dxR a b c c₀ qj) 0 * (a - b * (max (dxR a b c c₀ qj) 0 + qj) - c₀ - c)) ∧
    (∀ q₂ q₁ : ℝ, dxPay2 a b c c₀ q₂ q₁ = q₂ * (a - b * (q₂ + q₁) - c₀ - c)) ∧
    (∀ K₁ q₂ q : ℝ, 0 ≤ K₁ → 0 ≤ q →
      dxPay1 a b c c₀ K₁ q q₂ ≤ dxPay1 a b c c₀ K₁ (dxSR a b c c₀ K₁ q₂) q₂) ∧
    (∀ K₁ q₂ : ℝ, 0 ≤ K₁ → 0 ≤ dxSR a b c c₀ K₁ q₂) ∧
    (0 < c₀ → ∀ q₂, dxR a b c c₀ q₂ < dxRsr a b c q₂) ∧
    (∀ K₁ q₂ : ℝ, 0 ≤ dxRsr a b c q₂ → dxRsr a b c q₂ ≤ K₁ →
      dxSR a b c c₀ K₁ q₂ = dxRsr a b c q₂) ∧
    (∀ K₁ q₂ : ℝ, 0 ≤ K₁ → K₁ ≤ dxR a b c c₀ q₂ → dxSR a b c c₀ K₁ q₂ = dxR a b c c₀ q₂) ∧
    (∀ K₁ q₂ : ℝ, dxR a b c c₀ q₂ < K₁ → K₁ < dxRsr a b c q₂ → dxSR a b c c₀ K₁ q₂ = K₁) := by
  have hRle : ∀ q₂, dxR a b c c₀ q₂ ≤ dxRsr a b c q₂ := fun q₂ => by
    unfold dxR dxRsr
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hRe : ∀ q₂, dxR a b c c₀ q₂ = ((a - b * q₂ - c) - c₀) / (2 * b) := fun q₂ => by
    unfold dxR; ring_nf
  refine ⟨fun qi qj => ?_, fun qi qj hqi => ?_, fun q₂ q₁ => by unfold dxPay2; ring,
    fun K₁ q₂ q hK hq => ?_, fun K₁ q₂ hK => ?_, fun hc q₂ => ?_, fun K₁ q₂ h0 h => ?_,
    fun K₁ q₂ hK h => ?_, fun K₁ q₂ h1 h2 => ?_⟩
  · have h1 := sd_quad_le (A := a - b * qj - c₀ - c) hb qi
    have h2 := sd_quad_vertex (A := a - b * qj - c₀ - c) hb
    unfold dxR
    nlinarith
  · have := sd_quad_max (A := a - b * qj - c₀ - c) hb hqi
    unfold dxR
    nlinarith
  · rw [dx_pay1_eq, dx_pay1_eq]
    unfold dxSR
    split_ifs with h1 h2
    · exact dx_g_low hb hc₀ hK ((div_le_iff₀ (by positivity)).1 h1 |>.trans_eq (by ring)) hq
    · rw [hRe] at h2 ⊢
      exact dx_g_high hb hc₀ ((le_div_iff₀ (by positivity)).1 h2 |>.trans_eq' (by ring))
    · rw [hRe] at h2
      refine dx_g_mid hb ?_ ?_
      · have := (div_lt_iff₀ (by positivity)).1 (not_le.1 h2); linarith
      · have := (lt_div_iff₀ (by positivity)).1 (not_le.1 h1); linarith
  · unfold dxSR
    split_ifs with h1 h2
    · exact le_max_right _ _
    · exact hK.trans h2
    · exact hK
  · unfold dxR dxRsr
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  · unfold dxSR; simp only [h, ↓reduceIte]; exact max_eq_left h0
  · unfold dxSR
    split_ifs with h1
    · have e1 : dxRsr a b c q₂ = K₁ := le_antisymm h1 (h.trans (hRle q₂))
      have e2 : dxR a b c c₀ q₂ = K₁ := le_antisymm ((hRle q₂).trans h1) h
      rw [e1, e2]; exact max_eq_left hK
    · rfl
  · unfold dxSR; simp only [not_le.2 h2, not_le.2 h1, ↓reduceIte]

/-- More installed capacity never lowers firm 1's second-period payoff (`c₀ ≥ 0`). -/
theorem dx_pay1_mono {a b c c₀ K K' q q₂ : ℝ} (hc₀ : 0 ≤ c₀) (h : K' ≤ K) :
    dxPay1 a b c c₀ K' q q₂ ≤ dxPay1 a b c c₀ K q q₂ := by
  unfold dxPay1 dxCost1
  nlinarith [mul_le_mul_of_nonneg_left
    (max_le_max (by linarith : q - K ≤ q - K') (le_refl (0 : ℝ))) hc₀]

/-- **Footnote 24** (Tirole, p. 318). If the second-period equilibrium given `K₁` leaves idle
capacity (`q₁ ≤ K₁`), the same outputs are an equilibrium given the smaller capacity `q₁`,
and firm 1's total profit is then higher by `c₀(K₁ − q₁)`: firm 1 never invests in capacity it
does not use (strictly so when `c₀ > 0` and `q₁ < K₁`). -/
theorem footnote_8_24 {a b c c₀ K₁ : ℝ} (hc₀ : 0 ≤ c₀) {q₁ q₂ : SDCap} (hK : q₁.1 ≤ K₁)
    (h : IsDixitStage2Eqm a b c c₀ K₁ q₁ q₂) :
    IsDixitStage2Eqm a b c c₀ q₁.1 q₁ q₂ ∧
    dxTotal1 a b c c₀ q₁.1 q₁.1 q₂.1 = dxTotal1 a b c c₀ K₁ q₁.1 q₂.1 + c₀ * (K₁ - q₁.1) := by
  have he : dxPay1 a b c c₀ K₁ q₁.1 q₂.1 = dxPay1 a b c c₀ q₁.1 q₁.1 q₂.1 := by
    unfold dxPay1 dxCost1
    rw [max_eq_right (by linarith), sub_self, max_self]
  refine ⟨⟨fun x => (dx_pay1_mono hc₀ hK).trans ((h.1 x).trans he.le), h.2⟩, ?_⟩
  unfold dxTotal1
  rw [← he]; ring

/-- **Claim** (Tirole, §8.2.2.1, pp. 318–319), with `α = a − c₀ − c`. If
`α ≤ 3bK₁ ≤ α + 2c₀` and `2bK₁ ≤ α`, the second-period equilibrium given `K₁` is
`q₁ = K₁` (firm 1 uses its capacity, on the vertical segment of `R̃₁`) and `q₂ = R₂(K₁) =
(α − bK₁)/2b`, and firm 1's total profit is the reduced form `K₁(α − bK₁)/2`. -/
theorem claim_8_2_k {a b c c₀ K₁ : ℝ} (hb : 0 < b)
    (hN : a - c₀ - c ≤ 3 * b * K₁) (hS : 2 * b * K₁ ≤ a - c₀ - c)
    (hcap : 3 * b * K₁ ≤ a - c₀ - c + 2 * c₀) :
    ∃ (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ (a - c₀ - c - b * K₁) / (2 * b)),
      IsDixitStage2Eqm a b c c₀ K₁ ⟨K₁, h₁⟩ ⟨(a - c₀ - c - b * K₁) / (2 * b), h₂⟩ ∧
      dxTotal1 a b c c₀ K₁ K₁ ((a - c₀ - c - b * K₁) / (2 * b)) =
        K₁ * (a - c₀ - c - b * K₁) / 2 := by
  have hK : 0 ≤ K₁ := by nlinarith
  have hq : 0 ≤ (a - c₀ - c - b * K₁) / (2 * b) := div_nonneg (by nlinarith) (by positivity)
  have hq2 : b * ((a - c₀ - c - b * K₁) / (2 * b)) = (a - c₀ - c - b * K₁) / 2 := by
    field_simp
  refine ⟨hK, hq, ⟨fun x => ?_, fun y => ?_⟩, ?_⟩
  · change dxPay1 a b c c₀ K₁ x.1 _ ≤ dxPay1 a b c c₀ K₁ K₁ _
    rw [dx_pay1_eq, dx_pay1_eq]
    exact dx_g_mid hb (by linarith) (by linarith)
  · change dxPay2 a b c c₀ y.1 K₁ ≤ dxPay2 a b c c₀ _ K₁
    have h1 := sd_quad_le (A := a - c₀ - c - b * K₁) hb y.1
    have h2 := sd_quad_vertex (A := a - c₀ - c - b * K₁) hb
    unfold dxPay2
    nlinarith
  · unfold dxTotal1 dxPay1 dxCost1
    rw [sub_self, max_self]
    linear_combination (-K₁) * hq2

/-- **Claim** (Tirole, §8.2.2.1, p. 318): firm 1 gains by investing beyond the Nash capacity
`K₁ᴺ = α/3b`. For `α/3b < K₁ ≤ α/2b` its reduced-form profit `K₁(α − bK₁)/2` strictly exceeds
the Nash profit, and when `c₀ > 0`, `α > 0` there is such a `K₁` at which the second-period
equilibrium is as in `claim_8_2_k`. -/
theorem claim_8_2_k_gain {a b c c₀ : ℝ} (hb : 0 < b) (hα : 0 < a - c₀ - c) (hc₀ : 0 < c₀) :
    (∀ K₁ : ℝ, a - c₀ - c < 3 * b * K₁ → 2 * b * K₁ ≤ a - c₀ - c →
      (a - c₀ - c) / (3 * b) * (a - c₀ - c - b * ((a - c₀ - c) / (3 * b))) / 2 <
        K₁ * (a - c₀ - c - b * K₁) / 2) ∧
    ∃ K₁ : ℝ, a - c₀ - c < 3 * b * K₁ ∧ 2 * b * K₁ ≤ a - c₀ - c ∧
      3 * b * K₁ ≤ a - c₀ - c + 2 * c₀ := by
  refine ⟨fun K₁ h1 h2 => ?_, ?_⟩
  · have hN : b * ((a - c₀ - c) / (3 * b)) = (a - c₀ - c) / 3 := by field_simp
    nlinarith [mul_pos (show 0 < 3 * b * K₁ - (a - c₀ - c) by linarith)
      (show 0 < 2 * (a - c₀ - c) - 3 * b * K₁ by linarith)]
  · set ε := min c₀ ((a - c₀ - c) / 2) with hε
    have hε0 : 0 < ε := lt_min hc₀ (by linarith)
    have hε1 : ε ≤ c₀ := min_le_left _ _
    have hε2 : ε ≤ (a - c₀ - c) / 2 := min_le_right _ _
    have e : b * ((a - c₀ - c + ε) / (3 * b)) = (a - c₀ - c + ε) / 3 := by field_simp
    refine ⟨(a - c₀ - c + ε) / (3 * b), ?_, ?_, ?_⟩ <;> nlinarith [e]

/-- **Figure 8.7** (Tirole, p. 319). For `K₁` above the Nash capacity `K₁ᴺ = α/3b` (within the
range of `claim_8_2_k`), the second-period equilibrium lies on `R₂` to the right of `N`:
`q₁ = K₁ > K₁ᴺ` and `q₂ = R₂(K₁) < K₁ᴺ`; at `K₁ = K₁ᴺ` it is `N` itself. -/
theorem figure_8_7 {a b c c₀ : ℝ} (hb : 0 < b) :
    (∀ K₁ : ℝ, a - c₀ - c < 3 * b * K₁ →
      (a - c₀ - c - b * K₁) / (2 * b) < (a - c₀ - c) / (3 * b)) ∧
    (a - c₀ - c - b * ((a - c₀ - c) / (3 * b))) / (2 * b) = (a - c₀ - c) / (3 * b) := by
  refine ⟨fun K₁ h => ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · field_simp; ring

/-- **Claim** (Tirole, §8.2.2.1, pp. 318–319). When outputs equal capacities (`qᵢ = Kᵢ`), the
reduced-form profits are `Πⁱ(Kᵢ, Kⱼ) = Kᵢ(a − c₀ − c − b(Kᵢ + Kⱼ))`, which is
`Kᵢ(1 − Kᵢ − Kⱼ)` for `a − c₀ − c = 1`, `b = 1`. -/
theorem claim_8_2_l (a b c c₀ : ℝ) :
    (∀ K₁ K₂ : ℝ, dxTotal1 a b c c₀ K₁ K₁ K₂ = K₁ * (a - c₀ - c - b * (K₁ + K₂))) ∧
    (∀ K₁ K₂ : ℝ, dxPay2 a b c c₀ K₂ K₁ = K₂ * (a - c₀ - c - b * (K₂ + K₁))) ∧
    (a - c₀ - c = 1 → ∀ K₁ K₂ : ℝ,
      dxTotal1 a 1 c c₀ K₁ K₁ K₂ = sdProfit K₁ K₂ ∧ dxPay2 a 1 c c₀ K₂ K₁ = sdProfit K₂ K₁) := by
  refine ⟨fun K₁ K₂ => ?_, fun K₁ K₂ => by unfold dxPay2; ring, fun h K₁ K₂ => ⟨?_, ?_⟩⟩
  · unfold dxTotal1 dxPay1 dxCost1; rw [sub_self, max_self]; ring
  · unfold dxTotal1 dxPay1 dxCost1 sdProfit; rw [sub_self, max_self]
    linear_combination K₁ * h
  · unfold dxPay2 sdProfit; linear_combination K₂ * h

/-! ## Remark 2: welfare (pp. 319–320) -/

/-- The welfare loss with demand `p = 1 − K` and zero marginal cost is the triangle
`∫_K^1 (1 − x) dx = p²/2` (Tirole, Remark 2, p. 320). -/
theorem sd_deadweight (K : ℝ) : ∫ x in K..1, (1 - x) = (1 - K) ^ 2 / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

/-- **Claim** (Tirole, Remark 2, p. 320). Without entry cost the simultaneous price is `1/3`
and the sequential price `1/4`, so the welfare loss is `1/18` versus `1/32`: a social planner
would not mind sequential entry. -/
theorem claim_8_2_n :
    1 - (1 / 3 + 1 / 3 : ℝ) = 1 / 3 ∧ 1 - (1 / 2 + 1 / 4 : ℝ) = 1 / 4 ∧
    (1 - (1 / 3 + 1 / 3 : ℝ)) ^ 2 / 2 = 1 / 18 ∧ (1 - (1 / 2 + 1 / 4 : ℝ)) ^ 2 / 2 = 1 / 32 ∧
    (1 / 32 : ℝ) < 1 / 18 := by
  norm_num

/-- **Claim** (Tirole, Remark 2, p. 320). With entry cost `f ≥ 0`: the welfare loss is `f + 1/18`
under simultaneous investment; under deterrence the price is `1 − K₁ᵇ = 2√f` and the loss
`(2√f)²/2 = 2f`; deterrence gives the higher loss iff `f > 1/18`, and both cases occur in the
deterrence region `(f*, 1/16)` since `f* < 1/18 < 1/16`; under accommodation the loss is
`f + 1/32 < f + 1/18`. -/
theorem claim_8_2_o {f : ℝ} (hf0 : 0 ≤ f) :
    f + (1 - (1 / 3 + 1 / 3)) ^ 2 / 2 = f + 1 / 18 ∧
    1 - sdKb f = 2 * Real.sqrt f ∧ (1 - sdKb f) ^ 2 / 2 = 2 * f ∧
    (f + 1 / 18 < 2 * f ↔ 1 / 18 < f) ∧ sdThr < 1 / 18 ∧ (1 / 18 : ℝ) < 1 / 16 ∧
    f + (1 - (1 / 2 + 1 / 4)) ^ 2 / 2 < f + 1 / 18 := by
  have hss := Real.mul_self_sqrt hf0
  refine ⟨by norm_num, by unfold sdKb; ring, ?_, ⟨fun h => by linarith, fun h => by linarith⟩,
    by linarith [sdThr_bounds.2], by norm_num, by norm_num⟩
  unfold sdKb; nlinarith

/-- **Footnote 27** (Tirole, p. 320). For `0 ≤ f ≤ 1/16`, deterrence beats accommodation,
`2√f − 4f > 1/8`, iff `f > f* = (3 − 2√2)/32 ∈ (0.00536, 0.00537)`; so `f ≥ 0.0054` suffices
but is not necessary (`f = 0.00537` already deters); the incumbent's entry-deterring capacity is
`K₁ᵇ = 1 − 2√f`, which differs from the printed `2√f` (the price) unless `f = 1/16`. -/
theorem footnote_8_27 :
    (∀ f : ℝ, 0 ≤ f → f ≤ 1 / 16 → (1 / 8 < 2 * Real.sqrt f - 4 * f ↔ sdThr < f)) ∧
    (0.00536 < sdThr ∧ sdThr < 0.00537) ∧
    (∀ f : ℝ, 0.0054 ≤ f → f ≤ 1 / 16 → 1 / 8 < 2 * Real.sqrt f - 4 * f) ∧
    (1 / 8 < 2 * Real.sqrt 0.00537 - 4 * 0.00537 ∧ (0.00537 : ℝ) < 0.0054) ∧
    (∀ f : ℝ, 0 ≤ f → (sdKb f = 2 * Real.sqrt f ↔ f = 1 / 16)) := by
  have key : ∀ f : ℝ, 0 ≤ f → f ≤ 1 / 16 → (1 / 8 < 2 * Real.sqrt f - 4 * f ↔ sdThr < f) := by
    intro f hf0 hf16
    have hss := Real.mul_self_sqrt hf0
    rw [← sd_key hf0 hf16]
    unfold sdKb
    constructor <;> intro h <;> nlinarith
  have hb := sdThr_bounds
  refine ⟨key, hb, fun f h1 h2 => (key f (by linarith) h2).2 (by linarith),
    ⟨(key _ (by norm_num) (by norm_num)).2 hb.2, by norm_num⟩, fun f hf0 => ?_⟩
  have hs := Real.sqrt_nonneg f
  have hss := Real.mul_self_sqrt hf0
  unfold sdKb
  constructor
  · intro h
    have : Real.sqrt f = 1 / 4 := by linarith
    nlinarith
  · intro h
    have : Real.sqrt f = 1 / 4 := by
      rw [h, show (1 : ℝ) / 16 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith

/-! ## Exercise 8.3: integer plants (pp. 317, 353) -/

/-- Profit of a firm with `k` plants when its rival has `j` (Tirole, Exercise 8.3, p. 317):
price `6 − (k + j)`, each plant producing one unit and costing `3.5`. -/
noncomputable def ex83Profit (k j : ℕ) : ℝ := (6 - ((k : ℝ) + j)) * k - 7 / 2 * k

/-- The best response to `j` plants: one plant if `j ≤ 1`, none otherwise. -/
def ex83R (j : ℕ) : ℕ := if j ≤ 1 then 1 else 0

theorem ex83_cases (n : ℕ) : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega

/-- `ex83R j` is the unique best response to `j`: every other number of plants does strictly
worse. -/
theorem ex83_br_strict (j n : ℕ) (hn : n ≠ ex83R j) : ex83Profit n j < ex83Profit (ex83R j) j := by
  unfold ex83Profit
  rcases ex83_cases j with rfl | rfl | hj
  · simp only [ex83R, zero_le, ↓reduceIte] at hn ⊢
    rcases ex83_cases n with rfl | rfl | hn2
    · norm_num
    · exact absurd rfl hn
    · have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      push_cast; nlinarith
  · simp only [ex83R, le_refl, ↓reduceIte] at hn ⊢
    rcases ex83_cases n with rfl | rfl | hn2
    · norm_num
    · exact absurd rfl hn
    · have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      push_cast; nlinarith
  · have hj' : ¬ j ≤ 1 := by omega
    simp only [ex83R, hj', ↓reduceIte] at hn ⊢
    have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    push_cast; nlinarith

theorem ex83_br (j n : ℕ) : ex83Profit n j ≤ ex83Profit (ex83R j) j := by
  by_cases hn : n = ex83R j
  · rw [hn]
  · exact (ex83_br_strict j n hn).le

theorem ex83_br_unique {j m : ℕ} (h : ∀ n, ex83Profit n j ≤ ex83Profit m j) : m = ex83R j := by
  by_contra hm
  exact absurd (h (ex83R j)) (not_le.2 (ex83_br_strict j m hm))

/-- **Exercise 8.3(i)** (Tirole, p. 317; Answer p. 353). A monopolist installs exactly one plant:
profit `1.5` with one plant, `1` with two, and every other number earns strictly less than `1.5`
(three or more plants make losses). -/
theorem exercise_8_3_i :
    (∀ n : ℕ, n ≠ 1 → ex83Profit n 0 < ex83Profit 1 0) ∧ ex83Profit 1 0 = 3 / 2 ∧
    ex83Profit 2 0 = 1 ∧ ∀ n : ℕ, 3 ≤ n → ex83Profit n 0 < 0 := by
  refine ⟨fun n hn => ex83_br_strict 0 n hn, by unfold ex83Profit; norm_num,
    by unfold ex83Profit; norm_num, fun n hn => ?_⟩
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold ex83Profit; push_cast; nlinarith

/-- **Exercise 8.3(ii)** (Tirole, p. 317; Answer p. 353). With simultaneous choices, the unique
(Cournot) Nash equilibrium has one plant each, each firm earning `1/2`; a second plant would drive
the price to `3 < 3.5`. -/
theorem exercise_8_3_ii :
    ShortRunPriceCompetition.IsNashPair ex83Profit ex83Profit 1 1 ∧
    (∀ k₁ k₂ : ℕ, ShortRunPriceCompetition.IsNashPair ex83Profit ex83Profit k₁ k₂ →
      k₁ = 1 ∧ k₂ = 1) ∧
    ex83Profit 1 1 = 1 / 2 ∧ (6 : ℝ) - (2 + 1) < 7 / 2 := by
  refine ⟨⟨fun n => ex83_br 1 n, fun n => ex83_br 1 n⟩, fun k₁ k₂ h => ?_,
    by unfold ex83Profit; norm_num, by norm_num⟩
  have h1 := ex83_br_unique h.1
  have h2 := ex83_br_unique h.2
  rcases ex83_cases k₂ with rfl | rfl | hk
  · simp only [ex83R, zero_le, ↓reduceIte] at h1
    subst h1
    simp [ex83R] at h2
  · simp only [ex83R, le_refl, ↓reduceIte] at h1
    exact ⟨h1, rfl⟩
  · have : ¬ k₂ ≤ 1 := by omega
    rcases ex83_cases k₁ with rfl | rfl | hk1
    · simp [ex83R] at h2; omega
    · simp [ex83R] at h2; omega
    · have : ¬ k₁ ≤ 1 := by omega
      simp only [ex83R, this, ↓reduceIte] at h2
      omega

/-- Social welfare in Exercise 8.3: consumer surplus `K²/2` plus both profits. -/
noncomputable def ex83Welfare (k j : ℕ) : ℝ :=
  ((k : ℝ) + j) ^ 2 / 2 + ex83Profit k j + ex83Profit j k

/-- **Exercise 8.3(iii)** (Tirole, p. 317; Answer p. 353). If firm 1 builds first, the unique
subgame-perfect equilibrium has firm 1 build two plants and firm 2 stay out; firm 1 earns `1`,
the Cournot industry profit `2 × 1/2`. Unlike the fixed-cost case, the monopoly outcome yields the
same social welfare as simultaneous-entry duopoly (price `4` in both). -/
theorem exercise_8_3_iii :
    IsStackelbergSPE (fun k k' => ex83Profit k k') (fun k k' => ex83Profit k' k) 2 ex83R ∧
    (∀ (k₁ : ℕ) (s₂ : ℕ → ℕ),
      IsStackelbergSPE (fun k k' => ex83Profit k k') (fun k k' => ex83Profit k' k) k₁ s₂ →
      k₁ = 2 ∧ s₂ k₁ = 0) ∧
    ex83R 2 = 0 ∧ ex83Profit 2 0 = 2 * ex83Profit 1 1 ∧ ex83Welfare 2 0 = ex83Welfare 1 1 := by
  have hV : ∀ k : ℕ, k ≠ 2 → ex83Profit k (ex83R k) < 1 := by
    intro k hk
    unfold ex83Profit
    rcases ex83_cases k with rfl | rfl | h2
    · simp [ex83R]
    · simp [ex83R]; norm_num
    · have h3 : 3 ≤ k := by omega
      have : ¬ k ≤ 1 := by omega
      have h3R : (3 : ℝ) ≤ k := by exact_mod_cast h3
      simp only [ex83R, this, ↓reduceIte]
      push_cast; nlinarith
  have h2 : ex83Profit 2 (ex83R 2) = 1 := by simp [ex83R, ex83Profit]; norm_num
  refine ⟨⟨fun k k' => ex83_br k k', fun k => ?_⟩, fun k₁ s₂ h => ?_, by simp [ex83R],
    by unfold ex83Profit; norm_num, by unfold ex83Welfare ex83Profit; norm_num⟩
  · by_cases hk : k = 2
    · rw [hk]
    · simp only; rw [h2]; exact (hV k hk).le
  · have hs : ∀ k, s₂ k = ex83R k := fun k => ex83_br_unique (h.1 k)
    have hle := h.2 2
    simp only [hs, h2] at hle
    by_contra hne
    have hk : k₁ ≠ 2 := fun h' => hne ⟨h', by rw [hs, h']; simp [ex83R]⟩
    linarith [hV k₁ hk]

/-! ## Exercise 8.4: capacity games and protection (pp. 319, 353–354) -/

/-- Demand `D(p) = max(0, 4 − p)` of Exercise 8.4 (Tirole, p. 319). -/
noncomputable def ex84Demand (p : ℝ) : ℝ := max 0 (4 - p)

theorem ex84Demand_eq (p : ℝ) : ex84Demand p = 4 * MWG.MarketPower.capDemandEx (p / 4) := by
  unfold ex84Demand MWG.MarketPower.capDemandEx
  rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
  congr 1 <;> ring

/-- Scaling: the capacity game with demand `4 − p` is the Ch 5 game with demand `1 − p` with
capacities and prices divided by `4`. -/
theorem ex84_capSales (qi qj a b : ℝ) :
    MWG.MarketPower.capSales ex84Demand qi qj a b =
      4 * MWG.MarketPower.capSales MWG.MarketPower.capDemandEx (qi / 4) (qj / 4) (a / 4)
        (b / 4) := by
  have hlt : ∀ x y : ℝ, x / 4 < y / 4 ↔ x < y := fun x y =>
    div_lt_div_iff_of_pos_right (by norm_num)
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  unfold MWG.MarketPower.capSales
  simp only [hlt, ex84Demand_eq]
  split_ifs
  · rw [mul_min_of_nonneg _ _ h4]; congr 1; ring
  · rw [mul_min_of_nonneg _ _ h4, mul_max_of_nonneg _ _ h4]; congr 1
    · ring
    · congr 1 <;> ring
  · rw [mul_min_of_nonneg _ _ h4, mul_max_of_nonneg _ _ h4]; congr 1
    · ring
    · congr 1 <;> ring

theorem ex84_capProfit (qi qj a b : ℝ) :
    MWG.MarketPower.capProfit ex84Demand 0 qi qj a b =
      16 * MWG.MarketPower.capProfit MWG.MarketPower.capDemandEx 0 (qi / 4) (qj / 4) (a / 4)
        (b / 4) := by
  unfold MWG.MarketPower.capProfit
  rw [ex84_capSales]; ring

/-- Sales never exceed capacity or demand. -/
theorem ex84_sales_le {qi qj a b : ℝ} (hj : 0 ≤ qj) :
    MWG.MarketPower.capSales ex84Demand qi qj a b ≤ min qi (ex84Demand a) := by
  rw [ex84_capSales, ex84Demand_eq]
  have := ShortRunPriceCompetition.ce_sales_le (qi := qi / 4) (a := a / 4) (b := b / 4)
    (show 0 ≤ qj / 4 by positivity)
  calc _ ≤ 4 * min (qi / 4) (MWG.MarketPower.capDemandEx (a / 4)) :=
        mul_le_mul_of_nonneg_left this (by norm_num)
    _ = _ := by rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]; congr 1; ring

/-- **Exercise 8.4(i)** (Tirole, p. 319). Demand `p = 4 − (q₁ + q₂)`, zero marginal cost up to
capacity, capacity cost `3`, efficient rationing (MWG's capacity game, `capProfit`).
(a) The monopoly solution: `q(4 − q) − 3q ≤ 1/4`, attained at `q = 1/2`. (b) A capacity `Kᵢ > 1`
yields a strictly negative net profit whatever the rival's capacity and the prices, while `Kᵢ = 0`
yields `0`: capacities do not exceed `1`. (c) For `K₁, K₂ ∈ [0, 1]` both firms quoting
`p = 4 − K₁ − K₂` is a Nash equilibrium of the price game, with gross profit `Kᵢ(4 − K₁ − K₂)`
and net profit `Kᵢ(1 − K₁ − K₂)`. -/
theorem exercise_8_4_i :
    (∀ q : ℝ, q * (4 - q) - 3 * q ≤ 1 / 4) ∧ (1 / 2 : ℝ) * (4 - 1 / 2) - 3 * (1 / 2) = 1 / 4 ∧
    (∀ Ki Kj a b : ℝ, 1 < Ki → 0 ≤ Kj →
      MWG.MarketPower.capProfit ex84Demand 0 Ki Kj a b - 3 * Ki < 0) ∧
    (∀ Kj a b : ℝ, 0 ≤ Kj → MWG.MarketPower.capProfit ex84Demand 0 0 Kj a b - 3 * 0 = 0) ∧
    ∀ K₁ K₂ : ℝ, 0 ≤ K₁ → K₁ ≤ 1 → 0 ≤ K₂ → K₂ ≤ 1 →
      ShortRunPriceCompetition.IsNashPair (MWG.MarketPower.capProfit ex84Demand 0 K₁ K₂)
        (MWG.MarketPower.capProfit ex84Demand 0 K₂ K₁) (4 - (K₁ + K₂)) (4 - (K₁ + K₂)) ∧
      MWG.MarketPower.capProfit ex84Demand 0 K₁ K₂ (4 - (K₁ + K₂)) (4 - (K₁ + K₂)) =
        K₁ * (4 - K₁ - K₂) ∧
      MWG.MarketPower.capProfit ex84Demand 0 K₁ K₂ (4 - (K₁ + K₂)) (4 - (K₁ + K₂)) - 3 * K₁ =
        sdProfit K₁ K₂ := by
  have hD : ∀ p, 0 ≤ ex84Demand p := fun p => le_max_left _ _
  have gross : ∀ qi qj : ℝ, 0 ≤ qi → 0 ≤ qj →
      MWG.MarketPower.capProfit ex84Demand 0 qi qj (4 - (qi + qj)) (4 - (qi + qj)) =
        qi * (4 - qi - qj) := by
    intro qi qj hi hj
    rw [ex84_capProfit, show (4 - (qi + qj)) / 4 = 1 - (qi / 4 + qj / 4) by ring,
      ShortRunPriceCompetition.eq_5_2 (by positivity) (by positivity)]
    ring
  have side : ∀ qi qj : ℝ, 0 ≤ qi → qi ≤ 1 → 0 ≤ qj → qj ≤ 1 → ∀ p : ℝ,
      MWG.MarketPower.capProfit ex84Demand 0 qi qj p (4 - (qi + qj)) ≤
        MWG.MarketPower.capProfit ex84Demand 0 qi qj (4 - (qi + qj)) (4 - (qi + qj)) := by
    intro qi qj hi hi1 hj hj1 p
    rw [ex84_capProfit, ex84_capProfit, show (4 - (qi + qj)) / 4 = 1 - (qi / 4 + qj / 4) by ring]
    have := ShortRunPriceCompetition.ce_side (qi := qi / 4) (qj := qj / 4) (by positivity)
      (by positivity) (by linarith) (p / 4)
    linarith
  refine ⟨fun q => by nlinarith [sq_nonneg (q - 1 / 2)], by norm_num,
    fun Ki Kj a b hK hj => ?_, fun Kj a b hj => ?_,
    fun K₁ K₂ h1 h1' h2 h2' => ⟨⟨side K₁ K₂ h1 h1' h2 h2', fun p => ?_⟩, gross K₁ K₂ h1 h2,
      by rw [gross K₁ K₂ h1 h2]; unfold sdProfit; ring⟩⟩
  · unfold MWG.MarketPower.capProfit
    have hs0 : 0 ≤ MWG.MarketPower.capSales ex84Demand Ki Kj a b :=
      MWG.MarketPower.capSales_nonneg hD (by linarith)
    have hsle := ex84_sales_le (qi := Ki) (a := a) (b := b) hj
    set s := MWG.MarketPower.capSales ex84Demand Ki Kj a b
    have hsK : s ≤ Ki := hsle.trans (min_le_left _ _)
    have hsD : s ≤ ex84Demand a := hsle.trans (min_le_right _ _)
    rw [sub_zero]
    rcases le_total a 0 with ha | ha
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg ha hs0]
    rcases le_total 4 a with h4 | h4
    · have : ex84Demand a = 0 := max_eq_left (by linarith)
      have hs : s = 0 := le_antisymm (hsD.trans this.le) hs0
      rw [hs]; linarith
    · have h' : s ≤ 4 - a := hsD.trans_eq (max_eq_right (by linarith))
      have has : a * s ≤ (4 - s) * s := mul_le_mul_of_nonneg_right (by linarith) hs0
      rcases le_total s 1 with hs1 | hs1
      · nlinarith [mul_nonneg (sub_nonneg.2 hs1) (show 0 ≤ 3 - s by linarith)]
      · nlinarith [mul_nonneg (sub_nonneg.2 hs1) hs0]
  · unfold MWG.MarketPower.capProfit
    have hs0 : 0 ≤ MWG.MarketPower.capSales ex84Demand 0 Kj a b :=
      MWG.MarketPower.capSales_nonneg hD le_rfl
    have hsle := (ex84_sales_le (qi := 0) (a := a) (b := b) hj).trans (min_le_left _ _)
    rw [le_antisymm hsle hs0]; ring
  · have := side K₂ K₁ h2 h2' h1 h1' p
    rwa [add_comm K₂ K₁] at this

theorem sdKb_sixteenth : sdKb (1 / 16) = 1 / 2 := by
  unfold sdKb
  rw [show (1 : ℝ) / 16 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- Consumer surplus at total capacity `K` with demand `p = 4 − q`:
`∫₀^K (4 − x) dx − (4 − K)K = K²/2` (Tirole, Answer 8.4(ii), p. 353). -/
theorem ex84_consumer_surplus (K : ℝ) : (∫ x in (0 : ℝ)..K, (4 - x)) - (4 - K) * K = K ^ 2 / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

/-- Welfare in Exercise 8.4(ii): consumer surplus `(K₁ + K₂)²/2` plus the domestic firm's
profit (entry cost `f`). -/
noncomputable def ex84Welfare (f K₁ K₂ : ℝ) : ℝ := (K₁ + K₂) ^ 2 / 2 + sdEntrant f K₁ K₂

/-- **Exercise 8.4(ii)** (Tirole, p. 319; Answer pp. 353–354). By (i) the reduced-form profits
are `Kᵢ(1 − K₁ − K₂)`; the domestic firm (2) has entry cost `f = 1/16`. No protection
(sequential game): `K₁ᵇ = 1/2` is the monopoly capital and the unique subgame-perfect
equilibrium has the foreign firm install `1/2` and the domestic firm stay out (it is indifferent;
it must stay out in equilibrium); welfare `W₁ = 1/8`. Limited protection (simultaneous game):
`K₁ = K₂ = 1/3` is an equilibrium with welfare `W₂ = 2/9 + (1/9 − 1/16) = 13/48 ≈ 0.271 > W₁`;
it raises the domestic profit (`0 → 7/144`) at the foreign firm's expense (`1/4 → 1/9`). -/
theorem exercise_8_4_ii :
    (∀ K₁ K₂ : ℝ, 0 ≤ K₁ → K₁ ≤ 1 → 0 ≤ K₂ → K₂ ≤ 1 →
      MWG.MarketPower.capProfit ex84Demand 0 K₁ K₂ (4 - (K₁ + K₂)) (4 - (K₁ + K₂)) - 3 * K₁ =
        sdProfit K₁ K₂) ∧
    sdKb (1 / 16) = 1 / 2 ∧
    IsStackelbergSPE sdP₁ (sdP₂ (1 / 16)) ⟨1 / 2, by norm_num⟩ (sdFollower (1 / 16)) ∧
    (∀ (k₁ : SDCap) (s₂ : SDCap → SDCap), IsStackelbergSPE sdP₁ (sdP₂ (1 / 16)) k₁ s₂ →
      k₁.1 = 1 / 2 ∧ (s₂ k₁).1 = 0) ∧
    sdEntrant (1 / 16) (1 / 2) 0 = sdEntrant (1 / 16) (1 / 2) (1 / 4) ∧
    ex84Welfare (1 / 16) (1 / 2) 0 = 1 / 8 ∧
    ShortRunPriceCompetition.IsNashPair sdP₁ (fun a b => sdP₂ (1 / 16) b a)
      ⟨1 / 3, by norm_num⟩ ⟨1 / 3, by norm_num⟩ ∧
    ex84Welfare (1 / 16) (1 / 3) (1 / 3) = 13 / 48 ∧ (1 / 8 : ℝ) < 13 / 48 ∧
    (0.27 : ℝ) < 13 / 48 ∧ (13 / 48 : ℝ) < 0.271 ∧
    sdEntrant (1 / 16) (1 / 3) (1 / 3) = 7 / 144 ∧
    sdProfit (1 / 3) (1 / 3) < sdProfit (1 / 2) 0 := by
  have h3 : sdEntrant (1 / 16) (1 / 3) (1 / 3) = 7 / 144 := by
    rw [sdEntrant_of_ne (by norm_num)]; norm_num
  refine ⟨fun K₁ K₂ h1 h1' h2 h2' => (exercise_8_4_i.2.2.2.2 K₁ K₂ h1 h1' h2 h2').2.2,
    sdKb_sixteenth, sd_spe_blockade le_rfl, fun k₁ s₂ h => ?_,
    by rw [sdEntrant_zero, sdEntrant_of_ne (by norm_num)]; norm_num,
    by unfold ex84Welfare; rw [sdEntrant_zero]; norm_num,
    (footnote_8_26 (by norm_num) _ _).2 (Or.inl ⟨rfl, rfl, by norm_num⟩),
    by unfold ex84Welfare; rw [h3]; norm_num, by norm_num, by norm_num, by norm_num, h3,
    by unfold sdProfit; norm_num⟩
  have := sd_spe_deter_unique (by linarith [sdThr_lt]) le_rfl h
  rwa [sdKb_sixteenth] at this

/-- **Exercise 8.4(ii)**, multiplicity (Tirole, Answer p. 353; footnote 26). At the knife-edge
`f = 1/16` the simultaneous ("limited protection") game has exactly two equilibria,
`(1/3, 1/3)` and `(1/2, 0)`; at the second, welfare is `1/8 = W₁`, so limited protection raises
welfare only at the Cournot equilibrium the Answer selects. -/
theorem exercise_8_4_ii_multiplicity :
    (∀ k₁ k₂ : SDCap,
      ShortRunPriceCompetition.IsNashPair sdP₁ (fun a b => sdP₂ (1 / 16) b a) k₁ k₂ ↔
        (k₁.1 = 1 / 3 ∧ k₂.1 = 1 / 3) ∨ (k₁.1 = 1 / 2 ∧ k₂.1 = 0)) ∧
    ex84Welfare (1 / 16) (1 / 2) 0 = 1 / 8 := by
  refine ⟨fun k₁ k₂ => ?_, by unfold ex84Welfare; rw [sdEntrant_zero]; norm_num⟩
  rw [footnote_8_26 (by norm_num)]
  constructor
  · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2, by norm_num⟩
    · exact Or.inr ⟨h1, h2, le_rfl⟩

/-- **Exercise 8.4(ii)**, full protection (Tirole, Answer p. 354). A domestic monopoly (entry
cost `1/16`) installs `K₂ = 1/2`, its unique optimum, earning `1/4 − 1/16 = 3/16`; consumer
surplus falls to `1/8 < 2/9` but welfare rises to `W₃ = 5/16 = 0.3125 > 13/48`. -/
theorem exercise_8_4_ii_full :
    (∀ K₂ : ℝ, 0 ≤ K₂ → sdEntrant (1 / 16) 0 K₂ ≤ sdEntrant (1 / 16) 0 (1 / 2)) ∧
    (∀ K₂ : ℝ, 0 ≤ K₂ → sdEntrant (1 / 16) 0 (1 / 2) ≤ sdEntrant (1 / 16) 0 K₂ → K₂ = 1 / 2) ∧
    sdEntrant (1 / 16) 0 (1 / 2) = 3 / 16 ∧ (1 / 2 : ℝ) ^ 2 / 2 < (1 / 3 + 1 / 3) ^ 2 / 2 ∧
    ex84Welfare (1 / 16) 0 (1 / 2) = 5 / 16 ∧ (5 / 16 : ℝ) = 0.3125 ∧ (13 / 48 : ℝ) < 5 / 16 := by
  have hKb : (0 : ℝ) < sdKb (1 / 16) := by rw [sdKb_sixteenth]; norm_num
  have hR : sdR2 (1 / 16) 0 = 1 / 2 := by rw [sdR2_of_lt hKb]; norm_num
  have hv : sdEntrant (1 / 16) 0 (1 / 2) = 3 / 16 := by
    rw [sdEntrant_of_ne (by norm_num)]; norm_num
  refine ⟨fun K₂ h => ?_, fun K₂ _ h => ?_, hv, by norm_num,
    by unfold ex84Welfare; rw [hv]; norm_num, by norm_num, by norm_num⟩
  · have := sd_entrant_br (f := 1 / 16) (by norm_num) 0 h
    rwa [hR] at this
  · have := sd_entrant_br_unique_lt (f := 1 / 16) (K₂ := K₂) (by norm_num) hKb (by rwa [hR])
    rw [this]; norm_num

end TIO.EntryAccommodationExit
