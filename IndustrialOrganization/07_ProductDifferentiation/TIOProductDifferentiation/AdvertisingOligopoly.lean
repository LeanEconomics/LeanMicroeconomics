/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOProductDifferentiation.LinearCity
import TIOProductDifferentiation.InformativeAdvertising
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Informative advertising in oligopoly: Grossman-Shapiro

Tirole, *The Theory of Industrial Organization*, §7.3.2.2-§7.4, pp. 292-295.

The linear city of §7.1 (`LinearCity`): firms at `0` and `1`, consumers uniform on `[0, 1]`,
gross surplus `s̄`, linear transport cost `t`, unit cost `c`. A consumer can buy from firm `i`
only if he receives one of its ads; firm `i` reaches the fraction `Φᵢ` of consumers, independently
of location and of the rival's ads, at cost `aΦᵢ²/2`.

* `gsTurf`, `gsCommon`, `gsDemand`, `gsProfit`: the demand of a firm (its turf, reached by it
  only, plus its share of the common, fully informed, market, with finite `s̄`) and the profit
  game in `(pᵢ, Φᵢ) ∈ ℝ × [0, 1]`. `gs_turf₁`, `gs_turf₂`, `gs_common₁`, `gs_common₂` derive these
  demands from the measure-theoretic demands of `LinearCity`.
* `claim_7_3_g`: `D₁ = Φ₁[(1 − Φ₂) + Φ₂(p₂ − p₁ + t)/2t]` when `|p₂ − p₁| ≤ t` and the turf buys.
* `claim_7_3_h`: the elasticity at a symmetric point is `Φp/((2 − Φ)t)`, increasing in `Φ`.
* `claim_7_3_i`, `eq_7_13`, `eq_7_14`: the first-order conditions.
* `claim_7_3_j`, `eq_7_15`, `eq_7_16`, `eq_7_17`: the symmetric solution of the first-order
  conditions; `claim_7_3_j_nash`: it is a Nash equilibrium of the game, given `a ≥ t/2`,
  `s̄ ≥ c + t + √(2at)` (the turf buys) and `(1 − Φ^c)(s̄ − c − t) ≤ aΦ^c` (serving the turf alone
  does not pay); `claim_7_3_j_instance`.
* `footnote_7_27`: for `a ≤ t/2` the full-information configuration `p = c + t`, `Φ = 1` is an
  equilibrium; for `a < t/2` the formula (7.16) exceeds `1`; for `s̄ > c + 2t` the competitive
  equilibrium exists for all `a` close enough to `t/2`; `footnote_7_27_large_sbar`: for large
  `s̄` the profile (7.15)-(7.16) is not an equilibrium.
* `claim_7_3_k` (`_price`, `_not_as_rapidly`, `_absolute_false`, `_adv`, `_profit`, `_direct`):
  comparative statics; `footnote_7_28`: a small advertising tax helps the firms, a prohibition
  hurts them. `claim_7_3_m`: the stylized-fact correlations.
* `footnote_7_29`, `footnote_7_29_avg`: the welfare optimum `Φ*`; `claim_7_3_l`: `Φ^c > Φ*` near
  `a = t/2`, `Φ^c < Φ*` for small `(λa, λt)`; `claim_7_3_l_instances`: both cases at genuine
  equilibria; `claim_7_3_l_stealing`: the business-stealing transport savings.

Departures (see `docs/corrections.md`): independence of the two firms' ads; the equilibrium
needs explicit conditions on `s̄` (the "competitive case" of footnote 27 depends on `s̄`, not
only on `a`); "not as rapidly" is proved in proportional terms (the absolute version fails
for `a > 2t`).
-/

namespace TIO.ProductDifferentiation

open MeasureTheory Filter Topology TIO.ShortRunPriceCompetition

/-! ### The model (p. 292) -/

/-- Turf demand: the consumers of `[0, 1]` reached by the firm only who buy at price `p`, i.e.
those within distance `(s̄ − p)/t` of the firm. -/
noncomputable def gsTurf (t sbar p : ℝ) : ℝ := clamp01 ((sbar - p) / t)

/-- Common demand: the fully informed consumers who buy from the firm at price `p` against the
rival's `q`. -/
noncomputable def gsCommon (t sbar p q : ℝ) : ℝ :=
  clamp01 (min ((q - p + t) / (2 * t)) ((sbar - p) / t))

/-- Demand of a firm reaching `Φ` with price `p` against a rival reaching `Ψ` with price `q`,
ads being independent: `Φ[(1 − Ψ)·turf + Ψ·common]`. -/
noncomputable def gsDemand (t sbar Φ Ψ p q : ℝ) : ℝ :=
  Φ * ((1 - Ψ) * gsTurf t sbar p + Ψ * gsCommon t sbar p q)

/-- Profit in the game where each firm chooses `(pᵢ, Φᵢ) ∈ ℝ × [0, 1]` (Tirole, p. 293), with
advertising cost `aΦᵢ²/2`. -/
noncomputable def gsProfit (t c a sbar : ℝ) (own rival : ℝ × Set.Icc (0 : ℝ) 1) : ℝ :=
  gsDemand t sbar own.2 rival.2 own.1 rival.1 * (own.1 - c) - a * (own.2 : ℝ) ^ 2 / 2

/-- Firm 1's turf demand derived from the linear city: consumers with `p + tx ≤ s̄`. -/
theorem gs_turf₁ {t sbar p : ℝ} (ht : 0 < t) :
    volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ linCost t p 0 x ≤ sbar} = gsTurf t sbar p := by
  rw [lc_set_congr (Q := fun x => x ≤ (sbar - p) / t), lc_vol_le]
  · rfl
  intro x hx
  unfold linCost
  rw [sub_zero, abs_of_nonneg hx.1, le_div_iff₀ ht]
  constructor <;> intro h <;> linarith

/-- Firm 2's turf demand derived from the linear city: consumers with `p + t(1 − x) ≤ s̄`. -/
theorem gs_turf₂ {t sbar p : ℝ} (ht : 0 < t) :
    volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ linCost t p 1 x ≤ sbar} = gsTurf t sbar p := by
  rw [lc_set_congr (Q := fun x => 1 - (sbar - p) / t ≤ x), lc_vol_ge, sub_sub_cancel]
  · rfl
  intro x hx
  unfold linCost
  rw [abs_of_nonpos (by linarith [hx.2]), sub_le_comm, le_div_iff₀ ht]
  constructor <;> intro h <;> linarith

/-- Firm 1's common demand derived from the linear city (`cityDemand`). -/
theorem gs_common₁ {t sbar p q : ℝ} (ht : 0 < t) :
    cityDemand sbar (linCost t p 0) (linCost t q 1) = gsCommon t sbar p q := by
  unfold cityDemand
  rw [lc_set_congr (Q := fun x => x ≤ min ((q - p + t) / (2 * t)) ((sbar - p) / t)), lc_vol_le]
  · rfl
  intro x hx
  unfold linCost
  rw [sub_zero, abs_of_nonneg hx.1, abs_of_nonpos (by linarith [hx.2]), le_min_iff,
    le_div_iff₀ (by positivity), le_div_iff₀ ht]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Firm 2's common demand derived from the linear city (`cityDemand`). -/
theorem gs_common₂ {t sbar p q : ℝ} (ht : 0 < t) :
    cityDemand sbar (linCost t q 1) (linCost t p 0) = gsCommon t sbar q p := by
  unfold cityDemand
  rw [lc_set_congr
    (Q := fun x => max (1 - (p - q + t) / (2 * t)) (1 - (sbar - q) / t) ≤ x), lc_vol_ge]
  · unfold gsCommon
    congr 1
    rcases le_total ((p - q + t) / (2 * t)) ((sbar - q) / t) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  intro x hx
  unfold linCost
  rw [sub_zero, abs_of_nonneg hx.1, abs_of_nonpos (by linarith [hx.2]), max_le_iff, sub_le_comm,
    sub_le_comm (b := (sbar - q) / t), le_div_iff₀ (by positivity), le_div_iff₀ ht]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The game's demands are those of the linear city with independent ads, for both firms. -/
theorem gs_demand_eq {t sbar Φ₁ Φ₂ p₁ p₂ : ℝ} (ht : 0 < t) :
    Φ₁ * ((1 - Φ₂) * volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ linCost t p₁ 0 x ≤ sbar} +
        Φ₂ * cityDemand sbar (linCost t p₁ 0) (linCost t p₂ 1)) = gsDemand t sbar Φ₁ Φ₂ p₁ p₂ ∧
      Φ₂ * ((1 - Φ₁) * volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ linCost t p₂ 1 x ≤ sbar} +
        Φ₁ * cityDemand sbar (linCost t p₂ 1) (linCost t p₁ 0)) =
        gsDemand t sbar Φ₂ Φ₁ p₂ p₁ := by
  rw [gs_turf₁ ht, gs_common₁ ht, gs_turf₂ ht, gs_common₂ ht]
  exact ⟨rfl, rfl⟩

/-- **Model, advertising technology** (Tirole, §7.3.2.2, p. 292). Butters' technology
`A(Φ) = c' ln(1/(1 − Φ))` has `A' = c'/(1 − Φ) > 0` and `A'' = c'/(1 − Φ)² > 0` on `Φ < 1`;
the quadratic technology `aΦ²/2` has maximal expenditure `a/2` on `[0, 1]`. -/
theorem gs_technology {c' a Φ : ℝ} (hc' : 0 < c') (hΦ : Φ < 1) (ha : 0 ≤ a) :
    HasDerivAt (buttersCostPerConsumer c') (c' / (1 - Φ)) Φ ∧ 0 < c' / (1 - Φ) ∧
      HasDerivAt (fun y => c' / (1 - y)) (c' / (1 - Φ) ^ 2) Φ ∧ 0 < c' / (1 - Φ) ^ 2 ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, a * y ^ 2 / 2 ≤ a / 2 := by
  have hu : 0 < 1 - Φ := by linarith
  have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) Φ := by
    simpa using (hasDerivAt_id Φ).const_sub 1
  refine ⟨?_, div_pos hc' hu, ?_, by positivity, fun y hy => ?_⟩
  · have e : buttersCostPerConsumer c' = fun y => -(c' * Real.log (1 - y)) := by
      funext y; unfold buttersCostPerConsumer; rw [one_div, Real.log_inv]; ring
    rw [e]
    convert ((h1.log hu.ne').const_mul c').neg using 1
    field_simp
  · convert (h1.inv hu.ne').const_mul c' using 1
    · funext y; simp [div_eq_mul_inv]
    · field_simp
  · have : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    nlinarith

/-! ### Demand and elasticity (pp. 292-293) -/

/-- **Claim** (Tirole, §7.3.2.2, pp. 292-293). Firm 1's potential demand has size `Φ₁`; the
fraction `1 − Φ₂` of it is its turf and the fraction `Φ₂` is fully informed. When the turf buys
(`p₁ + t ≤ s̄`) and `|p₂ − p₁| ≤ t`, firm 1's demand (derived from the linear city) is
`D₁ = Φ₁[(1 − Φ₂) + Φ₂(p₂ − p₁ + t)/2t]`. -/
theorem claim_7_3_g {t sbar Φ₁ Φ₂ p₁ p₂ : ℝ} (ht : 0 < t) (h₁ : p₂ - p₁ ≤ t)
    (h₂ : p₁ - p₂ ≤ t) (hs : p₁ + t ≤ sbar) :
    Φ₁ * ((1 - Φ₂) * volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ linCost t p₁ 0 x ≤ sbar} +
        Φ₂ * cityDemand sbar (linCost t p₁ 0) (linCost t p₂ 1)) =
      Φ₁ * ((1 - Φ₂) + Φ₂ * ((p₂ - p₁ + t) / (2 * t))) := by
  rw [(gs_demand_eq ht).1, gsDemand, gsTurf, gsCommon]
  have hT : 1 ≤ (sbar - p₁) / t := by rw [le_div_iff₀ ht]; linarith
  have hx1 : (p₂ - p₁ + t) / (2 * t) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hx0 : 0 ≤ (p₂ - p₁ + t) / (2 * t) := div_nonneg (by linarith) (by positivity)
  rw [clamp01_of_one_le hT, min_eq_left (hx1.trans hT), clamp01_of_mem hx0 hx1, mul_one]

theorem gs_half {t : ℝ} (ht : 0 < t) (q : ℝ) : (q - q + t) / (2 * t) = 1 / 2 := by
  rw [sub_self, zero_add, mul_comm, ← div_div, div_self ht.ne']

/-- Firm 1's demand in the region of `claim_7_3_g`. -/
noncomputable def gsDemandInt (t Φ₁ Φ₂ p₁ p₂ : ℝ) : ℝ :=
  Φ₁ * ((1 - Φ₂) + Φ₂ * ((p₂ - p₁ + t) / (2 * t)))

/-- **Claim** (Tirole, §7.3.2.2, p. 293). `∂D₁/∂p₁ = −Φ₁Φ₂/2t`; at `p₁ = p₂ = p`,
`Φ₁ = Φ₂ = Φ ∈ (0, 1]` the elasticity is `ε₁ = −(∂D₁/∂p₁)/(D₁/p₁) = Φp/((2 − Φ)t)`, which is
strictly increasing in `Φ` on `[0, 1]` (for `p > 0`), hence increasing with advertising. -/
theorem claim_7_3_h {t : ℝ} (ht : 0 < t) :
    (∀ Φ₁ Φ₂ p₁ p₂ : ℝ,
      HasDerivAt (fun y => gsDemandInt t Φ₁ Φ₂ y p₂) (-(Φ₁ * Φ₂) / (2 * t)) p₁) ∧
    (∀ Φ p : ℝ, 0 < Φ → Φ ≤ 1 → p ≠ 0 →
      -(-(Φ * Φ) / (2 * t)) / (gsDemandInt t Φ Φ p p / p) = Φ * p / ((2 - Φ) * t)) ∧
    ∀ p : ℝ, 0 < p → StrictMonoOn (fun Φ => Φ * p / ((2 - Φ) * t)) (Set.Icc 0 1) := by
  refine ⟨fun Φ₁ Φ₂ p₁ p₂ => ?_, fun Φ p hΦ hΦ1 hp => ?_, fun p hp Φ hΦ Φ' hΦ' hlt => ?_⟩
  · have h := ((hasDerivAt_id p₁).const_mul (-(Φ₁ * Φ₂) / (2 * t))).const_add
      (Φ₁ * ((1 - Φ₂) + Φ₂ * ((p₂ + t) / (2 * t))))
    convert h using 1
    · funext y; unfold gsDemandInt; simp only [id]; field_simp; ring
    · ring
  · have h2 : 0 < 2 - Φ := by linarith
    have hD : gsDemandInt t Φ Φ p p = Φ * (2 - Φ) / 2 := by
      unfold gsDemandInt; rw [gs_half ht]; ring
    rw [hD]
    field_simp
  · simp only
    have h1 : 0 < (2 - Φ) * t := mul_pos (by linarith [hΦ.2]) ht
    have h2 : 0 < (2 - Φ') * t := mul_pos (by linarith [hΦ'.2]) ht
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith [mul_pos hp ht]

/-! ### First-order conditions (p. 293) -/

/-- Firm 1's profit in the region of `claim_7_3_g`, with quadratic advertising cost. -/
noncomputable def gsProfitInt (t c a Φ₁ Φ₂ p₁ p₂ : ℝ) : ℝ :=
  gsDemandInt t Φ₁ Φ₂ p₁ p₂ * (p₁ - c) - a * Φ₁ ^ 2 / 2

/-- **Claim** (Tirole, §7.3.2.2, p. 293). The partial derivatives of firm 1's objective
`Φ₁[(1 − Φ₂) + Φ₂(p₂ − p₁ + t)/2t](p₁ − c) − aΦ₁²/2` in `p₁` and in `Φ₁`. -/
theorem claim_7_3_i {t c a Φ₁ Φ₂ p₁ p₂ : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y => gsProfitInt t c a Φ₁ Φ₂ y p₂)
        (gsDemandInt t Φ₁ Φ₂ p₁ p₂ - Φ₁ * Φ₂ * (p₁ - c) / (2 * t)) p₁ ∧
      HasDerivAt (fun y => gsProfitInt t c a y Φ₂ p₁ p₂)
        (((1 - Φ₂) + Φ₂ * ((p₂ - p₁ + t) / (2 * t))) * (p₁ - c) - a * Φ₁) Φ₁ := by
  refine ⟨?_, ?_⟩
  · have hD := (claim_7_3_h ht).1 Φ₁ Φ₂ p₁ p₂
    have h := (hD.mul ((hasDerivAt_id p₁).sub_const c)).sub_const (a * Φ₁ ^ 2 / 2)
    convert h using 1
    · funext y; unfold gsProfitInt; simp only [Pi.mul_apply, id]
    · simp only [id]; ring
  · have h := ((hasDerivAt_id Φ₁).mul_const
      (((1 - Φ₂) + Φ₂ * ((p₂ - p₁ + t) / (2 * t))) * (p₁ - c))).sub
      (((hasDerivAt_id Φ₁).mul (hasDerivAt_id Φ₁)).const_mul a |>.div_const 2)
    convert h using 1
    · funext y; unfold gsProfitInt gsDemandInt; simp only [Pi.sub_apply, Pi.mul_apply, id]; ring
    · simp only [id]; ring

/-- **Equation (7.13)** (Tirole, §7.3.2.2, p. 293). For `Φ₁, Φ₂ > 0` the price first-order
condition holds iff `p₁ = (p₂ + t + c)/2 + ((1 − Φ₂)/Φ₂)t`; this pricing policy does not
depend on the firm's own advertising level `Φ₁`. -/
theorem eq_7_13 {t c Φ₁ Φ₂ p₁ p₂ : ℝ} (ht : 0 < t) (hΦ₁ : 0 < Φ₁) (hΦ₂ : 0 < Φ₂) :
    gsDemandInt t Φ₁ Φ₂ p₁ p₂ - Φ₁ * Φ₂ * (p₁ - c) / (2 * t) = 0 ↔
      p₁ = (p₂ + t + c) / 2 + (1 - Φ₂) / Φ₂ * t := by
  unfold gsDemandInt
  have key : Φ₁ * ((1 - Φ₂) + Φ₂ * ((p₂ - p₁ + t) / (2 * t))) - Φ₁ * Φ₂ * (p₁ - c) / (2 * t) =
      Φ₁ * Φ₂ / t * ((p₂ + t + c) / 2 + (1 - Φ₂) / Φ₂ * t - p₁) := by
    field_simp; ring
  rw [key, mul_eq_zero, sub_eq_zero, eq_comm]
  have : Φ₁ * Φ₂ / t ≠ 0 := by positivity
  tauto

/-- **Equation (7.14)** (Tirole, §7.3.2.2, p. 293). For `a > 0` the advertising first-order
condition holds iff `Φ₁ = (1/a)(p₁ − c)[1 − Φ₂ + Φ₂(p₂ − p₁ + t)/2t]`: the marginal cost `aΦ₁`
equals the margin times the probability of sale. -/
theorem eq_7_14 {t c a Φ₁ Φ₂ p₁ p₂ : ℝ} (ha : 0 < a) :
    ((1 - Φ₂) + Φ₂ * ((p₂ - p₁ + t) / (2 * t))) * (p₁ - c) - a * Φ₁ = 0 ↔
      Φ₁ = 1 / a * (p₁ - c) * (1 - Φ₂ + Φ₂ * ((p₂ - p₁ + t) / (2 * t))) := by
  constructor
  · intro h
    have e : 1 / a * (p₁ - c) * (1 - Φ₂ + Φ₂ * ((p₂ - p₁ + t) / (2 * t))) =
        ((1 - Φ₂ + Φ₂ * ((p₂ - p₁ + t) / (2 * t))) * (p₁ - c)) / a := by ring
    rw [e, eq_div_iff ha.ne']
    linarith
  · intro h; rw [h]; field_simp; ring

/-! ### The symmetric equilibrium (p. 293) -/

/-- `Φ^c = 2/(1 + √(2a/t))`, (7.16). -/
noncomputable def gsPhiC (a t : ℝ) : ℝ := 2 / (1 + Real.sqrt (2 * a / t))

/-- `p^c = c + √(2at)`, (7.15). -/
noncomputable def gsPriceC (c a t : ℝ) : ℝ := c + Real.sqrt (2 * a * t)

/-- `Π^c = 2a/(1 + √(2a/t))²`, (7.17). -/
noncomputable def gsProfitC (a t : ℝ) : ℝ := 2 * a / (1 + Real.sqrt (2 * a / t)) ^ 2

theorem gs_sqrt_sq {a t : ℝ} (ht : 0 < t) (ha : 0 ≤ a) : Real.sqrt (2 * a / t) ^ 2 = 2 * a / t :=
  Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two ha) ht.le)

theorem gs_sqrt_mul {a t : ℝ} (ht : 0 < t) :
    Real.sqrt (2 * a * t) = t * Real.sqrt (2 * a / t) := by
  have : 2 * a * t = t ^ 2 * (2 * a / t) := by field_simp
  rw [this, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]

/-- **Equation (7.15)** (Tirole, §7.3.2.2, p. 293). `p^c = c + t(2 − Φ^c)/Φ^c = c + √(2at)`. -/
theorem eq_7_15 {c a t : ℝ} (ht : 0 < t) :
    gsPriceC c a t = c + t * (2 - gsPhiC a t) / gsPhiC a t := by
  unfold gsPriceC gsPhiC
  rw [gs_sqrt_mul ht]
  have : 0 < 1 + Real.sqrt (2 * a / t) := by positivity
  field_simp
  ring

/-- **Equation (7.16)** (Tirole, §7.3.2.2, p. 293). `Φ^c = 2/(1 + √(2a/t))` lies in `(0, 1]`
exactly when `a ≥ t/2` (and in `(0, 1)` when `a > t/2`). -/
theorem eq_7_16 {a t : ℝ} (ht : 0 < t) :
    0 < gsPhiC a t ∧ (gsPhiC a t ≤ 1 ↔ t / 2 ≤ a) ∧ (gsPhiC a t < 1 ↔ t / 2 < a) := by
  unfold gsPhiC
  have hu := Real.sqrt_nonneg (2 * a / t)
  have hpos : 0 < 1 + Real.sqrt (2 * a / t) := by positivity
  have e1 : 1 ≤ Real.sqrt (2 * a / t) ↔ t / 2 ≤ a := by
    rw [Real.one_le_sqrt, le_div_iff₀ ht]; constructor <;> intro h <;> linarith
  have e2 : 1 < Real.sqrt (2 * a / t) ↔ t / 2 < a := by
    rw [Real.lt_sqrt zero_le_one, one_pow, lt_div_iff₀ ht]
    constructor <;> intro h <;> linarith
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_one hpos, ← e1]; constructor <;> intro h <;> linarith
  · rw [div_lt_one hpos, ← e2]; constructor <;> intro h <;> linarith

/-- **Claim** (Tirole, §7.3.2.2, p. 293). Solving (7.13) and (7.14) at a symmetric profile
`(p, Φ)`, `Φ ∈ (0, 1]`: both first-order conditions hold iff `p = p^c = c + √(2at)` and
`Φ = Φ^c = 2/(1 + √(2a/t))`. -/
theorem claim_7_3_j {t c a p Φ : ℝ} (ht : 0 < t) (ha : 0 < a) (hΦ : 0 < Φ) (hΦ1 : Φ ≤ 1) :
    (gsDemandInt t Φ Φ p p - Φ * Φ * (p - c) / (2 * t) = 0 ∧
      ((1 - Φ) + Φ * ((p - p + t) / (2 * t))) * (p - c) - a * Φ = 0) ↔
      p = gsPriceC c a t ∧ Φ = gsPhiC a t := by
  rw [eq_7_13 ht hΦ hΦ]
  set u := Real.sqrt (2 * a / t) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 2 * a / t := gs_sqrt_sq ht ha.le
  have hau : 2 * a = t * u ^ 2 := by rw [hu2]; field_simp
  have hpc : gsPriceC c a t = c + t * u := by rw [gsPriceC, gs_sqrt_mul ht]
  have hpos : 0 < 1 + u := by positivity
  rw [hpc, gsPhiC, ← hu, gs_half ht]
  constructor
  · rintro ⟨h1, h2⟩
    have e : (1 - Φ) / Φ * t * Φ = (1 - Φ) * t := by field_simp
    have em : (p - c) * Φ = t * (2 - Φ) := by linear_combination 2 * Φ * h1 + 2 * e
    have h3 : 2 * a * Φ ^ 2 = t * (2 - Φ) ^ 2 := by
      linear_combination (-2 * Φ) * h2 + (2 - Φ) * em
    have h4 : (Φ * u) ^ 2 = (2 - Φ) ^ 2 := by
      rw [mul_pow, hu2]; field_simp; linarith [h3]
    have h5 : Φ * u = 2 - Φ := (pow_left_inj₀ (by positivity) (by linarith) two_ne_zero).1 h4
    have hΦe : Φ = 2 / (1 + u) := by rw [eq_div_iff hpos.ne']; linarith
    refine ⟨?_, hΦe⟩
    have : (p - c) * Φ = t * u * Φ := by rw [em]; linear_combination (-t) * h5
    have := mul_right_cancel₀ hΦ.ne' this
    linarith
  · rintro ⟨hp, hΦe⟩
    have hΦu : Φ * (1 + u) = 2 := by rw [hΦe]; field_simp
    have h5 : Φ * u = 2 - Φ := by linarith
    refine ⟨?_, ?_⟩
    · have : (1 - Φ) / Φ = (u - 1) / 2 := by
        rw [div_eq_iff hΦ.ne']; linear_combination (-1 / 2) * h5
      rw [this, hp]; ring
    · rw [hp]
      linear_combination (-Φ / 2) * hau + (-(t * u) / 2) * hΦu

/-- **Equation (7.17)** (Tirole, §7.3.2.2, p. 293). At the symmetric solution each firm earns
`Π¹ = Π² = 2a/(1 + √(2a/t))²` (net of its advertising cost), which equals `a(Φ^c)²/2`. -/
theorem eq_7_17 {c a t : ℝ} (ht : 0 < t) (ha : 0 ≤ a) :
    gsProfitInt t c a (gsPhiC a t) (gsPhiC a t) (gsPriceC c a t) (gsPriceC c a t) =
      gsProfitC a t ∧ gsProfitC a t = a * gsPhiC a t ^ 2 / 2 := by
  set u := Real.sqrt (2 * a / t) with hu
  have hu2 : u ^ 2 = 2 * a / t := gs_sqrt_sq ht ha
  have hau : 2 * a = t * u ^ 2 := by rw [hu2]; field_simp
  have hpos : 0 < 1 + u := by positivity
  have hpc : gsPriceC c a t = c + t * u := by rw [gsPriceC, gs_sqrt_mul ht]
  have hΦe : gsPhiC a t = 2 / (1 + u) := rfl
  have hΦu : gsPhiC a t * (1 + u) = 2 := by rw [hΦe]; field_simp
  have h2 : gsProfitC a t = a * gsPhiC a t ^ 2 / 2 := by
    unfold gsProfitC; rw [← hu, hΦe]; field_simp
  refine ⟨?_, h2⟩
  rw [h2]
  unfold gsProfitInt gsDemandInt
  rw [gs_half ht, hpc]
  linear_combination gsPhiC a t * (-gsPhiC a t / 2) * hau +
    gsPhiC a t * (-(t * u) / 2) * hΦu

/-! ### Global equilibrium of the game -/

/-- The turf bound: if `s̄ − c ≥ 2t`, serving the turf alone at any price `p` yields margin
times turf demand at most `s̄ − c − t`. -/
theorem gs_turf_bound {t c sbar : ℝ} (ht : 0 < t) (hs : 2 * t ≤ sbar - c) (p : ℝ) :
    (p - c) * gsTurf t sbar p ≤ sbar - c - t := by
  unfold gsTurf
  have hT0 := clamp01_nonneg ((sbar - p) / t)
  have hT1 := clamp01_le_one ((sbar - p) / t)
  rcases le_or_gt p (sbar - t) with h | h
  · rcases le_or_gt c p with h' | h'
    · nlinarith
    · nlinarith
  · rcases le_or_gt p sbar with h' | h'
    · have hm0 : 0 ≤ (sbar - p) / t := div_nonneg (by linarith) ht.le
      have hm1 : (sbar - p) / t ≤ 1 := by rw [div_le_one ht]; linarith
      rw [clamp01_of_mem hm0 hm1, ← mul_div_assoc, div_le_iff₀ ht]
      nlinarith
    · rw [clamp01_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le)]
      linarith

theorem gs_clamp_min_le {x y : ℝ} (hx : 0 ≤ x) : clamp01 (min x y) ≤ x := by
  rcases le_or_gt (min x y) 0 with h | h
  · rw [clamp01_of_nonpos h]; exact hx
  · unfold clamp01
    exact max_le ((min_le_right _ _).trans (min_le_left _ _)) hx

/-- **Best response** (Tirole, §7.3.2.2, p. 293). Against a rival at `(p, Φ)` with
`0 < Φ ≤ 1`, the same `(p, Φ)` is a global best response in `ℝ × [0, 1]` if the price satisfies
the symmetric (7.13), `p − c = t(2 − Φ)/Φ`; the turf buys (`p + t ≤ s̄`); serving the turf alone
does not pay, `(1 − Φ)(s̄ − c − t) ≤ R*` with `R* = (p − c)(1 − Φ/2)`; and `Φ` is the optimal
reach given `R*`: `aΦ = R*`, or `Φ = 1` and `a ≤ R*`. -/
theorem gs_bestResp {t c a sbar p Φ : ℝ} (ht : 0 < t) (ha : 0 < a) (hΦ0 : 0 < Φ)
    (hmem : Φ ∈ Set.Icc (0 : ℝ) 1) (hp : p - c = t * (2 - Φ) / Φ) (hs : p + t ≤ sbar)
    (hturf : (1 - Φ) * (sbar - c - t) ≤ (p - c) * (1 - Φ / 2))
    (hadv : a * Φ = (p - c) * (1 - Φ / 2) ∨ (Φ = 1 ∧ a ≤ (p - c) * (1 - Φ / 2))) :
    IsBestResp (gsProfit t c a sbar) (p, ⟨Φ, hmem⟩) (p, ⟨Φ, hmem⟩) := by
  have hΦ1 := hmem.2
  have hpt : t ≤ p - c := by
    rw [hp, le_div_iff₀ hΦ0]; nlinarith
  set R := (p - c) * (1 - Φ / 2) with hR
  have hR0 : 0 ≤ R := mul_nonneg (by linarith) (by linarith)
  -- the candidate's profit
  have hT : gsTurf t sbar p = 1 := by
    unfold gsTurf; apply clamp01_of_one_le; rw [le_div_iff₀ ht]; linarith
  have hC : gsCommon t sbar p p = 1 / 2 := by
    unfold gsCommon
    have h1 : (p - p + t) / (2 * t) = 1 / 2 := gs_half ht p
    have h2 : 1 / 2 ≤ (sbar - p) / t := by rw [le_div_iff₀ ht]; linarith
    rw [h1, min_eq_left h2, clamp01_of_mem (by norm_num) (by norm_num)]
  have hcand : gsProfit t c a sbar (p, ⟨Φ, hmem⟩) (p, ⟨Φ, hmem⟩) = Φ * R - a * Φ ^ 2 / 2 := by
    unfold gsProfit gsDemand
    simp only
    rw [hT, hC, hR]
    ring
  rintro ⟨p₁, ⟨Φ₁, hΦ₁⟩⟩
  rw [hcand]
  unfold gsProfit gsDemand
  simp only
  set T := gsTurf t sbar p₁ with hTdef
  set C := gsCommon t sbar p₁ p with hCdef
  have hT0 : 0 ≤ T := clamp01_nonneg _
  have hT1 : T ≤ 1 := clamp01_le_one _
  have hC0 : 0 ≤ C := clamp01_nonneg _
  -- the revenue per unit of reach is at most R
  have hrev : ((1 - Φ) * T + Φ * C) * (p₁ - c) ≤ R := by
    have hb : 0 ≤ (1 - Φ) * T + Φ * C :=
      add_nonneg (mul_nonneg (by linarith) hT0) (mul_nonneg hΦ0.le hC0)
    rcases le_or_gt p₁ c with h | h
    · nlinarith
    rcases le_or_gt p₁ (p + t) with h' | h'
    · have hx0 : 0 ≤ (p - p₁ + t) / (2 * t) := div_nonneg (by linarith) (by positivity)
      have hCle : C ≤ (p - p₁ + t) / (2 * t) := gs_clamp_min_le hx0
      have hq : (p₁ - c) * ((1 - Φ) + Φ * ((p - p₁ + t) / (2 * t))) =
          R - Φ / (2 * t) * (p₁ - p) ^ 2 := by
        rw [hR]
        have hm : (p - c) * Φ = t * (2 - Φ) := by rw [hp]; field_simp
        field_simp
        nlinarith [hm]
      have hsq : 0 ≤ Φ / (2 * t) * (p₁ - p) ^ 2 := by positivity
      have hle : (1 - Φ) * T + Φ * C ≤ (1 - Φ) + Φ * ((p - p₁ + t) / (2 * t)) := by
        nlinarith
      nlinarith
    · have hC' : C = 0 := by
        rw [hCdef, gsCommon]
        apply clamp01_of_nonpos
        refine (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) ?_)
        positivity
      rw [hC', mul_zero, add_zero]
      have hb2 := gs_turf_bound ht (by linarith : 2 * t ≤ sbar - c) p₁
      rw [← hTdef] at hb2
      nlinarith
  -- the optimal reach
  have hΦ₁0 := hΦ₁.1
  have hΦ₁1 := hΦ₁.2
  have step : Φ₁ * ((1 - Φ) * T + Φ * C) * (p₁ - c) ≤ Φ₁ * R := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrev hΦ₁0
  rcases hadv with h | ⟨h1, h2⟩
  · nlinarith [sq_nonneg (Φ - Φ₁)]
  · subst h1
    nlinarith [mul_nonneg (sub_nonneg.2 hΦ₁1) (sub_nonneg.2 h2),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hΦ₁1) (sub_nonneg.2 hΦ₁1)) ha.le]

/-- `Φ^c ∈ [0, 1]` for `a ≥ t/2`. -/
theorem gs_phiC_mem {a t : ℝ} (ht : 0 < t) (ha : t / 2 ≤ a) : gsPhiC a t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(eq_7_16 (a := a) ht).1.le, ((eq_7_16 (a := a) ht).2.1).2 ha⟩

/-- **Claim, Nash equilibrium** (Tirole, §7.3.2.2, p. 293). For `a ≥ t/2` the symmetric profile
`(p^c, Φ^c)` of (7.15)-(7.16) is a Nash equilibrium of the game in which each firm chooses
`(pᵢ, Φᵢ) ∈ ℝ × [0, 1]` with the linear-city demands of `gsDemand` (global best responses),
provided the turf buys, `c + √(2at) + t ≤ s̄`, and a firm does not prefer to serve its turf
alone, `(1 − Φ^c)(s̄ − c − t) ≤ aΦ^c`. -/
theorem claim_7_3_j_nash {t c a sbar : ℝ} (ht : 0 < t) (ha : t / 2 ≤ a)
    (hs : gsPriceC c a t + t ≤ sbar) (hturf : (1 - gsPhiC a t) * (sbar - c - t) ≤ a * gsPhiC a t) :
    IsNashPair (gsProfit t c a sbar) (gsProfit t c a sbar)
      (gsPriceC c a t, ⟨gsPhiC a t, gs_phiC_mem ht ha⟩)
      (gsPriceC c a t, ⟨gsPhiC a t, gs_phiC_mem ht ha⟩) := by
  have ha0 : 0 < a := by linarith
  have hΦ0 := (eq_7_16 (a := a) ht).1
  have hΦ1 := (gs_phiC_mem ht ha).2
  have hfoc := (claim_7_3_j ht ha0 hΦ0 hΦ1 (c := c) (p := gsPriceC c a t)).2 ⟨rfl, rfl⟩
  have hp : gsPriceC c a t - c = t * (2 - gsPhiC a t) / gsPhiC a t := by
    rw [eq_7_15 (c := c) (a := a) ht]; ring
  have hR : a * gsPhiC a t = (gsPriceC c a t - c) * (1 - gsPhiC a t / 2) := by
    have h2 := hfoc.2
    rw [gs_half ht] at h2
    linarith
  have hbr := gs_bestResp (a := a) ht ha0 hΦ0 (gs_phiC_mem ht ha) hp hs (hR ▸ hturf)
    (Or.inl hR)
  exact (isNashPair_iff_bestResp _ _ _ _).2 ⟨hbr, hbr⟩

theorem gs_sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The values of `p^c`, `Φ^c` at `t = 1`, `a = 2`, `c = 0`: `p^c = 2`, `Φ^c = 2/3`. -/
theorem gs_instance_values : gsPriceC 0 2 1 = 2 ∧ gsPhiC 2 1 = 2 / 3 := by
  unfold gsPriceC gsPhiC
  norm_num [gs_sqrt_four]

/-- **Claim, instance** (Tirole, §7.3.2.2, p. 293). With `t = 1`, `a = 2`, `c = 0`, `s̄ = 5` the
hypotheses of `claim_7_3_j_nash` hold: `(p^c, Φ^c) = (2, 2/3)` is a Nash equilibrium. -/
theorem claim_7_3_j_instance :
    gsPriceC 0 2 1 + 1 ≤ 5 ∧ (1 - gsPhiC 2 1) * (5 - 0 - 1) ≤ 2 * gsPhiC 2 1 ∧
      IsNashPair (gsProfit 1 0 2 5) (gsProfit 1 0 2 5)
        (gsPriceC 0 2 1, ⟨gsPhiC 2 1, gs_phiC_mem one_pos (by norm_num)⟩)
        (gsPriceC 0 2 1, ⟨gsPhiC 2 1, gs_phiC_mem one_pos (by norm_num)⟩) := by
  obtain ⟨h1, h2⟩ := gs_instance_values
  have hs : gsPriceC 0 2 1 + 1 ≤ 5 := by rw [h1]; norm_num
  have ht : (1 - gsPhiC 2 1) * (5 - 0 - 1) ≤ 2 * gsPhiC 2 1 := by rw [h2]; norm_num
  exact ⟨hs, ht, claim_7_3_j_nash one_pos (by norm_num) hs ht⟩

/-! ### Footnote 27: the competitive case -/

/-- **Footnote 27** (Tirole, p. 292). (i) For `a ≤ t/2` the full-information configuration of
§7.1, `p = c + t` and `Φ₁ = Φ₂ = 1`, is a Nash equilibrium of the game (when `s̄ ≥ c + 2t`);
(ii) for `a < t/2` the formula (7.16) gives `Φ^c > 1`, which is infeasible; (iii) the
competitive case is "guaranteed if `a` does not exceed `t/2` too much": for `s̄ > c + 2t`, the
hypotheses of `claim_7_3_j_nash` hold for every `a` close enough to `t/2`. -/
theorem footnote_7_27 {t c sbar : ℝ} (ht : 0 < t) :
    (∀ a, 0 < a → a ≤ t / 2 → c + 2 * t ≤ sbar →
      IsNashPair (gsProfit t c a sbar) (gsProfit t c a sbar)
        (c + t, ⟨1, ⟨zero_le_one, le_rfl⟩⟩) (c + t, ⟨1, ⟨zero_le_one, le_rfl⟩⟩)) ∧
    (∀ a, 0 ≤ a → a < t / 2 → 1 < gsPhiC a t) ∧
    (c + 2 * t < sbar → ∀ᶠ a in 𝓝 (t / 2),
      gsPriceC c a t + t ≤ sbar ∧ (1 - gsPhiC a t) * (sbar - c - t) ≤ a * gsPhiC a t) := by
  refine ⟨fun a ha hat hs => ?_, fun a ha hat => ?_, fun hs => ?_⟩
  · have hmem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hbr := gs_bestResp (a := a) (p := c + t) ht ha one_pos hmem (by ring)
      (by linarith) (by norm_num; linarith) (Or.inr ⟨rfl, by linarith⟩)
    exact (isNashPair_iff_bestResp _ _ _ _).2 ⟨hbr, hbr⟩
  · have h := (eq_7_16 (a := a) ht).2.1
    by_contra hc
    push Not at hc
    linarith [h.1 hc]
  · have hcP : ContinuousAt (fun a => gsPriceC c a t + t) (t / 2) := by
      unfold gsPriceC; fun_prop
    have hcΦ : ContinuousAt (fun a => gsPhiC a t) (t / 2) := by
      unfold gsPhiC
      refine continuousAt_const.div (by fun_prop) ?_
      positivity
    have hP : gsPriceC c (t / 2) t + t < sbar := by
      unfold gsPriceC
      rw [show 2 * (t / 2) * t = t ^ 2 by ring, Real.sqrt_sq ht.le]; linarith
    have hΦ : gsPhiC (t / 2) t = 1 := by
      unfold gsPhiC
      rw [show 2 * (t / 2) / t = 1 by field_simp, Real.sqrt_one]; norm_num
    have h1 := hcP.eventually (gt_mem_nhds hP)
    have hf : ContinuousAt (fun a => a * gsPhiC a t - (1 - gsPhiC a t) * (sbar - c - t))
        (t / 2) := (continuousAt_id.mul hcΦ).sub ((continuousAt_const.sub hcΦ).mul
          continuousAt_const)
    have hf0 : 0 < (fun a => a * gsPhiC a t - (1 - gsPhiC a t) * (sbar - c - t)) (t / 2) := by
      simp only [hΦ]; linarith
    have h2 := hf.eventually (lt_mem_nhds hf0)
    filter_upwards [h1, h2] with a h1a h2a
    exact ⟨h1a.le, by linarith⟩

/-- **Footnote 27, the competitive case depends on `s̄`** (Tirole, p. 292). With `t = 1`, `a = 2`
(`a > t/2`), `c = 0` and `s̄ = 100`, the profile `p = 2`, `Φ = 2/3` of (7.15)-(7.16) is not an
equilibrium: charging `99` to the turf alone with `Φ₁ = 1` earns `32 > 4/9`. -/
theorem footnote_7_27_large_sbar (h : (2 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
    gsPriceC 0 2 1 = 2 ∧ gsPhiC 2 1 = 2 / 3 ∧
      gsProfit 1 0 2 100 (2, ⟨2 / 3, h⟩) (2, ⟨2 / 3, h⟩) = 4 / 9 ∧
      gsProfit 1 0 2 100 (99, ⟨1, ⟨zero_le_one, le_rfl⟩⟩) (2, ⟨2 / 3, h⟩) = 32 ∧
      ¬ IsBestResp (gsProfit 1 0 2 100) (2, ⟨2 / 3, h⟩) (2, ⟨2 / 3, h⟩) := by
  have e1 : gsProfit 1 0 2 100 (2, ⟨2 / 3, h⟩) (2, ⟨2 / 3, h⟩) = 4 / 9 := by
    unfold gsProfit gsDemand gsTurf gsCommon
    simp only
    rw [clamp01_of_one_le (by norm_num), min_eq_left (by norm_num),
      clamp01_of_mem (by norm_num) (by norm_num)]
    norm_num
  have e2 : gsProfit 1 0 2 100 (99, ⟨1, ⟨zero_le_one, le_rfl⟩⟩) (2, ⟨2 / 3, h⟩) = 32 := by
    unfold gsProfit gsDemand gsTurf gsCommon
    simp only
    rw [clamp01_of_one_le (by norm_num), clamp01_of_nonpos (by norm_num)]
    norm_num
  refine ⟨gs_instance_values.1, gs_instance_values.2, e1, e2, fun hbr => ?_⟩
  have := hbr (99, ⟨1, ⟨zero_le_one, le_rfl⟩⟩)
  rw [e1, e2] at this
  norm_num at this

/-! ### Comparative statics (p. 293) -/

theorem gs_u_le {a t : ℝ} (ht : 0 < t) (ha : t / 2 ≤ a) : 1 ≤ Real.sqrt (2 * a / t) := by
  rw [Real.one_le_sqrt, le_div_iff₀ ht]; linarith

/-- **Claim (k1)** (Tirole, §7.3.2.2, p. 293). The price `p^c = c + √(2at)` is at least the
full-information price `c + t` in the competitive range `a ≥ t/2` (strictly above for
`a > t/2`), and it increases strictly with `t` and with `a`. -/
theorem claim_7_3_k_price {c : ℝ} :
    (∀ a t : ℝ, 0 < t → 0 ≤ a → (c + t ≤ gsPriceC c a t ↔ t / 2 ≤ a)) ∧
    (∀ a t : ℝ, 0 < t → 0 ≤ a → (c + t < gsPriceC c a t ↔ t / 2 < a)) ∧
    (∀ a t t' : ℝ, 0 < a → 0 < t → t < t' → gsPriceC c a t < gsPriceC c a t') ∧
    (∀ a a' t : ℝ, 0 < t → 0 ≤ a → a < a' → gsPriceC c a t < gsPriceC c a' t) := by
  refine ⟨fun a t ht ha => ?_, fun a t ht ha => ?_, fun a t t' ha ht htt => ?_,
    fun a a' t ht ha haa => ?_⟩
  · unfold gsPriceC
    rw [add_le_add_iff_left, Real.le_sqrt ht.le (by positivity)]
    constructor <;> intro h <;> nlinarith
  · unfold gsPriceC
    rw [add_lt_add_iff_left, Real.lt_sqrt ht.le]
    constructor <;> intro h <;> nlinarith
  · unfold gsPriceC
    have := Real.sqrt_lt_sqrt (x := 2 * a * t) (y := 2 * a * t') (by positivity) (by nlinarith)
    linarith
  · unfold gsPriceC
    have := Real.sqrt_lt_sqrt (x := 2 * a * t) (y := 2 * a' * t) (by positivity) (by nlinarith)
    linarith

/-- **Claim (k1), "not as rapidly"** (Tirole, §7.3.2.2, p. 293). In proportional terms the
margin `p^c − c = √(2at)` rises less than `t`: multiplying `t` by `λ > 1` multiplies the margin
by `√λ < λ` (whereas the full-information margin `t` is multiplied by `λ`). -/
theorem claim_7_3_k_not_as_rapidly {c a t lam : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 1 < lam) :
    gsPriceC c a (lam * t) - c = Real.sqrt lam * (gsPriceC c a t - c) ∧
      gsPriceC c a (lam * t) - c < lam * (gsPriceC c a t - c) := by
  unfold gsPriceC
  simp only [add_sub_cancel_left]
  have e : Real.sqrt (2 * a * (lam * t)) = Real.sqrt lam * Real.sqrt (2 * a * t) := by
    rw [← Real.sqrt_mul (by linarith)]; ring_nf
  refine ⟨e, ?_⟩
  rw [e]
  have hs : Real.sqrt lam < lam := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  exact mul_lt_mul_of_pos_right hs (Real.sqrt_pos.2 (by positivity))

/-- **Claim (k1), absolute version false** (Tirole, p. 293). In absolute terms the price can rise
faster than the full-information price: with `a = 8`, raising `t` from `1` to `4` raises
`p^c − c` from `4` to `8`, by more than the rise `3` of the full-information margin. -/
theorem claim_7_3_k_absolute_false {c : ℝ} :
    gsPriceC c 8 1 = c + 4 ∧ gsPriceC c 8 4 = c + 8 ∧
      (4 : ℝ) - 1 < gsPriceC c 8 4 - gsPriceC c 8 1 := by
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h64 : Real.sqrt 64 = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold gsPriceC
  norm_num [h16, h64]

/-- **Claim (k2)** (Tirole, §7.3.2.2, p. 293). Advertising `Φ^c` decreases strictly with the
advertising cost `a` and increases strictly with the differentiation parameter `t`. -/
theorem claim_7_3_k_adv :
    (∀ a a' t : ℝ, 0 < t → 0 ≤ a → a < a' → gsPhiC a' t < gsPhiC a t) ∧
    (∀ a t t' : ℝ, 0 < a → 0 < t → t < t' → gsPhiC a t < gsPhiC a t') := by
  refine ⟨fun a a' t ht ha haa => ?_, fun a t t' ha ht htt => ?_⟩
  · unfold gsPhiC
    have h : Real.sqrt (2 * a / t) < Real.sqrt (2 * a' / t) :=
      Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right (by linarith) ht)
    exact div_lt_div_of_pos_left two_pos (by positivity) (by linarith)
  · unfold gsPhiC
    have h : Real.sqrt (2 * a / t') < Real.sqrt (2 * a / t) :=
      Real.sqrt_lt_sqrt (div_nonneg (by linarith) (by linarith))
        (div_lt_div_of_pos_left (by positivity) ht htt)
    exact div_lt_div_of_pos_left two_pos (by positivity) (by linarith)

theorem gs_profitC_eq {a t : ℝ} (ht : 0 < t) (ha : 0 ≤ a) :
    gsProfitC a t = t * (Real.sqrt (2 * a / t) / (1 + Real.sqrt (2 * a / t))) ^ 2 := by
  unfold gsProfitC
  have hu2 := gs_sqrt_sq ht ha
  have hpos : 0 < 1 + Real.sqrt (2 * a / t) := by positivity
  rw [div_pow, hu2]
  field_simp

/-- **Claim (k3)** (Tirole, §7.3.2.2, p. 293). Profits `Π^c = 2a/(1 + √(2a/t))²` increase
strictly with the transportation cost `t` and, "more remarkably", with the advertising cost
`a`. -/
theorem claim_7_3_k_profit :
    (∀ a t t' : ℝ, 0 < a → 0 < t → t < t' → gsProfitC a t < gsProfitC a t') ∧
    (∀ a a' t : ℝ, 0 < t → 0 ≤ a → a < a' → gsProfitC a t < gsProfitC a' t) := by
  refine ⟨fun a t t' ha ht htt => ?_, fun a a' t ht ha haa => ?_⟩
  · unfold gsProfitC
    have h : Real.sqrt (2 * a / t') < Real.sqrt (2 * a / t) :=
      Real.sqrt_lt_sqrt (div_nonneg (by linarith) (by linarith))
        (div_lt_div_of_pos_left (by positivity) ht htt)
    have h0 := Real.sqrt_nonneg (2 * a / t')
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    exact pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
  · rw [gs_profitC_eq ht ha, gs_profitC_eq ht (by linarith)]
    have h : Real.sqrt (2 * a / t) < Real.sqrt (2 * a' / t) :=
      Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right (by linarith) ht)
    have h0 := Real.sqrt_nonneg (2 * a / t)
    have hf : Real.sqrt (2 * a / t) / (1 + Real.sqrt (2 * a / t)) <
        Real.sqrt (2 * a' / t) / (1 + Real.sqrt (2 * a' / t)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hf (by positivity) two_ne_zero) ht

/-- **Claim (k3), direct effect** (Tirole, §7.3.2.2, p. 293). For given `p` and `Φ ≠ 0` an
increase in `a` strictly lowers profit (`∂Π/∂a = −Φ²/2 < 0`); the rise of `Π^c` with `a` is
therefore the strategic effect through less advertising and a higher price. -/
theorem claim_7_3_k_direct {t c Φ₁ Φ₂ p₁ p₂ a a' : ℝ} (hΦ : Φ₁ ≠ 0) (haa : a < a') :
    gsProfitInt t c a' Φ₁ Φ₂ p₁ p₂ < gsProfitInt t c a Φ₁ Φ₂ p₁ p₂ := by
  unfold gsProfitInt
  have := pow_pos (abs_pos.2 hΦ) 2
  rw [sq_abs] at this
  nlinarith

/-- **Footnote 28** (Tirole, p. 293). A small limitation of advertising, a tax raising the
advertising cost parameter from `a` to `(1 + τ)a` with `τ > 0`, strictly raises the firms'
equilibrium profit; an outright prohibition (`Φ₁ = Φ₂ = 0`) gives zero profit, strictly below
`Π^c`. -/
theorem footnote_7_28 {t c a sbar τ : ℝ} (ht : 0 < t) (ha : 0 < a) (hτ : 0 < τ) (p q : ℝ) :
    gsProfitC a t < gsProfitC ((1 + τ) * a) t ∧
      gsProfit t c a sbar (p, ⟨0, ⟨le_rfl, zero_le_one⟩⟩) (q, ⟨0, ⟨le_rfl, zero_le_one⟩⟩) = 0 ∧
      0 < gsProfitC a t := by
  refine ⟨claim_7_3_k_profit.2 a _ t ht ha.le (by nlinarith), ?_, ?_⟩
  · unfold gsProfit gsDemand; simp
  · unfold gsProfitC; positivity

/-- **Claim, stylized fact** (Tirole, §7.3.2.2, p. 294). In the model (7.16)-(7.17): a rise of
the differentiation parameter `t` raises both advertising and profit (a positive correlation),
while a rise of the advertising cost `a` lowers advertising and raises profit (a negative
correlation). -/
theorem claim_7_3_m :
    (∀ a t t' : ℝ, 0 < a → 0 < t → t < t' →
      gsPhiC a t < gsPhiC a t' ∧ gsProfitC a t < gsProfitC a t') ∧
    (∀ a a' t : ℝ, 0 < t → 0 ≤ a → a < a' →
      gsPhiC a' t < gsPhiC a t ∧ gsProfitC a t < gsProfitC a' t) :=
  ⟨fun a t t' ha ht htt => ⟨claim_7_3_k_adv.2 a t t' ha ht htt,
      claim_7_3_k_profit.1 a t t' ha ht htt⟩,
    fun a a' t ht ha haa => ⟨claim_7_3_k_adv.1 a a' t ht ha haa,
      claim_7_3_k_profit.2 a a' t ht ha haa⟩⟩

/-! ### Welfare (p. 294) -/

/-- Welfare with a symmetric reach `Φ` (footnote 29): two ads with probability `Φ²` (average
transport `t/4`), one ad with probability `2Φ(1 − Φ)` (average transport `t/2`), minus the two
advertising costs. -/
noncomputable def gsWelfare (t c a sbar Φ : ℝ) : ℝ :=
  Φ ^ 2 * (sbar - c - t / 4) + 2 * Φ * (1 - Φ) * (sbar - c - t / 2) - 2 * (a * Φ ^ 2 / 2)

/-- The welfare optimum `Φ* = [2(s̄ − c) − t]/[2(s̄ − c) − 3t/2 + 2a]` (footnote 29). -/
noncomputable def gsPhiStar (t c a sbar : ℝ) : ℝ :=
  (2 * (sbar - c) - t) / (2 * (sbar - c) - 3 * t / 2 + 2 * a)

/-- **Footnote 29, averages** (Tirole, p. 294). A consumer reached by both firms (equal prices)
travels to the nearer one, average transport cost `∫₀¹ t·min(x, 1 − x) dx = t/4`; one reached by
firm 1 only travels `x`, average `∫₀¹ tx dx = t/2`. -/
theorem footnote_7_29_avg (t : ℝ) :
    ∫ x in (0 : ℝ)..1, t * min x (1 - x) = t / 4 ∧ ∫ x in (0 : ℝ)..1, t * x = t / 2 := by
  have hc : Continuous fun x : ℝ => t * min x (1 - x) := by fun_prop
  refine ⟨?_, ?_⟩
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have e1 : ∫ x in (0 : ℝ)..1 / 2, t * min x (1 - x) = ∫ x in (0 : ℝ)..1 / 2, t * x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [min_eq_left (by linarith [hx.2])]
    have e2 : ∫ x in (1 / 2 : ℝ)..1, t * min x (1 - x) = ∫ x in (1 / 2 : ℝ)..1, t * (1 - x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [min_eq_right (by linarith [hx.1])]
    rw [e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun x => x)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _), integral_id,
      integral_id, intervalIntegral.integral_const]
    norm_num
    ring
  · rw [intervalIntegral.integral_const_mul, integral_id]
    ring

/-- **Footnote 29** (Tirole, p. 294). With `a ≥ t/2` and `s̄ − c > t/2`, the welfare `gsWelfare`
has the unique global maximiser `Φ* = [2(s̄ − c) − t]/[2(s̄ − c) − 3t/2 + 2a]`, and
`0 < Φ* < 1` ("because `a ≥ t/2`, `Φ* < 1`"). -/
theorem footnote_7_29 {t c a sbar : ℝ} (ht : 0 < t) (ha : t / 2 ≤ a) (hK : t / 2 < sbar - c) :
    0 < gsPhiStar t c a sbar ∧ gsPhiStar t c a sbar < 1 ∧
      ∀ Φ, Φ ≠ gsPhiStar t c a sbar → gsWelfare t c a sbar Φ < gsWelfare t c a sbar
        (gsPhiStar t c a sbar) := by
  have hD : 0 < 2 * (sbar - c) - 3 * t / 2 + 2 * a := by linarith
  refine ⟨div_pos (by linarith) hD, by unfold gsPhiStar; rw [div_lt_one hD]; linarith,
    fun Φ hne => ?_⟩
  set S := gsPhiStar t c a sbar with hS
  have hstar : (2 * (sbar - c) - 3 * t / 2 + 2 * a) * S = 2 * (sbar - c) - t := by
    rw [hS, gsPhiStar, mul_comm]; exact div_mul_cancel₀ _ hD.ne'
  have key : gsWelfare t c a sbar S - gsWelfare t c a sbar Φ =
      (sbar - c - 3 * t / 4 + a) * (Φ - S) ^ 2 := by
    unfold gsWelfare; linear_combination (Φ - S) * hstar
  have hpos : 0 < (sbar - c - 3 * t / 4 + a) * (Φ - S) ^ 2 :=
    mul_pos (by linarith) (lt_of_le_of_ne (sq_nonneg _)
      (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hne))))
  linarith

/-- **Claim** (Tirole, §7.3.2.2, p. 294, with footnote 29). `Φ^c` can be greater or less than
`Φ*`: (i) at `a = t/2`, `Φ^c = 1 > Φ*`, and the market level exceeds the social level for all
`a` close enough to `t/2`; (ii) fixing `a > t/2` and `t`, the parameters `(λa, λt)` leave
`Φ^c < 1` unchanged while `Φ* → 1` as `λ → 0`, so for small `λ` there is too little
advertising. (Here `s̄ − c > t/2`.) -/
theorem claim_7_3_l {t c sbar : ℝ} (ht : 0 < t) (hK : t / 2 < sbar - c) :
    (gsPhiC (t / 2) t = 1 ∧ gsPhiStar t c (t / 2) sbar < gsPhiC (t / 2) t) ∧
    (∀ᶠ a in 𝓝 (t / 2), gsPhiStar t c a sbar < gsPhiC a t) ∧
    ∀ a, t / 2 < a →
      (∀ lam, 0 < lam → gsPhiC (lam * a) (lam * t) = gsPhiC a t) ∧ gsPhiC a t < 1 ∧
      Tendsto (fun lam => gsPhiStar (lam * t) c (lam * a) sbar) (𝓝[>] 0) (𝓝 1) ∧
      ∀ᶠ lam in 𝓝[>] 0, gsPhiC (lam * a) (lam * t) < gsPhiStar (lam * t) c (lam * a) sbar := by
  have hΦ : gsPhiC (t / 2) t = 1 := by
    unfold gsPhiC
    rw [show 2 * (t / 2) / t = 1 by field_simp, Real.sqrt_one]; norm_num
  have hstar1 : gsPhiStar t c (t / 2) sbar < 1 := (footnote_7_29 ht le_rfl hK).2.1
  refine ⟨⟨hΦ, hΦ ▸ hstar1⟩, ?_, fun a ha => ?_⟩
  · have hcΦ : ContinuousAt (fun a => gsPhiC a t) (t / 2) := by
      unfold gsPhiC
      refine continuousAt_const.div (by fun_prop) ?_
      positivity
    have hcS : ContinuousAt (fun a => gsPhiStar t c a sbar) (t / 2) := by
      unfold gsPhiStar
      refine continuousAt_const.div (by fun_prop) ?_
      linarith
    have h0 : 0 < (fun a => gsPhiC a t - gsPhiStar t c a sbar) (t / 2) := by
      simp only [hΦ]; linarith
    filter_upwards [(hcΦ.sub hcS).eventually (lt_mem_nhds h0)] with a h
    simp only [Pi.sub_apply] at h
    linarith
  · have hscale : ∀ lam, 0 < lam → gsPhiC (lam * a) (lam * t) = gsPhiC a t := by
      intro lam hl
      unfold gsPhiC
      rw [show 2 * (lam * a) / (lam * t) = 2 * a / t by field_simp]
    have hlt : gsPhiC a t < 1 := ((eq_7_16 (a := a) ht).2.2).2 ha
    have hK0 : 0 < sbar - c := by linarith
    have hT : Tendsto (fun lam => gsPhiStar (lam * t) c (lam * a) sbar) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun lam => gsPhiStar (lam * t) c (lam * a) sbar) 0 := by
        unfold gsPhiStar
        exact ContinuousAt.div (by fun_prop) (by fun_prop) (ne_of_gt (by norm_num; linarith))
      have h1 : gsPhiStar (0 * t) c (0 * a) sbar = 1 := by
        unfold gsPhiStar
        rw [div_eq_one_iff_eq (ne_of_gt (by norm_num; linarith))]
        ring
      rw [← h1]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    refine ⟨hscale, hlt, hT, ?_⟩
    filter_upwards [hT.eventually (lt_mem_nhds hlt), self_mem_nhdsWithin] with lam h hl
    rw [hscale lam hl]
    exact h

/-- **Claim, instances** (Tirole, §7.3.2.2, p. 294). Both cases occur at genuine equilibria
(`claim_7_3_j_nash`) with `t = 1`, `c = 0`, `s̄ = 5`: for `a = 2`, `Φ^c = 2/3 < Φ* = 18/25`
(too little advertising); for `a = 1/2`, the full-information equilibrium has `Φ = 1 > Φ* =
18/19` (too much advertising). -/
theorem claim_7_3_l_instances :
    gsPhiC 2 1 = 2 / 3 ∧ gsPhiStar 1 0 2 5 = 18 / 25 ∧ gsPhiC 2 1 < gsPhiStar 1 0 2 5 ∧
      gsPhiC (1 / 2) 1 = 1 ∧ gsPhiStar 1 0 (1 / 2) 5 = 18 / 19 ∧
      gsPhiStar 1 0 (1 / 2) 5 < gsPhiC (1 / 2) 1 ∧
      IsNashPair (gsProfit 1 0 (1 / 2) 5) (gsProfit 1 0 (1 / 2) 5)
        (gsPriceC 0 (1 / 2) 1, ⟨gsPhiC (1 / 2) 1, gs_phiC_mem one_pos (by norm_num)⟩)
        (gsPriceC 0 (1 / 2) 1, ⟨gsPhiC (1 / 2) 1, gs_phiC_mem one_pos (by norm_num)⟩) := by
  have h1 : gsPhiC (1 / 2) 1 = 1 := by unfold gsPhiC; norm_num
  have hp : gsPriceC 0 (1 / 2) 1 = 1 := by unfold gsPriceC; norm_num
  have hs1 : gsPhiStar 1 0 2 5 = 18 / 25 := by unfold gsPhiStar; norm_num
  have hs2 : gsPhiStar 1 0 (1 / 2) 5 = 18 / 19 := by unfold gsPhiStar; norm_num
  refine ⟨gs_instance_values.2, hs1, by rw [gs_instance_values.2, hs1]; norm_num, h1, hs2,
    by rw [h1, hs2]; norm_num, claim_7_3_j_nash one_pos (by norm_num) ?_ ?_⟩
  · rw [hp]; norm_num
  · rw [h1]; norm_num

/-- **Claim, business stealing** (Tirole, §7.3.2.2, p. 294). An ad of firm 1 received by a
consumer also reached by firm 2 captures the segment `[0, 1/2]` next to firm 1; there it saves
the transport cost `t(1 − x) − tx ∈ [0, t]` ("at most `t`"), on average
`3t/4 − t/4 = t/2`; while the markup `p^c − c = √(2at)` is at least `t` (for `a ≥ t/2`). -/
theorem claim_7_3_l_stealing {t a c : ℝ} (ht : 0 < t) (ha : t / 2 ≤ a) :
    (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ t * (1 - x) - t * x ∧ t * (1 - x) - t * x ≤ t) ∧
      2 * ∫ x in (0 : ℝ)..1 / 2, t * (1 - x) = 3 * t / 4 ∧
      2 * ∫ x in (0 : ℝ)..1 / 2, t * x = t / 4 ∧ t ≤ gsPriceC c a t - c := by
  refine ⟨fun x hx => ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩, ?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun x => x)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _), integral_id,
      intervalIntegral.integral_const]
    norm_num
    ring
  · rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  · have := (claim_7_3_k_price (c := c)).1 a t ht (by linarith)
    linarith [this.2 ha]

end TIO.ProductDifferentiation
