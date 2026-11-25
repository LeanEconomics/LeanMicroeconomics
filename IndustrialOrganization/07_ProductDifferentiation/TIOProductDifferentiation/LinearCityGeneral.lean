/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOProductDifferentiation.LinearCity
import Mathlib.Analysis.Convex.Continuous

/-!
# The linear city: general locations

Tirole, *The Theory of Industrial Organization*, §7.1.1.1, pp. 280-281.

Firm 1 is at `a ≥ 0`, firm 2 at `1 − b`, `b ≥ 0`, `a + b < 1` (the model, the demands and the
generic covered-market price game are in `TIOProductDifferentiation.LinearCity`).

* `claim_7_1_g`, `eq_7_7`, `eq_7_8`, `claim_7_1_g_demands`: with quadratic costs the prices
  (7.7)-(7.8) form the unique Nash equilibrium (global best responses) of the covered-market
  price game, with interior demands `(3 ± (a − b))/6`.
* `claim_7_1_g_sbar`: they are also a Nash equilibrium of the game with finite gross surplus
  `s̄` whenever `s̄ ≥ c + 3t` (the market is then covered).
* `footnote_7_4`, `claim_7_1_e`: with linear costs a consumer on firm 2's turf compares
  `p₁` with `p₂ − t(1 − a − b)` independently of her location; firm 1's demand jumps from `1`
  to at most `1 − b` there, so demand and profit are discontinuous and the profit is not
  concave (`claim_7_1_e_nonconcave`). The nonexistence result of
  d'Aspremont, Gabszewicz and Thisse (1979) and the mixed-strategy existence of footnote 5
  (Dasgupta and Maskin 1986) are only cited (OPEN).
* `claim_7_1_f`: with quadratic costs demands are continuous and the interior profit concave.
* `exercise_7_1`: equations (7.5)-(7.8) (the Answer, on the missing p. 300, is OPEN).

Departure: "which always exists" is pinned down as `t > 0`, `a, b ≥ 0`, `a + b < 1`, for the
covered-market game, and for the finite-`s̄` game under `s̄ ≥ c + 3t`.
-/

namespace TIO.ProductDifferentiation

open MeasureTheory TIO.ShortRunPriceCompetition

/-! ### Quadratic costs, general locations: the price equilibrium (pp. 280-281) -/

/-- **Claim** (Tirole, §7.1.1.1, p. 281). "The Nash equilibrium in prices, which always
exists": for quadratic costs, `t > 0`, `a, b ≥ 0` and `a + b < 1`, the covered-market price
game has exactly one Nash equilibrium (global best responses), namely (7.7)-(7.8). -/
theorem claim_7_1_g {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1)
    (p₁ p₂ : ℝ) :
    IsNashPair (quadProfit₁ t c a b) (quadProfit₂ t c a b) p₁ p₂ ↔
      p₁ = c + t * (1 - a - b) * (1 + (a - b) / 3) ∧
        p₂ = c + t * (1 - a - b) * (1 + (b - a) / 3) := by
  have hL : 0 < 1 - a - b := by linarith
  have hT : 0 < t * (1 - a - b) := mul_pos ht hL
  rw [lc_quadProfit₁_eq ht hab, lc_quadProfit₂_eq ht hab,
    lcg_nash_iff hT (mul_pos hT (by linarith)) (mul_pos hT (by linarith)) (by ring)]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Equation (7.7)** (Tirole, p. 281). `p₁ᶜ(a, b) = c + t(1 − a − b)(1 + (a − b)/3)` is firm
1's price in the (unique) Nash equilibrium, which exists. -/
theorem eq_7_7 {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1) :
    IsNashPair (quadProfit₁ t c a b) (quadProfit₂ t c a b)
        (c + t * (1 - a - b) * (1 + (a - b) / 3)) (c + t * (1 - a - b) * (1 + (b - a) / 3)) ∧
      ∀ p₁ p₂, IsNashPair (quadProfit₁ t c a b) (quadProfit₂ t c a b) p₁ p₂ →
        p₁ = c + t * (1 - a - b) * (1 + (a - b) / 3) :=
  ⟨(claim_7_1_g ht ha hb hab _ _).2 ⟨rfl, rfl⟩,
    fun _ _ h => ((claim_7_1_g ht ha hb hab _ _).1 h).1⟩

/-- **Equation (7.8)** (Tirole, p. 281). Firm 2's equilibrium price is
`p₂ᶜ(a, b) = c + t(1 − a − b)(1 + (b − a)/3)`. -/
theorem eq_7_8 {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1) :
    ∀ p₁ p₂, IsNashPair (quadProfit₁ t c a b) (quadProfit₂ t c a b) p₁ p₂ →
      p₂ = c + t * (1 - a - b) * (1 + (b - a) / 3) :=
  fun _ _ h => ((claim_7_1_g ht ha hb hab _ _).1 h).2

/-- **Claim** (Tirole, p. 281). At the equilibrium (7.7)-(7.8) both demands are interior:
`D₁ = (3 + a − b)/6` and `D₂ = (3 + b − a)/6`, both in `(0, 1)`, so (7.5)-(7.6) apply. -/
theorem claim_7_1_g_demands {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b < 1) :
    xq t a b (c + t * (1 - a - b) * (1 + (a - b) / 3))
        (c + t * (1 - a - b) * (1 + (b - a) / 3)) = (3 + a - b) / 6 ∧
      0 < (3 + a - b) / 6 ∧ (3 + a - b) / 6 < 1 ∧
      1 - (3 + a - b) / 6 = (3 + b - a) / 6 := by
  have hL : (1 - a - b) ≠ 0 := (show 0 < 1 - a - b by linarith).ne'
  refine ⟨?_, by linarith, by linarith, by ring⟩
  unfold xq; field_simp; ring

/-- Firm 1's profit with gross surplus `s̄` (consumers buy only if the generalized cost is at
most `s̄`). -/
noncomputable def sProfit₁ (sbar t c a b p₁ p₂ : ℝ) : ℝ :=
  (p₁ - c) * cityDemand sbar (quadCost t p₁ a) (quadCost t p₂ (1 - b))

/-- Firm 2's profit with gross surplus `s̄` (own price first). -/
noncomputable def sProfit₂ (sbar t c a b p₂ p₁ : ℝ) : ℝ :=
  (p₂ - c) * cityDemand sbar (quadCost t p₂ (1 - b)) (quadCost t p₁ a)

theorem cityDemand_nonneg (sbar : ℝ) (C₁ C₂ : ℝ → ℝ) : 0 ≤ cityDemand sbar C₁ C₂ :=
  measureReal_nonneg

theorem cityDemand_le_covered (sbar : ℝ) (C₁ C₂ : ℝ → ℝ) :
    cityDemand sbar C₁ C₂ ≤ coveredDemand C₁ C₂ :=
  measureReal_mono (fun _ hx => ⟨hx.1, hx.2.1⟩)
    ((measure_mono (fun _ hx => hx.1)).trans_lt (measure_Icc_lt_top (a := (0 : ℝ)) (b := 1))).ne

theorem cityDemand_eq_covered {sbar : ℝ} {C₁ C₂ : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, C₁ x ≤ sbar) : cityDemand sbar C₁ C₂ = coveredDemand C₁ C₂ := by
  unfold cityDemand coveredDemand
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨hx, h1, _⟩ => ⟨hx, h1⟩, fun ⟨hx, h1⟩ => ⟨hx, h1, h x hx⟩⟩

/-- **Claim, finite surplus** (Tirole, p. 281: "as long as `s̄` is sufficiently large that the
market is covered"). If `s̄ ≥ c + 3t`, the prices (7.7)-(7.8) are also a Nash equilibrium of
the game in which consumers buy only when their generalized cost is at most `s̄`. -/
theorem claim_7_1_g_sbar {sbar t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b < 1) (hs : c + 3 * t ≤ sbar) :
    IsNashPair (sProfit₁ sbar t c a b) (sProfit₂ sbar t c a b)
      (c + t * (1 - a - b) * (1 + (a - b) / 3)) (c + t * (1 - a - b) * (1 + (b - a) / 3)) := by
  set p₁ := c + t * (1 - a - b) * (1 + (a - b) / 3) with hp₁
  set p₂ := c + t * (1 - a - b) * (1 + (b - a) / 3) with hp₂
  obtain ⟨h1, h2⟩ := (claim_7_1_g (c := c) ht ha hb hab p₁ p₂).2 ⟨rfl, rfl⟩
  have hL0 : 0 < 1 - a - b := by linarith
  have hL1 : 1 - a - b ≤ 1 := by linarith
  -- every consumer can afford both stores at the equilibrium prices
  have hm₁ : t * (1 - a - b) * (1 + (a - b) / 3) ≤ 2 * t := by
    have : (1 - a - b) * (1 + (a - b) / 3) ≤ 2 := by nlinarith
    nlinarith
  have hm₂ : t * (1 - a - b) * (1 + (b - a) / 3) ≤ 2 * t := by
    have : (1 - a - b) * (1 + (b - a) / 3) ≤ 2 := by nlinarith
    nlinarith
  have hcov₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, quadCost t p₁ a x ≤ sbar := fun x hx => by
    have : (x - a) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    unfold quadCost; nlinarith
  have hcov₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, quadCost t p₂ (1 - b) x ≤ sbar := fun x hx => by
    have : (x - (1 - b)) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    unfold quadCost; nlinarith
  have e₁ : sProfit₁ sbar t c a b p₁ p₂ = quadProfit₁ t c a b p₁ p₂ := by
    rw [sProfit₁, quadProfit₁, cityDemand_eq_covered hcov₁]
  have e₂ : sProfit₂ sbar t c a b p₂ p₁ = quadProfit₂ t c a b p₂ p₁ := by
    rw [sProfit₂, quadProfit₂, cityDemand_eq_covered hcov₂]
  have n₁ : 0 ≤ quadProfit₁ t c a b p₁ p₂ := by
    have := h1 c; rwa [quadProfit₁, sub_self, zero_mul] at this
  have n₂ : 0 ≤ quadProfit₂ t c a b p₂ p₁ := by
    have := h2 c; rwa [quadProfit₂, sub_self, zero_mul] at this
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [e₁]
    rcases le_or_gt c x with hx | hx
    · exact (mul_le_mul_of_nonneg_left (cityDemand_le_covered _ _ _) (by linarith)).trans (h1 x)
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (cityDemand_nonneg _ _ _)).trans n₁
  · rw [e₂]
    rcases le_or_gt c x with hx | hx
    · exact (mul_le_mul_of_nonneg_left (cityDemand_le_covered _ _ _) (by linarith)).trans (h2 x)
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (cityDemand_nonneg _ _ _)).trans n₂

/-! ### General locations, linear costs: discontinuous demand (p. 280) -/

/-- **Footnote 4** (Tirole, p. 280). Linear costs, firm 1 at `a`, firm 2 at `1 − b > a`. A
consumer on firm 2's turf, `x ≥ 1 − b`, prefers firm 1 iff `p₁ < p₂ − t(1 − a − b)`,
independently of `x`; so every consumer on that turf makes the same choice as the consumer
located at firm 2. -/
theorem footnote_7_4 {t a b p₁ p₂ x : ℝ} (hab : a + b < 1) (hx : 1 - b ≤ x) :
    (linCost t p₁ a x < linCost t p₂ (1 - b) x ↔ p₁ < p₂ - t * (1 - a - b)) ∧
      (linCost t p₁ a x ≤ linCost t p₂ (1 - b) x ↔
        linCost t p₁ a (1 - b) ≤ linCost t p₂ (1 - b) (1 - b)) := by
  unfold linCost
  rw [abs_of_nonneg (by linarith : 0 ≤ x - a), abs_of_nonneg (by linarith : 0 ≤ x - (1 - b)),
    abs_of_nonneg (by linarith : 0 ≤ 1 - b - a), sub_self, abs_zero]
  constructor <;> constructor <;> intro h <;> linarith

/-- **Claim** (Tirole, §7.1.1.1, p. 280). Linear costs, firm 1 at `a ≥ 0`, firm 2 at `1 − b`,
`b ≥ 0`, `a + b < 1`: firm 1's demand is `1` for `p₁ < p̂ = p₂ − t(1 − a − b)` and at most
`1 − b` for `p₁ > p̂` (all of firm 2's turf switches at `p̂`). Hence when `b > 0` the demand is
discontinuous at `p̂`, and so is the profit when `p̂ ≠ c`. (The nonexistence of a pure-strategy
price equilibrium for locations near the centre, d'Aspremont, Gabszewicz and Thisse 1979, is
only cited and is OPEN here.) -/
theorem claim_7_1_e {t a b p₂ c : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b < 1) :
    (∀ p₁, p₁ < p₂ - t * (1 - a - b) →
      coveredDemand (linCost t p₁ a) (linCost t p₂ (1 - b)) = 1) ∧
    (∀ p₁, p₂ - t * (1 - a - b) < p₁ →
      coveredDemand (linCost t p₁ a) (linCost t p₂ (1 - b)) ≤ 1 - b) ∧
    (0 < b → ¬ ContinuousAt (fun p₁ => coveredDemand (linCost t p₁ a) (linCost t p₂ (1 - b)))
      (p₂ - t * (1 - a - b))) ∧
    (0 < b → p₂ - t * (1 - a - b) ≠ c →
      ¬ ContinuousAt (fun p₁ => (p₁ - c) * coveredDemand (linCost t p₁ a) (linCost t p₂ (1 - b)))
        (p₂ - t * (1 - a - b))) := by
  set f := fun p₁ => coveredDemand (linCost t p₁ a) (linCost t p₂ (1 - b)) with hf
  set ph := p₂ - t * (1 - a - b) with hph
  have hlow : ∀ p₁, p₁ < ph → f p₁ = 1 := by
    intro p₁ hp
    have hs : {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ linCost t p₁ a x ≤ linCost t p₂ (1 - b) x} =
        Set.Icc 0 1 := by
      refine Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, ?_⟩⟩
      have h1 := abs_sub_abs_le_abs_sub (x - a) (x - (1 - b))
      rw [show x - a - (x - (1 - b)) = 1 - a - b by ring,
        abs_of_pos (by linarith : (0 : ℝ) < 1 - a - b)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 ht.le
      unfold linCost
      nlinarith
    simp only [hf, coveredDemand]
    rw [hs, Real.volume_real_Icc]; norm_num
  have hhigh : ∀ p₁, ph < p₁ → f p₁ ≤ 1 - b := by
    intro p₁ hp
    have hsub : {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ linCost t p₁ a x ≤ linCost t p₂ (1 - b) x} ⊆
        {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ x ≤ 1 - b} := by
      rintro x ⟨hx, hle⟩
      refine ⟨hx, ?_⟩
      by_contra hc
      push Not at hc
      have := (footnote_7_4 (t := t) (p₁ := p₁) (p₂ := p₂) hab hc.le).1
      have hlt : linCost t p₂ (1 - b) x < linCost t p₁ a x := by
        unfold linCost at hle ⊢
        rw [abs_of_nonneg (by linarith : 0 ≤ x - a),
          abs_of_nonneg (by linarith : 0 ≤ x - (1 - b))] at hle ⊢
        linarith
      linarith
    have hm := measureReal_mono (μ := volume) hsub
      ((measure_mono (fun _ hx => hx.1)).trans_lt
        (measure_Icc_lt_top (a := (0 : ℝ)) (b := 1))).ne
    rw [lc_vol_le, clamp01_of_mem (by linarith) (by linarith)] at hm
    exact hm
  have hdisc : 0 < b → ¬ ContinuousAt f ph := by
    intro hb0 hc
    have h1 : 1 ≤ f ph := ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Set.Iio ph) fun p hp => (hlow p hp).ge)
    have h2 : f ph ≤ 1 - b := le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Set.Ioi ph) fun p hp => hhigh p hp)
    linarith
  refine ⟨hlow, hhigh, hdisc, fun hb0 hne hc => hdisc hb0 ?_⟩
  have hden : ContinuousAt (fun p : ℝ => p - c) ph := continuousAt_id.sub continuousAt_const
  have hq := hc.div hden (sub_ne_zero.2 hne)
  refine hq.congr ?_
  filter_upwards [hden.eventually_ne (sub_ne_zero.2 hne)] with p hp
  exact mul_div_cancel_left₀ _ hp

/-- **Claim** (Tirole, §7.1.1.1, p. 280): with linear costs and interior locations the profit
functions are "nonconcave". Under the hypotheses of `claim_7_1_e` with `b > 0` and
`p₂ − t(1 − a − b) ≠ c`, firm 1's profit is not concave in `p₁` (a concave function on `ℝ` is
continuous). -/
theorem claim_7_1_e_nonconcave {t a b p₂ c : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b < 1) (hb0 : 0 < b) (hne : p₂ - t * (1 - a - b) ≠ c) :
    ¬ ConcaveOn ℝ Set.univ
      (fun p₁ => (p₁ - c) * coveredDemand (linCost t p₁ a) (linCost t p₂ (1 - b))) := fun hcv =>
  (claim_7_1_e (c := c) ht ha hb hab).2.2.2 hb0 hne
    ((hcv.continuousOn isOpen_univ).continuousAt Filter.univ_mem)

/-! ### General locations, quadratic costs (pp. 280-281) -/

/-- **Claim** (Tirole, §7.1.1.1, p. 280). With quadratic costs the demand and profit functions
are well behaved: both covered-market demands are continuous in both prices, and on the region
of interior demands firm 1's profit `(p₁ − c)D₁`, with `D₁` given by (7.5), is concave in
`p₁` (the global optimality of the equilibrium is `claim_7_1_g`). -/
theorem claim_7_1_f {t a b c : ℝ} (ht : 0 < t) (hab : a + b < 1) (p₂ : ℝ) :
    Continuous (fun p₁ => coveredDemand (quadCost t p₁ a) (quadCost t p₂ (1 - b))) ∧
      Continuous (fun p₁ => coveredDemand (quadCost t p₂ (1 - b)) (quadCost t p₁ a)) ∧
      ConcaveOn ℝ Set.univ (fun p₁ => (p₁ - c) * xq t a b p₁ p₂) := by
  have hL : 0 < 2 * t * (1 - a - b) := mul_pos (by positivity) (by linarith)
  have hxq : Continuous (fun p₁ => xq t a b p₁ p₂) := by unfold xq; fun_prop
  refine ⟨?_, ?_, ?_⟩
  · simp only [lc_demand₁ ht hab]
    exact continuous_clamp01.comp hxq
  · simp only [lc_demand₂ ht hab]
    exact continuous_clamp01.comp (continuous_const.sub hxq)
  · refine ⟨convex_univ, fun x _ y _ μ ν hμ hν hμν => ?_⟩
    obtain rfl : ν = 1 - μ := by linarith
    simp only [smul_eq_mul]
    have key : (μ * x + (1 - μ) * y - c) * xq t a b (μ * x + (1 - μ) * y) p₂ -
        (μ * ((x - c) * xq t a b x p₂) + (1 - μ) * ((y - c) * xq t a b y p₂)) =
        μ * (1 - μ) * (x - y) ^ 2 / (2 * t * (1 - a - b)) := by
      unfold xq; field_simp; ring
    have : 0 ≤ μ * (1 - μ) * (x - y) ^ 2 / (2 * t * (1 - a - b)) := by positivity
    linarith

/-- **Exercise 7.1\*** (Tirole, p. 281): check equations (7.5) through (7.8). For quadratic
costs, `t > 0`, `a, b ≥ 0`, `a + b < 1`: whenever the indifferent consumer lies in `[0, 1]` the
demands are (7.5)-(7.6), and the prices (7.7)-(7.8) form the unique Nash equilibrium of the
covered-market price game. (The book's Answer is on p. 300, not in the source copy.) -/
theorem exercise_7_1 {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1) :
    (∀ p₁ p₂, 0 ≤ xq t a b p₁ p₂ → xq t a b p₁ p₂ ≤ 1 →
      coveredDemand (quadCost t p₁ a) (quadCost t p₂ (1 - b)) =
          a + (1 - a - b) / 2 + (p₂ - p₁) / (2 * t * (1 - a - b)) ∧
        coveredDemand (quadCost t p₂ (1 - b)) (quadCost t p₁ a) =
          b + (1 - a - b) / 2 + (p₁ - p₂) / (2 * t * (1 - a - b))) ∧
      ∀ p₁ p₂, IsNashPair (quadProfit₁ t c a b) (quadProfit₂ t c a b) p₁ p₂ ↔
        p₁ = c + t * (1 - a - b) * (1 + (a - b) / 3) ∧
          p₂ = c + t * (1 - a - b) * (1 + (b - a) / 3) :=
  ⟨fun _ _ h0 h1 => ⟨(eq_7_5 ht hab h0 h1).2, eq_7_6 ht hab h0 h1⟩,
    claim_7_1_g ht ha hb hab⟩

end TIO.ProductDifferentiation
