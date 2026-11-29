/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOProductDifferentiation.CostInvestment
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Review Exercises 27 and 31 (bundling, most-favored-nation clauses)

Tirole, *The Theory of Industrial Organization*, Review Exercises, Exercise 27 [7, 8]**
(pp. 467-468) and Exercise 31 [7, 8]** (pp. 468-469). Both are built on the linear city of
`TIOProductDifferentiation.LinearCity` with linear transport costs and firms at the extremes
(`linCost`, `coveredDemand`, `linProfit₁`, `linProfit₂`, the generic covered-market profit
`lcgProfit`, `lcg_nash_iff`) and on Exercise 7.2 (`ex72Reaction`, `exercise_7_2_i`).

**Exercise 27 (Whinston, bundling).** Market A is monopolised by firm 1 (a fraction `x` of the
consumers values A at `v̄`, the rest at `v_`, `v̄ > v_ > c_A`, `x(v̄ − c_A) < v_ − c_A`); market B
is a linear city with firms 1 and 2 at the extremes and cost `c_B`.
* `review_exercise_27_i`: `p_A = v_` (unique optimal price), the reaction curves
  `Rᵢ(pⱼ) = (pⱼ + c_B + t)/2` and the unique Nash equilibrium `p₁ = p₂ = c_B + t` in market B.
* `review_exercise_27_ii_a`: under bundling each A-type has its own cutoff location.
* `review_exercise_27_ii_b`: firm 1's bundle demand `[p₂ − (p̄ − vᵉ) + t]/2t`.
* `review_exercise_27_ii_c`: the new reaction curve `R̃₁(p₂) < R₁(p₂) + v_`, and `R̃₁(p₂)` is a
  global best response; `review_exercise_27_ii_c_eqm`: the bundling equilibrium
  `p̄ = c_A + c_B + t + w/3`, `p₂ = c_B + t − w/3`, `w = vᵉ − c_A`, profits `(t ± w/3)²/2t`.
* `review_exercise_27_ii_d`: precise content of "deterrence versus accommodation".

**Exercise 31 (DeGraba, MFN).** Two linear-city markets of lengths `l₁ ≥ l₂` with a unit mass of
consumers each; a market of length `l` is the unit city with transport rate `tl`
(`re31_rescale`).
* `review_exercise_31_i`: discriminatory equilibrium `p = c + tlᵢ`, profits `tlᵢ/2`.
* `review_exercise_31_ii_eqm`: the uniform-pricing equilibrium `p₀ = c + tH`,
  `H = 2l₁l₂/(l₁ + l₂)`, `pᵢ = c + t(H + lᵢ)/2`, for `l₁ ≤ 4l₂`
  (`review_exercise_31_ii_eqm_exact`: for `9l₁² ≤ 34l₁l₂ + 39l₂²`);
  `review_exercise_31_ii_eqm_fails`: it is not an equilibrium for `l₁ = 10`, `l₂ = 1`;
  `review_exercise_31_ii_unique`: it is the only uniform-pricing equilibrium;
  `review_exercise_31_ii_exists_iff`: one exists iff `9l₁² ≤ 34l₁l₂ + 39l₂²`
  (`l₁/l₂ ≤ (17 + 8√10)/9 ≈ 4.70`).
* `review_exercise_31_ii_a` to `review_exercise_31_ii_e`: no change when `l₁ = l₂`; prices
  fall in market 1 and rise in market 2; firm 0 loses; `H` falls with `l₁ − l₂` at fixed
  `l₁ + l₂`; banning discrimination raises transport costs (lowers welfare).

Departures (see `docs/corrections.md`): both bundling and uniform-pricing equilibria are proved
under explicit sufficient conditions (interior cutoffs and no profitable "abandon one segment"
deviation), which the book leaves implicit; "market 1 is more profitable" holds strictly only
for `l₁ > l₂`.
-/

namespace TIO.ProductDifferentiation

open TIO.ShortRunPriceCompetition

/-! ### Generic tools: covered-market demands at the extremes and two-part profits -/

/-- At the extremes, a firm at `0` with (effective) price `P` facing a rival at `1` with price
`q` has covered-market demand `clamp((q + t − P)/2t)`. -/
theorem re_cd₁ {t : ℝ} (ht : 0 < t) (P q : ℝ) :
    coveredDemand (linCost t P 0) (linCost t q 1) = clamp01 ((q + t - P) / (2 * t)) := by
  have h := lc_demand₁ (a := 0) (b := 0) ht (by norm_num) P q
  simp only [sub_zero] at h
  rw [(claim_7_1_a_remark t P q).1, h, lc_xq_zero ht]
  congr 1; ring

/-- The rival at `1` with price `q` against the firm at `0` with price `P`. -/
theorem re_cd₂ {t : ℝ} (ht : 0 < t) (P q : ℝ) :
    coveredDemand (linCost t q 1) (linCost t P 0) = clamp01 ((P + t - q) / (2 * t)) := by
  have h := lc_demand₂ (a := 0) (b := 0) ht (by norm_num) P q
  simp only [sub_zero] at h
  rw [(claim_7_1_a_remark t P q).2, h, lc_xq_zero ht]
  congr 1; field_simp; ring

theorem re_lcg_le_lin {T K C p q : ℝ} (hT : 0 < T) (hC : C ≤ p) (hp : p ≤ q + K) :
    lcgProfit T K C p q ≤ (p - C) * ((q + K - p) / (2 * T)) := by
  unfold lcgProfit
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have hz : 0 ≤ (q + K - p) / (2 * T) := div_nonneg (by linarith) (by positivity)
  unfold clamp01
  exact max_le (min_le_right _ _) hz

theorem re_lcg_nonpos {T K C p q : ℝ} (hp : p ≤ C) : lcgProfit T K C p q ≤ 0 := by
  unfold lcgProfit
  have := clamp01_nonneg ((q + K - p) / (2 * T))
  nlinarith

/-- **Two-part profits.** A price `m` that is interior for both parts, satisfies the first-order
condition of the sum, and beats every price at which one part sells nothing, is a global
maximiser of `a·Π(T₁, K₁, q₁) + b·Π(T₂, K₂, q₂)`. -/
theorem re_two_br {a b T₁ T₂ K₁ K₂ C q₁ q₂ m : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hm₁ : q₁ + K₁ - 2 * T₁ ≤ m) (hm₁' : m ≤ q₁ + K₁)
    (hm₂ : q₂ + K₂ - 2 * T₂ ≤ m) (hm₂' : m ≤ q₂ + K₂)
    (hfoc : a * (q₁ + K₁ + C - 2 * m) / (2 * T₁) + b * (q₂ + K₂ + C - 2 * m) / (2 * T₂) = 0)
    (hV : 0 ≤ a * lcgProfit T₁ K₁ C m q₁ + b * lcgProfit T₂ K₂ C m q₂)
    (hB₁ : ∀ p, q₂ + K₂ < p →
      a * lcgProfit T₁ K₁ C p q₁ ≤ a * lcgProfit T₁ K₁ C m q₁ + b * lcgProfit T₂ K₂ C m q₂)
    (hB₂ : ∀ p, q₁ + K₁ < p →
      b * lcgProfit T₂ K₂ C p q₂ ≤ a * lcgProfit T₁ K₁ C m q₁ + b * lcgProfit T₂ K₂ C m q₂)
    (p : ℝ) :
    a * lcgProfit T₁ K₁ C p q₁ + b * lcgProfit T₂ K₂ C p q₂ ≤
      a * lcgProfit T₁ K₁ C m q₁ + b * lcgProfit T₂ K₂ C m q₂ := by
  rcases le_or_gt p C with hpC | hpC
  · have h1 := re_lcg_nonpos (T := T₁) (K := K₁) (q := q₁) hpC
    have h2 := re_lcg_nonpos (T := T₂) (K := K₂) (q := q₂) hpC
    nlinarith
  rcases lt_or_ge (q₂ + K₂) p with h2 | h2
  · rw [lcg_high hT₂ h2.le, mul_zero, add_zero]; exact hB₁ p h2
  rcases lt_or_ge (q₁ + K₁) p with h1 | h1
  · rw [lcg_high hT₁ h1.le, mul_zero, zero_add]; exact hB₂ p h1
  have e₁ := mul_le_mul_of_nonneg_left (re_lcg_le_lin hT₁ hpC.le h1) ha
  have e₂ := mul_le_mul_of_nonneg_left (re_lcg_le_lin hT₂ hpC.le h2) hb
  rw [lcg_mid hT₁ hm₁ hm₁', lcg_mid hT₂ hm₂ hm₂']
  have key : (a * ((m - C) * ((q₁ + K₁ - m) / (2 * T₁))) +
      b * ((m - C) * ((q₂ + K₂ - m) / (2 * T₂)))) -
      (a * ((p - C) * ((q₁ + K₁ - p) / (2 * T₁))) +
      b * ((p - C) * ((q₂ + K₂ - p) / (2 * T₂)))) =
      (m - p) * (a * (q₁ + K₁ + C - 2 * m) / (2 * T₁) + b * (q₂ + K₂ + C - 2 * m) / (2 * T₂)) +
      (a / (2 * T₁) + b / (2 * T₂)) * (m - p) ^ 2 := by ring
  rw [hfoc, mul_zero, zero_add] at key
  have hsq : 0 ≤ (a / (2 * T₁) + b / (2 * T₂)) * (m - p) ^ 2 :=
    mul_nonneg (add_nonneg (div_nonneg ha (by positivity)) (div_nonneg hb (by positivity)))
      (sq_nonneg _)
  linarith

/-- **Mixtures.** With a common rival price `q`, `Kb ≤ Ka`, weights `x`, `1 − x` and
`Ke = x Ka + (1 − x) Kb`, the price `m = (q + Ke + C)/2` maximises
`x·Π(T, Ka) + (1 − x)·Π(T, Kb)` when both parts are interior at `m` and serving only the
`Ka` part (at its own optimum) earns no more: `x (q + Ka − C)² ≤ (q + Ke − C)²`. -/
theorem re_mix_br {x T Ka Kb Ke C q m : ℝ} (hT : 0 < T) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hK : Kb ≤ Ka) (hKe : Ke = x * Ka + (1 - x) * Kb) (hm : m = (q + Ke + C) / 2)
    (hm1 : q + Ka - 2 * T ≤ m) (hm2 : m ≤ q + Kb) (hu0 : 0 ≤ q + Ka - C)
    (hu4 : q + Ka - C ≤ 4 * T) (hux : x * (q + Ka - C) ^ 2 ≤ (q + Ke - C) ^ 2) :
    x * lcgProfit T Ka C m q + (1 - x) * lcgProfit T Kb C m q = (q + Ke - C) ^ 2 / (8 * T) ∧
      ∀ p, x * lcgProfit T Ka C p q + (1 - x) * lcgProfit T Kb C p q ≤
        x * lcgProfit T Ka C m q + (1 - x) * lcgProfit T Kb C m q := by
  have hval : x * lcgProfit T Ka C m q + (1 - x) * lcgProfit T Kb C m q =
      (q + Ke - C) ^ 2 / (8 * T) := by
    rw [lcg_mid hT hm1 (by linarith), lcg_mid hT (by linarith) hm2, hm, hKe]
    field_simp; ring
  refine ⟨hval, fun p => re_two_br hT hT hx0 (by linarith) hm1 (by linarith) (by linarith) hm2
    ?_ ?_ ?_ ?_ p⟩
  · rw [hm, hKe]; ring
  · rw [hval]; positivity
  · intro p _
    have hb := lcg_br_interior (K := Ka) (c := C) (q := q) hT hu0 hu4
    have h := hb.2.1 p
    rw [hb.1] at h
    rw [hval]
    calc x * lcgProfit T Ka C p q ≤ x * ((q + Ka - C) ^ 2 / (8 * T)) :=
          mul_le_mul_of_nonneg_left h hx0
      _ = x * (q + Ka - C) ^ 2 / (8 * T) := by ring
      _ ≤ (q + Ke - C) ^ 2 / (8 * T) := by gcongr
  · intro p hp
    rw [lcg_high hT (by linarith : q + Kb ≤ p), mul_zero, hval]
    positivity

/-! ### Review Exercise 27: bundling (Whinston) -/

/-- Market A demand (Exercise 27): everybody buys at `p ≤ v_`, only the fraction `x` of
high-valuation consumers at `v_ < p ≤ v̄`, nobody above `v̄`. -/
noncomputable def re27DemandA (x vbar vlow p : ℝ) : ℝ :=
  if p ≤ vlow then 1 else if p ≤ vbar then x else 0

/-- Firm 1's profit in market A. -/
noncomputable def re27ProfitA (x vbar vlow cA p : ℝ) : ℝ := (p - cA) * re27DemandA x vbar vlow p

/-- The average valuation `vᵉ = x v̄ + (1 − x) v_`. -/
noncomputable def re27Ve (x vbar vlow : ℝ) : ℝ := x * vbar + (1 - x) * vlow

/-- The cutoff location of the consumers of A-type `v` under bundling: firm 1 (at `0`) sells the
bundle at `p̄`, so its effective price for good B is `p̄ − v`; firm 2 (at `1`) charges `p₂`. -/
noncomputable def re27Cutoff (t pbar v p₂ : ℝ) : ℝ := (p₂ - (pbar - v) + t) / (2 * t)

/-- Firm 1's bundle demand: each A-type's covered-market demand at the effective price `p̄ − v`,
weighted by its population share (valuations in A independent of locations in B). -/
noncomputable def re27BundleDemand (t x vbar vlow pbar p₂ : ℝ) : ℝ :=
  x * coveredDemand (linCost t (pbar - vbar) 0) (linCost t p₂ 1) +
    (1 - x) * coveredDemand (linCost t (pbar - vlow) 0) (linCost t p₂ 1)

/-- Firm 1's profit from the bundle (unit cost `c_A + c_B`). -/
noncomputable def re27BundleProfit₁ (t x vbar vlow cA cB pbar p₂ : ℝ) : ℝ :=
  (pbar - cA - cB) * re27BundleDemand t x vbar vlow pbar p₂

/-- Firm 2's profit in market B (own price first) when firm 1 bundles. -/
noncomputable def re27BundleProfit₂ (t x vbar vlow cB p₂ pbar : ℝ) : ℝ :=
  (p₂ - cB) * (x * coveredDemand (linCost t p₂ 1) (linCost t (pbar - vbar) 0) +
    (1 - x) * coveredDemand (linCost t p₂ 1) (linCost t (pbar - vlow) 0))

/-- Firm 1's reaction curve under bundling, `R̃₁(p₂) = (p₂ + vᵉ + t + c_A + c_B)/2`. -/
noncomputable def re27BundleReaction (t x vbar vlow cA cB p₂ : ℝ) : ℝ :=
  (p₂ + re27Ve x vbar vlow + t + cA + cB) / 2

theorem re27_profit₁_eq {t : ℝ} (ht : 0 < t) (x vbar vlow cA cB pbar q : ℝ) :
    re27BundleProfit₁ t x vbar vlow cA cB pbar q =
      x * lcgProfit t (t + vbar) (cA + cB) pbar q +
        (1 - x) * lcgProfit t (t + vlow) (cA + cB) pbar q := by
  unfold re27BundleProfit₁ re27BundleDemand lcgProfit
  rw [re_cd₁ ht, re_cd₁ ht, show q + t - (pbar - vbar) = q + (t + vbar) - pbar by ring,
    show q + t - (pbar - vlow) = q + (t + vlow) - pbar by ring]
  ring

theorem re27_profit₂_eq {t : ℝ} (ht : 0 < t) (x vbar vlow cB p₂ pbar : ℝ) :
    re27BundleProfit₂ t x vbar vlow cB p₂ pbar =
      (1 - x) * lcgProfit t (t - vlow) cB p₂ pbar + x * lcgProfit t (t - vbar) cB p₂ pbar := by
  unfold re27BundleProfit₂ lcgProfit
  rw [re_cd₂ ht, re_cd₂ ht, show pbar - vbar + t - p₂ = pbar + (t - vbar) - p₂ by ring,
    show pbar - vlow + t - p₂ = pbar + (t - vlow) - p₂ by ring]
  ring

/-- **Review Exercise 27 (i)** (Tirole, p. 467). Selling separately: (a) in market A the price
`p_A = v_` is optimal, uniquely, with profit `v_ − c_A` (serving only the high types earns at
most `x(v̄ − c_A) < v_ − c_A`); (b) in market B the reaction curves are
`Rᵢ(pⱼ) = (pⱼ + c_B + t)/2`, global best responses for `c_B − t ≤ pⱼ ≤ c_B + 3t`; (c) the
unique Nash equilibrium is `p₁ = p₂ = c_B + t`, with profit `t/2` each. -/
theorem review_exercise_27_i {t x vbar vlow cA cB : ℝ} (ht : 0 < t) (hx0 : 0 ≤ x)
    (hcA : cA < vlow) (hW : x * (vbar - cA) < vlow - cA) :
    re27ProfitA x vbar vlow cA vlow = vlow - cA ∧
      (∀ p, p ≠ vlow → re27ProfitA x vbar vlow cA p < re27ProfitA x vbar vlow cA vlow) ∧
      (∀ q, ex72Reaction t cB q = (q + cB + t) / 2) ∧
      (∀ q, cB - t ≤ q → q ≤ cB + 3 * t → ∀ p,
        linProfit₁ t cB p q ≤ linProfit₁ t cB (ex72Reaction t cB q) q ∧
          linProfit₂ t cB p q ≤ linProfit₂ t cB (ex72Reaction t cB q) q) ∧
      (∀ p₁ p₂, IsNashPair (linProfit₁ t cB) (linProfit₂ t cB) p₁ p₂ ↔
        p₁ = cB + t ∧ p₂ = cB + t) ∧
      linProfit₁ t cB (cB + t) (cB + t) = t / 2 ∧ linProfit₂ t cB (cB + t) (cB + t) = t / 2 := by
  have hval : re27ProfitA x vbar vlow cA vlow = vlow - cA := by
    simp only [re27ProfitA, re27DemandA, le_refl, ↓reduceIte, mul_one]
  have hR := exercise_7_2_i_reaction ht cB cB
  have hN := exercise_7_2_i (c₁ := cB) (c₂ := cB) ht
    (by rw [sub_self, abs_zero]; positivity)
  have hP : ex72Price t cB cB = cB + t := by unfold ex72Price; ring
  have hPr : ex72Profit t cB cB = t / 2 := by unfold ex72Profit; field_simp; ring
  refine ⟨hval, fun p hp => ?_, fun q => by unfold ex72Reaction; ring,
    fun q h1 h2 p => ⟨(hR.2.1 q h1 h2 p).1, (hR.2.2 q h1 h2 p).1⟩, fun p₁ p₂ => ?_, ?_, ?_⟩
  · rw [hval]
    by_cases h1 : p ≤ vlow
    · simp only [re27ProfitA, re27DemandA, h1, ↓reduceIte, mul_one]
      exact lt_of_le_of_ne (by linarith) (by intro h; exact hp (by linarith))
    by_cases h2 : p ≤ vbar
    · simp only [re27ProfitA, re27DemandA, h1, h2, ↓reduceIte]
      nlinarith
    · simp only [re27ProfitA, re27DemandA, h1, h2, ↓reduceIte, mul_zero]
      linarith
  · rw [hN.1, hP]
  · have := hN.2.2.2.2.2.1; rwa [hP, hPr] at this
  · have := hN.2.2.2.2.2.2; rwa [hP, hPr] at this

/-- **Review Exercise 27 (ii), first part** (Tirole, pp. 467-468). Firm 1 bundles and firm 2
enters: a consumer of A-type `v` at `y ∈ [0, 1]` prefers the bundle iff `y` lies left of her
type's cutoff `(p₂ − (p̄ − v) + t)/2t`; there are two cutoff locations, the high types'
strictly to the right of the low types', `x̄ − x_ = (v̄ − v_)/2t`. -/
theorem review_exercise_27_ii_a {t vbar vlow pbar p₂ : ℝ} (ht : 0 < t) (hv : vlow < vbar) :
    (∀ v y, y ∈ Set.Icc (0 : ℝ) 1 →
      (linCost t (pbar - v) 0 y ≤ linCost t p₂ 1 y ↔ y ≤ re27Cutoff t pbar v p₂)) ∧
      re27Cutoff t pbar vbar p₂ - re27Cutoff t pbar vlow p₂ = (vbar - vlow) / (2 * t) ∧
      re27Cutoff t pbar vlow p₂ < re27Cutoff t pbar vbar p₂ := by
  refine ⟨fun v y hy => ?_, by unfold re27Cutoff; field_simp; ring, ?_⟩
  · unfold linCost re27Cutoff
    rw [sub_zero, abs_of_nonneg hy.1, abs_of_nonpos (by linarith [hy.2]),
      le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  · unfold re27Cutoff
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    linarith

/-- **Review Exercise 27 (ii), second part** (Tirole, p. 468). Firm 1's bundle demand is the
population-weighted sum of the two types' demands `clamp(cutoff)`; when both cutoffs lie in
`[0, 1]` it equals `[p₂ − (p̄ − vᵉ) + t]/2t`, `vᵉ = x v̄ + (1 − x) v_`. -/
theorem review_exercise_27_ii_b {t x vbar vlow pbar p₂ : ℝ} (ht : 0 < t) (hv : vlow ≤ vbar) :
    re27BundleDemand t x vbar vlow pbar p₂ =
        x * clamp01 (re27Cutoff t pbar vbar p₂) + (1 - x) * clamp01 (re27Cutoff t pbar vlow p₂) ∧
      (0 ≤ re27Cutoff t pbar vlow p₂ → re27Cutoff t pbar vbar p₂ ≤ 1 →
        re27BundleDemand t x vbar vlow pbar p₂ =
          (p₂ - (pbar - re27Ve x vbar vlow) + t) / (2 * t)) := by
  have hd : re27BundleDemand t x vbar vlow pbar p₂ =
      x * clamp01 (re27Cutoff t pbar vbar p₂) + (1 - x) * clamp01 (re27Cutoff t pbar vlow p₂) := by
    unfold re27BundleDemand re27Cutoff
    rw [re_cd₁ ht, re_cd₁ ht, show p₂ + t - (pbar - vbar) = p₂ - (pbar - vbar) + t by ring,
      show p₂ + t - (pbar - vlow) = p₂ - (pbar - vlow) + t by ring]
  refine ⟨hd, fun h0 h1 => ?_⟩
  have hle : re27Cutoff t pbar vlow p₂ ≤ re27Cutoff t pbar vbar p₂ := by
    unfold re27Cutoff; gcongr
  rw [hd, clamp01_of_mem (by linarith) h1, clamp01_of_mem h0 (by linarith)]
  unfold re27Cutoff re27Ve; field_simp; ring

/-- **Review Exercise 27 (ii), third part** (Tirole, p. 468). (a) Firm 1's new reaction curve
`R̃₁(p₂) = (p₂ + vᵉ + t + c_A + c_B)/2` satisfies `R̃₁(p₂) < R₁(p₂) + v_` for every `p₂`
(`R̃₁ − R₁ − v_ = (vᵉ + c_A − 2v_)/2 < 0` by `x(v̄ − c_A) < v_ − c_A`); (b) `R̃₁(p₂)` is a global
best response to `p₂`, earning `(p₂ + t + vᵉ − c_A − c_B)²/8t`, whenever both cutoffs are
interior at `R̃₁(p₂)` and serving only the high types is not better. -/
theorem review_exercise_27_ii_c {t x vbar vlow cA cB : ℝ} (ht : 0 < t) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hv : vlow < vbar) (hcA : cA < vlow) (hW : x * (vbar - cA) < vlow - cA) :
    (∀ p₂, re27BundleReaction t x vbar vlow cA cB p₂ < ex72Reaction t cB p₂ + vlow) ∧
      ∀ q, 0 ≤ re27Cutoff t (re27BundleReaction t x vbar vlow cA cB q) vlow q →
        re27Cutoff t (re27BundleReaction t x vbar vlow cA cB q) vbar q ≤ 1 →
        q + t + vbar - cA - cB ≤ 4 * t →
        x * (q + t + vbar - cA - cB) ^ 2 ≤ (q + t + re27Ve x vbar vlow - cA - cB) ^ 2 →
        re27BundleProfit₁ t x vbar vlow cA cB (re27BundleReaction t x vbar vlow cA cB q) q =
            (q + t + re27Ve x vbar vlow - cA - cB) ^ 2 / (8 * t) ∧
          ∀ p, re27BundleProfit₁ t x vbar vlow cA cB p q ≤
            re27BundleProfit₁ t x vbar vlow cA cB (re27BundleReaction t x vbar vlow cA cB q) q := by
  refine ⟨fun p₂ => ?_, fun q h0 h1 h4 hx => ?_⟩
  · unfold re27BundleReaction ex72Reaction re27Ve
    nlinarith [mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ vlow - cA)]
  · unfold re27Cutoff re27BundleReaction at h0 h1
    rw [le_div_iff₀ (by positivity), zero_mul] at h0
    rw [div_le_iff₀ (by positivity), one_mul] at h1
    have hve : re27Ve x vbar vlow - vlow = x * (vbar - vlow) := by unfold re27Ve; ring
    have hvb : vlow ≤ re27Ve x vbar vlow := by nlinarith
    have hm := re_mix_br (x := x) (T := t) (Ka := t + vbar) (Kb := t + vlow)
      (Ke := t + re27Ve x vbar vlow) (C := cA + cB) (q := q)
      (m := (q + re27Ve x vbar vlow + t + cA + cB) / 2) ht hx0 hx1 (by linarith)
      (by unfold re27Ve; ring) (by ring) (by linarith) (by linarith) (by linarith) (by linarith)
      (by convert hx using 2 <;> ring)
    simp only [re27_profit₁_eq ht]
    unfold re27BundleReaction
    refine ⟨?_, hm.2⟩
    rw [hm.1]; ring

/-- **Review Exercise 27 (ii), the bundling equilibrium** (Tirole, p. 468; derived for (ii d)).
Write `α = v_ − c_A`, `β = v̄ − c_A`, `w = vᵉ − c_A`. If `w < 3t`, both cutoffs are interior
(`2w/3 − α ≤ t`, `β − 2w/3 ≤ t`) and neither firm gains by serving only one A-type
(`x(2t − w/3 + β)² ≤ (2t + 2w/3)²`, `(1 − x)(2t + w/3 − α)² ≤ (2t − 2w/3)²`), then
`p̄ = c_A + c_B + t + w/3`, `p₂ = c_B + t − w/3` is a Nash equilibrium of the post-entry price
game under bundling, with profits `(t + w/3)²/2t` for firm 1 and `(t − w/3)²/2t` for firm 2. -/
theorem review_exercise_27_ii_c_eqm {t x vbar vlow cA cB : ℝ} (ht : 0 < t) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hv : vlow < vbar) (hcA : cA < vlow)
    (hw3 : re27Ve x vbar vlow - cA < 3 * t)
    (hHa : 2 * (re27Ve x vbar vlow - cA) / 3 - (vlow - cA) ≤ t)
    (hHb : vbar - cA - 2 * (re27Ve x vbar vlow - cA) / 3 ≤ t)
    (hX1 : x * (2 * t - (re27Ve x vbar vlow - cA) / 3 + (vbar - cA)) ^ 2 ≤
      (2 * t + 2 * (re27Ve x vbar vlow - cA) / 3) ^ 2)
    (hX2 : (1 - x) * (2 * t + (re27Ve x vbar vlow - cA) / 3 - (vlow - cA)) ^ 2 ≤
      (2 * t - 2 * (re27Ve x vbar vlow - cA) / 3) ^ 2) :
    IsNashPair (re27BundleProfit₁ t x vbar vlow cA cB) (re27BundleProfit₂ t x vbar vlow cB)
        (cA + cB + t + (re27Ve x vbar vlow - cA) / 3) (cB + t - (re27Ve x vbar vlow - cA) / 3) ∧
      re27BundleProfit₁ t x vbar vlow cA cB (cA + cB + t + (re27Ve x vbar vlow - cA) / 3)
          (cB + t - (re27Ve x vbar vlow - cA) / 3) =
        (t + (re27Ve x vbar vlow - cA) / 3) ^ 2 / (2 * t) ∧
      re27BundleProfit₂ t x vbar vlow cB (cB + t - (re27Ve x vbar vlow - cA) / 3)
          (cA + cB + t + (re27Ve x vbar vlow - cA) / 3) =
        (t - (re27Ve x vbar vlow - cA) / 3) ^ 2 / (2 * t) := by
  have hve : re27Ve x vbar vlow - vlow = x * (vbar - vlow) := by unfold re27Ve; ring
  have hvb : vlow ≤ re27Ve x vbar vlow := by nlinarith
  set w := re27Ve x vbar vlow - cA with hw
  have h1 := re_mix_br (x := x) (T := t) (Ka := t + vbar) (Kb := t + vlow)
    (Ke := t + re27Ve x vbar vlow) (C := cA + cB) (q := cB + t - w / 3)
    (m := cA + cB + t + w / 3) ht hx0 hx1 (by linarith) (by unfold re27Ve; ring)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by convert hX1 using 2 <;> linarith)
  have h2 := re_mix_br (x := 1 - x) (T := t) (Ka := t - vlow) (Kb := t - vbar)
    (Ke := t - re27Ve x vbar vlow) (C := cB) (q := cA + cB + t + w / 3)
    (m := cB + t - w / 3) ht (by linarith) (by linarith) (by linarith) (by unfold re27Ve; ring)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by convert hX2 using 2 <;> linarith)
  simp only [sub_sub_cancel] at h2
  refine ⟨⟨fun b => ?_, fun b => ?_⟩, ?_, ?_⟩
  · simp only [re27_profit₁_eq ht]; exact h1.2 b
  · simp only [re27_profit₂_eq ht]; exact h2.2 b
  · rw [re27_profit₁_eq ht, h1.1]
    rw [show cB + t - w / 3 + (t + re27Ve x vbar vlow) - (cA + cB) = 2 * (t + w / 3) by
      linarith]
    field_simp; ring
  · rw [re27_profit₂_eq ht, h2.1]
    rw [show cA + cB + t + w / 3 + (t - re27Ve x vbar vlow) - cB = 2 * (t - w / 3) by
      linarith]
    field_simp; ring

/-- A concrete instance of the bundling equilibrium: `t = 1`, `c_A = c_B = 0`, `x = 1/2`,
`v_ = 1`, `v̄ = 3/2` (so `x(v̄ − c_A) = 3/4 < 1 = v_ − c_A`); `w = 5/4`, `p̄ = 17/12`,
`p₂ = 7/12`. -/
theorem review_exercise_27_ii_c_eqm_instance :
    (1 / 2 : ℝ) * (3 / 2 - 0) < 1 - 0 ∧
      IsNashPair (re27BundleProfit₁ 1 (1 / 2) (3 / 2) 1 0 0)
        (re27BundleProfit₂ 1 (1 / 2) (3 / 2) 1 0)
        (0 + 0 + 1 + (re27Ve (1 / 2) (3 / 2) 1 - 0) / 3)
        (0 + 1 - (re27Ve (1 / 2) (3 / 2) 1 - 0) / 3) ∧
      re27Ve (1 / 2) (3 / 2) 1 - 0 = 5 / 4 := by
  have hve : re27Ve (1 / 2) (3 / 2) 1 = 5 / 4 := by unfold re27Ve; norm_num
  refine ⟨by norm_num, (review_exercise_27_ii_c_eqm (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_).1, by rw [hve]; norm_num⟩ <;>
    rw [hve] <;> norm_num

/-- **Review Exercise 27 (ii), last part** (Tirole, p. 468; verbal: "informally determine whether
bundling is good for entry deterrence and for entry accommodation"). The precise content, at the
equilibria of `review_exercise_27_i` and `review_exercise_27_ii_c_eqm`, with `w = vᵉ − c_A`:
(a) bundling strictly lowers firm 2's post-entry profit, `(t − w/3)²/2t < t/2`;
(b) so for every entry cost `F` with `(t − w/3)²/2t < F ≤ t/2`, firm 2 enters without bundling
but not with it — a credible bundling commitment deters entry;
(c) if entry is accommodated, bundling strictly lowers firm 1's profit:
`(t + w/3)²/2t < (v_ − c_A) + t/2`. -/
theorem review_exercise_27_ii_d {t x vbar vlow cA : ℝ} (ht : 0 < t) (hx0 : 0 ≤ x)
    (hv : vlow < vbar) (hcA : cA < vlow) (hW : x * (vbar - cA) < vlow - cA)
    (hw3 : re27Ve x vbar vlow - cA < 3 * t) :
    (t - (re27Ve x vbar vlow - cA) / 3) ^ 2 / (2 * t) < t / 2 ∧
      (∀ F, (t - (re27Ve x vbar vlow - cA) / 3) ^ 2 / (2 * t) < F → F ≤ t / 2 →
        (t - (re27Ve x vbar vlow - cA) / 3) ^ 2 / (2 * t) - F < 0 ∧ 0 ≤ t / 2 - F) ∧
      (t + (re27Ve x vbar vlow - cA) / 3) ^ 2 / (2 * t) < (vlow - cA) + t / 2 := by
  have hw0 : 0 < re27Ve x vbar vlow - cA := by
    unfold re27Ve; nlinarith
  have hw2 : re27Ve x vbar vlow - cA < 2 * (vlow - cA) := by
    unfold re27Ve; nlinarith [mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ vlow - cA)]
  set w := re27Ve x vbar vlow - cA
  refine ⟨?_, fun F h1 h2 => ⟨by linarith, by linarith⟩, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-! ### Review Exercise 31: most-favored-nation clauses (DeGraba) -/

/-- The harmonic mean `H = 2l₁l₂/(l₁ + l₂)`, which fixes the uniform price `c + tH`. -/
noncomputable def re31H (l₁ l₂ : ℝ) : ℝ := 2 * l₁ * l₂ / (l₁ + l₂)

/-- The location of the indifferent consumer in a market of length `l` (firm 0 at `0` charging
`p₀`, the local firm at `l` charging `p`): `(p − p₀ + tl)/2t`. -/
noncomputable def re31Cutoff (t l p₀ p : ℝ) : ℝ := (p - p₀ + t * l) / (2 * t)

/-- Nash equilibrium with price discrimination: firm 0 chooses one price per market, firm `i`
(the local firm at the other extremity of market `i`) its own price. Market `i` of length `lᵢ`
is the unit city with transport rate `t lᵢ` (`re31_rescale`). -/
def re31IsDiscNash (t c l₁ l₂ p₀₁ p₀₂ p₁ p₂ : ℝ) : Prop :=
  (∀ a b, linProfit₁ (t * l₁) c a p₁ + linProfit₁ (t * l₂) c b p₂ ≤
      linProfit₁ (t * l₁) c p₀₁ p₁ + linProfit₁ (t * l₂) c p₀₂ p₂) ∧
    (∀ b, linProfit₂ (t * l₁) c b p₀₁ ≤ linProfit₂ (t * l₁) c p₁ p₀₁) ∧
    ∀ b, linProfit₂ (t * l₂) c b p₀₂ ≤ linProfit₂ (t * l₂) c p₂ p₀₂

/-- Nash equilibrium under a most-favored-nation clause: firm 0 charges one price in both
markets. -/
def re31IsUnifNash (t c l₁ l₂ p₀ p₁ p₂ : ℝ) : Prop :=
  (∀ a, linProfit₁ (t * l₁) c a p₁ + linProfit₁ (t * l₂) c a p₂ ≤
      linProfit₁ (t * l₁) c p₀ p₁ + linProfit₁ (t * l₂) c p₀ p₂) ∧
    (∀ b, linProfit₂ (t * l₁) c b p₀ ≤ linProfit₂ (t * l₁) c p₁ p₀) ∧
    ∀ b, linProfit₂ (t * l₂) c b p₀ ≤ linProfit₂ (t * l₂) c p₂ p₀

/-- A market of length `l`, consumers uniform with unit total mass: the consumer at `y ∈ [0, l]`
weakly prefers firm 0 iff `y ≤ (p − p₀ + tl)/2t`; rescaling `y = l s` makes it the unit city
with transport rate `tl`, and firm 0's demand (a mass) is `clamp(cutoff / l)`. -/
theorem re31_rescale {t l p₀ p : ℝ} (ht : 0 < t) (hl : 0 < l) :
    (∀ y, 0 ≤ y → y ≤ l →
      (p₀ + t * y ≤ p + t * (l - y) ↔ y ≤ re31Cutoff t l p₀ p) ∧
      (p₀ + t * y ≤ p + t * (l - y) ↔ linCost (t * l) p₀ 0 (y / l) ≤ linCost (t * l) p 1 (y / l))) ∧
      coveredDemand (linCost (t * l) p₀ 0) (linCost (t * l) p 1) =
        clamp01 (re31Cutoff t l p₀ p / l) := by
  refine ⟨fun y hy0 hyl => ⟨?_, ?_⟩, ?_⟩
  · unfold re31Cutoff
    rw [le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  · unfold linCost
    have h1 : y / l ≤ 1 := (div_le_one hl).2 hyl
    rw [sub_zero, abs_of_nonneg (div_nonneg hy0 hl.le), abs_of_nonpos (by linarith),
      show t * l * (y / l) = t * y by field_simp,
      show t * l * -(y / l - 1) = t * (l - y) by field_simp; ring]
  · rw [re_cd₁ (mul_pos ht hl)]
    unfold re31Cutoff
    congr 1; field_simp; ring

theorem re31_lcg {t l : ℝ} (ht : 0 < t) (hl : 0 < l) (c : ℝ) :
    linProfit₁ (t * l) c = lcgProfit (t * l) (t * l) c ∧
      linProfit₂ (t * l) c = lcgProfit (t * l) (t * l) c :=
  ci_linProfit_lcg (mul_pos ht hl) c

theorem re31_eq_profit {T c : ℝ} (hT : 0 < T) : lcgProfit T T c (c + T) (c + T) = T / 2 := by
  rw [lcg_mid hT (by linarith) (by linarith)]; field_simp; ring

/-- **Review Exercise 31 (i)** (Tirole, pp. 468-469). With price discrimination the Nash
equilibria in prices are exactly `p₀ᵢ = pᵢ = c + tlᵢ` in each market; each firm earns `tlᵢ/2`
in market `i`. Market 1 is at least as profitable as market 2 (`l₁ ≥ l₂`), strictly so iff
`l₁ > l₂`. -/
theorem review_exercise_31_i {t c l₁ l₂ : ℝ} (ht : 0 < t) (hl₂ : 0 < l₂) (hl : l₂ ≤ l₁) :
    (∀ p₀₁ p₀₂ p₁ p₂, re31IsDiscNash t c l₁ l₂ p₀₁ p₀₂ p₁ p₂ ↔
      p₀₁ = c + t * l₁ ∧ p₁ = c + t * l₁ ∧ p₀₂ = c + t * l₂ ∧ p₂ = c + t * l₂) ∧
      linProfit₁ (t * l₁) c (c + t * l₁) (c + t * l₁) = t * l₁ / 2 ∧
      linProfit₂ (t * l₁) c (c + t * l₁) (c + t * l₁) = t * l₁ / 2 ∧
      linProfit₁ (t * l₂) c (c + t * l₂) (c + t * l₂) = t * l₂ / 2 ∧
      linProfit₂ (t * l₂) c (c + t * l₂) (c + t * l₂) = t * l₂ / 2 ∧
      t * l₂ / 2 ≤ t * l₁ / 2 ∧ (t * l₂ / 2 < t * l₁ / 2 ↔ l₂ < l₁) := by
  have hl₁ : 0 < l₁ := by linarith
  have hT₁ : 0 < t * l₁ := mul_pos ht hl₁
  have hT₂ : 0 < t * l₂ := mul_pos ht hl₂
  obtain ⟨e₁, f₁⟩ := re31_lcg ht hl₁ c
  obtain ⟨e₂, f₂⟩ := re31_lcg ht hl₂ c
  refine ⟨fun p₀₁ p₀₂ p₁ p₂ => ?_, ?_, ?_, ?_, ?_, by nlinarith, ?_⟩
  · unfold re31IsDiscNash
    rw [e₁, e₂, f₁, f₂]
    constructor
    · rintro ⟨h0, h1, h2⟩
      have n1 : IsNashPair (lcgProfit (t * l₁) (t * l₁) c) (lcgProfit (t * l₁) (t * l₁) c)
          p₀₁ p₁ := ⟨fun a => by linarith [h0 a p₀₂], h1⟩
      have n2 : IsNashPair (lcgProfit (t * l₂) (t * l₂) c) (lcgProfit (t * l₂) (t * l₂) c)
          p₀₂ p₂ := ⟨fun b => by linarith [h0 p₀₁ b], h2⟩
      obtain ⟨a1, a2⟩ := (lcg_nash_iff hT₁ hT₁ hT₁ (by ring) p₀₁ p₁).1 n1
      obtain ⟨b1, b2⟩ := (lcg_nash_iff hT₂ hT₂ hT₂ (by ring) p₀₂ p₂).1 n2
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      have n1 := (lcg_nash_iff hT₁ hT₁ hT₁ (by ring) (c + t * l₁) (c + t * l₁)).2
        ⟨by ring, by ring⟩
      have n2 := (lcg_nash_iff hT₂ hT₂ hT₂ (by ring) (c + t * l₂) (c + t * l₂)).2
        ⟨by ring, by ring⟩
      exact ⟨fun a b => add_le_add (n1.1 a) (n2.1 b), n1.2, n2.2⟩
  · rw [e₁]; exact re31_eq_profit hT₁
  · rw [f₁]; exact re31_eq_profit hT₁
  · rw [e₂]; exact re31_eq_profit hT₂
  · rw [f₂]; exact re31_eq_profit hT₂
  · constructor
    · intro h; by_contra h'; push Not at h'; nlinarith
    · intro h; nlinarith

/-- Facts about the harmonic mean `H` for `0 < l₂ ≤ l₁`. -/
theorem re31_H_facts {l₁ l₂ : ℝ} (hl₂ : 0 < l₂) (hl : l₂ ≤ l₁) :
    re31H l₁ l₂ * (l₁ + l₂) = 2 * l₁ * l₂ ∧ l₂ ≤ re31H l₁ l₂ ∧ re31H l₁ l₂ ≤ l₁ ∧
      re31H l₁ l₂ ≤ (l₁ + l₂) / 2 ∧
      (l₂ < l₁ → l₂ < re31H l₁ l₂ ∧ re31H l₁ l₂ < l₁ ∧ re31H l₁ l₂ < (l₁ + l₂) / 2) := by
  have hs : 0 < l₁ + l₂ := by linarith
  have hmul : re31H l₁ l₂ * (l₁ + l₂) = 2 * l₁ * l₂ := by
    unfold re31H; field_simp
  refine ⟨hmul, ?_, ?_, ?_, fun h => ⟨?_, ?_, ?_⟩⟩
  · refine le_of_mul_le_mul_right ?_ hs; rw [hmul]; nlinarith
  · refine le_of_mul_le_mul_right ?_ hs; rw [hmul]; nlinarith
  · refine le_of_mul_le_mul_right ?_ hs; rw [hmul]; nlinarith [sq_nonneg (l₁ - l₂)]
  · refine lt_of_mul_lt_mul_right ?_ hs.le; rw [hmul]; nlinarith
  · refine lt_of_mul_lt_mul_right ?_ hs.le; rw [hmul]; nlinarith
  · refine lt_of_mul_lt_mul_right ?_ hs.le; rw [hmul]
    nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h)]

/-- The "abandon market 2" bound: `(H + 3l₁)² ≤ 32Hl₁` iff `9l₁² ≤ 34l₁l₂ + 39l₂²`. -/
theorem re31_key {l₁ l₂ : ℝ} (hl₂ : 0 < l₂) (hl : l₂ ≤ l₁) :
    (9 * l₁ ^ 2 ≤ 34 * l₁ * l₂ + 39 * l₂ ^ 2 ↔
      (re31H l₁ l₂ + 3 * l₁) ^ 2 ≤ 32 * re31H l₁ l₂ * l₁) := by
  have hl₁ : 0 < l₁ := by linarith
  have hs : 0 < l₁ + l₂ := by linarith
  have hmul : re31H l₁ l₂ * (l₁ + l₂) = 2 * l₁ * l₂ := (re31_H_facts hl₂ hl).1
  set H := re31H l₁ l₂
  have e1 : (H + 3 * l₁) ^ 2 * (l₁ + l₂) ^ 2 = l₁ ^ 2 * (3 * l₁ + 5 * l₂) ^ 2 := by
    have : (H + 3 * l₁) * (l₁ + l₂) = l₁ * (3 * l₁ + 5 * l₂) := by linear_combination hmul
    rw [← mul_pow, this, mul_pow]
  have e2 : 32 * H * l₁ * (l₁ + l₂) ^ 2 = l₁ ^ 2 * (64 * l₂ * (l₁ + l₂)) := by
    linear_combination (32 * l₁ * (l₁ + l₂)) * hmul
  have hsq : 0 < (l₁ + l₂) ^ 2 := by positivity
  have hl1 : 0 < l₁ ^ 2 := by positivity
  constructor
  · intro h
    have h' : (H + 3 * l₁) ^ 2 * (l₁ + l₂) ^ 2 ≤ 32 * H * l₁ * (l₁ + l₂) ^ 2 := by
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hl1.le
    exact le_of_mul_le_mul_right h' hsq
  · intro h
    have h' := mul_le_mul_of_nonneg_right h hsq.le
    rw [e1, e2] at h'
    have := le_of_mul_le_mul_left h' hl1
    nlinarith

/-- **Review Exercise 31 (ii), the uniform-pricing equilibrium** (Tirole, p. 469; derived),
exact form. Under a most-favored-nation clause with `0 < l₂ ≤ l₁` and
`9l₁² ≤ 34l₁l₂ + 39l₂²` (i.e. `l₁/l₂ ≤ (17 + 8√10)/9 ≈ 4.70`), firm 0's uniform price
`p₀ = c + tH`, `H = 2l₁l₂/(l₁ + l₂)`, and the local prices `pᵢ = c + t(H + lᵢ)/2` form a Nash
equilibrium (global best responses). Firm 0 earns `tH`, firm `i` earns `t(H + lᵢ)²/8lᵢ`, and
firm 0's share of market `i` is `(3lᵢ − H)/4lᵢ`. The bound is exact:
`review_exercise_31_ii_exists_iff`. -/
theorem review_exercise_31_ii_eqm_exact {t c l₁ l₂ : ℝ} (ht : 0 < t) (hl₂ : 0 < l₂) (hl : l₂ ≤ l₁)
    (h9 : 9 * l₁ ^ 2 ≤ 34 * l₁ * l₂ + 39 * l₂ ^ 2) :
    re31IsUnifNash t c l₁ l₂ (c + t * re31H l₁ l₂) (c + t * (re31H l₁ l₂ + l₁) / 2)
        (c + t * (re31H l₁ l₂ + l₂) / 2) ∧
      linProfit₁ (t * l₁) c (c + t * re31H l₁ l₂) (c + t * (re31H l₁ l₂ + l₁) / 2) +
          linProfit₁ (t * l₂) c (c + t * re31H l₁ l₂) (c + t * (re31H l₁ l₂ + l₂) / 2) =
        t * re31H l₁ l₂ ∧
      linProfit₂ (t * l₁) c (c + t * (re31H l₁ l₂ + l₁) / 2) (c + t * re31H l₁ l₂) =
        t * (re31H l₁ l₂ + l₁) ^ 2 / (8 * l₁) ∧
      linProfit₂ (t * l₂) c (c + t * (re31H l₁ l₂ + l₂) / 2) (c + t * re31H l₁ l₂) =
        t * (re31H l₁ l₂ + l₂) ^ 2 / (8 * l₂) ∧
      coveredDemand (linCost (t * l₁) (c + t * re31H l₁ l₂) 0)
          (linCost (t * l₁) (c + t * (re31H l₁ l₂ + l₁) / 2) 1) =
        (3 * l₁ - re31H l₁ l₂) / (4 * l₁) ∧
      coveredDemand (linCost (t * l₂) (c + t * re31H l₁ l₂) 0)
          (linCost (t * l₂) (c + t * (re31H l₁ l₂ + l₂) / 2) 1) =
        (3 * l₂ - re31H l₁ l₂) / (4 * l₂) := by
  have hl₁ : 0 < l₁ := by linarith
  have hT₁ : 0 < t * l₁ := mul_pos ht hl₁
  have hT₂ : 0 < t * l₂ := mul_pos ht hl₂
  obtain ⟨hmul, hH2, hH1, -, -⟩ := re31_H_facts hl₂ hl
  obtain ⟨e₁, f₁⟩ := re31_lcg ht hl₁ c
  obtain ⟨e₂, f₂⟩ := re31_lcg ht hl₂ c
  set H := re31H l₁ l₂ with hH
  have hH0 : 0 < H := by linarith
  -- `H ≤ 2 l₂`
  have hH22 : H ≤ 2 * l₂ := by
    refine le_of_mul_le_mul_right ?_ (by linarith : 0 < l₁ + l₂); rw [hmul]; nlinarith
  have tH1 : t * H ≤ t * l₁ := mul_le_mul_of_nonneg_left hH1 ht.le
  have tH2 : t * H ≤ t * (2 * l₂) := mul_le_mul_of_nonneg_left hH22 ht.le
  have tH2' : t * l₂ ≤ t * H := mul_le_mul_of_nonneg_left hH2 ht.le
  have tl : t * l₂ ≤ t * l₁ := mul_le_mul_of_nonneg_left hl ht.le
  -- firm 0's value at the candidate
  have hval : 1 * lcgProfit (t * l₁) (t * l₁) c (c + t * H) (c + t * (H + l₁) / 2) +
      1 * lcgProfit (t * l₂) (t * l₂) c (c + t * H) (c + t * (H + l₂) / 2) = t * H := by
    rw [lcg_mid (K := t * l₁) (c := c) (p := c + t * H) (q := c + t * (H + l₁) / 2) hT₁
      (by linarith) (by linarith),
      lcg_mid (K := t * l₂) (c := c) (p := c + t * H) (q := c + t * (H + l₂) / 2) hT₂
      (by linarith) (by linarith)]
    have hs : l₁ + l₂ ≠ 0 := by linarith
    rw [hH, re31H]; field_simp; ring
  have hfoc : 1 * (c + t * (H + l₁) / 2 + t * l₁ + c - 2 * (c + t * H)) / (2 * (t * l₁)) +
      1 * (c + t * (H + l₂) / 2 + t * l₂ + c - 2 * (c + t * H)) / (2 * (t * l₂)) = 0 := by
    have hs : l₁ + l₂ ≠ 0 := by linarith
    rw [hH, re31H]; field_simp; ring
  have hkey : (H + 3 * l₁) ^ 2 ≤ 32 * H * l₁ := (re31_key hl₂ hl).1 h9
  have hbr0 : ∀ a, 1 * lcgProfit (t * l₁) (t * l₁) c a (c + t * (H + l₁) / 2) +
      1 * lcgProfit (t * l₂) (t * l₂) c a (c + t * (H + l₂) / 2) ≤
      1 * lcgProfit (t * l₁) (t * l₁) c (c + t * H) (c + t * (H + l₁) / 2) +
      1 * lcgProfit (t * l₂) (t * l₂) c (c + t * H) (c + t * (H + l₂) / 2) := by
    refine re_two_br hT₁ hT₂ zero_le_one zero_le_one (by linarith) (by linarith)
      (by linarith) (by linarith) hfoc (by rw [hval]; positivity) (fun p _ => ?_) (fun p hp => ?_)
    · rw [hval, one_mul]
      have hb := lcg_br_interior (T := t * l₁) (K := t * l₁) (c := c)
        (q := c + t * (H + l₁) / 2) hT₁ (by linarith) (by linarith)
      have h := hb.2.1 p
      rw [hb.1] at h
      refine h.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have e : (c + t * (H + l₁) / 2 + t * l₁ - c) ^ 2 = t ^ 2 * (H + 3 * l₁) ^ 2 / 4 := by ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left hkey (sq_nonneg t)]
    · rw [lcg_high (K := t * l₂) (c := c) (p := p) (q := c + t * (H + l₂) / 2) hT₂ (by linarith),
        mul_zero, hval]; positivity
  refine ⟨⟨fun a => ?_, fun b => ?_, fun b => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e₁, e₂]; simpa only [one_mul] using hbr0 a
  · rw [f₁]
    have hb := lcg_br_interior (T := t * l₁) (K := t * l₁) (c := c) (q := c + t * H) hT₁
      (by linarith) (by linarith)
    have h := hb.2.1 b
    rwa [show (c + t * H + t * l₁ + c) / 2 = c + t * (H + l₁) / 2 by ring] at h
  · rw [f₂]
    have hb := lcg_br_interior (T := t * l₂) (K := t * l₂) (c := c) (q := c + t * H) hT₂
      (by linarith) (by linarith)
    have h := hb.2.1 b
    rwa [show (c + t * H + t * l₂ + c) / 2 = c + t * (H + l₂) / 2 by ring] at h
  · rw [e₁, e₂]; simpa only [one_mul] using hval
  · rw [f₁, lcg_mid (K := t * l₁) (c := c) (p := c + t * (H + l₁) / 2) (q := c + t * H) hT₁
      (by linarith) (by linarith)]
    field_simp; ring
  · rw [f₂, lcg_mid (K := t * l₂) (c := c) (p := c + t * (H + l₂) / 2) (q := c + t * H) hT₂
      (by linarith) (by linarith)]
    field_simp; ring
  · rw [re_cd₁ hT₁, show (c + t * (H + l₁) / 2 + t * l₁ - (c + t * H)) / (2 * (t * l₁)) =
      (3 * l₁ - H) / (4 * l₁) by field_simp; ring]
    exact clamp01_of_mem (div_nonneg (by linarith) (by positivity))
      ((div_le_one (by positivity)).2 (by linarith))
  · rw [re_cd₁ hT₂, show (c + t * (H + l₂) / 2 + t * l₂ - (c + t * H)) / (2 * (t * l₂)) =
      (3 * l₂ - H) / (4 * l₂) by field_simp; ring]
    exact clamp01_of_mem (div_nonneg (by linarith) (by positivity))
      ((div_le_one (by positivity)).2 (by linarith))

/-- **Review Exercise 31 (ii), the uniform-pricing equilibrium** (Tirole, p. 469; derived).
Under a most-favored-nation clause with `0 < l₂ ≤ l₁ ≤ 4l₂`, firm 0's uniform price
`p₀ = c + tH`, `H = 2l₁l₂/(l₁ + l₂)`, and the local prices `pᵢ = c + t(H + lᵢ)/2` form a Nash
equilibrium (global best responses). Firm 0 earns `tH`, firm `i` earns `t(H + lᵢ)²/8lᵢ`, and
firm 0's share of market `i` is `(3lᵢ − H)/4lᵢ`. -/
theorem review_exercise_31_ii_eqm {t c l₁ l₂ : ℝ} (ht : 0 < t) (hl₂ : 0 < l₂) (hl : l₂ ≤ l₁)
    (h4 : l₁ ≤ 4 * l₂) :
    re31IsUnifNash t c l₁ l₂ (c + t * re31H l₁ l₂) (c + t * (re31H l₁ l₂ + l₁) / 2)
        (c + t * (re31H l₁ l₂ + l₂) / 2) ∧
      linProfit₁ (t * l₁) c (c + t * re31H l₁ l₂) (c + t * (re31H l₁ l₂ + l₁) / 2) +
          linProfit₁ (t * l₂) c (c + t * re31H l₁ l₂) (c + t * (re31H l₁ l₂ + l₂) / 2) =
        t * re31H l₁ l₂ ∧
      linProfit₂ (t * l₁) c (c + t * (re31H l₁ l₂ + l₁) / 2) (c + t * re31H l₁ l₂) =
        t * (re31H l₁ l₂ + l₁) ^ 2 / (8 * l₁) ∧
      linProfit₂ (t * l₂) c (c + t * (re31H l₁ l₂ + l₂) / 2) (c + t * re31H l₁ l₂) =
        t * (re31H l₁ l₂ + l₂) ^ 2 / (8 * l₂) ∧
      coveredDemand (linCost (t * l₁) (c + t * re31H l₁ l₂) 0)
          (linCost (t * l₁) (c + t * (re31H l₁ l₂ + l₁) / 2) 1) =
        (3 * l₁ - re31H l₁ l₂) / (4 * l₁) ∧
      coveredDemand (linCost (t * l₂) (c + t * re31H l₁ l₂) 0)
          (linCost (t * l₂) (c + t * (re31H l₁ l₂ + l₂) / 2) 1) =
        (3 * l₂ - re31H l₁ l₂) / (4 * l₂) :=
  review_exercise_31_ii_eqm_exact ht hl₂ hl (by nlinarith)

/-- The condition `l₁ ≤ 4l₂` of `review_exercise_31_ii_eqm` cannot be dropped: for `t = 1`,
`c = 0`, `l₁ = 10`, `l₂ = 1` (`H = 20/11`) the candidate `p₀ = 20/11`, `p₁ = 65/11`,
`p₂ = 31/22` is not an equilibrium: firm 0 gains by abandoning market 2 at `p₀ = 175/22`. -/
theorem review_exercise_31_ii_eqm_fails :
    re31H 10 1 = 20 / 11 ∧ 0 + 1 * (re31H 10 1 + 10) / 2 = 65 / 11 ∧
      0 + 1 * (re31H 10 1 + 1) / 2 = 31 / 22 ∧
      ¬ re31IsUnifNash 1 0 10 1 (20 / 11) (65 / 11) (31 / 22) := by
  have hH : re31H 10 1 = 20 / 11 := by unfold re31H; norm_num
  refine ⟨hH, by rw [hH]; norm_num, by rw [hH]; norm_num, fun h => ?_⟩
  have hd := h.1 (175 / 22)
  rw [(re31_lcg (t := 1) (l := 10) one_pos (by norm_num) 0).1,
    (re31_lcg (t := 1) (l := 1) one_pos one_pos 0).1] at hd
  rw [lcg_mid (T := 1 * 10) (K := 1 * 10) (c := 0) (p := 175 / 22) (q := 65 / 11)
      (by norm_num) (by norm_num) (by norm_num),
    lcg_high (T := 1 * 1) (K := 1 * 1) (c := 0) (p := 175 / 22) (q := 31 / 22)
      (by norm_num) (by norm_num),
    lcg_mid (T := 1 * 10) (K := 1 * 10) (c := 0) (p := 20 / 11) (q := 65 / 11)
      (by norm_num) (by norm_num) (by norm_num),
    lcg_mid (T := 1 * 1) (K := 1 * 1) (c := 0) (p := 20 / 11) (q := 31 / 22)
      (by norm_num) (by norm_num) (by norm_num)] at hd
  norm_num at hd

/-- A first-order condition from global optimality: if `G δ ≤ v` for small `δ > 0` while
`G δ ≥ v + δF − κδ²`, then `F ≤ 0`. -/
theorem re31_foc {F κ r v : ℝ} {G : ℝ → ℝ} (hr : 0 < r) (hκ : 0 ≤ κ)
    (hle : ∀ δ, 0 < δ → δ < r → G δ ≤ v)
    (hlow : ∀ δ, 0 < δ → δ < r → v + δ * F - κ * δ ^ 2 ≤ G δ) : F ≤ 0 := by
  by_contra hF'
  have hF : 0 < F := lt_of_not_ge hF'
  set δ := min (r / 2) (F / (2 * (κ + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hδF : δ ≤ F / (2 * (κ + 1)) := min_le_right _ _
  have hκδ : κ * δ < F := by
    have h1 : κ * δ ≤ κ * (F / (2 * (κ + 1))) := mul_le_mul_of_nonneg_left hδF hκ
    have h2 : κ * (F / (2 * (κ + 1))) < F := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have := hlow δ hδ0 hδr
  have := hle δ hδ0 hδr
  nlinarith [mul_pos hδ0 (sub_pos.2 hκδ)]

/-- The local firm's best responses to firm 0's price `p₀ ≥ c` in a market with transport rate
`T`: `(p₀ + T + c)/2` when `p₀ − c < 3T`, and `p₀ − T` (it serves the whole market) when
`p₀ − c ≥ 3T`. -/
theorem re31_local_br {T c p₀ p : ℝ} (hT : 0 < T) (hc : c ≤ p₀)
    (h : ∀ b, lcgProfit T T c b p₀ ≤ lcgProfit T T c p p₀) :
    (p₀ - c < 3 * T → p = (p₀ + T + c) / 2) ∧ (3 * T ≤ p₀ - c → p = p₀ - T) := by
  have hint : p₀ - c ≤ 3 * T → p = (p₀ + T + c) / 2 := fun h3 => by
    have hb := lcg_br_interior (K := T) (c := c) (q := p₀) hT (by linarith) (by linarith)
    by_contra hne
    linarith [hb.2.2 (by linarith) p hne, h ((p₀ + T + c) / 2)]
  refine ⟨fun h3 => hint h3.le, fun h3 => ?_⟩
  rcases eq_or_lt_of_le h3 with he | hlt
  · rw [hint he.ge]; linarith
  · have hb := lcg_br_high (K := T) (c := c) (q := p₀) hT (by linarith)
    by_contra hne
    exact absurd (h (p₀ + T - 2 * T)) (not_le.2 (hb.2 p (by intro h'; apply hne; linarith)))

/-- **Review Exercise 31 (ii), uniqueness** (Tirole, p. 469; derived). Under a
most-favored-nation clause (`0 < l₂ ≤ l₁`), every Nash equilibrium of the uniform-pricing game
is `p₀ = c + tH`, `pᵢ = c + t(H + lᵢ)/2`, `H = 2l₁l₂/(l₁ + l₂)`. No bound on `l₁/l₂` is
needed: when the candidate is not an equilibrium, there is none
(`review_exercise_31_ii_exists_iff`). -/
theorem review_exercise_31_ii_unique {t c l₁ l₂ p₀ p₁ p₂ : ℝ} (ht : 0 < t) (hl₂ : 0 < l₂)
    (hl : l₂ ≤ l₁) (h : re31IsUnifNash t c l₁ l₂ p₀ p₁ p₂) :
    p₀ = c + t * re31H l₁ l₂ ∧ p₁ = c + t * (re31H l₁ l₂ + l₁) / 2 ∧
      p₂ = c + t * (re31H l₁ l₂ + l₂) / 2 := by
  have hl₁ : 0 < l₁ := by linarith
  have hT₁ : 0 < t * l₁ := mul_pos ht hl₁
  have hT₂ : 0 < t * l₂ := mul_pos ht hl₂
  have hT : t * l₂ ≤ t * l₁ := mul_le_mul_of_nonneg_left hl ht.le
  obtain ⟨e₁, f₁⟩ := re31_lcg ht hl₁ c
  obtain ⟨e₂, f₂⟩ := re31_lcg ht hl₂ c
  obtain ⟨h0, h1, h2⟩ := h
  rw [e₁, e₂] at h0
  rw [f₁] at h1
  rw [f₂] at h2
  set T₁ := t * l₁ with hT₁d
  set T₂ := t * l₂ with hT₂d
  set g : ℝ → ℝ := fun a => lcgProfit T₁ T₁ c a p₁ + lcgProfit T₂ T₂ c a p₂ with hg
  have hopt : ∀ a, g a ≤ g p₀ := h0
  -- step 1: firm 0 does not price below cost
  have hc : c ≤ p₀ := by
    by_contra hlt'
    have hlt := lt_of_not_ge hlt'
    have hn0 : 0 ≤ g p₀ := by have := hopt c; simp only [hg, lcg_at_cost] at this; linarith
    have hn1 := re_lcg_nonpos (T := T₁) (K := T₁) (q := p₁) hlt.le
    have hn2 := re_lcg_nonpos (T := T₂) (K := T₂) (q := p₂) hlt.le
    have hz : lcgProfit T₁ T₁ c p₀ p₁ = 0 := by simp only [hg] at hn0; linarith
    have hD : p₁ + T₁ - p₀ ≤ 0 := by
      by_contra hpos'
      have hpos := lt_of_not_ge hpos'
      have : lcgProfit T₁ T₁ c p₀ p₁ < 0 := mul_neg_of_neg_of_pos (by linarith)
        (clamp01_pos (div_pos hpos (by positivity)))
      linarith
    have hloc : 0 ≤ lcgProfit T₁ T₁ c p₁ p₀ := by have := h1 c; rwa [lcg_at_cost] at this
    rw [lcg_low hT₁ (by linarith)] at hloc
    linarith
  -- step 2: the local firms' responses
  obtain ⟨b1i, b1h⟩ := re31_local_br hT₁ hc h1
  obtain ⟨b2i, b2h⟩ := re31_local_br hT₂ hc h2
  rcases lt_or_ge (p₀ - c) (3 * T₂) with hA | hB
  · -- both markets interior: the first-order condition
    have hp₁ := b1i (by linarith)
    have hp₂ := b2i hA
    set F := (p₁ + T₁ + c - 2 * p₀) / (2 * T₁) + (p₂ + T₂ + c - 2 * p₀) / (2 * T₂) with hF
    set κ := 1 / (2 * T₁) + 1 / (2 * T₂) with hκ
    have hκ0 : 0 ≤ κ := by positivity
    have hval : ∀ a, (p₀ - T₂ + c) / 2 ≤ a → a ≤ (p₀ + 3 * T₂ + c) / 2 →
        g a = (a - c) * ((p₁ + T₁ - a) / (2 * T₁)) + (a - c) * ((p₂ + T₂ - a) / (2 * T₂)) := by
      intro a ha1 ha2
      simp only [hg]
      rw [lcg_mid hT₁ (by rw [hp₁]; linarith) (by rw [hp₁]; linarith),
        lcg_mid hT₂ (by rw [hp₂]; linarith) (by rw [hp₂]; linarith)]
    have hg0 := hval p₀ (by linarith) (by linarith)
    have hR : F ≤ 0 := by
      refine re31_foc (G := fun δ => g (p₀ + δ)) (κ := κ) (v := g p₀)
        (r := (3 * T₂ + c - p₀) / 2) (by linarith) hκ0 (fun δ _ _ => hopt _) ?_
      intro δ hδ0 hδr
      rw [hval (p₀ + δ) (by linarith) (by linarith), hg0, hF, hκ]
      field_simp; ring_nf; rfl
    have hL : -F ≤ 0 := by
      refine re31_foc (G := fun δ => g (p₀ - δ)) (κ := κ) (v := g p₀)
        (r := T₂ / 2) (by linarith) hκ0 (fun δ _ _ => hopt _) ?_
      intro δ hδ0 hδr
      rw [hval (p₀ - δ) (by linarith) (by linarith), hg0, hF, hκ]
      field_simp; ring_nf; rfl
    have hF0 : F = 0 := by linarith
    rw [hF, hp₁, hp₂] at hF0
    have hp₀ : p₀ = c + t * re31H l₁ l₂ := by
      unfold re31H
      have hs : l₁ + l₂ ≠ 0 := by linarith
      field_simp at hF0 ⊢
      rw [hT₁d, hT₂d] at hF0
      nlinarith [hF0]
    refine ⟨hp₀, ?_, ?_⟩
    · rw [hp₁, hp₀, hT₁d]; ring
    · rw [hp₂, hp₀, hT₂d]; ring
  · -- firm 2 serves its whole market: lowering `p₀` slightly pays
    exfalso
    have hp₂ := b2h hB
    rcases lt_or_ge (p₀ - c) (3 * T₁) with hB1 | hB2
    · have hp₁ := b1i hB1
      set F₁ := (p₁ + T₁ + c - 2 * p₀) / (2 * T₁) with hF₁
      have hval1 : ∀ a, (p₀ - T₁ + c) / 2 ≤ a → a ≤ (p₀ + 3 * T₁ + c) / 2 →
          lcgProfit T₁ T₁ c a p₁ = (a - c) * ((p₁ + T₁ - a) / (2 * T₁)) := fun a ha1 ha2 =>
        lcg_mid hT₁ (by rw [hp₁]; linarith) (by rw [hp₁]; linarith)
      have hz2 : lcgProfit T₂ T₂ c p₀ p₂ = 0 := lcg_high hT₂ (by rw [hp₂]; linarith)
      have hR : F₁ ≤ 0 := by
        refine re31_foc (G := fun δ => g (p₀ + δ)) (κ := 1 / (2 * T₁)) (v := g p₀)
          (r := (3 * T₁ + c - p₀) / 2) (by linarith) (by positivity) (fun δ _ _ => hopt _) ?_
        intro δ hδ0 hδr
        simp only [hg]
        rw [hval1 (p₀ + δ) (by linarith) (by linarith), hval1 p₀ (by linarith) (by linarith),
          hz2, lcg_high hT₂ (by rw [hp₂]; linarith), hF₁]
        field_simp; ring_nf; rfl
      have hL : -F₁ + (p₀ - c) / (2 * T₂) ≤ 0 := by
        refine re31_foc (G := fun δ => g (p₀ - δ)) (κ := 1 / (2 * T₁) + 1 / (2 * T₂))
          (v := g p₀) (r := T₂) (by linarith) (by positivity) (fun δ _ _ => hopt _) ?_
        intro δ hδ0 hδr
        simp only [hg]
        rw [hval1 (p₀ - δ) (by linarith) (by linarith), hval1 p₀ (by linarith) (by linarith),
          hz2, lcg_mid hT₂ (by rw [hp₂]; linarith) (by rw [hp₂]; linarith), hF₁, hp₂]
        field_simp; ring_nf; rfl
      have : 0 < (p₀ - c) / (2 * T₂) := div_pos (by linarith) (by positivity)
      linarith
    · have hp₁ := b1h hB2
      have hz1 : lcgProfit T₁ T₁ c p₀ p₁ = 0 := lcg_high hT₁ (by rw [hp₁]; linarith)
      have hz2 : lcgProfit T₂ T₂ c p₀ p₂ = 0 := lcg_high hT₂ (by rw [hp₂]; linarith)
      have hL : (p₀ - c) / (2 * T₂) ≤ 0 := by
        refine re31_foc (G := fun δ => g (p₀ - δ)) (κ := 1 / (2 * T₂))
          (v := g p₀) (r := T₂) (by linarith) (by positivity) (fun δ _ _ => hopt _) ?_
        intro δ hδ0 hδr
        simp only [hg]
        rw [hz1, hz2, lcg_mid hT₂ (by rw [hp₂]; linarith) (by rw [hp₂]; linarith), hp₂]
        have h1' : 0 ≤ lcgProfit T₁ T₁ c (p₀ - δ) p₁ := by
          unfold lcgProfit
          exact mul_nonneg (by linarith) (clamp01_nonneg _)
        have e : (p₀ - δ - c) * ((p₀ - T₂ + T₂ - (p₀ - δ)) / (2 * T₂)) =
            0 + δ * ((p₀ - c) / (2 * T₂)) - 1 / (2 * T₂) * δ ^ 2 := by
          field_simp; ring
        linarith
      have : 0 < (p₀ - c) / (2 * T₂) := div_pos (by linarith) (by positivity)
      linarith

/-- **Review Exercise 31 (ii), existence** (Tirole, p. 469; derived). With `0 < l₂ ≤ l₁`, the
uniform-pricing game has a Nash equilibrium iff `9l₁² ≤ 34l₁l₂ + 39l₂²`
(`l₁/l₂ ≤ (17 + 8√10)/9 ≈ 4.70`); it is then the unique one (`review_exercise_31_ii_unique`,
`review_exercise_31_ii_eqm_exact`). Beyond the bound firm 0 gains by abandoning market 2 at the
price `c + t(H + 3l₁)/4`, so no uniform-pricing equilibrium exists. -/
theorem review_exercise_31_ii_exists_iff {t c l₁ l₂ : ℝ} (ht : 0 < t) (hl₂ : 0 < l₂)
    (hl : l₂ ≤ l₁) :
    (∃ p₀ p₁ p₂, re31IsUnifNash t c l₁ l₂ p₀ p₁ p₂) ↔
      9 * l₁ ^ 2 ≤ 34 * l₁ * l₂ + 39 * l₂ ^ 2 := by
  constructor
  · rintro ⟨p₀, p₁, p₂, h⟩
    obtain ⟨e0, e1, e2⟩ := review_exercise_31_ii_unique ht hl₂ hl h
    subst e0 e1 e2
    by_contra h9
    have hk : 32 * re31H l₁ l₂ * l₁ < (re31H l₁ l₂ + 3 * l₁) ^ 2 :=
      not_le.1 (mt (re31_key hl₂ hl).2 h9)
    have hl₁ : 0 < l₁ := by linarith
    have hT₁ : 0 < t * l₁ := mul_pos ht hl₁
    have hT₂ : 0 < t * l₂ := mul_pos ht hl₂
    obtain ⟨hmul, hH2, hH1, -, -⟩ := re31_H_facts hl₂ hl
    have hH22 : re31H l₁ l₂ ≤ 2 * l₂ := by
      refine le_of_mul_le_mul_right ?_ (by linarith : 0 < l₁ + l₂); rw [hmul]; nlinarith
    have h8 : 8 * l₂ ≤ 3 * l₁ := by nlinarith
    have tH1 : t * re31H l₁ l₂ ≤ t * l₁ := mul_le_mul_of_nonneg_left hH1 ht.le
    have tH2 : t * re31H l₁ l₂ ≤ t * (2 * l₂) := mul_le_mul_of_nonneg_left hH22 ht.le
    have tH0 : 0 ≤ t * re31H l₁ l₂ := mul_nonneg ht.le (by linarith)
    have t8 : t * (8 * l₂) ≤ t * (3 * l₁) := mul_le_mul_of_nonneg_left h8 ht.le
    obtain ⟨e₁, -⟩ := re31_lcg ht hl₁ c
    obtain ⟨e₂, -⟩ := re31_lcg ht hl₂ c
    have hd := h.1 (c + t * (re31H l₁ l₂ + 3 * l₁) / 4)
    rw [e₁, e₂] at hd
    rw [lcg_mid (T := t * l₁) (K := t * l₁) (c := c) (p := c + t * (re31H l₁ l₂ + 3 * l₁) / 4)
        (q := c + t * (re31H l₁ l₂ + l₁) / 2) hT₁ (by linarith) (by linarith),
      lcg_high (T := t * l₂) (K := t * l₂) (c := c) (p := c + t * (re31H l₁ l₂ + 3 * l₁) / 4)
        (q := c + t * (re31H l₁ l₂ + l₂) / 2) hT₂ (by linarith),
      lcg_mid (T := t * l₁) (K := t * l₁) (c := c) (p := c + t * re31H l₁ l₂)
        (q := c + t * (re31H l₁ l₂ + l₁) / 2) hT₁ (by linarith) (by linarith),
      lcg_mid (T := t * l₂) (K := t * l₂) (c := c) (p := c + t * re31H l₁ l₂)
        (q := c + t * (re31H l₁ l₂ + l₂) / 2) hT₂ (by linarith) (by linarith)] at hd
    have v1 : (c + t * (re31H l₁ l₂ + 3 * l₁) / 4 - c) *
        ((c + t * (re31H l₁ l₂ + l₁) / 2 + t * l₁ - (c + t * (re31H l₁ l₂ + 3 * l₁) / 4)) /
          (2 * (t * l₁))) = t * (re31H l₁ l₂ + 3 * l₁) ^ 2 / (32 * l₁) := by
      field_simp; ring
    have v0 : (c + t * re31H l₁ l₂ - c) * ((c + t * (re31H l₁ l₂ + l₁) / 2 + t * l₁ -
          (c + t * re31H l₁ l₂)) / (2 * (t * l₁))) +
        (c + t * re31H l₁ l₂ - c) * ((c + t * (re31H l₁ l₂ + l₂) / 2 + t * l₂ -
          (c + t * re31H l₁ l₂)) / (2 * (t * l₂))) = t * re31H l₁ l₂ := by
      have hs : l₁ + l₂ ≠ 0 := by linarith
      unfold re31H; field_simp; ring
    rw [v1, v0, add_zero] at hd
    rw [div_le_iff₀ (by positivity)] at hd
    nlinarith [mul_lt_mul_of_pos_left hk ht]
  · intro h9
    exact ⟨_, _, _, (review_exercise_31_ii_eqm_exact (c := c) ht hl₂ hl h9).1⟩

/-- **Review Exercise 31 (ii a)** (Tirole, p. 469). If `l₁ = l₂ = l`, nothing changes: `H = l`,
the uniform-pricing equilibrium has `p₀ = p₁ = p₂ = c + tl`, the discriminatory prices, and
firm 0 earns `tl = tl/2 + tl/2`, as under discrimination. -/
theorem review_exercise_31_ii_a {t c l : ℝ} (ht : 0 < t) (hl : 0 < l) :
    re31H l l = l ∧ re31IsUnifNash t c l l (c + t * l) (c + t * l) (c + t * l) ∧
      re31IsDiscNash t c l l (c + t * l) (c + t * l) (c + t * l) (c + t * l) ∧
      t * re31H l l = t * l / 2 + t * l / 2 := by
  have hH : re31H l l = l := by unfold re31H; field_simp; ring
  have h := (review_exercise_31_ii_eqm (c := c) ht hl le_rfl (by linarith)).1
  rw [hH, show c + t * (l + l) / 2 = c + t * l by ring] at h
  exact ⟨hH, h, ((review_exercise_31_i (c := c) ht hl le_rfl).1 _ _ _ _).2
    ⟨rfl, rfl, rfl, rfl⟩, by rw [hH]; ring⟩

/-- **Review Exercise 31 (ii b)** (Tirole, p. 469). With `l₁ > l₂` (and `l₁ ≤ 4l₂` for the
equilibrium), uniform pricing lowers both prices in market 1 below `c + tl₁` and raises both in
market 2 above `c + tl₂`. -/
theorem review_exercise_31_ii_b {t c l₁ l₂ : ℝ} (ht : 0 < t) (hl₂ : 0 < l₂) (hl : l₂ < l₁)
    (h4 : l₁ ≤ 4 * l₂) :
    re31IsUnifNash t c l₁ l₂ (c + t * re31H l₁ l₂) (c + t * (re31H l₁ l₂ + l₁) / 2)
        (c + t * (re31H l₁ l₂ + l₂) / 2) ∧
      c + t * re31H l₁ l₂ < c + t * l₁ ∧ c + t * (re31H l₁ l₂ + l₁) / 2 < c + t * l₁ ∧
      c + t * l₂ < c + t * re31H l₁ l₂ ∧ c + t * l₂ < c + t * (re31H l₁ l₂ + l₂) / 2 := by
  obtain ⟨-, -, -, -, h⟩ := re31_H_facts hl₂ hl.le
  obtain ⟨a, b, -⟩ := h hl
  refine ⟨(review_exercise_31_ii_eqm ht hl₂ hl.le h4).1, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- **Review Exercise 31 (ii c)** (Tirole, p. 469). Firm 0 loses from the price-protection
policy: its uniform-pricing equilibrium profit `tH` is below its discriminatory profit
`tl₁/2 + tl₂/2` when `l₁ > l₂` (harmonic below arithmetic mean). -/
theorem review_exercise_31_ii_c {t c l₁ l₂ : ℝ} (ht : 0 < t) (hl₂ : 0 < l₂) (hl : l₂ < l₁)
    (h4 : l₁ ≤ 4 * l₂) :
    linProfit₁ (t * l₁) c (c + t * re31H l₁ l₂) (c + t * (re31H l₁ l₂ + l₁) / 2) +
        linProfit₁ (t * l₂) c (c + t * re31H l₁ l₂) (c + t * (re31H l₁ l₂ + l₂) / 2) <
      linProfit₁ (t * l₁) c (c + t * l₁) (c + t * l₁) +
        linProfit₁ (t * l₂) c (c + t * l₂) (c + t * l₂) := by
  rw [(review_exercise_31_ii_eqm (c := c) ht hl₂ hl.le h4).2.1,
    (review_exercise_31_i (c := c) ht hl₂ hl.le).2.1,
    (review_exercise_31_i (c := c) ht hl₂ hl.le).2.2.2.1]
  obtain ⟨-, -, -, -, h⟩ := re31_H_facts hl₂ hl.le
  nlinarith [(h hl).2.2]

/-- **Review Exercise 31 (ii d)** (Tirole, p. 469; the hint). With `l₁ + l₂ = S` fixed and
`d = l₁ − l₂`, `H = (S² − d²)/2S`: the uniform price `c + tH` falls as the asymmetry `d`
grows. (The intuition — firm 0 prices for the more competitive market — is verbal.) -/
theorem review_exercise_31_ii_d {S d d' : ℝ} (hS : 0 < S) (hd : 0 ≤ d) (hdd : d < d') :
    re31H ((S + d) / 2) ((S - d) / 2) = (S ^ 2 - d ^ 2) / (2 * S) ∧
      re31H ((S + d') / 2) ((S - d') / 2) < re31H ((S + d) / 2) ((S - d) / 2) := by
  have hH : ∀ e, re31H ((S + e) / 2) ((S - e) / 2) = (S ^ 2 - e ^ 2) / (2 * S) := fun e => by
    unfold re31H
    rw [show (S + e) / 2 + (S - e) / 2 = S by ring]
    field_simp; ring
  refine ⟨hH d, ?_⟩
  rw [hH, hH, div_lt_div_iff_of_pos_right (by positivity)]
  nlinarith

/-- Total transport cost in a market of length `l` (unit mass of consumers, density `1/l`) when
the consumers on `[0, y]` buy from firm 0 at `0` and those on `[y, l]` from the local firm at
`l`. -/
noncomputable def re31TransportCost (t l y : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..y, t / l * s) + ∫ s in y..l, t / l * (l - s)

theorem re31_transport_eq (t l y : ℝ) :
    re31TransportCost t l y = t / l * (y ^ 2 / 2 + (l - y) ^ 2 / 2) := by
  unfold re31TransportCost
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, integral_id,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

/-- **Review Exercise 31 (ii e)** (Tirole, p. 469). Welfare is minus total transport costs
(every consumer buys one unit at cost `c`; prices are transfers). (a) In each market the split
at the midpoint `l/2` — the discriminatory equilibrium's indifferent consumer — uniquely
minimises transport costs; (b) at the uniform-pricing equilibrium of `review_exercise_31_ii_eqm`
the indifferent consumers are at `(3lᵢ − H)/4`, and when `l₁ > l₂` total transport costs are
strictly higher, so a planner who prevents discrimination lowers welfare. -/
theorem review_exercise_31_ii_e {t c l₁ l₂ : ℝ} (ht : 0 < t) (hl₂ : 0 < l₂) (hl : l₂ < l₁) :
    (∀ l y, 0 < l → y ≠ l / 2 → re31TransportCost t l (l / 2) < re31TransportCost t l y) ∧
      re31Cutoff t l₁ (c + t * l₁) (c + t * l₁) = l₁ / 2 ∧
      re31Cutoff t l₂ (c + t * l₂) (c + t * l₂) = l₂ / 2 ∧
      re31Cutoff t l₁ (c + t * re31H l₁ l₂) (c + t * (re31H l₁ l₂ + l₁) / 2) =
        (3 * l₁ - re31H l₁ l₂) / 4 ∧
      re31Cutoff t l₂ (c + t * re31H l₁ l₂) (c + t * (re31H l₁ l₂ + l₂) / 2) =
        (3 * l₂ - re31H l₁ l₂) / 4 ∧
      re31TransportCost t l₁ (l₁ / 2) + re31TransportCost t l₂ (l₂ / 2) <
        re31TransportCost t l₁ ((3 * l₁ - re31H l₁ l₂) / 4) +
          re31TransportCost t l₂ ((3 * l₂ - re31H l₁ l₂) / 4) := by
  have hmin : ∀ l y, 0 < l →
      re31TransportCost t l y - re31TransportCost t l (l / 2) = t / l * (y - l / 2) ^ 2 :=
    fun l y _ => by rw [re31_transport_eq, re31_transport_eq]; ring
  obtain ⟨-, -, -, -, h⟩ := re31_H_facts hl₂ hl.le
  obtain ⟨-, hH1, -⟩ := h hl
  have hl₁ : 0 < l₁ := by linarith
  refine ⟨fun l y hl0 hy => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hmin l y hl0
    have : 0 < t / l * (y - l / 2) ^ 2 :=
      mul_pos (div_pos ht hl0) (by have := sub_ne_zero.2 hy; positivity)
    linarith
  · unfold re31Cutoff; field_simp; ring
  · unfold re31Cutoff; field_simp; ring
  · unfold re31Cutoff; field_simp; ring
  · unfold re31Cutoff; field_simp; ring
  · have e1 := hmin l₁ ((3 * l₁ - re31H l₁ l₂) / 4) hl₁
    have e2 := hmin l₂ ((3 * l₂ - re31H l₁ l₂) / 4) hl₂
    have p1 : 0 < t / l₁ * ((3 * l₁ - re31H l₁ l₂) / 4 - l₁ / 2) ^ 2 := by
      have : (3 * l₁ - re31H l₁ l₂) / 4 - l₁ / 2 ≠ 0 := by intro h0; linarith
      positivity
    have p2 : 0 ≤ t / l₂ * ((3 * l₂ - re31H l₁ l₂) / 4 - l₂ / 2) ^ 2 :=
      mul_nonneg (div_pos ht hl₂).le (sq_nonneg _)
    linarith

end TIO.ProductDifferentiation
