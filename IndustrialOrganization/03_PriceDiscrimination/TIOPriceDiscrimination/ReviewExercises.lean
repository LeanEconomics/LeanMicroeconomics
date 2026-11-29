/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOPriceDiscrimination.SpatialVertical

/-!
# Review Exercises 10-18 (first tag [3])

Tirole, Review Exercises, pp. 463-465: Exercises 10, 11, 12, 13, 14 [3], 15, 16 [3, 4] and
17, 18 [3, 7].

* Exercise 10 (third-degree discrimination, `q₁ = 1 − p₁`, `q₂ = 1/2 − p₂`): uniform price
  `3/8` (`review_exercise_10_i`); discriminatory prices `1/2`, `1/4` as an
  `IsDiscriminatoryOptimum` of §3.2 (`review_exercise_10_ii`); welfare falls, output unchanged
  (`review_exercise_10_iii`), not a general result (`review_exercise_10_iii_not_general`);
  forward integration into the more elastic market 2 replicates discrimination, integration
  into market 1 earns at most the uniform profit (`review_exercise_10_iv`).
* Exercise 11 (basic good, competitive complement): efficient consumptions, first-degree
  prices with known types, single price `v₁` efficient, the student signal (third degree)
  excludes the low nonstudents, the tie-in menu `v₁`, `v₁ + (w₂ − v₂)` is the unique optimum and
  raises profit (`review_exercise_11_i` to `review_exercise_11_v`).
* Exercise 12 (aluminium): integration replicates discrimination (`review_exercise_12_i`,
  strict gain `review_exercise_12_i_strict`); with linear demands the monopolist integrates
  into the more elastic market (`review_exercise_12_ii`); the price squeeze
  (`review_exercise_12_iii`).
* Exercise 13 (Disneyland): a two-package menu beats every per-ride fee
  (`review_exercise_13_i`, single-type version `review_exercise_13_i_single`).
* Exercise 14 (competitive fringe at `p₀`): linear and two-part optima
  (`review_exercise_14_i`); third-degree versus uniform pricing (`review_exercise_14_ii_*`):
  uniform pricing may lower or raise welfare, unlike Robinson-Schmalensee; every two-part
  tariff is weakly beaten by one whose marginal price is at most the linear monopoly price
  (`review_exercise_14_iii`, `review_exercise_14_iii_both`).
* Exercise 16 (iii): the tied supplies are priced above the market price
  (`review_exercise_16_iii`).
* Exercise 17 (Hotelling line): uniform-pricing equilibrium `c + t` with generalized costs in
  `[c + t, c + 3t/2]` (`review_exercise_17_i`); location-based Bertrand equilibrium with
  generalized costs in `[c + t/2, c + t]` (`review_exercise_17_ii`), versus the monopoly
  delivered price `s` of §3.2.3 (`review_exercise_17_ii_monopoly`).
* Exercise 18: the vertical-differentiation duopoly (Ch. 7 material, built here) gives the
  higher quality the larger price-cost margin (`review_exercise_18`).

Exercises 15, 13 (ii) and most of 16 are verbal. Departures (docs/corrections.md): consumers
break ties in the seller's favour; the Hotelling and vertical-differentiation markets are
covered; Exercise 11 (iv)'s inefficiency needs `β < 1`; Exercise 16's sixth part is printed
"(iv)".
-/

namespace TIO.PriceDiscrimination

/-! ### Linear demand building blocks -/

/-- A linear demand truncated at zero, `max(0, a − bp)` (Review Exercises 10, 12, 13, 16). -/
def rxDem (a b p : ℝ) : ℝ := max 0 (a - b * p)

/-- Revenue (the profit at zero cost) from a linear demand at the price `p`:
`p · max(0, a − bp)`. -/
def rxLin (a b p : ℝ) : ℝ := p * rxDem a b p

/-- The revenue from a linear demand is at most `a²/(4b)`. -/
theorem rxLin_le {a b : ℝ} (hb : 0 < b) (p : ℝ) : rxLin a b p ≤ a ^ 2 / (4 * b) := by
  unfold rxLin rxDem
  rw [le_div_iff₀ (by positivity)]
  rcases le_total (a - b * p) 0 with h | h
  · rw [max_eq_left h]; nlinarith [sq_nonneg a]
  · rw [max_eq_right h]; nlinarith [sq_nonneg (a - 2 * b * p)]

/-- The revenue from a linear demand is strictly below `a²/(4b)` away from `a/(2b)`. -/
theorem rxLin_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p : ℝ} (hp : p ≠ a / (2 * b)) :
    rxLin a b p < a ^ 2 / (4 * b) := by
  unfold rxLin rxDem
  rw [lt_div_iff₀ (by positivity)]
  rcases le_total (a - b * p) 0 with h | h
  · rw [max_eq_left h]; nlinarith [sq_nonneg a]
  · rw [max_eq_right h]
    have hne : a - 2 * b * p ≠ 0 := by
      intro h0; apply hp; field_simp; linarith
    have hpos : 0 < (a - 2 * b * p) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne).symm
    nlinarith

/-- The revenue at `a/(2b)` is `a²/(4b)`. -/
theorem rxLin_at {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    rxLin a b (a / (2 * b)) = a ^ 2 / (4 * b) := by
  unfold rxLin rxDem
  have h : a - b * (a / (2 * b)) = a / 2 := by field_simp; ring
  rw [h, max_eq_right (by linarith)]
  field_simp
  ring

/-- The revenue is nondecreasing below `a/(2b)`. -/
theorem rxLin_mono {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) {p q : ℝ} (hpq : p ≤ q)
    (hq : q ≤ a / (2 * b)) : rxLin a b p ≤ rxLin a b q := by
  have hq' : q * (2 * b) ≤ a := (le_div_iff₀ (by positivity)).1 hq
  have hbpq : b * p ≤ b * q := mul_le_mul_of_nonneg_left hpq hb.le
  unfold rxLin rxDem
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 hpq) (show 0 ≤ a - b * (p + q) by nlinarith)]

/-- The revenue is nonincreasing above `a/(2b)`. -/
theorem rxLin_anti {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) {p q : ℝ} (hp : a / (2 * b) ≤ p)
    (hpq : p ≤ q) : rxLin a b q ≤ rxLin a b p := by
  have hp' : a ≤ p * (2 * b) := (div_le_iff₀ (by positivity)).1 hp
  have hp0 : 0 ≤ p := le_trans (by positivity) hp
  have hbpq : b * p ≤ b * q := mul_le_mul_of_nonneg_left hpq hb.le
  unfold rxLin rxDem
  rcases le_total (a - b * q) 0 with h | h
  · rw [max_eq_left h, mul_zero]; exact mul_nonneg hp0 (le_max_left _ _)
  · rw [max_eq_right h, max_eq_right (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 hpq) (show 0 ≤ b * (p + q) - a by nlinarith)]

/-! ### Review Exercise 10 -/

/-- Review Exercise 10's uniform-price profit (zero costs): `p(D₁(p) + D₂(p))` with
`D₁ = max(0, 1 − p)` and `D₂ = max(0, 1/2 − p)`. -/
noncomputable def rx10Uniform (p : ℝ) : ℝ := rxLin 1 1 p + rxLin (1 / 2) 1 p

/-- **Review Exercise 10 (i)** (Tirole, p. 463). With `q₁ = 1 − p₁`, `q₂ = 1/2 − p₂` and zero
costs, the profit-maximising uniform price is `3/8` (profit `9/32`); it is the unique
maximiser, and both regions are served. -/
theorem review_exercise_10_i :
    rx10Uniform (3 / 8) = 9 / 32 ∧ (∀ p, p ≠ 3 / 8 → rx10Uniform p < 9 / 32) ∧
      0 < rxDem 1 1 (3 / 8) ∧ 0 < rxDem (1 / 2) 1 (3 / 8) := by
  refine ⟨by norm_num [rx10Uniform, rxLin, rxDem, max_def], fun p hp => ?_,
    by norm_num [rxDem], by norm_num [rxDem]⟩
  unfold rx10Uniform
  rcases le_or_gt p (1 / 2) with h | h
  · unfold rxLin rxDem
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    have hne : p - 3 / 8 ≠ 0 := sub_ne_zero.2 hp
    have hpos : 0 < (p - 3 / 8) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne).symm
    nlinarith
  · have h2 : rxLin (1 / 2) 1 p = 0 := by
      unfold rxLin rxDem; rw [max_eq_left (by linarith), mul_zero]
    have h1 := rxLin_le (a := 1) one_pos p
    rw [h2]; norm_num at h1 ⊢; linarith

/-- The uniform profit of Review Exercise 10 never exceeds `9/32`. -/
theorem rx10Uniform_le (p : ℝ) : rx10Uniform p ≤ 9 / 32 := by
  rcases eq_or_ne p (3 / 8) with h | h
  · rw [h, review_exercise_10_i.1]
  · exact (review_exercise_10_i.2.1 p h).le

/-- The two regional demands of Review Exercise 10 as a family indexed by `Fin 2`. -/
noncomputable def rx10Dem : Fin 2 → ℝ → ℝ := ![rxDem 1 1, rxDem (1 / 2) 1]

/-- **Review Exercise 10 (ii)** (Tirole, p. 463). Under third-degree discrimination the
profit-maximising prices are `p₁ = 1/2` and `p₂ = 1/4` (a discriminatory optimum in the sense of
§3.2, `IsDiscriminatoryOptimum`), with profit `5/16 > 9/32`; no price vector earns more. -/
theorem review_exercise_10_ii :
    IsDiscriminatoryOptimum rx10Dem (fun _ => 0) ![1 / 2, 1 / 4] ∧
      multimarketProfit rx10Dem (fun _ => 0) ![1 / 2, 1 / 4] = 5 / 16 ∧
      (∀ q : Fin 2 → ℝ, multimarketProfit rx10Dem (fun _ => 0) q ≤ 5 / 16) ∧
      (9 / 32 : ℝ) < 5 / 16 := by
  have hval : multimarketProfit rx10Dem (fun _ => 0) ![1 / 2, 1 / 4] = 5 / 16 := by
    norm_num [multimarketProfit, Fin.sum_univ_two, rx10Dem, rxDem, max_def]
  have hle : ∀ q : Fin 2 → ℝ, multimarketProfit rx10Dem (fun _ => 0) q ≤ 5 / 16 := by
    intro q
    have h1 := rxLin_le (a := 1) one_pos (q 0)
    have h2 := rxLin_le (a := 1 / 2) one_pos (q 1)
    simp only [multimarketProfit, Fin.sum_univ_two, rx10Dem, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero]
    unfold rxLin at h1 h2
    norm_num at h1 h2 ⊢
    linarith
  refine ⟨⟨fun i => ?_, fun q _ => hval ▸ hle q⟩, hval, hle, by norm_num⟩
  fin_cases i <;> norm_num

/-- Welfare in a market with demand `max(0, a − p)` at the price `p`: the consumer surplus
`max(0, a − p)²/2` plus the revenue (zero costs). -/
noncomputable def rxWelfare (a p : ℝ) : ℝ := rxDem a 1 p ^ 2 / 2 + rxLin a 1 p

/-- **Review Exercise 10 (iii)** (Tirole, p. 463). Third-degree discrimination decreases
welfare here (`15/32 < 31/64`), and total output is unchanged (`3/4`), as in the
Robinson-Schmalensee analysis of linear demands (§3.2.2). -/
theorem review_exercise_10_iii :
    rxWelfare 1 (1 / 2) + rxWelfare (1 / 2) (1 / 4) = 15 / 32 ∧
      rxWelfare 1 (3 / 8) + rxWelfare (1 / 2) (3 / 8) = 31 / 64 ∧
      rxWelfare 1 (1 / 2) + rxWelfare (1 / 2) (1 / 4) <
        rxWelfare 1 (3 / 8) + rxWelfare (1 / 2) (3 / 8) ∧
      rxDem 1 1 (1 / 2) + rxDem (1 / 2) 1 (1 / 4) =
        rxDem 1 1 (3 / 8) + rxDem (1 / 2) 1 (3 / 8) := by
  norm_num [rxWelfare, rxLin, rxDem, max_def]

/-- **Review Exercise 10 (iii)** (Tirole, p. 463), "Is this a general result?": no. With
`q₂ = 1/10 − p₂` instead, the unique uniform monopoly price is `1/2`, which closes region 2;
discrimination (`p₁ = 1/2`, `p₂ = 1/20`, each the regional optimum) opens it and raises
welfare. -/
theorem review_exercise_10_iii_not_general :
    rxLin 1 1 (1 / 2) + rxLin (1 / 10) 1 (1 / 2) = 1 / 4 ∧
      (∀ p, p ≠ 1 / 2 → rxLin 1 1 p + rxLin (1 / 10) 1 p < 1 / 4) ∧
      rxDem (1 / 10) 1 (1 / 2) = 0 ∧
      (∀ p, rxLin (1 / 10) 1 p ≤ rxLin (1 / 10) 1 (1 / 20)) ∧
      rxWelfare 1 (1 / 2) + rxWelfare (1 / 10) (1 / 2) <
        rxWelfare 1 (1 / 2) + rxWelfare (1 / 10) (1 / 20) := by
  refine ⟨by norm_num [rxLin, rxDem, max_def], fun p hp => ?_, by norm_num [rxDem],
    fun p => ?_, by norm_num [rxWelfare, rxLin, rxDem, max_def]⟩
  · rcases le_or_gt p (1 / 10) with h | h
    · unfold rxLin rxDem
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      nlinarith [sq_nonneg (p - 11 / 40)]
    · have h2 : rxLin (1 / 10) 1 p = 0 := by
        unfold rxLin rxDem; rw [max_eq_left (by linarith), mul_zero]
      have h1 := rxLin_lt (a := 1) (b := 1) one_pos one_pos (p := p) (by norm_num; exact hp)
      rw [h2]; norm_num at h1 ⊢; linarith
  · have h1 := rxLin_le (a := 1 / 10) one_pos p
    have h2 : rxLin (1 / 10) 1 (1 / 20) = 1 / 400 := by norm_num [rxLin, rxDem, max_def]
    rw [h2]; norm_num at h1 ⊢; linarith

/-- The profit of an input monopolist integrated into downstream market `B` (Review
Exercises 10 (iv) and 12): the independent competitive downstream firms buy the input at the
open price `w`, so market `A`'s final price is `w`; in market `B` the integrated firm sells the
final good at `P`, and independents there also sell at `w`, so `B`'s final price is
`min w P`. With one-for-one technology, `fA`, `fB` are the revenue functions `p ↦ pDᵢ(p)`. -/
def rxIntProfit (fA fB : ℝ → ℝ) (w P : ℝ) : ℝ := fA w + fB (min w P)

/-- Integrating into the market `H` whose stand-alone optimal price `pH` is the higher one
gains nothing over uniform pricing: whatever `w, P`, some uniform price does as well (for
revenue functions unimodal around `pH`, `pL`). -/
theorem rx_int_high_le {fH fL : ℝ → ℝ} {pH pL : ℝ} (hLH : pL ≤ pH)
    (hHmax : ∀ p, fH p ≤ fH pH) (hHmono : ∀ p q, p ≤ q → q ≤ pH → fH p ≤ fH q)
    (hLanti : ∀ p q, pL ≤ p → p ≤ q → fL q ≤ fL p) (w P : ℝ) :
    ∃ p, rxIntProfit fL fH w P ≤ fH p + fL p := by
  unfold rxIntProfit
  rcases le_total w pH with h | h
  · exact ⟨w, by linarith [hHmono _ _ (min_le_left w P) h]⟩
  · exact ⟨pH, by linarith [hLanti pH w hLH h, hHmax (min w P)]⟩

/-- Integration into the market `L` with the lower stand-alone price replicates
discrimination: `w = pH`, `P = pL` give `fH(pH) + fL(pL)`. -/
theorem rx_int_low_eq {fH fL : ℝ → ℝ} {pH pL : ℝ} (hLH : pL ≤ pH) :
    rxIntProfit fH fL pH pL = fH pH + fL pL := by
  unfold rxIntProfit; rw [min_eq_right hLH]

/-- **Review Exercise 10 (iv)** (Tirole, p. 463). If the demands are derived demands of two
competitive downstream industries and input-price discrimination is impossible, integrating
forward into market 2 (`w = 1/2` to market 1's independents, final price `1/4` in market 2)
earns the discriminatory profit `5/16`, the most any integrated policy can earn; integrating
into market 1 instead earns at most the uniform profit `9/32`. Market 2 is the one chosen: its
demand is the more elastic at every common price (`p/(1/2 − p) > p/(1 − p)`), so its
discriminatory price is the lower one, and an integrated firm can only undercut its own input
price downstream. -/
theorem review_exercise_10_iv :
    rxIntProfit (rxLin 1 1) (rxLin (1 / 2) 1) (1 / 2) (1 / 4) = 5 / 16 ∧
      (∀ w P, rxIntProfit (rxLin 1 1) (rxLin (1 / 2) 1) w P ≤ 5 / 16) ∧
      (∀ w P, rxIntProfit (rxLin (1 / 2) 1) (rxLin 1 1) w P ≤ 9 / 32) ∧
      (∀ p : ℝ, 0 < p → p < 1 / 2 → p / (1 - p) < p / (1 / 2 - p)) := by
  refine ⟨by norm_num [rxIntProfit, rxLin, rxDem, max_def], fun w P => ?_, fun w P => ?_,
    fun (p : ℝ) hp hp' => ?_⟩
  · unfold rxIntProfit
    have h1 := rxLin_le (a := 1) one_pos w
    have h2 := rxLin_le (a := 1 / 2) one_pos (min w P)
    norm_num at h1 h2 ⊢; linarith
  · obtain ⟨p, hp⟩ := rx_int_high_le (fH := rxLin 1 1) (fL := rxLin (1 / 2) 1) (pH := 1 / 2)
      (pL := 1 / 4) (by norm_num)
      (fun p => by
        have := rxLin_le (a := 1) one_pos p
        have h2 : rxLin 1 1 (1 / 2) = 1 / 4 := by norm_num [rxLin, rxDem, max_def]
        rw [h2]; norm_num at this; linarith)
      (fun p q h hq => rxLin_mono zero_le_one one_pos h (by norm_num; exact hq))
      (fun p q hp hpq => rxLin_anti (by norm_num) one_pos (by norm_num; exact hp) hpq) w P
    have := rx10Uniform_le p
    unfold rx10Uniform at this
    linarith
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-! ### Review Exercise 11 -/

/-- The data of Review Exercise 11 (Tirole, p. 463): a basic good produced by a monopolist at
no cost and a complementary good sold competitively at cost `c`; type `i` values the basic
good at `vᵢ` and the bundle at `wᵢ`, with `wᵢ > vᵢ > 0`, `v₂ ≥ v₁`,
`w₂ − v₂ > c > w₁ − v₁`, `α(w₂ − c) < v₁`; `α ∈ (0, 1)` is the share of type 2. -/
structure RxEx11 where
  /-- Type 1's value of the basic good. -/
  v₁ : ℝ
  /-- Type 2's value of the basic good. -/
  v₂ : ℝ
  /-- Type 1's value of the bundle. -/
  w₁ : ℝ
  /-- Type 2's value of the bundle. -/
  w₂ : ℝ
  /-- The cost (= competitive price) of the complementary good. -/
  c : ℝ
  /-- The share of type-2 consumers. -/
  α : ℝ
  v₁_pos : 0 < v₁
  v₁_lt_w₁ : v₁ < w₁
  v₁_le_v₂ : v₁ ≤ v₂
  v₂_lt_w₂ : v₂ < w₂
  gap₂ : c < w₂ - v₂
  gap₁ : w₁ - v₁ < c
  low_share : α * (w₂ - c) < v₁
  α_pos : 0 < α
  α_lt_one : α < 1

/-- A concrete instance of Review Exercise 11's assumptions: `v₁ = v₂ = 1`, `w₁ = 3/2`,
`w₂ = 3`, `c = 1`, `α = 1/4`. -/
noncomputable def rxEx11Example : RxEx11 where
  v₁ := 1
  v₂ := 1
  w₁ := 3 / 2
  w₂ := 3
  c := 1
  α := 1 / 4
  v₁_pos := by norm_num
  v₁_lt_w₁ := by norm_num
  v₁_le_v₂ := by norm_num
  v₂_lt_w₂ := by norm_num
  gap₂ := by norm_num
  gap₁ := by norm_num
  low_share := by norm_num
  α_pos := by norm_num
  α_lt_one := by norm_num

/-- The social surplus of each consumption (Review Exercise 11): `0` (nothing), `v` (basic
good, produced at no cost), `w − c` (basic good and complement). Options are indexed by
`Fin 3`: `0` nothing, `1` basic good, `2` both. -/
def rxSurplus (v w c : ℝ) : Fin 3 → ℝ := ![0, v, w - c]

/-- The consumer's net surplus at the basic-good price `p` (no tie-in): `0`, `v − p`,
`w − p − c` (Tirole, p. 463). -/
def rxNet (v w c p : ℝ) : Fin 3 → ℝ := ![0, v - p, w - p - c]

/-- The monopolist's revenue from a consumer's choice at the basic-good price `p`. -/
def rxRev (p : ℝ) : Fin 3 → ℝ := ![0, p, p]

/-- `o` is a best response (a utility-maximising choice) for the utility vector `u`. -/
def RxBR (u : Fin 3 → ℝ) (o : Fin 3) : Prop := ∀ o', u o' ≤ u o

/-- The expected profit when a share `1 − α` of consumers choose `o₁` and a share `α`
choose `o₂` at the price `p`. -/
def rx11Profit (α p : ℝ) (o₁ o₂ : Fin 3) : ℝ := (1 - α) * rxRev p o₁ + α * rxRev p o₂

/-- **Review Exercise 11 (i)** (Tirole, p. 463). The socially efficient consumptions: type 1
consumes the basic good only, type 2 the basic good and the complement (each strictly better
than the alternatives). -/
theorem review_exercise_11_i (E : RxEx11) :
    (∀ o, o ≠ 1 → rxSurplus E.v₁ E.w₁ E.c o < rxSurplus E.v₁ E.w₁ E.c 1) ∧
      (∀ o, o ≠ 2 → rxSurplus E.v₂ E.w₂ E.c o < rxSurplus E.v₂ E.w₂ E.c 2) := by
  have := E.v₁_pos; have := E.v₁_le_v₂; have := E.gap₂; have := E.gap₁; have := E.v₂_lt_w₂
  refine ⟨fun o ho => ?_, fun o ho => ?_⟩ <;> fin_cases o <;>
    simp [rxSurplus] at ho ⊢ <;> linarith

/-- **Review Exercise 11 (ii)** (Tirole, p. 463). If the monopolist knows the types he charges
type 1 the price `v₁` (type 1 buys the basic good alone) and type 2 the price `w₂ − c` (type 2
buys the basic good and the complement); no price and no best response of the consumer yields
more from either type. Each type's revenue equals its efficient social surplus: perfect
(first-degree) discrimination. -/
theorem review_exercise_11_ii (E : RxEx11) :
    (RxBR (rxNet E.v₁ E.w₁ E.c E.v₁) 1 ∧
      ∀ p o, RxBR (rxNet E.v₁ E.w₁ E.c p) o → rxRev p o ≤ E.v₁) ∧
    (RxBR (rxNet E.v₂ E.w₂ E.c (E.w₂ - E.c)) 2 ∧
      ∀ p o, RxBR (rxNet E.v₂ E.w₂ E.c p) o → rxRev p o ≤ E.w₂ - E.c) ∧
    rxRev E.v₁ 1 = rxSurplus E.v₁ E.w₁ E.c 1 ∧
      rxRev (E.w₂ - E.c) 2 = rxSurplus E.v₂ E.w₂ E.c 2 := by
  have := E.v₁_pos; have := E.v₁_le_v₂; have := E.gap₂; have := E.gap₁; have := E.v₂_lt_w₂
  refine ⟨⟨fun o' => ?_, fun p o h => ?_⟩, ⟨fun o' => ?_, fun p o h => ?_⟩,
    by simp [rxRev, rxSurplus], by simp [rxRev, rxSurplus]⟩
  · fin_cases o' <;> simp [rxNet]
    linarith
  · have a0 := h 0; have a1 := h 1; have a2 := h 2
    fin_cases o <;> simp [rxNet, rxRev] at a0 a1 a2 ⊢ <;> linarith
  · fin_cases o' <;> simp [rxNet]
    linarith
  · have a0 := h 0; have a1 := h 1; have a2 := h 2
    fin_cases o <;> simp [rxNet, rxRev] at a0 a1 a2 ⊢ <;> linarith

/-- **Review Exercise 11 (iii)** (Tirole, p. 463). If the monopolist cannot tell the types
apart, the monopoly price is `v₁`: at `v₁` type 1 buys the basic good and type 2 the bundle
(the efficient allocation of (i)), with profit `v₁`; no price and no best responses earn more,
and every price-choice profile earning `v₁` is exactly this one. -/
theorem review_exercise_11_iii (E : RxEx11) :
    RxBR (rxNet E.v₁ E.w₁ E.c E.v₁) 1 ∧ RxBR (rxNet E.v₂ E.w₂ E.c E.v₁) 2 ∧
      rx11Profit E.α E.v₁ 1 2 = E.v₁ ∧
      (∀ p o₁ o₂, RxBR (rxNet E.v₁ E.w₁ E.c p) o₁ → RxBR (rxNet E.v₂ E.w₂ E.c p) o₂ →
        rx11Profit E.α p o₁ o₂ ≤ E.v₁) ∧
      (∀ p o₁ o₂, RxBR (rxNet E.v₁ E.w₁ E.c p) o₁ → RxBR (rxNet E.v₂ E.w₂ E.c p) o₂ →
        E.v₁ ≤ rx11Profit E.α p o₁ o₂ → p = E.v₁ ∧ o₁ = 1 ∧ o₂ = 2) := by
  have := E.v₁_pos; have := E.v₁_le_v₂; have := E.gap₂; have := E.gap₁; have := E.v₂_lt_w₂
  have := E.α_pos; have := E.α_lt_one; have := E.low_share
  refine ⟨fun o' => ?_, fun o' => ?_, by simp [rx11Profit, rxRev]; ring, ?_, ?_⟩
  · fin_cases o' <;> simp [rxNet]
    linarith
  · fin_cases o' <;> simp [rxNet] <;> linarith
  · intro p o₁ o₂ h₁ h₂
    have a0 := h₁ 0; have a1 := h₁ 1; have a2 := h₁ 2
    have b0 := h₂ 0; have b1 := h₂ 1; have b2 := h₂ 2
    fin_cases o₁ <;> fin_cases o₂ <;> simp [rxNet, rxRev, rx11Profit] at a0 a1 a2 b0 b1 b2 ⊢ <;>
      nlinarith
  · intro p o₁ o₂ h₁ h₂ hge
    have a0 := h₁ 0; have a1 := h₁ 1; have a2 := h₁ 2
    have b0 := h₂ 0; have b1 := h₂ 1; have b2 := h₂ 2
    fin_cases o₁ <;> fin_cases o₂ <;>
      simp [rxNet, rxRev, rx11Profit] at a0 a1 a2 b0 b1 b2 hge ⊢ <;> nlinarith

/-- **Review Exercise 11 (iv)** (Tirole, pp. 463-464). With the signal (all students are of
type 1; a nonstudent is of type 2 with probability `β`, `β(w₂ − c) > v₁`), the
optimal student price is `v₁` (Review Exercise 11 (ii)) and the optimal nonstudent price is
`w₂ − c`: type-1 nonstudents then buy nothing, type-2 nonstudents buy the bundle; no price or
best responses do better, and every optimal nonstudent profile is this one (third-degree
discrimination). For `β < 1` the outcome is inefficient: nonstudent welfare falls short of the
efficient level by `(1 − β)v₁`. The book's `β > α` (and even `β ≤ 1`) is not needed. -/
theorem review_exercise_11_iv (E : RxEx11) {β : ℝ}
    (hβ : E.v₁ < β * (E.w₂ - E.c)) :
    RxBR (rxNet E.v₁ E.w₁ E.c (E.w₂ - E.c)) 0 ∧ RxBR (rxNet E.v₂ E.w₂ E.c (E.w₂ - E.c)) 2 ∧
      rx11Profit β (E.w₂ - E.c) 0 2 = β * (E.w₂ - E.c) ∧
      (∀ p o₁ o₂, RxBR (rxNet E.v₁ E.w₁ E.c p) o₁ → RxBR (rxNet E.v₂ E.w₂ E.c p) o₂ →
        rx11Profit β p o₁ o₂ ≤ β * (E.w₂ - E.c)) ∧
      (∀ p o₁ o₂, RxBR (rxNet E.v₁ E.w₁ E.c p) o₁ → RxBR (rxNet E.v₂ E.w₂ E.c p) o₂ →
        β * (E.w₂ - E.c) ≤ rx11Profit β p o₁ o₂ → p = E.w₂ - E.c ∧ o₁ = 0 ∧ o₂ = 2) ∧
      (β < 1 → (1 - β) * rxSurplus E.v₁ E.w₁ E.c 0 + β * rxSurplus E.v₂ E.w₂ E.c 2 <
        (1 - β) * rxSurplus E.v₁ E.w₁ E.c 1 + β * rxSurplus E.v₂ E.w₂ E.c 2) := by
  have := E.v₁_pos; have := E.v₁_le_v₂; have := E.gap₂; have := E.gap₁; have := E.v₂_lt_w₂
  have hβ0 : 0 < β := by
    by_contra h
    have : β * (E.w₂ - E.c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by linarith)
    linarith
  refine ⟨fun o' => ?_, fun o' => ?_, by simp [rx11Profit, rxRev], ?_, ?_, fun h => ?_⟩
  · fin_cases o' <;> simp [rxNet] <;> nlinarith
  · fin_cases o' <;> simp [rxNet]
    linarith
  · intro p o₁ o₂ h₁ h₂
    have a0 := h₁ 0; have a1 := h₁ 1; have a2 := h₁ 2
    have b0 := h₂ 0; have b1 := h₂ 1; have b2 := h₂ 2
    fin_cases o₁ <;> fin_cases o₂ <;> simp [rxNet, rxRev, rx11Profit] at a0 a1 a2 b0 b1 b2 ⊢ <;>
      nlinarith
  · intro p o₁ o₂ h₁ h₂ hge
    have a0 := h₁ 0; have a1 := h₁ 1; have a2 := h₁ 2
    have b0 := h₂ 0; have b1 := h₂ 1; have b2 := h₂ 2
    fin_cases o₁ <;> fin_cases o₂ <;>
      simp [rxNet, rxRev, rx11Profit] at a0 a1 a2 b0 b1 b2 hge ⊢ <;> nlinarith
  · simp only [rxSurplus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    nlinarith

/-- **Review Exercise 11 (iv)**, the printed claim at `β = 1` (Tirole, p. 464): then there
are no type-1 nonstudents and the discriminatory outcome attains the efficient nonstudent
welfare, so "discrimination leads to an inefficient outcome" needs `β < 1`. -/
theorem review_exercise_11_iv_beta_one (E : RxEx11) :
    (1 - 1) * rxSurplus E.v₁ E.w₁ E.c 0 + 1 * rxSurplus E.v₂ E.w₂ E.c 2 =
      (1 - 1) * rxSurplus E.v₁ E.w₁ E.c 1 + 1 * rxSurplus E.v₂ E.w₂ E.c 2 := by
  ring

/-- The consumer's net surplus with a tie-in (Review Exercise 11 (v)): the monopolist sells the
basic good alone at `pb` and the bundle (basic good plus complement) at `pB`; the complement
cannot be combined with a separately bought basic good. -/
def rxTieNet (v w pb pB : ℝ) : Fin 3 → ℝ := ![0, v - pb, w - pB]

/-- The monopolist's revenue net of the complement's cost `c` under the tie-in. -/
def rxTieRev (c pb pB : ℝ) : Fin 3 → ℝ := ![0, pb, pB - c]

/-- The expected profit under the tie-in. -/
def rx11TieProfit (α c pb pB : ℝ) (o₁ o₂ : Fin 3) : ℝ :=
  (1 - α) * rxTieRev c pb pB o₁ + α * rxTieRev c pb pB o₂

/-- **Review Exercise 11 (v)** (Tirole, p. 464). With the tie-in (and no signal), selling the
basic good alone at `v₁` and the bundle at `v₁ + (w₂ − v₂)` (type 1 buys the basic good, type
2 the bundle: second-degree discrimination) earns `v₁ + α(w₂ − v₂ − c) > v₁`, the no-tie
profit of (iii); no prices and best responses earn more, and every optimal profile is exactly
this one. -/
theorem review_exercise_11_v (E : RxEx11) :
    RxBR (rxTieNet E.v₁ E.w₁ E.v₁ (E.v₁ + (E.w₂ - E.v₂))) 1 ∧
      RxBR (rxTieNet E.v₂ E.w₂ E.v₁ (E.v₁ + (E.w₂ - E.v₂))) 2 ∧
      rx11TieProfit E.α E.c E.v₁ (E.v₁ + (E.w₂ - E.v₂)) 1 2 =
        E.v₁ + E.α * (E.w₂ - E.v₂ - E.c) ∧
      E.v₁ < E.v₁ + E.α * (E.w₂ - E.v₂ - E.c) ∧
      (∀ pb pB o₁ o₂, RxBR (rxTieNet E.v₁ E.w₁ pb pB) o₁ → RxBR (rxTieNet E.v₂ E.w₂ pb pB) o₂ →
        rx11TieProfit E.α E.c pb pB o₁ o₂ ≤ E.v₁ + E.α * (E.w₂ - E.v₂ - E.c)) ∧
      (∀ pb pB o₁ o₂, RxBR (rxTieNet E.v₁ E.w₁ pb pB) o₁ → RxBR (rxTieNet E.v₂ E.w₂ pb pB) o₂ →
        E.v₁ + E.α * (E.w₂ - E.v₂ - E.c) ≤ rx11TieProfit E.α E.c pb pB o₁ o₂ →
        pb = E.v₁ ∧ pB = E.v₁ + (E.w₂ - E.v₂) ∧ o₁ = 1 ∧ o₂ = 2) := by
  have := E.v₁_pos; have := E.v₁_le_v₂; have := E.gap₂; have := E.gap₁; have := E.v₂_lt_w₂
  have := E.α_pos; have := E.α_lt_one; have := E.low_share
  refine ⟨fun o' => ?_, fun o' => ?_, by simp [rx11TieProfit, rxTieRev]; ring,
    by nlinarith, ?_, ?_⟩
  · fin_cases o' <;> simp [rxTieNet]
    linarith
  · fin_cases o' <;> simp [rxTieNet] <;> linarith
  · intro pb pB o₁ o₂ h₁ h₂
    have a0 := h₁ 0; have a1 := h₁ 1; have a2 := h₁ 2
    have b0 := h₂ 0; have b1 := h₂ 1; have b2 := h₂ 2
    fin_cases o₁ <;> fin_cases o₂ <;>
      simp [rxTieNet, rxTieRev, rx11TieProfit] at a0 a1 a2 b0 b1 b2 ⊢ <;> nlinarith
  · intro pb pB o₁ o₂ h₁ h₂ hge
    have a0 := h₁ 0; have a1 := h₁ 1; have a2 := h₁ 2
    have b0 := h₂ 0; have b1 := h₂ 1; have b2 := h₂ 2
    fin_cases o₁ <;> fin_cases o₂ <;>
      simp [rxTieNet, rxTieRev, rx11TieProfit] at a0 a1 a2 b0 b1 b2 hge <;>
      first
      | (exfalso; nlinarith)
      | exact ⟨by nlinarith, by nlinarith, rfl, rfl⟩

/-! ### Review Exercise 12 -/

/-- **Review Exercise 12 (i)** (Tirole, p. 464). If explicit (input-price) discrimination is
impossible, the input monopolist can still realise the discriminatory profit by integrating
into the final-goods market whose stand-alone optimal price is the lower one: for any revenue
functions with maximisers `p₁`, `p₂`, some integrated policy earns `f₁(p₁) + f₂(p₂)`, which is
at least every uniform profit. -/
theorem review_exercise_12_i {f₁ f₂ : ℝ → ℝ} {p₁ p₂ : ℝ} (h₁ : ∀ p, f₁ p ≤ f₁ p₁)
    (h₂ : ∀ p, f₂ p ≤ f₂ p₂) :
    (∃ w P, rxIntProfit f₁ f₂ w P = f₁ p₁ + f₂ p₂ ∨ rxIntProfit f₂ f₁ w P = f₁ p₁ + f₂ p₂) ∧
      ∀ p, f₁ p + f₂ p ≤ f₁ p₁ + f₂ p₂ := by
  refine ⟨?_, fun p => add_le_add (h₁ p) (h₂ p)⟩
  rcases le_total p₂ p₁ with h | h
  · exact ⟨p₁, p₂, Or.inl (rx_int_low_eq h)⟩
  · exact ⟨p₂, p₁, Or.inr (by rw [rx_int_low_eq h, add_comm])⟩

/-- **Review Exercise 12 (i)**, strict incentive (Tirole, p. 464): if each market's optimal
price is unique and the two differ, the discriminatory profit (hence the integrated profit)
strictly exceeds every uniform profit. -/
theorem review_exercise_12_i_strict {f₁ f₂ : ℝ → ℝ} {p₁ p₂ : ℝ}
    (h₁ : ∀ p, p ≠ p₁ → f₁ p < f₁ p₁) (h₂ : ∀ p, p ≠ p₂ → f₂ p < f₂ p₂) (hne : p₁ ≠ p₂) :
    ∀ p, f₁ p + f₂ p < f₁ p₁ + f₂ p₂ := by
  intro p
  have h₂' : f₂ p ≤ f₂ p₂ := by
    rcases eq_or_ne p p₂ with h | h
    · rw [h]
    · exact (h₂ p h).le
  rcases eq_or_ne p p₁ with h | h
  · rw [h]; linarith [h₂ p₁ hne]
  · linarith [h₁ p h]

/-- The elasticity `bp/(a − bp)` of the linear demand `a − bp` at the price `p`. -/
noncomputable def rxElast (a b p : ℝ) : ℝ := b * p / (a - b * p)

/-- **Review Exercise 12 (ii)** (Tirole, p. 464), linear demands `max(0, aᵢ − bᵢp)`. If market
2's demand is the more elastic at some common price `p` where both are positive, then its
optimal price is the lower one, integration into market 2 earns the full discriminatory profit,
and integration into market 1 earns strictly less, whatever its prices. So the monopolist
integrates into the market with the more elastic demand. -/
theorem review_exercise_12_ii {a₁ b₁ a₂ b₂ p : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂)
    (hb₂ : 0 < b₂) (hp : 0 < p) (hp₁ : b₁ * p < a₁) (hp₂ : b₂ * p < a₂)
    (hel : rxElast a₁ b₁ p < rxElast a₂ b₂ p) :
    a₂ / (2 * b₂) < a₁ / (2 * b₁) ∧
      rxIntProfit (rxLin a₁ b₁) (rxLin a₂ b₂) (a₁ / (2 * b₁)) (a₂ / (2 * b₂)) =
        a₁ ^ 2 / (4 * b₁) + a₂ ^ 2 / (4 * b₂) ∧
      ∀ w P, rxIntProfit (rxLin a₂ b₂) (rxLin a₁ b₁) w P <
        a₁ ^ 2 / (4 * b₁) + a₂ ^ 2 / (4 * b₂) := by
  have key : b₁ * a₂ < b₂ * a₁ := by
    unfold rxElast at hel
    rw [div_lt_div_iff₀ (by linarith) (by linarith)] at hel
    by_contra hc
    nlinarith [mul_nonneg hp.le (sub_nonneg.2 (not_lt.1 hc))]
  have hlt : a₂ / (2 * b₂) < a₁ / (2 * b₁) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  refine ⟨hlt, ?_, fun w P => ?_⟩
  · rw [rx_int_low_eq hlt.le, rxLin_at ha₁.le hb₁, rxLin_at ha₂.le hb₂]
  · obtain ⟨q, hq⟩ := rx_int_high_le (fH := rxLin a₁ b₁) (fL := rxLin a₂ b₂) hlt.le
      (fun q => by rw [rxLin_at ha₁.le hb₁]; exact rxLin_le hb₁ q)
      (fun q r h hr => rxLin_mono ha₁.le hb₁ h hr)
      (fun q r hq hqr => rxLin_anti ha₂.le hb₂ hq hqr) w P
    have hs := review_exercise_12_i_strict (f₁ := rxLin a₁ b₁) (f₂ := rxLin a₂ b₂)
      (fun q hq => by rw [rxLin_at ha₁.le hb₁]; exact rxLin_lt ha₁ hb₁ hq)
      (fun q hq => by rw [rxLin_at ha₂.le hb₂]; exact rxLin_lt ha₂ hb₂ hq) hlt.ne' q
    rw [rxLin_at ha₁.le hb₁, rxLin_at ha₂.le hb₂] at hs
    linarith

/-- **Review Exercise 12 (iii)** (Tirole, p. 464), the squeeze. After integration into the more
elastic market, independent producers there buy the input at the open price `pH` (the other
market's discriminatory price), above that market's final price `pL`; at any final price
`m ≤ pL` each unit they sell (one-for-one technology) loses `pH − m > 0`, so any positive
output `y` makes a loss. -/
theorem review_exercise_12_iii {pL pH m y : ℝ} (hLH : pL < pH) (hm : m ≤ pL) (hy : 0 < y) :
    (m - pH) * y < 0 :=
  mul_neg_of_neg_of_pos (by linarith) hy

/-! ### Review Exercise 13 -/

/-- The gross value of `n` rides for a visitor with ride demand `max(0, a − p)`:
`a·min(n, a) − min(n, a)²/2` (rides beyond `a` are worth nothing). -/
noncomputable def rxRideU (a n : ℝ) : ℝ := a * min n a - min n a ^ 2 / 2

/-- **Review Exercise 13 (i)** (Tirole, p. 464), one visitor type (ride demand `a − p`, zero
marginal cost of a ride). A per-ride fee earns at most `a²/4`; a package of `a` rides at the
fee `a²/2` is (just) accepted and earns `a²/2`, the most any accepted package can earn. -/
theorem review_exercise_13_i_single {a : ℝ} (ha : 0 < a) :
    (∀ p, rxLin a 1 p ≤ a ^ 2 / 4) ∧ rxRideU a a - a ^ 2 / 2 = 0 ∧
      (∀ n F, 0 ≤ rxRideU a n - F → F ≤ a ^ 2 / 2) ∧ a ^ 2 / 4 < a ^ 2 / 2 := by
  refine ⟨fun p => by simpa using rxLin_le (a := a) one_pos p, ?_, fun n F h => ?_,
    by nlinarith [mul_pos ha ha]⟩
  · unfold rxRideU; rw [min_self]; ring
  · unfold rxRideU at h; nlinarith [sq_nonneg (a - min n a)]

/-- **Review Exercise 13 (i)** (Tirole, p. 464), two visitor types (ride demands `1 − p` and
`2 − p`, equal shares, zero marginal cost). No per-ride fee earns more than `9/16`. The
two-package menu "economy" (1 ride for `1/2`) and "adventure" (2 rides for `1`) is
self-selecting (type 1 picks economy, type 2 adventure; option `0` is no purchase) and earns
`3/4 > 9/16`. -/
theorem review_exercise_13_i :
    (∀ p, (1 / 2) * rxLin 1 1 p + (1 / 2) * rxLin 2 1 p ≤ 9 / 16) ∧
      RxBR ![0, rxRideU 1 1 - 1 / 2, rxRideU 1 2 - 1] 1 ∧
      RxBR ![0, rxRideU 2 1 - 1 / 2, rxRideU 2 2 - 1] 2 ∧
      (1 / 2) * (![0, 1 / 2, 1] : Fin 3 → ℝ) 1 + (1 / 2) * (![0, 1 / 2, 1] : Fin 3 → ℝ) 2 =
        3 / 4 ∧
      (9 / 16 : ℝ) < 3 / 4 := by
  refine ⟨fun p => ?_, fun o => ?_, fun o => ?_, by norm_num, by norm_num⟩
  · rcases le_or_gt p 1 with h | h
    · unfold rxLin rxDem
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      nlinarith [sq_nonneg (p - 3 / 4)]
    · have h1 : rxLin 1 1 p = 0 := by
        unfold rxLin rxDem; rw [max_eq_left (by linarith), mul_zero]
      have h2 := rxLin_le (a := 2) one_pos p
      rw [h1]; norm_num at h2 ⊢; linarith
  · fin_cases o <;> norm_num [rxRideU, min_def]
  · fin_cases o <;> norm_num [rxRideU, min_def]

/-! ### Review Exercise 14 -/

/-- The consumer surplus `(a − p)²/2` of the demand `a − p` at a price `p ≤ a`
(Review Exercise 14). -/
noncomputable def rx14S (a p : ℝ) : ℝ := (a - p) ^ 2 / 2

/-- The monopolist's linear-pricing profit facing the demand `a − p` (zero marginal cost) and a
competitive fringe at `p₀`: the consumer buys from the monopolist iff `p ≤ p₀` (ties to the
monopolist). -/
noncomputable def rx14Lin (a p₀ p : ℝ) : ℝ := if p ≤ p₀ then p * (a - p) else 0

/-- The monopolist's profit from a two-part tariff (fixed fee `A`, marginal price `p`) with the
fringe at `p₀`: the consumer accepts iff her surplus at the price `min(p, p₀)` net of `A` is at
least her fringe-only surplus (ties to acceptance); if `p > p₀` she buys the units from the
fringe. -/
noncomputable def rx14TP (a p₀ A p : ℝ) : ℝ :=
  if rx14S a p₀ ≤ rx14S a (min p p₀) - A then A + rx14Lin a p₀ p else 0

/-- The capped linear monopoly price `min(a/2, p₀)` maximises the linear-pricing profit. -/
theorem rx14Lin_max {a p₀ : ℝ} (hp₀ : 0 < p₀) (ha : p₀ < a) (p : ℝ) :
    rx14Lin a p₀ p ≤ rx14Lin a p₀ (min (a / 2) p₀) := by
  have hm : min (a / 2) p₀ ≤ p₀ := min_le_right _ _
  have hm0 : 0 < min (a / 2) p₀ := lt_min (by linarith) hp₀
  unfold rx14Lin
  simp only [hm, ↓reduceIte]
  split_ifs with h
  · rcases le_total (a / 2) p₀ with h2 | h2
    · rw [min_eq_left h2]; nlinarith [sq_nonneg (p - a / 2)]
    · rw [min_eq_right h2]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (show 0 ≤ a - p - p₀ by linarith)]
  · exact mul_nonneg hm0.le (by linarith)

/-- **Review Exercise 14 (i)** (Tirole, p. 464). One consumer with demand `a − p`, zero
marginal cost, a competitive fringe at `0 < p₀ < a`. Under a linear tariff the optimal price
is `min(a/2, p₀)`. Under two-part pricing the optimum is the marginal price `0` (marginal
cost) with the fee `S(0) − S(p₀)`, earning `ap₀ − p₀²/2`; no two-part tariff earns more, and
this strictly exceeds the linear profit. -/
theorem review_exercise_14_i {a p₀ : ℝ} (hp₀ : 0 < p₀) (ha : p₀ < a) :
    (∀ p, rx14Lin a p₀ p ≤ rx14Lin a p₀ (min (a / 2) p₀)) ∧
      rx14TP a p₀ (rx14S a 0 - rx14S a p₀) 0 = a * p₀ - p₀ ^ 2 / 2 ∧
      (∀ A p, rx14TP a p₀ A p ≤ a * p₀ - p₀ ^ 2 / 2) ∧
      rx14Lin a p₀ (min (a / 2) p₀) < a * p₀ - p₀ ^ 2 / 2 := by
  have hpos : 0 < p₀ * (a - p₀) := mul_pos hp₀ (by linarith)
  refine ⟨rx14Lin_max hp₀ ha, ?_, fun A p => ?_, ?_⟩
  · unfold rx14TP rx14Lin
    rw [min_eq_left hp₀.le]
    split_ifs with h1 h2
    · unfold rx14S; ring
    · exact absurd hp₀.le h2
    · exact (h1 (by linarith)).elim
  · unfold rx14TP rx14Lin
    split_ifs with h1 h2
    · rw [min_eq_left h2] at h1; unfold rx14S at h1; nlinarith [sq_nonneg p]
    · rw [min_eq_right (not_le.1 h2).le] at h1; nlinarith
    · nlinarith
  · rcases le_total (a / 2) p₀ with h2 | h2
    · rw [min_eq_left h2]
      simp only [rx14Lin, h2, ↓reduceIte]
      nlinarith [mul_le_mul_of_nonneg_left (show a - p₀ ≤ a / 2 by linarith)
        (show 0 ≤ a - p₀ by linarith)]
    · rw [min_eq_right h2]
      simp only [rx14Lin, le_refl, ↓reduceIte]
      nlinarith [mul_pos hp₀ hp₀]

/-- Welfare (consumer surplus plus profit) when a type with demand `a − p` buys from the
monopolist at the price `p` (Review Exercise 14; the fringe then sells nothing). -/
noncomputable def rx14W (a p : ℝ) : ℝ := rx14S a p + p * (a - p)

/-- **Review Exercise 14 (ii)** (Tirole, p. 464), the prices. Two types with demands `a₁ − p`
(share `x`) and `a₂ − p`, `p₀ < a₁ < a₂`, in the case `a₂/2 > p₀ > a₁/2`: third-degree
discrimination charges `a₁/2` and `p₀`; the uniform linear profit is the linear profit of the
average demand `ā − p`, `ā = xa₁ + (1 − x)a₂`, maximised at `min(ā/2, p₀)`. -/
theorem review_exercise_14_ii {a₁ a₂ p₀ x : ℝ} (hp₀ : 0 < p₀) (h₁ : p₀ < a₁) (h₁₂ : a₁ < a₂)
    (hx1 : x ≤ 1) (hc₁ : a₁ / 2 < p₀) (hc₂ : p₀ < a₂ / 2) :
    (∀ p, rx14Lin a₁ p₀ p ≤ rx14Lin a₁ p₀ (a₁ / 2)) ∧
      (∀ p, rx14Lin a₂ p₀ p ≤ rx14Lin a₂ p₀ p₀) ∧
      (∀ p, x * rx14Lin a₁ p₀ p + (1 - x) * rx14Lin a₂ p₀ p =
        rx14Lin (x * a₁ + (1 - x) * a₂) p₀ p) ∧
      ∀ p, rx14Lin (x * a₁ + (1 - x) * a₂) p₀ p ≤
        rx14Lin (x * a₁ + (1 - x) * a₂) p₀ (min ((x * a₁ + (1 - x) * a₂) / 2) p₀) := by
  have hā : p₀ < x * a₁ + (1 - x) * a₂ := by
    nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 h₁₂.le)]
  refine ⟨fun p => ?_, fun p => ?_, fun p => ?_, rx14Lin_max hp₀ hā⟩
  · have := rx14Lin_max hp₀ h₁ p; rwa [min_eq_left hc₁.le] at this
  · have := rx14Lin_max hp₀ (h₁.trans h₁₂) p; rwa [min_eq_right hc₂.le] at this
  · unfold rx14Lin; split_ifs <;> ring

/-- **Review Exercise 14 (ii)** (Tirole, p. 464), the case `ā/2 ≥ p₀`: the uniform price is
`p₀`; type 1's price rises from `a₁/2` to `p₀` while type 2's is unchanged, so uniform pricing
strictly lowers both total output and welfare. -/
theorem review_exercise_14_ii_uniform_lowers {a₁ a₂ p₀ x : ℝ} (hx0 : 0 < x)
    (hc₁ : a₁ / 2 < p₀) (h₁ : p₀ < a₁) (hbar : p₀ ≤ (x * a₁ + (1 - x) * a₂) / 2) :
    min ((x * a₁ + (1 - x) * a₂) / 2) p₀ = p₀ ∧
      x * (a₁ - p₀) + (1 - x) * (a₂ - p₀) < x * (a₁ - a₁ / 2) + (1 - x) * (a₂ - p₀) ∧
      x * rx14W a₁ p₀ + (1 - x) * rx14W a₂ p₀ <
        x * rx14W a₁ (a₁ / 2) + (1 - x) * rx14W a₂ p₀ := by
  refine ⟨min_eq_right hbar, by nlinarith, ?_⟩
  unfold rx14W rx14S
  nlinarith [mul_pos hx0 (show 0 < p₀ ^ 2 - (a₁ / 2) ^ 2 by nlinarith)]

/-- **Review Exercise 14 (ii)** (Tirole, p. 464), output in the case `ā/2 < p₀ < a₂/2`: the
uniform price is `ā/2`, and third-degree discrimination yields strictly larger total output
(by `(1 − x)(a₂/2 − p₀)`), unlike linear demands without a fringe, where output is unchanged
(Robinson, `claim_3_2_2_1_c`). -/
theorem review_exercise_14_ii_output {a₁ a₂ p₀ x : ℝ} (hx1 : x < 1)
    (hbar : (x * a₁ + (1 - x) * a₂) / 2 < p₀) (hc₂ : p₀ < a₂ / 2) :
    min ((x * a₁ + (1 - x) * a₂) / 2) p₀ = (x * a₁ + (1 - x) * a₂) / 2 ∧
      x * (a₁ - (x * a₁ + (1 - x) * a₂) / 2) + (1 - x) * (a₂ - (x * a₁ + (1 - x) * a₂) / 2) <
        x * (a₁ - a₁ / 2) + (1 - x) * (a₂ - p₀) := by
  refine ⟨min_eq_left hbar.le, ?_⟩
  nlinarith [mul_pos (sub_pos.2 hx1) (sub_pos.2 hc₂)]

/-- **Review Exercise 14 (ii)** (Tirole, p. 464): "Would uniform (linear) pricing increase
welfare?" Not necessarily, and when `ā/2 < p₀ < a₂/2` it can go either way. With `a₁ = 2`,
`a₂ = 4`, `p₀ = 3/2`, `x = 3/5` (uniform price `ā/2 = 7/5`) uniform pricing lowers welfare; with
`a₂ = 151/50`, `x = 1/2` (uniform price `251/200`) it raises welfare. Under
Robinson-Schmalensee (linear demands, all markets served, no fringe) uniform pricing always
weakly raises welfare (`claim_3_2_2_1_d`); here the fringe kinks type 2's demand at `p₀`. -/
theorem review_exercise_14_ii_welfare :
    ((3 / 5 : ℝ) * 2 + (1 - 3 / 5) * 4) / 2 = 7 / 5 ∧ (7 / 5 : ℝ) < 3 / 2 ∧
      (2 / 2 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 4 / 2 ∧
      (3 / 5) * rx14W 2 (7 / 5) + (1 - 3 / 5) * rx14W 4 (7 / 5) <
        (3 / 5) * rx14W 2 (2 / 2) + (1 - 3 / 5) * rx14W 4 (3 / 2) ∧
      ((1 / 2 : ℝ) * 2 + (1 - 1 / 2) * (151 / 50)) / 2 = 251 / 200 ∧
      (251 / 200 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 151 / 50 / 2 ∧
      (1 / 2) * rx14W 2 (2 / 2) + (1 - 1 / 2) * rx14W (151 / 50) (3 / 2) <
        (1 / 2) * rx14W 2 (251 / 200) + (1 - 1 / 2) * rx14W (151 / 50) (251 / 200) := by
  norm_num [rx14W, rx14S]

/-- The expected two-part-tariff profit when two types (shares `x`, `1 − x`) face one tariff
`(A, p)` and the fringe at `p₀` (Review Exercise 14 (iii)). -/
noncomputable def rx14TP2 (x a₁ a₂ p₀ A p : ℝ) : ℝ :=
  x * rx14TP a₁ p₀ A p + (1 - x) * rx14TP a₂ p₀ A p

/-- A two-part tariff whose marginal price exceeds the fringe price earns at most `0`. -/
theorem rx14TP_le_zero_above {a p₀ A p : ℝ} (hp : p₀ < p) : rx14TP a p₀ A p ≤ 0 := by
  unfold rx14TP rx14Lin
  rw [min_eq_right hp.le]
  split_ifs with h1 h2
  · exact absurd h2 (not_le.2 hp)
  · linarith
  · exact le_rfl

/-- With a nonnegative fee and a marginal price in `[0, p₀]` the profit is nonnegative. -/
theorem rx14TP_nonneg {a p₀ A q : ℝ} (hA : 0 ≤ A) (hq0 : 0 ≤ q) (hq : q ≤ p₀) (ha : p₀ < a) :
    0 ≤ rx14TP a p₀ A q := by
  unfold rx14TP rx14Lin
  rw [min_eq_left hq]
  split_ifs with h1
  · nlinarith [mul_nonneg hq0 (show 0 ≤ a - q by linarith)]
  · exact le_rfl

/-- The profit from a participating type when `p ≤ p₀`. -/
theorem rx14TP_part {a p₀ A p : ℝ} (hp : p ≤ p₀) (h : rx14S a p₀ ≤ rx14S a p - A) :
    rx14TP a p₀ A p = A + p * (a - p) := by
  unfold rx14TP rx14Lin
  rw [min_eq_left hp]
  simp only [h, hp, ↓reduceIte]

/-- The profit from a non-participating type when `p ≤ p₀`. -/
theorem rx14TP_not_part {a p₀ A p : ℝ} (hp : p ≤ p₀) (h : ¬ rx14S a p₀ ≤ rx14S a p - A) :
    rx14TP a p₀ A p = 0 := by
  unfold rx14TP
  rw [min_eq_left hp]
  simp only [h, ↓reduceIte]

/-- If the low-demand type accepts a two-part tariff with `p ≤ p₀`, so does the high type. -/
theorem rx14_part_mono {a₁ a₂ p₀ A p : ℝ} (hp : p ≤ p₀) (h₁₂ : a₁ ≤ a₂)
    (h : rx14S a₁ p₀ ≤ rx14S a₁ p - A) : rx14S a₂ p₀ ≤ rx14S a₂ p - A := by
  unfold rx14S at *
  nlinarith [mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 h₁₂)]

/-- **Review Exercise 14 (iii)** (Tirole, p. 464), second-degree discrimination with the
fringe. Every two-part tariff whose marginal price exceeds the linear monopoly price
`min(ā/2, p₀)` is weakly beaten by a two-part tariff whose marginal price is at most that
price: the marginal price under a two-part tariff can be taken no higher than the monopoly
price under linear pricing. -/
theorem review_exercise_14_iii {a₁ a₂ p₀ x : ℝ} (hp₀ : 0 < p₀) (h₁ : p₀ < a₁) (h₁₂ : a₁ ≤ a₂)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (A p : ℝ)
    (hp : min ((x * a₁ + (1 - x) * a₂) / 2) p₀ < p) :
    ∃ A' p', p' ≤ min ((x * a₁ + (1 - x) * a₂) / 2) p₀ ∧
      rx14TP2 x a₁ a₂ p₀ A p ≤ rx14TP2 x a₁ a₂ p₀ A' p' := by
  have hā1 : a₁ ≤ x * a₁ + (1 - x) * a₂ := by
    nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 h₁₂)]
  have hpu0 : 0 < min ((x * a₁ + (1 - x) * a₂) / 2) p₀ := lt_min (by linarith) hp₀
  have hpup : min ((x * a₁ + (1 - x) * a₂) / 2) p₀ ≤ p₀ := min_le_right _ _
  have hfall : 0 ≤ rx14TP2 x a₁ a₂ p₀ 0 (min ((x * a₁ + (1 - x) * a₂) / 2) p₀) := by
    unfold rx14TP2
    exact add_nonneg (mul_nonneg hx0 (rx14TP_nonneg le_rfl hpu0.le hpup h₁))
      (mul_nonneg (sub_nonneg.2 hx1) (rx14TP_nonneg le_rfl hpu0.le hpup (by linarith)))
  by_cases hpp : p ≤ p₀
  swap
  · refine ⟨0, _, le_rfl, ?_⟩
    have e1 := rx14TP_le_zero_above (a := a₁) (A := A) (not_le.1 hpp)
    have e2 := rx14TP_le_zero_above (a := a₂) (A := A) (not_le.1 hpp)
    unfold rx14TP2 at hfall ⊢
    nlinarith [mul_nonneg hx0 (neg_nonneg.2 e1), mul_nonneg (sub_nonneg.2 hx1) (neg_nonneg.2 e2)]
  have hā2 : (x * a₁ + (1 - x) * a₂) / 2 < p₀ := by
    by_contra hc
    rw [min_eq_right (not_lt.1 hc)] at hp
    linarith
  have hpu : min ((x * a₁ + (1 - x) * a₂) / 2) p₀ = (x * a₁ + (1 - x) * a₂) / 2 :=
    min_eq_left hā2.le
  by_cases hP1 : rx14S a₁ p₀ ≤ rx14S a₁ p - A
  · have hP2 := rx14_part_mono hpp h₁₂ hP1
    refine ⟨rx14S a₁ ((x * a₁ + (1 - x) * a₂) / 2) - rx14S a₁ p₀,
      (x * a₁ + (1 - x) * a₂) / 2, hpu.ge, ?_⟩
    have q1 : rx14S a₁ p₀ ≤ rx14S a₁ ((x * a₁ + (1 - x) * a₂) / 2) -
        (rx14S a₁ ((x * a₁ + (1 - x) * a₂) / 2) - rx14S a₁ p₀) := by linarith
    have f1 := rx14TP_part (a := a₁) hā2.le q1
    have f2 := rx14TP_part (a := a₂) hā2.le (rx14_part_mono hā2.le h₁₂ q1)
    unfold rx14TP2
    rw [rx14TP_part hpp hP1, rx14TP_part hpp hP2, f1, f2]
    rw [hpu] at hp
    have key : 0 ≤ (p - (x * a₁ + (1 - x) * a₂) / 2) *
        ((p + (x * a₁ + (1 - x) * a₂) / 2) / 2 - (x * a₁ + (1 - x) * a₂ - a₁)) :=
      mul_nonneg (by linarith) (by linarith)
    unfold rx14S at hP1 ⊢
    nlinarith [key, hP1]
  · by_cases hP2 : rx14S a₂ p₀ ≤ rx14S a₂ p - A
    · refine ⟨rx14S a₂ 0 - rx14S a₂ p₀, 0, hpu0.le, ?_⟩
      have hA'' : 0 ≤ rx14S a₂ 0 - rx14S a₂ p₀ := by
        unfold rx14S; nlinarith [mul_pos hp₀ (show 0 < a₂ - p₀ by linarith)]
      have q2 : rx14S a₂ p₀ ≤ rx14S a₂ 0 - (rx14S a₂ 0 - rx14S a₂ p₀) := by linarith
      have f1 := rx14TP_nonneg (a := a₁) hA'' le_rfl hp₀.le h₁
      unfold rx14TP2
      rw [rx14TP_not_part hpp hP1, rx14TP_part hpp hP2, rx14TP_part hp₀.le q2]
      have hgap : A + p * (a₂ - p) ≤ rx14S a₂ 0 - rx14S a₂ p₀ + 0 * (a₂ - 0) := by
        unfold rx14S at hP2 ⊢; nlinarith [sq_nonneg p]
      nlinarith [mul_nonneg hx0 f1, mul_le_mul_of_nonneg_left hgap (sub_nonneg.2 hx1)]
    · refine ⟨0, _, le_rfl, ?_⟩
      unfold rx14TP2 at hfall ⊢
      rw [rx14TP_not_part hpp hP1, rx14TP_not_part hpp hP2]
      linarith

/-- **Review Exercise 14 (iii)** (Tirole, p. 464), the tariff serving both types. With the low
type's participation binding, `A = S₁(p) − S₁(p₀)`, the profit `S₁(p) − S₁(p₀) + p(ā − p)` is
maximised over `p ≤ p₀` at `min(ā − a₁, p₀)`, which lies at or below the linear monopoly price
`min(ā/2, p₀)` (and above marginal cost `0` when `a₁ < a₂`, `x < 1`). -/
theorem review_exercise_14_iii_both {a₁ a₂ p₀ x : ℝ} (h₁ : p₀ < a₁) :
    min (x * a₁ + (1 - x) * a₂ - a₁) p₀ ≤ min ((x * a₁ + (1 - x) * a₂) / 2) p₀ ∧
      ∀ p, p ≤ p₀ → rx14S a₁ p - rx14S a₁ p₀ + p * (x * a₁ + (1 - x) * a₂ - p) ≤
        rx14S a₁ (min (x * a₁ + (1 - x) * a₂ - a₁) p₀) - rx14S a₁ p₀ +
          min (x * a₁ + (1 - x) * a₂ - a₁) p₀ *
            (x * a₁ + (1 - x) * a₂ - min (x * a₁ + (1 - x) * a₂ - a₁) p₀) := by
  refine ⟨?_, fun p hp => ?_⟩
  · rcases le_total (x * a₁ + (1 - x) * a₂) (2 * a₁) with h | h
    · exact min_le_min (by linarith) le_rfl
    · rw [min_eq_right (show p₀ ≤ (x * a₁ + (1 - x) * a₂) / 2 by linarith)]
      exact min_le_right _ _
  · unfold rx14S
    rcases le_total (x * a₁ + (1 - x) * a₂ - a₁) p₀ with h | h
    · rw [min_eq_left h]; nlinarith [sq_nonneg (p - (x * a₁ + (1 - x) * a₂ - a₁))]
    · rw [min_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.2 hp)
        (show 0 ≤ x * a₁ + (1 - x) * a₂ - a₁ - (p₀ + p) / 2 by linarith)]

/-! ### Review Exercises 15 and 16 -/

/-- The franchisor's profit when it buys supplies at the market price `c`, resells them to its
franchisees at `w` and charges no franchise fee (Review Exercise 16): franchisees (shares `x`,
`1 − x`) have supply demands `max(0, A₁ − w)` and `max(0, A₂ − w)`. -/
def rx16Profit (x A₁ A₂ c w : ℝ) : ℝ := (w - c) * (x * rxDem A₁ 1 w + (1 - x) * rxDem A₂ 1 w)

/-- **Review Exercise 16 (iii)** (Tirole, pp. 464-465). With the tie-in and no franchise fee,
every profit-maximising price of the tied supplies exceeds the price `c` franchisees would have
paid third parties: the tie-in acts as a metering device. -/
theorem review_exercise_16_iii {x A₁ A₂ c w : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (h₁ : c < A₁)
    (h₂ : c < A₂) (hopt : ∀ w', rx16Profit x A₁ A₂ c w' ≤ rx16Profit x A₁ A₂ c w) : c < w := by
  by_contra hw
  have hw' : w - c ≤ 0 := by linarith [not_lt.1 hw]
  have hm := lt_min (sub_pos.2 h₁) (sub_pos.2 h₂)
  have hm1 := min_le_left (A₁ - c) (A₂ - c)
  have hm2 := min_le_right (A₁ - c) (A₂ - c)
  have hd1 : min (A₁ - c) (A₂ - c) / 2 ≤ rxDem A₁ 1 (c + min (A₁ - c) (A₂ - c) / 2) :=
    le_max_of_le_right (by linarith)
  have hd2 : min (A₁ - c) (A₂ - c) / 2 ≤ rxDem A₂ 1 (c + min (A₁ - c) (A₂ - c) / 2) :=
    le_max_of_le_right (by linarith)
  have hpos : 0 < rx16Profit x A₁ A₂ c (c + min (A₁ - c) (A₂ - c) / 2) := by
    unfold rx16Profit
    have hs : min (A₁ - c) (A₂ - c) / 2 ≤ x * rxDem A₁ 1 (c + min (A₁ - c) (A₂ - c) / 2) +
        (1 - x) * rxDem A₂ 1 (c + min (A₁ - c) (A₂ - c) / 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hd1 hx0,
        mul_le_mul_of_nonneg_left hd2 (sub_nonneg.2 hx1)]
    nlinarith
  have hneg : rx16Profit x A₁ A₂ c w ≤ 0 := by
    unfold rx16Profit
    exact mul_nonpos_of_nonpos_of_nonneg hw' (add_nonneg (mul_nonneg hx0 (le_max_left _ _))
      (mul_nonneg (sub_nonneg.2 hx1) (le_max_left _ _)))
  linarith [hopt (c + min (A₁ - c) (A₂ - c) / 2)]

/-! ### Review Exercise 17 -/

/-- The demand of a Hotelling firm at an end of the unit segment charging `p` when its rival at
the other end charges `q` (Review Exercise 17): consumers buy from it iff it gives the lower
generalized cost (price plus `t` times distance; ties to it) and that cost is at most the gross
surplus `s`; they form the interval from its end to `min(x̂, (s − p)/t)`,
`x̂ = (q − p + t)/(2t)`, clamped to `[0, 1]`. -/
noncomputable def rxHotD (t s p q : ℝ) : ℝ :=
  max 0 (min 1 (min ((q - p + t) / (2 * t)) ((s - p) / t)))

/-- The clamped linear bound: `m · max(0, min(1, X)) ≤ K²/(4Δ)` whenever `XΔ = K − m`. -/
theorem rx_clamp_le {K Δ m X : ℝ} (hΔ : 0 < Δ) (hX : X * Δ = K - m) :
    m * max 0 (min 1 X) ≤ K ^ 2 / (4 * Δ) := by
  rw [le_div_iff₀ (by positivity)]
  have hM : 0 ≤ max 0 (min 1 X) := le_max_left _ _
  rcases le_total m 0 with hm | hm
  · nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.2 hm) hM) hΔ.le, sq_nonneg K]
  · rcases le_total X 0 with hX0 | hX0
    · rw [max_eq_left (le_trans (min_le_right _ _) hX0)]; nlinarith [sq_nonneg K]
    · have hMX : max 0 (min 1 X) ≤ X := max_le hX0 (min_le_right _ _)
      have e : m * X * (4 * Δ) = 4 * m * (K - m) := by rw [← hX]; ring
      have h1 : m * max 0 (min 1 X) * (4 * Δ) ≤ m * X * (4 * Δ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMX hm) (by positivity)
      nlinarith [sq_nonneg (K - 2 * m)]

/-- **Review Exercise 17 (i)** (Tirole, p. 465). Under uniform pricing, with gross surplus
`s ≥ c + 3t/2`, both firms charging `c + t` is a Bertrand(-Nash) equilibrium: each serves half
the market, and no price earns a firm more than `t/2` against `c + t` (the game is symmetric,
so this inequality is also firm 2's). Consumers' generalized cost
`min(c + t + ty, c + t + t(1 − y))` then lies between `c + t` (at the ends) and `c + 3t/2` (in
the middle), and every consumer buys. -/
theorem review_exercise_17_i {c t s : ℝ} (ht : 0 < t) (hs : c + 3 * t / 2 ≤ s) :
    rxHotD t s (c + t) (c + t) = 1 / 2 ∧
      (∀ p, (p - c) * rxHotD t s p (c + t) ≤ (c + t - c) * rxHotD t s (c + t) (c + t)) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1, c + t ≤ min (c + t + t * y) (c + t + t * (1 - y)) ∧
        min (c + t + t * y) (c + t + t * (1 - y)) ≤ c + 3 * t / 2) ∧
      min (c + t + t * 0) (c + t + t * (1 - 0)) = c + t ∧
      min (c + t + t * (1 / 2)) (c + t + t * (1 - 1 / 2)) = c + 3 * t / 2 := by
  have hD : rxHotD t s (c + t) (c + t) = 1 / 2 := by
    unfold rxHotD
    have h1 : (c + t - (c + t) + t) / (2 * t) = 1 / 2 := by field_simp; ring
    have h2 : 1 / 2 ≤ (s - (c + t)) / t := by rw [le_div_iff₀ ht]; linarith
    rw [h1, min_eq_left h2, min_eq_right (by norm_num), max_eq_right (by norm_num)]
  refine ⟨hD, fun p => ?_, fun y hy => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hD]
    have hle : max 0 (min 1 (min ((c + t - p + t) / (2 * t)) ((s - p) / t))) ≤
        max 0 (min 1 ((c + t - p + t) / (2 * t))) :=
      max_le_max le_rfl (min_le_min le_rfl (min_le_left _ _))
    have hb := rx_clamp_le (K := 2 * t) (Δ := 2 * t) (m := p - c)
      (X := (c + t - p + t) / (2 * t)) (by positivity) (by field_simp; ring)
    have e : (2 * t) ^ 2 / (4 * (2 * t)) = t / 2 := by field_simp; ring
    rw [e] at hb
    unfold rxHotD
    rcases le_total p c with hpc | hpc
    · nlinarith [mul_nonneg (neg_nonneg.2 (sub_nonpos.2 hpc))
        (le_max_left 0 (min 1 (min ((c + t - p + t) / (2 * t)) ((s - p) / t))))]
    · nlinarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.2 hpc)]
  · obtain ⟨h0, h1⟩ := hy
    exact le_min (by nlinarith [mul_nonneg ht.le h0])
      (by nlinarith [mul_nonneg ht.le (sub_nonneg.2 h1)])
  · obtain ⟨h0, h1⟩ := hy
    rcases le_total y (1 / 2) with h | h
    · exact (min_le_left _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left h ht.le])
    · exact (min_le_right _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left h ht.le])
  · rw [min_eq_left (by linarith)]; ring
  · rw [min_eq_left (by linarith)]; ring

/-- Firm 1's payoff in the delivered-price game at one location (Review Exercise 17 (ii)):
the consumer buys from the cheaper firm if its price is at most `s`, ties going to the firm with
the lower delivery cost (to firm 1 if equal); `c₁`, `c₂` are the firms' costs of serving her. -/
noncomputable def rxLocU₁ (s c₁ c₂ P₁ P₂ : ℝ) : ℝ :=
  if (P₁ < P₂ ∨ (P₁ = P₂ ∧ c₁ ≤ c₂)) ∧ P₁ ≤ s then P₁ - c₁ else 0

/-- Firm 2's payoff in the delivered-price game at one location. -/
noncomputable def rxLocU₂ (s c₁ c₂ P₁ P₂ : ℝ) : ℝ :=
  if (P₂ < P₁ ∨ (P₂ = P₁ ∧ c₂ < c₁)) ∧ P₂ ≤ s then P₂ - c₂ else 0

/-- `(P₁, P₂)` is a Nash equilibrium of the delivered-price game at one location. -/
def RxLocNE (s c₁ c₂ P₁ P₂ : ℝ) : Prop :=
  (∀ P, rxLocU₁ s c₁ c₂ P P₂ ≤ rxLocU₁ s c₁ c₂ P₁ P₂) ∧
    ∀ P, rxLocU₂ s c₁ c₂ P₁ P ≤ rxLocU₂ s c₁ c₂ P₁ P₂

/-- Asymmetric Bertrand at one location: both firms quoting the higher delivery cost is an
equilibrium (the lower-cost firm serves the consumer). -/
theorem rx_loc_ne {s c₁ c₂ : ℝ} (hs : max c₁ c₂ ≤ s) :
    RxLocNE s c₁ c₂ (max c₁ c₂) (max c₁ c₂) := by
  have h1s : c₁ ≤ s := (le_max_left _ _).trans hs
  have h2s : c₂ ≤ s := (le_max_right _ _).trans hs
  rcases le_total c₁ c₂ with h | h
  · rw [max_eq_right h]
    have hR1 : rxLocU₁ s c₁ c₂ c₂ c₂ = c₂ - c₁ := by
      unfold rxLocU₁
      split_ifs with hc
      · rfl
      · exact absurd ⟨Or.inr ⟨rfl, h⟩, h2s⟩ hc
    have hR2 : rxLocU₂ s c₁ c₂ c₂ c₂ = 0 := by
      unfold rxLocU₂; split_ifs <;> ring
    refine ⟨fun P => ?_, fun P => ?_⟩
    · rw [hR1]; unfold rxLocU₁
      split_ifs with hc
      · rcases hc.1 with h' | ⟨h', -⟩ <;> linarith
      · linarith
    · rw [hR2]; unfold rxLocU₂
      split_ifs with hc
      · rcases hc.1 with h' | ⟨h', -⟩ <;> linarith
      · exact le_rfl
  · rw [max_eq_left h]
    have hR1 : rxLocU₁ s c₁ c₂ c₁ c₁ = 0 := by
      unfold rxLocU₁; split_ifs <;> ring
    have hR2 : rxLocU₂ s c₁ c₂ c₁ c₁ = c₁ - c₂ := by
      unfold rxLocU₂
      split_ifs with hc
      · rfl
      · have : ¬ c₂ < c₁ := fun h' => hc ⟨Or.inr ⟨rfl, h'⟩, h1s⟩
        linarith [not_lt.1 this]
    refine ⟨fun P => ?_, fun P => ?_⟩
    · rw [hR1]; unfold rxLocU₁
      split_ifs with hc
      · rcases hc.1 with h' | ⟨h', -⟩ <;> linarith
      · exact le_rfl
    · rw [hR2]; unfold rxLocU₂
      split_ifs with hc
      · rcases hc.1 with h' | ⟨h', -⟩ <;> linarith
      · linarith

/-- **Review Exercise 17 (ii)** (Tirole, p. 465). With delivered prices chosen location by
location (each location a separate market: third-degree discrimination, which with unit demands
would be perfect discrimination for a monopolist), at the consumer at `y ∈ [0, 1]` (costs
`c + ty` and `c + t(1 − y)`) both firms quoting the higher cost is a Bertrand equilibrium, and
the generalized cost it implies lies between `c + t/2` (attained at `y = 1/2`) and `c + t`
(attained at the ends); it never exceeds the uniform-pricing generalized cost of (i). -/
theorem review_exercise_17_ii {c t s : ℝ} (ht : 0 < t) (hs : c + t ≤ s) (y : ℝ)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    RxLocNE s (c + t * y) (c + t * (1 - y)) (max (c + t * y) (c + t * (1 - y)))
        (max (c + t * y) (c + t * (1 - y))) ∧
      c + t / 2 ≤ max (c + t * y) (c + t * (1 - y)) ∧
      max (c + t * y) (c + t * (1 - y)) ≤ c + t ∧
      max (c + t * y) (c + t * (1 - y)) ≤ min (c + t + t * y) (c + t + t * (1 - y)) := by
  obtain ⟨h0, h1⟩ := hy
  have a1 : t * y ≤ t := by nlinarith [mul_le_mul_of_nonneg_left h1 ht.le]
  have a2 : t * (1 - y) ≤ t := by nlinarith [mul_nonneg ht.le h0]
  have a3 : 0 ≤ t * y := mul_nonneg ht.le h0
  have a4 : 0 ≤ t * (1 - y) := mul_nonneg ht.le (sub_nonneg.2 h1)
  refine ⟨rx_loc_ne (max_le (by linarith) (by linarith)), ?_, max_le (by linarith) (by linarith),
    le_min (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))⟩
  rcases le_total y (1 / 2) with h | h
  · exact le_max_of_le_right (by nlinarith [mul_le_mul_of_nonneg_left h ht.le])
  · exact le_max_of_le_left (by nlinarith [mul_le_mul_of_nonneg_left h ht.le])

/-- **Review Exercise 17 (ii)**, the bounds are attained (Tirole, p. 465): the generalized cost
is `c + t/2` in the middle and `c + t` at the ends. -/
theorem review_exercise_17_ii_bounds {c t : ℝ} (ht : 0 ≤ t) :
    max (c + t * (1 / 2)) (c + t * (1 - 1 / 2)) = c + t / 2 ∧
      max (c + t * 0) (c + t * (1 - 0)) = c + t := by
  refine ⟨?_, ?_⟩
  · rw [show c + t * (1 - 1 / 2) = c + t * (1 / 2) by ring, max_self]; ring
  · rw [max_eq_right (by linarith)]; ring

/-- **Review Exercise 17 (ii)**, comparison with monopoly (Tirole, p. 465; §3.2.3). A
monopolist at one end who can discriminate by location faces unit demand up to `s` at every
location `y`; its optimal delivered price there (`IsSpatialPrice` of §3.2.3) is `s`,
extracting all the surplus, whereas duopoly competition caps the delivered price at
`c + t ≤ s`. -/
theorem review_exercise_17_ii_monopoly {c t s y : ℝ} (hs : 0 < s) (hy : c + t * y ≤ s) :
    IsSpatialPrice (fun p => if p ≤ s then 1 else 0) c t y s := by
  refine ⟨hs, fun q _ => ?_⟩
  unfold spatialProfit
  simp only [le_refl, ↓reduceIte, mul_one]
  split_ifs <;> linarith

/-! ### Review Exercise 18 (vertical differentiation, Ch. 7 material) -/

/-- Demand for the low-quality good in the vertical-differentiation duopoly (Tirole, §7.5.1,
built here for Review Exercise 18): tastes `θ` uniform on `[L, L + 1]`, utility `θsᵢ − pᵢ`,
quality gap `Δ = s₂ − s₁ > 0`, covered market; consumers with `θ ≤ (p₂ − p₁)/Δ` buy good 1. -/
noncomputable def rxVD₁ (L Δ p₁ p₂ : ℝ) : ℝ := max 0 (min 1 ((p₂ - p₁) / Δ - L))

/-- Demand for the high-quality good: consumers with `θ ≥ (p₂ − p₁)/Δ`. -/
noncomputable def rxVD₂ (L Δ p₁ p₂ : ℝ) : ℝ := max 0 (min 1 (L + 1 - (p₂ - p₁) / Δ))

/-- **Review Exercise 18** (Tirole, p. 465), a model for Bresnahan's first finding. In the
vertical-differentiation duopoly with unit cost `c` and `0 ≤ L < 1` (that is, `θ̄ > 2θ̲`), the
prices `p₁ = c + (1 − L)Δ/3` and `p₂ = c + (2 + L)Δ/3` form a Bertrand-Nash equilibrium (each
is a best response against every price), with demands `(1 − L)/3`, `(2 + L)/3` and profits
`(1 − L)²Δ/9`, `(2 + L)²Δ/9`: the higher-quality firm has the strictly larger price-cost
margin, and both profits rise with the quality gap `Δ`. -/
theorem review_exercise_18 {L Δ c : ℝ} (hΔ : 0 < Δ) (hL0 : 0 ≤ L) (hL1 : L < 1) :
    rxVD₁ L Δ (c + (1 - L) * Δ / 3) (c + (2 + L) * Δ / 3) = (1 - L) / 3 ∧
      rxVD₂ L Δ (c + (1 - L) * Δ / 3) (c + (2 + L) * Δ / 3) = (2 + L) / 3 ∧
      (∀ p, (p - c) * rxVD₁ L Δ p (c + (2 + L) * Δ / 3) ≤ (1 - L) ^ 2 * Δ / 9) ∧
      (∀ p, (p - c) * rxVD₂ L Δ (c + (1 - L) * Δ / 3) p ≤ (2 + L) ^ 2 * Δ / 9) ∧
      (c + (1 - L) * Δ / 3 - c) * ((1 - L) / 3) = (1 - L) ^ 2 * Δ / 9 ∧
      (c + (2 + L) * Δ / 3 - c) * ((2 + L) / 3) = (2 + L) ^ 2 * Δ / 9 ∧
      c + (1 - L) * Δ / 3 - c < c + (2 + L) * Δ / 3 - c := by
  have e1 : (c + (2 + L) * Δ / 3 - (c + (1 - L) * Δ / 3)) / Δ - L = (1 - L) / 3 := by
    field_simp; ring
  have e2 : L + 1 - (c + (2 + L) * Δ / 3 - (c + (1 - L) * Δ / 3)) / Δ = (2 + L) / 3 := by
    field_simp; ring
  refine ⟨?_, ?_, fun p => ?_, fun p => ?_, by ring, by ring, by nlinarith⟩
  · unfold rxVD₁; rw [e1, min_eq_right (by linarith), max_eq_right (by linarith)]
  · unfold rxVD₂; rw [e2, min_eq_right (by linarith), max_eq_right (by linarith)]
  · have hb := rx_clamp_le (K := (2 - 2 * L) * Δ / 3) (Δ := Δ) (m := p - c)
      (X := (c + (2 + L) * Δ / 3 - p) / Δ - L) hΔ (by field_simp; ring)
    have e : ((2 - 2 * L) * Δ / 3) ^ 2 / (4 * Δ) = (1 - L) ^ 2 * Δ / 9 := by field_simp; ring
    rw [e] at hb; exact hb
  · have hb := rx_clamp_le (K := (4 + 2 * L) * Δ / 3) (Δ := Δ) (m := p - c)
      (X := L + 1 - (p - (c + (1 - L) * Δ / 3)) / Δ) hΔ (by field_simp; ring)
    have e : ((4 + 2 * L) * Δ / 3) ^ 2 / (4 * Δ) = (2 + L) ^ 2 * Δ / 9 := by field_simp; ring
    rw [e] at hb; exact hb

end TIO.PriceDiscrimination
