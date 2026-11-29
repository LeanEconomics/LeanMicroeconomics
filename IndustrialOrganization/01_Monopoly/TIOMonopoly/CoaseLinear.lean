/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Infinite-horizon durable-good monopoly: Exercises 1.8 and 1.9

Tirole, §1.5.2.2-§1.5.2.3, pp. 83-85, with the Answers, pp. 89-90.

Consumers and monopolist are infinitely lived, the good is infinitely durable and costless,
valuations (present values) are uniform; we measure the mass of consumers by the length of the
valuation interval (density 1; Tirole's `V(v)` divides by `v`, a normalisation).

Exercise 1.8 (no commitment, Sobel-Takahashi): buyers with valuation above `w(p) = λp` buy at
price `p`; facing the cutoff `v`, the monopolist charges `μv`.
* `exercise_1_8_i`: the payoff from cutoff `v` is `κv²`, `κ = μ(1 − λμ)/(1 − δλ²μ²)`.
* `exercise_1_8_ii`: given `κ`, `μv` solves the monopolist's problem `max_p (v − λp)p + δκ(λp)²`
  iff `1 − 2λμ + δλ²μ² = 0` (`exercise_1_8_ii_nec`, `exercise_1_8_ii_suff`).
* `exercise_1_8_iii`: the indifference of `w(p)` is `λ − 1 = δλ(1 − μ)`, and then a buyer
  prefers buying now to waiting one period iff `v ≥ λp`.
* `exercise_1_8_iv`: the unique solution with `λ > 1`, `λμ < 1` is `λ = 1/√(1 − δ)`,
  `μ = (√(1 − δ) − (1 − δ))/δ`; `exercise_1_8_iv_limit`: `μ → 0` as `δ → 1`, and the profit as a
  fraction of the commitment profit, `2μ`, tends to 0 (correction 4).

Exercise 1.9 (commitment to `p₀, p₁, …`):
* `exercise_1_9_i`: a price at least as high as an earlier one is accepted by nobody.
* `exercise_1_9_ii`: the first-order conditions (partial derivatives of the objective) and
  `exercise_1_9_ii_unique` (the book's uniqueness argument: a nonconstant solution of the
  recursion eventually has negative prices).
* `exercise_1_9_iii`: the constant price `pᵐ = V/2` (`= 1/(2(1 − δ))` for `V = 1/(1 − δ)`) is
  optimal among all bounded price paths: every path earns at most `V²/4`.
-/

namespace TIO.Monopoly

open Filter Topology

/-! ### Exercise 1.8 -/

/-- **Exercise 1.8 (i)** (Tirole, p. 83; Answers, p. 90). With cutoff `v`, linear rules give
cutoffs `bₖ = (λμ)ᵏv` and prices `pₖ = μbₖ`; the monopolist's payoff
`∑ₖ δᵏ pₖ(bₖ − bₖ₊₁)` equals `κv²` with `κ = μ(1 − λμ)/(1 − δ(λμ)²)`. -/
theorem exercise_1_8_i {lam μ δ v : ℝ} (h0 : 0 ≤ δ * (lam * μ) ^ 2)
    (h1 : δ * (lam * μ) ^ 2 < 1) :
    HasSum (fun k : ℕ => δ ^ k * (μ * ((lam * μ) ^ k * v)) *
        ((lam * μ) ^ k * v - (lam * μ) ^ (k + 1) * v))
      (μ * (1 - lam * μ) / (1 - δ * (lam * μ) ^ 2) * v ^ 2) := by
  have hg := (hasSum_geometric_of_lt_one h0 h1).mul_left (μ * (1 - lam * μ) * v ^ 2)
  have e : μ * (1 - lam * μ) / (1 - δ * (lam * μ) ^ 2) * v ^ 2 =
      μ * (1 - lam * μ) * v ^ 2 * (1 - δ * (lam * μ) ^ 2)⁻¹ := by
    field_simp
  rw [e]
  refine hg.congr_fun (fun k => ?_)
  rw [mul_pow δ, ← pow_mul, pow_succ, mul_pow lam μ]
  ring

/-- The monopolist's one-period problem facing cutoff `v`, with continuation `κb²` from the
next cutoff `b = λp`: `(v − λp)p + δκ(λp)²` (Tirole, Answers, p. 90). -/
def coaseStep (lam δ κ v p : ℝ) : ℝ := (v - lam * p) * p + δ * κ * (lam * p) ^ 2

/-- **Exercise 1.8 (ii)**, sufficiency (Tirole, p. 83). If `1 − 2λμ + δλ²μ² = 0`, `μ > 0`, and
`κ = μ/2`, then `μv` maximises `(v − λp)p + δκ(λp)²` and the value is `κv²` (so `κ` is
self-consistent: it equals the payoff formula of (i)). -/
theorem exercise_1_8_ii_suff {lam μ δ v : ℝ} (hμ : 0 < μ) (hδ : δ < 1)
    (heq : 1 - 2 * lam * μ + δ * lam ^ 2 * μ ^ 2 = 0) :
    (∀ p, coaseStep lam δ (μ / 2) v p ≤ coaseStep lam δ (μ / 2) v (μ * v)) ∧
      coaseStep lam δ (μ / 2) v (μ * v) = μ / 2 * v ^ 2 ∧
      μ / 2 = μ * (1 - lam * μ) / (1 - δ * (lam * μ) ^ 2) := by
  have hval : coaseStep lam δ (μ / 2) v (μ * v) = μ / 2 * v ^ 2 := by
    unfold coaseStep
    linear_combination (μ * v ^ 2 / 2) * heq
  refine ⟨fun p => ?_, hval, ?_⟩
  · rw [hval]
    unfold coaseStep
    have hid : μ / 2 * v ^ 2 - ((v - lam * p) * p + δ * (μ / 2) * (lam * p) ^ 2) =
        (p - μ * v) ^ 2 / (2 * μ) := by
      rw [eq_div_iff (by positivity)]
      linear_combination (-(p ^ 2)) * heq
    have : 0 ≤ (p - μ * v) ^ 2 / (2 * μ) := by positivity
    linarith
  · have hd : 1 - δ * (lam * μ) ^ 2 = 2 * (1 - lam * μ) := by linear_combination -heq
    rcases eq_or_ne (1 - lam * μ) 0 with h | h
    · exfalso
      have : lam * μ = 1 := by linarith
      have : δ = 1 := by
        have := heq
        rw [show δ * lam ^ 2 * μ ^ 2 = δ * (lam * μ) ^ 2 by ring, show 2 * lam * μ = 2 * (lam * μ)
          by ring, ‹lam * μ = 1›] at this
        linarith
      linarith
    · rw [hd, eq_div_iff (mul_ne_zero two_ne_zero h)]
      ring

/-- **Exercise 1.8 (ii)**, necessity (Tirole, p. 83; Answers, p. 90: "differentiating with
respect to `p₁` gives `v − 2λp₁ + δλp₂ = 0`"). If `μv` (`v ≠ 0`) maximises the monopolist's
problem with the payoff coefficient `κ` of (i), `κ(1 − δλ²μ²) = μ(1 − λμ)`, then
`1 − 2λμ + δλ²μ² = 0`. -/
theorem exercise_1_8_ii_nec {lam μ δ κ v : ℝ} (hv : v ≠ 0)
    (hmax : ∀ p, coaseStep lam δ κ v p ≤ coaseStep lam δ κ v (μ * v))
    (hκ : κ * (1 - δ * lam ^ 2 * μ ^ 2) = μ * (1 - lam * μ)) :
    1 - 2 * lam * μ + δ * lam ^ 2 * μ ^ 2 = 0 := by
  have hd : HasDerivAt (coaseStep lam δ κ v) (v - 2 * lam * (μ * v) + 2 * δ * κ * lam ^ 2 *
      (μ * v)) (μ * v) := by
    have hl : HasDerivAt (fun p => lam * p) lam (μ * v) := by
      simpa using (hasDerivAt_id (μ * v)).const_mul lam
    have h := ((hl.const_sub v).mul (hasDerivAt_id (μ * v))).add ((hl.pow 2).const_mul (δ * κ))
    unfold coaseStep
    refine h.congr_deriv ?_
    simp only [id]
    ring
  have h0 := IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall hmax) hd
  have hfoc : 1 - 2 * lam * μ + 2 * δ * κ * lam ^ 2 * μ = 0 := by
    have : v * (1 - 2 * lam * μ + 2 * δ * κ * lam ^ 2 * μ) = 0 := by linear_combination h0
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hv
    · exact h
  linear_combination (1 - δ * lam ^ 2 * μ ^ 2) * hfoc - 2 * δ * lam ^ 2 * μ * hκ

/-- **Exercise 1.8 (iii)** (Tirole, p. 83; Answers, p. 90). The buyer with valuation `λp` is
indifferent between buying at `p` and buying next period at `μ(λp)` iff
`λ − 1 = δλ(1 − μ)` (for `p ≠ 0`); and then (with `δ < 1`, `p > 0`) a buyer prefers buying now
to waiting one period iff his valuation is at least `λp`. -/
theorem exercise_1_8_iii {lam μ δ p : ℝ} (hp : 0 < p) (hδ : δ < 1) :
    (lam * p - p = δ * (lam * p - μ * (lam * p)) ↔ lam - 1 = δ * lam * (1 - μ)) ∧
      (lam - 1 = δ * lam * (1 - μ) →
        ∀ v, (δ * (v - μ * (lam * p)) ≤ v - p ↔ lam * p ≤ v)) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h v => ?_⟩
  · have : p * (lam - 1 - δ * lam * (1 - μ)) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith
  · linear_combination p * h
  · have key : v - p - δ * (v - μ * (lam * p)) = (1 - δ) * (v - lam * p) := by
      linear_combination p * h
    constructor
    · intro hle
      by_contra hlt
      push Not at hlt
      have : (1 - δ) * (v - lam * p) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith
    · intro hle
      have : 0 ≤ (1 - δ) * (v - lam * p) := mul_nonneg (by linarith) (by linarith)
      linarith

/-- **Exercise 1.8 (iv)** (Tirole, p. 83; Answers, p. 90). For `0 < δ < 1`, with
`s = √(1 − δ)`: `λ = 1/s`, `μ = (s − (1 − δ))/δ` solve (ii) and (iii), with `λ > 1`, `0 < μ < 1`,
`λμ = (1 − s)/δ < 1`; and this is the only solution with `λμ < 1`. -/
theorem exercise_1_8_iv {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    let s := Real.sqrt (1 - δ)
    (1 - 2 * (1 / s) * ((s - (1 - δ)) / δ) + δ * (1 / s) ^ 2 * ((s - (1 - δ)) / δ) ^ 2 = 0 ∧
      1 / s - 1 = δ * (1 / s) * (1 - (s - (1 - δ)) / δ) ∧ 1 < 1 / s ∧
      0 < (s - (1 - δ)) / δ ∧ (s - (1 - δ)) / δ < 1 ∧
      1 / s * ((s - (1 - δ)) / δ) = (1 - s) / δ ∧ (1 - s) / δ < 1) ∧
    ∀ lam μ : ℝ, lam * μ < 1 → 1 - 2 * lam * μ + δ * lam ^ 2 * μ ^ 2 = 0 →
      lam - 1 = δ * lam * (1 - μ) → lam = 1 / s ∧ μ = (s - (1 - δ)) / δ := by
  intro s
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hss : s ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  clear_value s
  have hδ' : δ = 1 - s ^ 2 := by linarith
  subst hδ'
  have hs1 : s < 1 := by nlinarith
  have hsδ : s ^ 2 < s := by nlinarith
  have hn : (1 - s ^ 2) ≠ 0 := by linarith
  have hn1 : (1 - s) ≠ 0 := by linarith
  have hsn : s ≠ 0 := hs0.ne'
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun lam μ ha heq hind => ?_⟩
  · field_simp; ring
  · field_simp; ring
  · rw [lt_div_iff₀ hs0]; linarith
  · apply div_pos _ h0; nlinarith
  · rw [div_lt_one h0]; nlinarith
  · field_simp; ring
  · rw [div_lt_one h0]; nlinarith
  · set a := lam * μ with ha'
    have hq : (1 - s ^ 2) * a ^ 2 - 2 * a + 1 = 0 := by rw [ha']; linear_combination heq
    have hroot : a = (1 - s) / (1 - s ^ 2) := by
      have hfac : ((1 - s ^ 2) * a - (1 - s)) * ((1 - s ^ 2) * a - (1 + s)) = 0 := by
        linear_combination (1 - s ^ 2) * hq
      rcases mul_eq_zero.1 hfac with h | h
      · field_simp; linarith
      · exfalso
        have : (1 - s ^ 2) * a = 1 + s := by linarith
        have : (1 - s ^ 2) * a < 1 - s ^ 2 := by nlinarith
        nlinarith
    have hlam : lam * s ^ 2 = s := by
      have : lam - 1 = (1 - s ^ 2) * lam - (1 - s ^ 2) * a := by
        rw [ha']; linear_combination hind
      have : lam * s ^ 2 = 1 - (1 - s ^ 2) * a := by linarith
      rw [this, hroot]
      field_simp
      ring
    have hlam' : lam = 1 / s := by
      field_simp
      nlinarith
    refine ⟨hlam', ?_⟩
    have hlam0 : lam ≠ 0 := by rw [hlam']; positivity
    have hμ : μ = a / lam := by rw [ha']; field_simp
    rw [hμ, hroot, hlam']
    field_simp
    ring

/-- **Exercise 1.8 (iv)**, the limit (Tirole, p. 83: "the monopolist's profit tends to zero";
Answers, p. 90: `lim_{δ→1} μ = 0`). As `δ → 1⁻`, `μ(δ) = (√(1 − δ) − (1 − δ))/δ → 0`. With
valuations `v` uniform on `[0, 1/(1 − δ)]` (unit mass, density `1 − δ`) the profit is
`(1 − δ)κ/(1 − δ)² = μ/(2(1 − δ))`, and the commitment (static monopoly) profit is
`1/(4(1 − δ))`: their ratio is `2μ → 0` (correction 4: in absolute terms the profit is
`(1 − s)/(2δs)`, which diverges, because the valuations scale with `1/(1 − δ)`). -/
theorem exercise_1_8_iv_limit :
    Tendsto (fun δ : ℝ => (Real.sqrt (1 - δ) - (1 - δ)) / δ) (𝓝[<] 1) (𝓝 0) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        (Real.sqrt (1 - δ) - (1 - δ)) / δ / (2 * (1 - δ)) / (1 / (4 * (1 - δ))) =
          2 * ((Real.sqrt (1 - δ) - (1 - δ)) / δ) := by
  refine ⟨?_, fun δ h0 h1 => ?_⟩
  · have hc : ContinuousAt (fun δ : ℝ => (Real.sqrt (1 - δ) - (1 - δ)) / δ) 1 := by
      apply ContinuousAt.div _ continuousAt_id one_ne_zero
      fun_prop
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using this
  · have : 1 - δ ≠ 0 := by linarith
    field_simp
    ring

/-! ### Exercise 1.9 -/

/-- **Exercise 1.9 (i)** (Tirole, p. 85; Answers, p. 90). Under any committed price sequence, a
consumer who buys at date `t` with positive surplus, choosing `t` to maximise `δᵗ(v − pₜ)`,
pays a price strictly below every earlier price; so a price `pₜ ≥ pₜ₋ₖ` is accepted by no
consumer, and replacing `pₜ` by `min_{k ≥ 0} pₜ₋ₖ` changes nothing. -/
theorem exercise_1_9_i {δ v : ℝ} {p : ℕ → ℝ} {t : ℕ} (h0 : 0 < δ) (h1 : δ < 1)
    (hopt : ∀ s, δ ^ s * (v - p s) ≤ δ ^ t * (v - p t)) (hpos : 0 < δ ^ t * (v - p t)) :
    ∀ s < t, p t < p s := by
  intro s hs
  by_contra hle
  push Not at hle
  have hvt : 0 < v - p t := by
    have := pow_pos h0 t
    exact pos_of_mul_pos_right hpos this.le
  have hlt : δ ^ t < δ ^ s := pow_lt_pow_right_of_lt_one₀ h0 h1 hs
  have := hopt s
  have : δ ^ t * (v - p t) < δ ^ s * (v - p s) := by
    calc δ ^ t * (v - p t) < δ ^ s * (v - p t) := mul_lt_mul_of_pos_right hlt hvt
      _ ≤ δ ^ s * (v - p s) := mul_le_mul_of_nonneg_left (by linarith) (pow_pos h0 s).le
  linarith

/-- The cutoff valuation at date `t + 1` under a committed path: the buyer indifferent between
`pₜ` and `pₜ₊₁`, `(v − pₜ) = δ(v − pₜ₊₁)` (Tirole, Answers to Exercise 1.9 (ii), p. 90). -/
noncomputable def commitCutoff (δ V : ℝ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => V
  | t + 1 => (p t - δ * p (t + 1)) / (1 - δ)

/-- The revenue up to date `N`: `∑_{t < N} δᵗ pₜ (bₜ − bₜ₊₁)`. -/
noncomputable def commitPartial (δ V : ℝ) (p : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ t ∈ Finset.range N, δ ^ t * p t * (commitCutoff δ V p t - commitCutoff δ V p (t + 1))

/-- Summation by parts: `∑_{t<N} δᵗpₜ(bₜ − bₜ₊₁) = (1 − δ)∑_{s=1}^{N} δ^{s−1} bₛ(b₀ − bₛ) +
δᴺ pₙ(b₀ − bₙ)`. -/
theorem commitPartial_eq {δ V : ℝ} (hδ : δ < 1) (p : ℕ → ℝ) (N : ℕ) :
    commitPartial δ V p N =
      (1 - δ) * ∑ s ∈ Finset.range N, δ ^ s * commitCutoff δ V p (s + 1) *
        (V - commitCutoff δ V p (s + 1)) + δ ^ N * p N * (V - commitCutoff δ V p N) := by
  have h1 : (1 - δ) ≠ 0 := by linarith
  induction N with
  | zero => simp [commitPartial, commitCutoff]
  | succ n ih =>
    unfold commitPartial at ih ⊢
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [commitCutoff]
    cases n with
    | zero =>
      simp only [pow_zero, Finset.range_zero, Finset.sum_empty]
      field_simp
      ring
    | succ m =>
      field_simp
      ring

/-- **Exercise 1.9 (iii)** (Tirole, p. 85; Answers, p. 90). Under commitment, with valuations
uniform on `[0, V]`, every bounded price path (`|pₜ| ≤ M`) whose revenue series
`∑ δᵗpₜ(bₜ − bₜ₊₁)` converges earns at most `V²/4`, and the constant path `pₜ = V/2` earns
exactly `V²/4`: "no haggling" is optimal and the optimal price is the static monopoly price
(`1/(2(1 − δ))` for `V = 1/(1 − δ)`). -/
theorem exercise_1_9_iii {δ V M R : ℝ} {p : ℕ → ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hM : ∀ t, |p t| ≤ M)
    (hR : HasSum (fun t => δ ^ t * p t * (commitCutoff δ V p t - commitCutoff δ V p (t + 1)))
      R) :
    R ≤ V ^ 2 / 4 ∧
      HasSum (fun t => δ ^ t * (fun _ => V / 2) t *
        (commitCutoff δ V (fun _ => V / 2) t - commitCutoff δ V (fun _ => V / 2) (t + 1)))
        (V ^ 2 / 4) := by
  have hne : (1 - δ) ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · have hlim : Tendsto (commitPartial δ V p) atTop (𝓝 R) := hR.tendsto_sum_nat
    -- upper bound for the partial sums
    have hbound : ∀ N, commitPartial δ V p N ≤
        V ^ 2 / 4 * (1 - δ ^ N) + δ ^ N * (p N * (V - commitCutoff δ V p N)) := by
      intro N
      rw [commitPartial_eq h1]
      have hs : ∑ s ∈ Finset.range N, δ ^ s * commitCutoff δ V p (s + 1) *
          (V - commitCutoff δ V p (s + 1)) ≤ ∑ s ∈ Finset.range N, δ ^ s * (V ^ 2 / 4) := by
        apply Finset.sum_le_sum
        intro s _
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg h0 s)
        nlinarith [sq_nonneg (commitCutoff δ V p (s + 1) - V / 2)]
      have hgeo : (1 - δ) * ∑ s ∈ Finset.range N, δ ^ s * (V ^ 2 / 4) =
          V ^ 2 / 4 * (1 - δ ^ N) := by
        rw [← Finset.sum_mul, geom_sum_eq (by linarith : δ ≠ 1)]
        have hne2 : δ - 1 ≠ 0 := by linarith
        field_simp
        ring
      have := mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ 1 - δ)
      rw [hgeo] at this
      linarith
    -- the remainder term tends to 0
    have hcut : ∀ N, |commitCutoff δ V p N| ≤ |V| + 2 * M / (1 - δ) := by
      intro N
      cases N with
      | zero =>
        simp only [commitCutoff]
        have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
        have : 0 ≤ 2 * M / (1 - δ) := div_nonneg (by linarith) (by linarith)
        linarith
      | succ n =>
        simp only [commitCutoff]
        rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 - δ)]
        have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
        have : |p n - δ * p (n + 1)| ≤ 2 * M := by
          calc |p n - δ * p (n + 1)| ≤ |p n| + |δ * p (n + 1)| := abs_sub _ _
            _ ≤ M + M := by
              apply add_le_add (hM n)
              rw [abs_mul, abs_of_nonneg h0]
              have := hM (n + 1)
              nlinarith [abs_nonneg (p (n + 1))]
            _ = 2 * M := by ring
        have : |p n - δ * p (n + 1)| / (1 - δ) ≤ 2 * M / (1 - δ) :=
          div_le_div_of_nonneg_right this (by linarith)
        have : 0 ≤ |V| := abs_nonneg V
        linarith
    set K := M * (|V| + (|V| + 2 * M / (1 - δ))) with hK
    have hrem : Tendsto (fun N => δ ^ N * (p N * (V - commitCutoff δ V p N))) atTop (𝓝 0) := by
      have hgeo := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const K
      rw [zero_mul] at hgeo
      apply squeeze_zero_norm _ hgeo
      intro N
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 N), abs_mul]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg h0 N)
      apply mul_le_mul (hM N) _ (abs_nonneg _) (le_trans (abs_nonneg _) (hM 0))
      calc |V - commitCutoff δ V p N| ≤ |V| + |commitCutoff δ V p N| := abs_sub _ _
        _ ≤ |V| + (|V| + 2 * M / (1 - δ)) := by linarith [hcut N]
    have hup : Tendsto (fun N => V ^ 2 / 4 * (1 - δ ^ N) +
        δ ^ N * (p N * (V - commitCutoff δ V p N))) atTop (𝓝 (V ^ 2 / 4)) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_sub 1).const_mul (V ^ 2 / 4)
      have := this.add hrem
      simpa using this
    exact le_of_tendsto_of_tendsto' hlim hup hbound
  · have hterm : ∀ t, δ ^ t * (fun _ => V / 2) t *
        (commitCutoff δ V (fun _ => V / 2) t - commitCutoff δ V (fun _ => V / 2) (t + 1)) =
        if t = 0 then V ^ 2 / 4 else 0 := by
      intro t
      cases t with
      | zero => simp only [commitCutoff, pow_zero, ↓reduceIte]; field_simp; ring
      | succ n =>
        simp only [commitCutoff, Nat.succ_ne_zero, ↓reduceIte]
        field_simp
        ring
    rw [show (fun t => δ ^ t * (fun _ => V / 2) t *
        (commitCutoff δ V (fun _ => V / 2) t - commitCutoff δ V (fun _ => V / 2) (t + 1))) =
        fun t => if t = 0 then V ^ 2 / 4 else 0 from funext hterm]
    exact hasSum_ite_eq 0 (V ^ 2 / 4)

/-- **Exercise 1.9 (ii)** (Tirole, p. 85; Answers, p. 90). The price `pₜ = x` enters only the
revenue terms of dates `t − 1`, `t`, `t + 1`, through the cutoffs `bₜ = (e − δx)/(1 − δ)` and
`bₜ₊₁ = (x − δf)/(1 − δ)` (`e = pₜ₋₁`, `f = pₜ₊₁`; `B = bₜ₋₁`, `C = bₜ₊₂` do not depend on `x`).
Divided by `δ^{t−1}`, their sum has derivative `2δ(e − (1 + δ)x + δf)/(1 − δ)`; so the
first-order condition for `t ≥ 1` is `pₜ = (pₜ₋₁ + δpₜ₊₁)/(1 + δ)`. -/
theorem exercise_1_9_ii {δ B C e f x : ℝ} (hδ : δ ≠ 1) :
    HasDerivAt (fun y => e * (B - (e - δ * y) / (1 - δ)) +
        δ * (y * ((e - δ * y) / (1 - δ) - (y - δ * f) / (1 - δ))) +
        δ ^ 2 * (f * ((y - δ * f) / (1 - δ) - C)))
      (2 * δ * (e - (1 + δ) * x + δ * f) / (1 - δ)) x := by
  have h1 : (1 - δ) ≠ 0 := sub_ne_zero.2 (Ne.symm hδ)
  have hlin : ∀ (u v : ℝ), HasDerivAt (fun y => (u - v * y) / (1 - δ)) (-v / (1 - δ)) x := by
    intro u v
    have := ((hasDerivAt_id x).const_mul v |>.const_sub u).div_const (1 - δ)
    simpa using this
  have hlin2 : HasDerivAt (fun y => (y - δ * f) / (1 - δ)) (1 / (1 - δ)) x := by
    have := ((hasDerivAt_id x).sub_const (δ * f)).div_const (1 - δ)
    simpa using this
  have h := (((hlin e δ).const_sub B).const_mul e).add
    ((((hasDerivAt_id x).mul ((hlin e δ).sub hlin2))).const_mul δ) |>.add
    (((hlin2.sub_const C).const_mul f).const_mul (δ ^ 2))
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply, id]
  field_simp
  ring

/-- **Exercise 1.9 (ii)**, the first-period condition (Tirole, Answers, p. 90). The terms of
dates 0 and 1 involving `p₀ = x` have derivative `V − 2(x − δf)/(1 − δ)` (`f = p₁`,
`C = b₂`), so the condition is `p₀ − δp₁ = (1 − δ)V/2` (`p₁ = 1/2 + δp₂` in Tirole's dating
with `V = 1/(1 − δ)`). -/
theorem exercise_1_9_ii_first {δ V C f x : ℝ} (hδ : δ ≠ 1) :
    HasDerivAt (fun y => y * (V - (y - δ * f) / (1 - δ)) +
        δ * (f * ((y - δ * f) / (1 - δ) - C)))
      (V - 2 * (x - δ * f) / (1 - δ)) x := by
  have h1 : (1 - δ) ≠ 0 := sub_ne_zero.2 (Ne.symm hδ)
  have hlin2 : HasDerivAt (fun y => (y - δ * f) / (1 - δ)) (1 / (1 - δ)) x := by
    have := ((hasDerivAt_id x).sub_const (δ * f)).div_const (1 - δ)
    simpa using this
  have h := ((hasDerivAt_id x).mul (hlin2.const_sub V)).add
    (((hlin2.sub_const C).const_mul f).const_mul δ)
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- **Exercise 1.9 (iii)**, uniqueness (Tirole, Answers, p. 90). The constant sequence
`pₜ = V/2` solves the first-order conditions, and it is the only nonincreasing, nonnegative
solution: the recursion gives `pₜ − pₜ₊₁ = (pₜ₋₁ − pₜ)/δ`, so a positive drop at the start
grows without bound and the prices eventually become negative. -/
theorem exercise_1_9_ii_unique {δ V : ℝ} {p : ℕ → ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (hfirst : p 0 - δ * p 1 = (1 - δ) * V / 2)
    (hrec : ∀ t, (1 + δ) * p (t + 1) = p t + δ * p (t + 2))
    (hnonneg : ∀ t, 0 ≤ p t) (hdec : p 1 ≤ p 0) : ∀ t, p t = V / 2 := by
  set d : ℕ → ℝ := fun t => p t - p (t + 1) with hd
  have hdrec : ∀ t, d t = δ * d (t + 1) := by
    intro t; simp only [hd]; linear_combination (-1 : ℝ) * hrec t
  have hdge : ∀ t, d 0 ≤ d t := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ n ih =>
      have hn := hdrec n
      have hd0 : 0 ≤ d 0 := by simp only [hd]; linarith
      have : 0 ≤ d n := le_trans hd0 ih
      have : d n ≤ d (n + 1) := by
        rcases le_or_gt (d (n + 1)) 0 with h | h
        · nlinarith
        · nlinarith
      linarith
  have hzero : d 0 = 0 := by
    by_contra hne
    have hpos : 0 < d 0 := lt_of_le_of_ne (by simp only [hd]; linarith) (Ne.symm hne)
    have hp : ∀ n, p n ≤ p 0 - n * d 0 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have := hdge k
        simp only [hd] at this
        push_cast
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (p 0 / d 0)
    have := hp n
    have : p 0 < n * d 0 := by rwa [div_lt_iff₀ hpos] at hn
    linarith [hnonneg n]
  have hall : ∀ t, d t = 0 := by
    intro t
    induction t with
    | zero => exact hzero
    | succ n ih =>
      have := hdrec n
      rw [ih] at this
      rcases mul_eq_zero.1 this.symm with h | h
      · linarith
      · exact h
  have hconst : ∀ t, p t = p 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ n ih =>
      have := hall n
      simp only [hd] at this
      linarith
  have hp0 : p 0 = V / 2 := by
    have := hconst 1
    rw [this] at hfirst
    have : (1 - δ) * (p 0 - V / 2) = 0 := by linear_combination hfirst
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  intro t
  rw [hconst t, hp0]

end TIO.Monopoly
