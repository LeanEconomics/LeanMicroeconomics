/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOMonopoly.CoaseLinear
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Appendix: a heuristic proof of the Coase conjecture

Tirole, Appendix to Chapter 1, pp. 91-92 (with §1.5.2.2, pp. 82-83, and footnotes 36 and 48).

Buyers use a stationary strategy: at price `p` the remaining buyers with valuation above
`β(p)` buy. The monopolist's continuation profit depends only on the cut-off valuation `b`
(buyers above `b` have bought) and is `W(b)` (Tirole's `V(b)`); `F` is the distribution of
valuations, and `δ = exp(−rΔ)` with `Δ` the period length.

`IsCoaseEquilibrium` makes the appendix's setting precise: the seller's value satisfies the
Bellman inequality against every price, the equilibrium path attains it, cut-offs follow the
buyers' rule, the marginal buyer `bₜ₊₁` is indifferent between `pₜ` and `pₜ₊₁` (A4), `W` is
nondecreasing, and `β(p) ≥ p`.

* `eq_A2` (the seller prefers `pₜ, pₜ₊₁` to `pₜ₊₁` at once), `eq_A2_iff_A3`, `eq_A5`, `eq_A6`,
  `eq_A7`, `eq_A7_iff_A8`, `eq_A9`: the appendix's chain of inequalities, ending in
  `δW(bₜ₊₂) ≤ (bₜ₊₁ − pₜ₊₁)(Fₜ − Fₜ₊₂)`.
* `eq_A1`: among any `N` consecutive pairs of periods one sells at most `2/N` (the precise
  form of (A1)).
* `claim_1_app_a`: `W(b_{N+1}) ≤ 2B/(δN)` for valuations bounded by `B`, and
  `claim_1_app_b`: the profit from any real time `ε > 0` on tends to 0 as `Δ → 0`, uniformly
  over all such equilibria (the appendix's conclusion, in its printed setting `c = 0`,
  `F(b) > 0` for `b > 0`).
* `coase_conjecture` (= `claim_1_app_c`): in the gap case (lowest valuation `L > 0 = c`, a
  density bounded below on `[L, B]`), every price charged lies within `η` of `L` once `Δ` is
  small: prices converge to the lowest valuation, and `claim_1_app_d`: while buyers remain,
  no price is below `L`.
* Instances: `coaseEq_linear` (no gap: Exercise 1.8's linear equilibrium, uniform valuations on
  `[0, 1]`, total profit `μ/2 → 0`, `claim_1_app_e`) and `coaseEq_gap` (gap: uniform on
  `[1, 2]`, price `1` at once).

Departures (docs/corrections.md, correction 5): the printed appendix assumes no gap; its
argument proves that profits from real time `ε` on vanish, but its "routine" last step (total
profit and prices tend to 0) is not derived for general no-gap equilibria (OPEN: this is the
Gul-Sonnenschein-Wilson theorem, cited in footnote 48; `TIOMonopoly.Closer` shows the appendix's
assumptions do not suffice); it is proved here for the linear equilibrium, and the full
conjecture is proved in the gap case.
-/

namespace TIO.Monopoly

open Filter Topology

/-- The stationary durable-good equilibrium of the appendix (Tirole, pp. 91-92). -/
structure IsCoaseEquilibrium (F β W : ℝ → ℝ) (δ B : ℝ) (p b : ℕ → ℝ) : Prop where
  F_mono : Monotone F
  F_nonneg : ∀ x, 0 ≤ F x
  F_le_one : ∀ x, F x ≤ 1
  /-- The seller cannot do better, from any cut-off `x`, than `W(x)`. -/
  bellman : ∀ x q, β q ≤ x → q * (F x - F (β q)) + δ * W (β q) ≤ W x
  /-- The equilibrium path attains `W`. -/
  path : ∀ t, W (b t) = p t * (F (b t) - F (b (t + 1))) + δ * W (b (t + 1))
  next : ∀ t, b (t + 1) = β (p t)
  /-- (A4): the buyer `bₜ₊₁` is indifferent between `pₜ` and `pₜ₊₁`. -/
  indiff : ∀ t, b (t + 1) - p t = δ * (b (t + 1) - p (t + 1))
  b_anti : Antitone b
  W_mono : Monotone W
  p_nonneg : ∀ t, 0 ≤ p t
  b_le : ∀ t, b t ≤ B
  β_ge : ∀ q, 0 ≤ q → q ≤ β q

variable {F β W : ℝ → ℝ} {δ B : ℝ} {p b : ℕ → ℝ}

/-- **Equation (A2)** (Tirole, p. 91). The monopolist prefers charging `pₜ` and then `pₜ₊₁` to
charging `pₜ₊₁` at date `t` directly. -/
theorem eq_A2 (E : IsCoaseEquilibrium F β W δ B p b) (t : ℕ) :
    p t * (F (b t) - F (b (t + 1))) + δ * p (t + 1) * (F (b (t + 1)) - F (b (t + 2))) +
        δ ^ 2 * W (b (t + 2)) ≥
      p (t + 1) * (F (b t) - F (b (t + 2))) + δ * W (b (t + 2)) := by
  have hb := E.bellman (b t) (p (t + 1)) (by rw [← E.next (t + 1)]; exact E.b_anti (by omega))
  rw [← E.next (t + 1)] at hb
  have h1 := E.path t
  have h2 := E.path (t + 1)
  have : W (b t) = p t * (F (b t) - F (b (t + 1))) +
      δ * p (t + 1) * (F (b (t + 1)) - F (b (t + 2))) + δ ^ 2 * W (b (t + 2)) := by
    rw [h1, h2]; ring
  linarith

/-- **Equation (A3)** (Tirole, p. 91): (A2) is equivalent to
`(pₜ − pₜ₊₁)Fₜ − (pₜ − δpₜ₊₁)Fₜ₊₁ + (1 − δ)pₜ₊₁Fₜ₊₂ ≥ δ(1 − δ)V(bₜ₊₂)`. -/
theorem eq_A2_iff_A3 (δ pt pt1 Ft Ft1 Ft2 V : ℝ) :
    pt * (Ft - Ft1) + δ * pt1 * (Ft1 - Ft2) + δ ^ 2 * V ≥ pt1 * (Ft - Ft2) + δ * V ↔
      (pt - pt1) * Ft - (pt - δ * pt1) * Ft1 + (1 - δ) * pt1 * Ft2 ≥ δ * (1 - δ) * V := by
  constructor <;> intro h <;> nlinarith

/-- **Equation (A5)** (Tirole, p. 91): (A4) implies `pₜ − δpₜ₊₁ = (1 − δ)bₜ₊₁`. -/
theorem eq_A5 {δ bt1 pt pt1 : ℝ} (h : bt1 - pt = δ * (bt1 - pt1)) :
    pt - δ * pt1 = (1 - δ) * bt1 := by linarith

/-- **Equation (A6)** (Tirole, p. 91): (A4) implies `pₜ − pₜ₊₁ = (1 − δ)(bₜ₊₁ − pₜ₊₁)`. -/
theorem eq_A6 {δ bt1 pt pt1 : ℝ} (h : bt1 - pt = δ * (bt1 - pt1)) :
    pt - pt1 = (1 - δ) * (bt1 - pt1) := by linarith

/-- **Equation (A7)** (Tirole, p. 91). Substituting (A5) and (A6) into (A3) and dividing by
`1 − δ > 0`: `(bₜ₊₁ − pₜ₊₁)Fₜ − bₜ₊₁Fₜ₊₁ + pₜ₊₁Fₜ₊₂ ≥ δV(bₜ₊₂)`. -/
theorem eq_A7 {δ bt1 pt pt1 Ft Ft1 Ft2 V : ℝ} (hδ : δ < 1) (h4 : bt1 - pt = δ * (bt1 - pt1))
    (h3 : (pt - pt1) * Ft - (pt - δ * pt1) * Ft1 + (1 - δ) * pt1 * Ft2 ≥ δ * (1 - δ) * V) :
    (bt1 - pt1) * Ft - bt1 * Ft1 + pt1 * Ft2 ≥ δ * V := by
  rw [eq_A6 h4, eq_A5 h4] at h3
  have : (1 - δ) * ((bt1 - pt1) * Ft - bt1 * Ft1 + pt1 * Ft2 - δ * V) ≥ 0 := by nlinarith
  have h1 : 0 < 1 - δ := by linarith
  have := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (1 - δ) *
    ((bt1 - pt1) * Ft - bt1 * Ft1 + pt1 * Ft2 - δ * V)) h1
  linarith

/-- **Equation (A8)** (Tirole, p. 91): (A7) is
`bₜ₊₁(Fₜ − Fₜ₊₁) − pₜ₊₁(Fₜ − Fₜ₊₂) ≥ δV(bₜ₊₂)`. -/
theorem eq_A7_iff_A8 (δ bt1 pt1 Ft Ft1 Ft2 V : ℝ) :
    (bt1 - pt1) * Ft - bt1 * Ft1 + pt1 * Ft2 ≥ δ * V ↔
      bt1 * (Ft - Ft1) - pt1 * (Ft - Ft2) ≥ δ * V := by
  constructor <;> intro h <;> linarith

/-- **Equation (A9)** (Tirole, p. 92). In equilibrium (with `δ < 1`),
`δW(bₜ₊₂) ≤ (bₜ₊₁ − pₜ₊₁)(Fₜ − Fₜ₊₂)`. -/
theorem eq_A9 (E : IsCoaseEquilibrium F β W δ B p b) (hδ : δ < 1) (t : ℕ) :
    δ * W (b (t + 2)) ≤ (b (t + 1) - p (t + 1)) * (F (b t) - F (b (t + 2))) := by
  have h3 := (eq_A2_iff_A3 δ (p t) (p (t + 1)) (F (b t)) (F (b (t + 1))) (F (b (t + 2)))
    (W (b (t + 2)))).1 (eq_A2 E t)
  have h7 := eq_A7 hδ (E.indiff t) h3
  have h8 := (eq_A7_iff_A8 _ _ _ _ _ _ _).1 h7
  have hb0 : 0 ≤ b (t + 1) := by
    rw [E.next t]; exact le_trans (E.p_nonneg t) (E.β_ge _ (E.p_nonneg t))
  have hF : F (b (t + 2)) ≤ F (b (t + 1)) := E.F_mono (E.b_anti (by omega))
  nlinarith

/-- Telescoping: `∑_{t<N} (fₜ − fₜ₊₂) = f₀ + f₁ − f_N − f_{N+1}`. -/
theorem sum_sub_two (f : ℕ → ℝ) (N : ℕ) :
    ∑ t ∈ Finset.range N, (f t - f (t + 2)) = f 0 + f 1 - f N - f (N + 1) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- **Equation (A1)** (Tirole, p. 91), made precise. If the fraction of buyers who have not
bought, `fₜ = F(bₜ)`, lies in `[0, 1]`, then among the first `N` pairs of consecutive
periods there is one in which at most `2/N` is sold: `fₜ − fₜ₊₂ ≤ 2/N` for some `t < N`. -/
theorem eq_A1 {f : ℕ → ℝ} (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t, f t ≤ 1) {N : ℕ}
    (hN : 1 ≤ N) : ∃ t < N, f t - f (t + 2) ≤ 2 / N := by
  by_contra hcon
  push Not at hcon
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hlt : ∑ t ∈ Finset.range N, (2 / (N : ℝ)) < ∑ t ∈ Finset.range N, (f t - f (t + 2)) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 (by omega))
      (fun t ht => hcon t (Finset.mem_range.1 ht))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_sub_two] at hlt
  have : (N : ℝ) * (2 / N) = 2 := by field_simp
  rw [this] at hlt
  linarith [h0 N, h0 (N + 1), h1 0, h1 1]

/-- **Claim** (Tirole, Appendix, p. 92), the bound behind "by choosing `η` sufficiently small we
can make the seller's present discounted value of profits from real time `ε` on arbitrarily
small". With valuations bounded by `B` and `0 < δ < 1`, for every `N ≥ 1`,
`W(b_{N+1}) ≤ 2B/(δN)`. -/
theorem claim_1_app_a (E : IsCoaseEquilibrium F β W δ B p b) (h0 : 0 < δ) (h1 : δ < 1)
    {N : ℕ} (hN : 1 ≤ N) : W (b (N + 1)) ≤ 2 * B / (δ * N) := by
  have hfa : Antitone (fun t => F (b t)) := fun s t hst => E.F_mono (E.b_anti hst)
  obtain ⟨t, htN, hgap⟩ := eq_A1 (fun t => E.F_nonneg (b t)) (fun t => E.F_le_one _) hN
  have h9 := eq_A9 E h1 t
  have hp : p (t + 1) ≤ b (t + 2) := by rw [E.next (t + 1)]; exact E.β_ge _ (E.p_nonneg _)
  have hbb : b (t + 2) ≤ b (t + 1) := E.b_anti (by omega)
  have hmarg0 : 0 ≤ b (t + 1) - p (t + 1) := by linarith
  have hmargB : b (t + 1) - p (t + 1) ≤ B := by linarith [E.b_le (t + 1), E.p_nonneg (t + 1)]
  have hgap0 : 0 ≤ F (b t) - F (b (t + 2)) := by linarith [hfa (show t ≤ t + 2 by omega)]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hB : 0 ≤ B := le_trans hmarg0 hmargB
  have hprod : (b (t + 1) - p (t + 1)) * (F (b t) - F (b (t + 2))) ≤ B * (2 / N) :=
    mul_le_mul hmargB hgap (by linarith) hB
  have hW : W (b (N + 1)) ≤ W (b (t + 2)) := E.W_mono (E.b_anti (by omega))
  rw [le_div_iff₀ (mul_pos h0 hNpos)]
  have : δ * W (b (N + 1)) ≤ 2 * B / N := by
    have := mul_le_mul_of_nonneg_left hW h0.le
    have e : B * (2 / N) = 2 * B / N := by ring
    linarith
  rw [le_div_iff₀ hNpos] at this
  linarith

/-- `exp(−rΔ)` lies in `[1/2, 1)` for `0 < rΔ ≤ 1/2`, and `exp(−rΔ)ᴺ ≥ 1 − rNΔ`. -/
theorem discount_bounds {r Δ : ℝ} (hr : 0 < r) (hΔ : 0 < Δ) (hsmall : r * Δ ≤ 1 / 2) (N : ℕ) :
    1 / 2 ≤ Real.exp (-(r * Δ)) ∧ Real.exp (-(r * Δ)) < 1 ∧
      1 - r * N * Δ ≤ Real.exp (-(r * Δ)) ^ N := by
  refine ⟨?_, ?_, ?_⟩
  · have := Real.add_one_le_exp (-(r * Δ)); linarith
  · rw [Real.exp_lt_one_iff]; nlinarith
  · rw [← Real.exp_nat_mul]
    have := Real.add_one_le_exp (N * -(r * Δ)); linarith

/-- **Claim** (Tirole, Appendix, p. 92): the present discounted value of profits from any real
time `ε > 0` on can be made arbitrarily small by choosing `Δ` small, uniformly over all
stationary equilibria with valuations in `[0, B]` and `δ = exp(−rΔ)`. -/
theorem claim_1_app_b {r B ε η : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (hε : 0 < ε) (hη : 0 < η) :
    ∃ Δ₀ > 0, ∀ Δ, 0 < Δ → Δ < Δ₀ → ∀ (F β W : ℝ → ℝ) (p b : ℕ → ℝ),
      IsCoaseEquilibrium F β W (Real.exp (-(r * Δ))) B p b →
      ∀ n : ℕ, ε ≤ n * Δ → W (b n) ≤ η := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * B / η)
  have hN1 : 1 ≤ N + 1 := by omega
  refine ⟨min (ε / (N + 2)) (1 / (2 * r)), lt_min (by positivity) (by positivity),
    fun Δ hΔ hΔ0 F β W p b E n hn => ?_⟩
  have hΔ1 : Δ < ε / (N + 2) := lt_of_lt_of_le hΔ0 (min_le_left _ _)
  have hΔ2 : Δ < 1 / (2 * r) := lt_of_lt_of_le hΔ0 (min_le_right _ _)
  have hrΔ : r * Δ ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hΔ2; linarith
  obtain ⟨hδ1, hδ2, _⟩ := discount_bounds hr hΔ hrΔ 0
  have hn' : N + 2 ≤ n := by
    by_contra h
    push Not at h
    have : (n : ℝ) ≤ N + 1 := by exact_mod_cast Nat.lt_succ_iff.1 h
    rw [lt_div_iff₀ (by positivity)] at hΔ1
    nlinarith
  have ha := claim_1_app_a E (by linarith) hδ2 hN1
  have hmono : W (b n) ≤ W (b (N + 1 + 1)) := E.W_mono (E.b_anti (by omega))
  have hW2 : W (b (N + 1 + 1)) ≤ W (b (N + 1)) := E.W_mono (E.b_anti (by omega))
  have hNpos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  have hbound : 2 * B / (Real.exp (-(r * Δ)) * ((N + 1 : ℕ) : ℝ)) ≤ 4 * B / ((N + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hNpos]
    have : (0 : ℝ) ≤ B * (N + 1 : ℕ) := by positivity
    nlinarith
  have h4 : 4 * B / ((N + 1 : ℕ) : ℝ) ≤ η := by
    rw [div_le_iff₀ hNpos]
    rw [div_lt_iff₀ hη] at hN
    push_cast
    nlinarith
  linarith

/-! ### The gap case -/

/-- The gap case (Tirole, footnote 36, p. 83, and §1.5.2.2): valuations at least `L > 0` (the
cost is `0`), with a density at least `φ > 0` on `[L, B]`; at the price `L` all remaining buyers
buy; no buyers left means no profit; `β` is nondecreasing and `W ≥ 0`. -/
structure IsGapCase (F β W : ℝ → ℝ) (L φ B : ℝ) : Prop where
  L_pos : 0 < L
  φ_pos : 0 < φ
  F_low : ∀ x, x ≤ L → F x = 0
  density : ∀ x, L ≤ x → x ≤ B → φ * (x - L) ≤ F x
  accept_low : β L ≤ L
  W_nonneg : ∀ x, 0 ≤ W x
  W_zero : ∀ x, F x = 0 → W x = 0
  β_mono : Monotone β

/-- In the gap case the seller can always sell to every remaining buyer at `L`:
`W(x) ≥ L F(x)`. -/
theorem gap_W_ge (E : IsCoaseEquilibrium F β W δ B p b) {L φ : ℝ} (G : IsGapCase F β W L φ B)
    (x : ℝ) : L * F x ≤ W x := by
  by_cases hx : β L ≤ x
  · have h := E.bellman x L hx
    have hF : F (β L) = 0 := G.F_low _ G.accept_low
    rw [hF, G.W_zero _ hF] at h
    linarith
  · push Not at hx
    rw [G.F_low x (by linarith [G.accept_low])]
    simp [G.W_nonneg x]

/-- Prices fall over time: (A6) and `pₜ₊₁ ≤ bₜ₊₂ ≤ bₜ₊₁` give `pₜ₊₁ ≤ pₜ`. -/
theorem coase_price_anti (E : IsCoaseEquilibrium F β W δ B p b) (hδ : δ < 1) :
    Antitone p := by
  apply antitone_nat_of_succ_le
  intro t
  have h6 := eq_A6 (E.indiff t)
  have hp : p (t + 1) ≤ b (t + 2) := by rw [E.next (t + 1)]; exact E.β_ge _ (E.p_nonneg _)
  have hbb : b (t + 2) ≤ b (t + 1) := E.b_anti (by omega)
  have : 0 ≤ (1 - δ) * (b (t + 1) - p (t + 1)) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- Iterating (A5): `p₀ ≤ (1 − δᵐ)B + pₘ` (with `0 ≤ δ < 1`). -/
theorem coase_price_iter (E : IsCoaseEquilibrium F β W δ B p b) (h0 : 0 ≤ δ) (h1 : δ < 1)
    (m : ℕ) : p 0 ≤ (1 - δ ^ m) * B + δ ^ m * p m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h5 := eq_A5 (E.indiff k)
    have hb := E.b_le (k + 1)
    have : δ ^ k * p k ≤ δ ^ k * ((1 - δ) * B + δ * p (k + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg h0 k)
      have : p k = (1 - δ) * b (k + 1) + δ * p (k + 1) := by linarith
      rw [this]
      nlinarith
    rw [pow_succ]
    nlinarith

/-- The gap-case bound: for `0 < δ < 1` and `N ≥ 1`, every price satisfies
`pₜ ≤ (1 − δᴺ)B + L + 2B/(δNLφ)`. -/
theorem gap_price_bound (E : IsCoaseEquilibrium F β W δ B p b) {L φ : ℝ}
    (G : IsGapCase F β W L φ B) (h0 : 0 < δ) (h1 : δ < 1) {N : ℕ} (hN : 1 ≤ N) (s : ℕ) :
    p s ≤ (1 - δ ^ N) * B + L + 2 * B / (δ * N * L * φ) := by
  have hfa : Antitone (fun t => F (b t)) := fun s t hst => E.F_mono (E.b_anti hst)
  obtain ⟨t, htN, hgap⟩ := eq_A1 (fun t => E.F_nonneg (b t)) (fun t => E.F_le_one _) hN
  have h9 := eq_A9 E h1 t
  have hp : p (t + 1) ≤ b (t + 2) := by rw [E.next (t + 1)]; exact E.β_ge _ (E.p_nonneg _)
  have hbb : b (t + 2) ≤ b (t + 1) := E.b_anti (by omega)
  have hmargB : b (t + 1) - p (t + 1) ≤ B := by linarith [E.b_le (t + 1), E.p_nonneg (t + 1)]
  have hmarg0 : 0 ≤ b (t + 1) - p (t + 1) := by linarith
  have hgap0 : 0 ≤ F (b t) - F (b (t + 2)) := by linarith [hfa (show t ≤ t + 2 by omega)]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hB : 0 ≤ B := le_trans hmarg0 hmargB
  have hL := G.L_pos
  have hφ := G.φ_pos
  -- δ L F(b_{t+2}) ≤ δ W(b_{t+2}) ≤ 2B/N
  have hW : δ * W (b (t + 2)) ≤ B * (2 / N) :=
    le_trans h9 (mul_le_mul hmargB hgap hgap0 hB)
  have hLF : L * F (b (t + 2)) ≤ W (b (t + 2)) := gap_W_ge E G _
  have hF : F (b (t + 2)) ≤ 2 * B / (δ * N * L) := by
    rw [le_div_iff₀ (by positivity)]
    have e : B * (2 / N) * N = 2 * B := by field_simp
    have := mul_le_mul_of_nonneg_left hLF h0.le
    have := mul_le_mul_of_nonneg_right (le_trans this hW) hNpos.le
    nlinarith
  -- the cut-off b_{t+2} is close to L
  have hb2 : b (t + 2) ≤ L + 2 * B / (δ * N * L * φ) := by
    by_cases hbL : L ≤ b (t + 2)
    · have hd := G.density _ hbL (E.b_le _)
      have : b (t + 2) - L ≤ F (b (t + 2)) / φ := by rw [le_div_iff₀ hφ]; linarith
      have e : 2 * B / (δ * N * L) / φ = 2 * B / (δ * N * L * φ) := by
        rw [div_div]
      have := div_le_div_of_nonneg_right hF hφ.le
      linarith
    · push Not at hbL
      have : 0 ≤ 2 * B / (δ * N * L * φ) := by positivity
      linarith
  -- price iteration
  have hiter := coase_price_iter E h0.le h1 (t + 1)
  have hpow : δ ^ N ≤ δ ^ (t + 1) := pow_le_pow_of_le_one h0.le h1.le (by omega)
  have hδp : δ ^ (t + 1) * p (t + 1) ≤ p (t + 1) := by
    have : δ ^ (t + 1) ≤ 1 := pow_le_one₀ h0.le h1.le
    nlinarith [E.p_nonneg (t + 1)]
  have hps : p s ≤ p 0 := coase_price_anti E h1 (Nat.zero_le s)
  have : (1 - δ ^ (t + 1)) * B ≤ (1 - δ ^ N) * B := mul_le_mul_of_nonneg_right (by linarith) hB
  linarith

/-- **Claim** (Tirole, Appendix, p. 92: "the profit can go to zero only if prices tend to … the
marginal cost"; gap case). While buyers remain (`F(bₜ) > 0`), no price is below the lowest
valuation `L`: charging `L` would sell to all of them. -/
theorem claim_1_app_d (E : IsCoaseEquilibrium F β W δ B p b) {L φ : ℝ}
    (G : IsGapCase F β W L φ B) (t : ℕ) (hpos : 0 < F (b t)) : L ≤ p t := by
  by_contra hlt
  push Not at hlt
  have hb1 : b (t + 1) ≤ L := by
    rw [E.next t]; exact le_trans (G.β_mono hlt.le) G.accept_low
  have hF1 : F (b (t + 1)) = 0 := G.F_low _ hb1
  have hW1 : W (b (t + 1)) = 0 := G.W_zero _ hF1
  have hbt : L < b t := by
    by_contra h; push Not at h; rw [G.F_low _ h] at hpos; exact lt_irrefl 0 hpos
  have hbell := E.bellman (b t) L (le_trans G.accept_low hbt.le)
  have hFL : F (β L) = 0 := G.F_low _ G.accept_low
  rw [hFL, G.W_zero _ hFL, E.path t, hF1, hW1] at hbell
  have : L * F (b t) ≤ p t * F (b t) := by linarith
  have := le_of_mul_le_mul_right this hpos
  linarith

/-- **The Coase conjecture** (Tirole, §1.5.2.2, pp. 82-83, and Appendix, pp. 91-92), gap case
(`claim_1_app_c`). Let valuations lie in `[L, B]`, `0 < L`, with density at least `φ > 0`, and
cost `0`. For every `η > 0` there is `Δ₀ > 0` such that in every stationary equilibrium with
period length `Δ < Δ₀` (`δ = exp(−rΔ)`) every price is at most `L + η`; with
`claim_1_app_d`, all prices charged while buyers remain lie in `[L, L + η]`: as price
adjustments become frequent, the monopolist charges close to the lowest valuation. -/
theorem coase_conjecture {r L φ B η : ℝ} (hr : 0 < r) (hL : 0 < L) (hφ : 0 < φ) (hB : 0 ≤ B)
    (hη : 0 < η) :
    ∃ Δ₀ > 0, ∀ Δ, 0 < Δ → Δ < Δ₀ → ∀ (F β W : ℝ → ℝ) (p b : ℕ → ℝ),
      IsCoaseEquilibrium F β W (Real.exp (-(r * Δ))) B p b → IsGapCase F β W L φ B →
      ∀ t, p t ≤ L + η := by
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * B / (η * L * φ))
  have hN1 : 1 ≤ N + 1 := by omega
  set N' : ℕ := N + 1 with hN'
  have hN'pos : (0 : ℝ) < N' := by positivity
  refine ⟨min (1 / (2 * r)) (η / (2 * r * N' * (B + 1))), lt_min (by positivity) (by positivity),
    fun Δ hΔ hΔ0 F β W p b E G t => ?_⟩
  have hΔ1 : Δ < 1 / (2 * r) := lt_of_lt_of_le hΔ0 (min_le_left _ _)
  have hΔ2 : Δ < η / (2 * r * N' * (B + 1)) := lt_of_lt_of_le hΔ0 (min_le_right _ _)
  have hrΔ : r * Δ ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hΔ1; linarith
  obtain ⟨hδ1, hδ2, hδN⟩ := discount_bounds hr hΔ hrΔ N'
  have hbd := gap_price_bound E G (by linarith) hδ2 hN1 t
  set δ := Real.exp (-(r * Δ))
  -- (1 − δᴺ)B ≤ rNΔB < η/2
  have h1 : (1 - δ ^ N') * B ≤ η / 2 := by
    have : 1 - δ ^ N' ≤ r * N' * Δ := by linarith
    have h2 : (1 - δ ^ N') * B ≤ r * N' * Δ * B := mul_le_mul_of_nonneg_right this hB
    rw [lt_div_iff₀ (by positivity)] at hΔ2
    have : r * N' * Δ * B ≤ r * N' * Δ * (B + 1) := by
      have : 0 ≤ r * N' * Δ := by positivity
      nlinarith
    nlinarith
  -- 2B/(δNLφ) ≤ 4B/(NLφ) ≤ η/2
  have h2 : 2 * B / (δ * N' * L * φ) ≤ η / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hN
    have hN'' : (N : ℝ) + 1 = N' := by rw [hN']; push_cast; ring
    have : 8 * B ≤ η * L * φ * N' := by nlinarith
    have : 0 ≤ L * φ * N' := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hδ1 this]
  linarith

/-- **Claim** (Tirole, Appendix, p. 92), the same as `coase_conjecture`. -/
theorem claim_1_app_c {r L φ B η : ℝ} (hr : 0 < r) (hL : 0 < L) (hφ : 0 < φ) (hB : 0 ≤ B)
    (hη : 0 < η) :
    ∃ Δ₀ > 0, ∀ Δ, 0 < Δ → Δ < Δ₀ → ∀ (F β W : ℝ → ℝ) (p b : ℕ → ℝ),
      IsCoaseEquilibrium F β W (Real.exp (-(r * Δ))) B p b → IsGapCase F β W L φ B →
      ∀ t, p t ≤ L + η :=
  coase_conjecture hr hL hφ hB hη

/-! ### Instances -/

/-- The uniform distribution function on `[0, 1]`: `x ↦ max 0 (min x 1)`. -/
noncomputable def clamp01 (x : ℝ) : ℝ := max 0 (min x 1)

theorem clamp01_mono : Monotone clamp01 :=
  fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

theorem clamp01_nonneg (x : ℝ) : 0 ≤ clamp01 x := le_max_left _ _

theorem clamp01_le_one (x : ℝ) : clamp01 x ≤ 1 := max_le zero_le_one (min_le_right _ _)

theorem clamp01_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp01 x = x := by
  unfold clamp01; rw [min_eq_left h1, max_eq_right h0]

theorem clamp01_of_le_zero {x : ℝ} (h : x ≤ 0) : clamp01 x = 0 := by
  unfold clamp01; rw [max_eq_left (le_trans (min_le_left _ _) h)]

theorem clamp01_of_one_le {x : ℝ} (h : 1 ≤ x) : clamp01 x = 1 := by
  unfold clamp01; rw [min_eq_right h, max_eq_right zero_le_one]

/-- **Instance, no gap** (Tirole, Exercise 1.8 with the appendix's normalisation). For
`0 < δ < 1`, valuations uniform on `[0, 1]`, buyers' rule `β(p) = λp` and prices `μbₜ` with
`λ = 1/√(1 − δ)`, `μ = (√(1 − δ) − (1 − δ))/δ`, value `W(b) = (μ/2)b²`, cut-offs
`bₜ = (λμ)ᵗ`, form a stationary equilibrium in the sense of `IsCoaseEquilibrium`. -/
theorem coaseEq_linear {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    let lam := 1 / Real.sqrt (1 - δ)
    let μ := (Real.sqrt (1 - δ) - (1 - δ)) / δ
    IsCoaseEquilibrium clamp01 (fun q => lam * q) (fun x => μ / 2 * clamp01 x ^ 2) δ 1
      (fun t => μ * (lam * μ) ^ t) (fun t => (lam * μ) ^ t) := by
  intro lam μ
  obtain ⟨⟨heq, hind, hlam, hμ0, hμ1, ha, ha1⟩, _⟩ := exercise_1_8_iv h0 h1
  have heq' : 1 - 2 * lam * μ + δ * lam ^ 2 * μ ^ 2 = 0 := heq
  have hind' : lam - 1 = δ * lam * (1 - μ) := hind
  have hlam1 : 1 < lam := hlam
  have hμ0' : 0 < μ := hμ0
  set a := lam * μ with hadef
  have ha0 : 0 < a := mul_pos (by linarith) hμ0'
  have ha1' : a < 1 := by
    have : a = (1 - Real.sqrt (1 - δ)) / δ := ha
    rw [this]; exact ha1
  have hstep := fun v => (exercise_1_8_ii_suff (v := v) hμ0' h1 heq').1
  have hval := fun v => (exercise_1_8_ii_suff (v := v) hμ0' h1 heq').2.1
  refine ⟨clamp01_mono, clamp01_nonneg, clamp01_le_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the Bellman inequality
    intro x q hq
    have hκ : 0 ≤ μ / 2 := by positivity
    rcases lt_or_ge q 0 with hneg | hnn
    · rw [clamp01_of_le_zero (show lam * q ≤ 0 by nlinarith)]
      have := clamp01_nonneg x
      nlinarith [sq_nonneg (clamp01 x)]
    · rcases le_or_gt 1 (lam * q) with hbig | hsmall
      · rw [clamp01_of_one_le hbig, clamp01_of_one_le (le_trans hbig hq)]
        nlinarith
      · rw [clamp01_of_mem (by nlinarith) hsmall.le]
        rcases le_or_gt 1 x with hx1 | hx1
        · rw [clamp01_of_one_le hx1]
          have := hstep 1 q
          rw [hval 1] at this
          unfold coaseStep at this
          nlinarith
        · rw [clamp01_of_mem (by nlinarith) hx1.le]
          have := hstep x q
          rw [hval x] at this
          unfold coaseStep at this
          nlinarith
  · -- the path attains W
    intro t
    have hat : 0 < a ^ t := pow_pos ha0 t
    have hat1 : a ^ t ≤ 1 := pow_le_one₀ ha0.le ha1'.le
    have hat2 : a ^ (t + 1) ≤ 1 := pow_le_one₀ ha0.le ha1'.le
    rw [clamp01_of_mem hat.le hat1, clamp01_of_mem (pow_pos ha0 _).le hat2, pow_succ]
    have : 1 - 2 * a + δ * a ^ 2 = 0 := by rw [hadef]; linear_combination heq'
    linear_combination (-(μ * (a ^ t) ^ 2 / 2)) * this
  · intro t; rw [pow_succ, hadef]; ring
  · intro t
    rw [pow_succ, hadef]
    linear_combination (μ * (lam * μ) ^ t) * hind'
  · intro s t hst
    exact pow_le_pow_of_le_one ha0.le ha1'.le hst
  · intro x y hxy
    have hκ : 0 ≤ μ / 2 := by positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (clamp01_nonneg x) (clamp01_mono hxy) 2) hκ
  · intro t; positivity
  · intro t; exact pow_le_one₀ ha0.le ha1'.le
  · intro q hq; nlinarith

/-- **Claim** (Tirole, §1.5.2.2, p. 83: "a monopolist who can change his price very quickly
loses his monopoly power completely"), no-gap instance. In the linear equilibrium of
`coaseEq_linear` the total profit is `W(b₀) = μ/2` and the first price is `μ`, and both tend
to 0 as `δ → 1`. -/
theorem claim_1_app_e :
    (∀ δ : ℝ, 0 < δ → δ < 1 →
      (Real.sqrt (1 - δ) - (1 - δ)) / δ / 2 * clamp01 ((1 / Real.sqrt (1 - δ) *
        ((Real.sqrt (1 - δ) - (1 - δ)) / δ)) ^ 0) ^ 2 = (Real.sqrt (1 - δ) - (1 - δ)) / δ / 2) ∧
      Tendsto (fun δ : ℝ => (Real.sqrt (1 - δ) - (1 - δ)) / δ / 2) (𝓝[<] 1) (𝓝 0) := by
  refine ⟨fun δ _ _ => by rw [pow_zero, clamp01_of_one_le le_rfl]; ring, ?_⟩
  have := (exercise_1_8_iv_limit.1).div_const 2
  simpa using this

/-- The buyers' rule of the gap instance: buy at `q ≤ 1`; above `1`, the indifferent valuation
given the future price `1`, `(q − δ)/(1 − δ)`. -/
noncomputable def gapBeta (δ q : ℝ) : ℝ := if q ≤ 1 then q else (q - δ) / (1 - δ)

/-- **Instance, gap** (Tirole, footnote 36: the gap case). Valuations uniform on `[1, 2]`
(`F(x) = clamp01 (x − 1)`), cost `0`: charging `1` at once (`pₜ = 1`, `b₀ = 2`, `bₜ = 1`
afterwards), with `W = F` and the buyers' rule `gapBeta`, is a stationary equilibrium, for every
`0 < δ < 1`; and the gap hypotheses hold with `L = 1`, `φ = 1`, `B = 2`. -/
theorem coaseEq_gap {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    IsCoaseEquilibrium (fun x => clamp01 (x - 1)) (gapBeta δ) (fun x => clamp01 (x - 1)) δ 2
      (fun _ => 1) (fun t => if t = 0 then 2 else 1) ∧
    IsGapCase (fun x => clamp01 (x - 1)) (gapBeta δ) (fun x => clamp01 (x - 1)) 1 1 2 := by
  have hd : 0 < 1 - δ := by linarith
  have hβmono : Monotone (gapBeta δ) := by
    intro x y hxy
    unfold gapBeta
    split_ifs with hx hy hy
    · exact hxy
    · rw [le_div_iff₀ hd]; nlinarith
    · linarith
    · exact div_le_div_of_nonneg_right (by linarith) hd.le
  refine ⟨⟨fun x y h => clamp01_mono (by linarith), fun x => clamp01_nonneg _,
    fun x => clamp01_le_one _, ?_, ?_, ?_, ?_, ?_, fun x y h => clamp01_mono (by linarith),
    fun _ => zero_le_one, ?_, ?_⟩, ⟨one_pos, one_pos, ?_, ?_, ?_, fun x => clamp01_nonneg _,
    fun x h => h, hβmono⟩⟩
  · -- Bellman
    intro x q hq
    unfold gapBeta at hq ⊢
    split_ifs at hq ⊢ with hq1
    · rw [clamp01_of_le_zero (show q - 1 ≤ 0 by linarith)]
      have := clamp01_nonneg (x - 1)
      nlinarith
    · push Not at hq1
      set y := (q - δ) / (1 - δ) with hy
      have hqy : q = (1 - δ) * y + δ := by rw [hy]; field_simp; ring
      have hy1 : 1 < y := by rw [hy, lt_div_iff₀ hd]; linarith
      rcases le_or_gt y 2 with hy2 | hy2
      · rw [clamp01_of_mem (x := y - 1) (by linarith) (by linarith)]
        have hX1 := clamp01_le_one (x - 1)
        have hXY : y - 1 ≤ clamp01 (x - 1) := by
          rw [← clamp01_of_mem (show 0 ≤ y - 1 by linarith) (by linarith)]
          exact clamp01_mono (by linarith)
        rw [hqy]
        nlinarith [mul_nonneg (mul_nonneg hd.le (show 0 ≤ y - 1 by linarith))
          (show 0 ≤ 1 - clamp01 (x - 1) + (y - 1) by linarith)]
      · rw [clamp01_of_one_le (by linarith), clamp01_of_one_le (by linarith)]
        nlinarith
  · -- path
    intro t
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      simp only [↓reduceIte, show (0 : ℕ) + 1 ≠ 0 by omega]
      rw [clamp01_of_one_le (by norm_num), show (1 : ℝ) - 1 = 0 by norm_num,
        clamp01_of_le_zero le_rfl]
      ring
    · simp only [show t ≠ 0 by omega, show t + 1 ≠ 0 by omega, ↓reduceIte, sub_self,
        clamp01_of_le_zero le_rfl]
      ring
  · intro t
    simp only [show t + 1 ≠ 0 by omega, ↓reduceIte]
    unfold gapBeta
    simp
  · intro t
    simp only [show t + 1 ≠ 0 by omega, ↓reduceIte]
    ring
  · intro s t hst
    dsimp only
    split_ifs <;> first | (exfalso; omega) | norm_num
  · intro t
    split_ifs <;> norm_num
  · intro q hq
    unfold gapBeta
    split_ifs with h
    · exact le_rfl
    · push Not at h
      rw [le_div_iff₀ hd]
      nlinarith
  · intro x hx
    exact clamp01_of_le_zero (by linarith)
  · intro x hx hx2
    rw [clamp01_of_mem (by linarith) (by linarith)]
    linarith
  · unfold gapBeta; simp

/-- In the gap instance, every price is `1`, the lowest valuation, for every `δ` (so the
conclusion of `coase_conjecture` holds there for all `Δ`). -/
theorem coaseEq_gap_price {δ : ℝ} (_h0 : 0 < δ) (_h1 : δ < 1) (t : ℕ) :
    (fun _ : ℕ => (1 : ℝ)) t = 1 := rfl

end TIO.Monopoly
