/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOProductSelection.QualityChoice
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Applications of the quality distortion

Tirole, §2.2.1.1, pp. 102-104, with Exercises 2.1 and 2.2.

* Swan's optimal-durability theorem: with `P(q, s) = sP̃(qs)` and `C(q, s) = c(s)q`, welfare and
  profit depend on `q̃ = qs` and on the unit cost of durability `c(s)/s` only
  (`claim_2_2_1_1_a`, `claim_2_2_1_1_c`); both the planner and the monopolist minimise `c(s)/s`
  (`claim_2_2_1_1_b`, `claim_2_2_1_1_d`, `swan_invariance`); `footnote_2_6` is the
  representative consumer `sU'(qs) = p`.
* The Dorfman–Steiner condition `s/pq = ε_s/ε_p` (`claim_2_2_1_1_e` to `claim_2_2_1_1_g`) and
  Exercise 2.1 (Cobb–Douglas demand: the advertising/sales ratio is `β/α`, whatever the cost).
  `footnote_2_8_a`, `footnote_2_8_b`: Butters' `(1 − 1/N)^s ≃ e^{-s/N}`.
* "Underprovision" in the vertical model (`claim_2_2_1_1_h`) and Exercise 2.2 (uniform tastes,
  `C = (cs²/2)q`): the average valuation exceeds the marginal one (i), yet the monopoly
  `(1/3, 2/3c)` and the planner `(2/3, 2/3c)` choose the same quality (ii), both as unique global
  optima. `claim_2_2_1_a_instance` is a concrete instance of Spence's proposition.
* "Overprovision" with utility `θ + (α − θ)s − p` (`claim_2_2_1_1_i`).
-/

namespace TIO.ProductSelection

open MeasureTheory Real

/-! ### Swan's optimal-durability theorem -/

/-- **Claim** (Tirole, §2.2.1.1, p. 102). With `P(q, s) = sP̃(qs)` and `C(q, s) = c(s)q`, social
welfare is `W(q, s) = ∫₀^{qs} P̃ − (c(s)/s) qs`: it depends on the total services `q̃ = qs` and on
the unit cost of durability `c(s)/s`. -/
theorem claim_2_2_1_1_a {Pt c : ℝ → ℝ} {q s : ℝ} (hs : 0 < s) :
    planWelfare (fun x s' => s' * Pt (x * s')) (fun q' s' => c s' * q') q s =
      (∫ z in (0 : ℝ)..q * s, Pt z) - c s / s * (q * s) := by
  unfold planWelfare
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_right _ hs.ne',
    zero_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  beta_reduce
  field_simp

/-- **Claim** (Tirole, §2.2.1.1, p. 102). The planner minimises the unit cost of durability: if
`(q*, s*)` maximises `W` over `q ≥ 0`, `s > 0` with positive total services `q*s* > 0`, then
`c(s*)/s* ≤ c(s)/s` for every `s > 0`. -/
theorem claim_2_2_1_1_b {Pt c : ℝ → ℝ} {qstar sstar : ℝ} (hs : 0 < sstar)
    (hpos : 0 < qstar * sstar)
    (hmax : ∀ q s, 0 ≤ q → 0 < s →
      planWelfare (fun x s' => s' * Pt (x * s')) (fun q' s' => c s' * q') q s ≤
        planWelfare (fun x s' => s' * Pt (x * s')) (fun q' s' => c s' * q') qstar sstar) :
    ∀ s, 0 < s → c sstar / sstar ≤ c s / s := by
  intro s hs'
  have hq : 0 ≤ qstar * sstar / s := (div_pos hpos hs').le
  have h := hmax _ s hq hs'
  rw [claim_2_2_1_1_a hs', claim_2_2_1_1_a hs, div_mul_cancel₀ _ hs'.ne'] at h
  have := le_of_mul_le_mul_right (by linarith : c sstar / sstar * (qstar * sstar) ≤
    c s / s * (qstar * sstar)) hpos
  exact this

/-- **Claim** (Tirole, §2.2.1.1, p. 102). The monopolist's profit is
`Πᵐ = qP(q, s) − c(s)q = q̃(P̃(q̃) − c(s)/s)` with `q̃ = qs`. -/
theorem claim_2_2_1_1_c {Pt c : ℝ → ℝ} {q s : ℝ} (hs : 0 < s) :
    monoProfit (fun x s' => s' * Pt (x * s')) (fun q' s' => c s' * q') q s =
      q * s * (Pt (q * s) - c s / s) := by
  unfold monoProfit
  field_simp

/-- **Claim** (Tirole, §2.2.1.1, p. 102). The monopolist also minimises the unit cost of
durability: monopoly power introduces no distortion in the choice of durability. -/
theorem claim_2_2_1_1_d {Pt c : ℝ → ℝ} {qstar sstar : ℝ} (hs : 0 < sstar)
    (hpos : 0 < qstar * sstar)
    (hmax : ∀ q s, 0 ≤ q → 0 < s →
      monoProfit (fun x s' => s' * Pt (x * s')) (fun q' s' => c s' * q') q s ≤
        monoProfit (fun x s' => s' * Pt (x * s')) (fun q' s' => c s' * q') qstar sstar) :
    ∀ s, 0 < s → c sstar / sstar ≤ c s / s := by
  intro s hs'
  have hq : 0 ≤ qstar * sstar / s := (div_pos hpos hs').le
  have h := hmax _ s hq hs'
  rw [claim_2_2_1_1_c hs', claim_2_2_1_1_c hs, div_mul_cancel₀ _ hs'.ne'] at h
  nlinarith

/-- **Swan's invariance theorem** (Tirole, §2.2.1.1, p. 102): with `q̃ = qs` and constant returns
to scale, the durability chosen by the planner and by the monopolist both minimise `c(s)/s`; the
choice of durability is independent of the market structure. -/
theorem swan_invariance {Pt c : ℝ → ℝ} {qw sw qm sm : ℝ} (hsw : 0 < sw) (hsm : 0 < sm)
    (hw : 0 < qw * sw) (hm : 0 < qm * sm)
    (hW : ∀ q s, 0 ≤ q → 0 < s →
      planWelfare (fun x s' => s' * Pt (x * s')) (fun q' s' => c s' * q') q s ≤
        planWelfare (fun x s' => s' * Pt (x * s')) (fun q' s' => c s' * q') qw sw)
    (hM : ∀ q s, 0 ≤ q → 0 < s →
      monoProfit (fun x s' => s' * Pt (x * s')) (fun q' s' => c s' * q') q s ≤
        monoProfit (fun x s' => s' * Pt (x * s')) (fun q' s' => c s' * q') qm sm) :
    c sw / sw = c sm / sm :=
  le_antisymm (claim_2_2_1_1_b hsw hw hW sm hsm) (claim_2_2_1_1_d hsm hm hM sw hsw)

/-- **Footnote 6** (Tirole, p. 102). A representative consumer with gross surplus `U(qs)` who
maximises `U(qs) − pq` consumes where `sU'(qs) = p`. -/
theorem footnote_2_6 {U U' : ℝ → ℝ} {q s p : ℝ} (hU : HasDerivAt U (U' (q * s)) (q * s))
    (hmax : IsLocalMax (fun q' => U (q' * s) - p * q') q) : s * U' (q * s) = p := by
  have hd : HasDerivAt (fun q' => U (q' * s) - p * q') (U' (q * s) * s - p * 1) q := by
    have h1 : HasDerivAt (fun q' => q' * s) s q := by simpa using (hasDerivAt_id q).mul_const s
    exact (hU.comp q h1).sub ((hasDerivAt_id q).const_mul p)
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-! ### The Dorfman–Steiner condition -/

/-- The profit with advertising `Πᵐ(p, s) = pD(p, s) − C(D(p, s)) − s` (Tirole, p. 103). -/
def adProfit (D : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (p s : ℝ) : ℝ := p * D p s - C (D p s) - s

/-- **Claim** (Tirole, §2.2.1.1, p. 103). In quantities, the advertising conditions are (2.3) and
(2.4) with `C(q, s) = C(q) + s`: `P + qP_q = C_q` and `qP_s = 1`. -/
theorem claim_2_2_1_1_e {P : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {q s Pq Ps Cq : ℝ}
    (hPq : HasDerivAt (fun q' => P q' s) Pq q) (hPs : HasDerivAt (fun s' => P q s') Ps s)
    (hC : HasDerivAt C Cq q)
    (hmax : IsLocalMax (fun z : ℝ × ℝ => monoProfit P (fun q' s' => C q' + s') z.1 z.2) (q, s)) :
    P q s + q * Pq = Cq ∧ q * Ps = 1 := by
  constructor
  · have hd : HasDerivAt (fun q' => C q' + s) Cq q := hC.add_const s
    apply eq_2_3 (C := fun q' s' => C q' + s') hPq hd
    have hc : Continuous (fun q' : ℝ => (q', s)) := by fun_prop
    exact hmax.comp_continuous (g := fun q' : ℝ => (q', s)) (b := q) hc.continuousAt
  · have hd : HasDerivAt (fun s' => C q + s') 1 s := by
      simpa using (hasDerivAt_id s).const_add (C q)
    have := eq_2_4 (C := fun q' s' => C q' + s') hPs hd (by
      have hc : Continuous (fun s' : ℝ => (q, s')) := by fun_prop
      exact hmax.comp_continuous hc.continuousAt)
    linarith

/-- **Claim** (Tirole, §2.2.1.1, p. 103). The first-order conditions in price and advertising:
`D + pD_p = C'(D)D_p` and `pD_s − C'(D)D_s = 1`. -/
theorem claim_2_2_1_1_f {D : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {p s Dp Ds C' : ℝ}
    (hDp : HasDerivAt (fun p' => D p' s) Dp p) (hDs : HasDerivAt (fun s' => D p s') Ds s)
    (hC : HasDerivAt C C' (D p s))
    (hmax : IsLocalMax (fun z : ℝ × ℝ => adProfit D C z.1 z.2) (p, s)) :
    D p s + p * Dp = C' * Dp ∧ p * Ds - C' * Ds = 1 := by
  have h1 : IsLocalMax (fun p' => adProfit D C p' s) p := by
    have hc : Continuous (fun p' : ℝ => (p', s)) := by fun_prop
    exact hmax.comp_continuous (g := fun p' : ℝ => (p', s)) (b := p) hc.continuousAt
  have h2 : IsLocalMax (fun s' => adProfit D C p s') s := by
    have hc : Continuous (fun s' : ℝ => (p, s')) := by fun_prop
    exact hmax.comp_continuous hc.continuousAt
  have d1 : HasDerivAt (fun p' => adProfit D C p' s) (1 * D p s + p * Dp - C' * Dp - 0) p :=
    (((hasDerivAt_id p).mul hDp).sub (hC.comp p hDp)).sub (hasDerivAt_const p s)
  have d2 : HasDerivAt (fun s' => adProfit D C p s') (p * Ds - C' * Ds - 1) s :=
    ((hDs.const_mul p).sub (hC.comp s hDs)).sub (hasDerivAt_id s)
  have e1 := h1.hasDerivAt_eq_zero d1
  have e2 := h2.hasDerivAt_eq_zero d2
  constructor <;> linarith

/-- The price elasticity `ε_p = −(∂D/∂p)(p/q)` (Tirole, p. 103). -/
noncomputable def elastP (Dp p q : ℝ) : ℝ := -Dp * p / q

/-- The advertising elasticity `ε_s = (∂D/∂s)(s/q)` (Tirole, p. 103). -/
noncomputable def elastS (Ds s q : ℝ) : ℝ := Ds * s / q

/-- **The Dorfman–Steiner condition** (Tirole, §2.2.1.1, p. 103): rearranging the two
first-order conditions, the optimal advertising/sales ratio equals the ratio of the elasticities
of demand with respect to advertising and to price, `s/pq = ε_s/ε_p`. -/
theorem claim_2_2_1_1_g {q p s Dp Ds C' : ℝ} (hq : 0 < q) (hp : 0 < p) (hDp : Dp ≠ 0)
    (h1 : q + p * Dp = C' * Dp) (h2 : p * Ds - C' * Ds = 1) :
    s / (p * q) = elastS Ds s q / elastP Dp p q := by
  unfold elastS elastP
  have hm : (p - C') * Dp = -q := by linarith
  have hD : Ds = -Dp / q := by
    have : (p - C') * Ds = 1 := by linarith
    have hpc : p - C' = -q / Dp := by field_simp; linarith
    rw [hpc] at this
    field_simp at this ⊢
    linarith
  rw [hD]
  field_simp

/-- **Dorfman–Steiner** (alias of `claim_2_2_1_1_g`). -/
theorem dorfman_steiner {q p s Dp Ds C' : ℝ} (hq : 0 < q) (hp : 0 < p) (hDp : Dp ≠ 0)
    (h1 : q + p * Dp = C' * Dp) (h2 : p * Ds - C' * Ds = 1) :
    s / (p * q) = elastS Ds s q / elastP Dp p q :=
  claim_2_2_1_1_g hq hp hDp h1 h2

/-- **Exercise 2.1** (Tirole, p. 103; Answers, p. 126). With Cobb–Douglas demand
`q = p^{-α} s^β`, `α, β > 0`, the elasticities are `ε_s = β` and `ε_p = α`; at any optimum of
`pD(p, s) − C(D(p, s)) − s`, for any differentiable cost `C`, the advertising/sales ratio is the
constant `β/α`: it is independent of the cost structure. -/
theorem exercise_2_1 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {C : ℝ → ℝ} {p s C' : ℝ}
    (hp : 0 < p) (hs : 0 < s) (hC : HasDerivAt C C' (p ^ (-α) * s ^ β))
    (hmax : IsLocalMax (fun z : ℝ × ℝ => adProfit (fun p s => p ^ (-α) * s ^ β) C z.1 z.2)
      (p, s)) :
    elastS (p ^ (-α) * β * s ^ (β - 1)) s (p ^ (-α) * s ^ β) = β ∧
      elastP (-α * p ^ (-α - 1) * s ^ β) p (p ^ (-α) * s ^ β) = α ∧
      s / (p * (p ^ (-α) * s ^ β)) = β / α := by
  have hpa : 0 < p ^ (-α) := rpow_pos_of_pos hp _
  have hsb : 0 < s ^ β := rpow_pos_of_pos hs _
  have es : elastS (p ^ (-α) * β * s ^ (β - 1)) s (p ^ (-α) * s ^ β) = β := by
    unfold elastS
    rw [rpow_sub_one hs.ne']
    field_simp
  have ep : elastP (-α * p ^ (-α - 1) * s ^ β) p (p ^ (-α) * s ^ β) = α := by
    unfold elastP
    rw [rpow_sub_one hp.ne']
    field_simp
  refine ⟨es, ep, ?_⟩
  have hDp : HasDerivAt (fun p' => p' ^ (-α) * s ^ β) (-α * p ^ (-α - 1) * s ^ β) p := by
    have := (hasDerivAt_rpow_const (p := -α) (Or.inl hp.ne')).mul_const (s ^ β)
    simpa using this
  have hDs : HasDerivAt (fun s' => p ^ (-α) * s' ^ β) (p ^ (-α) * (β * s ^ (β - 1))) s :=
    (hasDerivAt_rpow_const (p := β) (Or.inl hs.ne')).const_mul _
  obtain ⟨h1, h2⟩ := claim_2_2_1_1_f (D := fun p s => p ^ (-α) * s ^ β) hDp hDs hC hmax
  have h2' : p * (p ^ (-α) * β * s ^ (β - 1)) - C' * (p ^ (-α) * β * s ^ (β - 1)) = 1 := by
    rw [show p ^ (-α) * β * s ^ (β - 1) = p ^ (-α) * (β * s ^ (β - 1)) by ring]; exact h2
  have hne : -α * p ^ (-α - 1) * s ^ β ≠ 0 := by
    have : 0 < p ^ (-α - 1) := rpow_pos_of_pos hp _
    have : 0 < α * p ^ (-α - 1) * s ^ β := by positivity
    intro h; linarith
  rw [claim_2_2_1_1_g (by positivity) hp hne h1 h2', ep, es]

/-- **Footnote 8** (Tirole, p. 103), the inequality: the probability `(1 − 1/N)^s` that a
consumer gets none of `s` ads is at most `e^{-s/N}`. -/
theorem footnote_2_8_a {N : ℝ} (hN : 1 ≤ N) (s : ℕ) : (1 - 1 / N) ^ s ≤ exp (-(s / N)) := by
  have h0 : 0 ≤ 1 - 1 / N := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hN
  have h1 : 1 - 1 / N ≤ exp (-(1 / N)) := by
    have := add_one_le_exp (-(1 / N)); linarith
  calc (1 - 1 / N) ^ s ≤ exp (-(1 / N)) ^ s := pow_le_pow_left₀ h0 h1 s
    _ = exp (-(s / N)) := by rw [← exp_nat_mul]; ring_nf

/-- **Footnote 8** (Tirole, p. 103), the approximation: with `k` ads per consumer (`s = kN`),
`(1 − 1/N)^{kN} → e^{-k}` as the number of consumers `N` grows. -/
theorem footnote_2_8_b (k : ℕ) :
    Filter.Tendsto (fun N : ℕ => (1 - 1 / (N : ℝ)) ^ (k * N)) Filter.atTop
      (nhds (exp (-(k : ℝ)))) := by
  have h := (Real.tendsto_one_add_div_pow_exp (-1)).pow k
  rw [← exp_nat_mul, mul_neg_one] at h
  refine h.congr fun N => ?_
  rw [← pow_mul, mul_comm N k]
  ring_nf

/-! ### Underprovision and overprovision of quality at a given output -/

/-- The average of a strictly increasing function over `[0, q]` is below its value at `q`. -/
theorem avg_lt_of_strictMonoOn {g : ℝ → ℝ} {q : ℝ} (hq : 0 < q)
    (hg : StrictMonoOn g (Set.Icc 0 q)) : (∫ x in (0 : ℝ)..q, g x) / q < g q := by
  have hint : IntervalIntegrable g volume 0 q := by
    apply MonotoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hq.le]; exact hg.monotoneOn
  have hpos : 0 < ∫ x in (0 : ℝ)..q, (g q - g x) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_const.sub hint) _ hq
    intro x hx
    exact sub_pos.2 (hg ⟨hx.1.le, hx.2.le⟩ ⟨hq.le, le_rfl⟩ hx.2)
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hpos
  rw [div_lt_iff₀ hq]
  linarith

/-- The average of a strictly decreasing function over `[0, q]` exceeds its value at `q`. -/
theorem lt_avg_of_strictAntiOn {g : ℝ → ℝ} {q : ℝ} (hq : 0 < q)
    (hg : StrictAntiOn g (Set.Icc 0 q)) : g q < (∫ x in (0 : ℝ)..q, g x) / q := by
  have h := avg_lt_of_strictMonoOn hq (g := fun x => -g x) (fun a ha b hb hab => by
    simp only; linarith [hg ha hb hab])
  rw [intervalIntegral.integral_neg, neg_div] at h
  linarith

/-- **Claim** (Tirole, §2.2.1.1, p. 103): "an example of underprovision". In the vertical model
with `N = 1`, the demand `q = 1 − F(p/s)` gives `P(q, s) = sF⁻¹(1 − q)`; with `F⁻¹` strictly
increasing, the average marginal valuation `(1/q)∫₀^q F⁻¹(1 − x) dx` strictly exceeds the marginal
consumer's `P_s(q, s) = F⁻¹(1 − q)`, so (`claim_2_2_1_a`) the monopolist undersupplies quality at a
given output. -/
theorem claim_2_2_1_1_h {F Finv : ℝ → ℝ} {q s : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hs : 0 < s)
    (hinv : ∀ y ∈ Set.Icc (0 : ℝ) 1, F (Finv y) = y) (hmono : StrictMonoOn Finv (Set.Icc 0 1)) :
    q = 1 - F (s * Finv (1 - q) / s) ∧
      HasDerivAt (fun s' => s' * Finv (1 - q)) (Finv (1 - q)) s ∧
      Finv (1 - q) < (∫ x in (0 : ℝ)..q, Finv (1 - x)) / q := by
  refine ⟨?_, by simpa using (hasDerivAt_id s).mul_const (Finv (1 - q)), ?_⟩
  · rw [mul_div_cancel_left₀ _ hs.ne', hinv _ ⟨by linarith, by linarith⟩]; ring
  · apply lt_avg_of_strictAntiOn hq
    intro a ha b hb hab
    exact hmono ⟨by linarith [hb.2], by linarith [ha.1]⟩ ⟨by linarith [ha.2], by linarith [ha.1]⟩
      (by linarith)

/-- Profit in Exercise 2.2: `P(q, s) = s(1 − q)`, `C(q, s) = (cs²/2)q`. -/
noncomputable def ex22Profit (c q s : ℝ) : ℝ :=
  monoProfit (fun x s' => s' * (1 - x)) (fun q' s' => c * s' ^ 2 / 2 * q') q s

/-- Welfare in Exercise 2.2. -/
noncomputable def ex22Welfare (c q s : ℝ) : ℝ :=
  planWelfare (fun x s' => s' * (1 - x)) (fun q' s' => c * s' ^ 2 / 2 * q') q s

theorem ex22Welfare_eq (c q s : ℝ) :
    ex22Welfare c q s = s * (q - q ^ 2 / 2) - c * s ^ 2 / 2 * q := by
  unfold ex22Welfare planWelfare
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul, sub_zero, mul_one]
  ring

/-- **Exercise 2.2 (i)** (Tirole, p. 104; Answers, p. 126). With `θ` uniform on `[0, 1]`,
`P(q, s) = s(1 − q)` and, at any output `q ∈ (0, 1]`,
`(1/q)∫₀^q P_s(x, s) dx = 1 − q/2 > P_s(q, s) = 1 − q`. -/
theorem exercise_2_2_i {q : ℝ} (hq : 0 < q) :
    (∫ x in (0 : ℝ)..q, (1 - x)) / q = 1 - q / 2 ∧ 1 - q < 1 - q / 2 := by
  refine ⟨?_, by linarith⟩
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_const, integral_id]
  field_simp
  ring

/-- **Exercise 2.2 (ii)**, monopoly (Tirole, p. 104; Answers, p. 126). For `c > 0`, the unique
maximiser of `Πᵐ(q, s) = qs(1 − q) − (cs²/2)q` over `q ∈ [0, 1]`, `s ∈ ℝ` is `q = 1/3`,
`s = 2/(3c)` (output independent of `c`). -/
theorem exercise_2_2_ii_monopoly {c : ℝ} (hc : 0 < c) :
    (∀ q s, 0 ≤ q → q ≤ 1 → ex22Profit c q s ≤ ex22Profit c (1 / 3) (2 / (3 * c))) ∧
      ∀ q s, 0 ≤ q → q ≤ 1 → ex22Profit c q s = ex22Profit c (1 / 3) (2 / (3 * c)) →
        q = 1 / 3 ∧ s = 2 / (3 * c) := by
  have key : ∀ q s, ex22Profit c (1 / 3) (2 / (3 * c)) - ex22Profit c q s =
      (q * (c * s - (1 - q)) ^ 2 + (q - 1 / 3) ^ 2 * (4 / 3 - q)) / (2 * c) := by
    intro q s
    unfold ex22Profit monoProfit
    field_simp
    ring
  refine ⟨fun q s h0 h1 => ?_, fun q s h0 h1 heq => ?_⟩
  · have := key q s
    have : 0 ≤ (q * (c * s - (1 - q)) ^ 2 + (q - 1 / 3) ^ 2 * (4 / 3 - q)) / (2 * c) := by
      apply div_nonneg _ (by positivity)
      have : 0 ≤ (q - 1 / 3) ^ 2 * (4 / 3 - q) := mul_nonneg (sq_nonneg _) (by linarith)
      have : 0 ≤ q * (c * s - (1 - q)) ^ 2 := mul_nonneg h0 (sq_nonneg _)
      linarith
    linarith
  · have h := key q s
    rw [heq, sub_self, eq_comm, div_eq_zero_iff] at h
    rcases h with h | h
    · have ha : 0 ≤ q * (c * s - (1 - q)) ^ 2 := mul_nonneg h0 (sq_nonneg _)
      have hb : 0 ≤ (q - 1 / 3) ^ 2 * (4 / 3 - q) := mul_nonneg (sq_nonneg _) (by linarith)
      have hb0 : (q - 1 / 3) ^ 2 * (4 / 3 - q) = 0 := by linarith
      have hq3 : q = 1 / 3 := by
        rcases mul_eq_zero.1 hb0 with h' | h'
        · nlinarith [sq_nonneg (q - 1 / 3)]
        · linarith
      subst hq3
      have : (c * s - (1 - 1 / 3)) ^ 2 = 0 := by nlinarith
      have : c * s = 2 / 3 := by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 this]
      refine ⟨rfl, ?_⟩
      field_simp
      linarith
    · linarith

/-- **Exercise 2.2 (ii)**, the planner (Tirole, p. 104; Answers, p. 126). The unique maximiser
of `W(q, s) = ∫₀^q s(1 − x) dx − (cs²/2)q` over `q ∈ [0, 1]`, `s ∈ ℝ` is `q = 2/3`, `s = 2/(3c)`:
taking the difference in output into account, the monopoly and the planner choose the same
quality. -/
theorem exercise_2_2_ii_planner {c : ℝ} (hc : 0 < c) :
    (∀ q s, 0 ≤ q → q ≤ 1 → ex22Welfare c q s ≤ ex22Welfare c (2 / 3) (2 / (3 * c))) ∧
      ∀ q s, 0 ≤ q → q ≤ 1 → ex22Welfare c q s = ex22Welfare c (2 / 3) (2 / (3 * c)) →
        q = 2 / 3 ∧ s = 2 / (3 * c) := by
  have key : ∀ q s, ex22Welfare c (2 / 3) (2 / (3 * c)) - ex22Welfare c q s =
      (q * (c * s - (1 - q / 2)) ^ 2 + (q - 2 / 3) ^ 2 * (8 / 3 - q) / 4) / (2 * c) := by
    intro q s
    rw [ex22Welfare_eq, ex22Welfare_eq]
    field_simp
    ring
  refine ⟨fun q s h0 h1 => ?_, fun q s h0 h1 heq => ?_⟩
  · have := key q s
    have : 0 ≤ (q * (c * s - (1 - q / 2)) ^ 2 + (q - 2 / 3) ^ 2 * (8 / 3 - q) / 4) / (2 * c) := by
      apply div_nonneg _ (by positivity)
      have : 0 ≤ (q - 2 / 3) ^ 2 * (8 / 3 - q) := mul_nonneg (sq_nonneg _) (by linarith)
      have : 0 ≤ q * (c * s - (1 - q / 2)) ^ 2 := mul_nonneg h0 (sq_nonneg _)
      linarith
    linarith
  · have h := key q s
    rw [heq, sub_self, eq_comm, div_eq_zero_iff] at h
    rcases h with h | h
    · have ha : 0 ≤ q * (c * s - (1 - q / 2)) ^ 2 := mul_nonneg h0 (sq_nonneg _)
      have hb : 0 ≤ (q - 2 / 3) ^ 2 * (8 / 3 - q) := mul_nonneg (sq_nonneg _) (by linarith)
      have hb0 : (q - 2 / 3) ^ 2 * (8 / 3 - q) = 0 := by linarith
      have hq3 : q = 2 / 3 := by
        rcases mul_eq_zero.1 hb0 with h' | h'
        · nlinarith [sq_nonneg (q - 2 / 3)]
        · linarith
      subst hq3
      have : (c * s - (1 - 2 / 3 / 2)) ^ 2 = 0 := by nlinarith
      have : c * s = 2 / 3 := by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 this]
      refine ⟨rfl, ?_⟩
      field_simp
      linarith
    · linarith

/-- A quadratic `k + as − bs²` with `b ≥ 0` is concave. -/
theorem concaveOn_quadratic {k a b : ℝ} (hb : 0 ≤ b) :
    ConcaveOn ℝ Set.univ (fun s => k + a * s - b * s ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv => ?_⟩
  simp only [smul_eq_mul]
  have hv' : v = 1 - u := by linarith
  subst hv'
  nlinarith [mul_nonneg (mul_nonneg hu hv) (mul_nonneg hb (sq_nonneg (x - y)))]

/-- **Claim** (Tirole, §2.2.1, p. 101), a concrete instance of `claim_2_2_1_a` (Exercise 2.2 with
`c = 1` at the monopoly output `q = 1/3`): the monopolist's quality `sᵐ = 2/3` satisfies (2.4),
the average valuation `5/6` exceeds the marginal `2/3`, and the planner's quality at that output,
`5/6`, is strictly higher. -/
theorem claim_2_2_1_a_instance :
    ConcaveOn ℝ Set.univ (fun s => ex22Welfare 1 (1 / 3) s) ∧
      HasDerivAt (fun s => ex22Welfare 1 (1 / 3) s) (5 / 18 - 2 / 9) (2 / 3) ∧
      (1 / 3 : ℝ) * (1 - 1 / 3) = 2 / 9 ∧ (1 - 1 / 3 : ℝ) < 5 / 18 / (1 / 3) ∧
      (∀ s, ex22Welfare 1 (1 / 3) s ≤ ex22Welfare 1 (1 / 3) (5 / 6)) ∧
      (2 / 3 : ℝ) < 5 / 6 := by
  have hW : (fun s => ex22Welfare 1 (1 / 3) s) =
      fun s => 0 + (5 / 18) * s - (1 / 6) * s ^ 2 := by
    funext s; rw [ex22Welfare_eq]; ring
  refine ⟨?_, ?_, by norm_num, by norm_num, fun s => ?_, by norm_num⟩
  · rw [hW]; exact concaveOn_quadratic (by norm_num)
  · rw [hW]
    have := (((hasDerivAt_id (2 / 3 : ℝ)).const_mul (5 / 18)).const_add 0).sub
      (((hasDerivAt_pow 2 (2 / 3 : ℝ))).const_mul (1 / 6))
    convert this using 1
    · funext s; simp
    · norm_num
  · rw [ex22Welfare_eq, ex22Welfare_eq]
    nlinarith [sq_nonneg (s - 5 / 6)]

/-- **Claim** (Tirole, §2.2.1.1, p. 104): "an example of overprovision". A consumer of type `θ`
gets `θ + (α − θ)s − p`, `s < 1`: willingness to pay `αs + θ(1 − s)` increases in `θ`, so the
`x`-th highest consumer has `θ = F⁻¹(1 − x)` and `P(x, s) = αs + F⁻¹(1 − x)(1 − s)`. The
valuation of services `P_s(x, s) = α − F⁻¹(1 − x)` increases in `x`, so the marginal consumer
values services more than the average buyer: there is overprovision at a given output
(`claim_2_2_1_b`). -/
theorem claim_2_2_1_1_i {Finv : ℝ → ℝ} {α q s : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hmono : StrictMonoOn Finv (Set.Icc 0 1)) :
    HasDerivAt (fun s' => α * s' + Finv (1 - q) * (1 - s')) (α - Finv (1 - q)) s ∧
      (∫ x in (0 : ℝ)..q, (α - Finv (1 - x))) / q < α - Finv (1 - q) := by
  refine ⟨?_, ?_⟩
  · have h : HasDerivAt (fun s' => α * s' + Finv (1 - q) * (1 - s'))
        (α * 1 + Finv (1 - q) * (0 - 1)) s :=
      ((hasDerivAt_id' s).const_mul α).add
        (((hasDerivAt_const s 1).sub (hasDerivAt_id' s)).const_mul _)
    convert h using 1
    ring
  · apply avg_lt_of_strictMonoOn hq
    intro a ha b hb hab
    simp only
    have := hmono ⟨by linarith [hb.2], by linarith [hb.1]⟩ ⟨by linarith [ha.2], by linarith [ha.1]⟩
      (by linarith : 1 - b < 1 - a)
    linarith

end TIO.ProductSelection
