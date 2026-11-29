/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGPrincipalAgent.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Validity of the first-order approach under MLRP and CDFC (Rogerson)

Tirole, *The Theory of the Firm*, §3, p. 54, with footnote 105.

"The following conditions are sufficient for the first-order approach to be valid (and, in
particular, for equation 12 or 12' to describe the optimal compensation scheme): Monotonic
likelihood-ratio property: `f_e/f` increases with `Π`. Convexity of the distribution function:
`F_ee ≥ 0`."

Finite version (profit levels `Π₀ < … < Π_{n-1}`, indexed by `i < n`; effort `e ∈ [a, b]`):
probabilities `pᵢ(e) > 0` at the induced effort `e*`, differentiable, summing to one on `[a, b]`;
MLRP `p'ᵢ(e*)/pᵢ(e*)` nondecreasing in `i`; CDFC: every cumulative probability
`F_k(e) = ∑_{i < k} pᵢ(e)` is convex on `[a, b]`; `u' > 0` strictly decreasing; `Φ` convex with
`Φ'(e*) > 0`.

* `rogerson_foa` (alias `claim_3_i`): if `w` satisfies the conditions of the first-order approach
  at an interior `e*` (the manager's first-order condition (10), participation, and (12),
  `1/u'(wᵢ) = λ + η p'ᵢ/pᵢ` with `λ ≥ 0` and complementary slackness), then `η > 0`, the wage is
  nondecreasing in profit, `e*` maximizes the manager's expected utility on `[a, b]` (the
  first-order condition is sufficient), and `w` is a cheapest scheme among all schemes that
  satisfy participation and the true incentive constraint, i.e. it solves the true program.
* `rog_cheb` (weighted Chebyshev sum inequality) and summation by parts are the two steps.
* `rogerson_instance`: two profit levels, `p₁(e) = e` on `[1/4, 3/4]`, `u(w) = -e^{-w}`,
  `Φ(e) = e²/2`, `e* = 1/2`, `w = (0, log 2)`, `λ = 3/2`, `η = 1/4`.

Departures: the existence of the multipliers in (12) at a solution of the relaxed program is not
re-proved here (MWG's `foa_necessary` proves it in the measure-theoretic model); we prove that
any scheme satisfying the first-order conditions solves the true program. `Φ'(e*) > 0` is assumed
(as in `claim_3_e`).
-/

namespace TIO.TheoryOfTheFirm

open Finset

/-- Weighted Chebyshev sum inequality: if `r` and `h` are oppositely ordered on `range n` and the
weights are nonnegative, `(∑ q)(∑ q r h) ≤ (∑ q r)(∑ q h)`. -/
theorem rog_cheb {n : ℕ} (q r h : ℕ → ℝ) (hq : ∀ i < n, 0 ≤ q i)
    (hopp : ∀ i < n, ∀ j < n, (r i - r j) * (h i - h j) ≤ 0) :
    (∑ i ∈ range n, q i) * (∑ i ∈ range n, q i * r i * h i) ≤
      (∑ i ∈ range n, q i * r i) * (∑ i ∈ range n, q i * h i) := by
  have hdouble : ∑ i ∈ range n, ∑ j ∈ range n, q i * q j * ((r i - r j) * (h i - h j)) ≤ 0 := by
    refine sum_nonpos fun i hi => sum_nonpos fun j hj => ?_
    rw [mem_range] at hi hj
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hq i hi) (hq j hj)) (hopp i hi j hj)
  have hexp : ∑ i ∈ range n, ∑ j ∈ range n, q i * q j * ((r i - r j) * (h i - h j)) =
      2 * ((∑ i ∈ range n, q i) * (∑ i ∈ range n, q i * r i * h i) -
        (∑ i ∈ range n, q i * r i) * (∑ i ∈ range n, q i * h i)) := by
    have e1 : (∑ i ∈ range n, q i) * (∑ i ∈ range n, q i * r i * h i) =
        ∑ i ∈ range n, ∑ j ∈ range n, q i * (q j * r j * h j) := sum_mul_sum _ _ _ _
    have e2 : (∑ i ∈ range n, q i * r i * h i) * (∑ i ∈ range n, q i) =
        ∑ i ∈ range n, ∑ j ∈ range n, q i * r i * h i * q j := sum_mul_sum _ _ _ _
    have e3 : (∑ i ∈ range n, q i * r i) * (∑ i ∈ range n, q i * h i) =
        ∑ i ∈ range n, ∑ j ∈ range n, q i * r i * (q j * h j) := sum_mul_sum _ _ _ _
    have e4 : (∑ i ∈ range n, q i * h i) * (∑ i ∈ range n, q i * r i) =
        ∑ i ∈ range n, ∑ j ∈ range n, q i * h i * (q j * r j) := sum_mul_sum _ _ _ _
    have : 2 * ((∑ i ∈ range n, q i) * (∑ i ∈ range n, q i * r i * h i) -
        (∑ i ∈ range n, q i * r i) * (∑ i ∈ range n, q i * h i)) =
        (∑ i ∈ range n, q i * r i * h i) * (∑ i ∈ range n, q i) +
          (∑ i ∈ range n, q i) * (∑ i ∈ range n, q i * r i * h i) -
          (∑ i ∈ range n, q i * r i) * (∑ i ∈ range n, q i * h i) -
          (∑ i ∈ range n, q i * h i) * (∑ i ∈ range n, q i * r i) := by ring
    rw [this, e1, e2, e3, e4, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  linarith

/-- **Claim** (Tirole, §3, p. 54; Mirrlees 1975, Grossman-Hart 1983, Rogerson 1985): validity of
the first-order approach under the monotone likelihood ratio property and the convexity of the
distribution function, for finitely many profit levels. Let `w` satisfy, at an interior effort
`e* ∈ (a, b)`, the manager's first-order condition `∑ p'ᵢ(e*) u(wᵢ) = Φ'(e*)` (10), participation,
and (12), `1/u'(wᵢ) = λ + η p'ᵢ(e*)/pᵢ(e*)` with `λ ≥ 0` and complementary slackness. Then
(i) `η > 0`; (ii) `w` is nondecreasing in profit; (iii) `w` is feasible in the true program:
participation holds and `e*` maximizes the manager's expected utility `∑ pᵢ(e) u(wᵢ) - Φ(e)` over
`[a, b]`; (iv) every scheme `w'` satisfying participation
and the true incentive constraint at `e*` costs at least as much: `w` solves the true program. -/
theorem rogerson_foa {n : ℕ} {a b es : ℝ} (hes : es ∈ Set.Ioo a b) {p dp : ℕ → ℝ → ℝ}
    (hpd : ∀ i e, HasDerivAt (p i) (dp i e) e) (hpos : ∀ i < n, 0 < p i es)
    (hsum : ∀ e ∈ Set.Icc a b, ∑ i ∈ range n, p i e = 1)
    (hmlrp : ∀ i j, i ≤ j → j < n → dp i es / p i es ≤ dp j es / p j es)
    (hcdfc : ∀ k ≤ n, ConvexOn ℝ (Set.Icc a b) fun e => ∑ i ∈ range k, p i e)
    {u du : ℝ → ℝ} (hud : ∀ w, HasDerivAt u (du w) w) (hdu : ∀ w, 0 < du w)
    (hsa : StrictAnti du) {Φ : ℝ → ℝ} {dΦ : ℝ} (hΦc : ConvexOn ℝ (Set.Icc a b) Φ)
    (hΦd : HasDerivAt Φ dΦ es) (hdΦ : 0 < dΦ) {w : ℕ → ℝ} {lam eta Ubar : ℝ} (hlam : 0 ≤ lam)
    (h12 : ∀ i < n, 1 / du (w i) = lam + eta * (dp i es / p i es))
    (hfoc : ∑ i ∈ range n, dp i es * u (w i) = dΦ)
    (hpc : Ubar ≤ ∑ i ∈ range n, p i es * u (w i) - Φ es)
    (hcs : lam * (∑ i ∈ range n, p i es * u (w i) - Φ es - Ubar) = 0) :
    0 < eta ∧ (∀ i j, i ≤ j → j < n → w i ≤ w j) ∧
      (Ubar ≤ ∑ i ∈ range n, p i es * u (w i) - Φ es ∧
        ∀ e ∈ Set.Icc a b, ∑ i ∈ range n, p i e * u (w i) - Φ e ≤
          ∑ i ∈ range n, p i es * u (w i) - Φ es) ∧
      ∀ w' : ℕ → ℝ, Ubar ≤ ∑ i ∈ range n, p i es * u (w' i) - Φ es →
        (∀ e ∈ Set.Icc a b, ∑ i ∈ range n, p i e * u (w' i) - Φ e ≤
          ∑ i ∈ range n, p i es * u (w' i) - Φ es) →
        ∑ i ∈ range n, p i es * w i ≤ ∑ i ∈ range n, p i es * w' i := by
  have hesI : es ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hes
  have hnhds : Set.Icc a b ∈ nhds es := Icc_mem_nhds hes.1 hes.2
  have humono : StrictMono u := strictMono_of_hasDerivAt_pos hud hdu
  -- `∑ p'ᵢ(e*) = 0`
  have hdp0 : ∑ i ∈ range n, dp i es = 0 := by
    have h1 : HasDerivAt (fun e => ∑ i ∈ range n, p i e) (∑ i ∈ range n, dp i es) es :=
      HasDerivAt.fun_sum fun i _ => hpd i es
    have h2 : HasDerivAt (fun e => ∑ i ∈ range n, p i e) 0 es := by
      refine (hasDerivAt_const es (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with e he using hsum e he
    exact h1.unique h2
  have hpr : ∀ i < n, p i es * (dp i es / p i es) = dp i es := fun i hi => by
    field_simp [(hpos i hi).ne']
  -- the inverse marginal utility is strictly increasing in the wage
  have hinv : ∀ i j, 1 / du (w i) ≤ 1 / du (w j) → w i ≤ w j := by
    intro i j hij
    by_contra hlt
    push Not at hlt
    have := one_div_lt_one_div_of_lt (hdu (w i)) (hsa hlt)
    linarith
  -- (i) `η > 0`
  have heta : 0 < eta := by
    by_contra hneg
    push Not at hneg
    have hanti : ∀ i j, i ≤ j → j < n → w j ≤ w i := by
      intro i j hij hj
      refine hinv j i ?_
      rw [h12 j hj, h12 i (lt_of_le_of_lt hij hj)]
      have := hmlrp i j hij hj
      nlinarith
    have hc := rog_cheb (n := n) (fun i => p i es) (fun i => dp i es / p i es)
      (fun i => u (w i)) (fun i hi => (hpos i hi).le) (by
        intro i hi j hj
        rcases le_total i j with hij | hji
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hmlrp i j hij hj))
            (sub_nonneg.2 (humono.monotone (hanti i j hij hj)))
        · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hmlrp j i hji hi))
            (sub_nonpos.2 (humono.monotone (hanti j i hji hi))))
    have e1 : ∑ i ∈ range n, p i es * (dp i es / p i es) = 0 := by
      rw [← hdp0]
      exact sum_congr rfl fun i hi => hpr i (mem_range.1 hi)
    have e2 : ∑ i ∈ range n, p i es * (dp i es / p i es) * u (w i) =
        ∑ i ∈ range n, dp i es * u (w i) :=
      sum_congr rfl fun i hi => by rw [hpr i (mem_range.1 hi)]
    rw [hsum es hesI, e1, e2, hfoc] at hc
    linarith
  -- (ii) monotone wages
  have hmono : ∀ i j, i ≤ j → j < n → w i ≤ w j := by
    intro i j hij hj
    refine hinv i j ?_
    rw [h12 j hj, h12 i (lt_of_le_of_lt hij hj)]
    have := hmlrp i j hij hj
    nlinarith
  -- (iii) the first-order condition is sufficient
  have hglob : ∀ e ∈ Set.Icc a b, ∑ i ∈ range n, p i e * u (w i) - Φ e ≤
      ∑ i ∈ range n, p i es * u (w i) - Φ es := by
    intro e he
    set g : ℕ → ℝ := fun i => p i e - p i es - (e - es) * dp i es with hg
    have hpart : ∀ k ≤ n, 0 ≤ ∑ i ∈ range k, g i := by
      intro k hk
      have ht := MWG.PrincipalAgent.tpa_tangent_ge_convex (hcdfc k hk) hesI he
        (HasDerivAt.fun_sum (u := range k) fun i _ => hpd i es).hasDerivWithinAt
      simp only [hg, sum_sub_distrib, ← mul_sum]
      linarith
    have hpartn : ∑ i ∈ range n, g i = 0 := by
      simp only [hg, sum_sub_distrib, ← mul_sum, hsum e he, hsum es hesI, hdp0]
      ring
    have habel : ∑ i ∈ range n, u (w i) * g i ≤ 0 := by
      have := sum_range_by_parts (fun i => u (w i)) g (n := n)
      simp only [smul_eq_mul] at this
      rw [this, hpartn, mul_zero, zero_sub, neg_nonpos]
      refine sum_nonneg fun i hi => ?_
      rw [mem_range] at hi
      exact mul_nonneg (sub_nonneg.2 (humono.monotone (hmono i (i + 1) (by omega) (by omega))))
        (hpart (i + 1) (by omega))
    have hsplit : ∑ i ∈ range n, p i e * u (w i) = ∑ i ∈ range n, p i es * u (w i) +
        (e - es) * ∑ i ∈ range n, dp i es * u (w i) + ∑ i ∈ range n, u (w i) * g i := by
      simp only [hg, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      ring
    have hΦt := MWG.PrincipalAgent.tpa_tangent_ge_convex hΦc hesI he hΦd.hasDerivWithinAt
    rw [hsplit, hfoc]
    nlinarith
  refine ⟨heta, hmono, ⟨hpc, hglob⟩, fun w' hpc' hic' => ?_⟩
  -- (iv) any scheme meeting the true constraints satisfies the first-order condition
  have hfoc' : ∑ i ∈ range n, dp i es * u (w' i) = dΦ := by
    have hd : HasDerivAt (fun e => ∑ i ∈ range n, p i e * u (w' i) - Φ e)
        (∑ i ∈ range n, dp i es * u (w' i) - dΦ) es :=
      (HasDerivAt.fun_sum fun i _ => (hpd i es).mul_const (u (w' i))).sub hΦd
    have hmax : IsLocalMax (fun e => ∑ i ∈ range n, p i e * u (w' i) - Φ e) es := by
      filter_upwards [hnhds] with e he using hic' e he
    have := hmax.hasDerivAt_eq_zero hd
    linarith
  have hconc : ConcaveOn ℝ Set.univ u := by
    have hderiv : deriv u = du := funext fun w => (hud w).deriv
    refine (StrictAnti.strictConcaveOn_univ_of_deriv
      (continuous_iff_continuousAt.2 fun w => (hud w).continuousAt) ?_).concaveOn
    rw [hderiv]; exact hsa
  have hpt : ∀ i < n, lam * (p i es * (u (w' i) - u (w i))) +
      eta * (dp i es * (u (w' i) - u (w i))) ≤ p i es * w' i - p i es * w i := by
    intro i hi
    have ht := MWG.PrincipalAgent.tpa_tangent_le hconc (Set.mem_univ (w i))
      (Set.mem_univ (w' i)) (hud (w i)).hasDerivWithinAt
    have hd := hdu (w i)
    have hp := hpos i hi
    have hq : (u (w' i) - u (w i)) * (1 / du (w i)) ≤ w' i - w i := by
      rw [mul_one_div, div_le_iff₀ hd]
      linarith
    rw [h12 i hi] at hq
    have e1 : p i es * ((u (w' i) - u (w i)) * (lam + eta * (dp i es / p i es))) =
        lam * (p i es * (u (w' i) - u (w i))) +
          eta * (p i es * (dp i es / p i es) * (u (w' i) - u (w i))) := by ring
    rw [hpr i hi] at e1
    rw [← e1, ← mul_sub]
    exact mul_le_mul_of_nonneg_left hq hp.le
  have hsumpt := sum_le_sum fun i hi => hpt i (mem_range.1 hi)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib] at hsumpt
  simp only [mul_sub, sum_sub_distrib] at hsumpt
  rw [hfoc, hfoc'] at hsumpt
  have : 0 ≤ lam * (∑ i ∈ range n, p i es * u (w' i) - Φ es - Ubar) :=
    mul_nonneg hlam (by linarith)
  nlinarith

/-- **Claim** (Tirole, §3, p. 54), alias of `rogerson_foa`. -/
theorem claim_3_i {n : ℕ} {a b es : ℝ} (hes : es ∈ Set.Ioo a b) {p dp : ℕ → ℝ → ℝ}
    (hpd : ∀ i e, HasDerivAt (p i) (dp i e) e) (hpos : ∀ i < n, 0 < p i es)
    (hsum : ∀ e ∈ Set.Icc a b, ∑ i ∈ range n, p i e = 1)
    (hmlrp : ∀ i j, i ≤ j → j < n → dp i es / p i es ≤ dp j es / p j es)
    (hcdfc : ∀ k ≤ n, ConvexOn ℝ (Set.Icc a b) fun e => ∑ i ∈ range k, p i e)
    {u du : ℝ → ℝ} (hud : ∀ w, HasDerivAt u (du w) w) (hdu : ∀ w, 0 < du w)
    (hsa : StrictAnti du) {Φ : ℝ → ℝ} {dΦ : ℝ} (hΦc : ConvexOn ℝ (Set.Icc a b) Φ)
    (hΦd : HasDerivAt Φ dΦ es) (hdΦ : 0 < dΦ) {w : ℕ → ℝ} {lam eta Ubar : ℝ} (hlam : 0 ≤ lam)
    (h12 : ∀ i < n, 1 / du (w i) = lam + eta * (dp i es / p i es))
    (hfoc : ∑ i ∈ range n, dp i es * u (w i) = dΦ)
    (hpc : Ubar ≤ ∑ i ∈ range n, p i es * u (w i) - Φ es)
    (hcs : lam * (∑ i ∈ range n, p i es * u (w i) - Φ es - Ubar) = 0) :
    0 < eta ∧ (∀ i j, i ≤ j → j < n → w i ≤ w j) ∧
      (Ubar ≤ ∑ i ∈ range n, p i es * u (w i) - Φ es ∧
        ∀ e ∈ Set.Icc a b, ∑ i ∈ range n, p i e * u (w i) - Φ e ≤
          ∑ i ∈ range n, p i es * u (w i) - Φ es) ∧
      ∀ w' : ℕ → ℝ, Ubar ≤ ∑ i ∈ range n, p i es * u (w' i) - Φ es →
        (∀ e ∈ Set.Icc a b, ∑ i ∈ range n, p i e * u (w' i) - Φ e ≤
          ∑ i ∈ range n, p i es * u (w' i) - Φ es) →
        ∑ i ∈ range n, p i es * w i ≤ ∑ i ∈ range n, p i es * w' i :=
  rogerson_foa hes hpd hpos hsum hmlrp hcdfc hud hdu hsa hΦc hΦd hdΦ hlam h12 hfoc hpc hcs

/-- The probabilities of the instance: `p₀(e) = 1 - e`, `pᵢ(e) = e` for `i ≥ 1` (only `i < 2`
matters). -/
noncomputable def rogP (i : ℕ) (e : ℝ) : ℝ := if i = 0 then 1 - e else e

/-- Their derivatives. -/
noncomputable def rogDP (i : ℕ) (_e : ℝ) : ℝ := if i = 0 then -1 else 1

/-- The wages of the instance: `w₀ = 0`, `w₁ = log 2`. -/
noncomputable def rogW (i : ℕ) : ℝ := if i = 0 then 0 else Real.log 2

/-- An instance of all hypotheses of `rogerson_foa`: two profit levels, `p₁(e) = e` on
`[1/4, 3/4]`, `u(w) = -e^{-w}`, `Φ(e) = e²/2`, `e* = 1/2`, `w = (0, log 2)`, `λ = 3/2`,
`η = 1/4`, `U₀ = -7/8`; hence `w` solves the true program. -/
theorem rogerson_instance :
    ∀ w' : ℕ → ℝ, -7 / 8 ≤ ∑ i ∈ range 2, rogP i (1 / 2) * -Real.exp (-w' i) - (1 / 2) ^ 2 / 2 →
      (∀ e ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), ∑ i ∈ range 2, rogP i e * -Real.exp (-w' i) - e ^ 2 / 2 ≤
        ∑ i ∈ range 2, rogP i (1 / 2) * -Real.exp (-w' i) - (1 / 2) ^ 2 / 2) →
      ∑ i ∈ range 2, rogP i (1 / 2) * rogW i ≤ ∑ i ∈ range 2, rogP i (1 / 2) * w' i := by
  have hl : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hl' : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hpd : ∀ i e, HasDerivAt (rogP i) (rogDP i e) e := by
    intro i e
    unfold rogP rogDP
    split_ifs
    · simpa using (hasDerivAt_id e).const_sub 1
    · exact hasDerivAt_id e
  have hud : ∀ w, HasDerivAt (fun w => -Real.exp (-w)) (Real.exp (-w)) w := fun w => by
    have := (hasDerivAt_neg w).exp.neg
    convert this using 1
    ring
  have hΦd : HasDerivAt (fun e : ℝ => e ^ 2 / 2) (1 / 2) (1 / 2) := by
    have := (hasDerivAt_pow 2 (1 / 2 : ℝ)).div_const 2
    convert this using 1
    norm_num
  have hΦc : ConvexOn ℝ (Set.Icc (1 / 4 : ℝ) (3 / 4)) fun e : ℝ => e ^ 2 / 2 := by
    have h := ((even_two (α := ℕ)).convexOn_pow (𝕜 := ℝ)).subset (Set.subset_univ _)
      (convex_Icc (1 / 4 : ℝ) (3 / 4))
    have h2 := h.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    convert h2 using 1
    funext e
    simp only [smul_eq_mul]
    ring
  have hcdfc : ∀ k ≤ 2, ConvexOn ℝ (Set.Icc (1 / 4 : ℝ) (3 / 4))
      fun e => ∑ i ∈ range k, rogP i e := by
    intro k hk
    interval_cases k
    · simpa using convexOn_const (0 : ℝ) (convex_Icc (1 / 4 : ℝ) (3 / 4))
    · simp only [range_one, sum_singleton, rogP, ↓reduceIte]
      exact (convexOn_const (1 : ℝ) (convex_Icc _ _)).sub (concaveOn_id (convex_Icc _ _))
    · have : (fun e => ∑ i ∈ range 2, rogP i e) = fun _ => (1 : ℝ) := by
        funext e
        simp [sum_range_succ, rogP]
      rw [this]
      exact convexOn_const _ (convex_Icc _ _)
  intro w' hpc' hic'
  refine (rogerson_foa (n := 2) (a := 1 / 4) (b := 3 / 4) (es := 1 / 2) (by norm_num) hpd
    ?_ ?_ ?_ hcdfc hud (fun w => Real.exp_pos _)
    (fun x y hxy => Real.exp_lt_exp.2 (neg_lt_neg hxy)) hΦc hΦd (by norm_num)
    (w := rogW) (lam := 3 / 2) (eta := 1 / 4) (Ubar := -7 / 8) (by norm_num) ?_ ?_ ?_ ?_).2.2.2
    w' hpc' hic'
  · intro i hi
    interval_cases i <;> norm_num [rogP]
  · intro e _
    simp [sum_range_succ, rogP]
  · intro i j hij hj
    interval_cases j <;> interval_cases i <;> norm_num [rogP, rogDP]
  · intro i hi
    interval_cases i <;> norm_num [rogP, rogDP, rogW, hl', hl]
  · simp [sum_range_succ, rogDP, rogW, hl]
    norm_num
  · simp [sum_range_succ, rogP, rogW, hl]
    norm_num
  · simp [sum_range_succ, rogP, rogW, hl]
    norm_num

end TIO.TheoryOfTheFirm
